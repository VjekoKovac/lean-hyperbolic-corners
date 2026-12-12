module

public import HyperbolicCorners.Auto.Transport
public import HyperbolicCorners.Auto.GridSmoothing

/-!
# Upper reduction from a local analytic inequality

For a compact corner-free set in the square, the random-grid and entropy
arguments give the required quantitative scale count, with the local
indicator smoothing estimate of Section 4 as the only analytic input.
-/

@[expose] public section
noncomputable section
namespace HyperbolicCorners
open MeasureTheory Set Fourier Smoothing

namespace RandomGrid

theorem parent_mesh {N j : ℤ} (hj : j + 5 ≤ N) :
    mesh N (j + 5) = 32 * (2 : ℝ)^j := by
  rw [mesh, min_eq_left hj, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num
  ring

theorem fine_mesh {N j : ℤ} (hj : j + 5 ≤ N) (d : ℕ) :
    mesh N (j - d) = ((2 : ℝ)^d)⁻¹ * (2 : ℝ)^j := by
  rw [mesh, min_eq_left (by omega : j - d ≤ N), sub_eq_add_neg,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast, mul_comm]

namespace Source

variable {R : ℝ} {N : ℤ} (D : Source R N)

def Q (v : Bool) (k : ℤ) (b : ℝ) (w : SampleSpace) : ℝ :=
  (D.family v).F k (Y v b w)

theorem Q_measurable (v : Bool) (k : ℤ) (b : ℝ) : Measurable (D.Q v k b) :=
  ((D.family v).measurable_F k).comp (Y_measurable v b)

theorem Q_range (v : Bool) (k : ℤ) (b : ℝ) (w : SampleSpace) :
    0 ≤ D.Q v k b w ∧ D.Q v k b w ≤ 1 := (D.family v).F_range _ _

theorem Q_integrable (k l : ℤ) (b : ℝ) :
    Integrable (fun w => D.Q false k b w * D.Q true l b⁻¹ w) (D.sample ζLaw) := by
  refine bounded_integrable ((D.Q_measurable _ _ _).mul (D.Q_measurable _ _ _)) ?_
  intro w
  have ha := D.Q_range false k b w
  have hb := D.Q_range true l b⁻¹ w
  rw [abs_of_nonneg (mul_nonneg ha.1 hb.1)]
  exact (mul_le_of_le_one_left hb.1 ha.2).trans hb.2

theorem Q_smooth {C σ b ε : ℝ} (hC : 0 < C) (hlocal : LocalIndicatorEstimate ζLaw C σ)
    (hf : CornerFree D.A) (hb : 0 < b) (he : 0 < ε) (he' : ε ≤ 1)
    {k l : ℤ} (h₁ : mesh N k = ε*b) (h₂ : mesh N l = ε*b⁻¹) :
    (∫ w, D.Q false k b w * D.Q true l b⁻¹ w ∂D.sample ζLaw) ≤
      max 48048 (256 * C) * ε ^ σ := by
  have hs : ∀ᵐ w ∂D.sample ζLaw, w.2.1 ∈ Icc 1 2 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae ζLaw_support)
  have heq : (∫ w, D.Q false k b w * D.Q true l b⁻¹ w ∂D.sample ζLaw) =
      (volume.real D.A)⁻¹ * ∫ p in D.A, smoothed ζLaw D.A b ε p := by
    refine Eq.trans ?_ (D.product hb he h₁ h₂)
    apply integral_congr_ae
    filter_upwards [hs] with w hw
    simp [Q, Y, X, land, projection, step, clip_id hw]
  rw [heq]
  calc
    _ ≤ (volume.real D.A)⁻¹ * (256 * C * ε ^ σ * volume.real D.A) :=
      mul_le_mul_of_nonneg_left (smoothing ζLaw_support hC hlocal D.compact hf hb he he')
        (inv_nonneg.mpr D.mass.le)
    _ = 256 * C * ε ^ σ := by rw [mul_comm _ (volume.real D.A), inv_mul_cancel_left₀ D.mass.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- At every scale, realize the full `ScaleData` on the same product
probability space. The signs in the entropy offsets reflect the reciprocal
lengths of the two legs. -/
def scaleData {C σ : ℝ} (hC : 0 < C) (hlocal : LocalIndicatorEstimate ζLaw C σ)
    (hf : CornerFree D.A) (j : ℕ) (hj : j < N.toNat - 4) (d : ℕ) :
    ScaleData (max 48048 (256 * C)) σ (D.family false).toProfile (D.family true).toProfile j d := by
  have hj₁ : (j : ℤ) + 5 ≤ N := by omega
  have hj₂ : -(j : ℤ) + 5 ≤ N := by omega
  have hp₁ := parent_mesh hj₁
  have hp₂ := parent_mesh hj₂
  have hf₁ := fine_mesh hj₁ d
  have hf₂ := fine_mesh hj₂ d
  rw [zpow_natCast] at hp₁ hf₁
  rw [zpow_neg, zpow_natCast] at hp₂ hf₂
  have hb : 0 < (2 : ℝ)^j := by positivity
  have he : 0 < ((2 : ℝ)^d)⁻¹ := by positivity
  have he' : ((2 : ℝ)^d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  exact {
    μ := D.sample ζLaw
    prob := D.sample_prob
    Q₁ := D.Q false ((j : ℤ) - d) (2^j)
    Q₂ := D.Q true (-(j : ℤ) - d) ((2^j)⁻¹)
    nonneg₁ := fun w => (D.Q_range _ _ _ w).1
    nonneg₂ := fun w => (D.Q_range _ _ _ w).1
    measurable₁ := D.Q_measurable _ _ _
    measurable₂ := D.Q_measurable _ _ _
    integrable := D.Q_integrable _ _ _
    smooth := D.Q_smooth hC hlocal hf hb he he' hf₁ hf₂
    law₁ := D.law false hb (le_max_left _ _) _ _ hp₁
    law₂ := D.law true (inv_pos.mpr hb) (le_max_left _ _) _ _ hp₂
  }

def gridData {C σ : ℝ} (hC : 0 < C) (hlocal : LocalIndicatorEstimate ζLaw C σ)
    (hf : CornerFree D.A) :
    GridData (N.toNat - 4) (volume.real D.A / R^2) (max 48048 (256 * C)) σ where
  G₁ := (D.family false).toProfile
  G₂ := (D.family true).toProfile
  scales := fun j hj d _ => D.scaleData hC hlocal hf j hj d

end Source
end RandomGrid

/-- All of Section 3, with Section 4 reduced to the local indicator estimate. -/
theorem upper_scales {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ)
    (hlocal : Smoothing.LocalIndicatorEstimate Fourier.ζLaw C σ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ A : Set (ℝ × ℝ), IsCompact A →
      A ⊆ Icc 0 R ×ˢ Icc 0 R → CornerFree A → 0 < volume.real A →
      ((⌊Real.log R / Real.log 2⌋₊ - 4 : ℕ) : ℝ) ≤
        2 * K ^ 2 * (Real.log (3 / (volume.real A / R ^ 2))) ^ 2 := by
  have hc : 1 ≤ max 48048 (256 * C) := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨gridCost (max 48048 (256 * C)) σ, gridCost_pos hc, ?_⟩
  intro R hR A hA hsub hf hm
  let n := ⌊Real.log R / Real.log 2⌋₊
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN : (2 : ℝ)^(n : ℤ) ≤ R := by
    rw [zpow_natCast]
    apply (Real.log_le_log_iff (by positivity) (by linarith)).mp
    rw [Real.log_pow]
    exact (le_div_iff₀ h2).mp (Nat.floor_le (div_nonneg (Real.log_nonneg hR) h2.le))
  let D : RandomGrid.Source R (n : ℤ) := ⟨A, hN, hA, hsub, hm⟩
  have he := grid_bound (D.gridData hC hlocal hf) D.density_pos D.density_le_one hc hσ
  rw [Int.toNat_natCast] at he
  exact he

end HyperbolicCorners
