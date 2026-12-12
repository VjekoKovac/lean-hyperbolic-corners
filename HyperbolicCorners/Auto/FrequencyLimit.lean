module

public import HyperbolicCorners.Auto.InvertPiece
public import HyperbolicCorners.Auto.Trunc

/-! # Removing the frequency truncation

For a fixed positive tent mesh the Fourier integrand admits an integrable
majorant depending only on the two frequencies. This also dominates all
truncated integrands on a compact set of base points.
-/

@[expose] public section

noncomputable section
namespace HyperbolicCorners.Fourier
open Set MeasureTheory Smoothing RandomGrid Filter
open scoped Topology

variable {c d : ℝ → ℝ → ℂ} {A U : Set (ℝ × ℝ)} {w : ℝ → ℂ} {ε : ℝ}

private theorem frequency_limit
    (hc : Measurable (Function.uncurry c)) (hd : Measurable (Function.uncurry d))
    {u : ℝ → ℝ} (hu : Integrable u) (hc' : ∀ ξ y, ‖c ξ y‖ ≤ u ξ)
    (hd' : ∀ ξ x, ‖d ξ x‖ ≤ u ξ) (hU : IsCompact U) :
    Tendsto (fun j : ℕ => ∫ p in U, piece (trunc (2^j) c) (trunc (2^j) d) p)
      atTop (𝓝 (∫ p in U, piece c d p)) := by
  let μ := volume.restrict U
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  let f := Function.uncurry (integrand c d)
  let S (j : ℕ) := Ioo (-(2^j : ℝ)) (2^j) ×ˢ Ioo (-(2^j : ℝ)) (2^j)
  let F (j : ℕ) := (Prod.snd ⁻¹' S j).indicator f
  let g (q : ℝ × ℝ) := u q.1 * u q.2
  have hg : Integrable g := hu.mul_prod hu
  have hm : Measurable f := by
    have he : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        character (z.1.1*z.2.1 + z.1.2*z.2.2)) := by fun_prop
    exact (((multiplier_meas.comp measurable_snd).mul
      (hc.comp (measurable_snd.fst.prodMk measurable_fst.snd))).mul
      (hd.comp (measurable_snd.snd.prodMk measurable_fst.fst))).mul he
  have hM (j : ℕ) : Measurable (F j) :=
    hm.indicator (measurable_snd (measurableSet_Ioo.prod measurableSet_Ioo))
  have hb (z : (ℝ × ℝ) × (ℝ × ℝ)) : ‖f z‖ ≤ g z.2 := by
    simp only [f, Function.uncurry, integrand, norm_mul, norm_character, mul_one]
    rw [mul_assoc]
    refine (mul_le_of_le_one_left (by positivity) (multiplier_le_one _ _)).trans ?_
    exact mul_le_mul (hc' _ _) (hd' _ _) (norm_nonneg _) ((norm_nonneg _).trans (hc' _ z.1.2))
  have hB (j : ℕ) (z : (ℝ × ℝ) × (ℝ × ℝ)) : ‖F j z‖ ≤ g z.2 :=
    (norm_indicator_le_norm_self _ _).trans (hb z)
  have hi : Integrable f (μ.prod volume) :=
    (hg.comp_snd μ).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  have hI (j : ℕ) : Integrable (F j) (μ.prod volume) :=
    (hg.comp_snd μ).mono' (hM j).aestronglyMeasurable (ae_of_all _ (hB j))
  have hlim (z : (ℝ × ℝ) × (ℝ × ℝ)) : Tendsto (fun j => F j z) atTop (𝓝 (f z)) := by
    refine tendsto_const_nhds.congr' ?_
    have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    filter_upwards [ht.eventually (eventually_gt_atTop |z.2.1|),
      ht.eventually (eventually_gt_atTop |z.2.2|)] with j hx hy
    exact (indicator_of_mem
      (show z ∈ Prod.snd ⁻¹' S j from ⟨abs_lt.mp hx, abs_lt.mp hy⟩) f).symm
  have he (j : ℕ) (p q : ℝ × ℝ) : F j (p,q) =
      integrand (trunc (2^j) c) (trunc (2^j) d) p q := by
    by_cases h₁ : q.1 ∈ Ioo (-(2^j : ℝ)) (2^j) <;>
      by_cases h₂ : q.2 ∈ Ioo (-(2^j : ℝ)) (2^j) <;>
      simp only [F, f, Function.uncurry, S, mem_preimage, mem_prod, h₁, h₂,
        Set.indicator, integrand, trunc, cut] <;> simp
  have hdc := tendsto_integral_of_dominated_convergence (fun z => g z.2)
    (F := F) (f := f) (fun j => (hM j).aestronglyMeasurable) (hg.comp_snd μ)
    (fun j => ae_of_all _ (hB j)) (ae_of_all _ hlim)
  rw [integral_prod _ hi] at hdc
  simp_rw [fun j => integral_prod _ (hI j), he] at hdc
  exact hdc

/-- Limit of the truncated smoothed Fourier pairings, for any integrable
weight that inverts to the tent. -/
theorem tendsto_pair_of_weight (hA : IsCompact A) (hU : IsCompact U)
    (hbox : ∃ z, A ⊆ box 8 z) (hw : Measurable w) (hi : Integrable w)
    (hinv : ∀ x : ℝ, (∫ ξ, w ξ * character (x*ξ)) = (tent ε x : ℂ)) :
    Tendsto (fun j : ℕ => ∫ p in U, piece (trunc (2^j) (weighted w (xCoeff A)))
      (trunc (2^j) (weighted w (yCoeff A))) p)
      atTop (𝓝 ((∫ p in U, smoothed ζLaw A 1 ε p : ℝ) : ℂ)) := by
  have hm {c : ℝ → ℝ → ℂ} (hc : Measurable (Function.uncurry c)) :
      Measurable (Function.uncurry (weighted w c)) := (hw.comp measurable_fst).mul hc
  have hb {c : ℝ → ℝ → ℂ} (hc : ∀ ξ y, ‖c ξ y‖ ≤ 16) (ξ y : ℝ) :
      ‖weighted w c ξ y‖ ≤ ‖w ξ‖ * 16 := by
    rw [weighted, norm_mul]
    exact mul_le_mul_of_nonneg_left (hc _ _) (norm_nonneg _)
  have h := frequency_limit (hm (xCoeff_meas hA)) (hm (yCoeff_meas hA))
    (hi.norm.mul_const 16) (hb (xCoeff_bound hA hbox)) (hb (yCoeff_bound hA hbox)) hU
  simp_rw [weighted_piece_inverse hw hi hinv hA hbox, integral_complex_ofReal] at h
  exact h

end HyperbolicCorners.Fourier
