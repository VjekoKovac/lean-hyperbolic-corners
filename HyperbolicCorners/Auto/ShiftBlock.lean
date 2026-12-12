module

public import HyperbolicCorners.Auto.ShiftBound
public import Mathlib.Tactic.LinearCombination
public import HyperbolicCorners.Auto.Operator

/-!
# Multiplying two stationary phase formulas

After rescaling, intersect each of the two frequency intervals with its
translate. On the resulting rectangle multiply the two amplitudes, taking
a conjugate in the second factor. The corresponding kernel is exactly the
one treated by the row estimates.
-/

@[expose] public section

noncomputable section

namespace HyperbolicCorners.Fourier
open Real Set MeasureTheory

/-- The order-one stationary phase expansion at one shell. -/
structure ShellData (N C : ℝ) (α dα : ℝ → ℝ → ℂ) : Prop where
  shell : 1 ≤ N
  positive : 0 < C
  measurable : Measurable (Function.uncurry α)
  cont : ∀ r ∈ window, ContinuousOn (dα r) window
  expansion : ∀ r ∈ window, ∀ s ∈ window, HasDerivAt (α r) (dα r s) s ∧ ‖α r s‖ ≤ C ∧
    ‖dα r s‖ ≤ C ∧ multiplier (N*r) (N*s) = (√N : ℂ)⁻¹ * α r s *
      oscillation (fun t => 2*π*(2*N*√(r*t))) s

/-- The shifted kernel in the original frequency variables. -/
def shiftMult (N a b ξ ν : ℝ) : ℂ :=
  (N:ℂ) * multiplier ξ ν * star (multiplier (ξ-a) (ν-b))

variable {N A B C x y : ℝ} {α dα : ℝ → ℝ → ℂ} {f g : ℝ → ℂ}

/-- Simultaneous support of a weight and its translate. -/
def block (A : ℝ) : Set ℝ := Icc (max (1/8) (A+1/8)) (min 2 (A+2))

theorem mem_block : x ∈ block A ↔ x ∈ window ∧ x-A ∈ window := by
  simp only [block, window, mem_Icc, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨⟨h₁,h₃⟩,by linarith, by linarith⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨⟨h₁,by linarith⟩,h₂, by linarith⟩

private theorem restrict_product {K H : ℝ → ℝ → ℂ}
    (hK : ∀ x ∈ block A, ∀ y ∈ block B, K x y = H x y)
    (hs : ∀ᵐ x, f x ≠ 0 → x ∈ block A) (ht : ∀ᵐ y, g y ≠ 0 → y ∈ block B) :
    (∫ p : ℝ × ℝ, K p.1 p.2 * f p.1 * g p.2) =
      ∫ p, H p.1 p.2 * f p.1 * g p.2
        ∂((volume.restrict (block A)).prod (volume.restrict (block B))) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict,
    ← integral_indicator (show MeasurableSet (block A ×ˢ block B) from measurableSet_Icc.prod measurableSet_Icc)]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
    Measure.quasiMeasurePreserving_snd.ae ht] with p hx hy
  by_cases hp : p ∈ block A ×ˢ block B
  · rw [indicator_of_mem hp, hK p.1 hp.1 p.2 hp.2]
  · rw [indicator_of_notMem hp]
    by_cases hz : f p.1 = 0
    · simp [hz]
    have hz' : g p.2 = 0 := by
      by_contra ht'
      exact hp ⟨hx hz, hy ht'⟩
    simp [hz']

namespace ShellData

private def product (α : ℝ → ℝ → ℂ) (A B x y : ℝ) : ℂ := α x y * star (α (x-A) (y-B))
private def productDeriv (α dα : ℝ → ℝ → ℂ) (A B x y : ℝ) : ℂ :=
  dα x y * star (α (x-A) (y-B)) + α x y * star (dα (x-A) (y-B))

variable (h : ShellData N C α dα)
include h

theorem pointwise (hx : x ∈ window) (hy : y ∈ window) :
    ‖multiplier (N*x) (N*y)‖ ≤ C / √N := by
  have he := h.expansion x hx y hy
  rw [he.2.2.2, norm_mul, norm_oscillation, mul_one, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), div_eq_mul_inv, mul_comm C]
  exact mul_le_mul_of_nonneg_left he.2.1 (by positivity)

private theorem rowAmplitudes (ha : max (1/8) (A+1/8) ≤ min 2 (A+2))
    (hb : max (1/8) (B+1/8) ≤ min 2 (B+2)) :
    RowAmplitude A B (max (1/8) (A+1/8)) (min 2 (A+2)) (max (1/8) (B+1/8)) (min 2 (B+2))
      (2*C^2) (product α A B) (productDeriv α dα A B) := by
  refine ⟨by positivity, ha, hb, fun _ hx => mem_block.mp hx, fun _ hy => mem_block.mp hy,
    ?_, ?_, ?_, ?_⟩
  · exact h.measurable.mul (continuous_star.measurable.comp
      (h.measurable.comp ((measurable_fst.sub_const A).prodMk (measurable_snd.sub_const B))))
  · intro r hr s hs
    obtain ⟨h₁,h₂⟩ := mem_block.mp hr
    obtain ⟨h₃,h₄⟩ := mem_block.mp hs
    have hu := (h.expansion r h₁ s h₃).1
    have hv := (h.expansion (r-A) h₂ (s-B) h₄).1
    have hw : HasDerivAt (fun t : ℝ => t-B) 1 s := (hasDerivAt_id' s).sub_const B
    have hc : HasDerivAt (fun t => α (r-A) (t-B)) (dα (r-A) (s-B)) s := by
      simpa only [Function.comp_def, one_smul] using hv.scomp s hw
    exact hu.mul hc.star
  · intro r hr
    obtain ⟨h₁,h₂⟩ := mem_block.mp hr
    have hal (z : ℝ) (hz : z ∈ window) : ContinuousOn (α z) window :=
      fun t ht => (h.expansion z hz t ht).1.continuousAt.continuousWithinAt
    have hb' : block B ⊆ window := fun _ hz => (mem_block.mp hz).1
    have hm : MapsTo (fun t => t-B) (block B) window := fun _ hz => (mem_block.mp hz).2
    have hsub : ContinuousOn (fun t : ℝ => t-B) (block B) := continuousOn_id.sub continuousOn_const
    exact (((h.cont r h₁).mono hb').mul ((hal _ h₂).comp hsub hm).star).add
      (((hal r h₁).mono hb').mul ((h.cont _ h₂).comp hsub hm).star)
  · intro r hr s hs
    obtain ⟨h₁,h₂⟩ := mem_block.mp hr
    obtain ⟨h₃,h₄⟩ := mem_block.mp hs
    have hu := (h.expansion r h₁ s h₃).2
    have hv := (h.expansion (r-A) h₂ (s-B) h₄).2
    constructor
    · rw [product, norm_mul, norm_star]
      refine (mul_le_mul hu.1 hv.1 (norm_nonneg _) h.positive.le).trans ?_
      nlinarith [sq_nonneg C]
    · unfold productDeriv
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_star, norm_star, sq, two_mul]
      exact add_le_add (mul_le_mul hu.2.1 hv.1 (norm_nonneg _) h.positive.le)
        (mul_le_mul hu.1 hv.2.1 (norm_nonneg _) h.positive.le)

/-- The N factor cancels the two factors N^(-1/2), and the oscillations subtract. -/
private theorem kernel_identity (hx : x ∈ block A) (hy : y ∈ block B) :
    shiftMult N (N*A) (N*B) (N*x) (N*y) = kernel N A B (product α A B) x y := by
  obtain ⟨h₁,h₂⟩ := mem_block.mp hx
  obtain ⟨h₃,h₄⟩ := mem_block.mp hy
  have hp : 0 < N := zero_lt_one.trans_le h.shell
  have he : (N : ℂ) * (√N : ℂ)⁻¹ * (√N : ℂ)⁻¹ = 1 := by
    have hn : (√N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.2 hp).ne'
    have hsq : (√N : ℂ)^2 = N := by exact_mod_cast sq_sqrt hp.le
    field_simp
    exact hsq.symm
  have hphase : oscillation (fun t => 2*π*(2*N*√(x*t))) y *
      star (oscillation (fun t => 2*π*(2*N*√((x-A)*t))) (y-B)) =
      oscillation (fun t => 2*π*phase N A B x t) y := by
    simp only [oscillation, phase]
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [shiftMult, ← mul_sub, ← mul_sub, (h.expansion x h₁ y h₃).2.2.2,
    (h.expansion (x-A) h₂ (y-B) h₄).2.2.2, kernel, product, ← hphase]
  simp only [star_mul, star_inv₀, show star (√N : ℂ) = (√N : ℂ) from Complex.conj_ofReal _]
  linear_combination
    α x y * star (α (x-A) (y-B)) * oscillation (fun t => 2*π*(2*N*√(x*t))) y *
      star (oscillation (fun t => 2*π*(2*N*√((x-A)*t))) (y-B)) * he

theorem normalized (hL : 1 ≤ |N*A| + |N*B|)
    (hf : Measurable f) (hg : Measurable g)
    (hf2 : Integrable (fun x => ‖f x‖^2)) (hg2 : Integrable (fun y => ‖g y‖^2))
    (hs : ∀ᵐ x, f x ≠ 0 → x ∈ block A) (ht : ∀ᵐ y, g y ≠ 0 → y ∈ block B) :
    ‖∫ p : ℝ × ℝ, shiftMult N (N*A) (N*B) (N*p.1) (N*p.2) * f p.1 * g p.2‖ ≤
      √(gramConstant (2*C^2)) * (|N*A|+|N*B|)^(-1/8:ℝ) *
      √(∫ x, ‖f x‖^2) * √(∫ y, ‖g y‖^2) := by
  let K := fun r s => shiftMult N (N*A) (N*B) (N*r) (N*s)
  let H := kernel N A B (product α A B)
  have he : ∀ x ∈ block A, ∀ y ∈ block B, K x y = H x y := fun _ hx _ hy =>
    h.kernel_identity hx hy
  rw [restrict_product he hs ht]
  by_cases ha : max (1/8) (A+1/8) ≤ min 2 (A+2)
  · by_cases hb : max (1/8) (B+1/8) ≤ min 2 (B+2)
    · refine ((h.rowAmplitudes ha hb).bilinear_le hL hf hf2.restrict hg hg2.restrict).trans ?_
      have h₁ := setIntegral_le_integral (s := block A) hf2
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      have h₂ := setIntegral_le_integral (s := block B) hg2
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₁) (by positivity))
        (Real.sqrt_le_sqrt h₂) (sqrt_nonneg _) (by positivity)
    · have hempty : block B = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hb)
      rw [hempty, Measure.restrict_empty, Measure.prod_zero, integral_zero_measure, norm_zero]
      positivity
  · have hempty : block A = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge ha)
    rw [hempty, Measure.restrict_empty, Measure.zero_prod, integral_zero_measure, norm_zero]
    positivity

end ShellData
end HyperbolicCorners.Fourier
