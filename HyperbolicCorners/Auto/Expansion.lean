module

public import HyperbolicCorners.Auto.Trunc
public import Mathlib.Tactic.LinearCombination
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Squaring a rectangular contribution

Write p = (x,y) for the spatial point, q = (ξ,ν) for the first frequency
and v = (a,b) for the difference between the two frequencies.
All three pairs of variables have bounded support. This permits the use
of Fubini after changing the second frequency to q − v.
-/

@[expose] public section

noncomputable section

namespace HyperbolicCorners.Fourier
open Set MeasureTheory

private abbrev Pair := ℝ × ℝ

variable {m : ℝ} {c d : ℝ → ℝ → ℂ}

/-- The second factor is evaluated at q − v. -/
private def doubled (c d : ℝ → ℝ → ℂ) (p : Pair) (z : Pair × Pair) : ℂ :=
  integrand c d p z.2 * star (integrand c d p (z.2 - z.1))

private theorem meas_double {F : Pair → Pair → ℂ} (hm : Measurable (Function.uncurry F)) :
    Measurable (fun z : Pair × Pair × Pair => F z.1 z.2.2 * star (F z.1 (z.2.2-z.2.1))) := by
  exact (hm.comp (measurable_fst.prodMk measurable_snd.snd)).mul
    (continuous_star.measurable.comp
      (hm.comp (measurable_fst.prodMk (measurable_snd.snd.sub measurable_snd.fst))))

private theorem doubled_meas (hc : Coeff c m) (hd : Coeff d m) :
    Measurable (Function.uncurry (doubled c d)) :=
  meas_double (measurable_integrand hc hd)

private theorem doubled_int (hc : Coeff c m) (hd : Coeff d m) :
    Integrable (Function.uncurry (doubled c d))
      ((volume : Measure Pair).prod ((volume : Measure Pair).prod volume)) := by
  obtain ⟨R,_,hr⟩ := hc.box
  obtain ⟨T,_,ht⟩ := hd.box
  let L := max R T
  let U := Icc (-L) L ×ˢ Icc (-L) L
  let V := Icc (-(2*L)) (2*L) ×ˢ Icc (-(2*L)) (2*L)
  have hu : IsCompact U := isCompact_Icc.prod isCompact_Icc
  have hv : IsCompact V := isCompact_Icc.prod isCompact_Icc
  rw [← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
  refine integrable_supported (doubled_meas hc hd)
    (hu.prod (hv.prod hu)).measure_lt_top (M := 256 * 256) ?_ ?_
  · rintro ⟨p,v,q⟩
    change ‖integrand c d p q * star (integrand c d p (q-v))‖ ≤ _
    rw [norm_mul, norm_star]
    exact mul_le_mul (bound_integrand hc hd p q) (bound_integrand hc hd p (q-v))
      (norm_nonneg _) (by norm_num)
  · rintro ⟨p,v,q⟩ hn
    have hq : integrand c d p q ≠ 0 := left_ne_zero_of_mul hn
    have hqv : integrand c d p (q-v) ≠ 0 := by
      intro he
      apply hn
      simp [Function.uncurry, doubled, he]
    obtain ⟨h₁,h₂⟩ := integrand_ne hq
    obtain ⟨h₃,h₄⟩ := integrand_ne hqv
    have h₅ : |q.1| ≤ L := (hr _ _ h₁).1.trans (le_max_left _ _)
    have h₆ : |q.2| ≤ L := (ht _ _ h₂).1.trans (le_max_right _ _)
    have h₇ : |q.1-v.1| ≤ L := (hr _ _ h₃).1.trans (le_max_left _ _)
    have h₈ : |q.2-v.2| ≤ L := (ht _ _ h₄).1.trans (le_max_right _ _)
    have hsub {r s : ℝ} (h : |r| ≤ L) (h' : |r-s| ≤ L) : s ∈ Icc (-(2*L)) (2*L) := by
      apply abs_le.mp
      calc
        _ = |r-(r-s)| := by rw [sub_sub_cancel]
        _ ≤ |r| + |r-s| := abs_sub _ _
        _ ≤ _ := by linarith
    exact ⟨⟨abs_le.mp ((ht _ _ h₂).2.trans (le_max_right _ _)),
      abs_le.mp ((hr _ _ h₁).2.trans (le_max_left _ _))⟩,
      ⟨hsub h₅ h₇, hsub h₆ h₈⟩,abs_le.mp h₅,abs_le.mp h₆⟩

/-- At fixed p the substitution in the second frequency is an affine reflection. -/
private theorem doubled_at (p : Pair) (hi : Integrable (doubled c d p)
    ((volume : Measure Pair).prod volume)) :
    (↑(‖piece c d p‖^2) : ℂ) = ∫ z, doubled c d p z ∂(volume.prod volume) := by
  let : (volume : Measure Pair).IsAddHaarMeasure := by
    unfold Pair
    rw [Measure.volume_eq_prod]
    infer_instance
  let u := integrand c d p
  have hinner (q : Pair) : (∫ v, doubled c d p (v,q)) = u q * star (∫ w, u w) := by
    change (∫ v, u q * star (u (q-v))) = _
    rw [integral_const_mul, integral_sub_left_eq_self (fun w => star (u w)) volume q]
    simp only [Complex.star_def, integral_conj]
  rw [integral_prod_symm _ hi]
  simp_rw [hinner]
  rw [integral_mul_const, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rfl

/-- The spatial oscillations in a product and its conjugate leave only the
difference frequency. Each remaining one-dimensional integral is a correlation. -/
private theorem doubled_space (c d : ℝ → ℝ → ℂ) (v q : Pair) :
    (∫ p, doubled c d p (v,q)) =
      (multiplier q.1 q.2 * star (multiplier (q.1-v.1) (q.2-v.2))) *
        corr c v.1 v.2 q.1 * corr d v.2 v.1 q.2 := by
  let K := multiplier q.1 q.2 * star (multiplier (q.1-v.1) (q.2-v.2))
  let C := fun y => c q.1 y * star (c (q.1-v.1) y) * character (v.2*y)
  let D := fun x => d q.2 x * star (d (q.2-v.2) x) * character (v.1*x)
  have he (p : Pair) : doubled c d p (v,q) = K * (D p.1 * C p.2) := by
    have hchar : character (p.1*q.1 + p.2*q.2) *
        star (character (p.1*(q.1-v.1) + p.2*(q.2-v.2))) =
        character (v.1*p.1) * character (v.2*p.2) := by
      rw [← character_sub, ← character_add]
      congr 1
      ring
    simp only [doubled, integrand, Prod.fst_sub, Prod.snd_sub, star_mul, K, C, D]
    linear_combination K * c q.1 p.2 * d q.2 p.1 * star (c (q.1-v.1) p.2) *
      star (d (q.2-v.2) p.1) * hchar
  simp_rw [he]
  rw [Measure.volume_eq_prod, integral_const_mul, integral_prod_mul]
  change K * (corr d v.2 v.1 q.2 * corr c v.1 v.2 q.1) =
    K * corr c v.1 v.2 q.1 * corr d v.2 v.1 q.2
  ring

/-- The change of variables from the square of a piece to the integral
over frequency differences, including integrability of the resulting function. -/
theorem expansion : Expansion := by
  intro m c d hc hd
  have hi := doubled_int hc hd
  have hq := hi.integral_prod_right
  change Integrable (fun z : Pair × Pair => ∫ p, doubled c d p z) (volume.prod volume) at hq
  have hs : (fun v => ∫ q, ∫ p, doubled c d p (v,q)) = shifted c d := by
    funext v
    exact integral_congr_ae (Filter.Eventually.of_forall fun q => doubled_space c d v q)
  constructor
  · rw [← hs]
    exact hq.integral_prod_left
  · rw [← integral_complex_ofReal, ← hs, ← integral_prod _ hq, ← integral_integral_swap hi]
    apply integral_congr_ae
    filter_upwards [hi.prod_right_ae] with p h
    exact doubled_at p h

end HyperbolicCorners.Fourier
