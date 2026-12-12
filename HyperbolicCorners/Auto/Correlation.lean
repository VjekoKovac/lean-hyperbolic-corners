module

public import HyperbolicCorners.Auto.Coefficient

/-!
# Shifted correlations and their energy

Section 4.4 of Bulj and Kovač. At a fixed shift the correlation has
an L¹ bound by the coefficient energy. Integrating its square over both
shifts gives the squared line energy by Plancherel and translation
invariance. We use `Auto.integral_norm_sq_fourier` from lean-dfr for
the integral form of Plancherel.
-/

@[expose] public section
noncomputable section
namespace HyperbolicCorners.Fourier.Coeff
open MeasureTheory Set FourierTransform
open scoped ENNReal

variable {m : ℝ} {c : ℝ → ℝ → ℂ} (h : Coeff c m)

private theorem bounded_integrable {α E : Type} [MeasureSpace α] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : α → E} {s : Set α} [IsFiniteMeasure (volume.restrict s)]
    (hm : Measurable f) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B)
    (hs : ∀ x, f x ≠ 0 → x ∈ s) : Integrable f := by
  have hi : IntegrableOn f s := Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hb)
  exact hi.integrable_of_forall_notMem_eq_zero fun x hx => by_contra (fun he => hx (hs x he))

private theorem bounded_square {α : Type} [MeasureSpace α]
    {f : α → ℂ} {s : Set α} [IsFiniteMeasure (volume.restrict s)]
    (hm : Measurable f) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B)
    (hs : ∀ x, f x ≠ 0 → x ∈ s) : Integrable (fun x => ‖f x‖^2) := by
  refine bounded_integrable (s := s) (hm.norm.pow_const 2) (B := B^2) ?_ ?_
  · intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb x) _
  · intro x hx
    exact hs x (by intro he; simp [he] at hx)

include h

theorem corr_measurable :
    Measurable (fun z : (ℝ × ℝ) × ℝ => corr c z.1.1 z.1.2 z.2) := by
  have h₁ : Measurable (fun w : ((ℝ × ℝ) × ℝ) × ℝ => c w.1.2 w.2) :=
    h.meas.comp (measurable_fst.snd.prodMk measurable_snd)
  have h₂ : Measurable (fun w : ((ℝ × ℝ) × ℝ) × ℝ => c (w.1.2-w.1.1.1) w.2) :=
    h.meas.comp ((measurable_fst.snd.sub measurable_fst.fst.fst).prodMk measurable_snd)
  have h₃ : Measurable (fun w : ((ℝ × ℝ) × ℝ) × ℝ => character (w.1.1.2*w.2)) :=
    continuous_character.measurable.comp (measurable_fst.fst.snd.mul measurable_snd)
  exact ((h₁.mul (continuous_star.measurable.comp h₂)).mul h₃).stronglyMeasurable.integral_prod_right'.measurable

theorem corr_meas (a b : ℝ) : Measurable (corr c a b) :=
  h.corr_measurable.comp (measurable_const (a := (a,b)) |>.prodMk measurable_id)

omit h in
theorem corr_support {a b ξ : ℝ} (hc : corr c a b ξ ≠ 0) :
    ∃ y, c ξ y ≠ 0 ∧ c (ξ-a) y ≠ 0 := by
  by_contra! hzero
  apply hc
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun y => ?_
  by_cases hy : c ξ y = 0
  · simp [hy]
  simp [hzero y hy]


private theorem fixed_y (y : ℝ) : Integrable (fun ξ => ‖c ξ y‖^2) := by
  obtain ⟨R, _, hR⟩ := h.box
  have hm : Measurable (fun ξ => c ξ y) :=
    h.meas.comp (measurable_id.prodMk measurable_const)
  exact bounded_square (s := Icc (-R) R) hm (fun ξ => h.bound ξ y)
    (fun ξ hξ => abs_le.mp (hR _ _ hξ).1)

private theorem fixed_freq (ξ : ℝ) : Integrable (fun y => ‖c ξ y‖^2) := by
  obtain ⟨R, _, hR⟩ := h.box
  have hm : Measurable (c ξ) := h.meas.comp (measurable_const.prodMk measurable_id)
  exact bounded_square (s := Icc (-R) R) hm (h.bound ξ)
    (fun y hy => abs_le.mp (hR _ _ hy).2)

private theorem full_square :
    Integrable (fun z : ℝ × ℝ => ‖c z.1 z.2‖^2) (volume.prod volume) := by
  obtain ⟨R, _, hR⟩ := h.box
  have ht := (isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))
  let _ : IsFiniteMeasure (volume.restrict (Icc (-R) R ×ˢ Icc (-R) R)) := isFiniteMeasure_restrict.mpr ht.measure_lt_top.ne
  exact bounded_square (s := Icc (-R) R ×ˢ Icc (-R) R) h.meas (fun z => h.bound z.1 z.2)
    (fun z hz => ⟨abs_le.mp (hR _ _ hz).1, abs_le.mp (hR _ _ hz).2⟩)

private theorem corr_bound (a b ξ : ℝ) :
    ‖corr c a b ξ‖ ≤ ((∫ y, ‖c ξ y‖^2) + (∫ y, ‖c (ξ-a) y‖^2)) / 2 := by
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_add (h.fixed_freq _) (h.fixed_freq _), ← integral_div]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (((h.fixed_freq _).add (h.fixed_freq _)).div_const _) (ae_of_all _ fun y => ?_)
  simp only [norm_mul, norm_character, norm_star, mul_one]
  nlinarith [sq_nonneg (‖c ξ y‖ - ‖c (ξ-a) y‖)]

theorem corr_integrable (a b : ℝ) : Integrable (corr c a b) := by
  have hi := h.full_square.integral_prod_left
  exact ((hi.add (hi.comp_sub_right a)).div_const 2).mono'
    (h.corr_meas a b).aestronglyMeasurable (ae_of_all _ (h.corr_bound a b))

/-- Uniform L¹ estimate, using the arithmetic-geometric mean inequality. -/
theorem corr_l1 (a b : ℝ) : (∫ ξ, ‖corr c a b ξ‖) ≤ m := by
  let w := fun ξ => ∫ y, ‖c ξ y‖^2
  have hi : Integrable w := h.full_square.integral_prod_left
  have he : (∫ ξ, w ξ) ≤ m := by
    unfold w
    rw [← integral_prod _ h.full_square, integral_prod_symm _ h.full_square]
    exact h.energy
  have h' := integral_mono (h.corr_integrable a b).norm
    ((hi.add (hi.comp_sub_right a)).div_const 2) (h.corr_bound a b)
  simp only [Pi.add_apply] at h'
  rw [integral_div, integral_add hi (hi.comp_sub_right a), integral_sub_right_eq_self w] at h'
  linarith

theorem corr_sq_integrable (a b : ℝ) : Integrable (fun ξ => ‖corr c a b ξ‖^2) := by
  obtain ⟨R, _, hR⟩ := h.box
  have hw (ξ : ℝ) : (∫ y, ‖c ξ y‖^2) ≤ volume.real (Icc (-R) R) * 16^2 := by
    have hz : ∀ y ∉ Icc (-R) R, ‖c ξ y‖^2 = 0 := by
      intro y hy
      have hy' : c ξ y = 0 := by_contra fun he => hy (abs_le.mp (hR _ _ he).2)
      simp [hy']
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz |>.symm]
    have h' := integral_mono ((h.fixed_freq ξ).integrableOn (s := Icc (-R) R)) (integrable_const ((16:ℝ)^2))
      (fun y => pow_le_pow_left₀ (norm_nonneg _) (h.bound ξ y) 2)
    rw [setIntegral_const, smul_eq_mul] at h'
    exact h'
  refine bounded_square (s := Icc (-R) R) (h.corr_meas a b)
    (B := volume.real (Icc (-R) R) * 16^2) ?_ ?_
  · intro ξ
    linarith [h.corr_bound a b ξ, hw ξ, hw (ξ-a)]
  · intro ξ hξ
    obtain ⟨y, hy, _⟩ := corr_support hξ
    exact abs_le.mp (hR ξ y hy).1

private theorem shifted_plancherel (a ξ : ℝ) :
    Integrable (fun b => ‖corr c a b ξ‖^2) ∧
    (∫ b, ‖corr c a b ξ‖^2) = ∫ y, ‖c ξ y‖^2 * ‖c (ξ-a) y‖^2 := by
  let g (y : ℝ) := c ξ y * star (c (ξ-a) y)
  have he (b : ℝ) : corr c a b ξ = 𝓕 g (-b) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    unfold corr
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [character, g]
    rw [Real.fourierChar_apply, smul_eq_mul, mul_comm _ (Complex.exp _)]
    rw [show (2 * Real.pi * (b * y)) = -2 * Real.pi * y * -b by ring]
  obtain ⟨R, _, hR⟩ := h.box
  have hm : Measurable g :=
    (h.meas.comp (measurable_const.prodMk measurable_id)).mul
      (continuous_star.measurable.comp (h.meas.comp (measurable_const.prodMk measurable_id)))
  have hb (y : ℝ) : ‖g y‖ ≤ 16 * 16 := by
    unfold g
    rw [norm_mul, norm_star]
    exact mul_le_mul (h.bound _ _) (h.bound _ _) (norm_nonneg _) (by norm_num)
  have hs (y : ℝ) (hy : g y ≠ 0) : y ∈ Icc (-R) R :=
    abs_le.mp (hR ξ y (by intro h'; simp [g, h'] at hy)).2
  have hi := bounded_integrable hm hb hs
  have h₂ := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
    (bounded_square hm hb hs)
  have hi' := Auto.memLp_two_fourier hi h₂
  have hint := (memLp_two_iff_integrable_sq_norm hi'.aestronglyMeasurable).mp hi'
  simp_rw [he]
  refine ⟨hint.comp_neg, ?_⟩
  rw [integral_neg_eq_self (fun b => ‖𝓕 g b‖^2) volume, Auto.integral_norm_sq_fourier hi h₂]
  simp only [g, norm_mul, norm_star, mul_pow]

/-- The nonnegative energy density is convenient for Tonelli prior to
establishing integrability on the entire shift plane. -/
private def en (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖z‖^2)

omit h in
private theorem measurable_en : Measurable en := (measurable_id.norm.pow_const 2).ennreal_ofReal

private theorem fixed_shift_integral (a : ℝ) :
    (∫⁻ b, ∫⁻ ξ, en (corr c a b ξ)) =
      ∫⁻ q : ℝ × ℝ, en (c q.1 q.2) * en (c (q.1-a) q.2) := by
  have hm : Measurable (Function.uncurry (fun b ξ => en (corr c a b ξ))) :=
    measurable_en.comp (h.corr_measurable.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have hm' : Measurable (fun q : ℝ × ℝ => en (c q.1 q.2) * en (c (q.1-a) q.2)) :=
    (measurable_en.comp h.meas).mul (measurable_en.comp
      (h.meas.comp ((measurable_fst.sub_const a).prodMk measurable_snd)))
  rw [lintegral_lintegral_swap hm.aemeasurable, Measure.volume_eq_prod,
    lintegral_prod _ hm'.aemeasurable]
  refine lintegral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only [en]
  obtain ⟨hb, he⟩ := h.shifted_plancherel a ξ
  rw [← ofReal_integral_eq_lintegral_ofReal hb (ae_of_all _ fun b => sq_nonneg _), he]
  have hi := (h.fixed_freq ξ).mul_bdd (h.fixed_freq (ξ-a)).aestronglyMeasurable
    (c := (16 : ℝ)^2) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (h.bound _ _) _)
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  simp only [ENNReal.ofReal_mul (sq_nonneg _)]

private theorem corr_total :
    (∫⁻ v : ℝ × ℝ, ∫⁻ ξ, en (corr c v.1 v.2 ξ)) ≤ ENNReal.ofReal (16*m) := by
  have hm : Measurable (fun v : ℝ × ℝ => ∫⁻ ξ, en (corr c v.1 v.2 ξ)) :=
    (measurable_en.comp h.corr_measurable).lintegral_prod_right'
  have hu : Measurable (Function.uncurry fun (a : ℝ) (q : ℝ × ℝ) =>
      en (c q.1 q.2) * en (c (q.1-a) q.2)) :=
    (measurable_en.comp (h.meas.comp measurable_snd)).mul
      (measurable_en.comp (h.meas.comp
        ((measurable_snd.fst.sub measurable_fst).prodMk measurable_snd.snd)))
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  simp_rw [h.fixed_shift_integral]
  rw [lintegral_lintegral_swap hu.aemeasurable]
  calc
    _ ≤ ∫⁻ q : ℝ × ℝ, ENNReal.ofReal 16 * en (c q.1 q.2) := by
      refine lintegral_mono fun q => ?_
      dsimp only
      rw [lintegral_const_mul' (en (c q.1 q.2)) _ (show en _ ≠ ⊤ from ENNReal.ofReal_ne_top),
        lintegral_sub_left_eq_self (fun ξ => en (c ξ q.2)), mul_comm]
      apply mul_le_mul_left
      unfold en
      rw [← ofReal_integral_eq_lintegral_ofReal (h.fixed_y _)
        (ae_of_all _ fun ξ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (h.slice _)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by norm_num)]
      apply mul_le_mul_right
      unfold en
      rw [Measure.volume_eq_prod, ← ofReal_integral_eq_lintegral_ofReal h.full_square
        (ae_of_all _ fun q => sq_nonneg _), integral_prod_symm _ h.full_square]
      exact ENNReal.ofReal_le_ofReal h.energy

/-- The full correlation energy is integrable, including at arbitrarily
large values of the modulation variable. -/
theorem corr_joint_sq_integrable :
    Integrable (fun z : (ℝ × ℝ) × ℝ => ‖corr c z.1.1 z.1.2 z.2‖^2) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (h.corr_measurable.norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _)).mp
  rw [Measure.volume_eq_prod, lintegral_prod _ (h.corr_measurable.norm.pow_const 2).ennreal_ofReal.aemeasurable]
  exact (h.corr_total.trans_lt ENNReal.ofReal_lt_top).ne

theorem corr_energy_integrable :
    Integrable (fun v : ℝ × ℝ => ∫ ξ, ‖corr c v.1 v.2 ξ‖^2) := by
  have hi := h.corr_joint_sq_integrable
  rw [Measure.volume_eq_prod] at hi
  exact hi.integral_prod_left

/-- Plancherel in the modulation variable, followed by integration in
the frequency difference and the original frequency. -/
theorem corr_l2 : (∫ v : ℝ × ℝ, ∫ ξ, ‖corr c v.1 v.2 ξ‖^2) ≤ 16*m := by
  have hi := h.corr_joint_sq_integrable
  rw [Measure.volume_eq_prod] at hi
  have hm : 0 ≤ m :=
    (integral_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _))).trans h.energy
  rw [← integral_prod _ hi, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
    lintegral_prod _ (h.corr_measurable.norm.pow_const 2).ennreal_ofReal.aemeasurable]
  exact h.corr_total

end HyperbolicCorners.Fourier.Coeff
