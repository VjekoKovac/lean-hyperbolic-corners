module

public import HyperbolicCorners.Auto.Coefficient

/-! # Frequency restrictions of the coefficient functions -/

@[expose] public section
noncomputable section

namespace HyperbolicCorners.Fourier
open Real Set MeasureTheory

def cut (S : Set ℝ) (c : ℝ → ℝ → ℂ) (ξ y : ℝ) : ℂ :=
  S.indicator (fun t => c t y) ξ

def trunc (N : ℝ) (c : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ := cut (Ioo (-N) N) c

def integrand (c d : ℝ → ℝ → ℂ) (p q : ℝ × ℝ) : ℂ :=
  multiplier q.1 q.2 * c q.1 p.2 * d q.2 p.1 * character (p.1*q.1 + p.2*q.2)

variable {c d : ℝ → ℝ → ℂ} {m : ℝ} {S : Set ℝ}

/-- Integrability of bounded measurable functions supported in a finite-measure set. -/
theorem integrable_supported {X E : Type} [MeasureSpace X] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : X → E} {s : Set X} {M : ℝ} (hf : Measurable f) (hs : volume s < ⊤)
    (hb : ∀ x, ‖f x‖ ≤ M) (h : ∀ x, f x ≠ 0 → x ∈ s) : Integrable f :=
  (integrableOn_iff_integrable_of_support_subset (show Function.support f ⊆ s from
    fun x => h x)).mp (IntegrableOn.of_bound hs hf.aestronglyMeasurable M
      (Filter.Eventually.of_forall hb))

theorem cut_ne {ξ y : ℝ} (h : cut S c ξ y ≠ 0) : ξ ∈ S ∧ c ξ y ≠ 0 := by
  by_cases hx : ξ ∈ S
  · rw [cut, indicator_of_mem hx] at h
    exact ⟨hx, h⟩
  · exact False.elim (h (indicator_of_notMem hx _))

theorem Coeff.meas_slice (hc : Coeff c m) (y : ℝ) : Measurable (fun ξ => c ξ y) :=
  hc.meas.comp (measurable_id.prodMk measurable_const)

theorem Coeff.integrable_slice (hc : Coeff c m) (y : ℝ) :
    Integrable (fun ξ => ‖c ξ y‖ ^ 2) := by
  obtain ⟨R,_,hR⟩ := hc.box
  apply integrable_supported ((hc.meas_slice y).norm.pow_const 2)
    ((isCompact_Icc (a := -R) (b := R)).measure_lt_top) (M := 16^2)
  · intro ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hc.bound ξ y) _
  · intro ξ h
    have hne : c ξ y ≠ 0 := by intro h'; simp [h'] at h
    exact abs_le.mp (hR ξ y hne).1

theorem Coeff.integrable_energy (hc : Coeff c m) :
    Integrable (fun y => ∫ ξ, ‖c ξ y‖ ^ 2) := by
  obtain ⟨R,_,hR⟩ := hc.box
  have h : Integrable (fun q : ℝ × ℝ => ‖c q.1 q.2‖ ^ 2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    apply integrable_supported (hc.meas.norm.pow_const 2) (M := 16^2)
      ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))).measure_lt_top
    · intro q
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hc.bound _ _) _
    · intro q h
      have hne : c q.1 q.2 ≠ 0 := by intro h'; simp [Function.uncurry, h'] at h
      exact ⟨abs_le.mp (hR _ _ hne).1, abs_le.mp (hR _ _ hne).2⟩
  exact h.integral_prod_right

theorem Coeff.cut (hc : Coeff c m) (hS : MeasurableSet S) :
    Coeff (Fourier.cut S c) m := by
  have hslice (y : ℝ) :
      (∫ ξ, ‖Fourier.cut S c ξ y‖ ^ 2) ≤ ∫ ξ, ‖c ξ y‖ ^ 2 := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (hc.integrable_slice y)
    exact Filter.Eventually.of_forall fun ξ => pow_le_pow_left₀ (norm_nonneg _)
      (norm_indicator_le_norm_self _ _) _
  refine ⟨?_, ?_, ?_, fun y => (hslice y).trans (hc.slice y), ?_⟩
  · have heq : Function.uncurry (Fourier.cut S c) =
        (Prod.fst ⁻¹' S).indicator (Function.uncurry c) := by
      ext ⟨ξ, y⟩
      by_cases h : ξ ∈ S <;> simp [Function.uncurry, Fourier.cut, h]
    rw [heq]
    exact hc.meas.indicator (hS.preimage measurable_fst)
  · exact fun ξ y => (norm_indicator_le_norm_self _ _).trans (hc.bound ξ y)
  · obtain ⟨R,hR,hbox⟩ := hc.box
    exact ⟨R,hR,fun ξ y h => hbox ξ y (cut_ne h).2⟩
  · apply le_trans _ hc.energy
    exact integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
      hc.integrable_energy (Filter.Eventually.of_forall hslice)

theorem Coeff.trunc (hc : Coeff c m) (N : ℝ) : Coeff (Fourier.trunc N c) m :=
  hc.cut measurableSet_Ioo

theorem measurable_integrand (hc : Coeff c m) (hd : Coeff d m) :
    Measurable (Function.uncurry (integrand c d)) := by
  have he : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      character (z.1.1 * z.2.1 + z.1.2 * z.2.2)) := by fun_prop
  exact (((multiplier_meas.comp measurable_snd).mul
    (hc.meas.comp (measurable_snd.fst.prodMk measurable_fst.snd))).mul
    (hd.meas.comp (measurable_snd.snd.prodMk measurable_fst.fst))).mul he

theorem bound_integrand (hc : Coeff c m) (hd : Coeff d m) (p q : ℝ × ℝ) :
    ‖integrand c d p q‖ ≤ 256 := by
  simp only [integrand, norm_mul, norm_character, mul_one]
  calc
    _ ≤ (1:ℝ) * 16 * 16 := by gcongr; exact multiplier_le_one _ _; exact hc.bound _ _; exact hd.bound _ _
    _ = 256 := by norm_num

theorem integrand_ne {p q : ℝ × ℝ} (h : integrand c d p q ≠ 0) :
    c q.1 p.2 ≠ 0 ∧ d q.2 p.1 ≠ 0 :=
  ⟨fun h' => h (by simp [integrand,h']), fun h' => h (by simp [integrand,h'])⟩

theorem integrand_support (hc : Coeff c m) (hd : Coeff d m) :
    ∃ B : Set (ℝ × ℝ), volume B < ⊤ ∧
      ∀ p q, integrand c d p q ≠ 0 → p ∈ B ∧ q ∈ B := by
  obtain ⟨R,_,hR⟩ := hc.box
  obtain ⟨T,_,hT⟩ := hd.box
  let L := max R T
  refine ⟨Icc (-L) L ×ˢ Icc (-L) L, (isCompact_Icc.prod isCompact_Icc).measure_lt_top, ?_⟩
  intro p q h
  obtain ⟨hc',hd'⟩ := integrand_ne h
  obtain ⟨h₁,h₂⟩ := hR _ _ hc'
  obtain ⟨h₃,h₄⟩ := hT _ _ hd'
  exact ⟨⟨abs_le.mp (h₄.trans (le_max_right _ _)), abs_le.mp (h₂.trans (le_max_left _ _))⟩,
    abs_le.mp (h₁.trans (le_max_left _ _)), abs_le.mp (h₃.trans (le_max_right _ _))⟩

private theorem measurable_section {F : (ℝ × ℝ) → (ℝ × ℝ) → ℂ}
    (h : Measurable (Function.uncurry F)) (p : ℝ × ℝ) : Measurable (F p) :=
  h.comp (show Measurable (Prod.mk p : (ℝ × ℝ) → _) from measurable_prodMk_left)

theorem integrable_integrand (hc : Coeff c m) (hd : Coeff d m) (p : ℝ × ℝ) :
    Integrable (integrand c d p) := by
  obtain ⟨_,hB,h⟩ := integrand_support hc hd
  have hm : Measurable (integrand c d p) :=
    measurable_section (measurable_integrand hc hd) p
  exact integrable_supported hm
    hB (bound_integrand hc hd p) (fun q hq => (h p q hq).2)

theorem measurable_piece (hc : Coeff c m) (hd : Coeff d m) : Measurable (piece c d) :=
  (measurable_integrand hc hd).stronglyMeasurable.integral_prod_right'.measurable

theorem bound_piece (hc : Coeff c m) (hd : Coeff d m) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p, ‖piece c d p‖ ≤ R := by
  obtain ⟨B,hB,h⟩ := integrand_support hc hd
  refine ⟨256 * volume.real B, by positivity, fun p => ?_⟩
  have he : (∫ q in B, integrand c d p q) = piece c d p :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by
      by_contra hn
      exact hq (h p q hn).2
  rw [← he]
  exact norm_setIntegral_le_of_norm_le_const hB (fun q _ => bound_integrand hc hd p q)

theorem piece_support (hc : Coeff c m) (hd : Coeff d m) :
    ∃ B : Set (ℝ × ℝ), volume B < ⊤ ∧ ∀ p, piece c d p ≠ 0 → p ∈ B := by
  obtain ⟨B,hB,h⟩ := integrand_support hc hd
  refine ⟨B,hB,fun p hp => ?_⟩
  by_contra hn
  have hg : integrand c d p = 0 := by
    ext q
    by_contra hq
    exact hn (h p q hq).1
  apply hp
  change (∫ q, integrand c d p q) = 0
  simp [hg]

theorem integrable_piece (hc : Coeff c m) (hd : Coeff d m) : Integrable (piece c d) := by
  obtain ⟨B,hB,h⟩ := piece_support hc hd
  obtain ⟨_,_,hb⟩ := bound_piece hc hd
  exact integrable_supported (measurable_piece hc hd) hB hb h

theorem integrable_piece_sq (hc : Coeff c m) (hd : Coeff d m) :
    Integrable (fun p => ‖piece c d p‖ ^ 2) := by
  obtain ⟨B,hB,h⟩ := piece_support hc hd
  obtain ⟨R,_,hb⟩ := bound_piece hc hd
  apply integrable_supported ((measurable_piece hc hd).norm.pow_const 2) hB (M := R^2)
  · intro p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb p) _
  · intro p hp
    exact h p (by intro h'; simp [h'] at hp)

end HyperbolicCorners.Fourier
