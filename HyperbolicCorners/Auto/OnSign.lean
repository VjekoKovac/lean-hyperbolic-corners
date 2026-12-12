module

public import HyperbolicCorners.Auto.Correlation
public import HyperbolicCorners.Auto.ShiftBound

/-!
# Small and large frequency differences

For a same-sign rectangle the small shifts occupy a square of area
`4 N^(1/2)`. On larger shifts the rescaled operator estimate yields
`N^(-1/32)` after canceling the normalization factor `N`. The two
correlation energies are integrable, so their arithmetic mean controls
the product of the square roots.
-/

@[expose] public section
noncomputable section
namespace HyperbolicCorners.Fourier
open MeasureTheory Set Real

variable {N m e A B : ℝ} {c d : ℝ → ℝ → ℂ}

private def localized (N e : ℝ) (c : ℝ → ℝ → ℂ) : Prop :=
  ∀ ξ y, c ξ y ≠ 0 → e*ξ ∈ Icc (N/8) (2*N)

private theorem located (h : localized N e c) (a b : ℝ) :
    ∀ x, corr c a b x ≠ 0 → e*x ∈ Icc (N/8) (2*N) ∧ e*(x-a) ∈ Icc (N/8) (2*N) := by
  intro x hx
  obtain ⟨y, hy, hy'⟩ := Coeff.corr_support hx
  exact ⟨h x y hy, h (x-a) y hy'⟩

private theorem small_shift (hN : 1 ≤ N) (hm : 0 ≤ m) (hA : 0 < A)
    (hc : Coeff c m) (hd : Coeff d m) (h₁ : localized N e c) (h₂ : localized N e d)
    (hs : ∀ {ξ ν : ℝ}, e * ξ ∈ Icc (N/8) (2*N) → e * ν ∈ Icc (N/8) (2*N) →
      ‖multiplier ξ ν‖ ≤ A / √N) (v : ℝ × ℝ) :
    ‖shifted c d v‖ ≤ (A^2 / N) * m^2 := by
  have hn : 0 < N := by linarith
  let f (ξ : ℝ) := ‖corr c v.1 v.2 ξ‖
  let g (ν : ℝ) := ‖corr d v.2 v.1 ν‖
  have hf : Integrable f := (hc.corr_integrable _ _).norm
  have hg : Integrable g := (hd.corr_integrable _ _).norm
  unfold shifted
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ q : ℝ × ℝ, A^2 / N * (f q.1 * g q.2) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        ((hf.mul_prod hg).const_mul _) (ae_of_all _ fun q => ?_)
      dsimp only [f,g]
      by_cases h : corr c v.1 v.2 q.1 = 0
      · simp [h]
      by_cases h' : corr d v.2 v.1 q.2 = 0
      · simp [h']
      obtain ⟨hx,hx'⟩ := located h₁ _ _ _ h
      obtain ⟨hy,hy'⟩ := located h₂ _ _ _ h'
      simp only [norm_mul, norm_star]
      rw [mul_assoc (‖multiplier _ _‖ * ‖multiplier _ _‖)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      apply (mul_le_mul (hs hx hy) (hs hx' hy') (norm_nonneg _) (by positivity)).trans_eq
      rw [← sq, div_pow, Real.sq_sqrt hn.le]
    _ ≤ _ := by
      rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul, sq m]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hc.corr_l1 _ _) (hd.corr_l1 _ _) (integral_nonneg (fun _ => norm_nonneg _)) hm)
        (by positivity)

private def energyAt (c : ℝ → ℝ → ℂ) (v : ℝ × ℝ) :=
  ∫ ξ, ‖corr c v.1 v.2 ξ‖^2

private theorem energyAt_nonneg (c : ℝ → ℝ → ℂ) (v : ℝ × ℝ) : 0 ≤ energyAt c v :=
  integral_nonneg (fun _ => sq_nonneg _)

private theorem large_shift {v : ℝ × ℝ} (hN : 1 ≤ N) (hB : 0 < B)
    (hv : N ^ (1/4:ℝ) ≤ |v.1| + |v.2|)
    (hl : ‖∫ p : ℝ × ℝ, ((N:ℂ) * multiplier p.1 p.2 *
        star (multiplier (p.1-v.1) (p.2-v.2))) * corr c v.1 v.2 p.1 * corr d v.2 v.1 p.2‖ ≤
      B * N * (|v.1|+|v.2|)^(-1/8:ℝ) * √(energyAt c v) * √(energyAt d v.swap)) :
    ‖shifted c d v‖ ≤ B * N^(-1/32:ℝ) * (energyAt c v + energyAt d v.swap) := by
  have hn : 0 < N := by linarith
  have he : (N : ℂ) * shifted c d v = ∫ p : ℝ × ℝ, ((N:ℂ) * multiplier p.1 p.2 *
        star (multiplier (p.1-v.1) (p.2-v.2))) * corr c v.1 v.2 p.1 * corr d v.2 v.1 p.2 := by
    unfold shifted
    rw [← integral_const_mul]
    simp only [mul_assoc]
  have hp : (|v.1|+|v.2|)^(-1/8:ℝ) ≤ N^(-1/32:ℝ) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hv (by norm_num : (-1/8:ℝ) ≤ 0)).trans_eq ?_
    rw [← Real.rpow_mul hn.le]
    norm_num
  have hw : √(energyAt c v) * √(energyAt d v.swap) ≤ energyAt c v + energyAt d v.swap := by
    nlinarith [Real.sq_sqrt (energyAt_nonneg c v), Real.sq_sqrt (energyAt_nonneg d v.swap),
      sq_nonneg (√(energyAt c v) - √(energyAt d v.swap)), energyAt_nonneg c v,
      energyAt_nonneg d v.swap]
  rw [← he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn] at hl
  apply le_of_mul_le_mul_left _ hn
  apply hl.trans
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hp hB.le) hw (by positivity) (by positivity)) hn.le
  convert h using 1
  ring

private def shiftSquare (N : ℝ) : Set (ℝ × ℝ) :=
  Icc (-(N^(1/4:ℝ))) (N^(1/4:ℝ)) ×ˢ Icc (-(N^(1/4:ℝ))) (N^(1/4:ℝ))

private theorem shiftSquare_meas (N : ℝ) : MeasurableSet (shiftSquare N) :=
  measurableSet_Icc.prod measurableSet_Icc

private theorem shiftSquare_mass (hN : 1 ≤ N) (hm : 0 ≤ m) (hm' : m ≤ 256) (A : ℝ) :
    (∫ v, (shiftSquare N).indicator (fun _ => (A^2 / N) * m^2) v) ≤
      1024 * A^2 * N^(-1/32:ℝ) * m := by
  have hn : 0 < N := by linarith
  have he : (N^(1/4:ℝ))^2 / N = N^(-1/2:ℝ) := by
    rw [← Real.rpow_mul_natCast hn.le]
    rw [show (1/4:ℝ) * ↑(2:ℕ) = 1/2 by norm_num]
    rw [show (-1/2:ℝ) = 1/2 - 1 by norm_num, Real.rpow_sub hn, Real.rpow_one]
  rw [integral_indicator_const _ (shiftSquare_meas _), smul_eq_mul, shiftSquare,
    Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc,
    max_eq_left (by linarith [Real.rpow_pos_of_pos hn (1/4:ℝ)])]
  calc
    _ = 4*A^2 * ((N^(1/4:ℝ))^2 / N) * (m*m) := by ring
    _ ≤ 4*A^2 * N^(-1/32:ℝ) * (256*m) := by
      rw [he]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by norm_num))
          (by positivity)) (mul_le_mul_of_nonneg_right hm' hm) (by positivity) (by positivity)
    _ = _ := by ring

/-- Apply the small-shift multiplier estimate and the large-shift operator
estimate to the exact frequency-difference expansion. -/
theorem onSign_of_shift (hs : SmallShiftBound) (hl : ShiftBound) (hexp : Expansion) : OnSign := by
  obtain ⟨A, hA, hs⟩ := hs
  obtain ⟨B, hB, hl⟩ := hl
  refine ⟨1024*A^2 + 32*B, by positivity, ?_⟩
  intro N m e c d hN hm hm' he hc hd h₁ h₂
  have hn : 0 < N := by linarith
  have hpos : 1 ≤ N^(1/4:ℝ) := Real.one_le_rpow hN (by norm_num)
  let small := (shiftSquare N).indicator (fun _ => (A^2 / N) * m^2)
  let large (v : ℝ × ℝ) := B * N^(-1/32:ℝ) * (energyAt c v + energyAt d v.swap)
  have hsmall : Integrable small :=
    (integrable_indicator_iff (shiftSquare_meas _)).mpr
      (integrableOn_const (C := (A^2/N)*m^2) (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
  have hc' : Integrable (energyAt c) := hc.corr_energy_integrable
  have hd' : Integrable (fun v : ℝ × ℝ => energyAt d v.swap) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hd.corr_energy_integrable
  have hlarge : Integrable large := (hc'.add hd').const_mul _
  have bound (v : ℝ × ℝ) : ‖shifted c d v‖ ≤ small v + large v := by
    by_cases h : v ∈ shiftSquare N
    · have h₀ : 0 ≤ large v := mul_nonneg (by positivity)
        (add_nonneg (energyAt_nonneg _ _) (energyAt_nonneg _ _))
      unfold small
      rw [indicator_of_mem h]
      exact (small_shift hN hm hA hc hd h₁ h₂ (hs hN he) v).trans (le_add_of_nonneg_right h₀)
    · have hv : N^(1/4:ℝ) ≤ |v.1| + |v.2| := by
        by_contra! h'
        apply h
        exact ⟨abs_le.mp (by linarith [abs_nonneg v.2]), abs_le.mp (by linarith [abs_nonneg v.1])⟩
      unfold small
      rw [indicator_of_notMem h, zero_add]
      exact large_shift hN hB hv
        (hl hN (hpos.trans hv) he (hc.corr_meas _ _) (hd.corr_meas _ _)
          (hc.corr_sq_integrable _ _) (hd.corr_sq_integrable _ _)
          (ae_of_all _ (located h₁ _ _)) (ae_of_all _ (located h₂ _ _)))
  have hbig : (∫ v, large v) ≤ 32*B * N^(-1/32:ℝ) * m := by
    unfold large
    rw [integral_const_mul, integral_add hc' hd', Measure.volume_eq_prod, integral_prod_swap]
    have h₀ : (∫ v, energyAt c v) + (∫ v, energyAt d v) ≤ 32*m := by
      unfold energyAt
      linarith [hc.corr_l2, hd.corr_l2]
    exact (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ B * N^(-1/32:ℝ))).trans_eq
      (by ring)
  obtain ⟨hI, heq⟩ := hexp hc hd
  calc
    _ = ‖∫ v, shifted c d v‖ := by
      rw [← heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg
        (fun _ => sq_nonneg _))]
    _ ≤ ∫ v, small v + large v :=
      (norm_integral_le_integral_norm _).trans (integral_mono hI.norm (hsmall.add hlarge) bound)
    _ ≤ _ := by
      rw [integral_add hsmall hlarge]
      exact (add_le_add (shiftSquare_mass hN hm hm' A) hbig).trans_eq (by ring)

end HyperbolicCorners.Fourier
