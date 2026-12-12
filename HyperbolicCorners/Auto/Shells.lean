module

public import HyperbolicCorners.Auto.Trunc
public import HyperbolicCorners.Auto.Nonstationary

/-!
# Frequency shells paired against a set of area at most m

Remove two same-sign squares from the outer frequency square, and also
from the inner one. Subtracting these remainders leaves only nonstationary
frequencies in the shell. The four removed squares are estimated by OnSign.
-/

@[expose] public section
noncomputable section

namespace HyperbolicCorners.Fourier
open Set MeasureTheory Real

variable {N R L m K : ℝ} {c d : ℝ → ℝ → ℂ} {U : Set (ℝ × ℝ)}

private theorem absolute_bound (hc : Coeff c m) (hd : Coeff d m) (p : ℝ × ℝ)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (f : ℝ × ℝ → ℂ)
    (hb : ∀ q, f q ≠ 0 → |q.1| ≤ R ∧ |q.2| ≤ R ∧
      ‖f q‖ ≤ L * ‖c q.1 p.2‖ * ‖d q.2 p.1‖) :
    ‖∫ q, f q‖ ≤ 32 * L * R := by
  let I := Icc (-R) R
  let A (q : ℝ × ℝ) := ‖c q.1 p.2‖ ^ 2
  let B (q : ℝ × ℝ) := ‖d q.2 p.1‖ ^ 2
  have hfin : volume (I ×ˢ I) < ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hA : Integrable A (volume.restrict (I ×ˢ I)) := by
    refine IntegrableOn.of_bound hfin
      (((hc.meas_slice p.2).comp measurable_fst).norm.pow_const 2).aestronglyMeasurable
      (16^2) (Filter.Eventually.of_forall fun q => ?_)
    dsimp [A]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hc.bound _ _) _
  have hB : Integrable B (volume.restrict (I ×ˢ I)) := by
    refine IntegrableOn.of_bound hfin
      (((hd.meas_slice p.1).comp measurable_snd).norm.pow_const 2).aestronglyMeasurable
      (16^2) (Filter.Eventually.of_forall fun q => ?_)
    dsimp [B]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hd.bound _ _) _
  have hi : (∫ _ in I, (1:ℝ)) = 2 * R := by
    rw [setIntegral_const, volume_real_Icc, smul_eq_mul, mul_one, max_eq_left (by linarith)]
    ring
  have h₁ : (∫ q in I ×ˢ I, A q) ≤ 16 * (2 * R) := by
    have he := setIntegral_prod_mul (μ := volume) (ν := volume)
      (fun ξ => ‖c ξ p.2‖^2) (fun _ => (1:ℝ)) I I
    simp only [← Measure.volume_eq_prod, mul_one, hi] at he
    rw [show (∫ q in I ×ˢ I, A q) = _ from he]
    exact mul_le_mul_of_nonneg_right ((setIntegral_le_integral (hc.integrable_slice _)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans (hc.slice p.2)) (by positivity)
  have h₂ : (∫ q in I ×ˢ I, B q) ≤ (2 * R) * 16 := by
    have he := setIntegral_prod_mul (μ := volume) (ν := volume)
      (fun _ => (1:ℝ)) (fun ξ => ‖d ξ p.1‖^2) I I
    simp only [← Measure.volume_eq_prod, one_mul, hi] at he
    rw [show (∫ q in I ×ˢ I, B q) = _ from he]
    exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral (hd.integrable_slice _)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans (hd.slice p.1)) (by positivity)
  have hs : ∀ q ∉ I ×ˢ I, f q = 0 := by
    intro q hq
    by_contra hn
    obtain ⟨hx,hy,_⟩ := hb q hn
    exact hq ⟨abs_le.mp hx, abs_le.mp hy⟩
  have hle (q : ℝ × ℝ) : ‖f q‖ ≤ L / 2 * (A q + B q) := by
    by_cases h : f q = 0
    · rw [h, norm_zero]
      dsimp [A,B]
      positivity
    apply (hb q h).2.2.trans
    unfold A B
    linarith only [mul_nonneg hL (sq_nonneg (‖c q.1 p.2‖ - ‖d q.2 p.1‖))]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ((hA.add hB).const_mul (L / 2)) (Filter.Eventually.of_forall hle)).trans
  simp only [integral_const_mul, Pi.add_apply, integral_add hA hB]
  linarith only [mul_le_mul_of_nonneg_left h₁ hL, mul_le_mul_of_nonneg_left h₂ hL]

private theorem cut_integrand (S : Set ℝ) (c d : ℝ → ℝ → ℂ) (p q : ℝ × ℝ) :
    integrand (cut S c) (cut S d) p q =
      (S ×ˢ S).indicator (integrand c d p) q := by
  by_cases hx : q.1 ∈ S <;> by_cases hy : q.2 ∈ S <;>
    simp [integrand, cut, hx, hy]

private theorem norm_integrand (c d : ℝ → ℝ → ℂ) (p q : ℝ × ℝ) :
    ‖integrand c d p q‖ = ‖multiplier q.1 q.2‖ * ‖c q.1 p.2‖ * ‖d q.2 p.1‖ := by
  simp [integrand]

/-- The subunit frequency square needs no oscillatory decay. -/
theorem low_bound (_hm : 0 ≤ m) (_hm' : m ≤ 256) (hc : Coeff c m) (hd : Coeff d m)
    (_hU : MeasurableSet U) (hf : volume U ≠ ⊤) (hv : volume.real U ≤ m) :
    ‖∫ p in U, piece (trunc 1 c) (trunc 1 d) p‖ ≤ 32 * m := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 32))
  apply norm_setIntegral_le_of_norm_le_const hf.lt_top
  intro p _
  have h := absolute_bound hc hd p (R := 1) (L := 1) zero_le_one zero_le_one
    (integrand (trunc 1 c) (trunc 1 d) p)
  rw [mul_one, mul_one] at h
  apply h
  intro q hq
  obtain ⟨hx,hy⟩ := integrand_ne hq
  have h₁ := (cut_ne hx).1
  have h₂ := (cut_ne hy).1
  refine ⟨(abs_lt.mpr h₁).le, (abs_lt.mpr h₂).le, ?_⟩
  rw [trunc, trunc, cut_integrand, indicator_of_mem (show q ∈ Ioo (-1) 1 ×ˢ Ioo (-1) 1 from ⟨h₁,h₂⟩), norm_integrand]
  gcongr
  exact multiplier_le_one _ _

/-- Pair an L² bound with the indicator of U using 2ab ≤ a²+b². -/
private theorem pair_square (hN : 1 ≤ N) (_hm : 0 ≤ m) (hc : Coeff c m) (hd : Coeff d m)
    (hf : volume U ≠ ⊤) (hv : volume.real U ≤ m)
    (hpiece : (∫ p, ‖piece c d p‖ ^ 2) ≤ K * N ^ (-1/32:ℝ) * m) :
    ‖∫ p in U, piece c d p‖ ≤ ((K+1)/2) * N ^ (-1/64:ℝ) * m := by
  let t := N ^ (-1/64:ℝ)
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have ht : 0 < t := by unfold t; positivity
  have ht' : N ^ (-1/32:ℝ) = t^2 := by
    unfold t
    rw [← Real.rpow_mul_natCast hN0.le]
    norm_num
  have hs := integrable_piece_sq hc hd
  have he := (setIntegral_le_integral (s := U) hs
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans hpiece
  rw [ht'] at he
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hf
  have hle (p : ℝ × ℝ) : 2 * t * ‖piece c d p‖ ≤ ‖piece c d p‖^2 + t^2 := by
    linarith only [sq_nonneg (t - ‖piece c d p‖)]
  have hi := integral_mono (((integrable_piece hc hd).norm.integrableOn (s := U)).const_mul (2*t))
    ((hs.integrableOn (s := U)).add (integrable_const (t^2))) hle
  simp only [Pi.add_apply, integral_const_mul, integral_add hs.integrableOn (integrable_const _),
    setIntegral_const, smul_eq_mul] at hi
  apply (norm_integral_le_integral_norm _).trans
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  change 2 * t * _ ≤ 2 * t * ((K+1)/2 * t * m)
  linarith only [hi, he, mul_le_mul_of_nonneg_right hv (sq_nonneg t)]

private def band (N R e : ℝ) : Set ℝ := Ioo (-R) R ∩ {ξ | N/8 ≤ e*ξ}

private theorem meas_band (N R e : ℝ) : MeasurableSet (band N R e) :=
  measurableSet_Ioo.inter (measurableSet_le measurable_const (measurable_id.const_mul _))

private theorem band_support {e : ℝ} (he : e = 1 ∨ e = -1) (hR : R ≤ 2*N)
    {ξ y : ℝ} (hne : cut (band N R e) c ξ y ≠ 0) : e*ξ ∈ Icc (N/8) (2*N) := by
  obtain ⟨⟨hl,hu⟩,h⟩ := (cut_ne hne).1
  refine ⟨h, ?_⟩
  rcases he with rfl | rfl <;> linarith

private def outside (N : ℝ) (q : ℝ × ℝ) : Prop :=
  ¬(N/8 ≤ q.1 ∧ N/8 ≤ q.2) ∧ ¬(N/8 ≤ -q.1 ∧ N/8 ≤ -q.2)

private theorem outside_spec {q : ℝ × ℝ} (hq : outside N q) :
    q.1 * q.2 ≤ 0 ∨ |q.1| ≤ N/8 ∨ |q.2| ≤ N/8 := by
  by_contra! h
  obtain ⟨hp,hx,hy⟩ := h
  rcases mul_pos_iff.mp hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [abs_of_pos h₁] at hx
    rw [abs_of_pos h₂] at hy
    exact hq.1 ⟨hx.le,hy.le⟩
  · rw [abs_of_neg h₁] at hx
    rw [abs_of_neg h₂] at hy
    exact hq.2 ⟨hx.le,hy.le⟩

private def offPart (N R : ℝ) (c d : ℝ → ℝ → ℂ) (p q : ℝ × ℝ) : ℂ :=
  integrand (trunc R c) (trunc R d) p q -
  (integrand (cut (band N R 1) c) (cut (band N R 1) d) p q +
    integrand (cut (band N R (-1)) c) (cut (band N R (-1)) d) p q)

private theorem off_eq (hN : 0 < N) (R : ℝ) (c d : ℝ → ℝ → ℂ) (p q : ℝ × ℝ) :
    offPart N R c d p q =
      {w : ℝ × ℝ | max |w.1| |w.2| < R ∧ outside N w}.indicator (integrand c d p) q := by
  classical
  have he (e) : q ∈ band N R e ×ˢ band N R e ↔
      max |q.1| |q.2| < R ∧ (N/8 ≤ e*q.1 ∧ N/8 ≤ e*q.2) := by
    simp only [band, mem_prod, mem_inter_iff, mem_ofPred, mem_Ioo, max_lt_iff, abs_lt]
    tauto
  have hf : q ∈ Ioo (-R) R ×ˢ Ioo (-R) R ↔ max |q.1| |q.2| < R := by
    simp only [mem_prod, mem_Ioo, max_lt_iff, abs_lt]
  simp only [offPart, trunc, cut_integrand, indicator, mem_ofPred, he, hf, outside,
    one_mul, neg_one_mul]
  by_cases h : max |q.1| |q.2| < R
  · by_cases hp : N/8 ≤ q.1 ∧ N/8 ≤ q.2
    · have hn : ¬ (N/8 ≤ -q.1 ∧ N/8 ≤ -q.2) := by
        intro hn
        linarith [hp.1,hn.1]
      simp [h, hp, hn]
    · by_cases hn : N/8 ≤ -q.1 ∧ N/8 ≤ -q.2 <;> simp [h,hp,hn]
  · simp [h]

private theorem off_bound (hN : 1 ≤ N) (hc : Coeff c m) (hd : Coeff d m) (p : ℝ × ℝ) :
    ‖∫ q, offPart N (2*N) c d p q - offPart N N c d p q‖ ≤
      (64 * 10^16) * N ^ (-1/64:ℝ) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  apply le_trans (absolute_bound hc hd p (R := 2*N) (L := 10^16 / N^2)
    (by positivity) (by positivity) _ ?_)
  · calc
      _ = 64 * 10^16 * N ^ (-1:ℝ) := by rw [Real.rpow_neg_one]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)) (by positivity)
  intro q hq
  rw [off_eq hN0, off_eq hN0] at hq ⊢
  have hout : max |q.1| |q.2| < 2 * N ∧ outside N q := by
    by_contra ho
    have hi : ¬(max |q.1| |q.2| < N ∧ outside N q) := fun hi =>
      ho ⟨by linarith [hi.1],hi.2⟩
    apply hq
    rw [indicator_of_notMem (show q ∉ {w : ℝ × ℝ | max |w.1| |w.2| < 2 * N ∧ outside N w} from ho),
      indicator_of_notMem (show q ∉ {w : ℝ × ℝ | max |w.1| |w.2| < N ∧ outside N w} from hi), sub_zero]
  have hin : ¬(max |q.1| |q.2| < N ∧ outside N q) := by
    intro hi
    apply hq
    rw [indicator_of_mem (show q ∈ {w : ℝ × ℝ | max |w.1| |w.2| < 2 * N ∧ outside N w} from hout),
      indicator_of_mem (show q ∈ {w : ℝ × ℝ | max |w.1| |w.2| < N ∧ outside N w} from hi), sub_self]
  have hl : N ≤ max |q.1| |q.2| := le_of_not_gt fun h => hin ⟨h,hout.2⟩
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hout.1
  refine ⟨h₁.le,h₂.le,?_⟩
  rw [indicator_of_mem (show q ∈ {w : ℝ × ℝ | max |w.1| |w.2| < 2 * N ∧ outside N w} from hout),
    indicator_of_notMem (show q ∉ {w : ℝ × ℝ | max |w.1| |w.2| < N ∧ outside N w} from hin),
    sub_zero, norm_integrand]
  gcongr
  exact nonstationary hN0 hl hout.1.le (outside_spec hout.2)

private def bothSigns (N R : ℝ) (c d : ℝ → ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  piece (cut (band N R 1) c) (cut (band N R 1) d) p +
    piece (cut (band N R (-1)) c) (cut (band N R (-1)) d) p

private theorem both_integrable (hc : Coeff c m) (hd : Coeff d m) (N R : ℝ) :
    Integrable (bothSigns N R c d) :=
  (integrable_piece (hc.cut (meas_band _ _ _)) (hd.cut (meas_band _ _ _))).add
    (integrable_piece (hc.cut (meas_band _ _ _)) (hd.cut (meas_band _ _ _)))

private theorem off_integrable (hc : Coeff c m) (hd : Coeff d m) (N R : ℝ) (p : ℝ × ℝ) :
    Integrable (offPart N R c d p) :=
  (integrable_integrand (hc.trunc R) (hd.trunc R) p).sub
    ((integrable_integrand (hc.cut (meas_band _ _ _)) (hd.cut (meas_band _ _ _)) p).add
      (integrable_integrand (hc.cut (meas_band _ _ _)) (hd.cut (meas_band _ _ _)) p))

private theorem off_piece (hc : Coeff c m) (hd : Coeff d m) (N R : ℝ) (p : ℝ × ℝ) :
    (∫ q, offPart N R c d p q) = piece (trunc R c) (trunc R d) p - bothSigns N R c d p := by
  have h₁ := integrable_integrand (hc.cut (meas_band N R 1)) (hd.cut (meas_band N R 1)) p
  have h₂ := integrable_integrand (hc.cut (meas_band N R (-1))) (hd.cut (meas_band N R (-1))) p
  have hplus : Integrable (fun q =>
      integrand (cut (band N R 1) c) (cut (band N R 1) d) p q +
      integrand (cut (band N R (-1)) c) (cut (band N R (-1)) d) p q) := h₁.add h₂
  unfold offPart
  rw [integral_sub (integrable_integrand (hc.trunc R) (hd.trunc R) p) hplus, integral_add h₁ h₂]
  rfl

private theorem nonstationary_pair (hN : 1 ≤ N) (hc : Coeff c m) (hd : Coeff d m)
    (hf : volume U ≠ ⊤) (hv : volume.real U ≤ m) :
    ‖((∫ p in U, piece (trunc (2*N) c) (trunc (2*N) d) p) -
        (∫ p in U, bothSigns N (2*N) c d p)) -
      ((∫ p in U, piece (trunc N c) (trunc N d) p) -
        (∫ p in U, bothSigns N N c d p))‖ ≤ (64 * 10^16) * N ^ (-1/64:ℝ) * m := by
  have hT (R : ℝ) := (integrable_piece (hc.trunc R) (hd.trunc R)).integrableOn (s := U)
  have hB (R : ℝ) := (both_integrable hc hd N R).integrableOn (s := U)
  have hD (R : ℝ) : Integrable (fun p =>
      piece (trunc R c) (trunc R d) p - bothSigns N R c d p) (volume.restrict U) :=
    (hT R).sub (hB R)
  rw [← integral_sub (hT (2*N)) (hB (2*N)), ← integral_sub (hT N) (hB N),
    ← integral_sub (hD (2*N)) (hD N)]
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (by positivity))
  apply norm_setIntegral_le_of_norm_le_const hf.lt_top
  intro p _
  have ho := off_bound hN hc hd p
  rw [integral_sub (off_integrable hc hd N (2*N) p) (off_integrable hc hd N N p),
    off_piece hc hd, off_piece hc hd] at ho
  exact ho

/-- Pair the entire shell N ≤ max(|ξ|,|ν|) < 2N against U. The definition
as a difference makes the boundary convention and the dyadic telescope exact. -/
theorem shell_bound (h : OnSign) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N m : ℝ} {c d : ℝ → ℝ → ℂ} {U : Set (ℝ × ℝ)},
    1 ≤ N → 0 ≤ m → m ≤ 256 → Coeff c m → Coeff d m → MeasurableSet U →
    volume U ≠ ⊤ → volume.real U ≤ m →
    ‖(∫ p in U, piece (trunc (2*N) c) (trunc (2*N) d) p) -
      (∫ p in U, piece (trunc N c) (trunc N d) p)‖ ≤ K * N ^ (-1/64:ℝ) * m := by
  obtain ⟨K,hK,hsign⟩ := h
  refine ⟨64 * 10^16 + 2 * (K+1), by positivity, ?_⟩
  intro N m c d U hN hm hm' hc hd _ hf hv
  have hside (R e : ℝ) (hR : R ≤ 2*N) (he : e = 1 ∨ e = -1) :
      ‖∫ p in U, piece (cut (band N R e) c) (cut (band N R e) d) p‖ ≤
        ((K+1)/2) * N ^ (-1/64:ℝ) * m := by
    have hc' := hc.cut (meas_band N R e)
    have hd' := hd.cut (meas_band N R e)
    exact pair_square hN hm hc' hd' hf hv (hsign hN hm hm' he hc' hd'
      (fun _ _ h => band_support he hR h) (fun _ _ h => band_support he hR h))
  have hboth (R : ℝ) (hR : R ≤ 2*N) :
      ‖∫ p in U, bothSigns N R c d p‖ ≤ (K+1) * N ^ (-1/64:ℝ) * m := by
    unfold bothSigns
    rw [integral_add
      (integrable_piece (hc.cut (meas_band N R 1)) (hd.cut (meas_band N R 1))).integrableOn
      (integrable_piece (hc.cut (meas_band N R (-1))) (hd.cut (meas_band N R (-1)))).integrableOn]
    apply (norm_add_le ..).trans
    apply (add_le_add (hside R 1 hR (.inl rfl)) (hside R (-1) hR (.inr rfl))).trans
    exact le_of_eq (by ring)
  have hcombine (a b x y : ℂ) : ‖a-b‖ ≤ ‖(a-x)-(b-y)‖ + (‖x‖+‖y‖) := by
    calc
      _ = ‖((a-x)-(b-y)) + (x-y)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le ..).trans (add_le_add le_rfl (norm_sub_le ..))
  apply le_trans _ (show (64 * 10^16) * N ^ (-1/64:ℝ) * m +
      ((K+1) * N ^ (-1/64:ℝ) * m + (K+1) * N ^ (-1/64:ℝ) * m) ≤ _ from le_of_eq (by ring))
  exact (hcombine _ _ _ _).trans (add_le_add (nonstationary_pair hN hc hd hf hv)
    (add_le_add (hboth (2*N) le_rfl) (hboth N (by linarith))))

end HyperbolicCorners.Fourier
