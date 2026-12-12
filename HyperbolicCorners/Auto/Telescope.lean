module

public import HyperbolicCorners.Auto.Difference
public import HyperbolicCorners.Auto.Dyadic

/-! # Summing the smoothing error
The two weight functions are the transforms of two tents, with the finer
mesh chosen by compactness. All bounds below hold for every finite cutoff.
-/

@[expose] public section
noncomputable section
namespace HyperbolicCorners.Fourier
open Set MeasureTheory Smoothing Finset

private theorem close_bound {w v : ℝ → ℂ} {ε N : ℝ} (hε : 0 < ε) (_hn : 1 ≤ N)
    (hw : ∀ ξ, ‖w ξ‖ ≤ 1) (hv : ∀ ξ, ‖v ξ‖ ≤ 1)
    (hw' : ∀ ξ, ‖1 - w ξ‖ ≤ 8*ε*|ξ|) (hv' : ∀ ξ, ‖1 - v ξ‖ ≤ 8*ε*|ξ|) :
    ∀ ξ ∈ Ioo (-(2*N)) (2*N), ‖w ξ - v ξ‖ ≤ 32 * min 1 (ε*N) := by
  intro ξ hξ
  rcases le_total 1 (ε*N) with h|h
  · rw [min_eq_left h]
    exact (norm_sub_le _ _).trans (by linarith [hw ξ, hv ξ])
  rw [min_eq_right h]
  have h := mul_le_mul_of_nonneg_left (abs_lt.mpr hξ).le hε.le
  have ha := norm_sub_le (1-v ξ) (1-w ξ)
  rw [sub_sub_sub_cancel_left] at ha
  linarith [hw' ξ,hv' ξ]

private theorem split_norm {x y : ℂ} {s b : ℝ} (hs : 0 ≤ s)
    (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b) : ‖(s:ℂ) * (x+y)‖ ≤ s * (2*b) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
  apply mul_le_mul_of_nonneg_left _ hs
  exact (norm_add_le ..).trans (by linarith)

theorem local_area {A : Set (ℝ × ℝ)} (hbox : ∃ z, A ⊆ box 8 z) : volume.real A ≤ 256 := by
  obtain ⟨z,hz⟩ := hbox
  apply (measureReal_mono (μ := volume) hz (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne).trans
  rw [measureReal_def,box,Measure.volume_eq_prod,Measure.prod_prod, Real.volume_Icc,Real.volume_Icc,
    show z.1 + 8 - (z.1 - 8) = 16 by ring, show z.2 + 8 - (z.2 - 8) = 16 by ring]
  norm_num

/-- Uniformly in the two meshes, the truncated pairings differ by at most
a constant times area times ε^(1/64). -/
theorem telescope {K : ℝ} (hK : 0 < K)
    (low : ∀ {A U : Set (ℝ × ℝ)} {c d : ℝ → ℝ → ℂ},
      IsCompact A → (∃ z, A ⊆ box 8 z) → IsCompact U → U ⊆ A →
      Coeff c (volume.real A) → Coeff d (volume.real A) → ‖pairing U 1 c d‖ ≤ 32 * volume.real A)
    (shell : ∀ {A U : Set (ℝ × ℝ)} {c d : ℝ → ℝ → ℂ} {N : ℝ}, 1 ≤ N →
      IsCompact A → (∃ z, A ⊆ box 8 z) → IsCompact U → U ⊆ A →
      Coeff c (volume.real A) → Coeff d (volume.real A) →
      ‖pairing U (2*N) c d - pairing U N c d‖ ≤ K * N ^ (-1/64:ℝ) * volume.real A) :
    ∃ B : ℝ, 0 < B ∧ ∀ {A U : Set (ℝ × ℝ)} {w v : ℝ → ℂ} {ε : ℝ},
      IsCompact A → (∃ z, A ⊆ box 8 z) → IsCompact U → U ⊆ A →
      0 < ε → ε ≤ 1 → Measurable w → Measurable v →
      (∀ ξ, ‖w ξ‖ ≤ 1) → (∀ ξ, ‖v ξ‖ ≤ 1) →
      (∀ ξ, ‖1 - w ξ‖ ≤ 8*ε*|ξ|) → (∀ ξ, ‖1 - v ξ‖ ≤ 8*ε*|ξ|) →
      ∀ j : ℕ, ‖approx A U w (2^j) - approx A U v (2^j)‖ ≤ B * ε^(1/64:ℝ) * volume.real A := by
  obtain ⟨D,hD,hsum⟩ := dyadic_smoothing_sum (σ := 1/64) (by norm_num) (by norm_num)
  refine ⟨2048 + 64*K*D, by positivity, ?_⟩
  intro A U w v ε hA hbox hU hsub hε hε' hw hv hw' hv' hwe hve j
  let m := volume.real A
  have hm : 0 ≤ m := measureReal_nonneg
  let F (i : ℕ) := approx A U w (2^i) - approx A U v (2^i)
  let r (i : ℕ) := min 1 (ε*2^i) * ((2:ℝ)^i)^(-(1/64):ℝ)
  have hlo : ‖F 0‖ ≤ 2048 * ε^(1/64:ℝ) * m := by
    obtain ⟨c,d,g,k,hc,hd,hg,hk,he⟩ := split_difference hA hbox hw hv hw' hv'
      (by positivity) (close_bound hε (N := 1) le_rfl hw' hv' hwe hve) U
    unfold F
    rw [pow_zero,he 1 (by norm_num)]
    have hb := split_norm (by positivity : 0 ≤ 32 * min 1 (ε * 1))
      (low hA hbox hU hsub hc hd) (low hA hbox hU hsub hg hk)
    rw [mul_one, min_eq_right hε'] at hb
    rw [mul_one,min_eq_right hε']
    have hh : ε ≤ ε ^ (1/64:ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hε hε' (by norm_num : (1/64:ℝ) ≤ 1)
    exact hb.trans (by unfold m; nlinarith [mul_le_mul_of_nonneg_right hh hm])
  have hhi (i : ℕ) : ‖F (i+1) - F i‖ ≤ 64*K*m*r i := by
    let N := (2:ℝ)^i
    have hn : 1 ≤ N := one_le_pow₀ (by norm_num)
    have hn' : 0 < N := zero_lt_one.trans_le hn
    obtain ⟨c,d,g,k,hc,hd,hg,hk,he⟩ := split_difference hA hbox hw hv hw' hv'
      (by positivity) (close_bound hε hn hw' hv' hwe hve) U
    have hb := split_norm (by positivity : 0 ≤ 32 * min 1 (ε*N))
      (shell hn hA hbox hU hsub hc hd) (shell hn hA hbox hU hsub hg hk)
    unfold F
    rw [pow_succ',he (2*N) le_rfl,he N (by linarith)]
    rw [← mul_sub,add_sub_add_comm]
    apply hb.trans_eq
    unfold r m N
    rw [neg_div]
    ring
  obtain ⟨hsm,ht⟩ := hsum ε hε hε'
  have ht' : ∑ i ∈ range j, r i ≤ D * ε ^ (1/64:ℝ) :=
    (hsm.sum_le_tsum _ (fun i _ => by positivity)).trans ht
  have heq : F j = F 0 + ∑ i ∈ range j, (F (i+1) - F i) := by
    rw [sum_range_sub, add_sub_cancel]
  change ‖F j‖ ≤ _ * m
  rw [heq]
  apply (norm_add_le ..).trans
  apply (add_le_add hlo ((norm_sum_le _ _).trans (sum_le_sum (fun i _ => hhi i)))).trans
  rw [← Finset.mul_sum]
  have ht'' := mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 64*K*m)
  linarith

end HyperbolicCorners.Fourier
