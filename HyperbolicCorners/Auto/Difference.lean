module

public import HyperbolicCorners.Auto.Weighted

/-! # Factoring the smoothing error at two meshes
The same normalized coefficients work for both cutoffs of a shell.
This gives a factor min(1, ε N) for the difference between the two
multipliers, with no derivative estimate on either input.
-/

@[expose] public section
noncomputable section
namespace HyperbolicCorners.Fourier
open Set MeasureTheory Smoothing

def pairing (U : Set (ℝ × ℝ)) (N : ℝ) (c d : ℝ → ℝ → ℂ) : ℂ :=
  ∫ p in U, piece (trunc N c) (trunc N d) p

def approx (A U : Set (ℝ × ℝ)) (w : ℝ → ℂ) (N : ℝ) : ℂ :=
  pairing U N (weighted w (xCoeff A)) (weighted w (yCoeff A))

private theorem cut_twice {N T : ℝ} (h : N ≤ T) (c : ℝ → ℝ → ℂ) :
    trunc N (trunc T c) = trunc N c := by
  funext ξ y
  by_cases hx : ξ ∈ Ioo (-N) N
  · have ht : ξ ∈ Ioo (-T) T := ⟨(neg_le_neg h).trans_lt hx.1,hx.2.trans_le h⟩
    simp [trunc,cut,hx,ht]
  · simp [trunc,cut,hx]

private theorem pairing_diff {m : ℝ} {a b c d g h : ℝ → ℝ → ℂ}
    (ha : Coeff a m) (hb : Coeff b m) (hc : Coeff c m) (hd : Coeff d m)
    (hg : Coeff g m) (hh : Coeff h m) (s : ℂ)
    (h1 : ∀ ξ y, a ξ y - c ξ y = s * g ξ y)
    (h2 : ∀ ν x, b ν x - d ν x = s * h ν x)
    (U : Set (ℝ × ℝ)) (N : ℝ) :
    pairing U N a b - pairing U N c d =
      s * (pairing U N g b + pairing U N c h) := by
  have ha' := ha.trunc N
  have hb' := hb.trunc N
  have hc' := hc.trunc N
  have hd' := hd.trunc N
  have hg' := hg.trunc N
  have hh' := hh.trunc N
  unfold pairing
  rw [← integral_sub (integrable_piece ha' hb').integrableOn (integrable_piece hc' hd').integrableOn,
    ← integral_add (integrable_piece hg' hb').integrableOn (integrable_piece hc' hh').integrableOn,
    ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  change piece (trunc N a) (trunc N b) p - piece (trunc N c) (trunc N d) p =
    s * (piece (trunc N g) (trunc N b) p + piece (trunc N c) (trunc N h) p)
  change (∫ q, integrand (trunc N a) (trunc N b) p q) -
    (∫ q, integrand (trunc N c) (trunc N d) p q) =
      s * ((∫ q, integrand (trunc N g) (trunc N b) p q) +
        (∫ q, integrand (trunc N c) (trunc N h) p q))
  rw [← integral_sub (integrable_integrand ha' hb' p) (integrable_integrand hc' hd' p),
    ← integral_add (integrable_integrand hg' hb' p) (integrable_integrand hc' hh' p),
    ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  have eq1 : trunc N a q.1 p.2 = trunc N c q.1 p.2 + s * trunc N g q.1 p.2 := by
    by_cases hz : q.1 ∈ Ioo (-N) N
    · simp only [trunc,cut,indicator_of_mem hz]
      exact (sub_eq_iff_eq_add'.mp (h1 _ _))
    · simp [trunc,cut,hz]
  have eq2 : trunc N d q.2 p.1 = trunc N b q.2 p.1 - s * trunc N h q.2 p.1 := by
    by_cases hz : q.2 ∈ Ioo (-N) N
    · simp only [trunc,cut,indicator_of_mem hz]
      exact (eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add'.mp (h2 _ _)).symm)
    · simp [trunc,cut,hz]
  simp only [integrand,eq1,eq2]
  ring

/-- Absorb the normalized differences into the first and second coefficients,
respectively. The assertion holds simultaneously at all smaller cutoffs. -/
theorem split_difference {A : Set (ℝ × ℝ)} (hA : IsCompact A) (hbox : ∃ z, A ⊆ box 8 z)
    {w v : ℝ → ℂ} (hw : Measurable w) (hv : Measurable v)
    (hw' : ∀ ξ, ‖w ξ‖ ≤ 1) (hv' : ∀ ξ, ‖v ξ‖ ≤ 1)
    {T s : ℝ} (hs : 0 < s) (hclose : ∀ ξ ∈ Ioo (-T) T, ‖w ξ - v ξ‖ ≤ s)
    (U : Set (ℝ × ℝ)) :
    ∃ c d g h : ℝ → ℝ → ℂ, Coeff c (volume.real A) ∧ Coeff d (volume.real A) ∧
      Coeff g (volume.real A) ∧ Coeff h (volume.real A) ∧ ∀ N ≤ T,
      approx A U w N - approx A U v N =
        (s:ℂ) * (pairing U N c d + pairing U N g h) := by
  let r := fun ξ => (w ξ - v ξ) / (s:ℂ)
  have hr : Measurable r := (hw.sub hv).div_const _
  have hr' (ξ : ℝ) (hξ : ξ ∈ Ioo (-T) T) : ‖r ξ‖ ≤ 1 := by
    rw [show r ξ = _ from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact (div_le_one hs).mpr (hclose ξ hξ)
  have hsub (f : ℝ → ℝ → ℂ) (ξ y : ℝ) :
      trunc T (weighted w f) ξ y - trunc T (weighted v f) ξ y =
        (s:ℂ) * trunc T (weighted r f) ξ y := by
    by_cases hx : ξ ∈ Ioo (-T) T
    · simp only [trunc,cut,indicator_of_mem hx,weighted,r]
      rw [← sub_mul, ← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hs.ne' : (s:ℂ) ≠ 0)]
    · simp [trunc,cut,hx]
  have A₁ := xCoeff_weighted hA hbox (N := T) hw (fun ξ _ => hw' ξ)
  have A₂ := yCoeff_weighted hA hbox (N := T) hw (fun ξ _ => hw' ξ)
  have B₁ := xCoeff_weighted hA hbox (N := T) hv (fun ξ _ => hv' ξ)
  have B₂ := yCoeff_weighted hA hbox (N := T) hv (fun ξ _ => hv' ξ)
  have G := xCoeff_weighted hA hbox hr hr'
  have H := yCoeff_weighted hA hbox hr hr'
  refine ⟨_,_,_,_,G,A₂,B₁,H,?_⟩
  intro N hN
  simpa only [approx,pairing,cut_twice hN] using
    pairing_diff A₁ A₂ B₁ B₂ G H s (hsub _) (hsub _) U N

end HyperbolicCorners.Fourier
