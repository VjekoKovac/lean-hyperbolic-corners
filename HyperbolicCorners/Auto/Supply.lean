module

public import HyperbolicCorners.Auto.Invariance
public import HyperbolicCorners.Auto.Marked
public import HyperbolicCorners.Auto.Symmetry
public import HyperbolicCorners.Auto.Reduction
public import HyperbolicCorners.Auto.Windows
public import HyperbolicCorners.Auto.FromLaw

/-! # Supply of good lattices and the graph lemma
A mark selects the unique point of W ∪ E. Injectivity on the marked box
lets us compare its mass directly with the useful part of the domain.
-/

@[expose] public section
noncomputable section
namespace HyperbolicCorners.Shear
open Set MeasureTheory
open scoped ENNReal

theorem domain_finite : volume domain ≠ ⊤ := by
  obtain ⟨f,hf,horb⟩ := changes
  obtain ⟨T,hm,ht,hc⟩ := reduction
  exact Changes.domain_finite ⟨f,hf,horb⟩ hm ht hc

private theorem marked_good {Q η : ℝ} (hQ : 4 ≤ Q) (hη : η ≤ 1) {x : Raw}
    (hx : x ∈ Marked Q η) : Good Q η (frame x).lattice := by
  have he : (frame x).point 0 0 = x.2.2 := by simp [Frame.point,frame]
  refine ⟨⟨x.2.2,⟨0,0,he⟩,hx.2.1⟩,disjoint_left.mpr ?_⟩
  rintro _ ⟨m,n,rfl⟩ hp
  by_cases h : (m,n) = (0,0)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [he] at hp
    have hu : Q ^ 3 < x.2.2.1 := hp.1
    have hv : 1 / Q ^ 3 < x.2.2.2 := hx.2.1.1
    have hh : 1 < x.2.2.1 * x.2.2.2 := by
      have hq : 0 < Q := by linarith
      calc
        1 = Q ^ 3 * (1 / Q ^ 3) := by field_simp
        _ < _ := mul_lt_mul_of_pos_of_nonneg' hu hv.le (by positivity) ((by positivity : 0 < Q ^ 3).le.trans hu.le)
    exact hh.not_ge ((le_abs_self _).trans (hx.2.1.2.2.le.trans hη))
  · exact hx.2.2 m n h (.inr hp)

theorem marked_to_useful {Q η : ℝ} (hQ : 4 ≤ Q) (hη : η ≤ 1) {x : Raw}
    (hx : x ∈ Marked Q η) :
    ∃ y ∈ {y | Useful Q η (frame y)} ∩ domain, Valid y ∧ Related x y := by
  have hv := marked_valid hx
  obtain ⟨y,hy,hr⟩ := domain_exists hv
  obtain ⟨z,hz,hxz,hzn⟩ := bound_shift hv (by
      have hh := hx.1.1
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
      rcases hh with ⟨⟨ha,hb⟩,hc,hd⟩
      exact ⟨⟨by linarith, by linarith⟩,⟨by linarith,by linarith⟩⟩) (by
      have hh := hx.1.2
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
      rcases hh with ⟨⟨ha,hb⟩,hc,hd⟩
      exact ⟨⟨by linarith, by linarith⟩,⟨by linarith,by linarith⟩⟩)
  have hn : ‖y‖ ≤ Q := by
    refine le_trans ?_ (hzn.trans hQ)
    exact (hy.2 z hz (Eq.trans (Eq.symm hr) hxz)).elim (fun h => h.le) (fun h => h.1.le)
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at hn
  refine ⟨y,⟨⟨hy.1.1,⟨hn.1.1,hn.2.1.1,hn.1.2,hn.2.1.2,hn.2.2.1,hn.2.2.2⟩,?_⟩,hy⟩,hy.1,hr⟩
  rw [← show (frame x).lattice = (frame y).lattice from hr]
  exact marked_good hQ hη hx

private def alpha : ℝ := 1 / 20000000

private def mass : ℝ≥0∞ := (1 / 20000) * ENNReal.ofReal (2*alpha)

private theorem mass_pos : 0 < mass := by unfold mass alpha; exact ENNReal.mul_pos (by norm_num) (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
private theorem mass_ne_top : mass ≠ ⊤ := by unfold mass; finiteness

private theorem mass_le {Q : ℝ} (hq : 4 ≤ Q) (hη : alpha / Real.log Q ≤ 1) :
    mass ≤ volume ({y | Useful Q (alpha / Real.log Q) (frame y)} ∩ domain) := by
  have hQ : 1 < Q := by linarith
  have hα : 0 < alpha := by unfold alpha; norm_num
  have hW := measurableSet_W Q (alpha / Real.log Q)
  have hE := measurableSet_E Q (alpha / Real.log Q)
  have hF : volume (W Q (alpha / Real.log Q) ∪ E Q (alpha / Real.log Q)) ≤ 1 / 720000 := by
    refine (measure_union_le _ _).trans ?_
    rw [volume_W hQ hα, volume_E hQ hα, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (by finiteness)).mp
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_div]
    norm_num [alpha]
  obtain ⟨f,hf,ho⟩ := changes
  let C : Changes := ⟨f,hf,ho⟩
  unfold mass
  rw [← volume_W hQ hα]
  apply le_trans (marked_volume hW hE hF)
  exact C.compare (measurableSet_marked hW hE)
    ((measurableSet_useful frame_measurable _ _).inter C.domain_measurable)
    (fun _ hx => marked_valid hx) (fun _ hx _ hy => marked_inj hx hy)
    (fun _ hx => marked_to_useful hq hη hx)

theorem law_supply : ∃ α δ Q₀ : ℝ, 0 < α ∧ 0 < δ ∧
    ∀ Q : ℝ, Q₀ ≤ Q → HasLaw Q α δ := by
  let Q₀ := max 4 (Real.exp alpha)
  have hα : 0 < alpha := by unfold alpha; norm_num
  have he {Q : ℝ} (hQ : Q₀ ≤ Q) : alpha / Real.log Q ≤ 1 := by
    have hlog := Real.log_pos (show 1 < Q from lt_of_lt_of_le (by norm_num) ((le_max_left ..).trans hQ))
    have hu := Real.log_le_log (Real.exp_pos alpha) ((le_max_right ..).trans hQ)
    rw [Real.log_exp] at hu
    exact (div_le_one hlog).mpr hu
  have hd : 0 < volume domain := mass_pos.trans_le
    ((mass_le (le_max_left 4 (Real.exp alpha)) (he le_rfl)).trans (measure_mono inter_subset_right))
  have hfin := domain_finite
  refine ⟨alpha,((volume domain)⁻¹ * mass).toReal,Q₀,hα,?_,?_⟩
  · rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
    exact mul_pos (inv_pos.mpr (ENNReal.toReal_pos hd.ne' hfin))
      (ENNReal.toReal_pos mass_pos.ne' mass_ne_top)
  intro Q hQ
  obtain ⟨f,hf,ho⟩ := changes
  let C : Changes := ⟨f,hf,ho⟩
  choose L hL hL' using fun i => C.invariant hfin (liftsA i)
  choose R hR hR' using fun i => C.invariant hfin (liftsB (Q^16) i)
  refine ⟨Raw,inferInstance,latticeLaw,latticeLaw_prob hd.ne' hfin,frame,L,R,
    frame_measurable,hL,hR,hL',hR',?_⟩
  rw [measureReal_def, latticeLaw, smul_apply, smul_eq_mul, Measure.restrict_apply' C.domain_measurable]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hd.ne')
    (measure_ne_top_of_subset inter_subset_right hfin)) ?_
  exact mul_le_mul_right (mass_le ((le_max_left ..).trans hQ) (he hQ)) _

/-- Lemma 2 in the normalization D = Q¹⁶, with at most Q²²⁵ vertices. -/
theorem graph_lemma : ∃ a Q₀ : ℝ, 0 < a ∧ ∀ Q : ℝ, Q₀ ≤ Q → HasGraph Q a 225 := by
  obtain ⟨α,δ,T,hα,hδ,h⟩ := law_supply
  refine ⟨δ/32,max T (max 4 (max (Real.exp α) (max ((24/α)^2) (2/δ)))),by positivity,?_⟩
  intro Q hQ
  simp only [max_le_iff] at hQ
  exact graph_of_law hα hδ hQ.2.1 hQ.2.2.1 hQ.2.2.2.1 hQ.2.2.2.2 (h Q hQ.1)

end HyperbolicCorners.Shear
