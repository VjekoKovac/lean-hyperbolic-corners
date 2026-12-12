module

public import HyperbolicCorners.Auto.FrequencyLimit
public import HyperbolicCorners.Auto.Tent
public import HyperbolicCorners.Auto.Difference

/-! # Fourier expansion of the smoothed pairing -/

@[expose] public section

noncomputable section
namespace HyperbolicCorners.Fourier
open Set MeasureTheory Smoothing Filter
open scoped Topology

/-- For every positive mesh the frequency truncations converge to the
smoothed pairing, with the normalization of the real Fourier character. -/
theorem tendsto_pair {A U : Set (ℝ × ℝ)} (hA : IsCompact A) (hU : IsCompact U)
    (hbox : ∃ z, A ⊆ Smoothing.box 8 z) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun j : ℕ => ∫ p in U, piece
      (trunc (2^j) (weighted (tentWeight ε) (xCoeff A)))
      (trunc (2^j) (weighted (tentWeight ε) (yCoeff A))) p)
      atTop (𝓝 ((∫ p in U, smoothed ζLaw A 1 ε p : ℝ) : ℂ)) :=
  tendsto_pair_of_weight hA hU hbox (tentWeight_measurable ε)
    (tentWeight_integrable he) (tentWeight_inversion he)

/-- Compactness eliminates the finer smoothed term. The uniform estimate on
the frequency-truncated differences then passes to the limit. -/
theorem local_of_frequency_estimate {C : ℝ}
    (h : ∀ A U : Set (ℝ × ℝ), IsCompact A → (∃ z, A ⊆ Smoothing.box 8 z) →
      IsCompact U → U ⊆ A → ∀ ε η : ℝ, 0 < η → η ≤ ε → ε ≤ 1 → ∀ j : ℕ,
      ‖approx A U (tentWeight ε) (2^j) - approx A U (tentWeight η) (2^j)‖ ≤
        C * ε^(1/64 : ℝ) * volume.real A) :
    LocalIndicatorEstimate ζLaw C (1/64 : ℝ) := by
  intro A U hA hf hbox hU hsub ε he he'
  obtain ⟨η, hη, hη', hz⟩ := vanishing ζLaw_support hA hf he
  have heq : (∫ p in U, smoothed ζLaw A 1 η p) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun p hp => hz p (hsub hp)
  have ht := ((tendsto_pair hA hU hbox he).sub (tendsto_pair hA hU hbox hη)).norm
  have hlim := le_of_tendsto ht (Eventually.of_forall (h A U hA hbox hU hsub ε η hη hη' he'))
  rw [heq, Complex.ofReal_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs] at hlim
  exact (le_abs_self _).trans hlim

end HyperbolicCorners.Fourier
