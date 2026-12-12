# Formal declarations

The 780 source declarations below include 568 theorems and lemmas.
Follow each name to its proof, definition or structure fields.
Lean prints the elaborated types with the section variables and hypotheses
they use. The display uses ordinary Lean notation, suppressing implicit
arguments at applications. Each private name is shown within its own file.

This includes the independent finite-scale checks in Band, Elementary
and HyperbolicCorners. It excludes generated recursors, projections, local
proof steps, the standalone challenge and the reporting commands.
After building, run `python3 scripts/index.py` to regenerate the index.
The [proof guide](proof.md) groups the results by manuscript section.

## Solution

**theorem** [`HyperbolicCorners.theorem1`](../Solution.lean#L14)

~~~lean
  ∃ c C R₀,
    0 < c ∧
      0 < C ∧
        ∀ (R : ℝ),
          R₀ ≤ R →
            R ^ 2 * Real.exp (-C * √(Real.log R)) ≤ HyperbolicCorners.M R ∧
              HyperbolicCorners.M R ≤ R ^ 2 * Real.exp (-c * √(Real.log R))
~~~

## Defs

**def** [`HyperbolicCorners.CornerFree`](../HyperbolicCorners/Defs.lean#L20)

~~~lean
  Set (ℝ × ℝ) → Prop
~~~

**def** [`HyperbolicCorners.Admissible`](../HyperbolicCorners/Defs.lean#L24)

~~~lean
  ℝ → Set (ℝ × ℝ) → Prop
~~~

**def** [`HyperbolicCorners.M`](../HyperbolicCorners/Defs.lean#L28)

~~~lean
  ℝ → ℝ
~~~

**def** [`HyperbolicCorners.Theorem1`](../HyperbolicCorners/Defs.lean#L32)

~~~lean
  Prop
~~~

## Extrema

**theorem** [`HyperbolicCorners.square_finite`](../HyperbolicCorners/Extrema.lean#L17)

~~~lean
  ∀ (R : ℝ), MeasureTheory.volume (Set.Icc 0 R ×ˢ Set.Icc 0 R) ≠ ⊤
~~~

**theorem** [`HyperbolicCorners.square_area`](../HyperbolicCorners/Extrema.lean#L20)

~~~lean
  ∀ {R : ℝ}, 0 ≤ R → MeasureTheory.volume.real (Set.Icc 0 R ×ˢ Set.Icc 0 R) = R ^ 2
~~~

**theorem** [`HyperbolicCorners.area_le_square`](../HyperbolicCorners/Extrema.lean#L24)

~~~lean
  ∀ {R : ℝ} {A : Set (ℝ × ℝ)},
    0 ≤ R → A ⊆ Set.Icc 0 R ×ˢ Set.Icc 0 R → MeasureTheory.volume.real A ≤ R ^ 2
~~~

**theorem** [`HyperbolicCorners.M_le`](../HyperbolicCorners/Extrema.lean#L28)

~~~lean
  ∀ {R B : ℝ},
    (∀ (A : Set (ℝ × ℝ)), HyperbolicCorners.Admissible R A → MeasureTheory.volume.real A ≤ B) →
      HyperbolicCorners.M R ≤ B
~~~

**theorem** [`HyperbolicCorners.area_le_M`](../HyperbolicCorners/Extrema.lean#L34)

~~~lean
  ∀ {R : ℝ} {A : Set (ℝ × ℝ)},
    HyperbolicCorners.Admissible R A → MeasureTheory.volume.real A ≤ HyperbolicCorners.M R
~~~

**theorem** [`HyperbolicCorners.CornerFree.mono`](../HyperbolicCorners/Extrema.lean#L40)

~~~lean
  ∀ {A B : Set (ℝ × ℝ)}, HyperbolicCorners.CornerFree A → B ⊆ A → HyperbolicCorners.CornerFree B
~~~

**theorem** [`HyperbolicCorners.M_le_of_compact`](../HyperbolicCorners/Extrema.lean#L46)

~~~lean
  ∀ {R B : ℝ},
    0 ≤ B →
      (∀ (A : Set (ℝ × ℝ)),
          IsCompact A →
            A ⊆ Set.Icc 0 R ×ˢ Set.Icc 0 R →
              HyperbolicCorners.CornerFree A →
                0 < MeasureTheory.volume.real A → MeasureTheory.volume.real A ≤ B) →
        HyperbolicCorners.M R ≤ B
~~~

## HyperbolicCorners

**theorem** [`HyperbolicCorners.elementary_bounds`](../HyperbolicCorners.lean#L15)

~~~lean
  ∀ {R : ℝ},
    1 ≤ R → 2 * R - 1 ≤ HyperbolicCorners.M R ∧ HyperbolicCorners.M R ≤ R ^ 2 - (R - 1) ^ 2 / 3
~~~

## Band

**private theorem** [`HyperbolicCorners.diagonal_null`](../HyperbolicCorners/Auto/Band.lean#L16)

~~~lean
  MeasureTheory.volume {p | p.1 = p.2} = 0
~~~

**theorem** [`HyperbolicCorners.band_free`](../HyperbolicCorners/Auto/Band.lean#L24)

~~~lean
  HyperbolicCorners.CornerFree {p | |p.1 - p.2| < 1}
~~~

**theorem** [`HyperbolicCorners.band_lower`](../HyperbolicCorners/Auto/Band.lean#L33)

~~~lean
  ∀ {R : ℝ}, 1 ≤ R → 2 * R - 1 ≤ HyperbolicCorners.M R
~~~

## CellBalance

**def** [`HyperbolicCorners.sampleSet`](../HyperbolicCorners/Auto/CellBalance.lean#L27)

~~~lean
  {Ω : Type} → {N : ℕ} → (Fin N → Ω) → Set Ω → Finset (Fin N)
~~~

**theorem** [`HyperbolicCorners.mem_sampleSet`](../HyperbolicCorners/Auto/CellBalance.lean#L31)

~~~lean
  ∀ {Ω : Type} {N : ℕ} {s : Fin N → Ω} {T : Set Ω} {k : Fin N},
    k ∈ HyperbolicCorners.sampleSet s T ↔ s k ∈ T
~~~

**private theorem** [`HyperbolicCorners.sample_succ`](../HyperbolicCorners/Auto/CellBalance.lean#L36)

~~~lean
  ∀ {Ω : Type} {N : ℕ} (s : Fin N → Ω) (T : Set Ω) (ω : Ω),
    ↑(HyperbolicCorners.sampleSet (Fin.cons ω s) T).card =
      T.indicator (fun x => 1) ω + ↑(HyperbolicCorners.sampleSet s T).card
~~~

**private def** [`HyperbolicCorners.score`](../HyperbolicCorners/Auto/CellBalance.lean#L46)

~~~lean
  {Ω : Type} → {N : ℕ} → (Fin N → Ω) → Set Ω → Set Ω → ℝ
~~~

**private theorem** [`HyperbolicCorners.score_upper`](../HyperbolicCorners/Auto/CellBalance.lean#L51)

~~~lean
  ∀ {Ω : Type} {N : ℕ} (s : Fin N → Ω) (A B : Set Ω),
    HyperbolicCorners.score s A B ≤
      8 * ↑(min (HyperbolicCorners.sampleSet s A).card (HyperbolicCorners.sampleSet s B).card) + 4
~~~

**private def** [`HyperbolicCorners.gain`](../HyperbolicCorners/Auto/CellBalance.lean#L66)

~~~lean
  {Ω : Type} → {N : ℕ} → (Fin N → Ω) → Set Ω → Set Ω → Ω → ℝ
~~~

**private theorem** [`HyperbolicCorners.score_succ`](../HyperbolicCorners/Auto/CellBalance.lean#L70)

~~~lean
  ∀ {Ω : Type} {N : ℕ} (s : Fin N → Ω) (A B : Set Ω) (ω : Ω),
    HyperbolicCorners.score s A B + HyperbolicCorners.gain s A B ω ≤
      HyperbolicCorners.score (Fin.cons ω s) A B
~~~

**private theorem** [`HyperbolicCorners.gain_integrable`](../HyperbolicCorners/Auto/CellBalance.lean#L79)

~~~lean
  ∀ {Ω : Type} {N : ℕ} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (s : Fin N → Ω) {A B : Set Ω},
    MeasurableSet A → MeasurableSet B → MeasureTheory.Integrable (HyperbolicCorners.gain s A B) μ
~~~

**private theorem** [`HyperbolicCorners.gain_mean`](../HyperbolicCorners/Auto/CellBalance.lean#L83)

~~~lean
  ∀ {Ω : Type} {N : ℕ} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (s : Fin N → Ω) {A B : Set Ω},
    MeasurableSet A →
      MeasurableSet B →
        μ.real A = μ.real B → ∫ (ω : Ω), HyperbolicCorners.gain s A B ω ∂μ = 6 * μ.real A
~~~

**private theorem** [`HyperbolicCorners.large_score`](../HyperbolicCorners/Auto/CellBalance.lean#L93)

~~~lean
  ∀ {Ω I C : Type} [inst : MeasurableSpace Ω] [inst_1 : Fintype I] [inst_2 : Fintype C]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (L R : I → C → Set Ω),
    (∀ (i : I) (j : C), MeasurableSet (L i j)) →
      (∀ (i : I) (j : C), MeasurableSet (R i j)) →
        (∀ (i : I) (j : C), μ.real (L i j) = μ.real (R i j)) →
          ∀ (N : ℕ),
            ∃ s,
              ↑N * ∑ i, ∑ j, 6 * μ.real (L i j) ≤ ∑ i, ∑ j, HyperbolicCorners.score s (L i j) (R i j)
~~~

**theorem** [`HyperbolicCorners.balanced_samples`](../HyperbolicCorners/Auto/CellBalance.lean#L127)

~~~lean
  ∀ {Ω I C : Type} [inst : MeasurableSpace Ω] [inst_1 : Fintype I] [inst_2 : Fintype C]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (L R : I → C → Set Ω),
    (∀ (i : I) (j : C), MeasurableSet (L i j)) →
      (∀ (i : I) (j : C), MeasurableSet (R i j)) →
        (∀ (i : I) (j : C), μ.real (L i j) = μ.real (R i j)) →
          ∀ {δ : ℝ},
            (∀ (i : I), δ ≤ ∑ j, μ.real (L i j)) →
              ∀ (N : ℕ),
                2 * ↑(Fintype.card C) ≤ δ * ↑N →
                  ∃ s,
                    δ / 2 * ↑(Fintype.card I) * ↑N ≤
                      ↑(∑ i,
                          ∑ j,
                            min (HyperbolicCorners.sampleSet s (L i j)).card
                              (HyperbolicCorners.sampleSet s (R i j)).card)
~~~

## Coefficient

**def** [`HyperbolicCorners.Fourier.character`](../HyperbolicCorners/Auto/Coefficient.lean#L15)

~~~lean
  ℝ → ℂ
~~~

**theorem** [`HyperbolicCorners.Fourier.norm_character`](../HyperbolicCorners/Auto/Coefficient.lean#L17)

~~~lean
  ∀ (t : ℝ), ‖HyperbolicCorners.Fourier.character t‖ = 1
~~~

**theorem** [`HyperbolicCorners.Fourier.continuous_character`](../HyperbolicCorners/Auto/Coefficient.lean#L20)

~~~lean
  Continuous HyperbolicCorners.Fourier.character
~~~

**theorem** [`HyperbolicCorners.Fourier.character_add`](../HyperbolicCorners/Auto/Coefficient.lean#L24)

~~~lean
  ∀ (s t : ℝ),
    HyperbolicCorners.Fourier.character (s + t) =
      HyperbolicCorners.Fourier.character s * HyperbolicCorners.Fourier.character t
~~~

**theorem** [`HyperbolicCorners.Fourier.character_neg`](../HyperbolicCorners/Auto/Coefficient.lean#L27)

~~~lean
  ∀ (s : ℝ), HyperbolicCorners.Fourier.character (-s) = star (HyperbolicCorners.Fourier.character s)
~~~

**theorem** [`HyperbolicCorners.Fourier.character_sub`](../HyperbolicCorners/Auto/Coefficient.lean#L30)

~~~lean
  ∀ (s t : ℝ),
    HyperbolicCorners.Fourier.character (s - t) =
      HyperbolicCorners.Fourier.character s * star (HyperbolicCorners.Fourier.character t)
~~~

**theorem** [`HyperbolicCorners.Fourier.multiplier_integral`](../HyperbolicCorners/Auto/Coefficient.lean#L33)

~~~lean
  ∀ (ξ ν : ℝ),
    HyperbolicCorners.Fourier.multiplier ξ ν =
      ∫ (u : ℝ), HyperbolicCorners.Fourier.character (ξ * u + ν / u) ∂HyperbolicCorners.Fourier.ζLaw
~~~

**theorem** [`HyperbolicCorners.Fourier.multiplier_le_one`](../HyperbolicCorners/Auto/Coefficient.lean#L39)

~~~lean
  ∀ (ξ ν : ℝ), ‖HyperbolicCorners.Fourier.multiplier ξ ν‖ ≤ 1
~~~

**theorem** [`HyperbolicCorners.Fourier.multiplier_meas`](../HyperbolicCorners/Auto/Coefficient.lean#L43)

~~~lean
  Measurable (Function.uncurry HyperbolicCorners.Fourier.multiplier)
~~~

**structure** [`HyperbolicCorners.Fourier.Coeff`](../HyperbolicCorners/Auto/Coefficient.lean#L49)

~~~lean
  (ℝ → ℝ → ℂ) → ℝ → Prop
~~~

**def** [`HyperbolicCorners.Fourier.corr`](../HyperbolicCorners/Auto/Coefficient.lean#L56)

~~~lean
  (ℝ → ℝ → ℂ) → ℝ → ℝ → ℝ → ℂ
~~~

**def** [`HyperbolicCorners.Fourier.piece`](../HyperbolicCorners/Auto/Coefficient.lean#L59)

~~~lean
  (ℝ → ℝ → ℂ) → (ℝ → ℝ → ℂ) → ℝ × ℝ → ℂ
~~~

**def** [`HyperbolicCorners.Fourier.shifted`](../HyperbolicCorners/Auto/Coefficient.lean#L63)

~~~lean
  (ℝ → ℝ → ℂ) → (ℝ → ℝ → ℂ) → ℝ × ℝ → ℂ
~~~

**def** [`HyperbolicCorners.Fourier.OnSign`](../HyperbolicCorners/Auto/Coefficient.lean#L68)

~~~lean
  Prop
~~~

**def** [`HyperbolicCorners.Fourier.Expansion`](../HyperbolicCorners/Auto/Coefficient.lean#L76)

~~~lean
  Prop
~~~

## Correlation

**private theorem** [`HyperbolicCorners.Fourier.Coeff.bounded_integrable`](../HyperbolicCorners/Auto/Correlation.lean#L23)

~~~lean
  ∀ {α E : Type} [inst : MeasureTheory.MeasureSpace α] [inst_1 : NormedAddCommGroup E]
    [inst_2 : MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {f : α → E} {s : Set α}
    [MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict s)],
    Measurable f →
      ∀ {B : ℝ},
        (∀ (x : α), ‖f x‖ ≤ B) →
          (∀ (x : α), f x ≠ 0 → x ∈ s) → MeasureTheory.Integrable f MeasureTheory.volume
~~~

**private theorem** [`HyperbolicCorners.Fourier.Coeff.bounded_square`](../HyperbolicCorners/Auto/Correlation.lean#L31)

~~~lean
  ∀ {α : Type} [inst : MeasureTheory.MeasureSpace α] {f : α → ℂ} {s : Set α}
    [MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict s)],
    Measurable f →
      ∀ {B : ℝ},
        (∀ (x : α), ‖f x‖ ≤ B) →
          (∀ (x : α), f x ≠ 0 → x ∈ s) →
            MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2) MeasureTheory.volume
~~~

**theorem** [`HyperbolicCorners.Fourier.Coeff.corr_measurable`](../HyperbolicCorners/Auto/Correlation.lean#L44)

~~~lean
  ∀ {m : ℝ} {c : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      Measurable fun z => HyperbolicCorners.Fourier.corr c z.1.1 z.1.2 z.2
~~~

**theorem** [`HyperbolicCorners.Fourier.Coeff.corr_meas`](../HyperbolicCorners/Auto/Correlation.lean#L54)

~~~lean
  ∀ {m : ℝ} {c : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      ∀ (a b : ℝ), Measurable (HyperbolicCorners.Fourier.corr c a b)
~~~

**theorem** [`HyperbolicCorners.Fourier.Coeff.corr_support`](../HyperbolicCorners/Auto/Correlation.lean#L58)

~~~lean
  ∀ {c : ℝ → ℝ → ℂ} {a b ξ : ℝ},
    HyperbolicCorners.Fourier.corr c a b ξ ≠ 0 → ∃ y, c ξ y ≠ 0 ∧ c (ξ - a) y ≠ 0
~~~

**private theorem** [`HyperbolicCorners.Fourier.Coeff.fixed_y`](../HyperbolicCorners/Auto/Correlation.lean#L69)

~~~lean
  ∀ {m : ℝ} {c : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      ∀ (y : ℝ), MeasureTheory.Integrable (fun ξ => ‖c ξ y‖ ^ 2) MeasureTheory.volume
~~~

**private theorem** [`HyperbolicCorners.Fourier.Coeff.fixed_freq`](../HyperbolicCorners/Auto/Correlation.lean#L76)

~~~lean
  ∀ {m : ℝ} {c : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      ∀ (ξ : ℝ), MeasureTheory.Integrable (fun y => ‖c ξ y‖ ^ 2) MeasureTheory.volume
~~~

**private theorem** [`HyperbolicCorners.Fourier.Coeff.full_square`](../HyperbolicCorners/Auto/Correlation.lean#L82)

~~~lean
  ∀ {m : ℝ} {c : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      MeasureTheory.Integrable (fun z => ‖c z.1 z.2‖ ^ 2)
        (MeasureTheory.volume.prod MeasureTheory.volume)
~~~

**private theorem** [`HyperbolicCorners.Fourier.Coeff.corr_bound`](../HyperbolicCorners/Auto/Correlation.lean#L90)

~~~lean
  ∀ {m : ℝ} {c : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      ∀ (a b ξ : ℝ),
        ‖HyperbolicCorners.Fourier.corr c a b ξ‖ ≤
          ((∫ (y : ℝ), ‖c ξ y‖ ^ 2) + ∫ (y : ℝ), ‖c (ξ - a) y‖ ^ 2) / 2
~~~

**theorem** [`HyperbolicCorners.Fourier.Coeff.corr_integrable`](../HyperbolicCorners/Auto/Correlation.lean#L99)

~~~lean
  ∀ {m : ℝ} {c : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      ∀ (a b : ℝ),
        MeasureTheory.Integrable (HyperbolicCorners.Fourier.corr c a b) MeasureTheory.volume
~~~

**theorem** [`HyperbolicCorners.Fourier.Coeff.corr_l1`](../HyperbolicCorners/Auto/Correlation.lean#L105)

~~~lean
  ∀ {m : ℝ} {c : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      ∀ (a b : ℝ), ∫ (ξ : ℝ), ‖HyperbolicCorners.Fourier.corr c a b ξ‖ ≤ m
~~~

**theorem** [`HyperbolicCorners.Fourier.Coeff.corr_sq_integrable`](../HyperbolicCorners/Auto/Correlation.lean#L118)

~~~lean
  ∀ {m : ℝ} {c : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      ∀ (a b : ℝ),
        MeasureTheory.Integrable (fun ξ => ‖HyperbolicCorners.Fourier.corr c a b ξ‖ ^ 2)
          MeasureTheory.volume
~~~

**private theorem** [`HyperbolicCorners.Fourier.Coeff.shifted_plancherel`](../HyperbolicCorners/Auto/Correlation.lean#L138)

~~~lean
  ∀ {m : ℝ} {c : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      ∀ (a ξ : ℝ),
        MeasureTheory.Integrable (fun b => ‖HyperbolicCorners.Fourier.corr c a b ξ‖ ^ 2)
            MeasureTheory.volume ∧
          ∫ (b : ℝ), ‖HyperbolicCorners.Fourier.corr c a b ξ‖ ^ 2 =
            ∫ (y : ℝ), ‖c ξ y‖ ^ 2 * ‖c (ξ - a) y‖ ^ 2
~~~

**private def** [`HyperbolicCorners.Fourier.Coeff.en`](../HyperbolicCorners/Auto/Correlation.lean#L171)

~~~lean
  ℂ → ENNReal
~~~

**private theorem** [`HyperbolicCorners.Fourier.Coeff.measurable_en`](../HyperbolicCorners/Auto/Correlation.lean#L174)

~~~lean
  Measurable HyperbolicCorners.Fourier.Coeff.en
~~~

**private theorem** [`HyperbolicCorners.Fourier.Coeff.fixed_shift_integral`](../HyperbolicCorners/Auto/Correlation.lean#L176)

~~~lean
  ∀ {m : ℝ} {c : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      ∀ (a : ℝ),
        ∫⁻ (b : ℝ) (ξ : ℝ),
            HyperbolicCorners.Fourier.Coeff.en (HyperbolicCorners.Fourier.corr c a b ξ) =
          ∫⁻ (q : ℝ × ℝ),
            HyperbolicCorners.Fourier.Coeff.en (c q.1 q.2) *
              HyperbolicCorners.Fourier.Coeff.en (c (q.1 - a) q.2)
~~~

**private theorem** [`HyperbolicCorners.Fourier.Coeff.corr_total`](../HyperbolicCorners/Auto/Correlation.lean#L199)

~~~lean
  ∀ {m : ℝ} {c : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      ∫⁻ (v : ℝ × ℝ) (ξ : ℝ),
          HyperbolicCorners.Fourier.Coeff.en (HyperbolicCorners.Fourier.corr c v.1 v.2 ξ) ≤
        ENNReal.ofReal (16 * m)
~~~

**theorem** [`HyperbolicCorners.Fourier.Coeff.corr_joint_sq_integrable`](../HyperbolicCorners/Auto/Correlation.lean#L232)

~~~lean
  ∀ {m : ℝ} {c : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      MeasureTheory.Integrable (fun z => ‖HyperbolicCorners.Fourier.corr c z.1.1 z.1.2 z.2‖ ^ 2)
        MeasureTheory.volume
~~~

**theorem** [`HyperbolicCorners.Fourier.Coeff.corr_energy_integrable`](../HyperbolicCorners/Auto/Correlation.lean#L240)

~~~lean
  ∀ {m : ℝ} {c : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      MeasureTheory.Integrable (fun v => ∫ (ξ : ℝ), ‖HyperbolicCorners.Fourier.corr c v.1 v.2 ξ‖ ^ 2)
        MeasureTheory.volume
~~~

**theorem** [`HyperbolicCorners.Fourier.Coeff.corr_l2`](../HyperbolicCorners/Auto/Correlation.lean#L248)

~~~lean
  ∀ {m : ℝ} {c : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      ∫ (v : ℝ × ℝ) (ξ : ℝ), ‖HyperbolicCorners.Fourier.corr c v.1 v.2 ξ‖ ^ 2 ≤ 16 * m
~~~

## Cutoff

**def** [`HyperbolicCorners.Fourier.ζ`](../HyperbolicCorners/Auto/Cutoff.lean#L18)

~~~lean
  ℝ → ℝ
~~~

**def** [`HyperbolicCorners.Fourier.ζ₁`](../HyperbolicCorners/Auto/Cutoff.lean#L20)

~~~lean
  ℝ → ℝ
~~~

**def** [`HyperbolicCorners.Fourier.ζ₂`](../HyperbolicCorners/Auto/Cutoff.lean#L22)

~~~lean
  ℝ → ℝ
~~~

**def** [`HyperbolicCorners.Fourier.multiplier`](../HyperbolicCorners/Auto/Cutoff.lean#L24)

~~~lean
  ℝ → ℝ → ℂ
~~~

**def** [`HyperbolicCorners.Fourier.ζLaw`](../HyperbolicCorners/Auto/Cutoff.lean#L27)

~~~lean
  MeasureTheory.Measure ℝ
~~~

**theorem** [`HyperbolicCorners.Fourier.ζ_deriv`](../HyperbolicCorners/Auto/Cutoff.lean#L30)

~~~lean
  ∀ (u : ℝ), HasDerivAt HyperbolicCorners.Fourier.ζ (HyperbolicCorners.Fourier.ζ₁ u) u
~~~

**theorem** [`HyperbolicCorners.Fourier.ζ₁_deriv`](../HyperbolicCorners/Auto/Cutoff.lean#L39)

~~~lean
  ∀ (u : ℝ), HasDerivAt HyperbolicCorners.Fourier.ζ₁ (HyperbolicCorners.Fourier.ζ₂ u) u
~~~

**theorem** [`HyperbolicCorners.Fourier.continuous_ζ`](../HyperbolicCorners/Auto/Cutoff.lean#L49)

~~~lean
  Continuous HyperbolicCorners.Fourier.ζ
~~~

**theorem** [`HyperbolicCorners.Fourier.continuous_ζ₁`](../HyperbolicCorners/Auto/Cutoff.lean#L50)

~~~lean
  Continuous HyperbolicCorners.Fourier.ζ₁
~~~

**theorem** [`HyperbolicCorners.Fourier.continuous_ζ₂`](../HyperbolicCorners/Auto/Cutoff.lean#L51)

~~~lean
  Continuous HyperbolicCorners.Fourier.ζ₂
~~~

**theorem** [`HyperbolicCorners.Fourier.ζ_nonneg`](../HyperbolicCorners/Auto/Cutoff.lean#L53)

~~~lean
  ∀ (u : ℝ), 0 ≤ HyperbolicCorners.Fourier.ζ u
~~~

**theorem** [`HyperbolicCorners.Fourier.ζ_le`](../HyperbolicCorners/Auto/Cutoff.lean#L55)

~~~lean
  ∀ {u : ℝ}, u ∈ Set.Icc 1 2 → HyperbolicCorners.Fourier.ζ u ≤ 12012
~~~

**theorem** [`HyperbolicCorners.Fourier.ζ_bounds`](../HyperbolicCorners/Auto/Cutoff.lean#L63)

~~~lean
  ∀ {u : ℝ},
    u ∈ Set.Icc 1 2 →
      |HyperbolicCorners.Fourier.ζ u| ≤ 10 ^ 6 ∧
        |HyperbolicCorners.Fourier.ζ₁ u| ≤ 10 ^ 6 ∧ |HyperbolicCorners.Fourier.ζ₂ u| ≤ 10 ^ 6
~~~

**theorem** [`HyperbolicCorners.Fourier.integral_ζ`](../HyperbolicCorners/Auto/Cutoff.lean#L83)

~~~lean
  ∫ (u : ℝ) in 1..2, HyperbolicCorners.Fourier.ζ u = 1
~~~

**instance** [`HyperbolicCorners.Fourier.instIsProbabilityMeasureRealζLaw`](../HyperbolicCorners/Auto/Cutoff.lean#L106)

~~~lean
  MeasureTheory.IsProbabilityMeasure HyperbolicCorners.Fourier.ζLaw
~~~

**theorem** [`HyperbolicCorners.Fourier.ζLaw_support`](../HyperbolicCorners/Auto/Cutoff.lean#L115)

~~~lean
  ∀ᵐ (u : ℝ) ∂HyperbolicCorners.Fourier.ζLaw, u ∈ Set.Icc 1 2
~~~

**theorem** [`HyperbolicCorners.Fourier.integral_ζLaw`](../HyperbolicCorners/Auto/Cutoff.lean#L119)

~~~lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (g : ℝ → E),
    ∫ (u : ℝ), g u ∂HyperbolicCorners.Fourier.ζLaw =
      ∫ (u : ℝ) in 1..2, HyperbolicCorners.Fourier.ζ u • g u
~~~

## Difference

**def** [`HyperbolicCorners.Fourier.pairing`](../HyperbolicCorners/Auto/Difference.lean#L16)

~~~lean
  Set (ℝ × ℝ) → ℝ → (ℝ → ℝ → ℂ) → (ℝ → ℝ → ℂ) → ℂ
~~~

**def** [`HyperbolicCorners.Fourier.approx`](../HyperbolicCorners/Auto/Difference.lean#L19)

~~~lean
  Set (ℝ × ℝ) → Set (ℝ × ℝ) → (ℝ → ℂ) → ℝ → ℂ
~~~

**private theorem** [`HyperbolicCorners.Fourier.cut_twice`](../HyperbolicCorners/Auto/Difference.lean#L22)

~~~lean
  ∀ {N T : ℝ},
    N ≤ T →
      ∀ (c : ℝ → ℝ → ℂ),
        HyperbolicCorners.Fourier.trunc N (HyperbolicCorners.Fourier.trunc T c) =
          HyperbolicCorners.Fourier.trunc N c
~~~

**private theorem** [`HyperbolicCorners.Fourier.pairing_diff`](../HyperbolicCorners/Auto/Difference.lean#L30)

~~~lean
  ∀ {m : ℝ} {a b c d g h : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff a m →
      HyperbolicCorners.Fourier.Coeff b m →
        HyperbolicCorners.Fourier.Coeff c m →
          HyperbolicCorners.Fourier.Coeff d m →
            HyperbolicCorners.Fourier.Coeff g m →
              HyperbolicCorners.Fourier.Coeff h m →
                ∀ (s : ℂ),
                  (∀ (ξ y : ℝ), a ξ y - c ξ y = s * g ξ y) →
                    (∀ (ν x : ℝ), b ν x - d ν x = s * h ν x) →
                      ∀ (U : Set (ℝ × ℝ)) (N : ℝ),
                        HyperbolicCorners.Fourier.pairing U N a b -
                            HyperbolicCorners.Fourier.pairing U N c d =
                          s *
                            (HyperbolicCorners.Fourier.pairing U N g b +
                              HyperbolicCorners.Fourier.pairing U N c h)
~~~

**theorem** [`HyperbolicCorners.Fourier.split_difference`](../HyperbolicCorners/Auto/Difference.lean#L76)

~~~lean
  ∀ {A : Set (ℝ × ℝ)},
    IsCompact A →
      (∃ z, A ⊆ HyperbolicCorners.Smoothing.box 8 z) →
        ∀ {w v : ℝ → ℂ},
          Measurable w →
            Measurable v →
              (∀ (ξ : ℝ), ‖w ξ‖ ≤ 1) →
                (∀ (ξ : ℝ), ‖v ξ‖ ≤ 1) →
                  ∀ {T s : ℝ},
                    0 < s →
                      (∀ ξ ∈ Set.Ioo (-T) T, ‖w ξ - v ξ‖ ≤ s) →
                        ∀ (U : Set (ℝ × ℝ)),
                          ∃ c d g h,
                            HyperbolicCorners.Fourier.Coeff c (MeasureTheory.volume.real A) ∧
                              HyperbolicCorners.Fourier.Coeff d (MeasureTheory.volume.real A) ∧
                                HyperbolicCorners.Fourier.Coeff g (MeasureTheory.volume.real A) ∧
                                  HyperbolicCorners.Fourier.Coeff h (MeasureTheory.volume.real A) ∧
                                    ∀ N ≤ T,
                                      HyperbolicCorners.Fourier.approx A U w N -
                                          HyperbolicCorners.Fourier.approx A U v N =
                                        ↑s *
                                          (HyperbolicCorners.Fourier.pairing U N c d +
                                            HyperbolicCorners.Fourier.pairing U N g h)
~~~

## Displacement

**private def** [`HyperbolicCorners.RandomGrid.kernel`](../HyperbolicCorners/Auto/Displacement.lean#L19)

~~~lean
  ℝ → ℝ → (ℝ → ℝ) → Set ℝ → ℝ → ℝ → ℝ
~~~

**private theorem** [`HyperbolicCorners.RandomGrid.target_finite`](../HyperbolicCorners/Auto/Displacement.lean#L22)

~~~lean
  ∀ (h s x : ℝ) (S : Set ℝ), MeasureTheory.volume (HyperbolicCorners.RandomGrid.cell h s x ∩ S) ≠ ⊤
~~~

**private theorem** [`HyperbolicCorners.RandomGrid.kernel_mass`](../HyperbolicCorners/Auto/Displacement.lean#L28)

~~~lean
  ∀ (h s x : ℝ) (f : ℝ → ℝ) {S : Set ℝ},
    MeasurableSet S →
      ∫ (y : ℝ), HyperbolicCorners.RandomGrid.kernel h s f S x y =
        f x * MeasureTheory.volume.real (HyperbolicCorners.RandomGrid.cell h s x ∩ S)
~~~

**private theorem** [`HyperbolicCorners.RandomGrid.kernel_integrable`](../HyperbolicCorners/Auto/Displacement.lean#L34)

~~~lean
  ∀ {h : ℝ},
    0 < h →
      ∀ (s : ℝ) {f : ℝ → ℝ},
        MeasureTheory.Integrable f MeasureTheory.volume →
          ∀ {S : Set ℝ},
            MeasurableSet S →
              MeasureTheory.Integrable
                (Function.uncurry (HyperbolicCorners.RandomGrid.kernel h s f S))
                (MeasureTheory.volume.prod MeasureTheory.volume)
~~~

**theorem** [`HyperbolicCorners.RandomGrid.line_target_mass`](../HyperbolicCorners/Auto/Displacement.lean#L62)

~~~lean
  ∀ {h : ℝ},
    0 < h →
      ∀ (s : ℝ) {f : ℝ → ℝ},
        MeasureTheory.Integrable f MeasureTheory.volume →
          ∀ {S : Set ℝ},
            MeasurableSet S →
              MeasureTheory.Integrable
                  (fun x =>
                    f x * MeasureTheory.volume.real (HyperbolicCorners.RandomGrid.cell h s x ∩ S))
                  MeasureTheory.volume ∧
                ∫ (x : ℝ),
                    f x * MeasureTheory.volume.real (HyperbolicCorners.RandomGrid.cell h s x ∩ S) =
                  h * ∫ (y : ℝ) in S, HyperbolicCorners.RandomGrid.avg h s f y
~~~

**theorem** [`HyperbolicCorners.RandomGrid.line_displacement`](../HyperbolicCorners/Auto/Displacement.lean#L92)

~~~lean
  ∀ (s : ℝ) {b C : ℝ},
    0 < b →
      0 ≤ C →
        ∀ {f : ℝ → ℝ},
          MeasureTheory.Integrable f MeasureTheory.volume →
            (∀ (x : ℝ), 0 ≤ f x) →
              ∀ {S : Set ℝ},
                MeasurableSet S →
                  ∀ {p : ℝ → ℝ},
                    (∀ (x : ℝ), 0 ≤ p x) →
                      (∀ (x : ℝ),
                          p x ≤
                            C / b *
                              MeasureTheory.volume.real
                                (HyperbolicCorners.RandomGrid.cell (32 * b) s x ∩ S)) →
                        ∫ (x : ℝ), f x * p x ≤
                          32 * C * ∫ (y : ℝ) in S, HyperbolicCorners.RandomGrid.avg (32 * b) s f y
~~~

**theorem** [`HyperbolicCorners.RandomGrid.line_displacement_law`](../HyperbolicCorners/Auto/Displacement.lean#L110)

~~~lean
  ∀ (s : ℝ) {b C : ℝ},
    0 < b →
      0 ≤ C →
        ∀ {f : ℝ → ℝ},
          MeasureTheory.Integrable f MeasureTheory.volume →
            (∀ (x : ℝ), 0 ≤ f x) →
              ∀ {S : Set ℝ},
                MeasurableSet S →
                  ∀ {μ : MeasureTheory.Measure ℝ} {d : ℝ → ℝ},
                    (∀ (T : Set ℝ),
                        MeasurableSet T →
                          MeasureTheory.volume T ≠ ⊤ →
                            μ.real {u | d u ∈ T} ≤ C / b * MeasureTheory.volume.real T) →
                      ∫ (x : ℝ),
                          f x *
                            μ.real
                              {u | x + d u ∈ HyperbolicCorners.RandomGrid.cell (32 * b) s x ∩ S} ≤
                        32 * C * ∫ (y : ℝ) in S, HyperbolicCorners.RandomGrid.avg (32 * b) s f y
~~~

**theorem** [`HyperbolicCorners.RandomGrid.line_displacement_density`](../HyperbolicCorners/Auto/Displacement.lean#L127)

~~~lean
  ∀ (s : ℝ) {b C : ℝ},
    0 < b →
      0 ≤ C →
        ∀ {f : ℝ → ℝ},
          MeasureTheory.Integrable f MeasureTheory.volume →
            (∀ (x : ℝ), 0 ≤ f x) →
              ∀ {S : Set ℝ},
                MeasurableSet S →
                  ∀ {u : ℝ → ℝ},
                    (∀ (t : ℝ), 0 ≤ u t ∧ u t ≤ C / b) →
                      ∫ (x : ℝ),
                          f x *
                            ∫ (t : ℝ),
                              (HyperbolicCorners.RandomGrid.cell (32 * b) s x ∩ S).indicator
                                  (fun x => 1) (x + t) *
                                u t ≤
                        32 * C * ∫ (y : ℝ) in S, HyperbolicCorners.RandomGrid.avg (32 * b) s f y
~~~

## DisplacementDensity

**private theorem** [`HyperbolicCorners.Fourier.ζLaw_map`](../HyperbolicCorners/Auto/DisplacementDensity.lean#L18)

~~~lean
  ∀ {b C : ℝ},
    0 < b →
      48048 ≤ C →
        ∀ (d d' : ℝ → ℝ),
          Measurable d →
            Set.InjOn d (Set.Ioc 1 2) →
              (∀ x ∈ Set.Ioc 1 2, HasDerivAt d (d' x) x) →
                (∀ x ∈ Set.Ioc 1 2, b / 4 ≤ |d' x|) →
                  ∀ (T : Set ℝ),
                    MeasurableSet T →
                      MeasureTheory.volume T ≠ ⊤ →
                        HyperbolicCorners.Fourier.ζLaw.real {u | d u ∈ T} ≤
                          C / b * MeasureTheory.volume.real T
~~~

**theorem** [`HyperbolicCorners.Fourier.ζLaw_mul`](../HyperbolicCorners/Auto/DisplacementDensity.lean#L48)

~~~lean
  ∀ {b C : ℝ},
    0 < b →
      48048 ≤ C →
        ∀ (T : Set ℝ),
          MeasurableSet T →
            MeasureTheory.volume T ≠ ⊤ →
              HyperbolicCorners.Fourier.ζLaw.real {u | b * u ∈ T} ≤
                C / b * MeasureTheory.volume.real T
~~~

**theorem** [`HyperbolicCorners.Fourier.ζLaw_div`](../HyperbolicCorners/Auto/DisplacementDensity.lean#L60)

~~~lean
  ∀ {b C : ℝ},
    0 < b →
      48048 ≤ C →
        ∀ (T : Set ℝ),
          MeasurableSet T →
            MeasureTheory.volume T ≠ ⊤ →
              HyperbolicCorners.Fourier.ζLaw.real {u | b / u ∈ T} ≤
                C / b * MeasureTheory.volume.real T
~~~

## Domain

**structure** [`HyperbolicCorners.Shear.Changes`](../HyperbolicCorners/Auto/Domain.lean#L19)

~~~lean
  Type
~~~

**theorem** [`HyperbolicCorners.Shear.frame_measurable`](../HyperbolicCorners/Auto/Domain.lean#L24)

~~~lean
  HyperbolicCorners.Shear.MeasurableFrame HyperbolicCorners.Shear.frame
~~~

**private theorem** [`HyperbolicCorners.Shear.finite_integers`](../HyperbolicCorners/Auto/Domain.lean#L28)

~~~lean
  ∀ {s : Set (ℝ × ℝ)}, IsCompact s → ∀ (f : ℝ × ℝ → ℝ), Continuous f → {m | ∃ y ∈ s, f y = ↑m}.Finite
~~~

**private theorem** [`HyperbolicCorners.Shear.finite_lattice`](../HyperbolicCorners/Auto/Domain.lean#L37)

~~~lean
  ∀ (G : HyperbolicCorners.Shear.Frame),
    1 ≤ G.det → ∀ (s : Set (ℝ × ℝ)), IsCompact s → (G.lattice ∩ s).Finite
~~~

**theorem** [`HyperbolicCorners.Shear.finite_orbit`](../HyperbolicCorners/Auto/Domain.lean#L55)

~~~lean
  ∀ {x : HyperbolicCorners.Shear.Raw},
    HyperbolicCorners.Shear.Valid x →
      ∀ (r : ℝ),
        {y | HyperbolicCorners.Shear.Valid y ∧ HyperbolicCorners.Shear.Related x y ∧ ‖y‖ ≤ r}.Finite
~~~

**def** [`HyperbolicCorners.Shear.Before`](../HyperbolicCorners/Auto/Domain.lean#L78)

~~~lean
  HyperbolicCorners.Shear.Raw → HyperbolicCorners.Shear.Raw → Prop
~~~

**def** [`HyperbolicCorners.Shear.domain`](../HyperbolicCorners/Auto/Domain.lean#L82)

~~~lean
  Set HyperbolicCorners.Shear.Raw
~~~

**theorem** [`HyperbolicCorners.Shear.domain_unique`](../HyperbolicCorners/Auto/Domain.lean#L85)

~~~lean
  ∀ {x y : HyperbolicCorners.Shear.Raw},
    x ∈ HyperbolicCorners.Shear.domain →
      y ∈ HyperbolicCorners.Shear.domain → HyperbolicCorners.Shear.Related x y → x = y
~~~

**theorem** [`HyperbolicCorners.Shear.domain_exists`](../HyperbolicCorners/Auto/Domain.lean#L95)

~~~lean
  ∀ {x : HyperbolicCorners.Shear.Raw},
    HyperbolicCorners.Shear.Valid x →
      ∃ y ∈ HyperbolicCorners.Shear.domain, HyperbolicCorners.Shear.Related x y
~~~

**theorem** [`HyperbolicCorners.Shear.Changes.domain_measurable`](../HyperbolicCorners/Auto/Domain.lean#L112)

~~~lean
  ∀ (C : HyperbolicCorners.Shear.Changes), MeasurableSet HyperbolicCorners.Shear.domain
~~~

## Dyadic

**private theorem** [`HyperbolicCorners.finite_dyadic_sum`](../HyperbolicCorners/Auto/Dyadic.lean#L21)

~~~lean
  ∀ {σ r a K : ℝ},
    0 < σ →
      σ < 1 →
        0 < r →
          r < 1 →
            r * 2 ^ σ = 1 →
              0 < a →
                (2 * r - 1) * a = 1 →
                  (1 - r)⁻¹ + a ≤ K * r →
                    ∀ (n : ℕ) {ε : ℝ},
                      0 < ε →
                        ε ≤ 1 → ∑ j ∈ Finset.range n, min 1 (ε * 2 ^ j) * r ^ j + a * ε ≤ K * ε ^ σ
~~~

**theorem** [`HyperbolicCorners.dyadic_smoothing_sum`](../HyperbolicCorners/Auto/Dyadic.lean#L73)

~~~lean
  ∀ {σ : ℝ},
    0 < σ →
      σ < 1 →
        ∃ K,
          0 < K ∧
            ∀ (ε : ℝ),
              0 < ε →
                ε ≤ 1 →
                  (Summable fun j => min 1 (ε * 2 ^ j) * (2 ^ j) ^ (-σ)) ∧
                    ∑' (j : ℕ), min 1 (ε * 2 ^ j) * (2 ^ j) ^ (-σ) ≤ K * ε ^ σ
~~~

**theorem** [`HyperbolicCorners.smoothing_of_shell_bounds`](../HyperbolicCorners/Auto/Dyadic.lean#L109)

~~~lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [CompleteSpace E],
    ∃ K,
      0 < K ∧
        ∀ (ε C : ℝ),
          0 < ε →
            ε ≤ 1 →
              0 ≤ C →
                ∀ (low : E) (shell : ℕ → E),
                  ‖low‖ ≤ C * ε →
                    (∀ (j : ℕ), ‖shell j‖ ≤ C * (min 1 (ε * 2 ^ j) * (2 ^ j) ^ (-(1 / 64)))) →
                      Summable shell ∧ ‖low + ∑' (j : ℕ), shell j‖ ≤ K * C * ε ^ (1 / 64)
~~~

## Elementary

**private theorem** [`HyperbolicCorners.box_measure`](../HyperbolicCorners/Auto/Elementary.lean#L15)

~~~lean
  ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → MeasureTheory.volume.real (Set.Icc 0 a ×ˢ Set.Icc 0 b) = a * b
~~~

**theorem** [`HyperbolicCorners.area_upper_at_scale`](../HyperbolicCorners/Auto/Elementary.lean#L24)

~~~lean
  ∀ {R t : ℝ},
    0 < t →
      t ≤ R →
        1 / t ≤ R →
          ∀ {A : Set (ℝ × ℝ)},
            HyperbolicCorners.Admissible R A →
              MeasureTheory.volume.real A ≤ R ^ 2 - (R - t) * (R - 1 / t) / 3
~~~

**theorem** [`HyperbolicCorners.elementary_upper`](../HyperbolicCorners/Auto/Elementary.lean#L77)

~~~lean
  ∀ {R : ℝ}, 1 ≤ R → HyperbolicCorners.M R ≤ R ^ 2 - (R - 1) ^ 2 / 3
~~~

## Entropy

**structure** [`HyperbolicCorners.EntropyData`](../HyperbolicCorners/Auto/Entropy.lean#L28)

~~~lean
  ℕ → ℝ → ℝ → Type
~~~

**theorem** [`HyperbolicCorners.sum_windows_le`](../HyperbolicCorners/Auto/Entropy.lean#L44)

~~~lean
  ∀ (F : ℕ → ℝ) {B : ℝ},
    (∀ (i j : ℕ), F i - F j ≤ B) → ∀ (n w : ℕ), ∑ j ∈ Finset.range n, (F j - F (j + w)) ≤ ↑w * B
~~~

**theorem** [`HyperbolicCorners.entropy_bound`](../HyperbolicCorners/Auto/Entropy.lean#L68)

~~~lean
  ∀ {n : ℕ} {δ K : ℝ},
    0 ≤ K → ∀ (e : HyperbolicCorners.EntropyData n δ K), ↑n ≤ 2 * K ^ 2 * Real.log (3 / δ) ^ 2
~~~

**def** [`HyperbolicCorners.entropyGap`](../HyperbolicCorners/Auto/Entropy.lean#L104)

~~~lean
  ℝ → ℝ → ℝ
~~~

**theorem** [`HyperbolicCorners.entropyGap_nonneg`](../HyperbolicCorners/Auto/Entropy.lean#L107)

~~~lean
  ∀ {q p : ℝ}, 0 ≤ q → 0 < p → 0 ≤ HyperbolicCorners.entropyGap q p
~~~

**theorem** [`HyperbolicCorners.log_two_le_three_quarters`](../HyperbolicCorners/Auto/Entropy.lean#L120)

~~~lean
  Real.log 2 ≤ 3 / 4
~~~

**theorem** [`HyperbolicCorners.entropyGap_low`](../HyperbolicCorners/Auto/Entropy.lean#L129)

~~~lean
  ∀ {q p : ℝ}, 0 ≤ q → 0 < p → q ≤ p / 2 → p / 8 ≤ HyperbolicCorners.entropyGap q p
~~~

**theorem** [`HyperbolicCorners.entropyGap_eq`](../HyperbolicCorners/Auto/Entropy.lean#L144)

~~~lean
  ∀ {q p : ℝ},
    0 ≤ q →
      0 < p →
        HyperbolicCorners.entropyGap q p =
          q * Real.log q - p * Real.log p - (Real.log p + 1) * (q - p)
~~~

**theorem** [`HyperbolicCorners.parent_entropy_loss`](../HyperbolicCorners/Auto/Entropy.lean#L162)

~~~lean
  ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ] {q : Ω → ℝ} {β p : ℝ},
    0 < p →
      β ≤ p / 2 →
        (∀ (x : Ω), 0 ≤ q x) →
          Measurable q →
            MeasureTheory.Integrable q μ →
              MeasureTheory.Integrable (fun x => q x * Real.log (q x)) μ →
                ∫ (x : Ω), q x ∂μ = μ.real Set.univ * p →
                  μ.real {x | q x < β} * (p / 8) ≤ ∫ (x : Ω), q x * Real.log (q x) - p * Real.log p ∂μ
~~~

**theorem** [`HyperbolicCorners.parent_displacement_bound`](../HyperbolicCorners/Auto/Entropy.lean#L194)

~~~lean
  ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ] {q : Ω → ℝ} {β p b C : ℝ},
    0 < p →
      β ≤ p / 2 →
        0 < b →
          0 ≤ C →
            (∀ (x : Ω), 0 ≤ q x) →
              Measurable q →
                MeasureTheory.Integrable q μ →
                  MeasureTheory.Integrable (fun x => q x * Real.log (q x)) μ →
                    ∫ (x : Ω), q x ∂μ = μ.real Set.univ * p →
                      μ.real Set.univ = 32 * b →
                        C / b * (p * μ.real Set.univ) * μ.real {x | q x < β} ≤
                          256 * C * ∫ (x : Ω), q x * Real.log (q x) - p * Real.log p ∂μ
~~~

**theorem** [`HyperbolicCorners.rare_low_density`](../HyperbolicCorners/Auto/Entropy.lean#L217)

~~~lean
  ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {Q₁ Q₂ : Ω → ℝ} {β : ℝ},
    0 < β →
      (∀ (x : Ω), 0 ≤ Q₁ x) →
        (∀ (x : Ω), 0 ≤ Q₂ x) →
          Measurable Q₁ →
            Measurable Q₂ →
              MeasureTheory.Integrable (fun x => Q₁ x * Q₂ x) μ →
                ∫ (x : Ω), Q₁ x * Q₂ x ∂μ ≤ β ^ 2 / 4 →
                  3 / 4 ≤ μ.real {x | Q₁ x < β} + μ.real {x | Q₂ x < β}
~~~

**theorem** [`HyperbolicCorners.entropy_scale_loss`](../HyperbolicCorners/Auto/Entropy.lean#L260)

~~~lean
  ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {Q₁ Q₂ : Ω → ℝ} {β C Δ₁ Δ₂ : ℝ},
    0 < β →
      (∀ (x : Ω), 0 ≤ Q₁ x) →
        (∀ (x : Ω), 0 ≤ Q₂ x) →
          Measurable Q₁ →
            Measurable Q₂ →
              MeasureTheory.Integrable (fun x => Q₁ x * Q₂ x) μ →
                ∫ (x : Ω), Q₁ x * Q₂ x ∂μ ≤ β ^ 2 / 4 →
                  μ.real {x | Q₁ x < β} ≤ 1 / 8 + C * Δ₁ →
                    μ.real {x | Q₂ x < β} ≤ 1 / 8 + C * Δ₂ → 1 ≤ 2 * C * (Δ₁ + Δ₂)
~~~

**def** [`HyperbolicCorners.gridCost`](../HyperbolicCorners/Auto/Entropy.lean#L276)

~~~lean
  ℝ → ℝ → ℝ
~~~

**theorem** [`HyperbolicCorners.gridCost_pos`](../HyperbolicCorners/Auto/Entropy.lean#L279)

~~~lean
  ∀ {C σ : ℝ}, 1 ≤ C → 0 < HyperbolicCorners.gridCost C σ
~~~

**theorem** [`HyperbolicCorners.choose_mesh`](../HyperbolicCorners/Auto/Entropy.lean#L284)

~~~lean
  ∀ {δ C σ : ℝ},
    0 < δ →
      δ ≤ 1 →
        1 ≤ C →
          0 < σ →
            ∃ d,
              1 ≤ d ∧
                ↑d + 5 ≤ HyperbolicCorners.gridCost C σ * Real.log (3 / δ) ∧
                  C * (2 ^ d)⁻¹ ^ σ ≤ (δ / 96) ^ 2 / 4
~~~

**abbrev** [`HyperbolicCorners.GridSpace`](../HyperbolicCorners/Auto/Entropy.lean#L331)

~~~lean
  Type
~~~

**structure** [`HyperbolicCorners.GridProfile`](../HyperbolicCorners/Auto/Entropy.lean#L338)

~~~lean
  ℝ → Type
~~~

**def** [`HyperbolicCorners.GridProfile.H`](../HyperbolicCorners/Auto/Entropy.lean#L360)

~~~lean
  {δ : ℝ} → HyperbolicCorners.GridProfile δ → ℤ → ℝ
~~~

**theorem** [`HyperbolicCorners.GridProfile.budget`](../HyperbolicCorners/Auto/Entropy.lean#L364)

~~~lean
  ∀ {δ : ℝ} (G : HyperbolicCorners.GridProfile δ),
    0 < δ → ∀ (i : ℤ), -Real.log (3 / δ) ≤ G.H i ∧ G.H i ≤ 0
~~~

**def** [`HyperbolicCorners.GridProfile.sparseMass`](../HyperbolicCorners/Auto/Entropy.lean#L394)

~~~lean
  {δ : ℝ} → HyperbolicCorners.GridProfile δ → ℤ → ℝ → ℝ
~~~

**def** [`HyperbolicCorners.GridProfile.lowMass`](../HyperbolicCorners/Auto/Entropy.lean#L398)

~~~lean
  {δ : ℝ} → HyperbolicCorners.GridProfile δ → ℤ → ℤ → ℝ → ℝ
~~~

**theorem** [`HyperbolicCorners.GridProfile.sparseMass_le`](../HyperbolicCorners/Auto/Entropy.lean#L402)

~~~lean
  ∀ {δ : ℝ} (G : HyperbolicCorners.GridProfile δ), 0 < δ → ∀ (j : ℤ), G.sparseMass j (δ / 96) ≤ 1 / 16
~~~

**theorem** [`HyperbolicCorners.GridProfile.lowMass_nonneg`](../HyperbolicCorners/Auto/Entropy.lean#L424)

~~~lean
  ∀ {δ : ℝ} (G : HyperbolicCorners.GridProfile δ) (i j : ℤ) (β : ℝ), 0 ≤ G.lowMass i j β
~~~

**theorem** [`HyperbolicCorners.GridProfile.lowMass_le`](../HyperbolicCorners/Auto/Entropy.lean#L431)

~~~lean
  ∀ {δ : ℝ} (G : HyperbolicCorners.GridProfile δ) {i j : ℤ},
    i ≤ j → ∀ (β : ℝ), G.lowMass i j β ≤ 8 * (G.H i - G.H j)
~~~

**theorem** [`HyperbolicCorners.GridProfile.antitone`](../HyperbolicCorners/Auto/Entropy.lean#L465)

~~~lean
  ∀ {δ : ℝ} (G : HyperbolicCorners.GridProfile δ), Antitone G.H
~~~

**def** [`HyperbolicCorners.GridProfile.passageBound`](../HyperbolicCorners/Auto/Entropy.lean#L471)

~~~lean
  {δ : ℝ} → HyperbolicCorners.GridProfile δ → ℤ → ℤ → ℝ → ℝ
~~~

**theorem** [`HyperbolicCorners.GridProfile.passageBound_le`](../HyperbolicCorners/Auto/Entropy.lean#L474)

~~~lean
  ∀ {δ : ℝ} (G : HyperbolicCorners.GridProfile δ) {C : ℝ},
    0 < δ → 0 ≤ C → ∀ {i j : ℤ}, i ≤ j → G.passageBound i j C ≤ 1 / 8 + 256 * C * (G.H i - G.H j)
~~~

**abbrev** [`HyperbolicCorners.SampleSpace`](../HyperbolicCorners/Auto/Entropy.lean#L482)

~~~lean
  Type
~~~

**structure** [`HyperbolicCorners.DisplacementLaw`](../HyperbolicCorners/Auto/Entropy.lean#L489)

~~~lean
  {δ : ℝ} →
    HyperbolicCorners.GridProfile δ →
      ℤ →
        ℤ →
          ℝ →
            ℝ →
              MeasureTheory.Measure HyperbolicCorners.SampleSpace →
                (HyperbolicCorners.SampleSpace → ℝ) → Type
~~~

**theorem** [`HyperbolicCorners.DisplacementLaw.passage`](../HyperbolicCorners/Auto/Entropy.lean#L509)

~~~lean
  ∀ {δ : ℝ} {G : HyperbolicCorners.GridProfile δ} {i j : ℤ} {b C : ℝ}
    {μ : MeasureTheory.Measure HyperbolicCorners.SampleSpace} [MeasureTheory.IsProbabilityMeasure μ]
    {Q : HyperbolicCorners.SampleSpace → ℝ} (law : HyperbolicCorners.DisplacementLaw G i j b C μ Q),
    0 < b → μ.real {x | Q x < δ / 96} ≤ G.passageBound i j C
~~~

**structure** [`HyperbolicCorners.ScaleData`](../HyperbolicCorners/Auto/Entropy.lean#L550)

~~~lean
  {δ : ℝ} → ℝ → ℝ → HyperbolicCorners.GridProfile δ → HyperbolicCorners.GridProfile δ → ℕ → ℕ → Type
~~~

**structure** [`HyperbolicCorners.GridData`](../HyperbolicCorners/Auto/Entropy.lean#L565)

~~~lean
  ℕ → ℝ → ℝ → ℝ → Type
~~~

**def** [`HyperbolicCorners.GridData.toEntropyData`](../HyperbolicCorners/Auto/Entropy.lean#L572)

~~~lean
  {n : ℕ} →
    {δ C σ : ℝ} →
      HyperbolicCorners.GridData n δ C σ →
        0 < δ →
          δ ≤ 1 → 1 ≤ C → 0 < σ → HyperbolicCorners.EntropyData n δ (HyperbolicCorners.gridCost C σ)
~~~

**theorem** [`HyperbolicCorners.grid_bound`](../HyperbolicCorners/Auto/Entropy.lean#L596)

~~~lean
  ∀ {n : ℕ} {δ C σ : ℝ} (g : HyperbolicCorners.GridData n δ C σ),
    0 < δ → δ ≤ 1 → 1 ≤ C → 0 < σ → ↑n ≤ 2 * HyperbolicCorners.gridCost C σ ^ 2 * Real.log (3 / δ) ^ 2
~~~

## Expansion

**private abbrev** [`HyperbolicCorners.Fourier.Pair`](../HyperbolicCorners/Auto/Expansion.lean#L23)

~~~lean
  Type
~~~

**private def** [`HyperbolicCorners.Fourier.doubled`](../HyperbolicCorners/Auto/Expansion.lean#L28)

~~~lean
  (ℝ → ℝ → ℂ) →
    (ℝ → ℝ → ℂ) →
      HyperbolicCorners.Fourier.Pair →
        HyperbolicCorners.Fourier.Pair × HyperbolicCorners.Fourier.Pair → ℂ
~~~

**private theorem** [`HyperbolicCorners.Fourier.meas_double`](../HyperbolicCorners/Auto/Expansion.lean#L31)

~~~lean
  ∀ {F : HyperbolicCorners.Fourier.Pair → HyperbolicCorners.Fourier.Pair → ℂ},
    Measurable (Function.uncurry F) → Measurable fun z => F z.1 z.2.2 * star (F z.1 (z.2.2 - z.2.1))
~~~

**private theorem** [`HyperbolicCorners.Fourier.doubled_meas`](../HyperbolicCorners/Auto/Expansion.lean#L37)

~~~lean
  ∀ {m : ℝ} {c d : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      HyperbolicCorners.Fourier.Coeff d m →
        Measurable (Function.uncurry (HyperbolicCorners.Fourier.doubled c d))
~~~

**private theorem** [`HyperbolicCorners.Fourier.doubled_int`](../HyperbolicCorners/Auto/Expansion.lean#L41)

~~~lean
  ∀ {m : ℝ} {c d : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      HyperbolicCorners.Fourier.Coeff d m →
        MeasureTheory.Integrable (Function.uncurry (HyperbolicCorners.Fourier.doubled c d))
          (MeasureTheory.volume.prod (MeasureTheory.volume.prod MeasureTheory.volume))
~~~

**private theorem** [`HyperbolicCorners.Fourier.doubled_at`](../HyperbolicCorners/Auto/Expansion.lean#L82)

~~~lean
  ∀ {c d : ℝ → ℝ → ℂ} (p : HyperbolicCorners.Fourier.Pair),
    MeasureTheory.Integrable (HyperbolicCorners.Fourier.doubled c d p)
        (MeasureTheory.volume.prod MeasureTheory.volume) →
      ↑(‖HyperbolicCorners.Fourier.piece c d p‖ ^ 2) =
        ∫ (z : HyperbolicCorners.Fourier.Pair × HyperbolicCorners.Fourier.Pair),
          HyperbolicCorners.Fourier.doubled c d p z ∂MeasureTheory.volume.prod MeasureTheory.volume
~~~

**private theorem** [`HyperbolicCorners.Fourier.doubled_space`](../HyperbolicCorners/Auto/Expansion.lean#L101)

~~~lean
  ∀ (c d : ℝ → ℝ → ℂ) (v q : HyperbolicCorners.Fourier.Pair),
    ∫ (p : HyperbolicCorners.Fourier.Pair), HyperbolicCorners.Fourier.doubled c d p (v, q) =
      HyperbolicCorners.Fourier.multiplier q.1 q.2 *
            star (HyperbolicCorners.Fourier.multiplier (q.1 - v.1) (q.2 - v.2)) *
          HyperbolicCorners.Fourier.corr c v.1 v.2 q.1 *
        HyperbolicCorners.Fourier.corr d v.2 v.1 q.2
~~~

**theorem** [`HyperbolicCorners.Fourier.expansion`](../HyperbolicCorners/Auto/Expansion.lean#L126)

~~~lean
  HyperbolicCorners.Fourier.Expansion
~~~

## Fourier

**def** [`HyperbolicCorners.Fourier.window`](../HyperbolicCorners/Auto/Fourier.lean#L30)

~~~lean
  Set ℝ
~~~

**def** [`HyperbolicCorners.Fourier.phase`](../HyperbolicCorners/Auto/Fourier.lean#L33)

~~~lean
  ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
~~~

**def** [`HyperbolicCorners.Fourier.rowPhase`](../HyperbolicCorners/Auto/Fourier.lean#L37)

~~~lean
  ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
~~~

**def** [`HyperbolicCorners.Fourier.rootSum`](../HyperbolicCorners/Auto/Fourier.lean#L41)

~~~lean
  ℝ → ℝ → ℝ
~~~

**def** [`HyperbolicCorners.Fourier.rowDerivative`](../HyperbolicCorners/Auto/Fourier.lean#L43)

~~~lean
  ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
~~~

**def** [`HyperbolicCorners.Fourier.rowCurvature`](../HyperbolicCorners/Auto/Fourier.lean#L47)

~~~lean
  ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
~~~

**private lemma** [`HyperbolicCorners.Fourier.pos`](../HyperbolicCorners/Auto/Fourier.lean#L53)

~~~lean
  ∀ {x : ℝ}, x ∈ HyperbolicCorners.Fourier.window → 0 < x
~~~

**private lemma** [`HyperbolicCorners.Fourier.root_bounds`](../HyperbolicCorners/Auto/Fourier.lean#L56)

~~~lean
  ∀ {x : ℝ}, x ∈ HyperbolicCorners.Fourier.window → 1 / 4 ≤ √x ∧ √x ≤ 2
~~~

**private lemma** [`HyperbolicCorners.Fourier.sum_bounds`](../HyperbolicCorners/Auto/Fourier.lean#L59)

~~~lean
  ∀ {x x' : ℝ},
    x ∈ HyperbolicCorners.Fourier.window →
      x' ∈ HyperbolicCorners.Fourier.window →
        1 / 2 ≤ HyperbolicCorners.Fourier.rootSum x x' ∧ HyperbolicCorners.Fourier.rootSum x x' ≤ 4
~~~

**private lemma** [`HyperbolicCorners.Fourier.sum_pos`](../HyperbolicCorners/Auto/Fourier.lean#L65)

~~~lean
  ∀ {x x' : ℝ},
    x ∈ HyperbolicCorners.Fourier.window →
      x' ∈ HyperbolicCorners.Fourier.window → 0 < HyperbolicCorners.Fourier.rootSum x x'
~~~

**private lemma** [`HyperbolicCorners.Fourier.root_sub`](../HyperbolicCorners/Auto/Fourier.lean#L68)

~~~lean
  ∀ {x x' : ℝ},
    x ∈ HyperbolicCorners.Fourier.window →
      x' ∈ HyperbolicCorners.Fourier.window →
        √x - √x' = (x - x') / HyperbolicCorners.Fourier.rootSum x x'
~~~

**theorem** [`HyperbolicCorners.Fourier.rowPhase_eq`](../HyperbolicCorners/Auto/Fourier.lean#L74)

~~~lean
  ∀ {A x x' : ℝ} (N B y : ℝ),
    x ∈ HyperbolicCorners.Fourier.window →
      x' ∈ HyperbolicCorners.Fourier.window →
        x - A ∈ HyperbolicCorners.Fourier.window →
          x' - A ∈ HyperbolicCorners.Fourier.window →
            HyperbolicCorners.Fourier.rowPhase N A B x x' y =
              HyperbolicCorners.Fourier.phase N A B x y - HyperbolicCorners.Fourier.phase N A B x' y
~~~

**theorem** [`HyperbolicCorners.Fourier.rowPhase_hasDerivAt`](../HyperbolicCorners/Auto/Fourier.lean#L82)

~~~lean
  ∀ {A B x x' y : ℝ} (N : ℝ),
    x ∈ HyperbolicCorners.Fourier.window →
      x' ∈ HyperbolicCorners.Fourier.window →
        x - A ∈ HyperbolicCorners.Fourier.window →
          x' - A ∈ HyperbolicCorners.Fourier.window →
            y ∈ HyperbolicCorners.Fourier.window →
              y - B ∈ HyperbolicCorners.Fourier.window →
                HasDerivAt (HyperbolicCorners.Fourier.rowPhase N A B x x')
                  (HyperbolicCorners.Fourier.rowDerivative N A B x x' y) y
~~~

**theorem** [`HyperbolicCorners.Fourier.rowDerivative_hasDerivAt`](../HyperbolicCorners/Auto/Fourier.lean#L100)

~~~lean
  ∀ {A B x x' y : ℝ} (N : ℝ),
    x ∈ HyperbolicCorners.Fourier.window →
      x' ∈ HyperbolicCorners.Fourier.window →
        x - A ∈ HyperbolicCorners.Fourier.window →
          x' - A ∈ HyperbolicCorners.Fourier.window →
            y ∈ HyperbolicCorners.Fourier.window →
              y - B ∈ HyperbolicCorners.Fourier.window →
                HasDerivAt (HyperbolicCorners.Fourier.rowDerivative N A B x x')
                  (HyperbolicCorners.Fourier.rowCurvature N A B x x' y) y
~~~

**private lemma** [`HyperbolicCorners.Fourier.inv_sum_bounds`](../HyperbolicCorners/Auto/Fourier.lean#L120)

~~~lean
  ∀ {x x' : ℝ},
    x ∈ HyperbolicCorners.Fourier.window →
      x' ∈ HyperbolicCorners.Fourier.window →
        1 / 4 ≤ 1 / HyperbolicCorners.Fourier.rootSum x x' ∧
          1 / HyperbolicCorners.Fourier.rootSum x x' ≤ 2
~~~

**theorem** [`HyperbolicCorners.Fourier.sum_displacement`](../HyperbolicCorners/Auto/Fourier.lean#L126)

~~~lean
  ∀ {A x x' : ℝ},
    x ∈ HyperbolicCorners.Fourier.window →
      x' ∈ HyperbolicCorners.Fourier.window →
        x - A ∈ HyperbolicCorners.Fourier.window →
          x' - A ∈ HyperbolicCorners.Fourier.window →
            |A| / 2 ≤
                |HyperbolicCorners.Fourier.rootSum x x' -
                    HyperbolicCorners.Fourier.rootSum (x - A) (x' - A)| ∧
              |HyperbolicCorners.Fourier.rootSum x x' -
                    HyperbolicCorners.Fourier.rootSum (x - A) (x' - A)| ≤
                4 * |A|
~~~

**theorem** [`HyperbolicCorners.Fourier.rationalize`](../HyperbolicCorners/Auto/Fourier.lean#L147)

~~~lean
  ∀ {B y p q : ℝ},
    0 < p →
      0 < q →
        y ∈ HyperbolicCorners.Fourier.window →
          y - B ∈ HyperbolicCorners.Fourier.window →
            |1 / (p * √y) - 1 / (q * √(y - B))| *
                (p * √y * (q * √(y - B)) * (p * √y + q * √(y - B))) =
              |(q ^ 2 - p ^ 2) * y - B * q ^ 2|
~~~

**theorem** [`HyperbolicCorners.Fourier.affine_sublevel`](../HyperbolicCorners/Auto/Fourier.lean#L163)

~~~lean
  ∀ {A B y ρ m k : ℝ},
    0 < ρ →
      ρ ≤ 1 →
        y ∈ HyperbolicCorners.Fourier.window →
          |A| / 2 ≤ |m| → |B| / 4 ≤ |k| → ρ ≤ |y - k / m| → ρ * (|A| + |B|) ≤ 14 * |m * y - k|
~~~

**private lemma** [`HyperbolicCorners.Fourier.denom_bound`](../HyperbolicCorners/Auto/Fourier.lean#L184)

~~~lean
  ∀ {B y p q : ℝ},
    0 < p →
      0 < q →
        p ≤ 4 →
          q ≤ 4 →
            y ∈ HyperbolicCorners.Fourier.window →
              y - B ∈ HyperbolicCorners.Fourier.window →
                p * √y * (q * √(y - B)) * (p * √y + q * √(y - B)) ≤ 1024
~~~

**private lemma** [`HyperbolicCorners.Fourier.slope_bound`](../HyperbolicCorners/Auto/Fourier.lean#L193)

~~~lean
  ∀ {A x x' : ℝ},
    x ∈ HyperbolicCorners.Fourier.window →
      x' ∈ HyperbolicCorners.Fourier.window →
        x - A ∈ HyperbolicCorners.Fourier.window →
          x' - A ∈ HyperbolicCorners.Fourier.window →
            |A| / 2 ≤
              |HyperbolicCorners.Fourier.rootSum (x - A) (x' - A) ^ 2 -
                  HyperbolicCorners.Fourier.rootSum x x' ^ 2|
~~~

**private lemma** [`HyperbolicCorners.Fourier.intercept_bound`](../HyperbolicCorners/Auto/Fourier.lean#L206)

~~~lean
  ∀ {A x x' : ℝ} (B : ℝ),
    x - A ∈ HyperbolicCorners.Fourier.window →
      x' - A ∈ HyperbolicCorners.Fourier.window →
        |B| / 4 ≤ |B * HyperbolicCorners.Fourier.rootSum (x - A) (x' - A) ^ 2|
~~~

**theorem** [`HyperbolicCorners.Fourier.derivative_sublevel`](../HyperbolicCorners/Auto/Fourier.lean#L214)

~~~lean
  ∀ {A x x' ρ : ℝ} (N B : ℝ),
    0 < ρ →
      ρ ≤ 1 →
        x ∈ HyperbolicCorners.Fourier.window →
          x' ∈ HyperbolicCorners.Fourier.window →
            x - A ∈ HyperbolicCorners.Fourier.window →
              x' - A ∈ HyperbolicCorners.Fourier.window →
                ∃ c,
                  ∀ y ∈ HyperbolicCorners.Fourier.window,
                    y - B ∈ HyperbolicCorners.Fourier.window →
                      ρ ≤ |y - c| →
                        ρ * (|N * A| + |N * B|) * |x - x'| ≤
                          14336 * |HyperbolicCorners.Fourier.rowDerivative N A B x x' y|
~~~

**private lemma** [`HyperbolicCorners.Fourier.cube_displacement`](../HyperbolicCorners/Auto/Fourier.lean#L235)

~~~lean
  ∀ {B y : ℝ},
    y ∈ HyperbolicCorners.Fourier.window →
      y - B ∈ HyperbolicCorners.Fourier.window → |√y ^ 3 - √(y - B) ^ 3| ≤ 24 * |B|
~~~

**private lemma** [`HyperbolicCorners.Fourier.cubic_diff`](../HyperbolicCorners/Auto/Fourier.lean#L254)

~~~lean
  ∀ {A B y p q : ℝ},
    1 / 2 ≤ p →
      1 / 2 ≤ q →
        q ≤ 4 →
          |p - q| ≤ 4 * |A| →
            y ∈ HyperbolicCorners.Fourier.window →
              y - B ∈ HyperbolicCorners.Fourier.window →
                |1 / (q * √(y - B) ^ 3) - 1 / (p * √y ^ 3)| ≤ 1572864 * (|A| + |B|)
~~~

**theorem** [`HyperbolicCorners.Fourier.curvature_le`](../HyperbolicCorners/Auto/Fourier.lean#L288)

~~~lean
  ∀ {A B x x' y : ℝ} (N : ℝ),
    x ∈ HyperbolicCorners.Fourier.window →
      x' ∈ HyperbolicCorners.Fourier.window →
        x - A ∈ HyperbolicCorners.Fourier.window →
          x' - A ∈ HyperbolicCorners.Fourier.window →
            y ∈ HyperbolicCorners.Fourier.window →
              y - B ∈ HyperbolicCorners.Fourier.window →
                |HyperbolicCorners.Fourier.rowCurvature N A B x x' y| ≤
                  786432 * (|N * A| + |N * B|) * |x - x'|
~~~

**theorem** [`HyperbolicCorners.Fourier.row_estimates`](../HyperbolicCorners/Auto/Fourier.lean#L301)

~~~lean
  ∀ {A x x' ρ : ℝ} (N B : ℝ),
    0 < ρ →
      ρ ≤ 1 →
        x ∈ HyperbolicCorners.Fourier.window →
          x' ∈ HyperbolicCorners.Fourier.window →
            x - A ∈ HyperbolicCorners.Fourier.window →
              x' - A ∈ HyperbolicCorners.Fourier.window →
                ∃ c,
                  ∀ y ∈ HyperbolicCorners.Fourier.window,
                    y - B ∈ HyperbolicCorners.Fourier.window →
                      HasDerivAt (HyperbolicCorners.Fourier.rowPhase N A B x x')
                          (HyperbolicCorners.Fourier.rowDerivative N A B x x' y) y ∧
                        HasDerivAt (HyperbolicCorners.Fourier.rowDerivative N A B x x')
                            (HyperbolicCorners.Fourier.rowCurvature N A B x x' y) y ∧
                          |HyperbolicCorners.Fourier.rowCurvature N A B x x' y| ≤
                              786432 * (|N * A| + |N * B|) * |x - x'| ∧
                            (ρ ≤ |y - c| →
                              ρ * (|N * A| + |N * B|) * |x - x'| ≤
                                14336 * |HyperbolicCorners.Fourier.rowDerivative N A B x x' y|)
~~~

## Frames

**abbrev** [`HyperbolicCorners.Shear.Raw`](../HyperbolicCorners/Auto/Frames.lean#L19)

~~~lean
  Type
~~~

**def** [`HyperbolicCorners.Shear.frame`](../HyperbolicCorners/Auto/Frames.lean#L21)

~~~lean
  HyperbolicCorners.Shear.Raw → HyperbolicCorners.Shear.Frame
~~~

**def** [`HyperbolicCorners.Shear.Valid`](../HyperbolicCorners/Auto/Frames.lean#L24)

~~~lean
  HyperbolicCorners.Shear.Raw → Prop
~~~

**def** [`HyperbolicCorners.Shear.Related`](../HyperbolicCorners/Auto/Frames.lean#L26)

~~~lean
  HyperbolicCorners.Shear.Raw → HyperbolicCorners.Shear.Raw → Prop
~~~

**theorem** [`HyperbolicCorners.Shear.measurableSet_valid`](../HyperbolicCorners/Auto/Frames.lean#L28)

~~~lean
  MeasurableSet {x | HyperbolicCorners.Shear.Valid x}
~~~

**def** [`HyperbolicCorners.Shear.Lifts`](../HyperbolicCorners/Auto/Frames.lean#L35)

~~~lean
  (ℝ × ℝ → ℝ × ℝ) → Prop
~~~

## FrequencyLimit

**private theorem** [`HyperbolicCorners.Fourier.frequency_limit`](../HyperbolicCorners/Auto/FrequencyLimit.lean#L22)

~~~lean
  ∀ {c d : ℝ → ℝ → ℂ} {U : Set (ℝ × ℝ)},
    Measurable (Function.uncurry c) →
      Measurable (Function.uncurry d) →
        ∀ {u : ℝ → ℝ},
          MeasureTheory.Integrable u MeasureTheory.volume →
            (∀ (ξ y : ℝ), ‖c ξ y‖ ≤ u ξ) →
              (∀ (ξ x : ℝ), ‖d ξ x‖ ≤ u ξ) →
                IsCompact U →
                  Filter.Tendsto
                    (fun j =>
                      ∫ (p : ℝ × ℝ) in U,
                        HyperbolicCorners.Fourier.piece (HyperbolicCorners.Fourier.trunc (2 ^ j) c)
                          (HyperbolicCorners.Fourier.trunc (2 ^ j) d) p)
                    Filter.atTop (nhds (∫ (p : ℝ × ℝ) in U, HyperbolicCorners.Fourier.piece c d p))
~~~

**theorem** [`HyperbolicCorners.Fourier.tendsto_pair_of_weight`](../HyperbolicCorners/Auto/FrequencyLimit.lean#L76)

~~~lean
  ∀ {A U : Set (ℝ × ℝ)} {w : ℝ → ℂ} {ε : ℝ},
    IsCompact A →
      IsCompact U →
        (∃ z, A ⊆ HyperbolicCorners.Smoothing.box 8 z) →
          Measurable w →
            MeasureTheory.Integrable w MeasureTheory.volume →
              (∀ (x : ℝ),
                  ∫ (ξ : ℝ), w ξ * HyperbolicCorners.Fourier.character (x * ξ) =
                    ↑(HyperbolicCorners.RandomGrid.tent ε x)) →
                Filter.Tendsto
                  (fun j =>
                    ∫ (p : ℝ × ℝ) in U,
                      HyperbolicCorners.Fourier.piece
                        (HyperbolicCorners.Fourier.trunc (2 ^ j)
                          (HyperbolicCorners.Fourier.weighted w (HyperbolicCorners.Fourier.xCoeff A)))
                        (HyperbolicCorners.Fourier.trunc (2 ^ j)
                          (HyperbolicCorners.Fourier.weighted w (HyperbolicCorners.Fourier.yCoeff A)))
                        p)
                  Filter.atTop
                  (nhds
                    ↑(∫ (p : ℝ × ℝ) in U,
                        HyperbolicCorners.Smoothing.smoothed HyperbolicCorners.Fourier.ζLaw A 1 ε p))
~~~

## FromGraph

**theorem** [`HyperbolicCorners.lower_of_graph`](../HyperbolicCorners/Auto/FromGraph.lean#L19)

~~~lean
  ∀ {Q R a : ℝ} {m J : ℕ},
    2 ≤ Q →
      0 ≤ R →
        R ≤ Q ^ (2 * J) →
          0 < a →
            HyperbolicCorners.HasGraph Q a m →
              R ^ 2 * ((a / 10) ^ (2 * J + 1) / (Q ^ m) ^ 5) ≤ HyperbolicCorners.M R
~~~

## FromLaw

**private abbrev** [`HyperbolicCorners.Shear.Bin`](../HyperbolicCorners/Auto/FromLaw.lean#L26)

~~~lean
  ℝ → Type
~~~

**private abbrev** [`HyperbolicCorners.Shear.Cell`](../HyperbolicCorners/Auto/FromLaw.lean#L28)

~~~lean
  ℝ → Type
~~~

**private def** [`HyperbolicCorners.Shear.bin`](../HyperbolicCorners/Auto/FromLaw.lean#L30)

~~~lean
  (Q : ℝ) → ℝ → HyperbolicCorners.Shear.Bin Q
~~~

**private theorem** [`HyperbolicCorners.Shear.bin_val`](../HyperbolicCorners/Auto/FromLaw.lean#L34)

~~~lean
  ∀ {Q x : ℝ}, |x| ≤ Q → ↑(HyperbolicCorners.Shear.bin Q x) = ⌊(x + Q) * (Q ^ 16) ^ 2⌋₊
~~~

**private theorem** [`HyperbolicCorners.Shear.bin_measurable`](../HyperbolicCorners/Auto/FromLaw.lean#L39)

~~~lean
  ∀ (Q : ℝ), Measurable (HyperbolicCorners.Shear.bin Q)
~~~

**private theorem** [`HyperbolicCorners.Shear.bin_close`](../HyperbolicCorners/Auto/FromLaw.lean#L49)

~~~lean
  ∀ {Q x y : ℝ},
    0 < Q →
      |x| ≤ Q →
        |y| ≤ Q →
          HyperbolicCorners.Shear.bin Q x = HyperbolicCorners.Shear.bin Q y →
            |y - x| ≤ 1 / (Q ^ 16) ^ 2
~~~

**private def** [`HyperbolicCorners.Shear.code`](../HyperbolicCorners/Auto/FromLaw.lean#L64)

~~~lean
  (Q : ℝ) → HyperbolicCorners.Shear.Frame → HyperbolicCorners.Shear.Cell Q
~~~

**private theorem** [`HyperbolicCorners.Shear.codeMeasurable`](../HyperbolicCorners/Auto/FromLaw.lean#L67)

~~~lean
  ∀ {Ω : Type} [inst : MeasurableSpace Ω] {rep : Ω → HyperbolicCorners.Shear.Frame},
    HyperbolicCorners.Shear.MeasurableFrame rep →
      ∀ (Q : ℝ), Measurable fun ω => HyperbolicCorners.Shear.code Q (rep ω)
~~~

**private theorem** [`HyperbolicCorners.Shear.codeClose`](../HyperbolicCorners/Auto/FromLaw.lean#L74)

~~~lean
  ∀ {Q : ℝ} {G H : HyperbolicCorners.Shear.Frame},
    0 < Q →
      G.bounded Q →
        H.bounded Q →
          HyperbolicCorners.Shear.code Q G = HyperbolicCorners.Shear.code Q H →
            G.close H (1 / (Q ^ 16) ^ 2)
~~~

**private theorem** [`HyperbolicCorners.Shear.cardCell`](../HyperbolicCorners/Auto/FromLaw.lean#L83)

~~~lean
  ∀ {Q : ℝ}, 4 ≤ Q → ↑(Fintype.card (HyperbolicCorners.Shear.Cell Q)) ≤ Q ^ 204
~~~

**private abbrev** [`HyperbolicCorners.Shear.Label`](../HyperbolicCorners/Auto/FromLaw.lean#L98)

~~~lean
  ℝ → Type
~~~

**private def** [`HyperbolicCorners.Shear.label`](../HyperbolicCorners/Auto/FromLaw.lean#L100)

~~~lean
  {Q : ℝ} → HyperbolicCorners.Shear.Label Q → ℤ
~~~

**private theorem** [`HyperbolicCorners.Shear.label_inj`](../HyperbolicCorners/Auto/FromLaw.lean#L102)

~~~lean
  ∀ (Q : ℝ), Function.Injective HyperbolicCorners.Shear.label
~~~

**private theorem** [`HyperbolicCorners.Shear.label_bound`](../HyperbolicCorners/Auto/FromLaw.lean#L106)

~~~lean
  ∀ {Q : ℝ} (i : HyperbolicCorners.Shear.Label Q),
    0 ≤ 4 * ↑(HyperbolicCorners.Shear.label i) ∧ 4 * ↑(HyperbolicCorners.Shear.label i) ≤ Q ^ 16
~~~

**private theorem** [`HyperbolicCorners.Shear.samplingBudget`](../HyperbolicCorners/Auto/FromLaw.lean#L114)

~~~lean
  ∀ {Q δ : ℝ},
    4 ≤ Q →
      0 < δ →
        2 / δ ≤ Q →
          2 * ↑(Fintype.card (HyperbolicCorners.Shear.Cell Q)) ≤ δ * ↑⌈Q ^ 224⌉₊ ∧
            2 * ↑⌈Q ^ 224⌉₊ ≤ Q ^ 225 ∧
              δ / 32 * Q ^ 16 * (2 * ↑⌈Q ^ 224⌉₊) <
                δ / 2 * ↑(Fintype.card (HyperbolicCorners.Shear.Label Q)) * ↑⌈Q ^ 224⌉₊
~~~

**private def** [`HyperbolicCorners.Shear.event`](../HyperbolicCorners/Auto/FromLaw.lean#L140)

~~~lean
  {Ω : Type} →
    (Ω → HyperbolicCorners.Shear.Frame) → (Q : ℝ) → ℝ → HyperbolicCorners.Shear.Cell Q → Set Ω
~~~

**private theorem** [`HyperbolicCorners.Shear.event_measurable`](../HyperbolicCorners/Auto/FromLaw.lean#L143)

~~~lean
  ∀ {Ω : Type} [inst : MeasurableSpace Ω] {rep : Ω → HyperbolicCorners.Shear.Frame},
    HyperbolicCorners.Shear.MeasurableFrame rep →
      ∀ (Q η : ℝ) (j : HyperbolicCorners.Shear.Cell Q),
        MeasurableSet (HyperbolicCorners.Shear.event rep Q η j)
~~~

**private theorem** [`HyperbolicCorners.Shear.event_mass`](../HyperbolicCorners/Auto/FromLaw.lean#L147)

~~~lean
  ∀ {Ω : Type} [inst : MeasurableSpace Ω] {Q η δ : ℝ} {rep : Ω → HyperbolicCorners.Shear.Frame}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ],
    HyperbolicCorners.Shear.MeasurableFrame rep →
      δ ≤ μ.real {ω | HyperbolicCorners.Shear.Useful Q η (rep ω)} →
        ∀ {f : Ω → Ω},
          MeasureTheory.MeasurePreserving f μ μ →
            δ ≤ ∑ j, μ.real (f ⁻¹' HyperbolicCorners.Shear.event rep Q η j)
~~~

**private theorem** [`HyperbolicCorners.Shear.sample_disjoint`](../HyperbolicCorners/Auto/FromLaw.lean#L160)

~~~lean
  ∀ {Ω : Type} {Q η : ℝ} {N : ℕ} (rep : Ω → HyperbolicCorners.Shear.Frame) (f : Ω → Ω) (s : Fin N → Ω)
    {j k : HyperbolicCorners.Shear.Cell Q} {n : Fin N},
    n ∈ HyperbolicCorners.sampleSet s (f ⁻¹' HyperbolicCorners.Shear.event rep Q η j) →
      n ∈ HyperbolicCorners.sampleSet s (f ⁻¹' HyperbolicCorners.Shear.event rep Q η k) → j = k
~~~

**theorem** [`HyperbolicCorners.Shear.graph_of_law`](../HyperbolicCorners/Auto/FromLaw.lean#L169)

~~~lean
  ∀ {Q α δ : ℝ},
    0 < α →
      0 < δ →
        4 ≤ Q →
          Real.exp α ≤ Q →
            (24 / α) ^ 2 ≤ Q →
              2 / δ ≤ Q →
                HyperbolicCorners.Shear.HasLaw Q α δ → HyperbolicCorners.HasGraph Q (δ / 32) 225
~~~

## Gram

**def** [`HyperbolicCorners.Fourier.kernel`](../HyperbolicCorners/Auto/Gram.lean#L24)

~~~lean
  ℝ → ℝ → ℝ → (ℝ → ℝ → ℂ) → ℝ → ℝ → ℂ
~~~

**def** [`HyperbolicCorners.Fourier.gram`](../HyperbolicCorners/Auto/Gram.lean#L28)

~~~lean
  MeasureTheory.Measure ℝ → (ℝ → ℝ → ℂ) → ℝ → ℝ → ℂ
~~~

**structure** [`HyperbolicCorners.Fourier.RowAmplitude`](../HyperbolicCorners/Auto/Gram.lean#L33)

~~~lean
  ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (ℝ → ℝ → ℂ) → (ℝ → ℝ → ℂ) → Prop
~~~

**theorem** [`HyperbolicCorners.Fourier.gram_measurable`](../HyperbolicCorners/Auto/Gram.lean#L46)

~~~lean
  ∀ {K : ℝ → ℝ → ℂ} (ν : MeasureTheory.Measure ℝ) [MeasureTheory.SFinite ν],
    Measurable (Function.uncurry K) →
      Measurable (Function.uncurry (HyperbolicCorners.Fourier.gram ν K))
~~~

**theorem** [`HyperbolicCorners.Fourier.RowAmplitude.kernel_measurable`](../HyperbolicCorners/Auto/Gram.lean#L58)

~~~lean
  ∀ {A B a b c d C : ℝ} {α dα : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.RowAmplitude A B a b c d C α dα →
      ∀ (N : ℝ), Measurable (Function.uncurry (HyperbolicCorners.Fourier.kernel N A B α))
~~~

**theorem** [`HyperbolicCorners.Fourier.RowAmplitude.kernel_norm`](../HyperbolicCorners/Auto/Gram.lean#L64)

~~~lean
  ∀ {A B a b c d C x : ℝ} {α dα : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.RowAmplitude A B a b c d C α dα →
      ∀ (N : ℝ),
        x ∈ Set.Icc a b →
          ∀ {y : ℝ}, y ∈ Set.Icc c d → ‖HyperbolicCorners.Fourier.kernel N A B α x y‖ ≤ C
~~~

**private theorem** [`HyperbolicCorners.Fourier.RowAmplitude.product_eq`](../HyperbolicCorners/Auto/Gram.lean#L69)

~~~lean
  ∀ {A B a b c d C x x' : ℝ} {α dα : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.RowAmplitude A B a b c d C α dα →
      ∀ (N y : ℝ),
        x ∈ Set.Icc a b →
          x' ∈ Set.Icc a b →
            HyperbolicCorners.Fourier.kernel N A B α x y *
                star (HyperbolicCorners.Fourier.kernel N A B α x' y) =
              α x y * star (α x' y) *
                HyperbolicCorners.Fourier.oscillation
                  (fun z => 2 * Real.pi * HyperbolicCorners.Fourier.rowPhase N A B x x' z) y
~~~

**theorem** [`HyperbolicCorners.Fourier.RowAmplitude.gram_near`](../HyperbolicCorners/Auto/Gram.lean#L85)

~~~lean
  ∀ {A B a b c d C x x' : ℝ} {α dα : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.RowAmplitude A B a b c d C α dα →
      ∀ (N : ℝ),
        x ∈ Set.Icc a b →
          x' ∈ Set.Icc a b →
            ‖HyperbolicCorners.Fourier.gram (MeasureTheory.volume.restrict (Set.Icc c d))
                  (HyperbolicCorners.Fourier.kernel N A B α) x x'‖ ≤
              2 * C ^ 2
~~~

**theorem** [`HyperbolicCorners.Fourier.RowAmplitude.gram_far`](../HyperbolicCorners/Auto/Gram.lean#L99)

~~~lean
  ∀ {N A B a b c d C ρ x x' : ℝ} {α dα : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.RowAmplitude A B a b c d C α dα →
      0 < ρ →
        ρ ≤ 1 →
          1 ≤ ρ ^ 4 * (|N * A| + |N * B|) →
            x ∈ Set.Icc a b →
              x' ∈ Set.Icc a b →
                ρ ≤ |x - x'| →
                  ‖HyperbolicCorners.Fourier.gram (MeasureTheory.volume.restrict (Set.Icc c d))
                        (HyperbolicCorners.Fourier.kernel N A B α) x x'‖ ≤
                    (2 * HyperbolicCorners.Fourier.outerConstant + 2) * (2 * C ^ 2) * ρ
~~~

**private theorem** [`HyperbolicCorners.Fourier.integrate_strip`](../HyperbolicCorners/Auto/Gram.lean#L134)

~~~lean
  ∀ {a b ρ x : ℝ} {f : ℝ → ℂ} {M D : ℝ},
    a ≤ b →
      b - a ≤ 2 →
        0 < ρ →
          0 ≤ M →
            0 ≤ D →
              Measurable f →
                (∀ t ∈ Set.Icc a b, ‖f t‖ ≤ M) →
                  (∀ t ∈ Set.Icc a b, ρ ≤ |x - t| → ‖f t‖ ≤ D * ρ) →
                    MeasureTheory.Integrable f (MeasureTheory.volume.restrict (Set.Icc a b)) ∧
                      ∫ (t : ℝ) in Set.Icc a b, ‖f t‖ ≤ (2 * M + 2 * D) * ρ
~~~

**def** [`HyperbolicCorners.Fourier.gramConstant`](../HyperbolicCorners/Auto/Gram.lean#L174)

~~~lean
  ℝ → ℝ
~~~

**theorem** [`HyperbolicCorners.Fourier.gramConstant_nonneg`](../HyperbolicCorners/Auto/Gram.lean#L177)

~~~lean
  ∀ (C : ℝ), 0 ≤ HyperbolicCorners.Fourier.gramConstant C
~~~

**theorem** [`HyperbolicCorners.Fourier.RowAmplitude.gram_rows`](../HyperbolicCorners/Auto/Gram.lean#L186)

~~~lean
  ∀ {N A B a b c d C ρ : ℝ} {α dα : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.RowAmplitude A B a b c d C α dα →
      0 < ρ →
        ρ ≤ 1 →
          1 ≤ ρ ^ 4 * (|N * A| + |N * B|) →
            have G :=
              HyperbolicCorners.Fourier.gram (MeasureTheory.volume.restrict (Set.Icc c d))
                (HyperbolicCorners.Fourier.kernel N A B α);
            ∀ᵐ (x : ℝ) ∂MeasureTheory.volume.restrict (Set.Icc a b),
              MeasureTheory.Integrable (G x) (MeasureTheory.volume.restrict (Set.Icc a b)) ∧
                ∫ (x' : ℝ) in Set.Icc a b, ‖G x x'‖ ≤ HyperbolicCorners.Fourier.gramConstant C * ρ
~~~

**theorem** [`HyperbolicCorners.Fourier.RowAmplitude.gram_cols`](../HyperbolicCorners/Auto/Gram.lean#L200)

~~~lean
  ∀ {N A B a b c d C ρ : ℝ} {α dα : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.RowAmplitude A B a b c d C α dα →
      0 < ρ →
        ρ ≤ 1 →
          1 ≤ ρ ^ 4 * (|N * A| + |N * B|) →
            have G :=
              HyperbolicCorners.Fourier.gram (MeasureTheory.volume.restrict (Set.Icc c d))
                (HyperbolicCorners.Fourier.kernel N A B α);
            ∀ᵐ (x' : ℝ) ∂MeasureTheory.volume.restrict (Set.Icc a b),
              MeasureTheory.Integrable (fun x => G x x')
                  (MeasureTheory.volume.restrict (Set.Icc a b)) ∧
                ∫ (x : ℝ) in Set.Icc a b, ‖G x x'‖ ≤ HyperbolicCorners.Fourier.gramConstant C * ρ
~~~

**theorem** [`HyperbolicCorners.Fourier.RowAmplitude.gram_form_le`](../HyperbolicCorners/Auto/Gram.lean#L215)

~~~lean
  ∀ {N A B a b c d C ρ : ℝ} {α dα : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.RowAmplitude A B a b c d C α dα →
      0 < ρ →
        ρ ≤ 1 →
          1 ≤ ρ ^ 4 * (|N * A| + |N * B|) →
            ∀ {f : ℝ → ℂ},
              Measurable f →
                MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2)
                    (MeasureTheory.volume.restrict (Set.Icc a b)) →
                  have G :=
                    HyperbolicCorners.Fourier.gram (MeasureTheory.volume.restrict (Set.Icc c d))
                      (HyperbolicCorners.Fourier.kernel N A B α);
                  have μ := MeasureTheory.volume.restrict (Set.Icc a b);
                  ‖∫ (p : ℝ × ℝ), G p.1 p.2 * star (f p.1) * f p.2 ∂μ.prod μ‖ ≤
                    HyperbolicCorners.Fourier.gramConstant C * ρ * ∫ (x : ℝ), ‖f x‖ ^ 2 ∂μ
~~~

## GridProfile

**def** [`HyperbolicCorners.RandomGrid.expanded`](../HyperbolicCorners/Auto/GridProfile.lean#L23)

~~~lean
  ℝ → Set ℝ
~~~

**theorem** [`HyperbolicCorners.RandomGrid.avg_support`](../HyperbolicCorners/Auto/GridProfile.lean#L25)

~~~lean
  ∀ {R h : ℝ},
    0 < h →
      h ≤ R →
        ∀ {f : ℝ → ℝ},
          (∀ x ∉ Set.Icc 0 R, f x = 0) →
            ∀ (s x : ℝ),
              x ∉ HyperbolicCorners.RandomGrid.expanded R →
                HyperbolicCorners.RandomGrid.avg h s f x = 0
~~~

**theorem** [`HyperbolicCorners.RandomGrid.partition_integral`](../HyperbolicCorners/Auto/GridProfile.lean#L40)

~~~lean
  ∀ {h : ℝ},
    0 < h →
      ∀ (s : ℝ) {f : ℝ → ℝ},
        MeasureTheory.Integrable f MeasureTheory.volume →
          ∫ (x : ℝ), f x =
            ∑' (k : ℤ), ∫ (x : ℝ) in HyperbolicCorners.RandomGrid.cell h s (s + ↑k * h), f x
~~~

**theorem** [`HyperbolicCorners.RandomGrid.line_mass`](../HyperbolicCorners/Auto/GridProfile.lean#L60)

~~~lean
  ∀ {R h : ℝ},
    0 < h →
      h ≤ R →
        ∀ {f : ℝ → ℝ},
          MeasureTheory.Integrable f MeasureTheory.volume →
            (∀ x ∉ Set.Icc 0 R, f x = 0) →
              ∀ (s : ℝ),
                ∫ (x : ℝ) in HyperbolicCorners.RandomGrid.expanded R,
                    HyperbolicCorners.RandomGrid.avg h s f x =
                  ∫ (x : ℝ), f x
~~~

**theorem** [`HyperbolicCorners.RandomGrid.line_correction`](../HyperbolicCorners/Auto/GridProfile.lean#L76)

~~~lean
  ∀ {R h H : ℝ},
    0 < h →
      0 < H →
        h ≤ R →
          H ≤ R →
            ∀ {n : ℕ},
              H = ↑n * h →
                ∀ {f : ℝ → ℝ},
                  MeasureTheory.Integrable f MeasureTheory.volume →
                    (∀ x ∉ Set.Icc 0 R, f x = 0) →
                      ∀ (s : ℝ) (w : ℝ → ℝ),
                        MeasureTheory.IntegrableOn
                            (fun x =>
                              w (HyperbolicCorners.RandomGrid.avg H s f x) *
                                (HyperbolicCorners.RandomGrid.avg h s f x -
                                  HyperbolicCorners.RandomGrid.avg H s f x))
                            (HyperbolicCorners.RandomGrid.expanded R) MeasureTheory.volume →
                          ∫ (x : ℝ) in HyperbolicCorners.RandomGrid.expanded R,
                              w (HyperbolicCorners.RandomGrid.avg H s f x) *
                                (HyperbolicCorners.RandomGrid.avg h s f x -
                                  HyperbolicCorners.RandomGrid.avg H s f x) =
                            0
~~~

**theorem** [`HyperbolicCorners.RandomGrid.avg_le_ratio`](../HyperbolicCorners/Auto/GridProfile.lean#L92)

~~~lean
  ∀ {h H : ℝ},
    0 < h →
      0 < H →
        ∀ {n : ℕ},
          H = ↑n * h →
            ∀ (s x : ℝ) {f : ℝ → ℝ},
              MeasureTheory.Integrable f MeasureTheory.volume →
                (∀ (y : ℝ), 0 ≤ f y) →
                  HyperbolicCorners.RandomGrid.avg h s f x ≤
                    H / h * HyperbolicCorners.RandomGrid.avg H s f x
~~~

**theorem** [`HyperbolicCorners.RandomGrid.log_mass_bound`](../HyperbolicCorners/Auto/GridProfile.lean#L103)

~~~lean
  ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → |Real.log p| * p ≤ 1
~~~

**theorem** [`HyperbolicCorners.RandomGrid.correction_bound`](../HyperbolicCorners/Auto/GridProfile.lean#L109)

~~~lean
  ∀ {p q a : ℝ},
    0 ≤ p → p ≤ 1 → 0 ≤ q → 0 ≤ a → q ≤ a * p → |(Real.log p + 1) * (q - p)| ≤ (a + 1) * 2
~~~

**theorem** [`HyperbolicCorners.RandomGrid.family_measurable`](../HyperbolicCorners/Auto/GridProfile.lean#L127)

~~~lean
  ∀ {f : ℝ × ℝ → ℝ},
    Measurable f →
      ∀ (h : ℝ),
        Measurable fun z => HyperbolicCorners.RandomGrid.avg h z.2.1 (fun t => f (z.2.2, t)) z.1
~~~

**structure** [`HyperbolicCorners.RandomGrid.LineFamily`](../HyperbolicCorners/Auto/GridProfile.lean#L147)

~~~lean
  ℝ → ℝ → ℤ → Type
~~~

**def** [`HyperbolicCorners.RandomGrid.mesh`](../HyperbolicCorners/Auto/GridProfile.lean#L160)

~~~lean
  ℤ → ℤ → ℝ
~~~

**theorem** [`HyperbolicCorners.RandomGrid.mesh_pos`](../HyperbolicCorners/Auto/GridProfile.lean#L162)

~~~lean
  ∀ (N i : ℤ), 0 < HyperbolicCorners.RandomGrid.mesh N i
~~~

**theorem** [`HyperbolicCorners.RandomGrid.mesh_ratio`](../HyperbolicCorners/Auto/GridProfile.lean#L164)

~~~lean
  ∀ {i j : ℤ},
    i ≤ j →
      ∀ (N : ℤ),
        ∃ n, HyperbolicCorners.RandomGrid.mesh N j = ↑n * HyperbolicCorners.RandomGrid.mesh N i
~~~

**theorem** [`HyperbolicCorners.RandomGrid.LineFamily.R_pos`](../HyperbolicCorners/Auto/GridProfile.lean#L178)

~~~lean
  ∀ {R δ : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.LineFamily R δ N), 0 < R
~~~

**theorem** [`HyperbolicCorners.RandomGrid.LineFamily.mesh_le`](../HyperbolicCorners/Auto/GridProfile.lean#L181)

~~~lean
  ∀ {R δ : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.LineFamily R δ N) (i : ℤ),
    HyperbolicCorners.RandomGrid.mesh N i ≤ R
~~~

**theorem** [`HyperbolicCorners.RandomGrid.LineFamily.slice_integrable`](../HyperbolicCorners/Auto/GridProfile.lean#L184)

~~~lean
  ∀ {R δ : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.LineFamily R δ N) (u : ℝ),
    MeasureTheory.Integrable (fun x => D.f (u, x)) MeasureTheory.volume
~~~

**def** [`HyperbolicCorners.RandomGrid.LineFamily.ν`](../HyperbolicCorners/Auto/GridProfile.lean#L193)

~~~lean
  {R δ : ℝ} →
    {N : ℤ} →
      HyperbolicCorners.RandomGrid.LineFamily R δ N →
        MeasureTheory.Measure HyperbolicCorners.GridSpace
~~~

**instance** [`HyperbolicCorners.RandomGrid.LineFamily.finite_ν`](../HyperbolicCorners/Auto/GridProfile.lean#L195)

~~~lean
  ∀ {R δ : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.LineFamily R δ N),
    MeasureTheory.IsFiniteMeasure D.ν
~~~

**theorem** [`HyperbolicCorners.RandomGrid.LineFamily.volume_ν`](../HyperbolicCorners/Auto/GridProfile.lean#L200)

~~~lean
  ∀ {R δ : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.LineFamily R δ N), D.ν.real Set.univ ≤ 3 / δ
~~~

**def** [`HyperbolicCorners.RandomGrid.LineFamily.F`](../HyperbolicCorners/Auto/GridProfile.lean#L213)

~~~lean
  {R δ : ℝ} →
    {N : ℤ} → HyperbolicCorners.RandomGrid.LineFamily R δ N → ℤ → HyperbolicCorners.GridSpace → ℝ
~~~

**theorem** [`HyperbolicCorners.RandomGrid.LineFamily.measurable_F`](../HyperbolicCorners/Auto/GridProfile.lean#L215)

~~~lean
  ∀ {R δ : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.LineFamily R δ N) (i : ℤ), Measurable (D.F i)
~~~

**theorem** [`HyperbolicCorners.RandomGrid.LineFamily.F_range`](../HyperbolicCorners/Auto/GridProfile.lean#L217)

~~~lean
  ∀ {R δ : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.LineFamily R δ N) (i : ℤ)
    (z : HyperbolicCorners.GridSpace), 0 ≤ D.F i z ∧ D.F i z ≤ 1
~~~

**theorem** [`HyperbolicCorners.RandomGrid.LineFamily.F_int`](../HyperbolicCorners/Auto/GridProfile.lean#L220)

~~~lean
  ∀ {R δ : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.LineFamily R δ N) (i : ℤ),
    MeasureTheory.Integrable (D.F i) D.ν
~~~

**theorem** [`HyperbolicCorners.RandomGrid.LineFamily.F_entropy`](../HyperbolicCorners/Auto/GridProfile.lean#L226)

~~~lean
  ∀ {R δ : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.LineFamily R δ N) (i : ℤ),
    MeasureTheory.Integrable (fun z => D.F i z * Real.log (D.F i z)) D.ν
~~~

**theorem** [`HyperbolicCorners.RandomGrid.LineFamily.F_mass`](../HyperbolicCorners/Auto/GridProfile.lean#L232)

~~~lean
  ∀ {R δ : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.LineFamily R δ N) (i : ℤ),
    ∫ (z : HyperbolicCorners.GridSpace), D.F i z ∂D.ν = 1
~~~

**theorem** [`HyperbolicCorners.RandomGrid.LineFamily.F_ratio`](../HyperbolicCorners/Auto/GridProfile.lean#L239)

~~~lean
  ∀ {R δ : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.LineFamily R δ N) {i j : ℤ},
    i ≤ j →
      ∀ (z : HyperbolicCorners.GridSpace),
        D.F i z ≤
          HyperbolicCorners.RandomGrid.mesh N j / HyperbolicCorners.RandomGrid.mesh N i * D.F j z
~~~

**theorem** [`HyperbolicCorners.RandomGrid.LineFamily.F_zero`](../HyperbolicCorners/Auto/GridProfile.lean#L245)

~~~lean
  ∀ {R δ : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.LineFamily R δ N) {i j : ℤ},
    i ≤ j → ∀ (z : HyperbolicCorners.GridSpace), D.F j z = 0 → D.F i z = 0
~~~

**theorem** [`HyperbolicCorners.RandomGrid.LineFamily.correction_int`](../HyperbolicCorners/Auto/GridProfile.lean#L250)

~~~lean
  ∀ {R δ : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.LineFamily R δ N) {i j : ℤ},
    i ≤ j → MeasureTheory.Integrable (fun z => (Real.log (D.F j z) + 1) * (D.F i z - D.F j z)) D.ν
~~~

**theorem** [`HyperbolicCorners.RandomGrid.LineFamily.correction_zero`](../HyperbolicCorners/Auto/GridProfile.lean#L259)

~~~lean
  ∀ {R δ : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.LineFamily R δ N) {i j : ℤ},
    i ≤ j →
      ∫ (z : HyperbolicCorners.GridSpace), (Real.log (D.F j z) + 1) * (D.F i z - D.F j z) ∂D.ν = 0
~~~

**def** [`HyperbolicCorners.RandomGrid.LineFamily.toProfile`](../HyperbolicCorners/Auto/GridProfile.lean#L273)

~~~lean
  {R δ : ℝ} →
    {N : ℤ} → HyperbolicCorners.RandomGrid.LineFamily R δ N → HyperbolicCorners.GridProfile δ
~~~

## GridSmoothing

**theorem** [`HyperbolicCorners.RandomGrid.Source.product`](../HyperbolicCorners/Auto/GridSmoothing.lean#L23)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N) {ν : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure ν] {b ε : ℝ},
    0 < b →
      0 < ε →
        ∀ {k l : ℤ},
          HyperbolicCorners.RandomGrid.mesh N k = ε * b →
            HyperbolicCorners.RandomGrid.mesh N l = ε * b⁻¹ →
              ∫ (w : HyperbolicCorners.SampleSpace),
                  (D.family false).F k (w.1.1 + b * w.2.1, w.2.2.1, w.1.2) *
                    (D.family true).F l (w.1.2 + b⁻¹ / w.2.1, w.2.2.2, w.1.1) ∂D.sample ν =
                (MeasureTheory.volume.real D.A)⁻¹ *
                  ∫ (p : ℝ × ℝ) in D.A, HyperbolicCorners.Smoothing.smoothed ν D.A b ε p
~~~

## IntegralPlancherel

**theorem** [`Auto.integral_fourier_smul_eq_of_integrable`](../HyperbolicCorners/Auto/IntegralPlancherel.lean#L60)

~~~lean
  ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
    [inst_2 : FiniteDimensional ℝ V] [inst_3 : MeasurableSpace V] [inst_4 : BorelSpace V]
    (g : SchwartzMap V ℂ) {f : V → ℂ},
    MeasureTheory.Integrable f MeasureTheory.volume →
      ∫ (x : V), FourierTransform.fourier (⇑g) x • f x = ∫ (ξ : V), g ξ • FourierTransform.fourier f ξ
~~~

**theorem** [`Auto.continuous_fourier_of_integrable`](../HyperbolicCorners/Auto/IntegralPlancherel.lean#L73)

~~~lean
  ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
    [inst_2 : FiniteDimensional ℝ V] [inst_3 : MeasurableSpace V] [inst_4 : BorelSpace V] {f : V → ℂ},
    MeasureTheory.Integrable f MeasureTheory.volume → Continuous (FourierTransform.fourier f)
~~~

**theorem** [`Auto.fourierLp_ae_eq_fourier`](../HyperbolicCorners/Auto/IntegralPlancherel.lean#L79)

~~~lean
  ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
    [inst_2 : FiniteDimensional ℝ V] [inst_3 : MeasurableSpace V] [inst_4 : BorelSpace V] {f : V → ℂ},
    MeasureTheory.Integrable f MeasureTheory.volume →
      ∀ (hf2 : MeasureTheory.MemLp f 2 MeasureTheory.volume),
        ↑↑(FourierTransform.fourier (MeasureTheory.MemLp.toLp f hf2)) =ᵐ[MeasureTheory.volume]
          FourierTransform.fourier f
~~~

**theorem** [`Auto.memLp_two_fourier`](../HyperbolicCorners/Auto/IntegralPlancherel.lean#L101)

~~~lean
  ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
    [inst_2 : FiniteDimensional ℝ V] [inst_3 : MeasurableSpace V] [inst_4 : BorelSpace V] {f : V → ℂ},
    MeasureTheory.Integrable f MeasureTheory.volume →
      MeasureTheory.MemLp f 2 MeasureTheory.volume →
        MeasureTheory.MemLp (FourierTransform.fourier f) 2 MeasureTheory.volume
~~~

**theorem** [`Auto.eLpNorm_two_fourier`](../HyperbolicCorners/Auto/IntegralPlancherel.lean#L106)

~~~lean
  ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
    [inst_2 : FiniteDimensional ℝ V] [inst_3 : MeasurableSpace V] [inst_4 : BorelSpace V] {f : V → ℂ},
    MeasureTheory.Integrable f MeasureTheory.volume →
      MeasureTheory.MemLp f 2 MeasureTheory.volume →
        MeasureTheory.eLpNorm (FourierTransform.fourier f) 2 MeasureTheory.volume =
          MeasureTheory.eLpNorm f 2 MeasureTheory.volume
~~~

**theorem** [`Auto.integral_conj_mul_fourier`](../HyperbolicCorners/Auto/IntegralPlancherel.lean#L115)

~~~lean
  ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
    [inst_2 : FiniteDimensional ℝ V] [inst_3 : MeasurableSpace V] [inst_4 : BorelSpace V]
    {f g : V → ℂ},
    MeasureTheory.Integrable f MeasureTheory.volume →
      MeasureTheory.MemLp f 2 MeasureTheory.volume →
        MeasureTheory.Integrable g MeasureTheory.volume →
          MeasureTheory.MemLp g 2 MeasureTheory.volume →
            ∫ (ξ : V), (starRingEnd ℂ) (FourierTransform.fourier f ξ) * FourierTransform.fourier g ξ =
              ∫ (x : V), (starRingEnd ℂ) (f x) * g x
~~~

**theorem** [`Auto.integral_mul_conj_fourier`](../HyperbolicCorners/Auto/IntegralPlancherel.lean#L137)

~~~lean
  ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
    [inst_2 : FiniteDimensional ℝ V] [inst_3 : MeasurableSpace V] [inst_4 : BorelSpace V]
    {f g : V → ℂ},
    MeasureTheory.Integrable f MeasureTheory.volume →
      MeasureTheory.MemLp f 2 MeasureTheory.volume →
        MeasureTheory.Integrable g MeasureTheory.volume →
          MeasureTheory.MemLp g 2 MeasureTheory.volume →
            ∫ (ξ : V), FourierTransform.fourier f ξ * (starRingEnd ℂ) (FourierTransform.fourier g ξ) =
              ∫ (x : V), f x * (starRingEnd ℂ) (g x)
~~~

**theorem** [`Auto.integral_norm_sq_fourier`](../HyperbolicCorners/Auto/IntegralPlancherel.lean#L144)

~~~lean
  ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
    [inst_2 : FiniteDimensional ℝ V] [inst_3 : MeasurableSpace V] [inst_4 : BorelSpace V] {f : V → ℂ},
    MeasureTheory.Integrable f MeasureTheory.volume →
      MeasureTheory.MemLp f 2 MeasureTheory.volume →
        ∫ (ξ : V), ‖FourierTransform.fourier f ξ‖ ^ 2 = ∫ (x : V), ‖f x‖ ^ 2
~~~

## Invariance

**private theorem** [`HyperbolicCorners.Shear.mp_image`](../HyperbolicCorners/Auto/Invariance.lean#L17)

~~~lean
  ∀ {e : HyperbolicCorners.Shear.Raw ≃ᵐ HyperbolicCorners.Shear.Raw},
    MeasureTheory.MeasurePreserving (⇑e) MeasureTheory.volume MeasureTheory.volume →
      ∀ {s : Set HyperbolicCorners.Shear.Raw},
        MeasurableSet s → MeasureTheory.volume (⇑e '' s) = MeasureTheory.volume s
~~~

**theorem** [`HyperbolicCorners.Shear.Changes.compare`](../HyperbolicCorners/Auto/Invariance.lean#L24)

~~~lean
  ∀ (C : HyperbolicCorners.Shear.Changes) {U V : Set HyperbolicCorners.Shear.Raw},
    MeasurableSet U →
      MeasurableSet V →
        (∀ x ∈ U, HyperbolicCorners.Shear.Valid x) →
          (∀ x ∈ U, ∀ y ∈ U, HyperbolicCorners.Shear.Related x y → x = y) →
            (∀ x ∈ U,
                ∃ y ∈ V, HyperbolicCorners.Shear.Valid y ∧ HyperbolicCorners.Shear.Related x y) →
              MeasureTheory.volume U ≤ MeasureTheory.volume V
~~~

**theorem** [`HyperbolicCorners.Shear.Changes.domain_finite`](../HyperbolicCorners/Auto/Invariance.lean#L69)

~~~lean
  ∀ (C : HyperbolicCorners.Shear.Changes) {T : Set HyperbolicCorners.Shear.Raw},
    MeasurableSet T →
      MeasureTheory.volume T ≠ ⊤ →
        (∀ (x : HyperbolicCorners.Shear.Raw),
            HyperbolicCorners.Shear.Valid x →
              ∃ y ∈ T, HyperbolicCorners.Shear.Valid y ∧ HyperbolicCorners.Shear.Related x y) →
          MeasureTheory.volume HyperbolicCorners.Shear.domain ≠ ⊤
~~~

**def** [`HyperbolicCorners.Shear.chooseFrame`](../HyperbolicCorners/Auto/Invariance.lean#L76)

~~~lean
  HyperbolicCorners.Shear.Raw → HyperbolicCorners.Shear.Raw
~~~

**theorem** [`HyperbolicCorners.Shear.chooseFrame_mem`](../HyperbolicCorners/Auto/Invariance.lean#L80)

~~~lean
  ∀ {x : HyperbolicCorners.Shear.Raw},
    HyperbolicCorners.Shear.Valid x →
      HyperbolicCorners.Shear.chooseFrame x ∈ HyperbolicCorners.Shear.domain
~~~

**theorem** [`HyperbolicCorners.Shear.chooseFrame_related`](../HyperbolicCorners/Auto/Invariance.lean#L84)

~~~lean
  ∀ (x : HyperbolicCorners.Shear.Raw),
    HyperbolicCorners.Shear.Related x (HyperbolicCorners.Shear.chooseFrame x)
~~~

**theorem** [`HyperbolicCorners.Shear.Changes.measurable_choose`](../HyperbolicCorners/Auto/Invariance.lean#L91)

~~~lean
  ∀ (C : HyperbolicCorners.Shear.Changes), Measurable HyperbolicCorners.Shear.chooseFrame
~~~

**def** [`HyperbolicCorners.Shear.latticeLaw`](../HyperbolicCorners/Auto/Invariance.lean#L115)

~~~lean
  MeasureTheory.Measure HyperbolicCorners.Shear.Raw
~~~

**theorem** [`HyperbolicCorners.Shear.latticeLaw_prob`](../HyperbolicCorners/Auto/Invariance.lean#L117)

~~~lean
  MeasureTheory.volume HyperbolicCorners.Shear.domain ≠ 0 →
    MeasureTheory.volume HyperbolicCorners.Shear.domain ≠ ⊤ →
      MeasureTheory.IsProbabilityMeasure HyperbolicCorners.Shear.latticeLaw
~~~

**theorem** [`HyperbolicCorners.Shear.Changes.invariant`](../HyperbolicCorners/Auto/Invariance.lean#L123)

~~~lean
  ∀ (C : HyperbolicCorners.Shear.Changes),
    MeasureTheory.volume HyperbolicCorners.Shear.domain ≠ ⊤ →
      ∀ {S : ℝ × ℝ → ℝ × ℝ},
        HyperbolicCorners.Shear.Lifts S →
          ∃ t,
            MeasureTheory.MeasurePreserving t HyperbolicCorners.Shear.latticeLaw
                HyperbolicCorners.Shear.latticeLaw ∧
              ∀ (x : HyperbolicCorners.Shear.Raw),
                (HyperbolicCorners.Shear.frame (t x)).lattice =
                  S '' (HyperbolicCorners.Shear.frame x).lattice
~~~

## Inversion

**theorem** [`HyperbolicCorners.Fourier.tendsto_pair`](../HyperbolicCorners/Auto/Inversion.lean#L18)

~~~lean
  ∀ {A U : Set (ℝ × ℝ)},
    IsCompact A →
      IsCompact U →
        (∃ z, A ⊆ HyperbolicCorners.Smoothing.box 8 z) →
          ∀ {ε : ℝ},
            0 < ε →
              Filter.Tendsto
                (fun j =>
                  ∫ (p : ℝ × ℝ) in U,
                    HyperbolicCorners.Fourier.piece
                      (HyperbolicCorners.Fourier.trunc (2 ^ j)
                        (HyperbolicCorners.Fourier.weighted (HyperbolicCorners.Fourier.tentWeight ε)
                          (HyperbolicCorners.Fourier.xCoeff A)))
                      (HyperbolicCorners.Fourier.trunc (2 ^ j)
                        (HyperbolicCorners.Fourier.weighted (HyperbolicCorners.Fourier.tentWeight ε)
                          (HyperbolicCorners.Fourier.yCoeff A)))
                      p)
                Filter.atTop
                (nhds
                  ↑(∫ (p : ℝ × ℝ) in U,
                      HyperbolicCorners.Smoothing.smoothed HyperbolicCorners.Fourier.ζLaw A 1 ε p))
~~~

**theorem** [`HyperbolicCorners.Fourier.local_of_frequency_estimate`](../HyperbolicCorners/Auto/Inversion.lean#L29)

~~~lean
  ∀ {C : ℝ},
    (∀ (A U : Set (ℝ × ℝ)),
        IsCompact A →
          (∃ z, A ⊆ HyperbolicCorners.Smoothing.box 8 z) →
            IsCompact U →
              U ⊆ A →
                ∀ (ε η : ℝ),
                  0 < η →
                    η ≤ ε →
                      ε ≤ 1 →
                        ∀ (j : ℕ),
                          ‖HyperbolicCorners.Fourier.approx A U
                                  (HyperbolicCorners.Fourier.tentWeight ε) (2 ^ j) -
                                HyperbolicCorners.Fourier.approx A U
                                  (HyperbolicCorners.Fourier.tentWeight η) (2 ^ j)‖ ≤
                            C * ε ^ (1 / 64) * MeasureTheory.volume.real A) →
      HyperbolicCorners.Smoothing.LocalIndicatorEstimate HyperbolicCorners.Fourier.ζLaw C (1 / 64)
~~~

## Invert

**def** [`HyperbolicCorners.scaleCount`](../HyperbolicCorners/Auto/Invert.lean#L13)

~~~lean
  ℝ → ℕ
~~~

**theorem** [`HyperbolicCorners.count_lower`](../HyperbolicCorners/Auto/Invert.lean#L15)

~~~lean
  ∀ {R : ℝ}, 10 ≤ Real.log R → Real.log R ≤ 2 * ↑(HyperbolicCorners.scaleCount R)
~~~

**theorem** [`HyperbolicCorners.density_inversion`](../HyperbolicCorners/Auto/Invert.lean#L28)

~~~lean
  ∀ {K R δ : ℝ},
    0 < K →
      10 ≤ Real.log R →
        4 * K * Real.log 3 ≤ √(Real.log R) →
          0 < δ →
            δ ≤ 1 →
              ↑(HyperbolicCorners.scaleCount R) ≤ 2 * K ^ 2 * Real.log (3 / δ) ^ 2 →
                δ ≤ Real.exp (-(1 / (4 * K)) * √(Real.log R))
~~~

**theorem** [`HyperbolicCorners.upper_of_scales`](../HyperbolicCorners/Auto/Invert.lean#L42)

~~~lean
  ∀ {K : ℝ},
    0 < K →
      (∀ {R : ℝ},
          1 ≤ R →
            ∀ (A : Set (ℝ × ℝ)),
              IsCompact A →
                A ⊆ Set.Icc 0 R ×ˢ Set.Icc 0 R →
                  HyperbolicCorners.CornerFree A →
                    0 < MeasureTheory.volume.real A →
                      ↑(HyperbolicCorners.scaleCount R) ≤
                        2 * K ^ 2 * Real.log (3 / (MeasureTheory.volume.real A / R ^ 2)) ^ 2) →
        ∃ c R₀,
          0 < c ∧ ∀ (R : ℝ), R₀ ≤ R → HyperbolicCorners.M R ≤ R ^ 2 * Real.exp (-c * √(Real.log R))
~~~

## InvertPiece

**private theorem** [`HyperbolicCorners.Fourier.invert_slice`](../HyperbolicCorners/Auto/InvertPiece.lean#L22)

~~~lean
  ∀ {A : Set (ℝ × ℝ)} {w : ℝ → ℂ} {ε : ℝ},
    Measurable w →
      MeasureTheory.Integrable w MeasureTheory.volume →
        (∀ (x : ℝ),
            ∫ (ξ : ℝ), w ξ * HyperbolicCorners.Fourier.character (x * ξ) =
              ↑(HyperbolicCorners.RandomGrid.tent ε x)) →
          IsCompact A →
            ∀ (x y : ℝ),
              ∫ (ξ : ℝ),
                  HyperbolicCorners.Fourier.weighted w (HyperbolicCorners.Fourier.xCoeff A) ξ y *
                    HyperbolicCorners.Fourier.character (x * ξ) =
                ↑(HyperbolicCorners.Smoothing.conv ε x fun t => A.indicator (fun x => 1) (t, y))
~~~

**private theorem** [`HyperbolicCorners.Fourier.piece_factor`](../HyperbolicCorners/Auto/InvertPiece.lean#L67)

~~~lean
  ∀ {c d : ℝ → ℝ → ℂ},
    Measurable (Function.uncurry c) →
      Measurable (Function.uncurry d) →
        ∀ {u : ℝ → ℝ},
          MeasureTheory.Integrable u MeasureTheory.volume →
            (∀ (ξ y : ℝ), ‖c ξ y‖ ≤ u ξ) →
              (∀ (ξ x : ℝ), ‖d ξ x‖ ≤ u ξ) →
                ∀ (p : ℝ × ℝ),
                  HyperbolicCorners.Fourier.piece c d p =
                    ∫ (t : ℝ),
                      (∫ (ξ : ℝ), c ξ p.2 * HyperbolicCorners.Fourier.character ((p.1 + t) * ξ)) *
                        ∫ (η : ℝ),
                          d η p.1 *
                            HyperbolicCorners.Fourier.character
                              ((p.2 + 1 / t) * η) ∂HyperbolicCorners.Fourier.ζLaw
~~~

**theorem** [`HyperbolicCorners.Fourier.weighted_piece_inverse`](../HyperbolicCorners/Auto/InvertPiece.lean#L105)

~~~lean
  ∀ {A : Set (ℝ × ℝ)} {w : ℝ → ℂ} {ε : ℝ},
    Measurable w →
      MeasureTheory.Integrable w MeasureTheory.volume →
        (∀ (x : ℝ),
            ∫ (ξ : ℝ), w ξ * HyperbolicCorners.Fourier.character (x * ξ) =
              ↑(HyperbolicCorners.RandomGrid.tent ε x)) →
          IsCompact A →
            (∃ z, A ⊆ HyperbolicCorners.Smoothing.box 8 z) →
              ∀ (p : ℝ × ℝ),
                HyperbolicCorners.Fourier.piece
                    (HyperbolicCorners.Fourier.weighted w (HyperbolicCorners.Fourier.xCoeff A))
                    (HyperbolicCorners.Fourier.weighted w (HyperbolicCorners.Fourier.yCoeff A)) p =
                  ↑(HyperbolicCorners.Smoothing.smoothed HyperbolicCorners.Fourier.ζLaw A 1 ε p)
~~~

## Law

**def** [`HyperbolicCorners.Shear.MeasurableFrame`](../HyperbolicCorners/Auto/Law.lean#L27)

~~~lean
  {Ω : Type} → [MeasurableSpace Ω] → (Ω → HyperbolicCorners.Shear.Frame) → Prop
~~~

**def** [`HyperbolicCorners.Shear.Useful`](../HyperbolicCorners/Auto/Law.lean#L33)

~~~lean
  ℝ → ℝ → HyperbolicCorners.Shear.Frame → Prop
~~~

**def** [`HyperbolicCorners.Shear.HasLaw`](../HyperbolicCorners/Auto/Law.lean#L38)

~~~lean
  ℝ → ℝ → ℝ → Prop
~~~

**theorem** [`HyperbolicCorners.Shear.MeasurableFrame.point`](../HyperbolicCorners/Auto/Law.lean#L48)

~~~lean
  ∀ {Ω : Type} [inst : MeasurableSpace Ω] {rep : Ω → HyperbolicCorners.Shear.Frame},
    HyperbolicCorners.Shear.MeasurableFrame rep → ∀ (m n : ℤ), Measurable fun ω => (rep ω).point m n
~~~

**theorem** [`HyperbolicCorners.Shear.MeasurableFrame.hit`](../HyperbolicCorners/Auto/Law.lean#L56)

~~~lean
  ∀ {Ω : Type} [inst : MeasurableSpace Ω] {rep : Ω → HyperbolicCorners.Shear.Frame},
    HyperbolicCorners.Shear.MeasurableFrame rep →
      ∀ {S : Set (ℝ × ℝ)}, MeasurableSet S → MeasurableSet {ω | ((rep ω).lattice ∩ S).Nonempty}
~~~

**theorem** [`HyperbolicCorners.Shear.measurableSet_W`](../HyperbolicCorners/Auto/Law.lean#L71)

~~~lean
  ∀ (Q η : ℝ), MeasurableSet (HyperbolicCorners.Shear.W Q η)
~~~

**theorem** [`HyperbolicCorners.Shear.measurableSet_E`](../HyperbolicCorners/Auto/Law.lean#L76)

~~~lean
  ∀ (Q η : ℝ), MeasurableSet (HyperbolicCorners.Shear.E Q η)
~~~

**theorem** [`HyperbolicCorners.Shear.measurableSet_good`](../HyperbolicCorners/Auto/Law.lean#L81)

~~~lean
  ∀ {Ω : Type} [inst : MeasurableSpace Ω] {rep : Ω → HyperbolicCorners.Shear.Frame},
    HyperbolicCorners.Shear.MeasurableFrame rep →
      ∀ (Q η : ℝ), MeasurableSet {ω | HyperbolicCorners.Shear.Good Q η (rep ω).lattice}
~~~

**theorem** [`HyperbolicCorners.Shear.measurableSet_useful`](../HyperbolicCorners/Auto/Law.lean#L92)

~~~lean
  ∀ {Ω : Type} [inst : MeasurableSpace Ω] {rep : Ω → HyperbolicCorners.Shear.Frame},
    HyperbolicCorners.Shear.MeasurableFrame rep →
      ∀ (Q η : ℝ), MeasurableSet {ω | HyperbolicCorners.Shear.Useful Q η (rep ω)}
~~~

## Localization

**def** [`HyperbolicCorners.Smoothing.conv`](../HyperbolicCorners/Auto/Localization.lean#L26)

~~~lean
  ℝ → ℝ → (ℝ → ℝ) → ℝ
~~~

**def** [`HyperbolicCorners.Smoothing.smoothed`](../HyperbolicCorners/Auto/Localization.lean#L30)

~~~lean
  MeasureTheory.Measure ℝ → Set (ℝ × ℝ) → ℝ → ℝ → ℝ × ℝ → ℝ
~~~

**def** [`HyperbolicCorners.Smoothing.box`](../HyperbolicCorners/Auto/Localization.lean#L35)

~~~lean
  ℝ → ℝ × ℝ → Set (ℝ × ℝ)
~~~

**def** [`HyperbolicCorners.Smoothing.LocalIndicatorEstimate`](../HyperbolicCorners/Auto/Localization.lean#L41)

~~~lean
  MeasureTheory.Measure ℝ → ℝ → ℝ → Prop
~~~

**theorem** [`HyperbolicCorners.Smoothing.tent_zero`](../HyperbolicCorners/Auto/Localization.lean#L50)

~~~lean
  ∀ {h x : ℝ}, 0 < h → h ≤ |x| → HyperbolicCorners.RandomGrid.tent h x = 0
~~~

**theorem** [`HyperbolicCorners.Smoothing.conv_congr`](../HyperbolicCorners/Auto/Localization.lean#L54)

~~~lean
  ∀ {h x : ℝ},
    0 < h →
      ∀ {f g : ℝ → ℝ},
        (∀ (t : ℝ), |t - x| < h → f t = g t) →
          HyperbolicCorners.Smoothing.conv h x f = HyperbolicCorners.Smoothing.conv h x g
~~~

**theorem** [`HyperbolicCorners.Smoothing.conv_eq_zero`](../HyperbolicCorners/Auto/Localization.lean#L64)

~~~lean
  ∀ {h x : ℝ},
    0 < h →
      ∀ {f : ℝ → ℝ}, (∀ (t : ℝ), |t - x| < h → f t = 0) → HyperbolicCorners.Smoothing.conv h x f = 0
~~~

**theorem** [`HyperbolicCorners.Smoothing.corner_margin`](../HyperbolicCorners/Auto/Localization.lean#L71)

~~~lean
  ∀ {A : Set (ℝ × ℝ)},
    IsCompact A →
      HyperbolicCorners.CornerFree A →
        ∃ r,
          0 < r ∧
            ∀ p ∈ A,
              ∀ u ∈ Set.Icc 1 2,
                ∀ (s t : ℝ),
                  |s - (p.1 + u)| < r → |t - (p.2 + 1 / u)| < r → (s, p.2) ∈ A → (p.1, t) ∉ A
~~~

**theorem** [`HyperbolicCorners.Smoothing.vanishing`](../HyperbolicCorners/Auto/Localization.lean#L108)

~~~lean
  ∀ {A : Set (ℝ × ℝ)} {ν : MeasureTheory.Measure ℝ} {ε : ℝ},
    (∀ᵐ (u : ℝ) ∂ν, u ∈ Set.Icc 1 2) →
      IsCompact A →
        HyperbolicCorners.CornerFree A →
          0 < ε → ∃ η, 0 < η ∧ η ≤ ε ∧ ∀ p ∈ A, HyperbolicCorners.Smoothing.smoothed ν A 1 η p = 0
~~~

**theorem** [`HyperbolicCorners.Smoothing.conv_nonneg`](../HyperbolicCorners/Auto/Localization.lean#L133)

~~~lean
  ∀ {h : ℝ},
    0 < h → ∀ (x : ℝ) {f : ℝ → ℝ}, (∀ (t : ℝ), 0 ≤ f t) → 0 ≤ HyperbolicCorners.Smoothing.conv h x f
~~~

**theorem** [`HyperbolicCorners.Smoothing.conv_le_two`](../HyperbolicCorners/Auto/Localization.lean#L138)

~~~lean
  ∀ {h : ℝ},
    0 < h →
      ∀ (x : ℝ) {f : ℝ → ℝ},
        (∀ (t : ℝ), 0 ≤ f t ∧ f t ≤ 1) → HyperbolicCorners.Smoothing.conv h x f ≤ 2
~~~

**theorem** [`HyperbolicCorners.Smoothing.conv_measurable`](../HyperbolicCorners/Auto/Localization.lean#L165)

~~~lean
  ∀ {Ω : Type} [inst : MeasurableSpace Ω] {x : Ω → ℝ},
    Measurable x →
      ∀ (h : ℝ) {f : Ω → ℝ → ℝ},
        Measurable (Function.uncurry f) →
          Measurable fun z => HyperbolicCorners.Smoothing.conv h (x z) (f z)
~~~

**theorem** [`HyperbolicCorners.Smoothing.smoothed_measurable`](../HyperbolicCorners/Auto/Localization.lean#L175)

~~~lean
  ∀ {A : Set (ℝ × ℝ)} {ν : MeasureTheory.Measure ℝ} [MeasureTheory.SFinite ν],
    MeasurableSet A → ∀ (b ε : ℝ), Measurable (HyperbolicCorners.Smoothing.smoothed ν A b ε)
~~~

**theorem** [`HyperbolicCorners.Smoothing.smoothed_nonneg`](../HyperbolicCorners/Auto/Localization.lean#L189)

~~~lean
  ∀ {b ε : ℝ} (ν : MeasureTheory.Measure ℝ) (A : Set (ℝ × ℝ)),
    0 < b → 0 < ε → ∀ (p : ℝ × ℝ), 0 ≤ HyperbolicCorners.Smoothing.smoothed ν A b ε p
~~~

**theorem** [`HyperbolicCorners.Smoothing.smoothed_le_four`](../HyperbolicCorners/Auto/Localization.lean#L198)

~~~lean
  ∀ {ν : MeasureTheory.Measure ℝ} {b ε : ℝ} [MeasureTheory.IsProbabilityMeasure ν] (A : Set (ℝ × ℝ)),
    0 < b → 0 < ε → ∀ (p : ℝ × ℝ), HyperbolicCorners.Smoothing.smoothed ν A b ε p ≤ 4
~~~

**theorem** [`HyperbolicCorners.Smoothing.smoothed_integrable`](../HyperbolicCorners/Auto/Localization.lean#L213)

~~~lean
  ∀ {A U : Set (ℝ × ℝ)} {ν : MeasureTheory.Measure ℝ} {b ε : ℝ}
    [MeasureTheory.IsProbabilityMeasure ν],
    MeasurableSet A →
      IsCompact U →
        0 < b →
          0 < ε →
            MeasureTheory.IntegrableOn (HyperbolicCorners.Smoothing.smoothed ν A b ε) U
              MeasureTheory.volume
~~~

**private def** [`HyperbolicCorners.Smoothing.dilate`](../HyperbolicCorners/Auto/Localization.lean#L223)

~~~lean
  {b : ℝ} → 0 < b → ℝ × ℝ ≃ₜ ℝ × ℝ
~~~

**private theorem** [`HyperbolicCorners.Smoothing.dilate_preserving`](../HyperbolicCorners/Auto/Localization.lean#L231)

~~~lean
  ∀ {b : ℝ} (hb : 0 < b),
    MeasureTheory.MeasurePreserving (⇑(HyperbolicCorners.Smoothing.dilate hb)) MeasureTheory.volume
      MeasureTheory.volume
~~~

**private theorem** [`HyperbolicCorners.Smoothing.dilate_cornerFree`](../HyperbolicCorners/Auto/Localization.lean#L245)

~~~lean
  ∀ {A : Set (ℝ × ℝ)} {b : ℝ} (hb : 0 < b),
    HyperbolicCorners.CornerFree A →
      HyperbolicCorners.CornerFree (⇑(HyperbolicCorners.Smoothing.dilate hb) ⁻¹' A)
~~~

**theorem** [`HyperbolicCorners.Smoothing.conv_scale`](../HyperbolicCorners/Auto/Localization.lean#L254)

~~~lean
  ∀ {b : ℝ},
    0 < b →
      ∀ (ε x : ℝ) (f : ℝ → ℝ),
        HyperbolicCorners.Smoothing.conv (ε * b) (b * x) f =
          HyperbolicCorners.Smoothing.conv ε x fun y => f (b * y)
~~~

**private theorem** [`HyperbolicCorners.Smoothing.smoothed_scale`](../HyperbolicCorners/Auto/Localization.lean#L264)

~~~lean
  ∀ {b : ℝ} (ν : MeasureTheory.Measure ℝ) (A : Set (ℝ × ℝ)) (hb : 0 < b) (ε : ℝ) (p : ℝ × ℝ),
    HyperbolicCorners.Smoothing.smoothed ν A b ε ((HyperbolicCorners.Smoothing.dilate hb) p) =
      HyperbolicCorners.Smoothing.smoothed ν (⇑(HyperbolicCorners.Smoothing.dilate hb) ⁻¹' A) 1 ε p
~~~

**theorem** [`HyperbolicCorners.Smoothing.compact_box`](../HyperbolicCorners/Auto/Localization.lean#L282)

~~~lean
  ∀ (r : ℝ) (z : ℝ × ℝ), IsCompact (HyperbolicCorners.Smoothing.box r z)
~~~

**private theorem** [`HyperbolicCorners.Smoothing.box_volume`](../HyperbolicCorners/Auto/Localization.lean#L285)

~~~lean
  ∀ {r : ℝ},
    0 ≤ r →
      ∀ (z : ℝ × ℝ),
        MeasureTheory.volume (HyperbolicCorners.Smoothing.box r z) = ENNReal.ofReal ((2 * r) ^ 2)
~~~

**private theorem** [`HyperbolicCorners.Smoothing.box_average`](../HyperbolicCorners/Auto/Localization.lean#L291)

~~~lean
  ∀ {r : ℝ},
    0 ≤ r →
      ∀ (A : Set (ℝ × ℝ)) {f : ℝ × ℝ → ENNReal},
        Measurable f →
          ∫⁻ (z : ℝ × ℝ), ∫⁻ (p : ℝ × ℝ) in A ∩ HyperbolicCorners.Smoothing.box r z, f p =
            ENNReal.ofReal ((2 * r) ^ 2) * ∫⁻ (p : ℝ × ℝ) in A, f p
~~~

**private theorem** [`HyperbolicCorners.Smoothing.local_agree`](../HyperbolicCorners/Auto/Localization.lean#L329)

~~~lean
  ∀ {ν : MeasureTheory.Measure ℝ} {ε : ℝ},
    (∀ᵐ (u : ℝ) ∂ν, u ∈ Set.Icc 1 2) →
      0 < ε →
        ε ≤ 1 →
          ∀ (A : Set (ℝ × ℝ)) {p z : ℝ × ℝ},
            p ∈ HyperbolicCorners.Smoothing.box (1 / 2) z →
              HyperbolicCorners.Smoothing.smoothed ν A 1 ε p =
                HyperbolicCorners.Smoothing.smoothed ν (A ∩ HyperbolicCorners.Smoothing.box 8 z) 1 ε p
~~~

**private theorem** [`HyperbolicCorners.Smoothing.local_mass`](../HyperbolicCorners/Auto/Localization.lean#L357)

~~~lean
  ∀ {A : Set (ℝ × ℝ)} {ν : MeasureTheory.Measure ℝ} {C σ ε : ℝ}
    [MeasureTheory.IsProbabilityMeasure ν],
    (∀ᵐ (u : ℝ) ∂ν, u ∈ Set.Icc 1 2) →
      0 < C →
        HyperbolicCorners.Smoothing.LocalIndicatorEstimate ν C σ →
          IsCompact A →
            HyperbolicCorners.CornerFree A →
              0 < ε →
                ε ≤ 1 →
                  ∀ (z : ℝ × ℝ),
                    ∫⁻ (p : ℝ × ℝ) in A ∩ HyperbolicCorners.Smoothing.box (1 / 2) z,
                        ENNReal.ofReal (HyperbolicCorners.Smoothing.smoothed ν A 1 ε p) ≤
                      ENNReal.ofReal (C * ε ^ σ) *
                        MeasureTheory.volume (A ∩ HyperbolicCorners.Smoothing.box 8 z)
~~~

**private theorem** [`HyperbolicCorners.Smoothing.smoothing_one`](../HyperbolicCorners/Auto/Localization.lean#L379)

~~~lean
  ∀ {A : Set (ℝ × ℝ)} {ν : MeasureTheory.Measure ℝ} {C σ ε : ℝ}
    [MeasureTheory.IsProbabilityMeasure ν],
    (∀ᵐ (u : ℝ) ∂ν, u ∈ Set.Icc 1 2) →
      0 < C →
        HyperbolicCorners.Smoothing.LocalIndicatorEstimate ν C σ →
          IsCompact A →
            HyperbolicCorners.CornerFree A →
              0 < ε →
                ε ≤ 1 →
                  ∫ (p : ℝ × ℝ) in A, HyperbolicCorners.Smoothing.smoothed ν A 1 ε p ≤
                    256 * C * ε ^ σ * MeasureTheory.volume.real A
~~~

**theorem** [`HyperbolicCorners.Smoothing.smoothing`](../HyperbolicCorners/Auto/Localization.lean#L405)

~~~lean
  ∀ {A : Set (ℝ × ℝ)} {ν : MeasureTheory.Measure ℝ} {C σ b ε : ℝ}
    [MeasureTheory.IsProbabilityMeasure ν],
    (∀ᵐ (u : ℝ) ∂ν, u ∈ Set.Icc 1 2) →
      0 < C →
        HyperbolicCorners.Smoothing.LocalIndicatorEstimate ν C σ →
          IsCompact A →
            HyperbolicCorners.CornerFree A →
              0 < b →
                0 < ε →
                  ε ≤ 1 →
                    ∫ (p : ℝ × ℝ) in A, HyperbolicCorners.Smoothing.smoothed ν A b ε p ≤
                      256 * C * ε ^ σ * MeasureTheory.volume.real A
~~~

## Lower

**theorem** [`HyperbolicCorners.lower_bound`](../HyperbolicCorners/Auto/Lower.lean#L14)

~~~lean
  ∃ C R₀, 0 < C ∧ ∀ (R : ℝ), R₀ ≤ R → R ^ 2 * Real.exp (-C * √(Real.log R)) ≤ HyperbolicCorners.M R
~~~

## Marked

**private abbrev** [`HyperbolicCorners.Shear.P`](../HyperbolicCorners/Auto/Marked.lean#L27)

~~~lean
  Type
~~~

**private abbrev** [`HyperbolicCorners.Shear.Mat`](../HyperbolicCorners/Auto/Marked.lean#L28)

~~~lean
  Type
~~~

**def** [`HyperbolicCorners.Shear.MatrixBox`](../HyperbolicCorners/Auto/Marked.lean#L31)

~~~lean
  Set ((ℝ × ℝ) × ℝ × ℝ)
~~~

**def** [`HyperbolicCorners.Shear.Marked`](../HyperbolicCorners/Auto/Marked.lean#L36)

~~~lean
  ℝ → ℝ → Set HyperbolicCorners.Shear.Raw
~~~

**private theorem** [`HyperbolicCorners.Shear.measurable_matrixBox`](../HyperbolicCorners/Auto/Marked.lean#L40)

~~~lean
  MeasurableSet HyperbolicCorners.Shear.MatrixBox
~~~

**theorem** [`HyperbolicCorners.Shear.measurableSet_marked`](../HyperbolicCorners/Auto/Marked.lean#L43)

~~~lean
  ∀ {Q η : ℝ},
    MeasurableSet (HyperbolicCorners.Shear.W Q η) →
      MeasurableSet (HyperbolicCorners.Shear.E Q η) →
        MeasurableSet (HyperbolicCorners.Shear.Marked Q η)
~~~

**theorem** [`HyperbolicCorners.Shear.marked_valid`](../HyperbolicCorners/Auto/Marked.lean#L61)

~~~lean
  ∀ {Q η : ℝ} {x : HyperbolicCorners.Shear.Raw},
    x ∈ HyperbolicCorners.Shear.Marked Q η → HyperbolicCorners.Shear.Valid x
~~~

**private def** [`HyperbolicCorners.Shear.height`](../HyperbolicCorners/Auto/Marked.lean#L72)

~~~lean
  ℤ × ℤ → ℝ
~~~

**private def** [`HyperbolicCorners.Shear.rad`](../HyperbolicCorners/Auto/Marked.lean#L73)

~~~lean
  HyperbolicCorners.Shear.P → HyperbolicCorners.Shear.P → ℝ
~~~

**private def** [`HyperbolicCorners.Shear.move`](../HyperbolicCorners/Auto/Marked.lean#L74)

~~~lean
  HyperbolicCorners.Shear.Mat → HyperbolicCorners.Shear.P → ℤ × ℤ → HyperbolicCorners.Shear.P
~~~

**private theorem** [`HyperbolicCorners.Shear.move_eq`](../HyperbolicCorners/Auto/Marked.lean#L77)

~~~lean
  ∀ (g : HyperbolicCorners.Shear.Mat) (z : HyperbolicCorners.Shear.P) (k : ℤ × ℤ),
    HyperbolicCorners.Shear.move g z k = (HyperbolicCorners.Shear.frame (g.1, g.2, z)).point k.1 k.2
~~~

**private theorem** [`HyperbolicCorners.Shear.height_ge`](../HyperbolicCorners/Auto/Marked.lean#L81)

~~~lean
  ∀ {k : ℤ × ℤ}, k ≠ (0, 0) → 1 ≤ HyperbolicCorners.Shear.height k
~~~

**private theorem** [`HyperbolicCorners.Shear.col_bounds`](../HyperbolicCorners/Auto/Marked.lean#L90)

~~~lean
  ∀ {a b m n : ℝ},
    a ∈ Set.Icc (11 / 10) (12 / 10) →
      b ∈ Set.Icc 0 (1 / 10) → (|n| ≤ |m| → |m| ≤ |m * a + n * b|) ∧ |m * a + n * b| ≤ 2 * max |m| |n|
~~~

**private theorem** [`HyperbolicCorners.Shear.move_rad`](../HyperbolicCorners/Auto/Marked.lean#L110)

~~~lean
  ∀ {g : HyperbolicCorners.Shear.Mat},
    g ∈ HyperbolicCorners.Shear.MatrixBox →
      ∀ (z : HyperbolicCorners.Shear.P) (k : ℤ × ℤ),
        HyperbolicCorners.Shear.height k ≤
            HyperbolicCorners.Shear.rad z (HyperbolicCorners.Shear.move g z k) ∧
          HyperbolicCorners.Shear.rad z (HyperbolicCorners.Shear.move g z k) ≤
            2 * HyperbolicCorners.Shear.height k
~~~

**private theorem** [`HyperbolicCorners.Shear.separated`](../HyperbolicCorners/Auto/Marked.lean#L125)

~~~lean
  ∀ {x : HyperbolicCorners.Shear.Raw},
    (x.1, x.2.1) ∈ HyperbolicCorners.Shear.MatrixBox →
      ∀ {p q : HyperbolicCorners.Shear.P},
        p ∈ (HyperbolicCorners.Shear.frame x).lattice →
          q ∈ (HyperbolicCorners.Shear.frame x).lattice → HyperbolicCorners.Shear.rad q p < 1 → p = q
~~~

**theorem** [`HyperbolicCorners.Shear.marked_inj`](../HyperbolicCorners/Auto/Marked.lean#L139)

~~~lean
  ∀ {Q η : ℝ} {x y : HyperbolicCorners.Shear.Raw},
    x ∈ HyperbolicCorners.Shear.Marked Q η →
      y ∈ HyperbolicCorners.Shear.Marked Q η → HyperbolicCorners.Shear.Related x y → x = y
~~~

**private def** [`HyperbolicCorners.Shear.annulus`](../HyperbolicCorners/Auto/Marked.lean#L176)

~~~lean
  HyperbolicCorners.Shear.P → ℤ × ℤ → Set HyperbolicCorners.Shear.P
~~~

**private theorem** [`HyperbolicCorners.Shear.measurable_annulus`](../HyperbolicCorners/Auto/Marked.lean#L179)

~~~lean
  ∀ (z : HyperbolicCorners.Shear.P) (k : ℤ × ℤ), MeasurableSet (HyperbolicCorners.Shear.annulus z k)
~~~

**private def** [`HyperbolicCorners.Shear.kernel`](../HyperbolicCorners/Auto/Marked.lean#L184)

~~~lean
  HyperbolicCorners.Shear.P → ℤ × ℤ → HyperbolicCorners.Shear.P → ENNReal
~~~

**private theorem** [`HyperbolicCorners.Shear.kernel_bound`](../HyperbolicCorners/Auto/Marked.lean#L187)

~~~lean
  ∀ (z y : HyperbolicCorners.Shear.P) (k : ℤ × ℤ),
    HyperbolicCorners.Shear.kernel z k y ≤ ENNReal.ofReal (4 / HyperbolicCorners.Shear.rad z y ^ 2)
~~~

**private theorem** [`HyperbolicCorners.Shear.index_mem`](../HyperbolicCorners/Auto/Marked.lean#L201)

~~~lean
  ∀ {r : ℝ} {a : ℤ}, |↑a| ≤ r → a ∈ Finset.Icc (-⌊r⌋) ⌊r⌋
~~~

**private theorem** [`HyperbolicCorners.Shear.index_card`](../HyperbolicCorners/Auto/Marked.lean#L206)

~~~lean
  ∀ {r : ℝ}, 1 ≤ r → ↑(Finset.Icc (-⌊r⌋) ⌊r⌋).card ≤ 3 * r
~~~

**private theorem** [`HyperbolicCorners.Shear.kernel_sum`](../HyperbolicCorners/Auto/Marked.lean#L213)

~~~lean
  ∀ (z y : HyperbolicCorners.Shear.P), ∑' (k : ℤ × ℤ), HyperbolicCorners.Shear.kernel z k y ≤ 36
~~~

**private def** [`HyperbolicCorners.Shear.Col₁`](../HyperbolicCorners/Auto/Marked.lean#L243)

~~~lean
  Set HyperbolicCorners.Shear.P
~~~

**private def** [`HyperbolicCorners.Shear.Col₂`](../HyperbolicCorners/Auto/Marked.lean#L244)

~~~lean
  Set HyperbolicCorners.Shear.P
~~~

**private theorem** [`HyperbolicCorners.Shear.cols_volume`](../HyperbolicCorners/Auto/Marked.lean#L246)

~~~lean
  MeasureTheory.volume HyperbolicCorners.Shear.Col₁ = ENNReal.ofReal (1 / 100) ∧
    MeasureTheory.volume HyperbolicCorners.Shear.Col₂ = ENNReal.ofReal (1 / 100)
~~~

**private theorem** [`HyperbolicCorners.Shear.matrix_volume`](../HyperbolicCorners/Auto/Marked.lean#L253)

~~~lean
  MeasureTheory.volume HyperbolicCorners.Shear.MatrixBox = ENNReal.ofReal (1 / 10000)
~~~

**private theorem** [`HyperbolicCorners.Shear.translated_column`](../HyperbolicCorners/Auto/Marked.lean#L259)

~~~lean
  ∀ (T : Set HyperbolicCorners.Shear.P) (u : HyperbolicCorners.Shear.P) {a : ℝ},
    a ≠ 0 →
      MeasureTheory.volume {x | a • x + u ∈ T} = ENNReal.ofReal (|a| ^ 2)⁻¹ * MeasureTheory.volume T
~~~

**private theorem** [`HyperbolicCorners.Shear.one_slice`](../HyperbolicCorners/Auto/Marked.lean#L265)

~~~lean
  ∀ (T C : Set HyperbolicCorners.Shear.P) (u v : HyperbolicCorners.Shear.P) {a : ℝ},
    a ≠ 0 →
      ∀ {A : Set HyperbolicCorners.Shear.P},
        (∀ x ∈ A, v ∈ C ∧ a • x + u ∈ T) →
          MeasureTheory.volume A ≤
            C.indicator (fun x => ENNReal.ofReal (|a| ^ 2)⁻¹ * MeasureTheory.volume T) v
~~~

**private theorem** [`HyperbolicCorners.Shear.column_bound`](../HyperbolicCorners/Auto/Marked.lean#L275)

~~~lean
  ∀ {T : Set HyperbolicCorners.Shear.P},
    MeasurableSet T →
      ∀ (z : HyperbolicCorners.Shear.P) {k : ℤ × ℤ},
        k ≠ (0, 0) →
          MeasureTheory.volume
              {g | g ∈ HyperbolicCorners.Shear.MatrixBox ∧ HyperbolicCorners.Shear.move g z k ∈ T} ≤
            ENNReal.ofReal (HyperbolicCorners.Shear.height k ^ 2)⁻¹ * MeasureTheory.volume T
~~~

**private def** [`HyperbolicCorners.Shear.hit`](../HyperbolicCorners/Auto/Marked.lean#L314)

~~~lean
  Set HyperbolicCorners.Shear.P → HyperbolicCorners.Shear.P → ℤ × ℤ → Set HyperbolicCorners.Shear.Mat
~~~

**private theorem** [`HyperbolicCorners.Shear.hit_bound`](../HyperbolicCorners/Auto/Marked.lean#L317)

~~~lean
  ∀ {F : Set HyperbolicCorners.Shear.P},
    MeasurableSet F →
      ∀ (z : HyperbolicCorners.Shear.P) (k : ℤ × ℤ),
        MeasureTheory.volume (HyperbolicCorners.Shear.hit F z k) ≤
          ∫⁻ (y : HyperbolicCorners.Shear.P) in F, HyperbolicCorners.Shear.kernel z k y
~~~

**theorem** [`HyperbolicCorners.Shear.extra_points_bound`](../HyperbolicCorners/Auto/Marked.lean#L330)

~~~lean
  ∀ {F : Set (ℝ × ℝ)},
    MeasurableSet F →
      ∀ (z : ℝ × ℝ),
        MeasureTheory.volume
            {g |
              g ∈ HyperbolicCorners.Shear.MatrixBox ∧
                ∃ m n,
                  (m, n) ≠ (0, 0) ∧ (HyperbolicCorners.Shear.frame (g.1, g.2, z)).point m n ∈ F} ≤
          36 * MeasureTheory.volume F
~~~

**private theorem** [`HyperbolicCorners.Shear.marked_slice`](../HyperbolicCorners/Auto/Marked.lean#L344)

~~~lean
  ∀ {Q η : ℝ},
    MeasurableSet (HyperbolicCorners.Shear.W Q η) →
      MeasurableSet (HyperbolicCorners.Shear.E Q η) →
        MeasureTheory.volume (HyperbolicCorners.Shear.W Q η ∪ HyperbolicCorners.Shear.E Q η) ≤
            1 / 720000 →
          ∀ {z : HyperbolicCorners.Shear.P},
            z ∈ HyperbolicCorners.Shear.W Q η →
              1 / 20000 ≤
                MeasureTheory.volume {g | (g.1, g.2, z) ∈ HyperbolicCorners.Shear.Marked Q η}
~~~

**theorem** [`HyperbolicCorners.Shear.marked_volume`](../HyperbolicCorners/Auto/Marked.lean#L374)

~~~lean
  ∀ {Q η : ℝ},
    MeasurableSet (HyperbolicCorners.Shear.W Q η) →
      MeasurableSet (HyperbolicCorners.Shear.E Q η) →
        MeasureTheory.volume (HyperbolicCorners.Shear.W Q η ∪ HyperbolicCorners.Shear.E Q η) ≤
            1 / 720000 →
          1 / 20000 * MeasureTheory.volume (HyperbolicCorners.Shear.W Q η) ≤
            MeasureTheory.volume (HyperbolicCorners.Shear.Marked Q η)
~~~

## Matching

**structure** [`HyperbolicCorners.Shear.Pairing`](../HyperbolicCorners/Auto/Matching.lean#L24)

~~~lean
  Type → ℕ → ℝ → ℝ → Type
~~~

**private abbrev** [`HyperbolicCorners.Shear.Pairing.Vertex`](../HyperbolicCorners/Auto/Matching.lean#L41)

~~~lean
  ℕ → Type
~~~

**private def** [`HyperbolicCorners.Shear.Pairing.Rel`](../HyperbolicCorners/Auto/Matching.lean#L43)

~~~lean
  {N : ℕ} →
    {T : Type} →
      {Q η : ℝ} →
        HyperbolicCorners.Shear.Pairing T N Q η →
          HyperbolicCorners.Shear.Pairing.Vertex N →
            ℤ → HyperbolicCorners.Shear.Pairing.Vertex N → Prop
~~~

**private theorem** [`HyperbolicCorners.Shear.Pairing.relSymm`](../HyperbolicCorners/Auto/Matching.lean#L48)

~~~lean
  ∀ {N : ℕ} {T : Type} {Q η : ℝ} (P : HyperbolicCorners.Shear.Pairing T N Q η)
    {u v : HyperbolicCorners.Shear.Pairing.Vertex N} {i : ℤ}, P.Rel u i v → P.Rel v i u
~~~

**private theorem** [`HyperbolicCorners.Shear.Pairing.relUnique`](../HyperbolicCorners/Auto/Matching.lean#L53)

~~~lean
  ∀ {N : ℕ} {T : Type} {Q η : ℝ} (P : HyperbolicCorners.Shear.Pairing T N Q η)
    {u v w : HyperbolicCorners.Shear.Pairing.Vertex N} {i : ℤ}, P.Rel u i v → P.Rel u i w → v = w
~~~

**private theorem** [`HyperbolicCorners.Shear.Pairing.leftGood`](../HyperbolicCorners/Auto/Matching.lean#L63)

~~~lean
  ∀ {N : ℕ} {T : Type} {Q η : ℝ} (P : HyperbolicCorners.Shear.Pairing T N Q η) {u : Fin N}
    {v : HyperbolicCorners.Shear.Pairing.Vertex N} {i : ℤ},
    P.Rel (Sum.inl u) i v →
      HyperbolicCorners.Shear.Good Q η (HyperbolicCorners.Shear.A (4 * ↑i) '' P.L u)
~~~

**private theorem** [`HyperbolicCorners.Shear.Pairing.rightGood`](../HyperbolicCorners/Auto/Matching.lean#L71)

~~~lean
  ∀ {N : ℕ} {T : Type} {Q η : ℝ} (P : HyperbolicCorners.Shear.Pairing T N Q η) {u : Fin N}
    {v : HyperbolicCorners.Shear.Pairing.Vertex N} {i : ℤ},
    P.Rel (Sum.inr u) i v →
      HyperbolicCorners.Shear.Good Q η (HyperbolicCorners.Shear.B (Q ^ 16) (4 * ↑i) '' P.R u)
~~~

**private theorem** [`HyperbolicCorners.Shear.Pairing.excludeForward`](../HyperbolicCorners/Auto/Matching.lean#L79)

~~~lean
  ∀ {N : ℕ} {T : Type} {Q η : ℝ} (P : HyperbolicCorners.Shear.Pairing T N Q η),
    4 ≤ Q →
      η ≤ 1 →
        12 / Q ≤ η →
          ∀ (e : T) {w r : HyperbolicCorners.Shear.Pairing.Vertex N} {l m : ℤ} {s z : ℝ},
            P.Rel (Sum.inl (P.left e)) l w →
              P.Rel (Sum.inr (P.right e)) m r →
                s * z = Q ^ 16 →
                  Q ^ 7 ≤ s →
                    s ≤ Q ^ 9 →
                      |s - (4 * ↑l - 4 * ↑(P.label e))| < 1 →
                        |z - (4 * ↑m - 4 * ↑(P.label e))| < 1 → False
~~~

**private def** [`HyperbolicCorners.Shear.Pairing.graph`](../HyperbolicCorners/Auto/Matching.lean#L92)

~~~lean
  {N : ℕ} →
    {T : Type} →
      {Q η : ℝ} →
        HyperbolicCorners.Shear.Pairing T N Q η →
          4 ≤ Q →
            η ≤ 1 → 12 / Q ≤ η → (S : Finset (Fin N ⊕ Fin N)) → HyperbolicCorners.WalkGraph (↥S) Q
~~~

**private def** [`HyperbolicCorners.Shear.Pairing.inside`](../HyperbolicCorners/Auto/Matching.lean#L112)

~~~lean
  {N : ℕ} →
    {T : Type} →
      {Q η : ℝ} →
        HyperbolicCorners.Shear.Pairing T N Q η →
          [Fintype T] → Finset (HyperbolicCorners.Shear.Pairing.Vertex N) → Finset T
~~~

**private theorem** [`HyperbolicCorners.Shear.Pairing.mem_inside`](../HyperbolicCorners/Auto/Matching.lean#L115)

~~~lean
  ∀ {N : ℕ} {T : Type} {Q η : ℝ} (P : HyperbolicCorners.Shear.Pairing T N Q η) [inst : Fintype T]
    {S : Finset (HyperbolicCorners.Shear.Pairing.Vertex N)} {e : T},
    e ∈ P.inside S ↔ Sum.inl (P.left e) ∈ S ∧ Sum.inr (P.right e) ∈ S
~~~

**private def** [`HyperbolicCorners.Shear.Pairing.score`](../HyperbolicCorners/Auto/Matching.lean#L119)

~~~lean
  {N : ℕ} →
    {T : Type} →
      {Q η : ℝ} →
        HyperbolicCorners.Shear.Pairing T N Q η →
          [Fintype T] → ℝ → Finset (HyperbolicCorners.Shear.Pairing.Vertex N) → ℝ
~~~

**private theorem** [`HyperbolicCorners.Shear.Pairing.incident`](../HyperbolicCorners/Auto/Matching.lean#L121)

~~~lean
  ∀ {N : ℕ} {T : Type} {Q η : ℝ} (P : HyperbolicCorners.Shear.Pairing T N Q η) [inst : Fintype T]
    {S : Finset (HyperbolicCorners.Shear.Pairing.Vertex N)}
    {u : HyperbolicCorners.Shear.Pairing.Vertex N} {e : T},
    e ∈ P.inside S → e ∉ P.inside (S.erase u) → Sum.inl (P.left e) = u ∨ Sum.inr (P.right e) = u
~~~

**private theorem** [`HyperbolicCorners.Shear.Pairing.degree`](../HyperbolicCorners/Auto/Matching.lean#L129)

~~~lean
  ∀ {N : ℕ} {T : Type} {Q η : ℝ} (P : HyperbolicCorners.Shear.Pairing T N Q η) [inst : Fintype T]
    (δ : ℝ) (S : Finset (HyperbolicCorners.Shear.Pairing.Vertex N)) (u : ↥S),
    P.score δ (S.erase ↑u) ≤ P.score δ S →
      ∃ f, Function.Injective f ∧ ∀ (k : Fin ⌈δ⌉₊), ∃ w, P.Rel (↑u) (f k) ↑w
~~~

**theorem** [`HyperbolicCorners.Shear.Pairing.prune`](../HyperbolicCorners/Auto/Matching.lean#L172)

~~~lean
  ∀ {N : ℕ} {T : Type} {Q η a : ℝ} {m : ℕ} (P : HyperbolicCorners.Shear.Pairing T N Q η)
    [inst : Fintype T],
    4 ≤ Q →
      η ≤ 1 →
        12 / Q ≤ η →
          2 * ↑N ≤ Q ^ m →
            a * Q ^ 16 * (2 * ↑N) < ↑(Fintype.card T) → HyperbolicCorners.HasGraph Q a m
~~~

**private abbrev** [`HyperbolicCorners.Shear.Slot`](../HyperbolicCorners/Auto/Matching.lean#L198)

~~~lean
  {N : ℕ} → {I C : Type} → (I → C → Finset (Fin N)) → (I → C → Finset (Fin N)) → Type
~~~

**private def** [`HyperbolicCorners.Shear.select`](../HyperbolicCorners/Auto/Matching.lean#L201)

~~~lean
  {N d : ℕ} → (S : Finset (Fin N)) → d ≤ S.card → Fin d ↪ ↥S
~~~

**private def** [`HyperbolicCorners.Shear.pick`](../HyperbolicCorners/Auto/Matching.lean#L204)

~~~lean
  {N : ℕ} →
    {I C : Type} →
      (X Y Z : I → C → Finset (Fin N)) →
        (∀ (i : I) (j : C), min (X i j).card (Y i j).card ≤ (Z i j).card) →
          HyperbolicCorners.Shear.Slot X Y → Fin N
~~~

**private theorem** [`HyperbolicCorners.Shear.pickMem`](../HyperbolicCorners/Auto/Matching.lean#L209)

~~~lean
  ∀ {N : ℕ} {I C : Type} (X Y Z : I → C → Finset (Fin N))
    (hZ : ∀ (i : I) (j : C), min (X i j).card (Y i j).card ≤ (Z i j).card)
    (e : HyperbolicCorners.Shear.Slot X Y),
    HyperbolicCorners.Shear.pick X Y Z hZ e ∈ Z e.fst e.snd.fst
~~~

**private theorem** [`HyperbolicCorners.Shear.pickUnique`](../HyperbolicCorners/Auto/Matching.lean#L214)

~~~lean
  ∀ {N : ℕ} {I C : Type} (X Y Z : I → C → Finset (Fin N))
    (hZ : ∀ (i : I) (j : C), min (X i j).card (Y i j).card ≤ (Z i j).card),
    (∀ (i : I) (j k : C), ∀ n ∈ Z i j, n ∈ Z i k → j = k) →
      ∀ {e f : HyperbolicCorners.Shear.Slot X Y},
        e.fst = f.fst →
          HyperbolicCorners.Shear.pick X Y Z hZ e = HyperbolicCorners.Shear.pick X Y Z hZ f → e = f
~~~

**theorem** [`HyperbolicCorners.Shear.matched_graph`](../HyperbolicCorners/Auto/Matching.lean#L235)

~~~lean
  ∀ {N : ℕ} {Q η a : ℝ} {m : ℕ} {I C : Type} [inst : Fintype I] [inst_1 : Fintype C],
    4 ≤ Q →
      η ≤ 1 →
        12 / Q ≤ η →
          ∀ (L R : Fin N → Set (ℝ × ℝ)) (label : I → ℤ),
            Function.Injective label →
              (∀ (i : I), 0 ≤ 4 * ↑(label i) ∧ 4 * ↑(label i) ≤ Q ^ 16) →
                ∀ (X Y : I → C → Finset (Fin N)),
                  (∀ (i : I) (j k : C), ∀ n ∈ X i j, n ∈ X i k → j = k) →
                    (∀ (i : I) (j k : C), ∀ n ∈ Y i j, n ∈ Y i k → j = k) →
                      (∀ (i : I) (j : C),
                          ∀ n ∈ X i j,
                            HyperbolicCorners.Shear.Good Q η
                              (HyperbolicCorners.Shear.A (4 * ↑(label i)) '' L n)) →
                        (∀ (i : I) (j : C),
                            ∀ n ∈ Y i j,
                              HyperbolicCorners.Shear.Good Q η
                                (HyperbolicCorners.Shear.B (Q ^ 16) (4 * ↑(label i)) '' R n)) →
                          (∀ (i : I) (j : C) (l r : Fin N),
                              l ∈ X i j →
                                r ∈ Y i j →
                                  HyperbolicCorners.Shear.Matched Q (4 * ↑(label i)) (L l) (R r)) →
                            2 * ↑N ≤ Q ^ m →
                              a * Q ^ 16 * (2 * ↑N) < ↑(∑ i, ∑ j, min (X i j).card (Y i j).card) →
                                HyperbolicCorners.HasGraph Q a m
~~~

## Nonstationary

**private theorem** [`HyperbolicCorners.Fourier.normMul`](../HyperbolicCorners/Auto/Nonstationary.lean#L22)

~~~lean
  ∀ {a b : ℂ} {A B : ℝ}, ‖a‖ ≤ A → ‖b‖ ≤ B → ‖a * b‖ ≤ A * B
~~~

**private theorem** [`HyperbolicCorners.Fourier.normAdd`](../HyperbolicCorners/Auto/Nonstationary.lean#L27)

~~~lean
  ∀ {a b : ℂ} {A B : ℝ}, ‖a‖ ≤ A → ‖b‖ ≤ B → ‖a + b‖ ≤ A + B
~~~

**private theorem** [`HyperbolicCorners.Fourier.reciprocalBounds`](../HyperbolicCorners/Auto/Nonstationary.lean#L32)

~~~lean
  ∀ {N : ℝ} {f f' f'' w w' w'' : ℂ},
    0 < N →
      N / 2 ≤ ‖f‖ →
        ‖f'‖ ≤ 100 * N →
          ‖f''‖ ≤ 100 * N →
            w = f⁻¹ →
              w' = -f' * (w * w) →
                w'' = -f'' * (w * w) + -f' * (w' * w + w * w') →
                  ‖w‖ ≤ 10 ^ 6 / N ∧ ‖w'‖ ≤ 10 ^ 6 / N ∧ ‖w''‖ ≤ 10 ^ 6 / N
~~~

**theorem** [`HyperbolicCorners.Fourier.twice_ibp`](../HyperbolicCorners/Auto/Nonstationary.lean#L58)

~~~lean
  ∀ {N C : ℝ} {φ D H J : ℝ → ℝ} {g g' g'' : ℝ → ℂ},
    0 < N →
      0 ≤ C →
        (∀ x ∈ Set.Icc 1 2, HasDerivAt φ (D x) x) →
          (∀ x ∈ Set.Icc 1 2, HasDerivAt D (H x) x) →
            (∀ x ∈ Set.Icc 1 2, HasDerivAt H (J x) x) →
              ContinuousOn J (Set.Icc 1 2) →
                (∀ x ∈ Set.Icc 1 2, N / 2 ≤ |D x|) →
                  (∀ x ∈ Set.Icc 1 2, |H x| ≤ 100 * N ∧ |J x| ≤ 100 * N) →
                    (∀ x ∈ Set.Icc 1 2, HasDerivAt g (g' x) x) →
                      (∀ x ∈ Set.Icc 1 2, HasDerivAt g' (g'' x) x) →
                        ContinuousOn g'' (Set.Icc 1 2) →
                          g 1 = 0 →
                            g 2 = 0 →
                              (∀ x ∈ Set.Icc 1 2, ‖g x‖ ≤ C ∧ ‖g' x‖ ≤ C ∧ ‖g'' x‖ ≤ C) →
                                ‖∫ (x : ℝ) in 1..2, g x * HyperbolicCorners.Fourier.oscillation φ x‖ ≤
                                  10 ^ 10 * C / N ^ 2
~~~

**theorem** [`HyperbolicCorners.Fourier.derivative_gap`](../HyperbolicCorners/Auto/Nonstationary.lean#L145)

~~~lean
  ∀ {N ξ ν : ℝ},
    0 < N →
      N ≤ max |ξ| |ν| →
        ξ * ν ≤ 0 ∨ |ξ| ≤ N / 8 ∨ |ν| ≤ N / 8 →
          ∀ {t : ℝ}, t ∈ Set.Icc 1 2 → N / 2 ≤ |2 * Real.pi * (ξ - ν / t ^ 2)|
~~~

**private theorem** [`HyperbolicCorners.Fourier.high_derivatives`](../HyperbolicCorners/Auto/Nonstationary.lean#L179)

~~~lean
  ∀ {N ν : ℝ},
    0 < N →
      |ν| ≤ 2 * N →
        ∀ {t : ℝ},
          t ∈ Set.Icc 1 2 →
            |2 * Real.pi * (2 * ν / t ^ 3)| ≤ 100 * N ∧ |2 * Real.pi * (-6 * ν / t ^ 4)| ≤ 100 * N
~~~

**theorem** [`HyperbolicCorners.Fourier.nonstationary`](../HyperbolicCorners/Auto/Nonstationary.lean#L196)

~~~lean
  ∀ {N ξ ν : ℝ},
    0 < N →
      N ≤ max |ξ| |ν| →
        max |ξ| |ν| ≤ 2 * N →
          ξ * ν ≤ 0 ∨ |ξ| ≤ N / 8 ∨ |ν| ≤ N / 8 →
            ‖HyperbolicCorners.Fourier.multiplier ξ ν‖ ≤ 10 ^ 16 / N ^ 2
~~~

## OnSign

**private def** [`HyperbolicCorners.Fourier.localized`](../HyperbolicCorners/Auto/OnSign.lean#L23)

~~~lean
  ℝ → ℝ → (ℝ → ℝ → ℂ) → Prop
~~~

**private theorem** [`HyperbolicCorners.Fourier.located`](../HyperbolicCorners/Auto/OnSign.lean#L26)

~~~lean
  ∀ {N e : ℝ} {c : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.localized N e c →
      ∀ (a b x : ℝ),
        HyperbolicCorners.Fourier.corr c a b x ≠ 0 →
          e * x ∈ Set.Icc (N / 8) (2 * N) ∧ e * (x - a) ∈ Set.Icc (N / 8) (2 * N)
~~~

**private theorem** [`HyperbolicCorners.Fourier.small_shift`](../HyperbolicCorners/Auto/OnSign.lean#L32)

~~~lean
  ∀ {N m e A : ℝ} {c d : ℝ → ℝ → ℂ},
    1 ≤ N →
      0 ≤ m →
        0 < A →
          HyperbolicCorners.Fourier.Coeff c m →
            HyperbolicCorners.Fourier.Coeff d m →
              HyperbolicCorners.Fourier.localized N e c →
                HyperbolicCorners.Fourier.localized N e d →
                  (∀ {ξ ν : ℝ},
                      e * ξ ∈ Set.Icc (N / 8) (2 * N) →
                        e * ν ∈ Set.Icc (N / 8) (2 * N) →
                          ‖HyperbolicCorners.Fourier.multiplier ξ ν‖ ≤ A / √N) →
                    ∀ (v : ℝ × ℝ), ‖HyperbolicCorners.Fourier.shifted c d v‖ ≤ A ^ 2 / N * m ^ 2
~~~

**private def** [`HyperbolicCorners.Fourier.energyAt`](../HyperbolicCorners/Auto/OnSign.lean#L66)

~~~lean
  (ℝ → ℝ → ℂ) → ℝ × ℝ → ℝ
~~~

**private theorem** [`HyperbolicCorners.Fourier.energyAt_nonneg`](../HyperbolicCorners/Auto/OnSign.lean#L69)

~~~lean
  ∀ (c : ℝ → ℝ → ℂ) (v : ℝ × ℝ), 0 ≤ HyperbolicCorners.Fourier.energyAt c v
~~~

**private theorem** [`HyperbolicCorners.Fourier.large_shift`](../HyperbolicCorners/Auto/OnSign.lean#L72)

~~~lean
  ∀ {N B : ℝ} {c d : ℝ → ℝ → ℂ} {v : ℝ × ℝ},
    1 ≤ N →
      0 < B →
        N ^ (1 / 4) ≤ |v.1| + |v.2| →
          ‖∫ (p : ℝ × ℝ),
                  ↑N * HyperbolicCorners.Fourier.multiplier p.1 p.2 *
                        star (HyperbolicCorners.Fourier.multiplier (p.1 - v.1) (p.2 - v.2)) *
                      HyperbolicCorners.Fourier.corr c v.1 v.2 p.1 *
                    HyperbolicCorners.Fourier.corr d v.2 v.1 p.2‖ ≤
              B * N * (|v.1| + |v.2|) ^ (-1 / 8) * √(HyperbolicCorners.Fourier.energyAt c v) *
                √(HyperbolicCorners.Fourier.energyAt d v.swap) →
            ‖HyperbolicCorners.Fourier.shifted c d v‖ ≤
              B * N ^ (-1 / 32) *
                (HyperbolicCorners.Fourier.energyAt c v + HyperbolicCorners.Fourier.energyAt d v.swap)
~~~

**private def** [`HyperbolicCorners.Fourier.shiftSquare`](../HyperbolicCorners/Auto/OnSign.lean#L100)

~~~lean
  ℝ → Set (ℝ × ℝ)
~~~

**private theorem** [`HyperbolicCorners.Fourier.shiftSquare_meas`](../HyperbolicCorners/Auto/OnSign.lean#L103)

~~~lean
  ∀ (N : ℝ), MeasurableSet (HyperbolicCorners.Fourier.shiftSquare N)
~~~

**private theorem** [`HyperbolicCorners.Fourier.shiftSquare_mass`](../HyperbolicCorners/Auto/OnSign.lean#L106)

~~~lean
  ∀ {N m : ℝ},
    1 ≤ N →
      0 ≤ m →
        m ≤ 256 →
          ∀ (A : ℝ),
            ∫ (v : ℝ × ℝ),
                (HyperbolicCorners.Fourier.shiftSquare N).indicator (fun x => A ^ 2 / N * m ^ 2) v ≤
              1024 * A ^ 2 * N ^ (-1 / 32) * m
~~~

**theorem** [`HyperbolicCorners.Fourier.onSign_of_shift`](../HyperbolicCorners/Auto/OnSign.lean#L128)

~~~lean
  HyperbolicCorners.Fourier.SmallShiftBound →
    HyperbolicCorners.Fourier.ShiftBound →
      HyperbolicCorners.Fourier.Expansion → HyperbolicCorners.Fourier.OnSign
~~~

## Operator

**private theorem** [`HyperbolicCorners.Fourier.int_of_sq`](../HyperbolicCorners/Auto/Operator.lean#L26)

~~~lean
  ∀ {f : ℝ → ℂ} {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure μ],
    Measurable f → MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2) μ → MeasureTheory.Integrable f μ
~~~

**private theorem** [`HyperbolicCorners.Fourier.expand_product`](../HyperbolicCorners/Auto/Operator.lean#L35)

~~~lean
  ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.SFinite μ] (u : ℝ → ℂ),
    ↑(‖∫ (x : ℝ), u x ∂μ‖ ^ 2) = ∫ (p : ℝ × ℝ), u p.1 * star (u p.2) ∂μ.prod μ
~~~

**theorem** [`HyperbolicCorners.Fourier.RowAmplitude.image_measurable`](../HyperbolicCorners/Auto/Operator.lean#L46)

~~~lean
  ∀ {A B a b c d C : ℝ} {α dα : ℝ → ℝ → ℂ} {f : ℝ → ℂ},
    HyperbolicCorners.Fourier.RowAmplitude A B a b c d C α dα →
      ∀ (N : ℝ),
        Measurable f →
          Measurable fun y =>
            ∫ (x : ℝ) in Set.Icc a b, HyperbolicCorners.Fourier.kernel N A B α x y * f x
~~~

**theorem** [`HyperbolicCorners.Fourier.RowAmplitude.image_sq_integrable`](../HyperbolicCorners/Auto/Operator.lean#L52)

~~~lean
  ∀ {A B a b c d C : ℝ} {α dα : ℝ → ℝ → ℂ} {f : ℝ → ℂ},
    HyperbolicCorners.Fourier.RowAmplitude A B a b c d C α dα →
      ∀ (N : ℝ),
        Measurable f →
          MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2)
              (MeasureTheory.volume.restrict (Set.Icc a b)) →
            MeasureTheory.Integrable
              (fun y =>
                ‖∫ (x : ℝ) in Set.Icc a b, HyperbolicCorners.Fourier.kernel N A B α x y * f x‖ ^ 2)
              (MeasureTheory.volume.restrict (Set.Icc c d))
~~~

**theorem** [`HyperbolicCorners.Fourier.RowAmplitude.gram_identity`](../HyperbolicCorners/Auto/Operator.lean#L69)

~~~lean
  ∀ {A B a b c d C : ℝ} {α dα : ℝ → ℝ → ℂ} {f : ℝ → ℂ},
    HyperbolicCorners.Fourier.RowAmplitude A B a b c d C α dα →
      ∀ (N : ℝ),
        Measurable f →
          MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2)
              (MeasureTheory.volume.restrict (Set.Icc a b)) →
            have μ := MeasureTheory.volume.restrict (Set.Icc a b);
            have ν := MeasureTheory.volume.restrict (Set.Icc c d);
            have K := HyperbolicCorners.Fourier.kernel N A B α;
            ∫ (y : ℝ), ‖∫ (x : ℝ), K x y * f x ∂μ‖ ^ 2 ∂ν =
              ‖∫ (p : ℝ × ℝ),
                  HyperbolicCorners.Fourier.gram ν K p.1 p.2 * f p.1 * star (f p.2) ∂μ.prod μ‖
~~~

**theorem** [`HyperbolicCorners.Fourier.RowAmplitude.image_sq_le`](../HyperbolicCorners/Auto/Operator.lean#L120)

~~~lean
  ∀ {N A B a b c d C ρ : ℝ} {α dα : ℝ → ℝ → ℂ} {f : ℝ → ℂ},
    HyperbolicCorners.Fourier.RowAmplitude A B a b c d C α dα →
      0 < ρ →
        ρ ≤ 1 →
          1 ≤ ρ ^ 4 * (|N * A| + |N * B|) →
            Measurable f →
              MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2)
                  (MeasureTheory.volume.restrict (Set.Icc a b)) →
                ∫ (y : ℝ) in Set.Icc c d,
                    ‖∫ (x : ℝ) in Set.Icc a b, HyperbolicCorners.Fourier.kernel N A B α x y * f x‖ ^
                      2 ≤
                  HyperbolicCorners.Fourier.gramConstant C * ρ * ∫ (x : ℝ) in Set.Icc a b, ‖f x‖ ^ 2
~~~

**theorem** [`HyperbolicCorners.Fourier.RowAmplitude.operator_le`](../HyperbolicCorners/Auto/Operator.lean#L131)

~~~lean
  ∀ {N A B a b c d C : ℝ} {α dα : ℝ → ℝ → ℂ} {f : ℝ → ℂ},
    HyperbolicCorners.Fourier.RowAmplitude A B a b c d C α dα →
      1 ≤ |N * A| + |N * B| →
        Measurable f →
          MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2)
              (MeasureTheory.volume.restrict (Set.Icc a b)) →
            √(∫ (y : ℝ) in Set.Icc c d,
                  ‖∫ (x : ℝ) in Set.Icc a b, HyperbolicCorners.Fourier.kernel N A B α x y * f x‖ ^
                    2) ≤
              √(HyperbolicCorners.Fourier.gramConstant C) * (|N * A| + |N * B|) ^ (-1 / 8) *
                √(∫ (x : ℝ) in Set.Icc a b, ‖f x‖ ^ 2)
~~~

**theorem** [`HyperbolicCorners.Fourier.RowAmplitude.bilinear_le`](../HyperbolicCorners/Auto/Operator.lean#L153)

~~~lean
  ∀ {N A B a b c d C : ℝ} {α dα : ℝ → ℝ → ℂ} {f g : ℝ → ℂ},
    HyperbolicCorners.Fourier.RowAmplitude A B a b c d C α dα →
      1 ≤ |N * A| + |N * B| →
        Measurable f →
          MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2)
              (MeasureTheory.volume.restrict (Set.Icc a b)) →
            Measurable g →
              MeasureTheory.Integrable (fun y => ‖g y‖ ^ 2)
                  (MeasureTheory.volume.restrict (Set.Icc c d)) →
                ‖∫ (p : ℝ × ℝ),
                      HyperbolicCorners.Fourier.kernel N A B α p.1 p.2 * f p.1 *
                        g
                          p.2 ∂(MeasureTheory.volume.restrict (Set.Icc a b)).prod
                        (MeasureTheory.volume.restrict (Set.Icc c d))‖ ≤
                  √(HyperbolicCorners.Fourier.gramConstant C) * (|N * A| + |N * B|) ^ (-1 / 8) *
                      √(∫ (x : ℝ) in Set.Icc a b, ‖f x‖ ^ 2) *
                    √(∫ (y : ℝ) in Set.Icc c d, ‖g y‖ ^ 2)
~~~

## Passage

**private theorem** [`HyperbolicCorners.RandomGrid.LineFamily.target_slice`](../HyperbolicCorners/Auto/Passage.lean#L22)

~~~lean
  ∀ {R δ : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.LineFamily R δ N) (j : ℤ) (z : ℝ × ℝ)
    {S : Set HyperbolicCorners.GridSpace},
    MeasurableSet S →
      ∫ (y : ℝ) in {y | (y, z.1, z.2) ∈ S},
          HyperbolicCorners.RandomGrid.avg (HyperbolicCorners.RandomGrid.mesh N j) z.1
            (fun t => D.f (z.2, t)) y =
        ∫ (y : ℝ) in HyperbolicCorners.RandomGrid.expanded R, S.indicator (D.F j) (y, z)
~~~

**theorem** [`HyperbolicCorners.RandomGrid.LineFamily.origin`](../HyperbolicCorners/Auto/Passage.lean#L41)

~~~lean
  ∀ {R δ : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.LineFamily R δ N) (j : ℤ) (T : Set ℝ),
    MeasurableSet T →
      ∫ (z : ℝ × ℝ),
          ∫ (x : ℝ), {x | D.F j (x, z.1, z.2) ∈ T}.indicator (fun x => D.f (z.2, x)) x ∂D.ρ =
        ∫ (z : HyperbolicCorners.GridSpace), {z | D.F j z ∈ T}.indicator (D.F j) z ∂D.ν
~~~

**theorem** [`HyperbolicCorners.RandomGrid.LineFamily.domination`](../HyperbolicCorners/Auto/Passage.lean#L75)

~~~lean
  ∀ {R δ : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.LineFamily R δ N) {b C : ℝ} {j : ℤ},
    0 < b →
      0 ≤ C →
        HyperbolicCorners.RandomGrid.mesh N j = 32 * b →
          ∀ {μ : MeasureTheory.Measure ℝ} {d : ℝ → ℝ},
            (∀ (T : Set ℝ),
                MeasurableSet T →
                  MeasureTheory.volume T ≠ ⊤ →
                    μ.real {u | d u ∈ T} ≤ C / b * MeasureTheory.volume.real T) →
              ∀ (S : Set HyperbolicCorners.GridSpace),
                MeasurableSet S →
                  ∫ (z : ℝ × ℝ),
                      ∫ (x : ℝ),
                        D.f (z.2, x) *
                          μ.real
                            {t |
                              x + d t ∈ HyperbolicCorners.RandomGrid.cell (32 * b) z.1 x ∧
                                (x + d t, z.1, z.2) ∈ S} ∂D.ρ ≤
                    32 * C * ∫ (z : HyperbolicCorners.GridSpace), S.indicator (D.F j) z ∂D.ν
~~~

## RandomGrids

**def** [`HyperbolicCorners.RandomGrid.left`](../HyperbolicCorners/Auto/RandomGrids.lean#L28)

~~~lean
  ℝ → ℝ → ℝ → ℝ
~~~

**def** [`HyperbolicCorners.RandomGrid.cell`](../HyperbolicCorners/Auto/RandomGrids.lean#L31)

~~~lean
  ℝ → ℝ → ℝ → Set ℝ
~~~

**def** [`HyperbolicCorners.RandomGrid.avg`](../HyperbolicCorners/Auto/RandomGrids.lean#L34)

~~~lean
  ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ
~~~

**theorem** [`HyperbolicCorners.RandomGrid.mem_cell`](../HyperbolicCorners/Auto/RandomGrids.lean#L37)

~~~lean
  ∀ {h : ℝ}, 0 < h → ∀ (s x : ℝ), x ∈ HyperbolicCorners.RandomGrid.cell h s x
~~~

**theorem** [`HyperbolicCorners.RandomGrid.cell_eq`](../HyperbolicCorners/Auto/RandomGrids.lean#L43)

~~~lean
  ∀ {h s x y : ℝ},
    0 < h →
      y ∈ HyperbolicCorners.RandomGrid.cell h s x →
        HyperbolicCorners.RandomGrid.cell h s y = HyperbolicCorners.RandomGrid.cell h s x
~~~

**theorem** [`HyperbolicCorners.RandomGrid.same_cell`](../HyperbolicCorners/Auto/RandomGrids.lean#L53)

~~~lean
  ∀ {h s x y : ℝ},
    0 < h →
      (y ∈ HyperbolicCorners.RandomGrid.cell h s x ↔ x ∈ HyperbolicCorners.RandomGrid.cell h s y)
~~~

**theorem** [`HyperbolicCorners.RandomGrid.avg_constant`](../HyperbolicCorners/Auto/RandomGrids.lean#L56)

~~~lean
  ∀ {h s x y : ℝ},
    0 < h →
      y ∈ HyperbolicCorners.RandomGrid.cell h s x →
        ∀ (f : ℝ → ℝ),
          HyperbolicCorners.RandomGrid.avg h s f y = HyperbolicCorners.RandomGrid.avg h s f x
~~~

**theorem** [`HyperbolicCorners.RandomGrid.cell_volume`](../HyperbolicCorners/Auto/RandomGrids.lean#L61)

~~~lean
  ∀ {h : ℝ},
    0 < h → ∀ (s x : ℝ), MeasureTheory.volume.real (HyperbolicCorners.RandomGrid.cell h s x) = h
~~~

**theorem** [`HyperbolicCorners.RandomGrid.avg_range`](../HyperbolicCorners/Auto/RandomGrids.lean#L65)

~~~lean
  ∀ {h : ℝ},
    0 < h →
      ∀ (s x : ℝ) {f : ℝ → ℝ},
        MeasureTheory.Integrable f MeasureTheory.volume →
          (∀ (t : ℝ), 0 ≤ f t ∧ f t ≤ 1) →
            0 ≤ HyperbolicCorners.RandomGrid.avg h s f x ∧
              HyperbolicCorners.RandomGrid.avg h s f x ≤ 1
~~~

**theorem** [`HyperbolicCorners.RandomGrid.nested`](../HyperbolicCorners/Auto/RandomGrids.lean#L79)

~~~lean
  ∀ {h H : ℝ},
    0 < h →
      0 < H →
        ∀ {n : ℕ},
          H = ↑n * h →
            ∀ (s x : ℝ),
              HyperbolicCorners.RandomGrid.cell h s x ⊆ HyperbolicCorners.RandomGrid.cell H s x
~~~

**theorem** [`HyperbolicCorners.RandomGrid.nested_dyadic`](../HyperbolicCorners/Auto/RandomGrids.lean#L107)

~~~lean
  ∀ (i j : ℤ),
    i ≤ j →
      ∀ (s x : ℝ),
        HyperbolicCorners.RandomGrid.cell (2 ^ i) s x ⊆ HyperbolicCorners.RandomGrid.cell (2 ^ j) s x
~~~

**theorem** [`HyperbolicCorners.RandomGrid.left_measurable`](../HyperbolicCorners/Auto/RandomGrids.lean#L114)

~~~lean
  ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {s x : Ω → ℝ},
    Measurable s →
      Measurable x → ∀ (h : ℝ), Measurable fun z => HyperbolicCorners.RandomGrid.left h (s z) (x z)
~~~

**theorem** [`HyperbolicCorners.RandomGrid.measurable_same`](../HyperbolicCorners/Auto/RandomGrids.lean#L121)

~~~lean
  ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {s x y : Ω → ℝ},
    Measurable s →
      Measurable x →
        Measurable y →
          ∀ (h : ℝ), MeasurableSet {z | y z ∈ HyperbolicCorners.RandomGrid.cell h (s z) (x z)}
~~~

**theorem** [`HyperbolicCorners.RandomGrid.measurable_cell`](../HyperbolicCorners/Auto/RandomGrids.lean#L127)

~~~lean
  ∀ (h s x : ℝ), MeasurableSet (HyperbolicCorners.RandomGrid.cell h s x)
~~~

**private theorem** [`HyperbolicCorners.RandomGrid.factor_indicator`](../HyperbolicCorners/Auto/RandomGrids.lean#L129)

~~~lean
  ∀ {Ω : Type u_1} (s x : Ω → ℝ) (h : ℝ) (f : ℝ → ℝ),
    (Function.uncurry fun z y => (HyperbolicCorners.RandomGrid.cell h (s z) (x z)).indicator f y) =
      {w | w.2 ∈ HyperbolicCorners.RandomGrid.cell h (s w.1) (x w.1)}.indicator fun w => f w.2
~~~

**private theorem** [`HyperbolicCorners.RandomGrid.integrable_kernel`](../HyperbolicCorners/Auto/RandomGrids.lean#L135)

~~~lean
  ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ] {s x : Ω → ℝ},
    Measurable s →
      Measurable x →
        ∀ (h : ℝ) {f : ℝ → ℝ},
          MeasureTheory.Integrable f MeasureTheory.volume →
            MeasureTheory.Integrable
              (Function.uncurry fun z y =>
                (HyperbolicCorners.RandomGrid.cell h (s z) (x z)).indicator f y)
              (μ.prod MeasureTheory.volume)
~~~

**theorem** [`HyperbolicCorners.RandomGrid.avg_measurable`](../HyperbolicCorners/Auto/RandomGrids.lean#L145)

~~~lean
  ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {s x : Ω → ℝ},
    Measurable s →
      Measurable x →
        ∀ (h : ℝ) {f : ℝ → ℝ},
          Measurable f → Measurable fun z => HyperbolicCorners.RandomGrid.avg h (s z) f (x z)
~~~

**theorem** [`HyperbolicCorners.RandomGrid.avg_integrable`](../HyperbolicCorners/Auto/RandomGrids.lean#L156)

~~~lean
  ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ] {s x : Ω → ℝ},
    Measurable s →
      Measurable x →
        ∀ (h : ℝ) {f : ℝ → ℝ},
          MeasureTheory.Integrable f MeasureTheory.volume →
            MeasureTheory.Integrable (fun z => HyperbolicCorners.RandomGrid.avg h (s z) f (x z)) μ
~~~

**theorem** [`HyperbolicCorners.RandomGrid.avg_mass`](../HyperbolicCorners/Auto/RandomGrids.lean#L165)

~~~lean
  ∀ {h s : ℝ},
    0 < h →
      ∀ {f : ℝ → ℝ},
        MeasureTheory.Integrable f MeasureTheory.volume →
          ∀ {I : Set ℝ},
            MeasurableSet I →
              ∀ [MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict I)],
                (∀ x ∈ I, HyperbolicCorners.RandomGrid.cell h s x ⊆ I) →
                  ∫ (x : ℝ) in I, HyperbolicCorners.RandomGrid.avg h s f x = ∫ (x : ℝ) in I, f x
~~~

**theorem** [`HyperbolicCorners.RandomGrid.avg_parent`](../HyperbolicCorners/Auto/RandomGrids.lean#L190)

~~~lean
  ∀ {h H : ℝ},
    0 < h →
      0 < H →
        ∀ {n : ℕ},
          H = ↑n * h →
            ∀ (s x : ℝ) {f : ℝ → ℝ},
              MeasureTheory.Integrable f MeasureTheory.volume →
                ∫ (t : ℝ) in HyperbolicCorners.RandomGrid.cell H s x,
                    HyperbolicCorners.RandomGrid.avg h s f t =
                  H * HyperbolicCorners.RandomGrid.avg H s f x
~~~

**theorem** [`HyperbolicCorners.RandomGrid.avg_zero_parent`](../HyperbolicCorners/Auto/RandomGrids.lean#L200)

~~~lean
  ∀ {h H : ℝ},
    0 < h →
      0 < H →
        ∀ {n : ℕ},
          H = ↑n * h →
            ∀ (s x : ℝ) {f : ℝ → ℝ},
              MeasureTheory.Integrable f MeasureTheory.volume →
                (∀ (y : ℝ), 0 ≤ f y) →
                  HyperbolicCorners.RandomGrid.avg H s f x = 0 →
                    HyperbolicCorners.RandomGrid.avg h s f x = 0
~~~

**theorem** [`HyperbolicCorners.RandomGrid.avg_correction`](../HyperbolicCorners/Auto/RandomGrids.lean#L210)

~~~lean
  ∀ {h H : ℝ},
    0 < h →
      0 < H →
        ∀ {n : ℕ},
          H = ↑n * h →
            ∀ (s x : ℝ) {f : ℝ → ℝ},
              MeasureTheory.Integrable f MeasureTheory.volume →
                ∀ (w : ℝ → ℝ),
                  ∫ (t : ℝ) in HyperbolicCorners.RandomGrid.cell H s x,
                      w (HyperbolicCorners.RandomGrid.avg H s f t) *
                        (HyperbolicCorners.RandomGrid.avg h s f t -
                          HyperbolicCorners.RandomGrid.avg H s f t) =
                    0
~~~

**theorem** [`HyperbolicCorners.RandomGrid.left_periodic`](../HyperbolicCorners/Auto/RandomGrids.lean#L230)

~~~lean
  ∀ {h : ℝ},
    0 < h →
      ∀ (s x : ℝ),
        HyperbolicCorners.RandomGrid.left h (s + h) x = HyperbolicCorners.RandomGrid.left h s x
~~~

**theorem** [`HyperbolicCorners.RandomGrid.left_on_period`](../HyperbolicCorners/Auto/RandomGrids.lean#L237)

~~~lean
  ∀ {h s x : ℝ}, 0 < h → s ∈ Set.Ioc (x - h) x → HyperbolicCorners.RandomGrid.left h s x = s
~~~

**theorem** [`HyperbolicCorners.RandomGrid.period_sum`](../HyperbolicCorners/Auto/RandomGrids.lean#L247)

~~~lean
  ∀ {h : ℝ},
    0 < h →
      ∀ (n : ℕ) (x : ℝ) {S : Set ℝ},
        MeasurableSet S →
          (∀ (s : ℝ), s + h ∈ S ↔ s ∈ S) →
            ∀ (a : ℝ),
              ∫ (s : ℝ) in Set.Ico 0 (↑n * h), S.indicator (fun x => a) s =
                ↑n * ∫ (s : ℝ) in Set.Ioc (x - h) x, S.indicator (fun x => a) s
~~~

**theorem** [`HyperbolicCorners.RandomGrid.phase_tail`](../HyperbolicCorners/Auto/RandomGrids.lean#L269)

~~~lean
  ∀ {h a : ℝ},
    0 < h →
      0 ≤ a →
        a ≤ h →
          ∀ (n : ℕ) (x : ℝ),
            ∫ (s : ℝ) in Set.Ico 0 (↑n * h),
                {t | a ≤ x - HyperbolicCorners.RandomGrid.left h t x}.indicator (fun x => 1) s =
              ↑n * (h - a)
~~~

**theorem** [`HyperbolicCorners.RandomGrid.shared_cell_integral`](../HyperbolicCorners/Auto/RandomGrids.lean#L295)

~~~lean
  ∀ {h : ℝ},
    0 < h →
      ∀ (n : ℕ) (x y : ℝ) (f : ℝ → ℝ),
        ∫ (s : ℝ) in Set.Ico 0 (↑n * h), (HyperbolicCorners.RandomGrid.cell h s x).indicator f y =
          ↑n * (max (h - |x - y|) 0 * f y)
~~~

**def** [`HyperbolicCorners.RandomGrid.tent`](../HyperbolicCorners/Auto/RandomGrids.lean#L321)

~~~lean
  ℝ → ℝ → ℝ
~~~

**theorem** [`HyperbolicCorners.RandomGrid.shift_average`](../HyperbolicCorners/Auto/RandomGrids.lean#L325)

~~~lean
  ∀ {h : ℝ},
    0 < h →
      ∀ {n : ℕ},
        0 < n →
          ∀ (x : ℝ) {f : ℝ → ℝ},
            MeasureTheory.Integrable f MeasureTheory.volume →
              (∫ (s : ℝ) in Set.Ico 0 (↑n * h), HyperbolicCorners.RandomGrid.avg h s f x) / (↑n * h) =
                ∫ (y : ℝ), HyperbolicCorners.RandomGrid.tent h (x - y) * f y
~~~

## Reduction

**private def** [`HyperbolicCorners.Shear.rebase`](../HyperbolicCorners/Auto/Reduction.lean#L23)

~~~lean
  HyperbolicCorners.Shear.Frame → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → HyperbolicCorners.Shear.Frame
~~~

**private theorem** [`HyperbolicCorners.Shear.rebase_det`](../HyperbolicCorners/Auto/Reduction.lean#L27)

~~~lean
  ∀ (F : HyperbolicCorners.Shear.Frame) {i j k l : ℤ},
    i * l - j * k = 1 → ∀ (p q : ℤ), (HyperbolicCorners.Shear.rebase F i j k l p q).det = F.det
~~~

**private theorem** [`HyperbolicCorners.Shear.rebase_point`](../HyperbolicCorners/Auto/Reduction.lean#L34)

~~~lean
  ∀ (F : HyperbolicCorners.Shear.Frame) (i j k l p q m n : ℤ),
    (HyperbolicCorners.Shear.rebase F i j k l p q).point m n =
      F.point (i * m + k * n + p) (j * m + l * n + q)
~~~

**private theorem** [`HyperbolicCorners.Shear.rebase_lattice`](../HyperbolicCorners/Auto/Reduction.lean#L39)

~~~lean
  ∀ (F : HyperbolicCorners.Shear.Frame) {i j k l : ℤ},
    i * l - j * k = 1 →
      ∀ (p q : ℤ), F.lattice = (HyperbolicCorners.Shear.rebase F i j k l p q).lattice
~~~

**private theorem** [`HyperbolicCorners.Shear.reduce_real`](../HyperbolicCorners/Auto/Reduction.lean#L56)

~~~lean
  ∀ (x y : ℝ), y ≠ 0 → ∃ k, |x + y * ↑k| ≤ |y| / 2
~~~

**private def** [`HyperbolicCorners.Shear.lengthSq`](../HyperbolicCorners/Auto/Reduction.lean#L63)

~~~lean
  HyperbolicCorners.Shear.Frame → ℤ × ℤ → ℝ
~~~

**private def** [`HyperbolicCorners.Shear.size`](../HyperbolicCorners/Auto/Reduction.lean#L66)

~~~lean
  HyperbolicCorners.Shear.Frame → ℝ
~~~

**private theorem** [`HyperbolicCorners.Shear.coord_bound`](../HyperbolicCorners/Auto/Reduction.lean#L68)

~~~lean
  ∀ {x y a b r m : ℝ},
    0 ≤ r → |a| + |b| ≤ r → x ^ 2 + y ^ 2 ≤ r ^ 2 → 1 ≤ m → |(a * x - b * y) / m| ≤ r ^ 2
~~~

**private theorem** [`HyperbolicCorners.Shear.finite_radius`](../HyperbolicCorners/Auto/Reduction.lean#L85)

~~~lean
  ∀ (F : HyperbolicCorners.Shear.Frame),
    1 ≤ F.det →
      ∀ (p : ℤ × ℤ),
        HyperbolicCorners.Shear.lengthSq F p ≤ F.a ^ 2 + F.c ^ 2 →
          p ∈
            Finset.Icc (-⌈HyperbolicCorners.Shear.size F ^ 2⌉) ⌈HyperbolicCorners.Shear.size F ^ 2⌉ ×ˢ
              Finset.Icc (-⌈HyperbolicCorners.Shear.size F ^ 2⌉) ⌈HyperbolicCorners.Shear.size F ^ 2⌉
~~~

**private theorem** [`HyperbolicCorners.Shear.minimal_basis`](../HyperbolicCorners/Auto/Reduction.lean#L117)

~~~lean
  ∀ (F : HyperbolicCorners.Shear.Frame),
    1 ≤ F.det →
      ∃ G,
        F.lattice = G.lattice ∧
          G.det = F.det ∧ ∀ (t : ℤ), G.a ^ 2 + G.c ^ 2 ≤ (G.b + G.a * ↑t) ^ 2 + (G.d + G.c * ↑t) ^ 2
~~~

**private theorem** [`HyperbolicCorners.Shear.col_pos`](../HyperbolicCorners/Auto/Reduction.lean#L145)

~~~lean
  ∀ {F : HyperbolicCorners.Shear.Frame}, 1 ≤ |F.det| → 0 < F.a ^ 2 + F.c ^ 2
~~~

**private theorem** [`HyperbolicCorners.Shear.minimal_size`](../HyperbolicCorners/Auto/Reduction.lean#L152)

~~~lean
  ∀ (F : HyperbolicCorners.Shear.Frame),
    1 ≤ F.det →
      F.det ≤ 2 →
        (∀ (t : ℤ), F.a ^ 2 + F.c ^ 2 ≤ (F.b + F.a * ↑t) ^ 2 + (F.d + F.c * ↑t) ^ 2) →
          F.a ^ 2 + F.c ^ 2 ≤ 3
~~~

**private def** [`HyperbolicCorners.Shear.baseSquare`](../HyperbolicCorners/Auto/Reduction.lean#L169)

~~~lean
  Set (ℝ × ℝ)
~~~

**private def** [`HyperbolicCorners.Shear.rectangle`](../HyperbolicCorners/Auto/Reduction.lean#L171)

~~~lean
  ℝ → Set (ℝ × ℝ)
~~~

**private def** [`HyperbolicCorners.Shear.core`](../HyperbolicCorners/Auto/Reduction.lean#L174)

~~~lean
  Set HyperbolicCorners.Shear.Raw
~~~

**private theorem** [`HyperbolicCorners.Shear.rectangle_volume`](../HyperbolicCorners/Auto/Reduction.lean#L177)

~~~lean
  ∀ (a : ℝ), MeasureTheory.volume (HyperbolicCorners.Shear.rectangle a) ≤ ENNReal.ofReal 24
~~~

**private theorem** [`HyperbolicCorners.Shear.base_meas`](../HyperbolicCorners/Auto/Reduction.lean#L191)

~~~lean
  MeasurableSet HyperbolicCorners.Shear.baseSquare
~~~

**private theorem** [`HyperbolicCorners.Shear.core_meas`](../HyperbolicCorners/Auto/Reduction.lean#L194)

~~~lean
  MeasurableSet HyperbolicCorners.Shear.core
~~~

**private theorem** [`HyperbolicCorners.Shear.core_finite`](../HyperbolicCorners/Auto/Reduction.lean#L204)

~~~lean
  MeasureTheory.volume HyperbolicCorners.Shear.core < ⊤
~~~

**private theorem** [`HyperbolicCorners.Shear.rectangle_mem`](../HyperbolicCorners/Auto/Reduction.lean#L228)

~~~lean
  ∀ {a c b d : ℝ},
    a ≠ 0 →
      |a| ≤ 2 →
        |c| ≤ 2 → |b| ≤ |a| → |a * d - b * c| ≤ 2 → (b, d) ∈ HyperbolicCorners.Shear.rectangle a
~~~

**private def** [`HyperbolicCorners.Shear.coords`](../HyperbolicCorners/Auto/Reduction.lean#L242)

~~~lean
  HyperbolicCorners.Shear.Frame → HyperbolicCorners.Shear.Raw
~~~

**private theorem** [`HyperbolicCorners.Shear.axis_reduce`](../HyperbolicCorners/Auto/Reduction.lean#L244)

~~~lean
  ∀ (F : HyperbolicCorners.Shear.Frame),
    F.a ≠ 0 →
      1 ≤ |F.det| →
        |F.det| ≤ 2 →
          F.a ^ 2 + F.c ^ 2 ≤ 3 →
            ∃ z ∈ HyperbolicCorners.Shear.core,
              (HyperbolicCorners.Shear.frame z).det = F.det ∧
                F.lattice = (HyperbolicCorners.Shear.frame z).lattice
~~~

**private def** [`HyperbolicCorners.Shear.swapRows`](../HyperbolicCorners/Auto/Reduction.lean#L278)

~~~lean
  HyperbolicCorners.Shear.Raw → HyperbolicCorners.Shear.Raw
~~~

**private theorem** [`HyperbolicCorners.Shear.swap_preserving`](../HyperbolicCorners/Auto/Reduction.lean#L280)

~~~lean
  MeasureTheory.MeasurePreserving HyperbolicCorners.Shear.swapRows MeasureTheory.volume
    MeasureTheory.volume
~~~

**private theorem** [`HyperbolicCorners.Shear.swap_det`](../HyperbolicCorners/Auto/Reduction.lean#L285)

~~~lean
  ∀ (x : HyperbolicCorners.Shear.Raw),
    (HyperbolicCorners.Shear.frame (HyperbolicCorners.Shear.swapRows x)).det =
      -(HyperbolicCorners.Shear.frame x).det
~~~

**private theorem** [`HyperbolicCorners.Shear.swap_lattice`](../HyperbolicCorners/Auto/Reduction.lean#L289)

~~~lean
  ∀ (x : HyperbolicCorners.Shear.Raw),
    (HyperbolicCorners.Shear.frame (HyperbolicCorners.Shear.swapRows x)).lattice =
      Prod.swap ⁻¹' (HyperbolicCorners.Shear.frame x).lattice
~~~

**theorem** [`HyperbolicCorners.Shear.reduction`](../HyperbolicCorners/Auto/Reduction.lean#L300)

~~~lean
  ∃ T,
    MeasurableSet T ∧
      MeasureTheory.volume T ≠ ⊤ ∧
        ∀ (x : HyperbolicCorners.Shear.Raw),
          HyperbolicCorners.Shear.Valid x →
            ∃ y ∈ T, HyperbolicCorners.Shear.Valid y ∧ HyperbolicCorners.Shear.Related x y
~~~

## Rescale

**theorem** [`HyperbolicCorners.Fourier.multiplier_reflect`](../HyperbolicCorners/Auto/Rescale.lean#L23)

~~~lean
  ∀ (ξ ν : ℝ),
    HyperbolicCorners.Fourier.multiplier (-ξ) (-ν) = star (HyperbolicCorners.Fourier.multiplier ξ ν)
~~~

**private theorem** [`HyperbolicCorners.Fourier.to_window`](../HyperbolicCorners/Auto/Rescale.lean#L35)

~~~lean
  ∀ {N ξ : ℝ}, 0 < N → ξ ∈ Set.Icc (N / 8) (2 * N) → ξ / N ∈ HyperbolicCorners.Fourier.window
~~~

**private theorem** [`HyperbolicCorners.Fourier.to_block`](../HyperbolicCorners/Auto/Rescale.lean#L38)

~~~lean
  ∀ {N a : ℝ} {f : ℝ → ℂ},
    0 < N →
      (∀ᵐ (x : ℝ), f x ≠ 0 → x ∈ Set.Icc (N / 8) (2 * N) ∧ x - a ∈ Set.Icc (N / 8) (2 * N)) →
        ∀ᵐ (x : ℝ), f (N * x) ≠ 0 → x ∈ HyperbolicCorners.Fourier.block (a / N)
~~~

**private theorem** [`HyperbolicCorners.Fourier.unscale`](../HyperbolicCorners/Auto/Rescale.lean#L48)

~~~lean
  ∀ {N : ℝ},
    0 < N → ∀ {D E F v : ℝ}, (N ^ 2)⁻¹ * v ≤ D * √(N⁻¹ * E) * √(N⁻¹ * F) → v ≤ D * N * √E * √F
~~~

**theorem** [`HyperbolicCorners.Fourier.ShellData.positive_shift`](../HyperbolicCorners/Auto/Rescale.lean#L59)

~~~lean
  ∀ {N a b C : ℝ} {α dα : ℝ → ℝ → ℂ} {f g : ℝ → ℂ},
    HyperbolicCorners.Fourier.ShellData N C α dα →
      1 ≤ |a| + |b| →
        Measurable f →
          Measurable g →
            MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2) MeasureTheory.volume →
              MeasureTheory.Integrable (fun y => ‖g y‖ ^ 2) MeasureTheory.volume →
                (∀ᵐ (x : ℝ),
                    f x ≠ 0 → x ∈ Set.Icc (N / 8) (2 * N) ∧ x - a ∈ Set.Icc (N / 8) (2 * N)) →
                  (∀ᵐ (y : ℝ),
                      g y ≠ 0 → y ∈ Set.Icc (N / 8) (2 * N) ∧ y - b ∈ Set.Icc (N / 8) (2 * N)) →
                    ‖∫ (p : ℝ × ℝ),
                          HyperbolicCorners.Fourier.shiftMult N a b p.1 p.2 * f p.1 * g p.2‖ ≤
                      √(HyperbolicCorners.Fourier.gramConstant (2 * C ^ 2)) * N *
                            (|a| + |b|) ^ (-1 / 8) *
                          √(∫ (x : ℝ), ‖f x‖ ^ 2) *
                        √(∫ (y : ℝ), ‖g y‖ ^ 2)
~~~

**private def** [`HyperbolicCorners.Fourier.reflected`](../HyperbolicCorners/Auto/Rescale.lean#L86)

~~~lean
  (ℝ → ℂ) → ℝ → ℂ
~~~

**private theorem** [`HyperbolicCorners.Fourier.reflected_meas`](../HyperbolicCorners/Auto/Rescale.lean#L88)

~~~lean
  ∀ {f : ℝ → ℂ}, Measurable f → Measurable (HyperbolicCorners.Fourier.reflected f)
~~~

**private theorem** [`HyperbolicCorners.Fourier.reflected_integrable`](../HyperbolicCorners/Auto/Rescale.lean#L91)

~~~lean
  ∀ {f : ℝ → ℂ},
    MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2) MeasureTheory.volume →
      MeasureTheory.Integrable (fun x => ‖HyperbolicCorners.Fourier.reflected f x‖ ^ 2)
        MeasureTheory.volume
~~~

**private theorem** [`HyperbolicCorners.Fourier.reflected_sq`](../HyperbolicCorners/Auto/Rescale.lean#L96)

~~~lean
  ∀ (f : ℝ → ℂ), ∫ (x : ℝ), ‖HyperbolicCorners.Fourier.reflected f x‖ ^ 2 = ∫ (x : ℝ), ‖f x‖ ^ 2
~~~

**private theorem** [`HyperbolicCorners.Fourier.reflected_support`](../HyperbolicCorners/Auto/Rescale.lean#L100)

~~~lean
  ∀ {N a : ℝ} {f : ℝ → ℂ},
    (∀ᵐ (x : ℝ), f x ≠ 0 → -x ∈ Set.Icc (N / 8) (2 * N) ∧ -(x - a) ∈ Set.Icc (N / 8) (2 * N)) →
      ∀ᵐ (x : ℝ),
        HyperbolicCorners.Fourier.reflected f x ≠ 0 →
          x ∈ Set.Icc (N / 8) (2 * N) ∧ x - -a ∈ Set.Icc (N / 8) (2 * N)
~~~

**private theorem** [`HyperbolicCorners.Fourier.reflected_integral`](../HyperbolicCorners/Auto/Rescale.lean#L110)

~~~lean
  ∀ (N a b : ℝ) (f g : ℝ → ℂ),
    ‖∫ (p : ℝ × ℝ),
          HyperbolicCorners.Fourier.shiftMult N (-a) (-b) p.1 p.2 *
              HyperbolicCorners.Fourier.reflected f p.1 *
            HyperbolicCorners.Fourier.reflected g p.2‖ =
      ‖∫ (p : ℝ × ℝ), HyperbolicCorners.Fourier.shiftMult N a b p.1 p.2 * f p.1 * g p.2‖
~~~

**theorem** [`HyperbolicCorners.Fourier.StationaryBound.small`](../HyperbolicCorners/Auto/Rescale.lean#L132)

~~~lean
  HyperbolicCorners.Fourier.StationaryBound → HyperbolicCorners.Fourier.SmallShiftBound
~~~

**theorem** [`HyperbolicCorners.Fourier.StationaryBound.shift`](../HyperbolicCorners/Auto/Rescale.lean#L148)

~~~lean
  HyperbolicCorners.Fourier.StationaryBound → HyperbolicCorners.Fourier.ShiftBound
~~~

## Retention

**theorem** [`HyperbolicCorners.exists_retained_shift`](../HyperbolicCorners/Auto/Retention.lean#L31)

~~~lean
  ∀ {Ω : Type} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {R w : ℝ},
    0 ≤ R →
      0 ≤ w →
        ∀ {E : Set (Ω × ℝ × ℝ)},
          MeasurableSet E →
            (∀ p ∈ Set.Ioo 0 R ×ˢ Set.Ioo 0 R, w ≤ μ.real {ω | (ω, p) ∈ E}) →
              ∃ ω A,
                MeasurableSet A ∧
                  A ⊆ Set.Icc 0 R ×ˢ Set.Icc 0 R ∧
                    (∀ p ∈ A, (ω, p) ∈ E) ∧ w * R ^ 2 ≤ MeasureTheory.volume.real A
~~~

**private abbrev** [`HyperbolicCorners.ShiftIndex`](../HyperbolicCorners/Auto/Retention.lean#L64)

~~~lean
  ℝ → Type
~~~

**private theorem** [`HyperbolicCorners.shift_index_exists`](../HyperbolicCorners/Auto/Retention.lean#L68)

~~~lean
  ∀ {Q : ℝ},
    2 ≤ Q →
      ∀ (x b : ℝ), ∃ r m, b + 4 * Q ^ 16 * ↑m < x + ↑↑r / 2 ∧ x + ↑↑r / 2 < b + 4 * Q ^ 16 * ↑m + 1
~~~

**private abbrev** [`HyperbolicCorners.ShiftGrid`](../HyperbolicCorners/Auto/Retention.lean#L96)

~~~lean
  ℝ → ℕ → Type
~~~

**private def** [`HyperbolicCorners.shift`](../HyperbolicCorners/Auto/Retention.lean#L99)

~~~lean
  {Q : ℝ} → {J : ℕ} → HyperbolicCorners.ShiftGrid Q J → ℤ → ℝ
~~~

**private theorem** [`HyperbolicCorners.grid_cost`](../HyperbolicCorners/Auto/Retention.lean#L102)

~~~lean
  ∀ {Q : ℝ},
    2 ≤ Q → ∀ (J : ℕ), ↑(Fintype.card (HyperbolicCorners.ShiftGrid Q J)) ≤ (10 * Q ^ 16) ^ (2 * J + 1)
~~~

**private theorem** [`HyperbolicCorners.realize_word`](../HyperbolicCorners/Auto/Retention.lean#L115)

~~~lean
  ∀ {Q : ℝ},
    2 ≤ Q →
      ∀ (J : ℕ) (p : ℝ × ℝ) (i : ℤ → ℤ),
        ∃ r,
          ∀ j ∈ Finset.Icc (-↑J) ↑J,
            HyperbolicCorners.WalkStrip Q (i j)
              (HyperbolicCorners.walkForm Q (HyperbolicCorners.shift r) j p)
~~~

**private theorem** [`HyperbolicCorners.pointwise_retention`](../HyperbolicCorners/Auto/Retention.lean#L127)

~~~lean
  ∀ {V : Type} {Q : ℝ} {J : ℕ},
    2 ≤ Q →
      ∀ (G : HyperbolicCorners.WalkGraph V Q) (start finish : ℤ → V) (W : Finset (ℤ → ℤ)),
        (∀ i ∈ W, HyperbolicCorners.WalkWord G J start finish i) →
          (∀ i ∈ W, ∀ i' ∈ W, (∀ j ∈ Finset.Icc (-↑J) ↑J, i j = i' j) → i = i') →
            ∀ (p : ℝ × ℝ),
              ↑W.card / (10 * Q ^ 16) ^ (2 * J + 1) ≤
                (ProbabilityTheory.uniformOn Set.univ).real
                  {r | HyperbolicCorners.Retained G J start finish (HyperbolicCorners.shift r) p}
~~~

**theorem** [`HyperbolicCorners.exists_retained_walks`](../HyperbolicCorners/Auto/Retention.lean#L165)

~~~lean
  ∀ {V : Type} {Q R : ℝ} {J : ℕ},
    2 ≤ Q →
      0 ≤ R →
        ∀ (G : HyperbolicCorners.WalkGraph V Q) (start finish : ℤ → V) (W : Finset (ℤ → ℤ)),
          (∀ i ∈ W, HyperbolicCorners.WalkWord G J start finish i) →
            (∀ i ∈ W, ∀ i' ∈ W, (∀ j ∈ Finset.Icc (-↑J) ↑J, i j = i' j) → i = i') →
              ∃ θ A,
                MeasurableSet A ∧
                  A ⊆ Set.Icc 0 R ×ˢ Set.Icc 0 R ∧
                    (∀ p ∈ A, HyperbolicCorners.Retained G J start finish θ p) ∧
                      ↑W.card / (10 * Q ^ 16) ^ (2 * J + 1) * R ^ 2 ≤ MeasureTheory.volume.real A
~~~

## RowIntegral

**def** [`HyperbolicCorners.Fourier.oscillation`](../HyperbolicCorners/Auto/RowIntegral.lean#L38)

~~~lean
  (ℝ → ℝ) → ℝ → ℂ
~~~

**theorem** [`HyperbolicCorners.Fourier.norm_oscillation`](../HyperbolicCorners/Auto/RowIntegral.lean#L40)

~~~lean
  ∀ (φ : ℝ → ℝ) (x : ℝ), ‖HyperbolicCorners.Fourier.oscillation φ x‖ = 1
~~~

**theorem** [`HyperbolicCorners.Fourier.oscillation_deriv`](../HyperbolicCorners/Auto/RowIntegral.lean#L44)

~~~lean
  ∀ {φ : ℝ → ℝ} {d x : ℝ},
    HasDerivAt φ d x →
      HasDerivAt (HyperbolicCorners.Fourier.oscillation φ)
        (↑d * Complex.I * HyperbolicCorners.Fourier.oscillation φ x) x
~~~

**theorem** [`HyperbolicCorners.Fourier.weighted_ibp`](../HyperbolicCorners/Auto/RowIntegral.lean#L55)

~~~lean
  ∀ {a b C μ M : ℝ} {φ D H : ℝ → ℝ} {g g' : ℝ → ℂ},
    a ≤ b →
      0 < μ →
        0 ≤ C →
          (∀ x ∈ Set.Icc a b, HasDerivAt φ (D x) x) →
            (∀ x ∈ Set.Icc a b, HasDerivAt D (H x) x) →
              ContinuousOn H (Set.Icc a b) →
                (∀ x ∈ Set.Icc a b, μ ≤ |D x|) →
                  (∀ x ∈ Set.Icc a b, |H x| ≤ M) →
                    (∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) →
                      ContinuousOn g' (Set.Icc a b) →
                        (∀ x ∈ Set.Icc a b, ‖g x‖ ≤ C ∧ ‖g' x‖ ≤ C) →
                          ‖∫ (x : ℝ) in a..b, g x * HyperbolicCorners.Fourier.oscillation φ x‖ ≤
                            2 * (C * μ⁻¹) + (C * μ⁻¹ + C * (M * μ⁻¹ ^ 2)) * (b - a)
~~~

**theorem** [`HyperbolicCorners.Fourier.split_exceptional`](../HyperbolicCorners/Auto/RowIntegral.lean#L136)

~~~lean
  ∀ {a b C K : ℝ} {g : ℝ → ℂ} {c ρ : ℝ},
    a ≤ b →
      0 < ρ →
        0 ≤ K →
          0 ≤ C →
            ContinuousOn g (Set.Icc a b) →
              (∀ x ∈ Set.Icc a b, ‖g x‖ ≤ C) →
                (∀ (s t : ℝ),
                    a ≤ s →
                      s ≤ t →
                        t ≤ b → (∀ x ∈ Set.Icc s t, ρ ≤ |x - c|) → ‖∫ (x : ℝ) in s..t, g x‖ ≤ K) →
                  ‖∫ (x : ℝ) in a..b, g x‖ ≤ 2 * K + 2 * C * ρ
~~~

**def** [`HyperbolicCorners.Fourier.outerConstant`](../HyperbolicCorners/Auto/RowIntegral.lean#L187)

~~~lean
  ℝ
~~~

**private theorem** [`HyperbolicCorners.Fourier.outer_bound`](../HyperbolicCorners/Auto/RowIntegral.lean#L189)

~~~lean
  ∀ {a b C ρ T : ℝ},
    0 ≤ C →
      0 < ρ →
        ρ ≤ 1 →
          0 < T →
            1 ≤ ρ ^ 3 * T →
              b - a ≤ 2 →
                2 * (C * (ρ * T / 14336)⁻¹) +
                    (C * (ρ * T / 14336)⁻¹ + C * (786432 * T * (ρ * T / 14336)⁻¹ ^ 2)) * (b - a) ≤
                  HyperbolicCorners.Fourier.outerConstant * C * ρ
~~~

**private theorem** [`HyperbolicCorners.Fourier.curvature_continuous`](../HyperbolicCorners/Auto/RowIntegral.lean#L215)

~~~lean
  ∀ {a b A B x x' : ℝ} (N : ℝ),
    x ∈ HyperbolicCorners.Fourier.window →
      x' ∈ HyperbolicCorners.Fourier.window →
        x - A ∈ HyperbolicCorners.Fourier.window →
          x' - A ∈ HyperbolicCorners.Fourier.window →
            (∀ y ∈ Set.Icc a b,
                y ∈ HyperbolicCorners.Fourier.window ∧ y - B ∈ HyperbolicCorners.Fourier.window) →
              ContinuousOn (HyperbolicCorners.Fourier.rowCurvature N A B x x') (Set.Icc a b)
~~~

**theorem** [`HyperbolicCorners.Fourier.row_integral_le`](../HyperbolicCorners/Auto/RowIntegral.lean#L238)

~~~lean
  ∀ {a b C : ℝ} {g g' : ℝ → ℂ} {N A B x x' ρ : ℝ},
    a ≤ b →
      0 ≤ C →
        x ∈ HyperbolicCorners.Fourier.window →
          x' ∈ HyperbolicCorners.Fourier.window →
            x - A ∈ HyperbolicCorners.Fourier.window →
              x' - A ∈ HyperbolicCorners.Fourier.window →
                (∀ y ∈ Set.Icc a b,
                    y ∈ HyperbolicCorners.Fourier.window ∧ y - B ∈ HyperbolicCorners.Fourier.window) →
                  (∀ y ∈ Set.Icc a b, HasDerivAt g (g' y) y) →
                    ContinuousOn g' (Set.Icc a b) →
                      (∀ y ∈ Set.Icc a b, ‖g y‖ ≤ C ∧ ‖g' y‖ ≤ C) →
                        0 < ρ →
                          ρ ≤ 1 →
                            1 ≤ ρ ^ 4 * (|N * A| + |N * B|) →
                              ρ ≤ |x - x'| →
                                ‖∫ (y : ℝ) in a..b,
                                      g y *
                                        HyperbolicCorners.Fourier.oscillation
                                          (fun z =>
                                            2 * Real.pi *
                                              HyperbolicCorners.Fourier.rowPhase N A B x x' z)
                                          y‖ ≤
                                  (2 * HyperbolicCorners.Fourier.outerConstant + 2) * C * ρ
~~~

## Sample

**structure** [`HyperbolicCorners.RandomGrid.Source`](../HyperbolicCorners/Auto/Sample.lean#L14)

~~~lean
  ℝ → ℤ → Type
~~~

**def** [`HyperbolicCorners.RandomGrid.shift`](../HyperbolicCorners/Auto/Sample.lean#L22)

~~~lean
  ℤ → MeasureTheory.Measure ℝ
~~~

**instance** [`HyperbolicCorners.RandomGrid.shift_prob`](../HyperbolicCorners/Auto/Sample.lean#L25)

~~~lean
  ∀ (N : ℤ), MeasureTheory.IsProbabilityMeasure (HyperbolicCorners.RandomGrid.shift N)
~~~

**theorem** [`HyperbolicCorners.RandomGrid.shift_integral`](../HyperbolicCorners/Auto/Sample.lean#L34)

~~~lean
  ∀ (N : ℤ) (f : ℝ → ℝ),
    ∫ (s : ℝ), f s ∂HyperbolicCorners.RandomGrid.shift N =
      (∫ (s : ℝ) in Set.Ico 0 (2 ^ N), f s) / 2 ^ N
~~~

**theorem** [`HyperbolicCorners.RandomGrid.mesh_count`](../HyperbolicCorners/Auto/Sample.lean#L39)

~~~lean
  ∀ (N k : ℤ), ∃ n, 0 < n ∧ 2 ^ N = ↑n * HyperbolicCorners.RandomGrid.mesh N k
~~~

**theorem** [`HyperbolicCorners.RandomGrid.shift_avg`](../HyperbolicCorners/Auto/Sample.lean#L48)

~~~lean
  ∀ (N k : ℤ) (x : ℝ) {f : ℝ → ℝ},
    MeasureTheory.Integrable f MeasureTheory.volume →
      ∫ (s : ℝ),
          HyperbolicCorners.RandomGrid.avg (HyperbolicCorners.RandomGrid.mesh N k) s f
            x ∂HyperbolicCorners.RandomGrid.shift N =
        ∫ (y : ℝ),
          HyperbolicCorners.RandomGrid.tent (HyperbolicCorners.RandomGrid.mesh N k) (x - y) * f y
~~~

**theorem** [`HyperbolicCorners.RandomGrid.shift_phase`](../HyperbolicCorners/Auto/Sample.lean#L54)

~~~lean
  ∀ (N k : ℤ) (x : ℝ) {a : ℝ},
    0 ≤ a →
      a ≤ HyperbolicCorners.RandomGrid.mesh N k →
        ∫ (s : ℝ),
            {t |
                  a ≤
                    x -
                      HyperbolicCorners.RandomGrid.left (HyperbolicCorners.RandomGrid.mesh N k) t
                        x}.indicator
              (fun x => 1) s ∂HyperbolicCorners.RandomGrid.shift N =
          (HyperbolicCorners.RandomGrid.mesh N k - a) / HyperbolicCorners.RandomGrid.mesh N k
~~~

**def** [`HyperbolicCorners.RandomGrid.orient`](../HyperbolicCorners/Auto/Sample.lean#L63)

~~~lean
  Bool → ℝ → ℝ → ℝ × ℝ
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.R_pos`](../HyperbolicCorners/Auto/Sample.lean#L70)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N), 0 < R
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.density_pos`](../HyperbolicCorners/Auto/Sample.lean#L72)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N),
    0 < MeasureTheory.volume.real D.A / R ^ 2
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.density_le_one`](../HyperbolicCorners/Auto/Sample.lean#L74)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N),
    MeasureTheory.volume.real D.A / R ^ 2 ≤ 1
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.mass_ne`](../HyperbolicCorners/Auto/Sample.lean#L77)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N), MeasureTheory.volume D.A ≠ 0
~~~

**def** [`HyperbolicCorners.RandomGrid.Source.point`](../HyperbolicCorners/Auto/Sample.lean#L80)

~~~lean
  {R : ℝ} → {N : ℤ} → HyperbolicCorners.RandomGrid.Source R N → MeasureTheory.Measure (ℝ × ℝ)
~~~

**instance** [`HyperbolicCorners.RandomGrid.Source.point_prob`](../HyperbolicCorners/Auto/Sample.lean#L82)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N),
    MeasureTheory.IsProbabilityMeasure D.point
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.point_integral`](../HyperbolicCorners/Auto/Sample.lean#L87)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N) (g : ℝ × ℝ → ℝ),
    ∫ (p : ℝ × ℝ), g p ∂D.point = (MeasureTheory.volume.real D.A)⁻¹ * ∫ (p : ℝ × ℝ) in D.A, g p
~~~

**def** [`HyperbolicCorners.RandomGrid.Source.sample`](../HyperbolicCorners/Auto/Sample.lean#L93)

~~~lean
  {R : ℝ} →
    {N : ℤ} →
      HyperbolicCorners.RandomGrid.Source R N →
        MeasureTheory.Measure ℝ → MeasureTheory.Measure HyperbolicCorners.SampleSpace
~~~

**instance** [`HyperbolicCorners.RandomGrid.Source.sample_prob`](../HyperbolicCorners/Auto/Sample.lean#L96)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N) {ν : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure ν], MeasureTheory.IsProbabilityMeasure (D.sample ν)
~~~

**def** [`HyperbolicCorners.RandomGrid.Source.otherMeasure`](../HyperbolicCorners/Auto/Sample.lean#L99)

~~~lean
  {R : ℝ} → {N : ℤ} → HyperbolicCorners.RandomGrid.Source R N → MeasureTheory.Measure ℝ
~~~

**instance** [`HyperbolicCorners.RandomGrid.Source.finite_other`](../HyperbolicCorners/Auto/Sample.lean#L101)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N),
    MeasureTheory.IsFiniteMeasure D.otherMeasure
~~~

**def** [`HyperbolicCorners.RandomGrid.Source.ρ`](../HyperbolicCorners/Auto/Sample.lean#L107)

~~~lean
  {R : ℝ} → {N : ℤ} → HyperbolicCorners.RandomGrid.Source R N → MeasureTheory.Measure (ℝ × ℝ)
~~~

**instance** [`HyperbolicCorners.RandomGrid.Source.finite_ρ`](../HyperbolicCorners/Auto/Sample.lean#L109)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N), MeasureTheory.IsFiniteMeasure D.ρ
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.total`](../HyperbolicCorners/Auto/Sample.lean#L111)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N),
    D.ρ.real Set.univ = 1 / (MeasureTheory.volume.real D.A / R ^ 2 * R)
~~~

**def** [`HyperbolicCorners.RandomGrid.Source.input`](../HyperbolicCorners/Auto/Sample.lean#L120)

~~~lean
  {R : ℝ} → {N : ℤ} → HyperbolicCorners.RandomGrid.Source R N → Bool → ℝ × ℝ → ℝ
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.input_measurable`](../HyperbolicCorners/Auto/Sample.lean#L122)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N) (v : Bool), Measurable (D.input v)
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.input_range`](../HyperbolicCorners/Auto/Sample.lean#L127)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N) (v : Bool) (z : ℝ × ℝ),
    0 ≤ D.input v z ∧ D.input v z ≤ 1
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.input_support`](../HyperbolicCorners/Auto/Sample.lean#L131)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N) (v : Bool) (u x : ℝ),
    x ∉ Set.Icc 0 R → D.input v (u, x) = 0
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.point_slices`](../HyperbolicCorners/Auto/Sample.lean#L139)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N) (v : Bool) {g : ℝ × ℝ → ℝ},
    MeasureTheory.IntegrableOn g D.A MeasureTheory.volume →
      ∫ (p : ℝ × ℝ), g p ∂D.point =
        ∫ (u : ℝ),
          ∫ (x : ℝ), D.input v (u, x) * g (HyperbolicCorners.RandomGrid.orient v x u) ∂D.otherMeasure
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.normalized`](../HyperbolicCorners/Auto/Sample.lean#L164)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N) (v : Bool),
    ∫ (z : ℝ × ℝ), ∫ (x : ℝ), D.input v (z.2, x) ∂D.ρ = 1
~~~

**def** [`HyperbolicCorners.RandomGrid.Source.family`](../HyperbolicCorners/Auto/Sample.lean#L175)

~~~lean
  {R : ℝ} →
    {N : ℤ} →
      (D : HyperbolicCorners.RandomGrid.Source R N) →
        Bool → HyperbolicCorners.RandomGrid.LineFamily R (MeasureTheory.volume.real D.A / R ^ 2) N
~~~

## SampleIntegral

**def** [`HyperbolicCorners.RandomGrid.projection`](../HyperbolicCorners/Auto/SampleIntegral.lean#L17)

~~~lean
  Bool → ℝ × ℝ → ℝ → HyperbolicCorners.GridSpace
~~~

**def** [`HyperbolicCorners.RandomGrid.X`](../HyperbolicCorners/Auto/SampleIntegral.lean#L20)

~~~lean
  Bool → HyperbolicCorners.SampleSpace → HyperbolicCorners.GridSpace
~~~

**theorem** [`HyperbolicCorners.RandomGrid.projection_orient`](../HyperbolicCorners/Auto/SampleIntegral.lean#L23)

~~~lean
  ∀ (v : Bool) (x u s : ℝ),
    HyperbolicCorners.RandomGrid.projection v (HyperbolicCorners.RandomGrid.orient v x u) s =
      (x, s, u)
~~~

**theorem** [`HyperbolicCorners.RandomGrid.projection_measurable`](../HyperbolicCorners/Auto/SampleIntegral.lean#L26)

~~~lean
  ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] (v : Bool) {p : Ω → ℝ × ℝ} {s : Ω → ℝ},
    Measurable p →
      Measurable s → Measurable fun z => HyperbolicCorners.RandomGrid.projection v (p z) (s z)
~~~

**theorem** [`HyperbolicCorners.RandomGrid.X_measurable`](../HyperbolicCorners/Auto/SampleIntegral.lean#L33)

~~~lean
  ∀ (v : Bool), Measurable (HyperbolicCorners.RandomGrid.X v)
~~~

**theorem** [`HyperbolicCorners.RandomGrid.bounded_integrable`](../HyperbolicCorners/Auto/SampleIntegral.lean#L36)

~~~lean
  ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ] {g : Ω → ℝ},
    Measurable g → (∀ (z : Ω), |g z| ≤ 1) → MeasureTheory.Integrable g μ
~~~

**private theorem** [`HyperbolicCorners.RandomGrid.unused_shift`](../HyperbolicCorners/Auto/SampleIntegral.lean#L42)

~~~lean
  ∀ (N : ℤ) (v : Bool) (g : ℝ → ℝ),
    ∫ (z : ℝ × ℝ),
        g
          (if v = true then z.2
          else
            z.1) ∂(HyperbolicCorners.RandomGrid.shift N).prod (HyperbolicCorners.RandomGrid.shift N) =
      ∫ (s : ℝ), g s ∂HyperbolicCorners.RandomGrid.shift N
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.joint`](../HyperbolicCorners/Auto/SampleIntegral.lean#L56)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N) {ν : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure ν] (v : Bool) {g : HyperbolicCorners.GridSpace × ℝ → ℝ},
    Measurable g →
      (∀ (z : HyperbolicCorners.GridSpace × ℝ), |g z| ≤ 1) →
        ∫ (w : HyperbolicCorners.SampleSpace),
            g (HyperbolicCorners.RandomGrid.X v w, w.2.1) ∂D.sample ν =
          ∫ (s : ℝ),
            ∫ (p : ℝ × ℝ),
              ∫ (t : ℝ),
                g
                  (HyperbolicCorners.RandomGrid.projection v p s,
                    t) ∂ν ∂D.point ∂HyperbolicCorners.RandomGrid.shift N
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.slices`](../HyperbolicCorners/Auto/SampleIntegral.lean#L87)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N) (v : Bool)
    {k : HyperbolicCorners.GridSpace → ℝ},
    Measurable k →
      (∀ (z : HyperbolicCorners.GridSpace), |k z| ≤ 1) →
        ∫ (s : ℝ),
            ∫ (p : ℝ × ℝ),
              k
                (HyperbolicCorners.RandomGrid.projection v p
                  s) ∂D.point ∂HyperbolicCorners.RandomGrid.shift N =
          ∫ (z : ℝ × ℝ), ∫ (x : ℝ), D.input v (z.2, x) * k (x, z.1, z.2) ∂D.ρ
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.joint_event`](../HyperbolicCorners/Auto/SampleIntegral.lean#L118)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N) {ν : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure ν] (v : Bool) {E : Set (HyperbolicCorners.GridSpace × ℝ)},
    MeasurableSet E →
      (D.sample ν).real {w | (HyperbolicCorners.RandomGrid.X v w, w.2.1) ∈ E} =
        ∫ (z : ℝ × ℝ), ∫ (x : ℝ), D.input v (z.2, x) * ν.real {t | ((x, z.1, z.2), t) ∈ E} ∂D.ρ
~~~

## Schur

**private theorem** [`HyperbolicCorners.Fourier.sqrt_sq`](../HyperbolicCorners/Auto/Schur.lean#L29)

~~~lean
  ∀ (x : ENNReal), (x ^ (1 / 2)) ^ 2 = x
~~~

**theorem** [`HyperbolicCorners.Fourier.schur_weighted`](../HyperbolicCorners/Auto/Schur.lean#L34)

~~~lean
  ∀ {α : Type u_1} [inst : MeasurableSpace α] {μ : MeasureTheory.Measure α} [MeasureTheory.SFinite μ]
    {a b : α → ENNReal},
    Measurable a →
      Measurable b →
        ∀ {K : α → α → ENNReal},
          Measurable (Function.uncurry K) →
            ∀ {R S : α → ENNReal},
              (∀ᵐ (ξ : α) ∂μ, ∫⁻ (η : α), K ξ η ∂μ ≤ R ξ) →
                (∀ᵐ (η : α) ∂μ, ∫⁻ (ξ : α), K ξ η ∂μ ≤ S η) →
                  ∫⁻ (z : α × α), a z.1 * b z.2 * K z.1 z.2 ∂μ.prod μ ≤
                    (∫⁻ (ξ : α), a ξ ^ 2 * R ξ ∂μ) ^ (1 / 2) *
                      (∫⁻ (η : α), b η ^ 2 * S η ∂μ) ^ (1 / 2)
~~~

**private theorem** [`HyperbolicCorners.Fourier.lower_integral_le`](../HyperbolicCorners/Auto/Schur.lean#L88)

~~~lean
  ∀ {X : Type u_1} [inst : MeasurableSpace X] {μ : MeasureTheory.Measure X} {L : ℝ} {g : X → ℂ},
    MeasureTheory.Integrable g μ ∧ ∫ (y : X), ‖g y‖ ∂μ ≤ L → ∫⁻ (y : X), ‖g y‖ₑ ∂μ ≤ ENNReal.ofReal L
~~~

**theorem** [`HyperbolicCorners.Fourier.schur_quadratic`](../HyperbolicCorners/Auto/Schur.lean#L97)

~~~lean
  ∀ {X : Type u_1} [inst : MeasurableSpace X] {μ : MeasureTheory.Measure X} [MeasureTheory.SFinite μ]
    {K : X → X → ℂ} {f : X → ℂ} {L : ℝ},
    0 ≤ L →
      Measurable (Function.uncurry K) →
        Measurable f →
          MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2) μ →
            (∀ᵐ (x : X) ∂μ, MeasureTheory.Integrable (K x) μ ∧ ∫ (y : X), ‖K x y‖ ∂μ ≤ L) →
              (∀ᵐ (y : X) ∂μ,
                  MeasureTheory.Integrable (fun x => K x y) μ ∧ ∫ (x : X), ‖K x y‖ ∂μ ≤ L) →
                ‖∫ (p : X × X), K p.1 p.2 * star (f p.1) * f p.2 ∂μ.prod μ‖ ≤
                  L * ∫ (x : X), ‖f x‖ ^ 2 ∂μ
~~~

## Shears

**def** [`HyperbolicCorners.Shear.A`](../HyperbolicCorners/Auto/Shears.lean#L23)

~~~lean
  ℝ → ℝ × ℝ → ℝ × ℝ
~~~

**def** [`HyperbolicCorners.Shear.B`](../HyperbolicCorners/Auto/Shears.lean#L25)

~~~lean
  ℝ → ℝ → ℝ × ℝ → ℝ × ℝ
~~~

**def** [`HyperbolicCorners.Shear.W`](../HyperbolicCorners/Auto/Shears.lean#L27)

~~~lean
  ℝ → ℝ → Set (ℝ × ℝ)
~~~

**def** [`HyperbolicCorners.Shear.E`](../HyperbolicCorners/Auto/Shears.lean#L30)

~~~lean
  ℝ → ℝ → Set (ℝ × ℝ)
~~~

**def** [`HyperbolicCorners.Shear.Good`](../HyperbolicCorners/Auto/Shears.lean#L33)

~~~lean
  ℝ → ℝ → Set (ℝ × ℝ) → Prop
~~~

**theorem** [`HyperbolicCorners.Shear.cancel`](../HyperbolicCorners/Auto/Shears.lean#L37)

~~~lean
  ∀ {s z D : ℝ},
    0 < D →
      s * z = D →
        ∀ (a b : ℝ),
          HyperbolicCorners.Shear.B D z (HyperbolicCorners.Shear.A (-s) (a, b)) = (a + s * b, -a / s)
~~~

**private theorem** [`HyperbolicCorners.Shear.absMul`](../HyperbolicCorners/Auto/Shears.lean#L48)

~~~lean
  ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y
~~~

**private theorem** [`HyperbolicCorners.Shear.absAdd`](../HyperbolicCorners/Auto/Shears.lean#L52)

~~~lean
  ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x + y| ≤ X + Y
~~~

**private theorem** [`HyperbolicCorners.Shear.absSub`](../HyperbolicCorners/Auto/Shears.lean#L55)

~~~lean
  ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x - y| ≤ X + Y
~~~

**private theorem** [`HyperbolicCorners.Shear.windowBounds`](../HyperbolicCorners/Auto/Shears.lean#L61)

~~~lean
  ∀ {Q η a b : ℝ},
    4 ≤ Q → η ≤ 1 → (a, b) ∈ HyperbolicCorners.Shear.W Q η → |a| ≤ Q ^ 3 ∧ |b| ≤ 1 / Q ∧ |b| ≤ 1
~~~

**private theorem** [`HyperbolicCorners.Shear.position`](../HyperbolicCorners/Auto/Shears.lean#L82)

~~~lean
  ∀ {Q η s a b X : ℝ},
    4 ≤ Q →
      (a, b) ∈ HyperbolicCorners.Shear.W Q η →
        Q ^ 7 ≤ s → s ≤ Q ^ 9 → |X - s * b| ≤ 2 * Q ^ 3 → Q ^ 3 < X ∧ X < Q ^ 8 ∧ |X| ≤ 2 * Q ^ 7
~~~

**theorem** [`HyperbolicCorners.Shear.productIdentity`](../HyperbolicCorners/Auto/Shears.lean#L110)

~~~lean
  ∀ {Q s z b X r : ℝ},
    0 < Q →
      0 < s →
        s * z = Q ^ 16 →
          r = X - s * b →
            ∀ (a k Y : ℝ),
              X * (Y - k * X / Q ^ 16) + a * b =
                (a - r) * b - r * r / s + X * (Y - b) + (z - k) * (X * X) / Q ^ 16
~~~

**theorem** [`HyperbolicCorners.Shear.transfer`](../HyperbolicCorners/Auto/Shears.lean#L125)

~~~lean
  ∀ {Q η s z h k a b X Y : ℝ},
    4 ≤ Q →
      η ≤ 1 →
        12 / Q ≤ η →
          (a, b) ∈ HyperbolicCorners.Shear.W Q η →
            Q ^ 7 ≤ s →
              s ≤ Q ^ 9 →
                s * z = Q ^ 16 →
                  |s - h| < 1 →
                    |z - k| < 1 →
                      |X - (a + h * b)| ≤ 1 / Q ^ 8 →
                        |Y - b| ≤ 1 / Q ^ 8 →
                          HyperbolicCorners.Shear.B (Q ^ 16) k (X, Y) ∈ HyperbolicCorners.Shear.E Q η
~~~

**structure** [`HyperbolicCorners.Shear.Frame`](../HyperbolicCorners/Auto/Shears.lean#L176)

~~~lean
  Type
~~~

**def** [`HyperbolicCorners.Shear.Frame.det`](../HyperbolicCorners/Auto/Shears.lean#L184)

~~~lean
  HyperbolicCorners.Shear.Frame → ℝ
~~~

**def** [`HyperbolicCorners.Shear.Frame.point`](../HyperbolicCorners/Auto/Shears.lean#L186)

~~~lean
  HyperbolicCorners.Shear.Frame → ℤ → ℤ → ℝ × ℝ
~~~

**def** [`HyperbolicCorners.Shear.Frame.lattice`](../HyperbolicCorners/Auto/Shears.lean#L189)

~~~lean
  HyperbolicCorners.Shear.Frame → Set (ℝ × ℝ)
~~~

**def** [`HyperbolicCorners.Shear.Frame.bounded`](../HyperbolicCorners/Auto/Shears.lean#L192)

~~~lean
  HyperbolicCorners.Shear.Frame → ℝ → Prop
~~~

**def** [`HyperbolicCorners.Shear.Frame.close`](../HyperbolicCorners/Auto/Shears.lean#L195)

~~~lean
  HyperbolicCorners.Shear.Frame → HyperbolicCorners.Shear.Frame → ℝ → Prop
~~~

**private theorem** [`HyperbolicCorners.Shear.indexBound`](../HyperbolicCorners/Auto/Shears.lean#L200)

~~~lean
  ∀ {Q w d f g x y : ℝ},
    4 ≤ Q →
      1 ≤ d →
        |f| ≤ Q → |g| ≤ Q → |x| ≤ Q ^ 8 + Q → |y| ≤ Q ^ 8 + Q → d * w = f * x - g * y → |w| ≤ Q ^ 10
~~~

**private theorem** [`HyperbolicCorners.Shear.rowError`](../HyperbolicCorners/Auto/Shears.lean#L219)

~~~lean
  ∀ {Q f g u f' g' u' m n : ℝ},
    4 ≤ Q →
      |m| ≤ Q ^ 10 →
        |n| ≤ Q ^ 10 →
          |f' - f| ≤ 1 / (Q ^ 16) ^ 2 →
            |g' - g| ≤ 1 / (Q ^ 16) ^ 2 →
              |u' - u| ≤ 1 / (Q ^ 16) ^ 2 → |f' * m + g' * n + u' - (f * m + g * n + u)| ≤ 1 / Q ^ 8
~~~

**theorem** [`HyperbolicCorners.Shear.matchPoint`](../HyperbolicCorners/Auto/Shears.lean#L238)

~~~lean
  ∀ {Q X Y : ℝ} {G H : HyperbolicCorners.Shear.Frame},
    4 ≤ Q →
      1 ≤ G.det →
        G.bounded Q →
          G.close H (1 / (Q ^ 16) ^ 2) →
            (X, Y) ∈ G.lattice →
              |X| ≤ Q ^ 8 →
                |Y| ≤ Q ^ 8 → ∃ p ∈ H.lattice, |p.1 - X| ≤ 1 / Q ^ 8 ∧ |p.2 - Y| ≤ 1 / Q ^ 8
~~~

**def** [`HyperbolicCorners.Shear.Matched`](../HyperbolicCorners/Auto/Shears.lean#L268)

~~~lean
  ℝ → ℝ → Set (ℝ × ℝ) → Set (ℝ × ℝ) → Prop
~~~

**theorem** [`HyperbolicCorners.Shear.twoShearExclusion`](../HyperbolicCorners/Auto/Shears.lean#L274)

~~~lean
  ∀ {Q η s z h k i : ℝ} {L R : Set (ℝ × ℝ)},
    4 ≤ Q →
      η ≤ 1 →
        12 / Q ≤ η →
          HyperbolicCorners.Shear.Matched Q i L R →
            HyperbolicCorners.Shear.Good Q η (HyperbolicCorners.Shear.A (i + h) '' L) →
              HyperbolicCorners.Shear.Good Q η (HyperbolicCorners.Shear.B (Q ^ 16) (i + k) '' R) →
                Q ^ 7 ≤ s → s ≤ Q ^ 9 → s * z = Q ^ 16 → |s - h| < 1 → |z - k| < 1 → False
~~~

**theorem** [`HyperbolicCorners.Shear.etaBounds`](../HyperbolicCorners/Auto/Shears.lean#L317)

~~~lean
  ∀ {Q α : ℝ},
    0 < α → 4 ≤ Q → Real.exp α ≤ Q → (24 / α) ^ 2 ≤ Q → α / Real.log Q ≤ 1 ∧ 12 / Q ≤ α / Real.log Q
~~~

## Shells

**private theorem** [`HyperbolicCorners.Fourier.absolute_bound`](../HyperbolicCorners/Auto/Shells.lean#L22)

~~~lean
  ∀ {R L m : ℝ} {c d : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      HyperbolicCorners.Fourier.Coeff d m →
        ∀ (p : ℝ × ℝ),
          0 ≤ R →
            0 ≤ L →
              ∀ (f : ℝ × ℝ → ℂ),
                (∀ (q : ℝ × ℝ),
                    f q ≠ 0 → |q.1| ≤ R ∧ |q.2| ≤ R ∧ ‖f q‖ ≤ L * ‖c q.1 p.2‖ * ‖d q.2 p.1‖) →
                  ‖∫ (q : ℝ × ℝ), f q‖ ≤ 32 * L * R
~~~

**private theorem** [`HyperbolicCorners.Fourier.cut_integrand`](../HyperbolicCorners/Auto/Shells.lean#L82)

~~~lean
  ∀ (S : Set ℝ) (c d : ℝ → ℝ → ℂ) (p q : ℝ × ℝ),
    HyperbolicCorners.Fourier.integrand (HyperbolicCorners.Fourier.cut S c)
        (HyperbolicCorners.Fourier.cut S d) p q =
      (S ×ˢ S).indicator (HyperbolicCorners.Fourier.integrand c d p) q
~~~

**private theorem** [`HyperbolicCorners.Fourier.norm_integrand`](../HyperbolicCorners/Auto/Shells.lean#L88)

~~~lean
  ∀ (c d : ℝ → ℝ → ℂ) (p q : ℝ × ℝ),
    ‖HyperbolicCorners.Fourier.integrand c d p q‖ =
      ‖HyperbolicCorners.Fourier.multiplier q.1 q.2‖ * ‖c q.1 p.2‖ * ‖d q.2 p.1‖
~~~

**theorem** [`HyperbolicCorners.Fourier.low_bound`](../HyperbolicCorners/Auto/Shells.lean#L93)

~~~lean
  ∀ {m : ℝ} {c d : ℝ → ℝ → ℂ} {U : Set (ℝ × ℝ)},
    0 ≤ m →
      m ≤ 256 →
        HyperbolicCorners.Fourier.Coeff c m →
          HyperbolicCorners.Fourier.Coeff d m →
            MeasurableSet U →
              MeasureTheory.volume U ≠ ⊤ →
                MeasureTheory.volume.real U ≤ m →
                  ‖∫ (p : ℝ × ℝ) in U,
                        HyperbolicCorners.Fourier.piece (HyperbolicCorners.Fourier.trunc 1 c)
                          (HyperbolicCorners.Fourier.trunc 1 d) p‖ ≤
                    32 * m
~~~

**private theorem** [`HyperbolicCorners.Fourier.pair_square`](../HyperbolicCorners/Auto/Shells.lean#L113)

~~~lean
  ∀ {N m K : ℝ} {c d : ℝ → ℝ → ℂ} {U : Set (ℝ × ℝ)},
    1 ≤ N →
      0 ≤ m →
        HyperbolicCorners.Fourier.Coeff c m →
          HyperbolicCorners.Fourier.Coeff d m →
            MeasureTheory.volume U ≠ ⊤ →
              MeasureTheory.volume.real U ≤ m →
                ∫ (p : ℝ × ℝ), ‖HyperbolicCorners.Fourier.piece c d p‖ ^ 2 ≤ K * N ^ (-1 / 32) * m →
                  ‖∫ (p : ℝ × ℝ) in U, HyperbolicCorners.Fourier.piece c d p‖ ≤
                    (K + 1) / 2 * N ^ (-1 / 64) * m
~~~

**private def** [`HyperbolicCorners.Fourier.band`](../HyperbolicCorners/Auto/Shells.lean#L140)

~~~lean
  ℝ → ℝ → ℝ → Set ℝ
~~~

**private theorem** [`HyperbolicCorners.Fourier.meas_band`](../HyperbolicCorners/Auto/Shells.lean#L142)

~~~lean
  ∀ (N R e : ℝ), MeasurableSet (HyperbolicCorners.Fourier.band N R e)
~~~

**private theorem** [`HyperbolicCorners.Fourier.band_support`](../HyperbolicCorners/Auto/Shells.lean#L145)

~~~lean
  ∀ {N R : ℝ} {c : ℝ → ℝ → ℂ} {e : ℝ},
    e = 1 ∨ e = -1 →
      R ≤ 2 * N →
        ∀ {ξ y : ℝ},
          HyperbolicCorners.Fourier.cut (HyperbolicCorners.Fourier.band N R e) c ξ y ≠ 0 →
            e * ξ ∈ Set.Icc (N / 8) (2 * N)
~~~

**private def** [`HyperbolicCorners.Fourier.outside`](../HyperbolicCorners/Auto/Shells.lean#L151)

~~~lean
  ℝ → ℝ × ℝ → Prop
~~~

**private theorem** [`HyperbolicCorners.Fourier.outside_spec`](../HyperbolicCorners/Auto/Shells.lean#L154)

~~~lean
  ∀ {N : ℝ} {q : ℝ × ℝ},
    HyperbolicCorners.Fourier.outside N q → q.1 * q.2 ≤ 0 ∨ |q.1| ≤ N / 8 ∨ |q.2| ≤ N / 8
~~~

**private def** [`HyperbolicCorners.Fourier.offPart`](../HyperbolicCorners/Auto/Shells.lean#L166)

~~~lean
  ℝ → ℝ → (ℝ → ℝ → ℂ) → (ℝ → ℝ → ℂ) → ℝ × ℝ → ℝ × ℝ → ℂ
~~~

**private theorem** [`HyperbolicCorners.Fourier.off_eq`](../HyperbolicCorners/Auto/Shells.lean#L171)

~~~lean
  ∀ {N : ℝ},
    0 < N →
      ∀ (R : ℝ) (c d : ℝ → ℝ → ℂ) (p q : ℝ × ℝ),
        HyperbolicCorners.Fourier.offPart N R c d p q =
          {w | max |w.1| |w.2| < R ∧ HyperbolicCorners.Fourier.outside N w}.indicator
            (HyperbolicCorners.Fourier.integrand c d p) q
~~~

**private theorem** [`HyperbolicCorners.Fourier.off_bound`](../HyperbolicCorners/Auto/Shells.lean#L192)

~~~lean
  ∀ {N m : ℝ} {c d : ℝ → ℝ → ℂ},
    1 ≤ N →
      HyperbolicCorners.Fourier.Coeff c m →
        HyperbolicCorners.Fourier.Coeff d m →
          ∀ (p : ℝ × ℝ),
            ‖∫ (q : ℝ × ℝ),
                  HyperbolicCorners.Fourier.offPart N (2 * N) c d p q -
                    HyperbolicCorners.Fourier.offPart N N c d p q‖ ≤
              64 * 10 ^ 16 * N ^ (-1 / 64)
~~~

**private def** [`HyperbolicCorners.Fourier.bothSigns`](../HyperbolicCorners/Auto/Shells.lean#L225)

~~~lean
  ℝ → ℝ → (ℝ → ℝ → ℂ) → (ℝ → ℝ → ℂ) → ℝ × ℝ → ℂ
~~~

**private theorem** [`HyperbolicCorners.Fourier.both_integrable`](../HyperbolicCorners/Auto/Shells.lean#L229)

~~~lean
  ∀ {m : ℝ} {c d : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      HyperbolicCorners.Fourier.Coeff d m →
        ∀ (N R : ℝ),
          MeasureTheory.Integrable (HyperbolicCorners.Fourier.bothSigns N R c d) MeasureTheory.volume
~~~

**private theorem** [`HyperbolicCorners.Fourier.off_integrable`](../HyperbolicCorners/Auto/Shells.lean#L234)

~~~lean
  ∀ {m : ℝ} {c d : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      HyperbolicCorners.Fourier.Coeff d m →
        ∀ (N R : ℝ) (p : ℝ × ℝ),
          MeasureTheory.Integrable (HyperbolicCorners.Fourier.offPart N R c d p) MeasureTheory.volume
~~~

**private theorem** [`HyperbolicCorners.Fourier.off_piece`](../HyperbolicCorners/Auto/Shells.lean#L240)

~~~lean
  ∀ {m : ℝ} {c d : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.Coeff c m →
      HyperbolicCorners.Fourier.Coeff d m →
        ∀ (N R : ℝ) (p : ℝ × ℝ),
          ∫ (q : ℝ × ℝ), HyperbolicCorners.Fourier.offPart N R c d p q =
            HyperbolicCorners.Fourier.piece (HyperbolicCorners.Fourier.trunc R c)
                (HyperbolicCorners.Fourier.trunc R d) p -
              HyperbolicCorners.Fourier.bothSigns N R c d p
~~~

**private theorem** [`HyperbolicCorners.Fourier.nonstationary_pair`](../HyperbolicCorners/Auto/Shells.lean#L251)

~~~lean
  ∀ {N m : ℝ} {c d : ℝ → ℝ → ℂ} {U : Set (ℝ × ℝ)},
    1 ≤ N →
      HyperbolicCorners.Fourier.Coeff c m →
        HyperbolicCorners.Fourier.Coeff d m →
          MeasureTheory.volume U ≠ ⊤ →
            MeasureTheory.volume.real U ≤ m →
              ‖((∫ (p : ℝ × ℝ) in U,
                        HyperbolicCorners.Fourier.piece (HyperbolicCorners.Fourier.trunc (2 * N) c)
                          (HyperbolicCorners.Fourier.trunc (2 * N) d) p) -
                      ∫ (p : ℝ × ℝ) in U, HyperbolicCorners.Fourier.bothSigns N (2 * N) c d p) -
                    ((∫ (p : ℝ × ℝ) in U,
                        HyperbolicCorners.Fourier.piece (HyperbolicCorners.Fourier.trunc N c)
                          (HyperbolicCorners.Fourier.trunc N d) p) -
                      ∫ (p : ℝ × ℝ) in U, HyperbolicCorners.Fourier.bothSigns N N c d p)‖ ≤
                64 * 10 ^ 16 * N ^ (-1 / 64) * m
~~~

**theorem** [`HyperbolicCorners.Fourier.shell_bound`](../HyperbolicCorners/Auto/Shells.lean#L275)

~~~lean
  HyperbolicCorners.Fourier.OnSign →
    ∃ K,
      0 < K ∧
        ∀ {N m : ℝ} {c d : ℝ → ℝ → ℂ} {U : Set (ℝ × ℝ)},
          1 ≤ N →
            0 ≤ m →
              m ≤ 256 →
                HyperbolicCorners.Fourier.Coeff c m →
                  HyperbolicCorners.Fourier.Coeff d m →
                    MeasurableSet U →
                      MeasureTheory.volume U ≠ ⊤ →
                        MeasureTheory.volume.real U ≤ m →
                          ‖(∫ (p : ℝ × ℝ) in U,
                                  HyperbolicCorners.Fourier.piece
                                    (HyperbolicCorners.Fourier.trunc (2 * N) c)
                                    (HyperbolicCorners.Fourier.trunc (2 * N) d) p) -
                                ∫ (p : ℝ × ℝ) in U,
                                  HyperbolicCorners.Fourier.piece
                                    (HyperbolicCorners.Fourier.trunc N c)
                                    (HyperbolicCorners.Fourier.trunc N d) p‖ ≤
                            K * N ^ (-1 / 64) * m
~~~

## ShiftBlock

**structure** [`HyperbolicCorners.Fourier.ShellData`](../HyperbolicCorners/Auto/ShiftBlock.lean#L24)

~~~lean
  ℝ → ℝ → (ℝ → ℝ → ℂ) → (ℝ → ℝ → ℂ) → Prop
~~~

**def** [`HyperbolicCorners.Fourier.shiftMult`](../HyperbolicCorners/Auto/ShiftBlock.lean#L34)

~~~lean
  ℝ → ℝ → ℝ → ℝ → ℝ → ℂ
~~~

**def** [`HyperbolicCorners.Fourier.block`](../HyperbolicCorners/Auto/ShiftBlock.lean#L40)

~~~lean
  ℝ → Set ℝ
~~~

**theorem** [`HyperbolicCorners.Fourier.mem_block`](../HyperbolicCorners/Auto/ShiftBlock.lean#L42)

~~~lean
  ∀ {A x : ℝ},
    x ∈ HyperbolicCorners.Fourier.block A ↔
      x ∈ HyperbolicCorners.Fourier.window ∧ x - A ∈ HyperbolicCorners.Fourier.window
~~~

**private theorem** [`HyperbolicCorners.Fourier.restrict_product`](../HyperbolicCorners/Auto/ShiftBlock.lean#L50)

~~~lean
  ∀ {A B : ℝ} {f g : ℝ → ℂ} {K H : ℝ → ℝ → ℂ},
    (∀ x ∈ HyperbolicCorners.Fourier.block A,
        ∀ y ∈ HyperbolicCorners.Fourier.block B, K x y = H x y) →
      (∀ᵐ (x : ℝ), f x ≠ 0 → x ∈ HyperbolicCorners.Fourier.block A) →
        (∀ᵐ (y : ℝ), g y ≠ 0 → y ∈ HyperbolicCorners.Fourier.block B) →
          ∫ (p : ℝ × ℝ), K p.1 p.2 * f p.1 * g p.2 =
            ∫ (p : ℝ × ℝ),
              H p.1 p.2 * f p.1 *
                g
                  p.2 ∂(MeasureTheory.volume.restrict (HyperbolicCorners.Fourier.block A)).prod
                (MeasureTheory.volume.restrict (HyperbolicCorners.Fourier.block B))
~~~

**private def** [`HyperbolicCorners.Fourier.ShellData.product`](../HyperbolicCorners/Auto/ShiftBlock.lean#L73)

~~~lean
  (ℝ → ℝ → ℂ) → ℝ → ℝ → ℝ → ℝ → ℂ
~~~

**private def** [`HyperbolicCorners.Fourier.ShellData.productDeriv`](../HyperbolicCorners/Auto/ShiftBlock.lean#L74)

~~~lean
  (ℝ → ℝ → ℂ) → (ℝ → ℝ → ℂ) → ℝ → ℝ → ℝ → ℝ → ℂ
~~~

**theorem** [`HyperbolicCorners.Fourier.ShellData.pointwise`](../HyperbolicCorners/Auto/ShiftBlock.lean#L80)

~~~lean
  ∀ {N C x y : ℝ} {α dα : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.ShellData N C α dα →
      x ∈ HyperbolicCorners.Fourier.window →
        y ∈ HyperbolicCorners.Fourier.window →
          ‖HyperbolicCorners.Fourier.multiplier (N * x) (N * y)‖ ≤ C / √N
~~~

**private theorem** [`HyperbolicCorners.Fourier.ShellData.rowAmplitudes`](../HyperbolicCorners/Auto/ShiftBlock.lean#L87)

~~~lean
  ∀ {N A B C : ℝ} {α dα : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.ShellData N C α dα →
      max (1 / 8) (A + 1 / 8) ≤ min 2 (A + 2) →
        max (1 / 8) (B + 1 / 8) ≤ min 2 (B + 2) →
          HyperbolicCorners.Fourier.RowAmplitude A B (max (1 / 8) (A + 1 / 8)) (min 2 (A + 2))
            (max (1 / 8) (B + 1 / 8)) (min 2 (B + 2)) (2 * C ^ 2)
            (HyperbolicCorners.Fourier.ShellData.product α A B)
            (HyperbolicCorners.Fourier.ShellData.productDeriv α dα A B)
~~~

**private theorem** [`HyperbolicCorners.Fourier.ShellData.kernel_identity`](../HyperbolicCorners/Auto/ShiftBlock.lean#L129)

~~~lean
  ∀ {N A B C x y : ℝ} {α dα : ℝ → ℝ → ℂ},
    HyperbolicCorners.Fourier.ShellData N C α dα →
      x ∈ HyperbolicCorners.Fourier.block A →
        y ∈ HyperbolicCorners.Fourier.block B →
          HyperbolicCorners.Fourier.shiftMult N (N * A) (N * B) (N * x) (N * y) =
            HyperbolicCorners.Fourier.kernel N A B (HyperbolicCorners.Fourier.ShellData.product α A B)
              x y
~~~

**theorem** [`HyperbolicCorners.Fourier.ShellData.normalized`](../HyperbolicCorners/Auto/ShiftBlock.lean#L155)

~~~lean
  ∀ {N A B C : ℝ} {α dα : ℝ → ℝ → ℂ} {f g : ℝ → ℂ},
    HyperbolicCorners.Fourier.ShellData N C α dα →
      1 ≤ |N * A| + |N * B| →
        Measurable f →
          Measurable g →
            MeasureTheory.Integrable (fun x => ‖f x‖ ^ 2) MeasureTheory.volume →
              MeasureTheory.Integrable (fun y => ‖g y‖ ^ 2) MeasureTheory.volume →
                (∀ᵐ (x : ℝ), f x ≠ 0 → x ∈ HyperbolicCorners.Fourier.block A) →
                  (∀ᵐ (y : ℝ), g y ≠ 0 → y ∈ HyperbolicCorners.Fourier.block B) →
                    ‖∫ (p : ℝ × ℝ),
                          HyperbolicCorners.Fourier.shiftMult N (N * A) (N * B) (N * p.1) (N * p.2) *
                              f p.1 *
                            g p.2‖ ≤
                      √(HyperbolicCorners.Fourier.gramConstant (2 * C ^ 2)) *
                            (|N * A| + |N * B|) ^ (-1 / 8) *
                          √(∫ (x : ℝ), ‖f x‖ ^ 2) *
                        √(∫ (y : ℝ), ‖g y‖ ^ 2)
~~~

## ShiftBound

**def** [`HyperbolicCorners.Fourier.SmallShiftBound`](../HyperbolicCorners/Auto/ShiftBound.lean#L19)

~~~lean
  Prop
~~~

**def** [`HyperbolicCorners.Fourier.ShiftBound`](../HyperbolicCorners/Auto/ShiftBound.lean#L25)

~~~lean
  Prop
~~~

**def** [`HyperbolicCorners.Fourier.StationaryBound`](../HyperbolicCorners/Auto/ShiftBound.lean#L36)

~~~lean
  Prop
~~~

## Slices

**def** [`HyperbolicCorners.Fourier.xCoeff`](../HyperbolicCorners/Auto/Slices.lean#L17)

~~~lean
  Set (ℝ × ℝ) → ℝ → ℝ → ℂ
~~~

**def** [`HyperbolicCorners.Fourier.yCoeff`](../HyperbolicCorners/Auto/Slices.lean#L20)

~~~lean
  Set (ℝ × ℝ) → ℝ → ℝ → ℂ
~~~

**def** [`HyperbolicCorners.Fourier.weighted`](../HyperbolicCorners/Auto/Slices.lean#L22)

~~~lean
  (ℝ → ℂ) → (ℝ → ℝ → ℂ) → ℝ → ℝ → ℂ
~~~

**theorem** [`HyperbolicCorners.Fourier.xCoeff_meas`](../HyperbolicCorners/Auto/Slices.lean#L26)

~~~lean
  ∀ {A : Set (ℝ × ℝ)},
    IsCompact A → Measurable (Function.uncurry (HyperbolicCorners.Fourier.xCoeff A))
~~~

**theorem** [`HyperbolicCorners.Fourier.swap_compact`](../HyperbolicCorners/Auto/Slices.lean#L33)

~~~lean
  ∀ {A : Set (ℝ × ℝ)}, IsCompact A → IsCompact (Prod.swap ⁻¹' A)
~~~

**theorem** [`HyperbolicCorners.Fourier.swap_box`](../HyperbolicCorners/Auto/Slices.lean#L37)

~~~lean
  ∀ {A : Set (ℝ × ℝ)},
    (∃ z, A ⊆ HyperbolicCorners.Smoothing.box 8 z) →
      ∃ z, Prod.swap ⁻¹' A ⊆ HyperbolicCorners.Smoothing.box 8 z
~~~

**theorem** [`HyperbolicCorners.Fourier.yCoeff_meas`](../HyperbolicCorners/Auto/Slices.lean#L41)

~~~lean
  ∀ {A : Set (ℝ × ℝ)},
    IsCompact A → Measurable (Function.uncurry (HyperbolicCorners.Fourier.yCoeff A))
~~~

**def** [`HyperbolicCorners.Fourier.fiber`](../HyperbolicCorners/Auto/Slices.lean#L44)

~~~lean
  Set (ℝ × ℝ) → ℝ → Set ℝ
~~~

**theorem** [`HyperbolicCorners.Fourier.fiber_meas`](../HyperbolicCorners/Auto/Slices.lean#L46)

~~~lean
  ∀ {A : Set (ℝ × ℝ)}, IsCompact A → ∀ (y : ℝ), MeasurableSet (HyperbolicCorners.Fourier.fiber A y)
~~~

**theorem** [`HyperbolicCorners.Fourier.fiber_sub`](../HyperbolicCorners/Auto/Slices.lean#L49)

~~~lean
  ∀ {A : Set (ℝ × ℝ)} {z : ℝ × ℝ},
    A ⊆ HyperbolicCorners.Smoothing.box 8 z →
      ∀ (y : ℝ), HyperbolicCorners.Fourier.fiber A y ⊆ Set.Icc (z.1 - 8) (z.1 + 8)
~~~

**theorem** [`HyperbolicCorners.Fourier.fiber_fin`](../HyperbolicCorners/Auto/Slices.lean#L52)

~~~lean
  ∀ {A : Set (ℝ × ℝ)},
    (∃ z, A ⊆ HyperbolicCorners.Smoothing.box 8 z) →
      ∀ (y : ℝ), MeasureTheory.volume (HyperbolicCorners.Fourier.fiber A y) ≠ ⊤
~~~

**theorem** [`HyperbolicCorners.Fourier.fiber_area`](../HyperbolicCorners/Auto/Slices.lean#L56)

~~~lean
  ∀ {A : Set (ℝ × ℝ)},
    (∃ z, A ⊆ HyperbolicCorners.Smoothing.box 8 z) →
      ∀ (y : ℝ), MeasureTheory.volume.real (HyperbolicCorners.Fourier.fiber A y) ≤ 16
~~~

**theorem** [`HyperbolicCorners.Fourier.xCoeff_bound`](../HyperbolicCorners/Auto/Slices.lean#L62)

~~~lean
  ∀ {A : Set (ℝ × ℝ)},
    IsCompact A →
      (∃ z, A ⊆ HyperbolicCorners.Smoothing.box 8 z) →
        ∀ (ξ y : ℝ), ‖HyperbolicCorners.Fourier.xCoeff A ξ y‖ ≤ 16
~~~

**theorem** [`HyperbolicCorners.Fourier.yCoeff_bound`](../HyperbolicCorners/Auto/Slices.lean#L72)

~~~lean
  ∀ {A : Set (ℝ × ℝ)},
    IsCompact A →
      (∃ z, A ⊆ HyperbolicCorners.Smoothing.box 8 z) →
        ∀ (ξ y : ℝ), ‖HyperbolicCorners.Fourier.yCoeff A ξ y‖ ≤ 16
~~~

**theorem** [`HyperbolicCorners.Fourier.xCoeff_energy`](../HyperbolicCorners/Auto/Slices.lean#L75)

~~~lean
  ∀ {A : Set (ℝ × ℝ)},
    IsCompact A →
      (∃ z, A ⊆ HyperbolicCorners.Smoothing.box 8 z) →
        ∀ (y : ℝ),
          MeasureTheory.Integrable (fun ξ => ‖HyperbolicCorners.Fourier.xCoeff A ξ y‖ ^ 2)
              MeasureTheory.volume ∧
            ∫ (ξ : ℝ), ‖HyperbolicCorners.Fourier.xCoeff A ξ y‖ ^ 2 =
              MeasureTheory.volume.real (HyperbolicCorners.Fourier.fiber A y)
~~~

## Stationary

**private theorem** [`HyperbolicCorners.Fourier.monotone_ibp`](../HyperbolicCorners/Auto/Stationary.lean#L32)

~~~lean
  ∀ {a b C μ : ℝ} {φ D H : ℝ → ℝ} {g g' : ℝ → ℂ},
    b - a ≤ 1 →
      a ≤ b →
        0 < μ →
          0 ≤ C →
            (∀ x ∈ Set.Icc a b, HasDerivAt φ (D x) x) →
              (∀ x ∈ Set.Icc a b, HasDerivAt D (H x) x) →
                ContinuousOn H (Set.Icc a b) →
                  (∀ x ∈ Set.Icc a b, μ ≤ |D x|) →
                    (∀ x ∈ Set.Icc a b, 0 ≤ H x) →
                      (∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) →
                        ContinuousOn g' (Set.Icc a b) →
                          (∀ x ∈ Set.Icc a b, ‖g x‖ ≤ C ∧ ‖g' x‖ ≤ C) →
                            ‖∫ (x : ℝ) in a..b, g x * HyperbolicCorners.Fourier.oscillation φ x‖ ≤
                              5 * (C * μ⁻¹)
~~~

**private def** [`HyperbolicCorners.Fourier.theta`](../HyperbolicCorners/Auto/Stationary.lean#L133)

~~~lean
  ℝ → ℝ → ℝ → ℝ → ℝ
~~~

**private def** [`HyperbolicCorners.Fourier.thetaU`](../HyperbolicCorners/Auto/Stationary.lean#L136)

~~~lean
  ℝ → ℝ → ℝ → ℝ → ℝ
~~~

**private def** [`HyperbolicCorners.Fourier.thetaUU`](../HyperbolicCorners/Auto/Stationary.lean#L137)

~~~lean
  ℝ → ℝ → ℝ → ℝ
~~~

**private def** [`HyperbolicCorners.Fourier.thetaS`](../HyperbolicCorners/Auto/Stationary.lean#L138)

~~~lean
  ℝ → ℝ → ℝ → ℝ → ℝ
~~~

**private def** [`HyperbolicCorners.Fourier.expo`](../HyperbolicCorners/Auto/Stationary.lean#L139)

~~~lean
  ℝ → ℝ → ℝ → ℝ → ℂ
~~~

**private theorem** [`HyperbolicCorners.Fourier.u_pos`](../HyperbolicCorners/Auto/Stationary.lean#L143)

~~~lean
  ∀ {u : ℝ}, u ∈ Set.Icc 1 2 → 0 < u
~~~

**private theorem** [`HyperbolicCorners.Fourier.w_pos`](../HyperbolicCorners/Auto/Stationary.lean#L144)

~~~lean
  ∀ {r : ℝ}, r ∈ HyperbolicCorners.Fourier.window → 0 < r
~~~

**private theorem** [`HyperbolicCorners.Fourier.theta_du`](../HyperbolicCorners/Auto/Stationary.lean#L146)

~~~lean
  ∀ {u : ℝ} (N r s : ℝ),
    u ∈ Set.Icc 1 2 →
      HasDerivAt (HyperbolicCorners.Fourier.theta N r s) (HyperbolicCorners.Fourier.thetaU N r s u) u
~~~

**private theorem** [`HyperbolicCorners.Fourier.theta_duu`](../HyperbolicCorners/Auto/Stationary.lean#L153)

~~~lean
  ∀ {u : ℝ} (N r s : ℝ),
    u ∈ Set.Icc 1 2 →
      HasDerivAt (HyperbolicCorners.Fourier.thetaU N r s) (HyperbolicCorners.Fourier.thetaUU N s u) u
~~~

**private theorem** [`HyperbolicCorners.Fourier.theta_ds`](../HyperbolicCorners/Auto/Stationary.lean#L160)

~~~lean
  ∀ {s : ℝ} (N r u : ℝ),
    0 < s →
      HasDerivAt (fun v => HyperbolicCorners.Fourier.theta N r v u)
        (HyperbolicCorners.Fourier.thetaS N r s u) s
~~~

**private theorem** [`HyperbolicCorners.Fourier.center_sq`](../HyperbolicCorners/Auto/Stationary.lean#L167)

~~~lean
  ∀ {r s : ℝ}, 0 < r → 0 < s → r * HyperbolicCorners.Fourier.center r s ^ 2 = s
~~~

**private theorem** [`HyperbolicCorners.Fourier.theta_factor`](../HyperbolicCorners/Auto/Stationary.lean#L171)

~~~lean
  ∀ {r s u : ℝ} (N : ℝ),
    0 < r →
      0 < s →
        0 < u →
          HyperbolicCorners.Fourier.thetaU N r s u =
            2 * Real.pi * N * r * (u - HyperbolicCorners.Fourier.center r s) *
                (u + HyperbolicCorners.Fourier.center r s) /
              u ^ 2
~~~

**private theorem** [`HyperbolicCorners.Fourier.theta_away`](../HyperbolicCorners/Auto/Stationary.lean#L178)

~~~lean
  ∀ {N r s u : ℝ},
    0 < N →
      r ∈ HyperbolicCorners.Fourier.window →
        s ∈ HyperbolicCorners.Fourier.window →
          u ∈ Set.Icc 1 2 →
            (√N)⁻¹ ≤ |u - HyperbolicCorners.Fourier.center r s| →
              √N / 32 ≤ |HyperbolicCorners.Fourier.thetaU N r s u|
~~~

**private theorem** [`HyperbolicCorners.Fourier.expo_cont`](../HyperbolicCorners/Auto/Stationary.lean#L196)

~~~lean
  ∀ (N r s : ℝ), ContinuousOn (HyperbolicCorners.Fourier.expo N r s) (Set.Icc 1 2)
~~~

**private theorem** [`HyperbolicCorners.Fourier.oscillatory_bound`](../HyperbolicCorners/Auto/Stationary.lean#L201)

~~~lean
  ∀ {C N r s : ℝ},
    0 < N →
      r ∈ HyperbolicCorners.Fourier.window →
        s ∈ HyperbolicCorners.Fourier.window →
          ∀ {w w' : ℝ → ℝ},
            0 ≤ C →
              (∀ u ∈ Set.Icc 1 2, HasDerivAt w (w' u) u) →
                ContinuousOn w' (Set.Icc 1 2) →
                  (∀ u ∈ Set.Icc 1 2, |w u| ≤ C ∧ |w' u| ≤ C) →
                    ‖↑√N * ∫ (u : ℝ) in 1..2, ↑(w u) * HyperbolicCorners.Fourier.expo N r s u‖ ≤
                      322 * C
~~~

**private def** [`HyperbolicCorners.Fourier.amp0`](../HyperbolicCorners/Auto/Stationary.lean#L241)

~~~lean
  ℝ → ℝ → ℝ → ℝ → ℂ
~~~

**private def** [`HyperbolicCorners.Fourier.damp0`](../HyperbolicCorners/Auto/Stationary.lean#L243)

~~~lean
  ℝ → ℝ → ℝ → ℝ → ℂ
~~~

**private def** [`HyperbolicCorners.Fourier.amp`](../HyperbolicCorners/Auto/Stationary.lean#L246)

~~~lean
  ℝ → ℝ → ℝ → ℂ
~~~

**private def** [`HyperbolicCorners.Fourier.damp`](../HyperbolicCorners/Auto/Stationary.lean#L249)

~~~lean
  ℝ → ℝ → ℝ → ℂ
~~~

**private theorem** [`HyperbolicCorners.Fourier.amp0_meas`](../HyperbolicCorners/Auto/Stationary.lean#L252)

~~~lean
  ∀ (N : ℝ), Measurable fun z => HyperbolicCorners.Fourier.amp0 N z.1.1 z.1.2 z.2
~~~

**private theorem** [`HyperbolicCorners.Fourier.amp_meas`](../HyperbolicCorners/Auto/Stationary.lean#L257)

~~~lean
  ∀ (N : ℝ), Measurable (Function.uncurry (HyperbolicCorners.Fourier.amp N))
~~~

**private theorem** [`HyperbolicCorners.Fourier.damp0_meas`](../HyperbolicCorners/Auto/Stationary.lean#L263)

~~~lean
  ∀ (N r s : ℝ), Measurable (HyperbolicCorners.Fourier.damp0 N r s)
~~~

**private theorem** [`HyperbolicCorners.Fourier.damp0_bound`](../HyperbolicCorners/Auto/Stationary.lean#L267)

~~~lean
  ∀ (N r : ℝ),
    ∃ B, ∀ s ∈ Set.Icc (1 / 16) 3, ∀ u ∈ Set.Icc 1 2, ‖HyperbolicCorners.Fourier.damp0 N r s u‖ ≤ B
~~~

**private theorem** [`HyperbolicCorners.Fourier.damp_cont`](../HyperbolicCorners/Auto/Stationary.lean#L279)

~~~lean
  ∀ (N r : ℝ), ContinuousOn (HyperbolicCorners.Fourier.damp N r) HyperbolicCorners.Fourier.window
~~~

**private theorem** [`HyperbolicCorners.Fourier.amp_deriv`](../HyperbolicCorners/Auto/Stationary.lean#L295)

~~~lean
  ∀ {s : ℝ} (N r : ℝ),
    s ∈ HyperbolicCorners.Fourier.window →
      HasDerivAt (HyperbolicCorners.Fourier.amp N r) (HyperbolicCorners.Fourier.damp N r s) s
~~~

**private theorem** [`HyperbolicCorners.Fourier.derivative_identity`](../HyperbolicCorners/Auto/Stationary.lean#L315)

~~~lean
  ∀ {r s u : ℝ} (N : ℝ),
    r ∈ HyperbolicCorners.Fourier.window →
      s ∈ HyperbolicCorners.Fourier.window →
        u ∈ Set.Icc 1 2 →
          HyperbolicCorners.Fourier.ζ u * HyperbolicCorners.Fourier.thetaS N r s u =
            -(HyperbolicCorners.Fourier.weight r s u * HyperbolicCorners.Fourier.thetaU N r s u)
~~~

**private theorem** [`HyperbolicCorners.Fourier.derivative_weight`](../HyperbolicCorners/Auto/Stationary.lean#L330)

~~~lean
  ∀ {r s : ℝ} (N : ℝ),
    r ∈ HyperbolicCorners.Fourier.window →
      s ∈ HyperbolicCorners.Fourier.window →
        HyperbolicCorners.Fourier.damp N r s =
          ↑√N *
            ∫ (u : ℝ) in 1..2,
              ↑(HyperbolicCorners.Fourier.weight₁ r s u) * HyperbolicCorners.Fourier.expo N r s u
~~~

**private theorem** [`HyperbolicCorners.Fourier.factor`](../HyperbolicCorners/Auto/Stationary.lean#L364)

~~~lean
  ∀ {N r : ℝ},
    0 < N →
      r ∈ HyperbolicCorners.Fourier.window →
        ∀ (s : ℝ),
          HyperbolicCorners.Fourier.multiplier (N * r) (N * s) =
            (↑√N)⁻¹ * HyperbolicCorners.Fourier.amp N r s *
              HyperbolicCorners.Fourier.oscillation (fun t => 2 * Real.pi * (2 * N * √(r * t))) s
~~~

**theorem** [`HyperbolicCorners.Fourier.stationaryPhase`](../HyperbolicCorners/Auto/Stationary.lean#L382)

~~~lean
  ∃ C,
    0 < C ∧
      ∀ (N : ℝ),
        1 ≤ N →
          ∃ α dα,
            Measurable (Function.uncurry α) ∧
              (∀ r ∈ HyperbolicCorners.Fourier.window,
                  ContinuousOn (dα r) HyperbolicCorners.Fourier.window) ∧
                ∀ r ∈ HyperbolicCorners.Fourier.window,
                  ∀ s ∈ HyperbolicCorners.Fourier.window,
                    HasDerivAt (α r) (dα r s) s ∧
                      ‖α r s‖ ≤ C ∧
                        ‖dα r s‖ ≤ C ∧
                          HyperbolicCorners.Fourier.multiplier (N * r) (N * s) =
                            (↑√N)⁻¹ * α r s *
                              HyperbolicCorners.Fourier.oscillation
                                (fun t => 2 * Real.pi * (2 * N * √(r * t))) s
~~~

## StationaryWeight

**def** [`HyperbolicCorners.Fourier.center`](../HyperbolicCorners/Auto/StationaryWeight.lean#L13)

~~~lean
  ℝ → ℝ → ℝ
~~~

**def** [`HyperbolicCorners.Fourier.weight`](../HyperbolicCorners/Auto/StationaryWeight.lean#L15)

~~~lean
  ℝ → ℝ → ℝ → ℝ
~~~

**def** [`HyperbolicCorners.Fourier.weight₁`](../HyperbolicCorners/Auto/StationaryWeight.lean#L18)

~~~lean
  ℝ → ℝ → ℝ → ℝ
~~~

**def** [`HyperbolicCorners.Fourier.weight₂`](../HyperbolicCorners/Auto/StationaryWeight.lean#L22)

~~~lean
  ℝ → ℝ → ℝ → ℝ
~~~

**private theorem** [`HyperbolicCorners.Fourier.win_pos`](../HyperbolicCorners/Auto/StationaryWeight.lean#L29)

~~~lean
  ∀ {r : ℝ}, r ∈ HyperbolicCorners.Fourier.window → 0 < r
~~~

**theorem** [`HyperbolicCorners.Fourier.center_pos`](../HyperbolicCorners/Auto/StationaryWeight.lean#L31)

~~~lean
  ∀ {r s : ℝ},
    r ∈ HyperbolicCorners.Fourier.window →
      s ∈ HyperbolicCorners.Fourier.window → 0 < HyperbolicCorners.Fourier.center r s
~~~

**theorem** [`HyperbolicCorners.Fourier.weight_deriv`](../HyperbolicCorners/Auto/StationaryWeight.lean#L34)

~~~lean
  ∀ {r s u : ℝ},
    r ∈ HyperbolicCorners.Fourier.window →
      s ∈ HyperbolicCorners.Fourier.window →
        u ∈ Set.Icc 1 2 →
          HasDerivAt (HyperbolicCorners.Fourier.weight r s) (HyperbolicCorners.Fourier.weight₁ r s u)
            u
~~~

**theorem** [`HyperbolicCorners.Fourier.weight₁_deriv`](../HyperbolicCorners/Auto/StationaryWeight.lean#L47)

~~~lean
  ∀ {r s u : ℝ},
    r ∈ HyperbolicCorners.Fourier.window →
      s ∈ HyperbolicCorners.Fourier.window →
        u ∈ Set.Icc 1 2 →
          HasDerivAt (HyperbolicCorners.Fourier.weight₁ r s) (HyperbolicCorners.Fourier.weight₂ r s u)
            u
~~~

**theorem** [`HyperbolicCorners.Fourier.weight₂_cont`](../HyperbolicCorners/Auto/StationaryWeight.lean#L65)

~~~lean
  ∀ {r s : ℝ},
    r ∈ HyperbolicCorners.Fourier.window →
      s ∈ HyperbolicCorners.Fourier.window →
        ContinuousOn (HyperbolicCorners.Fourier.weight₂ r s) (Set.Icc 1 2)
~~~

**theorem** [`HyperbolicCorners.Fourier.weight_bounds`](../HyperbolicCorners/Auto/StationaryWeight.lean#L72)

~~~lean
  ∃ C,
    0 < C ∧
      ∀ r ∈ HyperbolicCorners.Fourier.window,
        ∀ s ∈ HyperbolicCorners.Fourier.window,
          ∀ u ∈ Set.Icc 1 2,
            |HyperbolicCorners.Fourier.weight₁ r s u| ≤ C ∧
              |HyperbolicCorners.Fourier.weight₂ r s u| ≤ C
~~~

## Supply

**theorem** [`HyperbolicCorners.Shear.domain_finite`](../HyperbolicCorners/Auto/Supply.lean#L21)

~~~lean
  MeasureTheory.volume HyperbolicCorners.Shear.domain ≠ ⊤
~~~

**private theorem** [`HyperbolicCorners.Shear.marked_good`](../HyperbolicCorners/Auto/Supply.lean#L26)

~~~lean
  ∀ {Q η : ℝ},
    4 ≤ Q →
      η ≤ 1 →
        ∀ {x : HyperbolicCorners.Shear.Raw},
          x ∈ HyperbolicCorners.Shear.Marked Q η →
            HyperbolicCorners.Shear.Good Q η (HyperbolicCorners.Shear.frame x).lattice
~~~

**theorem** [`HyperbolicCorners.Shear.marked_to_useful`](../HyperbolicCorners/Auto/Supply.lean#L44)

~~~lean
  ∀ {Q η : ℝ},
    4 ≤ Q →
      η ≤ 1 →
        ∀ {x : HyperbolicCorners.Shear.Raw},
          x ∈ HyperbolicCorners.Shear.Marked Q η →
            ∃
              y ∈
                {y | HyperbolicCorners.Shear.Useful Q η (HyperbolicCorners.Shear.frame y)} ∩
                  HyperbolicCorners.Shear.domain,
              HyperbolicCorners.Shear.Valid y ∧ HyperbolicCorners.Shear.Related x y
~~~

**private def** [`HyperbolicCorners.Shear.alpha`](../HyperbolicCorners/Auto/Supply.lean#L66)

~~~lean
  ℝ
~~~

**private def** [`HyperbolicCorners.Shear.mass`](../HyperbolicCorners/Auto/Supply.lean#L68)

~~~lean
  ENNReal
~~~

**private theorem** [`HyperbolicCorners.Shear.mass_pos`](../HyperbolicCorners/Auto/Supply.lean#L70)

~~~lean
  0 < HyperbolicCorners.Shear.mass
~~~

**private theorem** [`HyperbolicCorners.Shear.mass_ne_top`](../HyperbolicCorners/Auto/Supply.lean#L71)

~~~lean
  HyperbolicCorners.Shear.mass ≠ ⊤
~~~

**private theorem** [`HyperbolicCorners.Shear.mass_le`](../HyperbolicCorners/Auto/Supply.lean#L73)

~~~lean
  ∀ {Q : ℝ},
    4 ≤ Q →
      HyperbolicCorners.Shear.alpha / Real.log Q ≤ 1 →
        HyperbolicCorners.Shear.mass ≤
          MeasureTheory.volume
            ({y |
                HyperbolicCorners.Shear.Useful Q (HyperbolicCorners.Shear.alpha / Real.log Q)
                  (HyperbolicCorners.Shear.frame y)} ∩
              HyperbolicCorners.Shear.domain)
~~~

**theorem** [`HyperbolicCorners.Shear.law_supply`](../HyperbolicCorners/Auto/Supply.lean#L95)

~~~lean
  ∃ α δ Q₀, 0 < α ∧ 0 < δ ∧ ∀ (Q : ℝ), Q₀ ≤ Q → HyperbolicCorners.Shear.HasLaw Q α δ
~~~

**theorem** [`HyperbolicCorners.Shear.graph_lemma`](../HyperbolicCorners/Auto/Supply.lean#L124)

~~~lean
  ∃ a Q₀, 0 < a ∧ ∀ (Q : ℝ), Q₀ ≤ Q → HyperbolicCorners.HasGraph Q a 225
~~~

## Symmetry

**private abbrev** [`HyperbolicCorners.Shear.Pt`](../HyperbolicCorners/Auto/Symmetry.lean#L19)

~~~lean
  Type
~~~

**private abbrev** [`HyperbolicCorners.Shear.Pair`](../HyperbolicCorners/Auto/Symmetry.lean#L20)

~~~lean
  Type
~~~

**private def** [`HyperbolicCorners.Shear.Aut`](../HyperbolicCorners/Auto/Symmetry.lean#L23)

~~~lean
  {X : Type} → [MeasureTheory.MeasureSpace X] → (X → X) → Prop
~~~

**private theorem** [`HyperbolicCorners.Shear.Aut.comp`](../HyperbolicCorners/Auto/Symmetry.lean#L26)

~~~lean
  ∀ {X : Type} [inst : MeasureTheory.MeasureSpace X] {f g : X → X},
    HyperbolicCorners.Shear.Aut f →
      HyperbolicCorners.Shear.Aut g → HyperbolicCorners.Shear.Aut (f ∘ g)
~~~

**private theorem** [`HyperbolicCorners.Shear.Aut.prod`](../HyperbolicCorners/Auto/Symmetry.lean#L32)

~~~lean
  ∀ {X Y : Type} [inst : MeasureTheory.MeasureSpace X] [inst_1 : MeasureTheory.MeasureSpace Y]
    [MeasureTheory.SFinite MeasureTheory.volume] [MeasureTheory.SFinite MeasureTheory.volume]
    {f : X → X} {g : Y → Y},
    HyperbolicCorners.Shear.Aut f →
      HyperbolicCorners.Shear.Aut g → HyperbolicCorners.Shear.Aut (Prod.map f g)
~~~

**private theorem** [`HyperbolicCorners.Shear.Aut.swap`](../HyperbolicCorners/Auto/Symmetry.lean#L39)

~~~lean
  ∀ {X : Type} [inst : MeasureTheory.MeasureSpace X] [MeasureTheory.SFinite MeasureTheory.volume],
    HyperbolicCorners.Shear.Aut Prod.swap
~~~

**private theorem** [`HyperbolicCorners.Shear.rightAdd`](../HyperbolicCorners/Auto/Symmetry.lean#L43)

~~~lean
  ∀ {X Y : Type} [inst : MeasureTheory.MeasureSpace X] [inst_1 : MeasureTheory.MeasureSpace Y]
    [MeasureTheory.SFinite MeasureTheory.volume] [MeasureTheory.SFinite MeasureTheory.volume]
    [inst_4 : AddCommGroup Y] [MeasurableAdd₂ Y] [MeasurableNeg Y],
    MeasureTheory.volume.IsAddLeftInvariant →
      ∀ (g : X → Y), Measurable g → HyperbolicCorners.Shear.Aut fun p => (p.1, g p.1 + p.2)
~~~

**private theorem** [`HyperbolicCorners.Shear.plane_inv`](../HyperbolicCorners/Auto/Symmetry.lean#L62)

~~~lean
  MeasureTheory.volume.IsAddLeftInvariant
~~~

**private theorem** [`HyperbolicCorners.Shear.lift_of_aut`](../HyperbolicCorners/Auto/Symmetry.lean#L66)

~~~lean
  ∀ (S : HyperbolicCorners.Shear.Pt → HyperbolicCorners.Shear.Pt),
    HyperbolicCorners.Shear.Aut S →
      (∀ (x : HyperbolicCorners.Shear.Raw),
          (HyperbolicCorners.Shear.frame (S x.1, S x.2.1, S x.2.2)).det =
            (HyperbolicCorners.Shear.frame x).det) →
        (∀ (x : HyperbolicCorners.Shear.Raw) (m n : ℤ),
            (HyperbolicCorners.Shear.frame (S x.1, S x.2.1, S x.2.2)).point m n =
              S ((HyperbolicCorners.Shear.frame x).point m n)) →
          HyperbolicCorners.Shear.Lifts S
~~~

**theorem** [`HyperbolicCorners.Shear.liftsA`](../HyperbolicCorners/Auto/Symmetry.lean#L91)

~~~lean
  ∀ (i : ℝ), HyperbolicCorners.Shear.Lifts (HyperbolicCorners.Shear.A i)
~~~

**theorem** [`HyperbolicCorners.Shear.liftsB`](../HyperbolicCorners/Auto/Symmetry.lean#L107)

~~~lean
  ∀ (D i : ℝ), HyperbolicCorners.Shear.Lifts (HyperbolicCorners.Shear.B D i)
~~~

**private def** [`HyperbolicCorners.Shear.basisMap`](../HyperbolicCorners/Auto/Symmetry.lean#L121)

~~~lean
  ℝ → ℝ → ℝ → ℝ → HyperbolicCorners.Shear.Pair → HyperbolicCorners.Shear.Pair
~~~

**private theorem** [`HyperbolicCorners.Shear.upper_basis`](../HyperbolicCorners/Auto/Symmetry.lean#L125)

~~~lean
  ∀ (b : ℝ), HyperbolicCorners.Shear.Aut (HyperbolicCorners.Shear.basisMap 1 b 0 1)
~~~

**private theorem** [`HyperbolicCorners.Shear.lower_basis`](../HyperbolicCorners/Auto/Symmetry.lean#L130)

~~~lean
  ∀ (c : ℝ), HyperbolicCorners.Shear.Aut (HyperbolicCorners.Shear.basisMap 1 0 c 1)
~~~

**private theorem** [`HyperbolicCorners.Shear.nonzero_basis`](../HyperbolicCorners/Auto/Symmetry.lean#L137)

~~~lean
  ∀ (a b c d : ℝ),
    a * d - b * c = 1 → c ≠ 0 → HyperbolicCorners.Shear.Aut (HyperbolicCorners.Shear.basisMap a b c d)
~~~

**private theorem** [`HyperbolicCorners.Shear.aut_basis`](../HyperbolicCorners/Auto/Symmetry.lean#L150)

~~~lean
  ∀ (a b c d : ℝ),
    a * d - b * c = 1 → HyperbolicCorners.Shear.Aut (HyperbolicCorners.Shear.basisMap a b c d)
~~~

**private def** [`HyperbolicCorners.Shear.replaceFrame`](../HyperbolicCorners/Auto/Symmetry.lean#L160)

~~~lean
  ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → HyperbolicCorners.Shear.Raw → HyperbolicCorners.Shear.Raw
~~~

**private theorem** [`HyperbolicCorners.Shear.aut_replace`](../HyperbolicCorners/Auto/Symmetry.lean#L166)

~~~lean
  ∀ (a b c d m n : ℤ),
    a * d - b * c = 1 → HyperbolicCorners.Shear.Aut (HyperbolicCorners.Shear.replaceFrame a b c d m n)
~~~

**private theorem** [`HyperbolicCorners.Shear.replace_point`](../HyperbolicCorners/Auto/Symmetry.lean#L181)

~~~lean
  ∀ (x : HyperbolicCorners.Shear.Raw) (a b c d m n r s : ℤ),
    (HyperbolicCorners.Shear.frame (HyperbolicCorners.Shear.replaceFrame a b c d m n x)).point r s =
      (HyperbolicCorners.Shear.frame x).point (a * r + b * s + m) (c * r + d * s + n)
~~~

**private theorem** [`HyperbolicCorners.Shear.replace_related`](../HyperbolicCorners/Auto/Symmetry.lean#L186)

~~~lean
  ∀ (x : HyperbolicCorners.Shear.Raw) (a b c d m n : ℤ),
    a * d - b * c = 1 →
      HyperbolicCorners.Shear.Related x (HyperbolicCorners.Shear.replaceFrame a b c d m n x)
~~~

**private theorem** [`HyperbolicCorners.Shear.coordinates`](../HyperbolicCorners/Auto/Symmetry.lean#L200)

~~~lean
  ∀ {x y : HyperbolicCorners.Shear.Raw},
    HyperbolicCorners.Shear.Related x y →
      ∃ a b c d m n, HyperbolicCorners.Shear.replaceFrame a b c d m n x = y
~~~

**private theorem** [`HyperbolicCorners.Shear.det_change`](../HyperbolicCorners/Auto/Symmetry.lean#L215)

~~~lean
  ∀ (x : HyperbolicCorners.Shear.Raw) (a b c d m n : ℤ),
    (HyperbolicCorners.Shear.frame (HyperbolicCorners.Shear.replaceFrame a b c d m n x)).det =
      (HyperbolicCorners.Shear.frame x).det * ↑(a * d - b * c)
~~~

**private theorem** [`HyperbolicCorners.Shear.det_le`](../HyperbolicCorners/Auto/Symmetry.lean#L221)

~~~lean
  ∀ {x y : HyperbolicCorners.Shear.Raw},
    HyperbolicCorners.Shear.Valid x →
      HyperbolicCorners.Shear.Valid y →
        HyperbolicCorners.Shear.Related x y →
          (HyperbolicCorners.Shear.frame x).det ≤ (HyperbolicCorners.Shear.frame y).det
~~~

**private theorem** [`HyperbolicCorners.Shear.coordinates_det_one`](../HyperbolicCorners/Auto/Symmetry.lean#L232)

~~~lean
  ∀ {x y : HyperbolicCorners.Shear.Raw},
    HyperbolicCorners.Shear.Valid x →
      HyperbolicCorners.Shear.Valid y →
        HyperbolicCorners.Shear.Related x y →
          ∃ a b c d m n, a * d - b * c = 1 ∧ HyperbolicCorners.Shear.replaceFrame a b c d m n x = y
~~~

**theorem** [`HyperbolicCorners.Shear.changes`](../HyperbolicCorners/Auto/Symmetry.lean#L245)

~~~lean
  ∃ f,
    (∀ (n : ℕ), MeasureTheory.MeasurePreserving (⇑(f n)) MeasureTheory.volume MeasureTheory.volume) ∧
      ∀ (x y : HyperbolicCorners.Shear.Raw),
        HyperbolicCorners.Shear.Valid x →
          HyperbolicCorners.Shear.Valid y → (HyperbolicCorners.Shear.Related x y ↔ ∃ n, (f n) x = y)
~~~

## Telescope

**private theorem** [`HyperbolicCorners.Fourier.close_bound`](../HyperbolicCorners/Auto/Telescope.lean#L16)

~~~lean
  ∀ {w v : ℝ → ℂ} {ε N : ℝ},
    0 < ε →
      1 ≤ N →
        (∀ (ξ : ℝ), ‖w ξ‖ ≤ 1) →
          (∀ (ξ : ℝ), ‖v ξ‖ ≤ 1) →
            (∀ (ξ : ℝ), ‖1 - w ξ‖ ≤ 8 * ε * |ξ|) →
              (∀ (ξ : ℝ), ‖1 - v ξ‖ ≤ 8 * ε * |ξ|) →
                ∀ ξ ∈ Set.Ioo (-(2 * N)) (2 * N), ‖w ξ - v ξ‖ ≤ 32 * min 1 (ε * N)
~~~

**private theorem** [`HyperbolicCorners.Fourier.split_norm`](../HyperbolicCorners/Auto/Telescope.lean#L30)

~~~lean
  ∀ {x y : ℂ} {s b : ℝ}, 0 ≤ s → ‖x‖ ≤ b → ‖y‖ ≤ b → ‖↑s * (x + y)‖ ≤ s * (2 * b)
~~~

**theorem** [`HyperbolicCorners.Fourier.local_area`](../HyperbolicCorners/Auto/Telescope.lean#L36)

~~~lean
  ∀ {A : Set (ℝ × ℝ)},
    (∃ z, A ⊆ HyperbolicCorners.Smoothing.box 8 z) → MeasureTheory.volume.real A ≤ 256
~~~

**theorem** [`HyperbolicCorners.Fourier.telescope`](../HyperbolicCorners/Auto/Telescope.lean#L45)

~~~lean
  ∀ {K : ℝ},
    0 < K →
      (∀ {A U : Set (ℝ × ℝ)} {c d : ℝ → ℝ → ℂ},
          IsCompact A →
            (∃ z, A ⊆ HyperbolicCorners.Smoothing.box 8 z) →
              IsCompact U →
                U ⊆ A →
                  HyperbolicCorners.Fourier.Coeff c (MeasureTheory.volume.real A) →
                    HyperbolicCorners.Fourier.Coeff d (MeasureTheory.volume.real A) →
                      ‖HyperbolicCorners.Fourier.pairing U 1 c d‖ ≤
                        32 * MeasureTheory.volume.real A) →
        (∀ {A U : Set (ℝ × ℝ)} {c d : ℝ → ℝ → ℂ} {N : ℝ},
            1 ≤ N →
              IsCompact A →
                (∃ z, A ⊆ HyperbolicCorners.Smoothing.box 8 z) →
                  IsCompact U →
                    U ⊆ A →
                      HyperbolicCorners.Fourier.Coeff c (MeasureTheory.volume.real A) →
                        HyperbolicCorners.Fourier.Coeff d (MeasureTheory.volume.real A) →
                          ‖HyperbolicCorners.Fourier.pairing U (2 * N) c d -
                                HyperbolicCorners.Fourier.pairing U N c d‖ ≤
                            K * N ^ (-1 / 64) * MeasureTheory.volume.real A) →
          ∃ B,
            0 < B ∧
              ∀ {A U : Set (ℝ × ℝ)} {w v : ℝ → ℂ} {ε : ℝ},
                IsCompact A →
                  (∃ z, A ⊆ HyperbolicCorners.Smoothing.box 8 z) →
                    IsCompact U →
                      U ⊆ A →
                        0 < ε →
                          ε ≤ 1 →
                            Measurable w →
                              Measurable v →
                                (∀ (ξ : ℝ), ‖w ξ‖ ≤ 1) →
                                  (∀ (ξ : ℝ), ‖v ξ‖ ≤ 1) →
                                    (∀ (ξ : ℝ), ‖1 - w ξ‖ ≤ 8 * ε * |ξ|) →
                                      (∀ (ξ : ℝ), ‖1 - v ξ‖ ≤ 8 * ε * |ξ|) →
                                        ∀ (j : ℕ),
                                          ‖HyperbolicCorners.Fourier.approx A U w (2 ^ j) -
                                                HyperbolicCorners.Fourier.approx A U v (2 ^ j)‖ ≤
                                            B * ε ^ (1 / 64) * MeasureTheory.volume.real A
~~~

## Tent

**def** [`HyperbolicCorners.Fourier.tentInterval`](../HyperbolicCorners/Auto/Tent.lean#L22)

~~~lean
  ℝ → Set ℝ
~~~

**def** [`HyperbolicCorners.Fourier.tentBox`](../HyperbolicCorners/Auto/Tent.lean#L24)

~~~lean
  ℝ → ℝ → ℂ
~~~

**private theorem** [`HyperbolicCorners.Fourier.box_L1`](../HyperbolicCorners/Auto/Tent.lean#L27)

~~~lean
  ∀ (ε : ℝ), MeasureTheory.Integrable (HyperbolicCorners.Fourier.tentBox ε) MeasureTheory.volume
~~~

**private theorem** [`HyperbolicCorners.Fourier.box_L2`](../HyperbolicCorners/Auto/Tent.lean#L30)

~~~lean
  ∀ (ε : ℝ), MeasureTheory.MemLp (HyperbolicCorners.Fourier.tentBox ε) 2 MeasureTheory.volume
~~~

**def** [`HyperbolicCorners.Fourier.tentWeight`](../HyperbolicCorners/Auto/Tent.lean#L34)

~~~lean
  ℝ → ℝ → ℂ
~~~

**theorem** [`HyperbolicCorners.Fourier.tentWeight_measurable`](../HyperbolicCorners/Auto/Tent.lean#L36)

~~~lean
  ∀ (ε : ℝ), Measurable (HyperbolicCorners.Fourier.tentWeight ε)
~~~

**theorem** [`HyperbolicCorners.Fourier.tentWeight_integrable`](../HyperbolicCorners/Auto/Tent.lean#L40)

~~~lean
  ∀ {ε : ℝ},
    0 < ε → MeasureTheory.Integrable (HyperbolicCorners.Fourier.tentWeight ε) MeasureTheory.volume
~~~

**private theorem** [`HyperbolicCorners.Fourier.box_transform`](../HyperbolicCorners/Auto/Tent.lean#L44)

~~~lean
  ∀ (ε ξ : ℝ),
    FourierTransform.fourier (HyperbolicCorners.Fourier.tentBox ε) ξ =
      ∫ (y : ℝ) in HyperbolicCorners.Fourier.tentInterval ε,
        HyperbolicCorners.Fourier.character (-(y * ξ)) * (↑ε)⁻¹
~~~

**private theorem** [`HyperbolicCorners.Fourier.base_mass`](../HyperbolicCorners/Auto/Tent.lean#L54)

~~~lean
  ∀ {ε : ℝ}, 0 < ε → MeasureTheory.volume.real (HyperbolicCorners.Fourier.tentInterval ε) = ε
~~~

**private theorem** [`HyperbolicCorners.Fourier.box_bound`](../HyperbolicCorners/Auto/Tent.lean#L57)

~~~lean
  ∀ {ε : ℝ}, 0 < ε → ∀ (ξ : ℝ), ‖FourierTransform.fourier (HyperbolicCorners.Fourier.tentBox ε) ξ‖ ≤ 1
~~~

**theorem** [`HyperbolicCorners.Fourier.tentWeight_norm`](../HyperbolicCorners/Auto/Tent.lean#L65)

~~~lean
  ∀ {ε : ℝ}, 0 < ε → ∀ (ξ : ℝ), ‖HyperbolicCorners.Fourier.tentWeight ε ξ‖ ≤ 1
~~~

**private theorem** [`HyperbolicCorners.Fourier.character_error`](../HyperbolicCorners/Auto/Tent.lean#L69)

~~~lean
  ∀ (t : ℝ), ‖1 - HyperbolicCorners.Fourier.character t‖ ≤ 8 * |t|
~~~

**private theorem** [`HyperbolicCorners.Fourier.box_error`](../HyperbolicCorners/Auto/Tent.lean#L76)

~~~lean
  ∀ {ε : ℝ},
    0 < ε →
      ∀ (ξ : ℝ), ‖1 - FourierTransform.fourier (HyperbolicCorners.Fourier.tentBox ε) ξ‖ ≤ 4 * ε * |ξ|
~~~

**theorem** [`HyperbolicCorners.Fourier.tentWeight_error`](../HyperbolicCorners/Auto/Tent.lean#L96)

~~~lean
  ∀ {ε : ℝ}, 0 < ε → ∀ (ξ : ℝ), ‖1 - HyperbolicCorners.Fourier.tentWeight ε ξ‖ ≤ 8 * ε * |ξ|
~~~

**private theorem** [`HyperbolicCorners.Fourier.translate_transform`](../HyperbolicCorners/Auto/Tent.lean#L110)

~~~lean
  ∀ (f : ℝ → ℂ) (x ξ : ℝ),
    FourierTransform.fourier (f ∘ fun u => u + x) ξ =
      HyperbolicCorners.Fourier.character (x * ξ) * FourierTransform.fourier f ξ
~~~

**private theorem** [`HyperbolicCorners.Fourier.overlap`](../HyperbolicCorners/Auto/Tent.lean#L117)

~~~lean
  ∀ {ε : ℝ},
    0 < ε →
      ∀ (x : ℝ),
        ∫ (y : ℝ),
            HyperbolicCorners.Fourier.tentBox ε (y + x) *
              (starRingEnd ℂ) (HyperbolicCorners.Fourier.tentBox ε y) =
          ↑(HyperbolicCorners.RandomGrid.tent ε x)
~~~

**theorem** [`HyperbolicCorners.Fourier.tentWeight_inversion`](../HyperbolicCorners/Auto/Tent.lean#L150)

~~~lean
  ∀ {ε : ℝ},
    0 < ε →
      ∀ (x : ℝ),
        ∫ (ξ : ℝ),
            HyperbolicCorners.Fourier.tentWeight ε ξ * HyperbolicCorners.Fourier.character (x * ξ) =
          ↑(HyperbolicCorners.RandomGrid.tent ε x)
~~~

## Transport

**def** [`HyperbolicCorners.RandomGrid.clip`](../HyperbolicCorners/Auto/Transport.lean#L18)

~~~lean
  ℝ → ℝ
~~~

**theorem** [`HyperbolicCorners.RandomGrid.clip_id`](../HyperbolicCorners/Auto/Transport.lean#L20)

~~~lean
  ∀ {t : ℝ}, t ∈ Set.Icc 1 2 → HyperbolicCorners.RandomGrid.clip t = t
~~~

**def** [`HyperbolicCorners.RandomGrid.step`](../HyperbolicCorners/Auto/Transport.lean#L23)

~~~lean
  Bool → ℝ → ℝ → ℝ
~~~

**theorem** [`HyperbolicCorners.RandomGrid.step_measurable`](../HyperbolicCorners/Auto/Transport.lean#L25)

~~~lean
  ∀ (v : Bool) (b : ℝ), Measurable (HyperbolicCorners.RandomGrid.step v b)
~~~

**theorem** [`HyperbolicCorners.RandomGrid.step_bounds`](../HyperbolicCorners/Auto/Transport.lean#L31)

~~~lean
  ∀ (v : Bool) {b : ℝ},
    0 < b →
      ∀ (t : ℝ),
        0 ≤ HyperbolicCorners.RandomGrid.step v b t ∧ HyperbolicCorners.RandomGrid.step v b t ≤ 2 * b
~~~

**theorem** [`HyperbolicCorners.RandomGrid.step_density`](../HyperbolicCorners/Auto/Transport.lean#L40)

~~~lean
  ∀ (v : Bool) {b C : ℝ},
    0 < b →
      48048 ≤ C →
        ∀ (T : Set ℝ),
          MeasurableSet T →
            MeasureTheory.volume T ≠ ⊤ →
              HyperbolicCorners.Fourier.ζLaw.real {u | HyperbolicCorners.RandomGrid.step v b u ∈ T} ≤
                C / b * MeasureTheory.volume.real T
~~~

**def** [`HyperbolicCorners.RandomGrid.phase`](../HyperbolicCorners/Auto/Transport.lean#L51)

~~~lean
  ℝ → HyperbolicCorners.GridSpace → ℝ
~~~

**theorem** [`HyperbolicCorners.RandomGrid.stays`](../HyperbolicCorners/Auto/Transport.lean#L53)

~~~lean
  ∀ {h : ℝ},
    0 < h →
      ∀ (z : HyperbolicCorners.GridSpace) {d : ℝ},
        0 ≤ d →
          HyperbolicCorners.RandomGrid.phase h z + d < h →
            z.1 + d ∈ HyperbolicCorners.RandomGrid.cell h z.2.1 z.1
~~~

**def** [`HyperbolicCorners.RandomGrid.land`](../HyperbolicCorners/Auto/Transport.lean#L58)

~~~lean
  Bool → ℝ → HyperbolicCorners.GridSpace → ℝ → HyperbolicCorners.GridSpace
~~~

**def** [`HyperbolicCorners.RandomGrid.Y`](../HyperbolicCorners/Auto/Transport.lean#L61)

~~~lean
  Bool → ℝ → HyperbolicCorners.SampleSpace → HyperbolicCorners.GridSpace
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Y_measurable`](../HyperbolicCorners/Auto/Transport.lean#L63)

~~~lean
  ∀ (v : Bool) (b : ℝ), Measurable (HyperbolicCorners.RandomGrid.Y v b)
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.projected`](../HyperbolicCorners/Auto/Transport.lean#L71)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N) (v : Bool)
    {g : HyperbolicCorners.GridSpace → ℝ},
    Measurable g →
      (∀ (z : HyperbolicCorners.GridSpace), |g z| ≤ 1) →
        ∫ (w : HyperbolicCorners.SampleSpace),
            g (HyperbolicCorners.RandomGrid.X v w) ∂D.sample HyperbolicCorners.Fourier.ζLaw =
          ∫ (p : ℝ × ℝ),
            ∫ (s : ℝ),
              g
                (HyperbolicCorners.RandomGrid.projection v p
                  s) ∂HyperbolicCorners.RandomGrid.shift N ∂D.point
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.phase_uniform`](../HyperbolicCorners/Auto/Transport.lean#L82)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N) (v : Bool) (j : ℤ) {a : ℝ},
    0 ≤ a →
      a ≤ HyperbolicCorners.RandomGrid.mesh N j →
        (D.sample HyperbolicCorners.Fourier.ζLaw).real
            {w |
              a ≤
                HyperbolicCorners.RandomGrid.phase (HyperbolicCorners.RandomGrid.mesh N j)
                  (HyperbolicCorners.RandomGrid.X v w)} =
          (HyperbolicCorners.RandomGrid.mesh N j - a) / HyperbolicCorners.RandomGrid.mesh N j
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.parent_origin`](../HyperbolicCorners/Auto/Transport.lean#L108)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N) (v : Bool) (j : ℤ) (T : Set ℝ),
    MeasurableSet T →
      (D.sample HyperbolicCorners.Fourier.ζLaw).real
          {w | (D.family v).F j (HyperbolicCorners.RandomGrid.X v w) ∈ T} =
        ∫ (z : HyperbolicCorners.GridSpace),
          {z | (D.family v).F j z ∈ T}.indicator ((D.family v).F j) z ∂(D.family v).ν
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.within_domination`](../HyperbolicCorners/Auto/Transport.lean#L126)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N) (v : Bool) {b C : ℝ},
    0 < b →
      48048 ≤ C →
        ∀ {j : ℤ},
          HyperbolicCorners.RandomGrid.mesh N j = 32 * b →
            ∀ (S : Set HyperbolicCorners.GridSpace),
              MeasurableSet S →
                (D.sample HyperbolicCorners.Fourier.ζLaw).real
                    {w |
                      HyperbolicCorners.RandomGrid.phase (32 * b)
                              (HyperbolicCorners.RandomGrid.X v w) +
                            HyperbolicCorners.RandomGrid.step v b w.2.1 <
                          32 * b ∧
                        HyperbolicCorners.RandomGrid.Y v b w ∈ S} ≤
                  32 * C *
                    ∫ (z : HyperbolicCorners.GridSpace),
                      S.indicator ((D.family v).F j) z ∂(D.family v).ν
~~~

**def** [`HyperbolicCorners.RandomGrid.Source.law`](../HyperbolicCorners/Auto/Transport.lean#L146)

~~~lean
  {R : ℝ} →
    {N : ℤ} →
      (D : HyperbolicCorners.RandomGrid.Source R N) →
        (v : Bool) →
          {b C : ℝ} →
            0 < b →
              48048 ≤ C →
                (i j : ℤ) →
                  HyperbolicCorners.RandomGrid.mesh N j = 32 * b →
                    HyperbolicCorners.DisplacementLaw (D.family v).toProfile i j b C
                      (D.sample HyperbolicCorners.Fourier.ζLaw) fun w =>
                      (D.family v).F i (HyperbolicCorners.RandomGrid.Y v b w)
~~~

## Trunc

**def** [`HyperbolicCorners.Fourier.cut`](../HyperbolicCorners/Auto/Trunc.lean#L13)

~~~lean
  Set ℝ → (ℝ → ℝ → ℂ) → ℝ → ℝ → ℂ
~~~

**def** [`HyperbolicCorners.Fourier.trunc`](../HyperbolicCorners/Auto/Trunc.lean#L16)

~~~lean
  ℝ → (ℝ → ℝ → ℂ) → ℝ → ℝ → ℂ
~~~

**def** [`HyperbolicCorners.Fourier.integrand`](../HyperbolicCorners/Auto/Trunc.lean#L18)

~~~lean
  (ℝ → ℝ → ℂ) → (ℝ → ℝ → ℂ) → ℝ × ℝ → ℝ × ℝ → ℂ
~~~

**theorem** [`HyperbolicCorners.Fourier.integrable_supported`](../HyperbolicCorners/Auto/Trunc.lean#L24)

~~~lean
  ∀ {X E : Type} [inst : MeasureTheory.MeasureSpace X] [inst_1 : NormedAddCommGroup E]
    [inst_2 : MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {f : X → E} {s : Set X}
    {M : ℝ},
    Measurable f →
      MeasureTheory.volume s < ⊤ →
        (∀ (x : X), ‖f x‖ ≤ M) →
          (∀ (x : X), f x ≠ 0 → x ∈ s) → MeasureTheory.Integrable f MeasureTheory.volume
~~~

**theorem** [`HyperbolicCorners.Fourier.cut_ne`](../HyperbolicCorners/Auto/Trunc.lean#L32)

~~~lean
  ∀ {c : ℝ → ℝ → ℂ} {S : Set ℝ} {ξ y : ℝ},
    HyperbolicCorners.Fourier.cut S c ξ y ≠ 0 → ξ ∈ S ∧ c ξ y ≠ 0
~~~

**theorem** [`HyperbolicCorners.Fourier.Coeff.meas_slice`](../HyperbolicCorners/Auto/Trunc.lean#L38)

~~~lean
  ∀ {c : ℝ → ℝ → ℂ} {m : ℝ},
    HyperbolicCorners.Fourier.Coeff c m → ∀ (y : ℝ), Measurable fun ξ => c ξ y
~~~

**theorem** [`HyperbolicCorners.Fourier.Coeff.integrable_slice`](../HyperbolicCorners/Auto/Trunc.lean#L41)

~~~lean
  ∀ {c : ℝ → ℝ → ℂ} {m : ℝ},
    HyperbolicCorners.Fourier.Coeff c m →
      ∀ (y : ℝ), MeasureTheory.Integrable (fun ξ => ‖c ξ y‖ ^ 2) MeasureTheory.volume
~~~

**theorem** [`HyperbolicCorners.Fourier.Coeff.integrable_energy`](../HyperbolicCorners/Auto/Trunc.lean#L53)

~~~lean
  ∀ {c : ℝ → ℝ → ℂ} {m : ℝ},
    HyperbolicCorners.Fourier.Coeff c m →
      MeasureTheory.Integrable (fun y => ∫ (ξ : ℝ), ‖c ξ y‖ ^ 2) MeasureTheory.volume
~~~

**theorem** [`HyperbolicCorners.Fourier.Coeff.cut`](../HyperbolicCorners/Auto/Trunc.lean#L68)

~~~lean
  ∀ {c : ℝ → ℝ → ℂ} {m : ℝ} {S : Set ℝ},
    HyperbolicCorners.Fourier.Coeff c m →
      MeasurableSet S → HyperbolicCorners.Fourier.Coeff (HyperbolicCorners.Fourier.cut S c) m
~~~

**theorem** [`HyperbolicCorners.Fourier.Coeff.trunc`](../HyperbolicCorners/Auto/Trunc.lean#L91)

~~~lean
  ∀ {c : ℝ → ℝ → ℂ} {m : ℝ},
    HyperbolicCorners.Fourier.Coeff c m →
      ∀ (N : ℝ), HyperbolicCorners.Fourier.Coeff (HyperbolicCorners.Fourier.trunc N c) m
~~~

**theorem** [`HyperbolicCorners.Fourier.measurable_integrand`](../HyperbolicCorners/Auto/Trunc.lean#L94)

~~~lean
  ∀ {c d : ℝ → ℝ → ℂ} {m : ℝ},
    HyperbolicCorners.Fourier.Coeff c m →
      HyperbolicCorners.Fourier.Coeff d m →
        Measurable (Function.uncurry (HyperbolicCorners.Fourier.integrand c d))
~~~

**theorem** [`HyperbolicCorners.Fourier.bound_integrand`](../HyperbolicCorners/Auto/Trunc.lean#L102)

~~~lean
  ∀ {c d : ℝ → ℝ → ℂ} {m : ℝ},
    HyperbolicCorners.Fourier.Coeff c m →
      HyperbolicCorners.Fourier.Coeff d m →
        ∀ (p q : ℝ × ℝ), ‖HyperbolicCorners.Fourier.integrand c d p q‖ ≤ 256
~~~

**theorem** [`HyperbolicCorners.Fourier.integrand_ne`](../HyperbolicCorners/Auto/Trunc.lean#L109)

~~~lean
  ∀ {c d : ℝ → ℝ → ℂ} {p q : ℝ × ℝ},
    HyperbolicCorners.Fourier.integrand c d p q ≠ 0 → c q.1 p.2 ≠ 0 ∧ d q.2 p.1 ≠ 0
~~~

**theorem** [`HyperbolicCorners.Fourier.integrand_support`](../HyperbolicCorners/Auto/Trunc.lean#L113)

~~~lean
  ∀ {c d : ℝ → ℝ → ℂ} {m : ℝ},
    HyperbolicCorners.Fourier.Coeff c m →
      HyperbolicCorners.Fourier.Coeff d m →
        ∃ B,
          MeasureTheory.volume B < ⊤ ∧
            ∀ (p q : ℝ × ℝ), HyperbolicCorners.Fourier.integrand c d p q ≠ 0 → p ∈ B ∧ q ∈ B
~~~

**private theorem** [`HyperbolicCorners.Fourier.measurable_section`](../HyperbolicCorners/Auto/Trunc.lean#L127)

~~~lean
  ∀ {F : ℝ × ℝ → ℝ × ℝ → ℂ}, Measurable (Function.uncurry F) → ∀ (p : ℝ × ℝ), Measurable (F p)
~~~

**theorem** [`HyperbolicCorners.Fourier.integrable_integrand`](../HyperbolicCorners/Auto/Trunc.lean#L131)

~~~lean
  ∀ {c d : ℝ → ℝ → ℂ} {m : ℝ},
    HyperbolicCorners.Fourier.Coeff c m →
      HyperbolicCorners.Fourier.Coeff d m →
        ∀ (p : ℝ × ℝ),
          MeasureTheory.Integrable (HyperbolicCorners.Fourier.integrand c d p) MeasureTheory.volume
~~~

**theorem** [`HyperbolicCorners.Fourier.measurable_piece`](../HyperbolicCorners/Auto/Trunc.lean#L139)

~~~lean
  ∀ {c d : ℝ → ℝ → ℂ} {m : ℝ},
    HyperbolicCorners.Fourier.Coeff c m →
      HyperbolicCorners.Fourier.Coeff d m → Measurable (HyperbolicCorners.Fourier.piece c d)
~~~

**theorem** [`HyperbolicCorners.Fourier.bound_piece`](../HyperbolicCorners/Auto/Trunc.lean#L142)

~~~lean
  ∀ {c d : ℝ → ℝ → ℂ} {m : ℝ},
    HyperbolicCorners.Fourier.Coeff c m →
      HyperbolicCorners.Fourier.Coeff d m →
        ∃ R, 0 ≤ R ∧ ∀ (p : ℝ × ℝ), ‖HyperbolicCorners.Fourier.piece c d p‖ ≤ R
~~~

**theorem** [`HyperbolicCorners.Fourier.piece_support`](../HyperbolicCorners/Auto/Trunc.lean#L153)

~~~lean
  ∀ {c d : ℝ → ℝ → ℂ} {m : ℝ},
    HyperbolicCorners.Fourier.Coeff c m →
      HyperbolicCorners.Fourier.Coeff d m →
        ∃ B,
          MeasureTheory.volume B < ⊤ ∧
            ∀ (p : ℝ × ℝ), HyperbolicCorners.Fourier.piece c d p ≠ 0 → p ∈ B
~~~

**theorem** [`HyperbolicCorners.Fourier.integrable_piece`](../HyperbolicCorners/Auto/Trunc.lean#L166)

~~~lean
  ∀ {c d : ℝ → ℝ → ℂ} {m : ℝ},
    HyperbolicCorners.Fourier.Coeff c m →
      HyperbolicCorners.Fourier.Coeff d m →
        MeasureTheory.Integrable (HyperbolicCorners.Fourier.piece c d) MeasureTheory.volume
~~~

**theorem** [`HyperbolicCorners.Fourier.integrable_piece_sq`](../HyperbolicCorners/Auto/Trunc.lean#L171)

~~~lean
  ∀ {c d : ℝ → ℝ → ℂ} {m : ℝ},
    HyperbolicCorners.Fourier.Coeff c m →
      HyperbolicCorners.Fourier.Coeff d m →
        MeasureTheory.Integrable (fun p => ‖HyperbolicCorners.Fourier.piece c d p‖ ^ 2)
          MeasureTheory.volume
~~~

## Upper

**theorem** [`HyperbolicCorners.Fourier.local_smoothing`](../HyperbolicCorners/Auto/Upper.lean#L25)

~~~lean
  ∃ B,
    0 < B ∧
      HyperbolicCorners.Smoothing.LocalIndicatorEstimate HyperbolicCorners.Fourier.ζLaw B (1 / 64)
~~~

**theorem** [`HyperbolicCorners.upper_bound`](../HyperbolicCorners/Auto/Upper.lean#L44)

~~~lean
  ∃ c R₀, 0 < c ∧ ∀ (R : ℝ), R₀ ≤ R → HyperbolicCorners.M R ≤ R ^ 2 * Real.exp (-c * √(Real.log R))
~~~

## UpperGrid

**theorem** [`HyperbolicCorners.RandomGrid.parent_mesh`](../HyperbolicCorners/Auto/UpperGrid.lean#L21)

~~~lean
  ∀ {N j : ℤ}, j + 5 ≤ N → HyperbolicCorners.RandomGrid.mesh N (j + 5) = 32 * 2 ^ j
~~~

**theorem** [`HyperbolicCorners.RandomGrid.fine_mesh`](../HyperbolicCorners/Auto/UpperGrid.lean#L27)

~~~lean
  ∀ {N j : ℤ}, j + 5 ≤ N → ∀ (d : ℕ), HyperbolicCorners.RandomGrid.mesh N (j - ↑d) = (2 ^ d)⁻¹ * 2 ^ j
~~~

**def** [`HyperbolicCorners.RandomGrid.Source.Q`](../HyperbolicCorners/Auto/UpperGrid.lean#L36)

~~~lean
  {R : ℝ} →
    {N : ℤ} →
      HyperbolicCorners.RandomGrid.Source R N → Bool → ℤ → ℝ → HyperbolicCorners.SampleSpace → ℝ
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.Q_measurable`](../HyperbolicCorners/Auto/UpperGrid.lean#L39)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N) (v : Bool) (k : ℤ) (b : ℝ),
    Measurable (D.Q v k b)
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.Q_range`](../HyperbolicCorners/Auto/UpperGrid.lean#L42)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N) (v : Bool) (k : ℤ) (b : ℝ)
    (w : HyperbolicCorners.SampleSpace), 0 ≤ D.Q v k b w ∧ D.Q v k b w ≤ 1
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.Q_integrable`](../HyperbolicCorners/Auto/UpperGrid.lean#L45)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N) (k l : ℤ) (b : ℝ),
    MeasureTheory.Integrable (fun w => D.Q false k b w * D.Q true l b⁻¹ w)
      (D.sample HyperbolicCorners.Fourier.ζLaw)
~~~

**theorem** [`HyperbolicCorners.RandomGrid.Source.Q_smooth`](../HyperbolicCorners/Auto/UpperGrid.lean#L54)

~~~lean
  ∀ {R : ℝ} {N : ℤ} (D : HyperbolicCorners.RandomGrid.Source R N) {C σ b ε : ℝ},
    0 < C →
      HyperbolicCorners.Smoothing.LocalIndicatorEstimate HyperbolicCorners.Fourier.ζLaw C σ →
        HyperbolicCorners.CornerFree D.A →
          0 < b →
            0 < ε →
              ε ≤ 1 →
                ∀ {k l : ℤ},
                  HyperbolicCorners.RandomGrid.mesh N k = ε * b →
                    HyperbolicCorners.RandomGrid.mesh N l = ε * b⁻¹ →
                      ∫ (w : HyperbolicCorners.SampleSpace),
                          D.Q false k b w *
                            D.Q true l b⁻¹ w ∂D.sample HyperbolicCorners.Fourier.ζLaw ≤
                        max 48048 (256 * C) * ε ^ σ
~~~

**def** [`HyperbolicCorners.RandomGrid.Source.scaleData`](../HyperbolicCorners/Auto/UpperGrid.lean#L78)

~~~lean
  {R : ℝ} →
    {N : ℤ} →
      (D : HyperbolicCorners.RandomGrid.Source R N) →
        {C σ : ℝ} →
          0 < C →
            HyperbolicCorners.Smoothing.LocalIndicatorEstimate HyperbolicCorners.Fourier.ζLaw C σ →
              HyperbolicCorners.CornerFree D.A →
                (j : ℕ) →
                  j < N.toNat - 4 →
                    (d : ℕ) →
                      HyperbolicCorners.ScaleData (max 48048 (256 * C)) σ (D.family false).toProfile
                        (D.family true).toProfile j d
~~~

**def** [`HyperbolicCorners.RandomGrid.Source.gridData`](../HyperbolicCorners/Auto/UpperGrid.lean#L107)

~~~lean
  {R : ℝ} →
    {N : ℤ} →
      (D : HyperbolicCorners.RandomGrid.Source R N) →
        {C σ : ℝ} →
          0 < C →
            HyperbolicCorners.Smoothing.LocalIndicatorEstimate HyperbolicCorners.Fourier.ζLaw C σ →
              HyperbolicCorners.CornerFree D.A →
                HyperbolicCorners.GridData (N.toNat - 4) (MeasureTheory.volume.real D.A / R ^ 2)
                  (max 48048 (256 * C)) σ
~~~

**theorem** [`HyperbolicCorners.upper_scales`](../HyperbolicCorners/Auto/UpperGrid.lean#L118)

~~~lean
  ∀ {C σ : ℝ},
    0 < C →
      0 < σ →
        HyperbolicCorners.Smoothing.LocalIndicatorEstimate HyperbolicCorners.Fourier.ζLaw C σ →
          ∃ K,
            0 < K ∧
              ∀ {R : ℝ},
                1 ≤ R →
                  ∀ (A : Set (ℝ × ℝ)),
                    IsCompact A →
                      A ⊆ Set.Icc 0 R ×ˢ Set.Icc 0 R →
                        HyperbolicCorners.CornerFree A →
                          0 < MeasureTheory.volume.real A →
                            ↑(⌊Real.log R / Real.log 2⌋₊ - 4) ≤
                              2 * K ^ 2 * Real.log (3 / (MeasureTheory.volume.real A / R ^ 2)) ^ 2
~~~

## Walks

**structure** [`HyperbolicCorners.WalkGraph`](../HyperbolicCorners/Auto/Walks.lean#L25)

~~~lean
  Type → ℝ → Type
~~~

**def** [`HyperbolicCorners.HasGraph`](../HyperbolicCorners/Auto/Walks.lean#L38)

~~~lean
  ℝ → ℝ → ℕ → Prop
~~~

**def** [`HyperbolicCorners.walkForm`](../HyperbolicCorners/Auto/Walks.lean#L44)

~~~lean
  ℝ → (ℤ → ℝ) → ℤ → ℝ × ℝ → ℝ
~~~

**def** [`HyperbolicCorners.WalkStrip`](../HyperbolicCorners/Auto/Walks.lean#L48)

~~~lean
  ℝ → ℤ → ℝ → Prop
~~~

**def** [`HyperbolicCorners.WalkWord`](../HyperbolicCorners/Auto/Walks.lean#L56)

~~~lean
  {V : Type} → {Q : ℝ} → HyperbolicCorners.WalkGraph V Q → ℕ → (ℤ → V) → (ℤ → V) → (ℤ → ℤ) → Prop
~~~

**def** [`HyperbolicCorners.Retained`](../HyperbolicCorners/Auto/Walks.lean#L62)

~~~lean
  {V : Type} →
    {Q : ℝ} → HyperbolicCorners.WalkGraph V Q → ℕ → (ℤ → V) → (ℤ → V) → (ℤ → ℝ) → ℝ × ℝ → Prop
~~~

**theorem** [`HyperbolicCorners.isOpen_retained`](../HyperbolicCorners/Auto/Walks.lean#L68)

~~~lean
  ∀ {V : Type} {Q : ℝ} (G : HyperbolicCorners.WalkGraph V Q) (J : ℕ) (start finish : ℤ → V)
    (θ : ℤ → ℝ), IsOpen {p | HyperbolicCorners.Retained G J start finish θ p}
~~~

**theorem** [`HyperbolicCorners.walkStrip_rounding`](../HyperbolicCorners/Auto/Walks.lean#L88)

~~~lean
  ∀ {Q : ℝ} {i l : ℤ} {w w' s : ℝ},
    1 ≤ Q ^ 16 →
      0 ≤ 4 * ↑i ∧ 4 * ↑i ≤ Q ^ 16 →
        0 ≤ 4 * ↑l ∧ 4 * ↑l ≤ Q ^ 16 →
          HyperbolicCorners.WalkStrip Q i w →
            HyperbolicCorners.WalkStrip Q l w' →
              w' = w + s → 0 ≤ s → s ≤ Q ^ 16 → |s - (4 * ↑l - 4 * ↑i)| < 1
~~~

**private theorem** [`HyperbolicCorners.same_label`](../HyperbolicCorners/Auto/Walks.lean#L105)

~~~lean
  ∀ {i l : ℤ} {s : ℝ}, 0 ≤ s → s ≤ 1 → |s - (4 * ↑l - 4 * ↑i)| < 1 → i = l
~~~

**private theorem** [`HyperbolicCorners.balanced_scale_aux`](../HyperbolicCorners/Auto/Walks.lean#L117)

~~~lean
  ∀ {Q : ℝ},
    1 ≤ Q →
      ∀ (t : ℝ) (a b : ℤ) (n : ℕ),
        a ≤ b →
          b - a ≤ ↑n →
            Q ^ (8 + 2 * a) * t ≤ Q ^ 9 →
              Q ^ 7 ≤ Q ^ (8 + 2 * b) * t →
                ∃ j, a ≤ j ∧ j ≤ b ∧ Q ^ 7 ≤ Q ^ (8 + 2 * j) * t ∧ Q ^ (8 + 2 * j) * t ≤ Q ^ 9
~~~

**theorem** [`HyperbolicCorners.walk_balanced_scale`](../HyperbolicCorners/Auto/Walks.lean#L144)

~~~lean
  ∀ {Q R : ℝ} {J : ℕ},
    2 ≤ Q →
      R ≤ Q ^ (2 * J) →
        ∀ {t : ℝ},
          0 < t →
            t ≤ R →
              1 / t ≤ R →
                ∃ j ∈ Finset.Icc (-↑J) ↑J,
                  have s := Q ^ (8 + 2 * j) * t;
                  have z := Q ^ (8 + 2 * -j) * (1 / t);
                  s * z = Q ^ 16 ∧ Q ^ 7 ≤ s ∧ s ≤ Q ^ 9 ∧ Q ^ 7 ≤ z ∧ z ≤ Q ^ 9
~~~

**private theorem** [`HyperbolicCorners.five_steps`](../HyperbolicCorners/Auto/Walks.lean#L192)

~~~lean
  ∀ {Q : ℝ},
    1 ≤ Q →
      ∀ {i j : ℤ},
        i + 5 ≤ j → ∀ {t : ℝ}, 0 ≤ t → Q ^ (8 + 2 * j) * t ≤ Q ^ 9 → Q ^ (8 + 2 * i) * t ≤ 1
~~~

**theorem** [`HyperbolicCorners.walk_strip_unique`](../HyperbolicCorners/Auto/Walks.lean#L206)

~~~lean
  ∀ {Q : ℝ} {i l : ℤ} {w : ℝ},
    2 ≤ Q →
      0 ≤ 4 * ↑i ∧ 4 * ↑i ≤ Q ^ 16 →
        0 ≤ 4 * ↑l ∧ 4 * ↑l ≤ Q ^ 16 →
          HyperbolicCorners.WalkStrip Q i w → HyperbolicCorners.WalkStrip Q l w → i = l
~~~

**private theorem** [`HyperbolicCorners.agree_before`](../HyperbolicCorners/Auto/Walks.lean#L214)

~~~lean
  ∀ {V : Type} {Q : ℝ} {J : ℕ} (G : HyperbolicCorners.WalkGraph V Q) {i l : ℤ → ℤ} {u u' : ℤ → V},
    (∀ j ∈ Finset.Icc (-↑J) ↑J, G.edge (u j) (i j) (u (j + 5))) →
      (∀ j ∈ Finset.Icc (-↑J) ↑J, G.edge (u' j) (l j) (u' (j + 5))) →
        (∀ j ∈ Finset.Icc (-↑J) ↑J, j - 5 < -↑J → u j = u' j) →
          ∀ j ∈ Finset.Icc (-↑J) ↑J, (∀ k ∈ Finset.Icc (-↑J) ↑J, k + 5 ≤ j → i k = l k) → u j = u' j
~~~

**private theorem** [`HyperbolicCorners.agree_after`](../HyperbolicCorners/Auto/Walks.lean#L239)

~~~lean
  ∀ {V : Type} {Q : ℝ} {J : ℕ} (G : HyperbolicCorners.WalkGraph V Q) {i l : ℤ → ℤ} {u u' : ℤ → V},
    (∀ j ∈ Finset.Icc (-↑J) ↑J, G.edge (u j) (i j) (u (j + 5))) →
      (∀ j ∈ Finset.Icc (-↑J) ↑J, G.edge (u' j) (l j) (u' (j + 5))) →
        (∀ j ∈ Finset.Icc (-↑J) ↑J, ↑J < j + 5 → u (j + 5) = u' (j + 5)) →
          ∀ j ∈ Finset.Icc (-↑J) ↑J,
            (∀ k ∈ Finset.Icc (-↑J) ↑J, j + 5 ≤ k → i k = l k) → u (j + 5) = u' (j + 5)
~~~

**theorem** [`HyperbolicCorners.walk_corner_free`](../HyperbolicCorners/Auto/Walks.lean#L266)

~~~lean
  ∀ {V : Type} {Q R : ℝ} {J : ℕ},
    2 ≤ Q →
      R ≤ Q ^ (2 * J) →
        ∀ (G : HyperbolicCorners.WalkGraph V Q) (start finish : ℤ → V) (θ : ℤ → ℝ) {x y t : ℝ},
          0 < t →
            t ≤ R →
              1 / t ≤ R →
                HyperbolicCorners.Retained G J start finish θ (x, y) →
                  HyperbolicCorners.Retained G J start finish θ (x + t, y) →
                    HyperbolicCorners.Retained G J start finish θ (x, y + 1 / t) → False
~~~

**private def** [`HyperbolicCorners.walkRun`](../HyperbolicCorners/Auto/Walks.lean#L310)

~~~lean
  {V : Type} → V → (ℤ → V → V) → ℕ → ℕ → V
~~~

**private theorem** [`HyperbolicCorners.walkRun_exists`](../HyperbolicCorners/Auto/Walks.lean#L314)

~~~lean
  ∀ {V : Type} (J : ℕ) (v : V) (step : ℤ → V → V),
    ∃ u, ∀ j ∈ Finset.Icc (-↑J) ↑J, u (j + 5) = step j (u j) ∧ (j - 5 < -↑J → u j = v)
~~~

**private theorem** [`HyperbolicCorners.walk_pigeonhole`](../HyperbolicCorners/Auto/Walks.lean#L331)

~~~lean
  ∀ {A B : Type} [inst : Fintype A] [inst_1 : Fintype B] [Nonempty B] (f : A → B),
    ∃ b S, (∀ a ∈ S, f a = b) ∧ Fintype.card A ≤ Fintype.card B * S.card
~~~

**theorem** [`HyperbolicCorners.walks_many`](../HyperbolicCorners/Auto/Walks.lean#L351)

~~~lean
  ∀ {V : Type} {Q : ℝ} [inst : Fintype V] (G : HyperbolicCorners.WalkGraph V Q) (J : ℕ) (v : V)
    (d : ℕ),
    (∀ (u : V), ∃ f, Function.Injective f ∧ ∀ (k : Fin d), ∃ w, G.edge u (f k) w) →
      ∃ start finish W,
        (∀ i ∈ W, HyperbolicCorners.WalkWord G J start finish i) ∧
          (∀ i ∈ W, ∀ i' ∈ W, (∀ j ∈ Finset.Icc (-↑J) ↑J, i j = i' j) → i = i') ∧
            d ^ (2 * J + 1) ≤ Fintype.card V ^ 5 * W.card
~~~

## Weighted

**theorem** [`HyperbolicCorners.Fourier.xCoeff_weighted`](../HyperbolicCorners/Auto/Weighted.lean#L15)

~~~lean
  ∀ {A : Set (ℝ × ℝ)},
    IsCompact A →
      (∃ z, A ⊆ HyperbolicCorners.Smoothing.box 8 z) →
        ∀ {w : ℝ → ℂ} {N : ℝ},
          Measurable w →
            (∀ ξ ∈ Set.Ioo (-N) N, ‖w ξ‖ ≤ 1) →
              HyperbolicCorners.Fourier.Coeff
                (HyperbolicCorners.Fourier.trunc N
                  (HyperbolicCorners.Fourier.weighted w (HyperbolicCorners.Fourier.xCoeff A)))
                (MeasureTheory.volume.real A)
~~~

**theorem** [`HyperbolicCorners.Fourier.yCoeff_weighted`](../HyperbolicCorners/Auto/Weighted.lean#L62)

~~~lean
  ∀ {A : Set (ℝ × ℝ)},
    IsCompact A →
      (∃ z, A ⊆ HyperbolicCorners.Smoothing.box 8 z) →
        ∀ {w : ℝ → ℂ} {N : ℝ},
          Measurable w →
            (∀ ξ ∈ Set.Ioo (-N) N, ‖w ξ‖ ≤ 1) →
              HyperbolicCorners.Fourier.Coeff
                (HyperbolicCorners.Fourier.trunc N
                  (HyperbolicCorners.Fourier.weighted w (HyperbolicCorners.Fourier.yCoeff A)))
                (MeasureTheory.volume.real A)
~~~

## Windows

**private def** [`HyperbolicCorners.Shear.window`](../HyperbolicCorners/Auto/Windows.lean#L18)

~~~lean
  ℝ → ℝ → ℝ → Set (ℝ × ℝ)
~~~

**private theorem** [`HyperbolicCorners.Shear.measurable_window`](../HyperbolicCorners/Auto/Windows.lean#L21)

~~~lean
  ∀ (l r c : ℝ), MeasurableSet (HyperbolicCorners.Shear.window l r c)
~~~

**private theorem** [`HyperbolicCorners.Shear.window_area`](../HyperbolicCorners/Auto/Windows.lean#L28)

~~~lean
  ∀ {l r c : ℝ},
    0 < l →
      l ≤ r →
        0 < c →
          MeasureTheory.volume (HyperbolicCorners.Shear.window l r c) =
            ENNReal.ofReal (2 * c * Real.log (r / l))
~~~

**theorem** [`HyperbolicCorners.Shear.volume_W`](../HyperbolicCorners/Auto/Windows.lean#L58)

~~~lean
  ∀ {Q α : ℝ},
    1 < Q →
      0 < α →
        MeasureTheory.volume (HyperbolicCorners.Shear.W Q (α / Real.log Q)) = ENNReal.ofReal (2 * α)
~~~

**theorem** [`HyperbolicCorners.Shear.volume_E`](../HyperbolicCorners/Auto/Windows.lean#L77)

~~~lean
  ∀ {Q α : ℝ},
    1 < Q →
      0 < α →
        MeasureTheory.volume (HyperbolicCorners.Shear.E Q (α / Real.log Q)) = ENNReal.ofReal (20 * α)
~~~

**private theorem** [`HyperbolicCorners.Shear.shift_related`](../HyperbolicCorners/Auto/Windows.lean#L90)

~~~lean
  ∀ (x : HyperbolicCorners.Shear.Raw) (m n : ℤ),
    HyperbolicCorners.Shear.Related x (x.1, x.2.1, (HyperbolicCorners.Shear.frame x).point m n)
~~~

**theorem** [`HyperbolicCorners.Shear.bound_shift`](../HyperbolicCorners/Auto/Windows.lean#L104)

~~~lean
  ∀ {x : HyperbolicCorners.Shear.Raw},
    HyperbolicCorners.Shear.Valid x →
      ‖x.1‖ ≤ 2 →
        ‖x.2.1‖ ≤ 2 →
          ∃ y, HyperbolicCorners.Shear.Valid y ∧ HyperbolicCorners.Shear.Related x y ∧ ‖y‖ ≤ 4
~~~
