module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Subhra Hazra, Frank den Hollander,
   Nelly Litvak, Azadeh Parvaneh, "The friendship paradox for trees", arXiv:2505.21774,
   https://arxiv.org/abs/2505.21774, DOI: https://doi.org/10.1214/26-ejp1575. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21774.InfiniteTreeDensities

/-!
# Concrete Offspring Examples and Discrepancy Analysis for Galton–Watson Trees

This module formalizes the two-point and three-point Galton–Watson offspring examples from
R. S. Hazra, F. den Hollander, N. Litvak, and A. Parvaneh, *"The friendship paradox for trees"*
(`arXiv:2505.21774`, *Electron. J. Probab.* 2026):

1. **Concrete offspring witnesses**: `twoPointMeasure` on `{1, a}` and `threePointMeasure` on
   `{1, 2, a}`, together with probability-measure, atom-mass, and `SatisfiesOffspringCond` proofs.
2. **Vertex-type densities and significance regimes (`ex:GW-non-significant`, `ss:Ex`)**:
   - Two-point offspring distribution (`example_1_5_a_densities`, `example_1_5_a_strict_of_gt`,
     `example_1_5_a_insig_of_lt`, `example_1_5_a_two_eq`, `example_1_5_a_endpoint_erratum`).
   - Three-point offspring distribution (`example_1_5_b_densities`,
     `example_1_5_b_source_poly_ne`, `example_1_5_b_strict_of_gt`, `example_1_5_b_insig_of_lt`,
     `example_1_5_b_endpoint_erratum_quarter`, `example_1_5_b_endpoint_erratum`).
3. **Edge-type correlations (`AP-example`, `ap:Ex`)**:
   - Two-point negative correlation (`example_1_10_a_formulas`, `example_1_10_a`).
   - Three-point negative correlation (`example_1_10_b_formulas`, `example_1_10_b`).
   - Three-point support `{1, 2, 3}` counterexample (`example_1_10_c_counterexample`,
     `example_1_10_c_witness`).

## Source correspondence

- `FP-trees.tex`:
  - `\label{ex:GW-non-significant}`, `\label{ss:Ex}`: Example 1.5(a)–(b).
  - `\label{AP-example}`, `\label{ap:Ex}`: Example 1.10(a)–(c).

## Formalization Notes

- At `q = 1 / 2` in `ex:GW-non-significant`(a) (`ss:Ex`), equality `f^+ = f^-` holds only at
  `a = 2`, while `f^+ - f^- < 0` and the tree is almost surely insignificant for every `a ≥ 3`.
- At `q + q̂ = 1 / 2` in `ex:GW-non-significant`(b) (`ss:Ex`), the tree is almost surely
  insignificant for all sufficiently large `a` (and for every `a ≥ 5` when `q = q̂ = 1 / 4`). The
  density formula in `ss:Ex` also mis-substituted `2 q / μ` for `p̃₂ = 2 q̂ / μ`, producing
  `3 q^3 q̂ + 6 q^2 q̂^2 + q q̂^3` instead of `q^3 q̂ + 4 q^2 q̂^2 + 5 q q̂^3`.
- In `ap:Ex`(a)–(b), the parent and child probabilities dropped inclusion–exclusion terms, though
  `f^{++} < f̃^+ f^+` remains true and is proved with the exact formulas.
- In `ap:Ex`(c) (`p₁ = 1/100`, `p₂ = 5/100`, `p₃ = 94/100`), the exact limiting values satisfy
  `f^{++} = 45850361 / 21462250000 < 1411020871177 / 628843925000000 = f̃^+ f^+`.

All statements hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_21774

open Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### 1. General finite-support discrete evaluation helpers -/

section FiniteSupportHelpers

private lemma finiteSupport_compl_eq_zero (μ : Measure ℕ) (S : Finset ℕ)
    (hsupp : ∀ k ∉ S, μ {k} = 0) : μ (S : Set ℕ)ᶜ = 0 := by
  have htsum := Measure.tsum_indicator_apply_singleton μ (S : Set ℕ)ᶜ MeasurableSet.of_discrete
  have hind : ∀ k : ℕ, (S : Set ℕ)ᶜ.indicator (fun k ↦ μ {k}) k = 0 := fun k ↦ by
    by_cases hk : k ∈ S <;> simp [hk, hsupp]
  simp only [hind, tsum_zero] at htsum; exact htsum.symm

private lemma finiteSupport_ae_mem (μ : Measure ℕ) (S : Finset ℕ)
    (hsupp : ∀ k ∉ S, μ {k} = 0) : ∀ᵐ k ∂μ, k ∈ S := by
  rw [ae_iff]; simpa [Set.compl_def] using finiteSupport_compl_eq_zero μ S hsupp

private lemma finiteSupport_Ioi_eq_zero (μ : Measure ℕ) (S : Finset ℕ)
    (hsupp : ∀ k ∉ S, μ {k} = 0) {a : ℕ} (hmax : ∀ k ∈ S, k ≤ a) :
    μ {s : ℕ | a < s} = 0 :=
  measure_mono_null (show {s : ℕ | a < s} ⊆ (S : Set ℕ)ᶜ from fun s hs hmem ↦
    not_le.mpr hs (hmax s hmem)) (finiteSupport_compl_eq_zero μ S hsupp)

private lemma finiteSupport_integrable (μ : Measure ℕ) [IsFiniteMeasure μ] (S : Finset ℕ)
    (hsupp : ∀ k ∉ S, μ {k} = 0) (f : ℕ → ℝ) : Integrable f μ := by
  refine (integrable_const (∑ k ∈ S, ‖f k‖)).mono'
    Measurable.of_discrete.aestronglyMeasurable ?_
  filter_upwards [finiteSupport_ae_mem μ S hsupp] with k hk
  exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hk

private lemma finiteSupport_integral_eq_sum (μ : Measure ℕ) [IsFiniteMeasure μ] (S : Finset ℕ)
    (hsupp : ∀ k ∉ S, μ {k} = 0) (f : ℕ → ℝ) :
    ∫ k : ℕ, f k ∂μ = ∑ k ∈ S, μ.real {k} * f k := by
  rw [integral_countable (finiteSupport_integrable μ S hsupp f),
    tsum_eq_sum (s := S) fun k hk ↦ by simp [Measure.real_def, hsupp k hk]]
  simp only [smul_eq_mul]

private lemma finiteSupport_measureReal_eq_sum (μ : Measure ℕ) [IsFiniteMeasure μ] (S : Finset ℕ)
    (hsupp : ∀ k ∉ S, μ {k} = 0) (A : Set ℕ) [DecidablePred (· ∈ A)] :
    μ.real A = ∑ k ∈ S, if k ∈ A then μ.real {k} else 0 := by
  have htsum := Measure.tsum_indicator_apply_singleton μ A MeasurableSet.of_discrete
  rw [Measure.real_def, ← htsum, ENNReal.tsum_toReal_eq fun k ↦ by
    by_cases hk : k ∈ A <;> simp [hk, measure_ne_top μ {k}]]
  rw [show (fun k : ℕ ↦ (A.indicator (fun k ↦ μ {k}) k).toReal) =
      fun k : ℕ ↦ if k ∈ A then μ.real {k} else 0 from by
    ext k; by_cases hk : k ∈ A <;> simp [hk, Measure.real_def]]
  exact tsum_eq_sum fun k hk ↦ by simp [Measure.real_def, hsupp k hk]

private lemma finiteSupport_satisfiesOffspringCond (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (S : Finset ℕ) (hsupp : ∀ k ∉ S, μ {k} = 0) (h0 : 0 ∉ S) (h1 : μ.real {1} < 1) :
    SatisfiesOffspringCond μ := by
  rw [satisfiesOffspringCond_iff]
  exact ⟨inferInstance, finiteSupport_integrable μ S hsupp _, hsupp 0 h0, h1⟩

private lemma finiteSupport_offspringMean (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (S : Finset ℕ) (hsupp : ∀ k ∉ S, μ {k} = 0) :
    offspringMean μ = ∑ k ∈ S, (k : ℝ) * μ.real {k} := by
  rw [offspringMean_def, finiteSupport_integral_eq_sum μ S hsupp]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma finiteSupport_natSizeBias_off_support (μ : Measure ℕ) (S : Finset ℕ)
    (hsupp : ∀ k ∉ S, μ {k} = 0) : ∀ k ∉ S, natSizeBias μ {k} = 0 := fun k hk ↦ by
  rw [natSizeBias_def]; exact Measure.weighted_absolutelyContinuous (hsupp k hk)

private lemma finiteSupport_natSizeBias_real_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (S : Finset ℕ) (hsupp : ∀ k ∉ S, μ {k} = 0) (k : ℕ) :
    (natSizeBias μ).real {k} =
      if k ∈ S then (k : ℝ) * μ.real {k} / offspringMean μ else 0 := by
  have hint := integral_natSizeBias_of_integrable (finiteSupport_integrable μ S hsupp _)
    (({k} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)))
  have hfun : (fun j : ℕ ↦ (j : ℝ) * ({k} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) j) =
      ({k} : Set ℕ).indicator (fun _ ↦ (k : ℝ)) := by
    ext j; by_cases hj : j = k <;> simp [hj]
  rw [integral_indicator (measurableSet_singleton k), setIntegral_const, smul_eq_mul, mul_one,
    hfun, integral_indicator (measurableSet_singleton k), setIntegral_const, smul_eq_mul,
    ← offspringMean_def] at hint
  by_cases hk : k ∈ S
  · simp only [hk, ↓reduceIte]; rw [hint]; ring
  · simp only [hk, ↓reduceIte, Measure.real_def,
      finiteSupport_natSizeBias_off_support μ S hsupp k hk, ENNReal.toReal_zero]

private lemma measureReal_prod_eq_tsum_left {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set (α × β)} (hs : MeasurableSet s) :
    (μ.prod ν).real s = ∑' x : α, μ.real {x} * ν.real (Prod.mk x ⁻¹' s) := by
  rw [Measure.real_def, Measure.prod_apply hs, lintegral_countable', ENNReal.tsum_toReal_eq fun x ↦
    ENNReal.mul_ne_top (measure_ne_top ν _) (measure_ne_top μ _)]
  exact tsum_congr fun x ↦ by rw [ENNReal.toReal_mul, mul_comm, Measure.real_def, Measure.real_def]

private lemma finiteSupport_prod_measureReal_eq_sum (ν ρ : Measure ℕ)
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ] (S₁ S₂ : Finset ℕ)
    (h1 : ∀ x ∉ S₁, ν {x} = 0) (h2 : ∀ y ∉ S₂, ρ {y} = 0)
    (A : Set (ℕ × ℕ)) [DecidablePred (· ∈ A)] :
    (ν.prod ρ).real A =
      ∑ x ∈ S₁, ∑ y ∈ S₂, if (x, y) ∈ A then ν.real {x} * ρ.real {y} else 0 := by
  classical
  rw [measureReal_prod_eq_tsum_left ν ρ MeasurableSet.of_discrete,
    tsum_eq_sum (s := S₁) fun x hx ↦ by simp [Measure.real_def, h1 x hx]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [finiteSupport_measureReal_eq_sum ρ S₂ h2 (Prod.mk x ⁻¹' A), Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by simp only [Set.mem_preimage]; split_ifs <;> ring

private lemma finiteSupport_vertexTypeDensity (μ : Measure ℕ)
    (S : Finset ℕ) (hsupp : ∀ k ∉ S, μ {k} = 0) (χ : VertexType) :
    vertexTypeDensity μ χ =
      ∑ k ∈ S, μ.real {k} * ((natSizeBias μ).prod (μ.convolutionPower k)).real
        {p : ℕ × ℕ | signType ((p.1 : ℝ) + (p.2 : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ} := by
  rw [vertexTypeDensity_def]
  exact tsum_eq_sum fun k hk ↦ by simp [Measure.real_def, hsupp k hk]

private lemma finiteSupport_parentTypeDensity (μ : Measure ℕ)
    (S : Finset ℕ) (hsupp : ∀ k ∉ S, μ {k} = 0) (χ : VertexType) :
    parentTypeDensity μ χ =
      ∑ tk ∈ S, (natSizeBias μ).real {tk} * ((natSizeBias μ).prod (μ.convolutionPower tk)).real
        {p : ℕ × ℕ | signType ((p.1 : ℝ) + (p.2 : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ} := by
  rw [parentTypeDensity_def]
  exact tsum_eq_sum fun tk htk ↦ by
    simp [Measure.real_def, finiteSupport_natSizeBias_off_support μ S hsupp tk htk]

private lemma finiteSupport_edgeTypeCorrelation (μ : Measure ℕ)
    (S : Finset ℕ) (hsupp : ∀ k ∉ S, μ {k} = 0) (χ₁ χ₂ : VertexType) :
    edgeTypeCorrelation μ χ₁ χ₂ =
      ∑ tk ∈ S, ∑ k ∈ S, (natSizeBias μ).real {tk} * μ.real {k} *
        ((natSizeBias μ).prod (μ.convolutionPower (tk - 1))).real
          {p : ℕ × ℕ |
            signType ((p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁} *
        (μ.convolutionPower k).real
          {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ₂} := by
  rw [edgeTypeCorrelation_def, tsum_eq_sum (s := S) fun tk htk ↦ ?_]
  · exact Finset.sum_congr rfl fun tk _ ↦ tsum_eq_sum fun k hk ↦ by
      simp [Measure.real_def, hsupp k hk]
  · simp [Measure.real_def, finiteSupport_natSizeBias_off_support μ S hsupp tk htk]

private lemma ae_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) (ρ : Measure β) [IsFiniteMeasure ρ] {P : α → Prop}
    (h : ∀ᵐ x ∂ν, P x) : ∀ᵐ p : α × β ∂(ν.prod ρ), P p.1 := by
  rw [ae_iff, show {p : α × β | ¬ P p.1} = {x : α | ¬ P x} ×ˢ Set.univ by ext ⟨x, y⟩; simp,
    Measure.prod_prod, ae_iff.mp h, zero_mul]

private lemma ae_prod_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) (ρ : Measure β) [IsFiniteMeasure ρ] {P : β → Prop}
    (h : ∀ᵐ y ∂ρ, P y) : ∀ᵐ p : α × β ∂(ν.prod ρ), P p.2 := by
  rw [ae_iff, show {p : α × β | ¬ P p.2} = Set.univ ×ˢ {y : β | ¬ P y} by ext ⟨x, y⟩; simp,
    Measure.prod_prod, ae_iff.mp h, mul_zero]

private lemma prod_ae_le {ν ρ : Measure ℕ} [IsFiniteMeasure ρ]
    {a b : ℕ} (hν : ν {x : ℕ | a < x} = 0) (hρ : ρ {y : ℕ | b < y} = 0) :
    ∀ᵐ p ∂(ν.prod ρ), p.1 ≤ a ∧ p.2 ≤ b :=
  (ae_prod_fst ν ρ (P := (· ≤ a)) (ae_iff.mpr (by simpa [not_le] using hν))).and
    (ae_prod_snd ν ρ (P := (· ≤ b)) (ae_iff.mpr (by simpa [not_le] using hρ)))

private lemma convolutionPower_Ioi_eq_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {a : ℕ} (hmax : μ {s : ℕ | a < s} = 0) :
    ∀ m : ℕ, (μ.convolutionPower m) {s : ℕ | m * a < s} = 0 := by
  intro m; induction m with
  | zero => rw [Measure.convolutionPower_zero]; simp
  | succ m ih =>
    have hmap : μ.convolutionPower (m + 1) =
        ((μ.convolutionPower m).prod μ).map (fun p : ℕ × ℕ ↦ p.1 + p.2) := by
      rw [Measure.convolutionPower_succ, Measure.conv]
    rw [hmap, Measure.map_apply measurable_add MeasurableSet.of_discrete,
      measure_eq_zero_iff_ae_notMem]
    filter_upwards [prod_ae_le ih hmax] with p ⟨hp1, hp2⟩
    change ¬ (m + 1) * a < p.1 + p.2
    have : (m + 1) * a = m * a + a := by ring
    omega

private lemma convolutionPower_real_mul_top_atom (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {a : ℕ} (hmax : μ {s : ℕ | a < s} = 0) :
    ∀ m : ℕ, (μ.convolutionPower m).real {m * a} = (μ.real {a}) ^ m := by
  intro m; induction m with
  | zero => rw [Measure.convolutionPower_zero]; simp
  | succ m ih =>
    have hmap : μ.convolutionPower (m + 1) =
        ((μ.convolutionPower m).prod μ).map (fun p : ℕ × ℕ ↦ p.1 + p.2) := by
      rw [Measure.convolutionPower_succ, Measure.conv]
    rw [hmap, Measure.real_def, Measure.map_apply measurable_add MeasurableSet.of_discrete,
      ← Measure.real_def]
    have hset_eq : ((fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {(m + 1) * a}) =ᵐ[(μ.convolutionPower m).prod μ]
        ({(m * a, a)} : Set (ℕ × ℕ)) := by
      filter_upwards [prod_ae_le (convolutionPower_Ioi_eq_zero μ hmax m) hmax] with p ⟨hp1, hp2⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hsum ↦ by rw [show (m + 1) * a = m * a + a by ring] at hsum; ext <;> omega,
        fun hpair ↦ by rw [hpair]; ring⟩
    rw [measureReal_congr hset_eq, ← Set.singleton_prod_singleton, Measure.real_def,
      Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, ih, pow_succ]

private lemma prod_Ioi_add_add_real {ν ρ : Measure ℕ} [IsFiniteMeasure ρ]
    {a b k c : ℕ} (hν : ν {x : ℕ | a < x} = 0) (hρ : ρ {y : ℕ | b < y} = 0)
    (hc : a + b + k ≤ c) : (ν.prod ρ).real {p : ℕ × ℕ | c < p.1 + p.2 + k} = 0 := by
  have hnull : (ν.prod ρ) {p : ℕ × ℕ | c < p.1 + p.2 + k} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [prod_ae_le hν hρ] with p ⟨hp1, hp2⟩; change ¬ c < p.1 + p.2 + k; omega
  rw [Measure.real_def, hnull, ENNReal.toReal_zero]

private lemma prod_add_eq_top_real {ν ρ : Measure ℕ} [IsFiniteMeasure ρ]
    {a b : ℕ} (hν : ν {x : ℕ | a < x} = 0) (hρ : ρ {y : ℕ | b < y} = 0) :
    (ν.prod ρ).real {p : ℕ × ℕ | p.1 + p.2 = a + b} = ν.real {a} * ρ.real {b} := by
  have hset_eq : {p : ℕ × ℕ | p.1 + p.2 = a + b} =ᵐ[ν.prod ρ] ({(a, b)} : Set (ℕ × ℕ)) := by
    filter_upwards [prod_ae_le hν hρ] with p ⟨hp1, hp2⟩
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hsum ↦ by ext <;> omega, fun hpair ↦ by rw [hpair]⟩
  rw [measureReal_congr hset_eq, ← Set.singleton_prod_singleton, Measure.real_def,
    Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]

private lemma prod_convZero_add_real {ν μ : Measure ℕ} (B : Set ℕ) :
    (ν.prod (μ.convolutionPower 0)).real {p : ℕ × ℕ | p.1 + p.2 ∈ B} = ν.real B := by
  have hae : ∀ᵐ y ∂(Measure.dirac (0 : ℕ)), y = 0 := ae_iff.mpr (by simp)
  have hset : {p : ℕ × ℕ | p.1 + p.2 ∈ B} =ᵐ[ν.prod (Measure.dirac (0 : ℕ))] (B ×ˢ Set.univ) := by
    filter_upwards [ae_prod_snd ν (Measure.dirac (0 : ℕ)) hae] with p hp; simp [hp]
  rw [Measure.convolutionPower_zero, measureReal_congr hset, Measure.real_def, Measure.prod_prod,
    measure_univ, mul_one, ← Measure.real_def]

private lemma measureReal_signType_nat_pos (ρ : Measure ℕ) (tk k : ℕ) :
    ρ.real {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = .pos} =
      ρ.real {s : ℕ | k * (k + 1) < tk + s} := by
  congr 1; ext s; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, signType_eq_pos_iff, sub_pos]; norm_cast

private lemma prod_measureReal_signType_nat (ρ : Measure (ℕ × ℕ)) (k : ℕ) (χ : VertexType) :
    ρ.real {p : ℕ × ℕ | signType ((p.1 : ℝ) + (p.2 : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ} =
      ρ.real {p : ℕ × ℕ | match χ with
        | .pos => k * (k + 1) < p.1 + p.2
        | .neutral => p.1 + p.2 = k * (k + 1)
        | .neg => p.1 + p.2 < k * (k + 1)} := by
  congr 1; ext p; cases χ <;> simp only [Set.mem_ofPred_eq, signType_eq_pos_iff,
    signType_eq_neutral_iff, signType_eq_neg_iff, sub_pos, sub_eq_zero, sub_neg] <;> norm_cast

private lemma prod_measureReal_signType_add_pos (ρ : Measure (ℕ × ℕ)) (tk k : ℕ) :
    ρ.real {p : ℕ × ℕ |
      signType ((p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = .pos} =
      ρ.real {p : ℕ × ℕ | tk * (tk + 1) < p.1 + p.2 + k} := by
  congr 1; ext p; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, signType_eq_pos_iff, sub_pos]; norm_cast

private lemma prod_one_eval_of_zero_eq_zero {ν ρ : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] (hν0 : ν {0} = 0) (hρ0 : ρ {0} = 0) :
    (ν.prod ρ).real {p : ℕ × ℕ | 2 < p.1 + p.2} = 1 - ν.real {1} * ρ.real {1} ∧
    (ν.prod ρ).real {p : ℕ × ℕ | p.1 + p.2 = 2} = ν.real {1} * ρ.real {1} := by
  have hae1 : ∀ᵐ p ∂(ν.prod ρ), 1 ≤ p.1 ∧ 1 ≤ p.2 :=
    (ae_prod_fst ν ρ (P := (1 ≤ ·)) (ae_iff.mpr (by simpa [Nat.lt_one_iff] using hν0))).and
      (ae_prod_snd ν ρ (P := (1 ≤ ·)) (ae_iff.mpr (by simpa [Nat.lt_one_iff] using hρ0)))
  have hgt : {p : ℕ × ℕ | 2 < p.1 + p.2} =ᵐ[ν.prod ρ] ({(1, 1)} : Set (ℕ × ℕ))ᶜ := by
    filter_upwards [hae1] with p ⟨hp1, hp2⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun h heq ↦ by rw [heq] at h; omega,
      fun hne ↦ by by_contra hle; exact hne (Prod.ext (by omega) (by omega))⟩
  have heq : {p : ℕ × ℕ | p.1 + p.2 = 2} =ᵐ[ν.prod ρ] ({(1, 1)} : Set (ℕ × ℕ)) := by
    filter_upwards [hae1] with p ⟨hp1, hp2⟩
    simp only [Set.mem_singleton_iff]
    exact ⟨fun h ↦ by ext <;> omega, fun h ↦ by rw [h]; rfl⟩
  refine ⟨?_, ?_⟩
  · rw [measureReal_congr hgt, probReal_compl_eq_one_sub (measurableSet_singleton (1, 1)),
      ← Set.singleton_prod_singleton, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real_def, ← Measure.real_def]
  · rw [measureReal_congr heq, ← Set.singleton_prod_singleton, Measure.real_def,
      Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]

private lemma ae_strict_of_density_gt {μ : Measure ℕ} (hcond : SatisfiesOffspringCond μ)
    (hdiff : 0 < vertexTypeDensity μ .pos - vertexTypeDensity μ .neg) :
    ∀ᵐ ω ∂gwTreeMeasure μ, IsInfiniteTreeStrictlySignificant ω := by
  filter_upwards [ballTypeCount_div_ulamHarrisBallSize_tendsto μ hcond .pos,
    ballTypeCount_div_ulamHarrisBallSize_tendsto μ hcond .neg] with ω hωPos hωNeg
  exact isInfiniteTreeStrictlySignificant_of_tendsto hωPos hωNeg hdiff

private lemma ae_insig_of_density_lt {μ : Measure ℕ} (hcond : SatisfiesOffspringCond μ)
    (hdiff : vertexTypeDensity μ .pos - vertexTypeDensity μ .neg < 0) :
    ∀ᵐ ω ∂gwTreeMeasure μ, ¬ IsInfiniteTreeSignificant ω := by
  filter_upwards [ballTypeCount_div_ulamHarrisBallSize_tendsto μ hcond .pos,
    ballTypeCount_div_ulamHarrisBallSize_tendsto μ hcond .neg] with ω hωPos hωNeg
  exact not_isInfiniteTreeSignificant_of_tendsto hωPos hωNeg hdiff

end FiniteSupportHelpers

/-! ### 2. Concrete two-point and three-point offspring measures -/

section ConcreteWitnesses

/-- Two-point discrete measure on `ℕ` placing mass `q` at `1` and `1 - q` at `a` (clamped via
`ENNReal.ofReal`). -/
noncomputable def twoPointMeasure (q : ℝ) (a : ℕ) : Measure ℕ :=
  ENNReal.ofReal q • Measure.dirac 1 + ENNReal.ofReal (1 - q) • Measure.dirac a

/-- Definitional unfolding of `twoPointMeasure`. -/
theorem twoPointMeasure_def (q : ℝ) (a : ℕ) : twoPointMeasure q a =
    ENNReal.ofReal q • Measure.dirac 1 + ENNReal.ofReal (1 - q) • Measure.dirac a := by rfl

/-- Evaluation of `twoPointMeasure` on an arbitrary set `A ⊆ ℕ`. -/
@[simp, grind =]
theorem twoPointMeasure_apply (q : ℝ) (a : ℕ) (A : Set ℕ) : twoPointMeasure q a A =
    ENNReal.ofReal q * A.indicator 1 1 + ENNReal.ofReal (1 - q) * A.indicator 1 a := by
  simp [twoPointMeasure_def]

/-- Every `twoPointMeasure q a` is a finite measure on `ℕ`. -/
instance instIsFiniteMeasureTwoPointMeasure (q : ℝ) (a : ℕ) :
    IsFiniteMeasure (twoPointMeasure q a) where
  measure_univ_lt_top := by
    rw [twoPointMeasure_apply]; simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

/-- When `0 ≤ q ≤ 1`, `twoPointMeasure q a` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_twoPointMeasure {q : ℝ} {a : ℕ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (twoPointMeasure q a) where
  measure_univ := by
    rw [twoPointMeasure_apply]; simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one]

/-- Real singleton mass of `twoPointMeasure q a` at `1` when `0 ≤ q` and `a ≠ 1`. -/
theorem twoPointMeasure_real_one {q : ℝ} {a : ℕ} (hq0 : 0 ≤ q) (ha : a ≠ 1) :
    (twoPointMeasure q a).real {1} = q := by
  rw [Measure.real_def, twoPointMeasure_apply]; simp [ha.symm, ENNReal.toReal_ofReal hq0]

/-- Real singleton mass of `twoPointMeasure q a` at `a` when `q ≤ 1` and `a ≠ 1`. -/
theorem twoPointMeasure_real_atom {q : ℝ} {a : ℕ} (hq1 : q ≤ 1) (ha : a ≠ 1) :
    (twoPointMeasure q a).real {a} = 1 - q := by
  rw [Measure.real_def, twoPointMeasure_apply]
  simp [ha, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]

/-- `twoPointMeasure q a` vanishes on every singleton outside `{1, a}`. -/
theorem twoPointMeasure_apply_eq_zero {q : ℝ} {a k : ℕ}
    (hk : k ∉ ({1, a} : Finset ℕ)) : twoPointMeasure q a {k} = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rw [twoPointMeasure_apply]; simp [hk.1, hk.2]

/-- When `0 < q < 1` and `2 ≤ a`, `twoPointMeasure q a` satisfies `SatisfiesOffspringCond`. -/
theorem satisfiesOffspringCond_twoPointMeasure {q : ℝ} {a : ℕ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha : 2 ≤ a) : SatisfiesOffspringCond (twoPointMeasure q a) := by
  have := isProbabilityMeasure_twoPointMeasure (a := a) hq0.le hq1.le
  refine finiteSupport_satisfiesOffspringCond (twoPointMeasure q a) {1, a}
    (fun k hk ↦ twoPointMeasure_apply_eq_zero hk) (by simp; omega) ?_
  rwa [twoPointMeasure_real_one hq0.le (by omega)]

/-- Three-point discrete measure on `ℕ` placing masses `p₁` at `1`, `p₂` at `2`, and
`1 - p₁ - p₂` at `a` (clamped via `ENNReal.ofReal`). -/
noncomputable def threePointMeasure (p₁ p₂ : ℝ) (a : ℕ) : Measure ℕ :=
  ENNReal.ofReal p₁ • Measure.dirac 1 + ENNReal.ofReal p₂ • Measure.dirac 2 +
    ENNReal.ofReal (1 - p₁ - p₂) • Measure.dirac a

/-- Definitional unfolding of `threePointMeasure`. -/
theorem threePointMeasure_def (p₁ p₂ : ℝ) (a : ℕ) : threePointMeasure p₁ p₂ a =
    ENNReal.ofReal p₁ • Measure.dirac 1 + ENNReal.ofReal p₂ • Measure.dirac 2 +
      ENNReal.ofReal (1 - p₁ - p₂) • Measure.dirac a := by rfl

/-- Evaluation of `threePointMeasure` on an arbitrary set `A ⊆ ℕ`. -/
@[simp, grind =]
theorem threePointMeasure_apply (p₁ p₂ : ℝ) (a : ℕ) (A : Set ℕ) : threePointMeasure p₁ p₂ a A =
    ENNReal.ofReal p₁ * A.indicator 1 1 + ENNReal.ofReal p₂ * A.indicator 1 2 +
      ENNReal.ofReal (1 - p₁ - p₂) * A.indicator 1 a := by
  simp [threePointMeasure_def]

/-- Every `threePointMeasure p₁ p₂ a` is a finite measure on `ℕ`. -/
instance instIsFiniteMeasureThreePointMeasure (p₁ p₂ : ℝ) (a : ℕ) :
    IsFiniteMeasure (threePointMeasure p₁ p₂ a) where
  measure_univ_lt_top := by
    rw [threePointMeasure_apply]; simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩, ENNReal.ofReal_lt_top⟩

/-- When `0 ≤ p₁`, `0 ≤ p₂`, and `p₁ + p₂ ≤ 1`, `threePointMeasure p₁ p₂ a` is a probability
measure on `ℕ`. -/
theorem isProbabilityMeasure_threePointMeasure {p₁ p₂ : ℝ} {a : ℕ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hsum : p₁ + p₂ ≤ 1) :
    IsProbabilityMeasure (threePointMeasure p₁ p₂ a) where
  measure_univ := by
    rw [threePointMeasure_apply]; simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hp₁ hp₂, ← ENNReal.ofReal_add (add_nonneg hp₁ hp₂)
      (sub_nonneg.mpr (by linarith)), show p₁ + p₂ + (1 - p₁ - p₂) = 1 by ring, ENNReal.ofReal_one]

/-- Real singleton mass of `threePointMeasure p₁ p₂ a` at `1` when `0 ≤ p₁` and `a ≠ 1`. -/
theorem threePointMeasure_real_one {p₁ p₂ : ℝ} {a : ℕ} (hp₁ : 0 ≤ p₁) (ha : a ≠ 1) :
    (threePointMeasure p₁ p₂ a).real {1} = p₁ := by
  rw [Measure.real_def, threePointMeasure_apply]; simp [ha.symm, ENNReal.toReal_ofReal hp₁]

/-- Real singleton mass of `threePointMeasure p₁ p₂ a` at `2` when `0 ≤ p₂` and `a ≠ 2`. -/
theorem threePointMeasure_real_two {p₁ p₂ : ℝ} {a : ℕ} (hp₂ : 0 ≤ p₂) (ha : a ≠ 2) :
    (threePointMeasure p₁ p₂ a).real {2} = p₂ := by
  rw [Measure.real_def, threePointMeasure_apply]; simp [ha.symm, ENNReal.toReal_ofReal hp₂]

/-- Real singleton mass of `threePointMeasure p₁ p₂ a` at `a` when `p₁ + p₂ ≤ 1` and
`a ∉ {1, 2}`. -/
theorem threePointMeasure_real_atom {p₁ p₂ : ℝ} {a : ℕ}
    (hsum : p₁ + p₂ ≤ 1) (ha1 : a ≠ 1) (ha2 : a ≠ 2) :
    (threePointMeasure p₁ p₂ a).real {a} = 1 - p₁ - p₂ := by
  rw [Measure.real_def, threePointMeasure_apply]
  simp [ha1, ha2, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p₁ - p₂)]

/-- `threePointMeasure p₁ p₂ a` vanishes on every singleton outside `{1, 2, a}`. -/
theorem threePointMeasure_apply_eq_zero {p₁ p₂ : ℝ} {a k : ℕ}
    (hk : k ∉ ({1, 2, a} : Finset ℕ)) : threePointMeasure p₁ p₂ a {k} = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rw [threePointMeasure_apply]; simp [hk.1, hk.2.1, hk.2.2]

/-- When `0 < p₁`, `0 < p₂`, `p₁ + p₂ < 1`, and `3 ≤ a`, `threePointMeasure p₁ p₂ a` satisfies
`SatisfiesOffspringCond`. -/
theorem satisfiesOffspringCond_threePointMeasure {p₁ p₂ : ℝ} {a : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hsum : p₁ + p₂ < 1) (ha : 3 ≤ a) :
    SatisfiesOffspringCond (threePointMeasure p₁ p₂ a) := by
  have := isProbabilityMeasure_threePointMeasure (a := a) hp₁.le hp₂.le hsum.le
  refine finiteSupport_satisfiesOffspringCond (threePointMeasure p₁ p₂ a) {1, 2, a}
    (fun k hk ↦ threePointMeasure_apply_eq_zero hk) (by simp; omega) ?_
  rw [threePointMeasure_real_one hp₁.le (by omega)]; linarith

end ConcreteWitnesses

/-! ### 3. Two-point and three-point vertex-type densities -/

section Example15

private lemma mul_pow_add_two_div_le {a : ℕ} {r m : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hm : 0 < m) (hm_ge : (a : ℝ) * r ≤ m) :
    (a : ℝ) * r ^ (a + 2) / m ≤ r ^ a := by
  rw [show (a : ℝ) * r ^ (a + 2) / m = ((a : ℝ) * r / m) * r ^ (a + 1) by ring]
  exact (mul_le_of_le_one_left (pow_nonneg hr0 (a + 1)) ((div_le_one hm).mpr hm_ge)).trans
    (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr0 a) hr1)

private lemma twoPoint_facts {q : ℝ} {a : ℕ} (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hq1 : q < 1) (ha : 2 ≤ a) (h1 : μ.real {1} = q) (ha_mass : μ.real {a} = 1 - q)
    (hsupp : ∀ k ∉ ({1, a} : Finset ℕ), μ {k} = 0) :
    SatisfiesOffspringCond μ ∧ offspringMean μ = q + (a : ℝ) * (1 - q) ∧
      (natSizeBias μ).real {1} = q / offspringMean μ ∧
      (natSizeBias μ).real {a} = (a : ℝ) * (1 - q) / offspringMean μ ∧
      (∀ k ∉ ({1, a} : Finset ℕ), natSizeBias μ {k} = 0) ∧
      μ {s : ℕ | a < s} = 0 ∧ natSizeBias μ {s : ℕ | a < s} = 0 ∧
      ((natSizeBias μ).prod (μ.convolutionPower a)).real
        {p : ℕ × ℕ | a * (a + 1) < p.1 + p.2} = 0 := by
  have hcond := finiteSupport_satisfiesOffspringCond μ {1, a} hsupp (by simp; omega) (by linarith)
  have hmean : offspringMean μ = q + (a : ℝ) * (1 - q) := by
    rw [finiteSupport_offspringMean μ {1, a} hsupp, Finset.sum_pair (by omega : 1 ≠ a), h1,
      ha_mass]; ring
  have hsb1 : (natSizeBias μ).real {1} = q / offspringMean μ := by
    rw [finiteSupport_natSizeBias_real_singleton μ {1, a} hsupp 1]; simp [h1]
  have hsba : (natSizeBias μ).real {a} = (a : ℝ) * (1 - q) / offspringMean μ := by
    rw [finiteSupport_natSizeBias_real_singleton μ {1, a} hsupp a]; simp [ha_mass]
  have hsb_supp := finiteSupport_natSizeBias_off_support μ {1, a} hsupp
  have hmax_μ : μ {s : ℕ | a < s} = 0 := finiteSupport_Ioi_eq_zero μ {1, a} hsupp fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
  have hmax_sb : natSizeBias μ {s : ℕ | a < s} = 0 :=
    finiteSupport_Ioi_eq_zero (natSizeBias μ) {1, a} hsb_supp fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
  have := hcond.isProbabilityMeasure_natSizeBias
  exact ⟨hcond, hmean, hsb1, hsba, hsb_supp, hmax_μ, hmax_sb,
    prod_Ioi_add_add_real (k := 0) hmax_sb (convolutionPower_Ioi_eq_zero μ hmax_μ a) (by nlinarith)⟩

/-- Exact limiting vertex-type densities for any probability offspring distribution on `{1, a}`
with `2 ≤ a`, `μ.real {1} = q < 1`, and `μ.real {a} = 1 - q`. -/
theorem example_1_5_a_densities {q : ℝ} {a : ℕ} (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hq1 : q < 1) (ha : 2 ≤ a) (h1 : μ.real {1} = q) (ha_mass : μ.real {a} = 1 - q)
    (hsupp : ∀ k ∉ ({1, a} : Finset ℕ), μ {k} = 0) :
    SatisfiesOffspringCond μ ∧
      offspringMean μ = q + (a : ℝ) * (1 - q) ∧
      vertexTypeDensity μ .pos = q - q ^ 3 / offspringMean μ ∧
      vertexTypeDensity μ .neutral =
        (q ^ 3 + (a : ℝ) * (1 - q) ^ (a + 2)) / offspringMean μ ∧
      vertexTypeDensity μ .neg =
        (1 - q) - (a : ℝ) * (1 - q) ^ (a + 2) / offspringMean μ := by
  obtain ⟨hcond, hmean, hsb1, hsba, hsb_supp, hmax_μ, hmax_sb, hka_pos⟩ :=
    twoPoint_facts μ hq1 ha h1 ha_mass hsupp
  have := hcond.isProbabilityMeasure_natSizeBias
  have hk1 := prod_one_eval_of_zero_eq_zero (hsb_supp 0 (by simp; omega)) hcond.measure_zero
  have hka_neu : ((natSizeBias μ).prod (μ.convolutionPower a)).real
      {p : ℕ × ℕ | p.1 + p.2 = a * (a + 1)} =
      (a : ℝ) * (1 - q) ^ (a + 1) / offspringMean μ := by
    rw [show a * (a + 1) = a + a * a by ring,
      prod_add_eq_top_real hmax_sb (convolutionPower_Ioi_eq_zero μ hmax_μ a),
      convolutionPower_real_mul_top_atom μ hmax_μ a, hsba, ha_mass]; ring
  have hfPos : vertexTypeDensity μ .pos = q - q ^ 3 / offspringMean μ := by
    rw [finiteSupport_vertexTypeDensity μ {1, a} hsupp .pos, Finset.sum_pair (by omega : 1 ≠ a),
      prod_measureReal_signType_nat _ 1 .pos, prod_measureReal_signType_nat _ a .pos,
      Measure.convolutionPower_one]
    simp only [Nat.reduceMul, Nat.reduceAdd, hk1.1, hka_pos, mul_zero, add_zero, h1, hsb1]; ring
  have hfNeu : vertexTypeDensity μ .neutral =
      (q ^ 3 + (a : ℝ) * (1 - q) ^ (a + 2)) / offspringMean μ := by
    rw [finiteSupport_vertexTypeDensity μ {1, a} hsupp .neutral,
      Finset.sum_pair (by omega : 1 ≠ a), prod_measureReal_signType_nat _ 1 .neutral,
      prod_measureReal_signType_nat _ a .neutral, Measure.convolutionPower_one]
    simp only [Nat.reduceMul, Nat.reduceAdd, hk1.2, hka_neu, h1, ha_mass, hsb1]; ring
  have hsum1 := sum_vertexTypeDensity μ hcond; rw [sum_vertexType] at hsum1
  have hfNeg : vertexTypeDensity μ .neg = 1 - vertexTypeDensity μ .pos -
      vertexTypeDensity μ .neutral := by linarith
  rw [hfPos, hfNeu] at hfNeg
  exact ⟨hcond, hmean, hfPos, hfNeu, by rw [hfNeg]; ring⟩

/-- For `1 / 2 < q < 1` and all sufficiently large `a`, any probability distribution on `{1, a}`
with `μ.real {1} = q` and `μ.real {a} = 1 - q` produces an almost surely strictly significant
infinite Galton–Watson tree. -/
theorem example_1_5_a_strict_of_gt {q : ℝ} (hq0 : 1 / 2 < q) (hq1 : q < 1) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ a ≥ A, ∀ (μ : Measure ℕ) [IsProbabilityMeasure μ],
      μ.real {1} = q → μ.real {a} = 1 - q →
      (∀ k ∉ ({1, a} : Finset ℕ), μ {k} = 0) →
      ∀ᵐ ω ∂gwTreeMeasure μ, IsInfiniteTreeStrictlySignificant ω := by
  have hq2 : 0 < 2 * q - 1 := by linarith
  have h1q : 0 < 1 - q := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (q ^ 3 / ((1 - q) * (2 * q - 1)))
  refine ⟨max N 2, le_max_right N 2, fun a ha μ _ h1 ha_mass hsupp ↦ ?_⟩
  obtain ⟨hcond, hmean, hfPos, _, hfNeg⟩ :=
    example_1_5_a_densities μ hq1 ((le_max_right N 2).trans ha) h1 ha_mass hsupp
  have hm_pos : 0 < offspringMean μ := zero_lt_one.trans hcond.one_lt_offspringMean
  have hm_gt : (a : ℝ) * (1 - q) < offspringMean μ := by rw [hmean]; linarith
  have hq3_lt : q ^ 3 / offspringMean μ < 2 * q - 1 := by
    rw [div_lt_iff₀ hm_pos]
    have h1' := hN.trans_le (Nat.cast_le.mpr ((le_max_left N 2).trans ha))
    rw [div_lt_iff₀ (mul_pos h1q hq2)] at h1'; nlinarith
  have hnonneg : 0 ≤ (a : ℝ) * (1 - q) ^ (a + 2) / offspringMean μ := by positivity
  exact ae_strict_of_density_gt hcond (by rw [hfPos, hfNeg]; linarith)

/-- For `0 < q < 1 / 2` and all sufficiently large `a`, any probability distribution on `{1, a}`
with `μ.real {1} = q` and `μ.real {a} = 1 - q` produces an almost surely insignificant infinite
Galton–Watson tree. -/
theorem example_1_5_a_insig_of_lt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ a ≥ A, ∀ (μ : Measure ℕ) [IsProbabilityMeasure μ],
      μ.real {1} = q → μ.real {a} = 1 - q →
      (∀ k ∉ ({1, a} : Finset ℕ), μ {k} = 0) →
      ∀ᵐ ω ∂gwTreeMeasure μ, ¬ IsInfiniteTreeSignificant ω := by
  have h12q : 0 < 1 - 2 * q := by linarith
  have h1q0 : 0 ≤ 1 - q := by linarith
  have h1q1 : 1 - q < 1 := by linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h1q0 h1q1).eventually (gt_mem_nhds h12q))
  refine ⟨max N 2, le_max_right N 2, fun a ha μ _ h1 ha_mass hsupp ↦ ?_⟩
  obtain ⟨hcond, hmean, hfPos, _, hfNeg⟩ :=
    example_1_5_a_densities μ (by linarith) ((le_max_right N 2).trans ha) h1 ha_mass hsupp
  have hm_pos : 0 < offspringMean μ := zero_lt_one.trans hcond.one_lt_offspringMean
  have hbound := mul_pow_add_two_div_le h1q0 h1q1.le hm_pos (by rw [hmean]; linarith)
  have hq3_pos : 0 < q ^ 3 / offspringMean μ := by positivity
  exact ae_insig_of_density_lt hcond
    (by rw [hfPos, hfNeg]; linarith [hN a ((le_max_left N 2).trans ha)])

/-- At the boundary `q = 1 / 2` and `a = 2`, the limiting positive and negative densities coincide
(`f^+ = f^- = 5 / 12`), so the tree is almost surely significant. -/
theorem example_1_5_a_two_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h1 : μ.real {1} = 1 / 2) (h2 : μ.real {2} = 1 / 2)
    (hsupp : ∀ k ∉ ({1, 2} : Finset ℕ), μ {k} = 0) :
    vertexTypeDensity μ .pos = 5 / 12 ∧ vertexTypeDensity μ .neutral = 1 / 6 ∧
      vertexTypeDensity μ .neg = 5 / 12 ∧ vertexTypeDensity μ .pos = vertexTypeDensity μ .neg ∧
      ∀ᵐ ω ∂gwTreeMeasure μ, IsInfiniteTreeSignificant ω := by
  obtain ⟨hcond, hmean, hfPos, hfNeu, hfNeg⟩ :=
    example_1_5_a_densities μ (q := 1 / 2) (a := 2) (by norm_num) (by omega)
      h1 (by norm_num [h2]) hsupp
  have hm : offspringMean μ = 3 / 2 := by rw [hmean]; norm_num
  have hp : vertexTypeDensity μ .pos = 5 / 12 := by rw [hfPos, hm]; norm_num
  have hn0 : vertexTypeDensity μ .neutral = 1 / 6 := by rw [hfNeu, hm]; norm_num
  have hn : vertexTypeDensity μ .neg = 5 / 12 := by rw [hfNeg, hm]; norm_num
  refine ⟨hp, hn0, hn, by linarith, ?_⟩
  filter_upwards [ballTypeCount_div_ulamHarrisBallSize_tendsto μ hcond .pos,
    ballTypeCount_div_ulamHarrisBallSize_tendsto μ hcond .neg] with ω hωPos hωNeg
  exact isInfiniteTreeSignificant_of_tendsto hωPos hωNeg (by linarith)

private lemma nat_lt_two_pow_sub_one {a : ℕ} (ha : 3 ≤ a) : a < 2 ^ (a - 1) := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc k + 1 < 2 ^ (k - 1) + 2 ^ (k - 1) := by omega
      _ = 2 ^ k := by rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]

/-- At the boundary `q = 1 / 2` and every `a ≥ 3`, any two-point distribution on `{1, a}` with
`μ.real {1} = 1 / 2` and `μ.real {a} = 1 / 2` has `f^+ < f^-` and produces an almost surely
insignificant infinite Galton–Watson tree. -/
theorem example_1_5_a_endpoint_erratum {a : ℕ} (ha : 3 ≤ a) (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (h1 : μ.real {1} = 1 / 2) (ha_mass : μ.real {a} = 1 / 2)
    (hsupp : ∀ k ∉ ({1, a} : Finset ℕ), μ {k} = 0) :
    vertexTypeDensity μ .pos - vertexTypeDensity μ .neg < 0 ∧
      ∀ᵐ ω ∂gwTreeMeasure μ, ¬ IsInfiniteTreeSignificant ω := by
  obtain ⟨hcond, _, hfPos, _, hfNeg⟩ :=
    example_1_5_a_densities μ (q := 1 / 2) (a := a) (by norm_num) (by omega)
      h1 (by norm_num [ha_mass]) hsupp
  have hm_pos : 0 < offspringMean μ := zero_lt_one.trans hcond.one_lt_offspringMean
  have hpow_lt : (a : ℝ) * (1 / 2 : ℝ) ^ (a + 2) < 1 / 8 := by
    have hnat : (a : ℝ) < (2 : ℝ) ^ (a - 1) := by exact_mod_cast nat_lt_two_pow_sub_one ha
    calc (a : ℝ) * (1 / 2 : ℝ) ^ (a + 2)
        < (2 : ℝ) ^ (a - 1) * (1 / 2 : ℝ) ^ (a + 2) := mul_lt_mul_of_pos_right hnat (by positivity)
      _ = 1 / 8 := by
          rw [show a + 2 = (a - 1) + 3 by omega, pow_add, ← mul_assoc, ← mul_pow]; norm_num
  have hdiv := div_lt_div_of_pos_right hpow_lt hm_pos
  have hdiff : vertexTypeDensity μ .pos - vertexTypeDensity μ .neg < 0 := by
    rw [hfPos, hfNeg]; norm_num; linarith
  exact ⟨hdiff, ae_insig_of_density_lt hcond hdiff⟩

private lemma threePoint_facts {p₁ p₂ : ℝ} {a : ℕ} (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hp2 : 0 < p₂) (hsum : p₁ + p₂ < 1) (ha : 5 ≤ a) (h1 : μ.real {1} = p₁)
    (h2 : μ.real {2} = p₂) (ha_mass : μ.real {a} = 1 - p₁ - p₂)
    (hsupp : ∀ k ∉ ({1, 2, a} : Finset ℕ), μ {k} = 0) :
    SatisfiesOffspringCond μ ∧ offspringMean μ = p₁ + 2 * p₂ + (a : ℝ) * (1 - p₁ - p₂) ∧
      (natSizeBias μ).real {1} = p₁ / offspringMean μ ∧
      (natSizeBias μ).real {2} = 2 * p₂ / offspringMean μ ∧
      (natSizeBias μ).real {a} = (a : ℝ) * (1 - p₁ - p₂) / offspringMean μ ∧
      (∀ k ∉ ({1, 2, a} : Finset ℕ), natSizeBias μ {k} = 0) ∧
      μ {s : ℕ | a < s} = 0 ∧ natSizeBias μ {s : ℕ | a < s} = 0 ∧
      ((natSizeBias μ).prod (μ.convolutionPower a)).real
        {p : ℕ × ℕ | a * (a + 1) < p.1 + p.2} = 0 := by
  have hcond :=
    finiteSupport_satisfiesOffspringCond μ {1, 2, a} hsupp (by simp; omega) (by linarith)
  have hmean : offspringMean μ = p₁ + 2 * p₂ + (a : ℝ) * (1 - p₁ - p₂) := by
    rw [finiteSupport_offspringMean μ {1, 2, a} hsupp, Finset.sum_insert (by simp; omega),
      Finset.sum_pair (by omega : 2 ≠ a), h1, h2, ha_mass]; ring
  have hsb1 : (natSizeBias μ).real {1} = p₁ / offspringMean μ := by
    rw [finiteSupport_natSizeBias_real_singleton μ {1, 2, a} hsupp 1]; simp [h1]
  have hsb2 : (natSizeBias μ).real {2} = 2 * p₂ / offspringMean μ := by
    rw [finiteSupport_natSizeBias_real_singleton μ {1, 2, a} hsupp 2]; simp [h2]
  have hsba : (natSizeBias μ).real {a} = (a : ℝ) * (1 - p₁ - p₂) / offspringMean μ := by
    rw [finiteSupport_natSizeBias_real_singleton μ {1, 2, a} hsupp a]; simp [ha_mass]
  have hsb_supp := finiteSupport_natSizeBias_off_support μ {1, 2, a} hsupp
  have hmax_μ : μ {s : ℕ | a < s} = 0 :=
    finiteSupport_Ioi_eq_zero μ {1, 2, a} hsupp fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
  have hmax_sb : natSizeBias μ {s : ℕ | a < s} = 0 :=
    finiteSupport_Ioi_eq_zero (natSizeBias μ) {1, 2, a} hsb_supp fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
  have := hcond.isProbabilityMeasure_natSizeBias
  exact ⟨hcond, hmean, hsb1, hsb2, hsba, hsb_supp, hmax_μ, hmax_sb,
    prod_Ioi_add_add_real (k := 0) hmax_sb (convolutionPower_Ioi_eq_zero μ hmax_μ a) (by nlinarith)⟩

private lemma threePoint_real_one_two {ν : Measure ℕ} [IsProbabilityMeasure ν] {a : ℕ}
    (ha : 5 ≤ a) (hν : ∀ k ∉ ({1, 2, a} : Finset ℕ), ν {k} = 0) :
    ν.real ({1, 2} : Set ℕ) = 1 - ν.real {a} := by
  have hcompl : ({1, 2} : Set ℕ) =ᵐ[ν] ({a} : Set ℕ)ᶜ := by
    filter_upwards [finiteSupport_ae_mem ν {1, 2, a} hν] with x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_compl_iff]
    exact ⟨by rintro (rfl | rfl) h <;> omega, fun hne ↦ by rcases hx with rfl | rfl | rfl <;> tauto⟩
  rw [measureReal_congr hcompl, probReal_compl_eq_one_sub (measurableSet_singleton a)]

private lemma threePoint_prod_gt_of_five_le {ν ρ : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {a c : ℕ}
    (ha : 5 ≤ a) (hc1 : 4 ≤ c) (hc2 : c ≤ a)
    (hν : ∀ k ∉ ({1, 2, a} : Finset ℕ), ν {k} = 0)
    (hρ : ∀ k ∉ ({1, 2, a} : Finset ℕ), ρ {k} = 0) :
    (ν.prod ρ).real {p : ℕ × ℕ | c < p.1 + p.2} =
      1 - (1 - ν.real {a}) * (1 - ρ.real {a}) := by
  have h1 := ae_prod_fst ν ρ (finiteSupport_ae_mem ν {1, 2, a} hν)
  have h2 := ae_prod_snd ν ρ (finiteSupport_ae_mem ρ {1, 2, a} hρ)
  have hset : {p : ℕ × ℕ | c < p.1 + p.2} =ᵐ[ν.prod ρ]
      (({1, 2} : Finset ℕ) ×ˢ ({1, 2} : Finset ℕ) : Set (ℕ × ℕ))ᶜ := by
    filter_upwards [h1, h2] with p hp1 hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    simp only [Set.mem_compl_iff, Set.mem_prod, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]; omega
  rw [measureReal_congr hset, probReal_compl_eq_one_sub MeasurableSet.of_discrete, Measure.real_def,
    Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
  simp [Finset.coe_insert, Finset.coe_singleton, threePoint_real_one_two ha hν,
    threePoint_real_one_two ha hρ]

private lemma threePoint_convTwo_eval_of_five_le {ν μ : Measure ℕ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {a : ℕ} (ha : 5 ≤ a)
    (hν : ∀ k ∉ ({1, 2, a} : Finset ℕ), ν {k} = 0)
    (hμ : ∀ k ∉ ({1, 2, a} : Finset ℕ), μ {k} = 0) :
    (ν.prod (μ.convolutionPower 2)).real {p : ℕ × ℕ | 6 < p.1 + p.2} =
      1 - (1 - ν.real {a}) * (1 - μ.real {a}) ^ 2 ∧
    (ν.prod (μ.convolutionPower 2)).real {p : ℕ × ℕ | p.1 + p.2 = 6} =
      ν.real {2} * (μ.real {2}) ^ 2 := by
  have hprod_map : ν.prod (μ.convolutionPower 2) =
      (ν.prod (μ.prod μ)).map (fun q : ℕ × ℕ × ℕ ↦ (q.1, q.2.1 + q.2.2)) := by
    change ν.prod (μ.convolutionPower 2) =
      (ν.prod (μ.prod μ)).map (Prod.map id fun p : ℕ × ℕ ↦ p.1 + p.2)
    rw [← Measure.map_prod_map ν (μ.prod μ) measurable_id measurable_add, Measure.map_id,
      Measure.convolutionPower_succ, Measure.convolutionPower_one, Measure.conv]
  have hmeas_map : Measurable (fun q : ℕ × ℕ × ℕ ↦ (q.1, q.2.1 + q.2.2)) :=
    measurable_fst.prodMk (measurable_add.comp measurable_snd)
  let T : Finset ℕ := {1, 2, a}
  have h1 := ae_prod_fst ν (μ.prod μ) (finiteSupport_ae_mem ν T hν)
  have h2 := ae_prod_snd ν (μ.prod μ) (ae_prod_fst μ μ (finiteSupport_ae_mem μ T hμ))
  have h3 := ae_prod_snd ν (μ.prod μ) (ae_prod_snd μ μ (finiteSupport_ae_mem μ T hμ))
  refine ⟨?_, ?_⟩
  · rw [hprod_map, Measure.real_def, Measure.map_apply hmeas_map MeasurableSet.of_discrete,
      ← Measure.real_def]
    let B : Set (ℕ × ℕ × ℕ) :=
      ({1, 2} : Finset ℕ) ×ˢ (({1, 2} : Finset ℕ) ×ˢ ({1, 2} : Finset ℕ) : Set (ℕ × ℕ))
    have hset : ((fun q : ℕ × ℕ × ℕ ↦ (q.1, q.2.1 + q.2.2)) ⁻¹' {p | 6 < p.1 + p.2}) =ᵐ[
        ν.prod (μ.prod μ)] Bᶜ := by
      filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hq1 hq2 hq3
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff, B, Set.mem_prod,
        Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [measureReal_congr hset, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
      Measure.real_def, Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
    simp only [Finset.coe_insert, Finset.coe_singleton, threePoint_real_one_two ha hν,
      threePoint_real_one_two ha hμ]; ring
  · rw [hprod_map, Measure.real_def, Measure.map_apply hmeas_map MeasurableSet.of_discrete,
      ← Measure.real_def]
    have hset : ((fun q : ℕ × ℕ × ℕ ↦ (q.1, q.2.1 + q.2.2)) ⁻¹' {p | p.1 + p.2 = 6}) =ᵐ[
        ν.prod (μ.prod μ)] ({(2, (2, 2))} : Set (ℕ × ℕ × ℕ)) := by
      filter_upwards [h1, h2, h3] with ⟨x, y, z⟩ hq1 hq2 hq3
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hq1 hq2 hq3
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
      exact ⟨fun heq ↦ ⟨by omega, by omega, by omega⟩, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
    have hsing : ({(2, (2, 2))} : Set (ℕ × ℕ × ℕ)) = ({2} : Set ℕ) ×ˢ ({2} ×ˢ {2}) := by
      ext ⟨x, y, z⟩; simp
    rw [measureReal_congr hset, hsing, Measure.real_def, Measure.prod_prod, Measure.prod_prod,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, sq]

private noncomputable def threePointNegNum (q qh : ℝ) : ℝ :=
  q ^ 3 + 2 * qh ^ 4 + 2 * q ^ 3 * qh + 8 * q ^ 2 * qh ^ 2 + 10 * q * qh ^ 3

/-- Exact limiting vertex-type densities for any probability offspring distribution on `{1, 2, a}`
with `5 ≤ a`, `μ.real {1} = q`, `μ.real {2} = qh > 0`, `q + qh < 1`, and
`μ.real {a} = 1 - q - qh`. -/
theorem example_1_5_b_densities {q qh : ℝ} {a : ℕ} (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hqh : 0 < qh) (hsum : q + qh < 1) (ha : 5 ≤ a)
    (h1 : μ.real {1} = q) (h2 : μ.real {2} = qh) (ha_mass : μ.real {a} = 1 - q - qh)
    (hsupp : ∀ k ∉ ({1, 2, a} : Finset ℕ), μ {k} = 0) :
    SatisfiesOffspringCond μ ∧
      offspringMean μ = q + 2 * qh + (a : ℝ) * (1 - q - qh) ∧
      vertexTypeDensity μ .pos = q + qh -
        (q ^ 3 + 2 * qh ^ 4 + q ^ 3 * qh + 4 * q ^ 2 * qh ^ 2 + 5 * q * qh ^ 3) /
          offspringMean μ ∧
      vertexTypeDensity μ .neutral =
        (q ^ 3 + 2 * qh ^ 4 + (a : ℝ) * (1 - q - qh) ^ (a + 2)) / offspringMean μ ∧
      vertexTypeDensity μ .neg = (1 - q - qh) +
        (q ^ 3 * qh + 4 * q ^ 2 * qh ^ 2 + 5 * q * qh ^ 3 -
          (a : ℝ) * (1 - q - qh) ^ (a + 2)) / offspringMean μ := by
  obtain ⟨hcond, hmean, hsb1, hsb2, hsba, hsb_supp, hmax_μ, hmax_sb, hka_pos⟩ :=
    threePoint_facts μ hqh hsum ha h1 h2 ha_mass hsupp
  have hm_pos : 0 < offspringMean μ := zero_lt_one.trans hcond.one_lt_offspringMean
  have := hcond.isProbabilityMeasure_natSizeBias
  have hk1 := prod_one_eval_of_zero_eq_zero (hsb_supp 0 (by simp; omega)) hcond.measure_zero
  have hk2 := threePoint_convTwo_eval_of_five_le ha hsb_supp hsupp
  have hka_neu : ((natSizeBias μ).prod (μ.convolutionPower a)).real
      {p : ℕ × ℕ | p.1 + p.2 = a * (a + 1)} =
      (a : ℝ) * (1 - q - qh) ^ (a + 1) / offspringMean μ := by
    rw [show a * (a + 1) = a + a * a by ring,
      prod_add_eq_top_real hmax_sb (convolutionPower_Ioi_eq_zero μ hmax_μ a),
      convolutionPower_real_mul_top_atom μ hmax_μ a, hsba, ha_mass]; ring
  have hfPos : vertexTypeDensity μ .pos = q + qh -
      (q ^ 3 + 2 * qh ^ 4 + q ^ 3 * qh + 4 * q ^ 2 * qh ^ 2 + 5 * q * qh ^ 3) /
        offspringMean μ := by
    rw [finiteSupport_vertexTypeDensity μ {1, 2, a} hsupp .pos,
      Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : 2 ≠ a),
      prod_measureReal_signType_nat _ 1 .pos, prod_measureReal_signType_nat _ 2 .pos,
      prod_measureReal_signType_nat _ a .pos, Measure.convolutionPower_one]
    simp only [Nat.reduceMul, Nat.reduceAdd, hk1.1, hk2.1, hka_pos, mul_zero, add_zero,
      h1, h2, ha_mass, hsb1, hsba]
    field_simp [hm_pos.ne']; rw [hmean]; ring
  have hfNeu : vertexTypeDensity μ .neutral =
      (q ^ 3 + 2 * qh ^ 4 + (a : ℝ) * (1 - q - qh) ^ (a + 2)) / offspringMean μ := by
    rw [finiteSupport_vertexTypeDensity μ {1, 2, a} hsupp .neutral,
      Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : 2 ≠ a),
      prod_measureReal_signType_nat _ 1 .neutral, prod_measureReal_signType_nat _ 2 .neutral,
      prod_measureReal_signType_nat _ a .neutral, Measure.convolutionPower_one]
    simp only [Nat.reduceMul, Nat.reduceAdd, hk1.2, hk2.2, hka_neu, h1, h2, ha_mass, hsb1, hsb2]
    ring
  have hsum1 := sum_vertexTypeDensity μ hcond; rw [sum_vertexType] at hsum1
  have hfNeg : vertexTypeDensity μ .neg = 1 - vertexTypeDensity μ .pos -
      vertexTypeDensity μ .neutral := by linarith
  rw [hfPos, hfNeu] at hfNeg
  exact ⟨hcond, hmean, hfPos, hfNeu, by rw [hfNeg]; ring⟩

/-- The repaired three-point numerator polynomial `q^3*qh + 4*q^2*qh^2 + 5*q*qh^3` differs from
the unadjusted polynomial `3*q^3*qh + 6*q^2*qh^2 + q*qh^3` whenever `0 < q`, `0 < qh`, and
`q ≠ qh` (for instance at `(q, qh, a) = (1/4, 1/8, 5)` on `threePointMeasure`). -/
theorem example_1_5_b_source_poly_ne :
    (∀ {q qh : ℝ}, 0 < q → 0 < qh → q ≠ qh →
      q ^ 3 * qh + 4 * q ^ 2 * qh ^ 2 + 5 * q * qh ^ 3 ≠
        3 * q ^ 3 * qh + 6 * q ^ 2 * qh ^ 2 + q * qh ^ 3) ∧
    let μ := threePointMeasure (1 / 4) (1 / 8) 5
    vertexTypeDensity μ .pos = 1367 / 3712 ∧
      vertexTypeDensity μ .pos ≠
        (1 / 4 + 1 / 8) - ((1 / 4) ^ 3 + 2 * (1 / 8) ^ 4 + 3 * (1 / 4) ^ 3 * (1 / 8) +
          6 * (1 / 4) ^ 2 * (1 / 8) ^ 2 + (1 / 4) * (1 / 8) ^ 3) / offspringMean μ := by
  refine ⟨?_, ?_⟩
  · intro q qh hq hqh hne heq
    have hfac : (q ^ 3 * qh + 4 * q ^ 2 * qh ^ 2 + 5 * q * qh ^ 3) -
        (3 * q ^ 3 * qh + 6 * q ^ 2 * qh ^ 2 + q * qh ^ 3) =
        -2 * q * qh * (q - qh) * (q + 2 * qh) := by ring
    have hne0 : -2 * q * qh * (q - qh) * (q + 2 * qh) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) hqh.ne') (sub_ne_zero.mpr hne))
        (by linarith)
    exact hne0 (by linarith [hfac, heq])
  · dsimp only
    have := isProbabilityMeasure_threePointMeasure (p₁ := 1 / 4) (p₂ := 1 / 8) (a := 5)
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨_, hmean, hfPos, _, _⟩ := example_1_5_b_densities (threePointMeasure (1 / 4) (1 / 8) 5)
      (q := 1 / 4) (qh := 1 / 8) (a := 5) (by norm_num) (by norm_num) (by omega)
      (threePointMeasure_real_one (by norm_num) (by omega))
      (threePointMeasure_real_two (by norm_num) (by omega))
      (threePointMeasure_real_atom (by norm_num) (by omega) (by omega))
      (fun k hk ↦ threePointMeasure_apply_eq_zero hk)
    have hm : offspringMean (threePointMeasure (1 / 4) (1 / 8) 5) = 29 / 8 := by
      rw [hmean]; norm_num
    rw [hfPos, hm]; constructor <;> norm_num

private lemma example_1_5_b_pos_sub_neg {q qh : ℝ} {a : ℕ} (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (hqh : 0 < qh) (hsum : q + qh < 1) (ha : 5 ≤ a)
    (h1 : μ.real {1} = q) (h2 : μ.real {2} = qh) (ha_mass : μ.real {a} = 1 - q - qh)
    (hsupp : ∀ k ∉ ({1, 2, a} : Finset ℕ), μ {k} = 0) :
    vertexTypeDensity μ .pos - vertexTypeDensity μ .neg =
      (2 * (q + qh) - 1) +
        ((a : ℝ) * (1 - q - qh) ^ (a + 2) - threePointNegNum q qh) / offspringMean μ := by
  obtain ⟨_, _, hfPos, _, hfNeg⟩ := example_1_5_b_densities μ hqh hsum ha h1 h2 ha_mass hsupp
  rw [hfPos, hfNeg]; dsimp only [threePointNegNum]; ring

/-- For `1 / 2 < q + qh < 1` (`0 < q`, `0 < qh`) and all sufficiently large `a`, any probability
distribution on `{1, 2, a}` with masses `q, qh, 1 - q - qh` produces an almost surely strictly
significant infinite Galton–Watson tree. -/
theorem example_1_5_b_strict_of_gt {q qh : ℝ} (hq : 0 < q) (hqh : 0 < qh)
    (hgt : 1 / 2 < q + qh) (hlt : q + qh < 1) :
    ∃ A : ℕ, 5 ≤ A ∧ ∀ a ≥ A, ∀ (μ : Measure ℕ) [IsProbabilityMeasure μ],
      μ.real {1} = q → μ.real {2} = qh → μ.real {a} = 1 - q - qh →
      (∀ k ∉ ({1, 2, a} : Finset ℕ), μ {k} = 0) →
      ∀ᵐ ω ∂gwTreeMeasure μ, IsInfiniteTreeStrictlySignificant ω := by
  have hP_pos : 0 < threePointNegNum q qh := by dsimp only [threePointNegNum]; positivity
  have h2_pos : 0 < 2 * (q + qh) - 1 := by linarith
  have hpa_pos : 0 < 1 - q - qh := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (threePointNegNum q qh / ((1 - q - qh) * (2 * (q + qh) - 1)))
  refine ⟨max N 5, le_max_right N 5, fun a ha μ _ h1 h2 ha_mass hsupp ↦ ?_⟩
  have ha5 : 5 ≤ a := (le_max_right N 5).trans ha
  obtain ⟨hcond, hmean, _, _, _⟩ := example_1_5_b_densities μ hqh hlt ha5 h1 h2 ha_mass hsupp
  have hm_pos : 0 < offspringMean μ := zero_lt_one.trans hcond.one_lt_offspringMean
  have hm_gt : (a : ℝ) * (1 - q - qh) < offspringMean μ := by rw [hmean]; linarith
  have hP_lt : threePointNegNum q qh / offspringMean μ < 2 * (q + qh) - 1 := by
    rw [div_lt_iff₀ hm_pos]
    have h1' := hN.trans_le (Nat.cast_le.mpr ((le_max_left N 5).trans ha))
    rw [div_lt_iff₀ (mul_pos hpa_pos h2_pos)] at h1'; nlinarith
  have hnonneg : 0 ≤ (a : ℝ) * (1 - q - qh) ^ (a + 2) / offspringMean μ := by positivity
  exact ae_strict_of_density_gt hcond
    (by rw [example_1_5_b_pos_sub_neg μ hqh hlt ha5 h1 h2 ha_mass hsupp, sub_div]; linarith)

/-- For `q + qh < 1 / 2` (`0 < q`, `0 < qh`) and all sufficiently large `a`, any probability
distribution on `{1, 2, a}` with masses `q, qh, 1 - q - qh` produces an almost surely
insignificant infinite Galton–Watson tree. -/
theorem example_1_5_b_insig_of_lt {q qh : ℝ} (hq : 0 < q) (hqh : 0 < qh)
    (hlt : q + qh < 1 / 2) :
    ∃ A : ℕ, 5 ≤ A ∧ ∀ a ≥ A, ∀ (μ : Measure ℕ) [IsProbabilityMeasure μ],
      μ.real {1} = q → μ.real {2} = qh → μ.real {a} = 1 - q - qh →
      (∀ k ∉ ({1, 2, a} : Finset ℕ), μ {k} = 0) →
      ∀ᵐ ω ∂gwTreeMeasure μ, ¬ IsInfiniteTreeSignificant ω := by
  have hsum_lt1 : q + qh < 1 := by linarith
  have h12 : 0 < 1 - 2 * (q + qh) := by linarith
  have hpa0 : 0 ≤ 1 - q - qh := by linarith
  have hpa1 : 1 - q - qh < 1 := by linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hpa0 hpa1).eventually (gt_mem_nhds h12))
  refine ⟨max N 5, le_max_right N 5, fun a ha μ _ h1 h2 ha_mass hsupp ↦ ?_⟩
  have ha5 : 5 ≤ a := (le_max_right N 5).trans ha
  obtain ⟨hcond, hmean, _, _, _⟩ :=
    example_1_5_b_densities μ hqh hsum_lt1 ha5 h1 h2 ha_mass hsupp
  have hm_pos : 0 < offspringMean μ := zero_lt_one.trans hcond.one_lt_offspringMean
  have hP_pos : 0 < threePointNegNum q qh := by dsimp only [threePointNegNum]; positivity
  have hbound := mul_pow_add_two_div_le hpa0 hpa1.le hm_pos (by rw [hmean]; linarith)
  have hP_div : 0 < threePointNegNum q qh / offspringMean μ := div_pos hP_pos hm_pos
  exact ae_insig_of_density_lt hcond (by
    rw [example_1_5_b_pos_sub_neg μ hqh hsum_lt1 ha5 h1 h2 ha_mass hsupp, sub_div]
    linarith [hN a ((le_max_left N 5).trans ha)])

private lemma nat_lt_thirteen_mul_two_pow_sub_five {a : ℕ} (ha : 5 ≤ a) :
    a < 13 * 2 ^ (a - 5) := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc k + 1 < 2 * (13 * 2 ^ (k - 5)) := by omega
      _ = 13 * (2 * 2 ^ (k - 5)) := by ring
      _ = 13 * 2 ^ (k + 1 - 5) := by rw [← pow_succ', show k - 5 + 1 = k + 1 - 5 by omega]

/-- At `q = 1 / 4` and `qh = 1 / 4`, for every `a ≥ 5`, any probability distribution on
`{1, 2, a}` with masses `1 / 4, 1 / 4, 1 / 2` satisfies `f^+ < f^-` and produces an almost surely
insignificant infinite Galton–Watson tree; at `a = 5` the exact densities are `f^+ = 25 / 52`,
`f^0 = 1 / 52`, and `f^- = 1 / 2`. -/
theorem example_1_5_b_endpoint_erratum_quarter {a : ℕ} (ha : 5 ≤ a) (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (h1 : μ.real {1} = 1 / 4) (h2 : μ.real {2} = 1 / 4)
    (ha_mass : μ.real {a} = 1 / 2) (hsupp : ∀ k ∉ ({1, 2, a} : Finset ℕ), μ {k} = 0) :
    vertexTypeDensity μ .pos - vertexTypeDensity μ .neg < 0 ∧
      (∀ᵐ ω ∂gwTreeMeasure μ, ¬ IsInfiniteTreeSignificant ω) ∧
      (a = 5 → vertexTypeDensity μ .pos = 25 / 52 ∧
        vertexTypeDensity μ .neutral = 1 / 52 ∧ vertexTypeDensity μ .neg = 1 / 2) := by
  obtain ⟨hcond, hmean, hfPos, hfNeu, hfNeg⟩ :=
    example_1_5_b_densities μ (q := 1 / 4) (qh := 1 / 4) (a := a)
      (by norm_num) (by norm_num) ha h1 h2 (by norm_num [ha_mass]) hsupp
  have hm_pos : 0 < offspringMean μ := zero_lt_one.trans hcond.one_lt_offspringMean
  have hpow_lt : (a : ℝ) * (1 / 2 : ℝ) ^ (a + 2) < 13 / 128 := by
    have hnat : (a : ℝ) < 13 * (2 : ℝ) ^ (a - 5) := by
      exact_mod_cast nat_lt_thirteen_mul_two_pow_sub_five ha
    calc (a : ℝ) * (1 / 2 : ℝ) ^ (a + 2)
        < 13 * (2 : ℝ) ^ (a - 5) * (1 / 2 : ℝ) ^ (a + 2) :=
          mul_lt_mul_of_pos_right hnat (by positivity)
      _ = 13 / 128 := by
          rw [show a + 2 = (a - 5) + 7 by omega, pow_add, mul_assoc,
            ← mul_assoc ((2 : ℝ) ^ (a - 5)), ← mul_pow]; norm_num
  have hdiff : vertexTypeDensity μ .pos - vertexTypeDensity μ .neg < 0 := by
    rw [example_1_5_b_pos_sub_neg μ (by norm_num) (by norm_num) ha h1 h2
      (by norm_num [ha_mass]) hsupp, show threePointNegNum (1 / 4) (1 / 4) = 13 / 128 by
      dsimp only [threePointNegNum]; norm_num]
    have hdiv : ((a : ℝ) * (1 - 1 / 4 - 1 / 4) ^ (a + 2) - 13 / 128) / offspringMean μ < 0 :=
      div_neg_of_neg_of_pos (by norm_num at hpow_lt ⊢; linarith) hm_pos
    linarith
  refine ⟨hdiff, ae_insig_of_density_lt hcond hdiff, ?_⟩
  rintro rfl; have hm5 : offspringMean μ = 13 / 4 := by rw [hmean]; norm_num
  rw [hfPos, hfNeu, hfNeg, hm5]; exact ⟨by norm_num, by norm_num, by norm_num⟩

private lemma nat_sq_le_two_pow {a : ℕ} (ha : 4 ≤ a) : a ^ 2 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ 2 * k ^ 2 := by omega
      _ ≤ 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by rw [← pow_succ']

/-- For any positive weights `q, qh` satisfying `q + qh = 1 / 2` and all sufficiently large `a`,
any probability distribution on `{1, 2, a}` with masses `q, qh, 1 - q - qh` satisfies `f^+ < f^-`
and produces an almost surely insignificant infinite Galton–Watson tree. -/
theorem example_1_5_b_endpoint_erratum {q qh : ℝ} (hq : 0 < q) (hqh : 0 < qh)
    (hsum : q + qh = 1 / 2) :
    ∃ A : ℕ, 5 ≤ A ∧ ∀ a ≥ A, ∀ (μ : Measure ℕ) [IsProbabilityMeasure μ],
      μ.real {1} = q → μ.real {2} = qh → μ.real {a} = 1 - q - qh →
      (∀ k ∉ ({1, 2, a} : Finset ℕ), μ {k} = 0) →
      vertexTypeDensity μ .pos - vertexTypeDensity μ .neg < 0 ∧
        ∀ᵐ ω ∂gwTreeMeasure μ, ¬ IsInfiniteTreeSignificant ω := by
  have hP_pos : 0 < threePointNegNum q qh := by dsimp only [threePointNegNum]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (4 * threePointNegNum q qh))
  refine ⟨max N 5, le_max_right N 5, fun a ha μ _ h1 h2 ha_mass hsupp ↦ ?_⟩
  have ha5 : 5 ≤ a := (le_max_right N 5).trans ha
  have hsum_lt : q + qh < 1 := by linarith
  obtain ⟨hcond, _, _, _, _⟩ := example_1_5_b_densities μ hqh hsum_lt ha5 h1 h2 ha_mass hsupp
  have hm_pos : 0 < offspringMean μ := zero_lt_one.trans hcond.one_lt_offspringMean
  have hsq : (a : ℝ) ^ 2 ≤ (2 : ℝ) ^ a := by exact_mod_cast nat_sq_le_two_pow (by omega)
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hpow_le : (a : ℝ) * ((a : ℝ) * (1 - q - qh) ^ (a + 2)) ≤ 1 / 4 := by
    rw [show (1 - q - qh : ℝ) = 1 / 2 by linarith,
      show (a : ℝ) * ((a : ℝ) * (1 / 2 : ℝ) ^ (a + 2)) = (a : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (a + 2)
        by ring]
    calc (a : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (a + 2)
        ≤ (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (a + 2) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = 1 / 4 := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
  have hlt1 : 1 / 4 < (a : ℝ) * threePointNegNum q qh := by
    have h1' := hN.trans_le (Nat.cast_le.mpr ((le_max_left N 5).trans ha))
    rw [div_lt_iff₀ (by positivity)] at h1'; linarith
  have hpow_lt : (a : ℝ) * (1 - q - qh) ^ (a + 2) < threePointNegNum q qh :=
    lt_of_mul_lt_mul_left (hpow_le.trans_lt hlt1) ha_pos.le
  have hdiff : vertexTypeDensity μ .pos - vertexTypeDensity μ .neg < 0 := by
    rw [example_1_5_b_pos_sub_neg μ hqh hsum_lt ha5 h1 h2 ha_mass hsupp,
      show 2 * (q + qh) - 1 = 0 by linarith, zero_add]
    exact div_neg_of_neg_of_pos (by linarith) hm_pos
  exact ⟨hdiff, ae_insig_of_density_lt hcond hdiff⟩

end Example15

/-! ### 4. Edge-type correlations for two-point and three-point trees -/

section Example110

private lemma convPower_add_gt_mul_succ_eq_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {a tk : ℕ} (hmax : μ {s : ℕ | a < s} = 0) (htk : tk ≤ a) :
    (μ.convolutionPower a).real {s : ℕ | a * (a + 1) < tk + s} = 0 := by
  have hsub : {s : ℕ | a * (a + 1) < tk + s} ⊆ {s : ℕ | a * a < s} := fun s hs ↦ by
    simp only [Set.mem_ofPred_eq] at hs ⊢; nlinarith
  rw [Measure.real_def, measure_mono_null hsub (convolutionPower_Ioi_eq_zero μ hmax a),
    ENNReal.toReal_zero]

/-- Exact limiting positive edge correlation, parent positive density, and vertex positive density
for any probability offspring distribution on `{1, a}` with `2 ≤ a`, `μ.real {1} = p₁ < 1`,
and `μ.real {a} = 1 - p₁`. -/
theorem example_1_10_a_formulas {p₁ : ℝ} {a : ℕ} (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hp1_lt : p₁ < 1) (ha : 2 ≤ a) (h1 : μ.real {1} = p₁) (ha_mass : μ.real {a} = 1 - p₁)
    (hsupp : ∀ k ∉ ({1, a} : Finset ℕ), μ {k} = 0) :
    SatisfiesOffspringCond μ ∧ offspringMean μ = p₁ + (a : ℝ) * (1 - p₁) ∧
      edgeTypeCorrelation μ .pos .pos =
        (p₁ / offspringMean μ) * p₁ * (((a : ℝ) * (1 - p₁) / offspringMean μ) * (1 - p₁)) ∧
      parentTypeDensity μ .pos = (p₁ / offspringMean μ) * (1 - (p₁ / offspringMean μ) * p₁) ∧
      vertexTypeDensity μ .pos = p₁ * (1 - (p₁ / offspringMean μ) * p₁) := by
  obtain ⟨hcond, hmean, hsb1, hsba, hsb_supp, hmax_μ, hmax_sb, hka_pos⟩ :=
    twoPoint_facts μ hp1_lt ha h1 ha_mass hsupp
  obtain ⟨_, _, hv_dens, _, _⟩ :=
    example_1_5_a_densities μ hp1_lt ha h1 ha_mass hsupp
  have := hcond.isProbabilityMeasure_natSizeBias
  have hk1 := prod_one_eval_of_zero_eq_zero (hsb_supp 0 (by simp; omega)) hcond.measure_zero
  have hv : vertexTypeDensity μ .pos = p₁ * (1 - (p₁ / offspringMean μ) * p₁) := by
    rw [hv_dens]; ring
  have hp : parentTypeDensity μ .pos =
      (p₁ / offspringMean μ) * (1 - (p₁ / offspringMean μ) * p₁) := by
    rw [finiteSupport_parentTypeDensity μ {1, a} hsupp .pos, Finset.sum_pair (by omega : 1 ≠ a),
      prod_measureReal_signType_nat _ 1 .pos, prod_measureReal_signType_nat _ a .pos,
      Measure.convolutionPower_one]
    simp only [Nat.reduceMul, Nat.reduceAdd, hk1.1, hka_pos, mul_zero, add_zero, h1, hsb1]
  have he11_l : ((natSizeBias μ).prod (μ.convolutionPower 0)).real
      {p : ℕ × ℕ | 2 < p.1 + p.2 + 1} = (a : ℝ) * (1 - p₁) / offspringMean μ := by
    rw [show {p : ℕ × ℕ | 2 < p.1 + p.2 + 1} = {p : ℕ × ℕ | p.1 + p.2 ∈ {x : ℕ | 1 < x}}
        by ext p; simp; omega,
      prod_convZero_add_real, finiteSupport_measureReal_eq_sum (natSizeBias μ) {1, a} hsb_supp,
      Finset.sum_pair (by omega : 1 ≠ a)]
    simp [Set.mem_ofPred_eq, show 1 < a by omega, hsba]
  have he11_r : (μ.convolutionPower 1).real {s : ℕ | 2 < 1 + s} = 1 - p₁ := by
    rw [Measure.convolutionPower_one, finiteSupport_measureReal_eq_sum μ {1, a} hsupp,
      Finset.sum_pair (by omega : 1 ≠ a)]
    simp [Set.mem_ofPred_eq, show 2 < 1 + a by omega, ha_mass]
  have he_a1_l : ((natSizeBias μ).prod (μ.convolutionPower (a - 1))).real
      {p : ℕ × ℕ | a * (a + 1) < p.1 + p.2 + 1} = 0 :=
    prod_Ioi_add_add_real hmax_sb (convolutionPower_Ioi_eq_zero μ hmax_μ (a - 1))
      (by zify [show 1 ≤ a by omega]; nlinarith)
  have he : edgeTypeCorrelation μ .pos .pos =
      (p₁ / offspringMean μ) * p₁ * (((a : ℝ) * (1 - p₁) / offspringMean μ) * (1 - p₁)) := by
    rw [finiteSupport_edgeTypeCorrelation μ {1, a} hsupp .pos .pos,
      Finset.sum_pair (by omega : 1 ≠ a), Finset.sum_pair (by omega : 1 ≠ a),
      Finset.sum_pair (by omega : 1 ≠ a)]
    simp_rw [prod_measureReal_signType_add_pos, measureReal_signType_nat_pos]
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.sub_self, he11_l, he11_r,
      convPower_add_gt_mul_succ_eq_zero μ hmax_μ (show 1 ≤ a by omega), he_a1_l,
      convPower_add_gt_mul_succ_eq_zero μ hmax_μ le_rfl, mul_zero, zero_mul, add_zero, h1, hsb1]
    ring
  exact ⟨hcond, hmean, he, hp, hv⟩

/-- For any probability offspring distribution on `{1, a}` with `2 ≤ a`, `μ.real {1} = p₁ ∈ (0, 1)`,
and `μ.real {a} = 1 - p₁`, positive vertices are strictly negatively correlated:
`edgeTypeCorrelation μ .pos .pos < parentTypeDensity μ .pos * vertexTypeDensity μ .pos`. -/
theorem example_1_10_a {p₁ : ℝ} {a : ℕ} (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hp1 : 0 < p₁) (hp1_lt : p₁ < 1) (ha : 2 ≤ a)
    (h1 : μ.real {1} = p₁) (ha_mass : μ.real {a} = 1 - p₁)
    (hsupp : ∀ k ∉ ({1, a} : Finset ℕ), μ {k} = 0) :
    edgeTypeCorrelation μ .pos .pos < parentTypeDensity μ .pos * vertexTypeDensity μ .pos := by
  obtain ⟨hcond, hmean, he, hp, hv⟩ :=
    example_1_10_a_formulas μ hp1_lt ha h1 ha_mass hsupp
  have hm_pos : 0 < offspringMean μ := zero_lt_one.trans hcond.one_lt_offspringMean
  let x : ℝ := (a : ℝ) * (1 - p₁) / offspringMean μ
  let y : ℝ := 1 - p₁
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by dsimp only [x]; rw [div_lt_one hm_pos, hmean]; linarith
  have hy0 : 0 < y := by linarith
  have hy1 : y < 1 := by linarith
  have h1_eq : 1 - (p₁ / offspringMean μ) * p₁ = x + y - x * y := by
    dsimp only [x, y]; rw [hmean]
    field_simp [show p₁ + (a : ℝ) * (1 - p₁) ≠ 0 by linarith [hmean, hm_pos]]; ring
  have hineq : x * y < (x + y - x * y) ^ 2 := by
    have hdiff : (x + y - x * y) ^ 2 - x * y =
        x ^ 2 * (1 - y) ^ 2 + y * (x * (1 - y) + y * (1 - x)) := by ring
    have h1y : 0 < 1 - y := by linarith
    have h1x : 0 < 1 - x := by linarith
    have hpos : 0 < x ^ 2 * (1 - y) ^ 2 + y * (x * (1 - y) + y * (1 - x)) := by positivity
    linarith
  have hc : 0 < (p₁ / offspringMean μ) * p₁ := by positivity
  calc edgeTypeCorrelation μ .pos .pos
      = (p₁ / offspringMean μ) * p₁ * (x * y) := he
    _ < (p₁ / offspringMean μ) * p₁ * (x + y - x * y) ^ 2 := mul_lt_mul_of_pos_left hineq hc
    _ = parentTypeDensity μ .pos * vertexTypeDensity μ .pos := by rw [hp, hv, h1_eq]; ring

/-- Exact limiting positive edge correlation, parent positive density, and vertex positive density
for any probability offspring distribution on `{1, 2, a}` with `5 ≤ a`, `μ.real {1} = p₁`,
`μ.real {2} = p₂`, `0 < p₂ < 1 - p₁`, and `μ.real {a} = 1 - p₁ - p₂`. -/
theorem example_1_10_b_formulas {p₁ p₂ : ℝ} {a : ℕ} (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hp2_pos : 0 < p₂) (hp2_lt : p₂ < 1 - p₁)
    (ha : 5 ≤ a) (h1 : μ.real {1} = p₁) (h2 : μ.real {2} = p₂)
    (ha_mass : μ.real {a} = 1 - p₁ - p₂) (hsupp : ∀ k ∉ ({1, 2, a} : Finset ℕ), μ {k} = 0) :
    let m := offspringMean μ
    let p_a := 1 - p₁ - p₂
    let tp₁ := p₁ / m
    let tp₂ := 2 * p₂ / m
    let tp_a := (a : ℝ) * p_a / m
    SatisfiesOffspringCond μ ∧ m = p₁ + 2 * p₂ + (a : ℝ) * p_a ∧
      edgeTypeCorrelation μ .pos .pos =
        tp₁ * p₁ * (1 - tp₁) * (1 - p₁) + tp₁ * p₂ * (1 - (1 - p_a) ^ 2) +
        tp₂ * p₁ * (1 - (1 - tp_a) * (1 - p_a)) +
        tp₂ * p₂ * (1 - (1 - tp_a) * (1 - p_a)) * (1 - (1 - p_a) ^ 2) ∧
      parentTypeDensity μ .pos =
        tp₁ * (1 - tp₁ * p₁) + tp₂ * (1 - (1 - tp_a) * (1 - p_a) ^ 2) ∧
      vertexTypeDensity μ .pos =
        p₁ * (1 - tp₁ * p₁) + p₂ * (1 - (1 - tp_a) * (1 - p_a) ^ 2) := by
  dsimp only
  have hsum : p₁ + p₂ < 1 := by linarith
  obtain ⟨hcond, hmean, hsb1, hsb2, hsba, hsb_supp, hmax_μ, hmax_sb, hka_pos⟩ :=
    threePoint_facts μ hp2_pos hsum ha h1 h2 ha_mass hsupp
  obtain ⟨_, _, hv_dens, _, _⟩ := example_1_5_b_densities μ hp2_pos hsum ha h1 h2 ha_mass hsupp
  have hm_pos : 0 < offspringMean μ := zero_lt_one.trans hcond.one_lt_offspringMean
  have := hcond.isProbabilityMeasure_natSizeBias
  have hk1 := prod_one_eval_of_zero_eq_zero (hsb_supp 0 (by simp; omega)) hcond.measure_zero
  have hk2 := threePoint_convTwo_eval_of_five_le ha hsb_supp hsupp
  have hv : vertexTypeDensity μ .pos = p₁ * (1 - (p₁ / offspringMean μ) * p₁) +
      p₂ * (1 - (1 - (a : ℝ) * (1 - p₁ - p₂) / offspringMean μ) * (1 - (1 - p₁ - p₂)) ^ 2) := by
    rw [hv_dens]; field_simp [hm_pos.ne']; rw [hmean]; ring
  have hp : parentTypeDensity μ .pos = (p₁ / offspringMean μ) * (1 - (p₁ / offspringMean μ) * p₁) +
      (2 * p₂ / offspringMean μ) *
        (1 - (1 - (a : ℝ) * (1 - p₁ - p₂) / offspringMean μ) * (1 - (1 - p₁ - p₂)) ^ 2) := by
    rw [finiteSupport_parentTypeDensity μ {1, 2, a} hsupp .pos,
      Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : 2 ≠ a),
      prod_measureReal_signType_nat _ 1 .pos, prod_measureReal_signType_nat _ 2 .pos,
      prod_measureReal_signType_nat _ a .pos, Measure.convolutionPower_one]
    simp only [Nat.reduceMul, Nat.reduceAdd, hk1.1, hk2.1, hka_pos, mul_zero, add_zero,
      h1, ha_mass, hsb1, hsb2, hsba]
  have he11_l : ((natSizeBias μ).prod (μ.convolutionPower 0)).real
      {p : ℕ × ℕ | 2 < p.1 + p.2 + 1} = 1 - p₁ / offspringMean μ := by
    rw [show {p : ℕ × ℕ | 2 < p.1 + p.2 + 1} = {p : ℕ × ℕ | p.1 + p.2 ∈ {x : ℕ | 1 < x}}
        by ext p; simp; omega,
      prod_convZero_add_real, finiteSupport_measureReal_eq_sum (natSizeBias μ) {1, 2, a}
      hsb_supp, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : 2 ≠ a)]
    simp only [Set.mem_ofPred_eq, show ¬ 1 < 1 by omega, ↓reduceIte, show 1 < 2 by omega,
      show 1 < a by omega, zero_add, hsb2, hsba]
    field_simp [hm_pos.ne']; rw [hmean]; ring
  have he11_r : (μ.convolutionPower 1).real {s : ℕ | 2 < 1 + s} = 1 - p₁ := by
    rw [Measure.convolutionPower_one, finiteSupport_measureReal_eq_sum μ {1, 2, a} hsupp,
      Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : 2 ≠ a)]
    simp only [Set.mem_ofPred_eq, show ¬ 2 < 1 + 1 by omega, ↓reduceIte,
      show 2 < 1 + 2 by omega, show 2 < 1 + a by omega, zero_add, h2, ha_mass]; ring
  have he12_l : ((natSizeBias μ).prod (μ.convolutionPower 0)).real
      {p : ℕ × ℕ | 2 < p.1 + p.2 + 2} = 1 := by
    rw [show {p : ℕ × ℕ | 2 < p.1 + p.2 + 2} = {p : ℕ × ℕ | p.1 + p.2 ∈ {x : ℕ | 0 < x}}
        by ext p; simp,
      prod_convZero_add_real, finiteSupport_measureReal_eq_sum (natSizeBias μ) {1, 2, a}
      hsb_supp, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : 2 ≠ a)]
    simp only [Set.mem_ofPred_eq, show 0 < 1 by omega, ↓reduceIte, show 0 < 2 by omega,
      show 0 < a by omega, hsb1, hsb2, hsba]
    field_simp [hm_pos.ne']; rw [hmean]; ring
  have hconv2_gt : ∀ c : ℕ, 4 ≤ c → c ≤ a →
      (μ.convolutionPower 2).real {s : ℕ | c < s} =
        1 - (1 - (1 - p₁ - p₂)) ^ 2 := fun c hc1 hc2 ↦ by
    have hconv : (μ.convolutionPower 2).real {s : ℕ | c < s} =
        (μ.prod μ).real {p : ℕ × ℕ | c < p.1 + p.2} := by
      rw [Measure.convolutionPower_succ, Measure.convolutionPower_one, Measure.conv,
        Measure.real_def, Measure.real_def,
        Measure.map_apply measurable_add MeasurableSet.of_discrete]; rfl
    rw [hconv, threePoint_prod_gt_of_five_le ha hc1 hc2 hsupp hsupp, ha_mass, sq]
  have hsb1_gt : ∀ c : ℕ, 4 ≤ c → c ≤ a →
      ((natSizeBias μ).prod (μ.convolutionPower 1)).real {p : ℕ × ℕ | c < p.1 + p.2} =
        1 - (1 - (a : ℝ) * (1 - p₁ - p₂) / offspringMean μ) *
          (1 - (1 - p₁ - p₂)) := fun c hc1 hc2 ↦ by
    rw [Measure.convolutionPower_one,
      threePoint_prod_gt_of_five_le ha hc1 hc2 hsb_supp hsupp, hsba, ha_mass]
  have he21_r : (μ.convolutionPower 1).real {s : ℕ | 2 < 2 + s} = 1 := by
    rw [Measure.convolutionPower_one, finiteSupport_measureReal_eq_sum μ {1, 2, a} hsupp,
      Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : 2 ≠ a)]
    simp [Set.mem_ofPred_eq, show 0 < a by omega, h1, h2, ha_mass]
  have he_a_l : ∀ j ≤ 2, ((natSizeBias μ).prod (μ.convolutionPower (a - 1))).real
      {p : ℕ × ℕ | a * (a + 1) < p.1 + p.2 + j} = 0 := fun j hj ↦
    prod_Ioi_add_add_real hmax_sb (convolutionPower_Ioi_eq_zero μ hmax_μ (a - 1))
      (by zify [show 1 ≤ a by omega]; nlinarith)
  have he : edgeTypeCorrelation μ .pos .pos =
      (p₁ / offspringMean μ) * p₁ * (1 - p₁ / offspringMean μ) * (1 - p₁) +
      (p₁ / offspringMean μ) * p₂ * (1 - (1 - (1 - p₁ - p₂)) ^ 2) +
      (2 * p₂ / offspringMean μ) * p₁ *
        (1 - (1 - (a : ℝ) * (1 - p₁ - p₂) / offspringMean μ) * (1 - (1 - p₁ - p₂))) +
      (2 * p₂ / offspringMean μ) * p₂ *
        (1 - (1 - (a : ℝ) * (1 - p₁ - p₂) / offspringMean μ) * (1 - (1 - p₁ - p₂))) *
        (1 - (1 - (1 - p₁ - p₂)) ^ 2) := by
    rw [finiteSupport_edgeTypeCorrelation μ {1, 2, a} hsupp .pos .pos,
      Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega : 2 ≠ a)]
    simp_rw [Finset.sum_insert (by simp; omega : (1 : ℕ) ∉ ({2, a} : Finset ℕ)),
      Finset.sum_pair (by omega : 2 ≠ a),
      prod_measureReal_signType_add_pos, measureReal_signType_nat_pos]
    rw [show {s : ℕ | 2 * (2 + 1) < 1 + s} = {s : ℕ | 5 < s} by ext s; simp; omega,
      show {s : ℕ | 2 * (2 + 1) < 2 + s} = {s : ℕ | 4 < s} by ext s; simp; omega,
      show {p : ℕ × ℕ | 2 * (2 + 1) < p.1 + p.2 + 1} = {p : ℕ × ℕ | 5 < p.1 + p.2}
        by ext p; simp; omega,
      show {p : ℕ × ℕ | 2 * (2 + 1) < p.1 + p.2 + 2} = {p : ℕ × ℕ | 4 < p.1 + p.2}
        by ext p; simp; omega]
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl,
      he11_l, he11_r, he12_l, hconv2_gt 5 (by omega) ha, hconv2_gt 4 (by omega) (by omega),
      convPower_add_gt_mul_succ_eq_zero μ hmax_μ (show 1 ≤ a by omega),
      hsb1_gt 5 (by omega) ha, hsb1_gt 4 (by omega) (by omega), he21_r,
      convPower_add_gt_mul_succ_eq_zero μ hmax_μ (show 2 ≤ a by omega),
      he_a_l 1 (by omega), he_a_l 2 (by omega),
      convPower_add_gt_mul_succ_eq_zero μ hmax_μ le_rfl,
      mul_zero, zero_mul, add_zero, mul_one, h1, h2, hsb1, hsb2]; ring
  exact ⟨hcond, hmean, he, hp, hv⟩

private noncomputable def bCrossC1 (vp dv x y : ℝ) : ℝ :=
  12 * vp ^ 4 * x ^ 3 + 100 * vp ^ 4 * x ^ 2 * y + 78 * vp ^ 4 * x * y ^ 2 +
    14 * vp ^ 4 * y ^ 3 + 80 * vp ^ 3 * dv * x ^ 3 + 560 * vp ^ 3 * dv * x ^ 2 * y +
    362 * vp ^ 3 * dv * x * y ^ 2 + 50 * vp ^ 3 * dv * y ^ 3 +
    156 * vp ^ 2 * dv ^ 2 * x ^ 3 + 1044 * vp ^ 2 * dv ^ 2 * x ^ 2 * y +
    492 * vp ^ 2 * dv ^ 2 * x * y ^ 2 + 36 * vp ^ 2 * dv ^ 2 * y ^ 3 +
    120 * vp * dv ^ 3 * x ^ 3 + 808 * vp * dv ^ 3 * x ^ 2 * y +
    208 * vp * dv ^ 3 * x * y ^ 2 + 32 * dv ^ 4 * x ^ 3 + 224 * dv ^ 4 * x ^ 2 * y

private noncomputable def bCrossC0 (vp dv x y : ℝ) : ℝ :=
  96 * vp ^ 4 * x ^ 3 + 309 * vp ^ 4 * x ^ 2 * y + 174 * vp ^ 4 * x * y ^ 2 +
    15 * vp ^ 4 * y ^ 3 + 652 * vp ^ 3 * dv * x ^ 3 + 1942 * vp ^ 3 * dv * x ^ 2 * y +
    1010 * vp ^ 3 * dv * x * y ^ 2 + 98 * vp ^ 3 * dv * y ^ 3 +
    1316 * vp ^ 2 * dv ^ 2 * x ^ 3 + 3684 * vp ^ 2 * dv ^ 2 * x ^ 2 * y +
    1476 * vp ^ 2 * dv ^ 2 * x * y ^ 2 + 80 * vp ^ 2 * dv ^ 2 * y ^ 3 +
    1048 * vp * dv ^ 3 * x ^ 3 + 2768 * vp * dv ^ 3 * x ^ 2 * y +
    640 * vp * dv ^ 3 * x * y ^ 2 + 288 * dv ^ 4 * x ^ 3 + 720 * dv ^ 4 * x ^ 2 * y

private lemma example_1_10_b_cross_pos {p₁ p₂ A : ℝ}
    (hp1_pos : 0 < p₁) (hp1_lt : p₁ < 1 / 2) (hp2_pos : 0 < p₂) (hp2_lt : p₂ < 1 - p₁)
    (hA : 5 ≤ A) :
    let p_a := 1 - p₁ - p₂; let m := p₁ + 2 * p₂ + A * p_a
    (p₁ / m * p₂ + 2 * p₂ / m * p₁) * (1 - p₁ / m * p₁) *
        (1 - (1 - A * p_a / m) * (1 - p_a) ^ 2) >
      p₁ / m * p₂ * (1 - (1 - p_a) ^ 2) +
        2 * p₂ / m * p₁ * (1 - (1 - A * p_a / m) * (1 - p_a)) := by
  dsimp only
  let p_a := 1 - p₁ - p₂; let m := p₁ + 2 * p₂ + A * p_a; let t := A - 5
  let vp := 2 * p₁; let dv := 1 - 2 * p₁; let up := p₂ / (1 - p₁); let du := p_a / (1 - p₁)
  let c₂ := (p₁ + p₂) ^ 2 * p_a
  let c₁ := bCrossC1 vp dv up du / 16; let c₀ := bCrossC0 vp dv up du / 16
  let lhs := (p₁ / m * p₂ + 2 * p₂ / m * p₁) * (1 - p₁ / m * p₁) *
      (1 - (1 - A * p_a / m) * (1 - p_a) ^ 2) -
    (p₁ / m * p₂ * (1 - (1 - p_a) ^ 2) + 2 * p₂ / m * p₁ * (1 - (1 - A * p_a / m) * (1 - p_a)))
  have hpa_pos : 0 < p_a := by dsimp only [p_a]; linarith
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  have h1p1_pos : 0 < 1 - p₁ := by linarith
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have hvp0 : 0 < vp := by dsimp only [vp]; linarith
  have hdv0 : 0 < dv := by dsimp only [dv]; linarith
  have hup0 : 0 < up := div_pos hp2_pos h1p1_pos
  have hdu0 : 0 < du := div_pos hpa_pos h1p1_pos
  have hc2_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  have hc1_pos : 0 < c₁ := by dsimp only [c₁, bCrossC1]; positivity
  have hc0_pos : 0 < c₀ := by dsimp only [c₀, bCrossC0]; positivity
  have hc1_eq : 16 * (1 - p₁) ^ 3 * c₁ = bCrossC1 vp dv p₂ p_a := by
    dsimp only [c₁, bCrossC1, up, du]; field_simp [h1p1_pos.ne']
  have hc0_eq : 16 * (1 - p₁) ^ 3 * c₀ = bCrossC0 vp dv p₂ p_a := by
    dsimp only [c₀, bCrossC0, up, du]; field_simp [h1p1_pos.ne']
  have hpoly : 16 * (1 - p₁) ^ 3 * m ^ 3 * lhs = p₁ * p₂ * p_a *
      (16 * (1 - p₁) ^ 3 * t ^ 2 * c₂ + t * bCrossC1 vp dv p₂ p_a + bCrossC0 vp dv p₂ p_a) := by
    have hlhs : 16 * (1 - p₁) ^ 3 * m ^ 3 * lhs = 16 * (1 - p₁) ^ 3 *
        ((3 * p₁ * p₂) * (m - p₁ ^ 2) * (m - (m - A * p_a) * (1 - p_a) ^ 2) -
          m * (p₁ * p₂ * m * (1 - (1 - p_a) ^ 2) +
            2 * p₁ * p₂ * (m - (m - A * p_a) * (1 - p_a)))) := by
      dsimp only [lhs]; field_simp [hm_pos.ne']; ring
    rw [hlhs]; dsimp only [t, vp, dv, c₂, bCrossC1, bCrossC0, m, p_a]; ring
  have hscale : 16 * (1 - p₁) ^ 3 * m ^ 3 * lhs =
      16 * (1 - p₁) ^ 3 * (p₁ * p₂ * p_a * (t ^ 2 * c₂ + t * c₁ + c₀)) := by
    rw [hpoly, ← hc1_eq, ← hc0_eq]; ring
  have hpos_rhs : 0 < 16 * (1 - p₁) ^ 3 * (p₁ * p₂ * p_a * (t ^ 2 * c₂ + t * c₁ + c₀)) := by
    positivity
  have hfac : 0 < 16 * (1 - p₁) ^ 3 * m ^ 3 := by positivity
  exact sub_pos.mp (pos_of_mul_pos_right (hscale ▸ hpos_rhs) hfac.le)

/-- For any probability offspring distribution on `{1, 2, a}` with `5 ≤ a`, `μ.real {1} = p₁ ∈
(0, 1 / 2)`, `μ.real {2} = p₂ ∈ (0, 1 - p₁)`, and `μ.real {a} = 1 - p₁ - p₂`, positive vertices
are strictly negatively correlated:
`edgeTypeCorrelation μ .pos .pos < parentTypeDensity μ .pos * vertexTypeDensity μ .pos`. -/
theorem example_1_10_b {p₁ p₂ : ℝ} {a : ℕ} (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hp1_pos : 0 < p₁) (hp1_lt : p₁ < 1 / 2) (hp2_pos : 0 < p₂) (hp2_lt : p₂ < 1 - p₁)
    (ha : 5 ≤ a) (h1 : μ.real {1} = p₁) (h2 : μ.real {2} = p₂)
    (ha_mass : μ.real {a} = 1 - p₁ - p₂) (hsupp : ∀ k ∉ ({1, 2, a} : Finset ℕ), μ {k} = 0) :
    edgeTypeCorrelation μ .pos .pos < parentTypeDensity μ .pos * vertexTypeDensity μ .pos := by
  obtain ⟨hcond, hmean, he, hp, hv⟩ :=
    example_1_10_b_formulas μ hp2_pos hp2_lt ha h1 h2 ha_mass hsupp
  let m := offspringMean μ; let p_a := 1 - p₁ - p₂
  let tp₁ := p₁ / m; let tp₂ := 2 * p₂ / m; let tp_a := (a : ℝ) * p_a / m
  let u := 1 - tp₁ * p₁; let v := 1 - (1 - tp_a) * (1 - p_a) ^ 2
  let α := 1 - (1 - p_a) ^ 2; let β := 1 - (1 - tp_a) * (1 - p_a)
  have hm_pos : 0 < m := zero_lt_one.trans hcond.one_lt_offspringMean
  have hpa_pos : 0 < p_a := by dsimp only [p_a]; linarith
  have h1pa_pos : 0 < 1 - p_a := by linarith
  have h1pa_lt : 1 - p_a < 1 := by linarith
  have htp1_pos : 0 < tp₁ := by positivity
  have htp1_lt : tp₁ < 1 := by
    dsimp only [tp₁]; rw [div_lt_one hm_pos]; dsimp only [m]; rw [hmean]; nlinarith
  have htp2_pos : 0 < tp₂ := by positivity
  have htpa_pos : 0 < tp_a := by have : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega); positivity
  have htpa_lt : tp_a < 1 := by
    dsimp only [tp_a]; rw [div_lt_one hm_pos]; dsimp only [m]; rw [hmean]; linarith
  have h1tpa_pos : 0 < 1 - tp_a := by linarith
  have h1tpa_lt : 1 - tp_a < 1 := by linarith
  have h11 : (1 - tp₁) * (1 - p₁) < u ^ 2 := by
    have hlt1 : 1 - tp₁ < u := by
      dsimp only [u]; exact sub_lt_sub_left (mul_lt_of_lt_one_right htp1_pos (by linarith)) 1
    have hlt2 : 1 - p₁ < u := by
      dsimp only [u]; exact sub_lt_sub_left (mul_lt_of_lt_one_left hp1_pos htp1_lt) 1
    calc (1 - tp₁) * (1 - p₁) < u * u := mul_lt_mul'' hlt1 hlt2 (by linarith) (by linarith)
      _ = u ^ 2 := (sq u).symm
  have h22 : β * α < v ^ 2 := by
    have hα_pos : 0 < α := by
      dsimp only [α]; linarith [pow_lt_one₀ h1pa_pos.le h1pa_lt (by norm_num : 2 ≠ 0)]
    have hβ_pos : 0 < β := by
      dsimp only [β]; linarith [(mul_le_of_le_one_left h1pa_pos.le h1tpa_lt.le).trans_lt h1pa_lt]
    have hsq_lt : (1 - p_a) ^ 2 < 1 - p_a := by
      rw [sq]; exact mul_lt_of_lt_one_left h1pa_pos h1pa_lt
    have hα_lt : α < v := by
      dsimp only [α, v]
      exact sub_lt_sub_left (mul_lt_of_lt_one_left (sq_pos_of_pos h1pa_pos) h1tpa_lt) 1
    have hβ_lt : β < v := by
      dsimp only [β, v]; exact sub_lt_sub_left (mul_lt_mul_of_pos_left hsq_lt h1tpa_pos) 1
    calc β * α < v * v := mul_lt_mul'' hβ_lt hα_lt hβ_pos.le hα_pos.le
      _ = v ^ 2 := (sq v).symm
  have hcross : tp₁ * p₂ * α + tp₂ * p₁ * β < (tp₁ * p₂ + tp₂ * p₁) * u * v := by
    have hc := example_1_10_b_cross_pos hp1_pos hp1_lt hp2_pos hp2_lt
      (show (5 : ℝ) ≤ a by exact_mod_cast ha)
    dsimp only at hc; simpa only [m, hmean, p_a, tp₁, tp₂, tp_a, u, v, α, β] using hc
  have hsplit : parentTypeDensity μ .pos * vertexTypeDensity μ .pos -
      edgeTypeCorrelation μ .pos .pos =
      tp₁ * p₁ * (u ^ 2 - (1 - tp₁) * (1 - p₁)) +
      ((tp₁ * p₂ + tp₂ * p₁) * u * v - (tp₁ * p₂ * α + tp₂ * p₁ * β)) +
      tp₂ * p₂ * (v ^ 2 - β * α) := by
    rw [he, hp, hv]; dsimp only [tp₁, tp₂, tp_a, p_a, m, u, v, α, β]; ring
  have h1_pos : 0 < tp₁ * p₁ * (u ^ 2 - (1 - tp₁) * (1 - p₁)) :=
    mul_pos (mul_pos htp1_pos hp1_pos) (sub_pos.mpr h11)
  have h2_pos : 0 < tp₂ * p₂ * (v ^ 2 - β * α) :=
    mul_pos (mul_pos htp2_pos hp2_pos) (sub_pos.mpr h22)
  exact sub_pos.mp (hsplit ▸ add_pos (add_pos h1_pos (sub_pos.mpr hcross)) h2_pos)

/-- Explicit counterexample on `{1, 2, 3}` with `μ.real {1} = 1 / 100`, `μ.real {2} = 5 / 100`,
and `μ.real {3} = 94 / 100`: computes the exact rational mean and densities and proves strict
negative correlation `edgeTypeCorrelation μ .pos .pos < parentTypeDensity μ .pos *
vertexTypeDensity μ .pos`. -/
theorem example_1_10_c_counterexample (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h1 : μ.real {1} = 1 / 100) (h2 : μ.real {2} = 5 / 100) (h3 : μ.real {3} = 94 / 100)
    (hsupp : ∀ k ∉ ({1, 2, 3} : Finset ℕ), μ {k} = 0) :
    SatisfiesOffspringCond μ ∧ offspringMean μ = 293 / 100 ∧
      edgeTypeCorrelation μ .pos .pos = 45850361 / 21462250000 ∧
      parentTypeDensity μ .pos = 804121 / 21462250 ∧
      vertexTypeDensity μ .pos = 1754737 / 29300000 ∧
      edgeTypeCorrelation μ .pos .pos < parentTypeDensity μ .pos * vertexTypeDensity μ .pos := by
  have hcond := finiteSupport_satisfiesOffspringCond μ {1, 2, 3} hsupp (by simp) (by linarith)
  have hmean : offspringMean μ = 293 / 100 := by
    rw [finiteSupport_offspringMean μ {1, 2, 3} hsupp, Finset.sum_insert (by simp),
      Finset.sum_pair (by omega : 2 ≠ 3), h1, h2, h3]; norm_num
  have hsb1 : (natSizeBias μ).real {1} = 1 / 293 := by
    rw [finiteSupport_natSizeBias_real_singleton μ {1, 2, 3} hsupp 1]; simp [h1, hmean]; norm_num
  have hsb2 : (natSizeBias μ).real {2} = 10 / 293 := by
    rw [finiteSupport_natSizeBias_real_singleton μ {1, 2, 3} hsupp 2]; simp [h2, hmean]; norm_num
  have hsb3 : (natSizeBias μ).real {3} = 282 / 293 := by
    rw [finiteSupport_natSizeBias_real_singleton μ {1, 2, 3} hsupp 3]; simp [h3, hmean]; norm_num
  have := hcond.isProbabilityMeasure_natSizeBias
  have hsb_supp := finiteSupport_natSizeBias_off_support μ {1, 2, 3} hsupp
  have hmax_μ : μ {s : ℕ | 3 < s} = 0 :=
    finiteSupport_Ioi_eq_zero μ {1, 2, 3} hsupp fun k hk ↦ by simp at hk; omega
  have hmax_sb : natSizeBias μ {s : ℕ | 3 < s} = 0 :=
    finiteSupport_Ioi_eq_zero (natSizeBias μ) {1, 2, 3} hsb_supp fun k hk ↦ by simp at hk; omega
  have hk1 := prod_one_eval_of_zero_eq_zero (hsb_supp 0 (by simp)) hcond.measure_zero
  have hconv2_val : ∀ c : ℕ, (μ.convolutionPower 2).real {s : ℕ | c < s} =
      ∑ x ∈ ({1, 2, 3} : Finset ℕ), ∑ y ∈ ({1, 2, 3} : Finset ℕ),
        if c < x + y then μ.real {x} * μ.real {y} else 0 := fun c ↦ by
    have hconv : (μ.convolutionPower 2).real {s : ℕ | c < s} =
        (μ.prod μ).real {p : ℕ × ℕ | c < p.1 + p.2} := by
      rw [Measure.convolutionPower_succ, Measure.convolutionPower_one, Measure.conv,
        Measure.real_def, Measure.real_def,
        Measure.map_apply measurable_add MeasurableSet.of_discrete]; rfl
    rw [hconv, finiteSupport_prod_measureReal_eq_sum μ μ {1, 2, 3} {1, 2, 3} hsupp hsupp]
    simp only [Set.mem_ofPred_eq]
  have hsb_c1 : ∀ c : ℕ, ((natSizeBias μ).prod (μ.convolutionPower 1)).real
      {p : ℕ × ℕ | c < p.1 + p.2} = ∑ x ∈ ({1, 2, 3} : Finset ℕ),
      ∑ y ∈ ({1, 2, 3} : Finset ℕ),
        if c < x + y then (natSizeBias μ).real {x} * μ.real {y} else 0 := fun c ↦ by
    rw [Measure.convolutionPower_one, finiteSupport_prod_measureReal_eq_sum _ _ _ _ hsb_supp hsupp]
    simp only [Set.mem_ofPred_eq]
  have hsb_c0 : ∀ c : ℕ, ((natSizeBias μ).prod (μ.convolutionPower 0)).real
      {p : ℕ × ℕ | c < p.1 + p.2} =
      ∑ x ∈ ({1, 2, 3} : Finset ℕ), if c < x then (natSizeBias μ).real {x} else 0 := fun c ↦ by
    rw [show {p : ℕ × ℕ | c < p.1 + p.2} = {p : ℕ × ℕ | p.1 + p.2 ∈ {x : ℕ | c < x}} by rfl,
      prod_convZero_add_real, finiteSupport_measureReal_eq_sum _ {1, 2, 3} hsb_supp]
    simp only [Set.mem_ofPred_eq]
  have h_c1 : ∀ c : ℕ, (μ.convolutionPower 1).real {s : ℕ | c < s} =
      ∑ x ∈ ({1, 2, 3} : Finset ℕ), if c < x then μ.real {x} else 0 := fun c ↦ by
    rw [Measure.convolutionPower_one, finiteSupport_measureReal_eq_sum _ {1, 2, 3} hsupp]
    simp only [Set.mem_ofPred_eq]
  have hk2_val : ((natSizeBias μ).prod (μ.convolutionPower 2)).real
      {p : ℕ × ℕ | 6 < p.1 + p.2} = 1461747 / 1465000 := by
    rw [measureReal_prod_eq_tsum_left (natSizeBias μ) (μ.convolutionPower 2)
        MeasurableSet.of_discrete,
      tsum_eq_sum (s := ({1, 2, 3} : Finset ℕ)) fun x hx ↦ by
        simp [Measure.real_def, hsb_supp x hx],
      Finset.sum_insert (by simp), Finset.sum_pair (by omega : 2 ≠ 3),
      show Prod.mk 1 ⁻¹' {p : ℕ × ℕ | 6 < p.1 + p.2} = {s : ℕ | 5 < s} by ext s; simp; omega,
      show Prod.mk 2 ⁻¹' {p : ℕ × ℕ | 6 < p.1 + p.2} = {s : ℕ | 4 < s} by ext s; simp; omega,
      show Prod.mk 3 ⁻¹' {p : ℕ × ℕ | 6 < p.1 + p.2} = {s : ℕ | 3 < s} by ext s; simp; omega]
    simp only [hconv2_val, Finset.sum_insert (by simp : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_pair (by omega : 2 ≠ 3), h1, h2, h3, hsb1, hsb2, hsb3]; norm_num
  have hk3_val : ((natSizeBias μ).prod (μ.convolutionPower 3)).real
      {p : ℕ × ℕ | 12 < p.1 + p.2} = 0 :=
    prod_Ioi_add_add_real (k := 0) hmax_sb (convolutionPower_Ioi_eq_zero μ hmax_μ 3) (by omega)
  have hv : vertexTypeDensity μ .pos = 1754737 / 29300000 := by
    rw [finiteSupport_vertexTypeDensity μ {1, 2, 3} hsupp .pos, Finset.sum_insert (by simp),
      Finset.sum_pair (by omega : 2 ≠ 3), prod_measureReal_signType_nat _ 1 .pos,
      prod_measureReal_signType_nat _ 2 .pos, prod_measureReal_signType_nat _ 3 .pos,
      Measure.convolutionPower_one]
    simp only [Nat.reduceMul, Nat.reduceAdd, hk1.1, hk2_val, hk3_val, mul_zero, add_zero,
      h1, h2, hsb1]; norm_num
  have hp : parentTypeDensity μ .pos = 804121 / 21462250 := by
    rw [finiteSupport_parentTypeDensity μ {1, 2, 3} hsupp .pos, Finset.sum_insert (by simp),
      Finset.sum_pair (by omega : 2 ≠ 3), prod_measureReal_signType_nat _ 1 .pos,
      prod_measureReal_signType_nat _ 2 .pos, prod_measureReal_signType_nat _ 3 .pos,
      Measure.convolutionPower_one]
    simp only [Nat.reduceMul, Nat.reduceAdd, hk1.1, hk2_val, hk3_val, mul_zero, add_zero,
      h1, hsb1, hsb2]; norm_num
  have he3_l : ∀ j ≤ 2, ((natSizeBias μ).prod (μ.convolutionPower 2)).real
      {p : ℕ × ℕ | 12 < p.1 + p.2 + j} = 0 := fun j hj ↦
    prod_Ioi_add_add_real hmax_sb (convolutionPower_Ioi_eq_zero μ hmax_μ 2) (by omega)
  have he : edgeTypeCorrelation μ .pos .pos = 45850361 / 21462250000 := by
    rw [finiteSupport_edgeTypeCorrelation μ {1, 2, 3} hsupp .pos .pos,
      Finset.sum_insert (by simp), Finset.sum_pair (by omega : 2 ≠ 3)]
    simp_rw [Finset.sum_insert (by simp : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_pair (by omega : 2 ≠ 3), prod_measureReal_signType_add_pos,
      measureReal_signType_nat_pos]
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl,
      show (3 : ℕ) - 1 = 2 by rfl, he3_l 1 (by omega), he3_l 2 (by omega),
      convPower_add_gt_mul_succ_eq_zero μ hmax_μ (by decide : 1 ≤ 3),
      convPower_add_gt_mul_succ_eq_zero μ hmax_μ (by decide : 2 ≤ 3),
      convPower_add_gt_mul_succ_eq_zero μ hmax_μ le_rfl]
    rw [show {p : ℕ × ℕ | 2 < p.1 + p.2 + 1} = {p : ℕ × ℕ | 1 < p.1 + p.2} by ext p; simp; omega,
      show {p : ℕ × ℕ | 2 < p.1 + p.2 + 2} = {p : ℕ × ℕ | 0 < p.1 + p.2} by ext p; simp,
      show {p : ℕ × ℕ | 6 < p.1 + p.2 + 1} = {p : ℕ × ℕ | 5 < p.1 + p.2} by ext p; simp; omega,
      show {p : ℕ × ℕ | 6 < p.1 + p.2 + 2} = {p : ℕ × ℕ | 4 < p.1 + p.2} by ext p; simp; omega,
      show {s : ℕ | 2 < 1 + s} = {s : ℕ | 1 < s} by ext s; simp; omega,
      show {s : ℕ | 2 < 2 + s} = {s : ℕ | 0 < s} by ext s; simp,
      show {s : ℕ | 6 < 1 + s} = {s : ℕ | 5 < s} by ext s; simp; omega,
      show {s : ℕ | 6 < 2 + s} = {s : ℕ | 4 < s} by ext s; simp; omega]
    simp only [hsb_c0, hsb_c1, h_c1, hconv2_val,
      Finset.sum_insert (by simp : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_pair (by omega : 2 ≠ 3), h1, h2, h3, hsb1, hsb2, hsb3]; norm_num
  refine ⟨hcond, hmean, he, hp, hv, ?_⟩
  rw [he, hp, hv]; norm_num

/-- Concrete witness for the `{1, 2, 3}` negative-correlation counterexample using
`threePointMeasure (1 / 100) (5 / 100) 3`. -/
theorem example_1_10_c_witness :
    let μ := threePointMeasure (1 / 100) (5 / 100) 3
    IsProbabilityMeasure μ ∧ SatisfiesOffspringCond μ ∧ offspringMean μ = 293 / 100 ∧
      edgeTypeCorrelation μ .pos .pos = 45850361 / 21462250000 ∧
      parentTypeDensity μ .pos = 804121 / 21462250 ∧
      vertexTypeDensity μ .pos = 1754737 / 29300000 ∧
      edgeTypeCorrelation μ .pos .pos < parentTypeDensity μ .pos * vertexTypeDensity μ .pos := by
  dsimp only
  have hprob := isProbabilityMeasure_threePointMeasure (p₁ := 1 / 100) (p₂ := 5 / 100) (a := 3)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hprob, example_1_10_c_counterexample (threePointMeasure (1 / 100) (5 / 100) 3)
    (threePointMeasure_real_one (by norm_num) (by omega))
    (threePointMeasure_real_two (by norm_num) (by omega))
    (by rw [threePointMeasure_real_atom (by norm_num) (by omega) (by omega)]; norm_num)
    (fun k hk ↦ threePointMeasure_apply_eq_zero hk)⟩

end Example110

end Papers.arxiv_2505_21774
