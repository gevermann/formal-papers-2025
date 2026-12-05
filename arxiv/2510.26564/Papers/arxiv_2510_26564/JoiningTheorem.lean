module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sejal Babel, Martha Łącka, "On the closedness
   of ergodic measures in a characteristic class", arXiv:2510.26564v1,
   https://arxiv.org/abs/2510.26564, DOI: https://doi.org/10.4064/cm9572-4-2025. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.AverageShadowing.QuasiGeneric
public import PaperLib.Dynamics.Ergodic.FactorJoining

import PaperLib.Probability.Ergodic.ErgodicDecomposition
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext

/-!
# Null-Boundary Bases, Quasi-Generic Limits, and the Countable Joining Factor Theorem

This module establishes the core subsequence Besicovitch and joining-factor results of Babel and
Łącka (*On the Closedness of Ergodic Measures in a Characteristic Class*, `arXiv:2510.26564v1`,
Sections 2.4 and 3):

1. **Subsequence KLO convergence equivalence**: convergence to `0` in the Cesàro Besicovitch
   pseudometric `Dynamics.orbitBesicovitchDistAlong` along an arbitrary horizon sequence `n : ℕ → ℕ`
   is equivalent to convergence to `0` in the density-threshold pseudometric
   `Dynamics.orbitBesicovitchDensityDistAlong`.
2. **Countable null-boundary topological basis for probability sequences**: every sequence of Borel
   probability measures `(ν k)_{k ∈ ℕ}` on a compact metric space admits a countable topological
   basis generating the Borel `σ`-algebra whose members have `ν k`-null boundary for all `k`.
3. **Subsequence Besicovitch quasi-genericity and ergodicity limit**: if `x_seq m` is quasi-generic
   along `n` for `μ_seq m ∈ invariantProbMeasures T` and `orbitBesicovitchDistAlong n T x (x_seq m)`
   tends to `0`, then `x` is quasi-generic along `n` for an invariant probability measure `μ` to
   which `μ_seq` converges weakly, with ergodicity preserved.
4. **Countable joining factor theorem**: under the same hypotheses (without extra growth conditions
   on `n`), `(X, T, μ)` is an almost-everywhere measurable factor of a countable joining
   `ν ∈ indexedJoinings (fun _ : ℕ ↦ T) (fun m ↦ (μ_seq m : Measure X))`, and when every `μ_seq m`
   is ergodic, `ν` can be chosen in `ergodicIndexedJoinings`.
5. **Joining-metric to quasi-generic realization**: if ergodic measures `μ_seq m` converge to an
   invariant measure `μ` in `MeasureTheory.joiningDist`, there exist quasi-generic points `x_seq m`
   along a strictly increasing positive horizon sequence `n` converging in
   `orbitBesicovitchDistAlong` to some `x : X`.

## Main declarations (in namespace `Papers.«arxiv-2510.26564»`)

* `tendsto_orbitBesicovitchDistAlong_zero_iff_tendsto_orbitBesicovitchDensityDistAlong_zero`
* `exists_countable_isTopologicalBasis_frontier_eq_zero_seq`
* `exists_quasiGeneric_weakStar_and_ergodic_of_tendsto_orbitBesicovitchDistAlong_zero`
* `exists_indexedJoining_isMeasureFactor_of_tendsto_orbitBesicovitchDistAlong_zero`
* `exists_quasiGenericPoint_of_tendsto_joiningDist_zero`

## Source correspondence (in namespace `Papers.«arxiv-2510.26564»`)

* Specification file: `main.tex`
* `\label{defn:equivalent-pseudometric-along-subseq}`:
  `tendsto_orbitBesicovitchDistAlong_zero_iff_tendsto_orbitBesicovitchDensityDistAlong_zero`
* `\label{lem:Generating_partition}`:
  `exists_countable_isTopologicalBasis_frontier_eq_zero_seq`.
* `\label{thm:Besicovitch-quasi-genericity-and-ergodicity}`:
  `exists_quasiGeneric_weakStar_and_ergodic_of_tendsto_orbitBesicovitchDistAlong_zero`.
* `\label{joining_thm}`:
  `exists_indexedJoining_isMeasureFactor_of_tendsto_orbitBesicovitchDistAlong_zero`.
* `\label{Besicovitch_rho_bar}`:
  `exists_quasiGenericPoint_of_tendsto_joiningDist_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_26564

open Filter Function MeasurableSpace MeasureTheory Dynamics ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal symmDiff Topology

/-! ### 1. Subsequence KLO Convergence Equivalence -/

/-- On a bounded pseudometric space, convergence to `0` in the Cesàro Besicovitch pseudometric
`orbitBesicovitchDistAlong` along an arbitrary horizon sequence `n : ℕ → ℕ` is equivalent to
convergence to `0` in the density-threshold pseudometric `orbitBesicovitchDensityDistAlong`. -/
theorem tendsto_orbitBesicovitchDistAlong_zero_iff_tendsto_orbitBesicovitchDensityDistAlong_zero
    {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    (n : ℕ → ℕ) (T : X → X) (x_seq : ℕ → X) (x : X) :
    Tendsto (fun m ↦ orbitBesicovitchDistAlong n T (x_seq m) x) atTop (𝓝 0) ↔
      Tendsto (fun m ↦ orbitBesicovitchDensityDistAlong n T (x_seq m) x) atTop (𝓝 0) := by
  constructor
  · intro h
    have hsqrt : Tendsto (fun m ↦ Real.sqrt (orbitBesicovitchDistAlong n T (x_seq m) x))
        atTop (𝓝 0) := by
      rw [← Real.sqrt_zero]
      exact (Real.continuous_sqrt.tendsto 0).comp h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
      (fun m ↦ orbitBesicovitchDensityDistAlong_nonneg n T (x_seq m) x) fun m ↦ ?_
    calc
      orbitBesicovitchDensityDistAlong n T (x_seq m) x =
          Real.sqrt ((orbitBesicovitchDensityDistAlong n T (x_seq m) x) ^ 2) :=
        (Real.sqrt_sq (orbitBesicovitchDensityDistAlong_nonneg n T (x_seq m) x)).symm
      _ ≤ Real.sqrt (orbitBesicovitchDistAlong n T (x_seq m) x) :=
        Real.sqrt_le_sqrt
          (orbitBesicovitchDensityDistAlong_sq_le_orbitBesicovitchDistAlong n T (x_seq m) x)
  · intro h
    have hmul : Tendsto
        (fun m ↦ (1 + Metric.diam (Set.univ : Set X)) *
          orbitBesicovitchDensityDistAlong n T (x_seq m) x) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun m ↦ orbitBesicovitchDistAlong_nonneg n T (x_seq m) x) fun m ↦
        orbitBesicovitchDistAlong_le_add_diam_mul_orbitBesicovitchDensityDistAlong n T (x_seq m) x

/-! ### 2. Countable Null-Boundary Topological Basis for Probability Sequences -/

/-- Every sequence of Borel probability measures `(ν k)_{k ∈ ℕ}` on a compact metric space `X`
admits a countable topological basis `β` generating the Borel `σ`-algebra such that every `B ∈ β`
has `ν k`-null boundary for all `k ∈ ℕ`. -/
theorem exists_countable_isTopologicalBasis_frontier_eq_zero_seq
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : ℕ → ProbabilityMeasure X) :
    ∃ β : Set (Set X),
      β.Countable ∧
      TopologicalSpace.IsTopologicalBasis β ∧
      MeasurableSpace.generateFrom β = ‹MeasurableSpace X› ∧
      ∀ B ∈ β, ∀ k : ℕ, (ν k : Measure X) (frontier B) = 0 :=
  exists_countable_isTopologicalBasis_measure_frontier_eq_zero (fun k : ℕ ↦ (ν k : Measure X))

/-! ### 3. Quasi-Generic Limit and Ergodicity Preservation -/

/-- Let `T : X → X` be continuous on a compact metric space `X`. If each `x_seq m` is quasi-generic
along `n : ℕ → ℕ` for `μ_seq m ∈ invariantProbMeasures T` and
`orbitBesicovitchDistAlong n T x (x_seq m) → 0` as `m → ∞`, then `x` is quasi-generic along `n` for
some `μ ∈ invariantProbMeasures T`, `μ_seq` converges weakly to `μ`, and if every `μ_seq m` is
ergodic then `μ` is ergodic. -/
theorem exists_quasiGeneric_weakStar_and_ergodic_of_tendsto_orbitBesicovitchDistAlong_zero
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {n : ℕ → ℕ} {x_seq : ℕ → X} {x : X}
    {μ_seq : ℕ → ProbabilityMeasure X}
    (hμ_inv : ∀ m, μ_seq m ∈ invariantProbMeasures T)
    (hqg : ∀ m, IsQuasiGenericPoint n T (x_seq m) (μ_seq m))
    (hconv : Tendsto (fun m ↦ orbitBesicovitchDistAlong n T x (x_seq m)) atTop (𝓝 0)) :
    ∃ μ ∈ invariantProbMeasures T,
      IsQuasiGenericPoint n T x μ ∧
      Tendsto μ_seq atTop (𝓝 μ) ∧
      ((∀ m, μ_seq m ∈ ergodicProbMeasures T) → μ ∈ ergodicProbMeasures T) :=
  exists_isQuasiGenericPoint_of_tendsto_orbitBesicovitchDistAlong_zero hT hμ_inv hqg
    (hconv.congr fun m ↦ orbitBesicovitchDistAlong_comm n T x (x_seq m))

/-! ### 4. The Countable Joining Factor Theorem -/

section JoiningFactorTheorem

private noncomputable def closedCollar {X : Type*} [PseudoMetricSpace X] (B : Set X) (r : ℕ) :
    Set X :=
  Metric.cthickening (1 / ((r : ℝ) + 1)) B ∩ Metric.cthickening (1 / ((r : ℝ) + 1)) Bᶜ

private lemma isClosed_closedCollar {X : Type*} [PseudoMetricSpace X] (B : Set X) (r : ℕ) :
    IsClosed (closedCollar B r) :=
  Metric.isClosed_cthickening.inter Metric.isClosed_cthickening

private lemma antitone_closedCollar {X : Type*} [PseudoMetricSpace X] (B : Set X) :
    Antitone (closedCollar B) := by
  intro r₁ r₂ hr
  have hle : 1 / ((r₂ : ℝ) + 1) ≤ 1 / ((r₁ : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hr 1)
  exact Set.inter_subset_inter (Metric.cthickening_mono hle B) (Metric.cthickening_mono hle Bᶜ)

private lemma iInter_cthickening_inv_succ {X : Type*} [PseudoMetricSpace X] (E : Set X) :
    (⋂ r : ℕ, Metric.cthickening (1 / ((r : ℝ) + 1)) E) = closure E := by
  refine Subset.antisymm (fun y hy ↦ ?_)
    (subset_iInter fun r ↦ Metric.closure_subset_cthickening _ E)
  rw [Metric.mem_closure_iff_infEDist_zero]
  have h0 : Tendsto (fun r : ℕ ↦ ENNReal.ofReal (1 / ((r : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' h0 fun r : ℕ ↦
    Metric.mem_cthickening_iff.mp (mem_iInter.mp hy r))

private lemma iInter_closedCollar_eq_frontier {X : Type*} [PseudoMetricSpace X] (B : Set X) :
    (⋂ r : ℕ, closedCollar B r) = frontier B := by
  calc
    (⋂ r : ℕ, closedCollar B r) =
        (⋂ r : ℕ, Metric.cthickening (1 / ((r : ℝ) + 1)) B) ∩
          (⋂ r : ℕ, Metric.cthickening (1 / ((r : ℝ) + 1)) Bᶜ) := iInter_inter_distrib _ _
    _ = closure B ∩ closure Bᶜ := by rw [iInter_cthickening_inv_succ, iInter_cthickening_inv_succ]
    _ = frontier B := frontier_eq_closure_inter_closure.symm

private lemma mem_closedCollar_of_symmDiff_of_dist_lt {X : Type*} [PseudoMetricSpace X]
    {B : Set X} {r : ℕ} {δ : ℝ} (hδ : δ ≤ 1 / ((r : ℝ) + 1)) {u v : X}
    (hmem : (u, v) ∈ (B ×ˢ (Set.univ : Set X)) ∆ ((Set.univ : Set X) ×ˢ B))
    (hdist : dist u v < δ) : u ∈ closedCollar B r := by
  have hle : dist u v ≤ 1 / ((r : ℝ) + 1) := hdist.le.trans hδ
  rcases hmem with ⟨⟨hu, _⟩, hv⟩ | ⟨⟨_, hv⟩, hu⟩
  · have hv' : v ∈ Bᶜ := fun h ↦ hv ⟨trivial, h⟩
    exact ⟨Metric.self_subset_cthickening B hu,
      Metric.mem_cthickening_of_dist_le u v _ Bᶜ hv' hle⟩
  · have hu' : u ∈ Bᶜ := fun h ↦ hu ⟨h, trivial⟩
    exact ⟨Metric.mem_cthickening_of_dist_le u v _ B hv hle,
      Metric.self_subset_cthickening Bᶜ hu'⟩

private lemma frontier_symmDiff_subset_union {α : Type*} [TopologicalSpace α] (s t : Set α) :
    frontier (s ∆ t) ⊆ frontier s ∪ frontier t := by
  have hunion : ∀ a b : Set α, frontier (a ∪ b) ⊆ frontier a ∪ frontier b := fun a b ↦
    (frontier_union_subset a b).trans (union_subset_union inter_subset_left inter_subset_right)
  have hdiff : ∀ a b : Set α, frontier (a \ b) ⊆ frontier a ∪ frontier b := fun a b ↦ by
    refine ((frontier_inter_subset a bᶜ).trans
      (union_subset_union inter_subset_left inter_subset_right)).trans ?_
    rw [frontier_compl]
  calc
    frontier (s ∆ t) = frontier ((s \ t) ∪ (t \ s)) := rfl
    _ ⊆ (frontier s ∪ frontier t) ∪ (frontier t ∪ frontier s) :=
        (hunion _ _).trans (union_subset_union (hdiff s t) (hdiff t s))
    _ = frontier s ∪ frontier t := by ext z; simp only [mem_union]; tauto

private lemma frontier_prod_symmDiff_subset {X : Type*} [TopologicalSpace X] (B : Set X) :
    frontier ((B ×ˢ (Set.univ : Set X)) ∆ ((Set.univ : Set X) ×ˢ B)) ⊆
      (frontier B ×ˢ Set.univ) ∪ (Set.univ ×ˢ frontier B) := by
  refine (frontier_symmDiff_subset_union _ _).trans (union_subset_union ?_ ?_)
  · rw [Set.prod_univ, Set.prod_univ]
    exact continuous_fst.frontier_preimage_subset B
  · rw [Set.univ_prod, Set.univ_prod]
    exact continuous_snd.frontier_preimage_subset B

private lemma isSubsigmaModZero_prod_bot_of_basis_approx
    {X Ω : Type*} [mX : MeasurableSpace X] [mΩ : MeasurableSpace Ω]
    (ν_bar : Measure (X × Ω)) [IsFiniteMeasure ν_bar]
    {β : Set (Set X)} (hβ_gen : MeasurableSpace.generateFrom β = mX)
    (happrox : ∀ B ∈ β, ∀ ε : ℝ, 0 < ε →
      ∃ F : Set Ω, MeasurableSet F ∧
        ν_bar ((B ×ˢ Set.univ) ∆ (Set.univ ×ˢ F)) < ENNReal.ofReal ε) :
    IsSubsigmaModZero (mX.prod (⊥ : MeasurableSpace Ω))
      ((⊥ : MeasurableSpace X).prod mΩ) ν_bar := by
  let ℋ : Set (Set X) := {E : Set X | ∀ ε : ℝ, 0 < ε →
    ∃ F : Set Ω, MeasurableSet F ∧ ν_bar ((E ×ˢ Set.univ) ∆ (Set.univ ×ˢ F)) < ENNReal.ofReal ε}
  have hℋ_alg : IsSetAlgebra ℋ := by
    refine ⟨fun ε hε ↦ ⟨∅, .empty, by simp [ENNReal.ofReal_pos.mpr hε]⟩,
      fun E hE ε hε ↦ ?_, fun E₁ E₂ hE₁ hE₂ ε hε ↦ ?_⟩
    · obtain ⟨F, hF, hEF⟩ := hE ε hε
      refine ⟨Fᶜ, hF.compl, ?_⟩
      have heq : (Eᶜ ×ˢ (Set.univ : Set Ω)) ∆ ((Set.univ : Set X) ×ˢ Fᶜ) =
          (E ×ˢ Set.univ) ∆ (Set.univ ×ˢ F) := by
        ext ⟨u, ω⟩; simp only [mem_symmDiff, mem_prod, mem_univ, and_true, true_and, mem_compl_iff]
        tauto
      rwa [heq]
    · obtain ⟨F₁, hF₁, h₁⟩ := hE₁ (ε / 2) (half_pos hε)
      obtain ⟨F₂, hF₂, h₂⟩ := hE₂ (ε / 2) (half_pos hε)
      refine ⟨F₁ ∪ F₂, hF₁.union hF₂, ?_⟩
      have hsub : (((E₁ ∪ E₂) ×ˢ (Set.univ : Set Ω)) ∆ ((Set.univ : Set X) ×ˢ (F₁ ∪ F₂))) ⊆
          ((E₁ ×ˢ Set.univ) ∆ (Set.univ ×ˢ F₁)) ∪ ((E₂ ×ˢ Set.univ) ∆ (Set.univ ×ˢ F₂)) := by
        intro ⟨u, ω⟩ h
        simp only [mem_symmDiff, mem_prod, mem_univ, and_true, true_and, mem_union] at h ⊢
        grind
      calc
        ν_bar (((E₁ ∪ E₂) ×ˢ Set.univ) ∆ (Set.univ ×ˢ (F₁ ∪ F₂)))
            ≤ ν_bar ((E₁ ×ˢ Set.univ) ∆ (Set.univ ×ˢ F₁)) +
                ν_bar ((E₂ ×ˢ Set.univ) ∆ (Set.univ ×ˢ F₂)) :=
          (measure_mono hsub).trans (measure_union_le _ _)
        _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add h₁ h₂
        _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  have hgen_sub : generateSetAlgebra β ⊆ ℋ := hℋ_alg.generateSetAlgebra_subset happrox
  let 𝒜₀ : Set (Set (X × Ω)) := (fun E : Set X ↦ Prod.fst ⁻¹' E) '' generateSetAlgebra β
  have h𝒜₀_alg : IsSetAlgebra 𝒜₀ := by
    refine ⟨⟨∅, isSetAlgebra_generateSetAlgebra.empty_mem, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨E, hE, rfl⟩
      exact ⟨Eᶜ, isSetAlgebra_generateSetAlgebra.compl_mem hE, rfl⟩
    · rintro _ _ ⟨E₁, hE₁, rfl⟩ ⟨E₂, hE₂, rfl⟩
      exact ⟨E₁ ∪ E₂, isSetAlgebra_generateSetAlgebra.union_mem hE₁ hE₂, rfl⟩
  have hcomap_bot : (⊥ : MeasurableSpace Ω).comap (Prod.snd : X × Ω → Ω) = ⊥ := by
    ext s
    simp only [MeasurableSpace.measurableSet_comap, MeasurableSpace.measurableSet_bot_iff]
    exact ⟨by rintro ⟨t, rfl | rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl],
      by rintro (rfl | rfl) <;> [exact ⟨∅, Or.inl rfl, rfl⟩; exact ⟨Set.univ, Or.inr rfl, rfl⟩]⟩
  have hm₁_eq : mX.prod (⊥ : MeasurableSpace Ω) = MeasurableSpace.generateFrom 𝒜₀ := by
    change mX.comap Prod.fst ⊔ (⊥ : MeasurableSpace Ω).comap Prod.snd = _
    rw [hcomap_bot, sup_bot_eq, ← hβ_gen, ← generateFrom_generateSetAlgebra_eq,
      MeasurableSpace.comap_generateFrom]
  have hm₁_le : mX.prod (⊥ : MeasurableSpace Ω) ≤ (inferInstance : MeasurableSpace (X × Ω)) :=
    sup_le_sup le_rfl (MeasurableSpace.comap_mono bot_le)
  refine isSubsigmaModZero_of_isSetAlgebra_generateFrom ν_bar h𝒜₀_alg hm₁_eq hm₁_le ?_
  rintro _ ⟨E, hE, rfl⟩ ε hε
  obtain ⟨F, hF, hEF⟩ := hgen_sub hE ε hε
  refine ⟨Set.univ ×ˢ F, measurableSet_bot_prod_iff.mpr ⟨F, hF, rfl⟩, ?_⟩
  simpa only [Set.prod_univ] using hEF

private lemma prodMap_pi_iterate {X : Type*} (T : X → X) (j : ℕ) (x : X) (x_seq : ℕ → X) :
    (Prod.map T (fun (ω : ℕ → X) m ↦ T (ω m)))^[j] (x, x_seq) =
      (T^[j] x, fun m ↦ T^[j] (x_seq m)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Prod.map_apply]
    ext1 <;> [simp [Function.iterate_succ_apply'];
      (funext m; simp [Function.iterate_succ_apply'])]

private lemma occupationMeasure_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (y : ℕ → α) (M : ℕ) :
    (occupationMeasure y M).map f = occupationMeasure (fun t ↦ f (y t)) M := by
  ext s hs
  rw [Measure.map_apply hf hs, occupationMeasure_apply y M (hf hs), occupationMeasure_apply _ M hs]
  rfl

private lemma occupationProbMeasure_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (y : ℕ → α) (M : ℕ) :
    (occupationProbMeasure y M).map f = occupationProbMeasure (fun t ↦ f (y t)) M := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, coe_occupationProbMeasure, coe_occupationProbMeasure]
  exact occupationMeasure_map_eq hf y (M + 1)

private lemma exists_occupation_limit_joining_of_tendsto_atTop
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {x_seq : ℕ → X} {x : X} {μ_seq : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hx_qg : IsQuasiGenericPoint n T x μ)
    (hqg : ∀ m, IsQuasiGenericPoint n T (x_seq m) (μ_seq m)) :
    ∃ (ν_bar : ProbabilityMeasure (X × (ℕ → X))) (ψ : ℕ → ℕ),
      StrictMono ψ ∧
      Tendsto (fun k ↦ occupationProbMeasure
        (fun j ↦ (Prod.map T (fun (ω : ℕ → X) m ↦ T (ω m)))^[j] (x, x_seq)) (n (ψ k) - 1))
        atTop (𝓝 ν_bar) ∧
      ν_bar.map Prod.fst = μ ∧
      (∀ m : ℕ, ν_bar.map (fun p : X × (ℕ → X) ↦ p.2 m) = μ_seq m) ∧
      (ν_bar : Measure (X × (ℕ → X))).map Prod.snd ∈
        indexedJoinings (fun _ : ℕ ↦ T) (fun m ↦ (μ_seq m : Measure X)) ∧
      (ν_bar : Measure (X × (ℕ → X))) ∈
        joinings T (fun (ω : ℕ → X) m ↦ T (ω m)) (μ : Measure X)
          ((ν_bar : Measure (X × (ℕ → X))).map Prod.snd) := by
  let Ω := ℕ → X
  let T_inf : Ω → Ω := fun ω m ↦ T (ω m)
  let S : X × Ω → X × Ω := Prod.map T T_inf
  have hT_inf_cont : Continuous T_inf := continuous_pi fun m ↦ hT.comp (continuous_apply m)
  have hS_cont : Continuous S := hT.prodMap hT_inf_cont
  let x_hat : X × Ω := (x, x_seq)
  let ξ : ℕ → ProbabilityMeasure (X × Ω) :=
    fun k ↦ occupationProbMeasure (fun j ↦ S^[j] x_hat) (n k - 1)
  obtain ⟨ν_bar, ψ, hψ_mono, hξ_lim⟩ := CompactSpace.tendsto_subseq ξ
  have hψ_top : Tendsto ψ atTop atTop := hψ_mono.tendsto_atTop
  have hnψ_top : Tendsto (n ∘ ψ) atTop atTop := hn.comp hψ_top
  have hnψ_pos : ∀ᶠ k in atTop, 0 < n (ψ k) := hnψ_top.eventually (eventually_gt_atTop 0)
  have hν_bar_fst : ν_bar.map Prod.fst = μ := by
    have ht1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hξ_lim continuous_fst
    have ht2 : Tendsto (fun k ↦ (ξ (ψ k)).map Prod.fst) atTop (𝓝 μ) := by
      refine ((isQuasiGenericPoint_iff_tendsto_occupationProbMeasure.mp hx_qg).2.comp
        hψ_top).congr fun k ↦ ?_
      dsimp only [ξ, Function.comp_apply]
      rw [occupationProbMeasure_map_eq measurable_fst]
      congr 1; funext j; rw [prodMap_pi_iterate]
    exact tendsto_nhds_unique ht1 ht2
  have hν_bar_coord : ∀ m : ℕ, ν_bar.map (fun p : X × Ω ↦ p.2 m) = μ_seq m := fun m ↦ by
    have hcont_m : Continuous (fun p : X × Ω ↦ p.2 m) := (continuous_apply m).comp continuous_snd
    have ht1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hξ_lim hcont_m
    have ht2 : Tendsto (fun k ↦ (ξ (ψ k)).map (fun p : X × Ω ↦ p.2 m)) atTop (𝓝 (μ_seq m)) := by
      refine ((isQuasiGenericPoint_iff_tendsto_occupationProbMeasure.mp (hqg m)).2.comp
        hψ_top).congr fun k ↦ ?_
      dsimp only [ξ, Function.comp_apply]
      rw [occupationProbMeasure_map_eq hcont_m.measurable]
      congr 1; funext j; rw [prodMap_pi_iterate]
    exact tendsto_nhds_unique ht1 ht2
  have hν_bar_inv : ν_bar.map S = ν_bar := by
    have ht1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hξ_lim hS_cont
    have ht2 : Tendsto (fun k ↦ (ξ (ψ k)).map S) atTop (𝓝 ν_bar) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro g
      have hg_base := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hξ_lim g
      have hdiff : Tendsto (fun k ↦
          ∫ z, g z ∂((ξ (ψ k)).map S : Measure (X × Ω)) -
            ∫ z, g z ∂(ξ (ψ k) : Measure (X × Ω))) atTop (𝓝 0) := by
        let r : ℕ → ℕ := fun k ↦ n (ψ k) - 1 + 1
        have hr_top : Tendsto r atTop atTop := hnψ_top.congr'
          (by filter_upwards [hnψ_pos] with k hk; exact (Nat.sub_add_cancel hk).symm)
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
          tendsto_const_nhds ((tendsto_const_nhds (x := 2 * ‖g‖)).div_atTop
            (tendsto_natCast_atTop_atTop.comp hr_top)) (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
        change ‖∫ z, g z ∂(((ξ (ψ k)).map S : ProbabilityMeasure (X × Ω)) : Measure (X × Ω)) -
          ∫ z, g z ∂(occupationMeasure _ (r k))‖ ≤ 2 * ‖g‖ / (r k : ℝ)
        rw [occupationProbMeasure_map_eq hS_cont.measurable, coe_occupationProbMeasure,
          integral_occupationMeasure_real_of_stronglyMeasurable _ (r k)
            g.continuous.stronglyMeasurable,
          integral_occupationMeasure_real_of_stronglyMeasurable _ (r k)
            g.continuous.stronglyMeasurable,
          ← mul_sub, ← Finset.sum_sub_distrib]
        have htele : ∑ j ∈ Finset.range (r k), (g (S (S^[j] x_hat)) - g (S^[j] x_hat)) =
            g (S^[r k] x_hat) - g x_hat := by
          simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
            Finset.sum_range_sub (fun j ↦ g (S^[j] x_hat)) (r k)
        rw [htele, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
          inv_mul_eq_div]
        exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by
          linarith [show |g (S^[r k] x_hat)| ≤ ‖g‖ from g.norm_coe_le_norm _,
            show |g x_hat| ≤ ‖g‖ from g.norm_coe_le_norm _])) (Nat.cast_nonneg _)
      have hsum := hdiff.add hg_base
      rw [zero_add] at hsum
      exact hsum.congr fun k ↦ by dsimp only [Function.comp_apply]; ring
    exact tendsto_nhds_unique ht1 ht2
  let ν₀ : Measure Ω := (ν_bar : Measure (X × Ω)).map Prod.snd
  have hν₀_prob : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hν₀_eval : ∀ m : ℕ, ν₀.map (Function.eval m) = (μ_seq m : Measure X) := fun m ↦ by
    dsimp only [ν₀]
    rw [Measure.map_map (measurable_pi_apply m) measurable_snd]
    exact congrArg ProbabilityMeasure.toMeasure (hν_bar_coord m)
  have hν₀_inv : ν₀.map T_inf = ν₀ := by
    dsimp only [ν₀]
    rw [Measure.map_map hT_inf_cont.measurable measurable_snd]
    have hcomm : T_inf ∘ (Prod.snd : X × Ω → Ω) = Prod.snd ∘ S := rfl
    rw [hcomm, ← Measure.map_map measurable_snd hS_cont.measurable]
    have hmap_bar : (ν_bar : Measure (X × Ω)).map S = (ν_bar : Measure (X × Ω)) :=
      congrArg ProbabilityMeasure.toMeasure hν_bar_inv
    rw [hmap_bar]
  exact ⟨ν_bar, ψ, hψ_mono, hξ_lim, hν_bar_fst, hν_bar_coord,
    mem_indexedJoinings_iff.mpr (isIndexedJoining_iff.mpr ⟨hν₀_prob, hν₀_eval, hν₀_inv⟩),
    mem_joinings_iff.mpr (isJoining_iff.mpr ⟨ν_bar.prop,
      congrArg ProbabilityMeasure.toMeasure hν_bar_fst, rfl,
      congrArg ProbabilityMeasure.toMeasure hν_bar_inv⟩)⟩

private lemma exists_indexedJoining_isMeasureFactor_of_tendsto_atTop
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {x_seq : ℕ → X} {x : X} {μ_seq : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hx_qg : IsQuasiGenericPoint n T x μ)
    (hqg : ∀ m, IsQuasiGenericPoint n T (x_seq m) (μ_seq m))
    (hconv : Tendsto (fun m ↦ orbitBesicovitchDistAlong n T (x_seq m) x) atTop (𝓝 0)) :
    ∃ ν ∈ indexedJoinings (fun _ : ℕ ↦ T) (fun m ↦ (μ_seq m : Measure X)),
      IsMeasureFactor (fun (ω : ℕ → X) m ↦ T (ω m)) ν T (μ : Measure X) := by
  let Ω := ℕ → X
  let T_inf : Ω → Ω := fun ω m ↦ T (ω m)
  let S : X × Ω → X × Ω := Prod.map T T_inf
  let x_hat : X × Ω := (x, x_seq)
  let ξ : ℕ → ProbabilityMeasure (X × Ω) :=
    fun k ↦ occupationProbMeasure (fun j ↦ S^[j] x_hat) (n k - 1)
  obtain ⟨ν_bar, ψ, hψ_mono, hξ_lim, hν_bar_fst, hν_bar_coord, hν₀_join, hbar_join⟩ :=
    exists_occupation_limit_joining_of_tendsto_atTop hT hn hx_qg hqg
  have hψ_top : Tendsto ψ atTop atTop := hψ_mono.tendsto_atTop
  have hnψ_pos : ∀ᶠ k in atTop, 0 < n (ψ k) :=
    (hn.comp hψ_top).eventually (eventually_gt_atTop 0)
  let ν₀ : Measure Ω := (ν_bar : Measure (X × Ω)).map Prod.snd
  have _ : IsProbabilityMeasure ν₀ := (mem_indexedJoinings_iff.mp hν₀_join).isProbabilityMeasure
  have hT_inf_mp : MeasurePreserving T_inf ν₀ ν₀ :=
    (mem_indexedJoinings_iff.mp hν₀_join).measurePreserving_pi fun _ ↦ hT.measurable
  refine ⟨ν₀, hν₀_join, ?_⟩
  rw [isMeasureFactor_snd_iff_exists_isJoining_isSubsigmaModZero hT.measurable hT_inf_mp]
  refine ⟨(ν_bar : Measure (X × Ω)), hbar_join, ?_⟩
  let ϑ : Option ℕ → Measure X := fun o ↦ o.elim (μ : Measure X) fun m ↦ (μ_seq m : Measure X)
  have _ : ∀ o : Option ℕ, IsFiniteMeasure (ϑ o) := fun o ↦ by
    cases o <;> dsimp [ϑ] <;> infer_instance
  obtain ⟨β, _, hβ_basis, hβ_gen, hβ_bdry⟩ :=
    exists_countable_isTopologicalBasis_measure_frontier_eq_zero ϑ
  refine isSubsigmaModZero_prod_bot_of_basis_approx (ν_bar : Measure (X × Ω)) hβ_gen
    fun B hB ε hε ↦ ?_
  have hB_meas : MeasurableSet B := (hβ_basis.isOpen hB).measurableSet
  have hB_μ : (μ : Measure X) (frontier B) = 0 := hβ_bdry B hB none
  have hB_seq : ∀ m : ℕ, (μ_seq m : Measure X) (frontier B) = 0 := fun m ↦ hβ_bdry B hB (some m)
  have hε4 : 0 < ε / 4 := by positivity
  have hcol_tend : Tendsto (fun r : ℕ ↦ (μ : Measure X) (closedCollar B r)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := (μ : Measure X))
      (fun r ↦ (isClosed_closedCollar B r).measurableSet.nullMeasurableSet)
      (antitone_closedCollar B) ⟨0, measure_ne_top (μ : Measure X) _⟩
    rwa [iInter_closedCollar_eq_frontier, hB_μ] at h1
  obtain ⟨r, hr_lt⟩ := (hcol_tend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε4))).exists
  let δ : ℝ := min (1 / ((r : ℝ) + 1)) (ε / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) hε4
  have hδ_r : δ ≤ 1 / ((r : ℝ) + 1) := min_le_left _ _
  have hδ_ε4 : δ ≤ ε / 4 := min_le_right _ _
  have hdens_conv :=
    (tendsto_orbitBesicovitchDistAlong_zero_iff_tendsto_orbitBesicovitchDensityDistAlong_zero
      n T x_seq x).mp hconv
  obtain ⟨N, hN_lt⟩ := (hdens_conv.eventually (Iio_mem_nhds hδ_pos)).exists
  have hdens_N : upperDensityAlong n {j : ℕ | δ ≤ dist (T^[j] (x_seq N)) (T^[j] x)} < δ :=
    upperDensityAlong_lt_of_orbitBesicovitchDensityDistAlong_lt hN_lt
  let A_dist : Set ℕ := {j : ℕ | δ ≤ dist (T^[j] (x_seq N)) (T^[j] x)}
  have hbdd_A : IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦
      (@Finset.filter ℕ (fun j ↦ j ∈ A_dist) (Classical.decPred _)
        (Finset.range (n k))).card / (n k : ℝ)) := by
    refine isBoundedUnder_of ⟨1, fun k ↦ ?_⟩
    rcases eq_or_ne (n k) 0 with hk0 | hk0
    · simp [hk0]
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0))]
      simpa [Finset.card_range] using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card
        (@Finset.filter_subset ℕ (fun j ↦ j ∈ A_dist) (Classical.decPred _) (Finset.range (n k))))
  have hev_A : ∀ᶠ k in atTop,
      (@Finset.filter ℕ (fun j ↦ j ∈ A_dist) (Classical.decPred _)
        (Finset.range (n (ψ k)))).card / (n (ψ k) : ℝ) < δ :=
    hψ_top.eventually (eventually_lt_of_limsup_lt hdens_N hbdd_A)
  have hx_tend_ψ : Tendsto (fun k ↦ occupationProbMeasure (fun j ↦ T^[j] x) (n (ψ k) - 1))
      atTop (𝓝 μ) :=
    (isQuasiGenericPoint_iff_tendsto_occupationProbMeasure.mp hx_qg).2.comp hψ_top
  have hlimsup_col : limsup (fun k ↦
      (occupationProbMeasure (fun j ↦ T^[j] x) (n (ψ k) - 1) : Measure X) (closedCollar B r))
        atTop < ENNReal.ofReal (ε / 4) :=
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hx_tend_ψ
      (isClosed_closedCollar B r)).trans_lt hr_lt
  have hev_col : ∀ᶠ k in atTop,
      (occupationProbMeasure (fun j ↦ T^[j] x) (n (ψ k) - 1) : Measure X) (closedCollar B r) <
        ENNReal.ofReal (ε / 4) :=
    eventually_lt_of_limsup_lt hlimsup_col
  let π_N : X × Ω → X × X := fun p ↦ (p.1, p.2 N)
  have hπ_N_cont : Continuous π_N :=
    continuous_fst.prodMk ((continuous_apply N).comp continuous_snd)
  let ν_N : ProbabilityMeasure (X × X) := ν_bar.map π_N
  let D_B : Set (X × X) := (B ×ˢ Set.univ) ∆ (Set.univ ×ˢ B)
  have hD_B_meas : MeasurableSet D_B :=
    (hB_meas.prod MeasurableSet.univ).symmDiff (MeasurableSet.univ.prod hB_meas)
  have hν_N_fst : (ν_N : Measure (X × X)).map Prod.fst = (μ : Measure X) := by
    change ((ν_bar : Measure (X × Ω)).map π_N).map Prod.fst = _
    rw [Measure.map_map measurable_fst hπ_N_cont.measurable]
    exact congrArg ProbabilityMeasure.toMeasure hν_bar_fst
  have hν_N_snd : (ν_N : Measure (X × X)).map Prod.snd = (μ_seq N : Measure X) := by
    change ((ν_bar : Measure (X × Ω)).map π_N).map Prod.snd = _
    rw [Measure.map_map measurable_snd hπ_N_cont.measurable]
    exact congrArg ProbabilityMeasure.toMeasure (hν_bar_coord N)
  have hν_N_bdry : (ν_N : Measure (X × X)) (frontier D_B) = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    calc
      (ν_N : Measure (X × X)) (frontier D_B)
          ≤ (ν_N : Measure (X × X)) ((frontier B ×ˢ Set.univ) ∪ (Set.univ ×ˢ frontier B)) :=
        measure_mono (frontier_prod_symmDiff_subset B)
      _ ≤ (ν_N : Measure (X × X)) (frontier B ×ˢ Set.univ) +
            (ν_N : Measure (X × X)) (Set.univ ×ˢ frontier B) := measure_union_le _ _
      _ = ((ν_N : Measure (X × X)).map Prod.fst) (frontier B) +
            ((ν_N : Measure (X × X)).map Prod.snd) (frontier B) := by
        rw [Measure.map_apply measurable_fst isClosed_frontier.measurableSet,
          Measure.map_apply measurable_snd isClosed_frontier.measurableSet,
          Set.prod_univ, Set.univ_prod]
      _ = 0 := by rw [hν_N_fst, hν_N_snd, hB_μ, hB_seq N, add_zero]
  have hξ_N_lim : Tendsto (fun k ↦ (ξ (ψ k)).map π_N) atTop (𝓝 ν_N) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hξ_lim hπ_N_cont
  have hport_N : Tendsto (fun k ↦ ((ξ (ψ k)).map π_N : Measure (X × X)) D_B)
      atTop (𝓝 ((ν_N : Measure (X × X)) D_B)) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hξ_N_lim hν_N_bdry
  have hev_bound : ∀ᶠ k in atTop,
      ((ξ (ψ k)).map π_N : Measure (X × X)) D_B ≤ ENNReal.ofReal (ε / 2) := by
    filter_upwards [hnψ_pos, hev_A, hev_col] with k hk_pos hk_A hk_col
    classical
    let M := n (ψ k)
    have hM_sub : M - 1 + 1 = M := Nat.sub_add_cancel hk_pos
    have hlhs : ((ξ (ψ k)).map π_N : Measure (X × X)) D_B =
        (M : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range M, D_B.indicator 1 (T^[j] x, T^[j] (x_seq N)) := by
      dsimp only [ξ]
      rw [occupationProbMeasure_map_eq hπ_N_cont.measurable, coe_occupationProbMeasure, hM_sub,
        occupationMeasure_apply _ M hD_B_meas]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [prodMap_pi_iterate]
    have hcol_val : (occupationProbMeasure (fun j ↦ T^[j] x) (M - 1) : Measure X)
        (closedCollar B r) =
          (M : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range M, (closedCollar B r).indicator 1 (T^[j] x) := by
      rw [coe_occupationProbMeasure, hM_sub,
        occupationMeasure_apply _ M (isClosed_closedCollar B r).measurableSet]
    let FA : Finset ℕ :=
      @Finset.filter ℕ (fun j ↦ j ∈ A_dist) (Classical.decPred _) (Finset.range M)
    have hpt : ∑ j ∈ Finset.range M, D_B.indicator (1 : X × X → ℝ≥0∞) (T^[j] x, T^[j] (x_seq N)) ≤
        (∑ j ∈ Finset.range M, (closedCollar B r).indicator (1 : X → ℝ≥0∞) (T^[j] x)) +
          (FA.card : ℝ≥0∞) := by
      have hcard : (FA.card : ℝ≥0∞) =
          ∑ j ∈ Finset.range M, A_dist.indicator (1 : ℕ → ℝ≥0∞) j := by
        have hsum_fa : ∑ j ∈ Finset.range M, A_dist.indicator (1 : ℕ → ℝ≥0∞) j =
            ∑ _j ∈ FA, (1 : ℝ≥0∞) := by
          simp_rw [Set.indicator_apply, Pi.one_apply]
          rw [Finset.sum_boole]
          simp [FA]
        rw [hsum_fa, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hD : (T^[j] x, T^[j] (x_seq N)) ∈ D_B
      · rw [Set.indicator_of_mem hD, Pi.one_apply]
        by_cases hA : j ∈ A_dist
        · rw [Set.indicator_of_mem hA, Pi.one_apply]
          exact le_add_of_nonneg_left zero_le
        · have hlt_d : dist (T^[j] x) (T^[j] (x_seq N)) < δ := by
            rw [dist_comm]; exact lt_of_not_ge hA
          have hmem_col := mem_closedCollar_of_symmDiff_of_dist_lt hδ_r hD hlt_d
          rw [Set.indicator_of_mem hmem_col, Pi.one_apply]
          exact le_add_of_nonneg_right zero_le
      · rw [Set.indicator_of_notMem hD]; exact zero_le
    have hA_enn : (M : ℝ≥0∞)⁻¹ * (FA.card : ℝ≥0∞) ≤ ENNReal.ofReal (ε / 4) := by
      have hM_pos_real : (0 : ℝ) < M := Nat.cast_pos.mpr hk_pos
      have hdiv_le : (FA.card : ℝ) / (M : ℝ) ≤ ε / 4 := hk_A.le.trans hδ_ε4
      have hofReal : ENNReal.ofReal ((FA.card : ℝ) / (M : ℝ)) =
          (M : ℝ≥0∞)⁻¹ * (FA.card : ℝ≥0∞) := by
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos_real.le),
          ENNReal.ofReal_inv_of_pos hM_pos_real, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      rw [← hofReal]
      exact ENNReal.ofReal_le_ofReal hdiv_le
    calc
      ((ξ (ψ k)).map π_N : Measure (X × X)) D_B
          ≤ (M : ℝ≥0∞)⁻¹ * ((∑ j ∈ Finset.range M,
              (closedCollar B r).indicator 1 (T^[j] x)) + (FA.card : ℝ≥0∞)) := by
            rw [hlhs]; exact mul_le_mul_of_nonneg_left hpt zero_le
      _ = (occupationProbMeasure (fun j ↦ T^[j] x) (M - 1) : Measure X) (closedCollar B r) +
            (M : ℝ≥0∞)⁻¹ * (FA.card : ℝ≥0∞) := by rw [mul_add, hcol_val]
      _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := add_le_add hk_col.le hA_enn
      _ = ENNReal.ofReal (ε / 2) := by
            rw [← ENNReal.ofReal_add hε4.le hε4.le]; ring_nf
  have hlim_le : (ν_N : Measure (X × X)) D_B ≤ ENNReal.ofReal (ε / 2) :=
    le_of_tendsto hport_N hev_bound
  have hlt_ε : (ν_N : Measure (X × X)) D_B < ENNReal.ofReal ε :=
    hlim_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
  refine ⟨Function.eval N ⁻¹' B, measurable_pi_apply N hB_meas, ?_⟩
  have hpre_eq : π_N ⁻¹' D_B = (B ×ˢ Set.univ) ∆ (Set.univ ×ˢ (Function.eval N ⁻¹' B)) := by
    ext ⟨u, ω⟩; simp [π_N, D_B, mem_symmDiff]
  rw [← hpre_eq, ← Measure.map_apply hπ_N_cont.measurable hD_B_meas]
  exact hlt_ε

private lemma exists_frequently_eq_of_frequently_mem_finset' {α : Type*} {L : Filter α}
    {f : α → ℕ} {s : Finset ℕ} (hs : ∃ᶠ a in L, f a ∈ s) : ∃ N ∈ s, ∃ᶠ a in L, f a = N := by
  induction s using Finset.cons_induction with
  | empty => simp at hs
  | cons a s _ ih =>
    simp only [Finset.mem_cons] at hs
    exact (frequently_or_distrib.mp hs).elim (fun h ↦ ⟨a, Finset.mem_cons_self a s, h⟩)
      fun h ↦ let ⟨N, hNs, hNf⟩ := ih h; ⟨N, Finset.mem_cons_of_mem hNs, hNf⟩

private lemma eq_of_tendsto_of_frequently_eq' {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {u : ℕ → Y} {y c : Y} (htend : Tendsto u atTop (𝓝 y)) (hfreq : ∃ᶠ k in atTop, u k = c) :
    y = c := by
  by_contra hne
  obtain ⟨U, V, hU, _, hyU, hcV, hdisj⟩ := t2_separation hne
  obtain ⟨k, hk_eq, hkU⟩ := (hfreq.and_eventually (htend.eventually (hU.mem_nhds hyU))).exists
  exact Set.disjoint_left.mp hdisj hkU (hk_eq.symm ▸ hcV)

private lemma iterate_eq_self_of_occupationMeasure_invariant
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {N : ℕ} (hN : 0 < N) {z : X} {γ : ProbabilityMeasure X}
    (hγ_inv : γ ∈ invariantProbMeasures T)
    (hγ_eq : (γ : Measure X) = occupationMeasure (fun j ↦ T^[j] z) N) :
    T^[N] z = z := by
  let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun y : X ↦ dist y z, continuous_id.dist continuous_const⟩
  have hint_eq : ∫ y, g (T y) ∂(γ : Measure X) = ∫ y, g y ∂(γ : Measure X) :=
    (mem_invariantProbMeasures_iff_forall_integral_eq hT).mp hγ_inv g
  rw [hγ_eq,
    integral_occupationMeasure_real_of_stronglyMeasurable _ N (f := fun y ↦ g (T y))
      (g.continuous.comp hT).stronglyMeasurable,
    integral_occupationMeasure_real_of_stronglyMeasurable _ N g.continuous.stronglyMeasurable]
      at hint_eq
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum_eq : ∑ j ∈ Finset.range N, g (T (T^[j] z)) = ∑ j ∈ Finset.range N, g (T^[j] z) :=
    mul_left_cancel₀ (inv_ne_zero hN_pos.ne') hint_eq
  have htele : ∑ j ∈ Finset.range N, (g (T (T^[j] z)) - g (T^[j] z)) = g (T^[N] z) - g z := by
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
      Finset.sum_range_sub (fun j ↦ g (T^[j] z)) N
  have hsub : g (T^[N] z) - g z = 0 := by
    rw [← htele, Finset.sum_sub_distrib, hsum_eq, sub_self]
  have hd0 : dist (T^[N] z) z = 0 := by
    have hgz : g z = 0 := dist_self z
    have hgN : g (T^[N] z) = dist (T^[N] z) z := rfl
    linarith
  exact dist_eq_zero.mp hd0

private lemma sum_range_mul_of_periodic {N : ℕ} {g : ℕ → ℝ} (hg : ∀ j, g (j + N) = g j) (k : ℕ) :
    ∑ j ∈ Finset.range ((k + 1) * N), g j = (k + 1 : ℝ) * ∑ j ∈ Finset.range N, g j := by
  have hg_mul : ∀ q j : ℕ, g (q * N + j) = g j := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      intro j
      calc
        g ((q + 1) * N + j) = g ((q * N + j) + N) := by ring_nf
        _ = g (q * N + j) := hg _
        _ = g j := ih j
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : (k + 1 + 1) * N = (k + 1) * N + N := by ring
    rw [hsplit, Finset.sum_range_add, ih]
    have hshift : ∑ j ∈ Finset.range N, g ((k + 1) * N + j) = ∑ j ∈ Finset.range N, g j :=
      Finset.sum_congr rfl fun j _ ↦ hg_mul (k + 1) j
    rw [hshift]; push_cast; ring

private lemma avg_mul_of_periodic {N : ℕ} (hN : 0 < N) {g : ℕ → ℝ} (hg : ∀ j, g (j + N) = g j)
    (k : ℕ) :
    (((k + 1) * N : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range ((k + 1) * N), g j =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, g j := by
  rw [sum_range_mul_of_periodic hg k, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hk0, hN0]

private lemma ae_map_ergodicComponentKernel_eq_of_ergodic
    {Ω X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace X] [StandardBorelSpace X]
    {T_inf : Ω → Ω} {ν₀ : Measure Ω} [IsProbabilityMeasure ν₀]
    (hT_inf : MeasurePreserving T_inf ν₀ ν₀)
    {T : X → X} (hT : Measurable T) {η : Measure X} [IsProbabilityMeasure η]
    (hη_erg : Ergodic T η) {g : Ω → X}
    (hg_mp : MeasurePreserving g ν₀ η) (hg_semi : g ∘ T_inf =ᵐ[ν₀] T ∘ g) :
    ∀ᵐ ω ∂ν₀, MeasurePreserving g (ergodicComponentKernel ν₀ T_inf ω) η ∧
      g ∘ T_inf =ᵐ[ergodicComponentKernel ν₀ T_inf ω] T ∘ g := by
  let κ : Kernel Ω Ω := ergodicComponentKernel ν₀ T_inf
  have hsemi_κ : ∀ᵐ ω ∂ν₀, g ∘ T_inf =ᵐ[κ ω] T ∘ g := by
    let E_bad : Set Ω := {z : Ω | (g ∘ T_inf) z ≠ (T ∘ g) z}
    have hE_bad_meas : MeasurableSet E_bad :=
      (measurableSet_eq_fun (hg_mp.measurable.comp hT_inf.measurable)
        (hT.comp hg_mp.measurable)).compl
    have hν₀_zero : ν₀ E_bad = 0 := ae_iff.mp hg_semi
    have hlint : ∫⁻ ω, κ ω E_bad ∂ν₀ = 0 :=
      (lintegral_ergodicComponentKernel_apply ν₀ T_inf hE_bad_meas).trans hν₀_zero
    filter_upwards [(lintegral_eq_zero_iff (κ.measurable_coe hE_bad_meas)).mp hlint] with ω hω
    exact ae_iff.mpr hω
  let κ_g : Kernel Ω X := κ.map g
  have _ : IsMarkovKernel κ_g := Kernel.IsMarkovKernel.map κ hg_mp.measurable
  let Φ : Ω → ProbabilityMeasure X := fun ω ↦ ⟨κ_g ω, inferInstance⟩
  have hΦ_meas : Measurable Φ := κ_g.measurable.subtype_mk
  have hΦ_coe : ∀ ω : Ω, (Φ ω : Measure X) = (κ ω).map g :=
    fun ω ↦ Kernel.map_apply κ hg_mp.measurable ω
  let π_X : Measure (ProbabilityMeasure X) := ν₀.map Φ
  have hcoe : Measurable (ProbabilityMeasure.toMeasure : ProbabilityMeasure X → Measure X) :=
    measurable_subtype_coe
  have hbind : π_X.bind (fun P : ProbabilityMeasure X ↦ (P : Measure X)) = η := by
    dsimp only [π_X]
    rw [Measure.bind_map hΦ_meas.aemeasurable hcoe.aemeasurable]
    change κ_g ∘ₘ ν₀ = η
    rw [← Measure.map_comp ν₀ κ hg_mp.measurable, ergodicComponentKernel_comp_self ν₀ T_inf,
      hg_mp.map_eq]
  have herg_π : ∀ᵐ P : ProbabilityMeasure X ∂π_X, Ergodic T (P : Measure X) := by
    rw [ae_map_iff hΦ_meas.aemeasurable (measurableSet_ergodic_probabilityMeasure hT)]
    filter_upwards [ae_ergodic_ergodicComponentKernel hT_inf, hsemi_κ] with ω hω_erg hω_semi
    rw [hΦ_coe ω]
    have hfac : IsMeasureFactor T_inf (κ ω) T ((κ ω).map g) :=
      isMeasureFactor_iff.mpr ⟨g, ⟨hg_mp.measurable, rfl⟩, hω_semi⟩
    exact hfac.ergodic hω_erg hT
  let η₀ : ProbabilityMeasure X := ⟨η, inferInstance⟩
  have hπ_dirac : π_X = Measure.dirac η₀ :=
    (eq_ergodicMixingMeasure_of_bind_eq_of_ae_ergodic hη_erg.toMeasurePreserving hbind
      herg_π).trans (ergodicMixingMeasure_eq_dirac_of_ergodic hη_erg)
  have hΦ_ae_eq : Φ =ᵐ[ν₀] fun _ ↦ η₀ := by
    refine ProbabilityMeasure.ae_eq_of_forall_apply_ae_eq fun s hs ↦ ?_
    let W : Set (ProbabilityMeasure X) := {P : ProbabilityMeasure X | (P : Measure X) s ≠ η s}
    have hW_meas : MeasurableSet W :=
      (measurableSet_eq_fun (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply hs)
        measurable_const).compl
    have hW_zero : π_X W = 0 := by
      rw [hπ_dirac, Measure.dirac_apply' η₀ hW_meas]
      have hnot : η₀ ∉ W := fun h ↦ h rfl
      rw [Set.indicator_of_notMem hnot]
    rw [show π_X W = ν₀ (Φ ⁻¹' W) from Measure.map_apply hΦ_meas hW_meas] at hW_zero
    exact ae_iff.mpr hW_zero
  filter_upwards [hΦ_ae_eq, hsemi_κ] with ω hω_eq hω_semi
  refine ⟨⟨hg_mp.measurable, ?_⟩, hω_semi⟩
  have hval := congrArg ProbabilityMeasure.toMeasure hω_eq
  rwa [hΦ_coe ω] at hval

/-- **Countable joining factor theorem**: let `T : X → X` be continuous on a compact metric space
`X`, let `(μ_seq m)_{m ∈ ℕ}` be `T`-invariant Borel probability measures, and suppose each
`x_seq m` is quasi-generic along `n : ℕ → ℕ` for `μ_seq m` with
`orbitBesicovitchDistAlong n T (x_seq m) x → 0` as `m → ∞`. Then `x` is quasi-generic along `n` for
some `μ ∈ invariantProbMeasures T`, there exists a countable joining
`ν ∈ indexedJoinings (fun _ : ℕ ↦ T) (fun m ↦ (μ_seq m : Measure X))` of which `(T, μ)` is an
almost-everywhere measurable factor, and if every `μ_seq m` is ergodic then `ν` can be chosen in
`ergodicIndexedJoinings (fun _ : ℕ ↦ T) (fun m ↦ (μ_seq m : Measure X))`. -/
theorem exists_indexedJoining_isMeasureFactor_of_tendsto_orbitBesicovitchDistAlong_zero
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {x_seq : ℕ → X} {x : X}
    {μ_seq : ℕ → ProbabilityMeasure X} {n : ℕ → ℕ}
    (hμ_inv : ∀ m, μ_seq m ∈ invariantProbMeasures T)
    (hqg : ∀ m, IsQuasiGenericPoint n T (x_seq m) (μ_seq m))
    (hconv : Tendsto (fun m ↦ orbitBesicovitchDistAlong n T (x_seq m) x) atTop (𝓝 0)) :
    ∃ μ ∈ invariantProbMeasures T,
      IsQuasiGenericPoint n T x μ ∧
      (∃ ν ∈ indexedJoinings (fun _ : ℕ ↦ T) (fun m ↦ (μ_seq m : Measure X)),
        IsMeasureFactor (fun (ω : ℕ → X) m ↦ T (ω m)) ν T (μ : Measure X)) ∧
      ((∀ m, μ_seq m ∈ ergodicProbMeasures T) →
        ∃ ν ∈ ergodicIndexedJoinings (fun _ : ℕ ↦ T) (fun m ↦ (μ_seq m : Measure X)),
          IsMeasureFactor (fun (ω : ℕ → X) m ↦ T (ω m)) ν T (μ : Measure X)) := by
  obtain ⟨μ, hμ_inv0, hx_qg, _, hμ_erg_imp⟩ :=
    exists_isQuasiGenericPoint_of_tendsto_orbitBesicovitchDistAlong_zero hT hμ_inv hqg hconv
  have hex_join : ∃ ν₀ ∈ indexedJoinings (fun _ : ℕ ↦ T) (fun m ↦ (μ_seq m : Measure X)),
      IsMeasureFactor (fun (ω : ℕ → X) m ↦ T (ω m)) ν₀ T (μ : Measure X) := by
    by_cases hn_top : Tendsto n atTop atTop
    · exact exists_indexedJoining_isMeasureFactor_of_tendsto_atTop hT hn_top hx_qg hqg hconv
    · have hn_pos : ∀ᶠ k in atTop, 0 < n k := hx_qg.eventually_pos
      rw [Filter.tendsto_atTop_atTop] at hn_top; push Not at hn_top
      obtain ⟨B, hB⟩ := hn_top
      have hfreqIco : ∃ᶠ k in atTop, n k ∈ Finset.Ico 1 B :=
        ((Filter.frequently_atTop.mpr hB).and_eventually hn_pos).mono fun _ ⟨hkB, hk0⟩ ↦
          Finset.mem_Ico.mpr ⟨hk0, hkB⟩
      obtain ⟨N, hNIco, hfreqN⟩ := exists_frequently_eq_of_frequently_mem_finset' hfreqIco
      have hN_pos : 0 < N := (Finset.mem_Ico.mp hNIco).1
      have hocc_eq : ∀ {z : X} {γ : ProbabilityMeasure X},
          IsQuasiGenericPoint n T z γ → (γ : Measure X) = occupationMeasure (fun j ↦ T^[j] z) N :=
        fun {z γ} hz ↦ by
          have h1 : γ = occupationProbMeasure (fun j ↦ T^[j] z) (N - 1) :=
            eq_of_tendsto_of_frequently_eq'
              (isQuasiGenericPoint_iff_tendsto_occupationProbMeasure.mp hz).2
              (hfreqN.mono fun _ hk ↦ by rw [hk])
          rw [h1, coe_occupationProbMeasure, Nat.sub_add_cancel hN_pos]
      have hx_per : T^[N] x = x :=
        iterate_eq_self_of_occupationMeasure_invariant hT hN_pos hμ_inv0 (hocc_eq hx_qg)
      have hseq_per : ∀ m, T^[N] (x_seq m) = x_seq m := fun m ↦
        iterate_eq_self_of_occupationMeasure_invariant hT hN_pos (hμ_inv m) (hocc_eq (hqg m))
      let n' : ℕ → ℕ := fun k ↦ (k + 1) * N
      have hn'_top : Tendsto n' atTop atTop :=
        tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_right (k + 1) hN_pos)
          (tendsto_add_atTop_nat 1)
      have hqg_n' : ∀ {z : X} {γ : ProbabilityMeasure X},
          (γ : Measure X) = occupationMeasure (fun j ↦ T^[j] z) N → T^[N] z = z →
          IsQuasiGenericPoint n' T z γ := fun {z γ} hγ_occ hz_per ↦ by
        rw [isQuasiGenericPoint_iff]; intro f
        have hper_f : ∀ j, f (T^[j + N] z) = f (T^[j] z) := fun j ↦ by
          rw [Function.iterate_add_apply, hz_per]
        have hrhs : ∫ y, f y ∂(γ : Measure X) =
            (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, f (T^[j] z) := by
          rw [hγ_occ, integral_occupationMeasure_real_of_stronglyMeasurable _ N
            f.continuous.stronglyMeasurable]
        rw [hrhs]
        exact tendsto_const_nhds.congr fun k ↦ (avg_mul_of_periodic hN_pos hper_f k).symm
      have hconv' : Tendsto (fun m ↦ orbitBesicovitchDistAlong n' T (x_seq m) x) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
          (fun m ↦ orbitBesicovitchDistAlong_nonneg n' T (x_seq m) x) fun m ↦ ?_
        have hper_d : ∀ j, dist (T^[j + N] (x_seq m)) (T^[j + N] x) =
            dist (T^[j] (x_seq m)) (T^[j] x) := fun j ↦ by
          rw [Function.iterate_add_apply, Function.iterate_add_apply, hseq_per m, hx_per]
        let c : ℝ := (∑ j ∈ Finset.range N, dist (T^[j] (x_seq m)) (T^[j] x)) / (N : ℝ)
        have hn'_eq : orbitBesicovitchDistAlong n' T (x_seq m) x = c := by
          rw [orbitBesicovitchDistAlong_def, besicovitchDistAlong_def]
          refine (tendsto_const_nhds (x := c)).limsup_eq.symm.trans (limsup_congr
            (Eventually.of_forall fun k ↦ ?_)) |> Eq.symm
          rw [div_eq_inv_mul, avg_mul_of_periodic hN_pos hper_d k, ← div_eq_inv_mul]
        rw [hn'_eq, orbitBesicovitchDistAlong_def, besicovitchDistAlong_def]
        have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦
            (∑ j ∈ Finset.range (n k), dist (T^[j] (x_seq m)) (T^[j] x)) / (n k : ℝ)) := by
          refine isBoundedUnder_of ⟨Metric.diam (Set.univ : Set X), fun k ↦ ?_⟩
          rcases eq_or_ne (n k) 0 with hk0 | hk0
          · simp [hk0, Metric.diam_nonneg]
          · rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0))]
            have hbddX := Bornology.isBounded_univ.mpr (inferInstance : BoundedSpace X)
            exact (Finset.sum_le_sum fun _ _ ↦
              Metric.dist_le_diam_of_mem hbddX (Set.mem_univ _) (Set.mem_univ _)).trans_eq
                (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm])
        exact le_limsup_of_frequently_le (hfreqN.mono fun k hk ↦ by rw [hk]) hbdd
      exact exists_indexedJoining_isMeasureFactor_of_tendsto_atTop hT hn'_top
        (hqg_n' (hocc_eq hx_qg) hx_per) (fun m ↦ hqg_n' (hocc_eq (hqg m)) (hseq_per m)) hconv'
  refine ⟨μ, hμ_inv0, hx_qg, hex_join, fun hμ_erg ↦ ?_⟩
  obtain ⟨ν₀, hν₀_mem, hν₀_fac⟩ := hex_join
  have hν₀ := mem_indexedJoinings_iff.mp hν₀_mem
  have _ : IsProbabilityMeasure ν₀ := hν₀.isProbabilityMeasure
  let Ω := ℕ → X
  let T_inf : Ω → Ω := fun ω m ↦ T (ω m)
  have hT_inf_mp : MeasurePreserving T_inf ν₀ ν₀ := hν₀.measurePreserving_pi fun _ ↦ hT.measurable
  have hμ0_erg : Ergodic T (μ : Measure X) := mem_ergodicProbMeasures_iff.mp (hμ_erg_imp hμ_erg)
  obtain ⟨π, hπ_mp, hπ_semi⟩ := isMeasureFactor_iff.mp hν₀_fac
  have hae_mp := ae_measurePreserving_ergodicComponentKernel hT_inf_mp
  have hae_erg := ae_ergodic_ergodicComponentKernel hT_inf_mp
  have hae_π := ae_map_ergodicComponentKernel_eq_of_ergodic hT_inf_mp hT.measurable hμ0_erg
    hπ_mp hπ_semi
  have hae_coords : ∀ᵐ ω ∂ν₀, ∀ m : ℕ,
      MeasurePreserving (Function.eval m) (ergodicComponentKernel ν₀ T_inf ω)
        (μ_seq m : Measure X) := by
    refine ae_all_iff.mpr fun m ↦ ?_
    have hm := ae_map_ergodicComponentKernel_eq_of_ergodic hT_inf_mp hT.measurable
      (mem_ergodicProbMeasures_iff.mp (hμ_erg m)) (hν₀.measurePreserving_eval m) EventuallyEq.rfl
    filter_upwards [hm] with ω hω using hω.1
  obtain ⟨ω₀, ⟨⟨hmp₀, herg₀⟩, hπ₀_mp, hπ₀_semi⟩, hcoords₀⟩ :=
    (((hae_mp.and hae_erg).and hae_π).and hae_coords).exists
  let ν : Measure Ω := ergodicComponentKernel ν₀ T_inf ω₀
  refine ⟨ν, mem_ergodicIndexedJoinings_iff.mpr
    ⟨isIndexedJoining_iff.mpr ⟨inferInstance, fun m ↦ (hcoords₀ m).map_eq, hmp₀.map_eq⟩, herg₀⟩,
    isMeasureFactor_iff.mpr ⟨π, hπ₀_mp, hπ₀_semi⟩⟩

end JoiningFactorTheorem

/-! ### 5. Joining-Metric to Quasi-Generic Realization -/

/-- Let `T : X → X` be continuous on a compact metric space `X`. If `(μ_seq m)_{m ∈ ℕ}` is a
sequence in `ergodicProbMeasures T` converging in `joiningDist` to `μ ∈ invariantProbMeasures T`,
then there exist points `(x_seq m)_{m ∈ ℕ}`, `x : X`, and a strictly increasing sequence
`n : ℕ → ℕ` of positive integers such that each `x_seq m` is quasi-generic along `n` for `μ_seq m`
and `orbitBesicovitchDistAlong n T (x_seq m) x → 0` as `m → ∞`. -/
theorem exists_quasiGenericPoint_of_tendsto_joiningDist_zero
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {μ_seq : ℕ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X}
    (hμ_erg : ∀ m, μ_seq m ∈ ergodicProbMeasures T)
    (hμ : μ ∈ invariantProbMeasures T)
    (hconv : Tendsto (fun m ↦ joiningDist T (μ_seq m : Measure X) (μ : Measure X)) atTop (𝓝 0)) :
    ∃ (x_seq : ℕ → X) (x : X) (n : ℕ → ℕ),
      StrictMono n ∧ (∀ k, 0 < n k) ∧
      (∀ m, IsQuasiGenericPoint n T (x_seq m) (μ_seq m)) ∧
      Tendsto (fun m ↦ orbitBesicovitchDistAlong n T (x_seq m) x) atTop (𝓝 0) := by
  obtain ⟨x_seq, x, n, hn_mono, hn_pos, hqg, _, hconv'⟩ :=
    exists_quasiGenericPoint_tendsto_orbitBesicovitchDistAlong_of_tendsto_joiningDist
      hT hμ_erg hμ hconv
  exact ⟨x_seq, x, n, hn_mono, hn_pos, hqg, hconv'⟩

end Papers.arxiv_2510_26564

end
