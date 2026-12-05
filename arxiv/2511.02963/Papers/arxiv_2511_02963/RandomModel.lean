module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walner Mendonça, Meysam Miralaei,
   Guilherme O. Mota, "Graphs with asymmetric Ramsey properties", arXiv:2511.02963v1,
   https://arxiv.org/abs/2511.02963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_02963/README.md.
-/

public import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
public import PaperLib.Combinatorics.Hypergraph.LooseHypertreeEnum
public import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Probability.Independence.Map

/-!
# Binomial Random Uniform Hypergraph Model, Disjoint Independence, and Concentration

This module develops the measure-theoretic binomial random `s`-uniform hypergraph
$\mathcal{H}_s(V, p)$ (`Papers.arxiv_2511_02963.binomialRandom`) and its cylinder,
`Finset.bernoulliWeight`, disjoint candidate-family independence, and multiplicative Chernoff
concentration APIs under standard Lean axioms after Walner Mendonça, Meysam Miralaei, and
Guilherme O. Mota, *"Graphs with asymmetric Ramsey properties"*, `arXiv:2511.02963v1`
(`https://arxiv.org/abs/2511.02963v1`):

1. **Carrier structure on `TauCeti.UniformHypergraph s V`**: scoped decidable equality, exact
   cardinality `2 ^ ((Fintype.card V).choose s)`, and scoped comap/discrete measurable instances.
2. **Binomial random hypergraph (`binomialRandom`)**: measurable projection `ofEdgeSet`,
   pushforward of `ProbabilityTheory.setBernoulli`, Dirac boundary laws at `p = 0, 1`,
   `Finset.bernoulliWeight` sum/integral bridges, and two-sided/one-sided cylinder formulas.
3. **Disjoint candidate-family independence**: `restrictEdges`, independence for disjoint
   `ℱ₁, ℱ₂`, and event factorization `(binomialRandom s V p).real (E₁ ∩ E₂)`.
4. **Binomial hyperedge counts and Chernoff bounds**: `Bin(#𝒜, p)` and `Bin(choose |V| s, p)`
   laws, exact expectations, multiplicative Chernoff bounds, and asymptotic concentration on
   `Fin n` when `p n * n ^ s → ∞`, plus a concrete `UniformHypergraph 2 (Fin 3)` witness.

## Main declarations

- `Papers.arxiv_2511_02963.instDecidableEqUniformHypergraph`,
  `Papers.arxiv_2511_02963.card_uniformHypergraph`,
  `Papers.arxiv_2511_02963.instMeasurableSpaceUniformHypergraph`,
  `Papers.arxiv_2511_02963.measurable_coe_edges`,
  `Papers.arxiv_2511_02963.instMeasurableSingletonClassUniformHypergraph`,
  `Papers.arxiv_2511_02963.instDiscreteMeasurableSpaceUniformHypergraph`.
- `Papers.arxiv_2511_02963.ofEdgeSet`, `Papers.arxiv_2511_02963.ofEdgeSet_def`,
  `Papers.arxiv_2511_02963.mem_edges_ofEdgeSet`,
  `Papers.arxiv_2511_02963.measurable_ofEdgeSet`,
  `Papers.arxiv_2511_02963.binomialRandom`, `Papers.arxiv_2511_02963.binomialRandom_def`,
  `Papers.arxiv_2511_02963.binomialRandom_apply`,
  `Papers.arxiv_2511_02963.instIsProbabilityMeasureBinomialRandom`,
  `Papers.arxiv_2511_02963.binomialRandom_zero`, `Papers.arxiv_2511_02963.binomialRandom_one`.
- `Papers.arxiv_2511_02963.binomialRandom_real_subset_inter_disjoint`,
  `Papers.arxiv_2511_02963.binomialRandom_real_subset`,
  `Papers.arxiv_2511_02963.binomialRandom_real_disjoint`,
  `Papers.arxiv_2511_02963.binomialRandom_real_edges_eq_empty`,
  `Papers.arxiv_2511_02963.binomialRandom_real_singleton`,
  `Papers.arxiv_2511_02963.binomialRandom_real_apply_eq_sum_univ`,
  `Papers.arxiv_2511_02963.binomialRandom_real_apply_eq_sum_powerset`,
  `Papers.arxiv_2511_02963.integral_binomialRandom_eq_sum_univ`.
- `Papers.arxiv_2511_02963.restrictEdges`, `Papers.arxiv_2511_02963.restrictEdges_def`,
  `Papers.arxiv_2511_02963.mem_restrictEdges_iff`,
  `Papers.arxiv_2511_02963.indepFun_restrictEdges_binomialRandom`,
  `Papers.arxiv_2511_02963.binomialRandom_real_inter_eq_mul_of_disjoint`.
- `Papers.arxiv_2511_02963.hasLaw_card_inter_binomialRandom`,
  `Papers.arxiv_2511_02963.hasLaw_card_edges_binomialRandom`,
  `Papers.arxiv_2511_02963.integral_card_inter_binomialRandom`,
  `Papers.arxiv_2511_02963.integral_card_edges_binomialRandom`,
  `Papers.arxiv_2511_02963.binomialRandom_real_card_inter_le_one_sub_mul_le_exp`,
  `Papers.arxiv_2511_02963.binomialRandom_real_card_inter_le_half_mul_le_exp`,
  `Papers.arxiv_2511_02963.binomialRandom_real_card_edges_ge_one_add_mul_le_exp`,
  `Papers.arxiv_2511_02963.binomialRandom_real_card_edges_le_one_sub_mul_le_exp`,
  `Papers.arxiv_2511_02963.tendsto_binomialRandom_card_edges_approx`,
  `Papers.arxiv_2511_02963.tendsto_binomialRandom_card_edges_le_three_quarters`,
  `Papers.arxiv_2511_02963.tendsto_binomialRandom_card_edges_le_half`,
  `Papers.arxiv_2511_02963.nontrivial_and_binomialRandom_fin_three`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.02963v1`):
- Binomial random `s`-uniform hypergraph $\mathcal{H}_s(n, p)$ (`lines 362–368`): `ofEdgeSet`,
  `binomialRandom`, cylinder formulas, and `Finset.bernoulliWeight` sum/integral identities.
- Disjoint candidate-family independence and Chernoff lower-tail bound (`lines 467–492`):
  `restrictEdges`,
  `indepFun_restrictEdges_binomialRandom`, `binomialRandom_real_inter_eq_mul_of_disjoint`,
  `hasLaw_card_inter_binomialRandom`, and `binomialRandom_real_card_inter_le_half_mul_le_exp`.
- High-probability edge-count concentration (`lines 483–484, 652–654`):
  `tendsto_binomialRandom_card_edges_approx`,
  `tendsto_binomialRandom_card_edges_le_three_quarters`, and
  `tendsto_binomialRandom_card_edges_le_half`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02963

open TauCeti TauCeti.UniformHypergraph MeasureTheory ProbabilityTheory Finset
open scoped Finset ProbabilityTheory unitInterval

/-! ### 1. Finite and Measurable Carrier Structure on `UniformHypergraph s V` -/

/-- Scoped decidable equality on `UniformHypergraph s V` induced from equality of hyperedge
finsets when vertex equality on `V` is decidable. -/
scoped instance instDecidableEqUniformHypergraph (s : ℕ) (V : Type*) [DecidableEq V] :
    DecidableEq (UniformHypergraph s V) :=
  fun H G ↦ decidable_of_iff (H.edges = G.edges) ⟨UniformHypergraph.ext, congrArg edges⟩

/-- On a finite vertex type `V`, the number of `s`-uniform hypergraphs on `V` equals
`2 ^ ((Fintype.card V).choose s)`. -/
theorem card_uniformHypergraph (s : ℕ) (V : Type*) [Fintype V] :
    Fintype.card (UniformHypergraph s V) = 2 ^ ((Fintype.card V).choose s) := by
  let e : UniformHypergraph s V ≃ {E : Finset (Finset V) // E ∈ (complete s V).edges.powerset} :=
    { toFun := fun H ↦ ⟨H.edges, Finset.mem_powerset.mpr fun f hf ↦
        mem_edges_complete.mpr (H.edge_card f hf)⟩
      invFun := fun G ↦ ⟨G.1, fun _ hf ↦ mem_edges_complete.mp (Finset.mem_powerset.mp G.2 hf)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powerset, card_edges_complete]

/-- Scoped measurable structure on `UniformHypergraph s V`, pulled back from the product
measurable space on `Set (Finset V)` along `H ↦ (H.edges : Set (Finset V))`. -/
scoped instance instMeasurableSpaceUniformHypergraph (s : ℕ) (V : Type*) :
    MeasurableSpace (UniformHypergraph s V) :=
  MeasurableSpace.comap (fun H : UniformHypergraph s V ↦ (H.edges : Set (Finset V))) inferInstance

/-- Coercing the edge finset of an `s`-uniform hypergraph to `Set (Finset V)` is measurable. -/
theorem measurable_coe_edges {s : ℕ} {V : Type*} :
    Measurable (fun H : UniformHypergraph s V ↦ (H.edges : Set (Finset V))) :=
  comap_measurable _

/-- On a finite vertex type `V`, every singleton `{H₀}` in `UniformHypergraph s V` is measurable
as the preimage of a finite two-sided cylinder in `Set (Finset V)`. -/
scoped instance instMeasurableSingletonClassUniformHypergraph (s : ℕ) (V : Type*) [Finite V] :
    MeasurableSingletonClass (UniformHypergraph s V) where
  measurableSet_singleton H₀ := by
    classical
    let _ : Fintype V := Fintype.ofFinite V
    let C : Finset (Finset V) := (complete s V).edges \ H₀.edges
    let cyl : Set (Set (Finset V)) :=
      {S | (H₀.edges : Set (Finset V)) ⊆ S ∧ Disjoint (C : Set (Finset V)) S}
    have hcyl : MeasurableSet cyl :=
      (ProbabilityTheory.measurableSet_subset_finset H₀.edges).inter
        (ProbabilityTheory.measurableSet_disjoint_finset C)
    have hpre : (fun H : UniformHypergraph s V ↦ (H.edges : Set (Finset V))) ⁻¹' cyl = {H₀} := by
      ext H
      simp only [cyl, Set.mem_preimage, Set.mem_ofPred_eq, Finset.coe_subset, Finset.disjoint_coe,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨hsub, hdisj⟩ ↦ UniformHypergraph.ext (Subset.antisymm ?_ hsub), ?_⟩
      · intro e he
        have he_comp : e ∈ (complete s V).edges := mem_edges_complete.mpr (H.edge_card e he)
        exact Classical.byContradiction fun he_not ↦
          Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨he_comp, he_not⟩) he
      · rintro rfl
        exact ⟨Subset.rfl, disjoint_sdiff_self_left⟩
    exact hpre ▸ hcyl.preimage measurable_coe_edges

/-- On a finite vertex type `V`, `UniformHypergraph s V` carries a discrete measurable space. -/
scoped instance instDiscreteMeasurableSpaceUniformHypergraph (s : ℕ) (V : Type*) [Finite V] :
    DiscreteMeasurableSpace (UniformHypergraph s V) := by
  let _ : Fintype V := Fintype.ofFinite V
  exact inferInstance

/-! ### 2. Binomial Random Uniform Hypergraph Measure (`binomialRandom`) -/

/-- Constructs an `s`-uniform hypergraph on a finite vertex type `V` from a candidate subset
`S : Set (Finset V)` by retaining all `s`-element finsets belonging to `S`. -/
noncomputable def ofEdgeSet (s : ℕ) (V : Type*) [Fintype V] (S : Set (Finset V)) :
    UniformHypergraph s V where
  edges := @Finset.filter (Finset V) (· ∈ S) (Classical.decPred _) (complete s V).edges
  edge_card _ he := mem_edges_complete.mp
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he).1

/-- Definitional unfolding of `ofEdgeSet`. -/
theorem ofEdgeSet_def (s : ℕ) (V : Type*) [Fintype V] (S : Set (Finset V)) :
    ofEdgeSet s V S =
      ⟨@Finset.filter (Finset V) (· ∈ S) (Classical.decPred _) (complete s V).edges,
        fun _ he ↦ mem_edges_complete.mp
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he).1⟩ := by rfl

/-- A finset `e` is a hyperedge of `ofEdgeSet s V S` if and only if `#e = s` and `e ∈ S`. -/
@[simp, grind =]
theorem mem_edges_ofEdgeSet {s : ℕ} {V : Type*} [Fintype V] {S : Set (Finset V)} {e : Finset V} :
    e ∈ (ofEdgeSet s V S).edges ↔ #e = s ∧ e ∈ S := by
  simp [ofEdgeSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- Projecting the empty edge set gives `UniformHypergraph.empty s V`. -/
@[simp]
theorem ofEdgeSet_empty (s : ℕ) (V : Type*) [Fintype V] :
    ofEdgeSet s V ∅ = UniformHypergraph.empty s V := by
  ext e; simp

/-- Projecting `Set.univ` gives `complete s V`. -/
@[simp]
theorem ofEdgeSet_univ (s : ℕ) (V : Type*) [Fintype V] :
    ofEdgeSet s V Set.univ = complete s V := by
  ext e; simp

/-- Projecting the coerced edge finset of any `H : UniformHypergraph s V` recovers `H`. -/
@[simp]
theorem ofEdgeSet_coe_edges {s : ℕ} {V : Type*} [Fintype V] (H : UniformHypergraph s V) :
    ofEdgeSet s V (H.edges : Set (Finset V)) = H := by
  ext e
  simp only [mem_edges_ofEdgeSet, Finset.mem_coe, and_iff_right_iff_imp]
  exact fun he ↦ H.edge_card e he

/-- Projecting the coerced edge finset of `complete s V` gives `complete s V`. -/
theorem ofEdgeSet_complete_edges (s : ℕ) (V : Type*) [Fintype V] :
    ofEdgeSet s V ((complete s V).edges : Set (Finset V)) = complete s V :=
  ofEdgeSet_coe_edges (complete s V)

private lemma coe_edges_ofEdgeSet (s : ℕ) (V : Type*) [Fintype V] (S : Set (Finset V)) :
    ((ofEdgeSet s V S).edges : Set (Finset V)) = S ∩ ((complete s V).edges : Set (Finset V)) := by
  ext e; simp [and_comm]

/-- The projection `ofEdgeSet s V : Set (Finset V) → UniformHypergraph s V` is measurable. -/
@[fun_prop]
theorem measurable_ofEdgeSet (s : ℕ) (V : Type*) [Fintype V] : Measurable (ofEdgeSet s V) := by
  rintro t ⟨t', ht', rfl⟩
  have hpre : ofEdgeSet s V ⁻¹'
      ((fun H : UniformHypergraph s V ↦ (H.edges : Set (Finset V))) ⁻¹' t') =
      (fun S : Set (Finset V) ↦ S ∩ ((complete s V).edges : Set (Finset V))) ⁻¹' t' := by
    ext S; simp [coe_edges_ofEdgeSet]
  exact hpre ▸ ht'.preimage (ProbabilityTheory.measurable_inter_const _)

/-- The **binomial random `s`-uniform hypergraph** probability measure $\mathcal{H}_s(V, p)$ on a
finite vertex type `V` with parameter `p : unitInterval`, pushing forward
`ProbabilityTheory.setBernoulli ((complete s V).edges : Set (Finset V)) p` via `ofEdgeSet s V`. -/
noncomputable def binomialRandom (s : ℕ) (V : Type*) [Fintype V] (p : unitInterval) :
    Measure (UniformHypergraph s V) :=
  (ProbabilityTheory.setBernoulli ((complete s V).edges : Set (Finset V)) p).map (ofEdgeSet s V)

/-- Definitional unfolding of `binomialRandom`. -/
theorem binomialRandom_def (s : ℕ) (V : Type*) [Fintype V] (p : unitInterval) :
    binomialRandom s V p =
      (ProbabilityTheory.setBernoulli ((complete s V).edges : Set (Finset V)) p).map
        (ofEdgeSet s V) := by rfl

/-- Evaluation of `binomialRandom s V p` on any event `E : Set (UniformHypergraph s V)`. -/
theorem binomialRandom_apply {s : ℕ} {V : Type*} [Fintype V] (p : unitInterval)
    (E : Set (UniformHypergraph s V)) :
    binomialRandom s V p E =
      ProbabilityTheory.setBernoulli ((complete s V).edges : Set (Finset V)) p
        (ofEdgeSet s V ⁻¹' E) :=
  Measure.map_apply (measurable_ofEdgeSet s V) MeasurableSet.of_discrete

/-- `binomialRandom s V p` is a probability measure. -/
instance instIsProbabilityMeasureBinomialRandom (s : ℕ) (V : Type*) [Fintype V]
    (p : unitInterval) : IsProbabilityMeasure (binomialRandom s V p) :=
  ⟨by rw [binomialRandom_def, Measure.map_apply (measurable_ofEdgeSet s V) .univ,
        Set.preimage_univ, measure_univ]⟩

/-- At `p = 0`, `binomialRandom s V 0` is the Dirac mass at `UniformHypergraph.empty s V`. -/
@[simp]
theorem binomialRandom_zero (s : ℕ) (V : Type*) [Fintype V] :
    binomialRandom s V 0 = Measure.dirac (UniformHypergraph.empty s V) := by
  rw [binomialRandom_def, ProbabilityTheory.setBernoulli_zero,
    Measure.map_dirac' (measurable_ofEdgeSet s V), ofEdgeSet_empty]

/-- At `p = 1`, `binomialRandom s V 1` is the Dirac point mass at `complete s V`. -/
@[simp]
theorem binomialRandom_one (s : ℕ) (V : Type*) [Fintype V] :
    binomialRandom s V 1 = Measure.dirac (complete s V) := by
  rw [binomialRandom_def, ProbabilityTheory.setBernoulli_one,
    Measure.map_dirac' (measurable_ofEdgeSet s V), ofEdgeSet_complete_edges]

/-! ### Cylinder Laws and `Finset.bernoulliWeight` Bridges -/

/-- Exact real probability of a two-sided hyperedge cylinder
`{H | B ⊆ H.edges ∧ Disjoint C H.edges}` under `binomialRandom s V p` for disjoint subsets `B, C`
of `(complete s V).edges`. -/
theorem binomialRandom_real_subset_inter_disjoint {s : ℕ} {V : Type*} [Fintype V]
    (p : unitInterval) {B C : Finset (Finset V)} (hB : B ⊆ (complete s V).edges)
    (hC : C ⊆ (complete s V).edges) (hBC : Disjoint B C) :
    (binomialRandom s V p).real {H | B ⊆ H.edges ∧ Disjoint C H.edges} =
      (p : ℝ) ^ #B * (1 - (p : ℝ)) ^ #C := by
  rw [binomialRandom_def,
    map_measureReal_apply (measurable_ofEdgeSet s V) MeasurableSet.of_discrete]
  have hpre : ofEdgeSet s V ⁻¹' {H : UniformHypergraph s V | B ⊆ H.edges ∧ Disjoint C H.edges} =
      {S : Set (Finset V) | (B : Set (Finset V)) ⊆ S ∧ Disjoint (C : Set (Finset V)) S} := by
    ext S
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.subset_iff, mem_edges_ofEdgeSet,
      Finset.disjoint_left, Set.subset_def, Finset.mem_coe, Set.disjoint_left]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun e he ↦ (h1 he).2,
        fun e heC heS ↦ h2 heC ⟨mem_edges_complete.mp (hC heC), heS⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun e he ↦ ⟨mem_edges_complete.mp (hB he), h1 e he⟩,
        fun e heC heS ↦ h2 heC heS.2⟩⟩
  rw [hpre]
  exact ProbabilityTheory.setBernoulli_real_subset_inter_disjoint_finset p
    (Finset.coe_subset.mpr hB) (Finset.coe_subset.mpr hC) hBC

/-- Exact real probability of the inclusion cylinder `{H | B ⊆ H.edges}` under
`binomialRandom s V p` when `B ⊆ (complete s V).edges`. -/
theorem binomialRandom_real_subset {s : ℕ} {V : Type*} [Fintype V] (p : unitInterval)
    {B : Finset (Finset V)} (hB : B ⊆ (complete s V).edges) :
    (binomialRandom s V p).real {H | B ⊆ H.edges} = (p : ℝ) ^ #B := by
  simpa using binomialRandom_real_subset_inter_disjoint p hB (Finset.empty_subset _)
    (Finset.disjoint_empty_right B)

/-- Exact real probability of the disjointness cylinder `{H | Disjoint C H.edges}` under
`binomialRandom s V p` when `C ⊆ (complete s V).edges`. -/
theorem binomialRandom_real_disjoint {s : ℕ} {V : Type*} [Fintype V] (p : unitInterval)
    {C : Finset (Finset V)} (hC : C ⊆ (complete s V).edges) :
    (binomialRandom s V p).real {H | Disjoint C H.edges} = (1 - (p : ℝ)) ^ #C := by
  simpa using binomialRandom_real_subset_inter_disjoint p (Finset.empty_subset _) hC
    (Finset.disjoint_empty_left C)

/-- Exact real probability that `binomialRandom s V p` has no hyperedges:
`(1 - p) ^ ((Fintype.card V).choose s)`. -/
theorem binomialRandom_real_edges_eq_empty (s : ℕ) (V : Type*) [Fintype V] (p : unitInterval) :
    (binomialRandom s V p).real {H | H.edges = ∅} =
      (1 - (p : ℝ)) ^ ((Fintype.card V).choose s) := by
  have heq : {H : UniformHypergraph s V | H.edges = ∅} =
      {H : UniformHypergraph s V | Disjoint (complete s V).edges H.edges} := by
    ext H
    simp only [Set.mem_ofPred_eq, Finset.disjoint_left, mem_edges_complete]
    exact ⟨fun h _ _ he ↦ by simp [h] at he,
      fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ h (H.edge_card e he) he⟩
  rw [heq, binomialRandom_real_disjoint p Subset.rfl, card_edges_complete]

/-- Exact singleton mass of any `H : UniformHypergraph s V` under `binomialRandom s V p`, given by
`Finset.bernoulliWeight` relative to `(complete s V).edges`. -/
theorem binomialRandom_real_singleton {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (H : UniformHypergraph s V) :
    (binomialRandom s V p).real {H} =
      Finset.bernoulliWeight (p : ℝ) (complete s V).edges H.edges := by
  have hH : H.edges ⊆ (complete s V).edges := fun e he ↦ mem_edges_complete.mpr (H.edge_card e he)
  have hset : ({H} : Set (UniformHypergraph s V)) =
      {G : UniformHypergraph s V |
        H.edges ⊆ G.edges ∧ Disjoint ((complete s V).edges \ H.edges) G.edges} := by
    ext G
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨hsub, hdisj⟩ ↦ UniformHypergraph.ext (Subset.antisymm ?_ hsub)⟩
    · rintro rfl; exact ⟨Subset.rfl, disjoint_sdiff_self_left⟩
    · intro e he
      have he_comp : e ∈ (complete s V).edges := mem_edges_complete.mpr (G.edge_card e he)
      exact Classical.byContradiction fun he_not ↦
        Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨he_comp, he_not⟩) he
  rw [hset, binomialRandom_real_subset_inter_disjoint p hH Finset.sdiff_subset
    disjoint_sdiff_self_right, Finset.bernoulliWeight_def]

/-- Exact real measure of any event `E : Set (UniformHypergraph s V)` under `binomialRandom s V p`
as a finite sum of indicator-weighted `Finset.bernoulliWeight` terms over
`UniformHypergraph s V`. -/
theorem binomialRandom_real_apply_eq_sum_univ {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (E : Set (UniformHypergraph s V)) :
    (binomialRandom s V p).real E =
      ∑ H : UniformHypergraph s V,
        Set.indicator E
          (fun H ↦ Finset.bernoulliWeight (p : ℝ) (complete s V).edges H.edges) H := by
  classical
  let S : Finset (UniformHypergraph s V) := Finset.univ.filter (· ∈ E)
  have hE : E = ⋃ H ∈ S, ({H} : Set (UniformHypergraph s V)) := by ext H; simp [S]
  have hdisj : (S : Set (UniformHypergraph s V)).PairwiseDisjoint
      (fun H : UniformHypergraph s V ↦ ({H} : Set (UniformHypergraph s V))) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hE, measureReal_biUnion_finset hdisj (fun H _ ↦ measurableSet_singleton H)]
  simp_rw [binomialRandom_real_singleton, S, Finset.sum_filter]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  by_cases hH : H ∈ E <;> simp [hH]

/-- Exact real probability of `{H | P H}` under `binomialRandom s V p` expressed as a sum over
`(complete s V).edges.powerset.attach`. -/
theorem binomialRandom_real_apply_eq_sum_powerset {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (P : UniformHypergraph s V → Prop) [DecidablePred P] :
    (binomialRandom s V p).real {H | P H} =
      ∑ G ∈ (complete s V).edges.powerset.attach,
        if P ⟨G.1, fun _ he ↦ mem_edges_complete.mp (Finset.mem_powerset.mp G.2 he)⟩
        then Finset.bernoulliWeight (p : ℝ) (complete s V).edges G.1 else 0 := by
  rw [binomialRandom_real_apply_eq_sum_univ]
  symm
  refine Finset.sum_bij
    (fun G _ ↦ (⟨G.1, fun _ he ↦ mem_edges_complete.mp (Finset.mem_powerset.mp G.2 he)⟩ :
      UniformHypergraph s V))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hEq ↦ Subtype.ext (congrArg edges hEq))
    (fun H _ ↦ ⟨⟨H.edges, Finset.mem_powerset.mpr fun e he ↦
      mem_edges_complete.mpr (H.edge_card e he)⟩, Finset.mem_attach _ _, rfl⟩)
    fun G _ ↦ ?_
  by_cases hP : P ⟨G.1, fun _ he ↦ mem_edges_complete.mp (Finset.mem_powerset.mp G.2 he)⟩ <;>
    simp [hP]

/-- Bochner integral of any real observable `φ : UniformHypergraph s V → ℝ` against
`binomialRandom s V p` as a finite sum weighted by `Finset.bernoulliWeight`. -/
theorem integral_binomialRandom_eq_sum_univ {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (φ : UniformHypergraph s V → ℝ) :
    ∫ H, φ H ∂(binomialRandom s V p) =
      ∑ H : UniformHypergraph s V,
        Finset.bernoulliWeight (p : ℝ) (complete s V).edges H.edges * φ H := by
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun H _ ↦ by rw [binomialRandom_real_singleton, smul_eq_mul]

/-! ### 3. Disjoint Candidate-Family Independence -/

/-- Restricts the hyperedges of `H : UniformHypergraph s V` to a candidate finset family
`ℱ : Finset (Finset V)` via intersection `H.edges ∩ ℱ`. -/
def restrictEdges {s : ℕ} {V : Type*} [DecidableEq V] (ℱ : Finset (Finset V))
    (H : UniformHypergraph s V) : Finset (Finset V) :=
  H.edges ∩ ℱ

/-- Definitional unfolding of `restrictEdges`. -/
theorem restrictEdges_def {s : ℕ} {V : Type*} [DecidableEq V] (ℱ : Finset (Finset V))
    (H : UniformHypergraph s V) : restrictEdges ℱ H = H.edges ∩ ℱ := by rfl

/-- Membership characterization for `restrictEdges`. -/
@[simp, grind =]
theorem mem_restrictEdges_iff {s : ℕ} {V : Type*} [DecidableEq V] {ℱ : Finset (Finset V)}
    {H : UniformHypergraph s V} {e : Finset V} :
    e ∈ restrictEdges ℱ H ↔ e ∈ H.edges ∧ e ∈ ℱ :=
  Finset.mem_inter

/-- Restricting hyperedges to disjoint candidate families `ℱ₁` and `ℱ₂` yields independent random
variables under `binomialRandom s V p`. -/
theorem indepFun_restrictEdges_binomialRandom {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) {ℱ₁ ℱ₂ : Finset (Finset V)} (hdisj : Disjoint ℱ₁ ℱ₂) :
    ProbabilityTheory.IndepFun (restrictEdges (s := s) ℱ₁) (restrictEdges (s := s) ℱ₂)
      (binomialRandom s V p) := by
  rw [binomialRandom_def]
  refine (ProbabilityTheory.indepFun_map_iff_comp (measurable_ofEdgeSet s V).aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).mpr ?_
  let toFin : Finset (Finset V) → Set (Finset V) → Finset (Finset V) := fun ℱ T ↦
    @Finset.filter (Finset V) (· ∈ T) (Classical.decPred _) ((complete s V).edges ∩ ℱ)
  have hm_toFin (ℱ : Finset (Finset V)) : Measurable (toFin ℱ) := by
    rw [measurable_finset_iff]; intro a
    by_cases ha : a ∈ (complete s V).edges ∩ ℱ
    · have heq : (fun T : Set (Finset V) ↦ a ∈ toFin ℱ T) = fun T ↦ a ∈ T := by
        ext T; simp [toFin, @Finset.mem_filter _ _ (Classical.decPred _), ha]
      exact heq ▸ measurable_set_mem a
    · have heq : (fun T : Set (Finset V) ↦ a ∈ toFin ℱ T) = fun _ ↦ False := by
        ext T; simp [toFin, @Finset.mem_filter _ _ (Classical.decPred _), ha]
      exact heq ▸ measurable_const
  have hcomp (ℱ : Finset (Finset V)) :
      restrictEdges (s := s) ℱ ∘ ofEdgeSet s V =
        toFin ℱ ∘ (fun S : Set (Finset V) ↦ S ∩ (ℱ : Set (Finset V))) := by
    funext S; ext e
    simp only [Function.comp_apply, mem_restrictEdges_iff, mem_edges_ofEdgeSet, toFin,
      @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_inter, mem_edges_complete,
      Set.mem_inter_iff, Finset.mem_coe]
    tauto
  rw [hcomp ℱ₁, hcomp ℱ₂]
  exact (ProbabilityTheory.indepFun_inter_setBernoulli
    ((complete s V).edges : Set (Finset V)) p (Finset.disjoint_coe.mpr hdisj)).comp
      (hm_toFin ℱ₁) (hm_toFin ℱ₂)

/-- **Disjoint candidate-family event factorization**: if `E₁` depends only on `H.edges ∩ ℱ₁`,
`E₂` depends only on `H.edges ∩ ℱ₂`, and `Disjoint ℱ₁ ℱ₂`, then `E₁` and `E₂` are independent
events under `binomialRandom s V p`. -/
theorem binomialRandom_real_inter_eq_mul_of_disjoint {s : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (p : unitInterval) {ℱ₁ ℱ₂ : Finset (Finset V)}
    {E₁ E₂ : Set (UniformHypergraph s V)} (hdisj : Disjoint ℱ₁ ℱ₂)
    (hE₁ : ∀ H₁ H₂ : UniformHypergraph s V,
      H₁.edges ∩ ℱ₁ = H₂.edges ∩ ℱ₁ → (H₁ ∈ E₁ ↔ H₂ ∈ E₁))
    (hE₂ : ∀ H₁ H₂ : UniformHypergraph s V,
      H₁.edges ∩ ℱ₂ = H₂.edges ∩ ℱ₂ → (H₁ ∈ E₂ ↔ H₂ ∈ E₂)) :
    (binomialRandom s V p).real (E₁ ∩ E₂) =
      (binomialRandom s V p).real E₁ * (binomialRandom s V p).real E₂ := by
  have hind := indepFun_restrictEdges_binomialRandom (s := s) p hdisj
  let A₁ : Set (Finset (Finset V)) := restrictEdges (s := s) ℱ₁ '' E₁
  let A₂ : Set (Finset (Finset V)) := restrictEdges (s := s) ℱ₂ '' E₂
  have hpre₁ : restrictEdges (s := s) ℱ₁ ⁻¹' A₁ = E₁ := by
    ext H; simp only [Set.mem_preimage, A₁, Set.mem_image, restrictEdges_def]
    exact ⟨fun ⟨H', hH', hEq⟩ ↦ (hE₁ H' H hEq).mp hH', fun hH ↦ ⟨H, hH, rfl⟩⟩
  have hpre₂ : restrictEdges (s := s) ℱ₂ ⁻¹' A₂ = E₂ := by
    ext H; simp only [Set.mem_preimage, A₂, Set.mem_image, restrictEdges_def]
    exact ⟨fun ⟨H', hH', hEq⟩ ↦ (hE₂ H' H hEq).mp hH', fun hH ↦ ⟨H, hH, rfl⟩⟩
  have hmeas_eq := hind.measure_inter_preimage_eq_mul (s := A₁) (t := A₂)
    MeasurableSet.of_discrete MeasurableSet.of_discrete
  rw [hpre₁, hpre₂] at hmeas_eq
  simp only [measureReal_def, hmeas_eq, ENNReal.toReal_mul]

/-! ### 4. Binomial Hyperedge Counts and Multiplicative Chernoff Concentration -/

/-- For any candidate family `𝒜 ⊆ (complete s V).edges`, `#(H.edges ∩ 𝒜)` has the native
binomial distribution `ProbabilityTheory.binomial #𝒜 p` under `binomialRandom s V p`. -/
theorem hasLaw_card_inter_binomialRandom {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) {𝒜 : Finset (Finset V)} (h𝒜 : 𝒜 ⊆ (complete s V).edges) :
    ProbabilityTheory.HasLaw (fun H : UniformHypergraph s V ↦ #(H.edges ∩ 𝒜))
      (ProbabilityTheory.binomial #𝒜 p) (binomialRandom s V p) := by
  refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  rw [binomialRandom_def, Measure.map_map Measurable.of_discrete (measurable_ofEdgeSet s V)]
  have hcomp : (fun H : UniformHypergraph s V ↦ #(H.edges ∩ 𝒜)) ∘ ofEdgeSet s V =
      Set.ncard ∘ (fun S : Set (Finset V) ↦ S ∩ (𝒜 : Set (Finset V))) := by
    funext S; simp only [Function.comp_apply]
    rw [← Set.ncard_coe_finset ((ofEdgeSet s V S).edges ∩ 𝒜)]
    congr 1; ext e
    simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, mem_edges_ofEdgeSet]
    exact ⟨fun ⟨⟨_, heS⟩, heA⟩ ↦ ⟨heS, heA⟩,
      fun ⟨heS, heA⟩ ↦ ⟨⟨mem_edges_complete.mp (h𝒜 heA), heS⟩, heA⟩⟩
  have huA : ((complete s V).edges : Set (Finset V)) ∩ (𝒜 : Set (Finset V)) =
      (𝒜 : Set (Finset V)) := Set.inter_eq_right.mpr (Finset.coe_subset.mpr h𝒜)
  rw [hcomp, ← Measure.map_map (by fun_prop) (ProbabilityTheory.measurable_inter_const _),
    ProbabilityTheory.map_inter_setBernoulli, huA]
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [ProbabilityTheory.map_ncard_setBernoulli_singleton 𝒜.finite_toSet p k,
    Set.ncard_coe_finset, ProbabilityTheory.binomial_singleton]

/-- Total hyperedge count `#H.edges` has the native binomial distribution
`ProbabilityTheory.binomial ((Fintype.card V).choose s) p` under `binomialRandom s V p`. -/
theorem hasLaw_card_edges_binomialRandom (s : ℕ) (V : Type*) [Fintype V] (p : unitInterval) :
    ProbabilityTheory.HasLaw (fun H : UniformHypergraph s V ↦ #H.edges)
      (ProbabilityTheory.binomial ((Fintype.card V).choose s) p) (binomialRandom s V p) := by
  classical
  have hlaw := hasLaw_card_inter_binomialRandom (s := s) (V := V) p
    (𝒜 := (complete s V).edges) Subset.rfl
  have heq : (fun H : UniformHypergraph s V ↦ #(H.edges ∩ (complete s V).edges)) =
      fun H ↦ #H.edges := by
    funext H; congr 1
    exact Finset.inter_eq_left.mpr fun e he ↦ mem_edges_complete.mpr (H.edge_card e he)
  rwa [heq, card_edges_complete] at hlaw

/-- Exact expected hyperedge count inside `𝒜 ⊆ (complete s V).edges`:
`∫ H, (#(H.edges ∩ 𝒜) : ℝ) ∂(binomialRandom s V p) = p * #𝒜`. -/
theorem integral_card_inter_binomialRandom {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) {𝒜 : Finset (Finset V)} (h𝒜 : 𝒜 ⊆ (complete s V).edges) :
    ∫ H, (#(H.edges ∩ 𝒜) : ℝ) ∂(binomialRandom s V p) = (p : ℝ) * (#𝒜 : ℝ) := by
  have hcast : ProbabilityTheory.HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, #𝒜, p) Bin(#𝒜, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  exact ProbabilityTheory.integral_of_hasLaw_binomial
    (hcast.fun_comp (hasLaw_card_inter_binomialRandom p h𝒜))

/-- Exact expected total hyperedge count under `binomialRandom s V p`:
`∫ H, (#H.edges : ℝ) ∂(binomialRandom s V p) = p * ((Fintype.card V).choose s)`. -/
theorem integral_card_edges_binomialRandom (s : ℕ) (V : Type*) [Fintype V] (p : unitInterval) :
    ∫ H, (#H.edges : ℝ) ∂(binomialRandom s V p) =
      (p : ℝ) * ((Fintype.card V).choose s : ℝ) := by
  have hcast : ProbabilityTheory.HasLaw (Nat.cast : ℕ → ℝ)
      Bin(ℝ, (Fintype.card V).choose s, p) Bin((Fintype.card V).choose s, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  exact ProbabilityTheory.integral_of_hasLaw_binomial
    (hcast.fun_comp (hasLaw_card_edges_binomialRandom s V p))

/-- **Multiplicative Chernoff lower-tail bound** for `#(H.edges ∩ 𝒜)` when
`𝒜 ⊆ (complete s V).edges` and `0 ≤ δ`:
`ℙ(#(H.edges ∩ 𝒜) ≤ (1 - δ) * (p * #𝒜)) ≤ exp (-(p * #𝒜) * δ ^ 2 / 2)`. -/
theorem binomialRandom_real_card_inter_le_one_sub_mul_le_exp {s : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (p : unitInterval) {𝒜 : Finset (Finset V)} {δ : ℝ}
    (h𝒜 : 𝒜 ⊆ (complete s V).edges) (hδ : 0 ≤ δ) :
    (binomialRandom s V p).real {H | (#(H.edges ∩ 𝒜) : ℝ) ≤ (1 - δ) * ((p : ℝ) * (#𝒜 : ℝ))} ≤
      Real.exp (-((p : ℝ) * (#𝒜 : ℝ)) * δ ^ 2 / 2) :=
  ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
    (hasLaw_card_inter_binomialRandom p h𝒜) hδ

/-- **`δ = 1 / 2` multiplicative Chernoff lower-tail specialization** for `#(H.edges ∩ 𝒜)`:
`ℙ(#(H.edges ∩ 𝒜) ≤ (p * #𝒜) / 2) ≤ exp (-(p * #𝒜) / 8)`. -/
theorem binomialRandom_real_card_inter_le_half_mul_le_exp {s : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (p : unitInterval) {𝒜 : Finset (Finset V)}
    (h𝒜 : 𝒜 ⊆ (complete s V).edges) :
    (binomialRandom s V p).real {H | (#(H.edges ∩ 𝒜) : ℝ) ≤ ((p : ℝ) * (#𝒜 : ℝ)) / 2} ≤
      Real.exp (-((p : ℝ) * (#𝒜 : ℝ)) / 8) := by
  have h := binomialRandom_real_card_inter_le_one_sub_mul_le_exp p h𝒜
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hset : {H : UniformHypergraph s V | (#(H.edges ∩ 𝒜) : ℝ) ≤ ((p : ℝ) * (#𝒜 : ℝ)) / 2} =
      {H : UniformHypergraph s V |
        (#(H.edges ∩ 𝒜) : ℝ) ≤ (1 - 1 / 2) * ((p : ℝ) * (#𝒜 : ℝ))} := by
    ext H; simp only [Set.mem_ofPred_eq]; constructor <;> intro hle <;> linarith
  have hexp : -((p : ℝ) * (#𝒜 : ℝ)) * (1 / 2 : ℝ) ^ 2 / 2 = -((p : ℝ) * (#𝒜 : ℝ)) / 8 := by ring
  exact hset ▸ h.trans_eq (congrArg Real.exp hexp)

/-- **Multiplicative Chernoff upper-tail bound** for total hyperedges `#H.edges` when
`δ ∈ Set.Icc (0 : ℝ) 1`:
`ℙ((1 + δ) * (p * (card V).choose s) ≤ #H.edges) ≤ exp (-(p * (card V).choose s) * δ ^ 2 / 3)`. -/
theorem binomialRandom_real_card_edges_ge_one_add_mul_le_exp {s : ℕ} {V : Type*} [Fintype V]
    (p : unitInterval) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    (binomialRandom s V p).real
        {H | (1 + δ) * ((p : ℝ) * ((Fintype.card V).choose s : ℝ)) ≤ (#H.edges : ℝ)} ≤
      Real.exp (-((p : ℝ) * ((Fintype.card V).choose s : ℝ)) * δ ^ 2 / 3) :=
  ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial
    (hasLaw_card_edges_binomialRandom s V p) hδ.1 hδ.2

/-- **Multiplicative Chernoff lower-tail bound** for total hyperedges `#H.edges` when `0 ≤ δ`:
`ℙ(#H.edges ≤ (1 - δ) * (p * (card V).choose s)) ≤ exp (-(p * (card V).choose s) * δ ^ 2 / 2)`. -/
theorem binomialRandom_real_card_edges_le_one_sub_mul_le_exp {s : ℕ} {V : Type*} [Fintype V]
    (p : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    (binomialRandom s V p).real
        {H | (#H.edges : ℝ) ≤ (1 - δ) * ((p : ℝ) * ((Fintype.card V).choose s : ℝ))} ≤
      Real.exp (-((p : ℝ) * ((Fintype.card V).choose s : ℝ)) * δ ^ 2 / 2) :=
  ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
    (hasLaw_card_edges_binomialRandom s V p) hδ

/-! ### Asymptotic Hyperedge-Count Concentration on `Fin n` -/

private lemma pow_le_two_pow_mul_descFactorial :
    ∀ {s n : ℕ}, 2 * s ≤ n → n ^ s ≤ 2 ^ s * n.descFactorial s
  | 0, _, _ => by simp
  | s + 1, n, h => by
    have ih := pow_le_two_pow_mul_descFactorial (s := s) (n := n) (by omega)
    calc
      n ^ (s + 1) = n * n ^ s := pow_succ' n s
      _ ≤ (2 * (n - s)) * (2 ^ s * n.descFactorial s) := Nat.mul_le_mul (by omega) ih
      _ = 2 ^ (s + 1) * ((n - s) * n.descFactorial s) := by ring
      _ = 2 ^ (s + 1) * n.descFactorial (s + 1) := by rw [Nat.descFactorial_succ]

private lemma tendsto_mul_choose_atTop {s : ℕ} {p : ℕ → unitInterval}
    (hp : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ s) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n.choose s : ℝ)) Filter.atTop Filter.atTop := by
  let c : ℝ := (2 : ℝ) ^ s * (s.factorial : ℝ)
  have hc : 0 < c := by positivity
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      c⁻¹ * ((p n : ℝ) * (n : ℝ) ^ s) ≤ (p n : ℝ) * (n.choose s : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (2 * s)] with n hn
    have hnat : n ^ s ≤ 2 ^ s * s.factorial * n.choose s := calc
      n ^ s ≤ 2 ^ s * n.descFactorial s := pow_le_two_pow_mul_descFactorial hn
      _ = 2 ^ s * (s.factorial * n.choose s) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ = 2 ^ s * s.factorial * n.choose s := by ring
    have hreal : (n : ℝ) ^ s ≤ c * (n.choose s : ℝ) := by dsimp only [c]; exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_left hreal (unitInterval.nonneg (p n))
    rw [inv_mul_le_iff₀ hc]; linarith
  exact Filter.tendsto_atTop_mono' Filter.atTop hev
    (Filter.Tendsto.const_mul_atTop (inv_pos.mpr hc) hp)

/-- **Two-sided high-probability hyperedge concentration**: for any `s : ℕ`, any schedule
`p : ℕ → unitInterval` with `p n * n ^ s → ∞`, and any `0 < ε`, the probability under
`binomialRandom s (Fin n) (p n)` that `#H.edges` lies within `(1 ± ε) * (p n * n.choose s)` tends
to `1` as `n → ∞`. -/
theorem tendsto_binomialRandom_card_edges_approx {s : ℕ} {p : ℕ → unitInterval} {ε : ℝ}
    (hp : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ s) Filter.atTop Filter.atTop)
    (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (binomialRandom s (Fin n) (p n)).real
        {H | (1 - ε) * ((p n : ℝ) * (n.choose s : ℝ)) ≤ (#H.edges : ℝ) ∧
          (#H.edges : ℝ) ≤ (1 + ε) * ((p n : ℝ) * (n.choose s : ℝ))})
      Filter.atTop (nhds 1) := by
  have hμ := tendsto_mul_choose_atTop hp
  set δ : ℝ := min ε 1
  have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  have hδ_Icc : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ_pos.le, min_le_right ε 1⟩
  have hδ_le_ε : δ ≤ ε := min_le_left ε 1
  have hlim_exp {k : ℝ} (hk : 0 < k) : Filter.Tendsto
      (fun n : ℕ ↦ Real.exp (-((p n : ℝ) * (n.choose s : ℝ)) * δ ^ 2 / k))
      Filter.atTop (nhds 0) := by
    have hlin := Filter.Tendsto.const_mul_atTop (show 0 < δ ^ 2 / k by positivity) hμ
    have hneg : Filter.Tendsto
        (fun n : ℕ ↦ -((p n : ℝ) * (n.choose s : ℝ)) * δ ^ 2 / k) Filter.atTop Filter.atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp hlin).congr fun n ↦ by
        dsimp only [Function.comp_apply]; ring
    exact Real.tendsto_exp_atBot.comp hneg
  let lower (n : ℕ) : ℝ :=
    1 - (Real.exp (-((p n : ℝ) * (n.choose s : ℝ)) * δ ^ 2 / 2) +
      Real.exp (-((p n : ℝ) * (n.choose s : ℝ)) * δ ^ 2 / 3))
  have hlower : Filter.Tendsto lower Filter.atTop (nhds 1) := by
    simpa [lower] using tendsto_const_nhds.sub
      ((hlim_exp zero_lt_two).add (hlim_exp zero_lt_three))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds
    (fun n ↦ ?_) (fun _ ↦ measureReal_le_one)
  let μn : ℝ := (p n : ℝ) * (n.choose s : ℝ)
  have hμn_nn : 0 ≤ μn := mul_nonneg (unitInterval.nonneg (p n)) (Nat.cast_nonneg _)
  let E : Set (UniformHypergraph s (Fin n)) :=
    {H | (1 - ε) * μn ≤ (#H.edges : ℝ) ∧ (#H.edges : ℝ) ≤ (1 + ε) * μn}
  let L : Set (UniformHypergraph s (Fin n)) := {H | (#H.edges : ℝ) ≤ (1 - δ) * μn}
  let U : Set (UniformHypergraph s (Fin n)) := {H | (1 + δ) * μn ≤ (#H.edges : ℝ)}
  have hcompl_sub : Eᶜ ⊆ L ∪ U := by
    intro H hH
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le, E] at hH
    exact hH.elim
      (fun hlt ↦ Or.inl (hlt.le.trans (mul_le_mul_of_nonneg_right (by linarith) hμn_nn)))
      (fun hgt ↦ Or.inr ((mul_le_mul_of_nonneg_right (by linarith) hμn_nn).trans hgt.le))
  have hcompl_prob : (binomialRandom s (Fin n) (p n)).real Eᶜ =
      1 - (binomialRandom s (Fin n) (p n)).real E :=
    probReal_compl_eq_one_sub MeasurableSet.of_discrete
  have hL : (binomialRandom s (Fin n) (p n)).real L ≤ Real.exp (-μn * δ ^ 2 / 2) := by
    simpa [L, μn, Fintype.card_fin] using
      binomialRandom_real_card_edges_le_one_sub_mul_le_exp (s := s) (V := Fin n) (p n) hδ_pos.le
  have hU : (binomialRandom s (Fin n) (p n)).real U ≤ Real.exp (-μn * δ ^ 2 / 3) := by
    simpa [U, μn, Fintype.card_fin] using
      binomialRandom_real_card_edges_ge_one_add_mul_le_exp (s := s) (V := Fin n) (p n) hδ_Icc
  have hbound : (binomialRandom s (Fin n) (p n)).real Eᶜ ≤
      Real.exp (-μn * δ ^ 2 / 2) + Real.exp (-μn * δ ^ 2 / 3) :=
    ((measureReal_mono hcompl_sub).trans (measureReal_union_le L U)).trans (add_le_add hL hU)
  change lower n ≤ (binomialRandom s (Fin n) (p n)).real E
  dsimp only [lower]; linarith

/-- For `2 ≤ s` and any `p : ℕ → unitInterval` with `p n * n ^ s → ∞`, the event
`#H.edges ≤ (3 / 4) * p n * n ^ s` holds with probability tending to `1` as `n → ∞`. -/
theorem tendsto_binomialRandom_card_edges_le_three_quarters {s : ℕ} {p : ℕ → unitInterval}
    (hs : 2 ≤ s)
    (hp : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ s) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n : ℕ ↦ (binomialRandom s (Fin n) (p n)).real
        {H | (#H.edges : ℝ) ≤ (3 / 4 : ℝ) * (p n : ℝ) * (n : ℝ) ^ s})
      Filter.atTop (nhds 1) := by
  have h2fac : 2 ≤ s.factorial := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hs
    simp only [Nat.factorial_succ]
    exact (show 2 = 2 * (1 * 1) by ring) ▸
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.factorial_pos d))
  have happrox := tendsto_binomialRandom_card_edges_approx hp (show (0 : ℝ) < 1 / 2 by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le happrox tendsto_const_nhds
    (fun n ↦ measureReal_mono fun H hH ↦ ?_) (fun _ ↦ measureReal_le_one)
  have hchoose_nat : 2 * n.choose s ≤ n ^ s := calc
    2 * n.choose s ≤ s.factorial * n.choose s := Nat.mul_le_mul_right _ h2fac
    _ = n.descFactorial s := (Nat.descFactorial_eq_factorial_mul_choose n s).symm
    _ ≤ n ^ s := Nat.descFactorial_le_pow n s
  have hchoose : 2 * (n.choose s : ℝ) ≤ (n : ℝ) ^ s := by exact_mod_cast hchoose_nat
  have hp_nn : 0 ≤ (p n : ℝ) := unitInterval.nonneg (p n)
  exact hH.2.trans (by nlinarith)

/-- For `3 ≤ s` and any `p : ℕ → unitInterval` with `p n * n ^ s → ∞`, the event
`#H.edges ≤ (1 / 2) * p n * n ^ s` holds with probability tending to `1` as `n → ∞`. -/
theorem tendsto_binomialRandom_card_edges_le_half {s : ℕ} {p : ℕ → unitInterval}
    (hs : 3 ≤ s)
    (hp : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ s) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n : ℕ ↦ (binomialRandom s (Fin n) (p n)).real
        {H | (#H.edges : ℝ) ≤ (1 / 2 : ℝ) * (p n : ℝ) * (n : ℝ) ^ s})
      Filter.atTop (nhds 1) := by
  have h6fac : 6 ≤ s.factorial := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hs
    simp only [Nat.factorial_succ]
    exact (show 6 = 3 * (2 * (1 * 1)) by ring) ▸ Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.factorial_pos d)))
  have happrox := tendsto_binomialRandom_card_edges_approx hp (show (0 : ℝ) < 1 / 2 by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le happrox tendsto_const_nhds
    (fun n ↦ measureReal_mono fun H hH ↦ ?_) (fun _ ↦ measureReal_le_one)
  have hchoose_nat : 6 * n.choose s ≤ n ^ s := calc
    6 * n.choose s ≤ s.factorial * n.choose s := Nat.mul_le_mul_right _ h6fac
    _ = n.descFactorial s := (Nat.descFactorial_eq_factorial_mul_choose n s).symm
    _ ≤ n ^ s := Nat.descFactorial_le_pow n s
  have hchoose : 6 * (n.choose s : ℝ) ≤ (n : ℝ) ^ s := by exact_mod_cast hchoose_nat
  have hp_nn : 0 ≤ (p n : ℝ) := unitInterval.nonneg (p n)
  exact hH.2.trans (by nlinarith)

/-! ### 5. Concrete Non-Vacuity Witness on `UniformHypergraph 2 (Fin 3)` -/

/-- Concrete `[Nontrivial]` non-vacuity check on `UniformHypergraph 2 (Fin 3)` at `p = 1 / 2`,
certifying cardinality `8`, singleton masses `1 / 8` for `empty` and `complete`, expected edge
count `3 / 2`, and disjoint-edge independence with mixed-cylinder probability `1 / 4`. -/
theorem nontrivial_and_binomialRandom_fin_three :
    Nontrivial (UniformHypergraph 2 (Fin 3)) ∧
      Fintype.card (UniformHypergraph 2 (Fin 3)) = 8 ∧
      let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
      let e₁ : Finset (Fin 3) := {0, 1}
      let e₂ : Finset (Fin 3) := {1, 2}
      (binomialRandom 2 (Fin 3) p).real {UniformHypergraph.empty 2 (Fin 3)} = 1 / 8 ∧
      (binomialRandom 2 (Fin 3) p).real {complete 2 (Fin 3)} = 1 / 8 ∧
      ∫ H, (#H.edges : ℝ) ∂(binomialRandom 2 (Fin 3) p) = 3 / 2 ∧
      ProbabilityTheory.IndepFun
        (restrictEdges (s := 2) ({e₁} : Finset (Finset (Fin 3))))
        (restrictEdges (s := 2) ({e₂} : Finset (Finset (Fin 3))))
        (binomialRandom 2 (Fin 3) p) ∧
      (binomialRandom 2 (Fin 3) p).real
        {H | ({e₁} : Finset (Finset (Fin 3))) ⊆ H.edges ∧
          Disjoint ({e₂} : Finset (Finset (Fin 3))) H.edges} = 1 / 4 := by
  have hcard : Fintype.card (UniformHypergraph 2 (Fin 3)) = 8 := by
    rw [card_uniformHypergraph, Fintype.card_fin]; decide
  have hnt : Nontrivial (UniformHypergraph 2 (Fin 3)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let e₁ : Finset (Fin 3) := {0, 1}
  let e₂ : Finset (Fin 3) := {1, 2}
  have he₁ : ({e₁} : Finset (Finset (Fin 3))) ⊆ (complete 2 (Fin 3)).edges := by
    rw [Finset.singleton_subset_iff, mem_edges_complete]; decide
  have he₂ : ({e₂} : Finset (Finset (Fin 3))) ⊆ (complete 2 (Fin 3)).edges := by
    rw [Finset.singleton_subset_iff, mem_edges_complete]; decide
  have hdisj : Disjoint ({e₁} : Finset (Finset (Fin 3))) ({e₂} : Finset (Finset (Fin 3))) := by
    rw [Finset.disjoint_singleton]; decide
  have h32 : Nat.choose 3 2 = 3 := by decide
  refine ⟨hnt, hcard, ?_, ?_, ?_, indepFun_restrictEdges_binomialRandom p hdisj, ?_⟩
  · rw [binomialRandom_real_singleton, edges_empty, Finset.bernoulliWeight_empty_right,
      card_edges_complete, Fintype.card_fin, h32]
    norm_num [p]
  · rw [binomialRandom_real_singleton, Finset.bernoulliWeight_self,
      card_edges_complete, Fintype.card_fin, h32]
    norm_num [p]
  · rw [integral_card_edges_binomialRandom, Fintype.card_fin, h32]; norm_num [p]
  · rw [binomialRandom_real_subset_inter_disjoint p he₁ he₂ hdisj,
      Finset.card_singleton, Finset.card_singleton]
    norm_num [p]

end Papers.arxiv_2511_02963

end
