module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adil Chhabra, Christian Schulz, Bora Uçar,
   Loris Wilwert, "Near-Optimal Minimum Cuts in Hypergraphs at Scale", arXiv:2504.19842,
   https://arxiv.org/abs/2504.19842. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import PaperLib.Combinatorics.Hypergraph.Cut
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Core Hypergraph Minimum-Cut Definitions and Contraction Lemmas (`arXiv:2504.19842`, Section 2.1)

This module formalizes the basic hypergraph concepts, degree statistics, vertex and hyperedge
contractions, connected edge paths, and master safe-contraction theorems used throughout the
formalization of Chhabra, Schulz, Uçar, and Wilwert, *Near-Optimal Minimum Cuts in Hypergraphs
at Scale* (`arXiv:2504.19842`, `main.tex`, Section 2.1, lines 134–154).

All hypergraphs are represented directly by the canonical shared carrier
`MultiHypergraph V E` (`PaperLib.Combinatorics.Hypergraph.MultiHypergraph`), with cuts and
minimum cuts reusing `MultiHypergraph.cutEdges`, `MultiHypergraph.cutVal`, and
`MultiHypergraph.optKCutVal` (`PaperLib.Combinatorics.Hypergraph.Cut`).

## Main definitions

- `IsNonTrivialCut`: a proper nonempty subset `A` of `H.verts`.
- `minCut`: hypergraph minimum cut value `λ(H) = H.optKCutVal ω 2` (`main.tex:148-152`, Eq. 1).
- `weightedDegree`, `minWeightedDegree`, `maxWeightedDegree`, `minDegree`, `maxDegree`,
  `incidentEdgesSet`, `neighbors`, `totalPins`: degree and neighborhood stats (`main.tex:139-142`).
- `contractMap`, `contractSet`, `contractPair`, `contractEdge`, `contractVertWeight`: vertex,
  subset, and hyperedge contraction on `MultiHypergraph` (`main.tex:144-145`).
- `IsConnectedEdgePath`: pairwise-distinct connected edge paths (`main.tex:140`).

## Main results

- `minCut_le_cutVal`, `exists_minCut`, `minCut_eq_sInf`: characterization of `minCut` over
  non-trivial cuts (`main.tex:148-152`).
- `minCut_le_minWeightedDegree`: the trivial cut upper bound `λ(H) ≤ δ_ω(H)` (`main.tex:153, 208`).
- `cutVal_contract_eq_preimage`, `cutVal_contract_image_of_respects`: exact cut-value transfer
  under vertex contraction.
- `minCut_le_minCut_contract`: contraction never decreases the minimum cut value.
- `safeContraction_minCut`, `exactContraction_minCut`: master bound-preserving and unconditional
  safe-contraction theorems powering Reduction Rules 2–7.
- `exists_isConnectedEdgePath_iff_vertReachable`: equivalence between pairwise-distinct edge paths
  and `MultiHypergraph.VertReachable`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2504_19842

section BasicStats

variable {V E : Type*}

/-- Total number of pins `p := ∑_{e ∈ E} |e|` in `H` (`main.tex:139`). -/
def totalPins (H : MultiHypergraph V E) : ℕ :=
  ∑ e ∈ H.edges, #(H.inc e)

/-- The total number of pins equals `#H.flags`. -/
theorem totalPins_eq_card_flags (H : MultiHypergraph V E) :
    totalPins H = #H.flags :=
  H.sum_card_inc_eq_card_flags

/-- Flag handshaking: total pins equals the sum of unweighted vertex degrees. -/
theorem totalPins_eq_sum_degree (H : MultiHypergraph V E) :
    totalPins H = ∑ v ∈ H.verts, H.degree v :=
  H.sum_degree_eq_sum_card_inc.symm

/-- Set of hyperedges incident to at least one vertex of `S`, `I(S) := ⋃_{v ∈ S} I(v)`
(`main.tex:142`). -/
noncomputable def incidentEdgesSet (H : MultiHypergraph V E) (S : Finset V) : Finset E :=
  @Finset.biUnion V E (Classical.decEq E) S H.incEdges

/-- Membership characterization of `incidentEdgesSet`. -/
theorem mem_incidentEdgesSet_iff {H : MultiHypergraph V E} {S : Finset V} {e : E} :
    e ∈ incidentEdgesSet H S ↔ ∃ v ∈ S, e ∈ H.incEdges v := by
  classical
  simp only [incidentEdgesSet, Finset.mem_biUnion]

/-- Neighborhood `N(v) := {u ∈ V \ {v} : I(u) ∩ I(v) ≠ ∅}` of vertex `v` (`main.tex:142`). -/
noncomputable def neighbors (H : MultiHypergraph V E) (v : V) : Finset V :=
  @Finset.filter V (fun u ↦ u ≠ v ∧ H.Adj u v) (Classical.decPred _) H.verts

/-- Membership characterization of `neighbors`. -/
theorem mem_neighbors_iff {H : MultiHypergraph V E} {v u : V} :
    u ∈ neighbors H v ↔ u ∈ H.verts ∧ u ≠ v ∧ ∃ e ∈ H.edges, u ∈ H.inc e ∧ v ∈ H.inc e := by
  classical
  simp only [neighbors, Finset.mem_filter, MultiHypergraph.adj_def]

/-- Weighted vertex weight sum `c(S) := ∑_{v ∈ S} c(v)` (`main.tex:140`). -/
def vertWeightSum (c : V → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, c v

/-- Weighted edge weight sum `ω(F) := ∑_{e ∈ F} ω(e)` (`main.tex:140`). -/
def edgeWeightSum (ω : E → ℝ) (F : Finset E) : ℝ :=
  ∑ e ∈ F, ω e

/-- Weighted degree `d_ω(v) := ω(I(v)) = ∑_{e ∈ I(v)} ω(e)` (`main.tex:142`). -/
noncomputable def weightedDegree (H : MultiHypergraph V E) (ω : E → ℝ) (v : V) : ℝ :=
  ∑ e ∈ H.incEdges v, ω e

/-- Weighted degree expressed as the sum of incident hyperedge weights. -/
theorem weightedDegree_eq_sum (H : MultiHypergraph V E) (ω : E → ℝ) (v : V) :
    weightedDegree H ω v = ∑ e ∈ H.incEdges v, ω e := by rfl

/-- Weighted degree is nonnegative when all hyperedge weights are nonnegative. -/
theorem weightedDegree_nonneg {H : MultiHypergraph V E} {ω : E → ℝ}
    (hω : ∀ e ∈ H.edges, 0 ≤ ω e) (v : V) : 0 ≤ weightedDegree H ω v :=
  Finset.sum_nonneg fun e he ↦ hω e (H.incEdges_subset_edges v he)

/-- Weighted degree of a vertex outside `H.verts` is zero. -/
theorem weightedDegree_eq_zero_of_notMem {H : MultiHypergraph V E} (ω : E → ℝ) {v : V}
    (hv : v ∉ H.verts) : weightedDegree H ω v = 0 := by
  simp only [weightedDegree, H.incEdges_eq_empty_of_notMem hv, Finset.sum_empty]

/-- Unweighted degree equals weighted degree with unit weights. -/
theorem weightedDegree_one_eq_degree (H : MultiHypergraph V E) (v : V) :
    weightedDegree H (fun _ ↦ (1 : ℝ)) v = (H.degree v : ℝ) := by
  simp only [weightedDegree, Finset.sum_const, nsmul_eq_mul, mul_one, MultiHypergraph.degree_def]

/-- Minimum unweighted degree `δ(H) := min_{v ∈ V} d(v)` (defaulting to `0` if `V = ∅`)
(`main.tex:142`). -/
noncomputable def minDegree (H : MultiHypergraph V E) : ℕ :=
  if h : H.verts.Nonempty then H.verts.inf' h H.degree else 0

/-- Maximum unweighted degree `Δ(H) := max_{v ∈ V} d(v)` (defaulting to `0` if `V = ∅`)
(`main.tex:142`). -/
noncomputable def maxDegree (H : MultiHypergraph V E) : ℕ :=
  if h : H.verts.Nonempty then H.verts.sup' h H.degree else 0

/-- Minimum weighted degree `δ_ω(H) := min_{v ∈ V} d_ω(v)` (defaulting to `0` if `V = ∅`)
(`main.tex:142`). -/
noncomputable def minWeightedDegree (H : MultiHypergraph V E) (ω : E → ℝ) : ℝ :=
  if h : H.verts.Nonempty then H.verts.inf' h (weightedDegree H ω) else 0

/-- Maximum weighted degree `Δ_ω(H) := max_{v ∈ V} d_ω(v)` (defaulting to `0` if `V = ∅`)
(`main.tex:142`). -/
noncomputable def maxWeightedDegree (H : MultiHypergraph V E) (ω : E → ℝ) : ℝ :=
  if h : H.verts.Nonempty then H.verts.sup' h (weightedDegree H ω) else 0

/-- For every vertex `v ∈ H.verts`, `δ_ω(H) ≤ d_ω(v)`. -/
theorem minWeightedDegree_le {H : MultiHypergraph V E} (ω : E → ℝ) {v : V} (hv : v ∈ H.verts) :
    minWeightedDegree H ω ≤ weightedDegree H ω v := by
  have hne : H.verts.Nonempty := ⟨v, hv⟩
  simp only [minWeightedDegree, hne, ↓reduceDIte]
  exact Finset.inf'_le (weightedDegree H ω) hv

/-- When `H.verts` is nonempty, `δ_ω(H)` is attained at some vertex `v ∈ H.verts`. -/
theorem exists_weightedDegree_eq_minWeightedDegree {H : MultiHypergraph V E} (ω : E → ℝ)
    (hne : H.verts.Nonempty) :
    ∃ v ∈ H.verts, weightedDegree H ω v = minWeightedDegree H ω := by
  simp only [minWeightedDegree, hne, ↓reduceDIte]
  obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_inf' hne (weightedDegree H ω)
  exact ⟨v, hv, heq.symm⟩

/-- `δ_ω(H)` is bounded below by any common lower bound of vertex weighted degrees. -/
theorem le_minWeightedDegree {H : MultiHypergraph V E} {ω : E → ℝ} (hne : H.verts.Nonempty)
    {b : ℝ} (hb : ∀ v ∈ H.verts, b ≤ weightedDegree H ω v) :
    b ≤ minWeightedDegree H ω := by
  simp only [minWeightedDegree, hne, ↓reduceDIte]
  exact Finset.le_inf' hne _ hb

/-- `δ_ω(H) ≥ 0` when all hyperedge weights are nonnegative. -/
theorem minWeightedDegree_nonneg {H : MultiHypergraph V E} {ω : E → ℝ}
    (hω : ∀ e ∈ H.edges, 0 ≤ ω e) : 0 ≤ minWeightedDegree H ω := by
  by_cases hne : H.verts.Nonempty
  · exact le_minWeightedDegree hne fun v _ ↦ weightedDegree_nonneg hω v
  · simp only [minWeightedDegree, hne, ↓reduceDIte, le_refl]

/-- For every vertex `v ∈ H.verts`, `d_ω(v) ≤ Δ_ω(H)`. -/
theorem le_maxWeightedDegree {H : MultiHypergraph V E} (ω : E → ℝ) {v : V} (hv : v ∈ H.verts) :
    weightedDegree H ω v ≤ maxWeightedDegree H ω := by
  have hne : H.verts.Nonempty := ⟨v, hv⟩
  simp only [maxWeightedDegree, hne, ↓reduceDIte]
  exact Finset.le_sup' (weightedDegree H ω) hv

/-- For every vertex `v ∈ H.verts`, `δ(H) ≤ d(v)`. -/
theorem minDegree_le {H : MultiHypergraph V E} {v : V} (hv : v ∈ H.verts) :
    minDegree H ≤ H.degree v := by
  have hne : H.verts.Nonempty := ⟨v, hv⟩
  simp only [minDegree, hne, ↓reduceDIte]
  exact Finset.inf'_le H.degree hv

/-- For every vertex `v ∈ H.verts`, `d(v) ≤ Δ(H)`. -/
theorem le_maxDegree {H : MultiHypergraph V E} {v : V} (hv : v ∈ H.verts) :
    H.degree v ≤ maxDegree H := by
  have hne : H.verts.Nonempty := ⟨v, hv⟩
  simp only [maxDegree, hne, ↓reduceDIte]
  exact Finset.le_sup' H.degree hv

end BasicStats

/-! ### Non-trivial cuts and minimum cut value `λ(H)` -/

section MinCut

variable {V E : Type*}

/-- A *non-trivial cut* `(A, V \ A)` of `H` is represented by a nonempty proper subset
`A ⊂ H.verts` (`main.tex:147-152`). -/
def IsNonTrivialCut (H : MultiHypergraph V E) (A : Finset V) : Prop :=
  A.Nonempty ∧ A ⊂ H.verts

/-- Unfolding `IsNonTrivialCut` as `A.Nonempty ∧ A ⊂ H.verts`. -/
theorem isNonTrivialCut_iff_nonempty_ssubset {H : MultiHypergraph V E} {A : Finset V} :
    IsNonTrivialCut H A ↔ A.Nonempty ∧ A ⊂ H.verts := Iff.rfl

/-- A non-trivial cut is nonempty. -/
theorem IsNonTrivialCut.nonempty {H : MultiHypergraph V E} {A : Finset V}
    (hA : IsNonTrivialCut H A) : A.Nonempty := hA.1

/-- A non-trivial cut is a proper subset of `H.verts`. -/
theorem IsNonTrivialCut.ssubset_verts {H : MultiHypergraph V E} {A : Finset V}
    (hA : IsNonTrivialCut H A) : A ⊂ H.verts := hA.2

/-- A non-trivial cut is a subset of `H.verts`. -/
theorem IsNonTrivialCut.subset_verts {H : MultiHypergraph V E} {A : Finset V}
    (hA : IsNonTrivialCut H A) : A ⊆ H.verts := hA.2.subset

/-- Equivalent characterization of `IsNonTrivialCut` via `A ⊆ H.verts` and both blocks nonempty. -/
theorem isNonTrivialCut_iff {H : MultiHypergraph V E} {A : Finset V} :
    IsNonTrivialCut H A ↔ A ⊆ H.verts ∧ A.Nonempty ∧ (∃ v ∈ H.verts, v ∉ A) := by
  constructor
  · rintro ⟨hne, hss⟩
    obtain ⟨v, hvH, hvA⟩ := Finset.exists_of_ssubset hss
    exact ⟨hss.subset, hne, v, hvH, hvA⟩
  · rintro ⟨hsub, hne, v, hvH, hvA⟩
    exact ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hvA (h ▸ hvH)⟩⟩

/-- Complementing a non-trivial cut inside `H.verts` yields a non-trivial cut. -/
theorem IsNonTrivialCut.sdiff_verts [DecidableEq V] {H : MultiHypergraph V E} {A : Finset V}
    (hA : IsNonTrivialCut H A) : IsNonTrivialCut H (H.verts \ A) := by
  obtain ⟨hsub, ⟨u, huA⟩, v, hvH, hvA⟩ := isNonTrivialCut_iff.mp hA
  exact isNonTrivialCut_iff.mpr
    ⟨Finset.sdiff_subset, ⟨v, Finset.mem_sdiff.mpr ⟨hvH, hvA⟩⟩,
      u, hsub huA, fun hu ↦ (Finset.mem_sdiff.mp hu).2 huA⟩

/-- A singleton `{v}` is a non-trivial cut whenever `#H.verts ≥ 2` and `v ∈ H.verts`. -/
theorem isNonTrivialCut_singleton {H : MultiHypergraph V E} (hV : 2 ≤ #H.verts)
    {v : V} (hv : v ∈ H.verts) : IsNonTrivialCut H {v} := by
  refine ⟨Finset.singleton_nonempty v, Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.singleton_subset_iff.mpr hv, fun h ↦ ?_⟩⟩
  rw [← h, Finset.card_singleton] at hV
  omega

/-- The *hypergraph minimum cut value* `λ(H)` (Eq. 1, `main.tex:148-152`), defined directly as
`MultiHypergraph.optKCutVal H ω 2` from `PaperLib.Combinatorics.Hypergraph.Cut`. -/
noncomputable def minCut (H : MultiHypergraph V E) (ω : E → ℝ) : ℝ :=
  H.optKCutVal ω 2

/-- Definitional bridge to `MultiHypergraph.optKCutVal`. -/
theorem minCut_eq_optKCutVal (H : MultiHypergraph V E) (ω : E → ℝ) :
    minCut H ω = H.optKCutVal ω 2 := by rfl

/-- Converting a non-trivial cut `A` to a `2`-partition `Fin 2 → Finset V`. -/
noncomputable def IsNonTrivialCut.toTwoPartition {H : MultiHypergraph V E} {A : Finset V}
    (_hA : IsNonTrivialCut H A) : Fin 2 → Finset V :=
  let _ := Classical.decEq V
  fun i ↦ if i = 0 then A else H.verts \ A

/-- The `2`-partition built from a non-trivial cut satisfies `MultiHypergraph.IsKPartition`. -/
theorem IsNonTrivialCut.isKPartition_toTwoPartition {H : MultiHypergraph V E} {A : Finset V}
    (hA : IsNonTrivialCut H A) : H.IsKPartition hA.toTwoPartition := by
  classical
  rw [H.isKPartition_two_iff]
  have h0 : hA.toTwoPartition 0 = A := by simp [toTwoPartition]
  have h1 : hA.toTwoPartition 1 = H.verts \ A := by
    simp only [toTwoPartition, one_ne_zero, ↓reduceIte]
  rw [h0, h1]
  exact ⟨hA.1, (hA.sdiff_verts).1, hA.2, rfl⟩

/-- The `2`-partition cut value of `hA.toTwoPartition` equals `H.cutVal ω A`. -/
theorem IsNonTrivialCut.partitionCutVal_toTwoPartition {H : MultiHypergraph V E} (ω : E → ℝ)
    {A : Finset V} (hA : IsNonTrivialCut H A) :
    H.partitionCutVal ω hA.toTwoPartition = H.cutVal ω A := by
  rw [H.partitionCutVal_two_eq_cutVal ω hA.isKPartition_toTwoPartition]
  simp [toTwoPartition]

/-- Any `2`-partition `P` has `P 0` a non-trivial cut of `H`. -/
theorem isNonTrivialCut_of_isKPartition_two {H : MultiHypergraph V E} {P : Fin 2 → Finset V}
    (hP : H.IsKPartition P) : IsNonTrivialCut H (P 0) := by
  classical
  have h := H.isKPartition_two_iff.mp hP
  exact ⟨h.1, h.2.2.1⟩

/-- Every non-trivial cut has value at least `minCut H ω`. -/
theorem minCut_le_cutVal {H : MultiHypergraph V E} (ω : E → ℝ) {A : Finset V}
    (hA : IsNonTrivialCut H A) : minCut H ω ≤ H.cutVal ω A := by
  rw [minCut_eq_optKCutVal, ← hA.partitionCutVal_toTwoPartition ω]
  exact H.optKCutVal_le_partitionCutVal ω hA.isKPartition_toTwoPartition

/-- When `#H.verts ≥ 2`, there exists a non-trivial cut attaining `minCut H ω`. -/
theorem exists_minCut {H : MultiHypergraph V E} (ω : E → ℝ) (hV : 2 ≤ #H.verts) :
    ∃ A : Finset V, IsNonTrivialCut H A ∧ H.cutVal ω A = minCut H ω := by
  obtain ⟨P, hP⟩ := H.exists_isOptKCutPartition ω (by decide : 1 ≤ 2) hV
  have hP' := H.isOptKCutPartition_iff_partitionCutVal_eq_optKCutVal.mp hP
  refine ⟨P 0, isNonTrivialCut_of_isKPartition_two hP'.1, ?_⟩
  rw [← H.partitionCutVal_two_eq_cutVal ω hP'.1, hP'.2, minCut_eq_optKCutVal]

/-- Lower-bound characterization of `minCut H ω` (`#H.verts ≥ 2`). -/
theorem le_minCut_iff {H : MultiHypergraph V E} {ω : E → ℝ} (hV : 2 ≤ #H.verts) {b : ℝ} :
    b ≤ minCut H ω ↔ ∀ A, IsNonTrivialCut H A → b ≤ H.cutVal ω A := by
  constructor
  · intro hb A hA
    exact le_trans hb (minCut_le_cutVal ω hA)
  · intro h
    obtain ⟨A, hA, hval⟩ := exists_minCut ω hV
    rw [← hval]
    exact h A hA

/-- Eq. (1) (`main.tex:148-152`): `minCut H ω` equals the infimum of `H.cutVal ω A` over all
non-trivial cuts `A`. -/
theorem minCut_eq_sInf {H : MultiHypergraph V E} (ω : E → ℝ) (hV : 2 ≤ #H.verts) :
    minCut H ω = sInf ((H.cutVal ω) '' {A : Finset V | IsNonTrivialCut H A}) := by
  obtain ⟨A₀, hA₀, hval₀⟩ := exists_minCut ω hV
  symm
  exact IsLeast.csInf_eq ⟨⟨A₀, hA₀, hval₀⟩, fun _ ⟨A, hA, hx⟩ ↦ hx ▸ minCut_le_cutVal ω hA⟩

/-- Cut value is nonnegative under nonnegative edge weights. -/
theorem cutVal_nonneg {H : MultiHypergraph V E} {ω : E → ℝ}
    (hω : ∀ e ∈ H.edges, 0 ≤ ω e) (A : Finset V) : 0 ≤ H.cutVal ω A := by
  rw [H.cutVal_def]
  exact Finset.sum_nonneg fun e he ↦ hω e (H.cutEdges_subset_edges A he)

/-- Minimum cut value is nonnegative when `#H.verts ≥ 2` and `ω ≥ 0`. -/
theorem minCut_nonneg {H : MultiHypergraph V E} {ω : E → ℝ} (hV : 2 ≤ #H.verts)
    (hω : ∀ e ∈ H.edges, 0 ≤ ω e) : 0 ≤ minCut H ω :=
  (le_minCut_iff hV).mpr fun A _ ↦ cutVal_nonneg hω A

/-- When `H.edges = ∅` and `#H.verts ≥ 2`, `minCut H ω = 0` (`main.tex:192-193`). -/
theorem minCut_eq_zero_of_edges_empty {H : MultiHypergraph V E} (ω : E → ℝ)
    (hV : 2 ≤ #H.verts) (hE : H.edges = ∅) : minCut H ω = 0 := by
  obtain ⟨A, _, hval⟩ := exists_minCut ω hV
  rw [← hval, H.cutVal_def]
  have hempty : H.cutEdges A = ∅ := Finset.subset_empty.mp (hE ▸ H.cutEdges_subset_edges A)
  rw [hempty, Finset.sum_empty]

/-- Edges crossing a singleton cut `{v}` are exactly the incident edges of `v` of size `≥ 2`. -/
theorem mem_cutEdges_singleton_iff {H : MultiHypergraph V E} {v : V} {e : E} :
    e ∈ H.cutEdges {v} ↔ e ∈ H.incEdges v ∧ 2 ≤ #(H.inc e) := by
  classical
  rw [H.mem_cutEdges_iff, H.mem_incEdges_iff]
  constructor
  · rintro ⟨he, ⟨u, hu, hu'⟩, ⟨w, hw, hw'⟩⟩
    have huv : u = v := Finset.mem_singleton.mp hu'
    subst huv
    have hne : u ≠ w := fun h ↦ hw' (Finset.mem_singleton.mpr h.symm)
    refine ⟨⟨he, hu⟩, ?_⟩
    have hsub : ({u, w} : Finset V) ⊆ H.inc e := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu
      · rw [Finset.mem_singleton.mp hx]; exact hw
    calc 2 = #({u, w} : Finset V) := (Finset.card_pair hne).symm
      _ ≤ #(H.inc e) := Finset.card_le_card hsub
  · rintro ⟨⟨he, hv⟩, hcard⟩
    refine ⟨he, ⟨v, hv, Finset.mem_singleton_self v⟩, ?_⟩
    obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne (by omega : 1 < #(H.inc e)) v
    exact ⟨w, hw, fun h ↦ hne (Finset.mem_singleton.mp h)⟩

/-- Every singleton cut `{v}` has cut value at most `d_ω(v)` when `ω ≥ 0`. -/
theorem cutVal_singleton_le_weightedDegree {H : MultiHypergraph V E} {ω : E → ℝ}
    (hω : ∀ e ∈ H.edges, 0 ≤ ω e) (v : V) :
    H.cutVal ω {v} ≤ weightedDegree H ω v := by
  rw [H.cutVal_def, weightedDegree]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    exact (mem_cutEdges_singleton_iff.mp he).1
  · intro e he _
    exact hω e (H.incEdges_subset_edges v he)

/-- When no hyperedge incident to `v` is a singleton, `H.cutVal ω {v} = d_ω(v)` (`main.tex:153`). -/
theorem cutVal_singleton_eq_weightedDegree {H : MultiHypergraph V E} (ω : E → ℝ) (v : V)
    (hno : ∀ e ∈ H.edges, #(H.inc e) = 1 → ω e = 0) :
    H.cutVal ω {v} = weightedDegree H ω v := by
  rw [H.cutVal_def, weightedDegree]
  apply Finset.sum_subset
  · intro e he
    exact (mem_cutEdges_singleton_iff.mp he).1
  · intro e he hnot
    have hlt : #(H.inc e) < 2 := by
      by_contra hge
      exact hnot (mem_cutEdges_singleton_iff.mpr ⟨he, by omega⟩)
    have hpos : 0 < #(H.inc e) := Finset.card_pos.mpr ⟨v, (H.mem_incEdges_iff.mp he).2⟩
    exact hno e (H.mem_incEdges_iff.mp he).1 (by omega)

/-- Trivial cut upper bound (`main.tex:153, 180, 208`): when `#H.verts ≥ 2` and `ω ≥ 0`,
`λ(H) ≤ δ_ω(H)`. -/
theorem minCut_le_minWeightedDegree {H : MultiHypergraph V E} {ω : E → ℝ}
    (hV : 2 ≤ #H.verts) (hω : ∀ e ∈ H.edges, 0 ≤ ω e) :
    minCut H ω ≤ minWeightedDegree H ω := by
  have hne : H.verts.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv, hdeg⟩ := exists_weightedDegree_eq_minWeightedDegree ω hne
  calc minCut H ω ≤ H.cutVal ω {v} := minCut_le_cutVal ω (isNonTrivialCut_singleton hV hv)
    _ ≤ weightedDegree H ω v := cutVal_singleton_le_weightedDegree hω v
    _ = minWeightedDegree H ω := hdeg

end MinCut

/-! ### Contraction maps, subset/hyperedge contraction, and master safe-contraction theorems -/

section Contraction

variable {V W E : Type*}

/-- Vertex-merging map sending every vertex in `S` to representative `r` and fixing `V \ S`. -/
noncomputable def contractMap (S : Finset V) (r : V) (x : V) : V :=
  @ite _ (x ∈ S) (Classical.dec _) r x

/-- `contractMap S r` sends every member of `S` to `r`. -/
theorem contractMap_of_mem {S : Finset V} {r x : V} (hx : x ∈ S) :
    contractMap S r x = r := by
  simp only [contractMap, hx, ↓reduceIte]

/-- `contractMap S r` fixes every vertex outside `S`. -/
theorem contractMap_of_notMem {S : Finset V} {r x : V} (hx : x ∉ S) :
    contractMap S r x = x := by
  simp only [contractMap, hx, ↓reduceIte]

/-- Contraction of a vertex subset `S ⊆ H.verts` to representative `r` via
`MultiHypergraph.contract`. -/
noncomputable def contractSet (H : MultiHypergraph V E) (S : Finset V) (r : V) :
    MultiHypergraph V E :=
  H.contract (contractMap S r)

/-- Bridge between `contractSet` and `MultiHypergraph.contract`. -/
theorem contractSet_eq_contract (H : MultiHypergraph V E) (S : Finset V) (r : V) :
    contractSet H S r = H.contract (contractMap S r) := by rfl

/-- Membership in `(contractSet H S r).verts`. -/
theorem mem_contractSet_verts_iff {H : MultiHypergraph V E} {S : Finset V} {r w : V} :
    w ∈ (contractSet H S r).verts ↔ ∃ v ∈ H.verts, contractMap S r v = w :=
  MultiHypergraph.mem_contract_verts_iff

/-- Membership in `(contractSet H S r).inc e`. -/
theorem mem_contractSet_inc_iff {H : MultiHypergraph V E} {S : Finset V} {r : V} {e : E} {w : V} :
    w ∈ (contractSet H S r).inc e ↔ ∃ v ∈ H.inc e, contractMap S r v = w :=
  MultiHypergraph.mem_contract_inc_iff

/-- Edge set of `contractSet` equals `H.edges`. -/
theorem contractSet_edges (H : MultiHypergraph V E) (S : Finset V) (r : V) :
    (contractSet H S r).edges = H.edges := by rfl

/-- Contraction of two vertices `u, v` into `u` (`main.tex:144`). -/
noncomputable def contractPair (H : MultiHypergraph V E) (u v : V) : MultiHypergraph V E :=
  let _ := Classical.decEq V
  contractSet H {u, v} u

/-- Contraction of a hyperedge `e` into representative `r`, deleting `e` from `H.edges`
(`main.tex:145`). -/
noncomputable def contractEdge (H : MultiHypergraph V E) (e : E) (r : V) : MultiHypergraph V E :=
  (contractSet H (H.inc e) r).deleteEdges {e}

/-- Vertex set of `contractEdge H e r` equals `(contractSet H (H.inc e) r).verts`. -/
theorem contractEdge_verts (H : MultiHypergraph V E) (e : E) (r : V) :
    (contractEdge H e r).verts = (contractSet H (H.inc e) r).verts := by
  simp only [contractEdge, MultiHypergraph.deleteEdges_verts]

/-- Membership in `(contractEdge H e r).edges`. -/
theorem mem_contractEdge_edges_iff {H : MultiHypergraph V E} {e f : E} {r : V} :
    f ∈ (contractEdge H e r).edges ↔ f ∈ H.edges ∧ f ≠ e := by
  simp only [contractEdge, MultiHypergraph.mem_deleteEdges_edges_iff, contractSet_edges,
    Finset.mem_singleton]

/-- Incidence set of `f ≠ e` in `contractEdge H e r`. -/
theorem contractEdge_inc_of_ne {H : MultiHypergraph V E} {e f : E} {r : V} (hne : f ≠ e) :
    (contractEdge H e r).inc f = (contractSet H (H.inc e) r).inc f :=
  MultiHypergraph.deleteEdges_inc_of_notMem (by simp [hne])

/-- Contracted vertex weight `c'(w) := ∑_{v ∈ V, φ(v) = w} c(v)` (`main.tex:144-145`). -/
noncomputable def contractVertWeight (H : MultiHypergraph V E) (c : V → ℝ) (φ : V → W) (w : W) :
    ℝ :=
  let _ := Classical.decPred (fun v : V ↦ φ v = w)
  ∑ v ∈ H.verts.filter (fun v ↦ φ v = w), c v

/-- Contracting two distinct vertices `u, v ∈ H.verts` sums their vertex weights:
`c'(u) = c(u) + c(v)` (`main.tex:144`). -/
theorem contractVertWeight_pair [DecidableEq V] {H : MultiHypergraph V E} (c : V → ℝ) {u v : V}
    (hu : u ∈ H.verts) (hv : v ∈ H.verts) (huv : u ≠ v) :
    contractVertWeight H c (contractMap {u, v} u) u = c u + c v := by
  classical
  rw [contractVertWeight]
  have hfilt :
      @Finset.filter V (fun x ↦ contractMap {u, v} u x = u) (Classical.decPred _) H.verts =
        {u, v} := by
    ext x
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    simp only [contractMap, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hx⟩
      by_cases hmem : x = u ∨ x = v
      · exact hmem
      · simp only [hmem, ↓reduceIte] at hx
        exact Or.inl hx
    · rintro (rfl | rfl)
      · exact ⟨hu, by simp⟩
      · exact ⟨hv, by simp⟩
  rw [hfilt, Finset.sum_pair huv]

/-- Contracting a vertex subset `S ⊆ H.verts` onto `r ∈ S` gives `c'(r) = ∑_{v ∈ S} c(v)`
(`main.tex:145`). -/
theorem contractVertWeight_set {H : MultiHypergraph V E} (c : V → ℝ) {S : Finset V}
    (hS : S ⊆ H.verts) {r : V} (hr : r ∈ S) :
    contractVertWeight H c (contractMap S r) r = vertWeightSum c S := by
  classical
  rw [contractVertWeight]
  have hfilt :
      @Finset.filter V (fun x ↦ contractMap S r x = r) (Classical.decPred _) H.verts = S := by
    ext x
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    simp only [contractMap]
    constructor
    · rintro ⟨_, hx⟩
      by_cases hxS : x ∈ S
      · exact hxS
      · simp only [hxS, ↓reduceIte] at hx
        exact hx ▸ hr
    · intro hxS
      exact ⟨hS hxS, by simp [hxS]⟩
  rw [hfilt, vertWeightSum]

/-- Contracting `{u, v}` onto `u` gives incident edge set `I'(u) = I(u) ∪ I(v)` (`main.tex:144`). -/
theorem incEdges_contractPair [DecidableEq E] {H : MultiHypergraph V E} {u v : V} :
    (contractPair H u v).incEdges u = H.incEdges u ∪ H.incEdges v := by
  classical
  ext e
  simp only [contractPair, contractSet, MultiHypergraph.mem_incEdges_iff,
    MultiHypergraph.contract_edges, MultiHypergraph.mem_contract_inc_iff, Finset.mem_union,
    contractMap]
  constructor
  · rintro ⟨he, x, hx, hmap⟩
    by_cases hxuv : x ∈ (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) u {v})
    · rcases Finset.mem_insert.mp hxuv with rfl | hxv
      · exact Or.inl ⟨he, hx⟩
      · rw [Finset.mem_singleton.mp hxv] at hx
        exact Or.inr ⟨he, hx⟩
    · simp only [hxuv, ↓reduceIte] at hmap
      subst hmap
      exact Or.inl ⟨he, hx⟩
  · rintro (⟨he, hu⟩ | ⟨he, hv⟩)
    · refine ⟨he, u, hu, ?_⟩
      have huin : u ∈ (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) u {v}) :=
        Finset.mem_insert_self u {v}
      simp [huin]
    · refine ⟨he, v, hv, ?_⟩
      have hvin : v ∈ (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) u {v}) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      simp [hvin]

/-- Contracting hyperedge `e` onto `r ∈ H.inc e` gives `I'(r) = (⋃_{v ∈ e} I(v)) \ {e}`
(`main.tex:145`). -/
theorem incEdges_contractEdge [DecidableEq E] {H : MultiHypergraph V E} {e : E} {r : V}
    (hr : r ∈ H.inc e) :
    (contractEdge H e r).incEdges r = incidentEdgesSet H (H.inc e) \ {e} := by
  classical
  ext f
  simp only [contractEdge, contractSet, MultiHypergraph.mem_incEdges_iff,
    MultiHypergraph.mem_deleteEdges_edges_iff, MultiHypergraph.contract_edges,
    Finset.mem_sdiff, Finset.mem_singleton, mem_incidentEdgesSet_iff]
  constructor
  · rintro ⟨⟨hfH, hne⟩, hinc⟩
    rw [MultiHypergraph.deleteEdges_inc_of_notMem (by simp [hne]),
      MultiHypergraph.mem_contract_inc_iff] at hinc
    rcases hinc with ⟨x, hx, hmap⟩
    simp only [contractMap] at hmap
    by_cases hxe : x ∈ H.inc e
    · exact ⟨⟨x, hxe, hfH, hx⟩, hne⟩
    · simp only [hxe, ↓reduceIte] at hmap
      subst hmap
      exact ⟨⟨x, hr, hfH, hx⟩, hne⟩
  · rintro ⟨⟨x, hxe, hfH, hxf⟩, hne⟩
    refine ⟨⟨hfH, hne⟩, ?_⟩
    rw [MultiHypergraph.deleteEdges_inc_of_notMem (by simp [hne]),
      MultiHypergraph.mem_contract_inc_iff]
    exact ⟨x, hxf, by simp [contractMap, hxe]⟩

/-- A cut `A ⊆ H.verts` *respects* a contraction map `φ` if it is constant on `φ`-fibers within
`H.verts` (no pair of vertices mapped to the same vertex is separated by `A`). -/
def CutRespects (H : MultiHypergraph V E) (φ : V → W) (A : Finset V) : Prop :=
  ∀ u ∈ H.verts, ∀ v ∈ H.verts, φ u = φ v → (u ∈ A ↔ v ∈ A)

/-- Characterization of `CutRespects`. -/
theorem cutRespects_iff {H : MultiHypergraph V E} {φ : V → W} {A : Finset V} :
    CutRespects H φ A ↔ ∀ u ∈ H.verts, ∀ v ∈ H.verts, φ u = φ v → (u ∈ A ↔ v ∈ A) := Iff.rfl

/-- For `contractMap S r` with `r ∈ S`, a cut respects the map iff it does not split `S`
(every two vertices of `S ∩ H.verts` lie on the same side). -/
theorem cutRespects_contractMap_iff {H : MultiHypergraph V E} {S : Finset V} {r : V}
    (hS : S ⊆ H.verts) (hr : r ∈ S) {A : Finset V} :
    CutRespects H (contractMap S r) A ↔ ∀ u ∈ S, ∀ v ∈ S, (u ∈ A ↔ v ∈ A) := by
  classical
  constructor
  · intro hresp u hu v hv
    exact hresp u (hS hu) v (hS hv) (by simp [contractMap, hu, hv])
  · intro hSsame u hu v hv heq
    by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
    · exact hSsame u huS v hvS
    · simp only [contractMap, huS, hvS, ↓reduceIte] at heq
      rw [← heq]
      exact hSsame u huS r hr
    · simp only [contractMap, huS, hvS, ↓reduceIte] at heq
      rw [heq]
      exact (hSsame v hvS r hr).symm
    · simp only [contractMap, huS, hvS, ↓reduceIte] at heq
      rw [heq]

/-- Pullback of a subset `A' ⊆ (H.contract φ).verts` to `H.verts`. -/
noncomputable def pullbackCut (H : MultiHypergraph V E) (φ : V → W) (A' : Finset W) : Finset V :=
  @Finset.filter V (fun v ↦ φ v ∈ A') (Classical.decPred _) H.verts

/-- Membership in `pullbackCut`. -/
theorem mem_pullbackCut_iff {H : MultiHypergraph V E} {φ : V → W} {A' : Finset W} {v : V} :
    v ∈ pullbackCut H φ A' ↔ v ∈ H.verts ∧ φ v ∈ A' := by
  classical
  simp only [pullbackCut, Finset.mem_filter]

/-- The pullback of any cut of `H.contract φ` has the exact same cut edges in `H`. -/
theorem cutEdges_contract_eq_preimage (H : MultiHypergraph V E) (φ : V → W) (A' : Finset W) :
    (H.contract φ).cutEdges A' = H.cutEdges (pullbackCut H φ A') := by
  classical
  ext e
  simp only [MultiHypergraph.mem_cutEdges_iff, MultiHypergraph.contract_edges,
    MultiHypergraph.mem_contract_inc_iff, mem_pullbackCut_iff]
  constructor
  · rintro ⟨he, ⟨_, ⟨u, hu, rfl⟩, huA⟩, ⟨_, ⟨v, hv, rfl⟩, hvA⟩⟩
    exact ⟨he, ⟨u, hu, H.inc_subset_verts he hu, huA⟩,
      ⟨v, hv, fun h ↦ hvA h.2⟩⟩
  · rintro ⟨he, ⟨u, hu, _, huA⟩, ⟨v, hv, hvA⟩⟩
    exact ⟨he, ⟨φ u, ⟨u, hu, rfl⟩, huA⟩,
      ⟨φ v, ⟨v, hv, rfl⟩, fun h ↦ hvA ⟨H.inc_subset_verts he hv, h⟩⟩⟩

/-- The pullback of any cut of `H.contract φ` has the exact same cut value in `H`. -/
theorem cutVal_contract_eq_preimage (H : MultiHypergraph V E) (ω : E → ℝ) (φ : V → W)
    (A' : Finset W) :
    (H.contract φ).cutVal ω A' = H.cutVal ω (pullbackCut H φ A') := by
  rw [MultiHypergraph.cutVal_def, MultiHypergraph.cutVal_def, cutEdges_contract_eq_preimage]

/-- The pullback of a non-trivial cut of `H.contract φ` is a non-trivial cut of `H`. -/
theorem isNonTrivialCut_pullback {H : MultiHypergraph V E} {φ : V → W} {A' : Finset W}
    (hA' : IsNonTrivialCut (H.contract φ) A') :
    IsNonTrivialCut H (pullbackCut H φ A') := by
  obtain ⟨hsub, ⟨w₁, hw₁⟩, w₂, hw₂V, hw₂A⟩ := isNonTrivialCut_iff.mp hA'
  obtain ⟨v₁, hv₁H, rfl⟩ := MultiHypergraph.mem_contract_verts_iff.mp (hsub hw₁)
  obtain ⟨v₂, hv₂H, rfl⟩ := MultiHypergraph.mem_contract_verts_iff.mp hw₂V
  refine isNonTrivialCut_iff.mpr ⟨fun v hv ↦ (mem_pullbackCut_iff.mp hv).1,
    ⟨v₁, mem_pullbackCut_iff.mpr ⟨hv₁H, hw₁⟩⟩,
    v₂, hv₂H, fun h ↦ hw₂A (mem_pullbackCut_iff.mp h).2⟩

/-- A non-trivial cut `A` of `H` that respects `φ` descends to a non-trivial cut `φ '' A` of
`H.contract φ` with the same cut value. -/
theorem isNonTrivialCut_image_of_respects [DecidableEq W] {H : MultiHypergraph V E} {φ : V → W}
    {A : Finset V} (hA : IsNonTrivialCut H A) (hresp : CutRespects H φ A) :
    IsNonTrivialCut (H.contract φ) (A.image φ) := by
  obtain ⟨hsub, ⟨u, huA⟩, v, hvH, hvA⟩ := isNonTrivialCut_iff.mp hA
  refine isNonTrivialCut_iff.mpr ⟨?_, ⟨φ u, Finset.mem_image_of_mem φ huA⟩,
    φ v, MultiHypergraph.mem_contract_verts_iff.mpr ⟨v, hvH, rfl⟩, ?_⟩
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨x, hxA, rfl⟩
    exact MultiHypergraph.mem_contract_verts_iff.mpr ⟨x, hsub hxA, rfl⟩
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hxA, hxeq⟩
    exact hvA ((hresp x (hsub hxA) v hvH hxeq).mp hxA)

/-- A cut `A ⊆ H.verts` respecting `φ` has the exact same cut value on `H.contract φ`. -/
theorem cutVal_contract_image_of_respects [DecidableEq W] {H : MultiHypergraph V E} (ω : E → ℝ)
    {φ : V → W} {A : Finset V} (hsub : A ⊆ H.verts) (hresp : CutRespects H φ A) :
    (H.contract φ).cutVal ω (A.image φ) = H.cutVal ω A := by
  rw [cutVal_contract_eq_preimage]
  congr 1
  ext v
  simp only [mem_pullbackCut_iff, Finset.mem_image]
  constructor
  · rintro ⟨hvH, x, hxA, hxeq⟩
    exact (hresp x (hsub hxA) v hvH hxeq).mp hxA
  · intro hvA
    exact ⟨hsub hvA, v, hvA, rfl⟩

/-- Contracting vertices never decreases the minimum cut value
(provided `#(H.contract φ).verts ≥ 2`). -/
theorem minCut_le_minCut_contract {H : MultiHypergraph V E} (ω : E → ℝ) (φ : V → W)
    (hV' : 2 ≤ #(H.contract φ).verts) :
    minCut H ω ≤ minCut (H.contract φ) ω := by
  obtain ⟨A', hA', hval'⟩ := exists_minCut (H := H.contract φ) ω hV'
  rw [← hval', cutVal_contract_eq_preimage]
  exact minCut_le_cutVal ω (isNonTrivialCut_pullback hA')

/-- Deleting edges of size `≤ 1` or weight `0` preserves the cut value of every cut `A`. -/
theorem cutVal_deleteEdges_eq_of_trivial {H : MultiHypergraph V E} (ω : E → ℝ) (F : Finset E)
    (hF : ∀ e ∈ F, #(H.inc e) ≤ 1 ∨ ω e = 0) (A : Finset V) :
    (H.deleteEdges F).cutVal ω A = H.cutVal ω A := by
  classical
  rw [MultiHypergraph.cutVal_def, MultiHypergraph.cutVal_def]
  have hsub : (H.deleteEdges F).cutEdges A ⊆ H.cutEdges A := by
    intro e he
    rw [MultiHypergraph.mem_cutEdges_iff] at he ⊢
    obtain ⟨he', hu, hv⟩ := he
    have heH := (MultiHypergraph.mem_deleteEdges_edges_iff.mp he').1
    rw [MultiHypergraph.deleteEdges_inc_of_mem_edges he'] at hu hv
    exact ⟨heH, hu, hv⟩
  apply Finset.sum_subset hsub
  intro e he hnot
  have heF : e ∈ F := by
    by_contra hnotF
    apply hnot
    rw [MultiHypergraph.mem_cutEdges_iff] at he ⊢
    have he' : e ∈ (H.deleteEdges F).edges :=
      MultiHypergraph.mem_deleteEdges_edges_iff.mpr ⟨he.1, hnotF⟩
    rw [MultiHypergraph.deleteEdges_inc_of_mem_edges he']
    exact ⟨he', he.2.1, he.2.2⟩
  rcases hF e heF with hcard | hzero
  · exfalso
    rw [MultiHypergraph.mem_cutEdges_iff] at he
    obtain ⟨_, ⟨u, hu, huA⟩, ⟨v, hv, hvA⟩⟩ := he
    have hne : u ≠ v := fun h ↦ hvA (h ▸ huA)
    have hpair : ({u, v} : Finset V) ⊆ H.inc e := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu
      · rw [Finset.mem_singleton.mp hx]; exact hv
    have hle := Finset.card_le_card hpair
    rw [Finset.card_pair hne] at hle
    omega
  · exact hzero

/-- Deleting edges of size `≤ 1` or weight `0` preserves `minCut` identically. -/
theorem minCut_deleteEdges_eq_of_trivial {H : MultiHypergraph V E} (ω : E → ℝ) (F : Finset E)
    (hV : 2 ≤ #H.verts) (hF : ∀ e ∈ F, #(H.inc e) ≤ 1 ∨ ω e = 0) :
    minCut (H.deleteEdges F) ω = minCut H ω := by
  have hV' : 2 ≤ #(H.deleteEdges F).verts := by
    simpa only [MultiHypergraph.deleteEdges_verts] using hV
  apply le_antisymm
  · obtain ⟨A, hA, hval⟩ := exists_minCut ω hV
    have hA' : IsNonTrivialCut (H.deleteEdges F) A := by
      simpa only [IsNonTrivialCut, MultiHypergraph.deleteEdges_verts] using hA
    calc minCut (H.deleteEdges F) ω ≤ (H.deleteEdges F).cutVal ω A := minCut_le_cutVal ω hA'
      _ = H.cutVal ω A := cutVal_deleteEdges_eq_of_trivial ω F hF A
      _ = minCut H ω := hval
  · obtain ⟨A, hA', hval'⟩ := exists_minCut (H := H.deleteEdges F) ω hV'
    have hA : IsNonTrivialCut H A := by
      simpa only [IsNonTrivialCut, MultiHypergraph.deleteEdges_verts] using hA'
    calc minCut H ω ≤ H.cutVal ω A := minCut_le_cutVal ω hA
      _ = (H.deleteEdges F).cutVal ω A := (cutVal_deleteEdges_eq_of_trivial ω F hF A).symm
      _ = minCut (H.deleteEdges F) ω := hval'

/-- Deleting the contracted hyperedge `e` after contracting `H.inc e` onto `r` does not change
any cut value (since `e` becomes a singleton `{r}` or empty). -/
theorem cutVal_contractEdge_eq_contractSet (H : MultiHypergraph V E) (ω : E → ℝ) (e : E) (r : V)
    (A : Finset V) :
    (contractEdge H e r).cutVal ω A = (contractSet H (H.inc e) r).cutVal ω A := by
  classical
  apply cutVal_deleteEdges_eq_of_trivial
  intro f hf
  rw [Finset.mem_singleton.mp hf]
  left
  have hsub : (contractSet H (H.inc e) r).inc e ⊆ {r} := by
    intro w hw
    rw [contractSet, MultiHypergraph.mem_contract_inc_iff] at hw
    rcases hw with ⟨v, hv, rfl⟩
    simp [contractMap, hv]
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Deleting the contracted hyperedge `e` after contracting `H.inc e` preserves `minCut`. -/
theorem minCut_contractEdge_eq_contractSet {H : MultiHypergraph V E} (ω : E → ℝ) (e : E) (r : V)
    (hV' : 2 ≤ #(contractSet H (H.inc e) r).verts) :
    minCut (contractEdge H e r) ω = minCut (contractSet H (H.inc e) r) ω := by
  classical
  apply minCut_deleteEdges_eq_of_trivial _ _ hV'
  intro f hf
  rw [Finset.mem_singleton.mp hf]
  left
  have hsub : (contractSet H (H.inc e) r).inc e ⊆ {r} := by
    intro w hw
    rw [contractSet, MultiHypergraph.mem_contract_inc_iff] at hw
    rcases hw with ⟨v, hv, rfl⟩
    simp [contractMap, hv]
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- **Master Bound-Preserving Contraction Theorem**: Suppose `λ(H) ≤ lamHat` and every non-trivial
cut of `H` that splits some `φ`-fiber has value `≥ lamHat`. Then:
1. If `#(H.contract φ).verts = 1`, then `minCut H ω = lamHat`;
2. If `2 ≤ #(H.contract φ).verts`, then `min lamHat (minCut (H.contract φ) ω) = minCut H ω`. -/
theorem safeContraction_minCut {H : MultiHypergraph V E} {ω : E → ℝ} {φ : V → W} {lamHat : ℝ}
    (hV : 2 ≤ #H.verts) (hle : minCut H ω ≤ lamHat)
    (hsafe : ∀ A, IsNonTrivialCut H A → ¬ CutRespects H φ A → lamHat ≤ H.cutVal ω A) :
    (#(H.contract φ).verts = 1 → minCut H ω = lamHat) ∧
      (2 ≤ #(H.contract φ).verts → min lamHat (minCut (H.contract φ) ω) = minCut H ω) := by
  classical
  constructor
  · intro h1
    apply le_antisymm hle
    obtain ⟨A, hA, hval⟩ := exists_minCut ω hV
    rw [← hval]
    apply hsafe A hA
    intro hresp
    have hA' := isNonTrivialCut_image_of_respects hA hresp
    obtain ⟨_, ⟨w₁, hw₁⟩, w₂, hw₂V, hw₂A⟩ := isNonTrivialCut_iff.mp hA'
    have hw₁V : w₁ ∈ (H.contract φ).verts := hA'.2.subset hw₁
    have hne : w₁ ≠ w₂ := fun h ↦ hw₂A (h ▸ hw₁)
    have h2 : 2 ≤ #(H.contract φ).verts := by
      calc 2 = #({w₁, w₂} : Finset W) := (Finset.card_pair hne).symm
        _ ≤ #(H.contract φ).verts := Finset.card_le_card (by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hw₁V
          · rw [Finset.mem_singleton.mp hx]; exact hw₂V)
    omega
  · intro hV'
    apply le_antisymm
    · obtain ⟨A, hA, hval⟩ := exists_minCut ω hV
      by_cases hresp : CutRespects H φ A
      · have hA' := isNonTrivialCut_image_of_respects hA hresp
        have hcut : minCut (H.contract φ) ω ≤ minCut H ω := by
          rw [← hval, ← cutVal_contract_image_of_respects ω hA.2.subset hresp]
          exact minCut_le_cutVal ω hA'
        exact le_trans (min_le_right _ _) hcut
      · have hge : lamHat ≤ minCut H ω := hval ▸ hsafe A hA hresp
        exact le_trans (min_le_left _ _) hge
    · exact le_min hle (minCut_le_minCut_contract ω φ hV')

/-- Corollary of `safeContraction_minCut`: whenever `minCut H ω < lamHat`, the contracted
hypergraph still has at least `2` vertices and the exact same minimum cut `λ(H') = λ(H)`. -/
theorem safeContraction_minCut_of_lt {H : MultiHypergraph V E} {ω : E → ℝ} {φ : V → W}
    {lamHat : ℝ} (hV : 2 ≤ #H.verts) (hlt : minCut H ω < lamHat)
    (hsafe : ∀ A, IsNonTrivialCut H A → ¬ CutRespects H φ A → lamHat ≤ H.cutVal ω A) :
    2 ≤ #(H.contract φ).verts ∧ minCut (H.contract φ) ω = minCut H ω := by
  have hmaster := safeContraction_minCut hV (le_of_lt hlt) hsafe
  have hne1 : #(H.contract φ).verts ≠ 1 := fun h1 ↦ (ne_of_lt hlt) (hmaster.1 h1)
  have hpos : 0 < #(H.contract φ).verts := by
    classical
    rw [MultiHypergraph.contract_verts]
    exact Finset.card_pos.mpr ((Finset.card_pos.mp (by omega : 0 < #H.verts)).image φ)
  have hV' : 2 ≤ #(H.contract φ).verts := by omega
  have hmin := hmaster.2 hV'
  refine ⟨hV', ?_⟩
  rcases min_cases lamHat (minCut (H.contract φ) ω) with ⟨heq, _⟩ | ⟨heq, _⟩
  · exfalso; linarith
  · linarith

/-- **Master Unconditional Safe Contraction Theorem**: If `#(H.contract φ).verts ≥ 2` and there
exists a minimum cut of `H` respecting `φ`, then `minCut (H.contract φ) ω = minCut H ω`. -/
theorem exactContraction_minCut {H : MultiHypergraph V E} {ω : E → ℝ} {φ : V → W}
    (hV' : 2 ≤ #(H.contract φ).verts)
    (hex : ∃ A, IsNonTrivialCut H A ∧ CutRespects H φ A ∧ H.cutVal ω A = minCut H ω) :
    minCut (H.contract φ) ω = minCut H ω := by
  classical
  apply le_antisymm
  · rcases hex with ⟨A, hA, hresp, hval⟩
    rw [← hval, ← cutVal_contract_image_of_respects ω hA.2.subset hresp]
    exact minCut_le_cutVal ω (isNonTrivialCut_image_of_respects hA hresp)
  · exact minCut_le_minCut_contract ω φ hV'

end Contraction

/-! ### Connected edge paths (`main.tex:140`) and equivalence with `VertReachable` -/

section ConnectedPaths

variable {V E : Type*}

/-- A *connected path* `P = (e_1, ..., e_s)` in `H` (`main.tex:140`): a finite sequence of
pairwise distinct hyperedges in `H.edges` such that consecutive hyperedges intersect. -/
def IsConnectedEdgePath (H : MultiHypergraph V E) (P : List E) : Prop :=
  P.Nodup ∧ (∀ e ∈ P, e ∈ H.edges) ∧
    ∀ (i : ℕ) (hi : i + 1 < P.length),
      ∃ v : V, v ∈ H.inc P[i] ∧ v ∈ H.inc P[i + 1]

/-- A connected path `P` *connects* vertex `u` to vertex `v` if `P` is nonempty, `u` lies in its
first hyperedge, and `v` lies in its last hyperedge. -/
def IsConnectedEdgePathBetween (H : MultiHypergraph V E) (u v : V) (P : List E) : Prop :=
  IsConnectedEdgePath H P ∧ ∃ hne : P ≠ [], u ∈ H.inc (P.head hne) ∧ v ∈ H.inc (P.getLast hne)

/-- Every vertex in a hyperedge along a connected path is reachable from any vertex in its first
hyperedge. -/
private lemma vertReachable_of_isConnectedEdgePath_idx {H : MultiHypergraph V E} {P : List E}
    (hP : IsConnectedEdgePath H P) :
    ∀ (i : ℕ) (hi : i < P.length) (u v : V),
      u ∈ H.inc P[0] → v ∈ H.inc P[i] → H.VertReachable u v := by
  intro i
  induction i with
  | zero =>
    intro hi u v hu hv
    exact MultiHypergraph.VertReachable.of_mem_inc (hP.2.1 _ (List.getElem_mem hi)) hu hv
  | succ k ih =>
    intro hk u v hu hv
    obtain ⟨w, hw1, hw2⟩ := hP.2.2 k hk
    have hreach1 : H.VertReachable u w := ih (by omega) u w hu hw1
    have hreach2 : H.VertReachable w v :=
      MultiHypergraph.VertReachable.of_mem_inc (hP.2.1 _ (List.getElem_mem hk)) hw2 hv
    exact hreach1.trans hreach2

/-- If a connected edge path connects `u` to `v`, then `H.VertReachable u v`. -/
theorem vertReachable_of_isConnectedEdgePathBetween {H : MultiHypergraph V E} {u v : V}
    {P : List E} (hP : IsConnectedEdgePathBetween H u v P) :
    H.VertReachable u v := by
  rcases hP with ⟨hpath, hne, hu, hv⟩
  have hlen : 0 < P.length := List.length_pos_of_ne_nil hne
  have hhead : P.head hne = P[0] := List.head_eq_getElem hne
  have hlast : P.getLast hne = P[P.length - 1] := List.getLast_eq_getElem hne
  rw [hhead] at hu
  rw [hlast] at hv
  exact vertReachable_of_isConnectedEdgePath_idx hpath (P.length - 1) (by omega) u v hu hv

/-- Shortcut any edge walk connecting `u` to `v` into a `Nodup` connected edge path connecting
`u` to `v`. -/
private lemma exists_nodup_edgePath_of_walk {H : MultiHypergraph V E} {u v : V} :
    ∀ (n : ℕ) (P : List E), P.length ≤ n →
      (∀ e ∈ P, e ∈ H.edges) →
      (∀ (i : ℕ) (hi : i + 1 < P.length), ∃ w : V, w ∈ H.inc P[i] ∧ w ∈ H.inc P[i + 1]) →
      (∃ hne : P ≠ [], u ∈ H.inc (P.head hne) ∧ v ∈ H.inc (P.getLast hne)) →
      ∃ Q : List E, IsConnectedEdgePathBetween H u v Q := by
  intro n
  induction n with
  | zero =>
    intro P hlen _ _ ⟨hne, _⟩
    have := List.length_pos_of_ne_nil hne
    omega
  | succ n ih =>
    intro P hlen hmem hstep ⟨hne, hu, hv⟩
    by_cases hnd : P.Nodup
    · exact ⟨P, ⟨hnd, hmem, hstep⟩, hne, hu, hv⟩
    · -- Find a repeated hyperedge `P[i] = P[j]` with `i < j` and excise `P[i+1..j]`
      classical
      have hdup : ∃ (i j : ℕ) (hi : i < P.length) (hj : j < P.length),
          i < j ∧ P[i] = P[j] := by
        rw [List.nodup_iff_injective_getElem] at hnd
        dsimp only [Function.Injective] at hnd
        push Not at hnd
        rcases hnd with ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, hneij⟩
        have hne_val : i ≠ j := fun h ↦ hneij (Fin.ext h)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · exact ⟨i, j, hi, hj, hlt, hij⟩
        · exact ⟨j, i, hj, hi, hgt, hij.symm⟩
      rcases hdup with ⟨i, j, hi, hj, hij, heq⟩
      let Q : List E := P.take (i + 1) ++ P.drop (j + 1)
      have htake_len : (P.take (i + 1)).length = i + 1 := by
        rw [List.length_take]; omega
      have hQlen : Q.length = i + 1 + (P.length - (j + 1)) := by
        simp only [Q, List.length_append, htake_len, List.length_drop]
      have hQlt : Q.length ≤ n := by omega
      have hQne : Q ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [List.length_nil] at this
        omega
      have hQmem : ∀ e ∈ Q, e ∈ H.edges := by
        intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hmem e (List.mem_of_mem_take h1)
        · exact hmem e (List.mem_of_mem_drop h2)
      have hQget : ∀ (k : ℕ) (hk : k < Q.length),
          Q[k] = if k ≤ i then P[k]'(by omega) else P[k + (j - i)]'(by omega) := by
        intro k hk
        simp only [Q]
        by_cases hki : k ≤ i
        · have hlt_t : k < (P.take (i + 1)).length := by omega
          rw [List.getElem_append_left hlt_t, List.getElem_take]
          simp only [hki, ↓reduceIte]
        · have hge_t : (P.take (i + 1)).length ≤ k := by omega
          rw [List.getElem_append_right hge_t, List.getElem_drop]
          simp only [hki, ↓reduceIte]
          congr 1
          omega
      have hQstep : ∀ (k : ℕ) (hk : k + 1 < Q.length),
          ∃ w : V, w ∈ H.inc Q[k] ∧ w ∈ H.inc Q[k + 1] := by
        intro k hk
        rw [hQget k (by omega), hQget (k + 1) hk]
        by_cases hk1 : k + 1 ≤ i
        · have hk0 : k ≤ i := by omega
          simp only [hk0, hk1, ↓reduceIte]
          exact hstep k (by omega)
        · by_cases hk0 : k ≤ i
          · have hki : k = i := by omega
            simp only [hk0, hk1, ↓reduceIte]
            have h1 : P[k]'(by omega) = P[j]'(by omega) := by
              simpa only [hki] using heq
            have h2 : k + 1 + (j - i) = j + 1 := by omega
            rw [h1]
            simpa only [h2] using hstep j (by omega)
          · simp only [hk0, hk1, ↓reduceIte]
            have h2 : k + 1 + (j - i) = k + (j - i) + 1 := by omega
            simpa only [h2] using hstep (k + (j - i)) (by omega)
      have hQhead : u ∈ H.inc (Q.head hQne) := by
        rw [List.head_eq_getElem hQne, hQget 0 (by omega)]
        simp only [Nat.zero_le, ↓reduceIte]
        rwa [List.head_eq_getElem hne] at hu
      have hQlast : v ∈ H.inc (Q.getLast hQne) := by
        rw [List.getLast_eq_getElem hQne, hQget (Q.length - 1) (by omega)]
        rw [List.getLast_eq_getElem hne] at hv
        by_cases hlast : Q.length - 1 ≤ i
        · have hjlast : j = P.length - 1 := by omega
          have hqidx : Q.length - 1 = i := by omega
          simp only [hlast, ↓reduceIte]
          have h1 : P[Q.length - 1]'(by omega) = P[j]'(by omega) := by
            simpa only [hqidx] using heq
          rw [h1]
          simpa only [hjlast] using hv
        · simp only [hlast, ↓reduceIte]
          have hidx : Q.length - 1 + (j - i) = P.length - 1 := by omega
          simpa only [hidx] using hv
      exact ih Q hQlt hQmem hQstep ⟨hQne, hQhead, hQlast⟩

/-- Equivalence between `MultiHypergraph.VertReachable` (for distinct vertices `u ≠ v`) and
existence of a pairwise-distinct connected edge path `IsConnectedEdgePathBetween H u v P`
(`main.tex:140`). -/
theorem exists_isConnectedEdgePath_iff_vertReachable {H : MultiHypergraph V E} {u v : V}
    (hne : u ≠ v) :
    (∃ P : List E, IsConnectedEdgePathBetween H u v P) ↔ H.VertReachable u v := by
  constructor
  · rintro ⟨P, hP⟩
    exact vertReachable_of_isConnectedEdgePathBetween hP
  · intro hreach
    have hrt : Relation.ReflTransGen H.Adj u v :=
      ((MultiHypergraph.vertReachable_def H u v).mp hreach).2.2
    -- Build an edge walk from `Relation.ReflTransGen H.Adj u v` (since `u ≠ v`, ≥ 1 step)
    have hwalk : ∀ {x y : V}, Relation.ReflTransGen H.Adj x y → x ≠ y →
        ∃ P : List E, (∀ e ∈ P, e ∈ H.edges) ∧
          (∀ (i : ℕ) (hi : i + 1 < P.length), ∃ w : V, w ∈ H.inc P[i] ∧ w ∈ H.inc P[i + 1]) ∧
          ∃ hneP : P ≠ [], x ∈ H.inc (P.head hneP) ∧ y ∈ H.inc (P.getLast hneP) := by
      intro x y hxy
      induction hxy with
      | refl => intro h; exact False.elim (h rfl)
      | @tail b c hxb hbc ih =>
        intro hxc
        obtain ⟨e, heH, hbe, hce⟩ := (MultiHypergraph.adj_def H b c).mp hbc
        by_cases hxb_eq : x = b
        · subst hxb_eq
          refine ⟨[e], by simpa using heH, ?_, List.cons_ne_nil _ _, by simpa using hbe,
            by simpa using hce⟩
          intro i hi; simp at hi
        · obtain ⟨P, hPmem, hPstep, hPne, hxP, hbP⟩ := ih hxb_eq
          refine ⟨P ++ [e], ?_, ?_, List.append_ne_nil_of_left_ne_nil hPne _, ?_, ?_⟩
          · intro f hf
            rcases List.mem_append.mp hf with h1 | h2
            · exact hPmem f h1
            · rw [List.mem_singleton.mp h2]; exact heH
          · intro i hi
            rw [List.length_append, List.length_singleton] at hi
            by_cases hi1 : i + 1 < P.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
              exact hPstep i hi1
            · have hi_eq : i = P.length - 1 := by omega
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have hlastP : P[i]'(by omega) = P.getLast hPne := by
                rw [List.getLast_eq_getElem hPne]; congr 1
              have he_idx : ([e] : List E)[i + 1 - P.length]'(by simp; omega) = e := by simp
              rw [hlastP, he_idx]
              exact ⟨b, hbP, hbe⟩
          · rw [List.head_append_of_ne_nil hPne]; exact hxP
          · simp [hce]
    obtain ⟨P, hmem, hstep, hPne, huP, hvP⟩ := hwalk hrt hne
    exact exists_nodup_edgePath_of_walk P.length P le_rfl hmem hstep ⟨hPne, huP, hvP⟩

end ConnectedPaths

end Papers.arxiv_2504_19842
