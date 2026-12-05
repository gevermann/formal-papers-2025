module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priti Prasanna Mondal, M. Rajesh Kannan,
   Fouzul Atik, "When Are Standard Graph Products Isomorphic?", arXiv:2508.04137,
   https://arxiv.org/abs/2508.04137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod

import PaperLib.Combinatorics.SimpleGraph.LexProductMetric
import PaperLib.Combinatorics.SpectralGraph.ProductMatrix

/-!
# Non-Isomorphism and Characterization of Other Standard Graph Products

This module formalizes, under standard Lean axioms, the isomorphism and non-isomorphism results
for all remaining pairs among the four standard graph products — Cartesian (`SimpleGraph.boxProd`,
`G □ H`), Kronecker/direct (`SimpleGraph.tensorProd`), strong (`SimpleGraph.strongProd`, `G ⊠ H`),
and lexicographic (`SimpleGraph.lexProd`) — on finite graphs with at least two vertices.

For the four non-isomorphism theorems involving `G.lexProd H` or `G.tensorProd H`, only `G` needs to
be connected on a nontrivial finite vertex type (`H` is arbitrary on `[Nontrivial W]`); similarly,
the strong-versus-lexicographic characterization `G ⊠ H ≃g G.lexProd H ↔ H = ⊤` holds for
arbitrary finite `H` whenever `G` is connected on `[Nontrivial V]`.

## Main declarations

* `Papers.arxiv_2508_04137.isEmpty_iso_boxProd_strongProd`,
  `Papers.arxiv_2508_04137.not_nonempty_iso_boxProd_strongProd`:
  non-isomorphism of `G □ H` and `G ⊠ H` for connected graphs on nontrivial finite types.
* `Papers.arxiv_2508_04137.isEmpty_iso_boxProd_lexProd`,
  `Papers.arxiv_2508_04137.not_nonempty_iso_boxProd_lexProd`,
  `Papers.arxiv_2508_04137.not_nonempty_iso_boxProd_lexProd_swap`:
  non-isomorphism of `G □ H` and `G.lexProd H` (and the swapped orientation `H.lexProd G`).
* `Papers.arxiv_2508_04137.isEmpty_iso_tensorProd_strongProd`,
  `Papers.arxiv_2508_04137.not_nonempty_iso_tensorProd_strongProd`:
  non-isomorphism of `G.tensorProd H` and `G ⊠ H`.
* `Papers.arxiv_2508_04137.isEmpty_iso_tensorProd_lexProd`,
  `Papers.arxiv_2508_04137.not_nonempty_iso_tensorProd_lexProd`:
  non-isomorphism of `G.tensorProd H` and `G.lexProd H`.
* `Papers.arxiv_2508_04137.strongProdLexProdIsoOfTop`,
  `Papers.arxiv_2508_04137.strongProdLexProdIsoOfTop_apply`,
  `Papers.arxiv_2508_04137.strongProdLexProdIsoOfTop_symm_apply`,
  `Papers.arxiv_2508_04137.nonempty_iso_strongProd_lexProd_iff`:
  explicit isomorphism `G ⊠ ⊤ ≃g G.lexProd ⊤` and the characterization
  `Nonempty (G ⊠ H ≃g G.lexProd H) ↔ H = ⊤`.
* `Papers.arxiv_2508_04137.cycleGraph_five_completeGraph_four_witness`:
  concrete intended-domain non-vacuity check on `cycleGraph 5` and `completeGraph (Fin 4)`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\section{Main Results}`,
lines 312–385):
* `\label{cart-strong}` (lines 313–318): `isEmpty_iso_boxProd_strongProd`,
  `not_nonempty_iso_boxProd_strongProd`.
* Unlabeled Cartesian–Lexicographic theorem (lines 321–327): `isEmpty_iso_boxProd_lexProd`,
  `not_nonempty_iso_boxProd_lexProd`, `not_nonempty_iso_boxProd_lexProd_swap`.
* Unlabeled Kronecker–Strong theorem (lines 330–339): `isEmpty_iso_tensorProd_strongProd`,
  `not_nonempty_iso_tensorProd_strongProd`.
* `\label{kron-lexi}` (lines 342–351): `isEmpty_iso_tensorProd_lexProd`,
  `not_nonempty_iso_tensorProd_lexProd`.
* `\label{lexi-strong}` (lines 354–385): `strongProdLexProdIsoOfTop`,
  `strongProdLexProdIsoOfTop_apply`, `strongProdLexProdIsoOfTop_symm_apply`,
  `nonempty_iso_strongProd_lexProd_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_04137

open SimpleGraph

/-! ### Maximum and Minimum Degree Formulas for Products -/

section ProductDegreeHelpers

private lemma degree_boxProd_eq {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (p : V × W) [inst : Fintype ((G □ H).neighborSet p)] :
    (G □ H).degree p = G.degree p.1 + H.degree p.2 := by
  have hsub : inst = SimpleGraph.boxProdFintypeNeighborSet (G := G) (H := H) p :=
    Subsingleton.elim _ _
  subst hsub
  exact @SimpleGraph.degree_boxProd V W G H p inferInstance inferInstance _

private lemma maxDegree_boxProd {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G □ H).Adj] :
    (G □ H).maxDegree = G.maxDegree + H.maxDegree := by
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun p ↦ ?_
    rw [degree_boxProd_eq]
    exact Nat.add_le_add (G.degree_le_maxDegree p.1) (H.degree_le_maxDegree p.2)
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
    have hdeg := @degree_boxProd_eq V W _ _ G H _ _ (v, w)
      (Subtype.fintype (· ∈ (G □ H).neighborSet (v, w)))
    calc G.maxDegree + H.maxDegree
        = G.degree v + H.degree w := by rw [hv, hw]
      _ = @SimpleGraph.degree (V × W) (G □ H) (v, w)
            (Subtype.fintype (· ∈ (G □ H).neighborSet (v, w))) := hdeg.symm
      _ ≤ (G □ H).maxDegree := (G □ H).degree_le_maxDegree (v, w)

private lemma maxDegree_tensorProd {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G.tensorProd H).Adj] :
    (G.tensorProd H).maxDegree = G.maxDegree * H.maxDegree := by
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun p ↦ ?_
    rw [SimpleGraph.degree_tensorProd]
    exact Nat.mul_le_mul (G.degree_le_maxDegree p.1) (H.degree_le_maxDegree p.2)
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
    calc G.maxDegree * H.maxDegree
        = G.degree v * H.degree w := by rw [hv, hw]
      _ = (G.tensorProd H).degree (v, w) := (SimpleGraph.degree_tensorProd G H v w).symm
      _ ≤ (G.tensorProd H).maxDegree := (G.tensorProd H).degree_le_maxDegree (v, w)

private lemma maxDegree_strongProd {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G ⊠ H).Adj] :
    (G ⊠ H).maxDegree = G.maxDegree * H.maxDegree + G.maxDegree + H.maxDegree := by
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun p ↦ ?_
    rw [SimpleGraph.degree_strongProd]
    exact Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul (G.degree_le_maxDegree p.1) (H.degree_le_maxDegree p.2))
      (G.degree_le_maxDegree p.1)) (H.degree_le_maxDegree p.2)
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
    calc G.maxDegree * H.maxDegree + G.maxDegree + H.maxDegree
        = G.degree v * H.degree w + G.degree v + H.degree w := by rw [hv, hw]
      _ = (G ⊠ H).degree (v, w) := (SimpleGraph.degree_strongProd G H v w).symm
      _ ≤ (G ⊠ H).maxDegree := (G ⊠ H).degree_le_maxDegree (v, w)

private lemma minDegree_strongProd {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G ⊠ H).Adj] :
    (G ⊠ H).minDegree = G.minDegree * H.minDegree + G.minDegree + H.minDegree := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    obtain ⟨w, hw⟩ := H.exists_minimal_degree_vertex
    calc (G ⊠ H).minDegree
        ≤ (G ⊠ H).degree (v, w) := (G ⊠ H).minDegree_le_degree (v, w)
      _ = G.degree v * H.degree w + G.degree v + H.degree w := SimpleGraph.degree_strongProd G H v w
      _ = G.minDegree * H.minDegree + G.minDegree + H.minDegree := by rw [hv, hw]
  · refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun p ↦ ?_
    rw [SimpleGraph.degree_strongProd]
    exact Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul (G.minDegree_le_degree p.1) (H.minDegree_le_degree p.2))
      (G.minDegree_le_degree p.1)) (H.minDegree_le_degree p.2)

private lemma maxDegree_pos_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) : 0 < G.maxDegree :=
  hG.preconnected.minDegree_pos_of_nontrivial.trans_le G.minDegree_le_maxDegree

end ProductDegreeHelpers

/-! ### Non-Isomorphism Theorems Among Standard Graph Products -/

section NonIsomorphisms

/-- The Cartesian product `G □ H` and the strong product `G ⊠ H` of two connected finite simple
graphs on nontrivial vertex types are never isomorphic. -/
theorem isEmpty_iso_boxProd_strongProd {V W : Type*} [Finite V] [Finite W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) :
    IsEmpty (G □ H ≃g G ⊠ H) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  refine ⟨fun e ↦ ?_⟩
  have hmax := e.maxDegree_eq
  rw [maxDegree_boxProd G H, maxDegree_strongProd G H] at hmax
  have hGpos : 0 < G.maxDegree := maxDegree_pos_of_connected hG
  have hHpos : 0 < H.maxDegree := maxDegree_pos_of_connected hH
  nlinarith

/-- Negated-existence form of `isEmpty_iso_boxProd_strongProd`: `¬ Nonempty (G □ H ≃g G ⊠ H)`. -/
theorem not_nonempty_iso_boxProd_strongProd {V W : Type*} [Finite V] [Finite W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) :
    ¬ Nonempty (G □ H ≃g G ⊠ H) :=
  not_nonempty_iff.mpr (isEmpty_iso_boxProd_strongProd hG hH)

/-- The Cartesian product `G □ H` and the lexicographic product `G.lexProd H` are never isomorphic
when `G` is connected on a nontrivial finite vertex type and `W` is finite nontrivial (this holds
for arbitrary `H : SimpleGraph W`, without requiring `H` to be connected). -/
theorem isEmpty_iso_boxProd_lexProd {V W : Type*} [Finite V] [Finite W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) :
    IsEmpty (G □ H ≃g G.lexProd H) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  refine ⟨fun e ↦ ?_⟩
  have hmax := e.maxDegree_eq
  rw [maxDegree_boxProd G H, SimpleGraph.maxDegree_lexProd G H] at hmax
  have hGpos : 0 < G.maxDegree := maxDegree_pos_of_connected hG
  have hWcard : 1 < Fintype.card W := Fintype.one_lt_card
  nlinarith

/-- Negated-existence form of `isEmpty_iso_boxProd_lexProd`:
`¬ Nonempty (G □ H ≃g G.lexProd H)`. -/
theorem not_nonempty_iso_boxProd_lexProd {V W : Type*} [Finite V] [Finite W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) :
    ¬ Nonempty (G □ H ≃g G.lexProd H) :=
  not_nonempty_iff.mpr (isEmpty_iso_boxProd_lexProd hG)

/-- Symmetric orientation of `not_nonempty_iso_boxProd_lexProd`: when `H` is connected on a
nontrivial finite vertex type and `V` is finite nontrivial, `G □ H` is not isomorphic to
`H.lexProd G` for any `G : SimpleGraph V`. -/
theorem not_nonempty_iso_boxProd_lexProd_swap {V W : Type*} [Finite V] [Finite W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.Connected) :
    ¬ Nonempty (G □ H ≃g H.lexProd G) :=
  fun ⟨e⟩ ↦ not_nonempty_iso_boxProd_lexProd hH ⟨(SimpleGraph.boxProdComm G H).symm.trans e⟩

/-- The Kronecker (tensor) product `G.tensorProd H` and the strong product `G ⊠ H` are never
isomorphic when `G` is connected on a nontrivial finite vertex type and `W` is finite nontrivial
(this holds for arbitrary `H : SimpleGraph W`, without requiring `H` to be connected). -/
theorem isEmpty_iso_tensorProd_strongProd {V W : Type*} [Finite V] [Finite W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) :
    IsEmpty (G.tensorProd H ≃g G ⊠ H) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  refine ⟨fun e ↦ ?_⟩
  have hmax := e.maxDegree_eq
  rw [maxDegree_tensorProd G H, maxDegree_strongProd G H] at hmax
  have hGpos : 0 < G.maxDegree := maxDegree_pos_of_connected hG
  omega

/-- Negated-existence form of `isEmpty_iso_tensorProd_strongProd`:
`¬ Nonempty (G.tensorProd H ≃g G ⊠ H)`. -/
theorem not_nonempty_iso_tensorProd_strongProd {V W : Type*} [Finite V] [Finite W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) :
    ¬ Nonempty (G.tensorProd H ≃g G ⊠ H) :=
  not_nonempty_iff.mpr (isEmpty_iso_tensorProd_strongProd hG)

/-- The Kronecker (tensor) product `G.tensorProd H` and the lexicographic product `G.lexProd H` are
never isomorphic when `G` is connected on a nontrivial finite vertex type and `W` is finite
nontrivial (this holds for arbitrary `H : SimpleGraph W`, without requiring `H` to be connected). -/
theorem isEmpty_iso_tensorProd_lexProd {V W : Type*} [Finite V] [Finite W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) :
    IsEmpty (G.tensorProd H ≃g G.lexProd H) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  refine ⟨fun e ↦ ?_⟩
  have hmax := e.maxDegree_eq
  rw [maxDegree_tensorProd G H, SimpleGraph.maxDegree_lexProd G H] at hmax
  have hGpos : 0 < G.maxDegree := maxDegree_pos_of_connected hG
  have hHlt : H.maxDegree < Fintype.card W := H.maxDegree_lt_card_verts
  have hmul : G.maxDegree * H.maxDegree < G.maxDegree * Fintype.card W :=
    Nat.mul_lt_mul_of_pos_left hHlt hGpos
  have hle : G.maxDegree * Fintype.card W ≤ Fintype.card W * G.maxDegree + H.maxDegree := by
    rw [Nat.mul_comm]; exact Nat.le_add_right _ _
  omega

/-- Negated-existence form of `isEmpty_iso_tensorProd_lexProd`:
`¬ Nonempty (G.tensorProd H ≃g G.lexProd H)`. -/
theorem not_nonempty_iso_tensorProd_lexProd {V W : Type*} [Finite V] [Finite W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) :
    ¬ Nonempty (G.tensorProd H ≃g G.lexProd H) :=
  not_nonempty_iff.mpr (isEmpty_iso_tensorProd_lexProd hG)

end NonIsomorphisms

/-! ### Characterization of Strong vs. Lexicographic Product Isomorphism -/

section StrongVsLexicographic

/-- Explicit graph isomorphism `G ⊠ ⊤ ≃g G.lexProd ⊤` given by the identity map `(u, w) ↦ (u, w)`
on `V × W`, valid for arbitrary vertex types `V` and `W` and any simple graph `G : SimpleGraph V`.
-/
def strongProdLexProdIsoOfTop {V W : Type*} (G : SimpleGraph V) :
    G ⊠ (⊤ : SimpleGraph W) ≃g G.lexProd (⊤ : SimpleGraph W) where
  toEquiv := Equiv.refl (V × W)
  map_rel_iff' {p q} := by
    rcases p with ⟨u₁, w₁⟩
    rcases q with ⟨u₂, w₂⟩
    simp only [Equiv.refl_apply, SimpleGraph.strongProd_adj_iff_three_cases,
      SimpleGraph.lexProd_adj, SimpleGraph.top_adj, ne_eq]
    by_cases hw : w₁ = w₂
    · simp [hw, and_comm]
    · simp [hw]
      tauto

@[simp]
theorem strongProdLexProdIsoOfTop_apply {V W : Type*} (G : SimpleGraph V) (p : V × W) :
    strongProdLexProdIsoOfTop G p = p := rfl

@[simp]
theorem strongProdLexProdIsoOfTop_symm_apply {V W : Type*} (G : SimpleGraph V) (p : V × W) :
    (strongProdLexProdIsoOfTop G).symm p = p := rfl

/-- For any connected graph `G` on a nontrivial finite vertex type `V` and any finite graph `H` on
a nontrivial vertex type `W` (not necessarily connected), `G ⊠ H` is isomorphic to `G.lexProd H`
if and only if `H` is complete (`H = ⊤`). -/
theorem nonempty_iso_strongProd_lexProd_iff {V W : Type*} [Finite V] [Finite W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) :
    Nonempty (G ⊠ H ≃g G.lexProd H) ↔ H = ⊤ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hH ↦ hH ▸ ⟨strongProdLexProdIsoOfTop G⟩⟩
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  have hmin := e.minDegree_eq
  rw [minDegree_strongProd G H, SimpleGraph.minDegree_lexProd G H] at hmin
  have hGpos : 0 < G.minDegree := hG.preconnected.minDegree_pos_of_nontrivial
  have hmul : G.minDegree * (H.minDegree + 1) = G.minDegree * Fintype.card W := by
    calc G.minDegree * (H.minDegree + 1)
        = G.minDegree * H.minDegree + G.minDegree := by ring
      _ = Fintype.card W * G.minDegree := by omega
      _ = G.minDegree * Fintype.card W := Nat.mul_comm _ _
  have hcard : H.minDegree + 1 = Fintype.card W := Nat.eq_of_mul_eq_mul_left hGpos hmul
  rw [SimpleGraph.eq_top_iff_forall_isUniversal]
  intro w
  have hdeg_ge : Fintype.card W - 1 ≤ H.degree w := by
    have := H.minDegree_le_degree w
    omega
  have hdeg_lt : H.degree w < Fintype.card W := H.degree_lt_card_verts w
  exact (H.degree_eq_card_sub_one w).mp (by omega)

end StrongVsLexicographic

/-! ### Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete intended-domain witness on `G = cycleGraph 5` and `H = completeGraph (Fin 4)`
(plus the non-complete graph `H' = cycleGraph 4`), simultaneously witnessing
`strongProdLexProdIsoOfTop` and all four non-isomorphisms on connected graphs of order at least `4`.
-/
theorem cycleGraph_five_completeGraph_four_witness :
    let G : SimpleGraph (Fin 5) := cycleGraph 5
    let H : SimpleGraph (Fin 4) := completeGraph (Fin 4)
    let H' : SimpleGraph (Fin 4) := cycleGraph 4
    G.Connected ∧ H.Connected ∧ H'.Connected ∧
    ¬ Nonempty (G □ H ≃g G ⊠ H) ∧
    ¬ Nonempty (G □ H ≃g G.lexProd H) ∧
    ¬ Nonempty (G.tensorProd H ≃g G ⊠ H) ∧
    ¬ Nonempty (G.tensorProd H ≃g G.lexProd H) ∧
    Nonempty (G ⊠ H ≃g G.lexProd H) ∧
    ¬ Nonempty (G ⊠ H' ≃g G.lexProd H') := by
  dsimp only
  have hG : (cycleGraph 5).Connected := SimpleGraph.connected_cycleGraph_add_one
  have hH : (completeGraph (Fin 4)).Connected := SimpleGraph.connected_top
  have hH' : (cycleGraph 4).Connected := SimpleGraph.connected_cycleGraph_add_one
  refine ⟨hG, hH, hH',
    not_nonempty_iso_boxProd_strongProd hG hH,
    not_nonempty_iso_boxProd_lexProd hG,
    not_nonempty_iso_tensorProd_strongProd hG,
    not_nonempty_iso_tensorProd_lexProd hG,
    (nonempty_iso_strongProd_lexProd_iff hG).mpr rfl,
    fun h ↦ ?_⟩
  have htop : cycleGraph 4 = (⊤ : SimpleGraph (Fin 4)) :=
    (nonempty_iso_strongProd_lexProd_iff hG).mp h
  have hadj : (cycleGraph 4).Adj (0 : Fin 4) 2 := by rw [htop]; decide
  revert hadj; decide

end Witness

end Papers.arxiv_2508_04137
