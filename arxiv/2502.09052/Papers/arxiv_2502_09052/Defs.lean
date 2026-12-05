module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Balázs Patkós, Zsolt Tuza,
   "Bipartite Turán number of trees", arXiv:2502.09052, https://arxiv.org/abs/2502.09052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import PaperLib.Combinatorics.ErdosHajnal.Closures
public import PaperLib.Combinatorics.SimpleGraph.TotalMutualVisibility.ThetaGraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Tactic.Linarith

/-!
# Definitions and Core API for Bipartite Turán Numbers of Trees

This module defines the bipartite extremal functions $\mathrm{ex}_{\mathrm{b}}(a, b, F)$,
$\mathrm{ex}_{\mathrm{b}}(n, F)$, $\mathrm{ex}_{\mathrm{b,c}}(a, b, F)$, and
$\mathrm{ex}_{\mathrm{b,c}}(n, F)$, their graph-family extensions (including the bipartite tree
class $\mathcal{T}_{k,\ell}$ and order-bounded tree class $\mathcal{T}_k$), canonical tree
abbreviations on `Mathlib` and `PaperLib` carriers, and the worst-case asymptotic ratios
$\gamma_b$, $\gamma_{b,c}$, and $\gamma_{b\leftrightarrow c}$ from Caro, Patkós, and Tuza
(`arXiv:2502.09052`).

## Main declarations

- `Papers.arxiv_2502_09052.bipartiteExtremalNumber`,
  `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm`: asymmetric and symmetric bipartite
  Turán numbers $\mathrm{ex}_{\mathrm{b}}(a, b, F)$ and $\mathrm{ex}_{\mathrm{b}}(n, F)$.
- `Papers.arxiv_2502_09052.bipartiteConnectedExtremalNumber`,
  `Papers.arxiv_2502_09052.bipartiteConnectedExtremalNumberSymm`: connected bipartite Turán
  numbers $\mathrm{ex}_{\mathrm{b,c}}(a, b, F)$ and $\mathrm{ex}_{\mathrm{b,c}}(n, F)$.
- `Papers.arxiv_2502_09052.bipartiteExtremalNumberFamily`,
  `Papers.arxiv_2502_09052.bipartiteConnectedExtremalNumberFamily`,
  `Papers.arxiv_2502_09052.BipartiteTreeClass`, `Papers.arxiv_2502_09052.TreeOfCardGe`:
  family extremal numbers and tree classes $\mathcal{T}_{k,\ell}$ and $\mathcal{T}_k$.
- `Papers.arxiv_2502_09052.spiderStarLeaf`, `Papers.arxiv_2502_09052.spiderLongStarLeaf`,
  `Papers.arxiv_2502_09052.spiderTwoTwoOne`, `Papers.arxiv_2502_09052.spiderEvenLeg`,
  `Papers.arxiv_2502_09052.spiderExistWitness`, `Papers.arxiv_2502_09052.caterpillarThree`,
  `Papers.arxiv_2502_09052.thetaThreeMatching`: canonical graph abbreviations.
- `Papers.arxiv_2502_09052.gammaBTree`, `Papers.arxiv_2502_09052.gammaBCTree`,
  `Papers.arxiv_2502_09052.gammaBToCTree`, `Papers.arxiv_2502_09052.gammaB`,
  `Papers.arxiv_2502_09052.gammaBC`, `Papers.arxiv_2502_09052.gammaBToC`: worst-case ratios.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.09052`):
- Section 1 (`\label{sec:intro}` definitions & notation): `bipartiteExtremalNumber`,
  `bipartiteExtremalNumberSymm`, `bipartiteConnectedExtremalNumber`,
  `bipartiteConnectedExtremalNumberSymm`, `bipartiteExtremalNumberFamily`,
  `bipartiteConnectedExtremalNumberFamily`, `spiderStarLeaf`, `spiderLongStarLeaf`,
  `spiderTwoTwoOne`, `spiderEvenLeg`, `spiderExistWitness`, `caterpillarThree`,
  `thetaThreeMatching`.
- Section 1.3 (`\cT_{k,\ell}`): `BipartiteTreeClass`.
- Section 1.4 (`\cT_k`, `\gamma_b`, `\gamma_{b,c}`, `\gamma_{b\leftrightarrow c}`):
  `TreeOfCardGe`, `gammaBTree`, `gammaBCTree`, `gammaBToCTree`, `gammaB`, `gammaBC`,
  `gammaBToC`.

## Formalization Notes

None in definitions.
-/

@[expose] public section

open Finset Fintype SimpleGraph

namespace Papers.arxiv_2502_09052

/-! ### 1. Bipartite and Connected Bipartite Turán Numbers -/

section ExtremalDefs

/-- The **bipartite Turán number** $\mathrm{ex}_{\mathrm{b}}(a, b, F)$: the maximum number of
edges of an $F$-free spanning subgraph of `completeBipartiteGraph (Fin a) (Fin b)`. -/
noncomputable def bipartiteExtremalNumber (a b : ℕ) {W : Type*} (F : SimpleGraph W) : ℕ :=
  let := Classical.propDecidable
  sup { G : SimpleGraph (Fin a ⊕ Fin b) |
    G ≤ completeBipartiteGraph (Fin a) (Fin b) ∧ F.Free G } (#·.edgeFinset)

/-- The **balanced bipartite Turán number** $\mathrm{ex}_{\mathrm{b}}(n, F) =
\mathrm{ex}_{\mathrm{b}}(n, n, F)$. -/
noncomputable abbrev bipartiteExtremalNumberSymm (n : ℕ) {W : Type*} (F : SimpleGraph W) : ℕ :=
  bipartiteExtremalNumber n n F

/-- The **connected bipartite Turán number** $\mathrm{ex}_{\mathrm{b,c}}(a, b, F)$: the maximum
number of edges of a connected $F$-free spanning subgraph of
`completeBipartiteGraph (Fin a) (Fin b)` (`0` if no such graph exists). -/
noncomputable def bipartiteConnectedExtremalNumber (a b : ℕ) {W : Type*} (F : SimpleGraph W) : ℕ :=
  let := Classical.propDecidable
  sup { G : SimpleGraph (Fin a ⊕ Fin b) |
    G ≤ completeBipartiteGraph (Fin a) (Fin b) ∧ G.Connected ∧ F.Free G } (#·.edgeFinset)

/-- The **balanced connected bipartite Turán number** $\mathrm{ex}_{\mathrm{b,c}}(n, F) =
\mathrm{ex}_{\mathrm{b,c}}(n, n, F)$. -/
noncomputable abbrev bipartiteConnectedExtremalNumberSymm
    (n : ℕ) {W : Type*} (F : SimpleGraph W) : ℕ :=
  bipartiteConnectedExtremalNumber n n F

/-- Definitional unfolding of `bipartiteExtremalNumber`. -/
theorem bipartiteExtremalNumber_def (a b : ℕ) {W : Type*} (F : SimpleGraph W) :
    bipartiteExtremalNumber a b F =
      let := Classical.propDecidable
      sup { G : SimpleGraph (Fin a ⊕ Fin b) |
        G ≤ completeBipartiteGraph (Fin a) (Fin b) ∧ F.Free G } (#·.edgeFinset) := rfl

/-- Definitional unfolding of `bipartiteConnectedExtremalNumber`. -/
theorem bipartiteConnectedExtremalNumber_def (a b : ℕ) {W : Type*} (F : SimpleGraph W) :
    bipartiteConnectedExtremalNumber a b F =
      let := Classical.propDecidable
      sup { G : SimpleGraph (Fin a ⊕ Fin b) |
        G ≤ completeBipartiteGraph (Fin a) (Fin b) ∧ G.Connected ∧ F.Free G } (#·.edgeFinset) := rfl

/-- Definitional unfolding of `bipartiteExtremalNumberSymm`. -/
theorem bipartiteExtremalNumberSymm_def (n : ℕ) {W : Type*} (F : SimpleGraph W) :
    bipartiteExtremalNumberSymm n F = bipartiteExtremalNumber n n F := rfl

/-- Definitional unfolding of `bipartiteConnectedExtremalNumberSymm`. -/
theorem bipartiteConnectedExtremalNumberSymm_def (n : ℕ) {W : Type*} (F : SimpleGraph W) :
    bipartiteConnectedExtremalNumberSymm n F = bipartiteConnectedExtremalNumber n n F := rfl

section BipartiteAPI

variable {a b n : ℕ} {V₁ V₂ W W₁ W₂ : Type*}
  [Fintype V₁] [Fintype V₂] {G : SimpleGraph (V₁ ⊕ V₂)}
  {F : SimpleGraph W} {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂}

/-- Transporting `bipartiteExtremalNumber` along card-preserving types `V₁ ⊕ V₂`. -/
theorem bipartiteExtremalNumber_of_fintypeCard_eq
    (ha : card V₁ = a) (hb : card V₂ = b) (F : SimpleGraph W) :
    bipartiteExtremalNumber a b F =
      let := Classical.propDecidable
      sup { G : SimpleGraph (V₁ ⊕ V₂) |
        G ≤ completeBipartiteGraph V₁ V₂ ∧ F.Free G } (#·.edgeFinset) := by
  classical
  let e := completeBipartiteGraphCongr
    (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb)
  rw [bipartiteExtremalNumber, le_antisymm_iff]
  and_intros
  on_goal 1 => replace e := e.symm
  all_goals
    rw [Finset.sup_le_iff]
    intro G h
    simp only [mem_filter, mem_univ, true_and] at h
    have h' : G.map e.toEquiv ∈ univ.filter fun G' ↦
        G' ≤ completeBipartiteGraph _ _ ∧ F.Free G' := by
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun _ _ hadj ↦ ?_, ?_⟩
      · obtain ⟨_, x, y, hxy, rfl, rfl⟩ := hadj
        exact e.map_rel_iff.mpr (h.1 hxy)
      · rw [← free_congr (.refl (G := F)) (.map e.toEquiv G)]
        exact h.2
    rw [Iso.card_edgeFinset_eq (.map e.toEquiv G)]
    convert @le_sup _ _ _ _ _ (#·.edgeFinset) (G.map e.toEquiv) h'

/-- Transporting `bipartiteConnectedExtremalNumber` along card-preserving types `V₁ ⊕ V₂`. -/
theorem bipartiteConnectedExtremalNumber_of_fintypeCard_eq
    (ha : card V₁ = a) (hb : card V₂ = b) (F : SimpleGraph W) :
    bipartiteConnectedExtremalNumber a b F =
      let := Classical.propDecidable
      sup { G : SimpleGraph (V₁ ⊕ V₂) |
        G ≤ completeBipartiteGraph V₁ V₂ ∧ G.Connected ∧ F.Free G } (#·.edgeFinset) := by
  classical
  let e := completeBipartiteGraphCongr
    (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb)
  rw [bipartiteConnectedExtremalNumber, le_antisymm_iff]
  and_intros
  on_goal 1 => replace e := e.symm
  all_goals
    rw [Finset.sup_le_iff]
    intro G h
    simp only [mem_filter, mem_univ, true_and] at h
    have h' : G.map e.toEquiv ∈ univ.filter fun G' ↦
        G' ≤ completeBipartiteGraph _ _ ∧ G'.Connected ∧ F.Free G' := by
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun _ _ hadj ↦ ?_, ?_, ?_⟩
      · obtain ⟨_, x, y, hxy, rfl, rfl⟩ := hadj
        exact e.map_rel_iff.mpr (h.1 hxy)
      · exact (Iso.map e.toEquiv G).connected_iff.mp h.2.1
      · rw [← free_congr (.refl (G := F)) (.map e.toEquiv G)]
        exact h.2.2
    rw [Iso.card_edgeFinset_eq (.map e.toEquiv G)]
    convert @le_sup _ _ _ _ _ (#·.edgeFinset) (G.map e.toEquiv) h'

/-- Any `F`-free spanning subgraph of `completeBipartiteGraph V₁ V₂` has at most
`bipartiteExtremalNumber (card V₁) (card V₂) F` edges. -/
theorem card_edgeFinset_le_bipartiteExtremalNumber [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph V₁ V₂) (h_free : F.Free G) :
    #G.edgeFinset ≤ bipartiteExtremalNumber (card V₁) (card V₂) F := by
  classical
  rw [bipartiteExtremalNumber_of_fintypeCard_eq rfl rfl]
  have hmem : G ∈ univ.filter fun G' : SimpleGraph (V₁ ⊕ V₂) ↦
      G' ≤ completeBipartiteGraph V₁ V₂ ∧ F.Free G' := by
    rw [mem_filter_univ]
    exact ⟨h_le, h_free⟩
  convert @le_sup _ _ _ _
    { G' : SimpleGraph (V₁ ⊕ V₂) | G' ≤ completeBipartiteGraph V₁ V₂ ∧ F.Free G' }
    (#·.edgeFinset) G hmem

/-- Any connected `F`-free spanning subgraph of `completeBipartiteGraph V₁ V₂` has at most
`bipartiteConnectedExtremalNumber (card V₁) (card V₂) F` edges. -/
theorem card_edgeFinset_le_bipartiteConnectedExtremalNumber [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph V₁ V₂) (h_conn : G.Connected) (h_free : F.Free G) :
    #G.edgeFinset ≤ bipartiteConnectedExtremalNumber (card V₁) (card V₂) F := by
  classical
  rw [bipartiteConnectedExtremalNumber_of_fintypeCard_eq rfl rfl]
  have hmem : G ∈ univ.filter fun G' : SimpleGraph (V₁ ⊕ V₂) ↦
      G' ≤ completeBipartiteGraph V₁ V₂ ∧ G'.Connected ∧ F.Free G' := by
    rw [mem_filter_univ]
    exact ⟨h_le, h_conn, h_free⟩
  convert @le_sup _ _ _ _
    { G' : SimpleGraph (V₁ ⊕ V₂) |
      G' ≤ completeBipartiteGraph V₁ V₂ ∧ G'.Connected ∧ F.Free G' }
    (#·.edgeFinset) G hmem

/-- `bipartiteExtremalNumber (card V₁) (card V₂) F ≤ x` iff every `F`-free subgraph of
`completeBipartiteGraph V₁ V₂` has at most `x` edges. -/
theorem bipartiteExtremalNumber_le_iff (F : SimpleGraph W) (x : ℕ) :
    bipartiteExtremalNumber (card V₁) (card V₂) F ≤ x ↔
      ∀ ⦃G : SimpleGraph (V₁ ⊕ V₂)⦄ [DecidableRel G.Adj],
        G ≤ completeBipartiteGraph V₁ V₂ → F.Free G → #G.edgeFinset ≤ x := by
  simp_rw [bipartiteExtremalNumber_of_fintypeCard_eq rfl rfl,
    Finset.sup_le_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun h _ _ h_le h_free ↦ (h _ ⟨h_le, h_free⟩).trans_eq' <| by convert rfl,
    fun h _ ⟨h_le, h_free⟩ ↦ by convert h h_le h_free⟩

/-- `x < bipartiteExtremalNumber (card V₁) (card V₂) F` iff there exists an `F`-free subgraph of
`completeBipartiteGraph V₁ V₂` with more than `x` edges. -/
theorem lt_bipartiteExtremalNumber_iff (F : SimpleGraph W) (x : ℕ) :
    x < bipartiteExtremalNumber (card V₁) (card V₂) F ↔
      ∃ G : SimpleGraph (V₁ ⊕ V₂), ∃ _ : DecidableRel G.Adj,
        G ≤ completeBipartiteGraph V₁ V₂ ∧ F.Free G ∧ x < #G.edgeFinset := by
  simp_rw [bipartiteExtremalNumber_of_fintypeCard_eq rfl rfl,
    Finset.lt_sup_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨_, ⟨h_le, h_free⟩, h_lt⟩ ↦ ⟨_, _, h_le, h_free, by convert h_lt⟩,
    fun ⟨_, _, ⟨h_le, h_free, h_lt⟩⟩ ↦ ⟨_, ⟨h_le, h_free⟩, h_lt.trans_eq <| by convert rfl⟩⟩

/-- `bipartiteConnectedExtremalNumber (card V₁) (card V₂) F ≤ x` iff every connected `F`-free
spanning subgraph of `completeBipartiteGraph V₁ V₂` has at most `x` edges. -/
theorem bipartiteConnectedExtremalNumber_le_iff (F : SimpleGraph W) (x : ℕ) :
    bipartiteConnectedExtremalNumber (card V₁) (card V₂) F ≤ x ↔
      ∀ ⦃G : SimpleGraph (V₁ ⊕ V₂)⦄ [DecidableRel G.Adj],
        G ≤ completeBipartiteGraph V₁ V₂ → G.Connected → F.Free G → #G.edgeFinset ≤ x := by
  simp_rw [bipartiteConnectedExtremalNumber_of_fintypeCard_eq rfl rfl,
    Finset.sup_le_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun h _ _ h_le h_conn h_free ↦ (h _ ⟨h_le, h_conn, h_free⟩).trans_eq' <| by convert rfl,
    fun h _ ⟨h_le, h_conn, h_free⟩ ↦ by convert h h_le h_conn h_free⟩

/-- `x < bipartiteConnectedExtremalNumber (card V₁) (card V₂) F` iff there exists a connected
`F`-free spanning subgraph of `completeBipartiteGraph V₁ V₂` with more than `x` edges. -/
theorem lt_bipartiteConnectedExtremalNumber_iff (F : SimpleGraph W) (x : ℕ) :
    x < bipartiteConnectedExtremalNumber (card V₁) (card V₂) F ↔
      ∃ G : SimpleGraph (V₁ ⊕ V₂), ∃ _ : DecidableRel G.Adj,
        G ≤ completeBipartiteGraph V₁ V₂ ∧ G.Connected ∧ F.Free G ∧ x < #G.edgeFinset := by
  simp_rw [bipartiteConnectedExtremalNumber_of_fintypeCard_eq rfl rfl,
    Finset.lt_sup_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨_, ⟨h_le, h_conn, h_free⟩, h_lt⟩ ↦ ⟨_, _, h_le, h_conn, h_free, by convert h_lt⟩,
    fun ⟨_, _, ⟨h_le, h_conn, h_free, h_lt⟩⟩ ↦
      ⟨_, ⟨h_le, h_conn, h_free⟩, h_lt.trans_eq <| by convert rfl⟩⟩

/-- Connected bipartite Turán number is at most the unrestricted bipartite Turán number. -/
theorem bipartiteConnectedExtremalNumber_le_bipartiteExtremalNumber
    (a b : ℕ) (F : SimpleGraph W) :
    bipartiteConnectedExtremalNumber a b F ≤ bipartiteExtremalNumber a b F := by
  rw [← Fintype.card_fin a, ← Fintype.card_fin b, bipartiteConnectedExtremalNumber_le_iff]
  intro _ _ h_le _ h_free
  exact card_edgeFinset_le_bipartiteExtremalNumber h_le h_free

/-- Bipartite Turán number is at most the classical Turán number on `a + b` vertices. -/
theorem bipartiteExtremalNumber_le_extremalNumber (a b : ℕ) (F : SimpleGraph W) :
    bipartiteExtremalNumber a b F ≤ extremalNumber (a + b) F := by
  classical
  conv_rhs => rw [← Fintype.card_fin (a + b)]
  simp_rw [bipartiteExtremalNumber, Finset.sup_le_iff, mem_filter, mem_univ, true_and]
  intro G ⟨_, h_free⟩
  rw [(Iso.map finSumFinEquiv G).card_edgeFinset_eq]
  exact card_edgeFinset_le_extremalNumber
    (h_free.congr_right (Iso.map finSumFinEquiv G).symm)

/-- Monotonicity of `bipartiteExtremalNumber` under subgraph containment `F₁ ⊑ F₂`. -/
theorem IsContained.bipartiteExtremalNumber_le (h : F₁ ⊑ F₂) :
    bipartiteExtremalNumber a b F₁ ≤ bipartiteExtremalNumber a b F₂ := by
  rw [← Fintype.card_fin a, ← Fintype.card_fin b, bipartiteExtremalNumber_le_iff]
  intro _ _ h_le h_free
  exact card_edgeFinset_le_bipartiteExtremalNumber h_le fun hc ↦ h_free (h.trans hc)

/-- Monotonicity of `bipartiteConnectedExtremalNumber` under subgraph containment `F₁ ⊑ F₂`. -/
theorem IsContained.bipartiteConnectedExtremalNumber_le (h : F₁ ⊑ F₂) :
    bipartiteConnectedExtremalNumber a b F₁ ≤ bipartiteConnectedExtremalNumber a b F₂ := by
  rw [← Fintype.card_fin a, ← Fintype.card_fin b, bipartiteConnectedExtremalNumber_le_iff]
  intro _ _ h_le h_conn h_free
  exact card_edgeFinset_le_bipartiteConnectedExtremalNumber h_le h_conn fun hc ↦ h_free (h.trans hc)

/-- Isomorphism invariance of `bipartiteExtremalNumber`. -/
@[congr]
theorem bipartiteExtremalNumber_congr {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (e : F₁ ≃g F₂) :
    bipartiteExtremalNumber a₁ b₁ F₁ = bipartiteExtremalNumber a₂ b₂ F₂ := by
  subst ha hb
  exact le_antisymm (IsContained.bipartiteExtremalNumber_le e.toCopy.isContained)
    (IsContained.bipartiteExtremalNumber_le e.symm.toCopy.isContained)

/-- Isomorphism invariance of `bipartiteConnectedExtremalNumber`. -/
@[congr]
theorem bipartiteConnectedExtremalNumber_congr {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (e : F₁ ≃g F₂) :
    bipartiteConnectedExtremalNumber a₁ b₁ F₁ = bipartiteConnectedExtremalNumber a₂ b₂ F₂ := by
  subst ha hb
  exact le_antisymm (IsContained.bipartiteConnectedExtremalNumber_le e.toCopy.isContained)
    (IsContained.bipartiteConnectedExtremalNumber_le e.symm.toCopy.isContained)

/-- For `2 ≤ a + b`, `0 < bipartiteConnectedExtremalNumber a b F` iff there exists a connected
spanning `F`-free subgraph of `completeBipartiteGraph (Fin a) (Fin b)`. -/
theorem pos_bipartiteConnectedExtremalNumber_iff (hab : 2 ≤ a + b) (F : SimpleGraph W) :
    0 < bipartiteConnectedExtremalNumber a b F ↔
      ∃ G : SimpleGraph (Fin a ⊕ Fin b),
        G ≤ completeBipartiteGraph (Fin a) (Fin b) ∧ G.Connected ∧ F.Free G := by
  classical
  have hiff := lt_bipartiteConnectedExtremalNumber_iff
    (V₁ := Fin a) (V₂ := Fin b) F 0
  rw [Fintype.card_fin a, Fintype.card_fin b] at hiff
  rw [hiff]
  refine ⟨fun ⟨G, _, h_le, h_conn, h_free, _⟩ ↦ ⟨G, h_le, h_conn, h_free⟩, ?_⟩
  rintro ⟨G, h_le, h_conn, h_free⟩
  refine ⟨G, inferInstance, h_le, h_conn, h_free, ?_⟩
  rcases eq_or_ne #G.edgeFinset 0 with h0 | hne
  · exfalso
    have hbot : G = ⊥ := edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp h0)
    rw [hbot] at h_conn
    have hsub : Subsingleton (Fin a ⊕ Fin b) := by
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨w⟩ := h_conn.preconnected x y
      cases w with
      | nil => rfl
      | cons hadj _ => exact False.elim hadj
    have hcard := Fintype.card_le_one_iff_subsingleton.mpr hsub
    simp at hcard
    omega
  · exact Nat.pos_of_ne_zero hne

end BipartiteAPI

/-! ### 2. Forbidden Graph Families and Tree Classes -/

/-- Bipartite Turán number $\mathrm{ex}_{\mathrm{b}}(a, b, \mathcal{F})$ forbidding a family
$\mathcal{F}$ of graphs on `U`. -/
noncomputable def bipartiteExtremalNumberFamily {ι U : Type*}
    (a b : ℕ) (ℱ : ι → SimpleGraph U) : ℕ :=
  let := Classical.propDecidable
  sup { G : SimpleGraph (Fin a ⊕ Fin b) |
    G ≤ completeBipartiteGraph (Fin a) (Fin b) ∧ ∀ i, (ℱ i).Free G } (#·.edgeFinset)

/-- Connected bipartite Turán number $\mathrm{ex}_{\mathrm{b,c}}(a, b, \mathcal{F})$ forbidding a
family $\mathcal{F}$ of graphs on `U`. -/
noncomputable def bipartiteConnectedExtremalNumberFamily {ι U : Type*}
    (a b : ℕ) (ℱ : ι → SimpleGraph U) : ℕ :=
  let := Classical.propDecidable
  sup { G : SimpleGraph (Fin a ⊕ Fin b) |
    G ≤ completeBipartiteGraph (Fin a) (Fin b) ∧ G.Connected ∧ ∀ i, (ℱ i).Free G } (#·.edgeFinset)

/-- The family $\mathcal{T}_{k, \ell}$ of all trees with bipartition part sizes $k$ and $\ell$,
canonically represented as tree subgraphs of `completeBipartiteGraph (Fin k) (Fin l)`. -/
abbrev BipartiteTreeClass (k l : ℕ) : Type :=
  { T : SimpleGraph (Fin k ⊕ Fin l) // T ≤ completeBipartiteGraph (Fin k) (Fin l) ∧ T.IsTree }

/-- The family $\mathcal{T}_k$ of all finite trees on at least $k$ vertices, canonically
represented on `Fin m` (`k ≤ m`). -/
abbrev TreeOfCardGe (k : ℕ) : Type :=
  Σ m : ℕ, { T : SimpleGraph (Fin m) // k ≤ m ∧ T.IsTree }

/-! ### 3. Canonical Abbreviations for Tree Families in the Paper -/

/-- The spider $S_{2, d*1}$ with one leg of length `2` and `d` legs of length `1`. -/
abbrev spiderStarLeaf (d : ℕ) :
    SimpleGraph (Option (Σ i : Fin (d + 1), Fin (Fin.cases 2 (fun _ : Fin d ↦ 1) i))) :=
  spiderGraph (Fin.cases 2 (fun _ : Fin d ↦ 1))

/-- The spider $S_{3, d*1}$ with one leg of length `3` and `d` legs of length `1`. -/
abbrev spiderLongStarLeaf (d : ℕ) :
    SimpleGraph (Option (Σ i : Fin (d + 1), Fin (Fin.cases 3 (fun _ : Fin d ↦ 1) i))) :=
  spiderGraph (Fin.cases 3 (fun _ : Fin d ↦ 1))

/-- The $6$-vertex spider $S_{2, 2, 1}$ with legs of lengths `2, 2, 1`. -/
abbrev spiderTwoTwoOne : SimpleGraph (Option (Σ i : Fin 3, Fin (![2, 2, 1] i))) :=
  spiderGraph ![2, 2, 1]

/-- The spider $S_{2\ell, (\ell+1)*1}$ with one leg of length `2 * l` and `l + 1` legs of
length `1`. -/
abbrev spiderEvenLeg (l : ℕ) :
    SimpleGraph
      (Option (Σ i : Fin (l + 2), Fin (Fin.cases (2 * l) (fun _ : Fin (l + 1) ↦ 1) i))) :=
  spiderGraph (Fin.cases (2 * l) (fun _ : Fin (l + 1) ↦ 1))

/-- The spider $S_{1, m*2}$ on `2m + 2` vertices with one leg of length `1` and `m` legs of
length `2` (for `n = m + 1`, this is $S_{1, (n-1)*2}$ on `2n` vertices). -/
abbrev spiderExistWitness (m : ℕ) :
    SimpleGraph (Option (Σ i : Fin (m + 1), Fin (Fin.cases 1 (fun _ : Fin m ↦ 2) i))) :=
  spiderGraph (Fin.cases 1 (fun _ : Fin m ↦ 2))

/-- The $3$-spine caterpillar $P_{r, s, t}$ with $r, s, t$ pendant leaves attached to the three
spine vertices. -/
abbrev caterpillarThree (r s t : ℕ) :
    SimpleGraph (Fin 3 ⊕ (Σ i : Fin 3, Fin (![r, s, t] i))) :=
  caterpillarGraph ![r, s, t]

/-- The generalized theta graph $\theta_{m*3}$ consisting of two poles joined by `m` internally
disjoint paths of length `3` (`m` matching edges between the neighborhoods of the two poles). -/
abbrev thetaThreeMatching (m : ℕ) :
    SimpleGraph (Fin 2 ⊕ Σ _ : Fin m, Fin (3 - 1)) :=
  PaperLib.SimpleGraph.thetaGraph (fun _ : Fin m ↦ 3)

/-! ### 4. Worst-Case Asymptotic Turán Ratios -/

open Filter

/-- For a tree `T` on `W`,
$\gamma_{b, T} = \limsup_{n \to \infty} \frac{\mathrm{ex}_{\mathrm{b}}(n, T)}{(|V(T)| - 2) n}$. -/
noncomputable def gammaBTree {W : Type*} [Fintype W] (T : SimpleGraph W) : ℝ :=
  limsup (fun n : ℕ ↦
    (bipartiteExtremalNumberSymm n T : ℝ) / (((card W : ℝ) - 2) * (n : ℝ))) atTop

/-- For a tree `T` on `W`,
$\gamma_{b, c, T} = \limsup_{n \to \infty}
\frac{\mathrm{ex}_{\mathrm{b,c}}(n, T)}{(|V(T)| - 2) n}$. -/
noncomputable def gammaBCTree {W : Type*} [Fintype W] (T : SimpleGraph W) : ℝ :=
  limsup (fun n : ℕ ↦
    (bipartiteConnectedExtremalNumberSymm n T : ℝ) / (((card W : ℝ) - 2) * (n : ℝ))) atTop

/-- For a tree `T` on `W`,
$\gamma_{b \leftrightarrow c, T} = \limsup_{n \to \infty}
\frac{\mathrm{ex}_{\mathrm{b,c}}(n, T)}{\mathrm{ex}_{\mathrm{b}}(n, T)}$. -/
noncomputable def gammaBToCTree {W : Type*} (T : SimpleGraph W) : ℝ :=
  limsup (fun n : ℕ ↦
    (bipartiteConnectedExtremalNumberSymm n T : ℝ) /
      (bipartiteExtremalNumberSymm n T : ℝ)) atTop

/-- Worst-case bipartite Turán ratio
$\gamma_b = \lim_{k \to \infty} \inf_{T \in \mathcal{T}_k} \gamma_{b, T}$. -/
noncomputable def gammaB : ℝ :=
  liminf (fun k : ℕ ↦ sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBTree T.2.1 = r }) atTop

/-- Worst-case connected bipartite Turán ratio
$\gamma_{b,c} = \lim_{k \to \infty} \inf_{T \in \mathcal{T}_k} \gamma_{b, c, T}$. -/
noncomputable def gammaBC : ℝ :=
  liminf (fun k : ℕ ↦ sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBCTree T.2.1 = r }) atTop

/-- Worst-case connected-to-unrestricted bipartite Turán ratio
$\gamma_{b \leftrightarrow c} = \lim_{k \to \infty}
\inf_{T \in \mathcal{T}_k} \gamma_{b \leftrightarrow c, T}$. -/
noncomputable def gammaBToC : ℝ :=
  liminf (fun k : ℕ ↦ sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBToCTree T.2.1 = r }) atTop

/-! ### 5. Shared Bipartite Degree-Sum and Containment Helpers -/

section SharedHelpers

variable {V₁ V₂ W : Type*}

/-- Every spanning subgraph `G ≤ completeBipartiteGraph V₁ V₂` is bipartite with parts
`Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem isBipartiteWith_of_le_completeBipartiteGraph {G : SimpleGraph (V₁ ⊕ V₂)}
    (h_le : G ≤ completeBipartiteGraph V₁ V₂) :
    G.IsBipartiteWith (Set.range (Sum.inl : V₁ → V₁ ⊕ V₂))
      (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂)) where
  disjoint := Set.disjoint_range_iff.mpr fun _ _ ↦ Sum.inl_ne_inr
  mem_of_adj v w hadj := by
    have hcb := h_le hadj
    rcases v with v | v <;> rcases w with w | w <;> simp at hcb
    · exact Or.inl ⟨⟨v, rfl⟩, ⟨w, rfl⟩⟩
    · exact Or.inr ⟨⟨v, rfl⟩, ⟨w, rfl⟩⟩

variable [Fintype V₁] [Fintype V₂]

/-- `bipartiteExtremalNumberFamily a b ℱ ≤ x` iff every `ℱ`-free spanning subgraph of
`completeBipartiteGraph (Fin a) (Fin b)` has at most `x` edges. -/
theorem bipartiteExtremalNumberFamily_le_iff {ι : Type*} (ℱ : ι → SimpleGraph W) (a b x : ℕ) :
    bipartiteExtremalNumberFamily a b ℱ ≤ x ↔
      ∀ ⦃G : SimpleGraph (Fin a ⊕ Fin b)⦄ [DecidableRel G.Adj],
        G ≤ completeBipartiteGraph (Fin a) (Fin b) → (∀ i, (ℱ i).Free G) → #G.edgeFinset ≤ x := by
  classical
  simp_rw [bipartiteExtremalNumberFamily, Finset.sup_le_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun h _ _ h_le h_free ↦ (h _ ⟨h_le, h_free⟩).trans_eq' <| by convert rfl,
    fun h _ ⟨h_le, h_free⟩ ↦ by convert h h_le h_free⟩

/-- Any `ℱ`-free subgraph of `completeBipartiteGraph (Fin a) (Fin b)` has at most
`bipartiteExtremalNumberFamily a b ℱ` edges. -/
theorem card_edgeFinset_le_bipartiteExtremalNumberFamily {ι : Type*} (ℱ : ι → SimpleGraph W)
    {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin a) (Fin b)) (h_free : ∀ i, (ℱ i).Free G) :
    #G.edgeFinset ≤ bipartiteExtremalNumberFamily a b ℱ :=
  (bipartiteExtremalNumberFamily_le_iff ℱ a b _).mp le_rfl h_le h_free

/-- For any member `i : ι`,
`bipartiteExtremalNumberFamily a b ℱ ≤ bipartiteExtremalNumber a b (ℱ i)`. -/
theorem bipartiteExtremalNumberFamily_le_of_mem {ι : Type*} (ℱ : ι → SimpleGraph W)
    (a b : ℕ) (i : ι) :
    bipartiteExtremalNumberFamily a b ℱ ≤ bipartiteExtremalNumber a b (ℱ i) := by
  rw [bipartiteExtremalNumberFamily_le_iff]
  intro _ _ h_le h_free
  simpa using card_edgeFinset_le_bipartiteExtremalNumber h_le (h_free i)

/-- For `G ≤ completeBipartiteGraph V₁ V₂`, the sum of degrees in `V₁` equals `#G.edgeFinset`. -/
theorem sum_degree_inl_eq_card_edgeFinset {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph V₁ V₂) :
    ∑ u : V₁, G.degree (.inl u) = #G.edgeFinset := by
  have hbip := isBipartiteWith_of_le_completeBipartiteGraph h_le
  have h1 : G.IsBipartiteWith ((univ : Finset V₁).map (Function.Embedding.inl : V₁ ↪ V₁ ⊕ V₂))
      ((univ : Finset V₂).map (Function.Embedding.inr : V₂ ↪ V₁ ⊕ V₂)) := by
    convert hbip <;> ext x <;> cases x <;> simp
  have hsum := isBipartiteWith_sum_degrees_eq_card_edges h1
  rw [Finset.sum_map] at hsum
  exact hsum

/-- For `G ≤ completeBipartiteGraph V₁ V₂`, the sum of degrees in `V₂` equals `#G.edgeFinset`. -/
theorem sum_degree_inr_eq_card_edgeFinset {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph V₁ V₂) :
    ∑ v : V₂, G.degree (.inr v) = #G.edgeFinset := by
  have hbip := isBipartiteWith_of_le_completeBipartiteGraph h_le
  have h1 : G.IsBipartiteWith ((univ : Finset V₁).map (Function.Embedding.inl : V₁ ↪ V₁ ⊕ V₂))
      ((univ : Finset V₂).map (Function.Embedding.inr : V₂ ↪ V₁ ⊕ V₂)) := by
    convert hbip <;> ext x <;> cases x <;> simp
  have hsum := isBipartiteWith_sum_degrees_eq_card_edges' h1
  rw [Finset.sum_map] at hsum
  exact hsum

/-- If every vertex in `V₁` has degree at most `k` in `G ≤ completeBipartiteGraph V₁ V₂`, then
`#G.edgeFinset ≤ card V₁ * k`. -/
theorem card_edgeFinset_le_card_mul_of_degree_inl_le {G : SimpleGraph (V₁ ⊕ V₂)}
    [DecidableRel G.Adj] (h_le : G ≤ completeBipartiteGraph V₁ V₂) {k : ℕ}
    (hdeg : ∀ u : V₁, G.degree (.inl u) ≤ k) :
    #G.edgeFinset ≤ card V₁ * k := by
  rw [← sum_degree_inl_eq_card_edgeFinset h_le]
  calc ∑ u : V₁, G.degree (.inl u) ≤ ∑ _ : V₁, k := Finset.sum_le_sum fun u _ ↦ hdeg u
    _ = card V₁ * k := by simp

/-- If every vertex in `V₂` has degree at most `k` in `G ≤ completeBipartiteGraph V₁ V₂`, then
`#G.edgeFinset ≤ card V₂ * k`. -/
theorem card_edgeFinset_le_card_mul_of_degree_inr_le {G : SimpleGraph (V₁ ⊕ V₂)}
    [DecidableRel G.Adj] (h_le : G ≤ completeBipartiteGraph V₁ V₂) {k : ℕ}
    (hdeg : ∀ v : V₂, G.degree (.inr v) ≤ k) :
    #G.edgeFinset ≤ card V₂ * k := by
  rw [← sum_degree_inr_eq_card_edgeFinset h_le]
  calc ∑ v : V₂, G.degree (.inr v) ≤ ∑ _ : V₂, k := Finset.sum_le_sum fun v _ ↦ hdeg v
    _ = card V₂ * k := by simp

/-- Any spanning subgraph `G ≤ completeBipartiteGraph V₁ V₂` has at most `card V₁ * card V₂`
edges. -/
theorem card_edgeFinset_le_completeBipartiteGraph {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph V₁ V₂) :
    #G.edgeFinset ≤ card V₁ * card V₂ := by
  refine card_edgeFinset_le_card_mul_of_degree_inl_le h_le fun u ↦ ?_
  rw [← card_neighborFinset_eq_degree]
  have hsub : G.neighborFinset (.inl u) ⊆ (univ : Finset V₂).map Function.Embedding.inr := by
    intro x hx
    rw [mem_neighborFinset] at hx
    have hcb := h_le hx
    rcases x with x | x <;> simp at hcb ⊢
  simpa using Finset.card_le_card hsub

/-- If `H` has a vertex of degree strictly greater than `k` while every vertex of `G` has degree
at most `k`, then `G` is `H`-free. -/
theorem free_of_exists_degree_gt {V : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {k : ℕ}
    (hH : ∃ w : W, k < H.degree w) (hG : ∀ v : V, G.degree v ≤ k) :
    H.Free G := by
  rintro ⟨f⟩
  obtain ⟨w, hw⟩ := hH
  have hle : H.degree w ≤ G.degree (f w) := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    have hsub : (H.neighborFinset w).map f.toEmbedding ⊆ G.neighborFinset (f w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      rw [mem_neighborFinset] at hy ⊢
      exact f.toHom.map_adj hy
    simpa using Finset.card_le_card hsub
  have := hG (f w)
  omega

/-- A connected subgraph `H ≤ completeBipartiteGraph (Fin p) (Fin q)` embeds into
`completeBipartiteGraph (Fin a) (Fin b)` only if `(p ≤ a ∧ q ≤ b) ∨ (p ≤ b ∧ q ≤ a)`. -/
theorem part_le_of_isContained_completeBipartiteGraph {p q a b : ℕ}
    {H : SimpleGraph (Fin p ⊕ Fin q)} (hconn : H.Connected)
    (hH : H ≤ completeBipartiteGraph (Fin p) (Fin q))
    (hcont : H ⊑ completeBipartiteGraph (Fin a) (Fin b)) :
    (p ≤ a ∧ q ≤ b) ∨ (p ≤ b ∧ q ≤ a) := by
  obtain ⟨f⟩ := hcont
  have hf_inj := f.injective
  have h_walk_parity : ∀ {u v : Fin p ⊕ Fin q} (w : H.Walk u v),
      ((f u).isLeft = u.isLeft) ↔ ((f v).isLeft = v.isLeft) := by
    intro u v w
    induction w with
    | nil => rfl
    | @cons u z v hadj _ ih =>
      have hadjH := hH hadj
      have hadjK := f.toHom.map_adj hadj
      have hstep : ((f u).isLeft = u.isLeft) ↔ ((f z).isLeft = z.isLeft) := by
        rcases u with u | u <;> rcases z with z | z <;> simp at hadjH
        · rcases hfu : f (.inl u) with fu | fu <;> rcases hfz : f (.inr z) with fz | fz <;>
            simp [hfu, hfz] at hadjK ⊢
        · rcases hfu : f (.inr u) with fu | fu <;> rcases hfz : f (.inl z) with fz | fz <;>
            simp [hfu, hfz] at hadjK ⊢
      exact hstep.trans ih
  obtain ⟨x₀⟩ := hconn.nonempty
  by_cases h0 : (f x₀).isLeft = x₀.isLeft
  · left
    have hall : ∀ x : Fin p ⊕ Fin q, (f x).isLeft = x.isLeft := fun x ↦
      (h_walk_parity (hconn.preconnected x₀ x).some).mp h0
    have hpa : p ≤ a := by
      have hsub : univ.image (f.toHom ∘ Sum.inl) ⊆
          (univ : Finset (Fin a)).map Function.Embedding.inl := by
        intro y hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        have hi := hall (.inl i)
        rcases hfi : f (.inl i) with ai | bi <;> simp [hfi] at hi ⊢
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (hf_inj.comp Sum.inl_injective)] at hcard
      simpa using hcard
    have hqb : q ≤ b := by
      have hsub : univ.image (f.toHom ∘ Sum.inr) ⊆
          (univ : Finset (Fin b)).map Function.Embedding.inr := by
        intro y hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        have hj := hall (.inr j)
        rcases hfj : f (.inr j) with aj | bj <;> simp [hfj] at hj ⊢
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (hf_inj.comp Sum.inr_injective)] at hcard
      simpa using hcard
    exact ⟨hpa, hqb⟩
  · right
    have hall : ∀ x : Fin p ⊕ Fin q, (f x).isLeft = !x.isLeft := by
      intro x
      have hx : ¬ ((f x).isLeft = x.isLeft) :=
        mt (h_walk_parity (hconn.preconnected x₀ x).some).mpr h0
      cases hfx : (f x).isLeft <;> cases hxx : x.isLeft <;> simp_all
    have hpb : p ≤ b := by
      have hsub : univ.image (f.toHom ∘ Sum.inl) ⊆
          (univ : Finset (Fin b)).map Function.Embedding.inr := by
        intro y hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        have hi := hall (.inl i)
        rcases hfi : f (.inl i) with ai | bi <;> simp [hfi] at hi ⊢
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (hf_inj.comp Sum.inl_injective)] at hcard
      simpa using hcard
    have hqa : q ≤ a := by
      have hsub : univ.image (f.toHom ∘ Sum.inr) ⊆
          (univ : Finset (Fin a)).map Function.Embedding.inl := by
        intro y hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        have hj := hall (.inr j)
        rcases hfj : f (.inr j) with aj | bj <;> simp [hfj] at hj ⊢
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (hf_inj.comp Sum.inr_injective)] at hcard
      simpa using hcard
    exact ⟨hpb, hqa⟩

end SharedHelpers

end ExtremalDefs

end Papers.arxiv_2502_09052
