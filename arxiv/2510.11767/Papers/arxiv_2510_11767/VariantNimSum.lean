module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kahori Komaki, Ryohei Miyadera, Aoi
   Murakami, "A Variant of Wythoff's Game Defined by Hofstadter's G-Sequence", arXiv:2510.11767
   (v3), https://arxiv.org/abs/2510.11767. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11767.MisereVariant

import Mathlib.Tactic.IntervalCases

/-!
# Sum of the Variant of Wythoff's Game and One-Stone Nim (`arXiv:2510.11767v3`, Section 6)

This module formalizes Section 6 of Kahori Komaki, Ryohei Miyadera, and Aoi Murakami,
*A Variant of Wythoff's Game Defined by Hofstadter's G-Sequence* (`arXiv:2510.11767v3`), under
standard Lean axioms. It constructs the disjunctive sum of `wythoffVarDigraph` with a one-stone
Nim pile on canonical `Digraph.cartSum`, identifies its $\mathcal{P}$-position set `P₃` with
`P₄ = {(p, 1) : p ∈ P₂} ∪ {(p, 0) : p ∈ P₁}`, and establishes Theorem `\ref{twogamesth}`:
outside $\{0, \dots, 7\}^2$, a position `(x, y)` has Grundy value `1` in `wythoffVarDigraph` if
and only if it is a $\mathcal{P}$-position of classical Wythoff's game.

## Main declarations

* `Papers.«arxiv-2510.11767».oneStoneNimDigraph`,
  `Papers.«arxiv-2510.11767».wythoffVarNimSum`, `Papers.«arxiv-2510.11767».wythoffVarCartNim`,
  `Papers.«arxiv-2510.11767».P₃`, `Papers.«arxiv-2510.11767».sumMoveM₄`,
  `Papers.«arxiv-2510.11767».sumMove₁`, `Papers.«arxiv-2510.11767».sumMove₂`,
  `Papers.«arxiv-2510.11767».sumMove₃`: the disjunctive sum with a one-stone Nim heap and its
  four move families (Definition `\ref{variantsum}`).
* `Papers.«arxiv-2510.11767».P₄`, `Papers.«arxiv-2510.11767».setAStar`,
  `Papers.«arxiv-2510.11767».setBStar`: candidate $\mathcal{P}$-position set `P₄` and its
  $8 \times 8$ boundary slices $A^*$ and $B^*$ (Definitions `\ref{defofp4}` and
  `\ref{defnofabc2}`).
* `Papers.«arxiv-2510.11767».P₄_inter_le_seven_eq`,
  `Papers.«arxiv-2510.11767».P₃_inter_le_seven_eq`: $8 \times 8$ boundary characterizations of
  `P₄` and `P₃` (Lemmas `\ref{lemmaforp4}` and `\ref{thesumlemma}`).
* `Papers.«arxiv-2510.11767».P₄_internal_stability`,
  `Papers.«arxiv-2510.11767».P₄_external_domination`,
  `Papers.«arxiv-2510.11767».isSink_wythoffVarCartNim_induce_iff`,
  `Papers.«arxiv-2510.11767».P₃_eq_P₄`: Berge-kernel properties of `P₄`, sink characterization,
  and equality `P₃ = P₄` (Lemmas `\ref{p4ispposition}` and `\ref{sumlemma}`).
* `Papers.«arxiv-2510.11767».grundy_wythoffVar_eq_one_iff_isPPosition_wythoff`,
  `Papers.«arxiv-2510.11767».wythoffVar_grundy_one_nonvacuity_witness`: characterization of the
  Grundy-value-`1` locus of `wythoffVarDigraph` for $x \ge 8$ or $y \ge 8$ (Theorem
  `\ref{twogamesth}`, Section 6), together with explicit domain witnesses `(6, 10)` and `(4, 8)`.

## Source correspondence

* `variant_of_Wythoff.tex` (`arXiv:2510.11767v3`, Section 6):
  * Definition `\ref{variantsum}` (lines 1248–1251): `oneStoneNimDigraph`,
    `oneStoneNimDigraph_def`, `oneStoneNimDigraph_adj_iff`,
    `oneStoneNimDigraph_wellFounded_flip`, `oneStoneNimDigraph_isOutLocallyFinite`,
    `grundy_oneStoneNimDigraph_zero`, `grundy_oneStoneNimDigraph_one`, `wythoffVarNimSum`,
    `wythoffVarNimSum_def`, `wythoffVarNimSum_wellFounded_flip`,
    `wythoffVarNimSum_isOutLocallyFinite`, `wythoffVarCartNim`, `wythoffVarCartNim_def`,
    `wythoffVarCartNim_adj_iff`, `wythoffVarCartNim_wellFounded_flip`,
    `wythoffVarCartNim_isOutLocallyFinite`, `wythoffVarNimSumIsoInduce`,
    `wythoffVarNimSumIsoInduce_apply`, `wythoffVarNimSumIsoInduce_symm_apply`, `P₃`, `P₃_def`,
    `mem_P₃_iff`, `mem_P₃_iff_isPPosition_wythoffVarNimSum`, `sumMoveM₄`, `sumMoveM₄_def`,
    `mem_sumMoveM₄_iff`, `sumMove₁`, `sumMove₁_def`, `mem_sumMove₁_iff`, `sumMove₂`,
    `sumMove₂_def`, `mem_sumMove₂_iff`, `sumMove₃`, `sumMove₃_def`, `mem_sumMove₃_iff`,
    `wythoffVarCartNim_adj_iff_of_le_one`.
  * Definition `\ref{defofp4}` (lines 1254–1256): `P₄`, `P₄_def`, `mem_P₄_iff`.
  * Definition `\ref{defnofabc2}` (lines 1258–1263): `setAStar`, `setAStar_def`,
    `mem_setAStar_iff`, `setAStar_eq_explicit`, `setBStar`, `setBStar_def`, `mem_setBStar_iff`,
    `setBStar_eq_explicit`.
  * Lemma `\ref{lemmaforp4}` (lines 1265–1270): `P₄_inter_le_seven_eq`.
  * Lemma `\ref{thesumlemma}` (lines 1277–1279): `P₃_inter_le_seven_eq`.
  * Lemma `\ref{p4ispposition}` (lines 1290–1294): `P₄_internal_stability`,
    `P₄_sumMove_disjoint`, `P₄_external_domination`, `P₄_sumMove_domination`.
  * Definition `\ref{newgameforproof}` and Lemma `\ref{sumlemma}` (lines 1310–1329):
    `isSink_wythoffVarCartNim_iff`, `isSink_wythoffVarCartNim_induce_iff`,
    `isSink_wythoffVarNimSum_iff`, `wythoffVarCartNim_sinks_subset_P₄`, `P₃_eq_P₄`,
    `isPPosition_wythoffVarNimSum_iff_mem_P₄`.
  * Theorem `\ref{twogamesth}` (lines 1332–1334):
    `grundy_wythoffVar_eq_one_iff_isPPosition_wythoff`,
    `wythoffVar_grundy_one_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2510_11767

open Function Relation Set

/-! ### Definition `\ref{variantsum}`: Disjunctive sum with a one-stone Nim pile -/

/-- The one-stone Nim heap digraph obtained by restricting `Digraph.nimHeap` to `{z : ℕ | z ≤ 1}`
(Definition `\ref{variantsum}`). -/
def oneStoneNimDigraph : Digraph {z : ℕ // z ≤ 1} :=
  Digraph.nimHeap.induce {z : ℕ | z ≤ 1}

/-- Definitional equation for `oneStoneNimDigraph`. -/
theorem oneStoneNimDigraph_def :
    oneStoneNimDigraph = Digraph.nimHeap.induce {z : ℕ | z ≤ 1} := by
  rfl

/-- Adjacency characterization for `oneStoneNimDigraph`. -/
@[simp, grind =]
theorem oneStoneNimDigraph_adj_iff {u v : {z : ℕ // z ≤ 1}} :
    oneStoneNimDigraph.Adj u v ↔ v.1 < u.1 := by
  rw [oneStoneNimDigraph_def, Digraph.induce_adj, Digraph.nimHeap_adj_iff]

/-- Reverse adjacency in `oneStoneNimDigraph` is well-founded. -/
theorem oneStoneNimDigraph_wellFounded_flip : WellFounded (flip oneStoneNimDigraph.Adj) :=
  Subrelation.wf (fun {_ _} h ↦ Digraph.nimHeap_adj_iff.mpr (oneStoneNimDigraph_adj_iff.mp h))
    (InvImage.wf Subtype.val Digraph.nimHeap_wellFounded_flip)

/-- `oneStoneNimDigraph` is out-locally finite. -/
theorem oneStoneNimDigraph_isOutLocallyFinite : oneStoneNimDigraph.IsOutLocallyFinite := by
  rw [Digraph.isOutLocallyFinite_iff]
  intro u
  exact ((Set.finite_lt_nat 2).preimage Subtype.coe_injective.injOn).subset fun v _ ↦
    Nat.lt_succ_of_le v.2

/-- The empty heap `0` has Grundy value `0` in `oneStoneNimDigraph`. -/
@[simp]
theorem grundy_oneStoneNimDigraph_zero :
    oneStoneNimDigraph.grundy oneStoneNimDigraph_wellFounded_flip
        oneStoneNimDigraph_isOutLocallyFinite ⟨0, Nat.zero_le 1⟩ = 0 := by
  refine Digraph.grundy_eq_zero_of_isSink (Digraph.isSink_iff.mpr fun v hv ↦ ?_)
  exact Nat.not_lt_zero v.1 (oneStoneNimDigraph_adj_iff.mp hv)

/-- The one-stone heap `1` has Grundy value `1` in `oneStoneNimDigraph`. -/
@[simp]
theorem grundy_oneStoneNimDigraph_one :
    oneStoneNimDigraph.grundy oneStoneNimDigraph_wellFounded_flip
        oneStoneNimDigraph_isOutLocallyFinite ⟨1, le_rfl⟩ = 1 := by
  refine Digraph.grundy_eq_iff.mpr ⟨fun v hv ↦ ?_, fun b hb ↦ ?_⟩
  · have hv0 : v.1 = 0 := by
      have hlt : v.1 < 1 := oneStoneNimDigraph_adj_iff.mp hv
      omega
    have hsub : v = ⟨0, Nat.zero_le 1⟩ := Subtype.ext hv0
    rw [hsub, grundy_oneStoneNimDigraph_zero]
    omega
  · have hb0 : b = 0 := by omega
    subst hb0
    exact ⟨⟨0, Nat.zero_le 1⟩, oneStoneNimDigraph_adj_iff.mpr Nat.zero_lt_one,
      grundy_oneStoneNimDigraph_zero⟩

/-- Disjunctive sum of `wythoffVarDigraph` and the one-stone Nim pile `oneStoneNimDigraph`
(Definition `\ref{variantsum}`). -/
def wythoffVarNimSum : Digraph ((ℕ × ℕ) × {z : ℕ // z ≤ 1}) :=
  wythoffVarDigraph.cartSum oneStoneNimDigraph

/-- Definitional equation for `wythoffVarNimSum`. -/
theorem wythoffVarNimSum_def :
    wythoffVarNimSum = wythoffVarDigraph.cartSum oneStoneNimDigraph := by
  rfl

/-- Reverse adjacency in `wythoffVarNimSum` is well-founded. -/
theorem wythoffVarNimSum_wellFounded_flip : WellFounded (flip wythoffVarNimSum.Adj) :=
  Digraph.cartSum_wellFounded_flip wythoffVar_wellFounded_flip oneStoneNimDigraph_wellFounded_flip

/-- `wythoffVarNimSum` is out-locally finite. -/
theorem wythoffVarNimSum_isOutLocallyFinite : wythoffVarNimSum.IsOutLocallyFinite :=
  wythoffVar_isOutLocallyFinite.cartSum oneStoneNimDigraph_isOutLocallyFinite

/-- Ambient disjunctive sum `wythoffVarDigraph.cartSum Digraph.nimHeap` on `(ℕ × ℕ) × ℕ`. -/
def wythoffVarCartNim : Digraph ((ℕ × ℕ) × ℕ) :=
  wythoffVarDigraph.cartSum Digraph.nimHeap

/-- Definitional equation for `wythoffVarCartNim`. -/
theorem wythoffVarCartNim_def :
    wythoffVarCartNim = wythoffVarDigraph.cartSum Digraph.nimHeap := by
  rfl

/-- Adjacency characterization for `wythoffVarCartNim`. -/
@[simp, grind =]
theorem wythoffVarCartNim_adj_iff {q r : (ℕ × ℕ) × ℕ} :
    wythoffVarCartNim.Adj q r ↔
      (wythoffVarDigraph.Adj q.1 r.1 ∧ q.2 = r.2) ∨
        (q.1 = r.1 ∧ Digraph.nimHeap.Adj q.2 r.2) := by
  rfl

/-- Reverse adjacency in `wythoffVarCartNim` is well-founded. -/
theorem wythoffVarCartNim_wellFounded_flip : WellFounded (flip wythoffVarCartNim.Adj) :=
  Digraph.cartSum_wellFounded_flip wythoffVar_wellFounded_flip Digraph.nimHeap_wellFounded_flip

/-- `wythoffVarCartNim` is out-locally finite. -/
theorem wythoffVarCartNim_isOutLocallyFinite : wythoffVarCartNim.IsOutLocallyFinite :=
  wythoffVar_isOutLocallyFinite.cartSum Digraph.nimHeap_isOutLocallyFinite

private lemma wythoffVarCartNim_le_one_invariant :
    ∀ ⦃q r : (ℕ × ℕ) × ℕ⦄, q ∈ {u : (ℕ × ℕ) × ℕ | u.2 ≤ 1} →
      wythoffVarCartNim.Adj q r → r ∈ {u : (ℕ × ℕ) × ℕ | u.2 ≤ 1} := by
  intro q r hq hadj
  change q.2 ≤ 1 at hq
  change r.2 ≤ 1
  rcases wythoffVarCartNim_adj_iff.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
  · omega
  · have hlt : r.2 < q.2 := Digraph.nimHeap_adj_iff.mp h2
    omega

private lemma wythoffVarCartNim_induce_wellFounded_flip {S : Set ((ℕ × ℕ) × ℕ)} :
    WellFounded (flip (wythoffVarCartNim.induce S).Adj) :=
  Subrelation.wf (fun {_ _} h ↦ Digraph.induce_adj.mp h)
    (InvImage.wf Subtype.val wythoffVarCartNim_wellFounded_flip)

private lemma induce_isPPosition_iff {V : Type*} {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    {S : Set V} (hS : ∀ ⦃s t : V⦄, s ∈ S → G.Adj s t → t ∈ S)
    (hwfS : WellFounded (flip (G.induce S).Adj)) (x : S) :
    (G.induce S).IsPPosition hwfS x ↔ G.IsPPosition hwf x.1 := by
  induction x using hwfS.induction with
  | h x ih =>
    rw [Digraph.isPPosition_iff, Digraph.isPPosition_iff]
    constructor
    · intro hx t hxt
      have htS : t ∈ S := hS x.2 hxt
      exact (ih ⟨t, htS⟩ (Digraph.induce_adj.mpr hxt)).mpr.mt (hx ⟨t, htS⟩
        (Digraph.induce_adj.mpr hxt))
    · intro hx y hxy
      exact (ih y hxy).mp.mt (hx y.1 (Digraph.induce_adj.mp hxy))

/-- Digraph isomorphism identifying `wythoffVarNimSum` with the induced subdigraph of
`wythoffVarCartNim` on `{q : (ℕ × ℕ) × ℕ | q.2 ≤ 1}`. -/
def wythoffVarNimSumIsoInduce :
    wythoffVarNimSum.Iso (wythoffVarCartNim.induce {q : (ℕ × ℕ) × ℕ | q.2 ≤ 1}) where
  toFun q := ⟨(q.1, q.2.1), q.2.2⟩
  invFun q := (q.1.1, ⟨q.1.2, q.2⟩)
  left_inv q := by rcases q with ⟨p, ⟨z, hz⟩⟩; rfl
  right_inv q := by rcases q with ⟨⟨p, z⟩, hz⟩; rfl
  map_rel_iff' := by
    intro ⟨p₁, ⟨z₁, hz₁⟩⟩ ⟨p₂, ⟨z₂, hz₂⟩⟩
    simp only [Digraph.induce_adj, wythoffVarCartNim_adj_iff, wythoffVarNimSum_def,
      Digraph.cartSum_adj_iff, oneStoneNimDigraph_adj_iff, Digraph.nimHeap_adj_iff,
      Subtype.ext_iff]
    rfl

/-- Evaluation of `wythoffVarNimSumIsoInduce`. -/
@[simp]
theorem wythoffVarNimSumIsoInduce_apply (q : (ℕ × ℕ) × {z : ℕ // z ≤ 1}) :
    (wythoffVarNimSumIsoInduce q).1 = (q.1, q.2.1) := by
  rfl

/-- Evaluation of `wythoffVarNimSumIsoInduce.symm`. -/
@[simp]
theorem wythoffVarNimSumIsoInduce_symm_apply (q : {q : (ℕ × ℕ) × ℕ | q.2 ≤ 1}) :
    wythoffVarNimSumIsoInduce.symm q = (q.1.1, ⟨q.1.2, q.2⟩) := by
  rfl

/-- The $\mathcal{P}$-position set `P₃` of the disjunctive sum of `wythoffVarDigraph` and a
one-stone Nim pile, embedded in `(ℕ × ℕ) × ℕ` with third coordinate `z ≤ 1`
(Definition `\ref{variantsum}`). -/
def P₃ : Set ((ℕ × ℕ) × ℕ) :=
  {q | q.2 ≤ 1 ∧ wythoffVarCartNim.IsPPosition wythoffVarCartNim_wellFounded_flip q}

/-- Definitional equation for `P₃`. -/
theorem P₃_def :
    P₃ = {q : (ℕ × ℕ) × ℕ |
      q.2 ≤ 1 ∧ wythoffVarCartNim.IsPPosition wythoffVarCartNim_wellFounded_flip q} := by
  rfl

/-- Membership criterion for `P₃`. -/
@[simp]
theorem mem_P₃_iff {q : (ℕ × ℕ) × ℕ} :
    q ∈ P₃ ↔ q.2 ≤ 1 ∧ wythoffVarCartNim.IsPPosition wythoffVarCartNim_wellFounded_flip q := by
  rfl

/-- Equivalence between `P₃` and $\mathcal{P}$-positions of the restricted digraph
`wythoffVarNimSum`. -/
theorem mem_P₃_iff_isPPosition_wythoffVarNimSum {p : ℕ × ℕ} {z : ℕ} (hz : z ≤ 1) :
    (p, z) ∈ P₃ ↔
      wythoffVarNimSum.IsPPosition wythoffVarNimSum_wellFounded_flip (p, ⟨z, hz⟩) := by
  rw [mem_P₃_iff, and_iff_right hz]
  have hiso := wythoffVarNimSumIsoInduce.isPPosition_iff wythoffVarNimSum_wellFounded_flip
    wythoffVarCartNim_induce_wellFounded_flip (p, ⟨z, hz⟩)
  have hind := induce_isPPosition_iff wythoffVarCartNim_wellFounded_flip
    wythoffVarCartNim_le_one_invariant wythoffVarCartNim_induce_wellFounded_flip
    (wythoffVarNimSumIsoInduce (p, ⟨z, hz⟩))
  exact (hiso.symm.trans hind).symm

/-- Move set $M_4(x, y, 1) = \{(x, y, 0)\}$ removing the single Nim stone
(Definition `\ref{variantsum}`). -/
def sumMoveM₄ (q : (ℕ × ℕ) × ℕ) : Set ((ℕ × ℕ) × ℕ) :=
  {r | q.2 = 1 ∧ r = (q.1, 0)}

/-- Definitional equation for `sumMoveM₄`. -/
theorem sumMoveM₄_def (q : (ℕ × ℕ) × ℕ) : sumMoveM₄ q = {r | q.2 = 1 ∧ r = (q.1, 0)} := by
  rfl

/-- Membership criterion for `sumMoveM₄`. -/
@[simp]
theorem mem_sumMoveM₄_iff {q r : (ℕ × ℕ) × ℕ} : r ∈ sumMoveM₄ q ↔ q.2 = 1 ∧ r = (q.1, 0) := by
  rfl

/-- Horizontal variant-Wythoff moves lifted to the sum game `(ℕ × ℕ) × ℕ`. -/
def sumMove₁ (q : (ℕ × ℕ) × ℕ) : Set ((ℕ × ℕ) × ℕ) :=
  {r | q.1 ∉ variantTerminalSet ∧ r.1 ∈ M₁ q.1 ∧ r.2 = q.2}

/-- Definitional equation for `sumMove₁`. -/
theorem sumMove₁_def (q : (ℕ × ℕ) × ℕ) :
    sumMove₁ q = {r | q.1 ∉ variantTerminalSet ∧ r.1 ∈ M₁ q.1 ∧ r.2 = q.2} := by
  rfl

/-- Membership criterion for `sumMove₁`. -/
@[simp]
theorem mem_sumMove₁_iff {q r : (ℕ × ℕ) × ℕ} :
    r ∈ sumMove₁ q ↔ q.1 ∉ variantTerminalSet ∧ r.1 ∈ M₁ q.1 ∧ r.2 = q.2 := by
  rfl

/-- Vertical variant-Wythoff moves lifted to the sum game `(ℕ × ℕ) × ℕ`. -/
def sumMove₂ (q : (ℕ × ℕ) × ℕ) : Set ((ℕ × ℕ) × ℕ) :=
  {r | q.1 ∉ variantTerminalSet ∧ r.1 ∈ M₂ q.1 ∧ r.2 = q.2}

/-- Definitional equation for `sumMove₂`. -/
theorem sumMove₂_def (q : (ℕ × ℕ) × ℕ) :
    sumMove₂ q = {r | q.1 ∉ variantTerminalSet ∧ r.1 ∈ M₂ q.1 ∧ r.2 = q.2} := by
  rfl

/-- Membership criterion for `sumMove₂`. -/
@[simp]
theorem mem_sumMove₂_iff {q r : (ℕ × ℕ) × ℕ} :
    r ∈ sumMove₂ q ↔ q.1 ∉ variantTerminalSet ∧ r.1 ∈ M₂ q.1 ∧ r.2 = q.2 := by
  rfl

/-- Diagonal variant-Wythoff moves lifted to the sum game `(ℕ × ℕ) × ℕ`. -/
def sumMove₃ (q : (ℕ × ℕ) × ℕ) : Set ((ℕ × ℕ) × ℕ) :=
  {r | q.1 ∉ variantTerminalSet ∧ r.1 ∈ M₃ q.1 ∧ r.2 = q.2}

/-- Definitional equation for `sumMove₃`. -/
theorem sumMove₃_def (q : (ℕ × ℕ) × ℕ) :
    sumMove₃ q = {r | q.1 ∉ variantTerminalSet ∧ r.1 ∈ M₃ q.1 ∧ r.2 = q.2} := by
  rfl

/-- Membership criterion for `sumMove₃`. -/
@[simp]
theorem mem_sumMove₃_iff {q r : (ℕ × ℕ) × ℕ} :
    r ∈ sumMove₃ q ↔ q.1 ∉ variantTerminalSet ∧ r.1 ∈ M₃ q.1 ∧ r.2 = q.2 := by
  rfl

/-- Decomposition of legal moves in `wythoffVarCartNim` from any position `q` with `q.2 ≤ 1` into
`sumMove₁`, `sumMove₂`, `sumMove₃`, and `sumMoveM₄`. -/
theorem wythoffVarCartNim_adj_iff_of_le_one {q r : (ℕ × ℕ) × ℕ} (hq : q.2 ≤ 1) :
    wythoffVarCartNim.Adj q r ↔
      r ∈ sumMove₁ q ∨ r ∈ sumMove₂ q ∨ r ∈ sumMove₃ q ∨ r ∈ sumMoveM₄ q := by
  simp only [wythoffVarCartNim_adj_iff, wythoffVarDigraph_adj_iff, Digraph.wythoff_adj_iff,
    Digraph.nimHeap_adj_iff, mem_sumMove₁_iff, mem_sumMove₂_iff, mem_sumMove₃_iff,
    mem_sumMoveM₄_iff]
  constructor
  · rintro (⟨⟨hT, hH | hV | hD⟩, h2⟩ | ⟨h1, h2⟩)
    · exact .inl ⟨hT, hH, h2.symm⟩
    · exact .inr (.inl ⟨hT, hV, h2.symm⟩)
    · exact .inr (.inr (.inl ⟨hT, hD, h2.symm⟩))
    · exact .inr (.inr (.inr ⟨by omega, Prod.ext h1.symm (by omega)⟩))
  · rintro (⟨hT, hH, h2⟩ | ⟨hT, hV, h2⟩ | ⟨hT, hD, h2⟩ | ⟨hq2, hr⟩)
    · exact .inl ⟨⟨hT, .inl hH⟩, h2.symm⟩
    · exact .inl ⟨⟨hT, .inr (.inl hV)⟩, h2.symm⟩
    · exact .inl ⟨⟨hT, .inr (.inr hD)⟩, h2.symm⟩
    · refine .inr ⟨?_, ?_⟩
      · rw [hr]
      · rw [hr]; simp; omega

/-! ### Definitions `\ref{defofp4}` and `\ref{defnofabc2}`: Sets `P₄`, `setAStar`, `setBStar` -/

/-- Candidate $\mathcal{P}$-position set `P₄ = {(x, y, 1) : (x, y) ∈ P₂} ∪ {(x, y, 0) :
(x, y) ∈ P₁}` of the sum game (Definition `\ref{defofp4}`). -/
def P₄ : Set ((ℕ × ℕ) × ℕ) :=
  {q | (q.2 = 1 ∧ q.1 ∈ P₂) ∨ (q.2 = 0 ∧ q.1 ∈ P₁)}

/-- Definitional equation for `P₄`. -/
theorem P₄_def :
    P₄ = {q : (ℕ × ℕ) × ℕ | (q.2 = 1 ∧ q.1 ∈ P₂) ∨ (q.2 = 0 ∧ q.1 ∈ P₁)} := by
  rfl

/-- Membership criterion for `P₄`. -/
@[simp]
theorem mem_P₄_iff {q : (ℕ × ℕ) × ℕ} :
    q ∈ P₄ ↔ (q.2 = 1 ∧ q.1 ∈ P₂) ∨ (q.2 = 0 ∧ q.1 ∈ P₁) := by
  rfl

/-- Lifted $8 \times 8$ boundary set $A^* = \{(x, y, 0) : (x, y) \in A\}$
(Definition `\ref{defnofabc2}`). -/
def setAStar : Set ((ℕ × ℕ) × ℕ) :=
  (fun p ↦ (p, 0)) '' setA

/-- Definitional equation for `setAStar`. -/
theorem setAStar_def : setAStar = (fun p : ℕ × ℕ ↦ (p, 0)) '' setA := by
  rfl

/-- Membership criterion for `setAStar`. -/
@[simp]
theorem mem_setAStar_iff {q : (ℕ × ℕ) × ℕ} : q ∈ setAStar ↔ q.2 = 0 ∧ q.1 ∈ setA := by
  rw [setAStar_def]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨rfl, hp⟩
  · rintro ⟨h2, hp⟩
    exact ⟨q.1, hp, Prod.ext rfl h2.symm⟩

/-- Explicit eight-element enumeration of `setAStar` (Definition `\ref{defnofabc2}`). -/
theorem setAStar_eq_explicit :
    setAStar =
      {((0, 0), 0), ((0, 1), 0), ((0, 2), 0), ((1, 0), 0), ((1, 1), 0), ((2, 0), 0),
        ((3, 6), 0), ((6, 3), 0)} := by
  ext ⟨p, z⟩
  simp only [mem_setAStar_iff, mem_setA_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  tauto

/-- Lifted $8 \times 8$ boundary set $B^* = \{(x, y, 1) : (x, y) \in B\}$
(Definition `\ref{defnofabc2}`). -/
def setBStar : Set ((ℕ × ℕ) × ℕ) :=
  (fun p ↦ (p, 1)) '' setB

/-- Definitional equation for `setBStar`. -/
theorem setBStar_def : setBStar = (fun p : ℕ × ℕ ↦ (p, 1)) '' setB := by
  rfl

/-- Membership criterion for `setBStar`. -/
@[simp]
theorem mem_setBStar_iff {q : (ℕ × ℕ) × ℕ} : q ∈ setBStar ↔ q.2 = 1 ∧ q.1 ∈ setB := by
  rw [setBStar_def]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨rfl, hp⟩
  · rintro ⟨h2, hp⟩
    exact ⟨q.1, hp, Prod.ext rfl h2.symm⟩

/-- Explicit seven-element enumeration of `setBStar` (Definition `\ref{defnofabc2}`). -/
theorem setBStar_eq_explicit :
    setBStar =
      {((0, 3), 1), ((1, 2), 1), ((2, 1), 1), ((3, 0), 1), ((4, 4), 1), ((5, 7), 1),
        ((7, 5), 1)} := by
  ext ⟨p, z⟩
  simp only [mem_setBStar_iff, mem_setB_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  tauto

/-! ### Lemmas `\ref{lemmaforp4}` and `\ref{thesumlemma}`: $8 \times 8$ slices of `P₄` and `P₃`
-/

/-- The $8 \times 8$ slice of `P₄` equals `setAStar ∪ setBStar` (Lemma `\ref{lemmaforp4}`). -/
theorem P₄_inter_le_seven_eq : {q ∈ P₄ | q.1.1 ≤ 7 ∧ q.1.2 ≤ 7} = setAStar ∪ setBStar := by
  ext ⟨p, z⟩
  simp only [Set.mem_union, mem_P₄_iff, mem_setAStar_iff, mem_setBStar_iff]
  constructor
  · rintro ⟨⟨hz1, hp2⟩ | ⟨hz0, hp1⟩, h1, h2⟩
    · refine .inr ⟨hz1, ?_⟩
      rw [← P₂_inter_le_seven_eq_setB]
      exact ⟨hp2, h1, h2⟩
    · refine .inl ⟨hz0, ?_⟩
      rw [← P₁_inter_le_seven_eq_setA]
      exact ⟨hp1, h1, h2⟩
  · rintro (⟨hz0, hpA⟩ | ⟨hz1, hpB⟩)
    · have hp : p ∈ {u ∈ P₁ | u.1 ≤ 7 ∧ u.2 ≤ 7} := by
        rw [P₁_inter_le_seven_eq_setA]
        exact hpA
      exact ⟨.inr ⟨hz0, hp.1⟩, hp.2⟩
    · have hp : p ∈ {u ∈ P₂ | u.1 ≤ 7 ∧ u.2 ≤ 7} := by
        rw [P₂_inter_le_seven_eq_setB]
        exact hpB
      exact ⟨.inl ⟨hz1, hp.1⟩, hp.2⟩

private lemma setAStar_union_setBStar_subset_le_seven {q : (ℕ × ℕ) × ℕ}
    (hq : q ∈ setAStar ∪ setBStar) : q.2 ≤ 1 ∧ q.1.1 ≤ 7 ∧ q.1.2 ≤ 7 := by
  have hmem : q ∈ {r ∈ P₄ | r.1.1 ≤ 7 ∧ r.1.2 ≤ 7} := by
    rw [P₄_inter_le_seven_eq]
    exact hq
  rcases hmem with ⟨hp4, h1, h2⟩
  rcases mem_P₄_iff.mp hp4 with ⟨hz, _⟩ | ⟨hz, _⟩ <;> exact ⟨by omega, h1, h2⟩

/-- The $8 \times 8$ slice of `P₃` equals `setAStar ∪ setBStar` (Lemma `\ref{thesumlemma}`). -/
theorem P₃_inter_le_seven_eq : {q ∈ P₃ | q.1.1 ≤ 7 ∧ q.1.2 ≤ 7} = setAStar ∪ setBStar := by
  let D : Set ((ℕ × ℕ) × ℕ) := {q | q.2 ≤ 1 ∧ q.1.1 ≤ 7 ∧ q.1.2 ≤ 7}
  have hD : ∀ ⦃q r : (ℕ × ℕ) × ℕ⦄, q ∈ D → wythoffVarCartNim.Adj q r → r ∈ D := by
    intro q r hq hadj
    obtain ⟨hqz, hqx, hqy⟩ := hq
    refine ⟨wythoffVarCartNim_le_one_invariant hqz hadj, ?_⟩
    rcases wythoffVarCartNim_adj_iff.mp hadj with ⟨hW, _⟩ | ⟨h1, _⟩
    · rcases Digraph.wythoff_adj_iff.mp (wythoffVarDigraph_adj_iff.mp hW).2 with hH | hV | hD'
      · obtain ⟨hx, hy⟩ := Digraph.mem_wythoffHorizMoves_iff.mp hH
        exact ⟨by omega, by omega⟩
      · obtain ⟨hx, hy⟩ := Digraph.mem_wythoffVertMoves_iff.mp hV
        exact ⟨by omega, by omega⟩
      · obtain ⟨d, _, hx, hy⟩ := Digraph.mem_wythoffDiagMoves_iff.mp hD'
        exact ⟨by omega, by omega⟩
    · rw [← h1]
      exact ⟨hqx, hqy⟩
  have hiff : ∀ ⦃q : (ℕ × ℕ) × ℕ⦄, q ∈ D →
      (wythoffVarCartNim.IsPPosition wythoffVarCartNim_wellFounded_flip q ↔
        q ∈ setAStar ∪ setBStar) := by
    intro q hq
    refine Digraph.isPPosition_iff_of_invariant wythoffVarCartNim_wellFounded_flip hD
      (fun u v huD huAB huv ↦ ?_) (fun u huD hu_notAB ↦ ?_) hq
    · obtain ⟨_, hux, huy⟩ := huD
      have huP4 : u ∈ P₄ := by
        have hmem : u ∈ {r ∈ P₄ | r.1.1 ≤ 7 ∧ r.1.2 ≤ 7} := by
          rw [P₄_inter_le_seven_eq]
          exact huAB
        exact hmem.1
      intro hvAB
      have hvP4 : v ∈ P₄ := by
        have hmem : v ∈ {r ∈ P₄ | r.1.1 ≤ 7 ∧ r.1.2 ≤ 7} := by
          rw [P₄_inter_le_seven_eq]
          exact hvAB
        exact hmem.1
      rcases mem_P₄_iff.mp huP4 with ⟨hu1, huP2⟩ | ⟨hu0, huP1⟩
      · rcases wythoffVarCartNim_adj_iff.mp huv with ⟨hW, h2⟩ | ⟨h1, h2⟩
        · rcases mem_P₄_iff.mp hvP4 with ⟨_, hvP2⟩ | ⟨hv0, _⟩
          · exact (Digraph.isMiserePPosition_iff.mp (mem_P₂_iff.mp huP2)).2 v.1 hW
              (mem_P₂_iff.mp hvP2)
          · omega
        · have hv2 : v.2 = 0 := by
            have := Digraph.nimHeap_adj_iff.mp h2
            omega
          rcases mem_P₄_iff.mp hvP4 with ⟨hv1, _⟩ | ⟨_, hvP1⟩
          · omega
          · rw [← h1] at hvP1
            exact Set.disjoint_left.mp disjoint_P₁_P₂ hvP1 huP2
      · rcases wythoffVarCartNim_adj_iff.mp huv with ⟨hW, h2⟩ | ⟨_, h2⟩
        · rcases mem_P₄_iff.mp hvP4 with ⟨hv1, _⟩ | ⟨_, hvP1⟩
          · omega
          · exact from_p1_not_p1 huP1 hW hvP1
        · exact Nat.not_lt_zero v.2 (hu0 ▸ Digraph.nimHeap_adj_iff.mp h2)
    · obtain ⟨huz, hux, huy⟩ := huD
      have hu_notP4 : u ∉ P₄ := by
        intro huP4
        apply hu_notAB
        rw [← P₄_inter_le_seven_eq]
        exact ⟨huP4, hux, huy⟩
      rcases (by omega : u.2 = 0 ∨ u.2 = 1) with hu0 | hu1
      · have hu_notP1 : u.1 ∉ P₁ := fun hp1 ↦ hu_notP4 (mem_P₄_iff.mpr (.inr ⟨hu0, hp1⟩))
        obtain ⟨p', hp'W, hp'1⟩ := from_not_p1_to_p1 hu_notP1
        have hp'7 : p'.1 ≤ 7 ∧ p'.2 ≤ 7 := by
          have hsub := hD (r := (p', u.2)) ⟨huz, hux, huy⟩
            (wythoffVarCartNim_adj_iff.mpr (.inl ⟨hp'W, rfl⟩))
          exact hsub.2
        have hp'A : (p', u.2) ∈ setAStar ∪ setBStar := by
          rw [← P₄_inter_le_seven_eq]
          exact ⟨mem_P₄_iff.mpr (.inr ⟨hu0, hp'1⟩), hp'7⟩
        exact ⟨(p', u.2), wythoffVarCartNim_adj_iff.mpr (.inl ⟨hp'W, rfl⟩), hp'A⟩
      · have hu_notP2 : u.1 ∉ P₂ := fun hp2 ↦ hu_notP4 (mem_P₄_iff.mpr (.inl ⟨hu1, hp2⟩))
        by_cases huT : u.1 ∈ variantTerminalSet
        · have huP1 : u.1 ∈ P₁ := variantTerminalSet_subset_P₁ huT
          have hrAB : (u.1, 0) ∈ setAStar ∪ setBStar := by
            rw [← P₄_inter_le_seven_eq]
            exact ⟨mem_P₄_iff.mpr (.inr ⟨rfl, huP1⟩), hux, huy⟩
          exact ⟨(u.1, 0), wythoffVarCartNim_adj_iff.mpr
            (.inr ⟨rfl, Digraph.nimHeap_adj_iff.mpr (by omega)⟩), hrAB⟩
        · have hnsink : ¬ wythoffVarDigraph.IsSink u.1 := by
            rwa [isSink_wythoffVarDigraph_iff]
          have hnotM : ¬ wythoffVarDigraph.IsMiserePPosition wythoffVar_wellFounded_flip u.1 := by
            rwa [← mem_P₂_iff]
          rw [Digraph.isMiserePPosition_iff_of_not_isSink hnsink] at hnotM
          push Not at hnotM
          obtain ⟨p', hp'W, hp'2⟩ := hnotM
          have hp'7 : p'.1 ≤ 7 ∧ p'.2 ≤ 7 := by
            have hsub := hD (r := (p', u.2)) ⟨huz, hux, huy⟩
              (wythoffVarCartNim_adj_iff.mpr (.inl ⟨hp'W, rfl⟩))
            exact hsub.2
          have hp'B : (p', u.2) ∈ setAStar ∪ setBStar := by
            rw [← P₄_inter_le_seven_eq]
            exact ⟨mem_P₄_iff.mpr (.inl ⟨hu1, mem_P₂_iff.mpr hp'2⟩), hp'7⟩
          exact ⟨(p', u.2), wythoffVarCartNim_adj_iff.mpr (.inl ⟨hp'W, rfl⟩), hp'B⟩
  ext q
  simp only [mem_P₃_iff]
  constructor
  · rintro ⟨⟨hqz, hqP⟩, hqx, hqy⟩
    exact (hiff ⟨hqz, hqx, hqy⟩).mp hqP
  · intro hqAB
    have hqD := setAStar_union_setBStar_subset_le_seven hqAB
    exact ⟨⟨hqD.1, (hiff hqD).mpr hqAB⟩, hqD.2⟩

/-! ### Lemmas `\ref{p4ispposition}` and `\ref{sumlemma}`: `P₄` is a Berge kernel and `P₃ = P₄`
-/

/-- Internal stability of `P₄` in `wythoffVarCartNim`: from any `q ∈ P₄`, no legal move in
`wythoffVarCartNim` lands in `P₄` (Lemma `\ref{p4ispposition}`(i)). -/
theorem P₄_internal_stability {q r : (ℕ × ℕ) × ℕ} (hq : q ∈ P₄)
    (hadj : wythoffVarCartNim.Adj q r) : r ∉ P₄ := by
  intro hr
  rcases mem_P₄_iff.mp hq with ⟨hq1, hqP2⟩ | ⟨hq0, hqP1⟩
  · rcases wythoffVarCartNim_adj_iff.mp hadj with ⟨hW, h2⟩ | ⟨h1, h2⟩
    · rcases mem_P₄_iff.mp hr with ⟨_, hrP2⟩ | ⟨hr0, _⟩
      · exact (Digraph.isMiserePPosition_iff.mp (mem_P₂_iff.mp hqP2)).2 r.1 hW
          (mem_P₂_iff.mp hrP2)
      · omega
    · have hr2 : r.2 = 0 := by
        have := Digraph.nimHeap_adj_iff.mp h2
        omega
      rcases mem_P₄_iff.mp hr with ⟨hr1, _⟩ | ⟨_, hrP1⟩
      · omega
      · rw [← h1] at hrP1
        exact Set.disjoint_left.mp disjoint_P₁_P₂ hrP1 hqP2
  · rcases wythoffVarCartNim_adj_iff.mp hadj with ⟨hW, h2⟩ | ⟨_, h2⟩
    · rcases mem_P₄_iff.mp hr with ⟨hr1, _⟩ | ⟨_, hrP1⟩
      · omega
      · exact from_p1_not_p1 hqP1 hW hrP1
    · exact Nat.not_lt_zero r.2 (hq0 ▸ Digraph.nimHeap_adj_iff.mp h2)

/-- Move-family form of Lemma `\ref{p4ispposition}`(i): for every `q ∈ P₄`, all four move sets
`sumMove₁ q`, `sumMove₂ q`, `sumMove₃ q`, and `sumMoveM₄ q` are disjoint from `P₄`. -/
theorem P₄_sumMove_disjoint {q : (ℕ × ℕ) × ℕ} (hq : q ∈ P₄) :
    sumMove₁ q ∩ P₄ = ∅ ∧ sumMove₂ q ∩ P₄ = ∅ ∧ sumMove₃ q ∩ P₄ = ∅ ∧
      sumMoveM₄ q ∩ P₄ = ∅ := by
  have hq_le : q.2 ≤ 1 := by
    rcases mem_P₄_iff.mp hq with ⟨h1, _⟩ | ⟨h0, _⟩ <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext r
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hrM, hr4⟩
    have hadj : wythoffVarCartNim.Adj q r := by
      rw [wythoffVarCartNim_adj_iff_of_le_one hq_le]
      tauto
    exact P₄_internal_stability hq hadj hr4

/-- External domination of `P₄` on `{q | q.2 ≤ 1}` in `wythoffVarCartNim`: every `q ∉ P₄` with
`q.2 ≤ 1` admits a legal move into `P₄` (Lemma `\ref{p4ispposition}`(ii)). -/
theorem P₄_external_domination {q : (ℕ × ℕ) × ℕ} (hqz : q.2 ≤ 1) (hq : q ∉ P₄) :
    ∃ r : (ℕ × ℕ) × ℕ, wythoffVarCartNim.Adj q r ∧ r ∈ P₄ := by
  rcases (by omega : q.2 = 0 ∨ q.2 = 1) with hq0 | hq1
  · have hnotP1 : q.1 ∉ P₁ := fun hp1 ↦ hq (mem_P₄_iff.mpr (.inr ⟨hq0, hp1⟩))
    obtain ⟨p', hp'W, hp'1⟩ := from_not_p1_to_p1 hnotP1
    exact ⟨(p', q.2), wythoffVarCartNim_adj_iff.mpr (.inl ⟨hp'W, rfl⟩),
      mem_P₄_iff.mpr (.inr ⟨hq0, hp'1⟩)⟩
  · have hnotP2 : q.1 ∉ P₂ := fun hp2 ↦ hq (mem_P₄_iff.mpr (.inl ⟨hq1, hp2⟩))
    by_cases hqT : q.1 ∈ variantTerminalSet
    · exact ⟨(q.1, 0), wythoffVarCartNim_adj_iff.mpr
        (.inr ⟨rfl, Digraph.nimHeap_adj_iff.mpr (by omega)⟩),
        mem_P₄_iff.mpr (.inr ⟨rfl, variantTerminalSet_subset_P₁ hqT⟩)⟩
    · have hnsink : ¬ wythoffVarDigraph.IsSink q.1 := by
        rwa [isSink_wythoffVarDigraph_iff]
      have hnotM : ¬ wythoffVarDigraph.IsMiserePPosition wythoffVar_wellFounded_flip q.1 := by
        rwa [← mem_P₂_iff]
      rw [Digraph.isMiserePPosition_iff_of_not_isSink hnsink] at hnotM
      push Not at hnotM
      obtain ⟨p', hp'W, hp'2⟩ := hnotM
      exact ⟨(p', q.2), wythoffVarCartNim_adj_iff.mpr (.inl ⟨hp'W, rfl⟩),
        mem_P₄_iff.mpr (.inl ⟨hq1, mem_P₂_iff.mpr hp'2⟩)⟩

/-- Move-family form of Lemma `\ref{p4ispposition}`(ii): every `q ∉ P₄` with `q.2 ≤ 1` admits a
position `r ∈ P₄` in `sumMove₁ q ∪ sumMove₂ q ∪ sumMove₃ q ∪ sumMoveM₄ q`. -/
theorem P₄_sumMove_domination {q : (ℕ × ℕ) × ℕ} (hqz : q.2 ≤ 1) (hq : q ∉ P₄) :
    ∃ r : (ℕ × ℕ) × ℕ,
      (r ∈ sumMove₁ q ∨ r ∈ sumMove₂ q ∨ r ∈ sumMove₃ q ∨ r ∈ sumMoveM₄ q) ∧ r ∈ P₄ := by
  obtain ⟨r, hadj, hr4⟩ := P₄_external_domination hqz hq
  exact ⟨r, (wythoffVarCartNim_adj_iff_of_le_one hqz).mp hadj, hr4⟩

/-- Sink characterization for the ambient sum game `wythoffVarCartNim`: a position `q` is terminal
if and only if `q.2 = 0` and `q.1 ∈ variantTerminalSet`. -/
theorem isSink_wythoffVarCartNim_iff {q : (ℕ × ℕ) × ℕ} :
    wythoffVarCartNim.IsSink q ↔ q.2 = 0 ∧ q.1 ∈ variantTerminalSet := by
  rw [Digraph.isSink_iff]
  constructor
  · intro hs
    have h0 : q.2 = 0 := by
      by_contra hne
      exact hs (q.1, 0) (wythoffVarCartNim_adj_iff.mpr
        (.inr ⟨rfl, Digraph.nimHeap_adj_iff.mpr (Nat.pos_of_ne_zero hne)⟩))
    have hT : q.1 ∈ variantTerminalSet := by
      rw [← isSink_wythoffVarDigraph_iff, Digraph.isSink_iff]
      intro p hp
      exact hs (p, q.2) (wythoffVarCartNim_adj_iff.mpr (.inl ⟨hp, rfl⟩))
    exact ⟨h0, hT⟩
  · rintro ⟨hq0, hqT⟩ r hr
    rcases wythoffVarCartNim_adj_iff.mp hr with ⟨hW, _⟩ | ⟨_, h2⟩
    · exact (wythoffVarDigraph_adj_iff.mp hW).1 hqT
    · exact Nat.not_lt_zero r.2 (hq0 ▸ Digraph.nimHeap_adj_iff.mp h2)

/-- Sink characterization for the induced sum game on `{q : (ℕ × ℕ) × ℕ | q.2 ≤ 1}`
(Definition `\ref{newgameforproof}`): the terminal positions are precisely those with `q.2 = 0`
and `q.1 ∈ variantTerminalSet`. -/
theorem isSink_wythoffVarCartNim_induce_iff (q : {r : (ℕ × ℕ) × ℕ | r.2 ≤ 1}) :
    (wythoffVarCartNim.induce {r : (ℕ × ℕ) × ℕ | r.2 ≤ 1}).IsSink q ↔
      q.1.2 = 0 ∧ q.1.1 ∈ variantTerminalSet := by
  rw [← isSink_wythoffVarCartNim_iff, Digraph.isSink_iff, Digraph.isSink_iff]
  constructor
  · intro hq r hr
    exact hq ⟨r, wythoffVarCartNim_le_one_invariant q.2 hr⟩ (Digraph.induce_adj.mpr hr)
  · intro hq r hr
    exact hq r.1 (Digraph.induce_adj.mp hr)

/-- Sink characterization for `wythoffVarNimSum`. -/
theorem isSink_wythoffVarNimSum_iff {q : (ℕ × ℕ) × {z : ℕ // z ≤ 1}} :
    wythoffVarNimSum.IsSink q ↔ q.2.1 = 0 ∧ q.1 ∈ variantTerminalSet := by
  rw [← wythoffVarNimSumIsoInduce.isSink_iff, isSink_wythoffVarCartNim_induce_iff,
    wythoffVarNimSumIsoInduce_apply]

/-- Every terminal position `(p, 0)` with `p ∈ variantTerminalSet` belongs to `P₄`
(Definition `\ref{newgameforproof}`). -/
theorem wythoffVarCartNim_sinks_subset_P₄ :
    {q : (ℕ × ℕ) × ℕ | q.2 = 0 ∧ q.1 ∈ variantTerminalSet} ⊆ P₄ := by
  rintro q ⟨hq0, hqT⟩
  exact mem_P₄_iff.mpr (.inr ⟨hq0, variantTerminalSet_subset_P₁ hqT⟩)

/-- Equality `P₃ = P₄` of $\mathcal{P}$-position sets of the sum game
(Lemma `\ref{sumlemma}`). -/
theorem P₃_eq_P₄ : P₃ = P₄ := by
  have hiff : ∀ ⦃q : (ℕ × ℕ) × ℕ⦄, q.2 ≤ 1 →
      (wythoffVarCartNim.IsPPosition wythoffVarCartNim_wellFounded_flip q ↔ q ∈ P₄) := by
    intro q hq
    exact Digraph.isPPosition_iff_of_invariant wythoffVarCartNim_wellFounded_flip
      wythoffVarCartNim_le_one_invariant (fun _ _ _ ↦ P₄_internal_stability)
      (fun _ hqz ↦ P₄_external_domination hqz) hq
  ext q
  rw [mem_P₃_iff]
  constructor
  · rintro ⟨hqz, hqP⟩
    exact (hiff hqz).mp hqP
  · intro hq4
    have hqz : q.2 ≤ 1 := by
      rcases mem_P₄_iff.mp hq4 with ⟨h1, _⟩ | ⟨h0, _⟩ <;> omega
    exact ⟨hqz, (hiff hqz).mpr hq4⟩

/-- Characterization of $\mathcal{P}$-positions of `wythoffVarNimSum` in terms of `P₄`
(Lemma `\ref{sumlemma}`). -/
theorem isPPosition_wythoffVarNimSum_iff_mem_P₄ {p : ℕ × ℕ} {z : ℕ} (hz : z ≤ 1) :
    wythoffVarNimSum.IsPPosition wythoffVarNimSum_wellFounded_flip (p, ⟨z, hz⟩) ↔
      (p, z) ∈ P₄ := by
  rw [← mem_P₃_iff_isPPosition_wythoffVarNimSum hz, P₃_eq_P₄]

/-! ### Theorem `\ref{twogamesth}` (Section 6): Grundy-value-`1` characterization -/

/-- Outside $\{0, \dots, 7\}^2$ (i.e., when $x \ge 8$ or $y \ge 8$), the Grundy value of $(x, y)$
in `wythoffVarDigraph` equals `1` if and only if $(x, y)$ is a $\mathcal{P}$-position of
classical Wythoff's game (Theorem `\ref{twogamesth}`, Section 6). -/
theorem grundy_wythoffVar_eq_one_iff_isPPosition_wythoff {p : ℕ × ℕ} (hp : 8 ≤ p.1 ∨ 8 ≤ p.2) :
    wythoffVarDigraph.grundy wythoffVar_wellFounded_flip wythoffVar_isOutLocallyFinite p = 1 ↔
      Digraph.wythoff.IsPPosition Digraph.wythoff_wellFounded_flip p := by
  have h1 : Digraph.wythoff.IsPPosition Digraph.wythoff_wellFounded_flip p ↔ p ∈ P₂ := by
    rw [isPPosition_wythoff_iff_isMiserePPosition_wythoffVar hp, mem_P₂_iff]
  have h2 : p ∈ P₂ ↔ (p, 1) ∈ P₄ := by
    simp only [mem_P₄_iff, one_ne_zero, false_and, or_false, true_and]
  have h3 : (p, 1) ∈ P₄ ↔ (p, 1) ∈ P₃ := by
    rw [P₃_eq_P₄]
  have h4 : (p, 1) ∈ P₃ ↔
      wythoffVarDigraph.grundy wythoffVar_wellFounded_flip
        wythoffVar_isOutLocallyFinite p = 1 := by
    rw [mem_P₃_iff, and_iff_right le_rfl]
    have hcart := Digraph.isPPosition_cartSum_iff (G := wythoffVarDigraph) (H := Digraph.nimHeap)
      (hwfG := wythoffVar_wellFounded_flip) (hfinG := wythoffVar_isOutLocallyFinite)
      (hwfH := Digraph.nimHeap_wellFounded_flip) (hfinH := Digraph.nimHeap_isOutLocallyFinite)
      (hwfGH := wythoffVarCartNim_wellFounded_flip) p 1
    rw [Digraph.grundy_nimHeap] at hcart
    exact hcart
  exact (h1.trans (h2.trans (h3.trans h4))).symm

/-- Intended-domain non-vacuity and separation witness for Theorem `\ref{twogamesth}`:
`(6, 10) = (a₁ 4, a₂ 4)` lies outside `{0, ..., 7}^2`, is a classical Wythoff
$\mathcal{P}$-position, is a misère $\mathcal{P}$-position of `wythoffVarDigraph`, has Grundy
value `1` in `wythoffVarDigraph`, and satisfies `((6, 10), 1) ∈ P₃ ∩ P₄`; whereas
`(4, 8) = (b₁ 3, b₂ 3)` also lies outside `{0, ..., 7}^2`, has Grundy value `0` in
`wythoffVarDigraph`, is neither a classical Wythoff $\mathcal{P}$-position nor a misère
$\mathcal{P}$-position of `wythoffVarDigraph`, and satisfies `((4, 8), 0) ∈ P₃ ∩ P₄` and
`((4, 8), 1) ∉ P₃`. -/
theorem wythoffVar_grundy_one_nonvacuity_witness :
    let g := wythoffVarDigraph.grundy wythoffVar_wellFounded_flip wythoffVar_isOutLocallyFinite
    (8 ≤ (6, 10).1 ∨ 8 ≤ (6, 10).2) ∧
      Digraph.wythoff.IsPPosition Digraph.wythoff_wellFounded_flip (6, 10) ∧
      wythoffVarDigraph.IsMiserePPosition wythoffVar_wellFounded_flip (6, 10) ∧
      g (6, 10) = 1 ∧
      ((6, 10), 1) ∈ P₃ ∧
      ((6, 10), 1) ∈ P₄ ∧
      (8 ≤ (4, 8).1 ∨ 8 ≤ (4, 8).2) ∧
      g (4, 8) = 0 ∧
      ¬ Digraph.wythoff.IsPPosition Digraph.wythoff_wellFounded_flip (4, 8) ∧
      ¬ wythoffVarDigraph.IsMiserePPosition wythoffVar_wellFounded_flip (4, 8) ∧
      ((4, 8), 0) ∈ P₃ ∧
      ((4, 8), 0) ∈ P₄ ∧
      ((4, 8), 1) ∉ P₃ := by
  dsimp only
  have ha4 : a₁ 4 = 6 := Digraph.wythoffLower_values.2.2.2.2.1
  have hu4 : a₂ 4 = 10 := Digraph.wythoffUpper_values.2.2.2.2.1
  have hP0_6_10 : Digraph.wythoff.IsPPosition Digraph.wythoff_wellFounded_flip (6, 10) := by
    rw [isPPosition_wythoff_iff_mem_P₀, mem_P₀_iff]
    exact ⟨4, .inl (by rw [ha4, hu4])⟩
  have hM_6_10 : wythoffVarDigraph.IsMiserePPosition wythoffVar_wellFounded_flip (6, 10) :=
    (isPPosition_wythoff_iff_isMiserePPosition_wythoffVar (.inr (by omega))).mp hP0_6_10
  have hG_6_10 :
      wythoffVarDigraph.grundy wythoffVar_wellFounded_flip wythoffVar_isOutLocallyFinite (6, 10) =
        1 :=
    (grundy_wythoffVar_eq_one_iff_isPPosition_wythoff (.inr (by omega))).mpr hP0_6_10
  have hP4_6_10 : ((6, 10), 1) ∈ P₄ :=
    mem_P₄_iff.mpr (.inl ⟨rfl, mem_P₂_iff.mpr hM_6_10⟩)
  have hP3_6_10 : ((6, 10), 1) ∈ P₃ := by
    rw [P₃_eq_P₄]
    exact hP4_6_10
  have ha3 : a₁ 3 = 4 := Digraph.wythoffLower_values.2.2.2.1
  have hu3 : a₂ 3 = 7 := Digraph.wythoffUpper_values.2.2.2.1
  have hu1 : a₂ 1 = 2 := Digraph.wythoffUpper_values.2.1
  have hu2 : a₂ 2 = 5 := Digraph.wythoffUpper_values.2.2.1
  have hg3 : variantG 3 = 1 := by
    refine variantG_of_forall_ne fun m hm ↦ ?_
    have hu0 : a₂ 0 = 0 := Digraph.wythoffUpper_zero
    rcases lt_or_ge m 2 with hm_lt | hm_ge
    · interval_cases m <;> omega
    · have hmono : a₂ 2 ≤ a₂ m := Digraph.wythoffUpper_strictMono.monotone hm_ge
      omega
  have hb1_3 : b₁ 3 = 4 := by
    have := b₁_add_one 3
    rw [ha3, hg3] at this
    omega
  have hb2_3 : b₂ 3 = 8 := by
    rw [b₂_def, hu3, hg3]
  have hP1_4_8 : (4, 8) ∈ P₁ :=
    mem_P₁_iff.mpr (.inl ⟨3, by rw [hb1_3, hb2_3]⟩)
  have hG_4_8 :
      wythoffVarDigraph.grundy wythoffVar_wellFounded_flip wythoffVar_isOutLocallyFinite (4, 8) =
        0 :=
    grundy_wythoffVar_eq_zero_iff.mpr hP1_4_8
  have hnotP0_4_8 : ¬ Digraph.wythoff.IsPPosition Digraph.wythoff_wellFounded_flip (4, 8) := by
    intro hP0
    have hmem : (4, 8) ∈ P₀ ∩ P₁ := ⟨isPPosition_wythoff_iff_mem_P₀.mp hP0, hP1_4_8⟩
    rw [P₀_inter_P₁_eq_singleton_zero, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    omega
  have hnotM_4_8 : ¬ wythoffVarDigraph.IsMiserePPosition wythoffVar_wellFounded_flip (4, 8) :=
    fun hM ↦ hnotP0_4_8 ((isPPosition_wythoff_iff_isMiserePPosition_wythoffVar
      (.inr (by omega))).mpr hM)
  have hP4_4_8_0 : ((4, 8), 0) ∈ P₄ := mem_P₄_iff.mpr (.inr ⟨rfl, hP1_4_8⟩)
  have hP3_4_8_0 : ((4, 8), 0) ∈ P₃ := by
    rw [P₃_eq_P₄]
    exact hP4_4_8_0
  have hnotP3_4_8_1 : ((4, 8), 1) ∉ P₃ := by
    rw [P₃_eq_P₄, mem_P₄_iff]
    rintro (⟨_, h2⟩ | ⟨h0, _⟩)
    · exact hnotM_4_8 (mem_P₂_iff.mp h2)
    · omega
  exact ⟨.inr (by omega), hP0_6_10, hM_6_10, hG_6_10, hP3_6_10, hP4_6_10,
    .inr (by omega), hG_4_8, hnotP0_4_8, hnotM_4_8, hP3_4_8_0, hP4_4_8_0, hnotP3_4_8_1⟩

end Papers.arxiv_2510_11767
