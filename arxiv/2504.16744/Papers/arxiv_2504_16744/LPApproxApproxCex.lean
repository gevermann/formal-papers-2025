module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Max Ilsen,
   "Traffic-Oblivious Multi-Commodity Flow Network Design", arXiv:2504.16744,
   https://arxiv.org/abs/2504.16744, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2025.32. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16744.Defs
public import Papers.arxiv_2504_16744.LPApproxTools
public import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Network.Excess
import TauCeti.Combinatorics.Network.Flow

/-!
# Counterexample to Theorem 4 under Literal `(x, f)`-Space Basic Optimal LP Solutions

Constructs, for every `α ∈ (0, 1)`, a finite simple capacitated DAG `G`, a basic optimal
`(x, f)`-space LP solution `(x*, f*)` of LP (1), and a feasible MMCFS solution `O` such that
`max(1/α, 2) * |O| < |roundedEdges x*|`, refuting the literal `(x, f)`-space reading of
Theorem 4 (`th:mcfs_approx`, `main.tex:1172-1218`). See `LPApprox.lean` for both sharp repairs
and `LPApproxCounterexamples.lean` for the companion refutation of Lemma 1 and Corollary 4.

## Main results

- `Papers.arxiv_2504_16744.counterexample_lp_rounding_approx`: for every `α ∈ (0, 1)`, the
  rounded edge set of a literal `(x, f)`-space basic optimal solution can strictly exceed
  `max(1/α, 2) * |O|` for a feasible integral MMCFS solution `O`.
-/

public section

namespace Papers.arxiv_2504_16744

open scoped BigOperators
open TauCeti

/-- Vertex type for Counterexample 2 (`4k + 3` vertices): `w_i, s_i, u, u', v, t_j, z_j`. -/
inductive Cex2Vertex (k : ℕ) : Type
  /-- Outer source `w_i` (`i : Fin k`). -/
  | w (i : Fin k)
  /-- Inner source `s_i` (`i : Fin k`). -/
  | s (i : Fin k)
  /-- Hub entry `u`. -/
  | u
  /-- Bypass midpoint `u'`. -/
  | u'
  /-- Hub exit `v`. -/
  | v
  /-- Inner sink `t_j` (`j : Fin k`). -/
  | t (j : Fin k)
  /-- Outer sink `z_j` (`j : Fin k`). -/
  | z (j : Fin k)
  deriving DecidableEq

/-- Equivalence giving `Fintype (Cex2Vertex k)`. -/
@[expose] def cex2VertexEquiv (k : ℕ) :
    Cex2Vertex k ≃ (Fin k ⊕ Fin k) ⊕ ((Fin k ⊕ Fin k) ⊕ Fin 3) where
  toFun
    | .w i => Sum.inl (Sum.inl i)
    | .s i => Sum.inl (Sum.inr i)
    | .t j => Sum.inr (Sum.inl (Sum.inl j))
    | .z j => Sum.inr (Sum.inl (Sum.inr j))
    | .u => Sum.inr (Sum.inr 0)
    | .u' => Sum.inr (Sum.inr 1)
    | .v => Sum.inr (Sum.inr 2)
  invFun
    | Sum.inl (Sum.inl i) => .w i
    | Sum.inl (Sum.inr i) => .s i
    | Sum.inr (Sum.inl (Sum.inl j)) => .t j
    | Sum.inr (Sum.inl (Sum.inr j)) => .z j
    | Sum.inr (Sum.inr ⟨0, _⟩) => .u
    | Sum.inr (Sum.inr ⟨1, _⟩) => .u'
    | Sum.inr (Sum.inr ⟨2, _⟩) => .v
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (i | i) | ((j | j) | c)
    · rfl
    · rfl
    · rfl
    · rfl
    · fin_cases c <;> rfl

private local instance instFintypeCex2Vertex (k : ℕ) : Fintype (Cex2Vertex k) :=
  Fintype.ofEquiv _ (cex2VertexEquiv k).symm

private abbrev cex2Adj (k : ℕ) : Cex2Vertex k → Cex2Vertex k → Prop
  | .w i, .s i' => i = i'
  | .s _, .u => True
  | .u, .v => True
  | .u, .u' => True
  | .u', .v => True
  | .v, .t _ => True
  | .t j, .z j' => j = j'
  | .s _, .t _ => True
  | .w _, .z _ => True
  | _, _ => False

private def cex2Layer {k : ℕ} : Cex2Vertex k → ℕ
  | .w _ => 0
  | .s _ => 1
  | .u => 2
  | .u' => 3
  | .v => 4
  | .t _ => 5
  | .z _ => 6

private theorem cex2Layer_lt_of_adj {k : ℕ} {a b : Cex2Vertex k} (h : cex2Adj k a b) :
    cex2Layer a < cex2Layer b := by
  cases a <;> cases b <;> simp [cex2Adj, cex2Layer] at h ⊢

private abbrev cex2Hom (k : ℕ) (a b : Cex2Vertex k) : Type := PLift (cex2Adj k a b)

private def cex2PathSt (k : ℕ) (i j : Fin k) :
    ArrowWalk (cex2Hom k) (.s i) (.t j) :=
  (((ArrowWalk.nil (Cex2Vertex.s i)).cons (⟨trivial⟩ : cex2Hom k (.s i) .u)).cons
    (⟨trivial⟩ : cex2Hom k .u .v)).cons (⟨trivial⟩ : cex2Hom k .v (.t j))

private def cex2PathWz (k : ℕ) (i j : Fin k) :
    ArrowWalk (cex2Hom k) (.w i) (.z j) :=
  (((ArrowWalk.nil (Cex2Vertex.w i)).cons (⟨rfl⟩ : cex2Hom k (.w i) (.s i))).cons
    (⟨trivial⟩ : cex2Hom k (.s i) (.t j))).cons (⟨rfl⟩ : cex2Hom k (.t j) (.z j))

private def cex2PathWzO (k : ℕ) (i j : Fin k) :
    ArrowWalk (cex2Hom k) (.w i) (.z j) :=
  ((((((ArrowWalk.nil (Cex2Vertex.w i)).cons (⟨rfl⟩ : cex2Hom k (.w i) (.s i))).cons
    (⟨trivial⟩ : cex2Hom k (.s i) .u)).cons (⟨trivial⟩ : cex2Hom k .u .u')).cons
    (⟨trivial⟩ : cex2Hom k .u' .v)).cons (⟨trivial⟩ : cex2Hom k .v (.t j))).cons
    (⟨rfl⟩ : cex2Hom k (.t j) (.z j))

private def cex2PathAll (k : ℕ) :
    ∀ {a b : Cex2Vertex k} (_ : cex2Hom k a b), ArrowWalk (cex2Hom k) a b
  | .s i, .t j, _ => cex2PathSt k i j
  | .w i, .z j, _ => cex2PathWz k i j
  | a, _, h => (ArrowWalk.nil a).cons h

private def cex2PathO (k : ℕ) :
    ∀ {a b : Cex2Vertex k} (_ : cex2Hom k a b), ArrowWalk (cex2Hom k) a b
  | .s i, .t j, _ => cex2PathSt k i j
  | .w i, .z j, _ => cex2PathWzO k i j
  | a, _, h => (ArrowWalk.nil a).cons h

private abbrev cex2Graph {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k : ℕ) {Ca M ε : K} (hCa : 0 < Ca) (hM : 0 < M) (hε : 0 < ε) :
    CapacitatedDigraph.{_, 0, 0} K (Cex2Vertex k) where
  Hom := cex2Hom k
  loopless a := ⟨fun e ↦ lt_irrefl (cex2Layer a) (cex2Layer_lt_of_adj e.down)⟩
  cap {a b} _ :=
    match a, b with
    | .u, .v => Ca
    | .u, .u' => 1
    | .u', .v => 1
    | .w _, .s _ => M
    | .s _, .u => M
    | .v, .t _ => M
    | .t _, .z _ => M
    | .s _, .t _ => 1
    | .w _, .z _ => ε
    | _, _ => 1
  cap_pos {a b} _ := by cases a <;> cases b <;> dsimp only <;> positivity

private noncomputable local instance instFintypeCex2Hom {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (k : ℕ) {Ca M ε : K} (hCa : 0 < Ca) (hM : 0 < M) (hε : 0 < ε)
    (a b : Cex2Vertex k) : Fintype ((cex2Graph k hCa hM hε).Hom a b) := by
  classical
  dsimp only [cex2Graph, cex2Hom]
  by_cases h : cex2Adj k a b
  · exact Fintype.ofEquiv Unit ⟨fun _ ↦ ⟨h⟩, fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact ⟨∅, fun e ↦ absurd e.down h⟩

private theorem cex2_isSimple {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k : ℕ) {Ca M ε : K} (hCa : 0 < Ca) (hM : 0 < M) (hε : 0 < ε) :
    (cex2Graph k hCa hM hε).IsSimple :=
  fun _ _ ↦ ⟨fun e₁ e₂ ↦ by cases e₁; cases e₂; rfl⟩

private theorem cex2_isDAG {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k : ℕ) {Ca M ε : K} (hCa : 0 < Ca) (hM : 0 < M) (hε : 0 < ε) :
    (cex2Graph k hCa hM hε).IsDAG := fun _ ha ↦ by
  have hlt : ∀ {x y : Cex2Vertex k}, (cex2Graph k hCa hM hε).StrictReachableIn Set.univ x y →
      cex2Layer x < cex2Layer y := by
    intro x y hxy
    induction hxy with
    | single h => rcases h with ⟨e, -⟩; exact cex2Layer_lt_of_adj e.down
    | tail _ h ih => rcases h with ⟨e, -⟩; exact lt_trans ih (cex2Layer_lt_of_adj e.down)
  exact lt_irrefl _ (hlt ha)

private theorem cex2_edge_ext {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {k : ℕ} {Ca M ε : K} {hCa : 0 < Ca} {hM : 0 < M} {hε : 0 < ε}
    {a b : Cex2Vertex k} (h₁ h₂ : (cex2Graph k hCa hM hε).Hom a b) :
    (⟨a, b, h₁⟩ : (cex2Graph k hCa hM hε).Edge) = ⟨a, b, h₂⟩ :=
  congrArg (fun x ↦ (⟨a, b, x⟩ : (cex2Graph k hCa hM hε).Edge))
    ((cex2_isSimple k hCa hM hε a b).elim h₁ h₂)

private def cex2UV {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {k : ℕ} {Ca M ε : K} {hCa : 0 < Ca} {hM : 0 < M} {hε : 0 < ε} :
    (cex2Graph k hCa hM hε).Edge := ⟨.u, .v, ⟨trivial⟩⟩

private def cex2UU' {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {k : ℕ} {Ca M ε : K} {hCa : 0 < Ca} {hM : 0 < M} {hε : 0 < ε} :
    (cex2Graph k hCa hM hε).Edge := ⟨.u, .u', ⟨trivial⟩⟩

private def cex2U'V {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {k : ℕ} {Ca M ε : K} {hCa : 0 < Ca} {hM : 0 < M} {hε : 0 < ε} :
    (cex2Graph k hCa hM hε).Edge := ⟨.u', .v, ⟨trivial⟩⟩

private def cex2WS {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {k : ℕ} {Ca M ε : K} {hCa : 0 < Ca} {hM : 0 < M} {hε : 0 < ε} (i : Fin k) :
    (cex2Graph k hCa hM hε).Edge := ⟨.w i, .s i, ⟨rfl⟩⟩

private def cex2SU {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {k : ℕ} {Ca M ε : K} {hCa : 0 < Ca} {hM : 0 < M} {hε : 0 < ε} (i : Fin k) :
    (cex2Graph k hCa hM hε).Edge := ⟨.s i, .u, ⟨trivial⟩⟩

private def cex2VT {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {k : ℕ} {Ca M ε : K} {hCa : 0 < Ca} {hM : 0 < M} {hε : 0 < ε} (j : Fin k) :
    (cex2Graph k hCa hM hε).Edge := ⟨.v, .t j, ⟨trivial⟩⟩

private def cex2TZ {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {k : ℕ} {Ca M ε : K} {hCa : 0 < Ca} {hM : 0 < M} {hε : 0 < ε} (j : Fin k) :
    (cex2Graph k hCa hM hε).Edge := ⟨.t j, .z j, ⟨rfl⟩⟩

private def cex2ST {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {k : ℕ} {Ca M ε : K} {hCa : 0 < Ca} {hM : 0 < M} {hε : 0 < ε} (i j : Fin k) :
    (cex2Graph k hCa hM hε).Edge := ⟨.s i, .t j, ⟨trivial⟩⟩

private def cex2WZ {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {k : ℕ} {Ca M ε : K} {hCa : 0 < Ca} {hM : 0 < M} {hε : 0 < ε} (i j : Fin k) :
    (cex2Graph k hCa hM hε).Edge := ⟨.w i, .z j, ⟨trivial⟩⟩

private noncomputable def cex2O {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k : ℕ) {Ca M ε : K} (hCa : 0 < Ca) (hM : 0 < M) (hε : 0 < ε) :
    Finset (cex2Graph k hCa hM hε).Edge :=
  (Finset.univ.image fun i : Fin k ↦ (cex2WS i : (cex2Graph k hCa hM hε).Edge)) ∪
  (Finset.univ.image fun i : Fin k ↦ (cex2SU i : (cex2Graph k hCa hM hε).Edge)) ∪
  {cex2UV, cex2UU', cex2U'V} ∪
  (Finset.univ.image fun j : Fin k ↦ (cex2VT j : (cex2Graph k hCa hM hε).Edge)) ∪
  (Finset.univ.image fun j : Fin k ↦ (cex2TZ j : (cex2Graph k hCa hM hε).Edge))

private noncomputable def cex2Est {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k : ℕ) {Ca M ε : K} (hCa : 0 < Ca) (hM : 0 < M) (hε : 0 < ε) :
    Finset (cex2Graph k hCa hM hε).Edge :=
  Finset.univ.image fun p : Fin k × Fin k ↦ (cex2ST p.1 p.2 : (cex2Graph k hCa hM hε).Edge)

private noncomputable def cex2Ewz {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k : ℕ) {Ca M ε : K} (hCa : 0 < Ca) (hM : 0 < M) (hε : 0 < ε) :
    Finset (cex2Graph k hCa hM hε).Edge :=
  Finset.univ.image fun p : Fin k × Fin k ↦ (cex2WZ p.1 p.2 : (cex2Graph k hCa hM hε).Edge)

private theorem cex2ST_injective {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k : ℕ) {Ca M ε : K} (hCa : 0 < Ca) (hM : 0 < M) (hε : 0 < ε) :
    Function.Injective (fun p : Fin k × Fin k ↦
      (cex2ST p.1 p.2 : (cex2Graph k hCa hM hε).Edge)) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h1 := congrArg (fun z : (cex2Graph k hCa hM hε).Edge ↦ z.1) h
  have h2 := congrArg (fun z : (cex2Graph k hCa hM hε).Edge ↦ z.2.1) h
  simp only [cex2ST, Cex2Vertex.s.injEq, Cex2Vertex.t.injEq] at h1 h2
  exact Prod.ext h1 h2

private theorem cex2_O_mem_and_sum {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k : ℕ) {Ca M ε : K} (hCa_pos : 0 < Ca) (hM_pos : 0 < M) (hε_pos : 0 < ε) :
    let G := cex2Graph k hCa_pos hM_pos hε_pos
    let O := cex2O k hCa_pos hM_pos hε_pos
    let Est := cex2Est k hCa_pos hM_pos hε_pos
    let Ewz := cex2Ewz k hCa_pos hM_pos hε_pos
    (∀ e : G.Edge, e ∈ O ↔ e ∉ Est ∧ e ∉ Ewz) ∧
    (∀ g : G.Edge → K, ∑ c : G.Edge, g c =
      (∑ c ∈ O, g c) + (∑ i : Fin k, ∑ j : Fin k, g (cex2ST i j)) +
        (∑ i : Fin k, ∑ j : Fin k, g (cex2WZ i j))) ∧
    (O.card : K) ≤ 4 * (k : K) + 3 := by
  let G := cex2Graph k hCa_pos hM_pos hε_pos
  have hEdge_ext : ∀ {a b : Cex2Vertex k} (h₁ h₂ : G.Hom a b),
      (⟨a, b, h₁⟩ : G.Edge) = ⟨a, b, h₂⟩ := fun h₁ h₂ ↦ cex2_edge_ext h₁ h₂
  let O := cex2O k hCa_pos hM_pos hε_pos
  let Est := cex2Est k hCa_pos hM_pos hε_pos
  let Ewz := cex2Ewz k hCa_pos hM_pos hε_pos
  have hinj_st : Function.Injective (fun p : Fin k × Fin k ↦ (cex2ST p.1 p.2 : G.Edge)) :=
    cex2ST_injective k hCa_pos hM_pos hε_pos
  have hinj_wz : Function.Injective (fun p : Fin k × Fin k ↦ (cex2WZ p.1 p.2 : G.Edge)) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have h1 := congrArg (fun z : G.Edge ↦ z.1) h
    have h2 := congrArg (fun z : G.Edge ↦ z.2.1) h
    simp only [cex2WZ, Cex2Vertex.w.injEq, Cex2Vertex.z.injEq] at h1 h2
    exact Prod.ext h1 h2
  have hO_ws : ∀ i, cex2WS i ∈ O := fun i ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
  have hO_su : ∀ i, cex2SU i ∈ O := fun i ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
  have hO_uv : cex2UV ∈ O :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_insert_self _ _)))
  have hO_uu' : cex2UU' ∈ O :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
  have hO_u'v : cex2U'V ∈ O :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
  have hO_vt : ∀ j, cex2VT j ∈ O := fun j ↦
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hO_tz : ∀ j, cex2TZ j ∈ O := fun j ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hmem_O : ∀ e : G.Edge, e ∈ O ↔ e ∉ Est ∧ e ∉ Ewz := by
    have hnot_Est : ∀ {e : G.Edge}, (∀ i j, (e.1, e.2.1) ≠ (.s i, .t j)) → e ∉ Est := by
      intro e h hm
      rcases Finset.mem_image.1 hm with ⟨⟨i, j⟩, -, heq⟩
      exact h i j (congrArg (fun z : G.Edge ↦ (z.1, z.2.1)) heq.symm)
    have hnot_Ewz : ∀ {e : G.Edge}, (∀ i j, (e.1, e.2.1) ≠ (.w i, .z j)) → e ∉ Ewz := by
      intro e h hm
      rcases Finset.mem_image.1 hm with ⟨⟨i, j⟩, -, heq⟩
      exact h i j (congrArg (fun z : G.Edge ↦ (z.1, z.2.1)) heq.symm)
    have hnot_O : ∀ {e : G.Edge},
        (∀ i, (e.1, e.2.1) ≠ (.w i, .s i)) → (∀ i, (e.1, e.2.1) ≠ (.s i, .u)) →
        (e.1, e.2.1) ≠ (.u, .v) → (e.1, e.2.1) ≠ (.u, .u') → (e.1, e.2.1) ≠ (.u', .v) →
        (∀ j, (e.1, e.2.1) ≠ (.v, .t j)) → (∀ j, (e.1, e.2.1) ≠ (.t j, .z j)) → e ∉ O := by
      intro e h1 h2 h3 h4 h5 h6 h7 hm
      simp only [O, cex2O, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_univ, true_and] at hm
      rcases hm with (((⟨i, heq⟩ | ⟨i, heq⟩) | (heq | heq | heq)) | ⟨j, heq⟩) | ⟨j, heq⟩
      · exact h1 i (congrArg (fun z : G.Edge ↦ (z.1, z.2.1)) heq.symm)
      · exact h2 i (congrArg (fun z : G.Edge ↦ (z.1, z.2.1)) heq.symm)
      · exact h3 (congrArg (fun z : G.Edge ↦ (z.1, z.2.1)) heq)
      · exact h4 (congrArg (fun z : G.Edge ↦ (z.1, z.2.1)) heq)
      · exact h5 (congrArg (fun z : G.Edge ↦ (z.1, z.2.1)) heq)
      · exact h6 j (congrArg (fun z : G.Edge ↦ (z.1, z.2.1)) heq.symm)
      · exact h7 j (congrArg (fun z : G.Edge ↦ (z.1, z.2.1)) heq.symm)
    rintro ⟨a, b, ⟨hadj⟩⟩
    match a, b, hadj with
    | .w i, .s _, rfl =>
      exact iff_of_true (hO_ws i)
        ⟨hnot_Est (fun _ _ h ↦ by simp at h), hnot_Ewz (fun _ _ h ↦ by simp at h)⟩
    | .w i, .z j, _ =>
      exact iff_of_false (hnot_O (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h)
          (by simp) (by simp) (by simp) (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h))
        (fun h ↦ h.2 (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩))
    | .s i, .u, _ =>
      exact iff_of_true (hO_su i)
        ⟨hnot_Est (fun _ _ h ↦ by simp at h), hnot_Ewz (fun _ _ h ↦ by simp at h)⟩
    | .s i, .t j, _ =>
      exact iff_of_false (hnot_O (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h)
          (by simp) (by simp) (by simp) (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h))
        (fun h ↦ h.1 (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩))
    | .u, .u', _ =>
      exact iff_of_true hO_uu'
        ⟨hnot_Est (fun _ _ h ↦ by simp at h), hnot_Ewz (fun _ _ h ↦ by simp at h)⟩
    | .u, .v, _ =>
      exact iff_of_true hO_uv
        ⟨hnot_Est (fun _ _ h ↦ by simp at h), hnot_Ewz (fun _ _ h ↦ by simp at h)⟩
    | .u', .v, _ =>
      exact iff_of_true hO_u'v
        ⟨hnot_Est (fun _ _ h ↦ by simp at h), hnot_Ewz (fun _ _ h ↦ by simp at h)⟩
    | .v, .t j, _ =>
      exact iff_of_true (hO_vt j)
        ⟨hnot_Est (fun _ _ h ↦ by simp at h), hnot_Ewz (fun _ _ h ↦ by simp at h)⟩
    | .t j, .z _, rfl =>
      exact iff_of_true (hO_tz j)
        ⟨hnot_Est (fun _ _ h ↦ by simp at h), hnot_Ewz (fun _ _ h ↦ by simp at h)⟩
  have hsum_3 : ∀ g : G.Edge → K,
      ∑ c : G.Edge, g c =
        (∑ c ∈ O, g c) + (∑ i : Fin k, ∑ j : Fin k, g (cex2ST i j)) +
          (∑ i : Fin k, ∑ j : Fin k, g (cex2WZ i j)) := by
    intro g
    have hdisj_st_wz : Disjoint Est Ewz := Finset.disjoint_left.2 fun e h1 h2 ↦ by
      rcases Finset.mem_image.1 h1 with ⟨⟨i, j⟩, -, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨⟨i', j'⟩, -, hEq⟩
      have := congrArg (fun z : G.Edge ↦ z.1) hEq; simp [cex2ST, cex2WZ] at this
    have hdisj_O : Disjoint O (Est ∪ Ewz) := Finset.disjoint_left.2 fun e hO hU ↦ by
      rcases Finset.mem_union.1 hU with h1 | h2
      · exact ((hmem_O e).1 hO).1 h1
      · exact ((hmem_O e).1 hO).2 h2
    have huniv : (Finset.univ : Finset G.Edge) = O ∪ (Est ∪ Ewz) := by
      ext e; simp only [Finset.mem_univ, Finset.mem_union, true_iff, hmem_O]; tauto
    rw [huniv, Finset.sum_union hdisj_O, Finset.sum_union hdisj_st_wz, ← add_assoc]
    have hst : ∑ c ∈ Est, g c = ∑ i : Fin k, ∑ j : Fin k, g (cex2ST i j) := by
      dsimp only [Est, cex2Est]
      rw [Finset.sum_image (fun x _ y _ h ↦ hinj_st h), Fintype.sum_prod_type]
    have hwz : ∑ c ∈ Ewz, g c = ∑ i : Fin k, ∑ j : Fin k, g (cex2WZ i j) := by
      dsimp only [Ewz, cex2Ewz]
      rw [Finset.sum_image (fun x _ y _ h ↦ hinj_wz h), Fintype.sum_prod_type]
    rw [hst, hwz]
  have hO_card : (O.card : K) ≤ 4 * (k : K) + 3 := by
    have hnat : O.card ≤ 4 * k + 3 := by
      have h1 : (Finset.univ.image (cex2WS : Fin k → G.Edge)).card ≤ k :=
        Finset.card_image_le.trans (by simp)
      have h2 : (Finset.univ.image (cex2SU : Fin k → G.Edge)).card ≤ k :=
        Finset.card_image_le.trans (by simp)
      have h3 : ({cex2UV, cex2UU', cex2U'V} : Finset G.Edge).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))
      have h4 : (Finset.univ.image (cex2VT : Fin k → G.Edge)).card ≤ k :=
        Finset.card_image_le.trans (by simp)
      have h5 : (Finset.univ.image (cex2TZ : Fin k → G.Edge)).card ≤ k :=
        Finset.card_image_le.trans (by simp)
      have hu1 := Finset.card_union_le
        (((Finset.univ.image (cex2WS : Fin k → G.Edge)) ∪
          (Finset.univ.image (cex2SU : Fin k → G.Edge)) ∪ {cex2UV, cex2UU', cex2U'V}) ∪
          (Finset.univ.image (cex2VT : Fin k → G.Edge)))
          (Finset.univ.image (cex2TZ : Fin k → G.Edge))
      have hu2 := Finset.card_union_le
        ((Finset.univ.image (cex2WS : Fin k → G.Edge)) ∪
          (Finset.univ.image (cex2SU : Fin k → G.Edge)) ∪ {cex2UV, cex2UU', cex2U'V})
        (Finset.univ.image (cex2VT : Fin k → G.Edge))
      have hu3 := Finset.card_union_le
        ((Finset.univ.image (cex2WS : Fin k → G.Edge)) ∪
          (Finset.univ.image (cex2SU : Fin k → G.Edge))) {cex2UV, cex2UU', cex2U'V}
      have hu4 := Finset.card_union_le
        (Finset.univ.image (cex2WS : Fin k → G.Edge))
        (Finset.univ.image (cex2SU : Fin k → G.Edge))
      change (((Finset.univ.image (cex2WS : Fin k → G.Edge)) ∪
          (Finset.univ.image (cex2SU : Fin k → G.Edge)) ∪ {cex2UV, cex2UU', cex2U'V}) ∪
        (Finset.univ.image (cex2VT : Fin k → G.Edge)) ∪
        (Finset.univ.image (cex2TZ : Fin k → G.Edge))).card ≤ 4 * k + 3
      omega
    exact_mod_cast hnat
  exact ⟨hmem_O, hsum_3, hO_card⟩

/-- Feasibility of the integral solution `cex2O` in `cex2Graph`. -/
private theorem cex2_O_feasible {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : K} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} {Ca M ε : K}
    (hCa_pos : 0 < Ca) (hM_pos : 0 < M) (hε_pos : 0 < ε)
    (hCa_def : Ca = α * ((k : K) * (k : K)) / (1 - α))
    (hCa_gt25 : (25 : K) < Ca) (hM_ge10 : (10 : K) ≤ M)
    (h2kα_lt : 2 * (k : K) * α < (1 - α) * M)
    (hk2ε : α * ((k : K) * (k : K)) * ε = α * (1 - α) / 4) :
    (cex2Graph k hCa_pos hM_pos hε_pos).IsMMCFSFeasible hα0.le
      (cex2O k hCa_pos hM_pos hε_pos : Set (cex2Graph k hCa_pos hM_pos hε_pos).Edge) := by
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  let G := cex2Graph k hCa_pos hM_pos hε_pos
  have hdag : G.IsDAG := cex2_isDAG k hCa_pos hM_pos hε_pos
  have hEdge_ext : ∀ {a b : Cex2Vertex k} (h₁ h₂ : G.Hom a b),
      (⟨a, b, h₁⟩ : G.Edge) = ⟨a, b, h₂⟩ := fun h₁ h₂ ↦ cex2_edge_ext h₁ h₂
  let O := cex2O k hCa_pos hM_pos hε_pos
  obtain ⟨hmem_O, hsum_3, _⟩ := cex2_O_mem_and_sum k hCa_pos hM_pos hε_pos
  have hO_ws : ∀ i, cex2WS i ∈ O := fun i ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
  have hO_su : ∀ i, cex2SU i ∈ O := fun i ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
  have hO_uv : cex2UV ∈ O :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_insert_self _ _)))
  have hO_uu' : cex2UU' ∈ O :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
  have hO_u'v : cex2U'V ∈ O :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
  have hO_vt : ∀ j, cex2VT j ∈ O := fun j ↦
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hO_tz : ∀ j, cex2TZ j ∈ O := fun j ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  rw [G.isMMCFSFeasible_iff_isEdgeRoutableIn hα0.le (O : Set G.Edge)]
  let P_O (c : G.Edge) : ArrowWalk G.Hom c.1 c.2.1 := cex2PathO k c.2.2
  let fO : G.Edge → G.Edge → K := fun c ↦
    G.ofAssignment (walkAssignment (P_O c) (α * G.ecap c))
  have hfO_apply : ∀ c a : G.Edge,
      fO c a = if a ∈ (P_O c).arrows then α * G.ecap c else 0 := by
    intro c a; dsimp only [fO]; rw [CapacitatedDigraph.ofAssignment_apply]
    by_cases ha : a ∈ (P_O c).arrows
    · rw [walkAssignment_eq_of_mem (G.isPath_of_isDAG hdag _).nodup_arrows _ ha]; simp [ha]
    · rw [walkAssignment_eq_zero_of_notMem _ _ ha]; simp [ha]
  have hPO_sub_O : ∀ c : G.Edge, ∀ a ∈ (P_O c).arrows, a ∈ O := by
    rintro ⟨a', b', ⟨hadj⟩⟩ a ha
    match a', b', hadj with
    | .w i, .s _, rfl =>
      simp only [P_O, cex2PathO, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
        List.mem_singleton] at ha
      subst ha; exact hO_ws i
    | .w i, .z j, _ =>
      simp only [P_O, cex2PathO, cex2PathWzO, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
        List.nil_append, List.mem_append, List.mem_singleton] at ha
      rcases ha with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
      exacts [hO_ws i, hO_su i, hO_uu', hO_u'v, hO_vt j, hO_tz j]
    | .s i, .u, _ =>
      simp only [P_O, cex2PathO, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
        List.mem_singleton] at ha
      subst ha; exact hO_su i
    | .s i, .t j, _ =>
      simp only [P_O, cex2PathO, cex2PathSt, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
        List.nil_append, List.mem_append, List.mem_singleton] at ha
      rcases ha with ((rfl | rfl) | rfl)
      exacts [hO_su i, hO_uv, hO_vt j]
    | .u, .u', _ =>
      simp only [P_O, cex2PathO, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
        List.mem_singleton] at ha
      subst ha; exact hO_uu'
    | .u, .v, _ =>
      simp only [P_O, cex2PathO, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
        List.mem_singleton] at ha
      subst ha; exact hO_uv
    | .u', .v, _ =>
      simp only [P_O, cex2PathO, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
        List.mem_singleton] at ha
      subst ha; exact hO_u'v
    | .v, .t j, _ =>
      simp only [P_O, cex2PathO, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
        List.mem_singleton] at ha
      subst ha; exact hO_vt j
    | .t j, .z _, rfl =>
      simp only [P_O, cex2PathO, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
        List.mem_singleton] at ha
      subst ha; exact hO_tz j
  have hsum_O_fO : ∀ a : G.Edge, ∑ c ∈ O, fO c a = if a ∈ O then α * G.ecap a else 0 := by
    intro a
    have hterm : ∀ c ∈ O, fO c a = if c = a then α * G.ecap a else 0 := by
      intro c hcO; rw [hfO_apply]
      have hdir : (P_O c).arrows = [c] := by
        rcases c with ⟨a', b', ⟨hadj⟩⟩
        have hnot := (hmem_O ⟨a', b', ⟨hadj⟩⟩).1 hcO
        match a', b', hadj with
        | .w i, .z j, _ =>
          exact absurd (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩) hnot.2
        | .s i, .t j, _ =>
          exact absurd (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩) hnot.1
        | .w _, .s _, rfl | .s _, .u, _ | .u, .u', _ | .u, .v, _ | .u', .v, _ | .v, .t _, _
        | .t _, .z _, rfl =>
          simp only [P_O, cex2PathO, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append]
      simp only [hdir, List.mem_singleton]
      by_cases hca : c = a
      · subst hca; simp
      · simp [hca, Ne.symm hca]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hsum_st_fO : ∀ a : G.Edge,
      ∑ i : Fin k, ∑ j : Fin k, fO (cex2ST i j) a =
        if a = cex2UV then α * ((k : K) * (k : K))
        else if (∃ i, a = cex2SU i) ∨ (∃ j, a = cex2VT j) then (k : K) * α
        else 0 := by
    intro a
    have hterm : ∀ i j : Fin k,
        fO (cex2ST i j) a = if a = cex2SU i ∨ a = cex2UV ∨ a = cex2VT j then α else 0 := by
      intro i j
      rw [hfO_apply]
      have hc : G.ecap (cex2ST i j) = 1 := rfl
      have harr : (P_O (cex2ST i j)).arrows = [cex2SU i, cex2UV, cex2VT j] := by
        dsimp only [P_O, cex2ST, cex2PathO, cex2PathSt]
        simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.cons_append]
        rfl
      rw [hc, mul_one]; simp only [harr, List.mem_cons, List.not_mem_nil, or_false]
    simp_rw [hterm]
    by_cases huv : a = cex2UV
    · subst huv; simp [Finset.sum_const, nsmul_eq_mul]; ring
    · simp only [huv, ↓reduceIte, false_or]
      by_cases hsu : ∃ i, a = cex2SU i
      · rcases hsu with ⟨i₀, rfl⟩
        have hnot_vt : ∀ j, cex2SU i₀ ≠ cex2VT j := fun j h ↦ by
          have := congrArg (fun z : G.Edge ↦ z.1) h; simp [cex2SU, cex2VT] at this
        have hiff : ∀ i, cex2SU i₀ = cex2SU i ↔ i = i₀ := fun i ↦
          ⟨fun h ↦ by
            have := congrArg (fun z : G.Edge ↦ z.1) h; simp [cex2SU] at this; exact this.symm,
           fun h ↦ by subst h; rfl⟩
        simp only [hnot_vt, or_false, hiff, exists_apply_eq_apply, true_or, ↓reduceIte]
        simp [Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
      · by_cases hvt : ∃ j, a = cex2VT j
        · rcases hvt with ⟨j₀, rfl⟩
          have hnot_su : ∀ i, cex2VT j₀ ≠ cex2SU i := fun i h ↦ by
            have := congrArg (fun z : G.Edge ↦ z.1) h; simp [cex2VT, cex2SU] at this
          have hiff : ∀ j, cex2VT j₀ = cex2VT j ↔ j = j₀ := fun j ↦
            ⟨fun h ↦ by
              have := congrArg (fun z : G.Edge ↦ z.2.1) h; simp [cex2VT] at this; exact this.symm,
             fun h ↦ by subst h; rfl⟩
          simp only [hnot_su, false_or, hiff, exists_apply_eq_apply, or_true, ↓reduceIte]
          simp [Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
        · push Not at hsu hvt; simp [hsu, hvt]
  refine ⟨fO,
    fun c a ↦ walkAssignment_nonneg (P_O c) (mul_nonneg hα0.le (G.ecap_pos c).le) a.1 a.2.1 a.2.2,
    fun c ↦ G.flowConserves_walkAssignment (P_O c) (α * G.ecap c),
    fun a ↦ ?_,
    fun a ha c ↦ by
      have hnot : a ∉ (P_O c).arrows := fun hm ↦ ha (Finset.mem_coe.2 (hPO_sub_O c a hm))
      rw [hfO_apply]; simp only [hnot, ↓reduceIte]⟩
  rw [hsum_3 (fun c ↦ fO c a), hsum_O_fO a, hsum_st_fO a]
  have hwz_O_le : ∑ i : Fin k, ∑ j : Fin k, fO (cex2WZ i j) a ≤
      if a = cex2UV ∨ a ∉ O then 0 else α * (1 - α) / 4 := by
    split_ifs with hcond
    · refine le_of_eq (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
      rw [hfO_apply]
      rcases hcond with rfl | hnotO
      · have hnot : cex2UV ∉ (P_O (cex2WZ i j)).arrows := by
          intro hm
          simp only [P_O, cex2WZ, cex2PathO, cex2PathWzO, ArrowWalk.arrows_cons,
            ArrowWalk.arrows_nil, List.nil_append, List.mem_append, List.mem_singleton] at hm
          rcases hm with (((((h | h) | h) | h) | h) | h)
          · have := congrArg Sigma.fst h; simp [cex2UV] at this
          · have := congrArg Sigma.fst h; simp [cex2UV] at this
          · have := congrArg (fun z : G.Edge ↦ z.2.1) h; simp [cex2UV] at this
          · have := congrArg Sigma.fst h; simp [cex2UV] at this
          · have := congrArg Sigma.fst h; simp [cex2UV] at this
          · have := congrArg Sigma.fst h; simp [cex2UV] at this
        simp only [hnot, ↓reduceIte]
      · have hnot : a ∉ (P_O (cex2WZ i j)).arrows := fun hm ↦ hnotO (hPO_sub_O (cex2WZ i j) a hm)
        simp only [hnot, ↓reduceIte]
    · calc ∑ i : Fin k, ∑ j : Fin k, fO (cex2WZ i j) a
          ≤ ∑ _i : Fin k, ∑ _j : Fin k, α * ε := Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ by
              rw [hfO_apply]; change (if _ then α * ε else 0) ≤ _
              split_ifs
              · exact le_rfl
              · exact mul_nonneg hα0.le hε_pos.le
        _ = α * ((k : K) * (k : K)) * ε := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ = α * (1 - α) / 4 := hk2ε
  by_cases haO : a ∈ O
  · by_cases huv : a = cex2UV
    · subst huv
      simp only [haO, true_or, ↓reduceIte] at hwz_O_le ⊢
      have hcap : G.ecap cex2UV = Ca := rfl
      rw [hcap]
      have h1 : α * Ca + α * ((k : K) * (k : K)) = Ca := by
        rw [hCa_def]; field_simp [h1α.ne']; ring
      linarith
    · simp only [haO, huv, not_true_eq_false, or_self, ↓reduceIte] at hwz_O_le ⊢
      by_cases hmv : (∃ i, a = cex2SU i) ∨ (∃ j, a = cex2VT j)
      · simp only [hmv, ↓reduceIte]
        have hcap : G.ecap a = M := by rcases hmv with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rfl
        rw [hcap]; nlinarith
      · simp only [hmv, ↓reduceIte, add_zero]
        have hcap_ge1 : (1 : K) ≤ G.ecap a := by
          rcases a with ⟨a', b', ⟨hadj⟩⟩
          match a', b', hadj with
          | .w i, .z j, _ =>
            exact absurd (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
              ((hmem_O _).1 haO).2
          | .s i, .t j, _ =>
            exact absurd (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
              ((hmem_O _).1 haO).1
          | .w _, .s _, rfl | .s _, .u, _ | .v, .t _, _ | .t _, .z _, rfl =>
            change (1 : K) ≤ M; linarith
          | .u, .v, _ => change (1 : K) ≤ Ca; linarith
          | .u, .u', _ | .u', .v, _ => exact le_rfl
        nlinarith
  · have hnot_uv : a ≠ cex2UV := fun h ↦ haO (h ▸ hO_uv)
    have hnot_su : ¬ ∃ i, a = cex2SU i := fun ⟨i, h⟩ ↦ haO (h ▸ hO_su i)
    have hnot_vt : ¬ ∃ j, a = cex2VT j := fun ⟨j, h⟩ ↦ haO (h ▸ hO_vt j)
    simp only [haO, hnot_uv, hnot_su, hnot_vt, not_false_eq_true, or_true, or_self, ↓reduceIte,
      add_zero] at hwz_O_le ⊢
    linarith [G.ecap_pos a]

private noncomputable def cex2PrimalF {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (α : K) (k : ℕ) {Ca M ε : K} (hCa : 0 < Ca) (hM : 0 < M) (hε : 0 < ε) :
    (cex2Graph k hCa hM hε).Edge → (cex2Graph k hCa hM hε).Edge → K :=
  fun c ↦ (cex2Graph k hCa hM hε).ofAssignment
    (walkAssignment (cex2PathAll k c.2.2) (α * (cex2Graph k hCa hM hε).ecap c))

private noncomputable def cex2PrimalX {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (α : K) (k : ℕ) {Ca M ε : K} (hCa : 0 < Ca) (hM : 0 < M) (hε : 0 < ε) :
    (cex2Graph k hCa hM hε).Edge → K :=
  fun a ↦ (∑ c : (cex2Graph k hCa hM hε).Edge, cex2PrimalF α k hCa hM hε c a) /
    (cex2Graph k hCa hM hε).ecap a

/-- Primal LP feasibility and key edge values for `(cex2PrimalX, cex2PrimalF)`. -/
private theorem cex2_primal_feasible {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : K} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} {Ca M ε : K}
    (hk_pos : (0 : K) < (k : K))
    (hCa_pos : 0 < Ca) (hM_pos : 0 < M) (hε_pos : 0 < ε)
    (hCa_def : Ca = α * ((k : K) * (k : K)) / (1 - α))
    (h2kα_lt : 2 * (k : K) * α < (1 - α) * M)
    (hε_lt_quarter : ε < 1 / 4) :
    let G := cex2Graph k hCa_pos hM_pos hε_pos
    let f := cex2PrimalF α k hCa_pos hM_pos hε_pos
    let x := cex2PrimalX α k hCa_pos hM_pos hε_pos
    G.LPFeasible α (x, f) ∧
    (∀ a : G.Edge, ∑ c : G.Edge, f c a = x a * G.ecap a) ∧
    x cex2UV = 1 ∧
    (∀ i j : Fin k, x (cex2ST i j) = α * ε) := by
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  let G := cex2Graph k hCa_pos hM_pos hε_pos
  have hdag : G.IsDAG := cex2_isDAG k hCa_pos hM_pos hε_pos
  have hEdge_ext : ∀ {a b : Cex2Vertex k} (h₁ h₂ : G.Hom a b),
      (⟨a, b, h₁⟩ : G.Edge) = ⟨a, b, h₂⟩ := fun h₁ h₂ ↦ cex2_edge_ext h₁ h₂
  let O := cex2O k hCa_pos hM_pos hε_pos
  obtain ⟨hmem_O, hsum_3, _⟩ := cex2_O_mem_and_sum k hCa_pos hM_pos hε_pos
  have hinj_st : Function.Injective (fun p : Fin k × Fin k ↦ (cex2ST p.1 p.2 : G.Edge)) :=
    cex2ST_injective k hCa_pos hM_pos hε_pos
  have hO_uv : cex2UV ∈ O :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_insert_self _ _)))
  let P_all (c : G.Edge) : ArrowWalk G.Hom c.1 c.2.1 := cex2PathAll k c.2.2
  let f := cex2PrimalF α k hCa_pos hM_pos hε_pos
  let x := cex2PrimalX α k hCa_pos hM_pos hε_pos
  have htight : ∀ a : G.Edge, ∑ c : G.Edge, f c a = x a * G.ecap a := fun a ↦ by
    dsimp [x, cex2PrimalX]; exact (div_mul_cancel₀ _ (G.ecap_pos a).ne').symm
  have hf_nn : ∀ c a : G.Edge, 0 ≤ f c a := fun c a ↦
    walkAssignment_nonneg (P_all c) (mul_nonneg hα0.le (G.ecap_pos c).le) a.1 a.2.1 a.2.2
  have hf_cons : ∀ c : G.Edge, G.FlowConserves c.1 c.2.1 (α * G.ecap c) (f c) := fun c ↦
    G.flowConserves_walkAssignment (P_all c) (α * G.ecap c)
  have hf_apply : ∀ c a : G.Edge,
      f c a = if a ∈ (P_all c).arrows then α * G.ecap c else 0 := by
    intro c a; dsimp only [f, cex2PrimalF]; rw [CapacitatedDigraph.ofAssignment_apply]
    by_cases ha : a ∈ (P_all c).arrows
    · rw [walkAssignment_eq_of_mem (G.isPath_of_isDAG hdag _).nodup_arrows _ ha]
      simp only [ha, ↓reduceIte]; rfl
    · rw [walkAssignment_eq_zero_of_notMem _ _ ha]; simp [ha]
  -- Evaluate the 3 blocks of `∑ c, f c a`.
  have hsum_O_f : ∀ a : G.Edge, ∑ c ∈ O, f c a = if a ∈ O then α * G.ecap a else 0 := by
    intro a
    have hterm : ∀ c ∈ O, f c a = if c = a then α * G.ecap a else 0 := by
      intro c hcO; rw [hf_apply]
      have hdir : (P_all c).arrows = [c] := by
        rcases c with ⟨a', b', ⟨hadj⟩⟩
        have hnot := (hmem_O ⟨a', b', ⟨hadj⟩⟩).1 hcO
        match a', b', hadj with
        | .w i, .z j, _ =>
          exact absurd (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩) hnot.2
        | .s i, .t j, _ =>
          exact absurd (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩) hnot.1
        | .w _, .s _, rfl | .s _, .u, _ | .u, .u', _ | .u, .v, _ | .u', .v, _ | .v, .t _, _
        | .t _, .z _, rfl =>
          simp only [P_all, cex2PathAll, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
            List.nil_append]
      simp only [hdir, List.mem_singleton]
      by_cases hca : c = a
      · subst hca; simp
      · simp [hca, Ne.symm hca]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hsum_st_f : ∀ a : G.Edge,
      ∑ i : Fin k, ∑ j : Fin k, f (cex2ST i j) a =
        if a = cex2UV then α * ((k : K) * (k : K))
        else if (∃ i, a = cex2SU i) ∨ (∃ j, a = cex2VT j) then (k : K) * α
        else 0 := by
    intro a
    have hterm : ∀ i j : Fin k,
        f (cex2ST i j) a = if a = cex2SU i ∨ a = cex2UV ∨ a = cex2VT j then α else 0 := fun i j ↦ by
      rw [hf_apply]
      have hc : G.ecap (cex2ST i j) = 1 := rfl
      have harr : (P_all (cex2ST i j)).arrows = [cex2SU i, cex2UV, cex2VT j] := by
        dsimp only [P_all, cex2ST, cex2PathAll, cex2PathSt]
        simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.cons_append]
        rfl
      rw [hc, mul_one]; simp only [harr, List.mem_cons, List.not_mem_nil, or_false]
    simp_rw [hterm]
    by_cases huv : a = cex2UV
    · subst huv; simp [Finset.sum_const, nsmul_eq_mul]; ring
    · simp only [huv, ↓reduceIte, false_or]
      by_cases hsu : ∃ i, a = cex2SU i
      · rcases hsu with ⟨i₀, rfl⟩
        have hnot_vt : ∀ j, cex2SU i₀ ≠ cex2VT j := fun j h ↦ by
          have := congrArg (fun z : G.Edge ↦ z.1) h; simp [cex2SU, cex2VT] at this
        have hiff : ∀ i, cex2SU i₀ = cex2SU i ↔ i = i₀ := fun i ↦
          ⟨fun h ↦ by
            have := congrArg (fun z : G.Edge ↦ z.1) h; simp [cex2SU] at this; exact this.symm,
           fun h ↦ by subst h; rfl⟩
        simp only [hnot_vt, or_false, hiff, exists_apply_eq_apply, true_or, ↓reduceIte]
        simp [Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
      · by_cases hvt : ∃ j, a = cex2VT j
        · rcases hvt with ⟨j₀, rfl⟩
          have hnot_su : ∀ i, cex2VT j₀ ≠ cex2SU i := fun i h ↦ by
            have := congrArg (fun z : G.Edge ↦ z.1) h; simp [cex2VT, cex2SU] at this
          have hiff : ∀ j, cex2VT j₀ = cex2VT j ↔ j = j₀ := fun j ↦
            ⟨fun h ↦ by
              have := congrArg (fun z : G.Edge ↦ z.2.1) h; simp [cex2VT] at this; exact this.symm,
             fun h ↦ by subst h; rfl⟩
          simp only [hnot_su, false_or, hiff, exists_apply_eq_apply, or_true, ↓reduceIte]
          simp [Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
        · push Not at hsu hvt; simp [hsu, hvt]
  have hsum_wz_f : ∀ a : G.Edge,
      ∑ i : Fin k, ∑ j : Fin k, f (cex2WZ i j) a =
        if ∃ i j, a = cex2ST i j then α * ε
        else if (∃ i, a = cex2WS i) ∨ (∃ j, a = cex2TZ j) then (k : K) * (α * ε)
        else 0 := by
    intro a
    have hterm : ∀ i j : Fin k,
        f (cex2WZ i j) a = if a = cex2WS i ∨ a = cex2ST i j ∨ a = cex2TZ j then α * ε else 0 :=
      fun i j ↦ by
      rw [hf_apply]
      have hc : G.ecap (cex2WZ i j) = ε := rfl
      have harr : (P_all (cex2WZ i j)).arrows = [cex2WS i, cex2ST i j, cex2TZ j] := by
        dsimp only [P_all, cex2WZ, cex2PathAll, cex2PathWz]
        simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.cons_append]
        rfl
      rw [hc]; simp only [harr, List.mem_cons, List.not_mem_nil, or_false]
    simp_rw [hterm]
    by_cases hst : ∃ i j, a = cex2ST i j
    · rcases hst with ⟨i₀, j₀, rfl⟩
      have hnot_ws : ∀ i, cex2ST i₀ j₀ ≠ cex2WS i := fun i h ↦ by
        have := congrArg (fun z : G.Edge ↦ z.1) h; simp [cex2ST, cex2WS] at this
      have hnot_tz : ∀ j, cex2ST i₀ j₀ ≠ cex2TZ j := fun j h ↦ by
        have := congrArg (fun z : G.Edge ↦ z.1) h; simp [cex2ST, cex2TZ] at this
      have hiff : ∀ i j, cex2ST i₀ j₀ = cex2ST i j ↔ i = i₀ ∧ j = j₀ := fun i j ↦
        ⟨fun h ↦ by
          have := hinj_st (a₁ := (i₀, j₀)) (a₂ := (i, j)) h
          exact ⟨(congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩,
         by rintro ⟨rfl, rfl⟩; rfl⟩
      simp only [hnot_ws, hnot_tz, false_or, or_false, hiff]
      have hinner : ∀ i : Fin k,
          (∑ j : Fin k, if i = i₀ ∧ j = j₀ then α * ε else 0) = if i = i₀ then α * ε else 0 := by
        intro i; by_cases hi : i = i₀ <;> simp [hi]
      simp_rw [hinner]; simp
    · simp only [hst, ↓reduceIte]
      have hnot_st : ∀ i j, a ≠ cex2ST i j := fun i j h ↦ hst ⟨i, j, h⟩
      simp only [hnot_st, false_or]
      by_cases hws : ∃ i, a = cex2WS i
      · rcases hws with ⟨i₀, rfl⟩
        have hnot_tz : ∀ j, cex2WS i₀ ≠ cex2TZ j := fun j h ↦ by
          have := congrArg (fun z : G.Edge ↦ z.1) h; simp [cex2WS, cex2TZ] at this
        have hiff : ∀ i, cex2WS i₀ = cex2WS i ↔ i = i₀ := fun i ↦
          ⟨fun h ↦ by
            have := congrArg (fun z : G.Edge ↦ z.1) h; simp [cex2WS] at this; exact this.symm,
           fun h ↦ by subst h; rfl⟩
        simp only [hnot_tz, or_false, hiff, exists_apply_eq_apply, true_or, ↓reduceIte]
        simp [Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
      · by_cases htz : ∃ j, a = cex2TZ j
        · rcases htz with ⟨j₀, rfl⟩
          have hnot_ws : ∀ i, cex2TZ j₀ ≠ cex2WS i := fun i h ↦ by
            have := congrArg (fun z : G.Edge ↦ z.1) h; simp [cex2TZ, cex2WS] at this
          have hiff : ∀ j, cex2TZ j₀ = cex2TZ j ↔ j = j₀ := fun j ↦
            ⟨fun h ↦ by
              have := congrArg (fun z : G.Edge ↦ z.1) h; simp [cex2TZ] at this; exact this.symm,
             fun h ↦ by subst h; rfl⟩
          simp only [hnot_ws, false_or, hiff, exists_apply_eq_apply, or_true, ↓reduceIte]
          simp [Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
        · push Not at hws htz; simp [hws, htz]
  have hflow_uv : ∑ c : G.Edge, f c cex2UV = Ca := by
    rw [hsum_3 (fun c ↦ f c cex2UV), hsum_O_f, hsum_st_f, hsum_wz_f]
    have hnot_st : ¬ ∃ i j, (cex2UV : G.Edge) = cex2ST i j := by
      rintro ⟨i, j, h⟩; have := congrArg (fun z : G.Edge ↦ z.1) h; simp [cex2UV, cex2ST] at this
    have hnot_ws : ¬ ∃ i, (cex2UV : G.Edge) = cex2WS i := by
      rintro ⟨i, h⟩; have := congrArg (fun z : G.Edge ↦ z.1) h; simp [cex2UV, cex2WS] at this
    have hnot_tz : ¬ ∃ j, (cex2UV : G.Edge) = cex2TZ j := by
      rintro ⟨j, h⟩; have := congrArg (fun z : G.Edge ↦ z.1) h; simp [cex2UV, cex2TZ] at this
    have hcap : G.ecap cex2UV = Ca := rfl
    simp only [hO_uv, hnot_st, hnot_ws, hnot_tz, or_self, ↓reduceIte, hcap, add_zero]
    rw [hCa_def]; field_simp [h1α.ne']; ring
  have hx_uv : x cex2UV = 1 := by
    dsimp only [x, cex2PrimalX]; rw [hflow_uv]; exact div_self hCa_pos.ne'
  have hx_st : ∀ i j, x (cex2ST i j) = α * ε := by
    intro i j
    change (∑ c : G.Edge, f c (cex2ST i j)) / G.ecap (cex2ST i j) = α * ε
    rw [hsum_3 (fun c ↦ f c (cex2ST i j)), hsum_O_f, hsum_st_f, hsum_wz_f]
    have hnotO : cex2ST i j ∉ O := fun hO ↦
      ((hmem_O (cex2ST i j)).1 hO).1 (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
    have hnot_uv : (cex2ST i j : G.Edge) ≠ cex2UV := fun h ↦ by
      have := congrArg (fun z : G.Edge ↦ z.1) h; simp [cex2ST, cex2UV] at this
    have hnot_su : ¬ ∃ i', (cex2ST i j : G.Edge) = cex2SU i' := by
      rintro ⟨i', h⟩; have := congrArg (fun z : G.Edge ↦ z.2.1) h; simp [cex2ST, cex2SU] at this
    have hnot_vt : ¬ ∃ j', (cex2ST i j : G.Edge) = cex2VT j' := by
      rintro ⟨j', h⟩; have := congrArg (fun z : G.Edge ↦ z.1) h; simp [cex2ST, cex2VT] at this
    have hex : ∃ i' j', (cex2ST i j : G.Edge) = cex2ST i' j' := ⟨i, j, rfl⟩
    have hcap : G.ecap (cex2ST i j) = 1 := rfl
    simp only [hnotO, hnot_uv, hnot_su, hnot_vt, or_self, hex, ↓reduceIte, hcap, zero_add, div_one]
  have hx_le_one : ∀ a : G.Edge, x a ≤ 1 := by
    have hM_edge : ∀ a : G.Edge,
        G.ecap a = M → a ≠ cex2UV → (¬ ∃ i j, a = cex2ST i j) → x a ≤ 1 := by
      intro a hcap hnuv hnst; dsimp only [x, cex2PrimalX]
      rw [div_le_one (G.ecap_pos a), hsum_3 (fun c ↦ f c a), hsum_O_f, hsum_st_f, hsum_wz_f, hcap]
      simp only [hnuv, hnst, ↓reduceIte]
      have h1 : (if a ∈ O then α * M else 0) ≤ α * M := by
        split_ifs; exacts [le_rfl, mul_nonneg hα0.le hM_pos.le]
      have h2 : (if (∃ i, a = cex2SU i) ∨ (∃ j, a = cex2VT j) then (k : K) * α else 0) ≤
          (k : K) * α := by
        split_ifs; exacts [le_rfl, mul_nonneg hk_pos.le hα0.le]
      have h3 : (if (∃ i, a = cex2WS i) ∨ (∃ j, a = cex2TZ j) then (k : K) * (α * ε) else 0) ≤
          (k : K) * α := by
        split_ifs
        · rw [← mul_assoc]
          exact mul_le_of_le_one_right (mul_nonneg hk_pos.le hα0.le) (by linarith)
        · exact mul_nonneg hk_pos.le hα0.le
      have hM_split : α * M + (1 - α) * M = M := by ring
      linarith [h1, h2, h3, h2kα_lt, hM_split]
    have hne1 : ∀ {e₁ e₂ : G.Edge}, e₁.1 ≠ e₂.1 → e₁ ≠ e₂ := fun h heq ↦ h (congrArg Sigma.fst heq)
    have hne2 : ∀ {e₁ e₂ : G.Edge}, e₁.2.1 ≠ e₂.2.1 → e₁ ≠ e₂ :=
      fun h heq ↦ h (congrArg (fun z : G.Edge ↦ z.2.1) heq)
    rintro ⟨a', b', ⟨hadj⟩⟩
    match a', b', hadj with
    | .w i, .s _, rfl =>
      exact hM_edge (cex2WS i) rfl (hne1 (by simp [cex2WS, cex2UV]))
        fun ⟨i', j', h1⟩ ↦ hne1 (by simp [cex2WS, cex2ST]) h1
    | .w i, .z j, _ =>
      change (∑ c : G.Edge, f c (cex2WZ i j)) / G.ecap (cex2WZ i j) ≤ 1
      rw [div_le_one (G.ecap_pos _), hsum_3 (fun c ↦ f c (cex2WZ i j)), hsum_O_f, hsum_st_f,
        hsum_wz_f]
      have hnotO : cex2WZ i j ∉ O := fun hO ↦
        ((hmem_O (cex2WZ i j)).1 hO).2 (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
      have hnot_uv : cex2WZ i j ≠ cex2UV := hne1 (by simp [cex2WZ, cex2UV])
      have hnot_su : ¬ ∃ i', cex2WZ i j = cex2SU i' :=
        fun ⟨i', h1⟩ ↦ hne1 (by simp [cex2WZ, cex2SU]) h1
      have hnot_vt : ¬ ∃ j', cex2WZ i j = cex2VT j' :=
        fun ⟨j', h1⟩ ↦ hne1 (by simp [cex2WZ, cex2VT]) h1
      have hnot_st : ¬ ∃ i' j', cex2WZ i j = cex2ST i' j' :=
        fun ⟨i', j', h1⟩ ↦ hne1 (by simp [cex2WZ, cex2ST]) h1
      have hnot_ws : ¬ ∃ i', cex2WZ i j = cex2WS i' :=
        fun ⟨i', h1⟩ ↦ hne2 (by simp [cex2WZ, cex2WS]) h1
      have hnot_tz : ¬ ∃ j', cex2WZ i j = cex2TZ j' :=
        fun ⟨j', h1⟩ ↦ hne1 (by simp [cex2WZ, cex2TZ]) h1
      simp only [hnotO, hnot_uv, hnot_su, hnot_vt, hnot_st, hnot_ws, hnot_tz, or_self, ↓reduceIte,
        add_zero]
      exact (G.ecap_pos _).le
    | .s i, .u, _ =>
      exact hM_edge (cex2SU i) rfl (hne1 (by simp [cex2SU, cex2UV]))
        fun ⟨i', j', h1⟩ ↦ hne2 (by simp [cex2SU, cex2ST]) h1
    | .s i, .t j, _ =>
      change x (cex2ST i j) ≤ 1; rw [hx_st i j]; nlinarith
    | .u, .u', _ =>
      change x cex2UU' ≤ 1; dsimp only [x, cex2PrimalX]
      rw [div_le_one (G.ecap_pos _), hsum_3 (fun c ↦ f c cex2UU'), hsum_O_f, hsum_st_f, hsum_wz_f]
      have h1 : (cex2UU' : G.Edge) ≠ cex2UV := hne2 (by simp [cex2UU', cex2UV])
      have h2 : ¬ ((∃ i', (cex2UU' : G.Edge) = cex2SU i') ∨
          (∃ j', (cex2UU' : G.Edge) = cex2VT j')) := by
        rintro (⟨i', h1⟩ | ⟨j', h1⟩) <;> exact hne1 (by simp [cex2UU', cex2SU, cex2VT]) h1
      have h3 : ¬ (∃ i' j', (cex2UU' : G.Edge) = cex2ST i' j') :=
        fun ⟨i', j', h1⟩ ↦ hne1 (by simp [cex2UU', cex2ST]) h1
      have h4 : ¬ ((∃ i', (cex2UU' : G.Edge) = cex2WS i') ∨
          (∃ j', (cex2UU' : G.Edge) = cex2TZ j')) := by
        rintro (⟨i', h1⟩ | ⟨j', h1⟩) <;> exact hne1 (by simp [cex2UU', cex2WS, cex2TZ]) h1
      simp only [h1, h2, h3, h4, ↓reduceIte, add_zero, show G.ecap cex2UU' = 1 from rfl]
      split_ifs <;> linarith
    | .u, .v, _ => change x cex2UV ≤ 1; rw [hx_uv]
    | .u', .v, _ =>
      change x cex2U'V ≤ 1; dsimp only [x, cex2PrimalX]
      rw [div_le_one (G.ecap_pos _), hsum_3 (fun c ↦ f c cex2U'V), hsum_O_f, hsum_st_f, hsum_wz_f]
      have h1 : (cex2U'V : G.Edge) ≠ cex2UV := hne1 (by simp [cex2U'V, cex2UV])
      have h2 : ¬ ((∃ i', (cex2U'V : G.Edge) = cex2SU i') ∨
          (∃ j', (cex2U'V : G.Edge) = cex2VT j')) := by
        rintro (⟨i', h1⟩ | ⟨j', h1⟩) <;> exact hne1 (by simp [cex2U'V, cex2SU, cex2VT]) h1
      have h3 : ¬ (∃ i' j', (cex2U'V : G.Edge) = cex2ST i' j') :=
        fun ⟨i', j', h1⟩ ↦ hne1 (by simp [cex2U'V, cex2ST]) h1
      have h4 : ¬ ((∃ i', (cex2U'V : G.Edge) = cex2WS i') ∨
          (∃ j', (cex2U'V : G.Edge) = cex2TZ j')) := by
        rintro (⟨i', h1⟩ | ⟨j', h1⟩) <;> exact hne1 (by simp [cex2U'V, cex2WS, cex2TZ]) h1
      simp only [h1, h2, h3, h4, ↓reduceIte, add_zero, show G.ecap cex2U'V = 1 from rfl]
      split_ifs <;> linarith
    | .v, .t j, _ =>
      exact hM_edge (cex2VT j) rfl (hne1 (by simp [cex2VT, cex2UV]))
        fun ⟨i', j', h1⟩ ↦ hne1 (by simp [cex2VT, cex2ST]) h1
    | .t j, .z _, rfl =>
      exact hM_edge (cex2TZ j) rfl (hne1 (by simp [cex2TZ, cex2UV]))
        fun ⟨i', j', h1⟩ ↦ hne1 (by simp [cex2TZ, cex2ST]) h1
  exact ⟨⟨fun a ↦ div_nonneg (Finset.sum_nonneg fun c _ ↦ hf_nn c a) (G.ecap_pos a).le,
      hx_le_one, hf_nn, hf_cons, fun a ↦ le_of_eq (htight a)⟩,
    htight, hx_uv, hx_st⟩

/-- **Counterexample to Theorem 4 (`th:mcfs_approx`) under literal `(x, f)`-space basic optimal
solutions**: for every `α ∈ (0, 1)`, there exists a finite simple capacitated DAG `G`, a basic
optimal solution `s = (x*, f*)` of LP (1) in `(x, f)`-space, and a feasible MMCFS solution `O`
such that `max(1/α, 2) * |O| < |roundedEdges x*|`. -/
theorem counterexample_lp_rounding_approx {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
    {α : K} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : CapacitatedDigraph.{_, 0, 0} K V) (_ : ∀ u v, Fintype (G.Hom u v))
      (s : G.LPState) (O : Finset G.Edge),
      G.IsSimple ∧ G.IsDAG ∧
      G.IsBasicLPOptimal α s ∧
      G.IsMMCFSFeasible hα0.le (O : Set G.Edge) ∧
      max (1 / α) 2 * (O.card : K) < ((G.roundedEdges s.1).card : K) := by
  let R : K := max (1 / α) 2
  have hR_ge2 : (2 : K) ≤ R := le_max_right _ _
  have hR_ge_inv : 1 / α ≤ R := le_max_left _ _
  let k : ℕ := Nat.ceil (5 * R) + 1
  have hk_gt : 5 * R < (k : K) := by
    have h1 : 5 * R ≤ (Nat.ceil (5 * R) : K) := Nat.le_ceil _
    have h2 : (k : K) = (Nat.ceil (5 * R) : K) + 1 := by simp [k]
    linarith
  have hk_gt10 : (10 : K) < (k : K) := by linarith
  have hk_pos : (0 : K) < (k : K) := by linarith
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hαk_ge5 : (5 : K) ≤ α * (k : K) := by
    have h1 : 5 / α < (k : K) := by
      have : 5 * (1 / α) ≤ 5 * R := mul_le_mul_of_nonneg_left hR_ge_inv (by norm_num)
      linarith [show 5 * (1 / α) = 5 / α by ring]
    have h2 := (div_lt_iff₀ hα0).1 h1
    linarith
  let Ca : K := α * ((k : K) * (k : K)) / (1 - α)
  let M : K := max 10 (2 * (k : K) * α / (1 - α) + 10)
  let ε : K := (1 - α) / (4 * ((k : K) * (k : K)))
  have hCa_gt25 : (25 : K) < Ca := by
    dsimp [Ca]; rw [lt_div_iff₀ h1α]
    have h1 : (25 : K) * (1 - α) < 25 := by nlinarith
    have h2 : (50 : K) < α * ((k : K) * (k : K)) := by nlinarith
    linarith
  have hCa_pos : 0 < Ca := by linarith
  have hM_ge10 : (10 : K) ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  have hM_gt : 2 * (k : K) * α / (1 - α) < M := by
    have h1 : 2 * (k : K) * α / (1 - α) + 10 ≤ M := le_max_right _ _
    linarith
  have h2kα_lt : 2 * (k : K) * α < (1 - α) * M := by
    have h1 := (div_lt_iff₀ h1α).1 hM_gt; linarith
  have hε_pos : 0 < ε := div_pos h1α (by positivity)
  have hε_lt_quarter : ε < 1 / 4 := by
    dsimp [ε]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hlam_pos : 0 < 1 - Ca⁻¹ - 2 / M := by
    have h1 : Ca⁻¹ < 1 / 25 := by
      rw [inv_eq_one_div, one_div_lt_one_div hCa_pos (by norm_num)]; exact hCa_gt25
    have h2 : 2 / M ≤ 2 / 10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM_ge10
    linarith
  have hk2ε : α * ((k : K) * (k : K)) * ε = α * (1 - α) / 4 := by
    dsimp [ε]; field_simp [hk_pos.ne']
  let G := cex2Graph k hCa_pos hM_pos hε_pos
  have hsimp : G.IsSimple := cex2_isSimple k hCa_pos hM_pos hε_pos
  have hdag : G.IsDAG := cex2_isDAG k hCa_pos hM_pos hε_pos
  have hEdge_ext : ∀ {a b : Cex2Vertex k} (h₁ h₂ : G.Hom a b),
      (⟨a, b, h₁⟩ : G.Edge) = ⟨a, b, h₂⟩ := fun h₁ h₂ ↦ cex2_edge_ext h₁ h₂
  let O := cex2O k hCa_pos hM_pos hε_pos
  let Est := cex2Est k hCa_pos hM_pos hε_pos
  have hinj_st : Function.Injective (fun p : Fin k × Fin k ↦ (cex2ST p.1 p.2 : G.Edge)) :=
    cex2ST_injective k hCa_pos hM_pos hε_pos
  let P_all (c : G.Edge) : ArrowWalk G.Hom c.1 c.2.1 := cex2PathAll k c.2.2
  let f := cex2PrimalF α k hCa_pos hM_pos hε_pos
  let x := cex2PrimalX α k hCa_pos hM_pos hε_pos
  obtain ⟨_, _, hO_card⟩ := cex2_O_mem_and_sum k hCa_pos hM_pos hε_pos
  have hO_feas : G.IsMMCFSFeasible hα0.le (O : Set G.Edge) :=
    cex2_O_feasible hα0 hα1 hCa_pos hM_pos hε_pos rfl hCa_gt25 hM_ge10 h2kα_lt hk2ε
  obtain ⟨hfeas, htight, hx_uv, hx_st⟩ :=
    cex2_primal_feasible hα0 hα1 hk_pos hCa_pos hM_pos hε_pos rfl h2kα_lt hε_lt_quarter
  -- Dual certificate `lam`, `φ`, `dist` proving `IsBasicLPOptimal α (x, f)`.
  let lam : G.Edge → K := fun a ↦ if a = cex2UV then 1 - Ca⁻¹ - 2 / M else 0
  let φ : Cex2Vertex k → K
    | .w _ => 0
    | .s _ => 1 / M
    | .u => 2 / M
    | .u' => 2 / M + 1
    | .v => 1
    | .t _ => 1 + 1 / M
    | .z _ => 1 + 2 / M
  have hφ_le : ∀ a : G.Edge, φ a.2.1 - φ a.1 ≤ (G.ecap a)⁻¹ + lam a := by
    have hne1 : ∀ {e₁ e₂ : G.Edge}, e₁.1 ≠ e₂.1 → e₁ ≠ e₂ := fun h heq ↦ h (congrArg Sigma.fst heq)
    have hne2 : ∀ {e₁ e₂ : G.Edge}, e₁.2.1 ≠ e₂.2.1 → e₁ ≠ e₂ :=
      fun h heq ↦ h (congrArg (fun z : G.Edge ↦ z.2.1) heq)
    rintro ⟨a, b, ⟨hadj⟩⟩
    match a, b, hadj with
    | .w i, .s _, rfl =>
      have hne : (⟨.w i, .s i, ⟨rfl⟩⟩ : G.Edge) ≠ cex2UV := hne1 (by simp [cex2UV])
      have hc : G.ecap ⟨.w i, .s i, ⟨rfl⟩⟩ = M := rfl
      simp only [φ, lam, hne, hc, ↓reduceIte, add_zero, sub_zero, one_div]; exact le_rfl
    | .w i, .z j, _ =>
      have hne : (⟨.w i, .z j, ⟨trivial⟩⟩ : G.Edge) ≠ cex2UV := hne1 (by simp [cex2UV])
      have hc : G.ecap ⟨.w i, .z j, ⟨trivial⟩⟩ = ε := rfl
      simp only [φ, lam, hne, hc, ↓reduceIte, add_zero, sub_zero]
      have h1 : (4 : K) < ε⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) hε_pos]; simpa [one_div] using hε_lt_quarter
      have h2 : 2 / M ≤ 2 / 10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM_ge10
      linarith
    | .s i, .u, _ =>
      have hne : (⟨.s i, .u, ⟨trivial⟩⟩ : G.Edge) ≠ cex2UV := hne1 (by simp [cex2UV])
      have hc : G.ecap ⟨.s i, .u, ⟨trivial⟩⟩ = M := rfl
      simp only [φ, lam, hne, hc, ↓reduceIte, add_zero]
      field_simp [hM_pos.ne']; ring_nf; exact le_rfl
    | .s i, .t j, _ =>
      have hne : (⟨.s i, .t j, ⟨trivial⟩⟩ : G.Edge) ≠ cex2UV := hne1 (by simp [cex2UV])
      have hc : G.ecap ⟨.s i, .t j, ⟨trivial⟩⟩ = 1 := rfl
      simp only [φ, lam, hne, hc, ↓reduceIte, add_zero, inv_one]; ring_nf; exact le_rfl
    | .u, .u', _ =>
      have hne : (⟨.u, .u', ⟨trivial⟩⟩ : G.Edge) ≠ cex2UV := hne2 (by simp [cex2UV])
      have hc : G.ecap ⟨.u, .u', ⟨trivial⟩⟩ = 1 := rfl
      simp only [φ, lam, hne, hc, ↓reduceIte, add_zero, inv_one]; ring_nf; exact le_rfl
    | .u, .v, _ =>
      change φ .v - φ .u ≤ (G.ecap cex2UV)⁻¹ + lam cex2UV
      have hc : G.ecap cex2UV = Ca := rfl
      have hl : lam cex2UV = 1 - Ca⁻¹ - 2 / M := by simp [lam]
      rw [hc, hl]; dsimp only [φ]; ring_nf; exact le_rfl
    | .u', .v, _ =>
      have hne : (⟨.u', .v, ⟨trivial⟩⟩ : G.Edge) ≠ cex2UV := hne1 (by simp [cex2UV])
      have hc : G.ecap ⟨.u', .v, ⟨trivial⟩⟩ = 1 := rfl
      simp only [φ, lam, hne, hc, ↓reduceIte, add_zero, inv_one]
      have : 0 < 2 / M := by positivity
      linarith
    | .v, .t j, _ =>
      have hne : (⟨.v, .t j, ⟨trivial⟩⟩ : G.Edge) ≠ cex2UV := hne1 (by simp [cex2UV])
      have hc : G.ecap ⟨.v, .t j, ⟨trivial⟩⟩ = M := rfl
      simp only [φ, lam, hne, hc, ↓reduceIte, add_zero]; rw [one_div]; ring_nf; exact le_rfl
    | .t j, .z _, rfl =>
      have hne : (⟨.t j, .z j, ⟨rfl⟩⟩ : G.Edge) ≠ cex2UV := hne1 (by simp [cex2UV])
      have hc : G.ecap ⟨.t j, .z j, ⟨rfl⟩⟩ = M := rfl
      simp only [φ, lam, hne, hc, ↓reduceIte, add_zero]
      field_simp [hM_pos.ne']; ring_nf; exact le_rfl
  let dist : G.Edge → K := fun c ↦ if c = cex2U'V then 1 else φ c.2.1 - φ c.1
  have hbasic : G.IsBasicLPOptimal α (x, f) := by
    refine G.isBasicLPOptimal_of_dual_single_path hα0.le hfeas htight lam dist
      (fun e ↦ by dsimp [lam]; split_ifs; exacts [hlam_pos.le, le_rfl])
      (fun e ↦ by
        by_cases h : e = cex2UV
        · subst h; exact Or.inr hx_uv
        · exact Or.inl (by simp [lam, h]))
      (fun c p _ ↦ ?_) (fun c ↦ ?_)
    · by_cases h : c = cex2U'V
      · subst h; simp only [dist, ↓reduceIte]
        cases p with
        | @cons b _ q e' =>
          have hlay_b : cex2Layer b < 4 := cex2Layer_lt_of_adj e'.down
          have hlay_walk : ∀ {y : Cex2Vertex k} (r : ArrowWalk G.Hom (cex2U'V : G.Edge).1 y),
              3 ≤ cex2Layer y := by
            intro y r
            induction r with
            | nil => simp [cex2Layer, cex2U'V]
            | cons r' e'' ih => exact le_trans ih (cex2Layer_lt_of_adj e''.down).le
          have hlay_ge : 3 ≤ cex2Layer b := hlay_walk q
          have hb : b = .u' := by cases b <;> simp [cex2Layer] at hlay_b hlay_ge; rfl
          subst hb
          let q' : ArrowWalk G.Hom (cex2U'V : G.Edge).1 .u' := q
          rw [ArrowWalk.arrows_cons q' e',
            List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          have hnn_q : 0 ≤ (q'.arrows.map fun e ↦ (G.ecap e)⁻¹ + lam e).sum :=
            List.sum_nonneg fun y hy ↦ by
              rcases List.mem_map.1 hy with ⟨e, _, rfl⟩
              have hlam_nn : 0 ≤ lam e := by
                dsimp only [lam]; split_ifs; exacts [hlam_pos.le, le_rfl]
              exact add_nonneg (inv_nonneg.2 (G.ecap_pos e).le) hlam_nn
          have hw_e' : (G.ecap ⟨.u', (cex2U'V : G.Edge).2.1, e'⟩)⁻¹ +
              lam ⟨.u', (cex2U'V : G.Edge).2.1, e'⟩ = 1 := by
            rw [show (⟨.u', (cex2U'V : G.Edge).2.1, e'⟩ : G.Edge) = cex2U'V from hEdge_ext _ _]
            have hne : cex2U'V ≠ cex2UV := fun h1 ↦ by
              have := congrArg (fun z : G.Edge ↦ z.1) h1; simp [cex2U'V, cex2UV] at this
            have hc : G.ecap cex2U'V = 1 := rfl
            simp only [lam, hne, hc, ↓reduceIte, inv_one, add_zero]
          linarith
      · simp only [dist, h, ↓reduceIte]; exact G.potential_le_walk_weight hφ_le p
    · refine ⟨P_all c, G.isPath_of_isDAG hdag (P_all c), rfl, ?_⟩
      have hne1 : ∀ {e₁ e₂ : G.Edge}, e₁.1 ≠ e₂.1 → e₁ ≠ e₂ :=
        fun h heq ↦ h (congrArg Sigma.fst heq)
      have hne2 : ∀ {e₁ e₂ : G.Edge}, e₁.2.1 ≠ e₂.2.1 → e₁ ≠ e₂ :=
        fun h heq ↦ h (congrArg (fun z : G.Edge ↦ z.2.1) heq)
      rcases c with ⟨a, b, ⟨hadj⟩⟩
      match a, b, hadj with
      | .w i, .s _, rfl =>
        have hne1' : (⟨.w i, .s i, ⟨rfl⟩⟩ : G.Edge) ≠ cex2U'V := hne1 (by simp [cex2U'V])
        have hne2' : (⟨.w i, .s i, ⟨rfl⟩⟩ : G.Edge) ≠ cex2UV := hne1 (by simp [cex2UV])
        have hc : G.ecap ⟨.w i, .s i, ⟨rfl⟩⟩ = M := rfl
        simp only [P_all, cex2PathAll, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
          List.map_singleton, List.sum_singleton, dist, hne1', lam, hne2', ↓reduceIte, add_zero, φ,
          hc, sub_zero, one_div]
      | .w i, .z j, _ =>
        have hne1' : (⟨.w i, .z j, ⟨trivial⟩⟩ : G.Edge) ≠ cex2U'V := hne1 (by simp [cex2U'V])
        have hne_ws : cex2WS i ≠ cex2UV := hne1 (by simp [cex2WS, cex2UV])
        have hne_st : cex2ST i j ≠ cex2UV := hne1 (by simp [cex2ST, cex2UV])
        have hne_tz : cex2TZ j ≠ cex2UV := hne1 (by simp [cex2TZ, cex2UV])
        simp only [P_all, cex2PathAll, cex2PathWz, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
          List.nil_append, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, dist, hne1', ↓reduceIte, φ, sub_zero]
        change ((G.ecap (cex2WS i))⁻¹ + lam (cex2WS i) +
            ((G.ecap (cex2ST i j))⁻¹ + lam (cex2ST i j))) +
            ((G.ecap (cex2TZ j))⁻¹ + lam (cex2TZ j)) = 1 + 2 / M
        simp only [lam, hne_ws, hne_st, hne_tz, ↓reduceIte, add_zero]
        have hc1 : G.ecap (cex2WS i) = M := rfl
        have hc2 : G.ecap (cex2ST i j) = 1 := rfl
        have hc3 : G.ecap (cex2TZ j) = M := rfl
        rw [hc1, hc2, hc3, inv_one]; field_simp [hM_pos.ne']; ring
      | .s i, .u, _ =>
        have hne1' : (⟨.s i, .u, ⟨trivial⟩⟩ : G.Edge) ≠ cex2U'V := hne1 (by simp [cex2U'V])
        have hne2' : (⟨.s i, .u, ⟨trivial⟩⟩ : G.Edge) ≠ cex2UV := hne1 (by simp [cex2UV])
        have hc : G.ecap ⟨.s i, .u, ⟨trivial⟩⟩ = M := rfl
        simp only [P_all, cex2PathAll, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
          List.map_singleton, List.sum_singleton, dist, hne1', lam, hne2', ↓reduceIte, add_zero, φ,
          hc]
        field_simp [hM_pos.ne']; ring
      | .s i, .t j, _ =>
        have hne1' : (⟨.s i, .t j, ⟨trivial⟩⟩ : G.Edge) ≠ cex2U'V := hne1 (by simp [cex2U'V])
        have hne_su : cex2SU i ≠ cex2UV := hne1 (by simp [cex2SU, cex2UV])
        have hne_vt : cex2VT j ≠ cex2UV := hne1 (by simp [cex2VT, cex2UV])
        simp only [P_all, cex2PathAll, cex2PathSt, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
          List.nil_append, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, dist, hne1', ↓reduceIte, φ]
        change ((G.ecap (cex2SU i))⁻¹ + lam (cex2SU i) + ((G.ecap cex2UV)⁻¹ + lam cex2UV)) +
            ((G.ecap (cex2VT j))⁻¹ + lam (cex2VT j)) = 1 + 1 / M - 1 / M
        simp only [lam, hne_su, hne_vt, ↓reduceIte, add_zero]
        have hc1 : G.ecap (cex2SU i) = M := rfl
        have hc2 : G.ecap cex2UV = Ca := rfl
        have hc3 : G.ecap (cex2VT j) = M := rfl
        rw [hc1, hc2, hc3]; field_simp [hM_pos.ne']; ring
      | .u, .u', _ =>
        have hne1' : (⟨.u, .u', ⟨trivial⟩⟩ : G.Edge) ≠ cex2U'V := hne1 (by simp [cex2U'V])
        have hne2' : (⟨.u, .u', ⟨trivial⟩⟩ : G.Edge) ≠ cex2UV := hne2 (by simp [cex2UV])
        have hc : G.ecap ⟨.u, .u', ⟨trivial⟩⟩ = 1 := rfl
        simp only [P_all, cex2PathAll, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
          List.map_singleton, List.sum_singleton, dist, hne1', lam, hne2', ↓reduceIte, add_zero, φ,
          hc, inv_one]
        ring
      | .u, .v, _ =>
        have hne1' : cex2UV ≠ cex2U'V := hne1 (by simp [cex2U'V, cex2UV])
        have hc : G.ecap cex2UV = Ca := rfl
        have hl : lam cex2UV = 1 - Ca⁻¹ - 2 / M := by simp [lam]
        have hd : dist cex2UV = φ .v - φ .u := by simp only [dist, hne1', ↓reduceIte]; rfl
        change ((P_all cex2UV).arrows.map fun e ↦ (G.ecap e)⁻¹ + lam e).sum = dist cex2UV
        have harr : (P_all cex2UV).arrows = [cex2UV] := by
          dsimp only [P_all, cex2UV, cex2PathAll]
          simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append]
        rw [harr, List.map_singleton, List.sum_singleton, hc, hl, hd]; dsimp only [φ]; ring
      | .u', .v, _ =>
        have hne2' : cex2U'V ≠ cex2UV := hne1 (by simp [cex2U'V, cex2UV])
        have hc : G.ecap cex2U'V = 1 := rfl
        have hl : lam cex2U'V = 0 := by simp [lam, hne2']
        have hd : dist cex2U'V = 1 := by simp [dist]
        change ((P_all cex2U'V).arrows.map fun e ↦ (G.ecap e)⁻¹ + lam e).sum = dist cex2U'V
        have harr : (P_all cex2U'V).arrows = [cex2U'V] := by
          dsimp only [P_all, cex2U'V, cex2PathAll]
          simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append]
        rw [harr, List.map_singleton, List.sum_singleton, hc, hl, hd, inv_one, add_zero]
      | .v, .t j, _ =>
        have hne1' : (⟨.v, .t j, ⟨trivial⟩⟩ : G.Edge) ≠ cex2U'V := hne1 (by simp [cex2U'V])
        have hne2' : (⟨.v, .t j, ⟨trivial⟩⟩ : G.Edge) ≠ cex2UV := hne1 (by simp [cex2UV])
        have hc : G.ecap ⟨.v, .t j, ⟨trivial⟩⟩ = M := rfl
        simp only [P_all, cex2PathAll, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
          List.map_singleton, List.sum_singleton, dist, hne1', lam, hne2', ↓reduceIte, add_zero, φ,
          hc]
        rw [one_div]; ring
      | .t j, .z _, rfl =>
        have hne1' : (⟨.t j, .z j, ⟨rfl⟩⟩ : G.Edge) ≠ cex2U'V := hne1 (by simp [cex2U'V])
        have hne2' : (⟨.t j, .z j, ⟨rfl⟩⟩ : G.Edge) ≠ cex2UV := hne1 (by simp [cex2UV])
        have hc : G.ecap ⟨.t j, .z j, ⟨rfl⟩⟩ = M := rfl
        simp only [P_all, cex2PathAll, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
          List.map_singleton, List.sum_singleton, dist, hne1', lam, hne2', ↓reduceIte, add_zero, φ,
          hc]
        field_simp [hM_pos.ne']; ring
  -- Lower bound `|roundedEdges x| ≥ k²` since every `cex2ST i j` has `x (cex2ST i j) = α * ε > 0`.
  have hround_ge : ((k : K) * (k : K)) ≤ ((G.roundedEdges x).card : K) := by
    have hsub : Est ⊆ G.roundedEdges x := fun a ha ↦ by
      rcases Finset.mem_image.1 ha with ⟨⟨i, j⟩, -, rfl⟩
      rw [G.mem_roundedEdges]
      change 0 < cex2PrimalX α k hCa_pos hM_pos hε_pos (cex2ST i j)
      rw [hx_st i j]; exact mul_pos hα0 hε_pos
    have hcard_est : Est.card = k * k := by
      dsimp only [Est, cex2Est]
      rw [Finset.card_image_of_injective _ hinj_st]; simp
    exact_mod_cast hcard_est.symm.trans_le (Finset.card_le_card hsub)
  have hratio_gt : R * (O.card : K) < ((G.roundedEdges x).card : K) := by
    have h1 := mul_le_mul_of_nonneg_left hO_card (by linarith : 0 ≤ R)
    have h2 := mul_lt_mul_of_pos_left (by linarith : 4 * (k : K) + 3 < 5 * (k : K))
      (by linarith : 0 < R)
    have h3 := mul_lt_mul_of_pos_right hk_gt hk_pos
    linarith
  exact ⟨Cex2Vertex k, inferInstance, inferInstance, G, inferInstance, (x, f), O,
    hsimp, hdag, hbasic, hO_feas, hratio_gt⟩

end Papers.arxiv_2504_16744
