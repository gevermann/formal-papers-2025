module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: César Bautista-Ramos, "Multiple breaks of
   log-concavity in the independence polynomials of trees", arXiv:2511.00334,
   https://arxiv.org/abs/2511.00334. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.Polynomial.Reverse
public import PaperLib.Combinatorics.SimpleGraph.IndependenceRecurrence
public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.PartitionFunction
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.Contraction
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Trees, Independence Polynomials, and Reflected Polynomials

This module formalizes the tree families $P_m$, $S_{2,t}$ (`starlikeTree`), $T_{m,t}$ (`tTree`),
and $TG_{m,t}$ (`tgTree`), starting from the path-graph trees `isTree_pathGraph_one` and
`isTree_pathGraph_two` (`independencePolynomial_pathGraph_one`,
`independencePolynomial_pathGraph_two`), together with their independence polynomials,
independence numbers (including the $m = 0$ boundary case `indepNum_tTree_zero`), and the
reflected independence polynomials and coefficients $c_k(m,t)$ (`reflectedCoeff`) via
`Polynomial.reverse` and `reverse_add_of_natDegree_eq`.

All results are proved under standard Lean axioms.
-/

public section

namespace SimpleGraph
export PaperLib.SimpleGraph (IsLogConcaveBrokenAt IsLogConcaveIndepSeq)
end SimpleGraph

namespace Papers.arxiv_2511_00334

open SimpleGraph Polynomial

/-! ### Path graphs $P_1$ and $P_2$ -/

/-- The path graph $P_1$ is a tree. -/
theorem isTree_pathGraph_one : (SimpleGraph.pathGraph 1).IsTree :=
  SimpleGraph.isTree_pathGraph_add_one 0

/-- The path graph $P_2$ is a tree. -/
theorem isTree_pathGraph_two : (SimpleGraph.pathGraph 2).IsTree :=
  SimpleGraph.isTree_pathGraph_add_one 1

private def pathGraphTwoDeleteZeroIso :
    (SimpleGraph.pathGraph 2).deleteVertex 0 ≃g SimpleGraph.pathGraph 1 where
  toFun _ := 0
  invFun _ := ⟨1, by decide⟩
  left_inv x := by
    rcases x with ⟨⟨i, hi⟩, hx⟩
    have hi1 : i = 1 := by
      have : i ≠ 0 := fun h ↦ hx (Fin.ext h)
      omega
    exact Subtype.ext (Fin.ext hi1.symm)
  right_inv := fun ⟨_, _⟩ ↦ Fin.ext (by omega)
  map_rel_iff' {a b} := by
    rcases a with ⟨⟨ia, _⟩, hna⟩
    rcases b with ⟨⟨ib, _⟩, hnb⟩
    have h1 : ia = 1 := by have : ia ≠ 0 := fun h ↦ hna (Fin.ext h); omega
    have h2 : ib = 1 := by have : ib ≠ 0 := fun h ↦ hnb (Fin.ext h); omega
    subst h1 h2; simp

/-- The independence polynomial of $P_1$ is $1 + x$. -/
theorem independencePolynomial_pathGraph_one :
    (SimpleGraph.pathGraph 1).independencePolynomial = 1 + Polynomial.X := by
  classical
  rw [PaperLib.SimpleGraph.independencePolynomial_eq_deleteVertex_add_X_mul_deleteClosedNeighborhood
    _ 0]
  have h1 : IsEmpty {x : Fin 1 // x ≠ 0} := ⟨fun ⟨⟨_, _⟩, h⟩ ↦ h (Fin.ext (by omega))⟩
  have h2 : IsEmpty {x : Fin 1 // x ∉ (SimpleGraph.pathGraph 1).closedNeighborSet 0} :=
    ⟨fun ⟨x, h⟩ ↦ h (by
      rw [Subsingleton.elim x 0]
      exact SimpleGraph.self_mem_closedNeighborSet _ 0)⟩
  rw [PaperLib.SimpleGraph.independencePolynomial_isEmpty,
    PaperLib.SimpleGraph.independencePolynomial_isEmpty, mul_one]

/-- The independence polynomial of $P_2$ is $1 + 2x$. -/
theorem independencePolynomial_pathGraph_two :
    (SimpleGraph.pathGraph 2).independencePolynomial = 1 + 2 * Polynomial.X := by
  classical
  rw [PaperLib.SimpleGraph.independencePolynomial_eq_deleteVertex_add_X_mul_deleteClosedNeighborhood
    _ 0]
  have h2 : IsEmpty {x : Fin 2 // x ∉ (SimpleGraph.pathGraph 2).closedNeighborSet 0} :=
    ⟨fun ⟨x, h⟩ ↦ h (by
      rw [SimpleGraph.mem_closedNeighborSet]
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)))⟩
  rw [pathGraphTwoDeleteZeroIso.independencePolynomial_eq, independencePolynomial_pathGraph_one,
    PaperLib.SimpleGraph.independencePolynomial_isEmpty]
  ring

/-- The independence number of $P_1$ is $1$. -/
theorem indepNum_pathGraph_one : (SimpleGraph.pathGraph 1).indepNum = 1 := by
  rw [← PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
    independencePolynomial_pathGraph_one, add_comm,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X]

/-- The independence number of $P_2$ is $1$. -/
theorem indepNum_pathGraph_two : (SimpleGraph.pathGraph 2).indepNum = 1 := by
  rw [← PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
    independencePolynomial_pathGraph_two]
  have h2X : (2 * Polynomial.X : ℤ[X]).natDegree = 1 := by
    rw [show (2 : ℤ[X]) = Polynomial.C 2 by simp, Polynomial.natDegree_C_mul (by norm_num),
      Polynomial.natDegree_X]
  rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp [h2X]), h2X]

/-! ### Attaching $m$ rooted copies of a graph to a new root -/

/-- Attach `m` disjoint copies of `G` at designated vertex `r` to a fresh root `none`. -/
@[nolint defsWithUnderscore]
def joinCopies {V : Type*} (m : ℕ) (G : SimpleGraph V) (r : V) :
    SimpleGraph (Option (Fin m × V)) where
  Adj u v :=
    match u, v with
    | none, some (_, x) | some (_, x), none => x = r
    | some (i, x), some (j, y) => i = j ∧ G.Adj x y
    | none, none => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, G.symm.symm _ _ h.2⟩⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | none => exact h
    | some p => exact G.loopless.irrefl p.2 h.2⟩

/-- Adjacency of `none` and `some (i, x)` in `joinCopies m G r`. -/
@[simp]
lemma joinCopies_adj_none_some {V : Type*} (m : ℕ) (G : SimpleGraph V) (r : V)
    (i : Fin m) (x : V) :
    (joinCopies m G r).Adj none (some (i, x)) ↔ x = r := Iff.rfl

/-- Adjacency of `some (i, x)` and `none` in `joinCopies m G r`. -/
@[simp]
lemma joinCopies_adj_some_none {V : Type*} (m : ℕ) (G : SimpleGraph V) (r : V)
    (i : Fin m) (x : V) :
    (joinCopies m G r).Adj (some (i, x)) none ↔ x = r := Iff.rfl

/-- Adjacency between vertices in copies `i` and `j` of `joinCopies m G r`. -/
@[simp]
lemma joinCopies_adj_some_some {V : Type*} (m : ℕ) (G : SimpleGraph V) (r : V)
    (i j : Fin m) (x y : V) :
    (joinCopies m G r).Adj (some (i, x)) (some (j, y)) ↔ i = j ∧ G.Adj x y := Iff.rfl

/-- `none` is not adjacent to itself in `joinCopies m G r`. -/
lemma not_joinCopies_adj_none_none {V : Type*} (m : ℕ) (G : SimpleGraph V) (r : V) :
    ¬ (joinCopies m G r).Adj none none := id

private def joinCopiesSomeHom {V : Type*} (m : ℕ) (G : SimpleGraph V) (r : V) (i : Fin m) :
    G →g joinCopies m G r where
  toFun x := some (i, x)
  map_rel' h := ⟨rfl, h⟩

/-- Deleting the root `none` from `joinCopies m G r` yields `m` disjoint copies of `G`. -/
@[nolint defsWithUnderscore]
def deleteVertexJoinCopiesIso {V : Type*} (m : ℕ) (G : SimpleGraph V) (r : V) :
    (joinCopies m G r).deleteVertex none ≃g (⊥ : SimpleGraph (Fin m)) □ G where
  toFun | ⟨some p, _⟩ => p | ⟨none, h⟩ => False.elim (h rfl)
  invFun p := ⟨some p, Option.some_ne_none p⟩
  left_inv | ⟨none, h⟩ => False.elim (h rfl) | ⟨some _, _⟩ => rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    rcases a with ⟨none | pa, ha⟩
    · exact False.elim (ha rfl)
    · rcases b with ⟨none | pb, hb⟩
      · exact False.elim (hb rfl)
      · dsimp
        rw [PaperLib.SimpleGraph.bot_boxProd_adj, SimpleGraph.deleteVertex_adj,
          joinCopies_adj_some_some]

/-- Deleting the closed neighborhood of `none` from `joinCopies m G r` yields `m` disjoint
copies of `G.deleteVertex r`. -/
@[nolint defsWithUnderscore]
def deleteClosedNeighborhoodJoinCopiesIso {V : Type*} (m : ℕ) (G : SimpleGraph V) (r : V) :
    (joinCopies m G r).deleteClosedNeighborhood none ≃g
      (⊥ : SimpleGraph (Fin m)) □ G.deleteVertex r where
  toFun
    | ⟨some (i, x), h⟩ =>
        (i, ⟨x, fun hxr ↦ h (SimpleGraph.mem_closedNeighborSet _ _ _ |>.mpr (Or.inr hxr))⟩)
    | ⟨none, h⟩ => False.elim (h (SimpleGraph.self_mem_closedNeighborSet _ none))
  invFun p :=
    ⟨some (p.1, p.2.1), fun h ↦ by
      rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp h with h | h
      · exact Option.some_ne_none _ h
      · exact p.2.2 h⟩
  left_inv
    | ⟨none, h⟩ => False.elim (h (SimpleGraph.self_mem_closedNeighborSet _ none))
    | ⟨some (_, _), _⟩ => rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    rcases a with ⟨none | ⟨ia, xa⟩, ha⟩
    · exact False.elim (ha (SimpleGraph.self_mem_closedNeighborSet _ none))
    · rcases b with ⟨none | ⟨ib, xb⟩, hb⟩
      · exact False.elim (hb (SimpleGraph.self_mem_closedNeighborSet _ none))
      · dsimp
        rw [PaperLib.SimpleGraph.bot_boxProd_adj, SimpleGraph.deleteClosedNeighborhood_adj,
          SimpleGraph.deleteVertex_adj, joinCopies_adj_some_some]

/-- Independence polynomial recurrence for `joinCopies m G r`. -/
theorem independencePolynomial_joinCopies {V : Type*} [Fintype V]
    (m : ℕ) (G : SimpleGraph V) (r : V) [Fintype {v : V // v ≠ r}] :
    (joinCopies m G r).independencePolynomial =
      G.independencePolynomial ^ m +
        Polynomial.X * (G.deleteVertex r).independencePolynomial ^ m := by
  classical
  rw [PaperLib.SimpleGraph.independencePolynomial_eq_deleteVertex_add_X_mul_deleteClosedNeighborhood
    _ none,
    (deleteVertexJoinCopiesIso m G r).independencePolynomial_eq,
    (deleteClosedNeighborhoodJoinCopiesIso m G r).independencePolynomial_eq,
    PaperLib.SimpleGraph.independencePolynomial_bot_boxProd,
    PaperLib.SimpleGraph.independencePolynomial_bot_boxProd]

private lemma reachable_deleteEdges_none_some_false {V : Type*} {m : ℕ} {G : SimpleGraph V} {r : V}
    {i : Fin m} {u v : Option (Fin m × V)}
    (hw : ((joinCopies m G r).deleteEdges {s(none, some (i, r))}).Walk u v) :
    (∃ x, u = some (i, x)) ↔ (∃ y, v = some (i, y)) := by
  induction hw with
  | nil => rfl
  | @cons a b c hab _ ih =>
    rw [SimpleGraph.deleteEdges_adj] at hab
    rcases hab with ⟨hab, hne⟩
    have step : (∃ x, a = some (i, x)) ↔ (∃ y, b = some (i, y)) := by
      rcases a with _ | ⟨ja, xa⟩ <;> rcases b with _ | ⟨jb, yb⟩
      · exact absurd hab (not_joinCopies_adj_none_none m G r)
      · rw [joinCopies_adj_none_some] at hab; subst yb
        refine ⟨fun ⟨_, hx⟩ ↦ (by cases hx), fun ⟨_, hy⟩ ↦ ?_⟩
        injection hy with h1; injection h1 with hji _
        subst jb; exact absurd rfl hne
      · rw [joinCopies_adj_some_none] at hab; subst xa
        refine ⟨fun ⟨_, hx⟩ ↦ ?_, fun ⟨_, hy⟩ ↦ (by cases hy)⟩
        injection hx with h1; injection h1 with hji _
        subst ja; exact absurd Sym2.eq_swap hne
      · rw [joinCopies_adj_some_some] at hab; rcases hab with ⟨hj, _⟩; subst jb
        refine ⟨fun ⟨_, hx⟩ ↦ ?_, fun ⟨_, hy⟩ ↦ ?_⟩
        · injection hx with h1; injection h1 with hji _
          exact ⟨yb, congrArg some (Prod.ext hji rfl)⟩
        · injection hy with h1; injection h1 with hji _
          exact ⟨xa, congrArg some (Prod.ext hji rfl)⟩
    exact step.trans ih

private def projCopyVert {V : Type*} {m : ℕ} (r : V) (i : Fin m) : Option (Fin m × V) → V
  | some (j, z) => if j = i then z else r
  | none => r

private lemma projCopyWalk {V : Type*} {m : ℕ} {G : SimpleGraph V} {r : V}
    {i : Fin m} {x y : V} {u v : Option (Fin m × V)}
    (hw : ((joinCopies m G r).deleteEdges {s(some (i, x), some (i, y))}).Walk u v) :
    (G.deleteEdges {s(x, y)}).Reachable (projCopyVert r i u) (projCopyVert r i v) := by
  induction hw with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    rw [SimpleGraph.deleteEdges_adj] at hab
    rcases hab with ⟨hab, hne⟩
    rcases a with _ | ⟨ja, xa⟩ <;> rcases b with _ | ⟨jb, yb⟩
    · exact absurd hab (not_joinCopies_adj_none_none m G r)
    · rw [joinCopies_adj_none_some] at hab; subst yb
      dsimp [projCopyVert]; split_ifs <;> exact SimpleGraph.Reachable.refl r
    · rw [joinCopies_adj_some_none] at hab; subst xa
      dsimp [projCopyVert]; split_ifs <;> exact SimpleGraph.Reachable.refl r
    · rw [joinCopies_adj_some_some] at hab; rcases hab with ⟨hj, hadj⟩; subst jb
      dsimp [projCopyVert]
      split_ifs with hji
      · subst ja
        refine SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun hs ↦ hne ?_⟩)
        simpa [Sym2.eq_iff] using hs
      · exact SimpleGraph.Reachable.refl r

/-- If `G` is a tree, then `joinCopies m G r` is a tree. -/
theorem isTree_joinCopies {V : Type*} (m : ℕ) (G : SimpleGraph V) (r : V)
    (hG : G.IsTree) : (joinCopies m G r).IsTree := by
  refine ⟨SimpleGraph.Connected.mk ?_, SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  · have hreach_none : ∀ u, (joinCopies m G r).Reachable none u := by
      rintro (_ | ⟨i, x⟩)
      · exact SimpleGraph.Reachable.refl none
      · exact (SimpleGraph.Adj.reachable ((joinCopies_adj_none_some m G r i r).mpr rfl)).trans
          ((hG.connected r x).map (joinCopiesSomeHom m G r i))
    exact fun u v ↦ (hreach_none u).symm.trans (hreach_none v)
  · intro u v huv
    rw [SimpleGraph.isBridge_iff]
    rintro ⟨w⟩
    rcases u with _ | ⟨iu, xu⟩ <;> rcases v with _ | ⟨iv, yv⟩
    · exact not_joinCopies_adj_none_none m G r huv
    · rw [joinCopies_adj_none_some] at huv; subst yv
      obtain ⟨z, hz⟩ := (reachable_deleteEdges_none_some_false w).mpr ⟨r, rfl⟩
      cases hz
    · rw [joinCopies_adj_some_none] at huv; subst xu
      have hw' : ((joinCopies m G r).deleteEdges {s(none, some (iu, r))}).Walk
          (some (iu, r)) none := by rwa [Sym2.eq_swap] at w
      obtain ⟨z, hz⟩ := (reachable_deleteEdges_none_some_false hw').mp ⟨r, rfl⟩
      cases hz
    · rw [joinCopies_adj_some_some] at huv; rcases huv with ⟨hij, hadj⟩; subst iv
      have hproj := projCopyWalk w
      dsimp [projCopyVert] at hproj
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hproj
      exact SimpleGraph.isBridge_iff.mp
        (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic hadj) hproj

private lemma isTree_appendVertex {V : Type*} (G : SimpleGraph V) (v : V) (hG : G.IsTree) :
    (G.appendVertex v).IsTree := by
  have iso : G.appendVertex v ≃g joinCopies 1 G v :=
    { toFun := fun u ↦ u.map fun x ↦ (0, x)
      invFun := fun u ↦ u.map Prod.snd
      left_inv := fun u ↦ by cases u <;> rfl
      right_inv := fun u ↦ by
        rcases u with _ | ⟨⟨i, hi⟩, x⟩
        · rfl
        · exact congrArg some (Prod.ext (Fin.ext (by omega)).symm rfl)
      map_rel_iff' := by
        rintro (_ | a) (_ | b) <;> simp [SimpleGraph.appendVertex_adj_some_some,
          SimpleGraph.appendVertex_adj_some_none, SimpleGraph.appendVertex_adj_none_some] }
  exact iso.isTree_iff.mpr (isTree_joinCopies 1 G v hG)

/-! ### The tree families $S_{2,t}$, $T_{m,t}$, and $TG_{m,t}$ -/

/-- The starlike tree $S_{2,t}$ obtained by attaching $t$ copies of $P_2$ to a root `none`. -/
@[nolint defsWithUnderscore]
def starlikeTree (t : ℕ) : SimpleGraph (Option (Fin t × Fin 2)) :=
  joinCopies t (SimpleGraph.pathGraph 2) 0

/-- Unfolding identity for `starlikeTree`. -/
lemma starlikeTree_def (t : ℕ) :
    starlikeTree t = joinCopies t (SimpleGraph.pathGraph 2) 0 := by rfl

/-- Adjacency characterization for `starlikeTree t`. -/
@[simp]
lemma starlikeTree_adj (t : ℕ) (u v : Option (Fin t × Fin 2)) :
    (starlikeTree t).Adj u v ↔
      match u, v with
      | none, some (_, x) | some (_, x), none => x = 0
      | some (i, x), some (j, y) => i = j ∧ (SimpleGraph.pathGraph 2).Adj x y
      | none, none => False := by
  rw [starlikeTree_def]
  rcases u with _ | ⟨i, x⟩ <;> rcases v with _ | ⟨j, y⟩ <;> simp

/-- Every starlike graph $S_{2,t}$ is a tree. -/
theorem isTree_starlikeTree (t : ℕ) : (starlikeTree t).IsTree :=
  isTree_joinCopies t (SimpleGraph.pathGraph 2) 0 isTree_pathGraph_two

/-- The tree $T_{m,t}$ with a root `none` attached to $m$ copies of $S_{2,t}$ at their roots. -/
@[nolint defsWithUnderscore]
def tTree (m t : ℕ) : SimpleGraph (Option (Fin m × Option (Fin t × Fin 2))) :=
  joinCopies m (starlikeTree t) none

/-- Unfolding identity for `tTree`. -/
lemma tTree_def (m t : ℕ) :
    tTree m t = joinCopies m (starlikeTree t) none := by rfl

/-- Adjacency characterization for `tTree m t`. -/
@[simp]
lemma tTree_adj (m t : ℕ)
    (u v : Option (Fin m × Option (Fin t × Fin 2))) :
    (tTree m t).Adj u v ↔
      match u, v with
      | none, some (_, x) | some (_, x), none => x = none
      | some (i, x), some (j, y) => i = j ∧ (starlikeTree t).Adj x y
      | none, none => False := by
  rw [tTree_def]
  rcases u with _ | ⟨i, x⟩ <;> rcases v with _ | ⟨j, y⟩ <;> simp

/-- Every $T_{m,t}$ is a tree. -/
theorem isTree_tTree (m t : ℕ) : (tTree m t).IsTree :=
  isTree_joinCopies m (starlikeTree t) none (isTree_starlikeTree t)

/-- The tree $TG_{m,t}$ obtained by joining the roots of $m$ disjoint copies of $T_{3,t}$ to a
new root `none`, together with one additional leaf child `some (Sum.inl ())` of `none`. -/
@[nolint defsWithUnderscore]
def tgTree (m t : ℕ) :
    SimpleGraph (Option (Unit ⊕ (Fin m × Option (Fin 3 × Option (Fin t × Fin 2))))) where
  Adj u v :=
    match u, v with
    | none, some (Sum.inl ()) | some (Sum.inl ()), none => True
    | none, some (Sum.inr (_, x)) | some (Sum.inr (_, x)), none => x = none
    | some (Sum.inr (i, x)), some (Sum.inr (j, y)) => i = j ∧ (tTree 3 t).Adj x y
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with _ | (_ | ⟨i, x⟩) <;> rcases v with _ | (_ | ⟨j, y⟩) <;>
      first | exact h | exact ⟨h.1.symm, (tTree 3 t).symm.symm _ _ h.2⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases u with _ | (_ | ⟨i, x⟩)
    · exact h
    · exact h
    · exact (tTree 3 t).loopless.irrefl x h.2⟩

/-- Adjacency characterization for `tgTree m t`. -/
@[simp]
lemma tgTree_adj (m t : ℕ)
    (u v : Option (Unit ⊕ (Fin m × Option (Fin 3 × Option (Fin t × Fin 2))))) :
    (tgTree m t).Adj u v ↔
      match u, v with
      | none, some (Sum.inl ()) | some (Sum.inl ()), none => True
      | none, some (Sum.inr (_, x)) | some (Sum.inr (_, x)), none => x = none
      | some (Sum.inr (i, x)), some (Sum.inr (j, y)) => i = j ∧ (tTree 3 t).Adj x y
      | _, _ => False := by
  exact Iff.rfl

private def tgTreeAppendIso (m t : ℕ) :
    tgTree m t ≃g (joinCopies m (tTree 3 t) none).appendVertex none where
  toFun
    | none => some none
    | some (Sum.inl ()) => none
    | some (Sum.inr p) => some (some p)
  invFun
    | none => some (Sum.inl ())
    | some none => none
    | some (some p) => some (Sum.inr p)
  left_inv u := by rcases u with _ | (_ | p) <;> rfl
  right_inv v := by rcases v with _ | (_ | p) <;> rfl
  map_rel_iff' {a b} := by
    rcases a with _ | (_ | ⟨ia, xa⟩) <;> rcases b with _ | (_ | ⟨ib, xb⟩) <;>
      simp [SimpleGraph.appendVertex_adj_some_some, SimpleGraph.appendVertex_adj_some_none,
        SimpleGraph.appendVertex_adj_none_some]

/-- Every $TG_{m,t}$ is a tree. -/
theorem isTree_tgTree (m t : ℕ) : (tgTree m t).IsTree :=
  (tgTreeAppendIso m t).isTree_iff.mpr
    (isTree_appendVertex _ none (isTree_joinCopies m (tTree 3 t) none (isTree_tTree 3 t)))

/-- Vertex count of $TG_{m,t}$: $|V(TG_{m,t})| = 2 + m(4 + 6t)$ (for instance, $70$ for
$TG_{2,5}$). -/
theorem tgTree_card (m t : ℕ) :
    Fintype.card (Option (Unit ⊕ (Fin m × Option (Fin 3 × Option (Fin t × Fin 2))))) =
      2 + m * (4 + 6 * t) := by
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_unique, Fintype.card_prod,
    Fintype.card_fin]
  ring

private def tgTreeDeleteNoneIso (m t : ℕ) :
    (tgTree m t).deleteVertex none ≃g
      SimpleGraph.pathGraph 1 ⊕g ((⊥ : SimpleGraph (Fin m)) □ tTree 3 t) where
  toFun
    | ⟨some (Sum.inl ()), _⟩ => Sum.inl 0
    | ⟨some (Sum.inr p), _⟩ => Sum.inr p
    | ⟨none, h⟩ => False.elim (h rfl)
  invFun
    | Sum.inl _ => ⟨some (Sum.inl ()), Option.some_ne_none _⟩
    | Sum.inr p => ⟨some (Sum.inr p), Option.some_ne_none _⟩
  left_inv := fun ⟨u, h⟩ ↦ by rcases u with _ | (_ | p) <;> first | exact False.elim (h rfl) | rfl
  right_inv := fun v ↦ by
    rcases v with ⟨i, hi⟩ | p
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · rfl
  map_rel_iff' {a b} := by
    rcases a with ⟨_ | (_ | ⟨ia, xa⟩), ha⟩
    · exact False.elim (ha rfl)
    · rcases b with ⟨_ | (_ | ⟨ib, xb⟩), hb⟩ <;> first | exact False.elim (hb rfl) | simp
    · rcases b with ⟨_ | (_ | ⟨ib, xb⟩), hb⟩
      · exact False.elim (hb rfl)
      · simp
      · simp [and_comm]

private def tgTreeDeleteClosedNeighborhoodNoneIso (m t : ℕ) :
    (tgTree m t).deleteClosedNeighborhood none ≃g
      (⊥ : SimpleGraph (Fin m)) □ ((⊥ : SimpleGraph (Fin 3)) □ starlikeTree t) where
  toFun
    | ⟨some (Sum.inr (i, some p)), _⟩ => (i, p)
    | ⟨none, h⟩ => False.elim (h (SimpleGraph.self_mem_closedNeighborSet _ none))
    | ⟨some (Sum.inl ()), h⟩ =>
        False.elim (h (SimpleGraph.mem_closedNeighborSet _ _ _ |>.mpr (Or.inr trivial)))
    | ⟨some (Sum.inr (_, none)), h⟩ =>
        False.elim (h (SimpleGraph.mem_closedNeighborSet _ _ _ |>.mpr (Or.inr rfl)))
  invFun q :=
    ⟨some (Sum.inr (q.1, some q.2)), fun h ↦ by
      rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp h with h | h <;>
        exact Option.some_ne_none _ h⟩
  left_inv := fun ⟨u, h⟩ ↦ by
    rcases u with _ | (_ | ⟨i, _ | p⟩)
    · exact False.elim (h (SimpleGraph.self_mem_closedNeighborSet _ none))
    · exact False.elim (h (SimpleGraph.mem_closedNeighborSet _ _ _ |>.mpr (Or.inr trivial)))
    · exact False.elim (h (SimpleGraph.mem_closedNeighborSet _ _ _ |>.mpr (Or.inr rfl)))
    · rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    rcases a with ⟨_ | (_ | ⟨ia, _ | pa⟩), ha⟩
    · exact False.elim (ha (SimpleGraph.self_mem_closedNeighborSet _ none))
    · exact False.elim (ha (SimpleGraph.mem_closedNeighborSet _ _ _ |>.mpr (Or.inr trivial)))
    · exact False.elim (ha (SimpleGraph.mem_closedNeighborSet _ _ _ |>.mpr (Or.inr rfl)))
    · rcases b with ⟨_ | (_ | ⟨ib, _ | pb⟩), hb⟩
      · exact False.elim (hb (SimpleGraph.self_mem_closedNeighborSet _ none))
      · exact False.elim (hb (SimpleGraph.mem_closedNeighborSet _ _ _ |>.mpr (Or.inr trivial)))
      · exact False.elim (hb (SimpleGraph.mem_closedNeighborSet _ _ _ |>.mpr (Or.inr rfl)))
      · simp only [SimpleGraph.boxProd_adj, SimpleGraph.bot_adj, false_and, false_or,
          SimpleGraph.deleteClosedNeighborhood_adj, tgTree_adj, tTree_adj]
        tauto

/-! ### Independence polynomials and independence numbers -/

/-- Independence polynomial of the starlike tree $S_{2,t}$ in terms of $P_2$ and $P_1$. -/
theorem independencePolynomial_starlikeTree (t : ℕ) :
    (starlikeTree t).independencePolynomial =
      (SimpleGraph.pathGraph 2).independencePolynomial ^ t +
        Polynomial.X * (SimpleGraph.pathGraph 1).independencePolynomial ^ t := by
  rw [starlikeTree_def, independencePolynomial_joinCopies,
    pathGraphTwoDeleteZeroIso.independencePolynomial_eq]

/-- Explicit independence polynomial of the starlike tree $S_{2,t}$:
$I(S_{2,t}) = (1 + 2x)^t + x(1 + x)^t$. -/
theorem independencePolynomial_starlikeTree_explicit (t : ℕ) :
    (starlikeTree t).independencePolynomial =
      (1 + 2 * Polynomial.X) ^ t + Polynomial.X * (1 + Polynomial.X) ^ t := by
  rw [independencePolynomial_starlikeTree, independencePolynomial_pathGraph_two,
    independencePolynomial_pathGraph_one]

/-- Independence polynomial of $T_{m,t}$ in terms of $S_{2,t}$ and $P_2$. -/
theorem independencePolynomial_tTree (m t : ℕ) :
    (tTree m t).independencePolynomial =
      (starlikeTree t).independencePolynomial ^ m +
        Polynomial.X * (SimpleGraph.pathGraph 2).independencePolynomial ^ (m * t) := by
  rw [tTree_def, independencePolynomial_joinCopies, starlikeTree_def,
    (deleteVertexJoinCopiesIso t (SimpleGraph.pathGraph 2) 0).independencePolynomial_eq,
    PaperLib.SimpleGraph.independencePolynomial_bot_boxProd, ← pow_mul, mul_comm t m]

/-- Explicit independence polynomial recurrence for $T_{m,t}$:
$I(T_{m,t}) = I(S_{2,t})^m + x(1 + 2x)^{mt}$. -/
theorem independencePolynomial_tTree_explicit (m t : ℕ) :
    (tTree m t).independencePolynomial =
      (starlikeTree t).independencePolynomial ^ m +
        Polynomial.X * (1 + 2 * Polynomial.X) ^ (m * t) := by
  rw [independencePolynomial_tTree, independencePolynomial_pathGraph_two]

private lemma leadingCoeff_independencePolynomial_pos {V : Type*} [Fintype V]
    (G : SimpleGraph V) : 0 < G.independencePolynomial.leadingCoeff := by
  rw [← Polynomial.coeff_natDegree,
    PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
    PaperLib.SimpleGraph.coeff_independencePolynomial]
  exact Nat.cast_pos.mpr (PaperLib.SimpleGraph.indepSetCount_indepNum_pos G)

private lemma natDegree_add_of_pos_leadingCoeff {A B : ℤ[X]} {N : ℕ}
    (hA : A.natDegree = N) (hB : B.natDegree = N)
    (ha : 0 < A.leadingCoeff) (hb : 0 < B.leadingCoeff) :
    (A + B).natDegree = N := by
  refine le_antisymm ((Polynomial.natDegree_add_le A B).trans (max_le hA.le hB.le)) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [Polynomial.coeff_add, ← hA, Polynomial.coeff_natDegree, hA, ← hB,
    Polynomial.coeff_natDegree]
  linarith

/-- The independence number of $S_{2,t}$ is $t + 1$. -/
theorem indepNum_starlikeTree (t : ℕ) : (starlikeTree t).indepNum = t + 1 := by
  rw [← PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
    independencePolynomial_starlikeTree]
  have h1 : ((SimpleGraph.pathGraph 2).independencePolynomial ^ t).natDegree = t := by
    rw [Polynomial.natDegree_pow, PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
      indepNum_pathGraph_two, mul_one]
  have h2 : (Polynomial.X * (SimpleGraph.pathGraph 1).independencePolynomial ^ t).natDegree =
      t + 1 := by
    rw [Polynomial.natDegree_X_mul
        (pow_ne_zero t (PaperLib.SimpleGraph.independencePolynomial_ne_zero _)),
      Polynomial.natDegree_pow, PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
      indepNum_pathGraph_one, mul_one]
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), h2]

/-- For $m \ge 1$, the independence number of $T_{m,t}$ is $m(t + 1)$. -/
theorem indepNum_tTree {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    (tTree m t).indepNum = m * (t + 1) := by
  rw [← PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
    independencePolynomial_tTree]
  set A := (starlikeTree t).independencePolynomial ^ m
  set B := Polynomial.X * (SimpleGraph.pathGraph 2).independencePolynomial ^ (m * t)
  have h1 : A.natDegree = m * (t + 1) := by
    rw [Polynomial.natDegree_pow, PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
      indepNum_starlikeTree]
  have h2 : B.natDegree = m * t + 1 := by
    rw [Polynomial.natDegree_X_mul
        (pow_ne_zero (m * t) (PaperLib.SimpleGraph.independencePolynomial_ne_zero _)),
      Polynomial.natDegree_pow, PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
      indepNum_pathGraph_two, mul_one]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · refine natDegree_add_of_pos_leadingCoeff h1 (by rw [h2]; ring) ?_ ?_
    · rw [Polynomial.leadingCoeff_pow]
      exact pow_pos (leadingCoeff_independencePolynomial_pos _) 1
    · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul,
        Polynomial.leadingCoeff_pow]
      exact pow_pos (leadingCoeff_independencePolynomial_pos _) (1 * t)
  · have hlt : B.natDegree < A.natDegree := by
      rw [h1, h2]
      exact (Nat.add_lt_add_left hm2 (m * t)).trans_eq (by ring)
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h1]

/-- At $m = 0$, $T_{0,t}$ is a single isolated root vertex, so $\alpha(T_{0,t}) = 1$. -/
theorem indepNum_tTree_zero (t : ℕ) : (tTree 0 t).indepNum = 1 := by
  rw [← PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
    independencePolynomial_tTree_explicit 0 t]
  simp only [pow_zero, zero_mul, mul_one]
  rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp),
    Polynomial.natDegree_X]

/-- Counterexample to the unrestricted $m = 0$ boundary case of the formula
$\alpha(T_{m,t}) = m(t + 1)$: $\alpha(T_{0,t}) = 1 \ne 0 \cdot (t + 1)$. -/
theorem indepNum_tTree_zero_ne (t : ℕ) : (tTree 0 t).indepNum ≠ 0 * (t + 1) := by
  rw [indepNum_tTree_zero, zero_mul]
  exact one_ne_zero

/-- Independence polynomial of $TG_{m,t}$:
$I(TG_{m,t}) = I(P_1) I(T_{3,t})^m + x I(S_{2,t})^{3m}$. -/
theorem independencePolynomial_tgTree (m t : ℕ) :
    (tgTree m t).independencePolynomial =
      (SimpleGraph.pathGraph 1).independencePolynomial *
          (tTree 3 t).independencePolynomial ^ m +
        Polynomial.X * (starlikeTree t).independencePolynomial ^ (3 * m) := by
  classical
  rw [PaperLib.SimpleGraph.independencePolynomial_eq_deleteVertex_add_X_mul_deleteClosedNeighborhood
    _ none,
    (tgTreeDeleteNoneIso m t).independencePolynomial_eq,
    (tgTreeDeleteClosedNeighborhoodNoneIso m t).independencePolynomial_eq,
    PaperLib.SimpleGraph.independencePolynomial_sum,
    PaperLib.SimpleGraph.independencePolynomial_bot_boxProd,
    PaperLib.SimpleGraph.independencePolynomial_bot_boxProd,
    PaperLib.SimpleGraph.independencePolynomial_bot_boxProd, ← pow_mul]

/-- The independence number of $TG_{m,t}$ is $3(t + 1)m + 1$ for all $m, t \ge 0$. -/
theorem indepNum_tgTree (m t : ℕ) :
    (tgTree m t).indepNum = 3 * (t + 1) * m + 1 := by
  rw [← PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
    independencePolynomial_tgTree]
  refine natDegree_add_of_pos_leadingCoeff ?_ ?_ ?_ ?_
  · rw [Polynomial.natDegree_mul (PaperLib.SimpleGraph.independencePolynomial_ne_zero _)
        (pow_ne_zero m (PaperLib.SimpleGraph.independencePolynomial_ne_zero _)),
      PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum, indepNum_pathGraph_one,
      Polynomial.natDegree_pow, PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
      indepNum_tTree (by omega) t]
    ring
  · rw [Polynomial.natDegree_X_mul
        (pow_ne_zero (3 * m) (PaperLib.SimpleGraph.independencePolynomial_ne_zero _)),
      Polynomial.natDegree_pow, PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
      indepNum_starlikeTree]
    ring
  · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow]
    exact mul_pos (leadingCoeff_independencePolynomial_pos _)
      (pow_pos (leadingCoeff_independencePolynomial_pos _) m)
  · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul,
      Polynomial.leadingCoeff_pow]
    exact pow_pos (leadingCoeff_independencePolynomial_pos _) (3 * m)

/-! ### Reflected polynomials and reflected independence coefficients -/

private lemma reflect_shift {R : Type*} [Semiring R] (q : R[X]) {d N : ℕ}
    (hd : q.natDegree ≤ d) (hdN : d ≤ N) :
    Polynomial.reflect N q = Polynomial.X ^ (N - d) * Polynomial.reflect d q := by
  ext k
  rw [Polynomial.coeff_reflect, Polynomial.coeff_X_pow_mul']
  split_ifs with hk
  · rw [Polynomial.coeff_reflect]
    by_cases hkN : k ≤ N
    · rw [Polynomial.revAt_le hkN, Polynomial.revAt_le (by omega)]
      exact congrArg q.coeff (by omega)
    · rw [Polynomial.revAt_eq_self_of_lt (by omega), Polynomial.revAt_eq_self_of_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  · push Not at hk
    rw [Polynomial.revAt_le (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Additive property of polynomial reflection (`Polynomial.reverse`): if
$\deg(p + q) = \deg p$, then $R(p + q) = R p + x^{\deg p - \deg q} R q$. -/
theorem reverse_add_of_natDegree_eq {R : Type*} [Semiring R] {p q : R[X]}
    (h : (p + q).natDegree = p.natDegree) :
    (p + q).reverse = p.reverse + Polynomial.X ^ (p.natDegree - q.natDegree) * q.reverse := by
  by_cases hq : q = 0
  · simp [hq]
  · have hqp : q.natDegree ≤ p.natDegree := by
      by_contra hlt; push Not at hlt
      have := Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt; omega
    calc
      (p + q).reverse = Polynomial.reflect p.natDegree (p + q) := by rw [Polynomial.reverse, h]
      _ = Polynomial.reflect p.natDegree p + Polynomial.reflect p.natDegree q :=
          Polynomial.reflect_add p q p.natDegree
      _ = p.reverse + Polynomial.X ^ (p.natDegree - q.natDegree) * q.reverse := by
          rw [reflect_shift q le_rfl hqp]; rfl

private lemma reverse_pow_of_domain {R : Type*} [Semiring R] [NoZeroDivisors R]
    (p : R[X]) (n : ℕ) : (p ^ n).reverse = p.reverse ^ n := by
  induction n with
  | zero => simp [Polynomial.reverse, Polynomial.reflect_one]
  | succ n ih => rw [pow_succ, Polynomial.reverse_mul_of_domain, ih, pow_succ]

private lemma reverse_one_add_X : (1 + Polynomial.X : ℤ[X]).reverse = Polynomial.X + 1 := by
  have hX : (Polynomial.X : ℤ[X]).reverse = 1 := by
    calc (Polynomial.X : ℤ[X]).reverse
      _ = (Polynomial.C (1 : ℤ) * Polynomial.X).reverse := by simp
      _ = (Polynomial.C (1 : ℤ)).reverse := Polynomial.reverse_mul_X _
      _ = 1 := by rw [Polynomial.reverse_C]; simp
  rw [add_comm, show (1 : ℤ[X]) = Polynomial.C (1 : ℤ) by simp, Polynomial.reverse_add_C,
    Polynomial.natDegree_X, pow_one, hX]
  simp [add_comm]

private lemma reverse_one_add_two_X :
    (1 + 2 * Polynomial.X : ℤ[X]).reverse = Polynomial.X + 2 := by
  have h2X : (2 * Polynomial.X : ℤ[X]).natDegree = 1 := by
    rw [show (2 : ℤ[X]) = Polynomial.C (2 : ℤ) by simp, Polynomial.natDegree_C_mul (by norm_num),
      Polynomial.natDegree_X]
  have h2 : (2 : ℤ[X]).reverse = 2 := by
    calc (2 : ℤ[X]).reverse
      _ = (Polynomial.C (2 : ℤ)).reverse := by simp
      _ = 2 := by rw [Polynomial.reverse_C]; simp
  rw [add_comm, show (1 : ℤ[X]) = Polynomial.C (1 : ℤ) by simp, Polynomial.reverse_add_C, h2X,
    pow_one, Polynomial.reverse_mul_X, h2]
  simp [add_comm]

/-- The coefficient $c_k(m,t)$ of $x^k$ in the reflected independence polynomial
$R I(TG_{m,t})$. -/
@[nolint defsWithUnderscore]
noncomputable def reflectedCoeff (m t k : ℕ) : ℤ :=
  (tgTree m t).independencePolynomial.reverse.coeff k

/-- Unfolding identity for `reflectedCoeff`. -/
lemma reflectedCoeff_def (m t k : ℕ) :
    reflectedCoeff m t k = (tgTree m t).independencePolynomial.reverse.coeff k := by rfl

/-- Expressing $c_k(m,t)$ directly in terms of independent-set counts near $\alpha(TG_{m,t})$. -/
theorem reflectedCoeff_eq_indepSetCount {m t k : ℕ} (hk : k ≤ 3 * (t + 1) * m + 1) :
    reflectedCoeff m t k = ((tgTree m t).indepSetCount (3 * (t + 1) * m + 1 - k) : ℤ) := by
  rw [reflectedCoeff_def, Polynomial.coeff_reverse,
    PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum, indepNum_tgTree,
    Polynomial.revAt_le hk, PaperLib.SimpleGraph.coeff_independencePolynomial]

/-- Every reflected independence coefficient $c_k(m,t)$ is nonnegative. -/
theorem reflectedCoeff_nonneg (m t k : ℕ) : 0 ≤ reflectedCoeff m t k := by
  rw [reflectedCoeff_def, Polynomial.coeff_reverse,
    PaperLib.SimpleGraph.coeff_independencePolynomial]
  exact Nat.cast_nonneg _

/-- Reflected independence polynomial of $S_{2,t}$:
$R I(S_{2,t}) = (x + 1)^t + x(x + 2)^t$. -/
theorem reverse_independencePolynomial_starlikeTree (t : ℕ) :
    (starlikeTree t).independencePolynomial.reverse =
      (Polynomial.X + 1) ^ t + Polynomial.X * (Polynomial.X + 2) ^ t := by
  have hp2 : (1 + 2 * Polynomial.X : ℤ[X]).natDegree = 1 := by
    rw [← independencePolynomial_pathGraph_two,
      PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum, indepNum_pathGraph_two]
  have hd1 : ((1 + 2 * Polynomial.X : ℤ[X]) ^ t).natDegree = t := by
    rw [Polynomial.natDegree_pow, hp2, mul_one]
  have hd2 : (Polynomial.X * (1 + Polynomial.X : ℤ[X]) ^ t).natDegree = t + 1 := by
    rw [← independencePolynomial_pathGraph_one,
      Polynomial.natDegree_X_mul
        (pow_ne_zero t (PaperLib.SimpleGraph.independencePolynomial_ne_zero _)),
      Polynomial.natDegree_pow, PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
      indepNum_pathGraph_one, mul_one]
  have hsum : (Polynomial.X * (1 + Polynomial.X : ℤ[X]) ^ t +
      (1 + 2 * Polynomial.X : ℤ[X]) ^ t).natDegree =
      (Polynomial.X * (1 + Polynomial.X : ℤ[X]) ^ t).natDegree :=
    Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)
  rw [independencePolynomial_starlikeTree_explicit, add_comm, reverse_add_of_natDegree_eq hsum,
    hd2, hd1, Nat.add_sub_cancel_left, pow_one, Polynomial.reverse_X_mul,
    reverse_pow_of_domain, reverse_pow_of_domain, reverse_one_add_X, reverse_one_add_two_X]

/-- Reflected independence polynomial of $T_{3,t}$:
$R I(T_{3,t}) = R I(S_{2,t})^3 + x^2 (x + 2)^{3t}$. -/
theorem reverse_independencePolynomial_tTree_three (t : ℕ) :
    (tTree 3 t).independencePolynomial.reverse =
      (starlikeTree t).independencePolynomial.reverse ^ 3 +
        Polynomial.X ^ 2 * (Polynomial.X + 2) ^ (3 * t) := by
  have hd1 : ((starlikeTree t).independencePolynomial ^ 3).natDegree = 3 * (t + 1) := by
    rw [Polynomial.natDegree_pow, PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
      indepNum_starlikeTree]
  have hd2 : (Polynomial.X * (1 + 2 * Polynomial.X : ℤ[X]) ^ (3 * t)).natDegree = 3 * t + 1 := by
    rw [← independencePolynomial_pathGraph_two,
      Polynomial.natDegree_X_mul
        (pow_ne_zero (3 * t) (PaperLib.SimpleGraph.independencePolynomial_ne_zero _)),
      Polynomial.natDegree_pow, PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
      indepNum_pathGraph_two, mul_one]
  have hsum : ((starlikeTree t).independencePolynomial ^ 3 +
      Polynomial.X * (1 + 2 * Polynomial.X) ^ (3 * t)).natDegree =
      ((starlikeTree t).independencePolynomial ^ 3).natDegree := by
    rw [← independencePolynomial_tTree_explicit 3 t,
      PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
      indepNum_tTree (by omega) t, hd1]
  rw [independencePolynomial_tTree_explicit 3 t, reverse_add_of_natDegree_eq hsum,
    hd1, hd2, show 3 * (t + 1) - (3 * t + 1) = 2 by omega,
    reverse_pow_of_domain, Polynomial.reverse_X_mul, reverse_pow_of_domain,
    reverse_one_add_two_X]

/-- Reflected independence polynomial of $TG_{m,t}$:
$R I(TG_{m,t}) = (x + 1) R I(T_{3,t})^m + R I(S_{2,t})^{3m}$. -/
theorem reverse_independencePolynomial_tgTree (m t : ℕ) :
    (tgTree m t).independencePolynomial.reverse =
      (Polynomial.X + 1) * (tTree 3 t).independencePolynomial.reverse ^ m +
        (starlikeTree t).independencePolynomial.reverse ^ (3 * m) := by
  have hd1 : ((SimpleGraph.pathGraph 1).independencePolynomial *
      (tTree 3 t).independencePolynomial ^ m).natDegree = 3 * (t + 1) * m + 1 := by
    rw [Polynomial.natDegree_mul (PaperLib.SimpleGraph.independencePolynomial_ne_zero _)
        (pow_ne_zero m (PaperLib.SimpleGraph.independencePolynomial_ne_zero _)),
      PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum, indepNum_pathGraph_one,
      Polynomial.natDegree_pow, PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
      indepNum_tTree (by omega) t]
    ring
  have hd2 : (Polynomial.X * (starlikeTree t).independencePolynomial ^ (3 * m)).natDegree =
      3 * (t + 1) * m + 1 := by
    rw [Polynomial.natDegree_X_mul
        (pow_ne_zero (3 * m) (PaperLib.SimpleGraph.independencePolynomial_ne_zero _)),
      Polynomial.natDegree_pow, PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
      indepNum_starlikeTree]
    ring
  have hsum : ((SimpleGraph.pathGraph 1).independencePolynomial *
      (tTree 3 t).independencePolynomial ^ m +
      Polynomial.X * (starlikeTree t).independencePolynomial ^ (3 * m)).natDegree =
      ((SimpleGraph.pathGraph 1).independencePolynomial *
        (tTree 3 t).independencePolynomial ^ m).natDegree := by
    rw [← independencePolynomial_tgTree,
      PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
      indepNum_tgTree, hd1]
  rw [independencePolynomial_tgTree, reverse_add_of_natDegree_eq hsum, hd1, hd2,
    Nat.sub_self, pow_zero, one_mul, Polynomial.reverse_mul_of_domain,
    independencePolynomial_pathGraph_one, reverse_one_add_X, reverse_pow_of_domain,
    Polynomial.reverse_X_mul, reverse_pow_of_domain]

end Papers.arxiv_2511_00334
