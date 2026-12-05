module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18584.Defs
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Weighted Treedepth on 1-Subdivided Stars (Theorem 3)

This module formalizes Section 2.2 of Dirks–Schirrmacher–Siebertz–Vigny (`main.tex:402-705`):
Weighted Treedepth is polynomial-time solvable on 1-subdivided stars.

## Main definitions

* `Papers.arxiv_2510_18584.StarVertex`, `Papers.arxiv_2510_18584.oneSubdividedStar`:
  1-subdivided star with central vertex `a`, `n` neighbors `b_i`, and private leaves `c_i`.
* `Papers.arxiv_2510_18584.starDecompOfList`, `Papers.arxiv_2510_18584.starCandidateDecomp`:
  canonical treedepth decompositions placing a chain `L` (resp. prefix `b_0, …, b_{i-1}`) above `a`.
* `Papers.arxiv_2510_18584.SubdividedStarInstance`,
  `Papers.arxiv_2510_18584.WeightedSubdividedStarTreedepth`: decision problem on weighted
  1-subdivided stars with binary weights.

## Main results

* `Papers.arxiv_2510_18584.claim_star_above_ordered` (Claim 1, `main.tex:517-615`): swapping an
  inverted adjacent pair above `a` does not increase weighted depth.
* `Papers.arxiv_2510_18584.claim_star_above_prefix` (Claim 2, `main.tex:619-701`): moving the
  bottom vertex above `a` below `a` when a smaller-indexed branch lies below `a` does not increase
  weighted depth.
* `Papers.arxiv_2510_18584.weightedTreedepth_oneSubdividedStar_le_iff`: on a sorted 1-subdivided
  star, `weightedTreedepth` is achieved by one of the `n + 1` candidate decompositions
  `T_0, …, T_n`.
* `Papers.arxiv_2510_18584.WeightedSubdividedStarTreedepth_mem_P`,
  `Papers.arxiv_2510_18584.theorem_td_subdivided_star`: Theorem 3 (`main.tex:414-705`).

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1-subdivided stars and canonical decompositions -/

/-- Vertices of a 1-subdivided star with `n` branches (`main.tex:484-488`): central vertex `a`,
subdivision vertices `b_i`, and private leaf neighbors `c_i`. -/
inductive StarVertex (n : ℕ) where
  | center
  | mid (i : Fin n)
  | leaf (i : Fin n)
  deriving DecidableEq

/-- Equivalence `StarVertex n ≃ Unit ⊕ Fin n ⊕ Fin n`. -/
def starVertexEquiv (n : ℕ) : StarVertex n ≃ Unit ⊕ Fin n ⊕ Fin n where
  toFun
    | .center => Sum.inl ()
    | .mid i => Sum.inr (Sum.inl i)
    | .leaf i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl () => .center
    | Sum.inr (Sum.inl i) => .mid i
    | Sum.inr (Sum.inr i) => .leaf i
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨⟩ | i | i <;> rfl

instance instFintypeStarVertex (n : ℕ) : Fintype (StarVertex n) :=
  Fintype.ofEquiv (Unit ⊕ Fin n ⊕ Fin n) (starVertexEquiv n).symm

/-- The 1-subdivided star with `n` branches (`main.tex:418-488`). -/
def oneSubdividedStar (n : ℕ) : SimpleGraph (StarVertex n) where
  Adj u v :=
    match u, v with
    | .center, .mid _ => True
    | .mid _, .center => True
    | .mid i, .leaf j => i = j
    | .leaf i, .mid j => i = j
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

theorem oneSubdividedStar_adj_center_mid {n : ℕ} (i : Fin n) :
    (oneSubdividedStar n).Adj .center (.mid i) := by trivial

theorem oneSubdividedStar_adj_mid_leaf {n : ℕ} (i : Fin n) :
    (oneSubdividedStar n).Adj (.mid i) (.leaf i) := by rfl

/-- Branch-sortedness predicate (`main.tex:489`): leaf weights `w(c_i)` are nonincreasing in `i`,
with ties broken by nondecreasing `w(b_i)`. -/
def IsSortedStarWeights {n : ℕ} (w : StarVertex n → ℕ) : Prop :=
  ∀ i j : Fin n, i ≤ j →
    w (.leaf j) ≤ w (.leaf i) ∧ (w (.leaf i) = w (.leaf j) → w (.mid i) ≤ w (.mid j))

/-- Order on branch indices induced by placing chain `L` above `center`. -/
private def starMidLe {n : ℕ} (L : List (Fin n)) (i j : Fin n) : Prop :=
  (i ∈ L ∧ ((j ∈ L ∧ L.idxOf i ≤ L.idxOf j) ∨ j ∉ L)) ∨ (i ∉ L ∧ i = j)

/-- Partial order relation placing the `mid` vertices in `L` as a chain above `center`, all
remaining `mid` vertices as parallel children of `center`, and each `leaf i` directly below
`mid i`. -/
private def starOrderLe {n : ℕ} (L : List (Fin n)) (u v : StarVertex n) : Prop :=
  match u, v with
  | .mid i, .mid j => starMidLe L i j
  | .mid i, .center => i ∈ L
  | .mid i, .leaf j => starMidLe L i j
  | .center, .center => True
  | .center, .mid j => j ∉ L
  | .center, .leaf j => j ∉ L
  | .leaf i, .leaf j => i = j
  | _, _ => False

private theorem idxOf_inj_of_mem {α : Type*} [DecidableEq α] {L : List α} {a b : α}
    (ha : a ∈ L) (hb : b ∈ L) (heq : L.idxOf a = L.idxOf b) : a = b := by
  have ha_lt : L.idxOf a < L.length := List.idxOf_lt_length_iff.mpr ha
  have hb_lt : L.idxOf b < L.length := List.idxOf_lt_length_iff.mpr hb
  rw [← List.getElem_idxOf ha_lt, ← List.getElem_idxOf hb_lt]; simp [heq]

private theorem starMidLe_trans {n : ℕ} {L : List (Fin n)} {i j k : Fin n}
    (hij : starMidLe L i j) (hjk : starMidLe L j k) : starMidLe L i k := by
  rcases hij with ⟨hi, ⟨hj, h1⟩ | hj⟩ | ⟨hi, rfl⟩
  · rcases hjk with ⟨_, ⟨hk, h2⟩ | hk⟩ | ⟨hj', _⟩
    · exact Or.inl ⟨hi, Or.inl ⟨hk, h1.trans h2⟩⟩
    · exact Or.inl ⟨hi, Or.inr hk⟩
    · exact False.elim (hj' hj)
  · rcases hjk with ⟨hj', _⟩ | ⟨_, rfl⟩
    · exact False.elim (hj hj')
    · exact Or.inl ⟨hi, Or.inr hj⟩
  · rcases hjk with ⟨hi', _⟩ | ⟨_, rfl⟩
    · exact False.elim (hi hi')
    · exact Or.inr ⟨hi, rfl⟩

private theorem starMidLe_total_of_le {n : ℕ} {L : List (Fin n)} {i j k : Fin n}
    (hik : starMidLe L i k) (hjk : starMidLe L j k) : starMidLe L i j ∨ starMidLe L j i := by
  rcases hik with ⟨hi, ⟨hk, _⟩ | hk⟩ | ⟨hi, rfl⟩
  · rcases hjk with ⟨hj, ⟨_, _⟩ | hk'⟩ | ⟨hj, rfl⟩
    · rcases le_total (L.idxOf i) (L.idxOf j) with h | h
      · exact Or.inl (Or.inl ⟨hi, Or.inl ⟨hj, h⟩⟩)
      · exact Or.inr (Or.inl ⟨hj, Or.inl ⟨hi, h⟩⟩)
    · exact False.elim (hk' hk)
    · exact False.elim (hj hk)
  · rcases hjk with ⟨hj, ⟨hk', _⟩ | _⟩ | ⟨hj, rfl⟩
    · exact False.elim (hk hk')
    · rcases le_total (L.idxOf i) (L.idxOf j) with h | h
      · exact Or.inl (Or.inl ⟨hi, Or.inl ⟨hj, h⟩⟩)
      · exact Or.inr (Or.inl ⟨hj, Or.inl ⟨hi, h⟩⟩)
    · exact Or.inl (Or.inl ⟨hi, Or.inr hj⟩)
  · rcases hjk with ⟨hj, _⟩ | ⟨_, rfl⟩
    · exact Or.inr (Or.inl ⟨hj, Or.inr hi⟩)
    · exact Or.inl (Or.inr ⟨hi, rfl⟩)

/-- Canonical treedepth decomposition of `oneSubdividedStar n` induced by a chain `L` of `b`-indices
placed above `center`. -/
def starDecompOfList {n : ℕ} (L : List (Fin n)) : ForestOrder (StarVertex n) where
  le := starOrderLe L
  lt u v := starOrderLe L u v ∧ ¬ starOrderLe L v u
  le_refl u := by
    cases u with
    | center => trivial
    | mid i =>
      by_cases hi : i ∈ L
      · exact Or.inl ⟨hi, Or.inl ⟨hi, le_rfl⟩⟩
      · exact Or.inr ⟨hi, rfl⟩
    | leaf i => rfl
  le_trans u v z huv hvz := by
    cases u with
    | center =>
      cases v with
      | center => exact hvz
      | mid i =>
        cases z with
        | center => exact False.elim (huv hvz)
        | mid j | leaf j =>
          rcases hvz with ⟨hi, _⟩ | ⟨_, rfl⟩
          · exact False.elim (huv hi)
          · exact huv
      | leaf i =>
        cases z with
        | center | mid _ => exact False.elim hvz
        | leaf k => subst hvz; exact huv
    | mid i =>
      cases v with
      | center =>
        cases z with
        | center => exact huv
        | mid j | leaf j => exact Or.inl ⟨huv, Or.inr hvz⟩
      | mid j =>
        cases z with
        | center =>
          rcases huv with ⟨hi, ⟨_, _⟩ | hj⟩ | ⟨hi, rfl⟩
          · exact hi
          · exact False.elim (hj hvz)
          · exact False.elim (hi hvz)
        | mid k | leaf k => exact starMidLe_trans huv hvz
      | leaf j =>
        cases z with
        | center | mid _ => exact False.elim hvz
        | leaf k => subst hvz; exact huv
    | leaf i =>
      cases v with
      | center | mid _ => exact False.elim huv
      | leaf j =>
        cases z with
        | center | mid _ => exact False.elim hvz
        | leaf k => exact huv.trans hvz
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm u v huv hvu := by
    cases u with
    | center =>
      cases v with
      | center => rfl
      | mid _ => exact False.elim (huv hvu)
      | leaf _ => exact False.elim hvu
    | mid i =>
      cases v with
      | center => exact False.elim (hvu huv)
      | mid j =>
        congr 1
        rcases huv with ⟨hi, ⟨hj, hij⟩ | hj⟩ | ⟨hi, rfl⟩
        · rcases hvu with ⟨_, ⟨_, hji⟩ | hi'⟩ | ⟨hj', _⟩
          · exact idxOf_inj_of_mem hi hj (le_antisymm hij hji)
          · exact False.elim (hi' hi)
          · exact False.elim (hj' hj)
        · rcases hvu with ⟨hj', _⟩ | ⟨_, rfl⟩
          · exact False.elim (hj hj')
          · rfl
        · rfl
      | leaf _ => exact False.elim hvu
    | leaf i =>
      cases v with
      | center | mid _ => exact False.elim huv
      | leaf _ => congr 1
  le_total_of_le u z v huv hzv := by
    cases u with
    | center =>
      cases z with
      | center => exact Or.inl trivial
      | mid j =>
        cases v with
        | center => exact Or.inr hzv
        | mid k | leaf k =>
          rcases hzv with ⟨hj, _⟩ | ⟨_, rfl⟩
          · exact Or.inr hj
          · exact Or.inl huv
      | leaf j =>
        cases v with
        | center | mid _ => exact False.elim hzv
        | leaf k => subst hzv; exact Or.inl huv
    | mid i =>
      cases z with
      | center =>
        cases v with
        | center => exact Or.inl huv
        | mid k | leaf k =>
          rcases huv with ⟨hi, _⟩ | ⟨_, rfl⟩
          · exact Or.inl hi
          · exact Or.inr hzv
      | mid j =>
        cases v with
        | center =>
          rcases le_total (L.idxOf i) (L.idxOf j) with h | h
          · exact Or.inl (Or.inl ⟨huv, Or.inl ⟨hzv, h⟩⟩)
          · exact Or.inr (Or.inl ⟨hzv, Or.inl ⟨huv, h⟩⟩)
        | mid k | leaf k => exact starMidLe_total_of_le huv hzv
      | leaf j =>
        cases v with
        | center | mid _ => exact False.elim hzv
        | leaf k => subst hzv; exact Or.inl huv
    | leaf i =>
      cases v with
      | center | mid _ => exact False.elim huv
      | leaf k =>
        subst huv
        cases z with
        | center | mid _ => exact Or.inr hzv
        | leaf _ => subst hzv; exact Or.inl rfl

private theorem starDecompOfList_le {n : ℕ} (L : List (Fin n)) (u v : StarVertex n) :
    (starDecompOfList L).le u v ↔ starOrderLe L u v := Iff.rfl

theorem isTreedepthDecomposition_starDecompOfList {n : ℕ} (L : List (Fin n)) :
    IsTreedepthDecomposition (oneSubdividedStar n) (starDecompOfList L) := by
  rw [isTreedepthDecomposition_iff]
  intro u v hadj
  simp only [starDecompOfList_le, starOrderLe]
  cases u with
  | center =>
    cases v with
    | center => exact False.elim hadj
    | mid i => by_cases hi : i ∈ L <;> [exact Or.inr hi; exact Or.inl hi]
    | leaf i => exact False.elim hadj
  | mid i =>
    cases v with
    | center => by_cases hi : i ∈ L <;> [exact Or.inl hi; exact Or.inr hi]
    | mid j => exact False.elim hadj
    | leaf j =>
      change i = j at hadj; subst hadj
      by_cases hi : i ∈ L
      · exact Or.inl (Or.inl ⟨hi, Or.inl ⟨hi, le_rfl⟩⟩)
      · exact Or.inl (Or.inr ⟨hi, rfl⟩)
  | leaf i =>
    cases v with
    | center => exact False.elim hadj
    | mid j =>
      change i = j at hadj; subst hadj
      by_cases hi : i ∈ L
      · exact Or.inr (Or.inl ⟨hi, Or.inl ⟨hi, le_rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨hi, rfl⟩)
    | leaf j => exact False.elim hadj

/-- The `i`-th candidate decomposition `T_i` (`main.tex:491-495`, `0 ≤ i ≤ n`): places
`b_0 ≤ … ≤ b_{i-1} ≤ a`, all `b_j` (`j ≥ i`) below `a`, and every `c_j` below `b_j`. -/
def starCandidateDecomp (n i : ℕ) : ForestOrder (StarVertex n) :=
  starDecompOfList ((List.finRange n).take i)

theorem isTreedepthDecomposition_starCandidateDecomp (n i : ℕ) :
    IsTreedepthDecomposition (oneSubdividedStar n) (starCandidateDecomp n i) :=
  isTreedepthDecomposition_starDecompOfList _

/-! ### Canonicalization, Claim 1, Claim 2, and Optimality -/

/-- Any treedepth decomposition `T` of `oneSubdividedStar n` can be canonicalized to a
`starDecompOfList L` (with `L.Nodup`) without increasing weighted depth (`main.tex:501-510`). -/
theorem exists_starDecompOfList_le {n : ℕ} {w : StarVertex n → ℕ} {T : ForestOrder (StarVertex n)}
    (hT : IsTreedepthDecomposition (oneSubdividedStar n) T) :
    ∃ L : List (Fin n), L.Nodup ∧ weightedDepth (starDecompOfList L) w ≤ weightedDepth T w := by
  classical
  let above : Finset (Fin n) := Finset.univ.filter fun i => T.le (.mid i) .center
  have hlin : ∀ i ∈ above, ∀ j ∈ above,
      T.le (.mid i) (.mid j) ↔ T.level (.mid i) ≤ T.level (.mid j) := fun _ hi _ hj =>
    ⟨T.level_le_of_le, T.le_of_le_of_le_of_level_le (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hj).2⟩
  let r : Fin n → Fin n → Prop := fun i j =>
    T.level (.mid i) < T.level (.mid j) ∨ (T.level (.mid i) = T.level (.mid j) ∧ i ≤ j)
  have : IsTrans (Fin n) r := ⟨fun _ _ _ h1 h2 => by
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, le_trans l1 l2⟩⟩
  have : Std.Antisymm r := ⟨fun _ _ h1 h2 => by
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd (e2 ▸ h1) (lt_irrefl _)
    · exact absurd (e1 ▸ h2) (lt_irrefl _)
    · exact le_antisymm l1 l2⟩
  have : Std.Total r := ⟨fun a b => by
    rcases lt_trichotomy (T.level (.mid a)) (T.level (.mid b)) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨h, hab⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
    · exact Or.inr (Or.inl h)⟩
  let L : List (Fin n) := above.sort r
  have hnd : L.Nodup := above.sort_nodup r
  have hmemL : ∀ i : Fin n, i ∈ L ↔ T.le (.mid i) .center := fun i => by
    simp only [L, Finset.mem_sort, above, Finset.mem_filter, Finset.mem_univ, true_and]
  have hord : ∀ i j : Fin n, i ∈ L → j ∈ L → L.idxOf i ≤ L.idxOf j → T.le (.mid i) (.mid j) := by
    intro i j hi hj hidx
    have hsorted : L.Pairwise r := above.pairwise_sort r
    have hpi : L.idxOf i < L.length := List.idxOf_lt_length_iff.mpr hi
    have hpj : L.idxOf j < L.length := List.idxOf_lt_length_iff.mpr hj
    have hlev : T.level (.mid i) ≤ T.level (.mid j) := by
      rcases eq_or_lt_of_le hidx with heq | hlt
      · rw [idxOf_inj_of_mem hi hj heq]
      · have hrel := List.pairwise_iff_getElem.mp hsorted (L.idxOf i) (L.idxOf j) hpi hpj hlt
        rw [List.getElem_idxOf hpi, List.getElem_idxOf hpj] at hrel
        rcases hrel with h | ⟨h, _⟩ <;> omega
    exact (hlin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmemL i).mp hi⟩)
      j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmemL j).mp hj⟩)).mpr hlev
  refine ⟨L, hnd, ?_⟩
  rw [weightedDepth_le_iff]
  intro v
  have hsub_le : ∀ z : StarVertex n,
      (starDecompOfList L).closedAncestors v ⊆ T.closedAncestors z →
      pathWeight (starDecompOfList L) w v ≤ weightedDepth T w := fun z hsub => by
    rw [pathWeight_eq_sum]
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    rw [← pathWeight_eq_sum]
    exact pathWeight_le_weightedDepth T w z
  cases v with
  | center =>
    refine hsub_le .center fun u hu => ?_
    rw [ForestOrder.mem_closedAncestors, starDecompOfList_le] at hu
    rw [ForestOrder.mem_closedAncestors]
    cases u with
    | center => exact T.le_refl _
    | mid i => exact (hmemL i).mp hu
    | leaf i => exact False.elim hu
  | mid i =>
    by_cases hi : i ∈ L
    · refine hsub_le (.mid i) fun u hu => ?_
      rw [ForestOrder.mem_closedAncestors, starDecompOfList_le] at hu
      rw [ForestOrder.mem_closedAncestors]
      cases u with
      | center => exact False.elim (hu hi)
      | mid j =>
        rcases hu with ⟨hj, ⟨_, hji⟩ | hi'⟩ | ⟨_, rfl⟩
        · exact hord j i hj hi hji
        · exact False.elim (hi' hi)
        · exact T.le_refl _
      | leaf _ => exact False.elim hu
    · have hci : T.le .center (.mid i) := by
        rcases (isTreedepthDecomposition_iff.mp hT) (oneSubdividedStar_adj_center_mid i) with h | h
        · exact h
        · exact False.elim (hi ((hmemL i).mpr h))
      refine hsub_le (.mid i) fun u hu => ?_
      rw [ForestOrder.mem_closedAncestors, starDecompOfList_le] at hu
      rw [ForestOrder.mem_closedAncestors]
      cases u with
      | center => exact hci
      | mid j =>
        rcases hu with ⟨hj, _⟩ | ⟨_, rfl⟩
        · exact T.le_trans _ .center _ ((hmemL j).mp hj) hci
        · exact T.le_refl _
      | leaf _ => exact False.elim hu
  | leaf i =>
    have hadj_ml : T.le (.mid i) (.leaf i) ∨ T.le (.leaf i) (.mid i) :=
      (isTreedepthDecomposition_iff.mp hT) (oneSubdividedStar_adj_mid_leaf i)
    by_cases hi : i ∈ L
    · rcases hadj_ml with hml | hlm
      · refine hsub_le (.leaf i) fun u hu => ?_
        rw [ForestOrder.mem_closedAncestors, starDecompOfList_le] at hu
        rw [ForestOrder.mem_closedAncestors]
        cases u with
        | center => exact False.elim (hu hi)
        | mid j =>
          rcases hu with ⟨hj, ⟨_, hji⟩ | hi'⟩ | ⟨_, rfl⟩
          · exact T.le_trans _ (.mid i) _ (hord j i hj hi hji) hml
          · exact False.elim (hi' hi)
          · exact hml
        | leaf j => subst hu; exact T.le_refl _
      · refine hsub_le (.mid i) fun u hu => ?_
        rw [ForestOrder.mem_closedAncestors, starDecompOfList_le] at hu
        rw [ForestOrder.mem_closedAncestors]
        cases u with
        | center => exact False.elim (hu hi)
        | mid j =>
          rcases hu with ⟨hj, ⟨_, hji⟩ | hi'⟩ | ⟨_, rfl⟩
          · exact hord j i hj hi hji
          · exact False.elim (hi' hi)
          · exact T.le_refl _
        | leaf j => subst hu; exact hlm
    · have hci : T.le .center (.mid i) := by
        rcases (isTreedepthDecomposition_iff.mp hT) (oneSubdividedStar_adj_center_mid i) with h | h
        · exact h
        · exact False.elim (hi ((hmemL i).mpr h))
      rcases hadj_ml with hml | hlm
      · refine hsub_le (.leaf i) fun u hu => ?_
        rw [ForestOrder.mem_closedAncestors, starDecompOfList_le] at hu
        rw [ForestOrder.mem_closedAncestors]
        cases u with
        | center => exact T.le_trans .center (.mid i) (.leaf i) hci hml
        | mid j =>
          rcases hu with ⟨hj, _⟩ | ⟨_, rfl⟩
          · exact T.le_trans _ .center _ ((hmemL j).mp hj)
              (T.le_trans .center (.mid i) (.leaf i) hci hml)
          · exact hml
        | leaf j => subst hu; exact T.le_refl _
      · refine hsub_le (.mid i) fun u hu => ?_
        rw [ForestOrder.mem_closedAncestors, starDecompOfList_le] at hu
        rw [ForestOrder.mem_closedAncestors]
        cases u with
        | center => exact hci
        | mid j =>
          rcases hu with ⟨hj, _⟩ | ⟨_, rfl⟩
          · exact T.le_trans _ .center _ ((hmemL j).mp hj) hci
          · exact T.le_refl _
        | leaf j => subst hu; exact hlm

private theorem pathWeight_starDecomp_center {n : ℕ} {L : List (Fin n)} (hnd : L.Nodup)
    (w : StarVertex n → ℕ) :
    pathWeight (starDecompOfList L) w .center =
      (L.map fun j => w (.mid j)).sum + w .center := by
  classical
  have hset : (starDecompOfList L).closedAncestors .center =
      insert .center (L.toFinset.image StarVertex.mid) := by
    ext u
    simp only [ForestOrder.mem_closedAncestors, starDecompOfList_le, Finset.mem_insert,
      Finset.mem_image, List.mem_toFinset]
    cases u <;> simp [starOrderLe]
  rw [pathWeight_eq_sum, hset, Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h => StarVertex.mid.inj h),
    List.sum_toFinset _ hnd, Nat.add_comm]

private theorem pathWeight_starDecomp_leaf_mem {n : ℕ} {L : List (Fin n)} (hnd : L.Nodup)
    (w : StarVertex n → ℕ) {i : Fin n} (hi : i ∈ L) :
    pathWeight (starDecompOfList L) w (.leaf i) =
      ((L.take (L.idxOf i + 1)).map fun j => w (.mid j)).sum + w (.leaf i) := by
  classical
  have hnd_take : (L.take (L.idxOf i + 1)).Nodup := hnd.take
  have hmem_take : ∀ j : Fin n, j ∈ L.take (L.idxOf i + 1) ↔ j ∈ L ∧ L.idxOf j ≤ L.idxOf i := by
    intro j
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [List.length_take] at hp
      have hpl : p < L.length := by omega
      rw [List.getElem_take]
      refine ⟨List.getElem_mem hpl, ?_⟩
      rw [List.Nodup.idxOf_getElem hnd p hpl]; omega
    · rintro ⟨hj, hidx⟩
      have hjl : L.idxOf j < L.length := List.idxOf_lt_length_iff.mpr hj
      have hlt : L.idxOf j < (L.take (L.idxOf i + 1)).length := by
        rw [List.length_take]; omega
      refine ⟨L.idxOf j, hlt, ?_⟩
      rw [List.getElem_take, List.getElem_idxOf hjl]
  have hset : (starDecompOfList L).closedAncestors (.leaf i) =
      insert (.leaf i) ((L.take (L.idxOf i + 1)).toFinset.image StarVertex.mid) := by
    ext u
    simp only [ForestOrder.mem_closedAncestors, starDecompOfList_le, Finset.mem_insert,
      Finset.mem_image, List.mem_toFinset, hmem_take]
    cases u with
    | center => simp [starOrderLe, hi]
    | mid j =>
      simp only [starOrderLe, starMidLe, reduceCtorEq, false_or, StarVertex.mid.injEq,
        exists_eq_right]
      constructor
      · rintro (⟨hj, ⟨_, hle⟩ | hni⟩ | ⟨_, rfl⟩)
        · exact ⟨hj, hle⟩
        · exact False.elim (hni hi)
        · exact ⟨hi, le_rfl⟩
      · rintro ⟨hj, hle⟩
        exact Or.inl ⟨hj, Or.inl ⟨hi, hle⟩⟩
    | leaf j => simp [starOrderLe]
  rw [pathWeight_eq_sum, hset, Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h => StarVertex.mid.inj h),
    List.sum_toFinset _ hnd_take, Nat.add_comm]

private theorem pathWeight_starDecomp_leaf_notMem {n : ℕ} {L : List (Fin n)} (hnd : L.Nodup)
    (w : StarVertex n → ℕ) {i : Fin n} (hi : i ∉ L) :
    pathWeight (starDecompOfList L) w (.leaf i) =
      (L.map fun j => w (.mid j)).sum + w .center + w (.mid i) + w (.leaf i) := by
  classical
  have hset : (starDecompOfList L).closedAncestors (.leaf i) =
      insert (.leaf i) (insert (.mid i) (insert .center (L.toFinset.image StarVertex.mid))) := by
    ext u
    simp only [ForestOrder.mem_closedAncestors, starDecompOfList_le, Finset.mem_insert,
      Finset.mem_image, List.mem_toFinset]
    cases u with
    | center => simp [starOrderLe, hi]
    | mid j =>
      simp only [starOrderLe, starMidLe, reduceCtorEq, false_or, StarVertex.mid.injEq,
        exists_eq_right]
      constructor
      · rintro (⟨hj, _⟩ | ⟨_, rfl⟩)
        · exact Or.inr hj
        · exact Or.inl rfl
      · rintro (rfl | hj)
        · exact Or.inr ⟨hi, rfl⟩
        · exact Or.inl ⟨hj, Or.inr hi⟩
    | leaf j => simp [starOrderLe]
  rw [pathWeight_eq_sum, hset,
    Finset.sum_insert (by simp),
    Finset.sum_insert (by simp [hi]),
    Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h => StarVertex.mid.inj h),
    List.sum_toFinset _ hnd]
  omega

/-- **Claim 1** (`main.tex:517-615`): Swapping an adjacent inverted pair `j, i` (`w(c_j) ≤ w(c_i)`)
in the chain above `a` does not increase the weighted depth of `starDecompOfList`. -/
theorem claim_star_above_ordered {n : ℕ} {w : StarVertex n → ℕ} {L₁ L₂ : List (Fin n)}
    {i j : Fin n} (hnd : (L₁ ++ j :: i :: L₂).Nodup) (hw : w (.leaf j) ≤ w (.leaf i)) :
    weightedDepth (starDecompOfList (L₁ ++ i :: j :: L₂)) w ≤
      weightedDepth (starDecompOfList (L₁ ++ j :: i :: L₂)) w := by
  set L := L₁ ++ j :: i :: L₂
  set L' := L₁ ++ i :: j :: L₂
  have hperm : L'.Perm L :=
    List.Perm.append_left L₁ (List.Perm.swap j i L₂)
  have hnd' : L'.Nodup := hperm.nodup_iff.mpr hnd
  have hsum_eq : (L'.map fun k => w (.mid k)).sum = (L.map fun k => w (.mid k)).sum :=
    (hperm.map _).sum_eq
  have hparts := List.nodup_append.mp hnd
  have hj_not1 : j ∉ L₁ := fun h => hparts.2.2 j h j (List.mem_cons_self ..) rfl
  have hi_not1 : i ∉ L₁ := fun h =>
    hparts.2.2 i h i (List.mem_cons_of_mem j (List.mem_cons_self ..)) rfl
  have hji : j ≠ i := fun h => (List.nodup_cons.mp hparts.2.1).1 (h ▸ List.mem_cons_self ..)
  have hidx_L_i : L.idxOf i = L₁.length + 1 := by
    simp only [L, List.idxOf_append_of_notMem hi_not1, List.idxOf_cons_ne _ hji,
      List.idxOf_cons_self]
  have hidx_L'_i : L'.idxOf i = L₁.length := by
    simp only [L', List.idxOf_append_of_notMem hi_not1, List.idxOf_cons_self, Nat.add_zero]
  have hidx_L'_j : L'.idxOf j = L₁.length + 1 := by
    simp only [L', List.idxOf_append_of_notMem hj_not1, List.idxOf_cons_ne _ hji.symm,
      List.idxOf_cons_self]
  have htake_L_i : L.take (L.idxOf i + 1) = L₁ ++ [j, i] := by
    rw [hidx_L_i, show L = L₁ ++ (j :: i :: L₂) from rfl, List.take_append,
      List.take_of_length_le (by omega)]
    have hsub : L₁.length + 1 + 1 - L₁.length = 2 := by omega
    rw [hsub]; rfl
  have htake_L'_i : L'.take (L'.idxOf i + 1) = L₁ ++ [i] := by
    rw [hidx_L'_i, show L' = L₁ ++ (i :: j :: L₂) from rfl, List.take_append,
      List.take_of_length_le (by omega)]
    have hsub : L₁.length + 1 - L₁.length = 1 := by omega
    rw [hsub]; rfl
  have htake_L'_j : L'.take (L'.idxOf j + 1) = L₁ ++ [i, j] := by
    rw [hidx_L'_j, show L' = L₁ ++ (i :: j :: L₂) from rfl, List.take_append,
      List.take_of_length_le (by omega)]
    have hsub : L₁.length + 1 + 1 - L₁.length = 2 := by omega
    rw [hsub]; rfl
  have hleaf_le : ∀ k : Fin n,
      pathWeight (starDecompOfList L') w (.leaf k) ≤ weightedDepth (starDecompOfList L) w := by
    intro k
    by_cases hk : k ∈ L'
    · have hkL : k ∈ L := hperm.subset hk
      rw [pathWeight_starDecomp_leaf_mem hnd' w hk]
      by_cases hki : k = i
      · subst hki
        have hli := pathWeight_starDecomp_leaf_mem hnd w hkL
        rw [htake_L'_i]
        rw [htake_L_i] at hli
        refine le_trans ?_ (hli ▸ pathWeight_le_weightedDepth (starDecompOfList L) w (.leaf k))
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil]
        omega
      · by_cases hkj : k = j
        · subst hkj
          have hiL : i ∈ L := by simp [L]
          have hli := pathWeight_starDecomp_leaf_mem hnd w hiL
          rw [htake_L'_j]
          rw [htake_L_i] at hli
          refine le_trans ?_ (hli ▸ pathWeight_le_weightedDepth (starDecompOfList L) w (.leaf i))
          simp [List.map_append]; omega
        · by_cases hk1 : k ∈ L₁
          · have hidx1 : L'.idxOf k = L₁.idxOf k := List.idxOf_append_of_mem hk1
            have hidx2 : L.idxOf k = L₁.idxOf k := List.idxOf_append_of_mem hk1
            have hlt : L₁.idxOf k + 1 ≤ L₁.length := List.idxOf_lt_length_iff.mpr hk1
            have htk : L'.take (L'.idxOf k + 1) = L.take (L.idxOf k + 1) := by
              rw [hidx1, hidx2, List.take_append_of_le_length hlt,
                List.take_append_of_le_length hlt]
            rw [htk, ← pathWeight_starDecomp_leaf_mem hnd w hkL]
            exact pathWeight_le_weightedDepth (starDecompOfList L) w (.leaf k)
          · have hk2 : k ∈ L₂ := by
              simp only [L', List.mem_append, List.mem_cons] at hk
              tauto
            have hidx1 : L'.idxOf k = L₁.length + 2 + L₂.idxOf k := by
              simp only [L', List.idxOf_append_of_notMem hk1,
                List.idxOf_cons_ne _ (Ne.symm hki), List.idxOf_cons_ne _ (Ne.symm hkj)]
              omega
            have hidx2 : L.idxOf k = L₁.length + 2 + L₂.idxOf k := by
              simp only [L, List.idxOf_append_of_notMem hk1,
                List.idxOf_cons_ne _ (Ne.symm hkj), List.idxOf_cons_ne _ (Ne.symm hki)]
              omega
            have htk' : L'.take (L'.idxOf k + 1) = L₁ ++ i :: j :: L₂.take (L₂.idxOf k + 1) := by
              rw [hidx1]
              have he : L₁.length + 2 + L₂.idxOf k + 1 = L₁.length + (L₂.idxOf k + 1 + 2) := by
                omega
              rw [he, show L' = L₁ ++ (i :: j :: L₂) from rfl, List.take_append]
              simp
            have htk : L.take (L.idxOf k + 1) = L₁ ++ j :: i :: L₂.take (L₂.idxOf k + 1) := by
              rw [hidx2]
              have he : L₁.length + 2 + L₂.idxOf k + 1 = L₁.length + (L₂.idxOf k + 1 + 2) := by
                omega
              rw [he, show L = L₁ ++ (j :: i :: L₂) from rfl, List.take_append]
              simp
            have hsum_tk : ((L'.take (L'.idxOf k + 1)).map fun x => w (.mid x)).sum =
                ((L.take (L.idxOf k + 1)).map fun x => w (.mid x)).sum := by
              rw [htk', htk]; simp [List.map_append]; omega
            rw [hsum_tk, ← pathWeight_starDecomp_leaf_mem hnd w hkL]
            exact pathWeight_le_weightedDepth (starDecompOfList L) w (.leaf k)
    · have hkL : k ∉ L := fun h => hk (hperm.symm.subset h)
      rw [pathWeight_starDecomp_leaf_notMem hnd' w hk, hsum_eq,
        ← pathWeight_starDecomp_leaf_notMem hnd w hkL]
      exact pathWeight_le_weightedDepth (starDecompOfList L) w (.leaf k)
  rw [weightedDepth_le_iff]
  intro v
  cases v with
  | center =>
    rw [pathWeight_starDecomp_center hnd' w, hsum_eq, ← pathWeight_starDecomp_center hnd w]
    exact pathWeight_le_weightedDepth (starDecompOfList L) w .center
  | mid k =>
    have hml : (starDecompOfList L').le (.mid k) (.leaf k) := by
      rw [starDecompOfList_le]
      by_cases hk : k ∈ L'
      · exact Or.inl ⟨hk, Or.inl ⟨hk, le_rfl⟩⟩
      · exact Or.inr ⟨hk, rfl⟩
    exact (pathWeight_mono_of_le (starDecompOfList L') w hml).trans (hleaf_le k)
  | leaf k => exact hleaf_le k

/-- **Claim 2** (`main.tex:619-701`): If `j` is the bottom vertex above `a` (`L = L' ++ [j]`) and
some `i ∉ L` has `w(c_j) ≤ w(c_i)`, moving `b_j` below `a` does not increase weighted depth. -/
theorem claim_star_above_prefix {n : ℕ} {w : StarVertex n → ℕ} {L' : List (Fin n)} {i j : Fin n}
    (hnd : (L' ++ [j]).Nodup) (hi : i ∉ L' ++ [j]) (hw : w (.leaf j) ≤ w (.leaf i)) :
    weightedDepth (starDecompOfList L') w ≤
      weightedDepth (starDecompOfList (L' ++ [j])) w := by
  set L := L' ++ [j]
  have hparts := List.nodup_append.mp hnd
  have hnd' : L'.Nodup := hparts.1
  have hj_not : j ∉ L' := fun h => hparts.2.2 j h j (List.mem_singleton_self j) rfl
  have hsum : (L.map fun k => w (.mid k)).sum = (L'.map fun k => w (.mid k)).sum + w (.mid j) := by
    simp [L, List.map_append]
  have hleaf_le : ∀ k : Fin n,
      pathWeight (starDecompOfList L') w (.leaf k) ≤ weightedDepth (starDecompOfList L) w := by
    intro k
    by_cases hk : k ∈ L'
    · have hkL : k ∈ L := List.mem_append_left _ hk
      have hidx : L.idxOf k = L'.idxOf k := List.idxOf_append_of_mem hk
      have hlt : L'.idxOf k + 1 ≤ L'.length := List.idxOf_lt_length_iff.mpr hk
      have htk : L.take (L.idxOf k + 1) = L'.take (L'.idxOf k + 1) := by
        rw [hidx, List.take_append_of_le_length hlt]
      rw [pathWeight_starDecomp_leaf_mem hnd' w hk, ← htk,
        ← pathWeight_starDecomp_leaf_mem hnd w hkL]
      exact pathWeight_le_weightedDepth (starDecompOfList L) w (.leaf k)
    · rw [pathWeight_starDecomp_leaf_notMem hnd' w hk]
      by_cases hkj : k = j
      · subst hkj
        have hli := pathWeight_starDecomp_leaf_notMem hnd w hi
        refine le_trans ?_ (hli ▸ pathWeight_le_weightedDepth (starDecompOfList L) w (.leaf i))
        rw [hsum]; omega
      · have hkL : k ∉ L := by
          simp only [L, List.mem_append, List.mem_singleton, not_or]; exact ⟨hk, hkj⟩
        have hlk := pathWeight_starDecomp_leaf_notMem hnd w hkL
        refine le_trans ?_ (hlk ▸ pathWeight_le_weightedDepth (starDecompOfList L) w (.leaf k))
        rw [hsum]; omega
  rw [weightedDepth_le_iff]
  intro v
  cases v with
  | center =>
    rw [pathWeight_starDecomp_center hnd' w]
    have hc := pathWeight_starDecomp_center hnd w
    refine le_trans ?_ (hc ▸ pathWeight_le_weightedDepth (starDecompOfList L) w .center)
    rw [hsum]; omega
  | mid k =>
    have hml : (starDecompOfList L').le (.mid k) (.leaf k) := by
      rw [starDecompOfList_le]
      by_cases hk : k ∈ L'
      · exact Or.inl ⟨hk, Or.inl ⟨hk, le_rfl⟩⟩
      · exact Or.inr ⟨hk, rfl⟩
    exact (pathWeight_mono_of_le (starDecompOfList L') w hml).trans (hleaf_le k)
  | leaf k => exact hleaf_le k

/-- Sorting a nodup chain `L` into strictly increasing order does not increase weighted depth when
the branches are sorted. -/
private theorem exists_sorted_chain_le {n : ℕ} {w : StarVertex n → ℕ}
    (hsort : IsSortedStarWeights w) (L : List (Fin n)) (hnd : L.Nodup) :
    ∃ L' : List (Fin n), L'.Pairwise (· < ·) ∧
      weightedDepth (starDecompOfList L') w ≤ weightedDepth (starDecompOfList L) w := by
  let invCount (M : List (Fin n)) : ℕ :=
    (M.tails.map fun t => match t with
      | [] => 0
      | a :: r => (r.filter fun b => decide (b < a)).length).sum
  have hinv_rec : ∀ (k : ℕ) (M : List (Fin n)), M.Nodup → invCount M = k →
      ∃ L' : List (Fin n), L'.Pairwise (· < ·) ∧
        weightedDepth (starDecompOfList L') w ≤ weightedDepth (starDecompOfList M) w := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro M hMnd hMk
      by_cases hp : M.Pairwise (· < ·)
      · exact ⟨M, hp, le_rfl⟩
      · -- Find an adjacent inversion `M = L₁ ++ j :: i :: L₂` with `i < j`
        have hex_adj : ∀ (xs : List (Fin n)), xs.Nodup → ¬ xs.Pairwise (· < ·) →
            ∃ L₁ L₂ i j, xs = L₁ ++ j :: i :: L₂ ∧ i < j := by
          intro xs
          induction xs with
          | nil => intro _ h; exact False.elim (h List.Pairwise.nil)
          | cons a rest ihx =>
            intro hnd' hnp
            cases rest with
            | nil => exact False.elim (hnp (by simp))
            | cons b tail =>
              by_cases hab : a < b
              · have hnd_r : (b :: tail).Nodup := (List.nodup_cons.mp hnd').2
                by_cases hpr : (b :: tail).Pairwise (· < ·)
                · exfalso; apply hnp
                  rw [List.pairwise_cons]
                  refine ⟨fun c hc => ?_, hpr⟩
                  rcases List.mem_cons.mp hc with rfl | hct
                  · exact hab
                  · exact lt_trans hab ((List.pairwise_cons.mp hpr).1 c hct)
                · obtain ⟨L₁, L₂, i, j, heq, hij⟩ := ihx hnd_r hpr
                  exact ⟨a :: L₁, L₂, i, j, by simp [heq], hij⟩
              · have hne : a ≠ b := fun h => (List.nodup_cons.mp hnd').1 (h ▸ List.mem_cons_self ..)
                exact ⟨[], tail, b, a, rfl, lt_of_le_of_ne (not_lt.mp hab) hne.symm⟩
        obtain ⟨L₁, L₂, i, j, rfl, hij⟩ := hex_adj M hMnd hp
        set M' := L₁ ++ i :: j :: L₂
        have hperm : M'.Perm (L₁ ++ j :: i :: L₂) :=
          List.Perm.append_left L₁ (List.Perm.swap j i L₂)
        have hM'nd : M'.Nodup := hperm.nodup_iff.mpr hMnd
        have hswap := claim_star_above_ordered hMnd (hsort i j (le_of_lt hij)).1
        have hinv_lt : invCount M' < invCount (L₁ ++ j :: i :: L₂) := by
          have hinv_cons : ∀ a (r : List (Fin n)),
              invCount (a :: r) = (r.filter fun b => decide (b < a)).length + invCount r := by
            intro a r; rfl
          have hinv_app : ∀ (P Q : List (Fin n)),
              invCount (P ++ Q) =
                (P.map fun a => (Q.filter fun b => decide (b < a)).length).sum +
                  invCount P + invCount Q := by
            intro P Q
            induction P with
            | nil => simp [invCount]
            | cons a t ihp =>
              simp only [List.cons_append, hinv_cons, List.filter_append, List.length_append,
                List.map_cons, List.sum_cons, ihp]
              omega
          rw [hinv_app L₁ (i :: j :: L₂), hinv_app L₁ (j :: i :: L₂)]
          have hcross :
              (L₁.map fun a => ((i :: j :: L₂).filter fun b => decide (b < a)).length).sum =
              (L₁.map fun a => ((j :: i :: L₂).filter fun b => decide (b < a)).length).sum := by
            congr 1; apply List.map_congr_left; intro a _
            exact ((List.Perm.swap j i L₂).filter _).length_eq
          rw [hcross, hinv_cons i (j :: L₂), hinv_cons j L₂,
            hinv_cons j (i :: L₂), hinv_cons i L₂]
          simp only [List.filter_cons, decide_eq_true hij,
            decide_eq_false (not_lt.mpr (le_of_lt hij)), ↓reduceIte, Bool.false_eq_true,
            List.length_cons]
          omega
        obtain ⟨L', hL'p, hL'le⟩ := ih (invCount M') (by omega) M' hM'nd rfl
        exact ⟨L', hL'p, hL'le.trans hswap⟩
  exact hinv_rec (invCount L) L hnd rfl

/-- Any strictly increasing chain `L` can be trimmed to an initial segment
`(List.finRange n).take i` without increasing weighted depth (`main.tex:619-703`). -/
private theorem exists_prefix_chain_le {n : ℕ} {w : StarVertex n → ℕ}
    (hsort : IsSortedStarWeights w) (L : List (Fin n)) (hp : L.Pairwise (· < ·)) :
    ∃ i ≤ n, weightedDepth (starCandidateDecomp n i) w ≤
      weightedDepth (starDecompOfList L) w := by
  have hrec : ∀ (k : ℕ) (M : List (Fin n)), M.Pairwise (· < ·) → M.length = k →
      ∃ i ≤ n, weightedDepth (starCandidateDecomp n i) w ≤
        weightedDepth (starDecompOfList M) w := by
    intro k
    induction k with
    | zero =>
      intro M _ hlen
      have hM : M = [] := List.eq_nil_of_length_eq_zero hlen
      subst hM
      exact ⟨0, Nat.zero_le n, le_rfl⟩
    | succ k ih =>
      intro M hMp hMlen
      have hne : M ≠ [] := by intro h; subst h; simp at hMlen
      let L' := M.dropLast
      let j := M.getLast hne
      have hM : M = L' ++ [j] := (List.dropLast_append_getLast hne).symm
      rw [hM] at hMp hMlen ⊢
      have hL'len : L'.length = k := by
        simp only [List.length_append, List.length_singleton] at hMlen; omega
      have hnd : (L' ++ [j]).Nodup := hMp.imp ne_of_lt
      have hL'p : L'.Pairwise (· < ·) := (List.pairwise_append.mp hMp).1
      have hlt_j : ∀ x ∈ L', x < j := fun x hx =>
        (List.pairwise_append.mp hMp).2.2 x hx j (List.mem_singleton_self j)
      by_cases hgap : ∃ i : Fin n, i < j ∧ i ∉ L' ++ [j]
      · obtain ⟨i, hij, hi⟩ := hgap
        have hdrop := claim_star_above_prefix hnd hi (hsort i j (le_of_lt hij)).1
        obtain ⟨m, hm, hle⟩ := ih L' hL'p hL'len
        exact ⟨m, hm, hle.trans hdrop⟩
      · push Not at hgap
        have hmem_iff : ∀ x : Fin n, x ∈ L' ++ [j] ↔ x.1 < j.1 + 1 := by
          intro x
          constructor
          · intro hx
            rcases List.mem_append.mp hx with hx' | hx'
            · have := hlt_j x hx'; omega
            · rw [List.mem_singleton.mp hx']; omega
          · intro hx
            by_cases hxj : x = j
            · subst hxj; simp
            · exact hgap x (by change x.1 < j.1; omega)
        have heq : L' ++ [j] = (List.finRange n).take (j.1 + 1) := by
          have hp2 : ((List.finRange n).take (j.1 + 1)).Pairwise (· < ·) :=
            List.Pairwise.take (List.pairwise_lt_finRange n)
          have hperm : (L' ++ [j]).Perm ((List.finRange n).take (j.1 + 1)) := by
            refine (List.perm_ext_iff_of_nodup hnd (hp2.imp ne_of_lt)).mpr fun x => ?_
            rw [hmem_iff]
            constructor
            · intro hx
              have hlt : x.1 < ((List.finRange n).take (j.1 + 1)).length := by
                rw [List.length_take, List.length_finRange]; omega
              rw [List.mem_iff_getElem]
              exact ⟨x.1, hlt, by simp⟩
            · intro hx
              rw [List.mem_iff_getElem] at hx
              rcases hx with ⟨p, hp', hget⟩
              rw [List.length_take, List.length_finRange] at hp'
              have hp1 : p < j.1 + 1 := by omega
              rw [List.getElem_take, List.getElem_finRange] at hget
              subst hget; exact hp1
          have heq_of_perm : ∀ {l₁ l₂ : List (Fin n)}, l₁.Perm l₂ → l₁.Pairwise (· < ·) →
              l₂.Pairwise (· < ·) → l₁ = l₂ := by
            intro l₁
            induction l₁ with
            | nil => intro l₂ hp _ _; exact hp.nil_eq
            | cons a t₁ ih1 =>
              intro l₂ hp h1 h2
              cases l₂ with
              | nil => cases hp.symm.nil_eq
              | cons b t₂ =>
                have ha : a ∈ b :: t₂ := hp.subset (List.mem_cons_self ..)
                have hb : b ∈ a :: t₁ := hp.symm.subset (List.mem_cons_self ..)
                have hab : a = b := by
                  rcases List.mem_cons.mp ha with rfl | ha'
                  · rfl
                  · rcases List.mem_cons.mp hb with rfl | hb'
                    · rfl
                    · exact absurd (lt_trans ((List.pairwise_cons.mp h2).1 a ha')
                        ((List.pairwise_cons.mp h1).1 b hb')) (lt_irrefl _)
                subst hab
                exact congrArg (a :: ·) (ih1 hp.cons_inv (List.pairwise_cons.mp h1).2
                  (List.pairwise_cons.mp h2).2)
          exact heq_of_perm hperm hMp hp2
        exact ⟨j.1 + 1, j.2, by rw [starCandidateDecomp, ← heq]⟩
  exact hrec L.length L hp rfl

/-- **Exact candidate optimality for 1-subdivided stars** (`main.tex:491-704`):
when branches are sorted (`IsSortedStarWeights w`), the weighted treedepth is attained by one of
the `n + 1` candidate decompositions `starCandidateDecomp n i` (`0 ≤ i ≤ n`). -/
theorem weightedTreedepth_oneSubdividedStar_le_iff {n : ℕ} {w : StarVertex n → ℕ}
    (hsort : IsSortedStarWeights w) {k : ℕ} :
    weightedTreedepth (oneSubdividedStar n) w ≤ k ↔
      ∃ i ≤ n, weightedDepth (starCandidateDecomp n i) w ≤ k := by
  constructor
  · intro hle
    obtain ⟨T, hT, hdep⟩ := hasWeightedTreedepthLe_iff.mp (weightedTreedepth_le_iff.mp hle)
    obtain ⟨L, hnd, hLle⟩ := exists_starDecompOfList_le hT
    obtain ⟨L', hL'p, hL'le⟩ := exists_sorted_chain_le hsort L hnd
    obtain ⟨i, hi, hile⟩ := exists_prefix_chain_le hsort L' hL'p
    exact ⟨i, hi, hile.trans (hL'le.trans (hLle.trans hdep))⟩
  · rintro ⟨i, _, hdep⟩
    exact (weightedTreedepth_le_of_decomp (isTreedepthDecomposition_starCandidateDecomp n i)).trans
      hdep

/-! ### Polynomial-time algorithm (`WeightedSubdividedStarTreedepth ∈ P`, Theorem 3) -/

/-- Instance of Weighted Treedepth on a 1-subdivided star (`main.tex:414-490`):
center weight `w(a)`, list of branch weight pairs `(w(b_i), w(c_i))`, and target `k`. -/
@[ext]
structure SubdividedStarInstance where
  /-- Weight of the central vertex `a`. -/
  wCenter : ℕ
  /-- Branch weights `(w(b_i), w(c_i))` for `i = 0, …, n - 1`. -/
  branches : List (ℕ × ℕ)
  /-- Target weighted treedepth upper bound. -/
  k : ℕ
  deriving DecidableEq

/-- Binary encoding of `SubdividedStarInstance`. -/
enc_structure encSubdividedStarInstance : SubdividedStarInstance where
  wCenter : encNat,
  branches : (encList (encPair encNat encNat)),
  k : encNat

attribute [local fun_prop] encSubdividedStarInstance_wCenter_polyTime
  encSubdividedStarInstance_branches_polyTime encSubdividedStarInstance_k_polyTime
  encSubdividedStarInstance_mk_polyTime

/-- Weight function on `StarVertex x.branches.length` determined by `x`. -/
def SubdividedStarInstance.weightFn (x : SubdividedStarInstance) :
    StarVertex x.branches.length → ℕ
  | .center => x.wCenter
  | .mid i => (x.branches[i.1]).1
  | .leaf i => (x.branches[i.1]).2

/-- Decision problem **Weighted Treedepth on 1-Subdivided Stars** (`main.tex:414-416`). -/
def WeightedSubdividedStarTreedepth : Set SubdividedStarInstance :=
  {x | 0 < x.wCenter ∧ (∀ p ∈ x.branches, 0 < p.1 ∧ 0 < p.2) ∧
    weightedTreedepth (oneSubdividedStar x.branches.length) x.weightFn ≤ x.k}

theorem mem_WeightedSubdividedStarTreedepth_iff {x : SubdividedStarInstance} :
    x ∈ WeightedSubdividedStarTreedepth ↔
      0 < x.wCenter ∧ (∀ p ∈ x.branches, 0 < p.1 ∧ 0 < p.2) ∧
        weightedTreedepth (oneSubdividedStar x.branches.length) x.weightFn ≤ x.k := by rfl

/-- Branch comparator (`main.tex:489`): `w(c_i) > w(c_j)`, or `w(c_i) = w(c_j)` and
`w(b_i) ≤ w(b_j)`. -/
def branchLe (p q : ℕ × ℕ) : Bool :=
  decide (q.2 < p.2) || (decide (p.2 = q.2) && decide (p.1 ≤ q.1))

/-- Non-recursive insertion of `p` into a sorted list `l` via two filter passes. -/
def insertBranch (p : ℕ × ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l.filter (fun q => branchLe q p) ++ p :: l.filter (fun q => !(branchLe q p))

/-- Polynomial-time branch sort (`main.tex:489`). -/
def sortBranches (bs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  bs.foldl (fun acc p => insertBranch p acc) []

/-- Weighted depth of the `i`-th candidate decomposition `T_i` (`0 ≤ i ≤ bs.length`). -/
def candidateDepth (a : ℕ) (bs : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  let pref := ((List.range i).map fun j => (bs.getD j (0, 0)).1).sum
  let maxAbove := ((List.range i).map fun j =>
    ((List.range (j + 1)).map fun l => (bs.getD l (0, 0)).1).sum +
      (bs.getD j (0, 0)).2).foldl max 0
  let maxBelow := ((List.range (bs.length - i)).map fun j =>
    pref + a + (bs.getD (i + j) (0, 0)).1 + (bs.getD (i + j) (0, 0)).2).foldl max (pref + a)
  max maxAbove maxBelow

/-- Executable polynomial-time decider for `WeightedSubdividedStarTreedepth`. -/
def decideSubdividedStar (x : SubdividedStarInstance) : Bool :=
  let bs := sortBranches x.branches
  decide (0 < x.wCenter) &&
  x.branches.all (fun p => decide (0 < p.1) && decide (0 < p.2)) &&
  (List.range (bs.length + 1)).any fun i => decide (candidateDepth x.wCenter bs i ≤ x.k)

private theorem branchLe_trans {p q r : ℕ × ℕ}
    (hpq : branchLe p q = true) (hqr : branchLe q r = true) : branchLe p r = true := by
  simp only [branchLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpq hqr ⊢
  omega

private theorem branchLe_of_false {p q : ℕ × ℕ} (h : branchLe q p = false) :
    branchLe p q = true := by
  simp only [branchLe, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  omega

private theorem insertBranch_perm (p : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    (insertBranch p l).Perm (p :: l) := by
  unfold insertBranch
  have hsplit : (l.filter (fun q => branchLe q p) ++
      l.filter (fun q => !(branchLe q p))).Perm l := by
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons]
      cases branchLe a p <;> simp only [Bool.not_true, Bool.not_false]
      · exact List.perm_middle.trans (List.Perm.cons a ih)
      · exact List.Perm.cons a ih
  exact List.perm_middle.trans (List.Perm.cons p hsplit)

private theorem insertBranch_pairwise (p : ℕ × ℕ) {l : List (ℕ × ℕ)}
    (hl : l.Pairwise (fun a b => branchLe a b = true)) :
    (insertBranch p l).Pairwise (fun a b => branchLe a b = true) := by
  unfold insertBranch
  rw [List.pairwise_append]
  refine ⟨hl.filter _, List.pairwise_cons.mpr ⟨fun b hb => ?_, hl.filter _⟩, fun a ha b hb => ?_⟩
  · simp only [List.mem_filter, Bool.not_eq_true'] at hb
    exact branchLe_of_false hb.2
  · simp only [List.mem_filter] at ha
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ha.2
    · simp only [List.mem_filter, Bool.not_eq_true'] at hb'
      exact branchLe_trans ha.2 (branchLe_of_false hb'.2)

private theorem sortBranches_spec (bs : List (ℕ × ℕ)) :
    (sortBranches bs).Perm bs ∧
    (sortBranches bs).Pairwise (fun a b => branchLe a b = true) := by
  have hgen : ∀ (l acc : List (ℕ × ℕ)),
      acc.Pairwise (fun a b => branchLe a b = true) →
      (l.foldl (fun a p => insertBranch p a) acc).Perm (l ++ acc) ∧
      (l.foldl (fun a p => insertBranch p a) acc).Pairwise (fun a b => branchLe a b = true) := by
    intro l
    induction l with
    | nil => intro acc hacc; exact ⟨List.Perm.refl _, hacc⟩
    | cons p t ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      obtain ⟨hperm, hpw⟩ := ih (insertBranch p acc) (insertBranch_pairwise p hacc)
      refine ⟨hperm.trans ((List.Perm.append_left t (insertBranch_perm p acc)).trans
        List.perm_middle), hpw⟩
  simpa [sortBranches] using hgen bs [] List.Pairwise.nil

private theorem foldl_max_le_iff (init : ℕ) (l : List ℕ) (m : ℕ) :
    l.foldl max init ≤ m ↔ init ≤ m ∧ ∀ a ∈ l, a ≤ m := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

private theorem sum_range_getD_eq_take {n : ℕ} (bs : List (ℕ × ℕ)) (hn : bs.length = n)
    (k : ℕ) (hk : k ≤ n) :
    ((List.range k).map fun j => (bs.getD j (0, 0)).1).sum =
      (((List.finRange n).take k).map fun j : Fin n => (bs[j.1]'(hn ▸ j.2)).1).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkl : k < n := by omega
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih (by omega)]
    have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hkl⟩] := by
      rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact hkl)]
      simp
    rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    congr 1
    simp [List.getD_eq_getElem?_getD, hn ▸ hkl]

private theorem candidateDepth_eq_weightedDepth (x : SubdividedStarInstance) {i : ℕ}
    (hi : i ≤ x.branches.length) :
    candidateDepth x.wCenter x.branches i =
      weightedDepth (starCandidateDecomp x.branches.length i) x.weightFn := by
  set a := x.wCenter
  set bs := x.branches
  set w := x.weightFn
  set L := (List.finRange bs.length).take i
  have hnd : L.Nodup := (List.nodup_finRange bs.length).sublist (List.take_sublist _ _)
  have hmemL : ∀ j : Fin bs.length, j ∈ L ↔ j.1 < i := by
    intro j
    constructor
    · intro hj
      rw [List.mem_iff_getElem] at hj
      rcases hj with ⟨p, hp, hget⟩
      rw [List.length_take, List.length_finRange] at hp
      have hpi : p < i := by omega
      rw [List.getElem_take, List.getElem_finRange] at hget
      subst hget; exact hpi
    · intro hj
      have hlen : j.1 < L.length := by rw [List.length_take, List.length_finRange]; omega
      rw [List.mem_iff_getElem]
      exact ⟨j.1, hlen, by simp [L]⟩
  have hidxL : ∀ (j : Fin bs.length), j.1 < i → L.idxOf j = j.1 := by
    intro j hj
    have hlen : j.1 < L.length := by rw [List.length_take, List.length_finRange]; omega
    have hget : L[j.1]'hlen = j := by simp [L]
    conv_lhs => rw [← hget]
    exact hnd.idxOf_getElem j.1 hlen
  have htakeL : ∀ (j : Fin bs.length), j.1 < i →
      L.take (L.idxOf j + 1) = (List.finRange bs.length).take (j.1 + 1) := by
    intro j hj
    rw [hidxL j hj, List.take_take, Nat.min_eq_left (by omega)]
  have hpref : ((List.range i).map fun j => (bs.getD j (0, 0)).1).sum =
      (L.map fun j => w (.mid j)).sum := sum_range_getD_eq_take bs rfl i hi
  apply le_antisymm
  · unfold candidateDepth
    rw [max_le_iff, foldl_max_le_iff, foldl_max_le_iff]
    refine ⟨⟨Nat.zero_le _, fun v hv => ?_⟩, ⟨?_, fun v hv => ?_⟩⟩
    · rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
      have hj' : j < i := List.mem_range.mp hj
      have hjn : j < bs.length := by omega
      have h1 := pathWeight_starDecomp_leaf_mem hnd w ((hmemL ⟨j, hjn⟩).mpr hj')
      rw [htakeL ⟨j, hjn⟩ hj'] at h1
      have hsum_j : ((List.range (j + 1)).map fun l => (bs.getD l (0, 0)).1).sum =
          (((List.finRange bs.length).take (j + 1)).map fun l => w (.mid l)).sum :=
        sum_range_getD_eq_take bs rfl (j + 1) (by omega)
      have hwj : w (.leaf ⟨j, hjn⟩) = (bs.getD j (0, 0)).2 := by
        simp [w, bs, SubdividedStarInstance.weightFn, List.getD_eq_getElem?_getD, hjn]
      rw [← hsum_j, hwj] at h1
      exact h1 ▸ pathWeight_le_weightedDepth (starDecompOfList L) w (.leaf ⟨j, hjn⟩)
    · have hc := pathWeight_starDecomp_center hnd w
      rw [hpref]
      exact hc ▸ pathWeight_le_weightedDepth (starDecompOfList L) w .center
    · rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
      have hj' : j < bs.length - i := List.mem_range.mp hj
      have hij : i + j < bs.length := by omega
      have hnot : (⟨i + j, hij⟩ : Fin bs.length) ∉ L := by rw [hmemL]; dsimp only; omega
      have h1 := pathWeight_starDecomp_leaf_notMem hnd w hnot
      have hw1 : w (.mid ⟨i + j, hij⟩) = (bs.getD (i + j) (0, 0)).1 := by
        simp [w, bs, SubdividedStarInstance.weightFn, List.getD_eq_getElem?_getD, hij]
      have hw2 : w (.leaf ⟨i + j, hij⟩) = (bs.getD (i + j) (0, 0)).2 := by
        simp [w, bs, SubdividedStarInstance.weightFn, List.getD_eq_getElem?_getD, hij]
      rw [← hpref, hw1, hw2] at h1
      exact h1 ▸ pathWeight_le_weightedDepth (starDecompOfList L) w (.leaf ⟨i + j, hij⟩)
  · rw [starCandidateDecomp, weightedDepth_le_iff]
    have hleaf_le : ∀ j : Fin bs.length,
        pathWeight (starDecompOfList L) w (.leaf j) ≤ candidateDepth a bs i := by
      intro j
      unfold candidateDepth
      by_cases hj : j.1 < i
      · have hsum_j : ((List.range (j.1 + 1)).map fun l => (bs.getD l (0, 0)).1).sum =
            (((List.finRange bs.length).take (j.1 + 1)).map fun l => w (.mid l)).sum :=
          sum_range_getD_eq_take bs rfl (j.1 + 1) (by omega)
        rw [pathWeight_starDecomp_leaf_mem hnd w ((hmemL j).mpr hj), htakeL j hj, ← hsum_j]
        have hwj : w (.leaf j) = (bs.getD j.1 (0, 0)).2 := by
          simp [w, bs, SubdividedStarInstance.weightFn, List.getD_eq_getElem?_getD, j.2]
        rw [hwj]
        refine le_trans ?_ (le_max_left _ _)
        exact ((foldl_max_le_iff 0 _ _).mp le_rfl).2 _
          (List.mem_map.mpr ⟨j.1, List.mem_range.mpr hj, rfl⟩)
      · have hnot : j ∉ L := by rw [hmemL]; exact hj
        rw [pathWeight_starDecomp_leaf_notMem hnd w hnot, ← hpref]
        have hw1 : w (.mid j) = (bs.getD j.1 (0, 0)).1 := by
          simp [w, bs, SubdividedStarInstance.weightFn, List.getD_eq_getElem?_getD, j.2]
        have hw2 : w (.leaf j) = (bs.getD j.1 (0, 0)).2 := by
          simp [w, bs, SubdividedStarInstance.weightFn, List.getD_eq_getElem?_getD, j.2]
        rw [hw1, hw2]
        refine le_trans ?_ (le_max_right _ _)
        have hmem : ((List.range i).map fun x => (bs.getD x (0, 0)).1).sum + a +
            (bs.getD j.1 (0, 0)).1 + (bs.getD j.1 (0, 0)).2 ∈
            (List.range (bs.length - i)).map fun x =>
              ((List.range i).map fun l => (bs.getD l (0, 0)).1).sum + a +
                (bs.getD (i + x) (0, 0)).1 + (bs.getD (i + x) (0, 0)).2 := by
          refine List.mem_map.mpr ⟨j.1 - i, List.mem_range.mpr (by omega), ?_⟩
          have heq : i + (j.1 - i) = j.1 := by omega
          rw [heq]
        exact ((foldl_max_le_iff _ _ _).mp le_rfl).2 _ hmem
    intro v
    cases v with
    | center =>
      rw [pathWeight_starDecomp_center hnd w, ← hpref]
      unfold candidateDepth
      refine le_trans ?_ (le_max_right _ _)
      exact ((foldl_max_le_iff _ _ _).mp le_rfl).1
    | mid j =>
      have hml : (starDecompOfList L).le (.mid j) (.leaf j) := by
        rw [starDecompOfList_le]
        by_cases hj : j ∈ L
        · exact Or.inl ⟨hj, Or.inl ⟨hj, le_rfl⟩⟩
        · exact Or.inr ⟨hj, rfl⟩
      exact (pathWeight_mono_of_le (starDecompOfList L) w hml).trans (hleaf_le j)
    | leaf j => exact hleaf_le j

private theorem exists_equiv_of_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₂[e i] = l₁[i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | cons a _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨{
      toFun := fun ⟨k, hk⟩ => match k with
        | 0 => ⟨0, by simp⟩
        | k + 1 => (e ⟨k, by simp at hk; omega⟩).succ
      invFun := fun ⟨k, hk⟩ => match k with
        | 0 => ⟨0, by simp⟩
        | k + 1 => (e.symm ⟨k, by simp at hk; omega⟩).succ
      left_inv := fun ⟨k, hk⟩ => match k with
        | 0 => rfl | k + 1 => by simp
      right_inv := fun ⟨k, hk⟩ => match k with
        | 0 => rfl | k + 1 => by simp }, fun ⟨k, hk⟩ => match k with
      | 0 => rfl
      | k + 1 => by simpa using he ⟨k, by simp at hk; omega⟩⟩
  | swap a b l =>
    refine ⟨Equiv.swap (0 : Fin (b :: a :: l).length) (1 : Fin (b :: a :: l).length), fun i => ?_⟩
    rcases i with ⟨k, hk⟩
    match k with
    | 0 => simp [Equiv.swap_apply_left]
    | 1 => simp [Equiv.swap_apply_right]
    | k + 2 =>
      have h0 : (⟨k + 2, hk⟩ : Fin (b :: a :: l).length) ≠ 0 := by intro h; cases h
      have h1 : (⟨k + 2, hk⟩ : Fin (b :: a :: l).length) ≠ 1 := by
        intro h; have := congrArg Fin.val h; simp at this
      have hsw : ((Equiv.swap (0 : Fin (b :: a :: l).length) 1) ⟨k + 2, hk⟩).1 = k + 2 :=
        congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne h0 h1)
      change (a :: b :: l)[((Equiv.swap (0 : Fin (b :: a :: l).length) 1) ⟨k + 2, hk⟩).1] =
        (b :: a :: l)[k + 2]
      simp only [hsw, List.getElem_cons_succ]
  | trans _ _ ih1 ih2 =>
    obtain ⟨e1, h1⟩ := ih1
    obtain ⟨e2, h2⟩ := ih2
    exact ⟨e1.trans e2, fun i => (h2 (e1 i)).trans (h1 i)⟩

private theorem weightedTreedepth_star_perm {a k₁ k₂ : ℕ} {bs₁ bs₂ : List (ℕ × ℕ)}
    (hperm : bs₁.Perm bs₂) :
    weightedTreedepth (oneSubdividedStar bs₁.length)
      (SubdividedStarInstance.weightFn ⟨a, bs₁, k₁⟩) =
    weightedTreedepth (oneSubdividedStar bs₂.length)
      (SubdividedStarInstance.weightFn ⟨a, bs₂, k₂⟩) := by
  obtain ⟨e, he⟩ := exists_equiv_of_perm hperm
  let iso : oneSubdividedStar bs₁.length ≃g oneSubdividedStar bs₂.length :=
    { toFun := fun v => match v with
        | .center => .center | .mid i => .mid (e i) | .leaf i => .leaf (e i)
      invFun := fun v => match v with
        | .center => .center | .mid i => .mid (e.symm i) | .leaf i => .leaf (e.symm i)
      left_inv := fun v => by cases v <;> simp
      right_inv := fun v => by cases v <;> simp
      map_rel_iff' := fun {u v} => by cases u <;> cases v <;> simp [oneSubdividedStar] }
  exact weightedTreedepth_iso_eq (wG := SubdividedStarInstance.weightFn ⟨a, bs₁, k₁⟩)
    (wH := SubdividedStarInstance.weightFn ⟨a, bs₂, k₂⟩) iso fun v => by
    cases v with
    | center => rfl
    | mid i => exact congrArg Prod.fst (he i)
    | leaf i => exact congrArg Prod.snd (he i)

theorem decideSubdividedStar_eq_true_iff (x : SubdividedStarInstance) :
    decideSubdividedStar x = true ↔ x ∈ WeightedSubdividedStarTreedepth := by
  unfold decideSubdividedStar
  rw [mem_WeightedSubdividedStarTreedepth_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq]
  obtain ⟨hperm, hpw⟩ := sortBranches_spec x.branches
  set bs := sortBranches x.branches
  set x' : SubdividedStarInstance := ⟨x.wCenter, bs, x.k⟩
  have hsort : IsSortedStarWeights x'.weightFn := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact ⟨le_rfl, fun _ => le_rfl⟩
    · have hrel := List.pairwise_iff_getElem.mp hpw i.1 j.1 i.2 j.2 hlt
      simp only [branchLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hrel
      change (bs[j.1]).2 ≤ (bs[i.1]).2 ∧ ((bs[i.1]).2 = (bs[j.1]).2 → (bs[i.1]).1 ≤ (bs[j.1]).1)
      omega
  have hwtd_eq : weightedTreedepth (oneSubdividedStar x.branches.length) x.weightFn =
      weightedTreedepth (oneSubdividedStar bs.length) x'.weightFn :=
    weightedTreedepth_star_perm (a := x.wCenter) (k₁ := x.k) (k₂ := x.k) hperm.symm
  rw [hwtd_eq, weightedTreedepth_oneSubdividedStar_le_iff hsort]
  have hcand : (∃ i < bs.length + 1, candidateDepth x.wCenter bs i ≤ x.k) ↔
      ∃ i ≤ bs.length, weightedDepth (starCandidateDecomp bs.length i) x'.weightFn ≤ x.k := by
    constructor <;> rintro ⟨i, hi, hle⟩
    · have hi' : i ≤ bs.length := Nat.lt_succ_iff.mp hi
      rw [candidateDepth_eq_weightedDepth x' hi'] at hle
      exact ⟨i, hi', hle⟩
    · refine ⟨i, Nat.lt_succ_of_le hi, ?_⟩
      rwa [candidateDepth_eq_weightedDepth x' hi]
  rw [hcand]
  tauto

private theorem encList_length_perm {α : Type*} {enc : α ↪ List Bool} {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : (encList enc l₁).length = (encList enc l₂).length := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    rw [encList_cons, encList_cons, List.length_append, List.length_append, ih]
  | swap a b l =>
    rw [encList_cons, encList_cons, encList_cons, encList_cons]
    simp only [List.length_append]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem computableInPolyTime_decideSubdividedStar :
    ComputableInPolyTime decideSubdividedStar encSubdividedStarInstance encBool := by
  unfold decideSubdividedStar
  set encI := encSubdividedStarInstance
  set encP := encPair encNat encNat
  set encLP := encList encP
  have ha := encSubdividedStarInstance_wCenter_polyTime id'
  have hbs := encSubdividedStarInstance_branches_polyTime id'
  have hk := encSubdividedStarInstance_k_polyTime id'
  have hbranchLe : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => branchLe q.1 q.2)
      (encPair encP encP) encBool := by
    unfold branchLe
    have h1 := fst encP encP; have h2 := snd encP encP
    have hp1 := (fst encNat encNat).comp h1; have hp2 := (snd encNat encNat).comp h1
    have hq1 := (fst encNat encNat).comp h2; have hq2 := (snd encNat encNat).comp h2
    have hc1 := binary_lt' hq2 hp2
    have hc2 := bool_and.comp ((ComputableInPolyTime.beq hp2 hq2).prod (binary_le' hp1 hq1))
    exact bool_or.comp (hc1.prod hc2)
  have hinsert : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List (ℕ × ℕ) => insertBranch q.1 q.2)
      (encPair encP encLP) encLP := by
    unfold insertBranch
    have hp := fst encP encLP; have hl := snd encP encLP
    have hflt1 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List (ℕ × ℕ) => q.2.filter fun r => branchLe r q.1)
        (encPair encP encLP) encLP := by
      refine filterWithInput hl ?_
      have hq := fst (encPair encP encLP) encP; have hr := snd (encPair encP encLP) encP
      exact hbranchLe.comp (hr.prod (hp.comp hq))
    have hflt2 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List (ℕ × ℕ) => q.2.filter fun r => !(branchLe r q.1))
        (encPair encP encLP) encLP := by
      refine filterWithInput hl ?_
      have hq := fst (encPair encP encLP) encP; have hr := snd (encPair encP encLP) encP
      exact bool_not.comp (hbranchLe.comp (hr.prod (hp.comp hq)))
    exact (listAppend encP).comp (hflt1.prod ((cons encP).comp (hp.prod hflt2)))
  have hsort : ComputableInPolyTime sortBranches encLP encLP := by
    unfold sortBranches
    refine foldlWith_of_bounded_growth (encA := encP) (encL := encLP) (encP := encLP)
      (encB := encLP) (par := id) (step := fun _ acc p => insertBranch p acc)
      id' id' (const [])
      (hinsert.comp ((snd (encPair encLP encLP) encP).prod
        ((snd encLP encLP).comp (fst (encPair encLP encLP) encP))))
      (growth := fun l => (encLP l).length + 4)
      (PolyBounded.of_forall_le 4 1 fun l => by simp; omega)
      (fun l acc p hp => by
        dsimp only [encLP]
        rw [encList_length_perm (insertBranch_perm p acc), encList_cons, List.length_append]
        have hfp : (frame (encP p)).length ≤ (encList encP l).length := by
          induction l with
          | nil => cases hp
          | cons a t ih =>
            rw [encList_cons, List.length_append]
            rcases List.mem_cons.mp hp with rfl | ht
            · omega
            · have := ih ht; omega
        omega)
  have hsorted := hsort.comp hbs
  have hgetP : ∀ {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List (ℕ × ℕ)} {i : γ → ℕ},
      ComputableInPolyTime l encIn encLP → ComputableInPolyTime i encIn encUnary →
      ComputableInPolyTime (fun z => (l z).getD (i z) (0, 0)) encIn encP :=
    fun hl hi => listGetDWithInput hl hi (0, 0)
  have hfoldMax : ∀ {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List ℕ} {init : γ → ℕ},
      ComputableInPolyTime l encIn (encList encNat) → ComputableInPolyTime init encIn encNat →
      ComputableInPolyTime (fun z => (l z).foldl max (init z)) encIn encNat :=
    fun {γ encIn l init} hl hinit => by
      have hmem_le : ∀ {xs : List ℕ} {v : ℕ},
          v ∈ xs → (encNat v).length ≤ (encList encNat xs).length := by
        intro xs v hv; induction xs with
        | nil => cases hv
        | cons a t ih =>
          rw [encList_cons, List.length_append, length_frame]
          rcases List.mem_cons.mp hv with rfl | ht <;> [omega; (have := ih ht; omega)]
      exact foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat)
        (encP := encIn) (encB := encNat) (par := id) (list := l) (init := init)
        (step := fun _ a v => max a v) id' hl hinit
        (binary_max' ((snd encIn encNat).comp (fst (encPair encIn encNat) encNat))
          (snd (encPair encIn encNat) encNat))
        (growth := fun z => (encList encNat (l z)).length)
        hl.polyBounded_length (fun _ acc v hv => by
          rcases le_total acc v with h | h
          · rw [max_eq_right h]; have := hmem_le hv; omega
          · rw [max_eq_left h]; omega)
  have hcand : ComputableInPolyTime
      (fun q : SubdividedStarInstance × ℕ =>
        candidateDepth q.1.wCenter (sortBranches q.1.branches) q.2)
      (encPair encI encUnary) encNat := by
    unfold candidateDepth
    set encQ := encPair encI encUnary
    have hx := fst encI encUnary; have hi := snd encI encUnary
    have haQ := ha.comp hx; have hbsQ := hsorted.comp hx
    have hnQ := (length encP).comp hbsQ
    have hpref : ComputableInPolyTime
        (fun q : SubdividedStarInstance × ℕ =>
          ((List.range q.2).map fun j => ((sortBranches q.1.branches).getD j (0, 0)).1).sum)
        encQ encNat := by
      refine binary_sum.comp (mapWithInput (range.comp hi) ?_)
      exact (fst encNat encNat).comp
        (hgetP (hbsQ.comp (fst encQ encUnary)) (snd encQ encUnary))
    have hmaxAbove : ComputableInPolyTime
        (fun q : SubdividedStarInstance × ℕ =>
          ((List.range q.2).map fun j =>
            ((List.range (j + 1)).map fun l => ((sortBranches q.1.branches).getD l (0, 0)).1).sum +
              ((sortBranches q.1.branches).getD j (0, 0)).2).foldl max 0)
        encQ encNat := by
      refine hfoldMax ?_ (const 0)
      refine mapWithInput (range.comp hi) ?_
      set encR := encPair encQ encUnary
      have hqR := fst encQ encUnary; have hjR := snd encQ encUnary
      have hbsR := hbsQ.comp hqR
      have hsumR : ComputableInPolyTime
          (fun r : (SubdividedStarInstance × ℕ) × ℕ =>
            ((List.range (r.2 + 1)).map fun l =>
              ((sortBranches r.1.1.branches).getD l (0, 0)).1).sum)
          encR encNat := by
        refine binary_sum.comp (mapWithInput (range.comp (unary_add' hjR (const 1))) ?_)
        exact (fst encNat encNat).comp
          (hgetP (hbsR.comp (fst encR encUnary)) (snd encR encUnary))
      have hcj := (snd encNat encNat).comp (hgetP hbsR hjR)
      exact binary_add' hsumR hcj
    have hmaxBelow : ComputableInPolyTime
        (fun q : SubdividedStarInstance × ℕ =>
          ((List.range ((sortBranches q.1.branches).length - q.2)).map fun j =>
            (((List.range q.2).map fun x => ((sortBranches q.1.branches).getD x (0, 0)).1).sum +
              q.1.wCenter + ((sortBranches q.1.branches).getD (q.2 + j) (0, 0)).1 +
              ((sortBranches q.1.branches).getD (q.2 + j) (0, 0)).2)).foldl max
            (((List.range q.2).map fun x => ((sortBranches q.1.branches).getD x (0, 0)).1).sum +
              q.1.wCenter))
        encQ encNat := by
      refine hfoldMax ?_ (binary_add' hpref haQ)
      refine mapWithInput (range.comp (unary_sub' hnQ hi)) ?_
      set encR := encPair encQ encUnary
      have hqR := fst encQ encUnary; have hjR := snd encQ encUnary
      have hbsR := hbsQ.comp hqR
      have hidx := unary_add' (hi.comp hqR) hjR
      have hpR := hgetP hbsR hidx
      exact binary_add'
        (binary_add' (binary_add' (hpref.comp hqR) (haQ.comp hqR)) ((fst encNat encNat).comp hpR))
        ((snd encNat encNat).comp hpR)
    exact binary_max' hmaxAbove hmaxBelow
  have hposA := binary_lt' (const 0) ha
  have hposB : ComputableInPolyTime
      (fun x : SubdividedStarInstance =>
        x.branches.all fun p => decide (0 < p.1) && decide (0 < p.2)) encI encBool :=
    allWithInput hbs (bool_and.comp
      ((binary_lt' (const 0) ((fst encNat encNat).comp (snd encI encP))).prod
       (binary_lt' (const 0) ((snd encNat encNat).comp (snd encI encP)))))
  have hany : ComputableInPolyTime
      (fun x : SubdividedStarInstance =>
        (List.range ((sortBranches x.branches).length + 1)).any fun i =>
          decide (candidateDepth x.wCenter (sortBranches x.branches) i ≤ x.k)) encI encBool :=
    anyWithInput (range.comp (unary_add' ((length encP).comp hsorted) (const 1)))
      (binary_le' hcand (hk.comp (fst encI encUnary)))
  exact bool_and.comp ((bool_and.comp (hposA.prod hposB)).prod hany)

/-- **Theorem 3** (`main.tex:414-705`): Weighted Treedepth is polynomial-time solvable on
1-subdivided stars. -/
theorem WeightedSubdividedStarTreedepth_mem_P :
    WeightedSubdividedStarTreedepth ∈ Cslib.Complexity.P encSubdividedStarInstance :=
  Cslib.Complexity.mem_P.mpr
    ⟨decideSubdividedStar, computableInPolyTime_decideSubdividedStar, fun x =>
      (decideSubdividedStar_eq_true_iff x).symm⟩

/-- Combined statement of **Theorem 3** (`main.tex:414-705`): exact characterization by the `n + 1`
candidate decompositions `T_0, …, T_n` on sorted 1-subdivided stars and polynomial-time membership
`WeightedSubdividedStarTreedepth ∈ P`. -/
theorem theorem_td_subdivided_star :
    (∀ (n : ℕ) (w : StarVertex n → ℕ), IsSortedStarWeights w →
      ∀ k : ℕ, weightedTreedepth (oneSubdividedStar n) w ≤ k ↔
        ∃ i ≤ n, weightedDepth (starCandidateDecomp n i) w ≤ k) ∧
    WeightedSubdividedStarTreedepth ∈ Cslib.Complexity.P encSubdividedStarInstance :=
  ⟨fun _ _ hsort _ => weightedTreedepth_oneSubdividedStar_le_iff hsort,
   WeightedSubdividedStarTreedepth_mem_P⟩

end Papers.arxiv_2510_18584
