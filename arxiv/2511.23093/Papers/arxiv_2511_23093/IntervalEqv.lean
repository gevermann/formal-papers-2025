module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Čertík, Andreas Emil Feldmann,
   Jaroslav Nešetřil, Paweł Rzążewski, "On Computational Aspects of Ordered Matching Problems",
   arXiv:2511.23093, https://arxiv.org/abs/2511.23093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_2511_23093.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort

/-!
# Flat Interval Equivalence Relations, Quotients, and Finest Matching Closure

Formalizes the polynomial-time uncolored ordered matching core algorithm underlying Section 5
(Theorem 3, `thm:matchfpt`) and Section 6 (Corollary 4) of Čertík, Feldmann, Nešetřil, and
Rzążewski, *On Computational Aspects of Ordered Matching Problems* (`arXiv:2511.23093`).

## Main definitions

* `mkRel`, `eqvGet`, `IsIntervalEqv`, `eqvReps`, `quotientGraph`: flat bitstring representation and
  quotients of interval equivalence relations on `Fin n`.
* `OrderedGraph.removeIsolated`: induced ordered subgraph on non-isolated vertices.
* `finestMatchingEqv`: polynomial-time least matching-compatible interval equivalence relation.

## Main results

* `quotientHom`, `quotientFactor`: universal quotient homomorphism and factoring for interval
  equivalence relations.
* `OrderedGraph.hasOrderedHom_removeIsolated_iff`: deleting isolated vertices preserves
  homomorphisms whenever at least one edge exists.
* `isIntervalEqv_finestMatchingEqv`, `finestMatchingEqv_kernel_bound`,
  `isOrderedMatching_quotientGraph_finestMatchingEqv`: correctness of the finest matching closure.
-/

public section

namespace Papers.arxiv_2511_23093

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Flat relation bitstrings and interval equivalence quotients -/

/-- Build a flat `n * n` row-major relation bitstring from a Boolean predicate `p u v`. -/
@[expose]
def mkRel (n : ℕ) (p : ℕ → ℕ → Bool) : List Bool :=
  (List.range n).flatMap fun u => (List.range n).map fun v => p u v

/-- Read `(u, v)` from a flat `n * n` row-major relation bitstring. -/
@[expose]
def eqvGet (n : ℕ) (eqv : List Bool) (u v : ℕ) : Bool :=
  eqv.getD (u * n + v) false

private theorem length_flatMap_range_map (n k : ℕ) (p : ℕ → ℕ → Bool) :
    ((List.range k).flatMap fun u => (List.range n).map fun v => p u v).length = k * n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
      List.length_map, List.length_range, Nat.succ_mul]

/-- `mkRel 0 p = []`. -/
@[simp]
theorem mkRel_zero (p : ℕ → ℕ → Bool) : mkRel 0 p = [] := rfl

/-- The length of `mkRel n p` is `n * n`. -/
theorem length_mkRel (n : ℕ) (p : ℕ → ℕ → Bool) : (mkRel n p).length = n * n :=
  length_flatMap_range_map n n p

private theorem getD_flatMap_range_map {n k u v : ℕ} {p : ℕ → ℕ → Bool}
    (hu : u < k) (hv : v < n) :
    (((List.range k).flatMap fun i => (List.range n).map fun j => p i j).getD (u * n + v) false) =
      p u v := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range k).flatMap fun i => (List.range n).map fun j => p i j).length =
        k * n := length_flatMap_range_map n k p
    by_cases huk : u < k
    · have hlt : u * n + v < k * n := by
        calc u * n + v < u * n + n := Nat.add_lt_add_left hv _
          _ = (u + 1) * n := (Nat.succ_mul u n).symm
          _ ≤ k * n := Nat.mul_le_mul_right n huk
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen]; omega),
        List.getElem_append_left (by rw [hlen]; exact hlt),
        ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hlt)]
      exact ih huk
    · have huk' : u = k := by omega
      subst huk'
      have hge : u * n ≤ u * n + v := Nat.le_add_right _ _
      have hlt' : u * n + v < (List.flatMap (fun i => (List.range n).map fun j => p i j)
          (List.range u) ++ (List.range n).map fun j => p u j).length := by
        rw [List.length_append, hlen, List.length_map, List.length_range]; omega
      rw [List.getD_eq_getElem _ _ hlt', List.getElem_append_right (by rw [hlen]; exact hge)]
      simp [hlen]

/-- Lookup on `mkRel n p` recovers `p u v` for `u, v < n`. -/
theorem eqvGet_mkRel {n u v : ℕ} {p : ℕ → ℕ → Bool} (hu : u < n) (hv : v < n) :
    eqvGet n (mkRel n p) u v = p u v :=
  getD_flatMap_range_map hu hv

/-- Polynomial-time construction of flat relation bitstrings via `mkRel`. -/
theorem computableInPolyTime_mkRel {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {p : γ → ℕ → ℕ → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hp : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => p q.1.1 q.1.2 q.2)
      (encPair (encPair enc encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun x => mkRel (n x) (p x)) enc encBits := by
  have hlist : ComputableInPolyTime (fun x => mkRel (n x) (p x)) enc (encList encBool) := by
    unfold mkRel
    have hinner : ComputableInPolyTime (fun q : γ × ℕ => (List.range (n q.1)).map fun v =>
        p q.1 q.2 v) (encPair enc encUnary) (encList encBool) :=
      mapWithInput (range.comp (hn.comp (fst _ _))) hp
    exact flatMapWithInput (range.comp hn) hinner
  exact listToBits.comp hlist

/-- `eqv` encodes a reflexive, symmetric, transitive interval equivalence relation on `Fin n`. -/
structure IsIntervalEqv (n : ℕ) (eqv : List Bool) : Prop where
  /-- Length invariant `eqv.length = n * n`. -/
  len : eqv.length = n * n
  /-- Reflexivity. -/
  refl : ∀ u : Fin n, eqvGet n eqv u.val u.val = true
  /-- Symmetry. -/
  symm : ∀ {u v : Fin n}, eqvGet n eqv u.val v.val = true → eqvGet n eqv v.val u.val = true
  /-- Transitivity. -/
  trans : ∀ {u v w : Fin n}, eqvGet n eqv u.val v.val = true → eqvGet n eqv v.val w.val = true →
    eqvGet n eqv u.val w.val = true
  /-- Interval convexity: every equivalence class is a contiguous interval of `Fin n`. -/
  interval : ∀ {a b u : Fin n}, eqvGet n eqv a.val b.val = true → a ≤ u → u ≤ b →
    eqvGet n eqv a.val u.val = true

/-- Ordered representatives (minimum vertex of each `eqv`-class) in `0 .. n - 1`. -/
@[expose]
def eqvReps (n : ℕ) (eqv : List Bool) : List ℕ :=
  (List.range n).filter fun u =>
    (List.range n).all fun w => !eqvGet n eqv u w || decide (u ≤ w)

/-- Membership in `eqvReps n eqv` characterizes minimum elements of `eqv`-classes. -/
theorem mem_eqvReps_iff {n : ℕ} {eqv : List Bool} {u : ℕ} :
    u ∈ eqvReps n eqv ↔ u < n ∧ ∀ w < n, eqvGet n eqv u w = true → u ≤ w := by
  simp only [eqvReps, List.mem_filter, List.mem_range, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  refine and_congr_right fun _ => forall_congr' fun w => imp_congr_right fun _ => ?_
  constructor
  · intro h heqv
    rcases h with hf | hle
    · simp [heqv] at hf
    · exact hle
  · intro h
    by_cases heqv : eqvGet n eqv u w = true
    · exact Or.inr (h heqv)
    · exact Or.inl (Bool.eq_false_iff.mpr heqv)

/-- `eqvReps n eqv` is strictly increasing. -/
theorem pairwise_lt_eqvReps (n : ℕ) (eqv : List Bool) : (eqvReps n eqv).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

/-- Every element of `eqvReps n eqv` is `< n`. -/
theorem lt_of_mem_eqvReps {n : ℕ} {eqv : List Bool} {u : ℕ} (hu : u ∈ eqvReps n eqv) : u < n :=
  (mem_eqvReps_iff.mp hu).1

/-- For an interval equivalence relation, every `u : Fin n` has a unique representative in
`eqvReps n eqv` belonging to its equivalence class. -/
theorem existsUnique_rep_of_isIntervalEqv {n : ℕ} {eqv : List Bool} (heqv : IsIntervalEqv n eqv)
    (u : Fin n) : ∃! i : Fin (eqvReps n eqv).length,
      eqvGet n eqv u.val ((eqvReps n eqv)[i.val]) = true := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun w => eqvGet n eqv u.val w.val = true
  have hS : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heqv.refl u⟩⟩
  let r := S.min' hS
  have hr_mem : r ∈ S := Finset.min'_mem S hS
  have hr_eqv : eqvGet n eqv u.val r.val = true := (Finset.mem_filter.mp hr_mem).2
  have hr_min : ∀ w : Fin n, eqvGet n eqv r.val w.val = true → r ≤ w := by
    intro w hw
    exact Finset.min'_le S w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heqv.trans hr_eqv hw⟩)
  have hr_in : r.val ∈ eqvReps n eqv :=
    mem_eqvReps_iff.mpr ⟨r.isLt, fun w hw h => hr_min ⟨w, hw⟩ h⟩
  obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hr_in
  refine ⟨⟨idx, hidx⟩, by simpa [hidx_eq] using hr_eqv, fun j hj => ?_⟩
  have hrep_j := mem_eqvReps_iff.mp (List.getElem_mem j.isLt)
  have hrep_i := mem_eqvReps_iff.mp (List.getElem_mem hidx)
  have hrel : eqvGet n eqv ((eqvReps n eqv)[idx]) ((eqvReps n eqv)[j.val]) = true :=
    heqv.trans (u := ⟨_, hrep_i.1⟩) (v := u) (w := ⟨_, hrep_j.1⟩)
      (heqv.symm (u := u) (v := ⟨_, hrep_i.1⟩) (by simpa [hidx_eq] using hr_eqv)) hj
  have hle1 : (eqvReps n eqv)[idx] ≤ (eqvReps n eqv)[j.val] :=
    hrep_i.2 _ hrep_j.1 hrel
  have hle2 : (eqvReps n eqv)[j.val] ≤ (eqvReps n eqv)[idx] :=
    hrep_j.2 _ hrep_i.1 (heqv.symm (u := ⟨_, hrep_i.1⟩) (v := ⟨_, hrep_j.1⟩) hrel)
  have heq_val : (eqvReps n eqv)[j.val] = (eqvReps n eqv)[idx] := le_antisymm hle2 hle1
  have hnd : (eqvReps n eqv).Nodup := (pairwise_lt_eqvReps n eqv).nodup
  exact Fin.ext (hnd.getElem_inj_iff.mp heq_val)

/-- Representative class index of `u : Fin n` under an interval equivalence relation `eqv`. -/
noncomputable def repOf {n : ℕ} {eqv : List Bool} (heqv : IsIntervalEqv n eqv) (u : Fin n) :
    Fin (eqvReps n eqv).length :=
  Classical.choose (existsUnique_rep_of_isIntervalEqv heqv u)

/-- Every vertex is `eqv`-equivalent to its representative `repOf heqv u`. -/
theorem repOf_eqv {n : ℕ} {eqv : List Bool} (heqv : IsIntervalEqv n eqv) (u : Fin n) :
    eqvGet n eqv u.val ((eqvReps n eqv)[(repOf heqv u).val]) = true :=
  (Classical.choose_spec (existsUnique_rep_of_isIntervalEqv heqv u)).1

/-- Uniqueness characterization of `repOf heqv u`. -/
theorem repOf_eq_of_eqv {n : ℕ} {eqv : List Bool} (heqv : IsIntervalEqv n eqv) (u : Fin n)
    {i : Fin (eqvReps n eqv).length} (hi : eqvGet n eqv u.val ((eqvReps n eqv)[i.val]) = true) :
    repOf heqv u = i :=
  ((Classical.choose_spec (existsUnique_rep_of_isIntervalEqv heqv u)).2 i hi).symm

/-- For every `u : Fin n`, `(eqvReps n eqv)[repOf heqv u] ≤ u`. -/
theorem rep_le_self {n : ℕ} {eqv : List Bool} (heqv : IsIntervalEqv n eqv) (u : Fin n) :
    (eqvReps n eqv)[(repOf heqv u).val] ≤ u.val := by
  have hmem := mem_eqvReps_iff.mp (List.getElem_mem (repOf heqv u).isLt)
  exact hmem.2 u.val u.isLt (heqv.symm (u := u) (v := ⟨_, hmem.1⟩) (repOf_eqv heqv u))

/-- Two vertices share a representative iff they are `eqv`-equivalent. -/
theorem repOf_eq_iff {n : ℕ} {eqv : List Bool} (heqv : IsIntervalEqv n eqv) (u v : Fin n) :
    repOf heqv u = repOf heqv v ↔ eqvGet n eqv u.val v.val = true := by
  constructor
  · intro h
    have hv := repOf_eqv heqv v
    have hrep : (eqvReps n eqv)[(repOf heqv u).val] = (eqvReps n eqv)[(repOf heqv v).val] := by
      congr 1; exact congrArg Fin.val h
    rw [← hrep] at hv
    have hu_lt := lt_of_mem_eqvReps (List.getElem_mem (repOf heqv u).isLt)
    exact heqv.trans (u := u) (v := ⟨_, hu_lt⟩) (w := v)
      (repOf_eqv heqv u) (heqv.symm (u := v) (v := ⟨_, hu_lt⟩) hv)
  · intro h
    have hv_lt := lt_of_mem_eqvReps (List.getElem_mem (repOf heqv v).isLt)
    exact repOf_eq_of_eqv heqv u (heqv.trans (u := u) (v := v) (w := ⟨_, hv_lt⟩)
      h (repOf_eqv heqv v))

/-- `repOf` sends the `i`-th representative to `i`. -/
theorem repOf_reps {n : ℕ} {eqv : List Bool} (heqv : IsIntervalEqv n eqv)
    (i : Fin (eqvReps n eqv).length) :
    repOf heqv ⟨(eqvReps n eqv)[i.val], lt_of_mem_eqvReps (List.getElem_mem i.isLt)⟩ = i :=
  repOf_eq_of_eqv heqv _ (heqv.refl _)

/-- `repOf` is weakly monotone on `Fin n` for every interval equivalence relation. -/
theorem repOf_monotone {n : ℕ} {eqv : List Bool} (heqv : IsIntervalEqv n eqv) :
    Monotone (repOf heqv) := by
  intro u v huv
  by_contra hgt
  have hlt : repOf heqv v < repOf heqv u := lt_of_not_ge hgt
  have hrep_lt : (eqvReps n eqv)[(repOf heqv v).val] < (eqvReps n eqv)[(repOf heqv u).val] :=
    List.pairwise_iff_getElem.mp (pairwise_lt_eqvReps n eqv) _ _ _ _ hlt
  have hru_le_u : (eqvReps n eqv)[(repOf heqv u).val] ≤ u.val := rep_le_self heqv u
  let rv : Fin n := ⟨(eqvReps n eqv)[(repOf heqv v).val],
    lt_of_mem_eqvReps (List.getElem_mem (repOf heqv v).isLt)⟩
  let ru : Fin n := ⟨(eqvReps n eqv)[(repOf heqv u).val],
    lt_of_mem_eqvReps (List.getElem_mem (repOf heqv u).isLt)⟩
  have hrv_v : eqvGet n eqv rv.val v.val = true := heqv.symm (repOf_eqv heqv v)
  have hrv_ru : eqvGet n eqv rv.val ru.val = true :=
    heqv.interval hrv_v (le_of_lt hrep_lt) (le_trans hru_le_u huv)
  have hru_rv : eqvGet n eqv ru.val rv.val = true := heqv.symm hrv_ru
  have hru_min := (mem_eqvReps_iff.mp (List.getElem_mem (repOf heqv u).isLt)).2 rv.val rv.isLt
    hru_rv
  exact not_lt_of_ge hru_min hrep_lt

/-- Check that no edge of `G` has both endpoints in the same `eqv`-class. -/
@[expose]
def eqvIsIndependent (G : OrderedGraph) (eqv : List Bool) : Bool :=
  (List.range G.numVertices).all fun u =>
    (List.range G.numVertices).all fun v =>
      !G.adjBool u v || !eqvGet G.numVertices eqv u v

/-- `eqvIsIndependent G eqv = true` iff no edge lies inside an `eqv`-class. -/
theorem eqvIsIndependent_eq_true_iff (G : OrderedGraph) (eqv : List Bool) :
    eqvIsIndependent G eqv = true ↔
      ∀ u v : Fin G.numVertices, G.toSimpleGraph.Adj u v →
        eqvGet G.numVertices eqv u.val v.val = false := by
  simp only [eqvIsIndependent, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · intro h u v huv
    have := h u.val u.isLt v.val v.isLt
    have hadj := (G.adjBool_eq_true_iff u v).mpr huv
    simpa [hadj] using this
  · intro h u hu v hv
    by_cases hadj : G.adjBool u v = true
    · exact Or.inr (h ⟨u, hu⟩ ⟨v, hv⟩ ((G.adjBool_eq_true_iff ⟨u, hu⟩ ⟨v, hv⟩).mp hadj))
    · exact Or.inl (Bool.eq_false_iff.mpr hadj)

/-- Quotient `OrderedGraph` of `G` by an interval equivalence relation `eqv`. -/
@[expose]
def quotientGraph (G : OrderedGraph) (eqv : List Bool) : OrderedGraph :=
  let reps := eqvReps G.numVertices eqv
  ⟨reps.length, (List.range reps.length).flatMap fun i =>
    ((List.range reps.length).filter fun j =>
      (List.range G.numVertices).any fun u =>
        (List.range G.numVertices).any fun v =>
          eqvGet G.numVertices eqv u (reps.getD i 0) &&
            eqvGet G.numVertices eqv v (reps.getD j 0) && G.adjBool u v).map fun j => (i, j)⟩

/-- Adjacency characterization for `quotientGraph G eqv`. -/
theorem quotientGraph_adj_iff {G : OrderedGraph} {eqv : List Bool}
    (heqv : IsIntervalEqv G.numVertices eqv)
    (i j : Fin (quotientGraph G eqv).numVertices) :
    (quotientGraph G eqv).toSimpleGraph.Adj i j ↔
      i ≠ j ∧ ∃ u v : Fin G.numVertices,
        repOf heqv u = i ∧ repOf heqv v = j ∧ G.toSimpleGraph.Adj u v := by
  rw [OrderedGraph.toSimpleGraph_adj]
  simp only [quotientGraph, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    List.any_eq_true, Bool.and_eq_true, Prod.mk.injEq]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro (⟨i', hi', j', ⟨hj', ⟨u, hu, v, hv, ⟨h1, h2⟩, hadj⟩⟩, hi_eq, hj_eq⟩ |
      ⟨j', hj', i', ⟨hi', ⟨u, hu, v, hv, ⟨h1, h2⟩, hadj⟩⟩, hj_eq, hi_eq⟩)
    · subst hi_eq; subst hj_eq
      rw [List.getD_eq_getElem _ _ hi'] at h1
      rw [List.getD_eq_getElem _ _ hj'] at h2
      exact ⟨⟨u, hu⟩, ⟨v, hv⟩, repOf_eq_of_eqv heqv ⟨u, hu⟩ h1, repOf_eq_of_eqv heqv ⟨v, hv⟩ h2,
        (G.adjBool_eq_true_iff ⟨u, hu⟩ ⟨v, hv⟩).mp hadj⟩
    · subst hi_eq; subst hj_eq
      rw [List.getD_eq_getElem _ _ hj'] at h1
      rw [List.getD_eq_getElem _ _ hi'] at h2
      exact ⟨⟨v, hv⟩, ⟨u, hu⟩, repOf_eq_of_eqv heqv ⟨v, hv⟩ h2, repOf_eq_of_eqv heqv ⟨u, hu⟩ h1,
        ((G.adjBool_eq_true_iff ⟨u, hu⟩ ⟨v, hv⟩).mp hadj).symm⟩
  · rintro ⟨u, v, hu, hv, hadj⟩
    left
    refine ⟨i.val, i.isLt, j.val, ⟨j.isLt, ⟨u.val, u.isLt, v.val, v.isLt,
      ⟨⟨?_, ?_⟩, (G.adjBool_eq_true_iff u v).mpr hadj⟩⟩⟩, rfl, rfl⟩
    · rw [List.getD_eq_getElem _ _ i.isLt, ← hu]; exact repOf_eqv heqv u
    · rw [List.getD_eq_getElem _ _ j.isLt, ← hv]; exact repOf_eqv heqv v

/-- The canonical surjective ordered homomorphism `G → quotientGraph G eqv`. -/
@[expose]
noncomputable def quotientHom {G : OrderedGraph} {eqv : List Bool}
    (heqv : IsIntervalEqv G.numVertices eqv)
    (hind : eqvIsIndependent G eqv = true) :
    OrderedHom G.toSimpleGraph (quotientGraph G eqv).toSimpleGraph where
  toFun := repOf heqv
  monotone' := repOf_monotone heqv
  map_rel' := by
    intro u v huv
    have hneq : repOf heqv u ≠ repOf heqv v := fun heq => by
      have hfalse := (eqvIsIndependent_eq_true_iff G eqv).mp hind u v huv
      have htrue := (repOf_eq_iff heqv u v).mp heq
      simp [hfalse] at htrue
    exact (quotientGraph_adj_iff heqv _ _).mpr ⟨hneq, u, v, rfl, rfl, huv⟩

/-- Universal factoring: any ordered homomorphism `f : G → H` whose kernel contains `eqv` factors
uniquely through `quotientHom`. -/
@[expose]
def quotientFactor {G : OrderedGraph} {W : Type*} [LinearOrder W] {H : SimpleGraph W}
    {eqv : List Bool} (heqv : IsIntervalEqv G.numVertices eqv)
    (f : OrderedHom G.toSimpleGraph H)
    (hker : ∀ u v : Fin G.numVertices, eqvGet G.numVertices eqv u.val v.val = true → f u = f v) :
    OrderedHom (quotientGraph G eqv).toSimpleGraph H where
  toFun i := f ⟨(eqvReps G.numVertices eqv)[i.val], lt_of_mem_eqvReps (List.getElem_mem i.isLt)⟩
  monotone' i j hij := by
    apply f.monotone'
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (List.pairwise_iff_getElem.mp (pairwise_lt_eqvReps G.numVertices eqv)
        i.val j.val i.isLt j.isLt hlt)
  map_rel' := by
    intro i j hij
    obtain ⟨_, u, v, rfl, rfl, huv⟩ := (quotientGraph_adj_iff heqv i j).mp hij
    have hu : f ⟨(eqvReps G.numVertices eqv)[(repOf heqv u).val],
        lt_of_mem_eqvReps (List.getElem_mem (repOf heqv u).isLt)⟩ = f u :=
      (hker u _ (repOf_eqv heqv u)).symm
    have hv : f ⟨(eqvReps G.numVertices eqv)[(repOf heqv v).val],
        lt_of_mem_eqvReps (List.getElem_mem (repOf heqv v).isLt)⟩ = f v :=
      (hker v _ (repOf_eqv heqv v)).symm
    rw [hu, hv]
    exact f.map_rel' huv

/-! ### Removing isolated vertices -/

/-- List of non-isolated vertices of `G` in strictly increasing order. -/
@[expose]
def OrderedGraph.nonIsolatedVertices (G : OrderedGraph) : List ℕ :=
  (List.range G.numVertices).filter fun u =>
    (List.range G.numVertices).any fun v => G.adjBool u v

/-- Subgraph of `G` induced on its non-isolated vertices. -/
@[expose]
def OrderedGraph.removeIsolated (G : OrderedGraph) : OrderedGraph :=
  let vs := G.nonIsolatedVertices
  ⟨vs.length, (List.range vs.length).flatMap fun i =>
    ((List.range vs.length).filter fun j =>
      G.adjBool (vs.getD i 0) (vs.getD j 0)).map fun j => (i, j)⟩

/-- `G.removeIsolated.numVertices` equals `G.nonIsolatedVertices.length`. -/
theorem OrderedGraph.removeIsolated_numVertices (G : OrderedGraph) :
    G.removeIsolated.numVertices = G.nonIsolatedVertices.length := rfl

/-- A graph with `0` vertices has no non-isolated vertices. -/
theorem OrderedGraph.nonIsolatedVertices_of_numVertices_zero {G : OrderedGraph}
    (h : G.numVertices = 0) : G.nonIsolatedVertices = [] := by
  simp [nonIsolatedVertices, h]

/-- Membership characterization of `OrderedGraph.nonIsolatedVertices`. -/
theorem OrderedGraph.mem_nonIsolatedVertices_iff {G : OrderedGraph} {u : ℕ} :
    u ∈ G.nonIsolatedVertices ↔
      ∃ hu : u < G.numVertices, ∃ v : Fin G.numVertices, G.toSimpleGraph.Adj ⟨u, hu⟩ v := by
  simp only [nonIsolatedVertices, List.mem_filter, List.mem_range, List.any_eq_true]
  constructor
  · rintro ⟨hu, v, hv, hadj⟩
    exact ⟨hu, ⟨v, hv⟩, (G.adjBool_eq_true_iff ⟨u, hu⟩ ⟨v, hv⟩).mp hadj⟩
  · rintro ⟨hu, v, hadj⟩
    exact ⟨hu, v.val, v.isLt, (G.adjBool_eq_true_iff ⟨u, hu⟩ v).mpr hadj⟩

/-- Adjacency characterization of `OrderedGraph.removeIsolated`. -/
theorem OrderedGraph.removeIsolated_adj_iff (G : OrderedGraph)
    (i j : Fin G.removeIsolated.numVertices) :
    G.removeIsolated.toSimpleGraph.Adj i j ↔
      G.toSimpleGraph.Adj
        ⟨G.nonIsolatedVertices[i.val], (mem_nonIsolatedVertices_iff.mp (List.getElem_mem i.isLt)).1⟩
        ⟨G.nonIsolatedVertices[j.val],
          (mem_nonIsolatedVertices_iff.mp (List.getElem_mem j.isLt)).1⟩ := by
  rw [OrderedGraph.toSimpleGraph_adj]
  simp only [removeIsolated, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, (⟨i', hi', j', ⟨hj', hadj⟩, hi_eq, hj_eq⟩ |
      ⟨j', hj', i', ⟨hi', hadj⟩, hj_eq, hi_eq⟩)⟩
    · subst hi_eq; subst hj_eq
      rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at hadj
      exact (G.adjBool_eq_true_iff _ _).mp hadj
    · subst hi_eq; subst hj_eq
      rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hi'] at hadj
      exact ((G.adjBool_eq_true_iff _ _).mp hadj).symm
  · intro hadj
    have hne : i ≠ j := fun heq => by
      subst heq; exact G.toSimpleGraph.loopless.irrefl _ hadj
    refine ⟨hne, Or.inl ⟨i.val, i.isLt, j.val, ⟨j.isLt, ?_⟩, rfl, rfl⟩⟩
    rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt]
    exact (G.adjBool_eq_true_iff _ _).mpr hadj

/-- `G.removeIsolated` has no isolated vertices. -/
theorem OrderedGraph.removeIsolated_no_isolated (G : OrderedGraph)
    (i : Fin G.removeIsolated.numVertices) :
    ∃ j : Fin G.removeIsolated.numVertices, G.removeIsolated.toSimpleGraph.Adj i j := by
  obtain ⟨hu, v, hv_adj⟩ := mem_nonIsolatedVertices_iff.mp (List.getElem_mem i.isLt)
  have hv_mem : v.val ∈ G.nonIsolatedVertices :=
    mem_nonIsolatedVertices_iff.mpr ⟨v.isLt, ⟨G.nonIsolatedVertices[i.val], hu⟩, hv_adj.symm⟩
  obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hv_mem
  refine ⟨⟨j, hj⟩, (G.removeIsolated_adj_iff i ⟨j, hj⟩).mpr ?_⟩
  have h1 : (⟨G.nonIsolatedVertices[i.val],
      (mem_nonIsolatedVertices_iff.mp (List.getElem_mem i.isLt)).1⟩ : Fin G.numVertices) =
      ⟨G.nonIsolatedVertices[i.val], hu⟩ := rfl
  have h2 : (⟨G.nonIsolatedVertices[j],
      (mem_nonIsolatedVertices_iff.mp (List.getElem_mem hj)).1⟩ : Fin G.numVertices) = v :=
    Fin.ext hj_eq
  rw [h1, h2]
  exact hv_adj

/-- Canonical ordered subgraph embedding `G.removeIsolated ↪ₒ G`. -/
@[expose]
def OrderedGraph.removeIsolatedEmb (G : OrderedGraph) :
    OrderedSubgraphEmb G.removeIsolated.toSimpleGraph G.toSimpleGraph where
  toFun i := ⟨G.nonIsolatedVertices[i.val],
    (mem_nonIsolatedVertices_iff.mp (List.getElem_mem i.isLt)).1⟩
  strictMono' a b hab :=
    List.pairwise_iff_getElem.mp (List.pairwise_lt_range.filter _) a.val b.val a.isLt b.isLt hab
  map_rel' := fun {i j} hij => (G.removeIsolated_adj_iff i j).mp hij

/-- When `G.removeIsolated` is nonempty, `G → H` iff `G.removeIsolated → H` for any `H`. -/
theorem OrderedGraph.hasOrderedHom_removeIsolated_iff {G : OrderedGraph} {W : Type*}
    [LinearOrder W] {H : SimpleGraph W} (hpos : 0 < G.removeIsolated.numVertices) :
    HasOrderedHom G.toSimpleGraph H ↔ HasOrderedHom G.removeIsolated.toSimpleGraph H := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f.comp G.removeIsolatedEmb.toOrderedHom⟩
  · rintro ⟨f₁⟩
    let vs := G.nonIsolatedVertices
    have hsorted : vs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    let cnt : Fin G.numVertices → ℕ := fun u =>
      ((List.range vs.length).filter fun i => decide (vs.getD i 0 ≤ u.val)).length
    have hcnt_le : ∀ u : Fin G.numVertices, cnt u ≤ vs.length := fun u => by
      simpa [cnt] using (List.length_filter_le _ (List.range vs.length)).trans (by simp)
    have hcnt_mono : Monotone cnt := by
      intro u v huv
      apply list_filter_length_le_of_imp
      intro i _ h
      simp only [decide_eq_true_eq] at h ⊢
      exact le_trans h huv
    let idxFun : Fin G.numVertices → Fin vs.length := fun u =>
      if h0 : cnt u = 0 then ⟨0, hpos⟩ else ⟨cnt u - 1, by have := hcnt_le u; omega⟩
    have hidx_mono : Monotone idxFun := by
      intro u v huv
      have h := hcnt_mono huv
      simp only [idxFun, Fin.le_iff_val_le_val]
      split_ifs <;> dsimp <;> omega
    have hidx_eq : ∀ k : Fin vs.length,
        idxFun ⟨vs[k.val], (mem_nonIsolatedVertices_iff.mp (List.getElem_mem k.isLt)).1⟩ = k := by
      intro k
      have hfilt : (List.range vs.length).filter (fun i => decide (vs.getD i 0 ≤ vs[k.val])) =
          List.range (k.val + 1) := by
        apply list_eq_of_perm_of_pairwise_lt
        · rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) List.nodup_range]
          intro i
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
          constructor
          · rintro ⟨hi, hle⟩
            rw [List.getD_eq_getElem _ _ hi] at hle
            by_contra hge
            have hlt : k.val < i := by omega
            have := List.pairwise_iff_getElem.mp hsorted k.val i k.isLt hi hlt
            omega
          · intro hi
            have hi' : i < vs.length := by omega
            refine ⟨hi', ?_⟩
            rw [List.getD_eq_getElem _ _ hi']
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (List.pairwise_iff_getElem.mp hsorted i k.val hi' k.isLt hlt)
        · exact List.pairwise_lt_range.filter _
        · exact List.pairwise_lt_range
      have hcnt_k : cnt ⟨vs[k.val],
          (mem_nonIsolatedVertices_iff.mp (List.getElem_mem k.isLt)).1⟩ = k.val + 1 := by
        change ((List.range vs.length).filter fun i => decide (vs.getD i 0 ≤ vs[k.val])).length =
          k.val + 1
        rw [hfilt, List.length_range]
      simp [idxFun, hcnt_k]
    refine ⟨⟨fun u => f₁ (idxFun u), fun {u v} huv => ?_, fun u v h => f₁.monotone' (hidx_mono h)⟩⟩
    have hu_mem : u.val ∈ vs := mem_nonIsolatedVertices_iff.mpr ⟨u.isLt, v, huv⟩
    have hv_mem : v.val ∈ vs := mem_nonIsolatedVertices_iff.mpr ⟨v.isLt, u, huv.symm⟩
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hu_mem
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hv_mem
    have hu' : u = ⟨vs[i], (mem_nonIsolatedVertices_iff.mp (List.getElem_mem hi)).1⟩ :=
      Fin.ext hi_eq.symm
    have hv' : v = ⟨vs[j], (mem_nonIsolatedVertices_iff.mp (List.getElem_mem hj)).1⟩ :=
      Fin.ext hj_eq.symm
    rw [hu', hv', hidx_eq ⟨i, hi⟩, hidx_eq ⟨j, hj⟩]
    exact f₁.map_rel' ((G.removeIsolated_adj_iff ⟨i, hi⟩ ⟨j, hj⟩).mpr (by rwa [← hu', ← hv']))

/-! ### Step A: Finest matching-compatible interval equivalence relation -/

/-- Identity relation on `Fin n` as a flat `n * n` bitstring. -/
@[expose]
def initEqv (n : ℕ) : List Bool :=
  mkRel n fun u v => decide (u = v)

/-- `initEqv 0 = []`. -/
@[simp]
theorem initEqv_zero : initEqv 0 = [] := rfl

/-- Reading `(u, v)` from `initEqv n` returns `decide (u = v)`. -/
theorem eqvGet_initEqv {n u v : ℕ} (hu : u < n) (hv : v < n) :
    eqvGet n (initEqv n) u v = decide (u = v) :=
  eqvGet_mkRel hu hv

/-- One closure round on a flat `n * n` bitstring `eqv` for `G`: enforces reflexivity, symmetry,
transitivity, interval convexity, and same-side neighbor closure. -/
@[expose]
def matchingClosureStep (G : OrderedGraph) (eqv : List Bool) : List Bool :=
  let n := G.numVertices
  mkRel n fun u v =>
    decide (u = v) || eqvGet n eqv u v || eqvGet n eqv v u ||
      (List.range n).any (fun w => eqvGet n eqv u w && eqvGet n eqv w v) ||
      (List.range n).any (fun a => (List.range n).any fun b =>
        eqvGet n eqv a b &&
          decide (a ≤ u) && decide (u ≤ b) && decide (a ≤ v) && decide (v ≤ b)) ||
      (List.range n).any fun a => (List.range n).any fun b =>
        eqvGet n eqv a b && G.adjBool a u && G.adjBool b v

/-- Finest matching-homomorphism interval equivalence relation on `G`. -/
@[expose]
def finestMatchingEqv (G : OrderedGraph) : List Bool :=
  (matchingClosureStep G)^[G.numVertices * G.numVertices] (initEqv G.numVertices)

private theorem length_matchingClosureStep (G : OrderedGraph) (eqv : List Bool) :
    (matchingClosureStep G eqv).length = G.numVertices * G.numVertices :=
  length_mkRel G.numVertices _

private theorem length_iterate_matchingClosureStep (G : OrderedGraph) (k : ℕ) :
    ((matchingClosureStep G)^[k] (initEqv G.numVertices)).length =
      G.numVertices * G.numVertices := by
  cases k with
  | zero => exact length_mkRel G.numVertices _
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact length_matchingClosureStep G _

private theorem matchingClosureStep_mono (G : OrderedGraph) (eqv : List Bool)
    {u v : ℕ} (hu : u < G.numVertices) (hv : v < G.numVertices)
    (h : eqvGet G.numVertices eqv u v = true) :
    eqvGet G.numVertices (matchingClosureStep G eqv) u v = true := by
  simp [matchingClosureStep, eqvGet_mkRel hu hv, h]

/-- Strict monotone increase of Boolean lists strictly increases the `true`-bit count. -/
theorem countP_lt_of_mono_ne {l₁ l₂ : List Bool} (hlen : l₁.length = l₂.length)
    (hmono : ∀ i (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i] = true → l₂[i] = true)
    (hne : l₁ ≠ l₂) : l₁.countP id < l₂.countP id := by
  have hdiff : ∃ i, ∃ (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i] = false ∧ l₂[i] = true := by
    by_contra hall
    push Not at hall
    apply hne
    apply List.ext_getElem hlen
    intro i h1 h2
    cases hb : l₁[i]
    · cases hb2 : l₂[i]
      · rfl
      · exact absurd hb2 (hall i h1 h2 hb)
    · exact (hmono i h1 h2 hb).symm
  obtain ⟨i₀, hi1, hi2, hfalse, htrue⟩ := hdiff
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  have hsub : ∀ l : List Bool, (l.filter id).length =
      ((List.range l.length).filter fun i => l.getD i false).length := fun l => by
    have hmap : l = (List.range l.length).map fun i => l.getD i false := by
      apply List.ext_getElem (by simp)
      intro i hi _
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]
    conv_lhs => rw [hmap]
    rw [List.filter_map, List.length_map]
    rfl
  rw [hsub l₁, hsub l₂, hlen]
  let p₁ : ℕ → Bool := fun i => l₁.getD i false
  let p₂ : ℕ → Bool := fun i => l₂.getD i false
  have hle_fin : ((List.range l₂.length).filter p₁).toFinset ⊆
      ((List.range l₂.length).filter p₂).toFinset := by
    intro j hj
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, p₁, p₂] at hj ⊢
    refine ⟨hj.1, ?_⟩
    have hj1 : j < l₁.length := by omega
    rw [List.getD_eq_getElem _ _ hj1] at hj
    rw [List.getD_eq_getElem _ _ hj.1]
    exact hmono j hj1 hj.1 hj.2
  have hssub : ((List.range l₂.length).filter p₁).toFinset ⊂
      ((List.range l₂.length).filter p₂).toFinset := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hle_fin, fun heq => ?_⟩
    have hi0_mem : i₀ ∈ ((List.range l₂.length).filter p₂).toFinset := by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, p₂]
      rw [List.getD_eq_getElem _ _ hi2]; exact ⟨hi2, htrue⟩
    rw [← heq] at hi0_mem
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, p₁] at hi0_mem
    rw [List.getD_eq_getElem _ _ hi1] at hi0_mem
    simp [hfalse] at hi0_mem
  have hc := Finset.card_lt_card hssub
  rwa [List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hc

private theorem matchingClosureStep_fixpoint_of_ge (G : OrderedGraph) :
    matchingClosureStep G (finestMatchingEqv G) = finestMatchingEqv G := by
  set n := G.numVertices
  set step := matchingClosureStep G
  set init := initEqv n
  by_cases hn : n = 0
  · simp [finestMatchingEqv, step, matchingClosureStep, initEqv, mkRel,
      show G.numVertices = 0 from hn]
  have hinit_cnt : n ≤ init.countP id := by
    have hsub : ∀ l : List Bool, (l.filter id).length =
        ((List.range l.length).filter fun i => l.getD i false).length := fun l => by
      have hmap : l = (List.range l.length).map fun i => l.getD i false := by
        apply List.ext_getElem (by simp)
        intro i hi _
        rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]
      conv_lhs => rw [hmap]
      rw [List.filter_map, List.length_map]
      rfl
    have hlen_init : init.length = n * n := length_mkRel n _
    rw [List.countP_eq_length_filter, hsub init, hlen_init]
    have hdiag : ((List.range n).map fun u => u * n + u).toFinset ⊆
        ((List.range (n * n)).filter fun i => init.getD i false).toFinset := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_map, List.mem_range, List.mem_filter] at hx ⊢
      obtain ⟨u, hu, rfl⟩ := hx
      have hlt : u * n + u < n * n := by
        calc u * n + u < u * n + n := Nat.add_lt_add_left hu _
          _ = (u + 1) * n := (Nat.succ_mul u n).symm
          _ ≤ n * n := Nat.mul_le_mul_right n hu
      refine ⟨hlt, ?_⟩
      change eqvGet n init u u = true
      simp [init, initEqv, eqvGet_mkRel hu hu]
    have hcard := Finset.card_le_card hdiag
    have hnd : ((List.range n).map fun u => u * n + u).Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb heq
      have ha' := List.mem_range.mp ha
      have hb' := List.mem_range.mp hb
      have : (a * n + a) / n = (b * n + b) / n := congrArg (· / n) heq
      have hpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [Nat.mul_comm a n, Nat.mul_comm b n] at this
      simpa [Nat.mul_add_div hpos, Nat.div_eq_of_lt ha', Nat.div_eq_of_lt hb'] using this
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_range,
      List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hcard
    exact hcard
  have hfix : ∃ k ≤ n * n, step (step^[k] init) = step^[k] init := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ k ≤ n * n, n + k ≤ (step^[k] init).countP id := by
      intro k
      induction k with
      | zero => intro _; simpa using hinit_cnt
      | succ k ih =>
        intro hk
        have hlt_step : (step^[k] init).countP id < (step^[k + 1] init).countP id := by
          rw [Function.iterate_succ_apply']
          apply countP_lt_of_mono_ne
          · rw [length_iterate_matchingClosureStep, length_matchingClosureStep]
          · intro idx h1 h2 htrue
            have hlen1 : (step^[k] init).length = n * n := length_iterate_matchingClosureStep G k
            have hidx_lt : idx < n * n := hlen1 ▸ h1
            have hu : idx / n < n := Nat.div_lt_of_lt_mul hidx_lt
            have hv : idx % n < n := Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
            have hidx : (idx / n) * n + idx % n = idx := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod idx n
            have hget : eqvGet n (step^[k] init) (idx / n) (idx % n) = true := by
              rw [eqvGet, hidx, List.getD_eq_getElem _ _ h1]; exact htrue
            have hget' := matchingClosureStep_mono G _ hu hv hget
            change eqvGet n (step (step^[k] init)) (idx / n) (idx % n) = true at hget'
            rw [eqvGet, hidx, List.getD_eq_getElem _ _ h2] at hget'
            exact hget'
          · exact (hno k (by omega)).symm
        have := ih (by omega)
        omega
    have hbig := hgrow (n * n) le_rfl
    have hmax : (step^[n * n] init).countP id ≤ n * n := by
      have := List.countP_le_length (p := id) (l := step^[n * n] init)
      rwa [length_iterate_matchingClosureStep] at this
    omega
  obtain ⟨k, hk, hfix_k⟩ := hfix
  have hstay : ∀ m, step^[m] (step^[k] init) = step^[k] init := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hfix_k]
  have heq : finestMatchingEqv G = step^[k] init := by
    change step^[n * n] init = step^[k] init
    have hsub : n * n = (n * n - k) + k := by omega
    rw [hsub, Function.iterate_add_apply, hstay]
  rw [heq, hfix_k]

/-- `finestMatchingEqv G` is an interval equivalence relation on `Fin G.numVertices`. -/
theorem isIntervalEqv_finestMatchingEqv (G : OrderedGraph) :
    IsIntervalEqv G.numVertices (finestMatchingEqv G) := by
  have hfix := matchingClosureStep_fixpoint_of_ge G
  refine ⟨length_iterate_matchingClosureStep G _, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [← hfix, matchingClosureStep, eqvGet_mkRel u.isLt u.isLt]
    simp
  · intro u v h
    rw [← hfix, matchingClosureStep, eqvGet_mkRel v.isLt u.isLt]
    simp [h]
  · intro u v w huv hvw
    rw [← hfix, matchingClosureStep, eqvGet_mkRel u.isLt w.isLt]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    exact Or.inl (Or.inl (Or.inr ⟨v.val, v.isLt, huv, hvw⟩))
  · intro a b u hab hau hub
    rw [← hfix, matchingClosureStep, eqvGet_mkRel a.isLt u.isLt]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    exact Or.inl (Or.inr ⟨a.val, a.isLt, b.val, b.isLt,
      ⟨⟨⟨⟨hab, le_rfl⟩, le_trans hau hub⟩, hau⟩, hub⟩⟩)

/-- `finestMatchingEqv G` satisfies same-side neighbor closure. -/
theorem finestMatchingEqv_neighbor_closed (G : OrderedGraph) {a b u v : Fin G.numVertices}
    (hab : eqvGet G.numVertices (finestMatchingEqv G) a.val b.val = true)
    (hau : G.toSimpleGraph.Adj a u) (hbv : G.toSimpleGraph.Adj b v) :
    eqvGet G.numVertices (finestMatchingEqv G) u.val v.val = true := by
  rw [← matchingClosureStep_fixpoint_of_ge G, matchingClosureStep, eqvGet_mkRel u.isLt v.isLt]
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  exact Or.inr ⟨a.val, a.isLt, b.val, b.isLt, ⟨hab, (G.adjBool_eq_true_iff a u).mpr hau⟩,
    (G.adjBool_eq_true_iff b v).mpr hbv⟩

/-- Every ordered homomorphism from `G` to an ordered matching `M` factors through
`finestMatchingEqv G` (its kernel contains `finestMatchingEqv G`). -/
theorem finestMatchingEqv_kernel_bound (G : OrderedGraph) {W : Type*} [LinearOrder W]
    {M : SimpleGraph W} (hM : IsOrderedMatching M) (f : OrderedHom G.toSimpleGraph M) :
    ∀ u v : Fin G.numVertices,
      eqvGet G.numVertices (finestMatchingEqv G) u.val v.val = true → f u = f v := by
  have hstep : ∀ eqv : List Bool,
      (∀ u v : Fin G.numVertices, eqvGet G.numVertices eqv u.val v.val = true → f u = f v) →
      (∀ u v : Fin G.numVertices,
        eqvGet G.numVertices (matchingClosureStep G eqv) u.val v.val = true → f u = f v) := by
    intro eqv hker u v h
    rw [matchingClosureStep, eqvGet_mkRel u.isLt v.isLt] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
      Bool.and_eq_true] at h
    rcases h with (((((heq | h1) | h2) | ⟨w, hw, h1, h2⟩) |
        ⟨a, ha, b, hb, ⟨⟨⟨⟨hab, hau⟩, hub⟩, hav⟩, hvb⟩⟩) |
        ⟨a, ha, b, hb, ⟨hab, hau⟩, hbv⟩)
    · exact congrArg f (Fin.ext heq)
    · exact hker u v h1
    · exact (hker v u h2).symm
    · exact (hker u ⟨w, hw⟩ h1).trans (hker ⟨w, hw⟩ v h2)
    · have hfab : f ⟨a, ha⟩ = f ⟨b, hb⟩ := hker ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hfu : f u = f ⟨a, ha⟩ :=
        le_antisymm (hfab ▸ f.monotone' hub) (f.monotone' hau)
      have hfv : f v = f ⟨a, ha⟩ :=
        le_antisymm (hfab ▸ f.monotone' hvb) (f.monotone' hav)
      exact hfu.trans hfv.symm
    · have hfab : f ⟨a, ha⟩ = f ⟨b, hb⟩ := hker ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hu' : M.Adj (f ⟨a, ha⟩) (f u) := f.map_rel' ((G.adjBool_eq_true_iff _ _).mp hau)
      have hv' : M.Adj (f ⟨a, ha⟩) (f v) := hfab ▸ f.map_rel' ((G.adjBool_eq_true_iff _ _).mp hbv)
      obtain ⟨_, _, huniq⟩ := hM (f ⟨a, ha⟩)
      exact (huniq (f u) hu').trans (huniq (f v) hv').symm
  have hind : ∀ k : ℕ, ∀ u v : Fin G.numVertices,
      eqvGet G.numVertices ((matchingClosureStep G)^[k] (initEqv G.numVertices)) u.val v.val =
        true →
      f u = f v := by
    intro k
    induction k with
    | zero =>
      intro u v h
      simp only [Function.iterate_zero, id_eq, initEqv, eqvGet_mkRel u.isLt v.isLt,
        decide_eq_true_eq] at h
      exact congrArg f (Fin.ext h)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  exact hind _

/-- When `G` has no isolated vertices and `finestMatchingEqv G` is independent,
`quotientGraph G (finestMatchingEqv G)` is an ordered matching. -/
theorem isOrderedMatching_quotientGraph_finestMatchingEqv {G : OrderedGraph}
    (hnoiso : ∀ u : Fin G.numVertices, ∃ v : Fin G.numVertices, G.toSimpleGraph.Adj u v)
    (hind : eqvIsIndependent G (finestMatchingEqv G) = true) :
    IsOrderedMatching (quotientGraph G (finestMatchingEqv G)).toSimpleGraph := by
  have heqv := isIntervalEqv_finestMatchingEqv G
  intro i
  let u : Fin G.numVertices :=
    ⟨(eqvReps G.numVertices (finestMatchingEqv G))[i.val],
      lt_of_mem_eqvReps (List.getElem_mem i.isLt)⟩
  obtain ⟨v, huv⟩ := hnoiso u
  have hrep_u : repOf heqv u = i := repOf_reps heqv i
  have hq : (quotientGraph G (finestMatchingEqv G)).toSimpleGraph.Adj i (repOf heqv v) :=
    hrep_u ▸ (quotientHom heqv hind).map_rel' huv
  refine ⟨repOf heqv v, hq, fun j hj => ?_⟩
  obtain ⟨_, u', v', hu', hv', hu'v'⟩ := (quotientGraph_adj_iff heqv i j).mp hj
  have heqv_uu' : eqvGet G.numVertices (finestMatchingEqv G) u.val u'.val = true :=
    (repOf_eq_iff heqv u u').mp (hrep_u.trans hu'.symm)
  have heqv_vv' : eqvGet G.numVertices (finestMatchingEqv G) v.val v'.val = true :=
    finestMatchingEqv_neighbor_closed G heqv_uu' huv hu'v'
  exact hv'.symm.trans ((repOf_eq_iff heqv v v').mpr heqv_vv').symm

/-! ### Polynomial-time certificates for `MatchingCore` -/

/-- `OrderedGraph.nonIsolatedVertices` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nonIsolatedVertices :
    ComputableInPolyTime OrderedGraph.nonIsolatedVertices
      encOrderedGraph (encList encUnary) := by
  unfold OrderedGraph.nonIsolatedVertices
  have htest : ComputableInPolyTime
      (fun p : OrderedGraph × ℕ => (List.range p.1.numVertices).any fun v => p.1.adjBool p.2 v)
      (encPair encOrderedGraph encUnary) encBool := by fun_prop
  exact filterWithInput (range.comp (encOrderedGraph_numVertices_polyTime id')) htest

/-- `OrderedGraph.removeIsolated` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_removeIsolated :
    ComputableInPolyTime OrderedGraph.removeIsolated encOrderedGraph encOrderedGraph := by
  unfold OrderedGraph.removeIsolated
  have hpair : ComputableInPolyTime (fun G : OrderedGraph => (G, G.nonIsolatedVertices))
      encOrderedGraph (encPair encOrderedGraph (encList encUnary)) :=
    id'.prod computableInPolyTime_nonIsolatedVertices
  have hbuild : ComputableInPolyTime
      (fun p : OrderedGraph × List ℕ =>
        (⟨p.2.length, (List.range p.2.length).flatMap fun i =>
          ((List.range p.2.length).filter fun j =>
            p.1.adjBool (p.2.getD i 0) (p.2.getD j 0)).map fun j => (i, j)⟩ : OrderedGraph))
      (encPair encOrderedGraph (encList encUnary)) encOrderedGraph := by
    have hnum : ComputableInPolyTime (fun p : OrderedGraph × List ℕ => p.2.length)
        (encPair encOrderedGraph (encList encUnary)) encUnary := by fun_prop
    have hedges : ComputableInPolyTime
        (fun p : OrderedGraph × List ℕ => (List.range p.2.length).flatMap fun i =>
          ((List.range p.2.length).filter fun j =>
            p.1.adjBool (p.2.getD i 0) (p.2.getD j 0)).map fun j => (i, j))
        (encPair encOrderedGraph (encList encUnary)) (encList (encPair encNat encNat)) := by
      have hinner : ComputableInPolyTime
          (fun q : (OrderedGraph × List ℕ) × ℕ =>
            ((List.range q.1.2.length).filter fun j =>
              q.1.1.adjBool (q.1.2.getD q.2 0) (q.1.2.getD j 0)).map fun j => (q.2, j))
          (encPair (encPair encOrderedGraph (encList encUnary)) encUnary)
          (encList (encPair encNat encNat)) := by
        have hfilt : ComputableInPolyTime
            (fun q : (OrderedGraph × List ℕ) × ℕ =>
              (List.range q.1.2.length).filter fun j =>
                q.1.1.adjBool (q.1.2.getD q.2 0) (q.1.2.getD j 0))
            (encPair (encPair encOrderedGraph (encList encUnary)) encUnary) (encList encUnary) := by
          refine filterWithInput (by fun_prop) ?_
          exact OrderedGraph.computableInPolyTime_adjBool_unary (by fun_prop)
            (by fun_prop) (by fun_prop)
        exact mapWithInput hfilt ((unary_to_binary.comp ((snd _ _).comp (fst _ _))).prod
          (unary_to_binary.comp (snd _ _)))
      exact flatMapWithInput (by fun_prop) hinner
    exact encOrderedGraph_mk_polyTime hnum hedges
  exact hbuild.comp hpair

/-- `initEqv` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_initEqv :
    ComputableInPolyTime initEqv encUnary encBits := by
  unfold initEqv
  refine computableInPolyTime_mkRel id' ?_
  exact (unary_beq ((snd _ _).comp (fst _ _)) (snd _ _)).of_enc_eq fun _ => by simp [beq_eq_decide]

/-- `eqvGet` composed with polynomial-time functions is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_eqvGet_comp {γ : Type} {enc : γ ↪ List Bool}
    {n u v : γ → ℕ} {eqv : γ → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (heqv : ComputableInPolyTime eqv enc encBits)
    (hu : ComputableInPolyTime u enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => eqvGet (n x) (eqv x) (u x) (v x)) enc encBool := by
  unfold eqvGet
  exact bitsGetDWithInput heqv (unary_add' (unary_mul' hu hn) hv) false

private theorem computableInPolyTime_matchingClosureStep :
    ComputableInPolyTime (fun p : OrderedGraph × List Bool => matchingClosureStep p.1 p.2)
      (encPair encOrderedGraph encBits) encBits := by
  unfold matchingClosureStep
  refine computableInPolyTime_mkRel (encOrderedGraph_numVertices_polyTime (fst _ _)) ?_
  have h1 : ComputableInPolyTime
      (fun q : ((OrderedGraph × List Bool) × ℕ) × ℕ => decide (q.1.2 = q.2))
      (encPair (encPair (encPair encOrderedGraph encBits) encUnary) encUnary) encBool :=
    (unary_beq ((snd _ _).comp (fst _ _)) (snd _ _)).of_enc_eq fun _ => by simp [beq_eq_decide]
  have h2 : ComputableInPolyTime
      (fun q : ((OrderedGraph × List Bool) × ℕ) × ℕ => eqvGet q.1.1.1.numVertices q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encOrderedGraph encBits) encUnary) encUnary) encBool :=
    computableInPolyTime_eqvGet_comp (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have h3 : ComputableInPolyTime
      (fun q : ((OrderedGraph × List Bool) × ℕ) × ℕ => eqvGet q.1.1.1.numVertices q.1.1.2 q.2 q.1.2)
      (encPair (encPair (encPair encOrderedGraph encBits) encUnary) encUnary) encBool :=
    computableInPolyTime_eqvGet_comp (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have h4 : ComputableInPolyTime
      (fun q : ((OrderedGraph × List Bool) × ℕ) × ℕ =>
        (List.range q.1.1.1.numVertices).any fun w =>
          eqvGet q.1.1.1.numVertices q.1.1.2 q.1.2 w &&
            eqvGet q.1.1.1.numVertices q.1.1.2 w q.2)
      (encPair (encPair (encPair encOrderedGraph encBits) encUnary) encUnary) encBool := by
    refine anyWithInput (by fun_prop) ?_
    exact bool_and'
      (computableInPolyTime_eqvGet_comp (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
      (computableInPolyTime_eqvGet_comp (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  have h5 : ComputableInPolyTime
      (fun q : ((OrderedGraph × List Bool) × ℕ) × ℕ =>
        (List.range q.1.1.1.numVertices).any fun a =>
          (List.range q.1.1.1.numVertices).any fun b =>
            eqvGet q.1.1.1.numVertices q.1.1.2 a b &&
              decide (a ≤ q.1.2) && decide (q.1.2 ≤ b) &&
              decide (a ≤ q.2) && decide (q.2 ≤ b))
      (encPair (encPair (encPair encOrderedGraph encBits) encUnary) encUnary) encBool := by
    refine anyWithInput (by fun_prop) (anyWithInput (by fun_prop) ?_)
    have hle1 : ComputableInPolyTime
        (fun r : ((((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => decide (r.1.2 ≤ r.1.1.1.2))
        (encPair (encPair (encPair (encPair (encPair encOrderedGraph encBits) encUnary) encUnary)
          encUnary) encUnary) encBool :=
      unary_le' (by fun_prop) (by fun_prop)
    have hle2 : ComputableInPolyTime
        (fun r : ((((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => decide (r.1.1.1.2 ≤ r.2))
        (encPair (encPair (encPair (encPair (encPair encOrderedGraph encBits) encUnary) encUnary)
          encUnary) encUnary) encBool :=
      unary_le' (by fun_prop) (by fun_prop)
    have hle3 : ComputableInPolyTime
        (fun r : ((((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => decide (r.1.2 ≤ r.1.1.2))
        (encPair (encPair (encPair (encPair (encPair encOrderedGraph encBits) encUnary) encUnary)
          encUnary) encUnary) encBool :=
      unary_le' (by fun_prop) (by fun_prop)
    have hle4 : ComputableInPolyTime
        (fun r : ((((OrderedGraph × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => decide (r.1.1.2 ≤ r.2))
        (encPair (encPair (encPair (encPair (encPair encOrderedGraph encBits) encUnary) encUnary)
          encUnary) encUnary) encBool :=
      unary_le' (by fun_prop) (by fun_prop)
    refine bool_and' (bool_and' (bool_and' (bool_and' ?_ hle1) hle2) hle3) hle4
    exact computableInPolyTime_eqvGet_comp (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have h6 : ComputableInPolyTime
      (fun q : ((OrderedGraph × List Bool) × ℕ) × ℕ =>
        (List.range q.1.1.1.numVertices).any fun a =>
          (List.range q.1.1.1.numVertices).any fun b =>
            eqvGet q.1.1.1.numVertices q.1.1.2 a b &&
              q.1.1.1.adjBool a q.1.2 && q.1.1.1.adjBool b q.2)
      (encPair (encPair (encPair encOrderedGraph encBits) encUnary) encUnary) encBool := by
    refine anyWithInput (by fun_prop) (anyWithInput (by fun_prop)
      (bool_and' (bool_and'
        (computableInPolyTime_eqvGet_comp
          (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
        (OrderedGraph.computableInPolyTime_adjBool_unary
          (by fun_prop) (by fun_prop) (by fun_prop)))
        (OrderedGraph.computableInPolyTime_adjBool_unary
          (by fun_prop) (by fun_prop) (by fun_prop))))
  exact bool_or' (bool_or' (bool_or' (bool_or' (bool_or' h1 h2) h3) h4) h5) h6

/-- `finestMatchingEqv` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_finestMatchingEqv :
    ComputableInPolyTime finestMatchingEqv encOrderedGraph encBits := by
  unfold finestMatchingEqv
  have hbound : PolyBounded (fun G : OrderedGraph => (encOrderedGraph G).length)
      (fun G : OrderedGraph => G.numVertices * G.numVertices) :=
    (PolyBounded.self.mono OrderedGraph.numVertices_le_enc).mul
      (PolyBounded.self.mono OrderedGraph.numVertices_le_enc)
  exact iterateWith id'
    (unary_mul' (encOrderedGraph_numVertices_polyTime id')
      (encOrderedGraph_numVertices_polyTime id'))
    (computableInPolyTime_initEqv.comp (encOrderedGraph_numVertices_polyTime id'))
    computableInPolyTime_matchingClosureStep hbound (fun G k _ => by
      simp [length_iterate_matchingClosureStep])

/-- `eqvIsIndependent` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_eqvIsIndependent :
    ComputableInPolyTime (fun p : OrderedGraph × List Bool => eqvIsIndependent p.1 p.2)
      (encPair encOrderedGraph encBits) encBool := by
  unfold eqvIsIndependent
  refine allWithInput (by fun_prop) (allWithInput (by fun_prop) ?_)
  exact bool_or'
    (bool_not.comp (OrderedGraph.computableInPolyTime_adjBool_unary
      (by fun_prop) (by fun_prop) (by fun_prop)))
    (bool_not.comp (computableInPolyTime_eqvGet_comp
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))

/-- `eqvReps` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_eqvReps :
    ComputableInPolyTime (fun p : ℕ × List Bool => eqvReps p.1 p.2)
      (encPair encUnary encBits) (encList encUnary) := by
  unfold eqvReps
  refine filterWithInput (by fun_prop) (allWithInput (by fun_prop) ?_)
  have h1 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × ℕ) × ℕ => !eqvGet q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encBits) encUnary) encUnary) encBool :=
    bool_not.comp (computableInPolyTime_eqvGet_comp
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  have h2 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × ℕ) × ℕ => decide (q.1.2 ≤ q.2))
      (encPair (encPair (encPair encUnary encBits) encUnary) encUnary) encBool :=
    unary_le' (by fun_prop) (by fun_prop)
  exact bool_or' h1 h2

/-- `quotientGraph` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_quotientGraph :
    ComputableInPolyTime (fun p : OrderedGraph × List Bool => quotientGraph p.1 p.2)
      (encPair encOrderedGraph encBits) encOrderedGraph := by
  unfold quotientGraph
  have hpair : ComputableInPolyTime
      (fun p : OrderedGraph × List Bool => (p, eqvReps p.1.numVertices p.2))
      (encPair encOrderedGraph encBits)
      (encPair (encPair encOrderedGraph encBits) (encList encUnary)) :=
    id'.prod (computableInPolyTime_eqvReps.comp
      ((encOrderedGraph_numVertices_polyTime (fst _ _)).prod (snd _ _)))
  have hbuild : ComputableInPolyTime
      (fun q : (OrderedGraph × List Bool) × List ℕ =>
        (⟨q.2.length, (List.range q.2.length).flatMap fun i =>
          ((List.range q.2.length).filter fun j =>
            (List.range q.1.1.numVertices).any fun u =>
              (List.range q.1.1.numVertices).any fun v =>
                eqvGet q.1.1.numVertices q.1.2 u (q.2.getD i 0) &&
                  eqvGet q.1.1.numVertices q.1.2 v (q.2.getD j 0) &&
                  q.1.1.adjBool u v).map fun j => (i, j)⟩ : OrderedGraph))
      (encPair (encPair encOrderedGraph encBits) (encList encUnary)) encOrderedGraph := by
    have hnum : ComputableInPolyTime (fun q : (OrderedGraph × List Bool) × List ℕ => q.2.length)
        (encPair (encPair encOrderedGraph encBits) (encList encUnary)) encUnary := by fun_prop
    have hedges : ComputableInPolyTime
        (fun q : (OrderedGraph × List Bool) × List ℕ =>
          (List.range q.2.length).flatMap fun i =>
            ((List.range q.2.length).filter fun j =>
              (List.range q.1.1.numVertices).any fun u =>
                (List.range q.1.1.numVertices).any fun v =>
                  eqvGet q.1.1.numVertices q.1.2 u (q.2.getD i 0) &&
                    eqvGet q.1.1.numVertices q.1.2 v (q.2.getD j 0) &&
                    q.1.1.adjBool u v).map fun j => (i, j))
        (encPair (encPair encOrderedGraph encBits) (encList encUnary))
        (encList (encPair encNat encNat)) := by
      refine flatMapWithInput (by fun_prop) (mapWithInput (filterWithInput (by fun_prop)
        (anyWithInput (by fun_prop) (anyWithInput (by fun_prop)
          (bool_and' (bool_and'
            (computableInPolyTime_eqvGet_comp
              (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
            (computableInPolyTime_eqvGet_comp
              (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
            (OrderedGraph.computableInPolyTime_adjBool_unary
              (by fun_prop) (by fun_prop) (by fun_prop))))))
        ((unary_to_binary.comp ((snd _ _).comp (fst _ _))).prod
          (unary_to_binary.comp (snd _ _))))
    exact encOrderedGraph_mk_polyTime hnum hedges
  exact hbuild.comp hpair

end Papers.arxiv_2511_23093
