module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Fedor V. Fomin, Tanmay
   Inamdar, Saket Saurabh, "Exponential-Time Approximation (Schemes) for Vertex-Ordering
   Problems", arXiv:2502.10909, https://arxiv.org/abs/2502.10909. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat
public import TauCeti.Combinatorics.Digraph.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Structural Lemmas for Vertex-Ordering Problems

This module defines vertex orderings, ordering combinators (`prefixSet`, `reverseOrdering`,
`concatOrdering`, `restrictOrdering`), directed cuts (`directedCutArcs`, `directedCutCard`,
`weightedDirectedCut`, `optDKMC`, `optWDKMC`), and Feedback Arc Set (`fasCost`, `wfasCost`,
`optFAS`, `optWFAS`) from Bentert, Fomin, Inamdar, and Saurabh,
*Exponential-Time Approximation (Schemes) for Vertex-Ordering Problems* (`arXiv:2502.10909`,
Sections 1–2), together with their shared decomposition and monotonicity lemmas.
-/

public section

namespace Papers.arxiv_2502_10909

open Finset

/-! ## Vertex Orderings and Ordering Combinators -/

/-- A vertex ordering of a finite type `V` is a bijection `V ≃ Fin (Fintype.card V)`. -/
abbrev VertexOrdering (V : Type*) [Fintype V] := V ≃ Fin (Fintype.card V)

section OrderingOps

variable {V : Type*} [Fintype V]

/-- The set of the first `i` vertices under ordering `π` (those at 0-based positions `< i`). -/
def prefixSet (π : VertexOrdering V) (i : ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ (π v).val < i

@[simp]
theorem mem_prefixSet {π : VertexOrdering V} {i : ℕ} {v : V} :
    v ∈ prefixSet π i ↔ (π v).val < i := by
  simp [prefixSet]

theorem prefixSet_eq_filter (π : VertexOrdering V) (i : ℕ) :
    prefixSet π i = Finset.univ.filter fun v ↦ (π v).val < i := by
  simp [prefixSet]

theorem prefixSet_eq_univ (π : VertexOrdering V) {i : ℕ} (hi : Fintype.card V ≤ i) :
    prefixSet π i = Finset.univ := by
  ext v
  simp [mem_prefixSet, lt_of_lt_of_le (π v).isLt hi]

theorem card_prefixSet (π : VertexOrdering V) {i : ℕ} (hi : i ≤ Fintype.card V) :
    (prefixSet π i).card = i := by
  have hbij : (prefixSet π i).card =
      (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j.val < i).card := by
    refine Finset.card_bij (fun v _ ↦ π v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ π.injective h) ?_
    · simpa [prefixSet] using hv
    · intro j hj
      exact ⟨π.symm j, by simpa [prefixSet] using hj, π.apply_symm_apply j⟩
  rw [hbij]
  have hcard : (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j.val < i).card =
      (Finset.range i).card := by
    refine Finset.card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · simpa using hj
    · intro m hm
      have hmi : m < i := Finset.mem_range.mp hm
      exact ⟨⟨m, lt_of_lt_of_le hmi hi⟩, by simp [hmi], rfl⟩
  rw [hcard, Finset.card_range]

/-- Reversing a vertex ordering maps position `j` to `(n - 1) - j`. -/
def reverseOrdering (π : VertexOrdering V) : VertexOrdering V :=
  π.trans Fin.revPerm

theorem reverseOrdering_apply (π : VertexOrdering V) (v : V) :
    reverseOrdering π v = (π v).rev := by
  simp [reverseOrdering]

@[simp]
theorem reverseOrdering_val (π : VertexOrdering V) (v : V) :
    (reverseOrdering π v).val = Fintype.card V - 1 - (π v).val := by
  rw [reverseOrdering_apply, Fin.val_rev]
  omega

@[simp]
theorem reverseOrdering_involutive (π : VertexOrdering V) :
    reverseOrdering (reverseOrdering π) = π := by
  ext v
  simp [reverseOrdering]

/-- Conditionally reverse an ordering according to a Boolean flag. -/
def optReverse (rev : Bool) (π : VertexOrdering V) : VertexOrdering V :=
  if rev then reverseOrdering π else π

@[simp]
theorem optReverse_false (π : VertexOrdering V) : optReverse false π = π := by
  simp [optReverse]

@[simp]
theorem optReverse_true (π : VertexOrdering V) : optReverse true π = reverseOrdering π := by
  simp [optReverse]

/-- Given a subset `L : Finset V`, an ordering `πL` of `{v // v ∈ L}`, and an ordering `πR` of
`{v // v ∉ L}`, `concatOrdering L πL πR` places all vertices of `L` in order `πL` followed by all
vertices of `Lᶜ` in order `πR`. -/
def concatOrdering [DecidableEq V] (L : Finset V)
    (πL : VertexOrdering {v : V // v ∈ L})
    (πR : VertexOrdering {v : V // v ∉ L}) : VertexOrdering V :=
  let hcard : Fintype.card {v : V // v ∈ L} + Fintype.card {v : V // v ∉ L} = Fintype.card V := by
    rw [Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_coe]
    have hle : L.card ≤ Fintype.card V := Finset.card_le_univ L
    omega
  (Equiv.sumCompl (· ∈ L)).symm.trans
    ((Equiv.sumCongr πL πR).trans (finSumFinEquiv.trans (finCongr hcard)))

theorem concatOrdering_val_of_mem [DecidableEq V] (L : Finset V)
    (πL : VertexOrdering {v : V // v ∈ L})
    (πR : VertexOrdering {v : V // v ∉ L}) {v : V} (hv : v ∈ L) :
    (concatOrdering L πL πR v).val = (πL ⟨v, hv⟩).val := by
  simp [concatOrdering, Equiv.sumCompl_symm_apply_of_pos hv]

theorem concatOrdering_val_of_notMem [DecidableEq V] (L : Finset V)
    (πL : VertexOrdering {v : V // v ∈ L})
    (πR : VertexOrdering {v : V // v ∉ L}) {v : V} (hv : v ∉ L) :
    (concatOrdering L πL πR v).val = L.card + (πR ⟨v, hv⟩).val := by
  simp [concatOrdering, Equiv.sumCompl_symm_apply_of_neg hv]

theorem concatOrdering_lt_of_mem_notMem [DecidableEq V] (L : Finset V)
    (πL : VertexOrdering {v : V // v ∈ L})
    (πR : VertexOrdering {v : V // v ∉ L}) {u v : V} (hu : u ∈ L) (hv : v ∉ L) :
    concatOrdering L πL πR u < concatOrdering L πL πR v := by
  rw [Fin.lt_def, concatOrdering_val_of_mem L πL πR hu,
    concatOrdering_val_of_notMem L πL πR hv]
  have hlt : (πL ⟨u, hu⟩).val < L.card := by
    simpa [Fintype.card_coe] using (πL ⟨u, hu⟩).isLt
  omega

theorem prefixSet_concatOrdering_le [DecidableEq V] (L : Finset V)
    (πL : VertexOrdering {v : V // v ∈ L})
    (πR : VertexOrdering {v : V // v ∉ L}) {i : ℕ} (hi : i ≤ L.card) :
    prefixSet (concatOrdering L πL πR) i =
      (prefixSet πL i).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext v
  simp only [mem_prefixSet, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
  constructor
  · intro hv
    by_cases hL : v ∈ L
    · exact ⟨v, hL, by rwa [concatOrdering_val_of_mem L πL πR hL] at hv, rfl⟩
    · rw [concatOrdering_val_of_notMem L πL πR hL] at hv
      omega
  · rintro ⟨w, hw, hlt, rfl⟩
    rwa [concatOrdering_val_of_mem L πL πR hw]

theorem prefixSet_concatOrdering_eq_card [DecidableEq V] (L : Finset V)
    (πL : VertexOrdering {v : V // v ∈ L})
    (πR : VertexOrdering {v : V // v ∉ L}) :
    prefixSet (concatOrdering L πL πR) L.card = L := by
  ext v
  simp only [mem_prefixSet]
  by_cases hL : v ∈ L
  · rw [concatOrdering_val_of_mem L πL πR hL]
    simpa [hL, Fintype.card_coe] using (πL ⟨v, hL⟩).isLt
  · rw [concatOrdering_val_of_notMem L πL πR hL]
    simp [hL]

theorem prefixSet_concatOrdering_gt [DecidableEq V] (L : Finset V)
    (πL : VertexOrdering {v : V // v ∈ L})
    (πR : VertexOrdering {v : V // v ∉ L}) {i : ℕ} (hi : L.card ≤ i) :
    prefixSet (concatOrdering L πL πR) i =
      L ∪ (prefixSet πR (i - L.card)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext v
  simp only [mem_prefixSet, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Subtype.exists]
  by_cases hL : v ∈ L
  · rw [concatOrdering_val_of_mem L πL πR hL]
    have hlt : (πL ⟨v, hL⟩).val < L.card := by
      simpa [Fintype.card_coe] using (πL ⟨v, hL⟩).isLt
    simp [hL, lt_of_lt_of_le hlt hi]
  · rw [concatOrdering_val_of_notMem L πL πR hL]
    simp only [hL, false_or]
    constructor
    · intro hlt
      exact ⟨v, hL, by omega, rfl⟩
    · rintro ⟨w, hw, hlt, rfl⟩
      omega

/-- Restricting a vertex ordering `π` of `V` to a subset `S : Finset V` preserves relative order
by ranking vertices of `S` according to their `π`-position. -/
def restrictOrdering (π : VertexOrdering V) (S : Finset V) :
    VertexOrdering {v : V // v ∈ S} :=
  let e1 : {v : V // v ∈ S} ≃ {j : Fin (Fintype.card V) // j ∈ S.image π} :=
    { toFun := fun v ↦ ⟨π v.1, Finset.mem_image_of_mem π v.2⟩
      invFun := fun j ↦
        ⟨π.symm j.1, by
          obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp j.2
          simpa [← heq] using hv⟩
      left_inv := fun v ↦ Subtype.ext (π.symm_apply_apply v.1)
      right_inv := fun j ↦ Subtype.ext (π.apply_symm_apply j.1) }
  let e2 : {j : Fin (Fintype.card V) // j ∈ S.image π} ≃o Fin (S.image π).card :=
    ((S.image π).orderIsoOfFin rfl).symm
  let hcard : (S.image π).card = Fintype.card {v : V // v ∈ S} := by
    rw [Finset.card_image_of_injective S π.injective, Fintype.card_coe]
  e1.trans (e2.toEquiv.trans (finCongr hcard))

theorem restrictOrdering_lt_iff (π : VertexOrdering V) (S : Finset V)
    (u v : {x : V // x ∈ S}) :
    restrictOrdering π S u < restrictOrdering π S v ↔ π u.1 < π v.1 := by
  simp only [restrictOrdering, Equiv.trans_apply, finCongr_apply, Fin.cast_lt_cast,
    OrderIso.coe_toEquiv, OrderIso.lt_iff_lt]
  rfl

theorem restrictOrdering_sub_le (π : VertexOrdering V) (S : Finset V)
    {u v : {x : V // x ∈ S}} (h : π v.1 < π u.1) :
    (restrictOrdering π S u).val - (restrictOrdering π S v).val ≤
      (π u.1).val - (π v.1).val := by
  set f : Fin (Fintype.card {x : V // x ∈ S}) → Fin (Fintype.card V) :=
    fun i ↦ π ((restrictOrdering π S).symm i).1
  have hf : StrictMono f := by
    intro a b hab
    have hlt : restrictOrdering π S ((restrictOrdering π S).symm a) <
        restrictOrdering π S ((restrictOrdering π S).symm b) := by
      simpa using hab
    exact (restrictOrdering_lt_iff π S _ _).mp hlt
  have hval : StrictMono fun i : Fin (Fintype.card {x : V // x ∈ S}) ↦ (f i).val :=
    fun a b hab ↦ Fin.lt_def.mp (hf hab)
  have hle : ∀ a b : Fin (Fintype.card {x : V // x ∈ S}),
      a.val ≤ b.val → b.val - a.val ≤ (f b).val - (f a).val := by
    intro a b hab
    have hind : ∀ d : ℕ, ∀ (ha : a.val + d < Fintype.card {x : V // x ∈ S}),
        (f a).val + d ≤ (f ⟨a.val + d, ha⟩).val := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro ha
        have hprev := ih (by omega)
        have hstep : (f ⟨a.val + d, by omega⟩).val < (f ⟨a.val + (d + 1), ha⟩).val :=
          hval (by simp [Fin.lt_def])
        omega
    have hbd : a.val + (b.val - a.val) < Fintype.card {x : V // x ∈ S} := by
      have := b.isLt; omega
    have h1 := hind (b.val - a.val) hbd
    have hbe : (⟨a.val + (b.val - a.val), hbd⟩ : Fin (Fintype.card {x : V // x ∈ S})) = b := by
      ext; dsimp; omega
    rw [hbe] at h1
    omega
  have hlt_r : (restrictOrdering π S v).val ≤ (restrictOrdering π S u).val :=
    le_of_lt (Fin.lt_def.mp ((restrictOrdering_lt_iff π S v u).mpr h))
  have hres := hle (restrictOrdering π S v) (restrictOrdering π S u) hlt_r
  simpa [f] using hres

/-- Restricting a vertex ordering `π` to the complement `{v // v ∉ L}`. -/
def restrictComplOrdering [DecidableEq V] (π : VertexOrdering V) (L : Finset V) :
    VertexOrdering {v : V // v ∉ L} :=
  let eR : {v : V // v ∉ L} ≃ {v : V // v ∈ Lᶜ} := Equiv.subtypeEquivRight fun v ↦ by simp
  eR.trans ((restrictOrdering π Lᶜ).trans (finCongr (by simp [Fintype.card_subtype])))

theorem restrictComplOrdering_lt_iff [DecidableEq V] (π : VertexOrdering V) (L : Finset V)
    (u v : {x : V // x ∉ L}) :
    restrictComplOrdering π L u < restrictComplOrdering π L v ↔ π u.1 < π v.1 := by
  simp only [restrictComplOrdering, Equiv.trans_apply, finCongr_apply, Fin.cast_lt_cast]
  exact restrictOrdering_lt_iff π Lᶜ ⟨u.1, by simp [u.2]⟩ ⟨v.1, by simp [v.2]⟩

theorem restrictComplOrdering_sub_le [DecidableEq V] (π : VertexOrdering V) (L : Finset V)
    {u v : {x : V // x ∉ L}} (h : π v.1 < π u.1) :
    (restrictComplOrdering π L u).val - (restrictComplOrdering π L v).val ≤
      (π u.1).val - (π v.1).val := by
  simp only [restrictComplOrdering, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  exact restrictOrdering_sub_le π Lᶜ (u := ⟨u.1, by simp [u.2]⟩) (v := ⟨v.1, by simp [v.2]⟩) h

end OrderingOps

/-! ## Directed Cuts and Feedback Arc Set -/

section DirectedCutsAndFAS

variable {V : Type*} [Fintype V]

/-- The set of arcs of `G` directed from `V \ L` into `L`. -/
def directedCutArcs [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (L : Finset V) :
    Finset (V × V) :=
  Finset.univ.filter fun e ↦ G.Adj e.1 e.2 ∧ e.1 ∉ L ∧ e.2 ∈ L

@[simp]
theorem mem_directedCutArcs [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {L : Finset V} {e : V × V} :
    e ∈ directedCutArcs G L ↔ G.Adj e.1 e.2 ∧ e.1 ∉ L ∧ e.2 ∈ L := by
  simp [directedCutArcs]

/-- The number of arcs from `V \ L` to `L`. -/
def directedCutCard [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (L : Finset V) : ℕ :=
  (directedCutArcs G L).card

/-- The total weight of arcs from `V \ L` to `L` under weight function `w : V → V → ℕ`. -/
def weightedDirectedCut [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (w : V → V → ℕ) (L : Finset V) : ℕ :=
  ∑ e ∈ directedCutArcs G L, w e.1 e.2

theorem weightedDirectedCut_eq_sum [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (w : V → V → ℕ) (L : Finset V) :
    weightedDirectedCut G w L = ∑ e ∈ directedCutArcs G L, w e.1 e.2 := by
  simp [weightedDirectedCut]

theorem directedCutArcs_empty [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] :
    directedCutArcs G ∅ = ∅ := by
  ext e
  simp [directedCutArcs]

theorem weightedDirectedCut_empty [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (w : V → V → ℕ) :
    weightedDirectedCut G w ∅ = 0 := by
  simp [weightedDirectedCut, directedCutArcs_empty]

theorem weightedDirectedCut_one [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (L : Finset V) :
    weightedDirectedCut G (fun _ _ ↦ 1) L = directedCutCard G L := by
  simp [weightedDirectedCut, directedCutCard]

/-- The maximum arc weight of `G` under `w`. -/
def maxArcWeight (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) : ℕ :=
  (Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2).sup fun e ↦ w e.1 e.2

theorem le_maxArcWeight (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    {u v : V} (h : G.Adj u v) : w u v ≤ maxArcWeight G w :=
  Finset.le_sup (f := fun e : V × V ↦ w e.1 e.2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), h⟩)

theorem maxArcWeight_one_le (G : Digraph V) [DecidableRel G.Adj] :
    maxArcWeight G (fun _ _ ↦ 1) ≤ 1 := by
  unfold maxArcWeight
  exact Finset.sup_le fun _ _ ↦ le_rfl

/-- Minimum weighted directed `(k, n - k)`-cut value over all `L : Finset V` of cardinality `k`
(returning `0` if `k > Fintype.card V`). -/
noncomputable def optWDKMC [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (w : V → V → ℕ) (k : ℕ) : ℕ :=
  sInf {c : ℕ | ∃ L : Finset V, L.card = k ∧ weightedDirectedCut G w L = c}

/-- Minimum unweighted directed `(k, n - k)`-cut value. -/
noncomputable def optDKMC [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  optWDKMC G (fun _ _ ↦ 1) k

theorem optDKMC_eq_optWDKMC [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ) :
    optDKMC G k = optWDKMC G (fun _ _ ↦ 1) k := by
  simp [optDKMC]

theorem optWDKMC_le [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    {L : Finset V} {k : ℕ} (hL : L.card = k) :
    optWDKMC G w k ≤ weightedDirectedCut G w L :=
  Nat.sInf_le ⟨L, hL, rfl⟩

theorem optDKMC_le [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {L : Finset V} {k : ℕ} (hL : L.card = k) :
    optDKMC G k ≤ directedCutCard G L := by
  simpa [optDKMC, weightedDirectedCut_one] using optWDKMC_le G (fun _ _ ↦ 1) hL

theorem exists_optWDKMC [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∃ L : Finset V, L.card = k ∧ weightedDirectedCut G w L = optWDKMC G w k := by
  obtain ⟨L, -, hL⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (by simpa)
  exact Nat.sInf_mem (s := {c : ℕ | ∃ L : Finset V, L.card = k ∧ weightedDirectedCut G w L = c})
    ⟨weightedDirectedCut G w L, L, hL, rfl⟩

theorem exists_optDKMC [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∃ L : Finset V, L.card = k ∧ directedCutCard G L = optDKMC G k := by
  simpa [optDKMC, weightedDirectedCut_one] using exists_optWDKMC G (fun _ _ ↦ 1) hk

/-- Induced digraph on a subset `S : Finset V`, reusing `TauCeti`'s `Digraph.induce`. -/
abbrev inducedDigraph (G : Digraph V) (S : Finset V) : Digraph {v : V // v ∈ S} :=
  G.induce (S : Set V)

/-- Induced digraph on the complement `Lᶜ` of a subset `L : Finset V`. -/
abbrev complDigraph (G : Digraph V) (L : Finset V) : Digraph {v : V // v ∉ L} :=
  G.induce {v : V | v ∉ L}

/-- Computable decidability of adjacency in an induced digraph. -/
@[instance_reducible]
def decRelInduced (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) :
    DecidableRel (inducedDigraph G S).Adj :=
  fun u v ↦ decidable_of_iff (G.Adj u.1 v.1) (Digraph.induce_adj (D := G) (S := (S : Set V))).symm

/-- Computable decidability of adjacency in a complement-induced digraph. -/
@[instance_reducible]
def decRelCompl (G : Digraph V) [DecidableRel G.Adj] (L : Finset V) :
    DecidableRel (complDigraph G L).Adj :=
  fun u v ↦ decidable_of_iff (G.Adj u.1 v.1)
    (Digraph.induce_adj (D := G) (S := {v : V | v ∉ L})).symm

/-- Local decidability instance for adjacency in `inducedDigraph`. -/
local instance instDecRelInduced (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) :
    DecidableRel (inducedDigraph G S).Adj := decRelInduced G S

/-- Local decidability instance for adjacency in `complDigraph`. -/
local instance instDecRelCompl (G : Digraph V) [DecidableRel G.Adj] (L : Finset V) :
    DecidableRel (complDigraph G L).Adj := decRelCompl G L

/-! ### Feedback Arc Set -/

/-- The set of backward arcs of `G` with respect to ordering `π`: arcs `(u, v)` with `π v < π u`. -/
def backwardArcs (G : Digraph V) [DecidableRel G.Adj] (π : VertexOrdering V) : Finset (V × V) :=
  Finset.univ.filter fun e ↦ G.Adj e.1 e.2 ∧ π e.2 < π e.1

@[simp]
theorem mem_backwardArcs (G : Digraph V) [DecidableRel G.Adj] {π : VertexOrdering V} {e : V × V} :
    e ∈ backwardArcs G π ↔ G.Adj e.1 e.2 ∧ π e.2 < π e.1 := by
  simp [backwardArcs]

/-- The weighted Feedback Arc Set cost of ordering `π`. -/
def wfasCost (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) (π : VertexOrdering V) : ℕ :=
  ∑ e ∈ backwardArcs G π, w e.1 e.2

theorem wfasCost_eq_sum (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (π : VertexOrdering V) :
    wfasCost G w π = ∑ e ∈ backwardArcs G π, w e.1 e.2 := by
  simp [wfasCost]

/-- The unweighted Feedback Arc Set cost of ordering `π`. -/
def fasCost (G : Digraph V) [DecidableRel G.Adj] (π : VertexOrdering V) : ℕ :=
  (backwardArcs G π).card

theorem wfasCost_one (G : Digraph V) [DecidableRel G.Adj] (π : VertexOrdering V) :
    wfasCost G (fun _ _ ↦ 1) π = fasCost G π := by
  simp [wfasCost, fasCost]

/-- Optimal weighted Feedback Arc Set value of `G`. -/
noncomputable def optWFAS (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) : ℕ :=
  sInf {c : ℕ | ∃ π : VertexOrdering V, wfasCost G w π = c}

/-- Optimal unweighted Feedback Arc Set value of `G`. -/
noncomputable def optFAS (G : Digraph V) [DecidableRel G.Adj] : ℕ :=
  optWFAS G (fun _ _ ↦ 1)

theorem optFAS_eq_optWFAS (G : Digraph V) [DecidableRel G.Adj] :
    optFAS G = optWFAS G (fun _ _ ↦ 1) := by
  simp [optFAS]

theorem optWFAS_le (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) (π : VertexOrdering V) :
    optWFAS G w ≤ wfasCost G w π :=
  Nat.sInf_le ⟨π, rfl⟩

theorem optFAS_le (G : Digraph V) [DecidableRel G.Adj] (π : VertexOrdering V) :
    optFAS G ≤ fasCost G π := by
  simpa [optFAS, wfasCost_one] using optWFAS_le G (fun _ _ ↦ 1) π

theorem exists_optWFAS (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    ∃ π : VertexOrdering V, wfasCost G w π = optWFAS G w := by
  classical
  obtain ⟨π⟩ := (Fintype.truncEquivFin V).nonempty
  exact Nat.sInf_mem (s := {c : ℕ | ∃ π : VertexOrdering V, wfasCost G w π = c})
    ⟨wfasCost G w π, π, rfl⟩

theorem exists_optFAS (G : Digraph V) [DecidableRel G.Adj] :
    ∃ π : VertexOrdering V, fasCost G π = optFAS G := by
  simpa [optFAS, wfasCost_one] using exists_optWFAS G (fun _ _ ↦ 1)

/-- Exact decomposition of `wfasCost` under `concatOrdering`: backward arcs partition into
internal backward arcs in `L`, internal backward arcs in `Lᶜ`, and all arcs from `Lᶜ` to `L`. -/
theorem wfasCost_concatOrdering [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (w : V → V → ℕ) (L : Finset V)
    (πL : VertexOrdering {v : V // v ∈ L})
    (πR : VertexOrdering {v : V // v ∉ L}) :
    wfasCost G w (concatOrdering L πL πR) =
      wfasCost (inducedDigraph G L) (fun u v ↦ w u.1 v.1) πL +
      wfasCost (complDigraph G L) (fun u v ↦ w u.1 v.1) πR +
      weightedDirectedCut G w L := by
  let π := concatOrdering L πL πR
  let A_L := (backwardArcs G π).filter fun e ↦ e.1 ∈ L ∧ e.2 ∈ L
  let A_R := (backwardArcs G π).filter fun e ↦ e.1 ∉ L ∧ e.2 ∉ L
  let A_C := (backwardArcs G π).filter fun e ↦ e.1 ∉ L ∧ e.2 ∈ L
  have hpart : backwardArcs G π = A_L ∪ A_R ∪ A_C := by
    ext ⟨u, v⟩
    simp only [A_L, A_R, A_C, Finset.mem_union, Finset.mem_filter, mem_backwardArcs]
    constructor
    · intro h
      by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
      · exact Or.inl (Or.inl ⟨h, hu, hv⟩)
      · exact (lt_asymm h.2 (concatOrdering_lt_of_mem_notMem L πL πR hu hv)).elim
      · exact Or.inr ⟨h, hu, hv⟩
      · exact Or.inl (Or.inr ⟨h, hu, hv⟩)
    · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h
  have hd1 : Disjoint A_L A_R :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
  have hd2 : Disjoint (A_L ∪ A_R) A_C := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.2 h2.2⟩
  have hsum : wfasCost G w π =
      (∑ e ∈ A_L, w e.1 e.2) + (∑ e ∈ A_R, w e.1 e.2) + (∑ e ∈ A_C, w e.1 e.2) := by
    rw [wfasCost, hpart, Finset.sum_union hd2, Finset.sum_union hd1]
  rw [hsum]
  congr 1
  · congr 1
    · refine (Finset.sum_bij (fun e _ ↦ (e.1.1, e.2.1)) (fun e he ↦ ?_)
        (fun a _ b _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
          (Subtype.ext (congrArg Prod.snd h)))
        (fun e he ↦ ?_) (fun _ _ ↦ rfl)).symm
      · simp only [mem_backwardArcs, Digraph.induce_adj] at he
        simp only [A_L, Finset.mem_filter, mem_backwardArcs, e.1.2, e.2.2, and_self, and_true]
        refine ⟨he.1, ?_⟩
        rw [Fin.lt_def, concatOrdering_val_of_mem L πL πR e.2.2,
          concatOrdering_val_of_mem L πL πR e.1.2]
        exact Fin.lt_def.mp he.2
      · simp only [A_L, Finset.mem_filter, mem_backwardArcs] at he
        refine ⟨(⟨e.1, he.2.1⟩, ⟨e.2, he.2.2⟩), ?_, rfl⟩
        simp only [mem_backwardArcs, Digraph.induce_adj]
        refine ⟨he.1.1, ?_⟩
        have hlt := Fin.lt_def.mp he.1.2
        rw [concatOrdering_val_of_mem L πL πR he.2.2,
          concatOrdering_val_of_mem L πL πR he.2.1] at hlt
        exact Fin.lt_def.mpr hlt
    · refine (Finset.sum_bij (fun e _ ↦ (e.1.1, e.2.1)) (fun e he ↦ ?_)
        (fun a _ b _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
          (Subtype.ext (congrArg Prod.snd h)))
        (fun e he ↦ ?_) (fun _ _ ↦ rfl)).symm
      · simp only [mem_backwardArcs, Digraph.induce_adj] at he
        simp only [A_R, Finset.mem_filter, mem_backwardArcs, e.1.2, e.2.2, not_false_eq_true,
          and_self, and_true]
        refine ⟨he.1, ?_⟩
        rw [Fin.lt_def, concatOrdering_val_of_notMem L πL πR e.2.2,
          concatOrdering_val_of_notMem L πL πR e.1.2]
        simp only [Subtype.eta]
        have := Fin.lt_def.mp he.2
        omega
      · simp only [A_R, Finset.mem_filter, mem_backwardArcs] at he
        refine ⟨(⟨e.1, he.2.1⟩, ⟨e.2, he.2.2⟩), ?_, rfl⟩
        simp only [mem_backwardArcs, Digraph.induce_adj]
        refine ⟨he.1.1, ?_⟩
        have hlt := Fin.lt_def.mp he.1.2
        rw [concatOrdering_val_of_notMem L πL πR he.2.2,
          concatOrdering_val_of_notMem L πL πR he.2.1] at hlt
        exact Fin.lt_def.mpr (by omega)
  · have hAC : A_C = directedCutArcs G L := by
      ext ⟨u, v⟩
      simp only [A_C, Finset.mem_filter, mem_backwardArcs, mem_directedCutArcs]
      exact ⟨fun ⟨⟨hadj, _⟩, hu, hv⟩ ↦ ⟨hadj, hu, hv⟩,
        fun ⟨hadj, hu, hv⟩ ↦ ⟨⟨hadj, concatOrdering_lt_of_mem_notMem L πL πR hv hu⟩, hu, hv⟩⟩
    rw [hAC, weightedDirectedCut]

theorem fasCost_concatOrdering [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (L : Finset V)
    (πL : VertexOrdering {v : V // v ∈ L})
    (πR : VertexOrdering {v : V // v ∉ L}) :
    fasCost G (concatOrdering L πL πR) =
      fasCost (inducedDigraph G L) πL +
      fasCost (complDigraph G L) πR +
      directedCutCard G L := by
  simpa [wfasCost_one, weightedDirectedCut_one] using
    wfasCost_concatOrdering G (fun _ _ ↦ 1) L πL πR

private theorem wfasCost_restrict_eq [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (w : V → V → ℕ) (π : VertexOrdering V) (L : Finset V) :
    wfasCost (inducedDigraph G L) (fun u v ↦ w u.1 v.1) (restrictOrdering π L) =
      ∑ e ∈ (backwardArcs G π).filter fun e ↦ e.1 ∈ L ∧ e.2 ∈ L, w e.1 e.2 := by
  refine Finset.sum_bij (fun e _ ↦ (e.1.1, e.2.1)) (fun e he ↦ ?_)
    (fun a _ b _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))
    (fun e he ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [mem_backwardArcs, Digraph.induce_adj] at he
    simp only [Finset.mem_filter, mem_backwardArcs, e.1.2, e.2.2, and_self, and_true]
    exact ⟨he.1, (restrictOrdering_lt_iff π L e.2 e.1).mp he.2⟩
  · simp only [Finset.mem_filter, mem_backwardArcs] at he
    refine ⟨(⟨e.1, he.2.1⟩, ⟨e.2, he.2.2⟩), ?_, rfl⟩
    simp only [mem_backwardArcs, Digraph.induce_adj]
    exact ⟨he.1.1, (restrictOrdering_lt_iff π L ⟨e.2, he.2.2⟩ ⟨e.1, he.2.1⟩).mpr he.1.2⟩

private theorem wfasCost_restrictCompl_eq [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (w : V → V → ℕ) (π : VertexOrdering V) (L : Finset V) :
    wfasCost (complDigraph G L) (fun u v ↦ w u.1 v.1) (restrictComplOrdering π L) =
      ∑ e ∈ (backwardArcs G π).filter fun e ↦ e.1 ∉ L ∧ e.2 ∉ L, w e.1 e.2 := by
  refine Finset.sum_bij (fun e _ ↦ (e.1.1, e.2.1)) (fun e he ↦ ?_)
    (fun a _ b _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))
    (fun e he ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [mem_backwardArcs, Digraph.induce_adj] at he
    simp only [Finset.mem_filter, mem_backwardArcs, e.1.2, e.2.2, not_false_eq_true,
      and_self, and_true]
    exact ⟨he.1, (restrictComplOrdering_lt_iff π L e.2 e.1).mp he.2⟩
  · simp only [Finset.mem_filter, mem_backwardArcs] at he
    refine ⟨(⟨e.1, he.2.1⟩, ⟨e.2, he.2.2⟩), ?_, rfl⟩
    simp only [mem_backwardArcs, Digraph.induce_adj]
    exact ⟨he.1.1, (restrictComplOrdering_lt_iff π L ⟨e.2, he.2.2⟩ ⟨e.1, he.2.1⟩).mpr he.1.2⟩

/-- For any vertex partition `(L, Lᶜ)`, the sum of optimal WFAS costs on `G[L]` and `G[Lᶜ]` is at
most `optWFAS G w`. -/
theorem optWFAS_induced_add_compl_le [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (w : V → V → ℕ) (L : Finset V) :
    optWFAS (inducedDigraph G L) (fun u v ↦ w u.1 v.1) +
      optWFAS (complDigraph G L) (fun u v ↦ w u.1 v.1) ≤ optWFAS G w := by
  obtain ⟨π, hπ⟩ := exists_optWFAS G w
  rw [← hπ]
  refine (Nat.add_le_add (optWFAS_le _ _ (restrictOrdering π L))
    (optWFAS_le _ _ (restrictComplOrdering π L))).trans ?_
  rw [wfasCost_restrict_eq, wfasCost_restrictCompl_eq,
    ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1)]
  exact Finset.sum_le_sum_of_subset (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _))

/-- Stronger decomposition for a prefix `L = prefixSet π* s` of an optimal ordering `π*`:
the internal costs plus the cut across `L` together do not exceed `optWFAS G w`. -/
theorem optWFAS_prefix_decomposition [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (w : V → V → ℕ) {s : ℕ} (hs : s ≤ Fintype.card V) :
    ∃ L : Finset V, L.card = s ∧
      optWFAS (inducedDigraph G L) (fun u v ↦ w u.1 v.1) +
        weightedDirectedCut G w L +
        optWFAS (complDigraph G L) (fun u v ↦ w u.1 v.1) ≤ optWFAS G w := by
  obtain ⟨π, hπ⟩ := exists_optWFAS G w
  let L := prefixSet π s
  refine ⟨L, card_prefixSet π hs, ?_⟩
  rw [← hπ]
  have hLle := optWFAS_le (inducedDigraph G L) (fun u v ↦ w u.1 v.1) (restrictOrdering π L)
  have hRle := optWFAS_le (complDigraph G L) (fun u v ↦ w u.1 v.1) (restrictComplOrdering π L)
  let B_L := (backwardArcs G π).filter fun e ↦ e.1 ∈ L ∧ e.2 ∈ L
  let B_C := (backwardArcs G π).filter fun e ↦ e.1 ∉ L ∧ e.2 ∈ L
  let B_R := (backwardArcs G π).filter fun e ↦ e.1 ∉ L ∧ e.2 ∉ L
  have hBC : directedCutArcs G L = B_C := by
    ext ⟨u, v⟩
    simp only [mem_directedCutArcs, B_C, Finset.mem_filter, mem_backwardArcs, L, mem_prefixSet,
      not_lt]
    exact ⟨fun ⟨hadj, hu, hv⟩ ↦ ⟨⟨hadj, Fin.lt_def.mpr (lt_of_lt_of_le hv hu)⟩, hu, hv⟩,
      fun ⟨⟨hadj, _⟩, hu, hv⟩ ↦ ⟨hadj, hu, hv⟩⟩
  have htri : wfasCost (inducedDigraph G L) (fun u v ↦ w u.1 v.1) (restrictOrdering π L) +
      weightedDirectedCut G w L +
      wfasCost (complDigraph G L) (fun u v ↦ w u.1 v.1) (restrictComplOrdering π L) ≤
      wfasCost G w π := by
    rw [wfasCost_restrict_eq, wfasCost_restrictCompl_eq, weightedDirectedCut, hBC]
    have hd1 : Disjoint B_L B_C :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
    have hd2 : Disjoint (B_L ∪ B_C) B_R := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1,
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.2⟩
    rw [← Finset.sum_union hd1, ← Finset.sum_union hd2]
    exact Finset.sum_le_sum_of_subset (Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _))
  omega

/-- Any `(k, n - k)`-cut optimum is a lower bound on `optWFAS`. -/
theorem optWDKMC_le_optWFAS [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    {k : ℕ} (hk : k ≤ Fintype.card V) :
    optWDKMC G w k ≤ optWFAS G w := by
  obtain ⟨L, hcard, hdecomp⟩ := optWFAS_prefix_decomposition G w hk
  exact (optWDKMC_le G w hcard).trans (by omega)

theorem optDKMC_le_optFAS [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : k ≤ Fintype.card V) :
    optDKMC G k ≤ optFAS G := by
  simpa [optDKMC, optFAS] using optWDKMC_le_optWFAS G (fun _ _ ↦ 1) hk

end DirectedCutsAndFAS

end Papers.arxiv_2502_10909
