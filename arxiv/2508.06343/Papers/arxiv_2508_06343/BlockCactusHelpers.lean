module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Václav Blažej, Michał Dębski, Zbigniew
   Lonc, Marta Piecyk, Paweł Rzążewski, "On Approximate MMS Allocations on Restricted Graph
   Classes", arXiv:2508.06343, https://arxiv.org/abs/2508.06343. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06343.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Papers.arxiv_2508_06343.Preliminaries
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

/-!
# Section 3 Helpers: Hamiltonian Paths, Terminal Blocks, and Cut-Vertex Separation

Helper definitions and lemmas supporting the proof of **Theorem 2** (`BlockCactus.lean`):

- `pathInterval` and `exists_half_mmsAllocation_of_hamiltonianPath`: greedy `(1 / 2)`-mms
  allocation along any Hamiltonian path for `(1 / 2)`-mms-bounded agents.
- `exists_hamiltonianPath_ending_at`: every finite clique or cycle (`m ≥ 3`) admits a Hamiltonian
  path ending at any prescribed vertex.
- `exists_terminal_block`: every finite connected graph with a cut-vertex admits a terminal block
  `B` containing a unique cut-vertex `v`, with no edges crossing between `B \ {v}` and `V \ B`.
- `mem_of_inter_of_not_subset_of_sep`, `isBundle_sdiff_of_sep`, `isBundle_image_val`,
  `isBundle_preimage_val`: bundle separation and induced-subgraph transfer lemmas.
-/

public section

namespace Papers.arxiv_2508_06343

open Finset

section PathAndBlockHelpers

variable {V : Type*}

/-- Contiguous vertex interval `{e t | a ≤ t < b}` along a vertex ordering `e : Fin m ≃ V`. -/
def pathInterval [DecidableEq V] {m : ℕ} (e : Fin m ≃ V) (a b : ℕ) : Finset V :=
  (Finset.univ.filter fun t : Fin m ↦ a ≤ t.val ∧ t.val < b).image e

theorem mem_pathInterval [DecidableEq V] {m : ℕ} (e : Fin m ≃ V) (a b : ℕ) {v : V} :
    v ∈ pathInterval e a b ↔ a ≤ (e.symm v).val ∧ (e.symm v).val < b := by
  simp only [pathInterval, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, rfl⟩; simpa using ht
  · intro h; exact ⟨e.symm v, h, e.apply_symm_apply v⟩

theorem pathInterval_empty_of_ge [DecidableEq V] {m : ℕ} (e : Fin m ≃ V) {a b : ℕ}
    (h : b ≤ a) : pathInterval e a b = ∅ := by
  ext v
  simp only [mem_pathInterval, Finset.notMem_empty, iff_false]
  omega

theorem pathInterval_union [DecidableEq V] {m : ℕ} (e : Fin m ≃ V) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    pathInterval e a b ∪ pathInterval e b c = pathInterval e a c := by
  ext v
  simp only [Finset.mem_union, mem_pathInterval]
  omega

theorem pathInterval_disjoint [DecidableEq V] {m : ℕ} (e : Fin m ≃ V) {a b c d : ℕ}
    (hbc : b ≤ c) : Disjoint (pathInterval e a b) (pathInterval e c d) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_pathInterval] at hv1 hv2
  omega

theorem pathInterval_step [DecidableEq V] {m : ℕ} (e : Fin m ≃ V) {a b : ℕ}
    (hab : a ≤ b) (hbm : b < m) :
    pathInterval e a (b + 1) = insert (e ⟨b, hbm⟩) (pathInterval e a b) := by
  ext v
  simp only [Finset.mem_insert, mem_pathInterval]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : (e.symm v).val = b
    · left
      have hfin : e.symm v = ⟨b, hbm⟩ := Fin.ext h
      simpa using congrArg e hfin
    · right; exact ⟨h1, by omega⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · simp only [Equiv.symm_apply_apply]; omega
    · exact ⟨h1, by omega⟩

theorem notMem_pathInterval_right [DecidableEq V] {m : ℕ} (e : Fin m ≃ V) (a b : ℕ)
    (hbm : b < m) : e ⟨b, hbm⟩ ∉ pathInterval e a b := by
  rw [mem_pathInterval, Equiv.symm_apply_apply]
  dsimp only
  omega

theorem pathInterval_all [Fintype V] [DecidableEq V] {m : ℕ} (e : Fin m ≃ V) :
    pathInterval e 0 m = Finset.univ := by
  ext v
  simp only [mem_pathInterval, Finset.mem_univ, iff_true]
  exact ⟨Nat.zero_le _, (e.symm v).isLt⟩

/-- Every contiguous interval along a Hamiltonian path induces a connected bundle. -/
theorem isBundle_pathInterval [DecidableEq V] {G : SimpleGraph V} {m : ℕ} (e : Fin m ≃ V)
    (hpath : ∀ k : ℕ, (hk : k + 1 < m) → G.Adj (e ⟨k, by omega⟩) (e ⟨k + 1, hk⟩))
    (a b : ℕ) : IsBundle G (pathInterval e a b) := by
  rw [isBundle_iff]
  have hreach_le : ∀ (d : ℕ) (t : ℕ) (h1 : a ≤ t) (h2 : t + d < b) (h3 : t + d < m),
      (G.induce (pathInterval e a b : Set V)).Reachable
        ⟨e ⟨t, by omega⟩, (mem_pathInterval e a b).mpr (by simp; omega)⟩
        ⟨e ⟨t + d, h3⟩, (mem_pathInterval e a b).mpr (by simp; omega)⟩ := by
    intro d
    induction d with
    | zero => intro t _ _ _; exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro t h1 h2 h3
      have hprev := ih t h1 (by omega) (by omega)
      have hadj : (G.induce (pathInterval e a b : Set V)).Adj
          ⟨e ⟨t + d, by omega⟩, (mem_pathInterval e a b).mpr (by simp; omega)⟩
          ⟨e ⟨t + d + 1, h3⟩, (mem_pathInterval e a b).mpr (by simp; omega)⟩ :=
        hpath (t + d) h3
      exact hprev.trans hadj.reachable
  intro ⟨x, hx⟩ ⟨y, hy⟩
  have hx' : a ≤ (e.symm x).val ∧ (e.symm x).val < b :=
    (mem_pathInterval e a b).mp (Finset.mem_coe.mp hx)
  have hy' : a ≤ (e.symm y).val ∧ (e.symm y).val < b :=
    (mem_pathInterval e a b).mp (Finset.mem_coe.mp hy)
  by_cases hle : (e.symm x).val ≤ (e.symm y).val
  · have hr := hreach_le ((e.symm y).val - (e.symm x).val) (e.symm x).val hx'.1
      (by omega) (by have := (e.symm y).isLt; omega)
    have hx_eq : (⟨e ⟨(e.symm x).val, by have := (e.symm x).isLt; omega⟩,
        (mem_pathInterval e a b).mpr (by simp; omega)⟩ : (pathInterval e a b : Set V)) =
        ⟨x, hx⟩ := Subtype.ext (by simp)
    have hy_eq : (⟨e ⟨(e.symm x).val + ((e.symm y).val - (e.symm x).val),
        by have := (e.symm y).isLt; omega⟩,
        (mem_pathInterval e a b).mpr (by simp; omega)⟩ : (pathInterval e a b : Set V)) =
        ⟨y, hy⟩ := by
      apply Subtype.ext
      change e ⟨(e.symm x).val + ((e.symm y).val - (e.symm x).val), _⟩ = y
      have hidx : (⟨(e.symm x).val + ((e.symm y).val - (e.symm x).val),
          by have := (e.symm y).isLt; omega⟩ : Fin m) = e.symm y := by
        apply Fin.ext; dsimp only; omega
      rw [hidx, e.apply_symm_apply]
    rwa [hx_eq, hy_eq] at hr
  · have hr := hreach_le ((e.symm x).val - (e.symm y).val) (e.symm y).val hy'.1
      (by omega) (by have := (e.symm x).isLt; omega)
    have hy_eq : (⟨e ⟨(e.symm y).val, by have := (e.symm y).isLt; omega⟩,
        (mem_pathInterval e a b).mpr (by simp; omega)⟩ : (pathInterval e a b : Set V)) =
        ⟨y, hy⟩ := Subtype.ext (by simp)
    have hx_eq : (⟨e ⟨(e.symm y).val + ((e.symm x).val - (e.symm y).val),
        by have := (e.symm x).isLt; omega⟩,
        (mem_pathInterval e a b).mpr (by simp; omega)⟩ : (pathInterval e a b : Set V)) =
        ⟨x, hx⟩ := by
      apply Subtype.ext
      change e ⟨(e.symm y).val + ((e.symm x).val - (e.symm y).val), _⟩ = x
      have hidx : (⟨(e.symm y).val + ((e.symm x).val - (e.symm y).val),
          by have := (e.symm x).isLt; omega⟩ : Fin m) = e.symm x := by
        apply Fin.ext; dsimp only; omega
      rw [hidx, e.apply_symm_apply]
    rw [hy_eq, hx_eq] at hr
    exact hr.symm

/-- Every connected graph with a Hamiltonian path admits a `(1 / 2)`-mms-allocation for every
nonempty set of `(1 / 2)`-mms-bounded agents. -/
theorem exists_half_mmsAllocation_of_hamiltonianPath [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {m : ℕ} (e : Fin m ≃ V)
    (hpath : ∀ k : ℕ, (hk : k + 1 < m) → G.Adj (e ⟨k, by omega⟩) (e ⟨k + 1, hk⟩))
    {n : ℕ} (hn : 0 < n) {u : Fin n → V → ℝ} (hu : ∀ i v, 0 ≤ u i v)
    (hb : ∀ i : Fin n, IsMMSBounded G hn (u i) (1 / 2)) :
    ∃ A : GraphPartition G n, IsApproxMMSAllocation G hn u (1 / 2) A := by
  classical
  let _ := Fintype.ofFinite V
  have hP_ex : Nonempty (GraphPartition G n) := nonempty_graphPartition_of_connected hconn hn
  obtain ⟨v₀⟩ := hconn.nonempty
  have hmms_pos : ∀ i : Fin n, 0 < mms G hn (u i) := fun i ↦ by
    have h1 := hu i v₀
    have h2 := (isMMSBounded_iff.mp (hb i)) v₀
    linarith
  have hstep : ∀ k : ℕ, k ≤ n →
      ∃ (done : Finset (Fin n)) (pos : ℕ) (A : Fin n → Finset V),
        done.card = k ∧ pos ≤ m ∧
        (∀ i ∈ done, A i ⊆ pathInterval e 0 pos ∧ IsBundle G (A i) ∧
          (1 / 2) * mms G hn (u i) ≤ bundleUtility (u i) (A i)) ∧
        (∀ i ∈ done, ∀ j ∈ done, i ≠ j → Disjoint (A i) (A j)) ∧
        (∀ j ∉ done, bundleUtility (u j) (pathInterval e 0 pos) ≤ (k : ℝ) * mms G hn (u j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨∅, 0, fun _ ↦ ∅, rfl, Nat.zero_le m,
        fun _ hi ↦ absurd hi (Finset.notMem_empty _),
        fun _ hi ↦ absurd hi (Finset.notMem_empty _),
        fun j _ ↦ by rw [pathInterval_empty_of_ge e (le_refl 0), bundleUtility_empty]; simp⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨done, pos, A, hdone_card, hpos_le, hA_ok, hA_disj, hrem_ub⟩ :=
        ih (Nat.le_of_succ_le hk_le)
      have hrem_ne : (Finset.univ \ done).Nonempty := by
        have hcard := Finset.card_sdiff_of_subset (Finset.subset_univ done)
        rw [Finset.card_univ, Fintype.card_fin] at hcard
        exact Finset.card_pos.mp (by omega)
      obtain ⟨j₀, hj₀_mem⟩ := hrem_ne
      have hj₀ : j₀ ∉ done := (Finset.mem_sdiff.mp hj₀_mem).2
      have hj₀_tail : (1 / 2) * mms G hn (u j₀) ≤ bundleUtility (u j₀) (pathInterval e pos m) := by
        have hsplit : bundleUtility (u j₀) Finset.univ =
            bundleUtility (u j₀) (pathInterval e 0 pos) +
              bundleUtility (u j₀) (pathInterval e pos m) := by
          rw [← pathInterval_all e, ← pathInterval_union e (Nat.zero_le pos) hpos_le,
            bundleUtility_union_of_disjoint (u j₀) (pathInterval_disjoint e (le_refl pos))]
        have htot := mul_mms_le_totalUtility G hn (hu j₀) hP_ex
        have hub := hrem_ub j₀ hj₀
        have hk1 : ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hk_le
        have hm0 := hmms_pos j₀
        nlinarith
      let cand : Finset ℕ := (Finset.Icc pos m).filter fun p ↦
        ∃ i ∉ done, (1 / 2) * mms G hn (u i) ≤ bundleUtility (u i) (pathInterval e pos p)
      have hcand_ne : cand.Nonempty :=
        ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos_le, le_refl m⟩,
          ⟨j₀, hj₀, hj₀_tail⟩⟩⟩
      let p : ℕ := cand.min' hcand_ne
      have hp_mem : p ∈ cand := Finset.min'_mem cand hcand_ne
      have hp_pos : pos ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).1
      have hp_le : p ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
      obtain ⟨i_new, hi_not, hi_val⟩ := (Finset.mem_filter.mp hp_mem).2
      have hp_gt : pos < p := by
        by_contra hle
        rw [pathInterval_empty_of_ge e (by omega), bundleUtility_empty] at hi_val
        linarith [hmms_pos i_new]
      have hslice_lt : ∀ j ∉ done,
          bundleUtility (u j) (pathInterval e pos p) < mms G hn (u j) := by
        intro j hj
        have hp1_not : p - 1 ∉ cand := fun hmem ↦ by
          have := Finset.min'_le cand (p - 1) hmem; omega
        have hp1_lt : bundleUtility (u j) (pathInterval e pos (p - 1)) <
            (1 / 2) * mms G hn (u j) := by
          by_contra hge
          exact hp1_not (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, hj, not_lt.mp hge⟩⟩)
        have hstep_eq : pathInterval e pos p =
            insert (e ⟨p - 1, by omega⟩) (pathInterval e pos (p - 1)) := by
          have hpeq : p = (p - 1) + 1 := by omega
          conv_lhs => rw [hpeq]
          exact pathInterval_step e (by omega) (by omega)
        rw [hstep_eq,
          bundleUtility_insert (u j) (notMem_pathInterval_right e pos (p - 1) (by omega))]
        have hv_lt := (isMMSBounded_iff.mp (hb j)) (e ⟨p - 1, by omega⟩)
        linarith
      let A' : Fin n → Finset V := fun i ↦ if i = i_new then pathInterval e pos p else A i
      refine ⟨insert i_new done, p, A',
        by rw [Finset.card_insert_of_notMem hi_not, hdone_card], hp_le, ?_, ?_, ?_⟩
      · intro i hi
        dsimp only [A']
        rcases Finset.mem_insert.mp hi with rfl | hid
        · rw [ite_eq_left rfl]
          refine ⟨?_, isBundle_pathInterval e hpath pos p, hi_val⟩
          rw [← pathInterval_union e (Nat.zero_le pos) hp_pos]
          exact Finset.subset_union_right
        · have hne : i ≠ i_new := fun h ↦ hi_not (h ▸ hid)
          rw [ite_eq_right hne]
          refine ⟨?_, (hA_ok i hid).2.1, (hA_ok i hid).2.2⟩
          rw [← pathInterval_union e (Nat.zero_le pos) hp_pos]
          exact (hA_ok i hid).1.trans Finset.subset_union_left
      · intro a ha b hb hab
        dsimp only [A']
        rcases Finset.mem_insert.mp ha with rfl | had <;>
          rcases Finset.mem_insert.mp hb with rfl | hbd
        · exact absurd rfl hab
        · rw [ite_eq_left rfl, ite_eq_right hab.symm]
          exact (pathInterval_disjoint e (le_refl pos)).symm.mono_right (hA_ok b hbd).1
        · rw [ite_eq_right hab, ite_eq_left rfl]
          exact (pathInterval_disjoint e (le_refl pos)).mono_left (hA_ok a had).1
        · have hna : a ≠ i_new := fun h ↦ hi_not (h ▸ had)
          have hnb : b ≠ i_new := fun h ↦ hi_not (h ▸ hbd)
          rw [ite_eq_right hna, ite_eq_right hnb]
          exact hA_disj a had b hbd hab
      · intro j hj
        have hj_not : j ∉ done := fun h ↦ hj (Finset.mem_insert_of_mem h)
        rw [← pathInterval_union e (Nat.zero_le pos) hp_pos,
          bundleUtility_union_of_disjoint (u j) (pathInterval_disjoint e (le_refl pos))]
        have h1 := hrem_ub j hj_not
        have h2 := hslice_lt j hj_not
        push_cast
        linarith
  obtain ⟨done, _, A, hdone_card, _, hA_ok, hA_disj, _⟩ := hstep n (le_refl n)
  have hdone_eq : done = Finset.univ := Finset.eq_univ_of_card done (by simpa using hdone_card)
  rw [hdone_eq] at hA_ok hA_disj
  let pack : GraphPacking G n :=
    { bundle := A
      isBundle := fun i ↦ (hA_ok i (Finset.mem_univ i)).2.1
      pairwiseDisjoint := fun i j hij ↦
        hA_disj i (Finset.mem_univ i) j (Finset.mem_univ j) hij }
  rw [exists_approxMMSAllocation_iff_approxPMMSAllocation hconn hn hu (1 / 2)]
  refine ⟨pack, isApproxPMMSAllocation_iff.mpr fun i ↦ ?_⟩
  rw [pmms_eq_mms_of_connected hconn hn (hu i)]
  exact (hA_ok i (Finset.mem_univ i)).2.2

/-- Every finite clique or cycle (`m ≥ 3`) admits a Hamiltonian path ending at any prescribed
vertex `v`. -/
theorem exists_hamiltonianPath_ending_at {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.IsClique Set.univ ∨ ∃ c : ℕ, 3 ≤ c ∧ Nonempty (H ≃g SimpleGraph.cycleGraph c))
    (v : W) :
    ∃ (m : ℕ) (_ : 0 < m) (e : Fin m ≃ W),
      e ⟨m - 1, by omega⟩ = v ∧
      ∀ k : ℕ, (hk : k + 1 < m) → H.Adj (e ⟨k, by omega⟩) (e ⟨k + 1, hk⟩) := by
  classical
  let _ := Fintype.ofFinite W
  rcases hH with hclique | ⟨c, hc3, ⟨iso⟩⟩
  · let m := Fintype.card W
    have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨v⟩
    let e0 : Fin m ≃ W := (Fintype.equivFin W).symm
    let sw : Equiv.Perm (Fin m) := Equiv.swap (e0.symm v) ⟨m - 1, by omega⟩
    let e : Fin m ≃ W := sw.trans e0
    refine ⟨m, hm, e, ?_, ?_⟩
    · simp [e, sw]
    · intro k hk
      apply hclique (Set.mem_univ _) (Set.mem_univ _)
      intro heq
      have hfin : (⟨k, by omega⟩ : Fin m) = ⟨k + 1, hk⟩ := e.injective heq
      have hval := congrArg Fin.val hfin
      dsimp only at hval
      omega
  · have hc_pos : 0 < c := by omega
    have : NeZero c := ⟨by omega⟩
    let r : Fin c := iso v
    let shift : Equiv.Perm (Fin c) := Equiv.addRight (r + 1)
    let e : Fin c ≃ W := shift.trans iso.symm.toEquiv
    refine ⟨c, hc_pos, e, ?_, ?_⟩
    · have hlast : (⟨c - 1, by omega⟩ : Fin c) + 1 = 0 := by
        apply Fin.ext
        change ((c - 1) + (1 : Fin c).val) % c = 0
        have h1 : (1 : Fin c).val = 1 := Nat.mod_eq_of_lt (show (1 : ℕ) < c by omega)
        rw [h1]
        have : c - 1 + 1 = c := by omega
        rw [this, Nat.mod_self]
      have hsh : shift ⟨c - 1, by omega⟩ = r := by
        change (⟨c - 1, by omega⟩ : Fin c) + (r + 1) = r
        rw [add_comm r 1, ← add_assoc, hlast, zero_add]
      change iso.symm (shift ⟨c - 1, by omega⟩) = v
      rw [hsh]
      exact iso.symm_apply_apply v
    · intro k hk
      rw [← iso.map_rel_iff]
      change (SimpleGraph.cycleGraph c).Adj
        (iso (iso.symm (shift ⟨k, by omega⟩))) (iso (iso.symm (shift ⟨k + 1, hk⟩)))
      rw [iso.apply_symm_apply, iso.apply_symm_apply, SimpleGraph.cycleGraph_adj']
      right
      have hsub : shift ⟨k + 1, hk⟩ - shift ⟨k, by omega⟩ =
          (⟨k + 1, hk⟩ : Fin c) - ⟨k, by omega⟩ := by
        change (⟨k + 1, hk⟩ : Fin c) + (r + 1) - (⟨k, by omega⟩ + (r + 1)) = _
        exact add_sub_add_right_eq_sub _ _ _
      rw [hsub, Fin.coe_sub_iff_le.mpr (Fin.mk_le_mk.mpr (by omega))]
      dsimp only
      omega

/-- Any finite connected graph with at least one cut-vertex admits a terminal block `B` containing
a unique cut-vertex `v`, with both `B \ {v}` and `V \ B` nonempty and no edges crossing between
`B \ {v}` and `V \ B`. -/
theorem exists_terminal_block [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcut_ex : ∃ v : V, G.IsCutVertex v) :
    ∃ (B : Set V) (v : V),
      G.IsBlock B ∧ v ∈ B ∧ G.IsCutVertex v ∧
      (∀ w ∈ B, w ≠ v → ¬ G.IsCutVertex w) ∧
      (B \ {v}).Nonempty ∧
      (Set.univ \ B).Nonempty ∧
      (∀ x ∈ B, x ≠ v → ∀ y ∉ B, ¬ G.Adj x y) := by
  classical
  let _ := Fintype.ofFinite V
  have htree : G.blockCutGraph.IsTree := SimpleGraph.blockCutGraph_isTree_iff.mpr hconn
  let _ : Fintype G.BlockVertex := inferInstance
  let _ : Fintype G.CutVertex := inferInstance
  let _ : Fintype G.BlockCutVertex := inferInstance
  obtain ⟨c₀, hc₀⟩ := hcut_ex
  obtain ⟨B₁, B₂, hB₁, hB₂, hB12, _, _⟩ := hc₀.exists_isBlock_ne
  have hnt : Nontrivial G.BlockCutVertex :=
    ⟨⟨.inl ⟨B₁, hB₁⟩, .inl ⟨B₂, hB₂⟩, fun h ↦ hB12 (congrArg Subtype.val (Sum.inl.inj h))⟩⟩
  obtain ⟨z, hz_deg⟩ := htree.exists_vert_degree_one_of_nontrivial
  cases z with
  | inr c =>
    exfalso
    obtain ⟨C₁, C₂, hC₁, hC₂, hC12, hcC₁, hcC₂⟩ := c.2.exists_isBlock_ne
    let x₁ : G.BlockCutVertex := .inl ⟨C₁, hC₁⟩
    let x₂ : G.BlockCutVertex := .inl ⟨C₂, hC₂⟩
    have hx1 : x₁ ∈ G.blockCutGraph.neighborFinset (.inr c) := by
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.blockCutGraph_adj_cutVertex_block]
      exact hcC₁
    have hx2 : x₂ ∈ G.blockCutGraph.neighborFinset (.inr c) := by
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.blockCutGraph_adj_cutVertex_block]
      exact hcC₂
    have hne : x₁ ≠ x₂ := fun h ↦ hC12 (congrArg Subtype.val (Sum.inl.inj h))
    have h2 : 2 ≤ (G.blockCutGraph.neighborFinset (.inr c)).card :=
      Finset.one_lt_card.mpr ⟨x₁, hx1, x₂, hx2, hne⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree, hz_deg] at h2
    omega
  | inl B =>
    have hcard1 : (G.blockCutGraph.neighborFinset (.inl B)).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hz_deg]
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard1
    have hy_adj : G.blockCutGraph.Adj (.inl B) y := by
      have : y ∈ G.blockCutGraph.neighborFinset (.inl B) := by rw [hy_eq]; simp
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp this
    have hy_mem : y ∈ G.blockCutGraph.neighborSet (.inl B) := hy_adj
    obtain ⟨v, rfl, hvB⟩ := (G.mem_neighborSet_blockCutGraph_block_iff B y).mp hy_mem
    have huniq_cut : ∀ w ∈ (B : Set V), w ≠ v.1 → ¬ G.IsCutVertex w := by
      intro w hwB hwv hwcut
      have hw_nb : (Sum.inr ⟨w, hwcut⟩ : G.BlockCutVertex) ∈
          G.blockCutGraph.neighborFinset (.inl B) := by
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.blockCutGraph_adj_block_cutVertex]
        exact hwB
      rw [hy_eq, Finset.mem_singleton] at hw_nb
      exact hwv (congrArg Subtype.val (Sum.inr.inj hw_nb))
    obtain ⟨C₁, C₂, hC₁, hC₂, hC12, hvC₁, hvC₂⟩ := v.2.exists_isBlock_ne
    have hother : ∃ C : Set V, G.IsBlock C ∧ C ≠ B.1 ∧ v.1 ∈ C := by
      by_cases h1 : C₁ = B.1
      · exact ⟨C₂, hC₂, fun h2 ↦ hC12 (h1.trans h2.symm), hvC₂⟩
      · exact ⟨C₁, hC₁, h1, hvC₁⟩
    obtain ⟨C, hC, hCB, hvC⟩ := hother
    obtain ⟨u, huB, hvu⟩ := B.2.exists_adj_of_ne hC hCB.symm hvB hvC
    obtain ⟨u', hu'C, hvu'⟩ := hC.exists_adj_of_ne B.2 hCB hvC hvB
    have hu'_notB : u' ∉ B.1 := by
      intro hu'B
      have hsub := B.2.inter_subsingleton hC hCB.symm
      exact hvu'.ne.symm (hsub ⟨hu'B, hu'C⟩ ⟨hvB, hvC⟩)
    have hsep : ∀ x ∈ B.1, x ≠ v.1 → ∀ y ∉ B.1, ¬ G.Adj x y := by
      intro x hxB hxv y hyB hxy
      obtain ⟨D, hD, hxyD⟩ := hxy.exists_isBlock_superset_pair
      have hxD : x ∈ D := hxyD (by simp)
      have hyD : y ∈ D := hxyD (by simp)
      have hDB : D ≠ B.1 := fun h ↦ hyB (h ▸ hyD)
      exact huniq_cut x hxB hxv (B.2.isCutVertex_of_ne hD hDB.symm hxB hxD)
    exact ⟨B.1, v.1, B.2, hvB, v.2, huniq_cut,
      ⟨u, huB, fun h ↦ hvu.ne (Set.mem_singleton_iff.mp h).symm⟩,
      ⟨u', Set.mem_univ u', hu'_notB⟩, hsep⟩

/-- Walk separation: any walk from `x ∈ B \ {v}` to `y ∉ B` passes through `v`. -/
theorem mem_support_of_sep {G : SimpleGraph V} {B : Set V} {v : V}
    (hsep : ∀ x ∈ B, x ≠ v → ∀ y ∉ B, ¬ G.Adj x y)
    {x y : V} (hxB : x ∈ B) (hxv : x ≠ v) (hyB : y ∉ B) (p : G.Walk x y) :
    v ∈ p.support := by
  induction p with
  | nil => exact absurd hxB hyB
  | @cons a b c hab q ih =>
    by_cases hbv : b = v
    · subst hbv
      exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q)
    · have hbB : b ∈ B := by
        by_contra hbnot
        exact hsep a hxB hxv b hbnot hab
      exact List.mem_cons_of_mem _ (ih hbB hbv hyB)

/-- Every vertex in the support of a walk lifted from `G.induce S` belongs to `S`. -/
private lemma mem_of_mem_support_map_induce {G : SimpleGraph V} {S : Set V}
    {a b : S} (p : (G.induce S).Walk a b) {w : V}
    (hw : w ∈ (p.map (SimpleGraph.Embedding.induce S).toHom).support) : w ∈ S := by
  induction p with
  | @nil u =>
    simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ u.2
  | @cons x y z hxy q ih =>
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | htail
    · exact x.2
    · exact ih htail

/-- Bundle separation: any bundle intersecting `B' = B \ {v}` that is not contained in `B'` must
contain `v`. -/
theorem mem_of_inter_of_not_subset_of_sep [DecidableEq V] {G : SimpleGraph V}
    {B : Set V} {v : V} {B'f : Finset V}
    (hB'f : ∀ w, w ∈ B'f ↔ w ∈ B ∧ w ≠ v)
    (hsep : ∀ x ∈ B, x ≠ v → ∀ y ∉ B, ¬ G.Adj x y)
    {S : Finset V} (hS : IsBundle G S) (hinter : (S ∩ B'f).Nonempty) (hnot : ¬ S ⊆ B'f) :
    v ∈ S := by
  obtain ⟨x, hx⟩ := hinter
  have hxS : x ∈ S := (Finset.mem_inter.mp hx).1
  have ⟨hxB, hxv⟩ := (hB'f x).mp (Finset.mem_inter.mp hx).2
  have hmiss : ∃ y ∈ S, y ∉ B'f := by
    by_contra h
    push Not at h
    exact hnot h
  obtain ⟨y, hyS, hyB'⟩ := hmiss
  by_cases hyv : y = v
  · exact hyv ▸ hyS
  · have hyB : y ∉ B := fun hyB ↦ hyB' ((hB'f y).mpr ⟨hyB, hyv⟩)
    obtain ⟨p⟩ := ((isBundle_iff S).mp hS) ⟨x, hxS⟩ ⟨y, hyS⟩
    have hv_supp := mem_support_of_sep hsep hxB hxv hyB
      (p.map (SimpleGraph.Embedding.induce (S : Set V)).toHom)
    exact Finset.mem_coe.mp (mem_of_mem_support_map_induce p hv_supp)

/-- Removing `B' = B \ {v}` from a bundle `S` that contains `v` leaves a bundle (every vertex of
`S \ B'` still reaches `v` inside `S \ B'`). -/
theorem isBundle_sdiff_of_sep [DecidableEq V] {G : SimpleGraph V}
    {B : Set V} {v : V} {B'f : Finset V}
    (hB'f : ∀ w, w ∈ B'f ↔ w ∈ B ∧ w ≠ v)
    (hsep : ∀ x ∈ B, x ≠ v → ∀ y ∉ B, ¬ G.Adj x y)
    {S : Finset V} (hS : IsBundle G S) (hvS : v ∈ S) :
    IsBundle G (S \ B'f) := by
  have hv_mem : v ∈ S \ B'f := Finset.mem_sdiff.mpr ⟨hvS, fun h ↦ ((hB'f v).mp h).2 rfl⟩
  have hreach_v : ∀ (a b : (S : Set V)) (p : (G.induce (S : Set V)).Walk a b),
      b.1 = v → ∀ (ha : a.1 ∉ B'f),
      (G.induce ((S \ B'f : Finset V) : Set V)).Reachable
        ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩ ⟨v, hv_mem⟩ := by
    intro a b p
    induction p with
    | @nil a =>
      intro hav ha
      have hsub : (⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩ :
          ((S \ B'f : Finset V) : Set V)) = ⟨v, hv_mem⟩ := Subtype.ext hav
      rw [hsub]
    | @cons x y z hxy q ih =>
      intro hzv hxnot
      by_cases hyB' : y.1 ∈ B'f
      · have ⟨hyB, hyv⟩ := (hB'f y.1).mp hyB'
        have hxB : x.1 ∈ B := by
          by_contra hxnotB
          exact hsep y.1 hyB hyv x.1 hxnotB hxy.symm
        have hxv : x.1 = v := by
          by_contra hne
          exact hxnot ((hB'f x.1).mpr ⟨hxB, hne⟩)
        have hsub : (⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxnot⟩⟩ :
            ((S \ B'f : Finset V) : Set V)) = ⟨v, hv_mem⟩ := Subtype.ext hxv
        rw [hsub]
      · have hadj : (G.induce ((S \ B'f : Finset V) : Set V)).Adj
            ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxnot⟩⟩
            ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hyB'⟩⟩ := hxy
        exact hadj.reachable.trans (ih hzv hyB')
  rw [isBundle_iff]
  intro ⟨a, ha⟩ ⟨b, hb⟩
  have ha' := Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)
  have hb' := Finset.mem_sdiff.mp (Finset.mem_coe.mp hb)
  obtain ⟨pa⟩ := ((isBundle_iff S).mp hS) ⟨a, ha'.1⟩ ⟨v, hvS⟩
  obtain ⟨pb⟩ := ((isBundle_iff S).mp hS) ⟨b, hb'.1⟩ ⟨v, hvS⟩
  exact (hreach_v ⟨a, ha'.1⟩ ⟨v, hvS⟩ pa rfl ha'.2).trans
    (hreach_v ⟨b, hb'.1⟩ ⟨v, hvS⟩ pb rfl hb'.2).symm

/-- Lifting an `IsBundle` along an induced-subgraph inclusion `S ⊆ Set.univ`. -/
theorem isBundle_image_val [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    {X : Finset S} (hX : IsBundle (G.induce S) X) :
    IsBundle G (X.image Subtype.val) := by
  rw [isBundle_iff] at hX ⊢
  intro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
  obtain ⟨p⟩ := hX ⟨x, hx⟩ ⟨y, hy⟩
  let f : (G.induce S).induce (X : Set S) →g
      G.induce ((X.image Subtype.val : Finset V) : Set V) :=
    { toFun := fun z ↦ ⟨z.1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ z.2)⟩
      map_rel' := fun h ↦ h }
  exact ⟨p.map f⟩

/-- Pulling back a bundle `X ⊆ S` from `G` to `G.induce S`. -/
theorem isBundle_preimage_val {G : SimpleGraph V} {S : Set V}
    {X : Finset V} (hX : IsBundle G X) (hXS : ∀ v ∈ X, v ∈ S) :
    IsBundle (G.induce S) (X.preimage Subtype.val (Subtype.val_injective.injOn)) := by
  rw [isBundle_iff] at hX ⊢
  intro ⟨a, ha⟩ ⟨b, hb⟩
  have haX : a.1 ∈ X := Finset.mem_preimage.mp (Finset.mem_coe.mp ha)
  have hbX : b.1 ∈ X := Finset.mem_preimage.mp (Finset.mem_coe.mp hb)
  obtain ⟨p⟩ := hX ⟨a.1, haX⟩ ⟨b.1, hbX⟩
  let f : G.induce (X : Set V) →g
      (G.induce S).induce
        ((X.preimage Subtype.val Subtype.val_injective.injOn : Finset S) : Set S) :=
    { toFun := fun z ↦ ⟨⟨z.1, hXS z.1 z.2⟩, Finset.mem_coe.mpr (Finset.mem_preimage.mpr z.2)⟩
      map_rel' := fun h ↦ h }
  exact ⟨p.map f⟩

end PathAndBlockHelpers

end Papers.arxiv_2508_06343
