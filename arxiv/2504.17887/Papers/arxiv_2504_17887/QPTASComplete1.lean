module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Searching in trees with
   $k$-up-modular cost functions", arXiv:2504.17887, https://arxiv.org/abs/2504.17887. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17887.QPTASAncestry

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Decomposition Completeness of the QPTAS Dynamic Program

Proves **`dpRootM_complete`**: for any valid decision tree `D` on `T[S]` with integer cost
`D.natCost w ≤ W < K * Δ` (with `1 ≤ K`, `1 ≤ Δ`, `∀ v, 1 ≤ w v`) and any valid `RootCluster`
`CT` of `(T, S)`, the bottom-up dynamic program `dpRootM w K W Δ hΔ CT` returns `some D'`.

Combined with `dpRootM_sound` and `dpRootM_time_le` from `QPTASDP.lean`, this establishes the
exact correctness and running time of the discretized DP core of the QPTAS.

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph Cslib.Algorithms.Lean

section CompletenessHelpers

universe u

variable {V : Type u}

/-- If `v ∈ treePathVerts T hT a u` is a strict ancestor of both `a` and `u` in a valid decision
tree `D` for `T[S]`, then `u` cannot be a strict ancestor of `a` (since querying `v` separates
`a` and `u` into different subtrees). -/
theorem not_mem_strictAncestors_of_sep [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {D : SearchTree V} (hD : IsDecisionTree T S D)
    {a u v : V} (hvP : v ∈ treePathVerts T hT a u)
    (hva : v ∈ D.strictAncestors a) (hvu : v ∈ D.strictAncestors u) :
    u ∉ D.strictAncestors a := by
  induction D using SearchTree.ind generalizing S with
  | h q cs ih =>
    have hnd := hD.nodupVerts
    obtain ⟨_, hcs, _, _⟩ := isDecisionTree_node_iff.mp hD
    obtain ⟨_, _, hpw⟩ := SearchTree.nodupVerts_node_iff.mp hnd
    intro hua
    have hna : a ≠ q := fun h ↦ by
      subst h; rw [SearchTree.strictAncestors_node_root] at hva; simp at hva
    have hnu : u ≠ q := fun h ↦ by
      subst h; rw [SearchTree.strictAncestors_node_root] at hvu; simp at hvu
    have haV : a ∈ (SearchTree.node q cs).verts := by
      have hlist : ∀ l : List (SearchTree V), (SearchTree.strictAncestorsList l a).isSome →
          ∃ c ∈ l, a ∈ c.verts := by
        intro l hl
        induction l with
        | nil => rw [SearchTree.strictAncestorsList_nil] at hl; simp at hl
        | cons x xs ihx =>
          rw [SearchTree.strictAncestorsList_cons] at hl
          split_ifs at hl with hx
          · exact ⟨x, List.mem_cons_self, hx⟩
          · obtain ⟨c, hc, hac⟩ := ihx hl
            exact ⟨c, List.mem_cons_of_mem _ hc, hac⟩
      by_contra hn
      rw [SearchTree.strictAncestors_node] at hva
      simp only [hna, ↓reduceIte] at hva
      cases hf : SearchTree.strictAncestorsList cs a with
      | none => rw [hf] at hva; simp at hva
      | some s =>
        obtain ⟨c, hc, hac⟩ := hlist cs (by rw [hf]; rfl)
        exact hn (SearchTree.mem_verts_node_iff.mpr (Or.inr ⟨c, hc, hac⟩))
    -- Extract the child `ca` containing `a` and `cu` containing `u`.
    have hfindA : ∃ ca ∈ cs, a ∈ ca.verts := by
      rcases SearchTree.mem_verts_node_iff.mp haV with rfl | h
      · exact absurd rfl hna
      · exact h
    obtain ⟨ca, hca, haca⟩ := hfindA
    rw [SearchTree.strictAncestors_node_child hnd hca haca] at hva hua
    by_cases hqv : v = q
    · subst hqv
      have huq : u ≠ v := hnu
      have hu_ca : u ∈ ca.verts :=
        SearchTree.strictAncestors_subset_verts ca a ((Finset.mem_insert.mp hua).resolve_left huq)
      have hca_tree := isSubtreeSet_of_mem_compSets (hcs ca hca).1
      have hv_ca : v ∈ ca.verts :=
        treePathVerts_subset_of_isSubtreeSet hT hca_tree haca hu_ca hvP
      exact (Finset.mem_erase.mp (subset_of_mem_compSets (hcs ca hca).1 hv_ca)).1 rfl
    · have hva' : v ∈ ca.strictAncestors a := (Finset.mem_insert.mp hva).resolve_left hqv
      have hv_ca : v ∈ ca.verts := SearchTree.strictAncestors_subset_verts ca a hva'
      have hu_ca : u ∈ ca.verts := by
        rcases Finset.mem_insert.mp hua with rfl | hua'
        · exact absurd rfl hnu
        · exact SearchTree.strictAncestors_subset_verts ca a hua'
      have hua' : u ∈ ca.strictAncestors a := (Finset.mem_insert.mp hua).resolve_left hnu
      rw [SearchTree.strictAncestors_node_child hnd hca hu_ca] at hvu
      have hvu' : v ∈ ca.strictAncestors u := (Finset.mem_insert.mp hvu).resolve_left hqv
      exact ih ca hca (hcs ca hca).2 hva' hvu' hua'

/-- Unified separation corollary: if `v ∈ treePathVerts T hT a u`, `u ≠ v`, and either `v = a`
or `v ∈ D.strictAncestors a`, then `u ∈ D.strictAncestors a ↔ u ∈ D.strictAncestors v`. -/
theorem mem_strictAncestors_iff_of_path_sep [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {D : SearchTree V} (hD : IsDecisionTree T S D)
    {a u v : V} (hvP : v ∈ treePathVerts T hT a u) (huv : u ≠ v)
    (hva : v = a ∨ v ∈ D.strictAncestors a) :
    u ∈ D.strictAncestors a ↔ u ∈ D.strictAncestors v := by
  have hnd := hD.nodupVerts
  rcases hva with rfl | hva'
  · rfl
  · constructor
    · intro hua
      rcases SearchTree.strictAncestors_trichotomy hnd hua hva' with rfl | h1 | h2
      · exact absurd rfl huv
      · exact h1
      · exact absurd hua (not_mem_strictAncestors_of_sep hT hD hvP hva' h2)
    · intro huv'
      exact SearchTree.strictAncestors_trans hnd hva' (Finset.mem_insert_of_mem huv')

/-- Exact active-slot prefix bound relative to an anchor `x₀` in `insert target (anc target)`. -/
theorem dtPrefix_bound_of_active [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    {w : V → ℕ} (hw : ∀ v, 1 ≤ w v) {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ)
    (hcost : D.natCost w ≤ W) {target x₀ : V} {A : Finset V}
    (htarg : target ∈ D.verts) (hx₀ : x₀ ∈ insert target (D.strictAncestors target))
    (hA : A ⊆ D.strictAncestors target) (hx₀_not : Δ ≤ w x₀ → x₀ ∉ A)
    {s b : Fin K → ℕ}
    (hs : ∀ j : Fin K, s j ≤ dtSmall D w K Δ hK A j)
    (hb : ∀ j : Fin K, b j = dtBig D w K Δ hK A j)
    {r : Fin K} (hr1 : (dtSlot D w K Δ hK x₀).1 ≤ r.1)
    (hr2 : r.1 ≤ (dtSlot D w K Δ hK target).1)
    (hrbig : Δ ≤ w x₀ → (dtSlot D w K Δ hK x₀).1 < r.1)
    (hact : 0 < s r ∨ 0 < b r ∨ r = dtSlot D w K Δ hK target) :
    (if Δ ≤ w x₀ then w x₀ else 0) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ (dtSlot D w K Δ hK x₀).1 ≤ j.1 ∧ j.1 < r.1),
        (s j + b j)) < (r.1 - (dtSlot D w K Δ hK x₀).1 + 1) * Δ := by
  -- Find an active vertex `v ∈ insert target (D.strictAncestors target)` with `dtSlot v = r`.
  have hv_ex : ∃ v ∈ insert target (D.strictAncestors target), dtSlot D w K Δ hK v = r := by
    rcases hact with h1 | h2 | h3
    · have hpos : 0 < dtSmall D w K Δ hK A r := lt_of_lt_of_le h1 (hs r)
      have hne : (A.filter (fun u ↦ w u < Δ ∧ dtSlot D w K Δ hK u = r)).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        simp [dtSmall_eq_sum, he] at hpos
      obtain ⟨v, hv⟩ := hne
      simp only [Finset.mem_filter] at hv
      exact ⟨v, Finset.mem_insert_of_mem (hA hv.1), hv.2.2⟩
    · have hpos : 0 < dtBig D w K Δ hK A r := by rwa [← hb r]
      have hne : (A.filter (fun u ↦ Δ ≤ w u ∧ dtSlot D w K Δ hK u = r)).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        simp [dtBig_eq_sum, he] at hpos
      obtain ⟨v, hv⟩ := hne
      simp only [Finset.mem_filter] at hv
      exact ⟨v, Finset.mem_insert_of_mem (hA hv.1), hv.2.2⟩
    · exact ⟨target, Finset.mem_insert_self _ _, h3.symm⟩
  obtain ⟨v, hv_in, hv_slot⟩ := hv_ex
  have hvV : v ∈ D.verts := by
    rcases Finset.mem_insert.mp hv_in with rfl | hv'
    · exact htarg
    · exact SearchTree.strictAncestors_subset_verts D target hv'
  set r₀ := dtSlot D w K Δ hK x₀
  set B := A.filter (fun u ↦ r₀.1 ≤ (dtSlot D w K Δ hK u).1 ∧ (dtSlot D w K Δ hK u).1 < r.1)
  have hB_sub : B ⊆ D.strictAncestors v := by
    intro u hu
    simp only [B, Finset.mem_filter] at hu
    exact mem_strictAncestors_of_slot_lt hnd hw hK hΔ hW hcost htarg (hA hu.1) hv_in
      (hv_slot.symm ▸ hu.2.2)
  have hsum_le :
      (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ r₀.1 ≤ j.1 ∧ j.1 < r.1), (s j + b j)) ≤
      ∑ u ∈ B, w u := by
    calc (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ r₀.1 ≤ j.1 ∧ j.1 < r.1), (s j + b j))
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ r₀.1 ≤ j.1 ∧ j.1 < r.1),
            (dtSmall D w K Δ hK A j + dtBig D w K Δ hK A j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have := hs j; have := hb j; omega
      _ = ∑ u ∈ B, w u := sum_dtSmall_add_dtBig D w K Δ hK A r₀.1 r.1
  by_cases hbig : Δ ≤ w x₀
  · simp only [hbig, ↓reduceIte]
    have hx₀_anc : x₀ ∈ D.strictAncestors v := by
      rcases Finset.mem_insert.mp hx₀ with rfl | hx₀'
      · have := hrbig hbig; omega
      · exact mem_strictAncestors_of_slot_lt hnd hw hK hΔ hW hcost htarg hx₀' hv_in
          (hv_slot.symm ▸ hrbig hbig)
    have hx₀_notB : x₀ ∉ B := fun h ↦ hx₀_not hbig (Finset.mem_filter.mp h).1
    have hB'_sub : insert x₀ B ⊆ D.strictAncestors v := Finset.insert_subset hx₀_anc hB_sub
    have hlo : ∀ u ∈ insert x₀ B, r₀.1 ≤ (dtSlot D w K Δ hK u).1 := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact le_rfl
      · exact (Finset.mem_filter.mp hu').2.1
    have hbound := dtPrefix_sum_lt hnd hw hK hΔ hW hcost hvV (hv_slot.symm ▸ hr1) hB'_sub hlo
    rw [Finset.sum_insert hx₀_notB, hv_slot] at hbound
    omega
  · simp only [hbig, ↓reduceIte, zero_add]
    have hlo : ∀ u ∈ B, r₀.1 ≤ (dtSlot D w K Δ hK u).1 := fun u hu ↦ (Finset.mem_filter.mp hu).2.1
    have hbound := dtPrefix_sum_lt hnd hw hK hΔ hW hcost hvV (hv_slot.symm ▸ hr1) hB_sub hlo
    rw [hv_slot] at hbound
    omega

/-- Root active-slot prefix bound (starting from slot `0`, `baseCost = 0`). -/
theorem dtPrefix_bound_root [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    {w : V → ℕ} (hw : ∀ v, 1 ≤ w v) {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ)
    (hcost : D.natCost w ≤ W) {target : V} {A : Finset V}
    (htarg : target ∈ D.verts) (hA : A ⊆ D.strictAncestors target)
    {s b : Fin K → ℕ}
    (hs : ∀ j : Fin K, s j ≤ dtSmall D w K Δ hK A j)
    (hb : ∀ j : Fin K, b j = dtBig D w K Δ hK A j)
    {r : Fin K} (hact : 0 < s r ∨ 0 < b r ∨ r = dtSlot D w K Δ hK target) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 < r.1), (s j + b j)) < (r.1 + 1) * Δ := by
  have hv_ex : ∃ v ∈ insert target (D.strictAncestors target), dtSlot D w K Δ hK v = r := by
    rcases hact with h1 | h2 | h3
    · have hpos : 0 < dtSmall D w K Δ hK A r := lt_of_lt_of_le h1 (hs r)
      have hne : (A.filter (fun u ↦ w u < Δ ∧ dtSlot D w K Δ hK u = r)).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        simp [dtSmall_eq_sum, he] at hpos
      obtain ⟨v, hv⟩ := hne
      simp only [Finset.mem_filter] at hv
      exact ⟨v, Finset.mem_insert_of_mem (hA hv.1), hv.2.2⟩
    · have hpos : 0 < dtBig D w K Δ hK A r := by rwa [← hb r]
      have hne : (A.filter (fun u ↦ Δ ≤ w u ∧ dtSlot D w K Δ hK u = r)).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        simp [dtBig_eq_sum, he] at hpos
      obtain ⟨v, hv⟩ := hne
      simp only [Finset.mem_filter] at hv
      exact ⟨v, Finset.mem_insert_of_mem (hA hv.1), hv.2.2⟩
    · exact ⟨target, Finset.mem_insert_self _ _, h3.symm⟩
  obtain ⟨v, hv_in, hv_slot⟩ := hv_ex
  have hvV : v ∈ D.verts := by
    rcases Finset.mem_insert.mp hv_in with rfl | hv'
    · exact htarg
    · exact SearchTree.strictAncestors_subset_verts D target hv'
  set B := A.filter (fun u ↦ 0 ≤ (dtSlot D w K Δ hK u).1 ∧ (dtSlot D w K Δ hK u).1 < r.1)
  have hB_sub : B ⊆ D.strictAncestors v := by
    intro u hu
    simp only [B, Finset.mem_filter] at hu
    exact mem_strictAncestors_of_slot_lt hnd hw hK hΔ hW hcost htarg (hA hu.1) hv_in
      (hv_slot.symm ▸ hu.2.2)
  have hsum_le :
      (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 < r.1), (s j + b j)) ≤ ∑ u ∈ B, w u := by
    have hflt : Finset.univ.filter (fun j : Fin K ↦ j.1 < r.1) =
        Finset.univ.filter (fun j : Fin K ↦ 0 ≤ j.1 ∧ j.1 < r.1) := by ext j; simp
    rw [hflt]
    calc (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ 0 ≤ j.1 ∧ j.1 < r.1), (s j + b j))
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ 0 ≤ j.1 ∧ j.1 < r.1),
            (dtSmall D w K Δ hK A j + dtBig D w K Δ hK A j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have := hs j; have := hb j; omega
      _ = ∑ u ∈ B, w u := sum_dtSmall_add_dtBig D w K Δ hK A 0 r.1
  have hbound := dtPrefix_sum_lt hnd hw hK hΔ hW hcost hvV (Nat.zero_le _) hB_sub
    (fun _ _ ↦ Nat.zero_le _)
  rw [hv_slot, Nat.sub_zero] at hbound
  omega

/-- Matching predicate between a 1-boundary DP profile `π` and the restriction of `D` to
`(C, a)`. -/
@[expose] def Profile1Matches [DecidableEq V] (D : SearchTree V) (w : V → ℕ)
    {K W Δ : ℕ} (hK : 1 ≤ K) (C : Finset V) (a : V) (π : Profile1 K W Δ) : Prop :=
  π.rA = dtSlot D w K Δ hK a ∧
  (∀ r : Fin K, (π.s r).1 ≤ dtSmall D w K Δ hK (C ∩ D.strictAncestors a) r) ∧
  (∀ r : Fin K, (π.b r).1 = dtBig D w K Δ hK (C ∩ D.strictAncestors a) r)

/-- Matching predicate between a 2-boundary DP profile `π` and the restriction of `D` to `(C, a, b)`
with unique path-split vertex `vF ∈ treePathVerts T hT a b`. -/
@[expose] def Profile2Matches [DecidableEq V] (D : SearchTree V) (w : V → ℕ)
    {K W Δ : ℕ} (hK : 1 ≤ K) (C : Finset V) (a b vF : V) (π : Profile2 K W Δ) : Prop :=
  π.mode = (if vF = a then .beforeA else if vF = b then .beforeB else .splitInC) ∧
  π.rA = dtSlot D w K Δ hK a ∧
  π.rB = dtSlot D w K Δ hK b ∧
  π.rFork = dtSlot D w K Δ hK vF ∧
  π.forkW.1 = w vF ∧
  (∀ r : Fin K, (π.preS r).1 ≤ dtSmall D w K Δ hK (C ∩ D.strictAncestors vF) r) ∧
  (∀ r : Fin K, (π.preB r).1 = dtBig D w K Δ hK (C ∩ D.strictAncestors vF) r) ∧
  (∀ r : Fin K, (π.preS r).1 + (π.postAS r).1 ≤
    dtSmall D w K Δ hK ((C.erase vF) ∩ D.strictAncestors a) r) ∧
  (∀ r : Fin K, (π.postAB r).1 =
    dtBig D w K Δ hK ((C.erase vF) ∩ (D.strictAncestors a \ D.strictAncestors vF)) r) ∧
  (∀ r : Fin K, (π.preS r).1 + (π.postBS r).1 ≤
    dtSmall D w K Δ hK ((C.erase vF) ∩ D.strictAncestors b) r) ∧
  (∀ r : Fin K, (π.postBB r).1 =
    dtBig D w K Δ hK ((C.erase vF) ∩ (D.strictAncestors b \ D.strictAncestors vF)) r) ∧
  (∀ r : Fin K, π.rFork < r → (π.preS r).1 = 0 ∧ (π.preB r).1 = 0) ∧
  (∀ r : Fin K, r < π.rFork → (π.postAS r).1 = 0 ∧ (π.postAB r).1 = 0 ∧
    (π.postBS r).1 = 0 ∧ (π.postBB r).1 = 0) ∧
  (Δ ≤ w vF → (π.preB π.rFork).1 = 0 ∧ (π.postAS π.rFork).1 = 0 ∧
    (π.postAB π.rFork).1 = 0 ∧ (π.postBS π.rFork).1 = 0 ∧ (π.postBB π.rFork).1 = 0)

theorem profile2Matches_swap [DecidableEq V] {D : SearchTree V} {w : V → ℕ}
    {K W Δ : ℕ} {hK : 1 ≤ K} {C : Finset V} {a b vF : V} (hab : a ≠ b)
    {π : Profile2 K W Δ} (hM : Profile2Matches D w hK C a b vF π) :
    Profile2Matches D w hK C b a vF π.swap := by
  obtain ⟨hm, hrA, hrB, hrF, hfw, hpreS, hpreB, hpAS, hpAB, hpBS, hpBB, hgt, hlt, hbig⟩ := hM
  refine ⟨?_, hrB, hrA, hrF, hfw, hpreS, hpreB, hpBS, hpBB, hpAS, hpAB, hgt,
    fun r hr ↦ ⟨(hlt r hr).2.2.1, (hlt r hr).2.2.2, (hlt r hr).1, (hlt r hr).2.1⟩,
    fun hb ↦ ⟨(hbig hb).1, (hbig hb).2.2.2.1, (hbig hb).2.2.2.2, (hbig hb).2.1, (hbig hb).2.2.1⟩⟩
  rw [Profile2.swap_mode]
  rw [hm]
  by_cases ha : vF = a
  · subst ha; simp [hab]
  · by_cases hb : vF = b
    · subst hb; simp [hab.symm]
    · simp [ha, hb]

end CompletenessHelpers

section StepCompleteness

universe u

variable {V : Type u}

private theorem tabulateAllM_complete_init_exists {α β γ : Type*} [Fintype α] [DecidableEq β]
    (stepCost : ℕ) (f : α → Option (β × γ)) (init : β → Option γ) {b : β}
    (h : ∃ g, init b = some g) :
    ∃ g', (tabulateAllM stepCost f init).ret b = some g' :=
  let ⟨_, hg⟩ := h; tabulateAllM_complete_init stepCost f init hg

/-- Base completeness for `dpEmpty1M`. -/
theorem dpEmpty1M_complete [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    {w : V → ℕ} {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ) (hcost : D.natCost w ≤ W)
    {a : V} (ha : a ∈ D.verts) :
    ∃ π p, (dpEmpty1M w K W Δ hΔ a).ret π = some p ∧ Profile1Matches D w hK ∅ a π := by
  set rA := dtSlot D w K Δ hK a
  have hwa : rA.1 * Δ + w a ≤ W := dtSlot_mul_add_weight_le hnd hK hΔ hW hcost ha
  let π : Profile1 K W Δ := ⟨rA, fun _ ↦ ⟨0, by omega⟩, fun _ ↦ ⟨0, Nat.zero_lt_succ W⟩⟩
  have ⟨p, hp⟩ : ∃ p, (dpEmpty1M w K W Δ hΔ a).ret π = some p := by
    rw [dpEmpty1M_eq]
    exact tabulateAllM_complete _ _ _ (x := rA) (by simp only [hwa, ↓reduceIte]; rfl)
  exact ⟨π, p, hp, rfl, fun r ↦ Nat.zero_le _, fun r ↦ by simp [π, dtBig_empty]⟩

/-- Base completeness for `dpEmpty2M` when `T.Adj a b`. -/
theorem dpEmpty2M_complete [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (_hS : IsSubtreeSet T S) {D : SearchTree V} (hD : IsDecisionTree T S D)
    {w : V → ℕ} {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ) (hcost : D.natCost w ≤ W)
    {a b vF : V} (ha : a ∈ S) (hb : b ∈ S) (hadj : T.Adj a b)
    (hvP : vF ∈ treePathVerts T hT a b)
    (hvall : ∀ x ∈ treePathVerts T hT a b, x ≠ vF → vF ∈ D.strictAncestors x) :
    ∃ π p, (dpEmpty2M w K W Δ hΔ a b).ret π = some p ∧ Profile2Matches D w hK ∅ a b vF π := by
  have hnd := hD.nodupVerts
  have haV : a ∈ D.verts := hD.verts_eq.symm ▸ ha
  have hbV : b ∈ D.verts := hD.verts_eq.symm ▸ hb
  have hP : treePathVerts T hT a b = {a, b} := by
    have hp : (Walk.cons hadj Walk.nil : T.Walk a b).IsPath := by
      rw [Walk.isPath_def]; simp [hadj.ne]
    have heq := hT.uniquePath_eq_of_isPath hp
    ext x; rw [mem_treePathVerts_iff hT, ← heq]; simp
  rw [hP, Finset.mem_insert, Finset.mem_singleton] at hvP
  set rA := dtSlot D w K Δ hK a
  set rB := dtSlot D w K Δ hK b
  have hwa : rA.1 * Δ + w a ≤ W := dtSlot_mul_add_weight_le hnd hK hΔ hW hcost haV
  have hwb : rB.1 * Δ + w b ≤ W := dtSlot_mul_add_weight_le hnd hK hΔ hW hcost hbV
  let zS : Fin K → Fin (2 * Δ) := fun _ ↦ ⟨0, by omega⟩
  let zB : Fin K → Fin (W + 1) := fun _ ↦ ⟨0, Nat.zero_lt_succ W⟩
  rcases hvP with rfl | rfl
  · have hab_anc : vF ∈ D.strictAncestors b :=
      hvall b (right_mem_treePathVerts hT vF b) hadj.ne.symm
    have hrAB : rA.1 ≤ rB.1 := dtSlot_le_of_mem hnd hK hΔ hW hcost hbV hab_anc
    have hwa_le : w vF ≤ W := by omega
    let π : Profile2 K W Δ := ⟨.beforeA, rA, rB, rA, ⟨w vF, Nat.lt_succ_of_le hwa_le⟩,
      zS, zB, zS, zB, zS, zB⟩
    have hc : rA.1 ≤ rB.1 ∧ w vF ≤ W ∧ rA.1 * Δ + w vF ≤ W ∧ rB.1 * Δ + w b ≤ W :=
      ⟨hrAB, hwa_le, hwa, hwb⟩
    have ⟨p2, hp2⟩ : ∃ p2, (dpEmpty2M w K W Δ hΔ vF b).ret π = some p2 := by
      rw [dpEmpty2M_eq]
      simp only [TimeM.ret_bind]
      refine tabulateAllM_complete_init_exists _ _ _ ?_
      exact tabulateAllM_complete _ _ _ (x := (rA, rB))
        (by dsimp only; rw [dite_eq_left_of_eq_true (eq_true hc)])
    refine ⟨π, p2, hp2, by simp [π], rfl, rfl, rfl, rfl,
      fun r ↦ Nat.zero_le _, fun r ↦ by simp [π, zB, dtBig_empty],
      fun r ↦ Nat.zero_le _, fun r ↦ by simp [π, zB, dtBig_empty],
      fun r ↦ Nat.zero_le _, fun r ↦ by simp [π, zB, dtBig_empty],
      fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · have hba_anc : vF ∈ D.strictAncestors a :=
      hvall a (left_mem_treePathVerts hT a vF) hadj.ne
    have hrBA : rB.1 ≤ rA.1 := dtSlot_le_of_mem hnd hK hΔ hW hcost haV hba_anc
    have hwb_le : w vF ≤ W := by omega
    let π : Profile2 K W Δ := ⟨.beforeB, rA, rB, rB, ⟨w vF, Nat.lt_succ_of_le hwb_le⟩,
      zS, zB, zS, zB, zS, zB⟩
    have hc : rB.1 ≤ rA.1 ∧ w vF ≤ W ∧ rA.1 * Δ + w a ≤ W ∧ rB.1 * Δ + w vF ≤ W :=
      ⟨hrBA, hwb_le, hwa, hwb⟩
    have ⟨p2, hp2⟩ : ∃ p2, (dpEmpty2M w K W Δ hΔ a vF).ret π = some p2 := by
      rw [dpEmpty2M_eq]
      simp only [TimeM.ret_bind]
      exact tabulateAllM_complete _ _ _ (x := (rA, rB))
        (by dsimp only; rw [dite_eq_left_of_eq_true (eq_true hc)])
    refine ⟨π, p2, hp2, by simp [π, hadj.ne.symm], rfl, rfl, rfl, rfl,
      fun r ↦ Nat.zero_le _, fun r ↦ by simp [π, zB, dtBig_empty],
      fun r ↦ Nat.zero_le _, fun r ↦ by simp [π, zB, dtBig_empty],
      fun r ↦ Nat.zero_le _, fun r ↦ by simp [π, zB, dtBig_empty],
      fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Base completeness for `dpLeaf1M` (`IsCluster1 T S a {u}`). -/
theorem dpLeaf1M_complete [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {D : SearchTree V} (hD : IsDecisionTree T S D)
    {w : V → ℕ} {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ) (hcost : D.natCost w ≤ W)
    {u a : V} (hC : IsCluster1 T S a {u}) :
    ∃ π p, (dpLeaf1M w K W Δ hΔ u a).ret π = some p ∧ Profile1Matches D w hK {u} a π := by
  have hnd := hD.nodupVerts
  obtain ⟨haS, _, hCsub, _⟩ := isCluster1_iff.mp hC
  have huS : u ∈ S := Finset.erase_subset a S (hCsub (Finset.mem_singleton_self u))
  have hadj : T.Adj a u := by
    have hne : u ≠ a := (Finset.mem_erase.mp (hCsub (Finset.mem_singleton_self u))).1
    cases hp : hT.uniquePath u a with
    | nil => exact absurd rfl hne
    | @cons _ w _ huw rest =>
      have hwS : w ∈ S := treePathVerts_subset_of_isSubtreeSet hT hS huS haS
        ((mem_treePathVerts_iff hT).mpr
          (by rw [hp, Walk.support_cons]; exact List.mem_cons_of_mem _ rest.start_mem_support))
      rcases hC.adj_boundary (Finset.mem_singleton_self u) hwS huw with hwu | rfl
      · exact absurd (Finset.mem_singleton.mp hwu) huw.ne.symm
      · exact huw.symm
  have haV : a ∈ D.verts := hD.verts_eq.symm ▸ haS
  have huV : u ∈ D.verts := hD.verts_eq.symm ▸ huS
  set rA := dtSlot D w K Δ hK a
  set r₀ := dtSlot D w K Δ hK u
  have hwa : rA.1 * Δ + w a ≤ W := dtSlot_mul_add_weight_le hnd hK hΔ hW hcost haV
  have hwu : r₀.1 * Δ + w u ≤ W := dtSlot_mul_add_weight_le hnd hK hΔ hW hcost huV
  by_cases hua : u ∈ D.strictAncestors a
  · set isBig : Bool := decide (Δ ≤ w u)
    let fS : Fin K → ℕ := fun r ↦ if !isBig && r = r₀ then w u else 0
    let fB : Fin K → ℕ := fun r ↦ if isBig && r = r₀ then w u else 0
    have hord : if isBig then r₀.1 < rA.1 else r₀.1 ≤ rA.1 := by
      by_cases hb : Δ ≤ w u
      · simp only [isBig, decide_eq_true hb, ↓reduceIte]
        exact dtSlot_lt_of_mem_big hnd hK hΔ hW hcost haV hua hb
      · simp only [isBig, decide_eq_false hb]
        exact dtSlot_le_of_mem hnd hK hΔ hW hcost haV hua
    have hfS_lt : ∀ r : Fin K, fS r < 2 * Δ := fun r ↦ by
      dsimp only [fS]
      by_cases hb : Δ ≤ w u
      · simp [isBig, hb]; omega
      · simp only [isBig, decide_eq_false hb, Bool.not_false, Bool.true_and, decide_eq_true_eq]
        split_ifs <;> omega
    have hfB_le : ∀ r : Fin K, fB r ≤ W := fun r ↦ by
      dsimp only [fB]; split_ifs <;> omega
    let π : Profile1 K W Δ := ⟨rA, mkSmallVec fS hfS_lt, mkBigVec fB hfB_le⟩
    have hc : (if isBig then r₀.1 < rA.1 else r₀.1 ≤ rA.1) ∧
        r₀.1 * Δ + w u ≤ W ∧ rA.1 * Δ + w a ≤ W ∧
        (∀ r : Fin K, fS r < 2 * Δ) ∧ (∀ r : Fin K, fB r ≤ W) :=
      ⟨hord, hwu, hwa, hfS_lt, hfB_le⟩
    have ⟨p2, hp2⟩ : ∃ p2, (dpLeaf1M w K W Δ hΔ u a).ret π = some p2 := by
      rw [dpLeaf1M_eq]
      simp only [TimeM.ret_bind]
      refine tabulateAllM_complete_init_exists _ _ _ ?_
      exact tabulateAllM_complete _ _ _ (x := (rA, r₀, isBig))
        (by dsimp only; rw [dite_eq_left_of_eq_true (eq_true hc)])
    have hinter : ({u} : Finset V) ∩ D.strictAncestors a = {u} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hua⟩⟩
    refine ⟨π, p2, hp2, rfl, fun r ↦ ?_, fun r ↦ ?_⟩
    · rw [hinter, dtSmall_singleton]
      dsimp only [π]; simp only [mkSmallVec_val, fS]
      by_cases hb : Δ ≤ w u
      · have hnot : ¬ w u < Δ := not_lt.mpr hb
        simp [isBig, hb, hnot]
      · have hlt : w u < Δ := lt_of_not_ge hb
        by_cases hr : r = r₀
        · subst hr; simp [r₀, isBig, hb, hlt]
        · simp [isBig, hb, hr]
    · rw [hinter, dtBig_singleton]
      dsimp only [π]; simp only [mkBigVec_val, fB]
      by_cases hb : Δ ≤ w u
      · by_cases hr : r = r₀
        · subst hr; simp [r₀, isBig, hb]
        · have hne : dtSlot D w K Δ hK u ≠ r := fun h ↦ hr h.symm
          simp [isBig, hb, hr, hne]
      · simp [isBig, hb]
  · have hau : a ∈ D.strictAncestors u :=
      (adj_mem_strictAncestors_or hT hS hD haS huS hadj).resolve_right hua
    have hcost_au : rA.1 * Δ + w a + w u ≤ W := by
      have h1 : rA.1 * Δ ≤ dtStartTime D w a := dtSlot_mul_le_startTime hnd hK hΔ hW hcost haV
      have h2 := dtStartTime_add_le_of_mem hnd w hau
      have h3 := dtStartTime_add_weight_le hnd w huV
      omega
    let π : Profile1 K W Δ := ⟨rA, fun _ ↦ ⟨0, by omega⟩, fun _ ↦ ⟨0, Nat.zero_lt_succ W⟩⟩
    have ⟨p2, hp2⟩ : ∃ p2, (dpLeaf1M w K W Δ hΔ u a).ret π = some p2 := by
      rw [dpLeaf1M_eq]
      simp only [TimeM.ret_bind]
      exact tabulateAllM_complete _ _ _ (x := rA) (by simp only [hcost_au, ↓reduceIte]; rfl)
    have hinter : ({u} : Finset V) ∩ D.strictAncestors a = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, h⟩; exact hua h
    refine ⟨π, p2, hp2, rfl, fun r ↦ Nat.zero_le _, fun r ↦ by rw [hinter, dtBig_empty]⟩

/-- Base completeness for `dpLeaf2M` (`IsCluster2 T S a b {u}`). -/
theorem dpLeaf2M_complete [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {D : SearchTree V} (hD : IsDecisionTree T S D)
    {w : V → ℕ} {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ) (hcost : D.natCost w ≤ W)
    {u a b vF : V} (hC : IsCluster2 T S a b {u})
    (hvP : vF ∈ treePathVerts T hT a b)
    (hvall : ∀ x ∈ treePathVerts T hT a b, x ≠ vF → vF ∈ D.strictAncestors x) :
    ∃ π p, (dpLeaf2M w K W Δ hΔ u a b).ret π = some p ∧ Profile2Matches D w hK {u} a b vF π := by
  have hnd := hD.nodupVerts
  obtain ⟨haS, hbS, hab, hCtree, hCsub, ⟨u1, hu1, hadj_a⟩, ⟨u2, hu2, hadj_b⟩, hbdry⟩ :=
    isCluster2_iff.mp hC
  rw [Finset.mem_singleton] at hu1 hu2
  rw [hu1] at hadj_a; rw [hu2] at hadj_b
  have huS : u ∈ S := Finset.erase_subset a S
    (Finset.erase_subset b (S.erase a) (hCsub (Finset.mem_singleton_self u)))
  have hua : u ≠ a := hadj_a.ne.symm
  have hub : u ≠ b := hadj_b.ne.symm
  have haV : a ∈ D.verts := hD.verts_eq.symm ▸ haS
  have hbV : b ∈ D.verts := hD.verts_eq.symm ▸ hbS
  have huV : u ∈ D.verts := hD.verts_eq.symm ▸ huS
  have hPsub : treePathVerts T hT a b ⊆ insert a (insert b {u}) :=
    treePathVerts_subset_of_isSubtreeSet hT hC.isSubtreeSet_insert2
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hv_cases := hPsub hvP
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv_cases
  have hP_eq : treePathVerts T hT a b = {a, u, b} := by
    have hp : (Walk.cons hadj_a (Walk.cons hadj_b.symm Walk.nil) : T.Walk a b).IsPath := by
      rw [Walk.isPath_def]; simp [hab, hua.symm, hub]
    have heq := hT.uniquePath_eq_of_isPath hp
    ext x; rw [mem_treePathVerts_iff hT, ← heq]; simp [or_comm, or_left_comm]
  set rA := dtSlot D w K Δ hK a
  set rB := dtSlot D w K Δ hK b
  set rU := dtSlot D w K Δ hK u
  have hwa : rA.1 * Δ + w a ≤ W := dtSlot_mul_add_weight_le hnd hK hΔ hW hcost haV
  have hwb : rB.1 * Δ + w b ≤ W := dtSlot_mul_add_weight_le hnd hK hΔ hW hcost hbV
  have hwu : rU.1 * Δ + w u ≤ W := dtSlot_mul_add_weight_le hnd hK hΔ hW hcost huV
  let zS : Fin K → Fin (2 * Δ) := fun _ ↦ ⟨0, by omega⟩
  let zB : Fin K → Fin (W + 1) := fun _ ↦ ⟨0, Nat.zero_lt_succ W⟩
  -- Construct `IsCluster1 T S b {u}` and `IsCluster1 T S a {u}`? Note `u` has 2 neighbors in `S`
  -- (`a` and `b`), so we directly call `dpLeaf1M` without needing `IsCluster1`!
  have hleaf1_any : ∀ x : V, x ∈ S → T.Adj x u →
      ∃ π p, (dpLeaf1M w K W Δ hΔ u x).ret π = some p ∧ Profile1Matches D w hK {u} x π := by
    intro x hxS hadj_xu
    have hxV : x ∈ D.verts := hD.verts_eq.symm ▸ hxS
    set rX := dtSlot D w K Δ hK x
    have hwx : rX.1 * Δ + w x ≤ W := dtSlot_mul_add_weight_le hnd hK hΔ hW hcost hxV
    by_cases hux : u ∈ D.strictAncestors x
    · set isBig : Bool := decide (Δ ≤ w u)
      let fS : Fin K → ℕ := fun r ↦ if !isBig && r = rU then w u else 0
      let fB : Fin K → ℕ := fun r ↦ if isBig && r = rU then w u else 0
      have hord : if isBig then rU.1 < rX.1 else rU.1 ≤ rX.1 := by
        by_cases hb' : Δ ≤ w u
        · simp only [isBig, decide_eq_true hb', ↓reduceIte]
          exact dtSlot_lt_of_mem_big hnd hK hΔ hW hcost hxV hux hb'
        · simp only [isBig, decide_eq_false hb']
          exact dtSlot_le_of_mem hnd hK hΔ hW hcost hxV hux
      have hfS_lt : ∀ r : Fin K, fS r < 2 * Δ := fun r ↦ by
        dsimp only [fS]
        by_cases hb' : Δ ≤ w u
        · simp [isBig, hb']; omega
        · simp only [isBig, decide_eq_false hb', Bool.not_false, Bool.true_and, decide_eq_true_eq]
          split_ifs <;> omega
      have hfB_le : ∀ r : Fin K, fB r ≤ W := fun r ↦ by dsimp only [fB]; split_ifs <;> omega
      let π : Profile1 K W Δ := ⟨rX, mkSmallVec fS hfS_lt, mkBigVec fB hfB_le⟩
      have hc : (if isBig then rU.1 < rX.1 else rU.1 ≤ rX.1) ∧
          rU.1 * Δ + w u ≤ W ∧ rX.1 * Δ + w x ≤ W ∧
          (∀ r : Fin K, fS r < 2 * Δ) ∧ (∀ r : Fin K, fB r ≤ W) :=
        ⟨hord, hwu, hwx, hfS_lt, hfB_le⟩
      have ⟨p2, hp2⟩ : ∃ p2, (dpLeaf1M w K W Δ hΔ u x).ret π = some p2 := by
        rw [dpLeaf1M_eq]
        simp only [TimeM.ret_bind]
        refine tabulateAllM_complete_init_exists _ _ _ ?_
        exact tabulateAllM_complete _ _ _ (x := (rX, rU, isBig))
          (by dsimp only; rw [dite_eq_left_of_eq_true (eq_true hc)])
      have hinter : ({u} : Finset V) ∩ D.strictAncestors x = {u} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hux⟩⟩
      refine ⟨π, p2, hp2, rfl, fun r ↦ ?_, fun r ↦ ?_⟩
      · rw [hinter, dtSmall_singleton]; dsimp only [π]; simp only [mkSmallVec_val, fS]
        by_cases hb' : Δ ≤ w u
        · simp [isBig, hb', not_lt.mpr hb']
        · have hlt : w u < Δ := lt_of_not_ge hb'
          by_cases hr : r = rU
          · subst hr; simp [rU, isBig, hb', hlt]
          · simp [isBig, hb', hr]
      · rw [hinter, dtBig_singleton]; dsimp only [π]; simp only [mkBigVec_val, fB]
        by_cases hb' : Δ ≤ w u
        · by_cases hr : r = rU
          · subst hr; simp [rU, isBig, hb']
          · have hne : dtSlot D w K Δ hK u ≠ r := fun h ↦ hr h.symm
            simp [isBig, hb', hr, hne]
        · simp [isBig, hb']
    · have hxu : x ∈ D.strictAncestors u :=
        (adj_mem_strictAncestors_or hT hS hD hxS huS hadj_xu).resolve_right hux
      have hcost_xu : rX.1 * Δ + w x + w u ≤ W := by
        have h1 : rX.1 * Δ ≤ dtStartTime D w x := dtSlot_mul_le_startTime hnd hK hΔ hW hcost hxV
        have h2 := dtStartTime_add_le_of_mem hnd w hxu
        have h3 := dtStartTime_add_weight_le hnd w huV
        omega
      let π : Profile1 K W Δ := ⟨rX, fun _ ↦ ⟨0, by omega⟩, fun _ ↦ ⟨0, Nat.zero_lt_succ W⟩⟩
      have ⟨p2, hp2⟩ : ∃ p2, (dpLeaf1M w K W Δ hΔ u x).ret π = some p2 := by
        rw [dpLeaf1M_eq]
        simp only [TimeM.ret_bind]
        exact tabulateAllM_complete _ _ _ (x := rX) (by simp only [hcost_xu, ↓reduceIte]; rfl)
      have hinter : ({u} : Finset V) ∩ D.strictAncestors x = ∅ := by
        ext z; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, h⟩; exact hux h
      exact ⟨π, p2, hp2, rfl, fun r ↦ Nat.zero_le _, fun r ↦ by rw [hinter, dtBig_empty]⟩
  rcases hv_cases with rfl | rfl | rfl
  · -- `vF = a` (`.beforeA`)
    obtain ⟨πB, pB, hpB, hMB⟩ := hleaf1_any b hbS hadj_b
    obtain ⟨hrB_eq, hBs, hBb⟩ := hMB
    have hau : vF ∈ D.strictAncestors u :=
      hvall u (by rw [hP_eq]; simp) hua
    have hab_anc : vF ∈ D.strictAncestors b :=
      hvall b (right_mem_treePathVerts hT vF b) hab.symm
    have hle_AB : rA.1 ≤ πB.rA.1 := by
      rw [hrB_eq]; exact dtSlot_le_of_mem hnd hK hΔ hW hcost hbV hab_anc
    have hwa_le : w vF ≤ W := by omega
    have hle_AU : rA.1 ≤ rU.1 := dtSlot_le_of_mem hnd hK hΔ hW hcost huV hau
    have hlt_AU_big : Δ ≤ w vF → rA.1 < rU.1 := fun hb' ↦
      dtSlot_lt_of_mem_big hnd hK hΔ hW hcost huV hau hb'
    have hzero_lt : ∀ r : Fin K, r.1 < rA.1 → (πB.s r).1 = 0 ∧ (πB.b r).1 = 0 := by
      intro r hr
      have hne : dtSlot D w K Δ hK u ≠ r := fun h ↦ by
        change rU = r at h; rw [h] at hle_AU; omega
      have hs0 : dtSmall D w K Δ hK ({u} ∩ D.strictAncestors b) r = 0 := by
        have hsub : {u} ∩ D.strictAncestors b ⊆ {u} := Finset.inter_subset_left
        have := dtSmall_mono D w K Δ hK hsub r
        rw [dtSmall_singleton] at this; simp [hne] at this; omega
      have hb0 : dtBig D w K Δ hK ({u} ∩ D.strictAncestors b) r = 0 := by
        have hsub : {u} ∩ D.strictAncestors b ⊆ {u} := Finset.inter_subset_left
        have := dtBig_mono D w K Δ hK hsub r
        rw [dtBig_singleton] at this; simp [hne] at this; omega
      exact ⟨by have := hBs r; omega, by rw [hBb r, hb0]⟩
    have hzero_big : Δ ≤ w vF → (πB.s rA).1 = 0 ∧ (πB.b rA).1 = 0 := by
      intro hb'
      have hne : dtSlot D w K Δ hK u ≠ rA := fun h ↦ by
        change rU = rA at h; have := hlt_AU_big hb'; rw [h] at this; omega
      have hs0 : dtSmall D w K Δ hK ({u} ∩ D.strictAncestors b) rA = 0 := by
        have hsub : {u} ∩ D.strictAncestors b ⊆ {u} := Finset.inter_subset_left
        have := dtSmall_mono D w K Δ hK hsub rA
        rw [dtSmall_singleton] at this; simp [hne] at this; omega
      have hb0 : dtBig D w K Δ hK ({u} ∩ D.strictAncestors b) rA = 0 := by
        have hsub : {u} ∩ D.strictAncestors b ⊆ {u} := Finset.inter_subset_left
        have := dtBig_mono D w K Δ hK hsub rA
        rw [dtBig_singleton] at this; simp [hne] at this; omega
      exact ⟨by have := hBs rA; omega, by rw [hBb rA, hb0]⟩
    let π : Profile2 K W Δ := ⟨.beforeA, rA, πB.rA, rA, ⟨w vF, Nat.lt_succ_of_le hwa_le⟩,
      zS, zB, zS, zB, πB.s, πB.b⟩
    have hc : rA.1 ≤ πB.rA.1 ∧ w vF ≤ W ∧ rA.1 * Δ + w vF ≤ W ∧
        (∀ r : Fin K, r.1 < rA.1 → (πB.s r).1 = 0 ∧ (πB.b r).1 = 0) ∧
        (Δ ≤ w vF → (πB.s rA).1 = 0 ∧ (πB.b rA).1 = 0) :=
      ⟨hle_AB, hwa_le, hwa, hzero_lt, hzero_big⟩
    have ⟨p2, hp2⟩ : ∃ p2, (dpLeaf2M w K W Δ hΔ u vF b).ret π = some p2 := by
      rw [dpLeaf2M_eq]
      simp only [TimeM.ret_bind]
      refine tabulateAllM_complete_init_exists _ _ _ ?_
      exact tabulateAllM_complete _ _ _ (x := (rA, πB))
        (by dsimp only; rw [hpB]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hc)])
    have hu_not_a : u ∉ D.strictAncestors vF := SearchTree.strictAncestors_asymm hnd hau
    have hCa : ({u} : Finset V) ∩ D.strictAncestors vF = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, h⟩; exact hu_not_a h
    have her : ({u} : Finset V).erase vF = {u} := Finset.erase_eq_of_notMem (by simp [hua.symm])
    have hsdiff : ({u} : Finset V) ∩ (D.strictAncestors b \ D.strictAncestors vF) =
        {u} ∩ D.strictAncestors b := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_sdiff]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h1 ▸ hu_not_a⟩⟩
    refine ⟨π, p2, hp2, by simp [π], rfl, hrB_eq, rfl, rfl,
      fun r ↦ Nat.zero_le _, fun r ↦ by rw [hCa, dtBig_empty],
      fun r ↦ Nat.zero_le _, fun r ↦ by rw [her]; simp [π, zB, dtBig_empty],
      fun r ↦ by rw [her]; simpa [π, zS] using hBs r,
      fun r ↦ by rw [her, hsdiff]; exact hBb r,
      fun _ _ ↦ ⟨rfl, rfl⟩,
      fun r hr ↦ ⟨rfl, rfl, (hzero_lt r hr).1, (hzero_lt r hr).2⟩,
      fun hb' ↦ ⟨rfl, rfl, rfl, (hzero_big hb').1, (hzero_big hb').2⟩⟩
  · -- `vF = b` (`.beforeB`)
    obtain ⟨πA, pA, hpA, hMA⟩ := hleaf1_any a haS hadj_a
    obtain ⟨hrA_eq, hAs, hAb⟩ := hMA
    have hbu : vF ∈ D.strictAncestors u :=
      hvall u (by rw [hP_eq]; simp) hub
    have hba_anc : vF ∈ D.strictAncestors a :=
      hvall a (left_mem_treePathVerts hT a vF) hab
    have hle_BA : rB.1 ≤ πA.rA.1 := by
      rw [hrA_eq]; exact dtSlot_le_of_mem hnd hK hΔ hW hcost haV hba_anc
    have hwb_le : w vF ≤ W := by omega
    have hle_BU : rB.1 ≤ rU.1 := dtSlot_le_of_mem hnd hK hΔ hW hcost huV hbu
    have hlt_BU_big : Δ ≤ w vF → rB.1 < rU.1 := fun hb' ↦
      dtSlot_lt_of_mem_big hnd hK hΔ hW hcost huV hbu hb'
    have hzero_lt : ∀ r : Fin K, r.1 < rB.1 → (πA.s r).1 = 0 ∧ (πA.b r).1 = 0 := by
      intro r hr
      have hne : dtSlot D w K Δ hK u ≠ r := fun h ↦ by
        change rU = r at h; rw [h] at hle_BU; omega
      have hs0 : dtSmall D w K Δ hK ({u} ∩ D.strictAncestors a) r = 0 := by
        have hsub : {u} ∩ D.strictAncestors a ⊆ {u} := Finset.inter_subset_left
        have := dtSmall_mono D w K Δ hK hsub r
        rw [dtSmall_singleton] at this; simp [hne] at this; omega
      have hb0 : dtBig D w K Δ hK ({u} ∩ D.strictAncestors a) r = 0 := by
        have hsub : {u} ∩ D.strictAncestors a ⊆ {u} := Finset.inter_subset_left
        have := dtBig_mono D w K Δ hK hsub r
        rw [dtBig_singleton] at this; simp [hne] at this; omega
      exact ⟨by have := hAs r; omega, by rw [hAb r, hb0]⟩
    have hzero_big : Δ ≤ w vF → (πA.s rB).1 = 0 ∧ (πA.b rB).1 = 0 := by
      intro hb'
      have hne : dtSlot D w K Δ hK u ≠ rB := fun h ↦ by
        change rU = rB at h; have := hlt_BU_big hb'; rw [h] at this; omega
      have hs0 : dtSmall D w K Δ hK ({u} ∩ D.strictAncestors a) rB = 0 := by
        have hsub : {u} ∩ D.strictAncestors a ⊆ {u} := Finset.inter_subset_left
        have := dtSmall_mono D w K Δ hK hsub rB
        rw [dtSmall_singleton] at this; simp [hne] at this; omega
      have hb0 : dtBig D w K Δ hK ({u} ∩ D.strictAncestors a) rB = 0 := by
        have hsub : {u} ∩ D.strictAncestors a ⊆ {u} := Finset.inter_subset_left
        have := dtBig_mono D w K Δ hK hsub rB
        rw [dtBig_singleton] at this; simp [hne] at this; omega
      exact ⟨by have := hAs rB; omega, by rw [hAb rB, hb0]⟩
    let π : Profile2 K W Δ := ⟨.beforeB, πA.rA, rB, rB, ⟨w vF, Nat.lt_succ_of_le hwb_le⟩,
      zS, zB, πA.s, πA.b, zS, zB⟩
    have hc : rB.1 ≤ πA.rA.1 ∧ w vF ≤ W ∧ rB.1 * Δ + w vF ≤ W ∧
        (∀ r : Fin K, r.1 < rB.1 → (πA.s r).1 = 0 ∧ (πA.b r).1 = 0) ∧
        (Δ ≤ w vF → (πA.s rB).1 = 0 ∧ (πA.b rB).1 = 0) :=
      ⟨hle_BA, hwb_le, hwb, hzero_lt, hzero_big⟩
    have ⟨p2, hp2⟩ : ∃ p2, (dpLeaf2M w K W Δ hΔ u a vF).ret π = some p2 := by
      rw [dpLeaf2M_eq]
      simp only [TimeM.ret_bind]
      exact tabulateAllM_complete _ _ _ (x := (rB, πA))
        (by dsimp only; rw [hpA]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hc)])
    have hu_not_b : u ∉ D.strictAncestors vF := SearchTree.strictAncestors_asymm hnd hbu
    have hCb : ({u} : Finset V) ∩ D.strictAncestors vF = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, h⟩; exact hu_not_b h
    have her : ({u} : Finset V).erase vF = {u} := Finset.erase_eq_of_notMem (by simp [hub.symm])
    have hsdiff : ({u} : Finset V) ∩ (D.strictAncestors a \ D.strictAncestors vF) =
        {u} ∩ D.strictAncestors a := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_sdiff]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h1 ▸ hu_not_b⟩⟩
    refine ⟨π, p2, hp2, by simp [π, hab.symm], hrA_eq, rfl, rfl, rfl,
      fun r ↦ Nat.zero_le _, fun r ↦ by rw [hCb, dtBig_empty],
      fun r ↦ by rw [her]; simpa [π, zS] using hAs r,
      fun r ↦ by rw [her, hsdiff]; exact hAb r,
      fun r ↦ Nat.zero_le _, fun r ↦ by rw [her]; simp [π, zB, dtBig_empty],
      fun _ _ ↦ ⟨rfl, rfl⟩,
      fun r hr ↦ ⟨(hzero_lt r hr).1, (hzero_lt r hr).2, rfl, rfl⟩,
      fun hb' ↦ ⟨rfl, (hzero_big hb').1, (hzero_big hb').2, rfl, rfl⟩⟩
  · -- `vF = u` (`.splitInC`)
    have hua_anc : vF ∈ D.strictAncestors a :=
      hvall a (left_mem_treePathVerts hT a b) hua.symm
    have hub_anc : vF ∈ D.strictAncestors b :=
      hvall b (right_mem_treePathVerts hT a b) hub.symm
    have hrUA : rU.1 ≤ rA.1 := dtSlot_le_of_mem hnd hK hΔ hW hcost haV hua_anc
    have hrUB : rU.1 ≤ rB.1 := dtSlot_le_of_mem hnd hK hΔ hW hcost hbV hub_anc
    have hwu_le : w vF ≤ W := by omega
    let π : Profile2 K W Δ := ⟨.splitInC, rA, rB, rU, ⟨w vF, Nat.lt_succ_of_le hwu_le⟩,
      zS, zB, zS, zB, zS, zB⟩
    have hc : rU.1 ≤ rA.1 ∧ rU.1 ≤ rB.1 ∧ w vF ≤ W ∧
        rU.1 * Δ + w vF ≤ W ∧ rA.1 * Δ + w a ≤ W ∧ rB.1 * Δ + w b ≤ W :=
      ⟨hrUA, hrUB, hwu_le, hwu, hwa, hwb⟩
    have ⟨p2, hp2⟩ : ∃ p2, (dpLeaf2M w K W Δ hΔ vF a b).ret π = some p2 := by
      rw [dpLeaf2M_eq]
      simp only [TimeM.ret_bind]
      refine tabulateAllM_complete_init_exists _ _ _ ?_
      refine tabulateAllM_complete_init_exists _ _ _ ?_
      exact tabulateAllM_complete _ _ _ (x := (rA, rB, rU))
        (by dsimp only; rw [dite_eq_left_of_eq_true (eq_true hc)])
    have hself : ({vF} : Finset V) ∩ D.strictAncestors vF = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, h⟩; exact SearchTree.not_mem_strictAncestors_self hnd x h
    refine ⟨π, p2, hp2, by simp [π, hua, hub], rfl, rfl, rfl, rfl,
      fun r ↦ Nat.zero_le _, fun r ↦ by rw [hself, dtBig_empty],
      fun r ↦ Nat.zero_le _, fun r ↦ by simp [π, zB, dtBig_empty],
      fun r ↦ Nat.zero_le _, fun r ↦ by simp [π, zB, dtBig_empty],
      fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Step completeness for `candMerge1`. -/
theorem candMerge1_complete [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    {w : V → ℕ} (hw : ∀ v, 1 ≤ w v) {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ)
    (hcost : D.natCost w ≤ W) {C₁ C₂ : Finset V} (hdisj : Disjoint C₁ C₂) {a : V}
    {t₁ t₂ : DPTable1 V K W Δ} {π₁ π₂ : Profile1 K W Δ} {p₁ p₂ : Plan1 V K}
    (ht₁ : t₁ π₁ = some p₁) (ht₂ : t₂ π₂ = some p₂)
    (hM₁ : Profile1Matches D w hK C₁ a π₁) (hM₂ : Profile1Matches D w hK C₂ a π₂) :
    ∃ π p, candMerge1 t₁ t₂ (π₁, π₂) = some (π, p) ∧ Profile1Matches D w hK (C₁ ∪ C₂) a π := by
  obtain ⟨hr1, hs1, hb1⟩ := hM₁
  obtain ⟨hr2, hs2, hb2⟩ := hM₂
  have hd_anc : Disjoint (C₁ ∩ D.strictAncestors a) (C₂ ∩ D.strictAncestors a) :=
    Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj
  have hun : (C₁ ∪ C₂) ∩ D.strictAncestors a =
      (C₁ ∩ D.strictAncestors a) ∪ (C₂ ∩ D.strictAncestors a) :=
    Finset.union_inter_distrib_right _ _ _
  have hrEq : π₁.rA = π₂.rA := hr1.trans hr2.symm
  have hbig_disj : ∀ r : Fin K, (π₁.b r).1 = 0 ∨ (π₂.b r).1 = 0 := fun r ↦ by
    rw [hb1 r, hb2 r]
    exact dtBig_disjoint_zero hnd hK hΔ hW hcost Finset.inter_subset_right
      Finset.inter_subset_right hd_anc r
  have hfS_le : ∀ r : Fin K, (π₁.s r).1 + (π₂.s r).1 ≤
      dtSmall D w K Δ hK ((C₁ ∪ C₂) ∩ D.strictAncestors a) r := fun r ↦ by
    rw [hun, dtSmall_union D w K Δ hK hd_anc r]
    exact Nat.add_le_add (hs1 r) (hs2 r)
  have hfB_eq : ∀ r : Fin K, (π₁.b r).1 + (π₂.b r).1 =
      dtBig D w K Δ hK ((C₁ ∪ C₂) ∩ D.strictAncestors a) r := fun r ↦ by
    rw [hun, dtBig_union D w K Δ hK hd_anc r, hb1 r, hb2 r]
  have hfS_lt : ∀ r : Fin K, (π₁.s r).1 + (π₂.s r).1 < 2 * Δ := fun r ↦
    lt_of_le_of_lt (hfS_le r) (dtSmall_lt_two_mul hnd hw hK hΔ hW hcost Finset.inter_subset_right r)
  have hfB_le : ∀ r : Fin K, (π₁.b r).1 + (π₂.b r).1 ≤ W := fun r ↦ by
    rw [hfB_eq r]
    exact dtBig_le_W hnd hK hΔ hW hcost Finset.inter_subset_right r
  have hc : π₁.rA = π₂.rA ∧ (∀ r : Fin K, (π₁.b r).1 = 0 ∨ (π₂.b r).1 = 0) ∧
      (∀ r : Fin K, (π₁.s r).1 + (π₂.s r).1 < 2 * Δ) ∧
      (∀ r : Fin K, (π₁.b r).1 + (π₂.b r).1 ≤ W) := ⟨hrEq, hbig_disj, hfS_lt, hfB_le⟩
  refine ⟨⟨π₁.rA, mkSmallVec _ hfS_lt, mkBigVec _ hfB_le⟩, Plan1.merge p₁ p₂, ?_,
    hr1, hfS_le, hfB_eq⟩
  rw [candMerge1_apply]
  dsimp only
  rw [ht₁, ht₂]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hc)]

end StepCompleteness

end Papers.arxiv_2504_17887
