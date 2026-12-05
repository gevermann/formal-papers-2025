module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Marc van Kreveld,
   Wouter Meulemans, Arjen Simons, "Minimizing Vertical Length in Linked Bar Charts",
   arXiv:2511.16812, https://arxiv.org/abs/2511.16812. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16812.ThreePartitionBase

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Strong NP-Hardness of Strict 3-Partition (Correctness and Main Theorem)

Completes the strong NP-hardness proof of **Strict 3-Partition** (`ThreePartitionStrict`) under
the unary list encoding `encList encUnary`, proving exact equivalence of `threeDMToThreePartition`
from `ThreePartitionBase.lean` and composing with `threeDM_npHard` from `ThreeDMHard.lean`.

## Main results

* `threeDMToThreePartition_mem_iff`: exact yes/no equivalence.
* `polyTimeReducible_threeDM_threePartitionStrict`: unary polytime reduction.
* `threePartitionStrict_npHard`: `Cslib.Complexity.NPHard (encList encUnary) ThreePartitionStrict`.
-/

public section

namespace Papers.arxiv_2511_16812

open Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Forward Direction: `ThreeDM` → `ThreePartitionStrict` -/

private lemma threePartition_of_threeDM {inst : ThreeDMInstance} (h : inst ∈ ThreeDM) :
    threeDMToThreePartition inst ∈ ThreePartitionStrict := by
  rcases inst with ⟨q, M⟩
  obtain ⟨hlt, sel, hsel_mem, hX, hY, hZ⟩ := h
  dsimp only at hlt hsel_mem hX hY hZ
  have hvalid : threeDMValidCheck ⟨q, M⟩ = true := by
    rw [threeDMValidCheck_iff]
    dsimp only
    refine ⟨hlt, fun i hi => ?_, fun j hj => ?_, fun k hk => ?_⟩
    · obtain ⟨t, ht_sel, rfl⟩ := List.mem_map.1 (hX.symm.subset (List.mem_range.2 hi))
      exact List.countP_pos_iff.2 ⟨t, hsel_mem t ht_sel, by simp⟩
    · obtain ⟨t, ht_sel, rfl⟩ := List.mem_map.1 (hY.symm.subset (List.mem_range.2 hj))
      exact List.countP_pos_iff.2 ⟨t, hsel_mem t ht_sel, by simp⟩
    · obtain ⟨t, ht_sel, rfl⟩ := List.mem_map.1 (hZ.symm.subset (List.mem_range.2 hk))
      exact List.countP_pos_iff.2 ⟨t, hsel_mem t ht_sel, by simp⟩
  by_cases hq0 : q = 0
  · have heq : threeDMToThreePartition ⟨q, M⟩ = [10, 10, 10] :=
      threeDMToThreePartition_of_zero hvalid hq0
    rw [heq]
    refine ⟨1, 30, by omega, rfl, rfl, fun s hs => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> omega,
      [[10, 10, 10]], by simp, fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        subst hg; simp⟩
  have hq_pos : 1 ≤ q := by omega
  obtain ⟨hm_pos, hlen, hsum, hbounds⟩ := threeDMToThreePartition_props hvalid hq_pos
  dsimp only at hm_pos hlen hsum hbounds
  refine ⟨2 * M.length, tgt3P q, by omega, hlen, hsum, hbounds, ?_⟩
  have hsel_nd : sel.Nodup := by
    have hXnd : (sel.map Prod.fst).Nodup := hX.nodup_iff.2 List.nodup_range
    clear hX hY hZ hbounds hsum hlen
    induction sel with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.nodup_cons] at hXnd ⊢
      exact ⟨fun hm => hXnd.1 (List.mem_map.2 ⟨a, hm, rfl⟩), ih (fun t ht => hsel_mem t
        (List.mem_cons_of_mem a ht)) hXnd.2⟩
  have hsub : ∀ t : ℕ × ℕ × ℕ, sel.count t ≤ M.count t := fun t => by
    by_cases ht : t ∈ sel
    · rw [List.Nodup.count hsel_nd, ite_eq_left ht]
      exact List.count_pos_iff.2 (hsel_mem t ht)
    · rw [List.count_eq_zero.2 ht]; exact Nat.zero_le _
  obtain ⟨rest, hM_perm⟩ : ∃ rest : List (ℕ × ℕ × ℕ), (sel ++ rest).Perm M := by
    refine ⟨M.diff sel, ?_⟩
    rw [List.perm_iff_count]
    intro t
    rw [List.count_append, List.count_diff]
    have := hsub t; omega
  let groups : List (List ℕ) :=
    (sel.map fun t => [elemWD q t.2.1 t.2.2, elemH q t.1 t.2.1 t.2.2, elemPD q t.1]) ++
    (sel.map fun t => [elemWA q t.2.1 t.2.2, elemYA q t.2.1, elemZA q t.2.2]) ++
    (rest.map fun t => [elemWA q t.2.1 t.2.2, elemH q t.1 t.2.1 t.2.2, elemPA q t.1]) ++
    (rest.map fun t => [elemWD q t.2.1 t.2.2, elemYD q t.2.1, elemZD q t.2.2])
  refine ⟨groups, ?_, ?_⟩
  · rw [threeDMToThreePartition_eq hvalid hq_pos]
    have hflat3 : ∀ (L : List (ℕ × ℕ × ℕ)) (f g h : ℕ × ℕ × ℕ → ℕ),
        (L.map fun a => [f a, g a, h a]).flatten.Perm (L.map f ++ L.map g ++ L.map h) := by
      intro L f g h
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append]
        refine (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ih))).trans ?_
        rw [List.perm_iff_count]
        intro e; simp [List.count_cons, List.count_append]; omega
    have hG_perm : groups.flatten.Perm
        (((sel ++ rest).map fun t => elemWA q t.2.1 t.2.2) ++
         ((sel ++ rest).map fun t => elemWD q t.2.1 t.2.2) ++
         ((sel ++ rest).map fun t => elemH q t.1 t.2.1 t.2.2) ++
         (sel.map fun t => elemPD q t.1) ++ (rest.map fun t => elemPA q t.1) ++
         (sel.map fun t => elemYA q t.2.1) ++ (rest.map fun t => elemYD q t.2.1) ++
         (sel.map fun t => elemZA q t.2.2) ++ (rest.map fun t => elemZD q t.2.2)) := by
      have h1 := hflat3 sel (fun t => elemWD q t.2.1 t.2.2) (fun t => elemH q t.1 t.2.1 t.2.2)
        (fun t => elemPD q t.1)
      have h2 := hflat3 sel (fun t => elemWA q t.2.1 t.2.2) (fun t => elemYA q t.2.1)
        (fun t => elemZA q t.2.2)
      have h3 := hflat3 rest (fun t => elemWA q t.2.1 t.2.2) (fun t => elemH q t.1 t.2.1 t.2.2)
        (fun t => elemPA q t.1)
      have h4 := hflat3 rest (fun t => elemWD q t.2.1 t.2.2) (fun t => elemYD q t.2.1)
        (fun t => elemZD q t.2.2)
      have hgflat : groups.flatten =
          (sel.map fun t =>
            [elemWD q t.2.1 t.2.2, elemH q t.1 t.2.1 t.2.2, elemPD q t.1]).flatten ++
          (sel.map fun t => [elemWA q t.2.1 t.2.2, elemYA q t.2.1, elemZA q t.2.2]).flatten ++
          (rest.map fun t =>
            [elemWA q t.2.1 t.2.2, elemH q t.1 t.2.1 t.2.2, elemPA q t.1]).flatten ++
          (rest.map fun t => [elemWD q t.2.1 t.2.2, elemYD q t.2.1, elemZD q t.2.2]).flatten := by
        simp [groups]
      rw [hgflat]
      refine (((h1.append h2).append h3).append h4).trans ?_
      rw [List.perm_iff_count]
      intro e; simp [List.count_append]; omega
    refine hG_perm.trans ?_
    have hperm_WA := hM_perm.map fun t => elemWA q t.2.1 t.2.2
    have hperm_WD := hM_perm.map fun t => elemWD q t.2.1 t.2.2
    have hperm_H := hM_perm.map fun t => elemH q t.1 t.2.1 t.2.2
    have hperm_PD :
        (sel.map fun t => elemPD q t.1).Perm ((List.range q).map fun i => elemPD q i) := by
      simpa only [List.map_map, Function.comp_def] using hX.map (elemPD q)
    have hperm_YA :
        (sel.map fun t => elemYA q t.2.1).Perm ((List.range q).map fun j => elemYA q j) := by
      simpa only [List.map_map, Function.comp_def] using hY.map (elemYA q)
    have hperm_ZA :
        (sel.map fun t => elemZA q t.2.2).Perm ((List.range q).map fun k => elemZA q k) := by
      simpa only [List.map_map, Function.comp_def] using hZ.map (elemZA q)
    have hperm_rest : ∀ (coord : ℕ × ℕ × ℕ → ℕ) (val : ℕ → ℕ),
        (∀ t ∈ M, coord t < q) →
        (sel.map coord).Perm (List.range q) →
        (∀ i < q, ∀ j < q, val i = val j → i = j) →
        (rest.map fun t => val (coord t)).Perm
          ((List.range q).flatMap fun i =>
            List.replicate ((M.countP fun t => coord t == i) - 1) (val i)) := by
      intro coord val hcoord hselC hinj
      rw [List.perm_iff_count]
      intro e
      rw [count_replicate_flatMap (fun i => (M.countP fun t => coord t == i) - 1) val hinj e]
      by_cases hex : ∃ i < q, val i = e
      · rw [dite_eq_left hex]
        set i := hex.choose
        obtain ⟨hi, hvi⟩ := hex.choose_spec
        have hcnt_rest : (rest.map fun t => val (coord t)).count e =
            rest.countP (fun t => coord t == i) := by
          have h1 : (rest.map fun t => val (coord t)).count e =
              rest.countP (fun t => val (coord t) == e) := by
            rw [List.count_eq_countP, List.countP_map]; rfl
          rw [h1]
          refine List.countP_congr fun t ht => ?_
          have htM : t ∈ M := hM_perm.subset (List.mem_append_right _ ht)
          simp only [beq_iff_eq]
          exact ⟨fun hv => hinj _ (hcoord t htM) i hi (hv.trans hvi.symm), fun hc => hc ▸ hvi⟩
        have hcnt_M : M.countP (fun t => coord t == i) =
            sel.countP (fun t => coord t == i) + rest.countP (fun t => coord t == i) := by
          rw [← hM_perm.countP_eq, List.countP_append]
        have hcnt_sel : sel.countP (fun t => coord t == i) = 1 := by
          have h1 : sel.countP (fun t => coord t == i) = (sel.map coord).count i := by
            rw [List.count_eq_countP, List.countP_map]; rfl
          rw [h1, hselC.count_eq, List.Nodup.count List.nodup_range,
            ite_eq_left (List.mem_range.2 hi)]
        rw [hcnt_rest, hcnt_M, hcnt_sel]; omega
      · rw [dite_eq_right hex]
        refine List.count_eq_zero.2 fun hmem => ?_
        obtain ⟨t, ht, hve⟩ := List.mem_map.1 hmem
        exact hex ⟨coord t, hcoord t (hM_perm.subset (List.mem_append_right _ ht)), hve⟩
    have hperm_PA := hperm_rest Prod.fst (elemPA q) (fun t ht => (hlt t ht).1) hX
      fun i hi j hj heq => by
        have h := congrArg (unpack3 q) heq
        rw [(unpack_elemPA hi).2.2.2.1, (unpack_elemPA hj).2.2.2.1] at h; exact h
    have hperm_YD := hperm_rest (fun t => t.2.1) (elemYD q) (fun t ht => (hlt t ht).2.1) hY
      fun i hi j hj heq => by
        have h := congrArg (unpack2 q) heq
        rw [(unpack_elemYD hi).2.2.1, (unpack_elemYD hj).2.2.1] at h; exact h
    have hperm_ZD := hperm_rest (fun t => t.2.2) (elemZD q) (fun t ht => (hlt t ht).2.2) hZ
      fun i hi j hj heq => by
        have h := congrArg (unpack1 q) heq
        rw [(unpack_elemZD hi).2.1, (unpack_elemZD hj).2.1] at h; exact h
    exact (((((((hperm_WA.append hperm_WD).append hperm_H).append hperm_PD).append
      hperm_PA).append hperm_YA).append hperm_YD).append hperm_ZA).append hperm_ZD
  · intro g hg
    simp only [groups, List.mem_append, List.mem_map] at hg
    rcases hg with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · have hlt_t := hlt t (hsel_mem t ht)
      refine ⟨rfl, ?_⟩
      simp only [List.sum_cons, List.sum_nil, add_zero]
      exact elemWD_add_elemH_add_elemPD hlt_t.1 hlt_t.2.1 hlt_t.2.2
    · have hlt_t := hlt t (hsel_mem t ht)
      refine ⟨rfl, ?_⟩
      simp only [List.sum_cons, List.sum_nil, add_zero]
      exact elemWA_add_elemYA_add_elemZA hlt_t.2.1 hlt_t.2.2
    · have hlt_t := hlt t (hM_perm.subset (List.mem_append_right _ ht))
      refine ⟨rfl, ?_⟩
      simp only [List.sum_cons, List.sum_nil, add_zero]
      exact elemWA_add_elemH_add_elemPA hlt_t.1 hlt_t.2.1 hlt_t.2.2
    · have hlt_t := hlt t (hM_perm.subset (List.mem_append_right _ ht))
      refine ⟨rfl, ?_⟩
      simp only [List.sum_cons, List.sum_nil, add_zero]
      exact elemWD_add_elemYD_add_elemZD hlt_t.2.1 hlt_t.2.2

/-! ### 2. Backward Direction Helpers: Exact Multiplicities in `S` and Triple Classification -/

private lemma count_zero_of_forall_ne {q : ℕ} {L : List ℕ} {e : ℕ}
    (h : ∀ x ∈ L, unpack4 q x ≠ unpack4 q e ∨ unpack0 x ≠ unpack0 e) : L.count e = 0 :=
  List.count_eq_zero.2 fun hm => by rcases h e hm with h4 | h0 <;> exact absurd rfl (by assumption)

private lemma count_elem_in_S {inst : ThreeDMInstance} (hv : threeDMValidCheck inst = true)
    (hq : 1 ≤ inst.size) :
    let q := inst.size
    let M := inst.triples
    let S := threeDMToThreePartition inst
    (∀ i < q, S.count (elemPD q i) = 1) ∧
    (∀ j < q, S.count (elemYA q j) = 1) ∧
    (∀ k < q, S.count (elemZA q k) = 1) ∧
    (∀ y < q, ∀ z < q, S.count (elemWA q y z) = M.countP fun t => t.2.1 == y && t.2.2 == z) ∧
    (∀ y < q, ∀ z < q,
      S.countP (fun e => unpack4 q e == 30 && unpack2 q e == y && unpack1 q e == z) =
        M.countP fun t => t.2.1 == y && t.2.2 == z) := by
  rcases inst with ⟨q, M⟩
  obtain ⟨hlt, _, _, _⟩ := (threeDMValidCheck_iff ⟨q, M⟩).1 hv
  dsimp only at hq hlt ⊢
  set S := threeDMToThreePartition ⟨q, M⟩
  have hS_eq := threeDMToThreePartition_eq hv hq
  dsimp only at hS_eq
  -- Per-sublist `(unpack4, unpack0)` characterization!
  have hM_WA : ∀ x ∈ M.map (fun t => elemWA q t.2.1 t.2.2),
      unpack4 q x = 29 ∧ unpack0 x = 0 := by
    intro x hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx; have := hlt t ht
    exact ⟨(unpack_elemWA this.2.1 this.2.2).2.2.2.2, (unpack_elemWA this.2.1 this.2.2).1⟩
  have hM_WD : ∀ x ∈ M.map (fun t => elemWD q t.2.1 t.2.2),
      unpack4 q x = 29 ∧ unpack0 x = 2 := by
    intro x hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx; have := hlt t ht
    exact ⟨(unpack_elemWD this.2.1 this.2.2).2.2.2.2, (unpack_elemWD this.2.1 this.2.2).1⟩
  have hM_H : ∀ x ∈ M.map (fun t => elemH q t.1 t.2.1 t.2.2),
      unpack4 q x = 30 ∧ unpack0 x = 0 := by
    intro x hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx; have := hlt t ht
    exact ⟨(unpack_elemH this.1 this.2.1 this.2.2).2.2.2.2,
      (unpack_elemH this.1 this.2.1 this.2.2).1⟩
  have hM_PD : ∀ x ∈ (List.range q).map (elemPD q), unpack4 q x = 41 ∧ unpack0 x = 0 := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hi' := List.mem_range.1 hi
    exact ⟨(unpack_elemPD hi').2.2.2.2, (unpack_elemPD hi').1⟩
  have hM_PA : ∀ x ∈ (List.range q).flatMap (fun i =>
      List.replicate ((M.countP fun t => t.1 == i) - 1) (elemPA q i)),
      unpack4 q x = 41 ∧ unpack0 x = 2 := by
    intro x hx; obtain ⟨i, hi, hx'⟩ := List.mem_flatMap.1 hx
    obtain ⟨_, rfl⟩ := List.mem_replicate.1 hx'; have hi' := List.mem_range.1 hi
    exact ⟨(unpack_elemPA hi').2.2.2.2, (unpack_elemPA hi').1⟩
  have hM_YA : ∀ x ∈ (List.range q).map (elemYA q), unpack4 q x = 33 ∧ unpack0 x = 1 := by
    intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have hj' := List.mem_range.1 hj
    exact ⟨(unpack_elemYA hj').2.2.2.2, (unpack_elemYA hj').1⟩
  have hM_YD : ∀ x ∈ (List.range q).flatMap (fun j =>
      List.replicate ((M.countP fun t => t.2.1 == j) - 1) (elemYD q j)),
      unpack4 q x = 33 ∧ unpack0 x = 0 := by
    intro x hx; obtain ⟨j, hj, hx'⟩ := List.mem_flatMap.1 hx
    obtain ⟨_, rfl⟩ := List.mem_replicate.1 hx'; have hj' := List.mem_range.1 hj
    exact ⟨(unpack_elemYD hj').2.2.2.2, (unpack_elemYD hj').1⟩
  have hM_ZA : ∀ x ∈ (List.range q).map (elemZA q), unpack4 q x = 38 ∧ unpack0 x = 1 := by
    intro x hx; obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    have hk' := List.mem_range.1 hk
    exact ⟨(unpack_elemZA hk').2.2.2.2, (unpack_elemZA hk').1⟩
  have hM_ZD : ∀ x ∈ (List.range q).flatMap (fun k =>
      List.replicate ((M.countP fun t => t.2.2 == k) - 1) (elemZD q k)),
      unpack4 q x = 38 ∧ unpack0 x = 0 := by
    intro x hx; obtain ⟨k, hk, hx'⟩ := List.mem_flatMap.1 hx
    obtain ⟨_, rfl⟩ := List.mem_replicate.1 hx'; have hk' := List.mem_range.1 hk
    exact ⟨(unpack_elemZD hk').2.2.2.2, (unpack_elemZD hk').1⟩
  have hzero_by : ∀ {L : List ℕ} {e a b c d : ℕ},
      (∀ x ∈ L, unpack4 q x = a ∧ unpack0 x = b) →
      unpack4 q e = c → unpack0 e = d → (a ≠ c ∨ b ≠ d) → L.count e = 0 := by
    intro L e a b c d hL hc hd hne
    refine count_zero_of_forall_ne (q := q) fun x hx => ?_
    obtain ⟨h4, h0⟩ := hL x hx
    rw [h4, h0, hc, hd]; exact hne
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have ui := unpack_elemPD hi
    dsimp only [S]; rw [hS_eq]; simp only [List.count_append]
    rw [hzero_by hM_WA ui.2.2.2.2 ui.1 (Or.inl (by decide)),
        hzero_by hM_WD ui.2.2.2.2 ui.1 (Or.inl (by decide)),
        hzero_by hM_H ui.2.2.2.2 ui.1 (Or.inl (by decide)),
        hzero_by hM_PA ui.2.2.2.2 ui.1 (Or.inr (by decide)),
        hzero_by hM_YA ui.2.2.2.2 ui.1 (Or.inl (by decide)),
        hzero_by hM_YD ui.2.2.2.2 ui.1 (Or.inl (by decide)),
        hzero_by hM_ZA ui.2.2.2.2 ui.1 (Or.inl (by decide)),
        hzero_by hM_ZD ui.2.2.2.2 ui.1 (Or.inl (by decide))]
    have hnd : ((List.range q).map (elemPD q)).Nodup :=
      List.nodup_range.map_on fun a ha b hb heq => by
        have h := congrArg (unpack3 q) heq
        rw [(unpack_elemPD (List.mem_range.1 ha)).2.2.2.1,
          (unpack_elemPD (List.mem_range.1 hb)).2.2.2.1] at h; exact h
    have h1 : ((List.range q).map fun i => elemPD q i).count (elemPD q i) = 1 := by
      rw [List.Nodup.count hnd, ite_eq_left (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)]
    omega
  · intro j hj
    have uj := unpack_elemYA hj
    dsimp only [S]; rw [hS_eq]; simp only [List.count_append]
    rw [hzero_by hM_WA uj.2.2.2.2 uj.1 (Or.inl (by decide)),
        hzero_by hM_WD uj.2.2.2.2 uj.1 (Or.inl (by decide)),
        hzero_by hM_H uj.2.2.2.2 uj.1 (Or.inl (by decide)),
        hzero_by hM_PD uj.2.2.2.2 uj.1 (Or.inl (by decide)),
        hzero_by hM_PA uj.2.2.2.2 uj.1 (Or.inl (by decide)),
        hzero_by hM_YD uj.2.2.2.2 uj.1 (Or.inr (by decide)),
        hzero_by hM_ZA uj.2.2.2.2 uj.1 (Or.inl (by decide)),
        hzero_by hM_ZD uj.2.2.2.2 uj.1 (Or.inl (by decide))]
    have hnd : ((List.range q).map (elemYA q)).Nodup :=
      List.nodup_range.map_on fun a ha b hb heq => by
        have h := congrArg (unpack2 q) heq
        rw [(unpack_elemYA (List.mem_range.1 ha)).2.2.1,
          (unpack_elemYA (List.mem_range.1 hb)).2.2.1] at h; exact h
    have h1 : ((List.range q).map fun j => elemYA q j).count (elemYA q j) = 1 := by
      rw [List.Nodup.count hnd, ite_eq_left (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)]
    omega
  · intro k hk
    have uk := unpack_elemZA hk
    dsimp only [S]; rw [hS_eq]; simp only [List.count_append]
    rw [hzero_by hM_WA uk.2.2.2.2 uk.1 (Or.inl (by decide)),
        hzero_by hM_WD uk.2.2.2.2 uk.1 (Or.inl (by decide)),
        hzero_by hM_H uk.2.2.2.2 uk.1 (Or.inl (by decide)),
        hzero_by hM_PD uk.2.2.2.2 uk.1 (Or.inl (by decide)),
        hzero_by hM_PA uk.2.2.2.2 uk.1 (Or.inl (by decide)),
        hzero_by hM_YA uk.2.2.2.2 uk.1 (Or.inl (by decide)),
        hzero_by hM_YD uk.2.2.2.2 uk.1 (Or.inl (by decide)),
        hzero_by hM_ZD uk.2.2.2.2 uk.1 (Or.inr (by decide))]
    have hnd : ((List.range q).map (elemZA q)).Nodup :=
      List.nodup_range.map_on fun a ha b hb heq => by
        have h := congrArg (unpack1 q) heq
        rw [(unpack_elemZA (List.mem_range.1 ha)).2.1,
          (unpack_elemZA (List.mem_range.1 hb)).2.1] at h; exact h
    have h1 : ((List.range q).map fun k => elemZA q k).count (elemZA q k) = 1 := by
      rw [List.Nodup.count hnd, ite_eq_left (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)]
    omega
  · intro y hy z hz
    have uw := unpack_elemWA hy hz
    dsimp only [S]; rw [hS_eq]; simp only [List.count_append]
    rw [hzero_by hM_WD uw.2.2.2.2 uw.1 (Or.inr (by decide)),
        hzero_by hM_H uw.2.2.2.2 uw.1 (Or.inl (by decide)),
        hzero_by hM_PD uw.2.2.2.2 uw.1 (Or.inl (by decide)),
        hzero_by hM_PA uw.2.2.2.2 uw.1 (Or.inl (by decide)),
        hzero_by hM_YA uw.2.2.2.2 uw.1 (Or.inl (by decide)),
        hzero_by hM_YD uw.2.2.2.2 uw.1 (Or.inl (by decide)),
        hzero_by hM_ZA uw.2.2.2.2 uw.1 (Or.inl (by decide)),
        hzero_by hM_ZD uw.2.2.2.2 uw.1 (Or.inl (by decide))]
    have h1 : (M.map fun t => elemWA q t.2.1 t.2.2).count (elemWA q y z) =
        M.countP (fun t => t.2.1 == y && t.2.2 == z) := by
      rw [List.count_eq_countP, List.countP_map]
      refine List.countP_congr fun t ht => ?_
      have ht' := hlt t ht
      have ut := unpack_elemWA ht'.2.1 ht'.2.2
      simp only [Function.comp_def, Bool.and_eq_true, beq_iff_eq]
      constructor
      · intro heq
        have e2 : q - t.2.1 = q - y := ut.2.2.1.symm.trans (by rw [heq]; exact uw.2.2.1)
        have e1 : q - t.2.2 = q - z := ut.2.1.symm.trans (by rw [heq]; exact uw.2.1)
        omega
      · rintro ⟨ey, ez⟩; rw [ey, ez]
    omega
  · intro y hy z hz
    have hzP : ∀ {L : List ℕ} {a b : ℕ}, (∀ x ∈ L, unpack4 q x = a ∧ unpack0 x = b) →
        a ≠ 30 →
        L.countP (fun e => unpack4 q e == 30 && unpack2 q e == y && unpack1 q e == z) = 0 :=
      fun hL ha => List.countP_eq_zero.2 fun x hx => by
        rw [(hL x hx).1, beq_false_of_ne ha]; simp
    dsimp only [S]; rw [hS_eq]; simp only [List.countP_append]
    rw [hzP hM_WA (by decide), hzP hM_WD (by decide), hzP hM_PD (by decide), hzP hM_PA (by decide),
        hzP hM_YA (by decide), hzP hM_YD (by decide), hzP hM_ZA (by decide), hzP hM_ZD (by decide)]
    have h3 : (M.map fun t => elemH q t.1 t.2.1 t.2.2).countP
        (fun e => unpack4 q e == 30 && unpack2 q e == y && unpack1 q e == z) =
        M.countP (fun t => t.2.1 == y && t.2.2 == z) := by
      rw [List.countP_map]
      refine List.countP_congr fun t ht => ?_
      have ht' := hlt t ht
      have u := unpack_elemH ht'.1 ht'.2.1 ht'.2.2
      simp [u.2.2.2.2, u.2.2.1, u.2.1]
    omega

private lemma headD_filter_perm {l : List ℕ} {a b c : ℕ} {P : ℕ → Bool}
    (hp : l.Perm [a, b, c]) (hPa : P a = true) (hPb : P b = false) (hPc : P c = false) :
    (l.filter P).headD 0 = a := by
  have hfp : (l.filter P).Perm [a] := by simpa [hPa, hPb, hPc] using hp.filter P
  rw [hfp.eq_singleton]; rfl

private lemma elemWA_inj {q y₁ z₁ y₂ z₂ : ℕ} (hy₁ : y₁ < q) (hz₁ : z₁ < q)
    (hy₂ : y₂ < q) (hz₂ : z₂ < q) (heq : elemWA q y₁ z₁ = elemWA q y₂ z₂) :
    y₁ = y₂ ∧ z₁ = z₂ := by
  have u1 := unpack_elemWA hy₁ hz₁
  have u2 := unpack_elemWA hy₂ hz₂
  have e2 : q - y₁ = q - y₂ := u1.2.2.1.symm.trans (by rw [heq]; exact u2.2.2.1)
  have e1 : q - z₁ = q - z₂ := u1.2.1.symm.trans (by rw [heq]; exact u2.2.1)
  omega

private lemma ne_of_tag4 {q a b c d : ℕ} (ha : unpack4 q a = c) (hb : unpack4 q b = d)
    (hne : c ≠ d) : a ≠ b :=
  fun heq => hne (ha.symm.trans ((congrArg (unpack4 q) heq).trans hb))

private lemma ne_of_tag0 {a b c d : ℕ} (ha : unpack0 a = c) (hb : unpack0 b = d)
    (hne : c ≠ d) : a ≠ b :=
  fun heq => hne (ha.symm.trans ((congrArg unpack0 heq).trans hb))

private lemma perm_any_eq {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) (p : α → Bool) :
    l₁.any p = l₂.any p := by
  refine Bool.eq_iff_iff.2 ?_
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x, hx, hp⟩ => ⟨x, h.subset hx, hp⟩, fun ⟨x, hx, hp⟩ => ⟨x, h.symm.subset hx, hp⟩⟩

private lemma countP_filter_eq_sum {α : Type*} (L : List α) (P Q : α → Bool) :
    (L.filter P).countP Q = (L.map fun a => if P a && Q a then 1 else 0).sum := by
  rw [List.countP_filter]
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    rw [ih]; cases P a <;> cases Q a <;> simp [Nat.add_comm]

private lemma count_triple_zero {x a b c : ℕ} (h1 : a ≠ x) (h2 : b ≠ x) (h3 : c ≠ x) :
    [a, b, c].count x = 0 :=
  List.count_eq_zero.2 (by simp [h1.symm, h2.symm, h3.symm])

private lemma count_triple_fst {x b c : ℕ} (h2 : b ≠ x) (h3 : c ≠ x) :
    [x, b, c].count x = 1 := by
  simp [List.count_cons, beq_false_of_ne h2, beq_false_of_ne h3]

private lemma count_triple_snd {x a c : ℕ} (h1 : a ≠ x) (h3 : c ≠ x) :
    [a, x, c].count x = 1 := by
  simp [List.count_cons, beq_false_of_ne h1, beq_false_of_ne h3]

private lemma count_triple_thd {x a b : ℕ} (h1 : a ≠ x) (h2 : b ≠ x) :
    [a, b, x].count x = 1 := by
  simp [List.count_cons, beq_false_of_ne h1, beq_false_of_ne h2]

private lemma pick_three_by_tag {f : ℕ → ℕ} {a b c t₁ t₂ t₃ : ℕ}
    (hperm : [f a, f b, f c].Perm [t₁, t₂, t₃])
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) :
    ∃ e₁ e₂ e₃, [a, b, c].Perm [e₁, e₂, e₃] ∧
      f e₁ = t₁ ∧ f e₂ = t₂ ∧ f e₃ = t₃ ∧ e₁ + e₂ + e₃ = a + b + c := by
  have hmem1 : t₁ ∈ [f a, f b, f c] := hperm.symm.subset (by simp)
  have hmem2 : t₂ ∈ [f a, f b, f c] := hperm.symm.subset (by simp)
  have hmem3 : t₃ ∈ [f a, f b, f c] := hperm.symm.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem1 hmem2 hmem3
  rcases hmem1 with h1 | h1 | h1 <;>
  rcases hmem2 with h2 | h2 | h2 <;>
  rcases hmem3 with h3 | h3 | h3
  · exact absurd (h1.trans h2.symm) h12
  · exact absurd (h1.trans h2.symm) h12
  · exact absurd (h1.trans h2.symm) h12
  · exact absurd (h1.trans h3.symm) h13
  · exact absurd (h2.trans h3.symm) h23
  · exact ⟨a, b, c, List.Perm.refl _, h1.symm, h2.symm, h3.symm, rfl⟩
  · exact absurd (h1.trans h3.symm) h13
  · exact ⟨a, c, b, List.Perm.cons _ (List.Perm.swap _ _ _), h1.symm, h2.symm, h3.symm, by omega⟩
  · exact absurd (h2.trans h3.symm) h23
  · exact absurd (h2.trans h3.symm) h23
  · exact absurd (h1.trans h3.symm) h13
  · exact ⟨b, a, c, List.Perm.swap _ _ _, h1.symm, h2.symm, h3.symm, by omega⟩
  · exact absurd (h1.trans h2.symm) h12
  · exact absurd (h1.trans h2.symm) h12
  · exact absurd (h1.trans h2.symm) h12
  · exact ⟨b, c, a, (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)),
      h1.symm, h2.symm, h3.symm, by omega⟩
  · exact absurd (h1.trans h3.symm) h13
  · exact absurd (h2.trans h3.symm) h23
  · exact absurd (h2.trans h3.symm) h23
  · exact ⟨c, a, b, (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _),
      h1.symm, h2.symm, h3.symm, by omega⟩
  · exact absurd (h1.trans h3.symm) h13
  · exact ⟨c, b, a, (List.Perm.swap _ _ _).trans
      ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)),
      h1.symm, h2.symm, h3.symm, by omega⟩
  · exact absurd (h2.trans h3.symm) h23
  · exact absurd (h1.trans h3.symm) h13
  · exact absurd (h1.trans h2.symm) h12
  · exact absurd (h1.trans h2.symm) h12
  · exact absurd (h1.trans h2.symm) h12

/-! ### 3. Backward Direction Helpers: Element, Group, and Classifier Analysis -/

private lemma elem_class_in_S {q : ℕ} {M : List (ℕ × ℕ × ℕ)}
    (hv : threeDMValidCheck ⟨q, M⟩ = true) (hq_pos : 1 ≤ q) :
    ∀ e ∈ threeDMToThreePartition ⟨q, M⟩,
      (unpack4 q e = 29 ∨ unpack4 q e = 30 ∨ unpack4 q e = 33 ∨
        unpack4 q e = 38 ∨ unpack4 q e = 41) ∧
      unpack3 q e ≤ q ∧ unpack2 q e ≤ q ∧ unpack1 q e ≤ q ∧ unpack0 e ≤ 2 ∧
      (unpack4 q e = 29 →
        ∃ y z, y < q ∧ z < q ∧ (e = elemWA q y z ∨ e = elemWD q y z)) ∧
      (unpack4 q e = 30 →
        ∃ x y z, x < q ∧ y < q ∧ z < q ∧ (x, y, z) ∈ M ∧ e = elemH q x y z) ∧
      (unpack4 q e = 41 → ∃ i < q, e = elemPD q i ∨ e = elemPA q i) ∧
      (unpack4 q e = 33 → ∃ j < q, e = elemYA q j ∨ e = elemYD q j) ∧
      (unpack4 q e = 38 → ∃ k < q, e = elemZA q k ∨ e = elemZD q k) := by
  obtain ⟨hlt, _, _, _⟩ := (threeDMValidCheck_iff ⟨q, M⟩).1 hv
  dsimp only at hlt
  have hS_eq := threeDMToThreePartition_eq hv hq_pos
  dsimp only at hS_eq
  intro e he
  rw [hS_eq] at he
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_replicate] at he
  rcases he with (((((((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) |
      ⟨i, hi, rfl⟩) | ⟨i, hi, _, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, _, rfl⟩) |
      ⟨k, hk, rfl⟩) | ⟨k, hk, _, rfl⟩
  · obtain ⟨hx, hy, hz⟩ := hlt t ht
    have u := unpack_elemWA hy hz
    simp only [u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2]
    exact ⟨by decide, by omega, by omega, by omega, by omega,
      fun _ => ⟨t.2.1, t.2.2, hy, hz, Or.inl rfl⟩,
      by omega, by omega, by omega, by omega⟩
  · obtain ⟨hx, hy, hz⟩ := hlt t ht
    have u := unpack_elemWD hy hz
    simp only [u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2]
    exact ⟨by decide, by omega, by omega, by omega, by omega,
      fun _ => ⟨t.2.1, t.2.2, hy, hz, Or.inr rfl⟩,
      by omega, by omega, by omega, by omega⟩
  · obtain ⟨hx, hy, hz⟩ := hlt t ht
    have u := unpack_elemH hx hy hz
    simp only [u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2]
    exact ⟨by decide, by omega, by omega, by omega, by omega,
      by omega, fun _ => ⟨t.1, t.2.1, t.2.2, hx, hy, hz, ht, rfl⟩,
      by omega, by omega, by omega⟩
  · have u := unpack_elemPD hi
    simp only [u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2]
    exact ⟨by decide, by omega, by omega, by omega, by omega,
      by omega, by omega, fun _ => ⟨i, hi, Or.inl rfl⟩, by omega, by omega⟩
  · have u := unpack_elemPA hi
    simp only [u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2]
    exact ⟨by decide, by omega, by omega, by omega, by omega,
      by omega, by omega, fun _ => ⟨i, hi, Or.inr rfl⟩, by omega, by omega⟩
  · have u := unpack_elemYA hj
    simp only [u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2]
    exact ⟨by decide, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, fun _ => ⟨j, hj, Or.inl rfl⟩, by omega⟩
  · have u := unpack_elemYD hj
    simp only [u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2]
    exact ⟨by decide, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, fun _ => ⟨j, hj, Or.inr rfl⟩, by omega⟩
  · have u := unpack_elemZA hk
    simp only [u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2]
    exact ⟨by decide, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, fun _ => ⟨k, hk, Or.inl rfl⟩⟩
  · have u := unpack_elemZD hk
    simp only [u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2]
    exact ⟨by decide, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, fun _ => ⟨k, hk, Or.inr rfl⟩⟩

private lemma group_class_in_S {q : ℕ} {M : List (ℕ × ℕ × ℕ)}
    (hv : threeDMValidCheck ⟨q, M⟩ = true) (hq_pos : 1 ≤ q)
    {g : List ℕ} (hsub : ∀ e ∈ g, e ∈ threeDMToThreePartition ⟨q, M⟩)
    (hlen : g.length = 3) (hsum : g.sum = tgt3P q) :
    (∃ x y z, x < q ∧ y < q ∧ z < q ∧ (x, y, z) ∈ M ∧
      (g.Perm [elemWD q y z, elemH q x y z, elemPD q x] ∨
       g.Perm [elemWA q y z, elemH q x y z, elemPA q x])) ∨
    (∃ y z, y < q ∧ z < q ∧
      (g.Perm [elemWA q y z, elemYA q y, elemZA q z] ∨
       g.Perm [elemWD q y z, elemYD q y, elemZD q z])) := by
  have helem_class := elem_class_in_S hv hq_pos
  rcases g with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp at hlen
  have haS := hsub a (by simp)
  have hbS := hsub b (by simp)
  have hcS := hsub c (by simp)
  have ca := helem_class a haS
  have cb := helem_class b hbS
  have cc := helem_class c hcS
  have hsum' : a + b + c = tgt3P q := by
    simp only [List.sum_cons, List.sum_nil] at hsum; omega
  have hpack :
      pack3P q (unpack4 q a) (unpack3 q a) (unpack2 q a) (unpack1 q a) (unpack0 a) +
      pack3P q (unpack4 q b) (unpack3 q b) (unpack2 q b) (unpack1 q b) (unpack0 b) +
      pack3P q (unpack4 q c) (unpack3 q c) (unpack2 q c) (unpack1 q c) (unpack0 c) = tgt3P q := by
    rw [pack3P_eq_unpack, pack3P_eq_unpack, pack3P_eq_unpack]; exact hsum'
  have hdigits := (pack3P_sum_eq_iff (by omega) (by omega) (by omega) (by omega)).1 hpack
  have htag := tag_triple_cases ca.1 cb.1 cc.1 hdigits.1
  have hpick : ∀ {t₁ t₂ t₃ : ℕ},
      [unpack4 q a, unpack4 q b, unpack4 q c].Perm [t₁, t₂, t₃] →
      t₁ ≠ t₂ → t₁ ≠ t₃ → t₂ ≠ t₃ →
      ∃ e₁ e₂ e₃, [a, b, c].Perm [e₁, e₂, e₃] ∧
        e₁ ∈ threeDMToThreePartition ⟨q, M⟩ ∧ e₂ ∈ threeDMToThreePartition ⟨q, M⟩ ∧
        e₃ ∈ threeDMToThreePartition ⟨q, M⟩ ∧
        unpack4 q e₁ = t₁ ∧ unpack4 q e₂ = t₂ ∧ unpack4 q e₃ = t₃ ∧
        e₁ + e₂ + e₃ = tgt3P q := by
    intro t₁ t₂ t₃ hperm h12 h13 h23
    obtain ⟨e₁, e₂, e₃, hp, hf1, hf2, hf3, hse⟩ :=
      pick_three_by_tag (f := unpack4 q) hperm h12 h13 h23
    have hmemS : ∀ e ∈ [e₁, e₂, e₃], e ∈ threeDMToThreePartition ⟨q, M⟩ :=
      fun e he => hsub e (hp.symm.subset he)
    exact ⟨e₁, e₂, e₃, hp, hmemS e₁ (by simp), hmemS e₂ (by simp), hmemS e₃ (by simp),
      hf1, hf2, hf3, hse.trans hsum'⟩
  rcases htag with hAbs | hMat
  · left
    obtain ⟨eW, eH, eP, hperm, heWS, heHS, hePS, htW, htH, htP, hesum⟩ :=
      hpick hAbs (by decide) (by decide) (by decide)
    obtain ⟨y', z', hy', hz', hW⟩ := (helem_class eW heWS).2.2.2.2.2.1 htW
    obtain ⟨x, y, z, hx, hy, hz, hM, rfl⟩ := (helem_class eH heHS).2.2.2.2.2.2.1 htH
    obtain ⟨i, hi, hP⟩ := (helem_class eP hePS).2.2.2.2.2.2.2.1 htP
    refine ⟨x, y, z, hx, hy, hz, hM, ?_⟩
    rcases hW with rfl | rfl <;> rcases hP with rfl | rfl
    · exfalso
      have hd := (pack3P_sum_eq_iff (q := q) (a4 := 29) (a3 := 0) (a2 := q - y')
        (a1 := q - z') (a0 := 0) (b4 := 30) (b3 := q - x) (b2 := y) (b1 := z) (b0 := 0)
        (c4 := 41) (c3 := i) (c2 := 0) (c1 := 0) (c0 := 0)
        (by omega) (by omega) (by omega) (by omega)).1 hesum
      omega
    · have hd := (pack3P_sum_eq_iff (q := q) (a4 := 29) (a3 := 0) (a2 := q - y')
        (a1 := q - z') (a0 := 0) (b4 := 30) (b3 := q - x) (b2 := y) (b1 := z) (b0 := 0)
        (c4 := 41) (c3 := i) (c2 := 0) (c1 := 0) (c0 := 2)
        (by omega) (by omega) (by omega) (by omega)).1 hesum
      have hi_eq : i = x := by omega
      have hy_eq : y' = y := by omega
      have hz_eq : z' = z := by omega
      subst hi_eq; subst hy_eq; subst hz_eq; exact Or.inr hperm
    · have hd := (pack3P_sum_eq_iff (q := q) (a4 := 29) (a3 := 0) (a2 := q - y')
        (a1 := q - z') (a0 := 2) (b4 := 30) (b3 := q - x) (b2 := y) (b1 := z) (b0 := 0)
        (c4 := 41) (c3 := i) (c2 := 0) (c1 := 0) (c0 := 0)
        (by omega) (by omega) (by omega) (by omega)).1 hesum
      have hi_eq : i = x := by omega
      have hy_eq : y' = y := by omega
      have hz_eq : z' = z := by omega
      subst hi_eq; subst hy_eq; subst hz_eq; exact Or.inl hperm
    · exfalso
      have hd := (pack3P_sum_eq_iff (q := q) (a4 := 29) (a3 := 0) (a2 := q - y')
        (a1 := q - z') (a0 := 2) (b4 := 30) (b3 := q - x) (b2 := y) (b1 := z) (b0 := 0)
        (c4 := 41) (c3 := i) (c2 := 0) (c1 := 0) (c0 := 2)
        (by omega) (by omega) (by omega) (by omega)).1 hesum
      omega
  · right
    obtain ⟨eW, eY, eZ, hperm, heWS, heYS, heZS, htW, htY, htZ, hesum⟩ :=
      hpick hMat (by decide) (by decide) (by decide)
    obtain ⟨y', z', hy', hz', hW⟩ := (helem_class eW heWS).2.2.2.2.2.1 htW
    obtain ⟨j, hj, hY⟩ := (helem_class eY heYS).2.2.2.2.2.2.2.2.1 htY
    obtain ⟨k, hk, hZ⟩ := (helem_class eZ heZS).2.2.2.2.2.2.2.2.2 htZ
    refine ⟨j, k, hj, hk, ?_⟩
    rcases hW with rfl | rfl <;> rcases hY with rfl | rfl <;> rcases hZ with rfl | rfl
    · have hd := (pack3P_sum_eq_iff (q := q) (a4 := 29) (a3 := 0) (a2 := q - y')
        (a1 := q - z') (a0 := 0) (b4 := 33) (b3 := q) (b2 := j) (b1 := 0) (b0 := 1)
        (c4 := 38) (c3 := 0) (c2 := 0) (c1 := k) (c0 := 1)
        (by omega) (by omega) (by omega) (by omega)).1 hesum
      have hy_eq : y' = j := by omega
      have hz_eq : z' = k := by omega
      subst hy_eq; subst hz_eq; exact Or.inl hperm
    · exfalso; have hd := (pack3P_sum_eq_iff (q := q) (a4 := 29) (a3 := 0) (a2 := q - y')
        (a1 := q - z') (a0 := 0) (b4 := 33) (b3 := q) (b2 := j) (b1 := 0) (b0 := 1)
        (c4 := 38) (c3 := 0) (c2 := 0) (c1 := k) (c0 := 0)
        (by omega) (by omega) (by omega) (by omega)).1 hesum; omega
    · exfalso; have hd := (pack3P_sum_eq_iff (q := q) (a4 := 29) (a3 := 0) (a2 := q - y')
        (a1 := q - z') (a0 := 0) (b4 := 33) (b3 := q) (b2 := j) (b1 := 0) (b0 := 0)
        (c4 := 38) (c3 := 0) (c2 := 0) (c1 := k) (c0 := 1)
        (by omega) (by omega) (by omega) (by omega)).1 hesum; omega
    · exfalso; have hd := (pack3P_sum_eq_iff (q := q) (a4 := 29) (a3 := 0) (a2 := q - y')
        (a1 := q - z') (a0 := 0) (b4 := 33) (b3 := q) (b2 := j) (b1 := 0) (b0 := 0)
        (c4 := 38) (c3 := 0) (c2 := 0) (c1 := k) (c0 := 0)
        (by omega) (by omega) (by omega) (by omega)).1 hesum; omega
    · exfalso; have hd := (pack3P_sum_eq_iff (q := q) (a4 := 29) (a3 := 0) (a2 := q - y')
        (a1 := q - z') (a0 := 2) (b4 := 33) (b3 := q) (b2 := j) (b1 := 0) (b0 := 1)
        (c4 := 38) (c3 := 0) (c2 := 0) (c1 := k) (c0 := 1)
        (by omega) (by omega) (by omega) (by omega)).1 hesum; omega
    · exfalso; have hd := (pack3P_sum_eq_iff (q := q) (a4 := 29) (a3 := 0) (a2 := q - y')
        (a1 := q - z') (a0 := 2) (b4 := 33) (b3 := q) (b2 := j) (b1 := 0) (b0 := 1)
        (c4 := 38) (c3 := 0) (c2 := 0) (c1 := k) (c0 := 0)
        (by omega) (by omega) (by omega) (by omega)).1 hesum; omega
    · exfalso; have hd := (pack3P_sum_eq_iff (q := q) (a4 := 29) (a3 := 0) (a2 := q - y')
        (a1 := q - z') (a0 := 2) (b4 := 33) (b3 := q) (b2 := j) (b1 := 0) (b0 := 0)
        (c4 := 38) (c3 := 0) (c2 := 0) (c1 := k) (c0 := 1)
        (by omega) (by omega) (by omega) (by omega)).1 hesum; omega
    · have hd := (pack3P_sum_eq_iff (q := q) (a4 := 29) (a3 := 0) (a2 := q - y')
        (a1 := q - z') (a0 := 2) (b4 := 33) (b3 := q) (b2 := j) (b1 := 0) (b0 := 0)
        (c4 := 38) (c3 := 0) (c2 := 0) (c1 := k) (c0 := 0)
        (by omega) (by omega) (by omega) (by omega)).1 hesum
      have hy_eq : y' = j := by omega
      have hz_eq : z' = k := by omega
      subst hy_eq; subst hz_eq; exact Or.inr hperm

private def is1D (q : ℕ) (g : List ℕ) : Bool :=
  g.any (fun e => unpack4 q e == 30) && g.any (fun e => unpack4 q e == 41 && unpack0 e == 0)

private def is1A (q : ℕ) (g : List ℕ) : Bool :=
  g.any (fun e => unpack4 q e == 30) && g.any (fun e => unpack4 q e == 41 && unpack0 e == 2)

private def is2A (q : ℕ) (g : List ℕ) : Bool :=
  g.any (fun e => unpack4 q e == 33 && unpack0 e == 1)

private def tripleOfH (q : ℕ) (g : List ℕ) : ℕ × ℕ × ℕ :=
  let h := (g.filter fun e => unpack4 q e == 30).headD 0
  (q - unpack3 q h, unpack2 q h, unpack1 q h)

private def pairOf2A (q : ℕ) (g : List ℕ) : ℕ × ℕ :=
  let y := (g.filter fun e => unpack4 q e == 33).headD 0
  let z := (g.filter fun e => unpack4 q e == 38).headD 0
  (unpack2 q y, unpack1 q z)

private lemma shape_1D {q g x y z} (hx : x < q) (hy : y < q) (hz : z < q)
    (hp : g.Perm [elemWD q y z, elemH q x y z, elemPD q x]) :
    is1D q g = true ∧ is1A q g = false ∧ is2A q g = false ∧ tripleOfH q g = (x, y, z) := by
  have uW := unpack_elemWD hy hz; have uH := unpack_elemH hx hy hz; have uP := unpack_elemPD hx
  have hhd := headD_filter_perm (P := fun e => unpack4 q e == 30)
    (hp.trans (List.Perm.swap _ _ _)) (by simp [uH]) (by simp [uW]) (by simp [uP])
  refine ⟨by simp [is1D, perm_any_eq hp, uW, uH, uP],
    by simp [is1A, perm_any_eq hp, uW, uH, uP],
    by simp [is2A, perm_any_eq hp, uW, uH, uP], ?_⟩
  unfold tripleOfH; dsimp only; rw [hhd, uH.2.2.2.1, uH.2.2.1, uH.2.1]
  exact Prod.ext (by omega) rfl

private lemma shape_1A {q g x y z} (hx : x < q) (hy : y < q) (hz : z < q)
    (hp : g.Perm [elemWA q y z, elemH q x y z, elemPA q x]) :
    is1D q g = false ∧ is1A q g = true ∧ is2A q g = false ∧ tripleOfH q g = (x, y, z) := by
  have uW := unpack_elemWA hy hz; have uH := unpack_elemH hx hy hz; have uP := unpack_elemPA hx
  have hhd := headD_filter_perm (P := fun e => unpack4 q e == 30)
    (hp.trans (List.Perm.swap _ _ _)) (by simp [uH]) (by simp [uW]) (by simp [uP])
  refine ⟨by simp [is1D, perm_any_eq hp, uW, uH, uP],
    by simp [is1A, perm_any_eq hp, uW, uH, uP],
    by simp [is2A, perm_any_eq hp, uW, uH, uP], ?_⟩
  unfold tripleOfH; dsimp only; rw [hhd, uH.2.2.2.1, uH.2.2.1, uH.2.1]
  exact Prod.ext (by omega) rfl

private lemma shape_2A {q g y z} (hy : y < q) (hz : z < q)
    (hp : g.Perm [elemWA q y z, elemYA q y, elemZA q z]) :
    is1D q g = false ∧ is1A q g = false ∧ is2A q g = true ∧ pairOf2A q g = (y, z) := by
  have uW := unpack_elemWA hy hz; have uY := unpack_elemYA hy; have uZ := unpack_elemZA hz
  have hhdY := headD_filter_perm (P := fun e => unpack4 q e == 33)
    (hp.trans (List.Perm.swap _ _ _)) (by simp [uY]) (by simp [uW]) (by simp [uZ])
  have hhdZ := headD_filter_perm (P := fun e => unpack4 q e == 38)
    (hp.trans ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)))
    (by simp [uZ]) (by simp [uW]) (by simp [uY])
  refine ⟨by simp [is1D, perm_any_eq hp, uW, uY, uZ],
    by simp [is1A, perm_any_eq hp, uW, uY, uZ],
    by simp [is2A, perm_any_eq hp, uW, uY, uZ], ?_⟩
  unfold pairOf2A; dsimp only; rw [hhdY, hhdZ, uY.2.2.1, uZ.2.1]

private lemma shape_2D {q g y z} (hy : y < q) (hz : z < q)
    (hp : g.Perm [elemWD q y z, elemYD q y, elemZD q z]) :
    is1D q g = false ∧ is1A q g = false ∧ is2A q g = false := by
  have uW := unpack_elemWD hy hz; have uY := unpack_elemYD hy; have uZ := unpack_elemZD hz
  exact ⟨by simp [is1D, perm_any_eq hp, uW, uY, uZ],
    by simp [is1A, perm_any_eq hp, uW, uY, uZ],
    by simp [is2A, perm_any_eq hp, uW, uY, uZ]⟩

private lemma threeDM_of_threePartition {inst : ThreeDMInstance}
    (h : threeDMToThreePartition inst ∈ ThreePartitionStrict) : inst ∈ ThreeDM := by
  rcases inst with ⟨q, M⟩
  by_cases hv : threeDMValidCheck ⟨q, M⟩ = true
  · obtain ⟨hlt, _, _, _⟩ := (threeDMValidCheck_iff ⟨q, M⟩).1 hv
    dsimp only at hlt
    by_cases hq0 : q = 0
    · refine ⟨hlt, [], ?_, ?_, ?_, ?_⟩ <;> simp [hq0]
    have hq_pos : 1 ≤ q := by omega
    obtain ⟨hm_pos, hS_len, hS_sum, _⟩ := threeDMToThreePartition_props hv hq_pos
    dsimp only at hm_pos hS_len hS_sum
    obtain ⟨k, T', hk_pos, hk_len, hk_sum, _, groups, hflat_perm, hgroups⟩ := h
    have hk_eq : k = 2 * M.length := by omega
    subst hk_eq
    have hT_eq : T' = tgt3P q := by nlinarith
    subst hT_eq
    set S := threeDMToThreePartition ⟨q, M⟩
    obtain ⟨hSpD, hSyA, hSzA, hSwA, hSH_yz⟩ := count_elem_in_S hv hq_pos
    dsimp only at hSpD hSyA hSzA hSwA hSH_yz
    have hgroup_class : ∀ g ∈ groups,
        (∃ x y z, x < q ∧ y < q ∧ z < q ∧ (x, y, z) ∈ M ∧
          (g.Perm [elemWD q y z, elemH q x y z, elemPD q x] ∨
           g.Perm [elemWA q y z, elemH q x y z, elemPA q x])) ∨
        (∃ y z, y < q ∧ z < q ∧
          (g.Perm [elemWA q y z, elemYA q y, elemZA q z] ∨
           g.Perm [elemWD q y z, elemYD q y, elemZD q z])) := fun g hg =>
      group_class_in_S hv hq_pos
        (fun e he => hflat_perm.subset (List.mem_flatten.2 ⟨g, hg, he⟩))
        (hgroups g hg).1 (hgroups g hg).2
    let g1D := groups.filter (is1D q)
    let g2A := groups.filter (is2A q)
    let sel := g1D.map (tripleOfH q)
    -- 1. Every `t ∈ sel` belongs to `M`.
    have hsel_in_M : ∀ t ∈ sel, t ∈ M := by
      intro t ht
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ht
      obtain ⟨hg_mem, hg_1D⟩ := List.mem_filter.1 hg
      rcases hgroup_class g hg_mem with ⟨x, y, z, hx, hy, hz, hM, h1D | h1A⟩ |
          ⟨y, z, hy, hz, h2A | h2D⟩
      · rw [(shape_1D hx hy hz h1D).2.2.2]; exact hM
      · simp [(shape_1A hx hy hz h1A).1] at hg_1D
      · simp [(shape_2A hy hz h2A).1] at hg_1D
      · simp [(shape_2D hy hz h2D).1] at hg_1D
    have hflat_cnt : ∀ e, (groups.map (List.count e)).sum = S.count e := fun e => by
      rw [← List.count_flatten, hflat_perm.count_eq]
    -- 2. X-coordinate permutation via `elemPD q i`.
    have hX_perm : (sel.map Prod.fst).Perm (List.range q) := by
      rw [List.perm_iff_count]
      intro i
      by_cases hi : i < q
      · rw [List.Nodup.count List.nodup_range, ite_eq_left (List.mem_range.2 hi)]
        have ui := unpack_elemPD hi
        have hcnt_eq : (sel.map Prod.fst).count i = (groups.map (List.count (elemPD q i))).sum := by
          have h1 : (sel.map Prod.fst).count i =
              (groups.map fun g => if is1D q g && ((tripleOfH q g).1 == i) then 1 else 0).sum := by
            dsimp only [sel, g1D]
            rw [List.map_map, List.count_eq_countP, List.countP_map]
            exact countP_filter_eq_sum groups (is1D q) (fun g => (tripleOfH q g).1 == i)
          rw [h1]; congr 1
          refine List.map_congr_left fun g hg => ?_
          rcases hgroup_class g hg with ⟨x, y, z, hx, hy, hz, _, h1D | h1A⟩ |
              ⟨y, z, hy, hz, h2A | h2D⟩
          · obtain ⟨hs1, _, _, htr⟩ := shape_1D hx hy hz h1D
            have uW := unpack_elemWD hy hz; have uH := unpack_elemH hx hy hz
            have uP := unpack_elemPD hx
            have hne1 : elemWD q y z ≠ elemPD q i := ne_of_tag4 uW.2.2.2.2 ui.2.2.2.2 (by decide)
            have hne2 : elemH q x y z ≠ elemPD q i := ne_of_tag4 uH.2.2.2.2 ui.2.2.2.2 (by decide)
            rw [hs1, Bool.true_and, htr, h1D.count_eq]
            by_cases hxi : x = i
            · subst hxi
              rw [beq_self_eq_true, count_triple_thd hne1 hne2]; rfl
            · have hne3 : elemPD q x ≠ elemPD q i := fun heq => hxi (by
                have h := congrArg (unpack3 q) heq; rw [uP.2.2.2.1, ui.2.2.2.1] at h; exact h)
              rw [beq_false_of_ne hxi, count_triple_zero hne1 hne2 hne3]; rfl
          · obtain ⟨hs1, _, _, _⟩ := shape_1A hx hy hz h1A
            have uW := unpack_elemWA hy hz; have uH := unpack_elemH hx hy hz
            have uP := unpack_elemPA hx
            have hne1 : elemWA q y z ≠ elemPD q i := ne_of_tag4 uW.2.2.2.2 ui.2.2.2.2 (by decide)
            have hne2 : elemH q x y z ≠ elemPD q i := ne_of_tag4 uH.2.2.2.2 ui.2.2.2.2 (by decide)
            have hne3 : elemPA q x ≠ elemPD q i := ne_of_tag0 uP.1 ui.1 (by decide)
            rw [hs1, Bool.false_and, h1A.count_eq, count_triple_zero hne1 hne2 hne3]; rfl
          · obtain ⟨hs1, _, _, _⟩ := shape_2A hy hz h2A
            have uW := unpack_elemWA hy hz; have uY := unpack_elemYA hy; have uZ := unpack_elemZA hz
            have hne1 : elemWA q y z ≠ elemPD q i := ne_of_tag4 uW.2.2.2.2 ui.2.2.2.2 (by decide)
            have hne2 : elemYA q y ≠ elemPD q i := ne_of_tag4 uY.2.2.2.2 ui.2.2.2.2 (by decide)
            have hne3 : elemZA q z ≠ elemPD q i := ne_of_tag4 uZ.2.2.2.2 ui.2.2.2.2 (by decide)
            rw [hs1, Bool.false_and, h2A.count_eq, count_triple_zero hne1 hne2 hne3]; rfl
          · obtain ⟨hs1, _, _⟩ := shape_2D hy hz h2D
            have uW := unpack_elemWD hy hz; have uY := unpack_elemYD hy; have uZ := unpack_elemZD hz
            have hne1 : elemWD q y z ≠ elemPD q i := ne_of_tag4 uW.2.2.2.2 ui.2.2.2.2 (by decide)
            have hne2 : elemYD q y ≠ elemPD q i := ne_of_tag4 uY.2.2.2.2 ui.2.2.2.2 (by decide)
            have hne3 : elemZD q z ≠ elemPD q i := ne_of_tag4 uZ.2.2.2.2 ui.2.2.2.2 (by decide)
            rw [hs1, Bool.false_and, h2D.count_eq, count_triple_zero hne1 hne2 hne3]; rfl
        rw [hcnt_eq, hflat_cnt, hSpD i hi]
      · rw [List.count_eq_zero.2 (show i ∉ List.range q by simpa using hi)]
        refine List.count_eq_zero.2 fun hmem => ?_
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hmem
        exact hi (hlt t (hsel_in_M t ht)).1
    -- 3. Multiset equality of `(y, z)` pairs between `sel` (`g1D`) and `g2A`.
    have hpair_eq : ∀ y < q, ∀ z < q,
        (sel.map fun t => (t.2.1, t.2.2)).count (y, z) =
          (g2A.map (pairOf2A q)).count (y, z) := by
      intro y hy z hz
      have uw := unpack_elemWA hy hz
      let ind1D (g : List ℕ) : ℕ :=
        if is1D q g && (((tripleOfH q g).2.1, (tripleOfH q g).2.2) == (y, z)) then 1 else 0
      let ind1A (g : List ℕ) : ℕ :=
        if is1A q g && (((tripleOfH q g).2.1, (tripleOfH q g).2.2) == (y, z)) then 1 else 0
      let ind2A (g : List ℕ) : ℕ :=
        if is2A q g && (pairOf2A q g == (y, z)) then 1 else 0
      have hsum_wA : (groups.map (List.count (elemWA q y z))).sum =
          (groups.map ind1A).sum + (groups.map ind2A).sum := by
        rw [← List.sum_map_add]; congr 1
        refine List.map_congr_left fun g hg => ?_
        rcases hgroup_class g hg with ⟨x, y', z', hx, hy', hz', _, h1D | h1A⟩ |
            ⟨y', z', hy', hz', h2A | h2D⟩
        · obtain ⟨_, hfa1, hfa2, _⟩ := shape_1D hx hy' hz' h1D
          have uW := unpack_elemWD hy' hz'; have uH := unpack_elemH hx hy' hz'
          have uP := unpack_elemPD hx
          have hne1 : elemWD q y' z' ≠ elemWA q y z := ne_of_tag0 uW.1 uw.1 (by decide)
          have hne2 : elemH q x y' z' ≠ elemWA q y z := ne_of_tag4 uH.2.2.2.2 uw.2.2.2.2 (by decide)
          have hne3 : elemPD q x ≠ elemWA q y z := ne_of_tag4 uP.2.2.2.2 uw.2.2.2.2 (by decide)
          simp only [ind1A, ind2A, hfa1, hfa2, Bool.false_and, h1D.count_eq,
            count_triple_zero hne1 hne2 hne3]
          rfl
        · obtain ⟨_, ht1, hfa2, htr⟩ := shape_1A hx hy' hz' h1A
          have uH := unpack_elemH hx hy' hz'; have uP := unpack_elemPA hx
          have hne2 : elemH q x y' z' ≠ elemWA q y z := ne_of_tag4 uH.2.2.2.2 uw.2.2.2.2 (by decide)
          have hne3 : elemPA q x ≠ elemWA q y z := ne_of_tag4 uP.2.2.2.2 uw.2.2.2.2 (by decide)
          simp only [ind1A, ind2A, ht1, hfa2, Bool.true_and, Bool.false_and, htr, h1A.count_eq]
          by_cases hpair : (y', z') = (y, z)
          · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
            rw [beq_self_eq_true, count_triple_fst hne2 hne3]; rfl
          · have hne1 : elemWA q y' z' ≠ elemWA q y z := fun heq =>
              hpair (Prod.ext (elemWA_inj hy' hz' hy hz heq).1 (elemWA_inj hy' hz' hy hz heq).2)
            rw [beq_false_of_ne hpair, count_triple_zero hne1 hne2 hne3]; rfl
        · obtain ⟨_, hfa1, ht2, hp2⟩ := shape_2A hy' hz' h2A
          have uY := unpack_elemYA hy'; have uZ := unpack_elemZA hz'
          have hne2 : elemYA q y' ≠ elemWA q y z := ne_of_tag4 uY.2.2.2.2 uw.2.2.2.2 (by decide)
          have hne3 : elemZA q z' ≠ elemWA q y z := ne_of_tag4 uZ.2.2.2.2 uw.2.2.2.2 (by decide)
          simp only [ind1A, ind2A, hfa1, ht2, Bool.true_and, Bool.false_and, hp2, h2A.count_eq]
          by_cases hpair : (y', z') = (y, z)
          · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
            rw [beq_self_eq_true, count_triple_fst hne2 hne3]; rfl
          · have hne1 : elemWA q y' z' ≠ elemWA q y z := fun heq =>
              hpair (Prod.ext (elemWA_inj hy' hz' hy hz heq).1 (elemWA_inj hy' hz' hy hz heq).2)
            rw [beq_false_of_ne hpair, count_triple_zero hne1 hne2 hne3]; rfl
        · obtain ⟨_, hfa1, hfa2⟩ := shape_2D hy' hz' h2D
          have uW := unpack_elemWD hy' hz'
          have uY := unpack_elemYD hy'; have uZ := unpack_elemZD hz'
          have hne1 : elemWD q y' z' ≠ elemWA q y z := ne_of_tag0 uW.1 uw.1 (by decide)
          have hne2 : elemYD q y' ≠ elemWA q y z := ne_of_tag4 uY.2.2.2.2 uw.2.2.2.2 (by decide)
          have hne3 : elemZD q z' ≠ elemWA q y z := ne_of_tag4 uZ.2.2.2.2 uw.2.2.2.2 (by decide)
          simp only [ind1A, ind2A, hfa1, hfa2, Bool.false_and, h2D.count_eq,
            count_triple_zero hne1 hne2 hne3]
          rfl
      have hsum_H : (groups.map fun g =>
          g.countP fun e => unpack4 q e == 30 && unpack2 q e == y && unpack1 q e == z).sum =
          (groups.map ind1D).sum + (groups.map ind1A).sum := by
        rw [← List.sum_map_add]; congr 1
        refine List.map_congr_left fun g hg => ?_
        rcases hgroup_class g hg with ⟨x, y', z', hx, hy', hz', _, h1D | h1A⟩ |
            ⟨y', z', hy', hz', h2A | h2D⟩
        · obtain ⟨ht1, hfa, _, htr⟩ := shape_1D hx hy' hz' h1D
          have uW := unpack_elemWD hy' hz'; have uH := unpack_elemH hx hy' hz'
          have uP := unpack_elemPD hx
          rw [h1D.countP_eq]
          simp only [ind1D, ind1A, ht1, hfa, Bool.true_and, Bool.false_and, htr,
            List.countP_cons, List.countP_nil, uW.2.2.2.2, uH.2.2.2.2, uH.2.2.1, uH.2.1,
            uP.2.2.2.2]
          by_cases hpair : (y', z') = (y, z)
          · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; simp
          · have hbo : (y' == y && z' == z) = false := by
              cases hyb : (y' == y) <;> cases hzb : (z' == z) <;> simp_all
            simp [beq_false_of_ne hpair, hbo]
        · obtain ⟨hfa, ht1, _, htr⟩ := shape_1A hx hy' hz' h1A
          have uW := unpack_elemWA hy' hz'; have uH := unpack_elemH hx hy' hz'
          have uP := unpack_elemPA hx
          rw [h1A.countP_eq]
          simp only [ind1D, ind1A, ht1, hfa, Bool.true_and, Bool.false_and, htr,
            List.countP_cons, List.countP_nil, uW.2.2.2.2, uH.2.2.2.2, uH.2.2.1, uH.2.1,
            uP.2.2.2.2]
          by_cases hpair : (y', z') = (y, z)
          · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; simp
          · have hbo : (y' == y && z' == z) = false := by
              cases hyb : (y' == y) <;> cases hzb : (z' == z) <;> simp_all
            simp [beq_false_of_ne hpair, hbo]
        · obtain ⟨hfa1, hfa2, _, _⟩ := shape_2A hy' hz' h2A
          have uW := unpack_elemWA hy' hz'
          have uY := unpack_elemYA hy'; have uZ := unpack_elemZA hz'
          rw [h2A.countP_eq]
          simp [ind1D, ind1A, hfa1, hfa2, uW.2.2.2.2, uY.2.2.2.2, uZ.2.2.2.2]
        · obtain ⟨hfa1, hfa2, _⟩ := shape_2D hy' hz' h2D
          have uW := unpack_elemWD hy' hz'
          have uY := unpack_elemYD hy'; have uZ := unpack_elemZD hz'
          rw [h2D.countP_eq]
          simp [ind1D, ind1A, hfa1, hfa2, uW.2.2.2.2, uY.2.2.2.2, uZ.2.2.2.2]
      have hflat_H : (groups.map fun g =>
          g.countP fun e => unpack4 q e == 30 && unpack2 q e == y && unpack1 q e == z).sum =
          S.countP fun e => unpack4 q e == 30 && unpack2 q e == y && unpack1 q e == z := by
        rw [← List.countP_flatten, hflat_perm.countP_eq]
      have hc_sel : (sel.map fun t => (t.2.1, t.2.2)).count (y, z) = (groups.map ind1D).sum := by
        dsimp only [sel, g1D, ind1D]
        rw [List.map_map, List.count_eq_countP, List.countP_map]
        exact countP_filter_eq_sum groups (is1D q)
          (fun g => ((tripleOfH q g).2.1, (tripleOfH q g).2.2) == (y, z))
      have hc_2A : (g2A.map (pairOf2A q)).count (y, z) = (groups.map ind2A).sum := by
        dsimp only [g2A, ind2A]
        rw [List.count_eq_countP, List.countP_map]
        exact countP_filter_eq_sum groups (is2A q) (fun g => pairOf2A q g == (y, z))
      have hflat_wA := hflat_cnt (elemWA q y z)
      have h1 := hSwA y hy z hz; have h2 := hSH_yz y hy z hz
      dsimp only [S] at hflat_H hflat_wA
      omega
    have hpair_perm : (sel.map fun t => (t.2.1, t.2.2)).Perm (g2A.map (pairOf2A q)) := by
      rw [List.perm_iff_count]
      rintro ⟨y, z⟩
      by_cases hyz : y < q ∧ z < q
      · exact hpair_eq y hyz.1 z hyz.2
      · have h1 : (sel.map fun t => (t.2.1, t.2.2)).count (y, z) = 0 :=
          List.count_eq_zero.2 fun hmem => by
            obtain ⟨t, ht, heq⟩ := List.mem_map.1 hmem
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            have := hlt t (hsel_in_M t ht); exact hyz ⟨this.2.1, this.2.2⟩
        have h2 : (g2A.map (pairOf2A q)).count (y, z) = 0 :=
          List.count_eq_zero.2 fun hmem => by
            obtain ⟨g, hg, heq⟩ := List.mem_map.1 hmem
            obtain ⟨hg_mem, hg_2A⟩ := List.mem_filter.1 hg
            rcases hgroup_class g hg_mem with ⟨x, y', z', hx, hy', hz', _, h1D | h1A⟩ |
                ⟨y', z', hy', hz', h2A | h2D⟩
            · simp [(shape_1D hx hy' hz' h1D).2.2.1] at hg_2A
            · simp [(shape_1A hx hy' hz' h1A).2.2.1] at hg_2A
            · rw [(shape_2A hy' hz' h2A).2.2.2] at heq
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hyz ⟨hy', hz'⟩
            · simp [(shape_2D hy' hz' h2D).2.2] at hg_2A
        rw [h1, h2]
    -- 4. Y-coordinate permutation via `elemYA q j`.
    have hY_perm : (sel.map fun t => t.2.1).Perm (List.range q) := by
      have hmap : (sel.map fun t => t.2.1).Perm ((g2A.map (pairOf2A q)).map Prod.fst) := by
        simpa only [List.map_map, Function.comp_def] using hpair_perm.map Prod.fst
      refine hmap.trans ?_
      rw [List.perm_iff_count]
      intro j
      by_cases hj : j < q
      · rw [List.Nodup.count List.nodup_range, ite_eq_left (List.mem_range.2 hj)]
        have uj := unpack_elemYA hj
        have hcnt_eq : ((g2A.map (pairOf2A q)).map Prod.fst).count j =
            (groups.map (List.count (elemYA q j))).sum := by
          have hg2 : ((g2A.map (pairOf2A q)).map Prod.fst).count j =
              (groups.map fun g => if is2A q g && ((pairOf2A q g).1 == j) then 1 else 0).sum := by
            dsimp only [g2A]
            rw [List.map_map, List.count_eq_countP, List.countP_map]
            exact countP_filter_eq_sum groups (is2A q) (fun g => (pairOf2A q g).1 == j)
          rw [hg2]; congr 1
          refine List.map_congr_left fun g hg => ?_
          rcases hgroup_class g hg with ⟨x, y', z', hx, hy', hz', _, h1D | h1A⟩ |
              ⟨y', z', hy', hz', h2A | h2D⟩
          · obtain ⟨_, _, hfa, _⟩ := shape_1D hx hy' hz' h1D
            have uW := unpack_elemWD hy' hz'; have uH := unpack_elemH hx hy' hz'
            have uP := unpack_elemPD hx
            have hne1 : elemWD q y' z' ≠ elemYA q j := ne_of_tag4 uW.2.2.2.2 uj.2.2.2.2 (by decide)
            have hne2 : elemH q x y' z' ≠ elemYA q j := ne_of_tag4 uH.2.2.2.2 uj.2.2.2.2 (by decide)
            have hne3 : elemPD q x ≠ elemYA q j := ne_of_tag4 uP.2.2.2.2 uj.2.2.2.2 (by decide)
            rw [hfa, Bool.false_and, h1D.count_eq, count_triple_zero hne1 hne2 hne3]; rfl
          · obtain ⟨_, _, hfa, _⟩ := shape_1A hx hy' hz' h1A
            have uW := unpack_elemWA hy' hz'; have uH := unpack_elemH hx hy' hz'
            have uP := unpack_elemPA hx
            have hne1 : elemWA q y' z' ≠ elemYA q j := ne_of_tag4 uW.2.2.2.2 uj.2.2.2.2 (by decide)
            have hne2 : elemH q x y' z' ≠ elemYA q j := ne_of_tag4 uH.2.2.2.2 uj.2.2.2.2 (by decide)
            have hne3 : elemPA q x ≠ elemYA q j := ne_of_tag4 uP.2.2.2.2 uj.2.2.2.2 (by decide)
            rw [hfa, Bool.false_and, h1A.count_eq, count_triple_zero hne1 hne2 hne3]; rfl
          · obtain ⟨_, _, ht2, hp2⟩ := shape_2A hy' hz' h2A
            have uW := unpack_elemWA hy' hz'; have uY := unpack_elemYA hy'
            have uZ := unpack_elemZA hz'
            have hne1 : elemWA q y' z' ≠ elemYA q j := ne_of_tag4 uW.2.2.2.2 uj.2.2.2.2 (by decide)
            have hne3 : elemZA q z' ≠ elemYA q j := ne_of_tag4 uZ.2.2.2.2 uj.2.2.2.2 (by decide)
            rw [ht2, Bool.true_and, hp2, h2A.count_eq]
            by_cases hyj : y' = j
            · subst hyj; rw [beq_self_eq_true, count_triple_snd hne1 hne3]; rfl
            · have hne2 : elemYA q y' ≠ elemYA q j := fun heq => hyj (by
                have h := congrArg (unpack2 q) heq; rw [uY.2.2.1, uj.2.2.1] at h; exact h)
              rw [beq_false_of_ne hyj, count_triple_zero hne1 hne2 hne3]; rfl
          · obtain ⟨_, _, hfa⟩ := shape_2D hy' hz' h2D
            have uW := unpack_elemWD hy' hz'; have uY := unpack_elemYD hy'
            have uZ := unpack_elemZD hz'
            have hne1 : elemWD q y' z' ≠ elemYA q j := ne_of_tag4 uW.2.2.2.2 uj.2.2.2.2 (by decide)
            have hne2 : elemYD q y' ≠ elemYA q j := ne_of_tag0 uY.1 uj.1 (by decide)
            have hne3 : elemZD q z' ≠ elemYA q j := ne_of_tag4 uZ.2.2.2.2 uj.2.2.2.2 (by decide)
            rw [hfa, Bool.false_and, h2D.count_eq, count_triple_zero hne1 hne2 hne3]; rfl
        rw [hcnt_eq, hflat_cnt, hSyA j hj]
      · rw [List.count_eq_zero.2 (show j ∉ List.range q by simpa using hj), ← hmap.count_eq]
        refine List.count_eq_zero.2 fun hmem => ?_
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hmem
        exact hj (hlt t (hsel_in_M t ht)).2.1
    -- 5. Z-coordinate permutation via `elemZA q k`.
    have hZ_perm : (sel.map fun t => t.2.2).Perm (List.range q) := by
      have hmap : (sel.map fun t => t.2.2).Perm ((g2A.map (pairOf2A q)).map Prod.snd) := by
        simpa only [List.map_map, Function.comp_def] using hpair_perm.map Prod.snd
      refine hmap.trans ?_
      rw [List.perm_iff_count]
      intro k
      by_cases hk : k < q
      · rw [List.Nodup.count List.nodup_range, ite_eq_left (List.mem_range.2 hk)]
        have uk := unpack_elemZA hk
        have hcnt_eq : ((g2A.map (pairOf2A q)).map Prod.snd).count k =
            (groups.map (List.count (elemZA q k))).sum := by
          have hg2 : ((g2A.map (pairOf2A q)).map Prod.snd).count k =
              (groups.map fun g => if is2A q g && ((pairOf2A q g).2 == k) then 1 else 0).sum := by
            dsimp only [g2A]
            rw [List.map_map, List.count_eq_countP, List.countP_map]
            exact countP_filter_eq_sum groups (is2A q) (fun g => (pairOf2A q g).2 == k)
          rw [hg2]; congr 1
          refine List.map_congr_left fun g hg => ?_
          rcases hgroup_class g hg with ⟨x, y', z', hx, hy', hz', _, h1D | h1A⟩ |
              ⟨y', z', hy', hz', h2A | h2D⟩
          · obtain ⟨_, _, hfa, _⟩ := shape_1D hx hy' hz' h1D
            have uW := unpack_elemWD hy' hz'; have uH := unpack_elemH hx hy' hz'
            have uP := unpack_elemPD hx
            have hne1 : elemWD q y' z' ≠ elemZA q k := ne_of_tag4 uW.2.2.2.2 uk.2.2.2.2 (by decide)
            have hne2 : elemH q x y' z' ≠ elemZA q k := ne_of_tag4 uH.2.2.2.2 uk.2.2.2.2 (by decide)
            have hne3 : elemPD q x ≠ elemZA q k := ne_of_tag4 uP.2.2.2.2 uk.2.2.2.2 (by decide)
            rw [hfa, Bool.false_and, h1D.count_eq, count_triple_zero hne1 hne2 hne3]; rfl
          · obtain ⟨_, _, hfa, _⟩ := shape_1A hx hy' hz' h1A
            have uW := unpack_elemWA hy' hz'; have uH := unpack_elemH hx hy' hz'
            have uP := unpack_elemPA hx
            have hne1 : elemWA q y' z' ≠ elemZA q k := ne_of_tag4 uW.2.2.2.2 uk.2.2.2.2 (by decide)
            have hne2 : elemH q x y' z' ≠ elemZA q k := ne_of_tag4 uH.2.2.2.2 uk.2.2.2.2 (by decide)
            have hne3 : elemPA q x ≠ elemZA q k := ne_of_tag4 uP.2.2.2.2 uk.2.2.2.2 (by decide)
            rw [hfa, Bool.false_and, h1A.count_eq, count_triple_zero hne1 hne2 hne3]; rfl
          · obtain ⟨_, _, ht2, hp2⟩ := shape_2A hy' hz' h2A
            have uW := unpack_elemWA hy' hz'; have uY := unpack_elemYA hy'
            have uZ := unpack_elemZA hz'
            have hne1 : elemWA q y' z' ≠ elemZA q k := ne_of_tag4 uW.2.2.2.2 uk.2.2.2.2 (by decide)
            have hne2 : elemYA q y' ≠ elemZA q k := ne_of_tag4 uY.2.2.2.2 uk.2.2.2.2 (by decide)
            rw [ht2, Bool.true_and, hp2, h2A.count_eq]
            by_cases hzk : z' = k
            · subst hzk; rw [beq_self_eq_true, count_triple_thd hne1 hne2]; rfl
            · have hne3 : elemZA q z' ≠ elemZA q k := fun heq => hzk (by
                have h := congrArg (unpack1 q) heq; rw [uZ.2.1, uk.2.1] at h; exact h)
              rw [beq_false_of_ne hzk, count_triple_zero hne1 hne2 hne3]; rfl
          · obtain ⟨_, _, hfa⟩ := shape_2D hy' hz' h2D
            have uW := unpack_elemWD hy' hz'; have uY := unpack_elemYD hy'
            have uZ := unpack_elemZD hz'
            have hne1 : elemWD q y' z' ≠ elemZA q k := ne_of_tag4 uW.2.2.2.2 uk.2.2.2.2 (by decide)
            have hne2 : elemYD q y' ≠ elemZA q k := ne_of_tag4 uY.2.2.2.2 uk.2.2.2.2 (by decide)
            have hne3 : elemZD q z' ≠ elemZA q k := ne_of_tag0 uZ.1 uk.1 (by decide)
            rw [hfa, Bool.false_and, h2D.count_eq, count_triple_zero hne1 hne2 hne3]; rfl
        rw [hcnt_eq, hflat_cnt, hSzA k hk]
      · rw [List.count_eq_zero.2 (show k ∉ List.range q by simpa using hk), ← hmap.count_eq]
        refine List.count_eq_zero.2 fun hmem => ?_
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hmem
        exact hk (hlt t (hsel_in_M t ht)).2.2
    exact ⟨hlt, sel, hsel_in_M, hX_perm, hY_perm, hZ_perm⟩
  · exfalso
    have h1 : threeDMToThreePartition ⟨q, M⟩ = [1] := threeDMToThreePartition_of_invalid hv
    rw [h1] at h
    obtain ⟨k, _, hk, hlen, _⟩ := h
    simp at hlen; omega

/-! ### 4. Main Strong NP-Hardness Theorem for Strict 3-Partition -/

/-- Exact yes/no equivalence for `threeDMToThreePartition`. -/
theorem threeDMToThreePartition_mem_iff (inst : ThreeDMInstance) :
    threeDMToThreePartition inst ∈ ThreePartitionStrict ↔ inst ∈ ThreeDM :=
  ⟨threeDM_of_threePartition, threePartition_of_threeDM⟩

/-- Unary `ThreeDM` polynomial-time reduces to unary `ThreePartitionStrict`. -/
theorem polyTimeReducible_threeDM_threePartitionStrict :
    PolyTimeReducible encThreeDMUnary (encList encUnary) ThreeDM ThreePartitionStrict :=
  ⟨threeDMToThreePartition, computableInPolyTime_threeDMToThreePartition,
    fun inst => (threeDMToThreePartition_mem_iff inst).symm⟩

/-- **Strong NP-hardness of Strict 3-Partition**: `ThreePartitionStrict` is NP-hard under the
unary list encoding `encList encUnary`. -/
theorem threePartitionStrict_npHard : NPHard (encList encUnary) ThreePartitionStrict :=
  threeDM_npHard.trans polyTimeReducible_threeDM_threePartitionStrict

end Papers.arxiv_2511_16812
