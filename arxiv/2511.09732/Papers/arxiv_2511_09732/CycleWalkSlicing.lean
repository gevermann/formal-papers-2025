module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrin E. Ruth, Maria K. Cameron, "Theory
   and algorithms for clusters of cycles in graphs for material networks", arXiv:2511.09732,
   https://arxiv.org/abs/2511.09732v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09732.CycleIntersection

import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks

/-!
# Walk Slicing, Cycle Phase Indexing, and Exchange-Cycle Splitting Helpers

This module provides reusable walk-slicing, shortest-path cycle-index distance, rectangular
phase-shift, and exchange-cycle splitting lemmas used to prove `Thm:MCB_Intersect` (Appendix B.2)
and `Thm:MCB_Pair_Swap` in Perrin E. Ruth and Maria K. Cameron, *Theory and algorithms for
clusters of cycles in graphs for material networks* (`arXiv:2511.09732v1`).

## Main declarations

* `sliceWalk`, `length_sliceWalk`, `edges_sliceWalk`, `support_tail_sliceWalk`,
  `sliceWalk_isPath`, `mem_support_tail_sliceWalk_iff`: contiguous subwalk extraction on closed
  cycle walks.
* `cycleWalk_dist_getVert`, `rectPhase`, `cycleWalk_kv_eq_dist`, `phase_shift_index_eq`:
  exact cycle distance along a relevant simple cycle and rectangular-embedding phase index-shift
  identities.
* `shorter_exchange_contradiction`, `decomp_ce_sum_eq`, `decomp_cycleLength_add_ce`,
  `nilStitch_of_cycle`, `fin2Walk`, `cycle_split_u_v`, `fin2Stitch_of_cycle`: exchange-cycle
  identities and `k = 1, 2` cycle-stitching constructions.
-/

public section

namespace Papers.arxiv_2511_09732

open SimpleGraph Finset

section WalkSlicingAndCycleHelpers

variable {V : Type*} {G : SimpleGraph V}

private lemma zmod2_add_self_cws {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h := add_smul (1 : ZMod 2) 1 x
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11, zero_smul, one_smul] at h; exact h.symm

lemma list_take_drop_disjoint_of_le {α : Type*} {l : List α} (hnd : l.Nodup)
    {a₁ b₁ a₂ b₂ : ℕ} (hb : b₁ ≤ a₂) :
    ((l.drop a₁).take (b₁ - a₁)).Disjoint ((l.drop a₂).take (b₂ - a₂)) := by
  have hnd' := hnd; rw [← List.take_append_drop b₁ l, List.nodup_append] at hnd'
  intro x hx1 hx2; rw [← List.drop_take] at hx1; have hx2d := List.mem_of_mem_take hx2
  rw [show a₂ = b₁ + (a₂ - b₁) from by omega, ← List.drop_drop] at hx2d
  exact List.disjoint_iff_ne.mpr hnd'.2.2 (List.mem_of_mem_drop hx1) (List.mem_of_mem_drop hx2d)

lemma walk_length_one_eq {x y : V} {p q : G.Walk x y}
    (hp : p.length = 1) (hq : q.length = 1) : p = q := by
  cases p with
  | nil => simp at hp
  | cons _ r₁ => cases r₁ with | cons _ _ => simp at hp | nil =>
    cases q with | nil => simp at hq | cons _ r₂ =>
      cases r₂ with | nil => rfl | cons _ _ => simp at hq

lemma walk_support_tail_mem_iff {u v : V} (p : G.Walk u v) (x : V) :
    x ∈ p.support.tail ↔ ∃ n : ℕ, 0 < n ∧ n ≤ p.length ∧ p.getVert n = x := by
  constructor
  · intro hx; obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hx
    have : p.support.tail.length = p.length := by rw [List.length_tail, p.length_support]; simp
    exact ⟨i + 1, Nat.succ_pos i, by omega,
      by rwa [p.getVert_eq_support_getElem (by omega), ← List.getElem_tail]⟩
  · rintro ⟨n, hn0, hnle, hnx⟩; rw [p.getVert_eq_support_getElem hnle] at hnx
    refine List.mem_iff_getElem.mpr ⟨n - 1, by rw [List.length_tail, p.length_support]; omega, ?_⟩
    rw [List.getElem_tail]; simpa [Nat.sub_add_cancel hn0] using hnx

lemma exists_mem_edges_of_mem_support {u v : V} {w : G.Walk u v} (hnil : ¬ w.Nil)
    {x : V} (hx : x ∈ w.support) : ∃ e ∈ w.edges, x ∈ e := by
  classical obtain ⟨n, hnx, hnl⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have hpos := Walk.not_nil_iff_lt_length.mp hnil
  by_cases hn : n < w.length
  · exact ⟨s(w.getVert n, w.getVert (n + 1)),
      (Walk.mk_mem_edges_iff_exists w).mpr ⟨n, hn, rfl⟩, hnx ▸ Sym2.mem_mk_left _ _⟩
  · have : n = w.length := by omega
    subst this; exact ⟨s(w.getVert (w.length - 1), w.getVert w.length),
      (Walk.mk_mem_edges_iff_exists w).mpr
        ⟨w.length - 1, by omega, by rw [Nat.sub_add_cancel hpos]⟩, hnx ▸ Sym2.mem_mk_right _ _⟩

/-- Contiguous subwalk of a closed walk `w` between step indices `a ≤ b`. -/
def sliceWalk {u : V} (w : G.Walk u u) (a b : ℕ) (hab : a ≤ b) :
    G.Walk (w.getVert a) (w.getVert b) :=
  ((w.drop a).take (b - a)).copy (by simp) (by simp [Nat.add_sub_cancel' hab])

lemma length_sliceWalk {u : V} (w : G.Walk u u) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ w.length) : (sliceWalk w a b hab).length = b - a := by
  rw [sliceWalk, Walk.length_copy, Walk.take_length, Walk.drop_length]; omega

lemma edges_sliceWalk {u : V} (w : G.Walk u u) {a b : ℕ} (hab : a ≤ b) :
    (sliceWalk w a b hab).edges = (w.edges.drop a).take (b - a) := by
  rw [sliceWalk, Walk.edges_copy, Walk.edges_take, Walk.edges_drop]

lemma support_tail_sliceWalk {u : V} (w : G.Walk u u) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ w.length) :
    (sliceWalk w a b hab).support.tail = (w.support.tail.drop a).take (b - a) := by
  rw [sliceWalk, Walk.support_copy, Walk.support_take, Walk.drop_support_eq_support_drop_min,
    min_eq_left (hab.trans hb)]
  have h1 : ∀ (l : List V) (k : ℕ), (l.take (k + 1)).tail = l.tail.take k :=
    fun l _ ↦ by cases l <;> simp
  rw [h1, List.tail_drop, ← List.drop_one, List.drop_drop, Nat.add_comm]

lemma sliceWalk_isPath {u : V} {w : G.Walk u u} (hw : w.IsCycle) {a b : ℕ}
    (hab : a ≤ b) (hlt : b - a < w.length) : (sliceWalk w a b hab).IsPath := by
  rw [sliceWalk, Walk.isPath_copy]
  by_cases ha : a = 0
  · subst ha; refine ((w.drop 0).take (b - 0)).isPath_def.mpr ?_
    rw [Walk.support_take]
    simpa [Walk.support_take] using (hw.isPath_take (by omega)).support_nodup
  · exact (hw.isPath_drop (Nat.pos_of_ne_zero ha)).take (b - a)

lemma mem_support_tail_sliceWalk_iff {u : V} (w : G.Walk u u) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ w.length) (x : V) :
    x ∈ (sliceWalk w a b hab).support.tail ↔
      ∃ n : ℕ, 0 < n ∧ n ≤ b - a ∧ w.getVert (a + n) = x := by
  rw [sliceWalk, Walk.support_copy, walk_support_tail_mem_iff]
  constructor
  · rintro ⟨n, hn0, hnle, hget⟩
    rw [Walk.take_length, Walk.drop_length] at hnle
    rw [Walk.take_getVert, Walk.drop_getVert,
      min_eq_right (le_trans hnle (Nat.min_le_left _ _))] at hget
    exact ⟨n, hn0, le_trans hnle (Nat.min_le_left _ _), hget⟩
  · rintro ⟨n, hn0, hnle, hget⟩
    refine ⟨n, hn0, ?_, ?_⟩
    · rw [Walk.take_length, Walk.drop_length]; omega
    · rw [Walk.take_getVert, Walk.drop_getVert, min_eq_right hnle]; exact hget

lemma cycleWalk_mem_support_iff {γ : SimpleCycle G} {u : V} {w : G.Walk u u}
    (hw : w.IsCycle) (hγ : SimpleCycle.ofWalk w hw = γ) (x : V) :
    x ∈ w.support ↔ ∃ e ∈ γ.edges, x ∈ e := by
  have hm : ∀ e, e ∈ γ.edges ↔ e ∈ w.edges :=
    fun e ↦ by rw [← hγ, SimpleCycle.mem_edges_ofWalk_iff]
  exact ⟨fun hx ↦ let ⟨e, hew, hxe⟩ := exists_mem_edges_of_mem_support hw.not_nil hx
      ⟨e, (hm e).mpr hew, hxe⟩,
    fun ⟨e, heγ, hxe⟩ ↦ w.mem_support_of_mem_edges ((hm e).mp heγ) hxe⟩

lemma cycleWalk_exists_getVert {γ : SimpleCycle G} {u : V} {w : G.Walk u u}
    (hw : w.IsCycle) (hγ : SimpleCycle.ofWalk w hw = γ) {x : V}
    (hx : ∃ e ∈ γ.edges, x ∈ e) : ∃ i : Fin γ.length, w.getVert i.val = x := by
  have hlen : w.length = γ.length := by rw [← SimpleCycle.length_ofWalk w hw, hγ]
  obtain ⟨k, hkx, _⟩ :=
    Walk.mem_support_iff_exists_getVert.mp ((cycleWalk_mem_support_iff hw hγ x).mpr hx)
  by_cases hlt : k < γ.length
  · exact ⟨⟨k, hlt⟩, hkx⟩
  · rw [show k = w.length from by omega, Walk.getVert_length, ← Walk.getVert_zero w] at hkx
    exact ⟨⟨0, by have := γ.three_le_length; omega⟩, hkx⟩

lemma cycleWalk_dist_getVert [DecidableEq V] [Finite V] [Fintype G.edgeSet]
    {γ : SimpleCycle G} (hγrel : γ.toCycleSpace ∈ RelevantCycles G) {u : V} {w : G.Walk u u}
    (hw : w.IsCycle) (hγ : SimpleCycle.ofWalk w hw = γ) {i j : ℕ} (hij : i ≤ j)
    (hj : j < γ.length) :
    G.dist (w.getVert i) (w.getVert j) = min (j - i) (γ.length - (j - i)) := by
  have hlen : w.length = γ.length := by rw [← SimpleCycle.length_ofWalk w hw, hγ]
  have hmem_e : ∀ e ∈ w.edges, e ∈ γ.edges :=
    fun e he ↦ by rwa [← hγ, SimpleCycle.mem_edges_ofWalk_iff]
  by_cases heq : i = j
  · subst heq; simp
  let p₁ := sliceWalk w i j hij; let p₂ := ((w.drop j).append (w.take i)).reverse
  have hp₁_sub : ∀ e ∈ p₁.edges, e ∈ γ.edges := fun e he ↦ hmem_e _
    (by rw [edges_sliceWalk] at he; exact List.mem_of_mem_drop (List.mem_of_mem_take he))
  have hp₂_path : p₂.IsPath := by
    refine Walk.IsPath.reverse ?_
    rw [Walk.isPath_def, Walk.support_append, Walk.drop_support_eq_support_drop_min,
      min_eq_left (by omega), Walk.support_take,
      show (w.support.take (i + 1)).tail = w.support.tail.take i from by cases w.support <;> simp,
      show w.support.drop j = w.support.tail.drop (j - 1) from by
        conv_lhs => rw [← List.cons_head_tail w.support_ne_nil,
          show j = (j - 1) + 1 from by omega, List.drop_succ_cons]]
    have hnd := hw.support_nodup
    rw [← List.take_append_drop i w.support.tail, List.nodup_append] at hnd
    refine List.nodup_append.mpr ⟨hw.support_nodup.sublist (List.drop_sublist _ _),
      hw.support_nodup.sublist (List.take_sublist _ _), fun x hx y hy hxy ↦ ?_⟩
    subst hxy; rw [show w.support.tail.drop (j - 1) = (w.support.tail.drop i).drop (j - 1 - i)
      from by rw [List.drop_drop, Nat.add_sub_cancel' (by omega)]] at hx
    exact hnd.2.2 x hy x (List.mem_of_mem_drop hx) rfl
  have hp₂_len : p₂.length = γ.length - (j - i) := by
    dsimp only [p₂]
    rw [Walk.length_reverse, Walk.length_append, Walk.drop_length, Walk.take_length]
    omega
  have hp₂_sub : ∀ e ∈ p₂.edges, e ∈ γ.edges := fun e he ↦ hmem_e _ (by
    rw [Walk.edges_reverse, List.mem_reverse, Walk.edges_append, List.mem_append, Walk.edges_drop,
      Walk.edges_take] at he; exact he.elim List.mem_of_mem_drop List.mem_of_mem_take)
  by_cases hhalf : 2 * (j - i) ≤ γ.length
  · rw [← shortest_path_of_le_half_length hγrel p₁ (sliceWalk_isPath hw hij (by omega))
      hp₁_sub (by rw [length_sliceWalk w hij (by omega)]; omega),
      length_sliceWalk w hij (by omega), min_eq_left (by omega)]
  · rw [← shortest_path_of_le_half_length hγrel p₂ hp₂_path hp₂_sub (by omega),
      hp₂_len, min_eq_right (by omega)]

end WalkSlicingAndCycleHelpers

section PhaseShiftLemmas

variable {V : Type*} {G : SimpleGraph V}

private lemma rectOrderKey_eq (d : ℕ) (p : ℕ × ℕ) :
    rectOrderKey d p =
      if p.1 + p.2 = d then toLex (0, (p.1 : ℤ))
      else if p.1 = p.2 + d then toLex (1, (p.1 : ℤ))
      else if p.2 < p.1 + d ∧ p.1 < p.2 + d then toLex (2, (p.2 : ℤ) - (p.1 : ℤ))
      else toLex (3, -((p.1 : ℤ) + (p.2 : ℤ))) := rfl

/-- Boundary phase (`0, 1, 2, 3`) of the rectangular distance-embedding order key. -/
def rectPhase (d : ℕ) (p : ℕ × ℕ) : ℤ := (ofLex (rectOrderKey d p)).1

lemma cycleWalk_kv_eq_dist [DecidableEq V] [Finite V] [Fintype G.edgeSet]
    {γ : SimpleCycle G} (hγrel : γ.toCycleSpace ∈ RelevantCycles G) {u v : V}
    (hv : ∃ e ∈ γ.edges, v ∈ e) (huv : u ≠ v) (hd2 : 2 * G.dist u v < γ.length)
    {w : G.Walk u u} (hw : w.IsCycle) (hγw : SimpleCycle.ofWalk w hw = γ)
    (hmono : StrictMono (fun i : Fin γ.length ↦
      rectOrderKey (G.dist u v) (distanceEmbedding G u v (w.getVert i.val)))) :
    w.getVert (G.dist u v) = v ∧ 0 < G.dist u v ∧ G.dist u v < γ.length := by
  obtain ⟨kv, hkv⟩ := cycleWalk_exists_getVert hw hγw hv
  have hk_pos : 0 < kv.val := Nat.pos_of_ne_zero fun h0 ↦ huv (by simpa [h0] using hkv)
  have hdist_vu : G.dist u v = min kv.val (γ.length - kv.val) := by
    have h := cycleWalk_dist_getVert hγrel hw hγw (Nat.zero_le kv.val) kv.isLt
    rwa [Walk.getVert_zero, hkv, Nat.sub_zero] at h
  have hd_pos : 0 < G.dist u v := by have := kv.isLt; omega
  have hkv_eq : kv.val = G.dist u v := by
    rcases min_cases kv.val (γ.length - kv.val) with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact hm.symm.trans hdist_vu.symm
    · have hkval : kv.val = γ.length - G.dist u v := by have := kv.isLt; omega
      have hlt_key := hmono (Fin.lt_def.mpr (by change 1 < kv.val; omega) :
        (⟨1, by omega⟩ : Fin γ.length) < kv)
      have hkv_key : rectOrderKey (G.dist u v) (distanceEmbedding G u v (w.getVert kv.val)) =
          toLex (0, (G.dist u v : ℤ)) := by
        rw [hkv, distanceEmbedding_def, SimpleGraph.dist_self, SimpleGraph.dist_comm,
          rectOrderKey_eq]; simp
      have h1u : G.dist (w.getVert 1) u = 1 := by
        have h := cycleWalk_dist_getVert hγrel hw hγw (Nat.zero_le 1) (by omega)
        rw [Walk.getVert_zero, Nat.sub_zero, SimpleGraph.dist_comm] at h
        rw [h, min_eq_left (by omega)]
      have h1v : G.dist u v ≤ G.dist (w.getVert 1) v := by
        have h := cycleWalk_dist_getVert hγrel hw hγw (by omega : 1 ≤ kv.val) kv.isLt
        rw [hkv, hkval] at h; rw [h]; exact le_min (by omega) (by omega)
      dsimp only at hlt_key
      rw [hkv_key, distanceEmbedding_def, h1u, rectOrderKey_eq] at hlt_key
      split_ifs at hlt_key <;> try omega
      all_goals (rw [Prod.Lex.toLex_lt_toLex] at hlt_key; rcases hlt_key with h | ⟨h, _⟩
        <;> [omega; simp at h])
  exact ⟨hkv_eq ▸ hkv, hd_pos, by omega⟩

private lemma cycleWalk_rectPhase_index [DecidableEq V] [Finite V] [Fintype G.edgeSet]
    {γ : SimpleCycle G} (hγrel : γ.toCycleSpace ∈ RelevantCycles G) {u v : V}
    (hv : ∃ e ∈ γ.edges, v ∈ e) (huv : u ≠ v) (hd2 : 2 * G.dist u v < γ.length)
    {w : G.Walk u u} (hw : w.IsCycle) (hγw : SimpleCycle.ofWalk w hw = γ)
    (hmono : StrictMono (fun i : Fin γ.length ↦
      rectOrderKey (G.dist u v) (distanceEmbedding G u v (w.getVert i.val))))
    (i : Fin γ.length) :
    let d := G.dist u v; let p := distanceEmbedding G u v (w.getVert i.val)
    (rectPhase d p = 3 ↔ γ.length + 2 * d ≤ 2 * i.val) ∧
    (rectPhase d p = 2 → p.1 + p.2 = γ.length - d) ∧
    (i.val = if rectPhase d p = 3 then γ.length - p.1
      else if rectPhase d p = 2 then p.2 + d else p.1) := by
  obtain ⟨hdv, hd_pos, hd_lt⟩ := cycleWalk_kv_eq_dist hγrel hv huv hd2 hw hγw hmono
  intro d p; have hi_lt := i.isLt
  have ha : p.1 = min i.val (γ.length - i.val) := by
    have h := cycleWalk_dist_getVert hγrel hw hγw (Nat.zero_le i.val) hi_lt
    rwa [Walk.getVert_zero, Nat.sub_zero, SimpleGraph.dist_comm] at h
  have hb_ge : d ≤ i.val → p.2 = min (i.val - d) (γ.length - (i.val - d)) := fun hid ↦ by
    have h := cycleWalk_dist_getVert hγrel hw hγw hid hi_lt; rwa [hdv, SimpleGraph.dist_comm] at h
  have hph_of : ∀ (a b : ℕ) (k : ℤ), p.1 = a → p.2 = b →
      (if a + b = d then (0 : ℤ) else if a = b + d then 1 else if b < a + d ∧ a < b + d then 2
      else 3) = k → rectPhase d p = k := fun a b k h1 h2 hk ↦ by
    dsimp only [rectPhase]; rw [rectOrderKey_eq, h1, h2]; split_ifs at hk ⊢ <;> simpa using hk
  by_cases h0 : i.val ≤ d
  · have hb0 : p.2 = d - i.val := by
      have h := cycleWalk_dist_getVert hγrel hw hγw h0 hd_lt; rw [hdv] at h
      change (distanceEmbedding G u v (w.getVert i.val)).2 = d - i.val
      rw [distanceEmbedding_def, h, min_eq_left (by omega)]
    have ha0 : p.1 = i.val := by rw [ha, min_eq_left (by omega)]
    rw [hph_of i.val (d - i.val) 0 ha0 hb0 (by split_ifs <;> first | rfl | omega), ha0]
    exact ⟨⟨fun h ↦ by norm_num at h, fun h ↦ by omega⟩, fun h ↦ by norm_num at h, by simp⟩
  · by_cases h1 : 2 * i.val ≤ γ.length
    · have ha1 : p.1 = i.val := by rw [ha, min_eq_left (by omega)]
      have hb1 : p.2 = i.val - d := by rw [hb_ge (by omega), min_eq_left (by omega)]
      rw [hph_of i.val (i.val - d) 1 ha1 hb1 (by split_ifs <;> first | rfl | omega), ha1]
      exact ⟨⟨fun h ↦ by norm_num at h, fun h ↦ by omega⟩, fun h ↦ by norm_num at h, by simp⟩
    · by_cases h2 : 2 * i.val < γ.length + 2 * d
      · have ha2 : p.1 = γ.length - i.val := by rw [ha, min_eq_right (by omega)]
        have hb2 : p.2 = i.val - d := by rw [hb_ge (by omega), min_eq_left (by omega)]
        rw [hph_of _ _ 2 ha2 hb2 (by split_ifs <;> first | rfl | omega), hb2]
        exact ⟨⟨fun h ↦ by norm_num at h, fun h ↦ by omega⟩, fun _ ↦ by omega, by simp; omega⟩
      · have ha3 : p.1 = γ.length - i.val := by rw [ha, min_eq_right (by omega)]
        have hb3 : p.2 = γ.length + d - i.val := by
          rw [hb_ge (by omega), min_eq_right (by omega)]; omega
        rw [hph_of _ _ 3 ha3 hb3 (by split_ifs <;> first | rfl | omega), ha3]
        exact ⟨⟨fun _ ↦ by omega, fun _ ↦ rfl⟩, fun h ↦ by norm_num at h, by simp; omega⟩

lemma phase_shift_index_eq [DecidableEq V] [Finite V] [Fintype G.edgeSet]
    {γ₁ γ₂ : SimpleCycle G} (hγ₁rel : γ₁.toCycleSpace ∈ RelevantCycles G)
    (hγ₂rel : γ₂.toCycleSpace ∈ RelevantCycles G) (hlen : γ₁.length ≤ γ₂.length)
    {u v : V} (hv₁ : ∃ e ∈ γ₁.edges, v ∈ e) (hv₂ : ∃ e ∈ γ₂.edges, v ∈ e)
    (huv : u ≠ v) (hd2 : 2 * G.dist u v < γ₁.length)
    {w₁ w₂ : G.Walk u u} (hw₁ : w₁.IsCycle) (hw₂ : w₂.IsCycle)
    (hγ₁w : SimpleCycle.ofWalk w₁ hw₁ = γ₁) (hγ₂w : SimpleCycle.ofWalk w₂ hw₂ = γ₂)
    (hmono₁ : StrictMono (fun i : Fin γ₁.length ↦
      rectOrderKey (G.dist u v) (distanceEmbedding G u v (w₁.getVert i.val))))
    (hmono₂ : StrictMono (fun i : Fin γ₂.length ↦
      rectOrderKey (G.dist u v) (distanceEmbedding G u v (w₂.getVert i.val))))
    {x : V} {i₁ : Fin γ₁.length} {i₂ : Fin γ₂.length}
    (hx₁ : w₁.getVert i₁.val = x) (hx₂ : w₂.getVert i₂.val = x) :
    let d := G.dist u v; let isPh3 := decide (rectPhase d (distanceEmbedding G u v x) = 3)
    (isPh3 = true ↔ γ₁.length + 2 * d ≤ 2 * i₁.val) ∧
    (isPh3 = true ↔ γ₂.length + 2 * d ≤ 2 * i₂.val) ∧
    (i₂.val = if isPh3 then i₁.val + (γ₂.length - γ₁.length) else i₁.val) := by
  intro d isPh3
  have hp₁ := cycleWalk_rectPhase_index hγ₁rel hv₁ huv hd2 hw₁ hγ₁w hmono₁ i₁
  have hp₂ := cycleWalk_rectPhase_index hγ₂rel hv₂ huv (by omega) hw₂ hγ₂w hmono₂ i₂
  dsimp only at hp₁ hp₂; rw [hx₁] at hp₁; rw [hx₂] at hp₂
  refine ⟨(decide_eq_true_iff (p := _ = 3)).trans hp₁.1,
    (decide_eq_true_iff (p := _ = 3)).trans hp₂.1, ?_⟩
  have hi₁ := hp₁.2.2; have hi₂ := hp₂.2.2
  have hi1_lt := i₁.isLt; have hi2_lt := i₂.isLt; have h3len := γ₁.three_le_length
  by_cases h3 : rectPhase (G.dist u v) (distanceEmbedding G u v x) = 3
  · have hph : isPh3 = true := decide_eq_true h3; have hle1 := hp₁.1.mp h3
    simp only [hph, ↓reduceIte]; simp only [h3, ↓reduceIte] at hi₁ hi₂; omega
  · have hph : isPh3 = false := decide_eq_false h3
    simp only [hph, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : rectPhase (G.dist u v) (distanceEmbedding G u v x) = 2
    · have hsum1 := hp₁.2.1 h2; have hsum2 := hp₂.2.1 h2
      simp only [h2, ↓reduceIte] at hi₁ hi₂
      change (distanceEmbedding G u v x).1 + (distanceEmbedding G u v x).2 = γ₁.length - d
        at hsum1
      change (distanceEmbedding G u v x).1 + (distanceEmbedding G u v x).2 = γ₂.length - d
        at hsum2
      have hne3 : (2 : ℤ) ≠ 3 := by decide
      simp only [hne3, ↓reduceIte] at hi₁ hi₂; omega
    · simp only [h3, h2, ↓reduceIte] at hi₁ hi₂; omega

end PhaseShiftLemmas

section ExchangeCycleAndSplitHelpers

variable {V : Type*} {G : SimpleGraph V}

lemma mem_cycleVerts_inter_iff_edges [DecidableEq V] [Fintype V] [Fintype G.edgeSet]
    {γ₁ γ₂ : SimpleCycle G} (x : V) :
    x ∈ cycleVerts γ₁.toCycleSpace ∩ cycleVerts γ₂.toCycleSpace ↔
      (∃ e ∈ γ₁.edges, x ∈ e) ∧ (∃ e ∈ γ₂.edges, x ∈ e) := by
  simp [mem_cycleVerts_iff, cycleEdges_simpleCycle]

lemma cycleEdges_sum_eq_biUnion_of_disjoint [DecidableEq V] [Fintype G.edgeSet]
    {ι : Type*} (s : Finset ι) (f : ι → SimpleCycle G)
    (hdj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i).edges (f j).edges) :
    cycleEdges (∑ i ∈ s, (f i).toCycleSpace) = s.biUnion (fun i ↦ (f i).edges) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdj_a : ∀ i ∈ s, Disjoint (f a).edges (f i).edges := fun i hi ↦
      hdj a (mem_insert_self _ _) i (mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    rw [Finset.sum_insert ha, cycleEdges_add, cycleEdges_simpleCycle,
      ih (fun i hi j hj ↦ hdj i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)),
      Finset.biUnion_insert]
    ext e; simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_biUnion]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h1 ↦ Or.inr h1.1), fun h ↦ h.elim
      (fun h1 ↦ Or.inl ⟨h1, fun ⟨i, hi, hei⟩ ↦ Finset.disjoint_left.mp (hdj_a i hi) h1 hei⟩)
      (fun ⟨i, hi, hei⟩ ↦ Or.inr ⟨⟨i, hi, hei⟩,
        fun hae ↦ Finset.disjoint_left.mp (hdj_a i hi) hae hei⟩)⟩

lemma shorter_exchange_contradiction [DecidableEq V] [Finite V] [Fintype G.edgeSet]
    {γ₂ c : SimpleCycle G} (hγ₂rel : γ₂.toCycleSpace ∈ RelevantCycles G)
    (h1 : cycleLength (γ₂.toCycleSpace + c.toCycleSpace) < γ₂.length)
    (h2 : c.length < γ₂.length) : False := by
  have hrel := (mem_relevantCycles_iff_isIrreduciblyRelevant γ₂.toCycleSpace).mp hγ₂rel
  obtain ⟨Γ, _, hΓsum, hΓlen⟩ := exists_finset_simpleCycle_sum_eq (γ₂.toCycleSpace + c.toCycleSpace)
  let S : Finset G.cycleSpace := symmDiff {c.toCycleSpace} (Γ.image SimpleCycle.toCycleSpace)
  have hSsum : ∑ x ∈ S, x = γ₂.toCycleSpace := by
    rw [sum_symmDiff_zmod2, Finset.sum_singleton,
      Finset.sum_image (fun a _ b _ h ↦ SimpleCycle.toCycleSpace_injective h), hΓsum]
    calc c.toCycleSpace + (γ₂.toCycleSpace + c.toCycleSpace)
        = γ₂.toCycleSpace + (c.toCycleSpace + c.toCycleSpace) := by abel
      _ = γ₂.toCycleSpace := by rw [zmod2_add_self_cws, add_zero]
  refine hrel ⟨S, fun x hx ↦ ?_, hSsum⟩; rw [cycleLength_simpleCycle]
  rcases Finset.mem_symmDiff.mp hx with ⟨hx1, _⟩ | ⟨hx2, _⟩
  · rw [Finset.mem_singleton] at hx1; subst hx1; simpa using h2
  · obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hx2
    have hle := Finset.single_le_sum (f := fun γ : SimpleCycle G ↦ γ.length)
      (fun _ _ ↦ Nat.zero_le _) hδ
    rw [cycleLength_simpleCycle]; omega

lemma decomp_ce_sum_eq [DecidableEq V] [Fintype G.edgeSet]
    {γ₁ γ₂ : SimpleCycle G} (d₀ : CycleIntersectionDecomp G γ₁ γ₂)
    (hbne : ∀ i : Fin d₀.k, d₀.b i ≠ d₀.a (cycNext d₀.hk i)) :
    let ce : Fin d₀.k → SimpleCycle G := fun i ↦
      SimpleCycle.ofWalk ((d₀.Q₁ i).append (d₀.Q₂ i).reverse) (d₀.Q_union_isCycle i (hbne i))
    γ₁.toCycleSpace = γ₂.toCycleSpace + ∑ i : Fin d₀.k, (ce i).toCycleSpace := by
  intro ce
  have hce_ed : ∀ (i : Fin d₀.k) (e : Sym2 V),
      e ∈ (ce i).edges ↔ e ∈ (d₀.Q₁ i).edges ∨ e ∈ (d₀.Q₂ i).edges := fun i e ↦ by
    rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_append, List.mem_append, Walk.edges_reverse,
      List.mem_reverse]
  have hdj : ∀ i ∈ (Finset.univ : Finset (Fin d₀.k)), ∀ j ∈ (Finset.univ : Finset (Fin d₀.k)),
      i ≠ j → Disjoint (ce i).edges (ce j).edges := fun i _ j _ hij ↦ by
    rw [Finset.disjoint_left]; intro e hei hej
    rcases (hce_ed i e).mp hei with h1 | h1 <;> rcases (hce_ed j e).mp hej with h2 | h2
    · exact d₀.Q₁_edges_disjoint hij h1 h2
    · exact d₀.Q₁_Q₂_edges_disjoint i j h1 h2
    · exact d₀.Q₁_Q₂_edges_disjoint j i h2 h1
    · exact d₀.Q₂_edges_disjoint hij h1 h2
  rw [← cycleEdges_eq_iff, cycleEdges_add, cycleEdges_simpleCycle, cycleEdges_simpleCycle,
    cycleEdges_sum_eq_biUnion_of_disjoint Finset.univ ce hdj]
  ext e; simp only [Finset.mem_symmDiff, Finset.mem_biUnion, Finset.mem_univ, true_and, hce_ed]
  rw [d₀.mem_edges_left_iff e, d₀.mem_edges_right_iff e, d₀.w₁_eq, d₀.w₂_eq,
    mem_edges_stitchWalk_iff, mem_edges_stitchWalk_iff]
  constructor
  · rintro ⟨i, hi | hi⟩
    · exact Or.inl ⟨⟨i, Or.inl hi⟩, fun ⟨j, hj⟩ ↦
        hj.elim (d₀.P_Q₁_edges_disjoint i j hi) (d₀.P_Q₂_edges_disjoint i j hi)⟩
    · exact Or.inr ⟨⟨i, Or.inl hi⟩, fun ⟨j, hj⟩ ↦
        hj.elim (fun h ↦ d₀.P_Q₁_edges_disjoint j i h hi) (d₀.Q₁_Q₂_edges_disjoint i j hi)⟩
  · rintro (⟨⟨i, hi | hi⟩, hnot⟩ | ⟨⟨i, hi | hi⟩, hnot⟩)
    · exact ⟨i, Or.inl hi⟩
    · exact absurd ⟨i, Or.inr hi⟩ hnot
    · exact ⟨i, Or.inr hi⟩
    · exact absurd ⟨i, Or.inr hi⟩ hnot

lemma decomp_cycleLength_add_ce [DecidableEq V] [Fintype G.edgeSet]
    {γ₁ γ₂ : SimpleCycle G} (d₀ : CycleIntersectionDecomp G γ₁ γ₂) (i₀ : Fin d₀.k)
    (hne : d₀.b i₀ ≠ d₀.a (cycNext d₀.hk i₀)) :
    let ce := SimpleCycle.ofWalk ((d₀.Q₁ i₀).append (d₀.Q₂ i₀).reverse)
      (d₀.Q_union_isCycle i₀ hne)
    ce.length = (d₀.Q₁ i₀).length + (d₀.Q₂ i₀).length ∧
    cycleLength (γ₂.toCycleSpace + ce.toCycleSpace) + (d₀.Q₂ i₀).length =
      γ₂.length + (d₀.Q₁ i₀).length := by
  intro ce
  have hce_len : ce.length = (d₀.Q₁ i₀).length + (d₀.Q₂ i₀).length := by
    rw [SimpleCycle.length_ofWalk, Walk.length_append, Walk.length_reverse]
  have hce_ed : ∀ e, e ∈ ce.edges ↔ e ∈ (d₀.Q₁ i₀).edges ∨ e ∈ (d₀.Q₂ i₀).edges := fun e ↦ by
    rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_append, List.mem_append, Walk.edges_reverse,
      List.mem_reverse]
  have hinter : cycleEdges γ₂.toCycleSpace ∩ cycleEdges ce.toCycleSpace =
      (d₀.Q₂ i₀).edges.toFinset := by
    ext e; simp only [Finset.mem_inter, cycleEdges_simpleCycle, List.mem_toFinset]
    exact ⟨fun ⟨he2, hece⟩ ↦ ((hce_ed e).mp hece).elim
        (fun h1 ↦ absurd ((d₀.mem_edges_right_iff e).mp he2) (d₀.Q₁_edges_notMem_right i₀ h1)) id,
      fun h2 ↦ ⟨d₀.Q₂_edges_subset_right i₀ e h2, (hce_ed e).mpr (Or.inr h2)⟩⟩
  have hcard_inter : (cycleEdges γ₂.toCycleSpace ∩ cycleEdges ce.toCycleSpace).card =
      (d₀.Q₂ i₀).length := by
    rw [hinter, List.toFinset_card_of_nodup (d₀.Q₂_isTrail i₀).edges_nodup, Walk.length_edges]
  have hadd := cycleLength_add_add_two_mul_inter γ₂.toCycleSpace ce.toCycleSpace
  rw [cycleLength_simpleCycle, cycleLength_simpleCycle, hcard_inter, hce_len] at hadd
  exact ⟨hce_len, by omega⟩

lemma nilStitch_of_cycle {u : V} {γ : SimpleCycle G} {w : G.Walk u u} (hw : w.IsCycle)
    (hγ : SimpleCycle.ofWalk w hw = γ) :
    let a : Fin 1 → V := fun _ ↦ u
    let P : ∀ i : Fin 1, G.Walk (a i) (a i) := fun _ ↦ Walk.nil
    let Q : ∀ i : Fin 1, G.Walk (a i) (a (cycNext Nat.zero_lt_one i)) := fun _ ↦ w
    ∃ hst : (stitchWalk Nat.zero_lt_one P Q).IsCycle,
      SimpleCycle.ofWalk (stitchWalk Nat.zero_lt_one P Q) hst = γ := by
  intro a P Q
  have hst := isCycle_stitchWalk Nat.zero_lt_one P Q (fun _ ↦ Walk.IsPath.nil)
    (fun _ ↦ Walk.not_nil_iff_lt_length.mp hw.not_nil) (fun _ ↦ hw.isTrail)
    (fun _ ↦ hw.support_nodup) (fun _ _ h ↦ by simp [P] at h)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun _ _ h ↦ by simp [P] at h) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
  refine ⟨hst, ?_⟩; rw [← hγ]; apply SimpleCycle.ext; ext e
  rw [SimpleCycle.mem_edges_ofWalk_iff, SimpleCycle.mem_edges_ofWalk_iff, mem_edges_stitchWalk_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun hp ↦ by simp [P] at hp) id, fun h ↦ ⟨0, Or.inr h⟩⟩

/-- Two-segment cyclic walk constructor sending `0 ↦ p : u → v` and `1 ↦ q : v → u`. -/
def fin2Walk {u v : V} (p : G.Walk u v) (q : G.Walk v u) (i : Fin 2) :
    G.Walk (![u, v] i) (![u, v] (cycNext Nat.zero_lt_two i)) :=
  match i with
  | ⟨0, _⟩ => p.copy rfl (by
      change v = ![u, v] (cycNext Nat.zero_lt_two 0)
      rw [show cycNext Nat.zero_lt_two 0 = 1 from Fin.ext (by decide)]; rfl)
  | ⟨1, _⟩ => q.copy rfl (by
      change u = ![u, v] (cycNext Nat.zero_lt_two 1)
      rw [show cycNext Nat.zero_lt_two 1 = 0 from Fin.ext (by decide)]; rfl)

@[simp]
lemma fin2Walk_length_zero {u v : V} (p : G.Walk u v) (q : G.Walk v u) :
    (fin2Walk p q 0).length = p.length := by
  simp [fin2Walk]

@[simp]
lemma fin2Walk_length_one {u v : V} (p : G.Walk u v) (q : G.Walk v u) :
    (fin2Walk p q 1).length = q.length := by
  simp [fin2Walk]

lemma cycle_split_u_v [DecidableEq V] [Finite V] [Fintype G.edgeSet]
    {γ : SimpleCycle G} (hγrel : γ.toCycleSpace ∈ RelevantCycles G) {u v : V} (huv : u ≠ v)
    (hu : ∃ e ∈ γ.edges, u ∈ e) (hv : ∃ e ∈ γ.edges, v ∈ e) :
    ∃ (w : G.Walk u u) (hw : w.IsCycle) (p : G.Walk u v) (q : G.Walk v u),
      SimpleCycle.ofWalk w hw = γ ∧ w = p.append q ∧ p.IsPath ∧ q.IsPath ∧
      p.length = G.dist u v ∧ q.length = γ.length - G.dist u v := by
  obtain ⟨w₀, hw₀, hγw₀⟩ := exists_isCycle_of_mem_edges γ hu
  have hv_sup : v ∈ w₀.support := (cycleWalk_mem_support_iff hw₀ hγw₀ v).mpr hv
  let p₀ := w₀.takeUntil v hv_sup; let q₀ := w₀.dropUntil v hv_sup
  have hp₀_path := hw₀.isPath_takeUntil hv_sup; have hspec := w₀.take_spec hv_sup
  have hq₀_path : q₀.IsPath := by
    have hcr := hw₀.reverse; rw [← hspec, Walk.reverse_append] at hcr
    simpa using (hcr.isPath_of_append_left (Walk.not_nil_of_ne huv.symm)).reverse
  have hsum : p₀.length + q₀.length = γ.length := by
    have hlen := congrArg Walk.length hspec
    rwa [Walk.length_append, ← SimpleCycle.length_ofWalk w₀ hw₀, hγw₀] at hlen
  have hp₀_sub : ∀ e ∈ p₀.edges, e ∈ γ.edges := fun e he ↦ by
    rw [← hγw₀, SimpleCycle.mem_edges_ofWalk_iff]; exact Walk.edges_takeUntil_subset_edges _ _ he
  have hq₀_sub : ∀ e ∈ q₀.edges, e ∈ γ.edges := fun e he ↦ by
    rw [← hγw₀, SimpleCycle.mem_edges_ofWalk_iff]; exact Walk.edges_dropUntil_subset_edges _ _ he
  by_cases hle : p₀.length ≤ q₀.length
  · have hp := shortest_path_of_le_half_length hγrel p₀ hp₀_path hp₀_sub (by omega)
    exact ⟨w₀, hw₀, p₀, q₀, hγw₀, hspec.symm, hp₀_path, hq₀_path, hp, by omega⟩
  · have hd := shortest_path_of_le_half_length hγrel q₀.reverse hq₀_path.reverse
      (fun e he ↦ hq₀_sub e (by rwa [Walk.edges_reverse, List.mem_reverse] at he))
      (by rw [Walk.length_reverse]; omega)
    rw [Walk.length_reverse] at hd
    exact ⟨w₀.reverse, hw₀.reverse, q₀.reverse, p₀.reverse,
      by rw [SimpleCycle.ofWalk_reverse w₀ hw₀, hγw₀], by rw [← hspec, Walk.reverse_append],
      hq₀_path.reverse, hp₀_path.reverse,
      by rw [Walk.length_reverse, hd], by rw [Walk.length_reverse]; omega⟩

lemma fin2Stitch_of_cycle {u v : V} {γ : SimpleCycle G} {w : G.Walk u u} (hw : w.IsCycle)
    (hγ : SimpleCycle.ofWalk w hw = γ) (huv : u ≠ v) {p : G.Walk u v} {q : G.Walk v u}
    (happ : w = p.append q) (hp : p.IsPath) (hq : q.IsPath) :
    let a : Fin 2 → V := ![u, v]; let P : ∀ i : Fin 2, G.Walk (a i) (a i) := fun _ ↦ Walk.nil
    let Q := fin2Walk p q
    ∃ hst : (stitchWalk Nat.zero_lt_two P Q).IsCycle,
      SimpleCycle.ofWalk (stitchWalk Nat.zero_lt_two P Q) hst = γ ∧
      (∀ i : Fin 2, 0 < (Q i).length) ∧ (∀ i : Fin 2, (Q i).IsPath) := by
  intro a P Q
  have hed : p.edges.Disjoint q.edges := by
    have hnd := (happ ▸ hw).isTrail.edges_nodup; rw [Walk.edges_append, List.nodup_append] at hnd
    exact List.disjoint_iff_ne.mpr hnd.2.2
  have htd : p.support.tail.Disjoint q.support.tail := by
    have hnd := (happ ▸ hw).support_nodup; rw [Walk.tail_support_append, List.nodup_append] at hnd
    exact List.disjoint_iff_ne.mpr hnd.2.2
  have hpos : ∀ i : Fin 2, 0 < (Q i).length := fun i ↦ match i with
    | ⟨0, _⟩ => by simpa [Q, fin2Walk] using Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huv)
    | ⟨1, _⟩ => by
      simpa [Q, fin2Walk] using Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huv.symm)
  have hpath : ∀ i : Fin 2, (Q i).IsPath := fun i ↦ match i with
    | ⟨0, _⟩ => by simpa [Q, fin2Walk] using hp
    | ⟨1, _⟩ => by simpa [Q, fin2Walk] using hq
  have h0e : (Q 0).edges = p.edges := by dsimp [Q, fin2Walk]; rw [Walk.edges_copy]
  have h1e : (Q 1).edges = q.edges := by dsimp [Q, fin2Walk]; rw [Walk.edges_copy]
  have h0t : (Q 0).support.tail = p.support.tail := by dsimp [Q, fin2Walk]; rw [Walk.support_copy]
  have h1t : (Q 1).support.tail = q.support.tail := by dsimp [Q, fin2Walk]; rw [Walk.support_copy]
  have hst : (stitchWalk Nat.zero_lt_two P Q).IsCycle := by
    refine isCycle_stitchWalk Nat.zero_lt_two P Q (fun _ ↦ Walk.IsPath.nil) hpos
      (fun i ↦ (hpath i).isTrail) (fun i ↦ (hpath i).support_nodup.tail)
      (fun _ _ h ↦ by simp [P] at h) (fun i j hij ↦ ?_)
      (fun _ _ h ↦ by simp [P] at h) (fun i j hij ↦ ?_)
    · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · simpa [P, h0e, h1e] using hed
      · simpa [P, h0e, h1e] using hed.symm
    · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · simpa [P, h0t, h1t] using htd
      · simpa [P, h0t, h1t] using htd.symm
  refine ⟨hst, ?_, hpos, hpath⟩; rw [← hγ]; apply SimpleCycle.ext; ext e
  rw [SimpleCycle.mem_edges_ofWalk_iff, SimpleCycle.mem_edges_ofWalk_iff,
    mem_edges_stitchWalk_iff, happ, Walk.edges_append, List.mem_append]
  exact ⟨fun ⟨i, hi⟩ ↦ match i with
      | ⟨0, _⟩ => Or.inl (h0e ▸ hi.resolve_left (by simp [P]))
      | ⟨1, _⟩ => Or.inr (h1e ▸ hi.resolve_left (by simp [P])),
    fun h ↦ h.elim (fun h' ↦ ⟨0, Or.inr (h0e.symm ▸ h')⟩) (fun h' ↦ ⟨1, Or.inr (h1e.symm ▸ h')⟩)⟩

end ExchangeCycleAndSplitHelpers

end Papers.arxiv_2511_09732
