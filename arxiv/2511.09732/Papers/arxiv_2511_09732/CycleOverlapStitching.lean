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

public import Papers.arxiv_2511_09732.CycleWalkSlicing

/-!
# Cyclic Gap Partition and Cycle-Segment Stitching

This module provides the cyclic gap-partitioning, cycle-segment extraction, and segment-chain
stitching machinery used to construct `CycleIntersectionDecomp` in `CyclePairOverlap.lean` for
Theorem `Thm:MCB_Intersect` of Perrin E. Ruth and Maria K. Cameron, *Theory and algorithms for
clusters of cycles in graphs for material networks* (`arXiv:2511.09732v1`).

## Main declarations

* `cycGap_partition`: partitions the non-gap indices of `Fin m` into contiguous cyclic intervals
  ending at the ordered gap positions `gap : Fin k ↪o Fin m`.
* `cycleEndIdx`, `cycleSeg`, `cycleSeg_props`, `cycleSeg_edge_eq_step`,
  `cycleSeg_vert_mem_tail`: subwalk segmentation of a cycle walk `w` at ordered vertices `idx`.
* `segChain`, `stitched_seg_isCycle_and_edges`: concatenation of unit non-gap segments into shared
  paths `P_i` and verification of `isCycle_stitchWalk`.
-/

public section

namespace Papers.arxiv_2511_09732

open SimpleGraph Finset

section CyclicPartitionAndEndIdx

lemma cycGap_partition {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (Gaps : Finset (Fin m)) (hcard : Gaps.card = k) :
    let gap := Gaps.orderEmbOfFin hcard
    let pStart : Fin k → Fin m := fun i ↦ cycNext hm (gap (cycPrev hk i))
    let pLen : Fin k → ℕ := fun i ↦ ((gap i).val + m - (pStart i).val) % m
    (∀ (i : Fin k) {j : ℕ}, j < pLen i →
      (⟨((pStart i).val + j) % m, Nat.mod_lt _ hm⟩ : Fin m) ∉ Gaps) ∧
    (∀ {i₁ i₂ : Fin k} {j₁ j₂ : ℕ}, j₁ < pLen i₁ → j₂ < pLen i₂ →
      (⟨((pStart i₁).val + j₁) % m, Nat.mod_lt _ hm⟩ : Fin m) =
        ⟨((pStart i₂).val + j₂) % m, Nat.mod_lt _ hm⟩ → i₁ = i₂ ∧ j₁ = j₂) ∧
    (∀ t : Fin m, t ∉ Gaps → ∃ i : Fin k, ∃ j < pLen i,
      (⟨((pStart i).val + j) % m, Nat.mod_lt _ hm⟩ : Fin m) = t) := by
  intro gap pStart pLen; let g : Fin k → ℕ := fun i ↦ (gap i).val
  have hg_mono : ∀ {a b : Fin k}, a < b → g a < g b := fun h ↦ Fin.lt_def.mp (gap.strictMono h)
  have hg_le : ∀ {a b : Fin k}, a ≤ b → g a ≤ g b := fun h ↦ Fin.le_def.mp (gap.monotone h)
  have hpLen_lt : ∀ i, pLen i < m := fun i ↦ Nat.mod_lt _ hm
  have hshift : ∀ (a : Fin m) {j : ℕ}, j < m → ∀ (t : Fin m),
      (⟨(a.val + j) % m, Nat.mod_lt _ hm⟩ : Fin m) = t ↔ j = (t.val + m - a.val) % m := by
    intro a j hj t; have ha := a.isLt; constructor
    · rintro rfl; change j = ((a.val + j) % m + m - a.val) % m
      by_cases hw : a.val + j < m
      · rw [Nat.mod_eq_of_lt hw, show a.val + j + m - a.val = m + j from by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hj]
      · have hlt2 : a.val + j - m < m := by omega
        rw [Nat.mod_eq_sub_mod (not_lt.mp hw), Nat.mod_eq_of_lt hlt2,
          show a.val + j - m + m - a.val = j from by omega, Nat.mod_eq_of_lt hj]
    · rintro rfl; apply Fin.ext; change (a.val + (t.val + m - a.val) % m) % m = t.val
      rw [Nat.add_mod_mod, show a.val + (t.val + m - a.val) = m + t.val from by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt t.isLt]
  have hmem_bet : ∀ (i : Fin k) (t : Fin m),
      (∃ j < pLen i, (⟨((pStart i).val + j) % m, Nat.mod_lt _ hm⟩ : Fin m) = t) ↔
        (if i.val = 0 then g ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ < t.val ∨ t.val < g ⟨0, hk⟩
         else g ⟨i.val - 1, by omega⟩ < t.val ∧ t.val < g i) := fun i t ↦ by
    have hprev : cycPrev hk i = if h0 : i.val = 0 then ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
        else ⟨i.val - 1, by omega⟩ := by
      apply Fin.ext; change (i.val + (k - 1)) % k = _; split_ifs with h0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hk Nat.zero_lt_one)]
      · rw [show i.val + (k - 1) = k + (i.val - 1) from by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
    rw [show (∃ j < pLen i, (⟨((pStart i).val + j) % m, Nat.mod_lt _ hm⟩ : Fin m) = t) ↔
        (t.val + m - (pStart i).val) % m < pLen i from
      ⟨fun ⟨j, hj, h⟩ ↦ by rwa [← (hshift _ (hj.trans (hpLen_lt i)) t).mp h],
       fun hlt ↦ ⟨_, hlt, (hshift _ (hlt.trans (hpLen_lt i)) t).mpr rfl⟩⟩]
    dsimp only [pLen, pStart]; change (t.val + m - ((gap (cycPrev hk i)).val + 1) % m) % m <
      ((gap i).val + m - ((gap (cycPrev hk i)).val + 1) % m) % m ↔ _; rw [hprev]
    set p : Fin m := gap (if h0 : i.val = 0 then ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
        else ⟨i.val - 1, by omega⟩); set a := (p.val + 1) % m
    have hmod : ∀ c < m, (c + m - a) % m = if a ≤ c then c - a else c + m - a := fun c hc ↦ by
      have : a < m := Nat.mod_lt _ hm
      split_ifs with h
      · rw [show c + m - a = m + (c - a) from by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hmod t.val t.isLt, hmod (gap i).val (gap i).isLt]
    have ha_eq : a = if p.val + 1 < m then p.val + 1 else 0 := by
      dsimp only [a]; split_ifs with hp1
      · exact Nat.mod_eq_of_lt hp1
      · rw [show p.val + 1 = m from by have := p.isLt; omega, Nat.mod_self]
    by_cases hi0 : i.val = 0
    · have := hg_le (show (⟨0, hk⟩ : Fin k) ≤ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ from
        Fin.le_def.mpr (Nat.zero_le _))
      have hgi : (gap i).val = g ⟨0, hk⟩ := congrArg g (Fin.ext hi0)
      have hgp : p.val = g ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ :=
        congrArg Fin.val (by simp [p, hi0])
      have := (gap ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).isLt
      simp only [hi0, ↓reduceIte]; rw [ha_eq, hgi, hgp] at *; dsimp only [g] at *
      have := t.isLt; have := (gap ⟨0, hk⟩).isLt; split_ifs <;> omega
    · have := hg_mono (show ⟨i.val - 1, by omega⟩ < i from Fin.lt_def.mpr (by dsimp; omega))
      have hgp : p.val = g ⟨i.val - 1, by omega⟩ := congrArg Fin.val (by simp [p, hi0])
      have := (gap i).isLt; dsimp only [g] at *; simp only [hi0, ↓reduceIte]
      rw [ha_eq, hgp] at *; have := t.isLt; split_ifs <;> omega
  have hnot_gap : ∀ (i : Fin k) (t : Fin m),
      (if i.val = 0 then g ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ < t.val ∨ t.val < g ⟨0, hk⟩
       else g ⟨i.val - 1, by omega⟩ < t.val ∧ t.val < g i) → t ∉ Gaps := fun i t ht hmem ↦ by
    have hmem' : t ∈ (Gaps : Set (Fin m)) := hmem
    rw [← Finset.range_orderEmbOfFin Gaps hcard] at hmem'; obtain ⟨r, hr⟩ := hmem'
    rw [show t.val = g r from congrArg Fin.val hr.symm] at ht; split_ifs at ht with hi0
    · have := hg_le (show ⟨0, hk⟩ ≤ r from Fin.le_def.mpr (Nat.zero_le _))
      have := hg_le (show r ≤ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ from
        Fin.le_def.mpr (Nat.le_pred_of_lt r.isLt)); omega
    · rcases lt_trichotomy r.val i.val with hlt | heq | hgt'
      · have := hg_le (show r ≤ ⟨i.val - 1, by omega⟩ from Fin.le_def.mpr (by dsimp; omega)); omega
      · rw [Fin.ext heq] at ht; omega
      · have := hg_le (Fin.le_def.mpr hgt'.le); omega
  refine ⟨fun i j hj ↦ hnot_gap i _ ((hmem_bet i _).mp ⟨j, hj, rfl⟩), ?_, ?_⟩
  · intro i₁ i₂ j₁ j₂ hj₁ hj₂ heq
    set t : Fin m := ⟨((pStart i₁).val + j₁) % m, Nat.mod_lt _ hm⟩
    have h1 := (hmem_bet i₁ t).mp ⟨j₁, hj₁, rfl⟩; have h2 := (hmem_bet i₂ t).mp ⟨j₂, hj₂, heq.symm⟩
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      have hch : ∀ {a : Fin k}, a.val ≠ 0 →
          g ⟨0, hk⟩ ≤ g ⟨a.val - 1, by omega⟩ ∧ g a ≤ g ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ :=
        fun {a} _ ↦ ⟨hg_le (Fin.le_def.mpr (Nat.zero_le _)),
          hg_le (Fin.le_def.mpr (Nat.le_pred_of_lt a.isLt))⟩
      by_cases hi1 : i₁.val = 0 <;> by_cases hi2 : i₂.val = 0
      · exact hne (Fin.ext (by omega))
      · simp only [hi1, hi2, ↓reduceIte] at h1 h2; obtain ⟨hlo, hhi⟩ := hch hi2
        rcases h1 with h1 | h1 <;> [exact absurd (h1.trans h2.2) (not_lt.mpr hhi);
          exact absurd (h2.1.trans h1) (not_lt.mpr hlo)]
      · simp only [hi1, hi2, ↓reduceIte] at h1 h2; obtain ⟨hlo, hhi⟩ := hch hi1
        rcases h2 with h2 | h2 <;> [exact absurd (h2.trans h1.2) (not_lt.mpr hhi);
          exact absurd (h1.1.trans h2) (not_lt.mpr hlo)]
      · simp only [hi1, hi2, ↓reduceIte] at h1 h2
        rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hlt
        · have := hg_le (show i₁ ≤ ⟨i₂.val - 1, by omega⟩ from Fin.le_def.mpr (by dsimp; omega))
          omega
        · have := hg_le (show i₂ ≤ ⟨i₁.val - 1, by omega⟩ from Fin.le_def.mpr (by dsimp; omega))
          omega
    subst hi_eq; exact ⟨rfl, ((hshift _ (hj₁.trans (hpLen_lt i₁)) t).mp rfl).trans
      ((hshift _ (hj₂.trans (hpLen_lt i₁)) t).mp heq.symm).symm⟩
  · intro t ht; let cands := Finset.univ.filter fun i : Fin k ↦ t < gap i
    by_cases hcne : cands.Nonempty
    · let i := cands.min' hcne
      have hi_mem : t.val < g i :=
        Fin.lt_def.mp (Finset.mem_filter.mp (Finset.min'_mem cands hcne)).2
      refine ⟨i, (hmem_bet i t).mpr ?_⟩; by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte]
        exact Or.inr ((congrArg g (Fin.ext hi0 : i = ⟨0, hk⟩)) ▸ hi_mem)
      · simp only [hi0, ↓reduceIte]; refine ⟨?_, hi_mem⟩; by_contra hge
        have hne : gap ⟨i.val - 1, by omega⟩ ≠ t :=
          fun h ↦ ht (h ▸ Finset.orderEmbOfFin_mem Gaps hcard ⟨i.val - 1, by omega⟩)
        have hlt_pi : t < gap ⟨i.val - 1, by omega⟩ :=
          Fin.lt_def.mpr (lt_of_le_of_ne (not_lt.mp hge) (fun h ↦ hne (Fin.ext h.symm)))
        exact not_lt_of_ge (Fin.le_def.mp (Finset.min'_le cands ⟨i.val - 1, by omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_pi⟩))) (by simp; omega)
    · refine ⟨⟨0, hk⟩, (hmem_bet ⟨0, hk⟩ t).mpr ?_⟩; simp only [↓reduceIte]; left
      have hnot : ¬ t < gap ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ :=
        fun h ↦ hcne ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      exact lt_of_le_of_ne (Fin.le_def.mpr (not_lt.mp hnot))
        (fun h ↦ ht (Fin.ext h ▸ Finset.orderEmbOfFin_mem Gaps hcard _))

/-- End walk-step index in `0..N` of segment `t` between ordered indices `idx`. -/
def cycleEndIdx (m N : ℕ) (idx : Fin m → Fin N) (t : Fin m) : ℕ :=
  if h : t.val + 1 < m then (idx ⟨t.val + 1, h⟩).val else N

@[simp]
lemma cycleEndIdx_of_lt {m N : ℕ} (idx : Fin m → Fin N) (t : Fin m) (h : t.val + 1 < m) :
    cycleEndIdx m N idx t = (idx ⟨t.val + 1, h⟩).val := by
  dsimp only [cycleEndIdx]; split_ifs; rfl

@[simp]
lemma cycleEndIdx_of_not_lt {m N : ℕ} (idx : Fin m → Fin N) (t : Fin m) (h : ¬ t.val + 1 < m) :
    cycleEndIdx m N idx t = N := by
  dsimp only [cycleEndIdx]; split_ifs; rfl

lemma cycleEndIdx_bounds {m N : ℕ} (idx : Fin m → Fin N) (hmono : StrictMono idx)
    (t : Fin m) : (idx t).val < cycleEndIdx m N idx t ∧ cycleEndIdx m N idx t ≤ N := by
  by_cases h : t.val + 1 < m
  · rw [cycleEndIdx_of_lt idx t h]
    exact ⟨hmono (Fin.lt_def.mpr (by simp)), (idx ⟨t.val + 1, h⟩).isLt.le⟩
  · rw [cycleEndIdx_of_not_lt idx t h]
    exact ⟨(idx t).isLt, le_rfl⟩

end CyclicPartitionAndEndIdx

section CycleSegmentationAndChain

variable {V : Type*} {G : SimpleGraph V}

lemma cycleEndIdx_vert {u : V} {γ : SimpleCycle G} {w : G.Walk u u} (hw : w.IsCycle)
    (hγw : SimpleCycle.ofWalk w hw = γ) {m : ℕ} (hm : 0 < m) (s : Fin m → V)
    (idx : Fin m → Fin γ.length) (hvert : ∀ t : Fin m, w.getVert (idx t).val = s t)
    (hs0 : s ⟨0, hm⟩ = u) (t : Fin m) :
    w.getVert (cycleEndIdx m γ.length idx t) = s (cycNext hm t) := by
  have hlen : w.length = γ.length := by rw [← SimpleCycle.length_ofWalk w hw, hγw]
  by_cases h : t.val + 1 < m
  · rw [cycleEndIdx_of_lt idx t h,
      show cycNext hm t = ⟨t.val + 1, h⟩ from Fin.ext (Nat.mod_eq_of_lt h), hvert]
  · rw [cycleEndIdx_of_not_lt idx t h]
    rw [show cycNext hm t = ⟨0, hm⟩ from Fin.ext (by
        change (t.val + 1) % m = 0
        rw [show t.val + 1 = m from by have := t.isLt; omega, Nat.mod_self]),
      hs0, ← hlen, Walk.getVert_length]

/-- Subwalk of `w` from `s t` to `s (cycNext hm t)` between `idx t` and `cycleEndIdx`. -/
noncomputable def cycleSeg {u : V} {γ : SimpleCycle G} {w : G.Walk u u} (hw : w.IsCycle)
    (hγw : SimpleCycle.ofWalk w hw = γ) {m : ℕ} (hm : 0 < m) (s : Fin m → V)
    (idx : Fin m → Fin γ.length) (hmono : StrictMono idx)
    (hvert : ∀ t : Fin m, w.getVert (idx t).val = s t) (hs0 : s ⟨0, hm⟩ = u) (t : Fin m) :
    G.Walk (s t) (s (cycNext hm t)) :=
  (sliceWalk w (idx t).val (cycleEndIdx m γ.length idx t)
    (cycleEndIdx_bounds idx hmono t).1.le).copy
    (hvert t) (cycleEndIdx_vert hw hγw hm s idx hvert hs0 t)

lemma cycleSeg_props {u : V} {γ : SimpleCycle G} {w : G.Walk u u} (hw : w.IsCycle)
    (hγw : SimpleCycle.ofWalk w hw = γ) {m : ℕ} (hm2 : 2 ≤ m) (s : Fin m → V)
    (idx : Fin m → Fin γ.length) (hmono : StrictMono idx)
    (hvert : ∀ t : Fin m, w.getVert (idx t).val = s t) (hs0 : s ⟨0, by omega⟩ = u)
    (hidx0 : (idx ⟨0, by omega⟩).val = 0) :
    let hm : 0 < m := by omega
    let seg := cycleSeg hw hγw hm s idx hmono hvert hs0
    (∀ t : Fin m, (seg t).length = cycleEndIdx m γ.length idx t - (idx t).val) ∧
    (∀ t : Fin m, 0 < (seg t).length) ∧ (∀ t : Fin m, (seg t).IsPath) ∧
    (∀ {t₁ t₂ : Fin m}, t₁ < t₂ → (seg t₁).edges.Disjoint (seg t₂).edges ∧
      (seg t₁).support.tail.Disjoint (seg t₂).support.tail) ∧
    (∀ e : Sym2 V, e ∈ w.edges ↔ ∃ t : Fin m, e ∈ (seg t).edges) := by
  have hm : 0 < m := by omega
  have hlen : w.length = γ.length := by rw [← SimpleCycle.length_ofWalk w hw, hγw]
  intro hm' seg; have hlt := fun t ↦ cycleEndIdx_bounds idx hmono t
  have hseg_len : ∀ t : Fin m, (seg t).length = cycleEndIdx m γ.length idx t - (idx t).val :=
    fun t ↦ by
      dsimp only [seg, cycleSeg]
      rw [Walk.length_copy, length_sliceWalk _ _ ((hlt t).2.trans_eq hlen.symm)]
  refine ⟨hseg_len, fun t ↦ by rw [hseg_len]; exact Nat.sub_pos_of_lt (hlt t).1, fun t ↦ ?_,
    fun {t₁ t₂} ht ↦ ?_, fun e ↦ ⟨fun he ↦ ?_, fun ⟨t, het⟩ ↦ ?_⟩⟩
  · dsimp only [seg, cycleSeg]; rw [Walk.isPath_copy]; refine sliceWalk_isPath hw (hlt t).1.le ?_
    by_cases ht0 : t.val = 0
    · have h0 : t = ⟨0, hm⟩ := Fin.ext ht0
      have hed : cycleEndIdx m γ.length idx t = (idx ⟨1, hm2⟩).val := by
        rw [h0, cycleEndIdx_of_lt _ _ (by omega)]
      rw [hed, show (idx t).val = 0 from by rw [h0, hidx0]]; have := (idx ⟨1, hm2⟩).isLt; omega
    · have := Fin.lt_def.mp (hmono (Fin.lt_def.mpr (by change 0 < t.val; omega) : ⟨0, hm⟩ < t))
      have := (hlt t).2; omega
  · have hb : cycleEndIdx m γ.length idx t₁ ≤ (idx t₂).val := by
      by_cases ht₁ : t₁.val + 1 < m
      · rw [cycleEndIdx_of_lt _ _ ht₁]
        exact Fin.le_def.mp (hmono.monotone (Fin.le_def.mpr (Fin.lt_def.mp ht)))
      · have := Fin.lt_def.mp ht; have := t₂.isLt; omega
    dsimp only [seg, cycleSeg]
    rw [Walk.edges_copy, Walk.edges_copy, Walk.support_copy, Walk.support_copy, edges_sliceWalk,
      edges_sliceWalk, support_tail_sliceWalk _ _ ((hlt t₁).2.trans_eq hlen.symm),
      support_tail_sliceWalk _ _ ((hlt t₂).2.trans_eq hlen.symm)]
    exact ⟨list_take_drop_disjoint_of_le hw.isTrail.edges_nodup hb,
      list_take_drop_disjoint_of_le hw.support_nodup hb⟩
  · obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp he
    have hk_len : k < γ.length := by rwa [Walk.length_edges, hlen] at hk_lt
    let cands := Finset.univ.filter fun t : Fin m ↦ (idx t).val ≤ k
    let hcands : cands.Nonempty := ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    let t := cands.max' hcands
    have ht_le : (idx t).val ≤ k := (Finset.mem_filter.mp (Finset.max'_mem cands hcands)).2
    have hk_end : k < cycleEndIdx m γ.length idx t := by
      by_cases ht1 : t.val + 1 < m
      · rw [cycleEndIdx_of_lt _ _ ht1]
        by_contra hge; have hle := Fin.le_def.mp (Finset.le_max' cands ⟨t.val + 1, ht1⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using not_lt.mp hge⟩))
        dsimp at hle; omega
      · rw [cycleEndIdx_of_not_lt _ _ ht1]; exact hk_len
    refine ⟨t, ?_⟩; dsimp only [seg, cycleSeg]; rw [Walk.edges_copy, edges_sliceWalk]
    refine List.mem_iff_getElem.mpr ⟨k - (idx t).val,
      by rw [List.length_take, List.length_drop, Walk.length_edges, hlen]; omega,
      by simp only [List.getElem_take, List.getElem_drop, Nat.add_sub_cancel' ht_le]⟩
  · dsimp only [seg, cycleSeg] at het; rw [Walk.edges_copy, edges_sliceWalk] at het
    exact List.mem_of_mem_drop (List.mem_of_mem_take het)

lemma cycleSeg_edge_eq_step {u : V} {γ : SimpleCycle G} {w : G.Walk u u} (hw : w.IsCycle)
    (hγw : SimpleCycle.ofWalk w hw = γ) {m : ℕ} (hm : 0 < m) (s : Fin m → V)
    (idx : Fin m → Fin γ.length) (hmono : StrictMono idx)
    (hvert : ∀ t : Fin m, w.getVert (idx t).val = s t) (hs0 : s ⟨0, hm⟩ = u)
    {t : Fin m} {e : Sym2 V} (he : e ∈ (cycleSeg hw hγw hm s idx hmono hvert hs0 t).edges)
    (hend : ∀ x ∈ e, ∃ tx : Fin m, s tx = x) :
    (cycleSeg hw hγw hm s idx hmono hvert hs0 t).length = 1 ∧ e = s(s t, s (cycNext hm t)) := by
  have hlen : w.length = γ.length := by rw [← SimpleCycle.length_ofWalk w hw, hγw]
  have hlt := cycleEndIdx_bounds idx hmono t; dsimp only [cycleSeg] at he ⊢
  rw [Walk.edges_copy, edges_sliceWalk] at he
  rw [Walk.length_copy, length_sliceWalk _ _ (by omega)]
  obtain ⟨r, hr_lt, hre⟩ := List.mem_iff_getElem.mp he
  have hr_take : r < cycleEndIdx m γ.length idx t - (idx t).val := by
    rw [List.length_take, List.length_drop, Walk.length_edges, hlen] at hr_lt; omega
  have he_mk : e = s(w.getVert ((idx t).val + r), w.getVert ((idx t).val + r + 1)) := by
    have hge := Walk.getElem_edges (p := w) (i := (idx t).val + r)
      (by rw [Walk.length_edges, hlen]; omega)
    rw [List.getElem_take, List.getElem_drop] at hre; exact hre.symm.trans hge
  obtain ⟨tx, htx⟩ := hend (w.getVert ((idx t).val + r)) (he_mk ▸ Sym2.mem_mk_left _ _)
  obtain ⟨ty, hty⟩ := hend (w.getVert ((idx t).val + r + 1)) (he_mk ▸ Sym2.mem_mk_right _ _)
  have hget_between : ∀ k : ℕ, (idx t).val < k → k < cycleEndIdx m γ.length idx t →
      ∀ tz : Fin m, w.getVert k ≠ s tz := fun k hk1 hk2 tz hkeq ↦ by
    have hkeq' : k = (idx tz).val := hw.getVert_injOn' (by rw [Set.mem_ofPred_eq, hlen]; omega)
      (by rw [Set.mem_ofPred_eq, hlen]; have := (idx tz).isLt; omega) (hkeq.trans (hvert tz).symm)
    by_cases htm : t.val + 1 < m
    · rw [cycleEndIdx_of_lt _ _ htm] at hk2
      have := Fin.lt_def.mp (hmono.lt_iff_lt.mp (Fin.lt_def.mpr (by omega : idx t < idx tz)))
      have h2 := Fin.lt_def.mp (hmono.lt_iff_lt.mp
        (Fin.lt_def.mpr (by omega : idx tz < idx ⟨t.val + 1, htm⟩))); dsimp at h2; omega
    · rw [cycleEndIdx_of_not_lt _ _ htm] at hk2
      have := Fin.le_def.mp (hmono.monotone (Fin.le_def.mpr (by omega : tz ≤ t))); omega
  have hr0 : r = 0 := by
    by_contra hrpos; exact hget_between ((idx t).val + r) (by omega) (by omega) tx htx.symm
  have hr1 : (idx t).val + 1 = cycleEndIdx m γ.length idx t := by
    subst hr0; by_contra hne; exact hget_between ((idx t).val + 1) (by omega) (by omega) ty hty.symm
  exact ⟨by omega,
    by rw [he_mk, hr0, add_zero, hr1, hvert t, cycleEndIdx_vert hw hγw hm s idx hvert hs0 t]⟩

lemma cycleSeg_vert_mem_tail {u : V} {γ : SimpleCycle G} {w : G.Walk u u} (hw : w.IsCycle)
    (hγw : SimpleCycle.ofWalk w hw = γ) {m : ℕ} (hm : 0 < m) (s : Fin m → V)
    (hs_inj : Function.Injective s) (idx : Fin m → Fin γ.length) (hmono : StrictMono idx)
    (hvert : ∀ t : Fin m, w.getVert (idx t).val = s t) (hs0 : s ⟨0, hm⟩ = u) {t₁ t₂ : Fin m}
    (hmem : s t₁ ∈ (cycleSeg hw hγw hm s idx hmono hvert hs0 t₂).support.tail) :
    cycNext hm t₂ = t₁ := by
  have hlen : w.length = γ.length := by rw [← SimpleCycle.length_ofWalk w hw, hγw]
  have hlt := cycleEndIdx_bounds idx hmono t₂
  dsimp only [cycleSeg] at hmem
  rw [Walk.support_copy, mem_support_tail_sliceWalk_iff _ _ (hlt.2.trans_eq hlen.symm)] at hmem
  obtain ⟨n, hn0, hnle, hget⟩ := hmem
  let r := (idx t₂).val + n
  have hr_bounds : (idx t₂).val < r ∧ r ≤ cycleEndIdx m γ.length idx t₂ := by dsimp only [r]; omega
  by_cases hr_lt : r < γ.length
  · have hreq : r = (idx t₁).val := hw.getVert_injOn' (by rw [Set.mem_ofPred_eq, hlen]; omega)
      (by rw [Set.mem_ofPred_eq, hlen]; have := (idx t₁).isLt; omega) (hget.trans (hvert t₁).symm)
    by_cases ht₂ : t₂.val + 1 < m
    · rw [cycleEndIdx_of_lt _ _ ht₂] at hr_bounds
      have := Fin.lt_def.mp (hmono.lt_iff_lt.mp (Fin.lt_def.mpr (by omega : idx t₂ < idx t₁)))
      have h2 := Fin.le_def.mp (hmono.le_iff_le.mp
        (Fin.le_def.mpr (by omega : idx t₁ ≤ idx ⟨t₂.val + 1, ht₂⟩)))
      rw [show t₁ = ⟨t₂.val + 1, ht₂⟩ from Fin.ext (by dsimp at h2 ⊢; omega)]
      exact Fin.ext (Nat.mod_eq_of_lt ht₂)
    · rw [cycleEndIdx_of_not_lt _ _ ht₂] at hr_bounds
      have := Fin.le_def.mp (hmono.monotone (Fin.le_def.mpr (by omega : t₁ ≤ t₂))); omega
  · have hnot : ¬ t₂.val + 1 < m := fun hlt' ↦ by
      rw [cycleEndIdx_of_lt _ _ hlt'] at hr_bounds
      have := (idx ⟨t₂.val + 1, hlt'⟩).isLt; omega
    have h0eq : s ⟨0, hm⟩ = s t₁ := by
      rw [hs0, ← hget, show (idx t₂).val + n = r from rfl,
        show r = γ.length from by omega, ← hlen, Walk.getVert_length]
    rw [← hs_inj h0eq]; exact Fin.ext (by
      change (t₂.val + 1) % m = 0; rw [show t₂.val + 1 = m from by omega, Nat.mod_self])

/-- Concatenation of `n` consecutive segments starting at index `t₀ : Fin m`. -/
def segChain {m : ℕ} (hm : 0 < m) (s : Fin m → V)
    (seg : ∀ t : Fin m, G.Walk (s t) (s (cycNext hm t))) (t₀ : Fin m) :
    (n : ℕ) → G.Walk (s t₀) (s ⟨(t₀.val + n) % m, Nat.mod_lt _ hm⟩)
  | 0 => Walk.copy Walk.nil rfl (congrArg s (Fin.ext (by simp [Nat.mod_eq_of_lt t₀.isLt])))
  | n + 1 => (segChain hm s seg t₀ n).append
      ((seg ⟨(t₀.val + n) % m, Nat.mod_lt _ hm⟩).copy rfl (congrArg s (Fin.ext (by
        change ((t₀.val + n) % m + 1) % m = (t₀.val + (n + 1)) % m
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]))))

lemma segChain_congr {m : ℕ} (hm : 0 < m) (s : Fin m → V)
    (seg₁ seg₂ : ∀ t : Fin m, G.Walk (s t) (s (cycNext hm t))) (t₀ : Fin m) (n : ℕ)
    (h : ∀ j < n, seg₁ ⟨(t₀.val + j) % m, Nat.mod_lt _ hm⟩ =
      seg₂ ⟨(t₀.val + j) % m, Nat.mod_lt _ hm⟩) :
    segChain hm s seg₁ t₀ n = segChain hm s seg₂ t₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [segChain]
    rw [ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), h n (by omega)]

lemma edges_segChain {m : ℕ} (hm : 0 < m) (s : Fin m → V)
    (seg : ∀ t : Fin m, G.Walk (s t) (s (cycNext hm t))) (t₀ : Fin m) (n : ℕ) :
    (segChain hm s seg t₀ n).edges =
      ((List.range n).flatMap fun j ↦ (seg ⟨(t₀.val + j) % m, Nat.mod_lt _ hm⟩).edges) := by
  induction n with
  | zero => simp [segChain]
  | succ n ih => rw [segChain, Walk.edges_append, Walk.edges_copy, ih, List.range_succ,
      List.flatMap_append, List.flatMap_singleton]

lemma mem_edges_segChain_iff {m : ℕ} (hm : 0 < m) (s : Fin m → V)
    (seg : ∀ t : Fin m, G.Walk (s t) (s (cycNext hm t))) (t₀ : Fin m) (n : ℕ) (e : Sym2 V) :
    e ∈ (segChain hm s seg t₀ n).edges ↔
      ∃ j < n, e ∈ (seg ⟨(t₀.val + j) % m, Nat.mod_lt _ hm⟩).edges := by
  rw [edges_segChain, List.mem_flatMap]; simp [List.mem_range]

lemma support_tail_segChain {m : ℕ} (hm : 0 < m) (s : Fin m → V)
    (seg : ∀ t : Fin m, G.Walk (s t) (s (cycNext hm t))) (t₀ : Fin m) (n : ℕ) :
    (segChain hm s seg t₀ n).support.tail =
      ((List.range n).flatMap fun j ↦ (seg ⟨(t₀.val + j) % m, Nat.mod_lt _ hm⟩).support.tail) := by
  induction n with
  | zero => simp [segChain]
  | succ n ih => rw [segChain, Walk.tail_support_append, Walk.support_copy, ih, List.range_succ,
      List.flatMap_append, List.flatMap_singleton]

lemma mem_support_segChain_of_le {m : ℕ} (hm : 0 < m) (s : Fin m → V)
    (seg : ∀ t : Fin m, G.Walk (s t) (s (cycNext hm t))) (t₀ : Fin m) (n j : ℕ)
    (hj : j ≤ n) : s ⟨(t₀.val + j) % m, Nat.mod_lt _ hm⟩ ∈ (segChain hm s seg t₀ n).support := by
  induction n with
  | zero => rw [show j = 0 from by omega]; exact (segChain hm s seg t₀ 0).end_mem_support
  | succ n ih =>
    rw [segChain, Walk.mem_support_append_iff]
    rcases Nat.le_succ_iff.mp hj with hle | rfl
    · exact Or.inl (ih hle)
    · right; rw [Walk.support_copy]
      have hnext : cycNext hm ⟨(t₀.val + n) % m, Nat.mod_lt _ hm⟩ =
          ⟨(t₀.val + n.succ) % m, Nat.mod_lt _ hm⟩ := Fin.ext (by
        change ((t₀.val + n) % m + 1) % m = (t₀.val + (n + 1)) % m
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc])
      exact hnext ▸ (seg ⟨(t₀.val + n) % m, Nat.mod_lt _ hm⟩).end_mem_support

lemma stitched_seg_isCycle_and_edges {m k : ℕ} (hk : 0 < k) (hm : 0 < m) (s : Fin m → V)
    (gap : Fin k ↪o Fin m) (pStart : Fin k → Fin m) (pLen : Fin k → ℕ)
    (a b : Fin k → V) (ha_def : ∀ i, a i = s (pStart i)) (hb_def : ∀ i, b i = s (gap i))
    (P : ∀ i : Fin k, G.Walk (a i) (b i)) (hP_path : ∀ i : Fin k, (P i).IsPath)
    (seg : ∀ t : Fin m, G.Walk (s t) (s (cycNext hm t)))
    (hseg_pos : ∀ t : Fin m, 0 < (seg t).length) (hseg_path : ∀ t : Fin m, (seg t).IsPath)
    (hseg_disj : ∀ {t₁ t₂ : Fin m}, t₁ < t₂ →
      (seg t₁).edges.Disjoint (seg t₂).edges ∧ (seg t₁).support.tail.Disjoint (seg t₂).support.tail)
    (hpEnd : ∀ i : Fin k, (⟨((pStart i).val + pLen i) % m, Nat.mod_lt _ hm⟩ : Fin m) = gap i)
    (hP_eq : ∀ i : Fin k, P i = (segChain hm s seg (pStart i) (pLen i)).copy
      (ha_def i).symm ((congrArg s (hpEnd i)).trans (hb_def i).symm))
    (Q : ∀ i : Fin k, G.Walk (b i) (a (cycNext hk i)))
    (hQ_eq : ∀ i : Fin k, ∃ hb' ha', Q i = (seg (gap i)).copy hb' ha')
    (hstep_ne_gap : ∀ (i₁ i₂ : Fin k) (j : ℕ), j < pLen i₁ →
      (⟨((pStart i₁).val + j) % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ gap i₂)
    (hstep_inj : ∀ {i₁ i₂ : Fin k} {j₁ j₂ : ℕ}, j₁ < pLen i₁ → j₂ < pLen i₂ →
      (⟨((pStart i₁).val + j₁) % m, Nat.mod_lt _ hm⟩ : Fin m) =
        ⟨((pStart i₂).val + j₂) % m, Nat.mod_lt _ hm⟩ → i₁ = i₂ ∧ j₁ = j₂)
    (hpart : ∀ t : Fin m, (∃ i : Fin k, gap i = t) ∨
      (∃ i : Fin k, ∃ j < pLen i, (⟨((pStart i).val + j) % m, Nat.mod_lt _ hm⟩ : Fin m) = t)) :
    (stitchWalk hk P Q).IsCycle ∧
      (∀ e : Sym2 V, e ∈ (stitchWalk hk P Q).edges ↔ ∃ t : Fin m, e ∈ (seg t).edges) := by
  let sp := fun (i : Fin k) (j : ℕ) ↦ (⟨((pStart i).val + j) % m, Nat.mod_lt _ hm⟩ : Fin m)
  have hQ_ed : ∀ i : Fin k, (Q i).edges = (seg (gap i)).edges :=
    fun i ↦ by obtain ⟨_, _, hq⟩ := hQ_eq i; rw [hq, Walk.edges_copy]
  have hQ_sup : ∀ i : Fin k, (Q i).support.tail = (seg (gap i)).support.tail :=
    fun i ↦ by obtain ⟨_, _, hq⟩ := hQ_eq i; rw [hq, Walk.support_copy]
  have hP_ed : ∀ i : Fin k,
      (P i).edges = ((List.range (pLen i)).flatMap fun j ↦ (seg (sp i j)).edges) :=
    fun i ↦ by rw [hP_eq i, Walk.edges_copy, edges_segChain]
  have hP_sup : ∀ i : Fin k, (P i).support.tail =
      ((List.range (pLen i)).flatMap fun j ↦ (seg (sp i j)).support.tail) :=
    fun i ↦ by rw [hP_eq i, Walk.support_copy, support_tail_segChain]
  have hidx_ne : ∀ {i₁ i₂ : Fin k} {t : Fin m}, i₁ ≠ i₂ →
      (t = gap i₁ ∨ ∃ j₁ < pLen i₁, sp i₁ j₁ = t) →
      (t = gap i₂ ∨ ∃ j₂ < pLen i₂, sp i₂ j₂ = t) → False := fun hii ht₁ ht₂ ↦ by
    rcases ht₁ with rfl | ⟨j₁, hj₁, h1⟩ <;> rcases ht₂ with h2 | ⟨j₂, hj₂, h2⟩
    · exact hii (gap.injective h2)
    · exact hstep_ne_gap _ _ j₂ hj₂ h2
    · exact hstep_ne_gap _ _ j₁ hj₁ (h1.trans h2)
    · exact hii (hstep_inj hj₁ hj₂ (h1.trans h2.symm)).1
  have hpiece : ∀ {β : Type _} (L : Fin m → List β),
      (∀ {t₁ t₂ : Fin m}, t₁ ≠ t₂ → (L t₁).Disjoint (L t₂)) →
      (∀ i : Fin k, ((List.range (pLen i)).flatMap fun j ↦ L (sp i j)).Disjoint (L (gap i))) ∧
      (∀ i₁ i₂ : Fin k, i₁ ≠ i₂ →
        (((List.range (pLen i₁)).flatMap fun j ↦ L (sp i₁ j)) ++ L (gap i₁)).Disjoint
          (((List.range (pLen i₂)).flatMap fun j ↦ L (sp i₂ j)) ++ L (gap i₂))) := by
    intro β L hdj; refine ⟨fun i x hx1 hx2 ↦ ?_, fun i₁ i₂ hii x hx1 hx2 ↦ ?_⟩
    · obtain ⟨j, hj, hxj⟩ := List.mem_flatMap.mp hx1
      exact hdj (hstep_ne_gap i i j (List.mem_range.mp hj)) hxj hx2
    · rw [List.mem_append, List.mem_flatMap] at hx1 hx2
      rcases hx1 with ⟨j₁, hj₁, hx1⟩ | hx1 <;> rcases hx2 with ⟨j₂, hj₂, hx2⟩ | hx2
      · exact hdj (fun h ↦ hidx_ne hii (Or.inr ⟨j₁, List.mem_range.mp hj₁, rfl⟩)
          (Or.inr ⟨j₂, List.mem_range.mp hj₂, h.symm⟩)) hx1 hx2
      · exact hdj (hstep_ne_gap i₁ i₂ j₁ (List.mem_range.mp hj₁)) hx1 hx2
      · exact hdj (hstep_ne_gap i₂ i₁ j₂ (List.mem_range.mp hj₂)).symm hx1 hx2
      · exact hdj (fun h ↦ hii (gap.injective h)) hx1 hx2
  have he_p := hpiece (fun t ↦ (seg t).edges) fun {t₁ t₂} h ↦
    (lt_or_gt_of_ne h).elim (fun h' ↦ (hseg_disj h').1) (fun h' ↦ (hseg_disj h').1.symm)
  have hs_p := hpiece (fun t ↦ (seg t).support.tail) fun {t₁ t₂} h ↦
    (lt_or_gt_of_ne h).elim (fun h' ↦ (hseg_disj h').2) (fun h' ↦ (hseg_disj h').2.symm)
  simp_rw [← hP_ed, ← hQ_ed] at he_p; simp_rw [← hP_sup, ← hQ_sup] at hs_p
  refine ⟨isCycle_stitchWalk hk P Q hP_path
      (fun i ↦ by obtain ⟨_, _, hq⟩ := hQ_eq i; rw [hq, Walk.length_copy]; exact hseg_pos _)
      (fun i ↦ by
        obtain ⟨_, _, hq⟩ := hQ_eq i; rw [hq, Walk.isTrail_copy]; exact (hseg_path _).isTrail)
      (fun i ↦ by rw [hQ_sup]; exact (hseg_path _).support_nodup.tail)
      he_p.1 he_p.2 hs_p.1 hs_p.2, fun e ↦ ?_⟩
  rw [mem_edges_stitchWalk_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ hi.elim
      (fun h ↦ by rw [hP_ed i, List.mem_flatMap] at h; exact ⟨_, h.choose_spec.2⟩)
      (fun h ↦ ⟨gap i, hQ_ed i ▸ h⟩),
    fun ⟨t, ht⟩ ↦ (hpart t).elim (fun ⟨i, hi⟩ ↦ ⟨i, Or.inr (by rw [hQ_ed i, hi]; exact ht)⟩)
      (fun ⟨i, j, hj, hij⟩ ↦ ⟨i, Or.inl ?_⟩)⟩
  rw [hP_ed i, List.mem_flatMap]; refine ⟨j, List.mem_range.mpr hj, ?_⟩
  change sp i j = t at hij; rwa [hij]

end CycleSegmentationAndChain

end Papers.arxiv_2511_09732
