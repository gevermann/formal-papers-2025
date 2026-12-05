module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Prosenjit Bose, Chaeyoon
   Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D.
   Tóth, "Closest Pair Queries in Vertical Slabs and Tight Bounds on the Number of Possible
   Answers", arXiv:2502.17600, https://arxiv.org/abs/2502.17600. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17600.WSPDAlgorithmScan

import Mathlib.Tactic.Linarith

/-!
# Top-Down Split-Tree Metadata and Bucket Helpers (`arXiv:2502.17600`)

This module defines the top-down partial fair-split-tree metadata (`NodeMeta`, `NodeFinalized`,
`WSPDBucket`, `BucketsAt`), proves the exact Callahan–Kosaraju midpoint split step lemma
`fairSplit_nodeMeta`, and implements the 4-word bucket-recording helper `wspdWriteBucketCode`.

## Main definitions

- `NodeMeta`, `NodeFinalized`, `WSPDBucket`, `BucketsAt`.
- `wspdWriteBucketCode`: `RCode rWSPD` writing a 4-word bucket record `(node, off, len, off)`.

## Main results

- `fairSplit_nodeMeta`, `NodeFinalized.mono`, `exec_wspdWriteBucketCode`.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Top-down fair split tree metadata and bucket specifications -/

/-- Mathematical metadata `(P, B)` attached to a tree node index during top-down construction. -/
structure NodeMeta {d : ℕ} (hd : 0 < d) where
  /-- Nonempty finite subset of points represented by this node. -/
  P : Finset (Point d)
  /-- Half-open outer bounding box containing `P`. -/
  B : OuterBox d
  /-- Nonemptiness of `P`. -/
  hP : P.Nonempty
  /-- Every point of `P` lies inside `B`. -/
  hMem : ∀ p ∈ P, B.Mem p
  /-- Every bounded side of `B` has length at least `bboxMaxSide P / 2`. -/
  hSide : B.SideGe (bboxMaxSide hd P hP / 2)

/-- Exact Callahan–Kosaraju midpoint split of a `NodeMeta` along a longest axis `jBest`. -/
theorem fairSplit_nodeMeta {d : ℕ} (hd : 0 < d) (mu : NodeMeta hd) (h2 : 2 ≤ mu.P.card)
    (jBest : Fin d) (hj : bboxSide mu.P mu.hP jBest = bboxMaxSide hd mu.P mu.hP) :
    let mid : ℝ := (bboxLo mu.P mu.hP jBest + bboxHi mu.P mu.hP jBest) / 2
    let P₁ : Finset (Point d) := mu.P.filter fun p ↦ p jBest < mid
    let P₂ : Finset (Point d) := mu.P.filter fun p ↦ mid ≤ p jBest
    ∃ (m₁ m₂ : NodeMeta hd),
      m₁.P = P₁ ∧ m₂.P = P₂ ∧
      m₁.B = mu.B.splitLeft jBest mid ∧ m₂.B = mu.B.splitRight jBest mid ∧
      mu.P = m₁.P ∪ m₂.P ∧ Disjoint m₁.P m₂.P ∧
      m₁.P.card < mu.P.card ∧ m₂.P.card < mu.P.card ∧
      (∀ p, m₁.B.Mem p → mu.B.Mem p) ∧ (∀ p, m₂.B.Mem p → mu.B.Mem p) ∧
      (∀ p, ¬ (m₁.B.Mem p ∧ m₂.B.Mem p)) ∧
      m₁.B.SideGe (bboxMaxSide hd mu.P mu.hP / 2) ∧
      m₂.B.SideGe (bboxMaxSide hd mu.P mu.hP / 2) := by
  classical
  set mid : ℝ := (bboxLo mu.P mu.hP jBest + bboxHi mu.P mu.hP jBest) / 2
  set P₁ : Finset (Point d) := mu.P.filter fun p ↦ p jBest < mid
  set P₂ : Finset (Point d) := mu.P.filter fun p ↦ mid ≤ p jBest
  have hpos : 0 < bboxSide mu.P mu.hP jBest := hj ▸ bboxMaxSide_pos_of_two_le hd mu.hP h2
  have hpos' : 0 < bboxHi mu.P mu.hP jBest - bboxLo mu.P mu.hP jBest := by
    rwa [bboxSide_eq] at hpos
  obtain ⟨pLo, hpLoP, hpLo⟩ := exists_mem_eq_bboxLo mu.hP jBest
  obtain ⟨pHi, hpHiP, hpHi⟩ := exists_mem_eq_bboxHi mu.hP jBest
  have hP1ne : P₁.Nonempty := ⟨pLo, Finset.mem_filter.mpr ⟨hpLoP, by dsimp [mid]; linarith⟩⟩
  have hP2ne : P₂.Nonempty := ⟨pHi, Finset.mem_filter.mpr ⟨hpHiP, by dsimp [mid]; linarith⟩⟩
  have hP1sub : P₁ ⊆ mu.P := Finset.filter_subset _ _
  have hP2sub : P₂ ⊆ mu.P := Finset.filter_subset _ _
  have hP1lt : P₁.card < mu.P.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hP1sub, fun heq ↦ ?_⟩
    have hmem : pHi ∈ P₁ := heq.symm ▸ hpHiP
    rw [Finset.mem_filter] at hmem
    dsimp [mid] at hmem; linarith
  have hP2lt : P₂.card < mu.P.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hP2sub, fun heq ↦ ?_⟩
    have hmem : pLo ∈ P₂ := heq.symm ▸ hpLoP
    rw [Finset.mem_filter] at hmem
    dsimp [mid] at hmem; linarith
  have hL1 : bboxMaxSide hd P₁ hP1ne ≤ bboxMaxSide hd mu.P mu.hP :=
    bboxMaxSide_mono hd hP1ne mu.hP hP1sub
  have hL2 : bboxMaxSide hd P₂ hP2ne ≤ bboxMaxSide hd mu.P mu.hP :=
    bboxMaxSide_mono hd hP2ne mu.hP hP2sub
  have hj' : bboxHi mu.P mu.hP jBest - bboxLo mu.P mu.hP jBest = bboxMaxSide hd mu.P mu.hP := by
    rwa [bboxSide_eq] at hj
  have hB1_side : (mu.B.splitLeft jBest mid).SideGe (bboxMaxSide hd mu.P mu.hP / 2) := by
    intro c
    by_cases hc : c = jBest
    · subst c
      simp only [OuterBox.splitLeft_self]
      have hlo := (mu.hMem pLo hpLoP jBest).1
      cases hBj1 : (mu.B jBest).1 with
      | none => trivial
      | some a =>
        rw [hBj1] at hlo
        dsimp [mid]; linarith
    · simpa [OuterBox.splitLeft_ne _ _ hc] using mu.hSide c
  have hB2_side : (mu.B.splitRight jBest mid).SideGe (bboxMaxSide hd mu.P mu.hP / 2) := by
    intro c
    by_cases hc : c = jBest
    · subst c
      simp only [OuterBox.splitRight_self]
      have hhi := (mu.hMem pHi hpHiP jBest).2
      cases hBj2 : (mu.B jBest).2 with
      | none => trivial
      | some b =>
        rw [hBj2] at hhi
        dsimp [mid]; linarith
    · simpa [OuterBox.splitRight_ne _ _ hc] using mu.hSide c
  have hB1_mem : ∀ p ∈ P₁, (mu.B.splitLeft jBest mid).Mem p := by
    intro p hp c
    rw [Finset.mem_filter] at hp
    by_cases hc : c = jBest
    · subst c; simpa [OuterBox.splitLeft_self] using ⟨(mu.hMem p hp.1 jBest).1, hp.2⟩
    · simpa [OuterBox.splitLeft_ne _ _ hc] using mu.hMem p hp.1 c
  have hB2_mem : ∀ p ∈ P₂, (mu.B.splitRight jBest mid).Mem p := by
    intro p hp c
    rw [Finset.mem_filter] at hp
    by_cases hc : c = jBest
    · subst c; simpa [OuterBox.splitRight_self] using ⟨hp.2, (mu.hMem p hp.1 jBest).2⟩
    · simpa [OuterBox.splitRight_ne _ _ hc] using mu.hMem p hp.1 c
  refine ⟨⟨P₁, mu.B.splitLeft jBest mid, hP1ne, hB1_mem, hB1_side.mono (by linarith)⟩,
    ⟨P₂, mu.B.splitRight jBest mid, hP2ne, hB2_mem, hB2_side.mono (by linarith)⟩,
    rfl, rfl, rfl, rfl, ?_, ?_, hP1lt, hP2lt, ?_, ?_, ?_, hB1_side, hB2_side⟩
  · ext p
    simp only [Finset.mem_union, P₁, P₂, Finset.mem_filter]
    constructor
    · intro hp; rcases lt_or_ge (p jBest) mid with hlt | hge
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hge⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2; linarith
  · intro p hp c
    by_cases hc : c = jBest
    · subst c
      have hpj := hp jBest
      simp only [OuterBox.splitLeft_self] at hpj
      refine ⟨hpj.1, ?_⟩
      have hhi := (mu.hMem pHi hpHiP jBest).2
      cases hBj2 : (mu.B jBest).2 with
      | none => trivial
      | some b =>
        rw [hBj2] at hhi; simp only at hhi
        dsimp [mid] at hpj ⊢; linarith [hpj.2]
    · simpa [OuterBox.splitLeft_ne _ _ hc] using hp c
  · intro p hp c
    by_cases hc : c = jBest
    · subst c
      have hpj := hp jBest
      simp only [OuterBox.splitRight_self] at hpj
      refine ⟨?_, hpj.2⟩
      have hlo := (mu.hMem pLo hpLoP jBest).1
      cases hBj1 : (mu.B jBest).1 with
      | none => trivial
      | some a =>
        rw [hBj1] at hlo; simp only at hlo
        dsimp [mid] at hpj ⊢; linarith [hpj.1]
    · simpa [OuterBox.splitRight_ne _ _ hc] using hp c
  · intro p ⟨h1, h2'⟩
    have h1j := h1 jBest; have h2j := h2' jBest
    simp only [OuterBox.splitLeft_self, OuterBox.splitRight_self] at h1j h2j
    linarith [h1j.2, h2j.1]

/-- Node `u` is finalized as a leaf or internal node in `(treeNodeBase, treeCtrBase)`. -/
@[expose] def NodeFinalized {d : ℕ} (hd : 0 < d) (mem : ℕ → realRAM.Value)
    (treeNodeBase treeCtrBase : ℕ) (pts : List (Point d))
    (nextNode : ℕ) (nmeta : ℕ → NodeMeta hd) (u : ℕ) : Prop :=
  let mu := nmeta u
  (mu.P.card = 1 ∧
    ∃ (pIdx : ℕ) (hp : pIdx < pts.length),
      mu.P = {pts[pIdx]'hp} ∧
      mem (treeNodeBase + 4 * u) = .inl 0 ∧
      mem (treeNodeBase + 4 * u + 1) = .inl pIdx ∧
      mem (treeNodeBase + 4 * u + 3) = .inr (0 : ℝ) ∧
      ∀ j : Fin d, mem (treeCtrBase + u * d + j.val) = .inr ((pts[pIdx]'hp) j)) ∨
  (2 ≤ mu.P.card ∧
    ∃ ul ur : ℕ, u < ul ∧ u < ur ∧ ul ≠ ur ∧ ul < nextNode ∧ ur < nextNode ∧
      mem (treeNodeBase + 4 * u) = .inl 1 ∧
      mem (treeNodeBase + 4 * u + 1) = .inl ul ∧
      mem (treeNodeBase + 4 * u + 2) = .inl ur ∧
      mem (treeNodeBase + 4 * u + 3) = .inr (bboxMaxSide hd mu.P mu.hP) ∧
      (∀ j : Fin d, mem (treeCtrBase + u * d + j.val) = .inr (bboxCenter mu.P mu.hP j)) ∧
      mu.P = (nmeta ul).P ∪ (nmeta ur).P ∧
      Disjoint (nmeta ul).P (nmeta ur).P ∧
      (nmeta ul).P.card < mu.P.card ∧
      (nmeta ur).P.card < mu.P.card ∧
      (∀ p, (nmeta ul).B.Mem p → mu.B.Mem p) ∧
      (∀ p, (nmeta ur).B.Mem p → mu.B.Mem p) ∧
      (∀ p, ¬ ((nmeta ul).B.Mem p ∧ (nmeta ur).B.Mem p)) ∧
      (nmeta ul).B.SideGe (bboxMaxSide hd mu.P mu.hP / 2) ∧
      (nmeta ur).B.SideGe (bboxMaxSide hd mu.P mu.hP / 2))

theorem NodeFinalized.mono {d : ℕ} {hd : 0 < d} {m₁ m₂ : ℕ → realRAM.Value}
    {treeNodeBase treeCtrBase : ℕ} {pts : List (Point d)}
    {nn₁ nn₂ : ℕ} {nmeta₁ nmeta₂ : ℕ → NodeMeta hd} {u : ℕ}
    (h : NodeFinalized hd m₁ treeNodeBase treeCtrBase pts nn₁ nmeta₁ u)
    (hnn : nn₁ ≤ nn₂)
    (hnmeta : ∀ v < nn₁, nmeta₂ v = nmeta₁ v)
    (huLt : u < nn₁)
    (hTN : ∀ k < 4, m₂ (treeNodeBase + 4 * u + k) = m₁ (treeNodeBase + 4 * u + k))
    (hTC : ∀ j : Fin d, m₂ (treeCtrBase + u * d + j.val) = m₁ (treeCtrBase + u * d + j.val)) :
    NodeFinalized hd m₂ treeNodeBase treeCtrBase pts nn₂ nmeta₂ u := by
  have hmu : nmeta₂ u = nmeta₁ u := hnmeta u huLt
  rcases h with ⟨hc1, pIdx, hp, hP, hk, hl, hms, hctr⟩ |
    ⟨hc2, ul, ur, hulGt, hurGt, hne, hulLt, hurLt, hk, hl, hr, hms, hctr,
      hU, hD, hcl, hcr, hbl, hbr, hbD, hsl, hsr⟩
  · left
    dsimp only; rw [hmu]
    exact ⟨hc1, pIdx, hp, hP, (hTN 0 (by omega)).trans hk, (hTN 1 (by omega)).trans hl,
      (hTN 3 (by omega)).trans hms, fun j ↦ (hTC j).trans (hctr j)⟩
  · right
    dsimp only; rw [hmu]
    refine ⟨hc2, ul, ur, hulGt, hurGt, hne, by omega, by omega,
      (hTN 0 (by omega)).trans hk, (hTN 1 (by omega)).trans hl, (hTN 2 (by omega)).trans hr,
      (hTN 3 (by omega)).trans hms, fun j ↦ (hTC j).trans (hctr j), ?_⟩
    rw [hnmeta ul hulLt, hnmeta ur hurLt]
    exact ⟨hU, hD, hcl, hcr, hbl, hbr, hbD, hsl, hsr⟩

/-- Specification of one bucket produced by `wspdPartialSplitCode`. -/
structure WSPDBucket where
  /-- Tree node index assigned to this bucket. -/
  node : ℕ
  /-- Starting offset inside `[off, off + m)`. -/
  off : ℕ
  /-- Number of points in this bucket (`1 ≤ len ≤ m / 2`). -/
  len : ℕ
  /-- Exact finset of point indices (`< n`) belonging to this bucket. -/
  idxs : Finset ℕ

/-- Bucket array `bktArr` stores `bkts` as 4-word records `(node, off, len, off)`. -/
@[expose] def BucketsAt (mem : ℕ → realRAM.Value) (bktArrBase : ℕ) (bkts : List WSPDBucket) :
    Prop :=
  ∀ (k : ℕ) (hk : k < bkts.length),
    mem (bktArrBase + 4 * k) = .inl (bkts[k]'hk).node ∧
    mem (bktArrBase + 4 * k + 1) = .inl (bkts[k]'hk).off ∧
    mem (bktArrBase + 4 * k + 2) = .inl (bkts[k]'hk).len ∧
    mem (bktArrBase + 4 * k + 3) = .inl (bkts[k]'hk).off

theorem erase_list_props {α : Type*} [DecidableEq α] {L : List α} {p : α}
    (hNd : L.Nodup) (hp : p ∈ L) :
    (L.erase p).Nodup ∧ (L.erase p).length + 1 = L.length ∧
    (∀ q, q ∈ L.erase p ↔ q ∈ L ∧ q ≠ p) := by
  refine ⟨hNd.erase p, ?_, fun q ↦ ?_⟩
  · rw [List.length_erase_of_mem hp]; have := List.length_pos_of_mem hp; omega
  · rw [List.Nodup.mem_erase_iff hNd]; tauto

theorem pairwise_erase {α : Type*} [DecidableEq α] {R : α → α → Prop} {L : List α}
    (h : L.Pairwise R) (p : α) : (L.erase p).Pairwise R :=
  h.sublist List.erase_sublist

theorem card_idxPtsSet_of_nodup {d : ℕ} {pts : List (Point d)} (hPtsNd : pts.Nodup)
    {L : List ℕ} (hLnd : L.Nodup) (hLbnd : ∀ p ∈ L, p < pts.length) :
    (idxPtsSet pts L).card = L.length := by
  classical
  rw [← List.toFinset_card_of_nodup hLnd]
  symm
  refine Finset.card_bij (fun i hi ↦ pts[i]'(hLbnd i (List.mem_toFinset.mp hi))) ?_ ?_ ?_
  · intro i hi
    exact (mem_idxPtsSet_iff hLbnd _).mpr ⟨i, List.mem_toFinset.mp hi,
      hLbnd i (List.mem_toFinset.mp hi), rfl⟩
  · intro a ha b hb hab
    exact Fin.mk.inj (List.nodup_iff_injective_getElem.mp hPtsNd
      (a₁ := ⟨a, hLbnd a (List.mem_toFinset.mp ha)⟩)
      (a₂ := ⟨b, hLbnd b (List.mem_toFinset.mp hb)⟩) hab)
  · intro q hq
    rcases (mem_idxPtsSet_iff hLbnd q).mp hq with ⟨i, hi, _, rfl⟩
    exact ⟨i, List.mem_toFinset.mpr hi, rfl⟩

theorem idxPtsSet_eq_of_toFinset {d : ℕ} {pts : List (Point d)} {L₁ L₂ : List ℕ}
    (h1 : ∀ p ∈ L₁, p < pts.length) (h2 : ∀ p ∈ L₂, p < pts.length)
    (hfs : L₁.toFinset = L₂.toFinset) :
    idxPtsSet pts L₁ = idxPtsSet pts L₂ := by
  ext q
  rw [mem_idxPtsSet_iff h1, mem_idxPtsSet_iff h2]
  constructor <;> rintro ⟨i, hi, hlt, rfl⟩
  · exact ⟨i, List.mem_toFinset.mp (hfs ▸ List.mem_toFinset.mpr hi), hlt, rfl⟩
  · exact ⟨i, List.mem_toFinset.mp (hfs.symm ▸ List.mem_toFinset.mpr hi), hlt, rfl⟩

/-! ### Helper: record one bucket and increment `rtWriteOff` -/

/-- Write a 4-word bucket record `(rNode, rtWriteOff, rLen, rtWriteOff)` at
`bktArrBase + 4 * rtBktCnt`, then advance `rtWriteOff += rLen`. Uses scratch `rtI, rtAddr`. -/
def wspdWriteBucketCode (rNode rLen : Fin rWSPD) : RCode rWSPD :=
  .seq (rConstNat rtI 4)
  (.seq (rNatMul rtAddr rtBktCnt rtI)
  (.seq (rNatAdd rtAddr rwBktArr rtAddr)
  (.seq (rStore rtAddr rNode)
  (.seq (rConstNat rtI 1)
  (.seq (rNatAdd rtAddr rtAddr rtI)
  (.seq (rStore rtAddr rtWriteOff)
  (.seq (rNatAdd rtAddr rtAddr rtI)
  (.seq (rStore rtAddr rLen)
  (.seq (rNatAdd rtAddr rtAddr rtI)
  (.seq (rStore rtAddr rtWriteOff)
        (rNatAdd rtWriteOff rtWriteOff rLen)))))))))))

theorem exec_wspdWriteBucketCode {x : RData rWSPD} {rNode rLen : Fin rWSPD}
    (hN1 : rNode ≠ rtI) (hN2 : rNode ≠ rtAddr)
    (hL1 : rLen ≠ rtI) (hL2 : rLen ≠ rtAddr)
    {bktArrBase bktCnt node writeOff len : ℕ}
    (hBkt : x.regs rwBktArr = .inl bktArrBase)
    (hCnt : x.regs rtBktCnt = .inl bktCnt)
    (hWO : x.regs rtWriteOff = .inl writeOff)
    (hNd : x.regs rNode = .inl node)
    (hLn : x.regs rLen = .inl len) :
    ∃ y : RData rWSPD,
      RExecWithin rWSPD (wspdWriteBucketCode rNode rLen) x y 12 ∧
      (∀ reg, reg ∉ ([rtWriteOff, rtI, rtAddr] : List (Fin rWSPD)) → y.regs reg = x.regs reg) ∧
      y.regs rtWriteOff = .inl (writeOff + len) ∧
      (∀ a, a < bktArrBase + 4 * bktCnt ∨ bktArrBase + 4 * bktCnt + 4 ≤ a → y.mem a = x.mem a) ∧
      y.mem (bktArrBase + 4 * bktCnt) = .inl node ∧
      y.mem (bktArrBase + 4 * bktCnt + 1) = .inl writeOff ∧
      y.mem (bktArrBase + 4 * bktCnt + 2) = .inl len ∧
      y.mem (bktArrBase + 4 * bktCnt + 3) = .inl writeOff := by
  let S : List (Fin rWSPD) := [rtWriteOff, rtI, rtAddr]
  have h4eq : bktCnt * 4 = 4 * bktCnt := Nat.mul_comm _ _
  let a1 := x.set rtI (.inl 4)
  let a2 := a1.set rtAddr (.inl (4 * bktCnt))
  let a3 := a2.set rtAddr (.inl (bktArrBase + 4 * bktCnt))
  let a4 := a3.write (bktArrBase + 4 * bktCnt) (.inl node)
  let a5 := a4.set rtI (.inl 1)
  let a6 := a5.set rtAddr (.inl (bktArrBase + 4 * bktCnt + 1))
  let a7 := a6.write (bktArrBase + 4 * bktCnt + 1) (.inl writeOff)
  let a8 := a7.set rtAddr (.inl (bktArrBase + 4 * bktCnt + 2))
  let a9 := a8.write (bktArrBase + 4 * bktCnt + 2) (.inl len)
  let a10 := a9.set rtAddr (.inl (bktArrBase + 4 * bktCnt + 3))
  let a11 := a10.write (bktArrBase + 4 * bktCnt + 3) (.inl writeOff)
  let a12 := a11.set rtWriteOff (.inl (writeOff + len))
  have e1 := exec_rConstNat rtI 4 x
  have e2 : RExecWithin rWSPD (rNatMul rtAddr rtBktCnt rtI) a1 a2 1 := by
    have hc : a1.regs rtBktCnt = .inl bktCnt := by
      dsimp [a1]; rw [rdata_set_regs_of_ne _ (by decide), hCnt]
    simpa [a2, h4eq] using exec_rNatMul (d := rtAddr) hc (rdata_set_regs_self _ _ _)
  have e3 : RExecWithin rWSPD (rNatAdd rtAddr rwBktArr rtAddr) a2 a3 1 :=
    exec_rNatAdd
      (by dsimp [a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hBkt)
      (rdata_set_regs_self _ _ _)
  have e4 : RExecWithin rWSPD (rStore rtAddr rNode) a3 a4 1 := by
    have hn : a3.regs rNode = .inl node := by
      dsimp [a3, a2, a1]
      rw [rdata_set_regs_of_ne _ hN2, rdata_set_regs_of_ne _ hN2, rdata_set_regs_of_ne _ hN1, hNd]
    simpa [a4, hn] using
      exec_rStore (a := rtAddr) (s := rNode) (x := a3) (rdata_set_regs_self _ _ _)
  have e5 := exec_rConstNat rtI 1 a4
  have e6 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtI) a5 a6 1 :=
    exec_rNatAdd
      (by dsimp [a5, a4, a3]
          rw [rdata_set_regs_of_ne _ (by decide), rdata_write_regs, rdata_set_regs_self])
      (rdata_set_regs_self _ _ _)
  have e7 : RExecWithin rWSPD (rStore rtAddr rtWriteOff) a6 a7 1 := by
    have hw : a6.regs rtWriteOff = .inl writeOff := by
      dsimp [a6, a5, a4, a3, a2, a1]
      repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
      exact hWO
    simpa [a7, hw] using
      exec_rStore (a := rtAddr) (s := rtWriteOff) (x := a6) (rdata_set_regs_self _ _ _)
  have e8 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtI) a7 a8 1 := by
    have h1 : a7.regs rtI = .inl 1 := by
      dsimp [a7, a6]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
    have ha : a7.regs rtAddr = .inl (bktArrBase + 4 * bktCnt + 1) := by
      dsimp [a7]; exact rdata_set_regs_self _ _ _
    have heq : bktArrBase + 4 * bktCnt + 1 + 1 = bktArrBase + 4 * bktCnt + 2 := by omega
    simpa [a8, heq] using exec_rNatAdd (d := rtAddr) ha h1
  have e9 : RExecWithin rWSPD (rStore rtAddr rLen) a8 a9 1 := by
    have hl : a8.regs rLen = .inl len := by
      dsimp [a8, a7, a6, a5, a4, a3, a2, a1]
      repeat (first
        | rw [rdata_write_regs]
        | rw [rdata_set_regs_of_ne _ hL1]
        | rw [rdata_set_regs_of_ne _ hL2])
      exact hLn
    simpa [a9, hl] using
      exec_rStore (a := rtAddr) (s := rLen) (x := a8) (rdata_set_regs_self _ _ _)
  have e10 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtI) a9 a10 1 := by
    have h1 : a9.regs rtI = .inl 1 := by
      dsimp [a9, a8, a7, a6]
      repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
      exact rdata_set_regs_self _ _ _
    have ha : a9.regs rtAddr = .inl (bktArrBase + 4 * bktCnt + 2) := by
      dsimp [a9]; exact rdata_set_regs_self _ _ _
    have heq : bktArrBase + 4 * bktCnt + 2 + 1 = bktArrBase + 4 * bktCnt + 3 := by omega
    simpa [a10, heq] using exec_rNatAdd (d := rtAddr) ha h1
  have e11 : RExecWithin rWSPD (rStore rtAddr rtWriteOff) a10 a11 1 := by
    have hw : a10.regs rtWriteOff = .inl writeOff := by
      dsimp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
      repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
      exact hWO
    simpa [a11, hw] using
      exec_rStore (a := rtAddr) (s := rtWriteOff) (x := a10) (rdata_set_regs_self _ _ _)
  have e12 : RExecWithin rWSPD (rNatAdd rtWriteOff rtWriteOff rLen) a11 a12 1 :=
    exec_rNatAdd
      (by dsimp [a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
          repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
          exact hWO)
      (by dsimp [a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
          repeat (first
            | rw [rdata_write_regs]
            | rw [rdata_set_regs_of_ne _ hL1]
            | rw [rdata_set_regs_of_ne _ hL2])
          exact hLn)
  refine ⟨a12,
    (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq
      (e10.seq (e11.seq e12))))))))))).mono (by linarith),
    fun reg hreg ↦ by
      dsimp [a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
      repeat (first
        | rw [rdata_write_regs]
        | rw [rdata_set_of_not_mem hreg (by decide)]),
    rdata_set_regs_self _ _ _,
    fun a ha ↦ by
      dsimp [a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
      repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)]),
    by dsimp [a12, a11, a10, a9, a8, a7, a6, a5, a4]
       repeat (first
         | rw [rdata_set_mem]
         | rw [rdata_write_mem_of_ne _ (by omega)]
         | rw [rdata_write_mem_self]),
    by dsimp [a12, a11, a10, a9, a8, a7]
       repeat (first
         | rw [rdata_set_mem]
         | rw [rdata_write_mem_of_ne _ (by omega)]
         | rw [rdata_write_mem_self]),
    by dsimp [a12, a11, a10, a9]
       repeat (first
         | rw [rdata_set_mem]
         | rw [rdata_write_mem_of_ne _ (by omega)]
         | rw [rdata_write_mem_self]),
    by dsimp [a12, a11]; rw [rdata_write_mem_self]⟩

/-! ### Partial-split loop body and loop invariant -/

/-- Registers clobbered by `wspdPartialSplitStepCode` and `wspdPartialSplitCode`. -/
@[expose] def splitScratchRegs : List (Fin rWSPD) :=
  [rwNextNode, rtWriteOff, rtCurNode, rtHalf, rtRem, rtBktCnt, rtBestJ, rtBestMid,
    rtSzSmall, rtLeftSmall, rtPt, rtJ, rtI, rtR, rtRow, rtAddr, rtTmp, rtVal1, rtVal2]

/-- One iteration of the partial-split-tree `while rtHalf < rtRem` loop: finds the longest axis
of `rtCurNode`, runs lockstep scan, allocates two child node indices, writes the internal node,
records the smaller child as a bucket, tags and unlinks its points from all `d` DLLs, and updates
`rtBktCnt` and `rtRem`. -/
@[expose] def wspdPartialSplitStepCode : RCode rWSPD :=
  .seq wspdFindLongestAxisCode
  (.seq wspdLockstepScanCode
  (.seq (rCopy rtVal1 rwNextNode)
  (.seq (rConstNat rtTmp 1)
  (.seq (rNatAdd rtVal2 rtVal1 rtTmp)
  (.seq (rNatAdd rwNextNode rtVal2 rtTmp)
  (.seq (rConstNat rtI 4)
  (.seq (rNatMul rtAddr rtCurNode rtI)
  (.seq (rNatAdd rtAddr rwTreeNode rtAddr)
  (.seq (rStore rtAddr rtTmp)
  (.seq (rNatAdd rtAddr rtAddr rtTmp)
  (.seq (rStore rtAddr rtVal1)
  (.seq (rNatAdd rtAddr rtAddr rtTmp)
  (.seq (rStore rtAddr rtVal2)
  (.seq (.branch (tNatEq rtLeftSmall rtTmp)
          (.seq (rCopy rtRow rtVal1) (rCopy rtCurNode rtVal2))
          (.seq (rCopy rtRow rtVal2) (rCopy rtCurNode rtVal1)))
  (.seq (wspdWriteBucketCode rtRow rtSzSmall)
  (.seq (rConstNat rtBestJ 0)
  (.seq (.loop (tNatLt rtBestJ rtSzSmall)
    (.seq (rNatAdd rtAddr rwSmallBuf rtBestJ)
    (.seq (rLoad rtPt rtAddr)
    (.seq (rNatAdd rtAddr rwPtBkt rtPt)
    (.seq (rStore rtAddr rtBktCnt)
    (.seq wspdUnlinkPointCode
    (.seq (rConstNat rtTmp 1)
          (rNatAdd rtBestJ rtBestJ rtTmp))))))))
  (.seq (rConstNat rtTmp 1)
  (.seq (rNatAdd rtBktCnt rtBktCnt rtTmp)
        (rNatSub rtRem rtRem rtSzSmall))))))))))))))))))))

/-- Loop invariant for the partial-split `while rtHalf < rtRem` loop, parameterized by remaining
points `rem`. -/
@[expose] def SplitInv {d : ℕ} (hd : 0 < d) (x : RData rWSPD) (pts : List (Point d))
    (prevBase nextBase headBase tailBase ptBktBase bktArrBase treeNodeBase treeCtrBase
      curNode0 off m nextNode0 : ℕ)
    (lists0 : Fin d → List ℕ) (nmeta0 : ℕ → NodeMeta hd)
    (st : RData rWSPD) (rem : ℕ) : Prop :=
  let n := pts.length
  (∀ reg, reg ∉ splitScratchRegs → st.regs reg = x.regs reg) ∧
  st.regs rtHalf = .inl (m / 2) ∧
  st.regs rtRem = .inl rem ∧
  1 ≤ rem ∧ rem ≤ m ∧
  (∀ a, a < prevBase ∨
    (bktArrBase + 4 * n ≤ a ∧ a < treeNodeBase) ∨
    treeCtrBase + 2 * d * n ≤ a → st.mem a = x.mem a) ∧
  ∃ (curNode nn : ℕ) (nmeta : ℕ → NodeMeta hd) (lists : Fin d → List ℕ)
    (bkts : List WSPDBucket) (newInt : List ℕ),
    st.regs rtCurNode = .inl curNode ∧
    st.regs rwNextNode = .inl nn ∧
    st.regs rtWriteOff = .inl (off + (m - rem)) ∧
    st.regs rtBktCnt = .inl bkts.length ∧
    nn = nextNode0 + 2 * bkts.length ∧
    bkts.length + rem ≤ m ∧
    curNode < nn ∧
    (curNode = curNode0 ∨ nextNode0 ≤ curNode) ∧
    curNode ∉ newInt ∧
    ((bkts.length = 0 ∧ curNode = curNode0) ∨ (0 < bkts.length ∧ curNode0 ∈ newInt)) ∧
    (∀ u < nextNode0, nmeta u = nmeta0 u) ∧
    (∀ u < nextNode0, u ≠ curNode0 →
      (∀ k < 4, st.mem (treeNodeBase + 4 * u + k) = x.mem (treeNodeBase + 4 * u + k)) ∧
      (∀ j : Fin d,
        st.mem (treeCtrBase + u * d + j.val) = x.mem (treeCtrBase + u * d + j.val))) ∧
    (∀ j : Fin d, OneDLLAt st.mem prevBase nextBase headBase tailBase n j.val (lists j)) ∧
    (∀ j : Fin d, (lists j).length = rem) ∧
    (∀ j : Fin d, (lists j).toFinset = (lists ⟨0, hd⟩).toFinset) ∧
    (∀ j : Fin d, (lists j).Pairwise fun a b ↦
      (if h : a < n then (pts[a]'h) j else 0) ≤
      (if h : b < n then (pts[b]'h) j else 0)) ∧
    (nmeta curNode).P = idxPtsSet pts (lists ⟨0, hd⟩) ∧
    newInt.length = bkts.length ∧
    newInt.Nodup ∧
    (∀ u ∈ newInt, u = curNode0 ∨ (nextNode0 ≤ u ∧ u < nn)) ∧
    (∀ u ∈ newInt, 2 ≤ (nmeta u).P.card) ∧
    (∀ u ∈ newInt, NodeFinalized hd st.mem treeNodeBase treeCtrBase pts nn nmeta u) ∧
    BucketsAt st.mem bktArrBase bkts ∧
    (∀ (k : ℕ) (hk : k < bkts.length),
      let bk := bkts[k]'hk
      1 ≤ bk.len ∧ bk.len ≤ m / 2 ∧ bk.idxs.card = bk.len ∧
      bk.node < nn ∧ nextNode0 ≤ bk.node ∧ bk.node ≠ curNode ∧ bk.node ∉ newInt ∧
      (nmeta bk.node).P = idxPtsSet pts bk.idxs.toList ∧
      (∀ p ∈ bk.idxs, p < n ∧ st.mem (ptBktBase + p) = .inl k)) ∧
    (∀ (k₁ k₂ : ℕ) (h1 : k₁ < bkts.length) (h2 : k₂ < bkts.length), k₁ ≠ k₂ →
      (bkts[k₁]'h1).node ≠ (bkts[k₂]'h2).node ∧
      Disjoint (bkts[k₁]'h1).idxs (bkts[k₂]'h2).idxs ∧
      ((bkts[k₁]'h1).off + (bkts[k₁]'h1).len ≤ (bkts[k₂]'h2).off ∨
        (bkts[k₂]'h2).off + (bkts[k₂]'h2).len ≤ (bkts[k₁]'h1).off)) ∧
    (∀ (k : ℕ) (hk : k < bkts.length),
      off ≤ (bkts[k]'hk).off ∧ (bkts[k]'hk).off + (bkts[k]'hk).len ≤ off + (m - rem)) ∧
    (∀ (k : ℕ) (hk : k < bkts.length),
      Disjoint (bkts[k]'hk).idxs (lists ⟨0, hd⟩).toFinset) ∧
    (∀ p, p ∈ lists0 ⟨0, hd⟩ ↔
      p ∈ lists ⟨0, hd⟩ ∨ ∃ (k : ℕ) (hk : k < bkts.length), p ∈ (bkts[k]'hk).idxs) ∧
    (∀ v, nextNode0 ≤ v → v < nn →
      v = curNode ∨ v ∈ newInt ∨ ∃ (k : ℕ) (hk : k < bkts.length), (bkts[k]'hk).node = v) ∧
    (∀ u₁ ∈ newInt, ∀ u₂ ∈ newInt, u₁ ≠ u₂ →
      ∀ a b c e,
        st.mem (treeNodeBase + 4 * u₁ + 1) = .inl a →
        st.mem (treeNodeBase + 4 * u₁ + 2) = .inl b →
        st.mem (treeNodeBase + 4 * u₂ + 1) = .inl c →
        st.mem (treeNodeBase + 4 * u₂ + 2) = .inl e →
        a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e) ∧
    (∀ u ∈ newInt, ∀ a b,
      st.mem (treeNodeBase + 4 * u + 1) = .inl a →
      st.mem (treeNodeBase + 4 * u + 2) = .inl b →
      nextNode0 ≤ a ∧ nextNode0 ≤ b) ∧
    (∀ v, nextNode0 ≤ v → v < nn →
      ∃ u ∈ newInt,
        st.mem (treeNodeBase + 4 * u + 1) = .inl v ∨
        st.mem (treeNodeBase + 4 * u + 2) = .inl v)

end Papers.arxiv_2502_17600
