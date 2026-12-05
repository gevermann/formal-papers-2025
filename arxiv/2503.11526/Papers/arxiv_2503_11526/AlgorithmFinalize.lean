module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Taikun Zhu, Kai Jin, "Sum-of-Max
   Chain Partition of a Tree", arXiv:2503.11526, https://arxiv.org/abs/2503.11526. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11526.AlgorithmProcess

/-!
# Sum-of-Max Chain Partition: Finalizing Vertex `v` (Steps 5–7 of Algorithm 1)

This module verifies Steps 5–7 of **Algorithm 1 (`compute_F(v)`)** (`main.tex:522-526`): after
`Update-s-maximal(v)` finishes with `P = lostMaxSet v`, inserting `(v, w_v)` into `W^{(v)}`,
extracting `findMin(H_v)` into `\overline{H}^{(v)}` (recording `repBH v`), and setting
`dp v := keyValue(\overline{H}^{(v)}, findMin(\overline{H}^{(v)}))` establishes the full subtree
postcondition `SubtreePost` (Propositions 1–4, Remark 3, and `dp v = F[v]` via Lemma 2) while
preserving the frame outside `T_v`.

## Main results

* `updateMaximalDone_to_subtreePost`: bridges `ProcChildrenInv` + completed `UpdateMaximalInv`
  into `SubtreePost`, `FramePreserved`, and exact step-5–7 time bounds.

## References

* Ruixi Luo, Taikun Zhu, Kai Jin, *Sum-of-Max Chain Partition of a Tree*, `arXiv:2503.11526`.
-/

public section

namespace Papers.arxiv_2503_11526

open Cslib.Algorithms.Lean
open Cslib.DataStructure.DisjointSet
open BinomialHeap DisjointSetRep

section AlgorithmFinalize

variable {n : ℕ} {W C R : Type*}
  [AddCommGroup W] [LinearOrder W]
  [AddCommGroup C] [LinearOrder C]
  [AddCommGroup R] [LinearOrder R]

private theorem ite_congr_iff'' {α : Type*} {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    {a b : α} (h : p ↔ q) : (@ite _ p dp a b) = (@ite _ q dq a b) := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · simp [hp, show ¬q from fun hq ↦ hp (h.mpr hq)]

private theorem ite_eq_left'' {α : Type*} {p : Prop} {dp : Decidable p} {a b : α} (h : p) :
    (@ite _ p dp a b) = a := by simp [h]

private theorem ite_eq_right'' {α : Type*} {p : Prop} {dp : Decidable p} {a b : α} (h : ¬p) :
    (@ite _ p dp a b) = b := by simp [h]

omit [AddCommGroup R] in
private theorem notMem_lostMaxSet_of_mem_winStar [IsOrderedAddMonoid W]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r v x : Fin n}
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (rk : Fin n → R)
    (hxv : x ≠ v) (hx : x ∈ winStar hT r w w₀ rk v) :
    x ∉ lostMaxSet hT r w w₀ rk v := by
  have h : x ∈ candMaxSet hT r w w₀ rk v \ lostMaxSet hT r w w₀ rk v := by
    rw [candMaxSet_sdiff_lostMaxSet hT hw0 w₀ rk]
    exact Finset.mem_erase.mpr ⟨hxv, hx⟩
  exact (Finset.mem_sdiff.mp h).2

omit [AddCommGroup R] in
/-- For every `u ∈ win_v \ {v}` with child-subtree `c = childAnc v u`, the child bucket owner
`x = bucketOwner c u` belongs to `candMaxSet v`, and `bucketOwner v u` becomes `v` iff `x` lost
rank-maximality (`x ∈ lostMaxSet v`), staying `x` otherwise. -/
private theorem bucketOwner_eq_ite_lostMaxSet [IsOrderedAddMonoid W]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r v u : Fin n}
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (rk : Fin n → R)
    (hu : u ∈ window hT r w w₀ v) (huv : u ≠ v) :
    bucketOwner hT r rk (childAnc hT r v u) u ∈ candMaxSet hT r w w₀ rk v ∧
      bucketOwner hT r rk v u =
        if bucketOwner hT r rk (childAnc hT r v u) u ∈ lostMaxSet hT r w w₀ rk v then v
        else bucketOwner hT r rk (childAnc hT r v u) u := by
  classical
  set c := childAnc hT r v u
  set x := bucketOwner hT r rk c u
  have hvu : hT.IsAncestor r v u := (mem_window.mp hu).1
  obtain ⟨hc, hu_Tc⟩ := childAnc_spec (mem_subtreeFinset.mpr hvu) huv
  have hu_wc : u ∈ window hT r w w₀ c :=
    mem_window_of_mem_window_ancestor hT hw0 w₀ hc.isAncestor (mem_subtreeFinset.mp hu_Tc) hu
  have hx_st : x ∈ winStar hT r w w₀ rk c := bucketOwner_mem_winStar hT hw0 w₀ rk hu_wc
  obtain ⟨hcx, hxu⟩ := bucketOwner_isAncestor hT rk (mem_subtreeFinset.mp hu_Tc)
  have hx_v : x ∈ window hT r w w₀ v :=
    mem_window_of_isAncestor_mem_window hT hw0 w₀ (hT.isAncestor_trans hc.isAncestor hcx) hxu hu
  have hx_cand : x ∈ candMaxSet hT r w w₀ rk v :=
    mem_candMaxSet.mpr ⟨c, mem_childrenOf.mpr hc, hx_st, hx_v⟩
  refine ⟨hx_cand, ?_⟩
  by_cases hx_lost : x ∈ lostMaxSet hT r w w₀ rk v
  · simp only [hx_lost, ↓reduceIte]
    have hxv : x ≠ v := (mem_candMaxSet_iff_childAnc.mp hx_cand).2.1
    have hx_not_v : x ∉ winStar hT r w w₀ rk v := fun h ↦
      notMem_lostMaxSet_of_mem_winStar hT hw0 w₀ rk hxv h hx_lost
    have hle_xv : rk x ≤ rk v :=
      rk_le_of_mem_winStar_inter_window_sdiff hT w w₀ rk hc hx_st hx_v hx_not_v
    have hno_max : ∀ q ∈ chainVertices hT r v u, q ≠ v → ¬IsRankMaximal hT r rk v q := by
      intro q hq_ch hqv hq_max_v
      have hq_c : q ∈ chainVertices hT r c u := by
        rw [chainVertices_eq_proper_union hc.isAncestor (mem_subtreeFinset.mp hu_Tc),
          properChainVertices_eq_chainVertices_treeParent hT hc.isAncestor hc.ne.symm,
          hT.isAncestor_treeParent_of_isChild hc, chainVertices_self] at hq_ch
        exact (Finset.mem_union.mp hq_ch).resolve_left (by simpa using hqv)
      obtain ⟨hcq, hqu⟩ := mem_chainVertices.mp hq_c
      have hq_v : q ∈ window hT r w w₀ v :=
        mem_window_of_isAncestor_mem_window hT hw0 w₀ hq_max_v.isAncestor hqu hu
      have hq_st_v : q ∈ winStar hT r w w₀ rk v := mem_winStar.mpr ⟨hq_v, hq_max_v⟩
      have hq_st_c : q ∈ winStar hT r w w₀ rk c :=
        mem_winStar_child_of_mem_winStar hT hw0 w₀ rk hc hcq hq_st_v
      have hq_max_c : IsRankMaximal hT r rk c q := (mem_winStar.mp hq_st_c).2
      have hvk_lt : rk v < rk q := hq_max_v.lt_of_mem_properChain
        (mem_properChainVertices.mpr ⟨hqv.symm, hT.isAncestor_refl r v, hq_max_v.isAncestor⟩)
      by_cases hqu_eq : q = u
      · subst q
        have hxu_eq : x = u := bucketOwner_eq_self hq_max_c
        exact hx_not_v (hxu_eq ▸ hq_st_v)
      · by_cases hu_max_c : IsRankMaximal hT r rk c u
        · have hxu_eq : x = u := bucketOwner_eq_self hu_max_c
          have hlt : rk q < rk u := hu_max_c.lt_of_mem_properChain
            (mem_properChainVertices.mpr ⟨hqu_eq, hcq, hqu⟩)
          rw [← hxu_eq] at hlt
          exact not_lt_of_ge hle_xv (lt_trans hvk_lt hlt)
        · have huc : u ≠ c := fun h ↦ hu_max_c (h ▸ isRankMaximal_self hT r rk c)
          have hxu_eq : x = nextRankMax hT r rk c u := bucketOwner_eq_nextRankMax hu_max_c
          have hqx : hT.IsAncestor r q x := by
            rw [hxu_eq]
            exact nextRankMax_isAncestor_of_isRankMaximal rk (mem_subtreeFinset.mp hu_Tc) huc
              (mem_properChainVertices.mpr ⟨hqu_eq, hcq, hqu⟩) hq_max_c
          by_cases hqx_eq : q = x
          · exact hx_not_v (hqx_eq ▸ hq_st_v)
          · have hlt : rk q < rk x := (mem_winStar.mp hx_st).2.lt_of_mem_properChain
              (mem_properChainVertices.mpr ⟨hqx_eq, hcq, hqx⟩)
            exact not_lt_of_ge hle_xv (lt_trans hvk_lt hlt)
    have hu_not_max : ¬IsRankMaximal hT r rk v u :=
      hno_max u (right_mem_chainVertices hvu) huv
    rw [bucketOwner_eq_nextRankMax hu_not_max]
    refine nextRankMax_eq_of_spec
      (mem_properChainVertices.mpr ⟨huv.symm, hT.isAncestor_refl r v, hvu⟩)
      (isRankMaximal_self hT r rk v) fun q hq hq_max ↦ ?_
    have hqv : q = v := by
      by_contra hne
      exact hno_max q (properChainVertices_subset_chainVertices hq) hne hq_max
    rw [hqv]
    exact hT.isAncestor_refl r v
  · simp only [hx_lost, ↓reduceIte]
    have hx_v_st : x ∈ winStar hT r w w₀ rk v := by
      have : x ∈ candMaxSet hT r w w₀ rk v \ lostMaxSet hT r w w₀ rk v :=
        Finset.mem_sdiff.mpr ⟨hx_cand, hx_lost⟩
      rw [candMaxSet_sdiff_lostMaxSet hT hw0 w₀ rk] at this
      exact (Finset.mem_erase.mp this).2
    by_cases hux : u = x
    · rw [hux]
      exact bucketOwner_eq_self (mem_winStar.mp hx_v_st).2
    · have hu_not_max_c : ¬IsRankMaximal hT r rk c u := fun h ↦
        hux (bucketOwner_eq_self h).symm
      have hu_not_max_v : ¬IsRankMaximal hT r rk v u := fun h ↦
        hu_not_max_c (mem_winStar.mp (mem_winStar_child_of_mem_winStar hT hw0 w₀ rk hc
          (mem_subtreeFinset.mp hu_Tc) (mem_winStar.mpr ⟨hu, h⟩))).2
      have huc : u ≠ c := fun h ↦ hu_not_max_c (h ▸ isRankMaximal_self hT r rk c)
      rw [bucketOwner_eq_nextRankMax hu_not_max_v]
      have hx_eq : x = nextRankMax hT r rk c u := bucketOwner_eq_nextRankMax hu_not_max_c
      rw [hx_eq] at hx_v_st ⊢
      exact nextRankMax_eq_child_of_mem_winStar hT w w₀ rk hc (mem_subtreeFinset.mp hu_Tc)
        huc hx_v_st

omit [AddCommGroup R] in
/-- For `u ∈ win*_v \ {v}`, `next_v(u)` equals `v` if `u ∈ Child(v)` or `next_c(u) ∈ lostMaxSet v`,
and equals `next_c(u)` otherwise. -/
private theorem nextRankMax_eq_ite_lostMaxSet [IsOrderedAddMonoid W]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r v u : Fin n}
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (rk : Fin n → R)
    (hu : u ∈ window hT r w w₀ v) (huv : u ≠ v) :
    nextRankMax hT r rk v u =
      if u ∈ childrenOf hT r v ∨
          nextRankMax hT r rk (childAnc hT r v u) u ∈ lostMaxSet hT r w w₀ rk v
      then v else nextRankMax hT r rk (childAnc hT r v u) u := by
  classical
  have hvu : hT.IsAncestor r v u := (mem_window.mp hu).1
  obtain ⟨hc, hu_Tc⟩ := childAnc_spec (mem_subtreeFinset.mpr hvu) huv
  by_cases huch : u ∈ childrenOf hT r v
  · simp only [huch, true_or, ↓reduceIte]
    have hpar_eq : hT.treeParent r u = v :=
      hT.isAncestor_treeParent_of_isChild (mem_childrenOf.mp huch)
    rw [← bucketOwner_treeParent_eq_nextRankMax hT rk hvu huv, hpar_eq]
    exact bucketOwner_eq_self (isRankMaximal_self hT r rk v)
  · simp only [huch, false_or]
    have huc : u ≠ childAnc hT r v u := fun h ↦ huch (h ▸ mem_childrenOf.mpr hc)
    have hur : u ≠ r := by
      rintro rfl
      exact huv (hT.isAncestor_antisymm (hT.isAncestor_root u v) hvu)
    set p := hT.treeParent r u
    have hcp : hT.IsAncestor r (childAnc hT r v u) p :=
      ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hur).mp
        (mem_subtreeFinset.mp hu_Tc)).resolve_left huc.symm
    have hpu : hT.IsAncestor r p u := hT.treeParent_isAncestor hur
    have hp_Tc : p ∈ subtreeFinset hT r (childAnc hT r v u) := mem_subtreeFinset.mpr hcp
    have hp_v : p ∈ window hT r w w₀ v :=
      mem_window_of_isAncestor_mem_window hT hw0 w₀ (hT.isAncestor_trans hc.isAncestor hcp) hpu hu
    have hpv : p ≠ v := fun h ↦ notMem_subtreeFinset_child hc (h ▸ hp_Tc)
    have hch_p : childAnc hT r v p = childAnc hT r v u := childAnc_eq hc hp_Tc
    have hbo_c : bucketOwner hT r rk (childAnc hT r v u) p =
        nextRankMax hT r rk (childAnc hT r v u) u :=
      bucketOwner_treeParent_eq_nextRankMax hT rk (mem_subtreeFinset.mp hu_Tc) huc
    have hbo_v : bucketOwner hT r rk v p = nextRankMax hT r rk v u :=
      bucketOwner_treeParent_eq_nextRankMax hT rk hvu huv
    have hstep := (bucketOwner_eq_ite_lostMaxSet hT hw0 w₀ rk hp_v hpv).2
    rw [hch_p, hbo_c, hbo_v] at hstep
    exact hstep

/-- Finalization of Steps 5–7 of Algorithm 1: after `updateMaximal` completes with
`P = lostMaxSet v`, inserting `(v, w v)` into `W^{(v)}`, inserting `findMin(H_v)` into
`\overline{H}^{(v)}` (and recording `repBH v`), and setting `dp v := keyValue(\overline{H}^{(v)},
findMin(\overline{H}^{(v)}))` establishes the complete `SubtreePost` (Propositions 1–4, Remark 3,
and `dp v = F[v]` via Lemma 2) and preserves the frame outside `T_v`. -/
theorem updateMaximalDone_to_subtreePost [IsOrderedAddMonoid W] [IsOrderedAddMonoid C]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r v : Fin n}
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R)
    {st₀ st₃ st₄ : AlgState n W C R} {sp₀ sp₃ sp₄ : StateSpec n W C R}
    (hproc : ProcChildrenInv hT r w w₀ hw s rk v (childrenOf hT r v) ∅ st₀ st₃ sp₀ sp₃)
    (hum : UpdateMaximalInv hT r w w₀ hw s rk v (lostMaxSet hT r w w₀ rk v) st₄ sp₄)
    (hum_fr : UpdateMaximalFrame hT r v st₃ st₄ sp₃ sp₄) :
    let rInsW := st₄.heapW.insert v v (w v)
    let rMinH := BinomialHeap.findMin st₄.heapH v
    let bhStep : AlgState n W C R × ℕ :=
      match rMinH.ret with
      | none => ({ st₄ with heapW := rInsW.ret }, rMinH.time + 1)
      | some z =>
          let rKz := BinomialHeap.keyValue st₄.heapH z
          let rInsBH := BinomialHeap.insert st₄.heapBH v z rKz.ret
          ({ st₄ with
              heapW := rInsW.ret
              heapBH := rInsBH.ret
              repBH := fun u ↦ if u = v then some z else st₄.repBH u },
            rMinH.time + rKz.time + rInsBH.time + 1)
    let st₅ := bhStep.1
    let rMinBH := BinomialHeap.findMin st₅.heapBH v
    let retStep : C × ℕ :=
      match rMinBH.ret with
      | none => (0, rMinBH.time + 1)
      | some u =>
          let rKu := BinomialHeap.keyValue st₅.heapBH u
          (rKu.ret, rMinBH.time + rKu.time + 1)
    let st₆ : AlgState n W C R := { st₅ with dp := fun u ↦ if u = v then retStep.1 else st₅.dp u }
    ∃ sp₆ : StateSpec n W C R,
      sp₆.pDS = sp₄.pDS ∧
      st₆.Matches sp₆ ∧
      SubtreePost hT r w w₀ hw s rk v st₆ sp₆ ∧
      FramePreserved hT r v st₀ st₆ sp₀ sp₆ ∧
      rInsW.time ≤ 3 * (Nat.log 2 n + 1) + 3 ∧
      bhStep.2 ≤ 4 * (Nat.log 2 n + 1) + 6 ∧
      retStep.2 ≤ (Nat.log 2 n + 1) + 3 := by
  classical
  have hv_Tv : v ∈ subtreeFinset hT r v := mem_subtreeFinset.mpr (hT.isAncestor_refl r v)
  have hv_st : v ∈ winStar hT r w w₀ rk v := self_mem_winStar (hw v)
  have hv_win : v ∈ window hT r w w₀ v := (mem_winStar.mp hv_st).1
  have hact_eq : candMaxSet hT r w w₀ rk v \ lostMaxSet hT r w w₀ rk v =
      (winStar hT r w w₀ rk v).erase v :=
    candMaxSet_sdiff_lostMaxSet hT hw0 w₀ rk
  -- Rewrite sp₄.mH on T_v directly into InBucket v
  have hmH_post : ∀ h' u', (h' ∈ subtreeFinset hT r v ∨ u' ∈ subtreeFinset hT r v) →
      sp₄.mH h' u' =
        @ite _ (InBucket hT r w w₀ rk v h' u') (Classical.propDecidable _)
          (some (dpCost hT r w w₀ hw s rk h' u')) none := by
    intro h' u' hmem
    rw [hum.mH_eq h' u' hmem]
    by_cases hh'v : h' = v
    · subst h'
      have hv_not_act : v ∉ candMaxSet hT r w w₀ rk v \ lostMaxSet hT r w w₀ rk v := by
        rw [hact_eq]; exact Finset.notMem_erase v _
      simp only [true_and, hv_not_act, false_and, ↓reduceIte]
      refine ite_congr_iff'' ?_
      rw [inBucket_iff_bucketOwner hT w w₀ rk]
      constructor
      · rintro (hu'v | ⟨hu'_v, hu'v, hlost⟩)
        · subst u'
          exact ⟨hv_st, hv_win, bucketOwner_eq_self (isRankMaximal_self hT r rk v)⟩
        · have hbo := (bucketOwner_eq_ite_lostMaxSet hT hw0 w₀ rk hu'_v hu'v).2
          rw [ite_eq_left'' hlost] at hbo
          exact ⟨hv_st, hu'_v, hbo⟩
      · rintro ⟨_, hu'_v, hbo⟩
        by_cases hu'v : u' = v
        · exact Or.inl hu'v
        · refine Or.inr ⟨hu'_v, hu'v, ?_⟩
          have ⟨hcx, hbo'⟩ := bucketOwner_eq_ite_lostMaxSet hT hw0 w₀ rk hu'_v hu'v
          by_contra hnot
          rw [ite_eq_right'' hnot] at hbo'
          have hne_v : bucketOwner hT r rk (childAnc hT r v u') u' ≠ v :=
            (mem_candMaxSet_iff_childAnc.mp hcx).2.1
          exact hne_v (hbo'.symm.trans hbo)
    · simp only [hh'v, false_and, ↓reduceIte, hact_eq]
      refine ite_congr_iff'' ?_
      rw [inBucket_iff_bucketOwner hT w w₀ rk]
      constructor
      · rintro ⟨hh'_er, hu'_v, hu'v, hbo_c⟩
        obtain ⟨_, hh'_st⟩ := Finset.mem_erase.mp hh'_er
        have hnot_lost :
            bucketOwner hT r rk (childAnc hT r v u') u' ∉ lostMaxSet hT r w w₀ rk v := by
          rw [hbo_c]
          exact notMem_lostMaxSet_of_mem_winStar hT hw0 w₀ rk hh'v hh'_st
        have hbo := (bucketOwner_eq_ite_lostMaxSet hT hw0 w₀ rk hu'_v hu'v).2
        rw [ite_eq_right'' hnot_lost, hbo_c] at hbo
        exact ⟨hh'_st, hu'_v, hbo⟩
      · rintro ⟨hh'_st, hu'_v, hbo⟩
        have hu'v : u' ≠ v := by
          intro h; subst u'
          exact hh'v (hbo.symm.trans (bucketOwner_eq_self (isRankMaximal_self hT r rk v)))
        have ⟨_, hbo'⟩ := bucketOwner_eq_ite_lostMaxSet hT hw0 w₀ rk hu'_v hu'v
        by_cases hlost : bucketOwner hT r rk (childAnc hT r v u') u' ∈ lostMaxSet hT r w w₀ rk v
        · rw [ite_eq_left'' hlost] at hbo'
          exact (hh'v (hbo.symm.trans hbo')).elim
        · rw [ite_eq_right'' hlost] at hbo'
          exact ⟨Finset.mem_erase.mpr ⟨hh'v, hh'_st⟩, hu'_v, hu'v, hbo'.symm.trans hbo⟩
  -- Step 5: insert (v, w v) into W^{(v)}
  have hv_W_fresh : ∀ h', sp₄.mW h' v = none := by
    intro h'
    rw [hum_fr.w_dp_eq.1]
    by_cases hh'v : h' = v
    · subst h'
      rw [hproc.mW_v v]
      refine ite_eq_right'' fun ⟨c, hc, hvc⟩ ↦ ?_
      exact notMem_subtreeFinset_child (mem_childrenOf.mp hc)
        (mem_subtreeFinset.mpr (mem_window.mp (Finset.mem_inter.mp hvc).1).1)
    · exact (hproc.v_as_u_empty h' hh'v).1
  obtain ⟨hinsW_val, hinsW_t⟩ :=
    st₄.heapW.insert_spec hum.matches_st.validW v v (w v) hv_W_fresh
  -- Step 6: findMin(H_v), keyValue(H, z₀), insert (z₀, cost(v, z₀)) into bH^{(v)}, set repBH v
  obtain ⟨hminH_t, hminH_none, hminH_some⟩ :=
    BinomialHeap.findMin_spec hum.matches_st.validH v
  have hHv_nonempty : (BinomialHeap.findMin st₄.heapH v).ret ≠ none := by
    intro hnone
    have hnone_v := hminH_none.mp hnone v
    rw [hmH_post v v (Or.inl hv_Tv),
      ite_eq_left'' (inBucket_iff.mpr ⟨hv_st, Or.inl rfl⟩)] at hnone_v
    cases hnone_v
  cases hminH_eq : (BinomialHeap.findMin st₄.heapH v).ret with
  | none => exact (hHv_nonempty hminH_eq).elim
  | some z₀ =>
    obtain ⟨kz₀, hkz₀_mH, hkz₀_min⟩ := hminH_some z₀ hminH_eq
    have hz₀_inB : InBucket hT r w w₀ rk v v z₀ ∧ kz₀ = dpCost hT r w w₀ hw s rk v z₀ := by
      have hm := hmH_post v z₀ (Or.inl hv_Tv)
      rw [hkz₀_mH] at hm
      by_cases hB : InBucket hT r w w₀ rk v v z₀
      · rw [ite_eq_left'' hB] at hm
        exact ⟨hB, Option.some.inj hm⟩
      · rw [ite_eq_right'' hB] at hm; cases hm
    obtain ⟨hz₀_B, rfl⟩ := hz₀_inB
    have hz₀_win : z₀ ∈ window hT r w w₀ v := ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz₀_B).2.1
    have hz₀_Tv : z₀ ∈ subtreeFinset hT r v := mem_subtreeFinset.mpr (mem_window.mp hz₀_win).1
    have hz₀_bo : bucketOwner hT r rk v z₀ = v :=
      ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz₀_B).2.2
    have hz₀_min_B : ∀ i, InBucket hT r w w₀ rk v v i →
        dpCost hT r w w₀ hw s rk v z₀ ≤ dpCost hT r w w₀ hw s rk v i := by
      intro i hiB
      refine hkz₀_min i (dpCost hT r w w₀ hw s rk v i) ?_
      rw [hmH_post v i (Or.inl hv_Tv), ite_eq_left'' hiB]
    obtain ⟨hkz₀_ret, hkz₀_t⟩ := BinomialHeap.keyValue_spec hum.matches_st.validH hkz₀_mH
    have hz₀_BH_fresh : ∀ h', sp₄.mBH h' z₀ = none := by
      intro h'
      rw [hum.mBH_eq h' z₀ (Or.inr hz₀_Tv)]
      refine ite_eq_right'' fun ⟨_, x, hx, hrep⟩ ↦ ?_
      obtain ⟨z, hz_r, hz_v, hz_B_c, _⟩ := hum.repBH_active x hx
      have hzz₀ : z = z₀ := Option.some.inj (hz_r.symm.trans hrep)
      subst hzz₀
      rw [hact_eq] at hx
      obtain ⟨hxv, hx_st_v⟩ := Finset.mem_erase.mp hx
      have hzv : z ≠ v := by
        rintro rfl
        have ⟨hc_x, _⟩ := childAnc_spec
          (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hx_st_v).1).1) hxv
        exact notMem_subtreeFinset_child hc_x
          (mem_subtreeFinset.mpr
            (mem_window.mp ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz_B_c).2.1).1)
      have hz_ch : childAnc hT r v z = childAnc hT r v x := by
        have ⟨hc_x, _⟩ := childAnc_spec
          (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hx_st_v).1).1) hxv
        exact childAnc_eq hc_x (mem_subtreeFinset.mpr
          (mem_window.mp ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz_B_c).2.1).1)
      have hbo_c_z : bucketOwner hT r rk (childAnc hT r v z) z = x := by
        rw [hz_ch]
        exact ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz_B_c).2.2
      have hnot_lost : x ∉ lostMaxSet hT r w w₀ rk v :=
        notMem_lostMaxSet_of_mem_winStar hT hw0 w₀ rk hxv hx_st_v
      have hbo_v_z := (bucketOwner_eq_ite_lostMaxSet hT hw0 w₀ rk hz_v hzv).2
      rw [hbo_c_z, ite_eq_right'' hnot_lost] at hbo_v_z
      exact hxv (hbo_v_z.symm.trans hz₀_bo)
    obtain ⟨hinsBH_val, hinsBH_t⟩ :=
      BinomialHeap.insert_spec hum.matches_st.validBH v z₀
        (BinomialHeap.keyValue st₄.heapH z₀).ret hz₀_BH_fresh
    set st₅ : AlgState n W C R :=
      { st₄ with
        heapW := (st₄.heapW.insert v v (w v)).ret
        heapBH := (BinomialHeap.insert st₄.heapBH v z₀
          (BinomialHeap.keyValue st₄.heapH z₀).ret).ret
        repBH := fun u ↦ if u = v then some z₀ else st₄.repBH u }
    set sp₅ : StateSpec n W C R :=
      { sp₄ with
        mW := fun h' u' ↦ if h' = v ∧ u' = v then some (w v) else sp₄.mW h' u'
        mBH := fun h' u' ↦ if h' = v ∧ u' = z₀ then some (dpCost hT r w w₀ hw s rk v z₀)
          else sp₄.mBH h' u' }
    have hinsBH_val' : IsValidForest st₅.heapBH sp₅.mBH := by
      simpa only [st₅, sp₅, hkz₀_ret] using hinsBH_val
    -- Helper: prove repBH_mem and mBH_eq for st₅, sp₅
    have hrepBH_mem₅ : ∀ x ∈ winStar hT r w w₀ rk v, ∃ z,
        st₅.repBH x = some z ∧ InBucket hT r w w₀ rk v x z ∧
        ∀ i, InBucket hT r w w₀ rk v x i →
          dpCost hT r w w₀ hw s rk x z ≤ dpCost hT r w w₀ hw s rk x i := by
      intro x hx
      by_cases hxv : x = v
      · subst x
        exact ⟨z₀, by simp [st₅], hz₀_B, hz₀_min_B⟩
      · have hx_act : x ∈ candMaxSet hT r w w₀ rk v \ lostMaxSet hT r w w₀ rk v := by
          rw [hact_eq]; exact Finset.mem_erase.mpr ⟨hxv, hx⟩
        obtain ⟨z, hz_r, hz_v, hz_B_c, hz_min_c⟩ := hum.repBH_active x hx_act
        have hnot_lost : x ∉ lostMaxSet hT r w w₀ rk v :=
          notMem_lostMaxSet_of_mem_winStar hT hw0 w₀ rk hxv hx
        have hB_equiv : ∀ i, InBucket hT r w w₀ rk v x i ↔
            i ∈ window hT r w w₀ v ∧ InBucket hT r w w₀ rk (childAnc hT r v x) x i := by
          intro i
          rw [inBucket_iff_bucketOwner hT w w₀ rk, inBucket_iff_bucketOwner hT w w₀ rk]
          constructor
          · rintro ⟨_, hi_v, hbo_v⟩
            have hiv : i ≠ v := by
              intro h; subst i
              exact hxv (hbo_v.symm.trans (bucketOwner_eq_self (isRankMaximal_self hT r rk v)))
            have ⟨hc_i, hi_Tc_i⟩ :=
              childAnc_spec (mem_subtreeFinset.mpr (mem_window.mp hi_v).1) hiv
            have ⟨_, hbo'⟩ := bucketOwner_eq_ite_lostMaxSet hT hw0 w₀ rk hi_v hiv
            by_cases hlost_i : bucketOwner hT r rk (childAnc hT r v i) i ∈ lostMaxSet hT r w w₀ rk v
            · rw [ite_eq_left'' hlost_i] at hbo'
              exact (hxv (hbo_v.symm.trans hbo')).elim
            · rw [ite_eq_right'' hlost_i] at hbo'
              have hbo_c_eq : bucketOwner hT r rk (childAnc hT r v i) i = x := hbo'.symm.trans hbo_v
              have hx_Tc_i : x ∈ subtreeFinset hT r (childAnc hT r v i) := by
                rw [← hbo_c_eq]
                exact mem_subtreeFinset.mpr
                  (bucketOwner_isAncestor hT rk (mem_subtreeFinset.mp hi_Tc_i)).1
              have hch_eq : childAnc hT r v x = childAnc hT r v i := childAnc_eq hc_i hx_Tc_i
              have hi_wc : i ∈ window hT r w w₀ (childAnc hT r v i) :=
                mem_window_of_mem_window_ancestor hT hw0 w₀ hc_i.isAncestor
                  (mem_subtreeFinset.mp hi_Tc_i) hi_v
              rw [hch_eq]
              exact ⟨hi_v, bucketOwner_mem_winStar hT hw0 w₀ rk hi_wc |> fun h ↦ hbo_c_eq ▸ h,
                hi_wc, hbo_c_eq⟩
          · rintro ⟨hi_v, _, hi_wc, hbo_c⟩
            have ⟨hc_x, _⟩ := childAnc_spec
              (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hx).1).1) hxv
            have hi_Tc_x : i ∈ subtreeFinset hT r (childAnc hT r v x) :=
              mem_subtreeFinset.mpr (mem_window.mp hi_wc).1
            have hiv : i ≠ v := fun h ↦ notMem_subtreeFinset_child hc_x (h ▸ hi_Tc_x)
            have hch_i : childAnc hT r v i = childAnc hT r v x := childAnc_eq hc_x hi_Tc_x
            have hbo' := (bucketOwner_eq_ite_lostMaxSet hT hw0 w₀ rk hi_v hiv).2
            rw [hch_i, hbo_c, ite_eq_right'' hnot_lost] at hbo'
            exact ⟨hx, hi_v, hbo'⟩
        refine ⟨z, by simp [st₅, hxv, hz_r], (hB_equiv z).mpr ⟨hz_v, hz_B_c⟩, fun i hi ↦ ?_⟩
        obtain ⟨hi_v, hi_B_c⟩ := (hB_equiv i).mp hi
        exact hz_min_c i hi_v hi_B_c
    have hmBH_post₅ : ∀ h' u', (h' ∈ subtreeFinset hT r v ∨ u' ∈ subtreeFinset hT r v) →
        sp₅.mBH h' u' =
          @ite _ (h' = v ∧ ∃ x ∈ winStar hT r w w₀ rk v, st₅.repBH x = some u')
            (Classical.propDecidable _)
            (some (dpCost hT r w w₀ hw s rk v u')) none := by
      intro h' u' hmem
      dsimp only [sp₅]
      by_cases hh'v : h' = v
      · subst h'
        by_cases hu'z : u' = z₀
        · subst u'
          simp only [and_self, ↓reduceIte, true_and]
          have hex : ∃ x ∈ winStar hT r w w₀ rk v, st₅.repBH x = some z₀ :=
            ⟨v, hv_st, by simp [st₅]⟩
          rw [ite_eq_left'' hex]
        · simp only [hu'z, and_false, ↓reduceIte, true_and]
          rw [hum.mBH_eq v u' hmem]
          simp only [true_and, hact_eq]
          by_cases hex : ∃ x ∈ (winStar hT r w w₀ rk v).erase v, st₄.repBH x = some u'
          · obtain ⟨x, hx_er, hrep⟩ := hex
            obtain ⟨hxv, hx_st⟩ := Finset.mem_erase.mp hx_er
            have hex₅ : ∃ x ∈ winStar hT r w w₀ rk v, st₅.repBH x = some u' :=
              ⟨x, hx_st, by simp [st₅, hxv, hrep]⟩
            rw [ite_eq_left'' ⟨x, hx_er, hrep⟩, ite_eq_left'' hex₅]
            congr 1
            obtain ⟨z, hz_r, hz_v, hz_B_c, _⟩ := hum.repBH_active x (hact_eq ▸ hx_er)
            have hzu' : z = u' := Option.some.inj (hz_r.symm.trans hrep)
            subst hzu'
            have ⟨hc_x, _⟩ := childAnc_spec
              (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hx_st).1).1) hxv
            have hz_Tc_x : z ∈ subtreeFinset hT r (childAnc hT r v x) :=
              mem_subtreeFinset.mpr
                (mem_window.mp ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz_B_c).2.1).1
            have hzv : z ≠ v := fun h ↦ notMem_subtreeFinset_child hc_x (h ▸ hz_Tc_x)
            have hch_z : childAnc hT r v z = childAnc hT r v x := childAnc_eq hc_x hz_Tc_x
            have hbo_c_z : bucketOwner hT r rk (childAnc hT r v z) z = x := by
              rw [hch_z]; exact ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz_B_c).2.2
            have hnot_lost : x ∉ lostMaxSet hT r w w₀ rk v :=
              notMem_lostMaxSet_of_mem_winStar hT hw0 w₀ rk hxv hx_st
            have hbo_v_z : bucketOwner hT r rk v z = x := by
              have h := (bucketOwner_eq_ite_lostMaxSet hT hw0 w₀ rk hz_v hzv).2
              rwa [hbo_c_z, ite_eq_right'' hnot_lost] at h
            rw [hbo_c_z]
            by_cases hmax_z : IsRankMaximal hT r rk v z
            · have hzx : z = x := (bucketOwner_eq_self hmax_z).symm.trans hbo_v_z
              rw [hzx, dpCost_of_mem_winStar hw s rk (hzx ▸ mem_winStar.mpr ⟨hz_v, hmax_z⟩)]
            · have hnx : nextRankMax hT r rk v z = x :=
                (bucketOwner_eq_nextRankMax hmax_z).symm.trans hbo_v_z
              rw [dpCost_of_mem_winMinus hw s rk (mem_winMinus.mpr ⟨hz_v, hmax_z⟩), hnx]
          · have hnot₅ : ¬∃ x ∈ winStar hT r w w₀ rk v, st₅.repBH x = some u' := by
              rintro ⟨x, hx_st, hrep⟩
              by_cases hxv : x = v
              · subst x; simp only [st₅, ↓reduceIte, Option.some.injEq] at hrep
                exact hu'z hrep.symm
              · simp only [st₅, hxv, ↓reduceIte] at hrep
                exact hex ⟨x, Finset.mem_erase.mpr ⟨hxv, hx_st⟩, hrep⟩
            rw [ite_eq_right'' hex, ite_eq_right'' hnot₅]
      · simp only [hh'v, false_and, ↓reduceIte]
        rw [hum.mBH_eq h' u' hmem]
        simp [hh'v]
    -- Step 7: findMin(bH^{(v)}), keyValue(bH, a), dp v := key
    obtain ⟨hminBH_t, hminBH_none, hminBH_some⟩ :=
      BinomialHeap.findMin_spec hinsBH_val' v
    have hBHv_nonempty : (BinomialHeap.findMin st₅.heapBH v).ret ≠ none := by
      intro hnone
      have hnone_z₀ := hminBH_none.mp hnone z₀
      rw [hmBH_post₅ v z₀ (Or.inl hv_Tv),
        ite_eq_left'' ⟨rfl, v, hv_st, by simp [st₅]⟩] at hnone_z₀
      cases hnone_z₀
    cases hminBH_eq : (BinomialHeap.findMin st₅.heapBH v).ret with
    | none => exact (hBHv_nonempty hminBH_eq).elim
    | some a =>
      obtain ⟨ka, hka_mBH, hka_min⟩ := hminBH_some a hminBH_eq
      have ha_spec : (∃ x ∈ winStar hT r w w₀ rk v, st₅.repBH x = some a) ∧
          ka = dpCost hT r w w₀ hw s rk v a := by
        have hm := hmBH_post₅ v a (Or.inl hv_Tv)
        rw [hka_mBH] at hm
        by_cases hex : ∃ x ∈ winStar hT r w w₀ rk v, st₅.repBH x = some a
        · rw [ite_eq_left'' ⟨rfl, hex⟩] at hm
          exact ⟨hex, Option.some.inj hm⟩
        · rw [ite_eq_right'' (fun h ↦ hex h.2)] at hm; cases hm
      obtain ⟨ha_ex, rfl⟩ := ha_spec
      obtain ⟨hka_ret, hka_t⟩ := BinomialHeap.keyValue_spec hinsBH_val' hka_mBH
      -- Apply Lemma 2 (`dpVal_eq_min_bucket_mins`) to prove dpCost v a = dpVal v
      have hdp_eq_dpVal : dpCost hT r w w₀ hw s rk v a = dpVal hT r w w₀ hw s rk v := by
        let m : Fin n → Fin n := fun x ↦ (st₅.repBH x).getD x
        have hm_in : ∀ x ∈ winStar hT r w w₀ rk v, InBucket hT r w w₀ rk v x (m x) := by
          intro x hx
          obtain ⟨z, hz_r, hz_B, _⟩ := hrepBH_mem₅ x hx
          simpa [m, hz_r] using hz_B
        have hm_min : ∀ x ∈ winStar hT r w w₀ rk v, ∀ i, InBucket hT r w w₀ rk v x i →
            dpCost hT r w w₀ hw s rk x (m x) ≤ dpCost hT r w w₀ hw s rk x i := by
          intro x hx i hi
          obtain ⟨z, hz_r, _, hz_m⟩ := hrepBH_mem₅ x hx
          simpa [m, hz_r] using hz_m i hi
        have ha_mem : ∃ x ∈ winStar hT r w w₀ rk v, a = m x := by
          obtain ⟨x, hx, hrep⟩ := ha_ex
          exact ⟨x, hx, by simp [m, hrep]⟩
        have ha_min : ∀ x ∈ winStar hT r w w₀ rk v,
            dpCost hT r w w₀ hw s rk v a ≤ dpCost hT r w w₀ hw s rk v (m x) := by
          intro x hx
          obtain ⟨z, hz_r, _, _⟩ := hrepBH_mem₅ x hx
          have hmz : m x = z := by simp [m, hz_r]
          rw [hmz]
          refine hka_min z (dpCost hT r w w₀ hw s rk v z) ?_
          rw [hmBH_post₅ v z (Or.inl hv_Tv), ite_eq_left'' ⟨rfl, x, hx, hz_r⟩]
        exact (dpVal_eq_min_bucket_mins hT hw0 w₀ hw s rk m hm_in hm_min a ha_mem ha_min).2.2
      -- Package sp₆ := sp₅ and verify all postconditions + frame + time bounds
      dsimp only
      dsimp only [st₅] at hminBH_eq hminBH_t hka_ret hka_t
      simp only [hminH_eq, hminBH_eq]
      refine ⟨sp₅, rfl,
        ⟨hinsW_val, hum.matches_st.validS, hum.matches_st.validH, hinsBH_val',
          hum.matches_st.validDS, hum.matches_st.faithful⟩,
        ?_, ?_, hinsW_t, ?_, ?_⟩
      · -- SubtreePost
        refine ⟨?_, ?_, hmH_post, hrepBH_mem₅, ?_, hmBH_post₅, hum.ownerDS_mem, ?_, ?_⟩
        · -- mW_eq (Proposition 1)
          intro h' u' hmem
          dsimp only [sp₅]
          rw [hum_fr.w_dp_eq.1]
          by_cases hh'v : h' = v
          · subst h'
            by_cases hu'v : u' = v
            · subst u'
              simp [hv_win, chainWeight_self]
            · simp only [hu'v, and_false, ↓reduceIte, true_and]
              rw [hproc.mW_v u']
              refine ite_congr_iff'' ?_
              constructor
              · rintro ⟨c, _, hu'_inter⟩; exact (Finset.mem_inter.mp hu'_inter).2
              · intro hu'_win
                obtain ⟨hc, hu'_Tc⟩ :=
                  childAnc_spec (mem_subtreeFinset.mpr (mem_window.mp hu'_win).1) hu'v
                exact ⟨childAnc hT r v u', mem_childrenOf.mpr hc,
                  Finset.mem_inter.mpr
                    ⟨mem_window_of_mem_window_ancestor hT hw0 w₀ hc.isAncestor
                      (mem_subtreeFinset.mp hu'_Tc) hu'_win, hu'_win⟩⟩
          · simp only [hh'v, false_and, ↓reduceIte]
            by_cases hu'v : u' = v
            · subst u'; exact (hproc.v_as_u_empty h' hh'v).1
            · have hex_c : ∃ c ∈ childrenOf hT r v,
                  h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c := by
                rcases hmem with hh' | hu'
                · obtain ⟨c, hc, hh'_Tc⟩ :=
                    (mem_subtreeFinset_iff_eq_or_exists_child hT).mp hh' |>.resolve_left hh'v
                  exact ⟨c, hc, Or.inl hh'_Tc⟩
                · obtain ⟨c, hc, hu'_Tc⟩ :=
                    (mem_subtreeFinset_iff_eq_or_exists_child hT).mp hu' |>.resolve_left hu'v
                  exact ⟨c, hc, Or.inr hu'_Tc⟩
              obtain ⟨c, hc, hmem_c⟩ := hex_c
              exact hproc.mW_done c hc h' u' hmem_c hh'v
        · -- mS_eq (Proposition 2)
          intro h' u' hmem
          dsimp only [sp₅]
          rw [hum.mS_eq h' u' hmem, hact_eq]
          refine ite_congr_iff'' ?_
          constructor
          · rintro ⟨hu'_er, hbranch⟩
            obtain ⟨hu'v, hu'_st⟩ := Finset.mem_erase.mp hu'_er
            have hnext_v :=
              nextRankMax_eq_ite_lostMaxSet hT hw0 w₀ rk (mem_winStar.mp hu'_st).1 hu'v
            rcases hbranch with ⟨rfl, hcond⟩ | ⟨hh'_er, hu'_nch, hnext_c⟩
            · rw [ite_eq_left'' hcond] at hnext_v
              exact ⟨hv_st, hu'_st, hu'v, hnext_v⟩
            · obtain ⟨hh'v, hh'_st⟩ := Finset.mem_erase.mp hh'_er
              have hnot_lost : nextRankMax hT r rk (childAnc hT r v u') u' ∉
                  lostMaxSet hT r w w₀ rk v := by
                rw [hnext_c]
                exact notMem_lostMaxSet_of_mem_winStar hT hw0 w₀ rk hh'v hh'_st
              rw [ite_eq_right'' (not_or.mpr ⟨hu'_nch, hnot_lost⟩)] at hnext_v
              exact ⟨hh'_st, hu'_st, hu'v, hnext_v.trans hnext_c⟩
          · rintro ⟨hh'_st, hu'_st, hu'v, hnext_v⟩
            refine ⟨Finset.mem_erase.mpr ⟨hu'v, hu'_st⟩, ?_⟩
            have hnext_eq :=
              nextRankMax_eq_ite_lostMaxSet hT hw0 w₀ rk (mem_winStar.mp hu'_st).1 hu'v
            by_cases hcond : u' ∈ childrenOf hT r v ∨
                nextRankMax hT r rk (childAnc hT r v u') u' ∈ lostMaxSet hT r w w₀ rk v
            · rw [ite_eq_left'' hcond] at hnext_eq
              exact Or.inl ⟨hnext_v.symm.trans hnext_eq, hcond⟩
            · rw [ite_eq_right'' hcond] at hnext_eq
              have hnext_c : nextRankMax hT r rk (childAnc hT r v u') u' = h' :=
                hnext_eq.symm.trans hnext_v
              have hh'v : h' ≠ v := by
                obtain ⟨hc, hu'_Tc⟩ :=
                  childAnc_spec (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hu'_st).1).1)
                    hu'v
                have hu'c : u' ≠ childAnc hT r v u' :=
                  fun h ↦ (not_or.mp hcond).1 (h ▸ mem_childrenOf.mpr hc)
                have hh'_Tc : h' ∈ subtreeFinset hT r (childAnc hT r v u') := by
                  rw [← hnext_c]
                  exact mem_subtreeFinset.mpr (mem_properChainVertices.mp
                    (nextRankMax_mem_properChain rk (mem_subtreeFinset.mp hu'_Tc) hu'c)).2.1
                exact fun h ↦ notMem_subtreeFinset_child hc (h ▸ hh'_Tc)
              exact Or.inr ⟨Finset.mem_erase.mpr ⟨hh'v, hh'_st⟩, (not_or.mp hcond).1, hnext_c⟩
        · -- repBH_none
          intro x hx hx_nst
          have hxv : x ≠ v := fun h ↦ hx_nst (h ▸ hv_st)
          have hx_nact : x ∉ candMaxSet hT r w w₀ rk v \ lostMaxSet hT r w w₀ rk v := by
            rw [hact_eq]; intro h; exact hx_nst (Finset.mem_erase.mp h).2
          simp only [hxv, ↓reduceIte]
          exact hum.repBH_inactive x hx hx_nact
        · -- ownerDS_win
          intro u hu
          dsimp only [sp₅]
          by_cases huv : u = v
          · subst u; rw [hum.ownerDS_v, bucketOwner_eq_self (isRankMaximal_self hT r rk v)]
          · rw [hum.ownerDS_win u hu huv, (bucketOwner_eq_ite_lostMaxSet hT hw0 w₀ rk hu huv).2]
        · -- dp_eq
          simp only [↓reduceIte, hka_ret, hdp_eq_dpVal]
      · -- FramePreserved
        refine ⟨fun h' u' hh' hu' ↦ ?_, fun u' hu' ↦ ?_⟩
        · have hh'v : h' ≠ v := fun h ↦ hh' (h.symm ▸ hv_Tv)
          have hfr_p := hproc.frame.heaps_eq h' u' hh' hu'
          have hfr_u := hum_fr.heaps_outside h' u' hh' hu'
          dsimp only [sp₅]
          simp only [hh'v, false_and, ↓reduceIte]
          exact ⟨(congrFun (congrFun hum_fr.w_dp_eq.1 h') u').trans hfr_p.1,
            hfr_u.1.trans hfr_p.2.1, hfr_u.2.1.trans hfr_p.2.2.1, hfr_u.2.2.trans hfr_p.2.2.2⟩
        · have hu'v : u' ≠ v := fun h ↦ hu' (h.symm ▸ hv_Tv)
          have hfr_p := hproc.frame.outside_eq u' hu'
          have hfr_u := hum_fr.outside_eq u' hu'
          dsimp only [sp₅, st₅]
          simp only [hu'v, ↓reduceIte]
          exact ⟨hfr_u.1.trans hfr_p.1,
            (congrFun hum_fr.w_dp_eq.2 u').trans hfr_p.2.1,
            hfr_u.2.trans hfr_p.2.2⟩
      · omega
      · omega

end AlgorithmFinalize

end Papers.arxiv_2503_11526
