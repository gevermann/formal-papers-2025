module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasiia Tkachenko, Haitao Wang,
   "Computing Maximum Cliques in Unit Disk Graphs", arXiv:2506.21926,
   https://arxiv.org/abs/2506.21926. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21926.ConvexGeom

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.3: Convex-Position Plane-Sweep Algorithm with a Given Point

Formalization of Section 4.3, Theorem 2,
and Theorem 3 of Anastasiia Tkachenko and Haitao Wang,
*"Computing Maximum Cliques in Unit Disk Graphs"* (`arXiv:2506.21926`).

## Main definitions

* `deleteList`, `insertList`: batch single-point deletion and insertion operations on a
  `DynamicCobipartiteDS`.
* `singleSweep`: plane-sweep client maintaining `cfg.relaxedSweepSet i` ($S'(i)$) across
  $i = 0, \dots, t - 1$ while keeping every intermediate set cobipartite.
* `convexGivenPointMaxClique`: two-orientation algorithm (original + $x$-axis reflected
  normalized sweep) computing a clique at least as large as any clique containing $p^*$.

## Main results

* `singleSweep_correct`, `singleSweep_time_le`: soundness, upper-hull clique capture, and
  explicit $O(n \cdot U(n) + n^2 \log n)$ running-time bound from Lemma 8.
* `convexGivenPointMaxClique_correct`: for any clique $M \subseteq P$ containing $p^*$,
  `convexGivenPointMaxClique` returns a valid clique of $G(P)$ of size at least $|M|$.
* `theorem_convexgivenpointgeneral`: Theorem 3 (`\label{thm:convexgivenpointgeneral}`,
  `main.tex:555-557`), $O(n^2 \log n)$ time given an $O(n \log n)$-per-update dynamic
  cobipartite data structure.
* `theorem_convexgivenpoint`: Theorem 2 (`\label{thm:convexgivenpoint}`, `main.tex:549-551`),
  $O(n^2 \log n)$ maximum-clique computation when $p^*$ lies in a maximum clique.
-/

public section

namespace Papers.arxiv_2506_21926

open Cslib.Algorithms.Lean

/-! ### Batch dynamic cobipartite updates -/

/-- Sequentially deletes every point in `L` from the dynamic cobipartite data structure. -/
noncomputable def deleteList (ds : DynamicCobipartiteDS) :
    ds.State → List (EuclideanSpace ℝ (Fin 2)) → TimeM ℕ ds.State
  | st, [] => pure st
  | st, p :: ps => do
    let st' ← ds.deletePt st p
    deleteList ds st' ps

/-- Sequentially inserts every point in `L` into the dynamic cobipartite data structure. -/
noncomputable def insertList (ds : DynamicCobipartiteDS) :
    ds.State → List (EuclideanSpace ℝ (Fin 2)) → TimeM ℕ ds.State
  | st, [] => pure st
  | st, p :: ps => do
    let st' ← ds.insertPt st p
    insertList ds st' ps

/-- Correctness and time bound for `deleteList`: every intermediate set is a subset of the
cobipartite set `S`, hence cobipartite. -/
theorem deleteList_spec (ds : DynamicCobipartiteDS) {U : ℕ} :
    ∀ (L : List (EuclideanSpace ℝ (Fin 2))) (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (st : ds.State),
      ds.points st = S → IsCobipartite S → (∀ m ≤ S.card, ds.updateTime m ≤ U) →
      (by classical exact ds.points (deleteList ds st L).ret = S \ L.toFinset) ∧
        (deleteList ds st L).time ≤ L.length * U := by
  classical
  intro L
  induction L with
  | nil =>
    intro S st hrep _ _
    simpa [deleteList] using hrep
  | cons p ps ih =>
    intro S st hrep hcob hU
    simp only [deleteList, TimeM.ret_bind, TimeM.time_bind]
    have hcob_st : IsCobipartite (ds.points st) := hrep.symm ▸ hcob
    have hrep1 : ds.points (ds.deletePt st p).ret = S.erase p := by
      rw [ds.deletePt_points st p hcob_st, hrep]
    have hcob1 : IsCobipartite (S.erase p) := hcob.subset (Finset.erase_subset p S)
    have hU1 : ∀ m ≤ (S.erase p).card, ds.updateTime m ≤ U := fun m hm ↦
      hU m (hm.trans (Finset.card_erase_le))
    have hrec := ih (S.erase p) (ds.deletePt st p).ret hrep1 hcob1 hU1
    have hset : S.erase p \ ps.toFinset = S \ (p :: ps).toFinset := by
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert,
        not_or]
      tauto
    have ht1 : (ds.deletePt st p).time ≤ U := by
      have h1 := ds.delete_time_le st p hcob_st
      rw [hrep] at h1
      exact h1.trans (hU S.card le_rfl)
    refine ⟨hrec.1.trans hset, ?_⟩
    simp only [List.length_cons]
    calc (ds.deletePt st p).time + (deleteList ds (ds.deletePt st p).ret ps).time
        ≤ U + ps.length * U := Nat.add_le_add ht1 hrec.2
      _ = (ps.length + 1) * U := by ring

/-- Correctness and time bound for `insertList`: every intermediate set is a subset of the
cobipartite target `T`, hence cobipartite. -/
theorem insertList_spec (ds : DynamicCobipartiteDS) {U : ℕ} :
    ∀ (L : List (EuclideanSpace ℝ (Fin 2))) (S T : Finset (EuclideanSpace ℝ (Fin 2)))
      (st : ds.State),
      ds.points st = S → S ⊆ T → (by classical exact L.toFinset ⊆ T) →
      IsCobipartite T → (∀ m ≤ T.card, ds.updateTime m ≤ U) →
      (by classical exact ds.points (insertList ds st L).ret = S ∪ L.toFinset) ∧
        (insertList ds st L).time ≤ L.length * U := by
  classical
  intro L
  induction L with
  | nil =>
    intro S T st hrep _ _ _ _
    simpa [insertList] using hrep
  | cons p ps ih =>
    intro S T st hrep hST hLT hcobT hU
    simp only [insertList, TimeM.ret_bind, TimeM.time_bind]
    have hpT : p ∈ T := hLT (by simp)
    have hinsT : insert p S ⊆ T := Finset.insert_subset hpT hST
    have hcob1 : IsCobipartite (insert p S) := hcobT.subset hinsT
    have hcob1_st : IsCobipartite (insert p (ds.points st)) := hrep.symm ▸ hcob1
    have hrep1 : ds.points (ds.insertPt st p).ret = insert p S := by
      rw [ds.insertPt_points st p hcob1_st, hrep]
    have hpsT : ps.toFinset ⊆ T := fun q hq ↦ hLT (by simp [hq])
    have hrec := ih (insert p S) T (ds.insertPt st p).ret hrep1 hinsT hpsT hcobT hU
    have hset : insert p S ∪ ps.toFinset = S ∪ (p :: ps).toFinset := by
      ext q
      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
      tauto
    have ht1 : (ds.insertPt st p).time ≤ U := by
      have h1 := ds.insert_time_le st p hcob1_st
      rw [hrep] at h1
      exact h1.trans (hU (insert p S).card (Finset.card_le_card hinsT))
    refine ⟨hrec.1.trans hset, ?_⟩
    simp only [List.length_cons]
    calc (ds.insertPt st p).time + (insertList ds (ds.insertPt st p).ret ps).time
        ≤ U + ps.length * U := Nat.add_le_add ht1 hrec.2
      _ = (ps.length + 1) * U := by ring

/-! ### Single-orientation plane sweep on `ConvexSweepSetup` -/

/-- One sweep transition from step `k` to step `k + 1`: deletes $D(k+1) = S'(k) \setminus S'(k+1)$,
inserts $I(k+1) = S'(k+1) \setminus S'(k)$, charges the $O((|I(k+1)| + 1) \cdot n \log n)$
set-computation overhead, and updates the best clique found so far. -/
private noncomputable def sweepStep (ds : DynamicCobipartiteDS) (cfg : ConvexSweepSetup)
    (k : ℕ) (hk : k + 1 < cfg.upperCard)
    (st : ds.State) (best : Finset (EuclideanSpace ℝ (Fin 2))) :
    TimeM ℕ (ds.State × Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let prev := cfg.relaxedSweepSet ⟨k, by omega⟩
  let curr := cfg.relaxedSweepSet ⟨k + 1, hk⟩
  let delList := (prev \ curr).toList
  let insList := (curr \ prev).toList
  let overhead : ℕ :=
    cfg.pts.card * (Nat.clog 2 cfg.pts.card + 1) + 1 + insList.length * cfg.pts.card
  exact do
    TimeM.tick overhead
    let st₁ ← deleteList ds st delList
    let st₂ ← insertList ds st₁ insList
    let cand := ds.currentClique st₂
    let best' := if best.card < cand.card then cand else best
    pure (st₂, best')

/-- Runs sweep steps `0 → 1 → ... → n` starting from step `0`. -/
private noncomputable def sweepPrefix (ds : DynamicCobipartiteDS) (cfg : ConvexSweepSetup) :
    (n : ℕ) → n < cfg.upperCard → TimeM ℕ (ds.State × Finset (EuclideanSpace ℝ (Fin 2)))
  | 0, _ => do
    let st₀ ← ds.init cfg.pStar
    pure (st₀, ds.currentClique st₀)
  | n + 1, hn => do
    let (st, best) ← sweepPrefix ds cfg n (by omega)
    sweepStep ds cfg n hn st best

/-- The single-orientation plane-sweep algorithm of Section 4.3. -/
noncomputable def singleSweep (ds : DynamicCobipartiteDS) (cfg : ConvexSweepSetup) :
    TimeM ℕ (Finset (EuclideanSpace ℝ (Fin 2))) := do
  let (_, best) ← sweepPrefix ds cfg (cfg.upperCard - 1) (by have := cfg.one_le_upperCard; omega)
  pure best

private lemma sweepPrefix_spec (ds : DynamicCobipartiteDS) (cfg : ConvexSweepSetup) {U : ℕ}
    (hU : ∀ m ≤ cfg.pts.card, ds.updateTime m ≤ U) :
    ∀ (n : ℕ) (hn : n < cfg.upperCard),
      let res := sweepPrefix ds cfg n hn
      ds.points res.ret.1 = cfg.relaxedSweepSet ⟨n, hn⟩ ∧
      res.ret.2 ⊆ cfg.pts ∧
      IsUDGClique res.ret.2 ∧
      (∀ j : Fin cfg.upperCard, j.1 ≤ n → maxCliqueNum (cfg.relaxedSweepSet j) ≤ res.ret.2.card) ∧
      res.time ≤ U +
        ∑ i ∈ Finset.Ioc 0 n,
          if h : i < cfg.upperCard then
            (cfg.pts.card * (Nat.clog 2 cfg.pts.card + 1) + 1) +
            ((cfg.relaxedSweepSet ⟨i, h⟩ \ cfg.relaxedSweepSet ⟨i - 1, by omega⟩).card *
              cfg.pts.card) +
            ((cfg.relaxedSweepSet ⟨i, h⟩ \ cfg.relaxedSweepSet ⟨i - 1, by omega⟩).card +
              (cfg.relaxedSweepSet ⟨i - 1, by omega⟩ \ cfg.relaxedSweepSet ⟨i, h⟩).card) * U
          else 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro hn
    simp only [sweepPrefix, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
      add_zero, Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty]
    have hrep0 : ds.points (ds.init cfg.pStar).ret = cfg.relaxedSweepSet ⟨0, hn⟩ := by
      rw [cfg.relaxedSweepSet_zero]
      exact ds.init_points cfg.pStar
    have hmax0 : IsMaxUDGClique (cfg.relaxedSweepSet ⟨0, hn⟩)
        (ds.currentClique (ds.init cfg.pStar).ret) := by
      have h := ds.maxClique_correct (ds.init cfg.pStar).ret
        (hrep0.symm ▸ cfg.isCobipartite_relaxedSweepSet ⟨0, hn⟩)
      rwa [hrep0] at h
    refine ⟨hrep0, hmax0.subset.trans (cfg.relaxedSweepSet_subset ⟨0, hn⟩), hmax0.isUDGClique,
      fun j hj ↦ ?_, (ds.init_time_le cfg.pStar).trans
        (hU 1 (Finset.card_pos.mpr ⟨cfg.pStar, cfg.pStar_mem⟩))⟩
    have hj0 : j = ⟨0, hn⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
    rw [hj0, ← hmax0.card_eq_maxCliqueNum]
  | succ n ih =>
    intro hn
    have hrec := ih (by omega)
    set prevRes := sweepPrefix ds cfg n (by omega)
    set st := prevRes.ret.1
    set best := prevRes.ret.2
    set prev := cfg.relaxedSweepSet ⟨n, by omega⟩
    set curr := cfg.relaxedSweepSet ⟨n + 1, hn⟩
    set delList := (prev \ curr).toList
    set insList := (curr \ prev).toList
    have hdel_len : delList.length = (prev \ curr).card := Finset.length_toList _
    have hins_len : insList.length = (curr \ prev).card := Finset.length_toList _
    have hdel_fin : delList.toFinset = prev \ curr := by ext x; simp [delList]
    have hins_fin : insList.toFinset = curr \ prev := by ext x; simp [insList]
    have hprev_cob : IsCobipartite prev := cfg.isCobipartite_relaxedSweepSet ⟨n, by omega⟩
    have hcurr_cob : IsCobipartite curr := cfg.isCobipartite_relaxedSweepSet ⟨n + 1, hn⟩
    have hU_prev : ∀ m ≤ prev.card, ds.updateTime m ≤ U := fun m hm ↦
      hU m (hm.trans (Finset.card_le_card (cfg.relaxedSweepSet_subset ⟨n, by omega⟩)))
    have hU_curr : ∀ m ≤ curr.card, ds.updateTime m ≤ U := fun m hm ↦
      hU m (hm.trans (Finset.card_le_card (cfg.relaxedSweepSet_subset ⟨n + 1, hn⟩)))
    have hdel := deleteList_spec ds delList prev st hrec.1 hprev_cob hU_prev
    rw [hdel_fin] at hdel
    have hmid_sub : prev \ (prev \ curr) ⊆ curr := by
      intro p hp
      simp only [Finset.mem_sdiff] at hp
      by_contra hnot
      exact hp.2 ⟨hp.1, hnot⟩
    have hins_sub : insList.toFinset ⊆ curr := by
      rw [hins_fin]; exact Finset.sdiff_subset
    have hins := insertList_spec ds insList (prev \ (prev \ curr)) curr
      (deleteList ds st delList).ret hdel.1 hmid_sub hins_sub hcurr_cob hU_curr
    rw [hins_fin] at hins
    have hset_eq : (prev \ (prev \ curr)) ∪ (curr \ prev) = curr := by
      ext p
      simp only [Finset.mem_union, Finset.mem_sdiff]
      by_cases h1 : p ∈ prev <;> by_cases h2 : p ∈ curr <;> simp [h1, h2]
    rw [hset_eq] at hins
    set st₂ := (insertList ds (deleteList ds st delList).ret insList).ret
    set cand := ds.currentClique st₂
    have hcand_max : IsMaxUDGClique curr cand := by
      have h := ds.maxClique_correct st₂ (hins.1.symm ▸ hcurr_cob)
      rwa [hins.1] at h
    set best' := if best.card < cand.card then cand else best
    have hbest'_sub : best' ⊆ cfg.pts := by
      dsimp only [best']
      split_ifs
      · exact hcand_max.subset.trans (cfg.relaxedSweepSet_subset ⟨n + 1, hn⟩)
      · exact hrec.2.1
    have hbest'_cl : IsUDGClique best' := by
      dsimp only [best']
      split_ifs
      · exact hcand_max.isUDGClique
      · exact hrec.2.2.1
    have hbest'_ge_best : best.card ≤ best'.card := by
      dsimp only [best']; split_ifs with h <;> omega
    have hbest'_ge_cand : cand.card ≤ best'.card := by
      dsimp only [best']; split_ifs with h <;> omega
    have hret_eq : (sweepPrefix ds cfg (n + 1) hn).ret = (st₂, best') := by
      simp [sweepPrefix, sweepStep, prevRes, st, best, prev, curr, delList, insList, st₂, cand,
        best']
    have htime_eq : (sweepPrefix ds cfg (n + 1) hn).time =
        prevRes.time +
          ((cfg.pts.card * (Nat.clog 2 cfg.pts.card + 1) + 1 + insList.length * cfg.pts.card) +
            ((deleteList ds st delList).time + (insertList ds (deleteList ds st delList).ret
              insList).time)) := by
      simp [sweepPrefix, sweepStep, prevRes, st, prev, curr, delList, insList, add_assoc]
    dsimp only
    rw [hret_eq, htime_eq]
    refine ⟨hins.1, hbest'_sub, hbest'_cl, fun j hj ↦ ?_, ?_⟩
    · by_cases hjeq : j.1 = n + 1
      · have hj' : j = ⟨n + 1, hn⟩ := Fin.ext hjeq
        rw [hj', ← hcand_max.card_eq_maxCliqueNum]
        exact hbest'_ge_cand
      · exact (hrec.2.2.2.1 j (by omega)).trans hbest'_ge_best
    · have hIoc : Finset.Ioc 0 (n + 1) = insert (n + 1) (Finset.Ioc 0 n) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Ioc 0 n := by simp
      rw [hIoc, Finset.sum_insert hnotmem]
      simp only [hn, ↓reduceDIte, Nat.add_sub_cancel]
      have hrec_t := hrec.2.2.2.2
      have hdel_t : (deleteList ds st delList).time ≤ (prev \ curr).card * U :=
        hdel_len ▸ hdel.2
      have hins_t : (insertList ds (deleteList ds st delList).ret insList).time ≤
          (curr \ prev).card * U := hins_len ▸ hins.2
      have hstep_le :
          (cfg.pts.card * (Nat.clog 2 cfg.pts.card + 1) + 1 + insList.length * cfg.pts.card) +
            ((deleteList ds st delList).time +
              (insertList ds (deleteList ds st delList).ret insList).time) ≤
          (cfg.pts.card * (Nat.clog 2 cfg.pts.card + 1) + 1) +
            (curr \ prev).card * cfg.pts.card +
            ((curr \ prev).card + (prev \ curr).card) * U := by
        rw [hins_len]
        have : ((curr \ prev).card + (prev \ curr).card) * U =
            (curr \ prev).card * U + (prev \ curr).card * U := by ring
        omega
      change prevRes.time + _ ≤ U + (((cfg.pts.card * (Nat.clog 2 cfg.pts.card + 1) + 1) +
        (curr \ prev).card * cfg.pts.card +
        ((curr \ prev).card + (prev \ curr).card) * U) + _)
      omega

/-- Soundness and capture property of `singleSweep`: it returns a clique in `cfg.pts` at least as
large as any clique $M \subseteq P$ whose rightmost point lies on the upper hull $P_u$. -/
theorem singleSweep_correct (ds : DynamicCobipartiteDS) (cfg : ConvexSweepSetup) :
    (singleSweep ds cfg).ret ⊆ cfg.pts ∧
    IsUDGClique (singleSweep ds cfg).ret ∧
    ∀ M ⊆ cfg.pts, IsUDGClique M →
      (∃ q ∈ M, q ∈ cfg.upperHull ∧ ∀ p ∈ M, xCoord p ≤ xCoord q) →
      M.card ≤ (singleSweep ds cfg).ret.card := by
  classical
  let U := (Finset.range (cfg.pts.card + 1)).sup ds.updateTime
  have hU : ∀ m ≤ cfg.pts.card, ds.updateTime m ≤ U := fun m hm ↦
    Finset.le_sup (f := ds.updateTime) (Finset.mem_range.mpr (by omega))
  have hspec := sweepPrefix_spec ds cfg hU (cfg.upperCard - 1)
    (by have := cfg.one_le_upperCard; omega)
  have hret : (singleSweep ds cfg).ret =
      (sweepPrefix ds cfg (cfg.upperCard - 1) (by have := cfg.one_le_upperCard; omega)).ret.2 := by
    simp [singleSweep]
  rw [hret]
  refine ⟨hspec.2.1, hspec.2.2.1, fun M hMP hM ⟨q, hqM, hqU, hqmax⟩ ↦ ?_⟩
  obtain ⟨i, rfl⟩ := cfg.exists_upperPt_eq hqU
  have hMsub : M ⊆ cfg.relaxedSweepSet i := by
    intro p hpM
    apply cfg.sweepSet_subset_relaxedSweepSet i
    have hpP : p ∈ cfg.pts := hMP hpM
    have hxp : xCoord p ≤ xCoord (cfg.upperPt i) := hqmax p hpM
    have hdp : dist p (cfg.upperPt i) ≤ 1 := hM.dist_le hpM hqM
    have hpUL : p ∈ cfg.upperHull ∨ p ∈ cfg.lowerHull := by
      rw [← Finset.mem_union, cfg.upperHull_union_lowerHull]
      exact hpP
    rcases hpUL with hpU | hpL
    · exact cfg.mem_sweepSet_iff.mpr (Or.inl (cfg.mem_upperClique_iff.mpr ⟨hpU, hxp, hdp⟩))
    · exact cfg.mem_sweepSet_iff.mpr (Or.inr (cfg.mem_lowerClique_iff.mpr ⟨hpL, hxp, hdp⟩))
  exact (hM.card_le_maxCliqueNum hMsub).trans
    (hspec.2.2.2.1 i (Nat.le_sub_one_of_lt i.2))

/-- Explicit time bound for `singleSweep` combining `sweepPrefix_spec` and Lemma 8
(`sum_relaxedSweepSet_updates_le`). -/
theorem singleSweep_time_le (ds : DynamicCobipartiteDS) (cfg : ConvexSweepSetup) {U : ℕ}
    (hU : ∀ m ≤ cfg.pts.card, ds.updateTime m ≤ U) :
    (singleSweep ds cfg).time ≤
      (4 * cfg.pts.card + 1) * U +
      cfg.pts.card * (cfg.pts.card * (Nat.clog 2 cfg.pts.card + 1) + 1) +
      4 * cfg.pts.card * cfg.pts.card := by
  classical
  have hspec := sweepPrefix_spec ds cfg hU (cfg.upperCard - 1)
    (by have := cfg.one_le_upperCard; omega)
  have ht_eq : (singleSweep ds cfg).time =
      (sweepPrefix ds cfg (cfg.upperCard - 1) (by have := cfg.one_le_upperCard; omega)).time := by
    simp [singleSweep]
  rw [ht_eq]
  have hrec := hspec.2.2.2.2
  have hsum_split :
      (∑ i ∈ Finset.Ioc 0 (cfg.upperCard - 1),
        if h : i < cfg.upperCard then
          (cfg.pts.card * (Nat.clog 2 cfg.pts.card + 1) + 1) +
          ((cfg.relaxedSweepSet ⟨i, h⟩ \ cfg.relaxedSweepSet ⟨i - 1, by omega⟩).card *
            cfg.pts.card) +
          ((cfg.relaxedSweepSet ⟨i, h⟩ \ cfg.relaxedSweepSet ⟨i - 1, by omega⟩).card +
            (cfg.relaxedSweepSet ⟨i - 1, by omega⟩ \ cfg.relaxedSweepSet ⟨i, h⟩).card) * U
        else 0) ≤
      (cfg.upperCard - 1) * (cfg.pts.card * (Nat.clog 2 cfg.pts.card + 1) + 1) +
      (4 * cfg.pts.card) * cfg.pts.card +
      (4 * cfg.pts.card) * U := by
    have hsplit1 :
        (∑ i ∈ Finset.Ioc 0 (cfg.upperCard - 1),
          if h : i < cfg.upperCard then
            (cfg.pts.card * (Nat.clog 2 cfg.pts.card + 1) + 1) +
            ((cfg.relaxedSweepSet ⟨i, h⟩ \ cfg.relaxedSweepSet ⟨i - 1, by omega⟩).card *
              cfg.pts.card) +
            ((cfg.relaxedSweepSet ⟨i, h⟩ \ cfg.relaxedSweepSet ⟨i - 1, by omega⟩).card +
              (cfg.relaxedSweepSet ⟨i - 1, by omega⟩ \ cfg.relaxedSweepSet ⟨i, h⟩).card) * U
          else 0) ≤
        (∑ _i ∈ Finset.Ioc 0 (cfg.upperCard - 1),
          (cfg.pts.card * (Nat.clog 2 cfg.pts.card + 1) + 1)) +
        (∑ i ∈ Finset.Ioc 0 (cfg.upperCard - 1),
          (if h : i < cfg.upperCard then
            (cfg.relaxedSweepSet ⟨i, h⟩ \ cfg.relaxedSweepSet ⟨i - 1, by omega⟩).card +
            (cfg.relaxedSweepSet ⟨i - 1, by omega⟩ \ cfg.relaxedSweepSet ⟨i, h⟩).card
          else 0) * cfg.pts.card) +
        (∑ i ∈ Finset.Ioc 0 (cfg.upperCard - 1),
          (if h : i < cfg.upperCard then
            (cfg.relaxedSweepSet ⟨i, h⟩ \ cfg.relaxedSweepSet ⟨i - 1, by omega⟩).card +
            (cfg.relaxedSweepSet ⟨i - 1, by omega⟩ \ cfg.relaxedSweepSet ⟨i, h⟩).card
          else 0) * U) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with h
      · have hle : (cfg.relaxedSweepSet ⟨i, h⟩ \ cfg.relaxedSweepSet ⟨i - 1, by omega⟩).card *
            cfg.pts.card ≤
            ((cfg.relaxedSweepSet ⟨i, h⟩ \ cfg.relaxedSweepSet ⟨i - 1, by omega⟩).card +
              (cfg.relaxedSweepSet ⟨i - 1, by omega⟩ \ cfg.relaxedSweepSet ⟨i, h⟩).card) *
              cfg.pts.card :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        omega
      · simp
    have hupd := cfg.sum_relaxedSweepSet_updates_le
    have hterm1 : (∑ _i ∈ Finset.Ioc 0 (cfg.upperCard - 1),
        (cfg.pts.card * (Nat.clog 2 cfg.pts.card + 1) + 1)) =
        (cfg.upperCard - 1) * (cfg.pts.card * (Nat.clog 2 cfg.pts.card + 1) + 1) := by
      simp
    have hterm2 :
        (∑ i ∈ Finset.Ioc 0 (cfg.upperCard - 1),
          (if h : i < cfg.upperCard then
            (cfg.relaxedSweepSet ⟨i, h⟩ \ cfg.relaxedSweepSet ⟨i - 1, by omega⟩).card +
            (cfg.relaxedSweepSet ⟨i - 1, by omega⟩ \ cfg.relaxedSweepSet ⟨i, h⟩).card
          else 0) * cfg.pts.card) ≤ 4 * cfg.pts.card * cfg.pts.card := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ hupd
    have hterm3 :
        (∑ i ∈ Finset.Ioc 0 (cfg.upperCard - 1),
          (if h : i < cfg.upperCard then
            (cfg.relaxedSweepSet ⟨i, h⟩ \ cfg.relaxedSweepSet ⟨i - 1, by omega⟩).card +
            (cfg.relaxedSweepSet ⟨i - 1, by omega⟩ \ cfg.relaxedSweepSet ⟨i, h⟩).card
          else 0) * U) ≤ 4 * cfg.pts.card * U := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ hupd
    omega
  have hu_le : cfg.upperCard - 1 ≤ cfg.pts.card := by
    have := cfg.upperCard_le_card
    omega
  have h1 : (cfg.upperCard - 1) * (cfg.pts.card * (Nat.clog 2 cfg.pts.card + 1) + 1) ≤
      cfg.pts.card * (cfg.pts.card * (Nat.clog 2 cfg.pts.card + 1) + 1) :=
    Nat.mul_le_mul_right _ hu_le
  have hU_eq : U + 4 * cfg.pts.card * U = (4 * cfg.pts.card + 1) * U := by ring
  omega

/-! ### Full two-orientation algorithm and Theorems 2 & 3 -/

/-- Construct a `ConvexSweepSetup` for `P ∩ D_{p*}` via `exists_planarRotate_normalized`. -/
private noncomputable def mkNormalizedSetup
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hconv : IsInConvexPosition P)
    {pStar : EuclideanSpace ℝ (Fin 2)} (hpStar : pStar ∈ P) :
    ℝ × ConvexSweepSetup := by
  classical
  let Pdisk := P.filter fun p ↦ dist p pStar ≤ 1
  have hpStar_disk : pStar ∈ Pdisk := by simp [Pdisk, hpStar]
  have hconv_disk : IsInConvexPosition Pdisk := hconv.subset (Finset.filter_subset _ _)
  let hex := exists_planarRotate_normalized hconv_disk hpStar_disk
  let θ := hex.choose
  have hspec := hex.choose_spec
  refine ⟨θ, {
    pts := Pdisk.image (planarRotate θ)
    pStar := planarRotate θ pStar
    pStar_mem := Finset.mem_image_of_mem _ hpStar_disk
    inDisk := fun q hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rw [(isometry_planarRotate θ).dist_eq]
      exact (Finset.mem_filter.mp hp).2
    convexPos := hconv_disk.image_planarRotate θ
    leftmost := fun q hq hne ↦ by
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have hpne : p ≠ pStar := fun h ↦ hne (congrArg (planarRotate θ) h)
      exact hspec.1 p hp hpne
    distinctX := fun a ha b hb hab ↦ by
      rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := fun h ↦ hab (congrArg (planarRotate θ) h)
      exact hspec.2.1 p hp q hq hpq
    distinctY := fun a ha b hb hab ↦ by
      rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := fun h ↦ hab (congrArg (planarRotate θ) h)
      exact hspec.2.2 p hp q hq hpq }⟩

/-- The full deterministic algorithm of Section 4: restricts $P$ to $D_{p^*}$, normalizes by
isometric
rotation, runs `singleSweep` in both the original and $x$-axis-reflected orientations, and
returns the larger clique mapped back to $P$. -/
noncomputable def convexGivenPointMaxClique (ds : DynamicCobipartiteDS)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hconv : IsInConvexPosition P)
    {pStar : EuclideanSpace ℝ (Fin 2)} (hpStar : pStar ∈ P) :
    TimeM ℕ (Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let norm := mkNormalizedSetup hconv hpStar
  let θ := norm.1
  let cfg := norm.2
  exact do
    TimeM.tick (P.card * (Nat.clog 2 P.card + 1) + 1)
    let M₁ ← singleSweep ds cfg
    let M₂ ← singleSweep ds cfg.reflectY
    let C₁ := M₁.image (planarRotate (-θ))
    let C₂ := M₂.image (fun p ↦ planarRotate (-θ) (planarReflectY p))
    pure (if C₁.card < C₂.card then C₂ else C₁)

/-- Correctness of `convexGivenPointMaxClique` (Theorems 2 and 3): it always returns a valid
clique in $G(P)$ whose cardinality is at least that of any clique $M \subseteq P$ containing
$p^*$. -/
theorem convexGivenPointMaxClique_correct (ds : DynamicCobipartiteDS)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hconv : IsInConvexPosition P)
    {pStar : EuclideanSpace ℝ (Fin 2)} (hpStar : pStar ∈ P) :
    (convexGivenPointMaxClique ds hconv hpStar).ret ⊆ P ∧
    IsUDGClique (convexGivenPointMaxClique ds hconv hpStar).ret ∧
    ∀ M ⊆ P, IsUDGClique M → pStar ∈ M →
      M.card ≤ (convexGivenPointMaxClique ds hconv hpStar).ret.card := by
  classical
  set norm := mkNormalizedSetup hconv hpStar
  set θ := norm.1
  set cfg := norm.2
  have hcfg_pts : cfg.pts = (P.filter fun p ↦ dist p pStar ≤ 1).image (planarRotate θ) := rfl
  have hs1 := singleSweep_correct ds cfg
  have hs2 := singleSweep_correct ds cfg.reflectY
  set M₁ := (singleSweep ds cfg).ret
  set M₂ := (singleSweep ds cfg.reflectY).ret
  set C₁ := M₁.image (planarRotate (-θ))
  set C₂ := M₂.image (fun p ↦ planarRotate (-θ) (planarReflectY p))
  have hC₁_sub : C₁ ⊆ P := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, hqM₁, rfl⟩
    have hqcfg : q ∈ cfg.pts := hs1.1 hqM₁
    rw [hcfg_pts] at hqcfg
    rcases Finset.mem_image.mp hqcfg with ⟨p, hp, rfl⟩
    rw [planarRotate_neg_apply]
    exact (Finset.mem_filter.mp hp).1
  have hC₂_sub : C₂ ⊆ P := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, hrM₂, rfl⟩
    have hrcfg : r ∈ cfg.reflectY.pts := hs2.1 hrM₂
    rcases cfg.mem_reflectY_pts.mp hrcfg with ⟨q, hqcfg, rfl⟩
    rw [planarReflectY_involutive]
    rw [hcfg_pts] at hqcfg
    rcases Finset.mem_image.mp hqcfg with ⟨p, hp, rfl⟩
    rw [planarRotate_neg_apply]
    exact (Finset.mem_filter.mp hp).1
  have hC₁_cl : IsUDGClique C₁ :=
    (isUDGClique_image_isometry (isometry_planarRotate (-θ))).mpr hs1.2.1
  have hC₂_cl : IsUDGClique C₂ :=
    (isUDGClique_image_isometry ((isometry_planarRotate (-θ)).comp isometry_planarReflectY)).mpr
      hs2.2.1
  have hC₁_card : C₁.card = M₁.card :=
    Finset.card_image_of_injective _ (isometry_planarRotate (-θ)).injective
  have hC₂_card : C₂.card = M₂.card :=
    Finset.card_image_of_injective _
      ((isometry_planarRotate (-θ)).comp isometry_planarReflectY).injective
  have hret_eq : (convexGivenPointMaxClique ds hconv hpStar).ret =
      if C₁.card < C₂.card then C₂ else C₁ := by
    simp [convexGivenPointMaxClique, norm, θ, cfg, M₁, M₂, C₁, C₂]
  rw [hret_eq]
  refine ⟨by split_ifs <;> assumption, by split_ifs <;> assumption, fun M hMP hM hpM ↦ ?_⟩
  -- Map M into cfg.pts via planarRotate θ
  let M' := M.image (planarRotate θ)
  have hM'_sub : M' ⊆ cfg.pts := by
    rw [hcfg_pts]
    refine Finset.image_subset_image fun p hp ↦ ?_
    exact Finset.mem_filter.mpr ⟨hMP hp, hM.dist_le hp hpM⟩
  have hM'_cl : IsUDGClique M' :=
    (isUDGClique_image_isometry (isometry_planarRotate θ)).mpr hM
  have hM'_card : M'.card = M.card :=
    Finset.card_image_of_injective _ (isometry_planarRotate θ).injective
  have hM'_ne : M'.Nonempty := ⟨planarRotate θ pStar, Finset.mem_image_of_mem _ hpM⟩
  obtain ⟨qHat, hqHat_mem, hqHat_max⟩ := Finset.exists_max_image M' xCoord hM'_ne
  have hqHat_pts : qHat ∈ cfg.pts := hM'_sub hqHat_mem
  have hqHat_UL : qHat ∈ cfg.upperHull ∨ qHat ∈ cfg.lowerHull := by
    rw [← Finset.mem_union, cfg.upperHull_union_lowerHull]
    exact hqHat_pts
  rcases hqHat_UL with hqU | hqL
  · have hle : M'.card ≤ M₁.card := hs1.2.2 M' hM'_sub hM'_cl ⟨qHat, hqHat_mem, hqU, hqHat_max⟩
    have hle' : M.card ≤ C₁.card := by omega
    split_ifs with h <;> omega
  · let M'' := M'.image planarReflectY
    have hM''_sub : M'' ⊆ cfg.reflectY.pts := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
      exact cfg.mem_reflectY_pts.mpr ⟨q, hM'_sub hq, rfl⟩
    have hM''_cl : IsUDGClique M'' :=
      (isUDGClique_image_isometry isometry_planarReflectY).mpr hM'_cl
    have hM''_card : M''.card = M.card := by
      rw [Finset.card_image_of_injective _ isometry_planarReflectY.injective, hM'_card]
    have hqRef_mem : planarReflectY qHat ∈ M'' := Finset.mem_image_of_mem _ hqHat_mem
    have hqRef_U : planarReflectY qHat ∈ cfg.reflectY.upperHull :=
      cfg.planarReflectY_mem_upperHull_reflectY hqL
    have hqRef_max : ∀ p ∈ M'', xCoord p ≤ xCoord (planarReflectY qHat) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
      simpa [xCoord_planarReflectY] using hqHat_max r hr
    have hle : M''.card ≤ M₂.card :=
      hs2.2.2 M'' hM''_sub hM''_cl ⟨planarReflectY qHat, hqRef_mem, hqRef_U, hqRef_max⟩
    have hle' : M.card ≤ C₂.card := by omega
    split_ifs with h <;> omega

/-- Explicit time bound for `convexGivenPointMaxClique` in terms of any upper bound `U` on
`ds.updateTime m` for `m ≤ P.card`. -/
theorem convexGivenPointMaxClique_time_le (ds : DynamicCobipartiteDS)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hconv : IsInConvexPosition P)
    {pStar : EuclideanSpace ℝ (Fin 2)} (hpStar : pStar ∈ P) {U : ℕ}
    (hU : ∀ m ≤ P.card, ds.updateTime m ≤ U) :
    (convexGivenPointMaxClique ds hconv hpStar).time ≤
      (8 * P.card + 2) * U +
      (2 * P.card + 1) * (P.card * (Nat.clog 2 P.card + 1) + 1) +
      8 * P.card * P.card := by
  classical
  set norm := mkNormalizedSetup hconv hpStar
  set cfg := norm.2
  have hcfg_card : cfg.pts.card ≤ P.card := by
    change ((P.filter fun p ↦ dist p pStar ≤ 1).image (planarRotate norm.1)).card ≤ P.card
    rw [Finset.card_image_of_injective _ (isometry_planarRotate norm.1).injective]
    exact Finset.card_filter_le _ _
  have href_card : cfg.reflectY.pts.card = cfg.pts.card := cfg.reflectY_pts_card
  have hU_cfg : ∀ m ≤ cfg.pts.card, ds.updateTime m ≤ U := fun m hm ↦ hU m (hm.trans hcfg_card)
  have hU_ref : ∀ m ≤ cfg.reflectY.pts.card, ds.updateTime m ≤ U := fun m hm ↦
    hU_cfg m (href_card ▸ hm)
  have ht1 := singleSweep_time_le ds cfg hU_cfg
  have ht2 := singleSweep_time_le ds cfg.reflectY hU_ref
  rw [href_card] at ht2
  have hclog : Nat.clog 2 cfg.pts.card ≤ Nat.clog 2 P.card := Nat.clog_mono_right 2 hcfg_card
  have hmono1 : cfg.pts.card * (cfg.pts.card * (Nat.clog 2 cfg.pts.card + 1) + 1) ≤
      P.card * (P.card * (Nat.clog 2 P.card + 1) + 1) := by gcongr
  have hmono2 : 4 * cfg.pts.card * cfg.pts.card ≤ 4 * P.card * P.card := by gcongr
  have hmono3 : (4 * cfg.pts.card + 1) * U ≤ (4 * P.card + 1) * U := by gcongr
  have ht_eq : (convexGivenPointMaxClique ds hconv hpStar).time =
      (P.card * (Nat.clog 2 P.card + 1) + 1) +
        (singleSweep ds cfg).time + (singleSweep ds cfg.reflectY).time := by
    simp [convexGivenPointMaxClique, norm, cfg, add_assoc]
  rw [ht_eq]
  have h1 : (4 * P.card + 1) * U + (4 * P.card + 1) * U = (8 * P.card + 2) * U := by ring
  have h2 : (P.card * (Nat.clog 2 P.card + 1) + 1) +
      P.card * (P.card * (Nat.clog 2 P.card + 1) + 1) +
      P.card * (P.card * (Nat.clog 2 P.card + 1) + 1) =
      (2 * P.card + 1) * (P.card * (Nat.clog 2 P.card + 1) + 1) := by ring
  have h3 : 4 * P.card * P.card + 4 * P.card * P.card = 8 * P.card * P.card := by ring
  omega

private lemma real_clog2_le_two_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) + 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
  have hpow : 2 ^ (Nat.clog 2 n - 1) < n := by
    rw [← Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)]; omega
  have hpowR : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < (n : ℝ) := by exact_mod_cast hpow
  have hlog : Real.log ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < Real.log (n : ℝ) :=
    Real.log_lt_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  rw [hcast] at hlog
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  nlinarith

/-- Theorem 3 (`\label{thm:convexgivenpointgeneral}`, `main.tex:555-557`): Given a set $P$ of $n$
points in convex position in the plane, a point $p^* \in P$, and a dynamic cobipartite
unit-disk maximum-clique data structure with $O(n \log n)$ update time (Eppstein--Erickson),
`convexGivenPointMaxClique` computes in $O(n^2 \log n)$ time a clique of $G(P)$ whose size is
at least that of any clique containing $p^*$. -/
theorem theorem_convexgivenpointgeneral (ds : DynamicCobipartiteDS)
    (hds : HasNLogNBound (fun m ↦ (ds.updateTime m : ℝ))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset (EuclideanSpace ℝ (Fin 2))) (hconv : IsInConvexPosition P)
        (pStar : EuclideanSpace ℝ (Fin 2)) (hpStar : pStar ∈ P),
        2 ≤ P.card →
        (convexGivenPointMaxClique ds hconv hpStar).ret ⊆ P ∧
        IsUDGClique (convexGivenPointMaxClique ds hconv hpStar).ret ∧
        (∀ M ⊆ P, IsUDGClique M → pStar ∈ M →
          M.card ≤ (convexGivenPointMaxClique ds hconv hpStar).ret.card) ∧
        ((convexGivenPointMaxClique ds hconv hpStar).time : ℝ) ≤
          C * (P.card : ℝ) ^ 2 * Real.log (P.card : ℝ) := by
  rcases hasNLogNBound_iff.mp hds with ⟨C₀, hC₀, hds_le⟩
  refine ⟨20 * C₀ + 100, by positivity, fun P hconv pStar hpStar hP2 ↦ ?_⟩
  have hcorr := convexGivenPointMaxClique_correct ds hconv hpStar
  refine ⟨hcorr.1, hcorr.2.1, hcorr.2.2, ?_⟩
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogP : (1 / 2 : ℝ) ≤ Real.log (P.card : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hP2))
  have hP2R : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP2
  have h1_le_nlog : (1 : ℝ) ≤ (P.card : ℝ) * Real.log (P.card : ℝ) := by nlinarith
  let U : ℕ := ⌈2 * C₀ * (P.card : ℝ) * Real.log (P.card : ℝ)⌉₊
  have hU : ∀ m ≤ P.card, ds.updateTime m ≤ U := by
    intro m hm
    have h1 := hds_le m
    have hmR : (m : ℝ) ≤ (P.card : ℝ) := Nat.cast_le.mpr hm
    have hmax_le : max (m : ℝ) 2 ≤ (P.card : ℝ) := max_le hmR hP2R
    have hlog_le : Real.log (max (m : ℝ) 2) ≤ Real.log (P.card : ℝ) :=
      Real.log_le_log (by positivity) hmax_le
    have hlog_nonneg : 0 ≤ Real.log (max (m : ℝ) 2) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
    have hbound : (ds.updateTime m : ℝ) ≤ 2 * C₀ * (P.card : ℝ) * Real.log (P.card : ℝ) := by
      have hmul : (m : ℝ) * Real.log (max (m : ℝ) 2) ≤ (P.card : ℝ) * Real.log (P.card : ℝ) :=
        mul_le_mul hmR hlog_le hlog_nonneg (by positivity)
      nlinarith
    exact Nat.cast_le.mp (hbound.trans (Nat.le_ceil _))
  have ht := convexGivenPointMaxClique_time_le ds hconv hpStar hU
  have htR : ((convexGivenPointMaxClique ds hconv hpStar).time : ℝ) ≤
      (8 * (P.card : ℝ) + 2) * (U : ℝ) +
      (2 * (P.card : ℝ) + 1) * ((P.card : ℝ) * ((Nat.clog 2 P.card : ℝ) + 1) + 1) +
      8 * (P.card : ℝ) * (P.card : ℝ) := by exact_mod_cast ht
  have hUR : (U : ℝ) ≤ 2 * C₀ * (P.card : ℝ) * Real.log (P.card : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hclog := real_clog2_le_two_log hP2
  have hn2log : (P.card : ℝ) ^ 2 ≤ 2 * (P.card : ℝ) ^ 2 * Real.log (P.card : ℝ) := by nlinarith
  have htermU : (8 * (P.card : ℝ) + 2) * (U : ℝ) ≤
      (20 * C₀ + 20) * (P.card : ℝ) ^ 2 * Real.log (P.card : ℝ) := by
    have h82 : 8 * (P.card : ℝ) + 2 ≤ 9 * (P.card : ℝ) := by linarith
    have hU2 : (U : ℝ) ≤ (2 * C₀ + 1) * (P.card : ℝ) * Real.log (P.card : ℝ) := by nlinarith
    have hUpos : 0 ≤ (U : ℝ) := Nat.cast_nonneg _
    nlinarith
  have htermB :
      (2 * (P.card : ℝ) + 1) * ((P.card : ℝ) * ((Nat.clog 2 P.card : ℝ) + 1) + 1) ≤
      60 * (P.card : ℝ) ^ 2 * Real.log (P.card : ℝ) := by
    have h21 : 2 * (P.card : ℝ) + 1 ≤ 3 * (P.card : ℝ) := by linarith
    have hinner : (P.card : ℝ) * ((Nat.clog 2 P.card : ℝ) + 1) + 1 ≤
        10 * (P.card : ℝ) * Real.log (P.card : ℝ) := by nlinarith
    nlinarith
  nlinarith

/-- Theorem 2 (`\label{thm:convexgivenpoint}`, `main.tex:549-551`): Given a set $P$ of $n$ points
in convex position in the plane, if a point $p^* \in P$ belonging to a maximum clique of $G(P)$
is provided, then `convexGivenPointMaxClique` computes a maximum clique of $G(P)$ in
$O(n^2 \log n)$ time (given an $O(n \log n)$-per-update dynamic cobipartite data structure). -/
theorem theorem_convexgivenpoint (ds : DynamicCobipartiteDS)
    (hds : HasNLogNBound (fun m ↦ (ds.updateTime m : ℝ))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset (EuclideanSpace ℝ (Fin 2))) (hconv : IsInConvexPosition P)
        (pStar : EuclideanSpace ℝ (Fin 2)) (hpStar : pStar ∈ P),
        2 ≤ P.card →
        (∃ M, IsMaxUDGClique P M ∧ pStar ∈ M) →
        IsMaxUDGClique P (convexGivenPointMaxClique ds hconv hpStar).ret ∧
        ((convexGivenPointMaxClique ds hconv hpStar).time : ℝ) ≤
          C * (P.card : ℝ) ^ 2 * Real.log (P.card : ℝ) := by
  obtain ⟨C, hC, hgen⟩ := theorem_convexgivenpointgeneral ds hds
  refine ⟨C, hC, fun P hconv pStar hpStar hP2 ⟨M, hMmax, hpM⟩ ↦ ?_⟩
  have h := hgen P hconv pStar hpStar hP2
  refine ⟨isMaxUDGClique_of h.1 h.2.1 fun K hKP hK ↦
    (hMmax.card_ge hKP hK).trans (h.2.2.1 M hMmax.subset hMmax.isUDGClique hpM), h.2.2.2⟩

end Papers.arxiv_2506_21926
