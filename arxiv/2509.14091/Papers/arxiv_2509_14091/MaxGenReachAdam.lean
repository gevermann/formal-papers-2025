module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Daniel Hausmann, Soumyajit
   Paul, Sven Schewe, Tansholpan Zhanabekova, "Generalised Reachability Games Revisited",
   arXiv:2509.14091, https://arxiv.org/abs/2509.14091. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14091.Encoding
public import Papers.arxiv_2509_14091.MaxGenReachEve
public import Papers.arxiv_2509_14091.MaxGenReachTwoPlayer
public import Papers.arxiv_2509_14091.PSPACEUpper
public import Papers.arxiv_2509_14091.QBFHardness
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Reduction

import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Theorem 7(2): `coNP`-Completeness of One-Player Adam Maximum Generalised Reachability

This module formalizes the `coNP`-completeness part of Theorem 7 (`thm:maxgrad`,
`main.tex:687, 698–702`), the DAG / pathwidth-2 strengthening (`main.tex:811`), and joint
non-vacuity witnesses for the headline decision problems:

* **Theorem 7(2) Upper Bound (`main.tex:687, 701`)**: `adamMaxGenReach_mem_coNP` and
  `adamMaxGenReachSizeTwo_mem_coNP`, via a polynomial-time lasso verifier backed by Remark 1.
* **Theorem 7(2) Lower Bound & Completeness (`main.tex:687, 698–699, 811`)**:
  `adamMaxGenReachSizeTwoDAGPW2_coNPHard`, `adamMaxGenReachSizeTwo_coNPHard`,
  `adamMaxGenReach_coNPHard`, `adamMaxGenReach_coNPComplete`, and
  `adamMaxGenReachSizeTwo_coNPComplete`, via a `MIN-2-SAT` reduction from `VertexCover` on
  `toAdamOnly (qbfExpandedGame 2 ...)`.
* **Joint Non-Vacuity Witnesses**: `genReachSizeThreeDAGPW2_nonempty`,
  `eveMaxGenReachSizeTwoDAGPW2_nonempty`, and `adamMaxGenReachSizeTwoDAGPW2_nonempty`.
-/

public section

namespace Papers.arxiv_2509_14091

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Theorem 7(2) Upper Bound: `AdamMaxGenReach ∈ coNP` -/

/-- Indicator block of width `B` encoding `v : Fin B` as a single `true` bit at index `v`. -/
private def lassoBlock (B : ℕ) (v : Fin B) : List Bool :=
  List.replicate v.val false ++ true :: List.replicate (B - v.val - 1) false

private theorem length_lassoBlock (B : ℕ) (v : Fin B) : (lassoBlock B v).length = B := by
  simp only [lassoBlock, List.length_append, List.length_replicate, List.length_cons]
  omega

private theorem idxOf_lassoBlock (B : ℕ) (v : Fin B) : (lassoBlock B v).idxOf true = v.val := by
  rw [lassoBlock, List.idxOf_append_of_notMem (by simp), List.idxOf_cons_self]
  simp

/-- Decode the `j`-th vertex of a lasso certificate `w` (blocks of width `n` after two header blocks
of width `n + 1`). -/
private def lassoVertAt (n : ℕ) (w : List Bool) (j : ℕ) : ℕ :=
  ((w.drop (2 * (n + 1) + n * j)).take n).idxOf true

/-- Polynomial-time verifier for `AdamMaxGenReachᶜ`: accepts non-Adam-only games immediately, and on
Adam-only games verifies a lasso `L` visiting fewer than `k` target sets (`main.tex:687, 701`). -/
private def adamLassoVerifier (x : MaxGenReachInstance × List Bool) : Bool :=
  let G := x.1.game
  let k := x.1.threshold
  let w := x.2
  if !isAdamOnlyBool G then true
  else
    let n := G.numVerts
    let len := (w.take (n + 1)).idxOf true
    let loopIdx := ((w.drop (n + 1)).take (n + 1)).idxOf true
    let okHdr := decide (0 < len) && decide (loopIdx < len) && decide (len ≤ n) &&
      decide (lassoVertAt n w 0 = G.start.val) &&
      decide (lassoVertAt n w len = lassoVertAt n w loopIdx)
    let okEdges := (List.range len).all fun j =>
      let a := lassoVertAt n w j
      let b := lassoVertAt n w (j + 1)
      decide (a < n) && decide (b < n) && adjAt G a b
    let vis := (List.range len).foldl
      (fun acc j => updateVisBits G acc (lassoVertAt n w j))
      (hitBits G G.start.val)
    okHdr && okEdges && decide (countDistinctVis G vis < k)

private theorem visRepresents_foldl_lasso (G : GenReachGame) (w : List Bool) (m : ℕ)
    (hlt : ∀ j < m, lassoVertAt G.numVerts w j < G.numVerts) :
    VisRepresents G
      ((List.range m).foldl (fun acc j => updateVisBits G acc (lassoVertAt G.numVerts w j))
        (hitBits G G.start.val))
      (hitAt G G.start ∪ G.targetFamily.filter fun F =>
        ∃ j : Fin m,
          (⟨lassoVertAt G.numVerts w j.val, hlt j.val j.isLt⟩ : Fin G.numVerts) ∈ F) := by
  induction m with
  | zero =>
    have h0 : (G.targetFamily.filter fun F =>
        ∃ j : Fin 0, (⟨lassoVertAt G.numVerts w j.val, hlt j.val j.isLt⟩ : Fin G.numVerts) ∈ F) =
        ∅ := by
      ext F; simp
    rw [h0, Finset.union_empty]
    exact visRepresents_hitAt G G.start
  | succ m ih =>
    have hlt' : ∀ j < m, lassoVertAt G.numVerts w j < G.numVerts := fun j hj => hlt j (by omega)
    have ihm := ih hlt'
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    let vm : Fin G.numVerts := ⟨lassoVertAt G.numVerts w m, hlt m (Nat.lt_succ_self _)⟩
    have hupd := visRepresents_update ihm vm
    have hset : (hitAt G G.start ∪ G.targetFamily.filter fun F =>
        ∃ j : Fin m, (⟨lassoVertAt G.numVerts w j.val, hlt' j.val j.isLt⟩ : Fin G.numVerts) ∈ F) ∪
          hitAt G vm =
        hitAt G G.start ∪ G.targetFamily.filter fun F =>
          ∃ j : Fin (m + 1),
            (⟨lassoVertAt G.numVerts w j.val, hlt j.val j.isLt⟩ : Fin G.numVerts) ∈ F := by
      ext F
      simp only [Finset.mem_union, Finset.mem_filter, mem_hitAt]
      constructor
      · rintro ((h0 | ⟨hFm, j, hmem⟩) | ⟨hFm, hmem⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨hFm, ⟨j.val, by omega⟩, hmem⟩
        · exact Or.inr ⟨hFm, ⟨m, Nat.lt_succ_self _⟩, hmem⟩
      · rintro (h0 | ⟨hFm, j, hmem⟩)
        · exact Or.inl (Or.inl h0)
        · by_cases hjm : j.val < m
          · exact Or.inl (Or.inr ⟨hFm, ⟨j.val, hjm⟩, hmem⟩)
          · have hjeq : j.val = m := by omega
            refine Or.inr ⟨hFm, ?_⟩
            have hveq : (⟨lassoVertAt G.numVerts w j.val, hlt j.val j.isLt⟩ : Fin G.numVerts) =
                vm := Fin.ext (by dsimp [vm]; rw [hjeq])
            rwa [← hveq]
    rwa [hset] at hupd

private theorem isVerifier_adamLassoVerifier :
    IsVerifier encMaxGenReach ((Polynomial.X + Polynomial.C 2) ^ 2) adamLassoVerifier
      AdamMaxGenReachᶜ := by
  refine IsVerifier.of_padding (fun x w _ hV => ?_) (fun x hx => ?_)
  · obtain ⟨G, k⟩ := x
    simp only [adamLassoVerifier] at hV
    split_ifs at hV with hnotAdam
    · simp only [Bool.not_eq_true'] at hnotAdam
      intro hmem
      exact Bool.noConfusion (hnotAdam.symm.trans ((isAdamOnlyBool_eq_true_iff G).mpr hmem.1))
    · have hAdam : G.IsAdamOnly := by
        rw [← isAdamOnlyBool_eq_true_iff]
        cases h : isAdamOnlyBool G
        · simp [h] at hnotAdam
        · rfl
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hV
      obtain ⟨⟨⟨⟨⟨⟨hlen_pos, hloop_lt⟩, hlen_le⟩, hstart_eq⟩, hloop_eq⟩, hedges⟩, hcnt_lt⟩ := hV
      set len := (w.take (G.numVerts + 1)).idxOf true
      set loopIdx := ((w.drop (G.numVerts + 1)).take (G.numVerts + 1)).idxOf true
      have hv_lt : ∀ j ≤ len, lassoVertAt G.numVerts w j < G.numVerts := by
        intro j hj
        by_cases hjl : j < len
        · exact (hedges j hjl).1.1
        · have hjeq : j = len := by omega
          subst hjeq
          have hlast := (hedges (len - 1) (by omega)).1.2
          have : len - 1 + 1 = len := by omega
          rwa [this] at hlast
      let L : G.Lasso G.start :=
        { len := len
          loopIdx := loopIdx
          loopIdx_lt := hloop_lt
          len_le := hlen_le
          vert := fun j => ⟨lassoVertAt G.numVerts w j.val, hv_lt j.val (Nat.le_of_lt_succ j.isLt)⟩
          start_eq := Fin.ext hstart_eq
          step_adj := fun j hj => by
            have hadj := (hedges j hj).2
            have ha := (hedges j hj).1.1
            have hb := (hedges j hj).1.2
            have heq := adjAt_eq G ⟨lassoVertAt G.numVerts w j, ha⟩
              ⟨lassoVertAt G.numVerts w (j + 1), hb⟩
            rw [← heq]; exact hadj
          loop_eq := Fin.ext hloop_eq.symm }
      have hrep := visRepresents_foldl_lasso G w len (fun j hj => hv_lt j (Nat.le_of_lt hj))
      have hvis_eq : (hitAt G G.start ∪ G.targetFamily.filter fun F =>
          ∃ j : Fin len, (⟨lassoVertAt G.numVerts w j.val,
            hv_lt j.val (Nat.le_of_lt j.isLt)⟩ : Fin G.numVerts) ∈ F) =
          G.visitedTargets L.unroll := by
        ext F
        simp only [Finset.mem_union, mem_hitAt, Finset.mem_filter, G.mem_visitedTargets]
        constructor
        · rintro (⟨hFm, hst⟩ | ⟨hFm, j, hmem⟩)
          · exact ⟨hFm, 0, by rw [L.isPathFrom_unroll.1]; exact hst⟩
          · obtain ⟨t, ht⟩ := (L.mem_range_unroll_iff (L.vert ⟨j.val, by dsimp [L]; omega⟩)).mpr
              ⟨j, rfl⟩
            exact ⟨hFm, t, ht ▸ hmem⟩
        · rintro ⟨hFm, t, ht⟩
          obtain ⟨j, hj_eq⟩ := (L.mem_range_unroll_iff (L.unroll t)).mp ⟨t, rfl⟩
          rw [← hj_eq] at ht
          exact Or.inr ⟨hFm, j, ht⟩
      rw [hvis_eq] at hrep
      rw [countDistinctVis_eq_card hrep] at hcnt_lt
      intro hmem
      have hwin :=
        (G.evWinsMaxGenReach_iff_forall_lasso_of_isAdamOnly hAdam G.start k).mp hmem.2 L
      omega
  · obtain ⟨G, k⟩ := x
    by_cases hAdam : G.IsAdamOnly
    · have hnotWin : ¬ G.EvWinsMaxGenReach k := fun h => hx ⟨hAdam, h⟩
      rw [GenReachGame.evWinsMaxGenReach_iff,
        G.evWinsMaxGenReach_iff_forall_lasso_of_isAdamOnly hAdam G.start k, not_forall] at hnotWin
      obtain ⟨L, hLcard⟩ := hnotWin
      have hLlt : (G.visitedTargets L.unroll).card < k := Nat.lt_of_not_ge hLcard
      let bLen := lassoBlock (G.numVerts + 1) ⟨L.len, Nat.lt_succ_of_le L.len_le⟩
      let bLoop := lassoBlock (G.numVerts + 1)
        ⟨L.loopIdx, by have := L.loopIdx_lt; have := L.len_le; omega⟩
      let bVerts := ((List.finRange (L.len + 1)).map L.vert).flatMap (lassoBlock G.numVerts)
      let u := bLen ++ bLoop ++ bVerts
      have hbLen_len : bLen.length = G.numVerts + 1 := length_lassoBlock (G.numVerts + 1) _
      have hbLoop_len : bLoop.length = G.numVerts + 1 := length_lassoBlock (G.numVerts + 1) _
      have hlen_verts : bVerts.length = (L.len + 1) * G.numVerts := by
        simp only [bVerts, List.length_flatMap]
        have hmap : (((List.finRange (L.len + 1)).map L.vert).map fun v =>
            (lassoBlock G.numVerts v).length) = List.replicate (L.len + 1) G.numVerts := by
          refine List.ext_getElem (by simp) fun j hj _ => ?_
          simp only [List.length_map, List.length_finRange] at hj
          simp only [List.getElem_map, List.getElem_replicate]
          exact length_lassoBlock G.numVerts _
        rw [hmap, List.sum_replicate, smul_eq_mul]
      have hu_len : u.length ≤ (G.numVerts + 2) ^ 2 := by
        simp only [u, List.length_append, hbLen_len, hbLoop_len, hlen_verts]
        have hle := L.len_le
        nlinarith
      have hV_le : G.numVerts ≤ (encMaxGenReach ⟨G, k⟩).length := by
        have h1 := length_le_encPair_left encGame encNat (G, k)
        exact G.numVerts_le_length_encode.trans (by simpa using h1)
      refine ⟨u, ?_, fun pad => ?_⟩
      · simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        calc u.length ≤ (G.numVerts + 2) ^ 2 := hu_len
          _ ≤ ((encMaxGenReach ⟨G, k⟩).length + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      · simp only [adamLassoVerifier]
        have hnotA : (!isAdamOnlyBool G) = false := by
          simp [(isAdamOnlyBool_eq_true_iff G).mpr hAdam]
        simp only [hnotA, Bool.false_eq_true, ↓reduceIte]
        have htake0 : (u ++ List.replicate pad false).take (G.numVerts + 1) = bLen := by
          simp only [u, List.append_assoc]
          rw [List.take_append_of_le_length hbLen_len.ge, List.take_of_length_le hbLen_len.le]
        have htake1 :
            ((u ++ List.replicate pad false).drop (G.numVerts + 1)).take (G.numVerts + 1) =
            bLoop := by
          simp only [u, List.append_assoc]
          rw [List.drop_append_of_le_length hbLen_len.ge]
          have hdrop0 : bLen.drop (G.numVerts + 1) = [] := by
            rw [← hbLen_len]; exact List.drop_length
          rw [hdrop0, List.nil_append, List.take_append_of_le_length hbLoop_len.ge,
            List.take_of_length_le hbLoop_len.le]
        have hlen_dec : ((u ++ List.replicate pad false).take (G.numVerts + 1)).idxOf true =
            L.len := by
          rw [htake0]; exact idxOf_lassoBlock (G.numVerts + 1) _
        have hloop_dec : (((u ++ List.replicate pad false).drop (G.numVerts + 1)).take
            (G.numVerts + 1)).idxOf true = L.loopIdx := by
          rw [htake1]; exact idxOf_lassoBlock (G.numVerts + 1) _
        have hvert_dec : ∀ j (hj : j ≤ L.len),
            lassoVertAt G.numVerts (u ++ List.replicate pad false) j =
              (L.vert ⟨j, by omega⟩).val := by
          intro j hj
          unfold lassoVertAt
          have hhdr : (bLen ++ bLoop).length = 2 * (G.numVerts + 1) := by
            simp only [List.length_append, hbLen_len, hbLoop_len]; omega
          have hdrop_hdr : (u ++ List.replicate pad false).drop
                (2 * (G.numVerts + 1) + G.numVerts * j) =
              (bVerts ++ List.replicate pad false).drop (G.numVerts * j) := by
            rw [← List.drop_drop]
            congr 1
            simp only [u, List.append_assoc]
            rw [← List.append_assoc bLen bLoop, List.drop_append_of_le_length hhdr.ge]
            have hdrop0 : (bLen ++ bLoop).drop (2 * (G.numVerts + 1)) = [] := by
              rw [← hhdr]; exact List.drop_length
            rw [hdrop0, List.nil_append]
          rw [hdrop_hdr]
          set vs := (List.finRange (L.len + 1)).map L.vert
          have hjlt : j < vs.length := by simp [vs]; omega
          have hlen_take : ((vs.take j).flatMap (lassoBlock G.numVerts)).length =
              G.numVerts * j := by
            rw [List.length_flatMap]
            have hmap : ((vs.take j).map fun v => (lassoBlock G.numVerts v).length) =
                List.replicate (vs.take j).length G.numVerts := by
              refine List.ext_getElem (by simp) fun r hr _ => ?_
              simp only [List.length_map] at hr
              simp only [List.getElem_map, List.getElem_replicate]
              exact length_lassoBlock G.numVerts _
            rw [hmap, List.sum_replicate, smul_eq_mul, List.length_take, Nat.min_eq_left (by omega),
              Nat.mul_comm]
          have hsplit : vs = vs.take j ++ vs[j]'hjlt :: vs.drop (j + 1) := by
            conv_lhs => rw [← List.take_append_drop j vs]
            congr 1; exact List.drop_eq_getElem_cons hjlt
          have hblk : ((bVerts ++ List.replicate pad false).drop (G.numVerts * j)).take G.numVerts =
              lassoBlock G.numVerts (vs[j]'hjlt) := by
            change ((vs.flatMap (lassoBlock G.numVerts) ++ List.replicate pad false).drop
              (G.numVerts * j)).take G.numVerts = _
            conv_lhs => rw [hsplit]
            rw [List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc,
              List.drop_append_of_le_length hlen_take.ge, ← hlen_take, List.drop_length,
              List.nil_append, List.take_append_of_le_length (length_lassoBlock G.numVerts _).ge,
              List.take_of_length_le (length_lassoBlock G.numVerts _).le]
          rw [hblk, idxOf_lassoBlock G.numVerts]
          simp [vs]
        rw [hlen_dec, hloop_dec]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
        refine ⟨⟨⟨⟨⟨⟨by have := L.loopIdx_lt; omega, L.loopIdx_lt⟩, L.len_le⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [hvert_dec 0 (Nat.zero_le _), L.start_eq]
        · rw [hvert_dec L.len le_rfl, hvert_dec L.loopIdx (Nat.le_of_lt L.loopIdx_lt), L.loop_eq]
        · intro j hj
          rw [hvert_dec j (Nat.le_of_lt hj), hvert_dec (j + 1) (by omega)]
          refine ⟨⟨(L.vert _).isLt, (L.vert _).isLt⟩, ?_⟩
          rw [adjAt_eq G (L.vert ⟨j, by omega⟩) (L.vert ⟨j + 1, by omega⟩)]
          exact L.step_adj j hj
        · have hlt : ∀ j < L.len,
              lassoVertAt G.numVerts (u ++ List.replicate pad false) j < G.numVerts := by
            intro j hj; rw [hvert_dec j (Nat.le_of_lt hj)]; exact (L.vert _).isLt
          have hrep := visRepresents_foldl_lasso G (u ++ List.replicate pad false) L.len hlt
          have hvis_eq : (hitAt G G.start ∪ G.targetFamily.filter fun F =>
              ∃ j : Fin L.len, (⟨lassoVertAt G.numVerts (u ++ List.replicate pad false) j.val,
                hlt j.val j.isLt⟩ : Fin G.numVerts) ∈ F) = G.visitedTargets L.unroll := by
            ext F
            simp only [Finset.mem_union, mem_hitAt, Finset.mem_filter, G.mem_visitedTargets]
            constructor
            · rintro (⟨hFm, hst⟩ | ⟨hFm, j, hmem⟩)
              · exact ⟨hFm, 0, by rw [L.isPathFrom_unroll.1]; exact hst⟩
              · have heq : (⟨lassoVertAt G.numVerts (u ++ List.replicate pad false) j.val,
                    hlt j.val j.isLt⟩ : Fin G.numVerts) = L.vert ⟨j.val, by omega⟩ :=
                  Fin.ext (hvert_dec j.val (Nat.le_of_lt j.isLt))
                rw [heq] at hmem
                obtain ⟨t, ht⟩ := (L.mem_range_unroll_iff (L.vert ⟨j.val, by omega⟩)).mpr ⟨j, rfl⟩
                exact ⟨hFm, t, ht ▸ hmem⟩
            · rintro ⟨hFm, t, ht⟩
              obtain ⟨j, hj_eq⟩ := (L.mem_range_unroll_iff (L.unroll t)).mp ⟨t, rfl⟩
              refine Or.inr ⟨hFm, j, ?_⟩
              have heq : (⟨lassoVertAt G.numVerts (u ++ List.replicate pad false) j.val,
                  hlt j.val j.isLt⟩ : Fin G.numVerts) = L.vert ⟨j.val, by omega⟩ :=
                Fin.ext (hvert_dec j.val (Nat.le_of_lt j.isLt))
              rw [heq, hj_eq]; exact ht
          rw [hvis_eq] at hrep
          rwa [countDistinctVis_eq_card hrep]
    · refine ⟨[], Nat.zero_le _, fun pad => ?_⟩
      simp only [adamLassoVerifier]
      have hnotA : (!isAdamOnlyBool G) = true := by
        simp [Bool.eq_false_iff.mpr (mt (isAdamOnlyBool_eq_true_iff G).mp hAdam)]
      simp [hnotA]

private theorem computableInPolyTime_lassoVertAt {α : Type} {enc : α ↪ List Bool}
    {fn : α → ℕ} {fw : α → List Bool} {fj : α → ℕ}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hw : ComputableInPolyTime fw enc encBits)
    (hj : ComputableInPolyTime fj enc encUnary) :
    ComputableInPolyTime (fun a => lassoVertAt (fn a) (fw a) (fj a)) enc encUnary := by
  unfold lassoVertAt
  have hoff := unary_add.comp
    ((unary_mul.comp ((const 2).prod (unary_add.comp (hn.prod (const 1))))).prod
      (unary_mul.comp (hn.prod hj)))
  exact idxOfWithInput (bitsToList.comp (bitsTakeWithInput (bitsDropWithInput hw hoff) hn))
    (const true)

private theorem computableInPolyTime_adamLassoVerifier :
    ComputableInPolyTime adamLassoVerifier (encPair encMaxGenReach encBits) encBool := by
  let encIn := encPair encMaxGenReach encBits
  have hx := fst encMaxGenReach encBits
  have hw := snd encMaxGenReach encBits
  have hG := computableInPolyTime_maxGenReach_game.comp hx
  have hk := computableInPolyTime_maxGenReach_threshold.comp hx
  have hN := computableInPolyTime_numVerts.comp hG
  have hN1 := unary_add.comp (hN.prod (const 1))
  have hlen := idxOfWithInput (bitsToList.comp (bitsTakeWithInput hw hN1)) (const true)
  have hloop := idxOfWithInput
    (bitsToList.comp (bitsTakeWithInput (bitsDropWithInput hw hN1) hN1)) (const true)
  have hv0 := computableInPolyTime_lassoVertAt hN hw (const 0)
  have hvlen := computableInPolyTime_lassoVertAt hN hw hlen
  have hvloop := computableInPolyTime_lassoVertAt hN hw hloop
  have hokHdr := bool_and.comp
    ((bool_and.comp
      ((bool_and.comp
        ((bool_and.comp ((unary_lt' (const 0) hlen).prod (unary_lt' hloop hlen))).prod
          (unary_le' hlen hN))).prod
        (unary_eq' hv0 (computableInPolyTime_startVal.comp hG)))).prod
      (unary_eq' hvlen hvloop))
  have hokEdges : ComputableInPolyTime
      (fun p : MaxGenReachInstance × List Bool =>
        (List.range ((p.2.take (p.1.game.numVerts + 1)).idxOf true)).all fun j =>
          let a := lassoVertAt p.1.game.numVerts p.2 j
          let b := lassoVertAt p.1.game.numVerts p.2 (j + 1)
          decide (a < p.1.game.numVerts) && decide (b < p.1.game.numVerts) &&
            adjAt p.1.game a b)
      encIn encBool := by
    refine allWithInput (range.comp hlen) ?_
    have hp := fst encIn encUnary
    have hj := snd encIn encUnary
    have hGp := hG.comp hp
    have hNp := hN.comp hp
    have hwp := hw.comp hp
    have ha := computableInPolyTime_lassoVertAt hNp hwp hj
    have hb := computableInPolyTime_lassoVertAt hNp hwp (unary_add.comp (hj.prod (const 1)))
    exact bool_and.comp
      ((bool_and.comp ((unary_lt' ha hNp).prod (unary_lt' hb hNp))).prod
        (computableInPolyTime_adjAt.comp ((hGp.prod ha).prod hb)))
  have hinit : ComputableInPolyTime
      (fun p : MaxGenReachInstance × List Bool => hitBits p.1.game p.1.game.start.val)
      encIn encBits :=
    computableInPolyTime_hitBits.comp (hG.prod (computableInPolyTime_startVal.comp hG))
  let encStep := encPair (encPair encIn encBits) encUnary
  have hstep : ComputableInPolyTime
      (fun q : ((MaxGenReachInstance × List Bool) × List Bool) × ℕ =>
        updateVisBits q.1.1.1.game q.1.2 (lassoVertAt q.1.1.1.game.numVerts q.1.1.2 q.2))
      encStep encBits := by
    have hP := (fst encIn encBits).comp (fst (encPair encIn encBits) encUnary)
    have hacc := (snd encIn encBits).comp (fst (encPair encIn encBits) encUnary)
    have hj := snd (encPair encIn encBits) encUnary
    have hGs := hG.comp hP
    have hNs := hN.comp hP
    have hws := hw.comp hP
    exact computableInPolyTime_updateVisBits.comp
      ((hGs.prod hacc).prod (computableInPolyTime_lassoVertAt hNs hws hj))
  have hvis := foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (step := fun p acc j => updateVisBits p.1.game acc (lassoVertAt p.1.game.numVerts p.2 j))
    hinit ⟨range.comp hlen, hstep, inferInstance, inferInstance⟩
    (growth := fun p => (encIn p).length)
    ⟨PolyBounded.self, fun p acc j _ => by
      have hlen_u : (encBits (updateVisBits p.1.game acc
          (lassoVertAt p.1.game.numVerts p.2 j))).length = p.1.game.numTargets := by
        simp [length_updateVisBits]
      have h1 : (encMaxGenReach p.1).length ≤ (encIn p).length :=
        length_le_encPair_left encMaxGenReach encBits p
      have h2 : (encGame p.1.game).length ≤ (encMaxGenReach p.1).length :=
        length_le_encPair_left encGame encNat (p.1.game, p.1.threshold)
      have hT_le : p.1.game.numTargets ≤ (encGame p.1.game).length :=
        p.1.game.numTargets_le_length_encode
      omega⟩
  have hcnt := computableInPolyTime_countDistinctVis.comp (hG.prod hvis)
  have hbody := bool_and.comp
    ((bool_and.comp (hokHdr.prod hokEdges)).prod (binary_lt' (unary_to_binary.comp hcnt) hk))
  exact ite (bool_not.comp (computableInPolyTime_isAdamOnlyBool.comp hG)) (const true) hbody

/-- **Theorem 7(2) Upper Bound (`thm:maxgrad`, `main.tex:687, 701`)**:
`AdamMaxGenReach ∈ coNP`. -/
theorem adamMaxGenReach_mem_coNP : AdamMaxGenReach ∈ coNP encMaxGenReach :=
  ⟨(Polynomial.X + Polynomial.C 2) ^ 2, adamLassoVerifier, computableInPolyTime_adamLassoVerifier,
    isVerifier_adamLassoVerifier⟩

/-- **Theorem 7(2) Upper Bound for Size-2 Targets**: `AdamMaxGenReachSizeTwo ∈ coNP`. -/
theorem adamMaxGenReachSizeTwo_mem_coNP : AdamMaxGenReachSizeTwo ∈ coNP encMaxGenReach := by
  obtain ⟨p, V, hV_poly, hV_ver⟩ := adamMaxGenReach_mem_coNP
  refine ⟨p, fun x => !allTargetsCardBool 2 x.1.game || V x, ?_, fun x => ?_⟩
  · exact bool_or.comp
      ((bool_not.comp ((computableInPolyTime_allTargetsCardBool 2).comp
        (computableInPolyTime_maxGenReach_game.comp (fst encMaxGenReach encBits)))).prod hV_poly)
  · simp only [Set.mem_compl_iff, mem_AdamMaxGenReachSizeTwo_iff,
      Bool.or_eq_true, Bool.not_eq_true']
    by_cases h2 : x.game.AllTargetsCard 2
    · have ht : allTargetsCardBool 2 x.game = true :=
        (allTargetsCardBool_eq_true_iff 2 x.game).mpr h2
      simp only [ht, Bool.true_eq_false, false_or]
      have hmem : ¬ (x.game.IsAdamOnly ∧ x.game.AllTargetsCard 2 ∧
          x.game.EvWinsMaxGenReach x.threshold) ↔ x ∈ AdamMaxGenReachᶜ := by
        simp [mem_AdamMaxGenReach_iff, h2]
      exact hmem.trans (hV_ver x)
    · have hf : allTargetsCardBool 2 x.game = false :=
        Bool.eq_false_iff.mpr (mt (allTargetsCardBool_eq_true_iff 2 x.game).mp h2)
      simp only [hf, true_or, and_true]
      exact ⟨fun _ => ⟨List.replicate (p.eval (encMaxGenReach x).length) false, by simp⟩,
        fun _ h => h2 h.2.1⟩

/-! ### Theorem 7(2) Lower Bound & Completeness (`AdamMaxGenReachSizeTwoDAGPW2` is `coNP`-hard) -/

/-- One-player Adam `MaxGenReach` restricted to target sets of size `2` on DAGs of pathwidth `≤ 2`
(`main.tex:687, 811`). -/
@[expose]
def AdamMaxGenReachSizeTwoDAGPW2 : Set MaxGenReachInstance :=
  {x | x.game.IsAdamOnly ∧ x.game.IsDAGWithSinkLoops ∧ x.game.simpleGraph.pathwidth ≤ 2 ∧
    x.game.AllTargetsCard 2 ∧ x.game.EvWinsMaxGenReach x.threshold}

/-- Turn all vertices of `G` into Adam vertices while keeping vertices, edges, start, and targets
unchanged. -/
@[expose]
def toAdamOnly (G : GenReachGame) : GenReachGame where
  numVerts := G.numVerts
  adj := G.adj
  deadlockFree := G.deadlockFree
  isEve _ := false
  start := G.start
  numTargets := G.numTargets
  targets := G.targets

theorem toAdamOnly_isAdamOnly (G : GenReachGame) : (toAdamOnly G).IsAdamOnly := fun _ => rfl

theorem toAdamOnly_isDAGWithSinkLoops {G : GenReachGame} (h : G.IsDAGWithSinkLoops) :
    (toAdamOnly G).IsDAGWithSinkLoops := h

theorem toAdamOnly_pathwidth_le {G : GenReachGame} {k : ℕ} (h : G.simpleGraph.pathwidth ≤ k) :
    (toAdamOnly G).simpleGraph.pathwidth ≤ k := h

theorem toAdamOnly_allTargetsCard {G : GenReachGame} {w : ℕ} (h : G.AllTargetsCard w) :
    (toAdamOnly G).AllTargetsCard w := h

/-- Reassigning unique-out-degree Eve vertices to Adam leaves `MaxGenReach` truth invariant. -/
theorem evWinsMaxGenReach_toAdamOnly_iff (G : GenReachGame)
    (huniq : ∀ u : Fin G.numVerts, G.isEve u = true →
      ∀ v₁ v₂, G.adj u v₁ = true → G.adj u v₂ = true → v₁ = v₂)
    (k : ℕ) :
    (toAdamOnly G).EvWinsMaxGenReach k ↔ G.EvWinsMaxGenReach k := by
  classical
  rw [GenReachGame.evWinsMaxGenReach_iff,
    (toAdamOnly G).evWinsMaxGenReach_iff_forall_path_of_isAdamOnly (toAdamOnly_isAdamOnly G)
      (toAdamOnly G).start k]
  have hcard_eq : ∀ π : ℕ → Fin G.numVerts,
      ((toAdamOnly G).visitedTargets π).card = (G.visitedTargets π).card := fun π => by
    refine Finset.card_bij (fun F _ => F) (fun F hF => ?_) (fun _ _ _ _ h => h) (fun F hF => ?_)
    · obtain ⟨hFm, j, hj⟩ := ((toAdamOnly G).mem_visitedTargets).mp hF
      obtain ⟨i, rfl⟩ := ((toAdamOnly G).mem_targetFamily).mp hFm
      exact G.mem_visitedTargets.mpr ⟨G.mem_targetFamily.mpr ⟨i, rfl⟩, j, hj⟩
    · refine ⟨F, ?_, rfl⟩
      obtain ⟨hFm, j, hj⟩ := G.mem_visitedTargets.mp hF
      obtain ⟨i, rfl⟩ := G.mem_targetFamily.mp hFm
      exact ((toAdamOnly G).mem_visitedTargets).mpr
        ⟨((toAdamOnly G).mem_targetFamily).mpr ⟨i, rfl⟩, j, hj⟩
  constructor
  · intro hall
    refine ⟨G.defaultEveStrategy, fun τ => ?_⟩
    have hpath : (toAdamOnly G).IsPathFrom (toAdamOnly G).start
        (G.play G.defaultEveStrategy τ G.start) :=
      G.isPathFrom_play G.defaultEveStrategy τ G.start
    have hcard := hall (G.play G.defaultEveStrategy τ G.start) hpath
    rwa [hcard_eq] at hcard
  · rintro ⟨σ, hσ⟩ π hπ
    let π' : ℕ → Fin G.numVerts := π
    have hπ' : G.IsPathFrom G.start π' := hπ
    let τ : G.AdamStrategy :=
      { move := fun h u => if u = π' h.length then π' (h.length + 1) else (G.deadlockFree u).choose
        valid := fun h u _ => by
          split_ifs with hu
          · subst hu; exact hπ'.2 h.length
          · exact (G.deadlockFree u).choose_spec }
    have hplay : ∀ n, G.play σ τ G.start n = π' n := by
      intro n
      induction n with
      | zero => exact hπ'.1.symm
      | succ n ih =>
        have hadj_play : G.adj (π' n) (G.play σ τ G.start (n + 1)) = true := by
          have := G.play_adj σ τ G.start n
          rwa [ih] at this
        by_cases heve : G.isEve (π' n) = true
        · exact huniq (π' n) heve _ _ hadj_play (hπ'.2 n)
        · have hnot : G.isEve (π' n) = false := Bool.eq_false_iff.mpr heve
          rw [GenReachGame.play_succ, ih]
          simp only [hnot, Bool.false_eq_true, ↓reduceIte, τ, GenReachGame.playPrefix_fst_length]
    have hfun : G.play σ τ G.start = π' := funext hplay
    have hcard := hσ τ
    rw [hfun] at hcard
    rw [hcard_eq π']
    exact hcard

private theorem qbfExpandedGame_forall_unique_eve_succ (w : ℕ) (vs : List ℕ) (ψ : CNF ℕ) :
    let G := qbfExpandedGame w (vs.map fun v => (false, v)) ψ
    ∀ u : Fin G.numVerts, G.isEve u = true →
      ∀ v₁ v₂, G.adj u v₁ = true → G.adj u v₂ = true → v₁ = v₂ := by
  intro G u hu v₁ v₂ h1 h2
  set L := max 1 (ψ.length * w)
  set stride := 2 * L + 1
  set k := (vs.map fun v => (false, v)).length
  have hnot_choice : ¬ (u.val < k * stride ∧ u.val % stride = 0) := by
    intro hch
    have hfalse : G.isEve u = false := by
      change (if _ : u.val < k * stride ∧ u.val % stride = 0 then
        ((vs.map fun v => (false, v)).getD (u.val / stride) (true, 0)).1 else true) = false
      simp only [hch.1, hch.2, and_self, ↓reduceDIte]
      have hlt : u.val / stride < (vs.map fun v => (false, v)).length :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hch.1 (Nat.mul_comm _ _))
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_map]
    exact Bool.noConfusion (hfalse.symm.trans hu)
  exact Fin.ext (diamondChainAdj_unique_of_nonChoice hnot_choice h1 h2)

/-- All-universal `QBFGameEval` over `vs` equals universal quantification over assignments agreeing
with `false` outside `vs`. -/
theorem qbfGameEval_forall_vars (vs : List ℕ) (P : (ℕ → Bool) → Prop) :
    QBFGameEval (vs.map fun v => (false, v)) (fun _ => false) P ↔
      ∀ τ : ℕ → Bool, (∀ v ∉ vs, τ v = false) → P τ := by
  have hgen : ∀ (l : List ℕ) (σ : ℕ → Bool),
      QBFGameEval (l.map fun v => (false, v)) σ P ↔
        ∀ τ : ℕ → Bool, (∀ v ∉ l, τ v = σ v) → P τ := by
    intro l
    induction l with
    | nil =>
      intro σ
      simp only [List.map_nil, qbfGameEval_nil, List.not_mem_nil, not_false_eq_true, forall_const]
      exact ⟨fun h τ hτ => by have : τ = σ := funext hτ; rwa [this], fun h => h σ fun _ => rfl⟩
    | cons v ls ih =>
      intro σ
      simp only [List.map_cons, qbfGameEval_cons_false, ih]
      constructor
      · intro h τ hτ
        refine h (τ v) τ fun u hu => ?_
        by_cases huv : u = v
        · subst huv; simp [Function.update_self]
        · rw [Function.update_of_ne huv]
          exact hτ u (by simp [huv, hu])
      · intro h b τ hτ
        refine h τ fun u hu => ?_
        simp only [List.mem_cons, not_or] at hu
        rw [hτ u hu.2, Function.update_of_ne hu.1]
  exact hgen vs (fun _ => false)

/-- `MIN-2-SAT` formula encoding `VertexCover` on graph `G`: one unit clause `[(v, false)]` per
vertex `v ∈ G.distinctVertices`, plus `n + 1` copies of `[(u, false), (v, true)]` and `[(u, true)]`
per non-loop edge `(u, v) ∈ vcEdges G`. -/
@[expose]
def vcMin2CNF (G : Graph) : CNF ℕ :=
  (G.distinctVertices.map fun v => [(v, false)]) ++
    ((vcEdges G).flatMap fun e =>
      (List.range (G.distinctVertices.length + 1)).flatMap fun _ =>
        [[(e.1, false), (e.2, true)], [(e.1, true)]])

private theorem vcMin2CNF_len_le_two (G : Graph) : ∀ c ∈ vcMin2CNF G, c.length ≤ 2 := by
  intro c hc
  simp only [vcMin2CNF, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl | rfl⟩ <;> simp

private theorem vcMin2CNF_vars_subset (G : Graph) :
    ∀ c ∈ vcMin2CNF G, ∀ l ∈ c, l.1 ∈ G.distinctVertices := by
  intro c hc l hl
  simp only [vcMin2CNF, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ⟨v, hv, rfl⟩ | ⟨e, he, _, _, rfl | rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rw [hl]; exact hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact Graph.mem_distinctVertices.mpr (mem_vcEdges_iff.mp he).2.2.1
    · exact Graph.mem_distinctVertices.mpr (mem_vcEdges_iff.mp he).2.2.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rw [hl]; exact Graph.mem_distinctVertices.mpr (mem_vcEdges_iff.mp he).2.2.1

private theorem countP_vcMin2CNF (G : Graph) (σ : ℕ → Bool) :
    (vcMin2CNF G).countP (Clause.eval σ) =
      (G.distinctVertices.countP fun v => !σ v) +
        (vcEdges G).length * (G.distinctVertices.length + 1) +
        ((vcEdges G).countP fun e => σ e.1 && σ e.2) * (G.distinctVertices.length + 1) := by
  unfold vcMin2CNF
  rw [List.countP_append, List.countP_map, List.countP_flatMap]
  have h1 : (G.distinctVertices.countP (Clause.eval σ ∘ fun v => [(v, false)])) =
      G.distinctVertices.countP fun v => !σ v := by
    refine List.countP_congr fun v _ => ?_
    cases h : σ v <;> simp [Clause.eval, Literal.eval, h]
  have hpair : ∀ e : ℕ × ℕ,
      ([[(e.1, false), (e.2, true)], [(e.1, true)]] : CNF ℕ).countP (Clause.eval σ) =
        1 + if σ e.1 && σ e.2 then 1 else 0 := by
    intro e
    cases h1 : σ e.1 <;> cases h2 : σ e.2 <;> simp [Clause.eval, Literal.eval, h1, h2]
  have hedge : ∀ e : ℕ × ℕ,
      (((List.range (G.distinctVertices.length + 1)).flatMap fun _ =>
        [[(e.1, false), (e.2, true)], [(e.1, true)]]).countP (Clause.eval σ)) =
        (G.distinctVertices.length + 1) +
          if σ e.1 && σ e.2 then G.distinctVertices.length + 1 else 0 := by
    intro e
    rw [List.countP_flatMap]
    have hmap : ((List.range (G.distinctVertices.length + 1)).map
        (List.countP (Clause.eval σ) ∘ fun _ =>
          ([[(e.1, false), (e.2, true)], [(e.1, true)]] : CNF ℕ))) =
        List.replicate (G.distinctVertices.length + 1)
          (1 + if σ e.1 && σ e.2 then 1 else 0) := by
      refine List.ext_getElem (by simp) fun j hj _ => ?_
      simp only [List.length_map, List.length_range] at hj
      simp only [List.getElem_map, Function.comp_apply, List.getElem_replicate, hpair]
    rw [hmap, List.sum_replicate, smul_eq_mul]
    split_ifs <;> ring
  have hsum : ∀ (E : List (ℕ × ℕ)) (c : ℕ),
      (E.map fun e => c + if σ e.1 && σ e.2 then c else 0).sum =
        E.length * c + (E.countP fun e => σ e.1 && σ e.2) * c := by
    intro E c
    induction E with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.countP_cons]
      rw [ih]
      cases σ e.1 && σ e.2 <;> simp <;> ring
  rw [h1]
  have h2 : ((vcEdges G).map (List.countP (Clause.eval σ) ∘ fun e =>
      (List.range (G.distinctVertices.length + 1)).flatMap fun _ =>
        [[(e.1, false), (e.2, true)], [(e.1, true)]])).sum =
      ((vcEdges G).map fun e =>
        (G.distinctVertices.length + 1) +
          if σ e.1 && σ e.2 then G.distinctVertices.length + 1 else 0).sum := by
    congr 1; exact List.map_congr_left fun e _ => hedge e
  rw [h2, hsum]
  omega

/-- Karp reduction from `VertexCoverᶜ` to `AdamMaxGenReachSizeTwoDAGPW2`. -/
@[expose]
def vcToAdamMaxGR2 (x : VertexCoverInstance) : MaxGenReachInstance :=
  if x.graph.distinctVertices.length < x.k then
    ⟨toAdamOnly (noInstGenReach 2 (by decide)), 0⟩
  else
    ⟨toAdamOnly (qbfExpandedGame 2 (x.graph.distinctVertices.map fun v => (false, v))
      (vcMin2CNF x.graph)), (vcEdges x.graph).length * (x.graph.distinctVertices.length + 1) +
        x.k + 1⟩

private theorem vcToAdamMaxGR2_props (x : VertexCoverInstance) :
    (vcToAdamMaxGR2 x).game.IsAdamOnly ∧
    (vcToAdamMaxGR2 x).game.IsDAGWithSinkLoops ∧
    (vcToAdamMaxGR2 x).game.simpleGraph.pathwidth ≤ 2 ∧
    (vcToAdamMaxGR2 x).game.AllTargetsCard 2 ∧
    ((vcToAdamMaxGR2 x).game.EvWinsMaxGenReach (vcToAdamMaxGR2 x).threshold ↔
      x ∈ VertexCoverᶜ) := by
  by_cases hkn : x.graph.distinctVertices.length < x.k
  · have hEq : vcToAdamMaxGR2 x = ⟨toAdamOnly (noInstGenReach 2 (by decide)), 0⟩ := by
      simp [vcToAdamMaxGR2, hkn]
    rw [hEq]
    refine ⟨toAdamOnly_isAdamOnly _,
      toAdamOnly_isDAGWithSinkLoops (noInstGenReach_isDAGWithSinkLoops 2 (by decide)),
      toAdamOnly_pathwidth_le (noInstGenReach_pathwidth_le_two 2 (by decide)),
      toAdamOnly_allTargetsCard (noInstGenReach_allTargetsCard 2 (by decide)), ?_⟩
    have hwin0 : (toAdamOnly (noInstGenReach 2 (by decide))).EvWinsMaxGenReach 0 :=
      ⟨(toAdamOnly (noInstGenReach 2 (by decide))).defaultEveStrategy, fun _ => Nat.zero_le _⟩
    have hnotVC : x ∉ VertexCover := by
      intro hvc
      have hk_le := (mem_VertexCover_iff_exists_card_le.mp hvc).1
      have hcard : x.graph.vertices.toFinset.card = x.graph.distinctVertices.length := by
        rw [← List.toFinset_card_of_nodup x.graph.nodup_distinctVertices]
        congr 1; ext v; simp [Graph.mem_distinctVertices]
      omega
    exact ⟨fun _ => hnotVC, fun _ => hwin0⟩
  · have hEq : vcToAdamMaxGR2 x =
        ⟨toAdamOnly (qbfExpandedGame 2 (x.graph.distinctVertices.map fun v => (false, v))
          (vcMin2CNF x.graph)),
          (vcEdges x.graph).length * (x.graph.distinctVertices.length + 1) + x.k + 1⟩ := by
      simp [vcToAdamMaxGR2, hkn]
    rw [hEq]
    have hclosed : ∀ c ∈ vcMin2CNF x.graph, ∀ l ∈ c,
        l.1 ∈ (x.graph.distinctVertices.map fun v => (false, v)).map Prod.snd := by
      intro c hc l hl
      rw [List.map_map]; simpa using vcMin2CNF_vars_subset x.graph c hc l hl
    refine ⟨toAdamOnly_isAdamOnly _,
      toAdamOnly_isDAGWithSinkLoops (qbfExpandedGame_isDAGWithSinkLoops 2 _ _),
      toAdamOnly_pathwidth_le (qbfExpandedGame_pathwidth_le_two 2 _ _),
      toAdamOnly_allTargetsCard (qbfExpandedGame_allTargetsCard 2 _ _), ?_⟩
    rw [evWinsMaxGenReach_toAdamOnly_iff _ (qbfExpandedGame_forall_unique_eve_succ 2 _ _),
      evWinsMaxGenReach_qbfExpandedGame_iff (by decide : 0 < 2) _ _
        (vcMin2CNF_len_le_two x.graph) hclosed,
      qbfGameEval_forall_vars]
    change (∀ τ : ℕ → Bool, (∀ v ∉ x.graph.distinctVertices, τ v = false) →
        (vcEdges x.graph).length * (x.graph.distinctVertices.length + 1) + x.k + 1 ≤
          (vcMin2CNF x.graph).countP (Clause.eval τ)) ↔ x ∉ VertexCover
    rw [← not_iff_not, not_not, not_forall]
    simp only [not_imp, not_le]
    rw [mem_VertexCover_iff_exists_card_le]
    have hcard : x.graph.vertices.toFinset.card = x.graph.distinctVertices.length := by
      rw [← List.toFinset_card_of_nodup x.graph.nodup_distinctVertices]
      congr 1; ext v; simp [Graph.mem_distinctVertices]
    have hle_kn : x.k ≤ x.graph.vertices.toFinset.card := by omega
    simp only [hle_kn, true_and]
    constructor
    · rintro ⟨τ, _, hlt⟩
      rw [countP_vcMin2CNF] at hlt
      have huncov0 : ((vcEdges x.graph).countP fun e => τ e.1 && τ e.2) = 0 := by
        by_contra hne
        have hpos : 1 ≤ (vcEdges x.graph).countP fun e => τ e.1 && τ e.2 := Nat.pos_of_ne_zero hne
        have h1 : (vcEdges x.graph).length * (x.graph.distinctVertices.length + 1) +
              (x.graph.distinctVertices.length + 1) ≤
            (vcEdges x.graph).length * (x.graph.distinctVertices.length + 1) +
              ((vcEdges x.graph).countP fun e => τ e.1 && τ e.2) *
                (x.graph.distinctVertices.length + 1) := by
          have := Nat.mul_le_mul_right (x.graph.distinctVertices.length + 1) hpos; omega
        omega
      let S : Finset ℕ := x.graph.distinctVertices.toFinset.filter fun v => τ v = false
      have hScard : S.card = x.graph.distinctVertices.countP fun v => !τ v := by
        rw [List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup (x.graph.nodup_distinctVertices.filter _)]
        congr 1; ext v; simp [S]
      refine ⟨S, fun v hv =>
          Graph.mem_distinctVertices.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hv).1),
        fun u hu v hv huv => ?_, by omega⟩
      have hcov_edge : ∀ e ∈ vcEdges x.graph, τ e.1 = false ∨ τ e.2 = false := by
        intro e he
        have hfalse := (List.countP_eq_zero.mp huncov0) e he
        cases h1 : τ e.1 <;> cases h2 : τ e.2
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · simp [h1, h2] at hfalse
      have hadj := Graph.toSimpleGraph_adj.mp huv
      rcases hadj with ⟨hne, hmem | hmem⟩
      · have he : (u, v) ∈ vcEdges x.graph := mem_vcEdges_iff.mpr ⟨hmem, hne, hu, hv⟩
        rcases hcov_edge (u, v) he with h | h
        · left; exact Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr hu), h⟩
        · right; exact Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr hv), h⟩
      · have he : (v, u) ∈ vcEdges x.graph := mem_vcEdges_iff.mpr ⟨hmem, hne.symm, hv, hu⟩
        rcases hcov_edge (v, u) he with h | h
        · right; exact Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr hv), h⟩
        · left; exact Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr hu), h⟩
    · rintro ⟨S, hSV, hS, hScard⟩
      let τ : ℕ → Bool := fun v => decide (v ∈ x.graph.distinctVertices ∧ v ∉ S)
      refine ⟨τ, fun v hv => by simp [τ, hv], ?_⟩
      rw [countP_vcMin2CNF]
      have huncov0 : ((vcEdges x.graph).countP fun e => τ e.1 && τ e.2) = 0 := by
        rw [List.countP_eq_zero]
        intro e he
        obtain ⟨hemem, hne, hu, hv⟩ := mem_vcEdges_iff.mp he
        have huv : x.graph.toSimpleGraph.Adj e.1 e.2 :=
          Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inl hemem⟩
        rcases hS e.1 hu e.2 hv huv with h | h <;> simp [τ, h]
      have hcnt : (x.graph.distinctVertices.countP fun v => !τ v) = S.card := by
        rw [List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup (x.graph.nodup_distinctVertices.filter _)]
        congr 1; ext v
        simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true', τ,
          decide_eq_false_iff_not, not_and, not_not]
        exact ⟨fun ⟨hv, h⟩ => h hv,
          fun hv => ⟨Graph.mem_distinctVertices.mpr (hSV v hv), fun _ => hv⟩⟩
      rw [huncov0, hcnt]; omega

private theorem computableInPolyTime_toAdamOnly :
    ComputableInPolyTime toAdamOnly encGame encGame := by
  have hN := computableInPolyTime_numVerts
  have hisEve : ComputableInPolyTime (fun G : GenReachGame => (toAdamOnly G).isEveBits)
      encGame encBits :=
    ((bitsReplicate false).comp hN).of_enc_eq fun G => by
      refine congrArg encBits ?_
      dsimp only [Function.comp_apply]
      refine List.ext_getElem (by rw [(toAdamOnly G).length_isEveBits]; simp [toAdamOnly])
        fun i hi _ => ?_
      rw [(toAdamOnly G).length_isEveBits] at hi
      have hget := (toAdamOnly G).getD_isEveBits ⟨i, hi⟩
      rw [List.getD_eq_getElem _ _ (by rw [(toAdamOnly G).length_isEveBits]; exact hi)] at hget
      rw [hget]
      simp [toAdamOnly]
  exact computableInPolyTime_toGame hN computableInPolyTime_startVal
    computableInPolyTime_numTargets computableInPolyTime_adjBits hisEve
    computableInPolyTime_targetBits

private theorem computableInPolyTime_vcEdges_local :
    ComputableInPolyTime vcEdges encGraph (encList (encPair encNat encNat)) := by
  refine filterWithInput (encGraph_edges_polyTime (id' (encIn := encGraph))) ?_
  have hG := fst encGraph (encPair encNat encNat)
  have he := snd encGraph (encPair encNat encNat)
  have hV := Graph.computableInPolyTime_distinctVertices.comp hG
  have he1 := (fst encNat encNat).comp he
  have he2 := (snd encNat encNat).comp he
  exact bool_and.comp
    ((bool_and.comp
      ((decide_not (decide_eq' (encB := encNat) he1 he2)).prod (decide_mem hV he1))).prod
      (decide_mem hV he2))

private def edgeGadgetClauses (e : ℕ × ℕ) : CNF ℕ :=
  [[(e.1, false), (e.2, true)], [(e.1, true)]]

private theorem computableInPolyTime_edgeGadgetClauses :
    ComputableInPolyTime edgeGadgetClauses (encPair encNat encNat) encCNF := by
  let encLit := encPair encNat encBool
  let encCl := encList encLit
  have he1 := fst encNat encNat
  have he2 := snd encNat encNat
  have hnilLit := const (encIn := encPair encNat encNat) (encOut := encCl) ([] : Clause ℕ)
  have hnilCl := const (encIn := encPair encNat encNat) (encOut := encCNF) ([] : CNF ℕ)
  have hc1 := (cons encLit).comp
    ((he1.prod (const false)).prod ((cons encLit).comp ((he2.prod (const true)).prod hnilLit)))
  have hc2 := (cons encLit).comp ((he1.prod (const true)).prod hnilLit)
  exact ((cons encCl).comp (hc1.prod ((cons encCl).comp (hc2.prod hnilCl)))).of_enc_eq fun _ =>
    congrArg encCNF rfl

private theorem computableInPolyTime_vcMin2CNF :
    ComputableInPolyTime vcMin2CNF encGraph encCNF := by
  have hV := Graph.computableInPolyTime_distinctVertices
  have hE := computableInPolyTime_vcEdges_local
  let encLit := encPair encNat encBool
  let encCl := encList encLit
  have hpart1 : ComputableInPolyTime
      (fun G : Graph => G.distinctVertices.map fun v => [(v, false)]) encGraph encCNF := by
    refine mapWithInput hV ?_
    have hv := snd encGraph encNat
    have hnilLit := const (encIn := encPair encGraph encNat) (encOut := encCl) ([] : Clause ℕ)
    exact ((cons encLit).comp ((hv.prod (const false)).prod hnilLit)).of_enc_eq fun _ =>
      congrArg encCl rfl
  have hpart2 : ComputableInPolyTime
      (fun G : Graph =>
        (vcEdges G).flatMap fun e =>
          (List.range (G.distinctVertices.length + 1)).flatMap fun _ =>
            edgeGadgetClauses e)
      encGraph encCNF := by
    refine flatMapWithInput hE ?_
    let encGE := encPair encGraph (encPair encNat encNat)
    have hG1 := fst encGraph (encPair encNat encNat)
    have he := snd encGraph (encPair encNat encNat)
    have hn1 := unary_add.comp (((length_list encNat).comp (hV.comp hG1)).prod (const 1))
    refine flatMapWithInput (range.comp hn1) ?_
    exact computableInPolyTime_edgeGadgetClauses.comp (he.comp (fst encGE encUnary))
  exact ((listAppend encCl).comp (hpart1.prod hpart2)).of_enc_eq fun _ => congrArg encCNF rfl

private theorem computableInPolyTime_vcToAdamMaxGR2 :
    ComputableInPolyTime vcToAdamMaxGR2 encVertexCoverInstance encMaxGenReach := by
  have hG := encVertexCoverInstance_graph_polyTime (id' (encIn := encVertexCoverInstance))
  have hk := encVertexCoverInstance_k_polyTime (id' (encIn := encVertexCoverInstance))
  have hV := Graph.computableInPolyTime_distinctVertices.comp hG
  have hE := computableInPolyTime_vcEdges_local.comp hG
  have hn := (length_list encNat).comp hV
  have hm := (length_list (encPair encNat encNat)).comp hE
  have hcond := binary_lt' (unary_to_binary.comp hn) hk
  have hqs : ComputableInPolyTime
      (fun x : VertexCoverInstance => x.graph.distinctVertices.map fun v => (false, v))
      encVertexCoverInstance (encList (encPair encBool encNat)) :=
    mapWithInput hV ((const false).prod (snd encVertexCoverInstance encNat))
  have hcnf := computableInPolyTime_vcMin2CNF.comp hG
  have hgame := computableInPolyTime_toAdamOnly.comp
    ((computableInPolyTime_qbfExpandedGame 2).comp (hqs.prod hcnf))
  have hthr := binary_add'
    (binary_add'
      (unary_to_binary.comp (unary_mul.comp (hm.prod (unary_add.comp (hn.prod (const 1)))))) hk)
    (const 1)
  have hmain := computableInPolyTime_maxGenReach_mk hgame hthr
  refine (ite hcond (const (encOut := encMaxGenReach)
    ⟨toAdamOnly (noInstGenReach 2 (by decide)), 0⟩) hmain).of_enc_eq fun x => ?_
  refine congrArg encMaxGenReach ?_
  dsimp only [Function.comp_apply, vcToAdamMaxGR2]
  by_cases h : x.graph.distinctVertices.length < x.k <;> simp [h]

/-- **Theorem 7(2) DAG + Pathwidth-2 Strengthening (`main.tex:687, 811`)**:
`AdamMaxGenReachSizeTwoDAGPW2` is `coNP`-hard. -/
theorem adamMaxGenReachSizeTwoDAGPW2_coNPHard :
    coNPHard encMaxGenReach AdamMaxGenReachSizeTwoDAGPW2 := by
  refine VertexCover_npHard.compl.trans
    ⟨vcToAdamMaxGR2, computableInPolyTime_vcToAdamMaxGR2, fun x => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := vcToAdamMaxGR2_props x
  simp only [AdamMaxGenReachSizeTwoDAGPW2, Set.mem_ofPred_eq, h1, h2, h3, h4, true_and, h5]

/-- **Theorem 7(2) (`thm:maxgrad`, `main.tex:687`)**: `AdamMaxGenReachSizeTwo` is `coNP`-hard. -/
theorem adamMaxGenReachSizeTwo_coNPHard : coNPHard encMaxGenReach AdamMaxGenReachSizeTwo := by
  refine VertexCover_npHard.compl.trans
    ⟨vcToAdamMaxGR2, computableInPolyTime_vcToAdamMaxGR2, fun x => ?_⟩
  obtain ⟨h1, _, _, h4, h5⟩ := vcToAdamMaxGR2_props x
  simp only [mem_AdamMaxGenReachSizeTwo_iff, h1, h4, true_and, h5]

/-- **Theorem 7(2) (`thm:maxgrad`, `main.tex:687`)**: `AdamMaxGenReach` is `coNP`-hard. -/
theorem adamMaxGenReach_coNPHard : coNPHard encMaxGenReach AdamMaxGenReach := by
  refine VertexCover_npHard.compl.trans
    ⟨vcToAdamMaxGR2, computableInPolyTime_vcToAdamMaxGR2, fun x => ?_⟩
  obtain ⟨h1, _, _, _, h5⟩ := vcToAdamMaxGR2_props x
  simp only [mem_AdamMaxGenReach_iff, h1, true_and, h5]

/-- **Theorem 7(2) (`thm:maxgrad`, `main.tex:687`)**: `AdamMaxGenReach` is `coNP`-complete. -/
theorem adamMaxGenReach_coNPComplete : coNPComplete encMaxGenReach AdamMaxGenReach :=
  ⟨adamMaxGenReach_mem_coNP, adamMaxGenReach_coNPHard⟩

/-- **Theorem 7(2) (`thm:maxgrad`, `main.tex:687`)**: `AdamMaxGenReachSizeTwo` is `coNP`-complete.
-/
theorem adamMaxGenReachSizeTwo_coNPComplete :
    coNPComplete encMaxGenReach AdamMaxGenReachSizeTwo :=
  ⟨adamMaxGenReachSizeTwo_mem_coNP, adamMaxGenReachSizeTwo_coNPHard⟩

/-! ### Joint Non-Vacuity Witnesses for Headline Decision Problems -/

/-- Non-degenerate joint witness showing `GenReachSizeThreeDAGPW2` is inhabited (on the QBF game
for `∃ x₀, x₀ ∨ x₀ ∨ x₀`, with target sets of exact size `3` and pathwidth `≤ 2`). -/
theorem genReachSizeThreeDAGPW2_nonempty :
    qbfExpandedGame 3 [(true, 0)] [[(0, true), (0, true), (0, true)]] ∈
      GenReachSizeThreeDAGPW2 := by
  refine ⟨qbfExpandedGame_isDAGWithSinkLoops 3 _ _, qbfExpandedGame_pathwidth_le_two 3 _ _,
    qbfExpandedGame_allTargetsCard 3 _ _, ?_⟩
  rw [evWinsGenReach_qbfExpandedGame_iff (by decide : 0 < 3) _ _ (by simp) (by simp)]
  exact ⟨true, by simp [qbfGameEval_nil, CNF.eval, Clause.eval, Literal.eval]⟩

/-- Non-degenerate joint witness showing `EveMaxGenReachSizeTwoDAGPW2` is inhabited (on the QBF
game for `∃ x₀, x₀ ∨ ¬x₀` with threshold `1`, target sets of exact size `2`, and pathwidth `≤ 2`).
-/
theorem eveMaxGenReachSizeTwoDAGPW2_nonempty :
    (⟨qbfExpandedGame 2 [(true, 0)] [[(0, true), (0, false)]], 1⟩ : MaxGenReachInstance) ∈
      EveMaxGenReachSizeTwoDAGPW2 := by
  have hqs : [(true, 0)] = [0].map (fun v => (true, v)) := rfl
  refine ⟨hqs ▸ qbfExpandedGame_isEveOnly 2 [0] [[(0, true), (0, false)]],
    qbfExpandedGame_isDAGWithSinkLoops 2 _ _, qbfExpandedGame_pathwidth_le_two 2 _ _,
    qbfExpandedGame_allTargetsCard 2 _ _, ?_⟩
  rw [evWinsMaxGenReach_qbfExpandedGame_iff (by decide : 0 < 2) _ _ (by simp) (by simp)]
  exact ⟨true, by simp [qbfGameEval_nil, Clause.eval, Literal.eval]⟩

/-- Non-degenerate joint witness showing `AdamMaxGenReachSizeTwoDAGPW2` is inhabited (on the
one-player Adam game for `∀ x₀, x₀ ∨ ¬x₀` with threshold `1`, target sets of exact size `2`, and
pathwidth `≤ 2`). -/
theorem adamMaxGenReachSizeTwoDAGPW2_nonempty :
    (⟨toAdamOnly (qbfExpandedGame 2 [(false, 0)] [[(0, true), (0, false)]]), 1⟩ :
      MaxGenReachInstance) ∈ AdamMaxGenReachSizeTwoDAGPW2 := by
  have hqs : [(false, 0)] = [0].map (fun v => (false, v)) := rfl
  refine ⟨toAdamOnly_isAdamOnly _,
    toAdamOnly_isDAGWithSinkLoops (qbfExpandedGame_isDAGWithSinkLoops 2 _ _),
    toAdamOnly_pathwidth_le (qbfExpandedGame_pathwidth_le_two 2 _ _),
    toAdamOnly_allTargetsCard (qbfExpandedGame_allTargetsCard 2 _ _), ?_⟩
  rw [evWinsMaxGenReach_toAdamOnly_iff _ (hqs ▸ qbfExpandedGame_forall_unique_eve_succ 2 [0] _),
    evWinsMaxGenReach_qbfExpandedGame_iff (by decide : 0 < 2) _ _ (by simp) (by simp)]
  intro b
  cases b <;> simp [qbfGameEval_nil, Clause.eval, Literal.eval]

end Papers.arxiv_2509_14091
