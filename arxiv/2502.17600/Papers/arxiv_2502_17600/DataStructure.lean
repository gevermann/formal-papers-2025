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

public import Papers.arxiv_2502_17600.DataStructureLayout

import Papers.arxiv_2502_17600.LowerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertical Slab Closest-Pair Data Structure (`arXiv:2502.17600`, Sections 1 & 4)

This module proves the main algorithmic results of Biniaz et al. (`arXiv:2502.17600`) on the
Real-RAM model (`Cslib.GenericRAM.Model`):

- **`theorem_main2`** (**Theorem `thm:main2`**, `main.tex:955-1053`): For any dimension `d ≥ 1`,
  constant `ε > 0`, general-position point set `S ⊆ ℝ^d` of size `n`, and parameter `1 ≤ m ≤ n`,
  there exists a Real-RAM data structure of static space `O_{d,ε}(n + f_d(n, m))` answering every
  vertical-slab closest-pair query `⟦H_a, H_b⟧` (`a < b`) in `O_{d,ε}(n^(1+ε) / m)` steps.
- **`theorem_main2_linear`** (**Theorem `thm-main2`**, `main.tex:324-330`): For any dimension
  `d ≥ 2` and constant `ε > 0`, setting `m = ⌊√n⌋` and applying **Theorem `thm-main1`** yields a
  linear-space `O_{d,ε}(n)` Real-RAM data structure answering every vertical-slab closest-pair
  query in `O_{d,ε}(n^(1/2 + ε))` steps.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Part 1: Main Theorem `thm:main2` (`main.tex:955-1053`) -/

/-- Helper executing the `iB < jB` branch (`B`-slab query + `A`/`C` slice closest pairs +
`A`/`C` cross-scans) of `verticalSlabCPCode`. -/
private theorem exec_dsQueryLargeBranch
    {d m n aBase offBase segEndsBase rrBase ssBase boxBase outBase stackBase
      iB jB loS hiS : ℕ}
    (hd : 0 < d) {ε : ℝ} {t13 : RData 40} {mem : ℕ → realRAM.Value}
    {S : Finset (Point d)} {pts : List (Point d)} {aArr : Fin (m + 1) → ℝ}
    {segs : List (Sym2 (Point d))} {segU segV : ℕ → ℕ} {a b : ℝ}
    (hgp : InGeneralPosition hd S) (hpts_len : pts.length = n) (hpts_nd : pts.Nodup)
    (hpts_mem : ∀ p, p ∈ pts ↔ p ∈ S)
    (hpts_sort : pts.Pairwise fun p q ↦ firstCoord hd p < firstCoord hd q)
    (hsegs_mem : ∀ e, e ∈ segs ↔ e ∈ slabClosestPairsWith hd S m aArr)
    (hsegUV : ∀ idx (hidx : idx < segs.length),
      ∃ (hu : segU idx < pts.length) (hv : segV idx < pts.length),
        segU idx ≠ segV idx ∧ segs[idx]'hidx = s(pts[segU idx]'hu, pts[segV idx]'hv))
    (hk_le_sq : segs.length ≤ n * n)
    (hij : iB < jB) (hjB_le : jB ≤ m)
    (hSlice : loS ≤ (iB * n) / m ∧ (iB * n) / m ≤ (jB * n) / m ∧
      (jB * n) / m ≤ hiS ∧ hiS ≤ n)
    (hloS_lt : loS + 1 < hiS)
    (hA_size : (iB * n) / m - loS ≤ n / m + 1)
    (hC_size : hiS - (jB * n) / m ≤ n / m + 1)
    (hSlabSlice : ∀ q (hq : q < pts.length),
      (a ≤ firstCoord hd (pts[q]'hq) ∧ firstCoord hd (pts[q]'hq) ≤ b) ↔ loS ≤ q ∧ q < hiS)
    (hB_eq : ∀ q (hq : q < pts.length),
      pts[q]'hq ∈ slabPoints hd S (aArr ⟨iB, by omega⟩) (aArr ⟨jB, by omega⟩) ↔
        (iB * n) / m ≤ q ∧ q < (jB * n) / m)
    (ht13Mem : t13.mem = mem)
    (ht13Val : ∀ r' : Fin 40,
      r' ∈ ([0, 1, 3, 4, 5, 6, 7, 8, 9] : List (Fin 40)) →
      t13.regs r' =
        if r' = 0 then .inr a else if r' = 1 then .inr b
        else if r' = 3 then .inl 0 else if r' = 4 then .inl rrBase
        else if r' = 5 then .inl boxBase else if r' = 6 then .inl outBase
        else if r' = 7 then .inl stackBase else if r' = 8 then .inl loS
        else .inl hiS)
    (ht13I : t13.regs 18 = .inl iB) (ht13J : t13.regs 19 = .inl jB)
    (ht13U : t13.regs 12 = .inl loS) (ht13V : t13.regs 13 = .inl (loS + 1))
    (ht13BSq : t13.regs 14 =
      .inr (dist (pts[loS]'(by omega)) (pts[loS + 1]'(by omega)) ^ 2))
    (hPtsMem : PtsAt mem 0 pts)
    (hAMem : ∀ t (ht : t < m + 1), mem (aBase + t) = .inr (aArr ⟨t, ht⟩))
    (hOffMem : ∀ t < m + 1, mem (offBase + t) = .inl ((t * n) / m))
    (hSegEndMem : ∀ idx < segs.length,
      mem (segEndsBase + 2 * idx) = .inl (segU idx) ∧
      mem (segEndsBase + 2 * idx + 1) = .inl (segV idx))
    (hSS : SSLayoutAt hd mem ssBase segs)
    (hRRMem : RRLayoutAt mem rrBase ssBase pts (ε / 2))
    (hDisj1 : 0 + d * pts.length ≤ boxBase) (hDisj2 : ssBase ≤ boxBase)
    (hDisj3 : boxBase + 2 * d ≤ outBase) (hDisj4 : outBase + pts.length + 1 ≤ stackBase) :
    let h := rrHeight d (ε / 2)
    let Q1 := qStepBound d n h (packConst d)
    let Q3 := qStepBound d n h (3 * packConst d)
    ∃ (yMid : RData 40) (uF vF : ℕ) (huF : loS ≤ uF ∧ uF < hiS) (hvF : loS ≤ vF ∧ vF < hiS),
      RExecWithin 40
        (.seq (dsQueryBCode d aBase offBase segEndsBase ssBase)
        (.seq (sliceClosestPairCode d 3 4 5 6 7 8 10 12 13 14
                 15 16 17 18 19 20 21 22 23 24 25
                 26 27 28 29 30 31 32 33 34 35 36 37 38 39)
        (.seq (sliceClosestPairCode d 3 4 5 6 7 11 9 12 13 14
                 15 16 17 18 19 20 21 22 23 24 25
                 26 27 28 29 30 31 32 33 34 35 36 37 38 39)
        (.seq (crossScanCode true d 3 4 5 6 7 8 10 1 12 13 14
                 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33)
              (crossScanCode false d 3 4 5 6 7 11 9 0 12 13 14
                 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33)))))
        t13 yMid
        (2 * ((Nat.log 2 (2 * (n / m) + 2) + 1) * (2 * (2 * (n / m) + 2) * (Q1 + 30) + 10)) +
          2 * ((n / m + 1) * Q3 + 5) + 105 * Nat.log 2 (2 * (n * n) + 1) + 10 * d + 239) ∧
      yMid.regs 12 = .inl uF ∧
      yMid.regs 13 = .inl vF ∧
      uF ≠ vF ∧
      (∀ i j, loS ≤ i → (hi : i < hiS) → loS ≤ j → (hj : j < hiS) → i ≠ j →
        dist (pts[uF]'(by omega)) (pts[vF]'(by omega)) ^ 2 ≤
          dist (pts[i]'(by omega)) (pts[j]'(by omega)) ^ 2) := by
  have ⟨hloS_le_hiA, hhiA_le_loC, hloC_le_hiS, hhiS_le⟩ := hSlice
  set hiA := (iB * n) / m
  set loC := (jB * n) / m
  set h := rrHeight d (ε / 2)
  set Q1 := qStepBound d n h (packConst d)
  set Q3 := qStepBound d n h (3 * packConst d)
  obtain ⟨v0, uB, vB, ⟨huB1, huB2⟩, ⟨hvB1, hvB2⟩, eQB, hv0Mem, hv0Keep, hv0HiA, hv0LoC, huvB,
    hv0U, hv0V, hv0BSq, hSepB⟩ :=
    exec_dsQueryBCode hd hgp hpts_len hpts_nd hpts_mem hsegs_mem hsegUV
      hij hjB_le ⟨hloS_le_hiA, hhiA_le_loC, hloC_le_hiS, hhiS_le⟩ hB_eq
      ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (by omega)
      ht13I ht13J ht13U ht13V ht13BSq
      (by rw [ht13Mem]; exact hPtsMem) (by rw [ht13Mem]; exact hAMem)
      (by rw [ht13Mem]; exact hOffMem) (by rw [ht13Mem]; exact hSegEndMem)
      (by rw [ht13Mem]; exact hSS)
  have hv0MemEq : v0.mem = mem := hv0Mem.trans ht13Mem
  have hv0Val : ∀ r' : Fin 40,
      r' ∈ ([0, 1, 3, 4, 5, 6, 7, 8, 9] : List (Fin 40)) →
      v0.regs r' =
        if r' = 0 then .inr a else if r' = 1 then .inr b
        else if r' = 3 then .inl 0 else if r' = 4 then .inl rrBase
        else if r' = 5 then .inl boxBase else if r' = 6 then .inl outBase
        else if r' = 7 then .inl stackBase else if r' = 8 then .inl loS
        else .inl hiS := fun r' hr' ↦ (hv0Keep r' hr').trans (ht13Val r' hr')
  obtain ⟨v1, uA, vA, ⟨huA1, huA2⟩, ⟨hvA1, hvA2⟩, eSliceA, hv1Fr, hv1Mem, huvA,
    hv1U, hv1V, hv1BSq, hbleA, hSepA⟩ :=
    exec_sliceClosestPairCode hd (r := 40)
      (rPtsBase := 3) (rRRBase := 4) (rBoxBase := 5) (rOutBase := 6) (rStackBase := 7)
      (rL := 8) (rR := 10) (rUBest := 12) (rVBest := 13) (rBestSq := 14)
      (rLen := 15) (rStep := 16) (rBlkL := 17) (rMid := 18) (rXLoFix := 19)
      (rBound := 20) (rPIdx := 21) (rXLo := 22) (rXHi := 23) (rRad := 24) (rOutLen := 25)
      (rS0 := 26) (rS1 := 27) (rS2 := 28) (rS3 := 29) (rS4 := 30) (rS5 := 31)
      (rS6 := 32) (rS7 := 33) (rS8 := 34) (rS9 := 35) (rS10 := 36) (rS11 := 37)
      (rS12 := 38) (rS13 := 39) (by decide) hpts_sort
      le_rfl hloS_le_hiA (by omega) (by omega) ⟨huB1, huB2⟩ ⟨hvB1, hvB2⟩ huvB
      (hv0Val 3 (by decide)) (hv0Val 4 (by decide)) (hv0Val 5 (by decide))
      (hv0Val 6 (by decide)) (hv0Val 7 (by decide)) (hv0Val 8 (by decide))
      hv0HiA hv0U hv0V hv0BSq
      (by rw [hv0MemEq]; exact hPtsMem) (by rw [hv0MemEq]; exact hRRMem)
      hDisj1 hDisj2 hDisj3 hDisj4
  have hv1MemEq : ∀ addr < boxBase, v1.mem addr = mem addr := fun addr haddr ↦ by
    rw [hv1Mem addr haddr, hv0MemEq]
  have hRRv1 : RRLayoutAt v1.mem rrBase ssBase pts (ε / 2) := by
    rcases hRRMem with ⟨h3, ⟨hnil, h0⟩ |
      ⟨hne, rIdx, nb, ab, fl, rT, h1, h2, h2', hnl, hal, hfl, hm, hwf, hp⟩⟩
    · exact ⟨h3, Or.inl ⟨hnil, (hv1MemEq rrBase (by omega)).trans h0⟩⟩
    · refine ⟨h3, Or.inr ⟨hne, rIdx, nb, ab, fl, rT,
        (hv1MemEq rrBase (by omega)).trans h1, (hv1MemEq (rrBase + 1) (by omega)).trans h2,
        (hv1MemEq (rrBase + 2) (by omega)).trans h2', hnl, hal,
        hfl.agree hnl hal (fun addr haddr ↦ hv1MemEq addr (by omega)), hm, hwf, hp⟩⟩
  obtain ⟨v2, uC, vC, ⟨huC1, huC2⟩, ⟨hvC1, hvC2⟩, eSliceC, hv2Fr, hv2Mem, huvC,
    hv2U, hv2V, hv2BSq, hbleC, hSepC⟩ :=
    exec_sliceClosestPairCode hd (r := 40)
      (rPtsBase := 3) (rRRBase := 4) (rBoxBase := 5) (rOutBase := 6) (rStackBase := 7)
      (rL := 11) (rR := 9) (rUBest := 12) (rVBest := 13) (rBestSq := 14)
      (rLen := 15) (rStep := 16) (rBlkL := 17) (rMid := 18) (rXLoFix := 19)
      (rBound := 20) (rPIdx := 21) (rXLo := 22) (rXHi := 23) (rRad := 24) (rOutLen := 25)
      (rS0 := 26) (rS1 := 27) (rS2 := 28) (rS3 := 29) (rS4 := 30) (rS5 := 31)
      (rS6 := 32) (rS7 := 33) (rS8 := 34) (rS9 := 35) (rS10 := 36) (rS11 := 37)
      (rS12 := 38) (rS13 := 39) (by decide) hpts_sort
      (by omega) hloC_le_hiS le_rfl (by omega) ⟨huA1, huA2⟩ ⟨hvA1, hvA2⟩ huvA
      ((hv1Fr 3 (by decide)).trans (hv0Val 3 (by decide)))
      ((hv1Fr 4 (by decide)).trans (hv0Val 4 (by decide)))
      ((hv1Fr 5 (by decide)).trans (hv0Val 5 (by decide)))
      ((hv1Fr 6 (by decide)).trans (hv0Val 6 (by decide)))
      ((hv1Fr 7 (by decide)).trans (hv0Val 7 (by decide)))
      ((hv1Fr 11 (by decide)).trans hv0LoC)
      ((hv1Fr 9 (by decide)).trans (hv0Val 9 (by decide)))
      hv1U hv1V hv1BSq
      (hPtsMem.agree fun addr _ haddr ↦ hv1MemEq addr (by omega)) hRRv1
      hDisj1 hDisj2 hDisj3 hDisj4
  have hv2MemEq : ∀ addr < boxBase, v2.mem addr = mem addr := fun addr haddr ↦
    (hv2Mem addr haddr).trans (hv1MemEq addr haddr)
  have hRRv2 : RRLayoutAt v2.mem rrBase ssBase pts (ε / 2) := by
    rcases hRRMem with ⟨h3, ⟨hnil, h0⟩ |
      ⟨hne, rIdx, nb, ab, fl, rT, h1, h2, h2', hnl, hal, hfl, hm, hwf, hp⟩⟩
    · exact ⟨h3, Or.inl ⟨hnil, (hv2MemEq rrBase (by omega)).trans h0⟩⟩
    · refine ⟨h3, Or.inr ⟨hne, rIdx, nb, ab, fl, rT,
        (hv2MemEq rrBase (by omega)).trans h1, (hv2MemEq (rrBase + 1) (by omega)).trans h2,
        (hv2MemEq (rrBase + 2) (by omega)).trans h2', hnl, hal,
        hfl.agree hnl hal (fun addr haddr ↦ hv2MemEq addr (by omega)), hm, hwf, hp⟩⟩
  have hSepA2 : ∀ i' j', loS ≤ i' → (hi : i' < hiA) → loS ≤ j' → (hj : j' < hiA) → i' ≠ j' →
      dist (pts[uC]'(by omega)) (pts[vC]'(by omega)) ^ 2 ≤
        dist (pts[i']'(by omega)) (pts[j']'(by omega)) ^ 2 :=
    fun i' j' h1 h2 h3 h4 h5 ↦ le_trans hbleC (hSepA i' j' h1 h2 h3 h4 h5)
  have hSepB2 : ∀ i' j', hiA ≤ i' → (hi : i' < loC) → hiA ≤ j' → (hj : j' < loC) → i' ≠ j' →
      dist (pts[uC]'(by omega)) (pts[vC]'(by omega)) ^ 2 ≤
        dist (pts[i']'(by omega)) (pts[j']'(by omega)) ^ 2 :=
    fun i' j' h1 h2 h3 h4 h5 ↦ le_trans hbleC (le_trans hbleA (hSepB i' j' h1 h2 h3 h4 h5))
  obtain ⟨v3, uX1, vX1, ⟨huX1_1, huX1_2⟩, ⟨hvX1_1, hvX1_2⟩, eCrossA, hv3Fr, hv3Mem, huvX1,
    hv3U, hv3V, hv3BSq, hbleX1, hCrossA⟩ :=
    exec_crossScanCode hd true (r := 40)
      (rPtsBase := 3) (rRRBase := 4) (rBoxBase := 5) (rOutBase := 6) (rStackBase := 7)
      (rL := 8) (rR := 10) (rBound := 1) (rUBest := 12) (rVBest := 13) (rBestSq := 14)
      (rPIdx := 15) (rXLo := 16) (rXHi := 17) (rRad := 18) (rOutLen := 19)
      (rS0 := 20) (rS1 := 21) (rS2 := 22) (rS3 := 23) (rS4 := 24) (rS5 := 25)
      (rS6 := 26) (rS7 := 27) (rS8 := 28) (rS9 := 29) (rS10 := 30) (rS11 := 31)
      (rS12 := 32) (rS13 := 33) (by decide) hpts_sort
      ⟨hloS_le_hiA, hhiA_le_loC, hloC_le_hiS, by omega⟩
      ⟨le_rfl, hloS_le_hiA, by omega⟩ rfl hSlabSlice
      ⟨huC1, huC2⟩ ⟨hvC1, hvC2⟩ huvC hSepA2 hSepB2 hSepC
      ((hv2Fr 3 (by decide)).trans ((hv1Fr 3 (by decide)).trans (hv0Val 3 (by decide))))
      ((hv2Fr 4 (by decide)).trans ((hv1Fr 4 (by decide)).trans (hv0Val 4 (by decide))))
      ((hv2Fr 5 (by decide)).trans ((hv1Fr 5 (by decide)).trans (hv0Val 5 (by decide))))
      ((hv2Fr 6 (by decide)).trans ((hv1Fr 6 (by decide)).trans (hv0Val 6 (by decide))))
      ((hv2Fr 7 (by decide)).trans ((hv1Fr 7 (by decide)).trans (hv0Val 7 (by decide))))
      ((hv2Fr 8 (by decide)).trans ((hv1Fr 8 (by decide)).trans (hv0Val 8 (by decide))))
      ((hv2Fr 10 (by decide)).trans ((hv1Fr 10 (by decide)).trans hv0HiA))
      ((hv2Fr 1 (by decide)).trans ((hv1Fr 1 (by decide)).trans (hv0Val 1 (by decide))))
      hv2U hv2V hv2BSq
      (hPtsMem.agree fun addr _ haddr ↦ hv2MemEq addr (by omega)) hRRv2
      hDisj1 hDisj2 hDisj3 hDisj4
  have hv3MemEq : ∀ addr < boxBase, v3.mem addr = mem addr := fun addr haddr ↦
    (hv3Mem addr haddr).trans (hv2MemEq addr haddr)
  have hRRv3 : RRLayoutAt v3.mem rrBase ssBase pts (ε / 2) := by
    rcases hRRMem with ⟨h3, ⟨hnil, h0⟩ |
      ⟨hne, rIdx, nb, ab, fl, rT, h1, h2, h2', hnl, hal, hfl, hm, hwf, hp⟩⟩
    · exact ⟨h3, Or.inl ⟨hnil, (hv3MemEq rrBase (by omega)).trans h0⟩⟩
    · refine ⟨h3, Or.inr ⟨hne, rIdx, nb, ab, fl, rT,
        (hv3MemEq rrBase (by omega)).trans h1, (hv3MemEq (rrBase + 1) (by omega)).trans h2,
        (hv3MemEq (rrBase + 2) (by omega)).trans h2', hnl, hal,
        hfl.agree hnl hal (fun addr haddr ↦ hv3MemEq addr (by omega)), hm, hwf, hp⟩⟩
  obtain ⟨v4, uX2, vX2, ⟨huX2_1, huX2_2⟩, ⟨hvX2_1, hvX2_2⟩, eCrossC, _, _, huvX2,
    hv4U, hv4V, _, hbleX2, hCrossC⟩ :=
    exec_crossScanCode hd false (r := 40)
      (rPtsBase := 3) (rRRBase := 4) (rBoxBase := 5) (rOutBase := 6) (rStackBase := 7)
      (rL := 11) (rR := 9) (rBound := 0) (rUBest := 12) (rVBest := 13) (rBestSq := 14)
      (rPIdx := 15) (rXLo := 16) (rXHi := 17) (rRad := 18) (rOutLen := 19)
      (rS0 := 20) (rS1 := 21) (rS2 := 22) (rS3 := 23) (rS4 := 24) (rS5 := 25)
      (rS6 := 26) (rS7 := 27) (rS8 := 28) (rS9 := 29) (rS10 := 30) (rS11 := 31)
      (rS12 := 32) (rS13 := 33) (by decide) hpts_sort
      ⟨hloS_le_hiA, hhiA_le_loC, hloC_le_hiS, by omega⟩
      ⟨by omega, hloC_le_hiS, le_rfl⟩ rfl hSlabSlice
      ⟨huX1_1, huX1_2⟩ ⟨hvX1_1, hvX1_2⟩ huvX1
      (fun i' j' h1 h2 h3 h4 h5 ↦ le_trans hbleX1 (hSepA2 i' j' h1 h2 h3 h4 h5))
      (fun i' j' h1 h2 h3 h4 h5 ↦ le_trans hbleX1 (hSepB2 i' j' h1 h2 h3 h4 h5))
      (fun i' j' h1 h2 h3 h4 h5 ↦ le_trans hbleX1 (hSepC i' j' h1 h2 h3 h4 h5))
      ((hv3Fr 3 (by decide)).trans ((hv2Fr 3 (by decide)).trans
        ((hv1Fr 3 (by decide)).trans (hv0Val 3 (by decide)))))
      ((hv3Fr 4 (by decide)).trans ((hv2Fr 4 (by decide)).trans
        ((hv1Fr 4 (by decide)).trans (hv0Val 4 (by decide)))))
      ((hv3Fr 5 (by decide)).trans ((hv2Fr 5 (by decide)).trans
        ((hv1Fr 5 (by decide)).trans (hv0Val 5 (by decide)))))
      ((hv3Fr 6 (by decide)).trans ((hv2Fr 6 (by decide)).trans
        ((hv1Fr 6 (by decide)).trans (hv0Val 6 (by decide)))))
      ((hv3Fr 7 (by decide)).trans ((hv2Fr 7 (by decide)).trans
        ((hv1Fr 7 (by decide)).trans (hv0Val 7 (by decide)))))
      ((hv3Fr 11 (by decide)).trans ((hv2Fr 11 (by decide)).trans
        ((hv1Fr 11 (by decide)).trans hv0LoC)))
      ((hv3Fr 9 (by decide)).trans ((hv2Fr 9 (by decide)).trans
        ((hv1Fr 9 (by decide)).trans (hv0Val 9 (by decide)))))
      ((hv3Fr 0 (by decide)).trans ((hv2Fr 0 (by decide)).trans
        ((hv1Fr 0 (by decide)).trans (hv0Val 0 (by decide)))))
      hv3U hv3V hv3BSq
      (hPtsMem.agree fun addr _ haddr ↦ hv3MemEq addr (by omega)) hRRv3
      hDisj1 hDisj2 hDisj3 hDisj4
  have hstep_mono :
      (Nat.log 2 (hiA - loS) + 1) * (2 * (hiA - loS) * (Q1 + 30) + 10) +
      (Nat.log 2 (hiS - loC) + 1) * (2 * (hiS - loC) * (Q1 + 30) + 10) ≤
      2 * ((Nat.log 2 (2 * (n / m) + 2) + 1) *
        (2 * (2 * (n / m) + 2) * (Q1 + 30) + 10)) := by
    have h1 : Nat.log 2 (hiA - loS) ≤ Nat.log 2 (2 * (n / m) + 2) :=
      Nat.log_mono_right (by omega)
    have h2 : Nat.log 2 (hiS - loC) ≤ Nat.log 2 (2 * (n / m) + 2) :=
      Nat.log_mono_right (by omega)
    have h3 : 2 * (hiA - loS) * (Q1 + 30) ≤ 2 * (2 * (n / m) + 2) * (Q1 + 30) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : 2 * (hiS - loC) * (Q1 + 30) ≤ 2 * (2 * (n / m) + 2) * (Q1 + 30) :=
      Nat.mul_le_mul_right _ (by omega)
    have h5 := Nat.mul_le_mul (Nat.add_le_add_right h1 1) (Nat.add_le_add_right h3 10)
    have h6 := Nat.mul_le_mul (Nat.add_le_add_right h2 1) (Nat.add_le_add_right h4 10)
    omega
  have hcross_mono :
      (hiA - loS) * Q3 + (hiS - loC) * Q3 ≤ 2 * ((n / m + 1) * Q3) := by
    have h1 := Nat.mul_le_mul_right Q3 hA_size
    have h2 := Nat.mul_le_mul_right Q3 hC_size
    omega
  have hlog_k : Nat.log 2 (2 * segs.length + 1) ≤ Nat.log 2 (2 * (n * n) + 1) :=
    Nat.log_mono_right (by omega)
  refine ⟨v4, uX2, vX2, ⟨huX2_1, huX2_2⟩, ⟨hvX2_1, hvX2_2⟩,
    (eQB.seq (eSliceA.seq (eSliceC.seq (eCrossA.seq eCrossC)))).mono (by
      have : pts.length = n := hpts_len
      dsimp only [Q1, Q3, h] at hstep_mono hcross_mono ⊢
      rw [this] at *
      linarith),
    hv4U, hv4V, huvX2, fun i' j' hi1 hi2 hj1 hj2 hij' ↦ ?_⟩
  by_cases hiA' : i' < hiA
  · by_cases hjA' : j' < hiA
    · exact le_trans hbleX2 (le_trans hbleX1 (hSepA2 i' j' hi1 hiA' hj1 hjA' hij'))
    · exact le_trans hbleX2 (hCrossA i' j' hi1 hiA' hj1 hj2 (by simp; omega))
  · by_cases hiB' : i' < loC
    · by_cases hjA' : j' < hiA
      · rw [dist_comm (pts[i']'(by omega)) (pts[j']'(by omega))]
        exact le_trans hbleX2 (hCrossA j' i' hj1 hjA' hi1 hi2 (by simp; omega))
      · by_cases hjB' : j' < loC
        · exact le_trans hbleX2
            (le_trans hbleX1 (hSepB2 i' j' (by omega) hiB' (by omega) hjB' hij'))
        · rw [dist_comm (pts[i']'(by omega)) (pts[j']'(by omega))]
          exact hCrossC j' i' (by omega) hj2 hi1 hi2 (by simp; omega)
    · by_cases hjC' : loC ≤ j'
      · exact le_trans hbleX2 (le_trans hbleX1 (hSepC i' j' (by omega) hi2 hjC' hj2 hij'))
      · exact hCrossC i' j' (by omega) hi2 hj1 hj2 (by simp; omega)

/-- Build the static Real-RAM memory layout for Theorem `thm:main2`: sorted point array,
`x₁`-coordinate array, balanced slab-boundary array `aArr`, block offsets, precomputed slab
closest-pair segments, range-reporting tree, and shortest-segment structure. -/
private theorem build_dsLayout {d m : ℕ} (hd : 0 < d) {ε : ℝ}
    (S : Finset (Point d)) (hgp : InGeneralPosition hd S) (hm1 : 1 ≤ m) (hmn : m ≤ S.card) :
    let h := rrHeight d (ε / 2)
    let C_space := d + 686 + 10 * (h + 2) ^ d
    let n := S.card
    ∃ (mem : ℕ → realRAM.Value) (pts : List (Point d)) (aArr : Fin (m + 1) → ℝ)
      (segs : List (Sym2 (Point d))) (segU segV : ℕ → ℕ)
      (x1Base aBase offBase segEndsBase rrBase ssBase ansBase boxBase outBase stackBase : ℕ),
      pts = sortedPoints hd S ∧
      pts.length = n ∧
      (pts.Pairwise fun p q ↦ firstCoord hd p < firstCoord hd q) ∧
      pts.Nodup ∧
      (∀ p, p ∈ pts ↔ p ∈ S) ∧
      IsSlabPartition hd S m aArr ∧
      (∀ e, e ∈ segs ↔ e ∈ slabClosestPairsWith hd S m aArr) ∧
      (∀ idx (hidx : idx < segs.length),
        ∃ (hu : segU idx < pts.length) (hv : segV idx < pts.length),
          segU idx ≠ segV idx ∧ segs[idx]'hidx = s(pts[segU idx]'hu, pts[segV idx]'hv)) ∧
      segs.length ≤ n * n ∧
      0 + d * n ≤ boxBase ∧ ssBase ≤ boxBase ∧ boxBase + 2 * d ≤ outBase ∧
      outBase + n + 1 ≤ stackBase ∧ ansBase + 2 ≤ boxBase ∧
      PtsAt mem 0 pts ∧
      (∀ i (hi : i < pts.length), mem (x1Base + i) = .inr (firstCoord hd (pts[i]'hi))) ∧
      (∀ t (ht : t < m + 1), mem (aBase + t) = .inr (aArr ⟨t, ht⟩)) ∧
      (∀ t < m + 1, mem (offBase + t) = .inl ((t * n) / m)) ∧
      (∀ idx < segs.length,
        mem (segEndsBase + 2 * idx) = .inl (segU idx) ∧
        mem (segEndsBase + 2 * idx + 1) = .inl (segV idx)) ∧
      RRLayoutAt mem rrBase ssBase pts (ε / 2) ∧
      SSLayoutAt hd mem ssBase segs ∧
      MemSupported mem (C_space * (n + maxClosestPairs d hd n m) + 20) := by
  classical
  let h := rrHeight d (ε / 2)
  let C_space := d + 686 + 10 * (h + 2) ^ d
  set n := S.card
  let pts := sortedPoints hd S
  have hpts_len : pts.length = n := sortedPoints_length hd hgp.1
  have hpts_sort : pts.Pairwise fun p q ↦ firstCoord hd p < firstCoord hd q :=
    sortedPoints_pairwise_lt hd
  have hpts_nd : pts.Nodup := nodup_of_pairwise_firstCoord_lt hpts_sort
  have hpts_mem : ∀ p, p ∈ pts ↔ p ∈ S := fun _ ↦ mem_sortedPoints hd hgp.1
  obtain ⟨aArr, ha⟩ := exists_isSlabPartition hd hgp.1 hm1
  set Lset := slabClosestPairs hd S m
  have hL_eq : Lset = slabClosestPairsWith hd S m aArr :=
    slabClosestPairs_eq_with hd hgp.1 hm1 ha
  have hL_le_f : Lset.card ≤ maxClosestPairs d hd n m :=
    card_slabClosestPairs_le_maxClosestPairs hd rfl hgp
  let leSeg : Sym2 (Point d) → Sym2 (Point d) → Bool := fun e₁ e₂ ↦ decide (segLen e₁ ≤ segLen e₂)
  let segs := Lset.toList.mergeSort leSeg
  have hsegs_perm : segs.Perm Lset.toList := List.mergeSort_perm Lset.toList leSeg
  have hsegs_len : segs.length = Lset.card := by rw [hsegs_perm.length_eq, Finset.length_toList]
  have hsegs_mem : ∀ e, e ∈ segs ↔ e ∈ slabClosestPairsWith hd S m aArr := fun e ↦ by
    rw [hsegs_perm.mem_iff, Finset.mem_toList, hL_eq]
  have hsegs_sorted : segs.Pairwise fun e₁ e₂ ↦ segLen e₁ ≤ segLen e₂ := by
    have hpw : segs.Pairwise (fun e₁ e₂ ↦ leSeg e₁ e₂ = true) :=
      List.pairwise_mergeSort (le := leSeg)
        (fun _ _ _ h1 h2 ↦ decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
        (fun e₁ e₂ ↦ by
          rcases le_total (segLen e₁) (segLen e₂) with hle | hle
          · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true hle))
          · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true hle)))
        Lset.toList
    exact hpw.imp fun hle ↦ of_decide_eq_true hle
  have hseg_ends : ∀ idx (hidx : idx < segs.length),
      ∃ (u v : ℕ) (hu : u < pts.length) (hv : v < pts.length),
        u ≠ v ∧ segs[idx]'hidx = s(pts[u]'hu, pts[v]'hv) := by
    intro idx hidx
    have heL : segs[idx]'hidx ∈ slabClosestPairsWith hd S m aArr :=
      (hsegs_mem _).mp (List.getElem_mem hidx)
    rcases (mem_slabClosestPairsWith hd).mp heL with ⟨i, j, _, hcp⟩
    rcases (slabClosestPair_eq_some_iff hd).mp hcp with ⟨p, hp, q, hq, hpq, heq, _⟩
    have hpS : p ∈ S := slabPoints_subset hd S (aArr i) (aArr j) hp
    have hqS : q ∈ S := slabPoints_subset hd S (aArr i) (aArr j) hq
    rcases List.getElem_of_mem ((hpts_mem p).mpr hpS) with ⟨u, hu, rfl⟩
    rcases List.getElem_of_mem ((hpts_mem q).mpr hqS) with ⟨v, hv, rfl⟩
    exact ⟨u, v, hu, hv, fun h ↦ hpq (by subst h; rfl), heq⟩
  let segU (idx : ℕ) : ℕ := if hidx : idx < segs.length then (hseg_ends idx hidx).choose else 0
  let segV (idx : ℕ) : ℕ :=
    if hidx : idx < segs.length then (hseg_ends idx hidx).choose_spec.choose else 0
  have hsegUV_spec : ∀ idx (hidx : idx < segs.length),
      ∃ (hu : segU idx < pts.length) (hv : segV idx < pts.length),
        segU idx ≠ segV idx ∧ segs[idx]'hidx = s(pts[segU idx]'hu, pts[segV idx]'hv) := by
    intro idx hidx
    dsimp only [segU, segV]; rw [dite_eq_left hidx, dite_eq_left hidx]
    exact (hseg_ends idx hidx).choose_spec.choose_spec
  set k := segs.length
  have hk_le_sq : k ≤ n * n := by
    have h1 : k ≤ (m + 1).choose 2 := by
      rw [hsegs_len]; exact card_slabClosestPairs_le_choose hd S m
    have h2 : (m + 1).choose 2 ≤ m * m := by
      rw [Nat.choose_two_right]; simp only [Nat.add_sub_cancel]
      have hle : (m + 1) * m ≤ 2 * (m * m) := by nlinarith
      have := Nat.div_le_div_right (c := 2) hle
      rwa [Nat.mul_div_right _ (by norm_num)] at this
    nlinarith
  let x1Base := d * n
  let aBase := x1Base + n
  let offBase := aBase + (m + 1)
  let segEndsBase := offBase + (m + 1)
  let rrBase := segEndsBase + 2 * k
  let mem₀ : ℕ → realRAM.Value := fun addr ↦
    if hpt : addr < x1Base then
      let pi := addr / d
      let ci := addr % d
      if hpi : pi < pts.length then .inr ((pts[pi]'hpi) ⟨ci, Nat.mod_lt addr hd⟩) else rZero
    else if hx1 : x1Base ≤ addr ∧ addr < aBase then
      .inr (firstCoord hd (pts[addr - x1Base]'(by omega)))
    else if ha' : aBase ≤ addr ∧ addr < offBase then
      .inr (aArr ⟨addr - aBase, by omega⟩)
    else if ho : offBase ≤ addr ∧ addr < segEndsBase then
      .inl (((addr - offBase) * n) / m)
    else if hse : segEndsBase ≤ addr ∧ addr < rrBase then
      let idx := (addr - segEndsBase) / 2
      if (addr - segEndsBase) % 2 = 0 then .inl (segU idx) else .inl (segV idx)
    else rZero
  obtain ⟨mem₁, rrSize, hrr_le, hmem₁_out, hRR₁⟩ :=
    exists_rrLayout hd pts (ε / 2) rrBase mem₀
  let ssBase := rrBase + rrSize
  obtain ⟨mem, ssSize, hss_le, hmem_out, hSS⟩ :=
    exists_ssLayout hd segs hsegs_sorted ssBase mem₁
  let ansBase := ssBase + ssSize
  let boxBase := ansBase + 2
  let outBase := boxBase + 2 * d
  let stackBase := outBase + n + 1
  have hmem_low : ∀ addr < rrBase, mem addr = mem₀ addr := fun addr haddr ↦ by
    rw [hmem_out addr (Or.inl (by omega)), hmem₁_out addr (Or.inl haddr)]
  have hPtsMem : PtsAt mem 0 pts := fun i hi c ↦ by
    have hlt : 0 + d * i + c.val < x1Base := by
      have : d * (i + 1) ≤ d * n := Nat.mul_le_mul_left d (by omega)
      have := c.isLt; dsimp [x1Base]; nlinarith
    rw [hmem_low _ (by omega)]
    dsimp only [mem₀]; rw [dite_eq_left hlt]
    have hdiv : (0 + d * i + c.val) / d = i := by
      rw [zero_add, add_comm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt c.isLt, zero_add]
    have hmod : (0 + d * i + c.val) % d = c.val := by
      rw [zero_add, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]
    simp only [hdiv, hmod, dite_eq_left hi, Fin.eta]
  have hX1Mem : ∀ i (hi : i < pts.length),
      mem (x1Base + i) = .inr (firstCoord hd (pts[i]'hi)) := by
    intro i hi
    rw [hmem_low _ (by omega)]
    dsimp only [mem₀]
    rw [dite_eq_right (by omega), dite_eq_left ⟨by omega, by omega⟩]
    simp
  have hAMem : ∀ t (ht : t < m + 1), mem (aBase + t) = .inr (aArr ⟨t, ht⟩) := by
    intro t ht
    rw [hmem_low _ (by omega)]
    dsimp only [mem₀]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left ⟨by omega, by omega⟩]
    simp
  have hOffMem : ∀ t < m + 1, mem (offBase + t) = .inl ((t * n) / m) := by
    intro t ht
    rw [hmem_low _ (by omega)]
    dsimp only [mem₀]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_left ⟨by omega, by omega⟩]
    simp
  have hSegEndMem : ∀ idx < k,
      mem (segEndsBase + 2 * idx) = .inl (segU idx) ∧
      mem (segEndsBase + 2 * idx + 1) = .inl (segV idx) := by
    intro idx hidx
    constructor
    · rw [hmem_low _ (by omega)]
      dsimp only [mem₀]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_left ⟨by omega, by omega⟩]
      have h1 : segEndsBase + 2 * idx - segEndsBase = 2 * idx := by omega
      have h2 : 2 * idx / 2 = idx := by omega
      have h3 : 2 * idx % 2 = 0 := by omega
      simp [h1, h2, h3]
    · rw [hmem_low _ (by omega)]
      dsimp only [mem₀]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_left ⟨by omega, by omega⟩]
      have h1 : segEndsBase + 2 * idx + 1 - segEndsBase = 2 * idx + 1 := by omega
      have h2 : (2 * idx + 1) / 2 = idx := by omega
      have h3 : (2 * idx + 1) % 2 = 1 := by omega
      simp [h1, h2, h3]
  have hRRMem : RRLayoutAt mem rrBase ssBase pts (ε / 2) := by
    have hag : ∀ addr < ssBase, mem addr = mem₁ addr := fun addr haddr ↦
      hmem_out addr (Or.inl haddr)
    rcases hRR₁ with ⟨h3, ⟨hnil, h0⟩ |
      ⟨hne, rIdx, nb, ab, fl, rT, h1, h2, h2', hnl, hal, hfl, hm, hwf, hp⟩⟩
    · exact ⟨h3, Or.inl ⟨hnil, (hag rrBase (by omega)).trans h0⟩⟩
    · refine ⟨h3, Or.inr ⟨hne, rIdx, nb, ab, fl, rT,
        (hag rrBase (by omega)).trans h1, (hag (rrBase + 1) (by omega)).trans h2,
        (hag (rrBase + 2) (by omega)).trans h2', hnl, hal,
        hfl.agree hnl hal hag, hm, hwf, hp⟩⟩
  have hSupp : MemSupported mem (C_space * (n + maxClosestPairs d hd n m) + 20) := by
    intro addr haddr
    have hans_le : ansBase ≤ C_space * (n + maxClosestPairs d hd n m) + 20 := by
      have hrr_le' : rrSize ≤ 10 * (h + 2) ^ d * n + 3 := by simpa [h, hpts_len] using hrr_le
      have hk_le : k ≤ maxClosestPairs d hd n m := by rw [hsegs_len]; exact hL_le_f
      have h1 : d * n + n + (m + 1) + (m + 1) + 10 * (h + 2) ^ d * n ≤
          (d + 3 + 10 * (h + 2) ^ d) * n + 2 := by nlinarith
      have h2 : (d + 3 + 10 * (h + 2) ^ d) * n ≤ C_space * n :=
        Nat.mul_le_mul_right n (by dsimp [C_space]; omega)
      have h3 : 682 * k ≤ C_space * maxClosestPairs d hd n m := by
        calc 682 * k ≤ 682 * maxClosestPairs d hd n m := Nat.mul_le_mul_left 682 hk_le
          _ ≤ C_space * maxClosestPairs d hd n m :=
              Nat.mul_le_mul_right _ (by dsimp [C_space]; omega)
      dsimp only [ansBase, ssBase, rrBase, segEndsBase, offBase, aBase, x1Base]
      nlinarith
    have haddr' : ansBase ≤ addr := le_trans hans_le haddr
    have hout : addr < ssBase ∨ ssBase + ssSize ≤ addr :=
      Or.inr (by dsimp [ansBase] at haddr'; omega)
    rw [hmem_out addr hout,
      hmem₁_out addr (Or.inr (by dsimp [ansBase, ssBase] at haddr'; omega))]
    dsimp only [mem₀]
    have hge : rrBase ≤ addr := by dsimp [ansBase, ssBase] at haddr'; omega
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega)]
  exact ⟨mem, pts, aArr, segs, segU, segV,
    x1Base, aBase, offBase, segEndsBase, rrBase, ssBase, ansBase, boxBase, outBase, stackBase,
    rfl, hpts_len, hpts_sort, hpts_nd, hpts_mem, ha, hsegs_mem, hsegUV_spec, hk_le_sq,
    by omega, by omega, by omega, by omega, by omega,
    hPtsMem, hX1Mem, hAMem, hOffMem, hSegEndMem, hRRMem, hSS, hSupp⟩

/-- **Theorem `thm:main2`** (`main.tex:955-1053`):
Let `d ≥ 1`, `ε > 0`, `S ⊆ ℝ^d` be a set of `n` points in general position, and `1 ≤ m ≤ n`.
There exists a Real-RAM data structure of static size `O_{d,ε}(n + f_d(n, m))` (`MemSupported`)
and a fixed 40-register Real-RAM program `prog` such that for any `a < b`, `prog` halts in
`O_{d,ε}(n^(1+ε) / m)` steps and reports `0` if `|⟦H_a, H_b⟧ ∩ S| ≤ 1`, or `1` with the indices
`(u, v)` of the unique closest pair `CP(S, H_a, H_b)` written at `mem[ansBase..ansBase+2)`. -/
theorem theorem_main2 {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C_space C_time : ℕ),
      ∀ (S : Finset (Point d)) (m : ℕ),
        InGeneralPosition hd S → 1 ≤ m → m ≤ S.card →
        ∃ (prog : Cslib.GenericRAM.Program realRAM 40)
          (mem : ℕ → realRAM.Value)
          (pts : List (Point d))
          (ansBase : ℕ),
          pts.length = S.card ∧
          pts.Nodup ∧
          (∀ p, p ∈ pts ↔ p ∈ S) ∧
          MemSupported mem (C_space * (S.card + maxClosestPairs d hd S.card m) + 20) ∧
          ∀ (a b : ℝ), a < b →
            let regs : Fin 40 → realRAM.Value := fun i ↦
              if i = 0 then .inr a else if i = 1 then .inr b else rZero
            ∃ (sf : Cslib.GenericRAM.State realRAM 40) (n' flag : ℕ),
              ((n' + 1 : ℕ) : ℝ) ≤
                (C_time : ℝ) * ((S.card : ℝ) ^ (1 + ε) / (m : ℝ)) ∧
              Cslib.GenericRAM.Runs () prog ⟨0, ⟨regs, mem⟩⟩ sf n' ∧
              Cslib.GenericRAM.step () prog sf = .halt (.inl flag) ∧
              Cslib.GenericRAM.Executes () prog ⟨0, ⟨regs, mem⟩⟩ (.inl flag) (n' + 1) ∧
              ((flag = 0 ∧ slabClosestPair hd S a b = none) ∨
               (flag = 1 ∧ ∃ (u v : ℕ) (hu : u < pts.length) (hv : v < pts.length),
                 sf.data.mem ansBase = .inl u ∧
                 sf.data.mem (ansBase + 1) = .inl v ∧
                 slabClosestPair hd S a b = some s(pts[u]'hu, pts[v]'hv))) := by
  classical
  let h := rrHeight d (ε / 2)
  let Lc := Nat.ceil (1 / ((ε / 2) * Real.log 2)) + 2
  let Q1c := 280 * (6 * h) ^ d + (10 * d + 94) * packConst d + 28 * d + 120
  let Q3c := 280 * (6 * h) ^ d + (10 * d + 94) * (3 * packConst d) + 28 * d + 120
  let C_space := d + 686 + 10 * (h + 2) ^ d
  let C_time := 32 * Lc * Q1c + 8 * Q3c + 400 * Lc + 20 * d + 600
  refine ⟨C_space, C_time, fun S m hgp hm1 hmn ↦ ?_⟩
  set n := S.card
  obtain ⟨mem, pts, aArr, segs, segU, segV,
    x1Base, aBase, offBase, segEndsBase, rrBase, ssBase, ansBase, boxBase, outBase, stackBase,
    hpts_eq, hpts_len, hpts_sort, hpts_nd, hpts_mem, ha, hsegs_mem, hsegUV_spec, hk_le_sq,
    hBox1, hBox2, hBox3, hBox4, hBox5,
    hPtsMem, hX1Mem, hAMem, hOffMem, hSegEndMem, hRRMem, hSS, hSupp⟩ :=
    build_dsLayout hd (ε := ε) S hgp hm1 hmn
  let code := verticalSlabCPCode d n m x1Base aBase offBase segEndsBase rrBase ssBase
    ansBase boxBase outBase stackBase
  refine ⟨compileRCode code 2, mem, pts, ansBase, hpts_len, hpts_nd, hpts_mem, hSupp,
    fun a b hab ↦ ?_⟩
  let regs : Fin 40 → realRAM.Value := fun i ↦
    if i = 0 then .inr a else if i = 1 then .inr b else rZero
  let x0 : RData 40 := ⟨regs, mem⟩
  let s1 := x0.set 3 (.inl 0)
  let s2 := s1.set 4 (.inl rrBase)
  let s3 := s2.set 5 (.inl boxBase)
  let s4 := s3.set 6 (.inl outBase)
  let s5 := s4.set 7 (.inl stackBase)
  let s6 := s5.set 15 (.inl x1Base)
  let s7 := s6.set 16 (.inl n)
  have e1 : RExecWithin 40 (rConstNat 3 0) x0 s1 1 := exec_rConstNat 3 0 x0
  have e2 : RExecWithin 40 (rConstNat 4 rrBase) s1 s2 1 := exec_rConstNat 4 rrBase s1
  have e3 : RExecWithin 40 (rConstNat 5 boxBase) s2 s3 1 := exec_rConstNat 5 boxBase s2
  have e4 : RExecWithin 40 (rConstNat 6 outBase) s3 s4 1 := exec_rConstNat 6 outBase s3
  have e5 : RExecWithin 40 (rConstNat 7 stackBase) s4 s5 1 := exec_rConstNat 7 stackBase s4
  have e6 : RExecWithin 40 (rConstNat 15 x1Base) s5 s6 1 := exec_rConstNat 15 x1Base s5
  have e7 : RExecWithin 40 (rConstNat 16 n) s6 s7 1 := exec_rConstNat 16 n s6
  let x1Fn : ℕ → ℝ := fun i ↦ if hi : i < pts.length then firstCoord hd (pts[i]'hi) else 0
  have hx1Mono : ∀ i j, i < j → j < n → x1Fn i ≤ x1Fn j := fun i j hij hjn ↦ by
    dsimp [x1Fn]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    exact le_of_lt (List.pairwise_iff_getElem.mp hpts_sort i j (by omega) (by omega) hij)
  have hx1At : ∀ i < n, s7.mem (x1Base + i) = .inr (x1Fn i) := fun i hi ↦ by
    dsimp [s7, s6, s5, s4, s3, s2, s1, x0, x1Fn]; rw [dite_eq_left (by omega)]
    exact hX1Mem i (by omega)
  obtain ⟨s8, loS, e8, hs8Mem, hs8Fr, hs8Lo, hloS_le, hloS_left, hloS_right⟩ :=
    exec_binSearchCode (strict := false) (r := 40)
      (rBase := 15) (rLen := 16) (rKey := 0) (rLo := 8) (rHi := 20) (rMid := 21) (rVal := 22)
      (rOne := 23) (by decide)
      (x := s7) (base := x1Base) (len := n) (key := a) (arr := x1Fn)
      (by dsimp [s7]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
      (rdata_set_regs_self _ _ _)
      (by simp [s7, s6, s5, s4, s3, s2, s1, x0, regs]) hx1At hx1Mono
  obtain ⟨s9, hiS, e9, hs9Mem, hs9Fr, hs9Hi, hhiS_le, hhiS_left, hhiS_right⟩ :=
    exec_binSearchCode (strict := true) (r := 40)
      (rBase := 15) (rLen := 16) (rKey := 1) (rLo := 9) (rHi := 20) (rMid := 21) (rVal := 22)
      (rOne := 23) (by decide)
      (x := s8) (base := x1Base) (len := n) (key := b) (arr := x1Fn)
      (by rw [hs8Fr 15 (by decide)]; dsimp [s7]
          rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
      (by rw [hs8Fr 16 (by decide)]; exact rdata_set_regs_self _ _ _)
      (by rw [hs8Fr 1 (by decide)]; simp [s7, s6, s5, s4, s3, s2, s1, x0, regs])
      (by rw [hs8Mem]; exact hx1At) hx1Mono
  have hs9MemEq : s9.mem = mem := hs9Mem.trans hs8Mem
  have hloS_le_hiS : loS ≤ hiS := by
    by_contra hgt
    have h1 := hloS_left hiS (by omega)
    have h2 := hhiS_right hiS le_rfl (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    linarith
  have hSlabSlice : ∀ q (hq : q < pts.length),
      (a ≤ firstCoord hd (pts[q]'hq) ∧ firstCoord hd (pts[q]'hq) ≤ b) ↔ loS ≤ q ∧ q < hiS := by
    intro q hq
    have hqn : q < n := by omega
    have hx1q : x1Fn q = firstCoord hd (pts[q]'hq) := by dsimp [x1Fn]; rw [dite_eq_left hq]
    constructor
    · rintro ⟨haq, hqb⟩
      constructor
      · by_contra hlt
        have := hloS_left q (by omega)
        simp only [Bool.false_eq_true, ↓reduceIte] at this; linarith
      · by_contra hge
        have := hhiS_right q (by omega) hqn
        simp only [↓reduceIte] at this; linarith
    · rintro ⟨hq1, hq2⟩
      have h1 := hloS_right q hq1 hqn
      have h2 := hhiS_left q hq2
      simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
      rw [hx1q] at h1 h2
      exact ⟨h1, h2⟩
  have hSlabCard : (slabPoints hd S a b).card = hiS - loS := by
    have hbij : (slabPoints hd S a b).card = (Finset.Ico loS hiS).card := by
      refine Finset.card_bij (fun p hp ↦
        (List.getElem_of_mem ((hpts_mem p).mpr (slabPoints_subset hd S a b hp))).choose) ?_ ?_ ?_
      · intro p hp
        have hch := (List.getElem_of_mem
          ((hpts_mem p).mpr (slabPoints_subset hd S a b hp))).choose_spec
        rcases (mem_slabPoints hd).mp hp with ⟨_, h1, h2⟩
        rw [← hch.2] at h1 h2
        exact Finset.mem_Ico.mpr ((hSlabSlice _ hch.1).mp ⟨h1, h2⟩)
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (List.getElem_of_mem
          ((hpts_mem p₁).mpr (slabPoints_subset hd S a b hp₁))).choose_spec
        have h2 := (List.getElem_of_mem
          ((hpts_mem p₂).mpr (slabPoints_subset hd S a b hp₂))).choose_spec
        rw [← h1.2, ← h2.2]; congr 1
      · intro q hq
        rw [Finset.mem_Ico] at hq
        have hqL : q < pts.length := by omega
        have hpM : pts[q]'hqL ∈ slabPoints hd S a b :=
          (mem_slabPoints hd).mpr ⟨(hpts_mem _).mp (List.getElem_mem hqL),
            (hSlabSlice q hqL).mpr hq⟩
        refine ⟨pts[q]'hqL, hpM, ?_⟩
        have hch := (List.getElem_of_mem ((hpts_mem (pts[q]'hqL)).mpr
          (slabPoints_subset hd S a b hpM))).choose_spec
        exact Fin.mk.inj (List.nodup_iff_injective_getElem.mp hpts_nd
          (a₁ := ⟨_, hch.1⟩) (a₂ := ⟨q, hqL⟩) hch.2)
    rw [hbij, Nat.card_Ico]
  have hs9Lo : s9.regs 8 = .inl loS := (hs9Fr 8 (by decide)).trans hs8Lo
  let s10 := s9.set 15 (.inl (hiS - loS))
  let s11 := s10.set 16 (.inl 2)
  have e10 : RExecWithin 40 (rNatSub 15 9 8) s9 s10 1 := exec_rNatSub hs9Hi hs9Lo
  have e11 : RExecWithin 40 (rConstNat 16 2) s10 s11 1 := exec_rConstNat 16 2 s10
  have hs11Diff : s11.regs 15 = .inl (hiS - loS) := by
    dsimp [s11]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
  set Q1 := qStepBound d n h (packConst d)
  set Q3 := qStepBound d n h (3 * packConst d)
  set totalBudget :=
    2 * ((Nat.log 2 (2 * (n / m) + 2) + 1) * (2 * (2 * (n / m) + 2) * (Q1 + 30) + 10)) +
      2 * ((n / m + 1) * Q3 + 5) + 105 * Nat.log 2 (2 * (n * n) + 1) +
      40 * (Nat.log 2 (n + 2) + 1) + 20 * d + 300
  have hBudgetR : ((totalBudget : ℕ) : ℝ) ≤ (C_time : ℝ) * ((n : ℝ) ^ (1 + ε) / (m : ℝ)) :=
    query_time_bound_le hd hε hm1 hmn
  have hlog_n1 : Nat.log 2 (n + 1) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
  have mkHead : ∀ {tail y T}, RExecWithin 40 tail s11 y T →
      RExecWithin 40
        (.seq (rConstNat 3 0) (.seq (rConstNat 4 rrBase) (.seq (rConstNat 5 boxBase)
        (.seq (rConstNat 6 outBase) (.seq (rConstNat 7 stackBase) (.seq (rConstNat 15 x1Base)
        (.seq (rConstNat 16 n) (.seq (binSearchCode false 15 16 0 8 20 21 22 23)
        (.seq (binSearchCode true 15 16 1 9 20 21 22 23) (.seq (rNatSub 15 9 8)
        (.seq (rConstNat 16 2) tail))))))))))) x0 y
        (20 * (Nat.log 2 (n + 2) + 1) + 19 + T) := fun htail ↦
    (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq
      (e11.seq htail))))))))))).mono (by linarith)
  by_cases hsmall : hiS - loS < 2
  · have hH : (realRAMIS 40).Holds (tNatLt 15 16) s11 :=
      (holds_tNatLt hs11Diff (rdata_set_regs_self _ _ _)).mpr hsmall
    let s12 := s11.set 2 (.inl 0)
    have e12 : RExecWithin 40 (rConstNat 2 0) s11 s12 1 := exec_rConstNat 2 0 s11
    have hex : RExecWithin 40 code x0 s12 (totalBudget - 1) :=
      (mkHead (Cslib.Program.ExecWithin.branch_pos hH e12)).mono (by dsimp [totalBudget]; omega)
    obtain ⟨n', hn', hruns, hhalt, hexec⟩ := hex.toGenericRAM_state 2
    have hret : s12.regs 2 = .inl 0 := rdata_set_regs_self _ _ _
    rw [hret] at hhalt hexec
    have hn'R : ((n' + 1 : ℕ) : ℝ) ≤ (totalBudget : ℝ) := by
      exact_mod_cast (by omega : n' + 1 ≤ totalBudget)
    have hnone : slabClosestPair hd S a b = none := by
      cases hcp : slabClosestPair hd S a b with
      | none => rfl
      | some e =>
        rcases (slabClosestPair_eq_some_iff hd).mp hcp with ⟨p, hp, q, hq, hpq, _, _⟩
        have h2 : 2 ≤ (slabPoints hd S a b).card := Finset.one_lt_card.mpr ⟨p, hp, q, hq, hpq⟩
        omega
    refine ⟨⟨code.size, s12⟩, n', 0, le_trans hn'R hBudgetR, hruns, hhalt, hexec,
      Or.inl ⟨rfl, hnone⟩⟩
  · have hNH : ¬ (realRAMIS 40).Holds (tNatLt 15 16) s11 := by
      rw [holds_tNatLt hs11Diff (rdata_set_regs_self _ _ _)]; exact hsmall
    have hs11Reg : ∀ r' : Fin 40,
        r' ∈ ([0, 1, 3, 4, 5, 6, 7, 8, 9] : List (Fin 40)) →
        s11.regs r' =
          if r' = 0 then .inr a else if r' = 1 then .inr b
          else if r' = 3 then .inl 0 else if r' = 4 then .inl rrBase
          else if r' = 5 then .inl boxBase else if r' = 6 then .inl outBase
          else if r' = 7 then .inl stackBase else if r' = 8 then .inl loS
          else .inl hiS := by
      intro r' hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp [s11, s10]; rw [rdata_set_regs_of_ne _ (by decide),
          rdata_set_regs_of_ne _ (by decide), hs9Fr 0 (by decide), hs8Fr 0 (by decide)]
        simp [s7, s6, s5, s4, s3, s2, s1, x0, regs]
      · dsimp [s11, s10]; rw [rdata_set_regs_of_ne _ (by decide),
          rdata_set_regs_of_ne _ (by decide), hs9Fr 1 (by decide), hs8Fr 1 (by decide)]
        simp [s7, s6, s5, s4, s3, s2, s1, x0, regs]
      · dsimp [s11, s10]; rw [rdata_set_regs_of_ne _ (by decide),
          rdata_set_regs_of_ne _ (by decide), hs9Fr 3 (by decide), hs8Fr 3 (by decide)]
        simp [s7, s6, s5, s4, s3, s2, s1]
      · dsimp [s11, s10]; rw [rdata_set_regs_of_ne _ (by decide),
          rdata_set_regs_of_ne _ (by decide), hs9Fr 4 (by decide), hs8Fr 4 (by decide)]
        simp [s7, s6, s5, s4, s3, s2]
      · dsimp [s11, s10]; rw [rdata_set_regs_of_ne _ (by decide),
          rdata_set_regs_of_ne _ (by decide), hs9Fr 5 (by decide), hs8Fr 5 (by decide)]
        simp [s7, s6, s5, s4, s3]
      · dsimp [s11, s10]; rw [rdata_set_regs_of_ne _ (by decide),
          rdata_set_regs_of_ne _ (by decide), hs9Fr 6 (by decide), hs8Fr 6 (by decide)]
        simp [s7, s6, s5, s4]
      · dsimp [s11, s10]; rw [rdata_set_regs_of_ne _ (by decide),
          rdata_set_regs_of_ne _ (by decide), hs9Fr 7 (by decide), hs8Fr 7 (by decide)]
        simp [s7, s6, s5]
      · dsimp [s11, s10]; rw [rdata_set_regs_of_ne _ (by decide),
          rdata_set_regs_of_ne _ (by decide), hs9Lo]
      · dsimp [s11, s10]; rw [rdata_set_regs_of_ne _ (by decide),
          rdata_set_regs_of_ne _ (by decide), hs9Hi]
    have hs11Mem : s11.mem = mem := hs9MemEq
    clear_value s1 s2 s3 s4 s5 s6 s7 s10 s11
    let t1 := s11.set 12 (.inl loS)
    let t2 := t1.set 15 (.inl 1)
    let t3 := t2.set 13 (.inl (loS + 1))
    let t4 := t3.set 15 (.inl d)
    let t5 := t4.set 20 (.inl (d * loS))
    let t6 := t5.set 21 (.inl (d * (loS + 1)))
    have et1 : RExecWithin 40 (rCopy 12 8) s11 t1 1 := by
      simpa [t1, hs11Reg 8 (by decide)] using exec_rCopy (r := 40) 12 8 s11
    have et2 : RExecWithin 40 (rConstNat 15 1) t1 t2 1 := exec_rConstNat 15 1 t1
    have et3 : RExecWithin 40 (rNatAdd 13 8 15) t2 t3 1 :=
      exec_rNatAdd (by dsimp [t2, t1]; rw [rdata_set_regs_of_ne _ (by decide),
        rdata_set_regs_of_ne _ (by decide)]; exact hs11Reg 8 (by decide))
        (rdata_set_regs_self _ _ _)
    have et4 : RExecWithin 40 (rConstNat 15 d) t3 t4 1 := exec_rConstNat 15 d t3
    have et5 : RExecWithin 40 (rNatMul 20 15 12) t4 t5 1 :=
      exec_rNatMul (rdata_set_regs_self _ _ _)
        (by dsimp [t4, t3, t2]; rw [rdata_set_regs_of_ne _ (by decide),
          rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
          rdata_set_regs_self])
    have et6 : RExecWithin 40 (rNatMul 21 15 13) t5 t6 1 :=
      exec_rNatMul (by dsimp [t5]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
        (by dsimp [t5, t4]; rw [rdata_set_regs_of_ne _ (by decide),
          rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
    have ht6Mem : t6.mem = mem := hs11Mem
    have hloS_lt : loS < pts.length := by omega
    have hloS1_lt : loS + 1 < pts.length := by omega
    obtain ⟨t7, et7, ht7Mem, ht7Fr, ht7BSq⟩ :=
      exec_sqDistCode d (r := 40)
        (rP := 20) (rQ := 21) (rAcc := 14) (rIdx := 22) (rLim := 23)
        (rOne := 24) (rA := 25) (rB := 26) (rT := 27) (by decide)
        (x := t6) (addrP := d * loS) (addrQ := d * (loS + 1))
        (p := pts[loS]'hloS_lt) (q := pts[loS + 1]'hloS1_lt)
        (by dsimp [t6]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
        (rdata_set_regs_self _ _ _)
        (fun c ↦ by rw [ht6Mem]; simpa [Nat.mul_comm] using hPtsMem loS hloS_lt c)
        (fun c ↦ by rw [ht6Mem]; simpa [Nat.mul_comm] using hPtsMem (loS + 1) hloS1_lt c)
    let t8 := t7.set 15 (.inl aBase)
    let t9 := t8.set 16 (.inl (m + 1))
    have et8 : RExecWithin 40 (rConstNat 15 aBase) t7 t8 1 := exec_rConstNat 15 aBase t7
    have et9 : RExecWithin 40 (rConstNat 16 (m + 1)) t8 t9 1 := exec_rConstNat 16 (m + 1) t8
    let aFn : ℕ → ℝ := fun idx ↦ if hidx : idx < m + 1 then aArr ⟨idx, hidx⟩ else 0
    have haMono : ∀ u v, u < v → v < m + 1 → aFn u ≤ aFn v := fun u v huv hv ↦ by
      dsimp [aFn]; rw [dite_eq_left (by omega), dite_eq_left hv]
      exact le_of_lt (ha.1 (show (⟨u, by omega⟩ : Fin (m + 1)) < ⟨v, hv⟩ from huv))
    have haAt : ∀ idx < m + 1, t9.mem (aBase + idx) = .inr (aFn idx) := fun idx hidx ↦ by
      dsimp [t9, t8, aFn]; rw [ht7Mem, ht6Mem, dite_eq_left hidx]; exact hAMem idx hidx
    have ht7Keep : ∀ r' : Fin 40,
        r' ∈ ([0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 13] : List (Fin 40)) →
        t7.regs r' =
          if r' = 12 then .inl loS else if r' = 13 then .inl (loS + 1) else s11.regs r' := by
      intro r' hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · rw [ht7Fr _ (by decide)]
          dsimp [t6, t5, t4, t3, t2, t1]
          repeat (first | rw [rdata_set_regs_self] | rw [rdata_set_regs_of_ne _ (by decide)])
    obtain ⟨t10, iB, et10, ht10Mem, ht10Fr, ht10I, hiB_le, hiB_left, hiB_right⟩ :=
      exec_binSearchCode (strict := false) (r := 40)
        (rBase := 15) (rLen := 16) (rKey := 0) (rLo := 18) (rHi := 20) (rMid := 21) (rVal := 22)
        (rOne := 23) (by decide)
        (x := t9) (base := aBase) (len := m + 1) (key := a) (arr := aFn)
        (by dsimp [t9]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
        (rdata_set_regs_self _ _ _)
        (by dsimp [t9, t8]; rw [rdata_set_regs_of_ne _ (by decide),
          rdata_set_regs_of_ne _ (by decide), ht7Keep 0 (by decide)]; exact hs11Reg 0 (by decide))
        haAt haMono
    obtain ⟨t11, jPlus, et11, ht11Mem, ht11Fr, ht11Jp, hjP_le, hjP_left, hjP_right⟩ :=
      exec_binSearchCode (strict := true) (r := 40)
        (rBase := 15) (rLen := 16) (rKey := 1) (rLo := 19) (rHi := 20) (rMid := 21) (rVal := 22)
        (rOne := 23) (by decide)
        (x := t10) (base := aBase) (len := m + 1) (key := b) (arr := aFn)
        (by rw [ht10Fr 15 (by decide)]; dsimp [t9]
            rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
        (by rw [ht10Fr 16 (by decide)]; exact rdata_set_regs_self _ _ _)
        (by rw [ht10Fr 1 (by decide)]; dsimp [t9, t8]
            rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
              ht7Keep 1 (by decide)]; exact hs11Reg 1 (by decide))
        (by rw [ht10Mem]; exact haAt) haMono
    let t12 := t11.set 15 (.inl 1)
    let t13 := t12.set 19 (.inl (jPlus - 1))
    have et12 : RExecWithin 40 (rConstNat 15 1) t11 t12 1 := exec_rConstNat 15 1 t11
    have et13 : RExecWithin 40 (rNatSub 19 19 15) t12 t13 1 :=
      exec_rNatSub (by dsimp [t12]; rw [rdata_set_regs_of_ne _ (by decide), ht11Jp])
        (rdata_set_regs_self _ _ _)
    have ht13Mem : t13.mem = mem := by
      dsimp [t13, t12]; rw [ht11Mem, ht10Mem]; exact ht7Mem.trans ht6Mem
    have ht13Keep : ∀ r' : Fin 40,
        r' ∈ ([0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14] : List (Fin 40)) →
        t13.regs r' =
          if r' = 14 then .inr (dist (pts[loS]'hloS_lt) (pts[loS + 1]'hloS1_lt) ^ 2)
          else if r' = 12 then .inl loS else if r' = 13 then .inl (loS + 1)
          else s11.regs r' := by
      intro r' hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · dsimp [t13, t12]; rw [rdata_set_regs_of_ne _ (by decide),
            rdata_set_regs_of_ne _ (by decide), ht11Fr _ (by decide), ht10Fr _ (by decide)]
          dsimp [t9, t8]; rw [rdata_set_regs_of_ne _ (by decide),
            rdata_set_regs_of_ne _ (by decide)]
          first | exact ht7BSq | exact ht7Keep _ (by decide)
    have ht13I : t13.regs 18 = .inl iB := by
      dsimp [t13, t12]; rw [rdata_set_regs_of_ne _ (by decide),
        rdata_set_regs_of_ne _ (by decide), ht11Fr 18 (by decide), ht10I]
    have ht13J : t13.regs 19 = .inl (jPlus - 1) := rdata_set_regs_self _ _ _
    clear_value t1 t2 t3 t4 t5 t6 t8 t9 t12 t13
    have hlog_m1 : Nat.log 2 (m + 1 + 1) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
    have mkMid : ∀ {tail y T}, RExecWithin 40 tail t13 y T →
        RExecWithin 40
          (.seq (rCopy 12 8) (.seq (rConstNat 15 1) (.seq (rNatAdd 13 8 15)
          (.seq (rConstNat 15 d) (.seq (rNatMul 20 15 12) (.seq (rNatMul 21 15 13)
          (.seq (sqDistCode d 20 21 14 22 23 24 25 26 27)
          (.seq (rConstNat 15 aBase) (.seq (rConstNat 16 (m + 1))
          (.seq (binSearchCode false 15 16 0 18 20 21 22 23)
          (.seq (binSearchCode true 15 16 1 19 20 21 22 23)
          (.seq (rConstNat 15 1) (.seq (rNatSub 19 19 15) tail))))))))))))) s11 y
          (10 * d + 20 * (Nat.log 2 (n + 2) + 1) + 26 + T) := fun htail ↦
      (et1.seq (et2.seq (et3.seq (et4.seq (et5.seq (et6.seq (et7.seq (et8.seq (et9.seq
        (et10.seq (et11.seq (et12.seq (et13.seq htail))))))))))))).mono (by linarith)
    have hPartRank : ∀ (t : Fin (m + 1)) (q : ℕ) (hq : q < pts.length),
        (firstCoord hd (pts[q]'hq) < aArr t ↔ q < (t.val * n) / m) ∧
        (aArr t ≤ firstCoord hd (pts[q]'hq) ↔ (t.val * n) / m ≤ q) := by
      intro t q hq
      have hM := slabPoints_eq_sorted_slice hd hgp.1 hm1 ha t ⟨m, by omega⟩
        (pts[q]'hq) ((hpts_mem _).mp (List.getElem_mem hq))
      have hq_sc : q < (sortedCoords hd S).length := by
        rw [sortedCoords_length hd hgp.1]; omega
      have hfc : firstCoord hd (pts[q]'hq) = (sortedCoords hd S)[q]'hq_sc := by
        subst hpts_eq; exact sortedPoints_getElem_firstCoord hd hq
      have hmin_ge : aArr ⟨0, by omega⟩ ≤ firstCoord hd (pts[q]'hq) ∧
          firstCoord hd (pts[q]'hq) ≤ aArr ⟨m, by omega⟩ := by
        have hfull := slabPoints_eq_sorted_slice hd hgp.1 hm1 ha ⟨0, by omega⟩ ⟨m, by omega⟩
          (pts[q]'hq) ((hpts_mem _).mp (List.getElem_mem hq))
        refine hfull.mpr ⟨q, hq_sc, by simp, ?_, hfc⟩
        have hmn_eq : (m * n) / m = n := Nat.mul_div_right n (by omega)
        dsimp only; rw [hmn_eq]; omega
      have hge_iff : aArr t ≤ firstCoord hd (pts[q]'hq) ↔ (t.val * n) / m ≤ q := by
        constructor
        · intro hle
          rcases hM.mp ⟨hle, hmin_ge.2⟩ with ⟨r, hr, hr1, _, hxr⟩
          have hrq : r = q := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · linarith [sortedCoords_strictMono hd S r q hr hq_sc hlt]
            · linarith [sortedCoords_strictMono hd S q r hq_sc hr hgt]
          have hr1' : (t.val * n) / m ≤ r := hr1
          omega
        · intro hle
          have hmn_eq : (m * n) / m = n := Nat.mul_div_right n (by omega)
          exact (hM.mpr ⟨q, hq_sc, hle,
            by dsimp only; rw [hmn_eq]; omega, hfc⟩).1
      exact ⟨by constructor <;> intro h <;> by_contra h' <;>
        [exact not_le.mpr h (hge_iff.mpr (by omega));
         exact not_lt.mpr (hge_iff.mp (not_lt.mp h')) h], hge_iff⟩
    have hSolveBranch : ∃ (yMid : RData 40) (uF vF : ℕ)
        (huF : loS ≤ uF ∧ uF < hiS) (hvF : loS ≤ vF ∧ vF < hiS),
        RExecWithin 40
          (.branch (tNatLt 18 19)
            (.seq (dsQueryBCode d aBase offBase segEndsBase ssBase)
            (.seq (sliceClosestPairCode d 3 4 5 6 7 8 10 12 13 14
                     15 16 17 18 19 20 21 22 23 24 25
                     26 27 28 29 30 31 32 33 34 35 36 37 38 39)
            (.seq (sliceClosestPairCode d 3 4 5 6 7 11 9 12 13 14
                     15 16 17 18 19 20 21 22 23 24 25
                     26 27 28 29 30 31 32 33 34 35 36 37 38 39)
            (.seq (crossScanCode true d 3 4 5 6 7 8 10 1 12 13 14
                     15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33)
                  (crossScanCode false d 3 4 5 6 7 11 9 0 12 13 14
                     15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33)))))
            (sliceClosestPairCode d 3 4 5 6 7 8 9 12 13 14
               15 16 17 18 19 20 21 22 23 24 25
               26 27 28 29 30 31 32 33 34 35 36 37 38 39))
          t13 yMid
          (2 * ((Nat.log 2 (2 * (n / m) + 2) + 1) * (2 * (2 * (n / m) + 2) * (Q1 + 30) + 10)) +
            2 * ((n / m + 1) * Q3 + 5) + 105 * Nat.log 2 (2 * (n * n) + 1) + 10 * d + 240) ∧
        yMid.regs 12 = .inl uF ∧
        yMid.regs 13 = .inl vF ∧
        uF ≠ vF ∧
        (∀ i j, loS ≤ i → (hi : i < hiS) → loS ≤ j → (hj : j < hiS) → i ≠ j →
          dist (pts[uF]'(by omega)) (pts[vF]'(by omega)) ^ 2 ≤
            dist (pts[i]'(by omega)) (pts[j]'(by omega)) ^ 2) := by
      by_cases hij : iB < jPlus - 1
      · set jB := jPlus - 1
        have hjB_le : jB ≤ m := by omega
        have hiFin : iB < m + 1 := by omega
        have hjFin : jB < m + 1 := by omega
        have hH : (realRAMIS 40).Holds (tNatLt 18 19) t13 :=
          (holds_tNatLt ht13I ht13J).mpr hij
        set hiA := (iB * n) / m
        set loC := (jB * n) / m
        have hloC_le_n : loC ≤ n := by
          have h1 : loC ≤ (m * n) / m := Nat.div_le_div_right (Nat.mul_le_mul_right n hjB_le)
          rwa [Nat.mul_div_right n (by omega)] at h1
        have ha_le_ai : a ≤ aArr ⟨iB, hiFin⟩ := by
          have h1 := hiB_right iB le_rfl hiFin
          simp only [Bool.false_eq_true, ↓reduceIte, aFn] at h1
          rwa [dite_eq_left hiFin] at h1
        have haj_le_b : aArr ⟨jB, hjFin⟩ ≤ b := by
          have h1 := hjP_left jB (by omega)
          simp only [↓reduceIte, aFn] at h1
          rwa [dite_eq_left hjFin] at h1
        have hloS_le_hiA : loS ≤ hiA := by
          by_contra hgt
          have hq := hloS_left hiA (by omega)
          have hq' := (hPartRank ⟨iB, hiFin⟩ hiA (by
            have : hiA ≤ (m * n) / m := Nat.div_le_div_right (Nat.mul_le_mul_right n (by omega))
            have hmn' : (m * n) / m = n := Nat.mul_div_right n (by omega)
            omega)).2.mpr le_rfl
          simp only [Bool.false_eq_true, ↓reduceIte, x1Fn] at hq
          rw [dite_eq_left (by omega)] at hq; linarith
        have hhiA_le_loC : hiA ≤ loC :=
          Nat.div_le_div_right (Nat.mul_le_mul_right n (le_of_lt hij))
        have hloC_le_hiS : loC ≤ hiS := by
          by_contra hgt
          have hq := hhiS_right hiS le_rfl (by omega)
          have hq' := (hPartRank ⟨jB, hjFin⟩ hiS (by omega)).1.mpr (by dsimp only; omega)
          simp only [↓reduceIte, x1Fn] at hq
          rw [dite_eq_left (by omega)] at hq; linarith
        have hA_size : hiA - loS ≤ n / m + 1 := by
          by_cases hi0 : iB = 0
          · simp [hiA, hi0]
          · have hprev_lt : aArr ⟨iB - 1, by omega⟩ < a := by
              have h1 := hiB_left (iB - 1) (by omega)
              simp only [Bool.false_eq_true, ↓reduceIte, aFn] at h1
              rwa [dite_eq_left (by omega)] at h1
            have hprev_le_n : ((iB - 1) * n) / m ≤ n := by
              have h1 : ((iB - 1) * n) / m ≤ (m * n) / m :=
                Nat.div_le_div_right (Nat.mul_le_mul_right n (by omega))
              rwa [Nat.mul_div_right n (by omega)] at h1
            have hloS_ge : ((iB - 1) * n) / m ≤ loS := by
              by_contra hlt
              have hq := hloS_right loS le_rfl (by omega)
              have hq' := (hPartRank ⟨iB - 1, by omega⟩ loS (by omega)).1.mpr (by dsimp only; omega)
              simp only [Bool.false_eq_true, ↓reduceIte, x1Fn] at hq
              rw [dite_eq_left (by omega)] at hq; linarith
            have hbs := blockSize_le_div_succ (n := n) (i := iB - 1) (by omega : 0 < m)
            simp only [blockSize_eq_sub, show iB - 1 + 1 = iB by omega] at hbs
            dsimp only [hiA]; omega
        have hC_size : hiS - loC ≤ n / m + 1 := by
          by_cases hjm : jB = m
          · have hloC_n : loC = n := by
              dsimp [loC]; rw [hjm]; exact Nat.mul_div_right n (by omega)
            omega
          · have hnext_gt : b < aArr ⟨jB + 1, by omega⟩ := by
              have h1 := hjP_right (jB + 1) (by omega) (by omega)
              simp only [↓reduceIte, aFn] at h1
              rwa [dite_eq_left (by omega)] at h1
            have hhiS_le_next : hiS ≤ ((jB + 1) * n) / m := by
              by_contra hgt
              have hq := hhiS_left (((jB + 1) * n) / m) (by omega)
              have hq' := (hPartRank ⟨jB + 1, by omega⟩ (((jB + 1) * n) / m) (by omega)).2.mpr
                le_rfl
              simp only [↓reduceIte, x1Fn] at hq
              rw [dite_eq_left (by omega)] at hq; linarith
            have hbs := blockSize_le_div_succ (n := n) (i := jB) (by omega : 0 < m)
            simp only [blockSize_eq_sub] at hbs
            dsimp only [loC]; omega
        have hB_eq : ∀ q (hq : q < pts.length),
            pts[q]'hq ∈ slabPoints hd S (aArr ⟨iB, hiFin⟩) (aArr ⟨jB, hjFin⟩) ↔
              hiA ≤ q ∧ q < loC := by
          intro q hq
          rw [mem_slabPoints]
          have h1 := (hPartRank ⟨iB, hiFin⟩ q hq).2
          have h2 := (hPartRank ⟨jB, hjFin⟩ q hq).1
          have hne_aj : firstCoord hd (pts[q]'hq) ≠ aArr ⟨jB, hjFin⟩ := by
            intro heq
            have hq1 := (hPartRank ⟨jB, hjFin⟩ q hq).2.mp (le_of_eq heq.symm)
            have h0 := slabPoints_eq_sorted_slice hd hgp.1 hm1 ha ⟨0, by omega⟩ ⟨jB, hjFin⟩
              (pts[q]'hq) ((hpts_mem _).mp (List.getElem_mem hq))
            have hmin0 := (hPartRank ⟨0, by omega⟩ q hq).2.mpr (by simp)
            rcases h0.mp ⟨hmin0, le_of_eq heq⟩ with ⟨r, hr, _, hr2, hxr⟩
            have hq_sc : q < (sortedCoords hd S).length := by
              rw [sortedCoords_length hd hgp.1]; omega
            have hfc : firstCoord hd (pts[q]'hq) = (sortedCoords hd S)[q]'hq_sc := by
              subst hpts_eq; exact sortedPoints_getElem_firstCoord hd hq
            have hrq : r = q := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · linarith [sortedCoords_strictMono hd S r q hr hq_sc hlt]
              · linarith [sortedCoords_strictMono hd S q r hq_sc hr hgt]
            have hr2' : r < (jB * n) / m := hr2
            have hq1' : (jB * n) / m ≤ q := hq1
            omega
          constructor
          · rintro ⟨_, hge, hle⟩
            exact ⟨h1.mp hge, h2.mp (lt_of_le_of_ne hle hne_aj)⟩
          · rintro ⟨hge, hlt⟩
            exact ⟨(hpts_mem _).mp (List.getElem_mem hq), h1.mpr hge, le_of_lt (h2.mpr hlt)⟩
        have ht13Val : ∀ r' : Fin 40,
            r' ∈ ([0, 1, 3, 4, 5, 6, 7, 8, 9] : List (Fin 40)) →
            t13.regs r' =
              if r' = 0 then .inr a else if r' = 1 then .inr b
              else if r' = 3 then .inl 0 else if r' = 4 then .inl rrBase
              else if r' = 5 then .inl boxBase else if r' = 6 then .inl outBase
              else if r' = 7 then .inl stackBase else if r' = 8 then .inl loS
              else .inl hiS := by
          intro r' hr'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            · rw [ht13Keep _ (by decide)]; exact hs11Reg _ (by decide)
        obtain ⟨v4, uX2, vX2, huX2, hvX2, eLarge, hv4U, hv4V, huvX2, hMinLarge⟩ :=
          exec_dsQueryLargeBranch hd hgp hpts_len hpts_nd hpts_mem hpts_sort hsegs_mem
            hsegUV_spec hk_le_sq hij hjB_le ⟨hloS_le_hiA, hhiA_le_loC, hloC_le_hiS, hhiS_le⟩
            (by omega) hA_size hC_size hSlabSlice hB_eq ht13Mem ht13Val ht13I ht13J
            (by have h := ht13Keep 12 (by decide); simpa only [Fin.reduceEq, ↓reduceIte] using h)
            (by have h := ht13Keep 13 (by decide); simpa only [Fin.reduceEq, ↓reduceIte] using h)
            (by have h := ht13Keep 14 (by decide); simpa only [Fin.reduceEq, ↓reduceIte] using h)
            hPtsMem hAMem hOffMem hSegEndMem hSS hRRMem
            (by rw [hpts_len]; omega) (by omega) (by omega) (by rw [hpts_len]; omega)
        exact ⟨v4, uX2, vX2, huX2, hvX2,
          (Cslib.Program.ExecWithin.branch_pos hH eLarge).mono
            (by dsimp only [Q1, Q3, h, n] at *; omega),
          hv4U, hv4V, huvX2, hMinLarge⟩
      · have hNHij : ¬ (realRAMIS 40).Holds (tNatLt 18 19) t13 := by
          rw [holds_tNatLt ht13I ht13J]; exact hij
        have hSpanLe : hiS - loS ≤ 2 * (n / m) + 2 := by
          have hloS_ge : ∀ t : ℕ, t < iB → t < m + 1 → (t * n) / m ≤ loS := by
            intro t ht1 ht2
            have hat : aArr ⟨t, ht2⟩ < a := by
              have h1 := hiB_left t ht1
              simp only [Bool.false_eq_true, ↓reduceIte, aFn] at h1
              rwa [dite_eq_left ht2] at h1
            have ht_le_n : (t * n) / m ≤ n := by
              have h1 : (t * n) / m ≤ (m * n) / m :=
                Nat.div_le_div_right (Nat.mul_le_mul_right n (by omega))
              rwa [Nat.mul_div_right n (by omega)] at h1
            by_contra hlt
            have hq := hloS_right loS le_rfl (by omega)
            have hq' := (hPartRank ⟨t, ht2⟩ loS (by omega)).1.mpr (by dsimp only; omega)
            simp only [Bool.false_eq_true, ↓reduceIte, x1Fn] at hq
            rw [dite_eq_left (by omega)] at hq; linarith
          have hhiS_le_of : ∀ t : ℕ, jPlus ≤ t → t < m + 1 → hiS ≤ (t * n) / m := by
            intro t ht1 ht2
            have hbt : b < aArr ⟨t, ht2⟩ := by
              have h1 := hjP_right t ht1 ht2
              simp only [↓reduceIte, aFn] at h1
              rwa [dite_eq_left ht2] at h1
            by_contra hgt
            have hq := hhiS_left ((t * n) / m) (by omega)
            have hq' := (hPartRank ⟨t, ht2⟩ ((t * n) / m) (by omega)).2.mpr le_rfl
            simp only [↓reduceIte, x1Fn] at hq
            rw [dite_eq_left (by omega)] at hq; linarith
          by_cases hi0 : iB = 0
          · by_cases hjp0 : jPlus = 0
            · have := hhiS_le_of 0 (by omega) (by omega); simp at this; omega
            · have hj1 : jPlus ≤ 1 := by omega
              have h1 := hhiS_le_of 1 hj1 (by omega)
              have hbs := blockSize_le_div_succ (n := n) (i := 0) (by omega : 0 < m)
              simp only [blockSize_eq_sub, zero_add, zero_mul, Nat.zero_div, Nat.sub_zero] at hbs
              omega
          · by_cases hi_top : m ≤ iB
            · have h1 := hloS_ge (m - 1) (by omega) (by omega)
              have hbs := blockSize_le_div_succ (n := n) (i := m - 1) (by omega : 0 < m)
              simp only [blockSize_eq_sub, show m - 1 + 1 = m by omega,
                Nat.mul_div_right n (by omega : 0 < m)] at hbs
              omega
            · have h1 := hloS_ge (iB - 1) (by omega) (by omega)
              have h2 := hhiS_le_of (iB + 1) (by omega) (by omega)
              have hbs1 := blockSize_le_div_succ (n := n) (i := iB - 1) (by omega : 0 < m)
              have hbs2 := blockSize_le_div_succ (n := n) (i := iB) (by omega : 0 < m)
              simp only [blockSize_eq_sub, show iB - 1 + 1 = iB by omega] at hbs1 hbs2
              omega
        obtain ⟨yMid, uF, vF, ⟨huF1, huF2⟩, ⟨hvF1, hvF2⟩, eSlice, _, _, huvF,
          hyU, hyV, _, _, hMinAll⟩ :=
          exec_sliceClosestPairCode hd (r := 40)
            (rPtsBase := 3) (rRRBase := 4) (rBoxBase := 5) (rOutBase := 6) (rStackBase := 7)
            (rL := 8) (rR := 9) (rUBest := 12) (rVBest := 13) (rBestSq := 14)
            (rLen := 15) (rStep := 16) (rBlkL := 17) (rMid := 18) (rXLoFix := 19)
            (rBound := 20) (rPIdx := 21) (rXLo := 22) (rXHi := 23) (rRad := 24) (rOutLen := 25)
            (rS0 := 26) (rS1 := 27) (rS2 := 28) (rS3 := 29) (rS4 := 30) (rS5 := 31)
            (rS6 := 32) (rS7 := 33) (rS8 := 34) (rS9 := 35) (rS10 := 36) (rS11 := 37)
            (rS12 := 38) (rS13 := 39) (by decide) (u₀ := loS) (v₀ := loS + 1) hpts_sort
            le_rfl hloS_le_hiS le_rfl (by omega) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (by omega)
            (by rw [ht13Keep 3 (by decide)]; exact hs11Reg 3 (by decide))
            (by rw [ht13Keep 4 (by decide)]; exact hs11Reg 4 (by decide))
            (by rw [ht13Keep 5 (by decide)]; exact hs11Reg 5 (by decide))
            (by rw [ht13Keep 6 (by decide)]; exact hs11Reg 6 (by decide))
            (by rw [ht13Keep 7 (by decide)]; exact hs11Reg 7 (by decide))
            (by rw [ht13Keep 8 (by decide)]; exact hs11Reg 8 (by decide))
            (by rw [ht13Keep 9 (by decide)]; exact hs11Reg 9 (by decide))
            (by have h := ht13Keep 12 (by decide); simpa only [Fin.reduceEq, ↓reduceIte] using h)
            (by have h := ht13Keep 13 (by decide); simpa only [Fin.reduceEq, ↓reduceIte] using h)
            (by have h := ht13Keep 14 (by decide); simpa only [Fin.reduceEq, ↓reduceIte] using h)
            (by rw [ht13Mem]; exact hPtsMem) (by rw [ht13Mem]; exact hRRMem)
            (by rw [hpts_len]; omega) (by omega) (by omega) (by rw [hpts_len]; omega)
        have hstep_mono :
            (Nat.log 2 (hiS - loS) + 1) * (2 * (hiS - loS) * (Q1 + 30) + 10) ≤
            (Nat.log 2 (2 * (n / m) + 2) + 1) * (2 * (2 * (n / m) + 2) * (Q1 + 30) + 10) := by
          have h1 := Nat.log_mono_right (b := 2) hSpanLe
          have h2 : 2 * (hiS - loS) * (Q1 + 30) ≤ 2 * (2 * (n / m) + 2) * (Q1 + 30) :=
            Nat.mul_le_mul_right _ (by omega)
          exact Nat.mul_le_mul (Nat.add_le_add_right h1 1) (Nat.add_le_add_right h2 10)
        refine ⟨yMid, uF, vF, ⟨huF1, huF2⟩, ⟨hvF1, hvF2⟩,
          (Cslib.Program.ExecWithin.branch_neg hNHij eSlice).mono (by
            have : pts.length = n := hpts_len
            dsimp only [Q1, h] at hstep_mono ⊢
            rw [this] at *
            omega),
          hyU, hyV, huvF, hMinAll⟩
    rcases hSolveBranch with ⟨yMid, uF, vF, ⟨huF1, huF2⟩, ⟨hvF1, hvF2⟩,
      eBr, hyU, hyV, huvF, hMinAll⟩
    let z1 := yMid.set 15 (.inl ansBase)
    let z2 := z1.write ansBase (.inl uF)
    let z3 := z2.set 16 (.inl 1)
    let z4 := z3.set 15 (.inl (ansBase + 1))
    let z5 := z4.write (ansBase + 1) (.inl vF)
    let z6 := z5.set 2 (.inl 1)
    have ez1 : RExecWithin 40 (rConstNat 15 ansBase) yMid z1 1 := exec_rConstNat 15 ansBase yMid
    have ez2 : RExecWithin 40 (rStore 15 12) z1 z2 1 := by
      have hu : z1.regs 12 = .inl uF := by
        dsimp [z1]; rw [rdata_set_regs_of_ne _ (by decide), hyU]
      simpa [z2, hu] using exec_rStore (a := (15 : Fin 40)) (s := 12) (x := z1)
        (rdata_set_regs_self _ _ _)
    have ez3 : RExecWithin 40 (rConstNat 16 1) z2 z3 1 := exec_rConstNat 16 1 z2
    have ez4 : RExecWithin 40 (rNatAdd 15 15 16) z3 z4 1 :=
      exec_rNatAdd (by dsimp [z3, z2, z1]; rw [rdata_set_regs_of_ne _ (by decide),
        rdata_write_regs, rdata_set_regs_self]) (rdata_set_regs_self _ _ _)
    have ez5 : RExecWithin 40 (rStore 15 13) z4 z5 1 := by
      have hv : z4.regs 13 = .inl vF := by
        dsimp [z4, z3, z2, z1]
        repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
        exact hyV
      simpa [z5, hv] using exec_rStore (a := (15 : Fin 40)) (s := 13) (x := z4)
        (rdata_set_regs_self _ _ _)
    have ez6 : RExecWithin 40 (rConstNat 2 1) z5 z6 1 := exec_rConstNat 2 1 z5
    have eTail := ez1.seq (ez2.seq (ez3.seq (ez4.seq (ez5.seq ez6))))
    have hex : RExecWithin 40 code x0 z6 (totalBudget - 1) :=
      (mkHead (Cslib.Program.ExecWithin.branch_neg hNH (mkMid (eBr.seq eTail)))).mono
        (by dsimp [totalBudget]; linarith)
    obtain ⟨n', hn', hruns, hhalt, hexec⟩ := hex.toGenericRAM_state 2
    have hret : z6.regs 2 = .inl 1 := rdata_set_regs_self _ _ _
    rw [hret] at hhalt hexec
    have hn'R : ((n' + 1 : ℕ) : ℝ) ≤ (totalBudget : ℝ) := by
      exact_mod_cast (by omega : n' + 1 ≤ totalBudget)
    have hcp : slabClosestPair hd S a b = some s(pts[uF]'(by omega), pts[vF]'(by omega)) := by
      rw [slabClosestPair_eq_some_iff, isUniqueClosestPair_iff_existsUnique]
      have hIsCP : IsClosestPair (slabPoints hd S a b)
          s(pts[uF]'(by omega), pts[vF]'(by omega)) := by
        refine ⟨pts[uF]'(by omega),
          (mem_slabPoints hd).mpr ⟨(hpts_mem _).mp (List.getElem_mem (by omega)),
            (hSlabSlice uF (by omega)).mpr ⟨huF1, huF2⟩⟩,
          pts[vF]'(by omega),
          (mem_slabPoints hd).mpr ⟨(hpts_mem _).mp (List.getElem_mem (by omega)),
            (hSlabSlice vF (by omega)).mpr ⟨hvF1, hvF2⟩⟩,
          fun heq ↦ huvF (Fin.mk.inj (List.nodup_iff_injective_getElem.mp hpts_nd
            (a₁ := ⟨uF, by omega⟩) (a₂ := ⟨vF, by omega⟩) heq)), rfl, fun p hp q hq hpq ↦ ?_⟩
        rcases (mem_slabPoints hd).mp hp with ⟨hpS, hp1, hp2⟩
        rcases (mem_slabPoints hd).mp hq with ⟨hqS, hq1, hq2⟩
        rcases List.getElem_of_mem ((hpts_mem p).mpr hpS) with ⟨i', hi', rfl⟩
        rcases List.getElem_of_mem ((hpts_mem q).mpr hqS) with ⟨j', hj', rfl⟩
        have hiS' := (hSlabSlice i' hi').mp ⟨hp1, hp2⟩
        have hjS' := (hSlabSlice j' hj').mp ⟨hq1, hq2⟩
        have hsq := hMinAll i' j' hiS'.1 hiS'.2 hjS'.1 hjS'.2 (fun h ↦ hpq (by subst h; rfl))
        nlinarith [dist_nonneg (x := pts[uF]'(by omega)) (y := pts[vF]'(by omega)),
          dist_nonneg (x := pts[i']'hi') (y := pts[j']'hj')]
      refine ⟨hIsCP, fun e' he' ↦ ?_⟩
      obtain ⟨e₀, _, huniq⟩ := existsUnique_isClosestPair
        (hgp.2.subset (slabPoints_subset hd S a b)) (by omega)
      exact (huniq e' he').trans (huniq _ hIsCP).symm
    refine ⟨⟨code.size, z6⟩, n', 1, le_trans hn'R hBudgetR, hruns, hhalt, hexec,
      Or.inr ⟨rfl, uF, vF, by omega, by omega,
        by dsimp [z6, z5, z4, z3, z2]; rw [rdata_write_mem_of_ne _ (by omega),
             rdata_set_mem, rdata_set_mem, rdata_write_mem_self],
        by dsimp [z6, z5]; exact rdata_write_mem_self _ _ _, hcp⟩⟩

/-! ### Part 2: Main Theorem `thm-main2` (`main.tex:324-330`) -/

/-- **Theorem `thm-main2`** (`main.tex:324-330`):
Let `d ≥ 2` be an integer constant and `ε > 0` be a real constant. For every general-position set
`S` of `n` points in `ℝ^d`, there exists a linear-space `O_{d,ε}(n)` Real-RAM data structure
(`MemSupported`) answering any vertical-slab closest-pair query `⟦H_a, H_b⟧` (`a < b`) in
`O_{d,ε}(n^(1/2 + ε))` steps. -/
theorem theorem_main2_linear {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C_space C_time : ℕ),
      ∀ (S : Finset (Point d)),
        InGeneralPosition (by omega : 0 < d) S →
        ∃ (prog : Cslib.GenericRAM.Program realRAM 40)
          (mem : ℕ → realRAM.Value)
          (pts : List (Point d))
          (ansBase : ℕ),
          pts.length = S.card ∧
          pts.Nodup ∧
          (∀ p, p ∈ pts ↔ p ∈ S) ∧
          MemSupported mem (C_space * S.card + 20) ∧
          ∀ (a b : ℝ), a < b →
            let regs : Fin 40 → realRAM.Value := fun i ↦
              if i = 0 then .inr a else if i = 1 then .inr b else rZero
            ∃ (sf : Cslib.GenericRAM.State realRAM 40) (n' flag : ℕ),
              ((n' + 1 : ℕ) : ℝ) ≤
                (C_time : ℝ) * ((S.card : ℝ) ^ ((1 : ℝ) / 2 + ε) + 1) ∧
              Cslib.GenericRAM.Runs () prog ⟨0, ⟨regs, mem⟩⟩ sf n' ∧
              Cslib.GenericRAM.step () prog sf = .halt (.inl flag) ∧
              Cslib.GenericRAM.Executes () prog ⟨0, ⟨regs, mem⟩⟩ (.inl flag) (n' + 1) ∧
              ((flag = 0 ∧ slabClosestPair (by omega : 0 < d) S a b = none) ∨
               (flag = 1 ∧ ∃ (u v : ℕ) (hu : u < pts.length) (hv : v < pts.length),
                 sf.data.mem ansBase = .inl u ∧
                 sf.data.mem (ansBase + 1) = .inl v ∧
                 slabClosestPair (by omega : 0 < d) S a b = some s(pts[u]'hu, pts[v]'hv))) := by
  have hd0 : 0 < d := by omega
  obtain ⟨C_sp, C_tm, hmain2⟩ := theorem_main2 hd0 hε
  obtain ⟨hPart1, _, _⟩ := theorem_main1 hd
  obtain ⟨_, c₂, _, _, hUp⟩ := hPart1 1 zero_lt_one
  let K2 := Nat.ceil c₂ + 1
  refine ⟨C_sp * (1 + K2), 2 * C_tm + 4, fun S hgp ↦ ?_⟩
  by_cases hcard : S.card ≤ 1
  · let prog := compileRCode (rConstNat (r := 40) 2 0) 2
    refine ⟨prog, fun _ ↦ rZero, S.toList, 0, Finset.length_toList S, Finset.nodup_toList S,
      fun _ ↦ Finset.mem_toList, fun _ _ ↦ rfl, fun a b _ ↦ ?_⟩
    let regs : Fin 40 → realRAM.Value := fun i ↦
      if i = 0 then .inr a else if i = 1 then .inr b else rZero
    have hex : RExecWithin 40 (rConstNat (r := 40) 2 0) ⟨regs, fun _ ↦ rZero⟩
        ((⟨regs, fun _ ↦ rZero⟩ : RData 40).set 2 (.inl 0)) 1 :=
      exec_rConstNat 2 0 _
    obtain ⟨n', hn', hruns, hhalt, hexec⟩ := hex.toGenericRAM_state 2
    simp only [rdata_set_regs_self] at hhalt hexec
    have hnone : slabClosestPair hd0 S a b = none := by
      cases hcp : slabClosestPair hd0 S a b with
      | none => rfl
      | some e =>
        rcases (slabClosestPair_eq_some_iff hd0).mp hcp with ⟨p, hp, q, hq, hpq, _, _⟩
        have h2 : 2 ≤ (slabPoints hd0 S a b).card := Finset.one_lt_card.mpr ⟨p, hp, q, hq, hpq⟩
        have hle := Finset.card_le_card (slabPoints_subset hd0 S a b)
        omega
    refine ⟨_, n', 0, ?_, hruns, hhalt, hexec, Or.inl ⟨rfl, hnone⟩⟩
    have hn'R : ((n' + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : n' + 1 ≤ 2)
    have hpow_nn : (0 : ℝ) ≤ (S.card : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hCtm_nn : (0 : ℝ) ≤ (C_tm : ℝ) := by positivity
    push_cast at hn'R ⊢
    nlinarith
  · have hn2 : 2 ≤ S.card := by omega
    let m := Nat.sqrt S.card
    have hm1 : 1 ≤ m := by
      have : 1 * 1 ≤ S.card := by omega
      exact Nat.le_sqrt.mpr this
    have hmn : m ≤ S.card := Nat.sqrt_le_self S.card
    have hm_le_sqrt : (m : ℝ) ≤ 1 * Real.sqrt S.card := by
      rw [one_mul]
      have hsq : (m : ℝ) ^ 2 ≤ (S.card : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le S.card
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (Nat.cast_nonneg m)] at this
    have hf_le : maxClosestPairs d hd0 S.card m ≤ K2 * S.card := by
      have hupR := (hUp S.card m hn2 hm1 hmn hm_le_sqrt).2
      have hmsq : (m : ℝ) ^ 2 ≤ (S.card : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le S.card
      have hc2_le : c₂ ≤ (K2 : ℝ) := by dsimp [K2]; push_cast; linarith [Nat.le_ceil c₂]
      have hR : (maxClosestPairs d hd0 S.card m : ℝ) ≤ ((K2 * S.card : ℕ) : ℝ) := by
        push_cast; nlinarith [sq_nonneg (m : ℝ)]
      exact_mod_cast hR
    obtain ⟨prog, mem, pts, ansBase, hlen, hnd, hmem, hSupp, hQ⟩ :=
      hmain2 S m hgp hm1 hmn
    refine ⟨prog, mem, pts, ansBase, hlen, hnd, hmem, fun addr haddr ↦ hSupp addr (by
      have : C_sp * (S.card + maxClosestPairs d hd0 S.card m) ≤ C_sp * (1 + K2) * S.card := by
        calc C_sp * (S.card + maxClosestPairs d hd0 S.card m)
            ≤ C_sp * (S.card + K2 * S.card) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hf_le _)
          _ = C_sp * (1 + K2) * S.card := by ring
      omega), fun a b hab ↦ ?_⟩
    obtain ⟨sf, n', flag, htime, hruns, hhalt, hexec, hres⟩ := hQ a b hab
    refine ⟨sf, n', flag, ?_, hruns, hhalt, hexec, hres⟩
    have hn_pos : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
    have hsqrt_lt : Real.sqrt S.card < (m : ℝ) + 1 := by
      have hlt : (S.card : ℝ) < ((m : ℝ) + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt S.card
        have h1 : (S.card : ℝ) < ((m + 1) * (m + 1) : ℕ) := by exact_mod_cast this
        push_cast at h1; linarith
      have := Real.sqrt_lt_sqrt (Nat.cast_nonneg _) hlt
      rwa [Real.sqrt_sq (by positivity)] at this
    have h2m_ge : Real.sqrt S.card ≤ 2 * (m : ℝ) := by
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    have hratio : (S.card : ℝ) ^ (1 + ε) / (m : ℝ) ≤
        2 * (S.card : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
      have hsq_pos : 0 < Real.sqrt S.card := Real.sqrt_pos.mpr hn_pos
      have hdiv_le : (S.card : ℝ) ^ (1 + ε) / (m : ℝ) ≤
          2 * ((S.card : ℝ) ^ (1 + ε) / Real.sqrt S.card) := by
        rw [div_le_iff₀ hm_pos, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hsq_pos]
        have hpow_nn : 0 ≤ (S.card : ℝ) ^ (1 + ε) := Real.rpow_nonneg (le_of_lt hn_pos) _
        nlinarith
      have hpow_eq : (S.card : ℝ) ^ (1 + ε) / Real.sqrt S.card =
          (S.card : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]; ring_nf
      rwa [hpow_eq] at hdiv_le
    have hCtm_nn : (0 : ℝ) ≤ (C_tm : ℝ) := by positivity
    have hpow_nn : (0 : ℝ) ≤ (S.card : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
      Real.rpow_nonneg (le_of_lt hn_pos) _
    have hmul : (C_tm : ℝ) * ((S.card : ℝ) ^ (1 + ε) / (m : ℝ)) ≤
        (C_tm : ℝ) * (2 * (S.card : ℝ) ^ ((1 : ℝ) / 2 + ε)) :=
      mul_le_mul_of_nonneg_left hratio hCtm_nn
    push_cast at htime ⊢
    nlinarith

/-! ### Part 3: Concrete non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-degenerate 3-point general-position witness in `ℝ^2` confirming joint satisfiability of
`InGeneralPosition`, `IsSlabPartition`, `slabClosestPair`, and `theorem_main2_linear`. -/
theorem exists_nondegenerate_generalPosition_r2 :
    ∃ (S : Finset (Point 2)) (a : Fin 3 → ℝ) (lo hi : ℝ),
      lo < hi ∧
      S.card = 3 ∧
      InGeneralPosition (by omega : 0 < 2) S ∧
      IsSlabPartition (by omega : 0 < 2) S 2 a ∧
      (slabClosestPair (by omega : 0 < 2) S lo hi).isSome := by
  classical
  obtain ⟨S, hcard, hgp⟩ := exists_inGeneralPosition (d := 2) (by omega : 0 < 2) 3
  obtain ⟨a, ha⟩ := exists_isSlabPartition (by omega : 0 < 2) hgp.1 (by omega : 1 ≤ 2)
  have hlt : a 0 < a 2 := ha.1 (by decide : (0 : Fin 3) < 2)
  have hsub : S ⊆ slabPoints (by omega : 0 < 2) S (a 0) (a 2) := by
    intro p hpS
    have hmem := (slabPoints_eq_sorted_slice (by omega : 0 < 2) hgp.1 (by omega : 1 ≤ 2) ha
      0 2 p hpS).mpr
    obtain ⟨r, hr, hxr⟩ := List.mem_iff_getElem.mp
      ((mem_sortedCoords (by omega : 0 < 2)).mpr ⟨p, hpS, rfl⟩)
    have hlen : (sortedCoords (by omega : 0 < 2) S).length = 3 := by
      rw [sortedCoords_length _ hgp.1, hcard]
    have hbd := hmem ⟨r, hr, by simp, by simp [hcard]; omega, hxr.symm⟩
    exact (mem_slabPoints (by omega : 0 < 2)).mpr ⟨hpS, hbd.1, hbd.2⟩
  have hcard_ge : 2 ≤ (slabPoints (by omega : 0 < 2) S (a 0) (a 2)).card := by
    have := Finset.card_le_card hsub; omega
  obtain ⟨e, he⟩ := exists_closestPair?_eq_some
    (hgp.2.subset (slabPoints_subset _ S (a 0) (a 2))) hcard_ge
  have he' : slabClosestPair (by omega : 0 < 2) S (a 0) (a 2) = some e :=
    (slabClosestPair_eq_some_iff _).mpr (closestPair?_eq_some_iff.mp he)
  exact ⟨S, a, a 0, a 2, hlt, hcard, hgp, ha, by simp [he']⟩

end Papers.arxiv_2502_17600
