module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saveliy V. Skresanov, "On finite groups
   with exactly one noncommutator", arXiv:2509.17587 (v1), https://arxiv.org/abs/2509.17587.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Commutator.Basic
public import Papers.arxiv_2509_17587.WreathCommutator

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import Papers.arxiv_2509_17587.Mathieu22Classes

/-!
# Nonidentity Elements of `GMacHale` as Commutators

This module proves that every element `mkGMacHale v hv m` of `GMacHale` with `m ≠ 1` in `M22`
belongs to `commutatorSet GMacHale`:

* `3A`, `4A`, `5A`, `6A`, `8A`, `8B`, `11A`, `11B`: each conjugacy class representative admits a
  single commutator pair `(x, y)` whose base linear map surjects onto the 21-dimensional
  even-weight subspace.
* `2A`: `rep2A` is covered by seven rank-20 commutator pairs whose annihilating linear functionals
  sum to `0` over `ZMod 2`, forcing at least one cover to contain any given even-weight vector.
-/

public section

namespace Papers.arxiv_2509_17587

open scoped commutatorElement

/-! ### 1. Local word evaluation and bitmask commutator bridge -/

private def m3Local22 : Equiv.Perm (Fin 22) where
  toFun := ![19, 18, 17, 16, 4, 5, 21, 20, 15, 14, 9, 8, 0, 1, 3, 2, 10, 11, 7, 6, 13, 12]
  invFun := ![12, 13, 15, 14, 4, 5, 19, 18, 11, 10, 16, 17, 21, 20, 9, 8, 3, 2, 1, 0, 7, 6]
  left_inv := by decide
  right_inv := by decide

private def m4Local22 : Equiv.Perm (Fin 22) where
  toFun := ![11, 10, 7, 6, 21, 20, 8, 9, 18, 19, 12, 13, 4, 5, 3, 2, 16, 17, 14, 15, 0, 1]
  invFun := ![20, 21, 15, 14, 12, 13, 3, 2, 6, 7, 1, 0, 10, 11, 18, 19, 16, 17, 8, 9, 5, 4]
  left_inv := by decide
  right_inv := by decide

private theorem coe_m3Elem_eq22 : (m3Elem : Equiv.Perm (Fin 22)) = m3Local22 := by
  ext i
  rw [coe_m3Elem, m3Perm_apply]
  rfl

private theorem coe_m4Elem_eq22 : (m4Elem : Equiv.Perm (Fin 22)) = m4Local22 := by
  ext i
  rw [coe_m4Elem, m4Perm_apply]
  rfl

private def localChar22 (c : Char) : Equiv.Perm (Fin 22) :=
  if c = 'a' then m3Local22
  else if c = 'A' then m3Local22⁻¹
  else if c = 'b' then m4Local22
  else if c = 'B' then m4Local22⁻¹
  else 1

private def evalWord22 (w : String) : Equiv.Perm (Fin 22) :=
  (w.toList.map localChar22).prod

private theorem coe_wordToM22_eq (w : String) :
    (wordToM22 w : Equiv.Perm (Fin 22)) = evalWord22 w := by
  rw [wordToM22_def, evalWord22]
  induction w.toList with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul]
    rw [ih]
    congr 1
    rcases eq_or_ne c 'a' with rfl | ha
    · dsimp only [localChar22]; simp only [↓reduceIte, coe_m3Elem_eq22]
    rcases eq_or_ne c 'A' with rfl | hA
    · dsimp only [localChar22]; simp only [Char.reduceEq, ↓reduceIte, Subgroup.coe_inv,
        coe_m3Elem_eq22]
    rcases eq_or_ne c 'b' with rfl | hb
    · dsimp only [localChar22]; simp only [Char.reduceEq, ↓reduceIte, coe_m4Elem_eq22]
    rcases eq_or_ne c 'B' with rfl | hB
    · dsimp only [localChar22]; simp only [Char.reduceEq, ↓reduceIte, Subgroup.coe_inv,
        coe_m4Elem_eq22]
    have hL : localChar22 c = 1 := by
      simp only [localChar22, ha, hA, hb, hB, ↓reduceIte]
    rw [hL]
    split <;> simp_all

private def localEvenWeight22 (mask : ℕ) : Bool :=
  !((List.finRange 22).foldl (fun b i ↦ b != mask.testBit i.1) false)

private theorem isEvenVec_maskToVec_of_local (mask : ℕ) (h : localEvenWeight22 mask = true) :
    IsEvenVec (maskToVec mask) := by
  rw [isEvenVec_iff]
  simp_rw [maskToVec_apply]
  rw [← foldl_xor_finRange_eq_sum]
  dsimp only [localEvenWeight22] at h
  cases hfold : (List.finRange 22).foldl (fun b (i : Fin 22) ↦ b != mask.testBit i.1) false
  · decide
  · rw [hfold] at h
    simp at h

private def commMaskBit (px py : Equiv.Perm (Fin 22)) (uMask vMask : ℕ) (j : Fin 22) : Bool :=
  let xy := px * py * px⁻¹ * py⁻¹
  (uMask.testBit j.1 != uMask.testBit (((xy * py)⁻¹) j).1) !=
    (vMask.testBit (px⁻¹ j).1 != vMask.testBit (xy⁻¹ j).1)

private theorem maskToVec_commVec_apply (xW yW : String) (uMask vMask : ℕ) (j : Fin 22) :
    commVec (wordToM22 xW) (wordToM22 yW) (maskToVec uMask) (maskToVec vMask) j =
      ((commMaskBit (evalWord22 xW) (evalWord22 yW) uMask vMask j).toNat : ZMod 2) := by
  rw [commVec_apply, maskToVec_apply, maskToVec_apply, maskToVec_apply, maskToVec_apply]
  simp only [Subgroup.smul_def, Equiv.Perm.smul_def, Subgroup.coe_inv, Subgroup.coe_mul,
    commutatorElement_def, coe_wordToM22_eq]
  have h4 : ∀ a b c d : Bool,
      ((a.toNat : ZMod 2) + (b.toNat : ZMod 2)) +
          ((c.toNat : ZMod 2) + (d.toNat : ZMod 2)) =
        (((a != b) != (c != d)).toNat : ZMod 2) := by
    decide
  exact h4 _ _ _ _

/-! ### 2. Conjugacy reduction and rank-21 fiber classes -/

private theorem mem_commutatorSet_mkGMacHale_of_isConj {m r : M22} (hconj : IsConj m r)
    (hr : ∀ (w : Fin 22 → ZMod 2) (hw : IsEvenVec w),
      mkGMacHale w hw r ∈ commutatorSet GMacHale)
    (v : Fin 22 → ZMod 2) (hv : IsEvenVec v) :
    mkGMacHale v hv m ∈ commutatorSet GMacHale := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  refine mem_commutatorSet_mkGMacHale_of_conj c ?_
  rw [hc]
  exact hr _ _

private theorem rank21_fiber_mem_commutatorSet (r : M22) (rW xW yW : String)
    (uvs : List (ℕ × ℕ))
    (hr : r = wordToM22 rW)
    (hcomm : evalWord22 xW * evalWord22 yW * (evalWord22 xW)⁻¹ * (evalWord22 yW)⁻¹ =
      evalWord22 rW)
    (heven : ∀ i : Fin 21,
      localEvenWeight22 (uvs.getD i.1 (0, 0)).1 = true ∧
        localEvenWeight22 (uvs.getD i.1 (0, 0)).2 = true)
    (hbasis : ∀ i : Fin 21, ∀ j : Fin 22,
      commMaskBit (evalWord22 xW) (evalWord22 yW)
          (uvs.getD i.1 (0, 0)).1 (uvs.getD i.1 (0, 0)).2 j =
        ((j.1 == 0) != (j.1 == i.1 + 1))) :
    ∀ (w : Fin 22 → ZMod 2) (hw : IsEvenVec w),
      mkGMacHale w hw r ∈ commutatorSet GMacHale := by
  have hcomm_M22 : ⁅wordToM22 xW, wordToM22 yW⁆ = r := by
    apply Subtype.ext
    rw [hr, commutatorElement_def]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_wordToM22_eq]
    exact hcomm
  intro w hw
  let u : Fin 22 → ZMod 2 := ∑ i : Fin 21, w i.succ • maskToVec (uvs.getD i.1 (0, 0)).1
  let v : Fin 22 → ZMod 2 := ∑ i : Fin 21, w i.succ • maskToVec (uvs.getD i.1 (0, 0)).2
  have hu : IsEvenVec u :=
    isEvenVec_sum Finset.univ _ fun i _ ↦
      isEvenVec_smul _ (isEvenVec_maskToVec_of_local _ (heven i).1)
  have hv : IsEvenVec v :=
    isEvenVec_sum Finset.univ _ fun i _ ↦
      isEvenVec_smul _ (isEvenVec_maskToVec_of_local _ (heven i).2)
  have hcomm_vec : commVec (wordToM22 xW) (wordToM22 yW) u v = w := by
    dsimp only [u, v]
    rw [commVec_sum_smul]
    have hterm : ∀ i : Fin 21,
        commVec (wordToM22 xW) (wordToM22 yW)
            (maskToVec (uvs.getD i.1 (0, 0)).1) (maskToVec (uvs.getD i.1 (0, 0)).2) =
          evenBasisVec i := by
      intro i
      ext j
      rw [maskToVec_commVec_apply, hbasis i j, ← evenBasisVec_apply i j]
    simp_rw [hterm]
    exact (eq_sum_evenBasisVec hw).symm
  refine ⟨mkGMacHale u hu (wordToM22 xW), mkGMacHale v hv (wordToM22 yW), ?_⟩
  rw [commutatorElement_mkGMacHale, mkGMacHale_eq_iff]
  exact ⟨hcomm_vec, hcomm_M22⟩

private theorem rep4A_eq_word : rep4A = wordToM22 "aaBaaB" := by
  rw [rep4A_def, g8Elem_def, sq, ← wordToM22_append]
  rfl

private theorem rep8A_eq_word : rep8A = wordToM22 "aaB" := by
  rw [rep8A_def, g8Elem_def]

private theorem rep8B_eq_word : rep8B = wordToM22 "bAA" := by
  rw [rep8B_def, g8Elem_def]
  apply Subtype.ext
  rw [Subgroup.coe_inv, coe_wordToM22_eq, coe_wordToM22_eq]
  decide +kernel

private theorem rep11A_eq_word : rep11A = wordToM22 "aab" := by
  rw [rep11A_def, paElem_eq_wordToM22]

private theorem rep11B_eq_word : rep11B = wordToM22 "BAA" := by
  rw [rep11B_def, paElem_eq_wordToM22]
  apply Subtype.ext
  rw [Subgroup.coe_inv, coe_wordToM22_eq, coe_wordToM22_eq]
  decide +kernel

private def uvs3A : List (ℕ × ℕ) :=
  [(291934, 71), (5212, 1094), (285698, 1026), (21592, 6), (318714, 78), (269322, 1026),
   (37976, 1094), (13660, 1094), (282114, 1026), (265218, 0), (29788, 71), (17408, 1026),
   (277598, 1094), (21512, 1026), (269402, 1094), (5192, 1026), (302298, 1094), (31838, 71),
   (264195, 0), (285770, 6), (54488, 78)]

private theorem rep3A_fiber_mem_commutatorSet :
    ∀ (w : Fin 22 → ZMod 2) (hw : IsEvenVec w),
      mkGMacHale w hw rep3A ∈ commutatorSet GMacHale :=
  rank21_fiber_mem_commutatorSet rep3A "BAbAbAA" "Abaa" "Baaba" uvs3A
    rep3A_def (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def uvs4A : List (ℕ × ℕ) :=
  [(96026, 209), (124189, 144), (24840, 129), (91417, 144), (8448, 129), (73985, 0),
   (25880, 209), (65537, 0), (30488, 209), (25865, 144), (74016, 129), (95512, 209), (257, 0),
   (90368, 129), (58649, 144), (73985, 16512), (25880, 32913), (8513, 0), (91544, 209),
   (10528, 129), (90377, 144)]

private theorem rep4A_fiber_mem_commutatorSet :
    ∀ (w : Fin 22 → ZMod 2) (hw : IsEvenVec w),
      mkGMacHale w hw rep4A ∈ commutatorSet GMacHale :=
  rank21_fiber_mem_commutatorSet rep4A "aaBaaB" "baa" "AbAb" uvs4A
    rep4A_eq_word (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def uvs5A : List (ℕ × ℕ) :=
  [(132288, 17), (1679905, 0), (1813037, 17), (1814119, 17), (1682084, 0), (1814053, 17),
   (1681957, 0), (131464, 17), (2692, 0), (131200, 17), (2176, 0), (151944, 17), (43652, 0),
   (1829677, 17), (1646625, 0), (1572897, 0), (1702701, 17), (132306, 17), (33, 0), (1157764, 0),
   (2076279, 17)]

private theorem rep5A_fiber_mem_commutatorSet :
    ∀ (w : Fin 22 → ZMod 2) (hw : IsEvenVec w),
      mkGMacHale w hw rep5A ∈ commutatorSet GMacHale :=
  rank21_fiber_mem_commutatorSet rep5A "aBAABABB" "BA" "aBAAB" uvs5A
    rep5A_def (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def uvs6A : List (ℕ × ℕ) :=
  [(5, 0), (635697, 85), (635703, 85), (627237, 340), (5, 260), (914293, 337), (565653, 257),
   (8453, 257), (635669, 337), (5, 257), (631061, 337), (549, 260), (627509, 340), (278533, 260),
   (70181, 340), (70181, 272), (631061, 325), (897845, 337), (532757, 257), (636725, 340),
   (6693, 260)]

private theorem rep6A_fiber_mem_commutatorSet :
    ∀ (w : Fin 22 → ZMod 2) (hw : IsEvenVec w),
      mkGMacHale w hw rep6A ∈ commutatorSet GMacHale :=
  rank21_fiber_mem_commutatorSet rep6A "babaBabba" "baB" "bbab" uvs6A
    rep6A_def (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def uvs8A : List (ℕ × ℕ) :=
  [(4196, 66), (4448, 66), (264, 0), (4196, 71), (0, 6), (288, 6), (4468, 71), (4454, 131142),
   (257, 65540), (4448, 6), (12788, 71), (96, 6), (4340, 71), (540936, 0), (299360, 66),
   (5216, 6), (14580, 71), (266336, 66), (524296, 0), (4454, 66), (257, 0)]

private theorem rep8A_fiber_mem_commutatorSet :
    ∀ (w : Fin 22 → ZMod 2) (hw : IsEvenVec w),
      mkGMacHale w hw rep8A ∈ commutatorSet GMacHale :=
  rank21_fiber_mem_commutatorSet rep8A "aaB" "abA" "Baba" uvs8A
    rep8A_eq_word (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def uvs8B : List (ℕ × ℕ) :=
  [(133160, 258), (136337, 329), (7349, 72), (131093, 329), (2049, 72), (65, 72), (132245, 329),
   (16385, 0), (165930, 258), (135297, 329), (5269, 72), (131073, 329), (2089, 72), (5269, 0),
   (138430, 258), (70804, 0), (7356, 258), (136343, 332), (7356, 66), (21909, 0), (171710, 258)]

private theorem rep8B_fiber_mem_commutatorSet :
    ∀ (w : Fin 22 → ZMod 2) (hw : IsEvenVec w),
      mkGMacHale w hw rep8B ∈ commutatorSet GMacHale :=
  rank21_fiber_mem_commutatorSet rep8B "bAA" "A" "bAbaB" uvs8B
    rep8B_eq_word (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def uvs11A : List (ℕ × ℕ) :=
  [(16491, 17), (16623, 17), (72, 0), (0, 17), (16488, 0), (16425, 0), (130, 17), (17705, 16388),
   (21033, 16385), (16425, 16385), (25641, 16388), (4160, 16385), (1088, 16388), (33, 0),
   (16505, 17), (11328, 18437), (1088, 17408), (11328, 16388), (1088, 16385), (289833, 16388),
   (541737, 16385)]

private theorem rep11A_fiber_mem_commutatorSet :
    ∀ (w : Fin 22 → ZMod 2) (hw : IsEvenVec w),
      mkGMacHale w hw rep11A ∈ commutatorSet GMacHale :=
  rank21_fiber_mem_commutatorSet rep11A "aab" "ABAB" "BBAbb" uvs11A
    rep11A_eq_word (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def uvs11B : List (ℕ × ℕ) :=
  [(53267, 77), (54455, 77), (1192, 0), (1185, 17), (5249, 80), (17, 17), (4097, 80),
   (165025, 0), (103601, 77), (5153, 80), (1265, 17), (33969, 5), (38033, 71), (54449, 77),
   (1185, 0), (36881, 77), (32769, 0), (164097, 0), (102929, 77), (36881, 5), (45105, 71)]

private theorem rep11B_fiber_mem_commutatorSet :
    ∀ (w : Fin 22 → ZMod 2) (hw : IsEvenVec w),
      mkGMacHale w hw rep11B ∈ commutatorSet GMacHale :=
  rank21_fiber_mem_commutatorSet rep11B "BAA" "abAbA" "BBaBB" uvs11B
    rep11B_eq_word (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### 3. Conjugacy class `2A`: 7-cover rank-20 argument -/

private structure Cover2A where
  mask : ℕ
  errIdx : Fin 21
  xW : String
  yW : String
  uvs : List (ℕ × ℕ)

private def cover2ASpecs (k : Fin 7) : Cover2A :=
  match k.1 with
  | 0 =>
    { mask := 1256109, errIdx := 0, xW := "abab", yW := "aba",
      uvs :=
      [(0, 0), (40996, 0), (20504, 0), (1702581, 0), (1641093, 0), (1682087, 0), (1682084, 0),
       (1944295, 0), (1157668, 0), (1703613, 0), (1639041, 0), (20480, 0), (40960, 0),
       (1698469, 0), (1649317, 0), (524929, 0), (262466, 0), (66, 0), (129, 0), (1091620, 0),
       (2075623, 0)] }
  | 1 =>
    { mask := 1223891, errIdx := 0, xW := "abbAAbAbb", yW := "aabA",
      uvs :=
      [(0, 0), (294, 34), (537, 17), (18963, 17), (18720, 34), (158299, 17), (88484, 34),
       (258, 36), (513, 20), (18435, 0), (18432, 0), (22820, 34), (27163, 17), (2050, 0),
       (1025, 0), (69926, 34), (139801, 17), (18432, 36), (18435, 20), (513, 17), (258, 34)] }
  | 2 =>
    { mask := 6144, errIdx := 11, xW := "babAba", yW := "Baab",
      uvs :=
      [(34392, 72), (34428, 72), (24, 0), (4112, 0), (38520, 72), (4184, 65), (38400, 5),
       (34432, 5), (24, 65), (4632, 65), (38784, 5), (0, 0), (38400, 4097), (36736, 5),
       (1560, 65), (104060, 72), (135192, 0), (38490, 72), (4097, 0), (38424, 65), (57216, 5)] }
  | 3 =>
    { mask := 1266997, errIdx := 0, xW := "Bababbab", yW := "BABA",
      uvs :=
      [(0, 0), (1300, 0), (1304, 0), (132, 5), (72, 10), (1880, 66), (1876, 78), (1172, 5),
       (1880, 10), (1412, 5), (1400, 10), (1988, 95), (1848, 96), (524292, 260), (262152, 520),
       (1297, 0), (1298, 0), (262728, 66), (524868, 78), (708, 78), (520, 66)] }
  | 4 =>
    { mask := 393216, errIdx := 17, xW := "ababABaBa", yW := "bAAbb",
      uvs :=
      [(7872, 12), (67652, 0), (137800, 12), (32769, 0), (24258, 12), (2112, 0), (6720, 12),
       (37649, 9), (33297, 9), (98321, 17), (103121, 29), (67776, 20), (72384, 20), (99347, 17),
       (105168, 29), (37521, 29), (229521, 17), (0, 0), (367313, 29), (72384, 29), (115763, 17)] }
  | 5 =>
    { mask := 98304, errIdx := 15, xW := "BaabbaaBB", yW := "aaBaBA",
      uvs :=
      [(73897, 5), (65640, 129), (8193, 68), (108, 129), (73737, 68), (65600, 0), (8233, 5),
       (320, 0), (74281, 5), (1128, 129), (75777, 68), (8363, 5), (65537, 0), (26625, 68),
       (99432, 129), (0, 0), (40, 65537), (8193, 0), (77995, 5), (8233, 68), (65660, 129)] }
  | _ =>
    { mask := 1395531, errIdx := 0, xW := "ababAABABB", yW := "BaaBAB",
      uvs :=
      [(0, 0), (258, 132), (257, 72), (6, 132), (9, 72), (257, 24), (258, 20), (257, 16472),
       (258, 32916), (130, 20), (65, 24), (278, 132), (297, 72), (16640, 0), (33024, 0),
       (257, 17), (258, 18), (2369, 24), (1410, 20), (257, 0), (258, 0)] }

private theorem cover2A_comm_check (k : Fin 7) :
    let c := cover2ASpecs k
    evalWord22 c.xW * evalWord22 c.yW * (evalWord22 c.xW)⁻¹ * (evalWord22 c.yW)⁻¹ =
      evalWord22 "abaBAbaBAB" := by
  revert k
  decide +kernel

private theorem cover2A_even_check (k : Fin 7) (i : Fin 21) :
    localEvenWeight22 ((cover2ASpecs k).uvs.getD i.1 (0, 0)).1 = true ∧
      localEvenWeight22 ((cover2ASpecs k).uvs.getD i.1 (0, 0)).2 = true := by
  revert k i
  decide +kernel

private theorem cover2A_basis_check (k : Fin 7) (i : Fin 21) (j : Fin 22) :
    let c := cover2ASpecs k
    commMaskBit (evalWord22 c.xW) (evalWord22 c.yW)
        (c.uvs.getD i.1 (0, 0)).1 (c.uvs.getD i.1 (0, 0)).2 j =
      (((j.1 == 0) != (j.1 == i.1 + 1)) !=
        (c.mask.testBit i.1 && ((j.1 == 0) != (j.1 == c.errIdx.1 + 1)))) := by
  revert k i j
  decide +kernel

private theorem cover2A_mask_xor (i : Fin 21) :
    (List.finRange 7).foldl (fun acc (k : Fin 7) ↦ acc != (cover2ASpecs k).mask.testBit i.1)
      false = false := by
  revert i
  decide +kernel

private def coverForm (mask : ℕ) (w : Fin 22 → ZMod 2) : ZMod 2 :=
  ∑ i : Fin 21, ((mask.testBit i.1).toNat : ZMod 2) * w i.succ

private theorem sum_coverForm_eq_zero (w : Fin 22 → ZMod 2) :
    ∑ k : Fin 7, coverForm (cover2ASpecs k).mask w = 0 := by
  simp only [coverForm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_mul, ← foldl_xor_finRange_eq_sum, cover2A_mask_xor i]
  simp

private theorem rank20_cover_mem_commutatorSet (k : Fin 7) (w : Fin 22 → ZMod 2)
    (hw : IsEvenVec w) (hlk : coverForm (cover2ASpecs k).mask w = 0) :
    mkGMacHale w hw rep2A ∈ commutatorSet GMacHale := by
  let c := cover2ASpecs k
  have hcomm_M22 : ⁅wordToM22 c.xW, wordToM22 c.yW⁆ = rep2A := by
    apply Subtype.ext
    rw [rep2A_def, commutatorElement_def]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_wordToM22_eq]
    exact cover2A_comm_check k
  let u : Fin 22 → ZMod 2 := ∑ i : Fin 21, w i.succ • maskToVec (c.uvs.getD i.1 (0, 0)).1
  let v : Fin 22 → ZMod 2 := ∑ i : Fin 21, w i.succ • maskToVec (c.uvs.getD i.1 (0, 0)).2
  have hu : IsEvenVec u :=
    isEvenVec_sum Finset.univ _ fun i _ ↦
      isEvenVec_smul _ (isEvenVec_maskToVec_of_local _ (cover2A_even_check k i).1)
  have hv : IsEvenVec v :=
    isEvenVec_sum Finset.univ _ fun i _ ↦
      isEvenVec_smul _ (isEvenVec_maskToVec_of_local _ (cover2A_even_check k i).2)
  have hbit : ∀ a b d : Bool,
      ((a != (b && d)).toNat : ZMod 2) =
        (a.toNat : ZMod 2) + (b.toNat : ZMod 2) * (d.toNat : ZMod 2) := by
    decide
  have hcomm_vec : commVec (wordToM22 c.xW) (wordToM22 c.yW) u v = w := by
    dsimp only [u, v]
    rw [commVec_sum_smul]
    have hterm : ∀ i : Fin 21,
        commVec (wordToM22 c.xW) (wordToM22 c.yW)
            (maskToVec (c.uvs.getD i.1 (0, 0)).1) (maskToVec (c.uvs.getD i.1 (0, 0)).2) =
          evenBasisVec i +
            ((c.mask.testBit i.1).toNat : ZMod 2) • evenBasisVec c.errIdx := by
      intro i
      ext j
      rw [maskToVec_commVec_apply, cover2A_basis_check k i j, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, evenBasisVec_apply, evenBasisVec_apply]
      exact hbit _ _ _
    simp_rw [hterm, smul_add, Finset.sum_add_distrib, smul_smul]
    have hmul : ∀ i : Fin 21,
        (w i.succ * ((c.mask.testBit i.1).toNat : ZMod 2)) • evenBasisVec c.errIdx =
          (((c.mask.testBit i.1).toNat : ZMod 2) * w i.succ) • evenBasisVec c.errIdx := by
      intro i
      rw [mul_comm]
    simp_rw [hmul, ← Finset.sum_smul]
    change (∑ i : Fin 21, w i.succ • evenBasisVec i) +
      coverForm c.mask w • evenBasisVec c.errIdx = w
    rw [← eq_sum_evenBasisVec hw, hlk, zero_smul, add_zero]
  refine ⟨mkGMacHale u hu (wordToM22 c.xW), mkGMacHale v hv (wordToM22 c.yW), ?_⟩
  rw [commutatorElement_mkGMacHale, mkGMacHale_eq_iff]
  exact ⟨hcomm_vec, hcomm_M22⟩

private theorem rep2A_fiber_mem_commutatorSet :
    ∀ (w : Fin 22 → ZMod 2) (hw : IsEvenVec w),
      mkGMacHale w hw rep2A ∈ commutatorSet GMacHale := by
  intro w hw
  have hex : ∃ k : Fin 7, coverForm (cover2ASpecs k).mask w = 0 := by
    by_contra hnone
    push Not at hnone
    have hone : ∀ k : Fin 7, coverForm (cover2ASpecs k).mask w = 1 := fun k ↦ by
      have hnz : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact hnz _ (hnone k)
    have hsum1 : ∑ k : Fin 7, coverForm (cover2ASpecs k).mask w = 1 := by
      simp_rw [hone]
      decide
    have h01 : (0 : ZMod 2) = 1 := (sum_coverForm_eq_zero w).symm.trans hsum1
    revert h01
    decide
  obtain ⟨k, hk⟩ := hex
  exact rank20_cover_mem_commutatorSet k w hw hk

/-! ### 4. Main theorem for all nonidentity `M22` components -/

/-- Every element of `GMacHale` projecting to a nonidentity element of `M22` is a commutator
in `GMacHale`. -/
theorem mkGMacHale_mem_commutatorSet_of_ne_one (v : Fin 22 → ZMod 2) (hv : IsEvenVec v)
    {m : M22} (hm : m ≠ 1) :
    mkGMacHale v hv m ∈ commutatorSet GMacHale := by
  rcases exists_isConj_rep m with
    rfl | h2A | h3A | h4A | h5A | h6A | h8A | h8B | h11A | h11B
  · exact (hm rfl).elim
  · exact mem_commutatorSet_mkGMacHale_of_isConj h2A rep2A_fiber_mem_commutatorSet v hv
  · exact mem_commutatorSet_mkGMacHale_of_isConj h3A rep3A_fiber_mem_commutatorSet v hv
  · exact mem_commutatorSet_mkGMacHale_of_isConj h4A rep4A_fiber_mem_commutatorSet v hv
  · exact mem_commutatorSet_mkGMacHale_of_isConj h5A rep5A_fiber_mem_commutatorSet v hv
  · exact mem_commutatorSet_mkGMacHale_of_isConj h6A rep6A_fiber_mem_commutatorSet v hv
  · exact mem_commutatorSet_mkGMacHale_of_isConj h8A rep8A_fiber_mem_commutatorSet v hv
  · exact mem_commutatorSet_mkGMacHale_of_isConj h8B rep8B_fiber_mem_commutatorSet v hv
  · exact mem_commutatorSet_mkGMacHale_of_isConj h11A rep11A_fiber_mem_commutatorSet v hv
  · exact mem_commutatorSet_mkGMacHale_of_isConj h11B rep11B_fiber_mem_commutatorSet v hv

end Papers.arxiv_2509_17587
