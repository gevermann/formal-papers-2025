module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.CSPAlgBrutePass
public import Papers.arxiv_2505_17314.CSPAlgLinear

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 4.3(3): `O(m + n^k)` Polynomial-Aggregation CSP Algorithm for Arbitrary Families

Certifies the deterministic `O(m + n^k)` `Cslib.WordRAM` solver `bruteMaxCSPCode` for arbitrary
constraint families `F` and arbitrary weight `k : ℕ`, together with its `minCSP_k(F)` dual and its
`O(n^k)` duplicate-free set-instance corollary when `familyMaxArity F ≤ k` (`Theorem 4.3(3)`,
`article.tex:175, 481`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

private lemma finR_ne {R a b : ℕ} {ha : a < R} {hb : b < R} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin R) ≠ ⟨b, hb⟩ :=
  fun e ↦ h (congrArg Fin.val e)

private lemma upd_ne {R : ℕ} (rA rB : Fin R) (h : rA.val ≠ rB.val) (f : Fin R → ℕ) (v : ℕ) :
    Function.update f rB v rA = f rA :=
  Function.update_of_ne (fun e ↦ h (congrArg Fin.val e)) v f

private abbrev bruteReg {k W : ℕ} (i : ℕ) (hi : i < 18 := by decide) : Fin (18 + k + W) :=
  ⟨i, by omega⟩

private def brutePass1Body (F : ConstraintFamily) (k : ℕ) :
    Code .standard (18 + k + max (familyMaxArity F) k) :=
  let R := 18 + k + max (familyMaxArity F) k
  let rQ : Fin R := ⟨2, by omega⟩
  let rPtr : Fin R := ⟨3, by omega⟩
  let rP : Fin R := ⟨7, by omega⟩
  let rAr : Fin R := ⟨8, by omega⟩
  let rTmp : Fin R := ⟨15, by omega⟩
  let rOne : Fin R := ⟨16, by omega⟩
  .seq (.op (.load rP rPtr)) <|
  .seq (brutePredDispatchCode F k F.length le_rfl) <|
  .seq (finLookupCode rP rAr rTmp (deg1ArityFn F) F.length) <|
  .seq (.op (.bin .add rPtr rPtr rOne)) <|
  .seq (.op (.bin .add rPtr rPtr rAr)) <|
  .op (.bin .add rQ rQ rOne)

private def bruteEvalTuple (F : ConstraintFamily) (k : ℕ) :
    Code .standard (18 + k + max (familyMaxArity F) k) :=
  let R := 18 + k + max (familyMaxArity F) k
  let rP : Fin R := ⟨7, by omega⟩
  let rAr : Fin R := ⟨8, by omega⟩
  let rBest : Fin R := ⟨9, by omega⟩
  let rVal : Fin R := ⟨12, by omega⟩
  let rTmp : Fin R := ⟨15, by omega⟩
  .seq (.op (.const rP 0)) <|
  .seq (.op (.const rAr 0)) <|
  .seq (bruteMaskSumCode F k (List.range (2 ^ k))) <|
  .seq (.op (.bin .sub rVal rP rAr)) <|
  .branch (.lt rBest rVal) (.op (.copy rBest rVal)) (.op (.copy rTmp rTmp))

private def brutePass2Body (F : ConstraintFamily) (k : ℕ) :
    Code .standard (18 + k + max (familyMaxArity F) k) :=
  let R := 18 + k + max (familyMaxArity F) k
  let rN : Fin R := ⟨0, by omega⟩
  let rQ : Fin R := ⟨2, by omega⟩
  let rFlag : Fin R := ⟨10, by omega⟩
  let rCode : Fin R := ⟨11, by omega⟩
  let rTmp : Fin R := ⟨15, by omega⟩
  let rOne : Fin R := ⟨16, by omega⟩
  let uReg (i : Fin k) : Fin R := ⟨18 + i.val, by omega⟩
  let uSrc (i : ℕ) : Fin R := ⟨if i < k then 18 + i else 0, by split_ifs <;> omega⟩
  .seq (.op (.copy rCode rQ)) <|
  .seq (padDecodeCode rCode rN uReg) <|
  .seq (checkStrictCode rFlag uSrc k) <|
  .seq (.branch (.eq rFlag rOne) (bruteEvalTuple F k) (.op (.copy rTmp rTmp))) <|
  .op (.bin .add rQ rQ rOne)

/-- Full `O(m + n^k)` `Code .standard` solver for `maxCSPVal k Φ` (`1 ≤ k`), placing the answer in
register `17`. -/
def bruteMaxCSPCode (F : ConstraintFamily) (k : ℕ) :
    Code .standard (18 + k + max (familyMaxArity F) k) :=
  let R := 18 + k + max (familyMaxArity F) k
  let rN : Fin R := bruteReg 0
  let rM : Fin R := bruteReg 1
  let rQ : Fin R := bruteReg 2
  let rPtr : Fin R := bruteReg 3
  let rB : Fin R := bruteReg 4
  let rBasePos : Fin R := bruteReg 5
  let rBaseNeg : Fin R := bruteReg 6
  let rBest : Fin R := bruteReg 9
  let rCode : Fin R := bruteReg 11
  let rVal : Fin R := bruteReg 12
  let rTmp : Fin R := bruteReg 15
  let rOne : Fin R := bruteReg 16
  let rAns : Fin R := bruteReg 17
  let mainBranch : Code .standard R :=
    .seq (.op (.bin .add rB rN rOne)) <|
    .seq (.op (.const rTmp 0)) <|
    .seq (.op (.load rBasePos rTmp)) <|
    .seq (.op (.bin .add rBasePos rBasePos rOne)) <|
    .seq (powRegCode rCode rB k) <|
    .seq (.op (.bin .add rBaseNeg rBasePos rCode)) <|
    .seq (.op (.const rQ 0)) <|
    .seq (.op (.const rPtr 3)) <|
    .seq (.loop (.lt rQ rM) (brutePass1Body F k)) <|
    .seq (powRegCode rPtr rN k) <|
    .seq (.op (.const rQ 0)) <|
    .seq (.op (.const rBest 0)) <|
    .seq (.loop (.lt rQ rPtr) (brutePass2Body F k)) <|
    .op (.copy rAns rBest)
  .seq (.op (.const rOne 1)) <|
  .seq (.op (.load rN rOne)) <|
  .seq (.op (.const rTmp 2)) <|
  .seq (.op (.load rM rTmp)) <|
  .seq (.op (.const rVal k)) <|
  .branch (.lt rN rVal)
    (.op (.const rAns 0))
    mainBranch

private def BruteP1 {F : ConstraintFamily} (k : ℕ) (Φ : CSPInstance F)
    (s : Data (18 + k + max (familyMaxArity F) k)) : Prop :=
  let R := 18 + k + max (familyMaxArity F) k
  let inp := encodeCSPInstance Φ
  let basePos := inp.length + 1
  let baseNeg := basePos + (Φ.n + 1) ^ k
  let q := s.regs ⟨2, by omega⟩
  q ≤ Φ.constraints.length ∧
  (∀ a < basePos, s.mem a = (Data.init inp : Data R).mem a) ∧
  (∀ addr < (Φ.n + 1) ^ k,
    s.mem (basePos + addr) = brutePosCell k (Φ.constraints.take q) addr) ∧
  (∀ addr < (Φ.n + 1) ^ k,
    s.mem (baseNeg + addr) = bruteNegCell k (Φ.constraints.take q) addr) ∧
  s.regs ⟨0, by omega⟩ = Φ.n ∧ s.regs ⟨1, by omega⟩ = Φ.constraints.length ∧
  s.regs ⟨3, by omega⟩ = constraintPtr Φ q ∧ s.regs ⟨4, by omega⟩ = Φ.n + 1 ∧
  s.regs ⟨5, by omega⟩ = basePos ∧ s.regs ⟨6, by omega⟩ = baseNeg ∧
  s.regs ⟨16, by omega⟩ = 1

private def BruteP2 {F : ConstraintFamily} (k : ℕ) (Φ : CSPInstance F)
    (s : Data (18 + k + max (familyMaxArity F) k)) : Prop :=
  let inp := encodeCSPInstance Φ
  let basePos := inp.length + 1
  let baseNeg := basePos + (Φ.n + 1) ^ k
  let q := s.regs ⟨2, by omega⟩
  q ≤ Φ.n ^ k ∧
  (∀ addr < (Φ.n + 1) ^ k, s.mem (basePos + addr) = brutePosCell k Φ.constraints addr) ∧
  (∀ addr < (Φ.n + 1) ^ k, s.mem (baseNeg + addr) = bruteNegCell k Φ.constraints addr) ∧
  s.regs ⟨0, by omega⟩ = Φ.n ∧ s.regs ⟨3, by omega⟩ = Φ.n ^ k ∧
  s.regs ⟨4, by omega⟩ = Φ.n + 1 ∧ s.regs ⟨5, by omega⟩ = basePos ∧
  s.regs ⟨6, by omega⟩ = baseNeg ∧ s.regs ⟨16, by omega⟩ = 1 ∧
  s.regs ⟨9, by omega⟩ ≤ maxCSPVal k Φ ∧
  ∀ S (hS : S ∈ (Finset.univ : Finset (Fin Φ.n)).powersetCard k),
    padBaseCode Φ.n (fun i : Fin k ↦ ((S.sort (· ≤ ·))[i.val]'(by
      rw [Finset.length_sort, (Finset.mem_powersetCard.mp hS).2]; exact i.isLt)).val) < q →
    Φ.eval (fun u ↦ decide (u ∈ S)) ≤ s.regs ⟨9, by omega⟩

private def bruteTopCap (F : ConstraintFamily) (k : ℕ) (Φ : CSPInstance F) : ℕ :=
  (2 ^ k * 4 ^ familyMaxArity F + familyMaxArity F + F.length + k + 20) * 4 * (Φ.scale + 3) ^ k

private lemma brute_arith_bounds {F : ConstraintFamily} {k : ℕ} (hk : 1 ≤ k) (Φ : CSPInstance F) :
    (familyMaxArity F + F.length + k + 20) * 4 ≤
      (2 ^ k * 4 ^ familyMaxArity F + familyMaxArity F + F.length + k + 20) * 4 *
        (Φ.scale + 3) ^ k ∧
    Φ.n + Φ.constraints.length + 1 ≤
      (2 ^ k * 4 ^ familyMaxArity F + familyMaxArity F + F.length + k + 20) * 4 *
        (Φ.scale + 3) ^ k ∧
    ((encodeCSPInstance Φ).length + 1 + (Φ.n + 1) ^ k) + (Φ.n + 1) ^ k ≤
      (2 ^ k * 4 ^ familyMaxArity F + familyMaxArity F + F.length + k + 20) * 4 *
        (Φ.scale + 3) ^ k ∧
    Φ.n ^ k ≤
      (2 ^ k * 4 ^ familyMaxArity F + familyMaxArity F + F.length + k + 20) * 4 *
        (Φ.scale + 3) ^ k ∧
    ((encodeCSPInstance Φ).length + 1 + (Φ.n + 1) ^ k) + (Φ.n + 1) ^ k +
      4 ^ familyMaxArity F * Φ.constraints.length + 2 ^ familyMaxArity F +
      max (familyMaxArity F) k + F.length + 10 ≤
      (2 ^ k * 4 ^ familyMaxArity F + familyMaxArity F + F.length + k + 20) * 4 *
        (Φ.scale + 3) ^ k ∧
    ((encodeCSPInstance Φ).length + 1 + (Φ.n + 1) ^ k) + (Φ.n + 1) ^ k +
      2 ^ k * (4 ^ familyMaxArity F * Φ.constraints.length) + 10 ≤
      (2 ^ k * 4 ^ familyMaxArity F + familyMaxArity F + F.length + k + 20) * 4 *
        (Φ.scale + 3) ^ k := by
  let W := max (familyMaxArity F) k; let n := Φ.n; let m := Φ.constraints.length
  let R_max := familyMaxArity F; let inp := encodeCSPInstance Φ
  let basePos := inp.length + 1; let baseNeg := basePos + (n + 1) ^ k
  let B_top := bruteTopCap F k Φ
  change (R_max + F.length + k + 20) * 4 ≤ B_top ∧
    n + m + 1 ≤ B_top ∧
    baseNeg + (n + 1) ^ k ≤ B_top ∧
    n ^ k ≤ B_top ∧
    baseNeg + (n + 1) ^ k + 4 ^ R_max * m + 2 ^ R_max + W + F.length + 10 ≤ B_top ∧
    baseNeg + (n + 1) ^ k + 2 ^ k * (4 ^ R_max * m) + 10 ≤ B_top
  have hpow_ge1 : Φ.scale + 3 ≤ (Φ.scale + 3) ^ k := by
    calc Φ.scale + 3 = (Φ.scale + 3) ^ 1 := (pow_one _).symm
      _ ≤ (Φ.scale + 3) ^ k := Nat.pow_le_pow_right (by omega) hk
  have hsc_ge : n + m + F.length + R_max + 3 ≤ Φ.scale := le_rfl
  have hlen_le : inp.length ≤ 2 + (R_max + 1) * m := length_encodeCSPInstance_le Φ
  have hn1_pow_le : (n + 1) ^ k ≤ (Φ.scale + 3) ^ k := Nat.pow_le_pow_left (by omega) k
  have hnk_le_pow : n ^ k ≤ (Φ.scale + 3) ^ k := Nat.pow_le_pow_left (by omega) k
  have hpow_pos : 3 ≤ (Φ.scale + 3) ^ k := le_trans (by omega) hpow_ge1
  have hA : (R_max + F.length + k + 20) * 4 * (Φ.scale + 3) ^ k +
      (2 ^ k * 4 ^ R_max) * 4 * (Φ.scale + 3) ^ k = B_top := by
    dsimp only [B_top, bruteTopCap]; ring
  have hB_ge_pow : (R_max + F.length + k + 20) * 4 * (Φ.scale + 3) ^ k ≤ B_top := by omega
  have hB_ge_lin : (R_max + F.length + k + 20) * 4 ≤ B_top :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans hB_ge_pow
  have hbn_end_le : baseNeg + (n + 1) ^ k ≤ (R_max + 4) * (Φ.scale + 3) ^ k := by
    have hinp_le : basePos ≤ (R_max + 2) * (Φ.scale + 3) := by
      have hm_le : m ≤ Φ.scale + 3 := by omega
      have h1 : (R_max + 1) * m ≤ (R_max + 1) * (Φ.scale + 3) := Nat.mul_le_mul_left _ hm_le
      calc basePos ≤ (2 + (R_max + 1) * m) + 1 := by dsimp only [basePos]; omega
        _ ≤ 3 + (R_max + 1) * (Φ.scale + 3) := by omega
        _ ≤ (Φ.scale + 3) + (R_max + 1) * (Φ.scale + 3) := by omega
        _ = (R_max + 2) * (Φ.scale + 3) := by ring
    have hinp_pow : basePos ≤ (R_max + 2) * (Φ.scale + 3) ^ k :=
      hinp_le.trans (Nat.mul_le_mul_left _ hpow_ge1)
    dsimp only [baseNeg]
    calc basePos + (n + 1) ^ k + (n + 1) ^ k
        ≤ (R_max + 2) * (Φ.scale + 3) ^ k + (Φ.scale + 3) ^ k + (Φ.scale + 3) ^ k := by omega
      _ = (R_max + 4) * (Φ.scale + 3) ^ k := by ring
  have hbn_le_B : baseNeg + (n + 1) ^ k ≤ (R_max + F.length + k + 20) * (Φ.scale + 3) ^ k :=
    hbn_end_le.trans (Nat.mul_le_mul_right _ (by omega))
  have hm_pow : m ≤ (Φ.scale + 3) ^ k := (by omega : m ≤ Φ.scale + 3).trans hpow_ge1
  have h4m : 4 ^ R_max * m ≤ 4 ^ R_max * (Φ.scale + 3) ^ k := Nat.mul_le_mul_left _ hm_pow
  have h2k4R : 4 ^ R_max ≤ 2 ^ k * 4 ^ R_max := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
  have h4R_pow : 4 ^ R_max * (Φ.scale + 3) ^ k ≤ (2 ^ k * 4 ^ R_max) * (Φ.scale + 3) ^ k :=
    Nat.mul_le_mul_right _ h2k4R
  have h2R_le : 2 ^ R_max ≤ 4 ^ R_max * (Φ.scale + 3) ^ k :=
    (Nat.pow_le_pow_left (by decide) R_max).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hW_le : W ≤ R_max + k := by dsimp [W]; omega
  have hlin_pow : W + F.length + 10 ≤ (R_max + F.length + k + 20) * (Φ.scale + 3) ^ k :=
    (by omega : W + F.length + 10 ≤ R_max + F.length + k + 20).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have hmul_2k : 2 ^ k * (4 ^ R_max * m) ≤ (2 ^ k * 4 ^ R_max) * (Φ.scale + 3) ^ k := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hm_pow
  have h10_pow : 10 ≤ (R_max + F.length + k + 20) * (Φ.scale + 3) ^ k :=
    (by omega : 10 ≤ R_max + F.length + k + 20).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hnm1 : n + m + 1 ≤ (R_max + F.length + k + 20) * (Φ.scale + 3) ^ k :=
    (by omega : n + m + 1 ≤ (Φ.scale + 3) ^ k).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hnk_B : n ^ k ≤ (R_max + F.length + k + 20) * (Φ.scale + 3) ^ k :=
    hnk_le_pow.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hX : 2 * ((R_max + F.length + k + 20) * (Φ.scale + 3) ^ k) ≤
      (R_max + F.length + k + 20) * 4 * (Φ.scale + 3) ^ k := by
    have : 2 * ((R_max + F.length + k + 20) * (Φ.scale + 3) ^ k) =
        (R_max + F.length + k + 20) * 2 * (Φ.scale + 3) ^ k := by ring
    rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))
  have hY : 2 * ((2 ^ k * 4 ^ R_max) * (Φ.scale + 3) ^ k) ≤
      (2 ^ k * 4 ^ R_max) * 4 * (Φ.scale + 3) ^ k := by
    have : 2 * ((2 ^ k * 4 ^ R_max) * (Φ.scale + 3) ^ k) =
        (2 ^ k * 4 ^ R_max) * 2 * (Φ.scale + 3) ^ k := by ring
    rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))
  refine ⟨hB_ge_lin, by omega, by omega, by omega, by omega, by omega⟩

private lemma exec_brutePass1Body {F : ConstraintFamily} {k w : ℕ} (hk : 1 ≤ k)
    (Φ : CSPInstance F)
    (hfit : Fits w ((2 ^ k * 4 ^ familyMaxArity F + familyMaxArity F + F.length + k + 20) * 4 *
      (Φ.scale + 3) ^ k))
    (s : Data (18 + k + max (familyMaxArity F) k))
    (hP1 : BruteP1 k Φ s)
    (hlt_q : s.regs ⟨2, by omega⟩ < s.regs ⟨1, by omega⟩) :
    let W := max (familyMaxArity F) k
    let T_sub := 2 * (W * (5 * W + 1) + 1) + 6 * W + 2 * k + 20
    let C_p1 := 2 ^ familyMaxArity F * T_sub + 12 * F.length + 30
    ∃ t : Data (18 + k + W),
      ExecWithin w (brutePass1Body F k) s t (C_p1 - 2) ∧
      BruteP1 k Φ t ∧ t.regs ⟨2, by omega⟩ = s.regs ⟨2, by omega⟩ + 1 := by
  extract_lets W T_sub C_p1
  let R := 18 + k + W; let n := Φ.n; let m := Φ.constraints.length
  let R_max := familyMaxArity F; let inp := encodeCSPInstance Φ
  let basePos := inp.length + 1; let baseNeg := basePos + (n + 1) ^ k
  let B_top := bruteTopCap F k Φ
  have hb_fits : ∀ v ≤ B_top, Fits w v := fun _ hv ↦ hfit.of_le hv
  obtain ⟨hB_lin, hnm1_B, hbn_B, _, hdisp_B, _⟩ := brute_arith_bounds hk Φ
  change (R_max + F.length + k + 20) * 4 ≤ B_top at hB_lin
  change n + m + 1 ≤ B_top at hnm1_B
  change basePos + (n + 1) ^ k + (n + 1) ^ k ≤ B_top at hbn_B
  change baseNeg + (n + 1) ^ k + 4 ^ R_max * m + 2 ^ R_max + W + F.length + 10 ≤ B_top at hdisp_B
  let rN : Fin R := ⟨0, by omega⟩
  let rM : Fin R := ⟨1, by omega⟩
  let rQ : Fin R := ⟨2, by omega⟩
  let rPtr : Fin R := ⟨3, by omega⟩
  let rB : Fin R := ⟨4, by omega⟩
  let rBasePos : Fin R := ⟨5, by omega⟩
  let rBaseNeg : Fin R := ⟨6, by omega⟩
  let rP : Fin R := ⟨7, by omega⟩
  let rAr : Fin R := ⟨8, by omega⟩
  let rTmp : Fin R := ⟨15, by omega⟩
  let rOne : Fin R := ⟨16, by omega⟩
  obtain ⟨_, hs_in, hs_pos, hs_neg, hs_n, hs_m, hs_ptr, hs_b, hs_bp, hs_bn, hs_one⟩ := hP1
  change ∀ a < basePos, s.mem a = (Data.init inp : Data R).mem a at hs_in
  change ∀ addr < (n + 1) ^ k, s.mem (basePos + addr) =
    brutePosCell k (Φ.constraints.take (s.regs rQ)) addr at hs_pos
  change ∀ addr < (n + 1) ^ k, s.mem (baseNeg + addr) =
    bruteNegCell k (Φ.constraints.take (s.regs rQ)) addr at hs_neg
  change s.regs rN = n at hs_n
  change s.regs rM = m at hs_m
  change s.regs rPtr = constraintPtr Φ (s.regs rQ) at hs_ptr
  change s.regs rB = n + 1 at hs_b
  change s.regs rBasePos = basePos at hs_bp
  change s.regs rBaseNeg = baseNeg at hs_bn
  change s.regs rOne = 1 at hs_one
  let q := s.regs rQ
  have hq : q < m := by rwa [hs_m] at hlt_q
  let c := Φ.constraints[q]'hq
  have hptr_end : constraintPtr Φ q + 1 + (F[c.predIdx]).arity ≤ basePos := by
    change constraintPtr Φ q + 1 + (F[(Φ.constraints[q]'hq).predIdx]).arity ≤
      (encodeCSPInstance Φ).length + 1
    rw [← constraintPtr_succ Φ hq]
    exact constraintPtr_le_length Φ (Nat.succ_le_of_lt hq)
  let a1 := s.set rP c.predIdx.val
  have ea1 : ExecWithin (B := .standard) w (.op (.load rP rPtr)) s a1 1 := by
    have hm : s.mem (s.regs rPtr) = c.predIdx.val := by
      rw [hs_ptr, hs_in _ (by dsimp only [q] at hptr_end; omega)]
      exact (init_mem_constraintPtr Φ hq).1
    rw [show a1 = s.set rP (s.mem (s.regs rPtr)) by rw [hm]]; exact ExecWithin.load
  have hfit_disp : Fits w (baseNeg + (n + 1) ^ k + 4 ^ R_max * m + 2 ^ R_max + W +
      F.length + 10) := hb_fits _ hdisp_B
  obtain ⟨a2, ea2, ha2_pos, ha2_neg, ha2_out, ha2_f⟩ :=
    exec_brutePredDispatchCode c basePos baseNeg (4 ^ R_max * m) le_rfl
      F.length le_rfl c.predIdx.isLt a1
      (by
        simp only [a1, Data.set_regs, upd_ne ⟨3, by omega⟩ rP (by simp [rP])]
        change s.regs rPtr + 1 + (F[c.predIdx]).arity ≤ basePos
        rw [hs_ptr]; exact hptr_end)
      hfit_disp
      (by
        change a1.regs rN = n
        simp only [a1, Data.set_regs, upd_ne rN rP (by simp [rN, rP])]; exact hs_n)
      (by
        change a1.regs rB = n + 1
        simp only [a1, Data.set_regs, upd_ne rB rP (by simp [rB, rP])]; exact hs_b)
      (by
        change a1.regs rBasePos = basePos
        simp only [a1, Data.set_regs, upd_ne rBasePos rP (by simp [rBasePos, rP])]; exact hs_bp)
      (by
        change a1.regs rBaseNeg = baseNeg
        simp only [a1, Data.set_regs, upd_ne rBaseNeg rP (by simp [rBaseNeg, rP])]; exact hs_bn)
      (by simp [a1, rP])
      (fun j ↦ by
        simp only [a1, Data.set_mem, Data.set_regs, upd_ne ⟨3, by omega⟩ rP (by simp [rP])]
        change s.mem (s.regs rPtr + 1 + j.val) = (c.vars j).val
        rw [hs_ptr, hs_in _ (by have := j.isLt; dsimp only [q] at hptr_end; omega)]
        exact (init_mem_constraintPtr Φ hq).2 j)
      (fun addr ha ↦ by
        simp only [a1, Data.set_mem, hs_pos addr ha]
        have hle := (brutePosNegCell_le k (Φ.constraints.take q) addr).1
        rw [List.length_take, Nat.min_eq_left hq.le] at hle
        have hq1 : q + 1 ≤ m := Nat.succ_le_of_lt hq
        have hmul : 4 ^ R_max * q + 4 ^ R_max ≤ 4 ^ R_max * m := by
          calc 4 ^ R_max * q + 4 ^ R_max = 4 ^ R_max * (q + 1) := by ring
            _ ≤ 4 ^ R_max * m := Nat.mul_le_mul_left _ hq1
        change brutePosCell k (Φ.constraints.take q) addr + 4 ^ R_max ≤ 4 ^ R_max * m
        change brutePosCell k (Φ.constraints.take q) addr ≤ 4 ^ R_max * q at hle
        omega)
      (fun addr ha ↦ by
        simp only [a1, Data.set_mem, hs_neg addr ha]
        have hle := (brutePosNegCell_le k (Φ.constraints.take q) addr).2
        rw [List.length_take, Nat.min_eq_left hq.le] at hle
        have hq1 : q + 1 ≤ m := Nat.succ_le_of_lt hq
        have hmul : 4 ^ R_max * q + 4 ^ R_max ≤ 4 ^ R_max * m := by
          calc 4 ^ R_max * q + 4 ^ R_max = 4 ^ R_max * (q + 1) := by ring
            _ ≤ 4 ^ R_max * m := Nat.mul_le_mul_left _ hq1
        change bruteNegCell k (Φ.constraints.take q) addr + 4 ^ R_max ≤ 4 ^ R_max * m
        change bruteNegCell k (Φ.constraints.take q) addr ≤ 4 ^ R_max * q at hle
        omega)
  have ha2_p : a2.regs rP = c.predIdx.val :=
    (ha2_f rP (by dsimp [rP]; omega) (by simp [rP])).trans (by simp [a1])
  obtain ⟨a3, ea3, ha3_mem, ha3_ar, ha3_f⟩ :=
    exec_finLookupCode (w := w) rP rAr rTmp (deg1ArityFn F) F.length a2
      (finR_ne (by decide)) (finR_ne (by decide)) (finR_ne (by decide))
      (by rw [ha2_p]; exact c.predIdx.isLt)
      (hb_fits F.length (by omega))
      (fun j _ ↦ by
        have : deg1ArityFn F j ≤ R_max := deg1ArityFn_le F j
        exact hb_fits _ (by omega))
  have har_eq : deg1ArityFn F c.predIdx.val = (F[c.predIdx]).arity :=
    deg1ArityFn_of_lt F c.predIdx.isLt
  rw [ha2_p, har_eq] at ha3_ar
  have ha3_low : ∀ reg : Fin R, reg.val < 18 →
      reg.val ∉ ({7, 8, 11, 12, 13, 14, 15} : Finset ℕ) → a3.regs reg = s.regs reg :=
    fun reg hlt hnot ↦ by
      rw [ha3_f reg (fun e ↦ hnot (by rw [e]; simp [rAr]))
        (fun e ↦ hnot (by rw [e]; simp [rTmp])),
        ha2_f reg (by omega)
          (fun hm ↦ hnot (by simp only [Finset.mem_insert,
            Finset.mem_singleton] at hm ⊢; omega))]
      have hne7 : reg ≠ rP := fun e ↦ hnot (by rw [e]; simp [rP])
      simp [a1, Function.update_of_ne hne7]
  let a4 := a3.set rPtr (constraintPtr Φ q + 1)
  let a5 := a4.set rPtr (constraintPtr Φ (q + 1))
  let t := a5.set rQ (q + 1)
  have ea4 : ExecWithin w (.op (.bin .add rPtr rPtr rOne)) a3 a4 1 := by
    have hev : BinOp.add.eval (a3.regs rPtr) (a3.regs rOne) = constraintPtr Φ q + 1 := by
      rw [ha3_low rPtr (by simp [rPtr]) (by simp [rPtr]),
        ha3_low rOne (by simp [rOne]) (by simp [rOne]), hs_ptr, hs_one]; rfl
    have hf : Fits w (BinOp.add.eval (a3.regs rPtr) (a3.regs rOne)) := by
      rw [hev]; exact hb_fits _ (by omega)
    simpa only [a4, hev] using (ExecWithin.bin hf : ExecWithin w _ a3 _ 1)
  have ea5 : ExecWithin w (.op (.bin .add rPtr rPtr rAr)) a4 a5 1 := by
    have hev : BinOp.add.eval (a4.regs rPtr) (a4.regs rAr) = constraintPtr Φ (q + 1) := by
      dsimp only [c] at ha3_ar
      simp [a4, upd_ne rAr rPtr (by simp [rAr, rPtr]), ha3_ar,
        constraintPtr_succ Φ hq, BinOp.eval]
    have hf : Fits w (BinOp.add.eval (a4.regs rPtr) (a4.regs rAr)) := by
      rw [hev]
      have hle : constraintPtr Φ (q + 1) ≤ basePos :=
        constraintPtr_le_length Φ (Nat.succ_le_of_lt hq)
      exact hb_fits _ (by omega)
    simpa only [a5, hev] using (ExecWithin.bin hf : ExecWithin w _ a4 _ 1)
  have et : ExecWithin w (.op (.bin .add rQ rQ rOne)) a5 t 1 := by
    have hev : BinOp.add.eval (a5.regs rQ) (a5.regs rOne) = q + 1 := by
      simp only [a5, a4, Data.set_regs,
        upd_ne rQ rPtr (by simp [rQ, rPtr]), upd_ne rOne rPtr (by simp [rOne, rPtr])]
      rw [ha3_low rQ (by simp [rQ]) (by simp [rQ]),
        ha3_low rOne (by simp [rOne]) (by simp [rOne]), hs_one]; rfl
    have hf : Fits w (BinOp.add.eval (a5.regs rQ) (a5.regs rOne)) := by
      rw [hev]; exact hb_fits _ (by omega)
    simpa only [t, hev] using (ExecWithin.bin hf : ExecWithin w _ a5 _ 1)
  have htake_succ : Φ.constraints.take (q + 1) = Φ.constraints.take q ++ [c] :=
    List.take_succ_eq_append_getElem hq
  refine ⟨t, (ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq et))))).mono
      (by dsimp [C_p1, T_sub, W]; omega),
    ⟨by change t.regs rQ ≤ m
        simp only [t, Data.set_regs, Function.update_self]; exact Nat.succ_le_of_lt hq,
      fun a ha ↦ by
        change a < basePos at ha
        simp only [t, a5, a4, Data.set_mem, ha3_mem]
        rw [ha2_out a (by omega) (by dsimp only [baseNeg]; omega)]; exact hs_in a ha,
      fun addr haddr ↦ by
        change addr < (n + 1) ^ k at haddr
        change t.mem (basePos + addr) = brutePosCell k (Φ.constraints.take (t.regs rQ)) addr
        have htrq : t.regs rQ = q + 1 := by simp [t]
        have hsp : s.mem (basePos + addr) = brutePosCell k (Φ.constraints.take q) addr :=
          hs_pos addr haddr
        rw [htrq, htake_succ]
        simp only [t, a5, a4, Data.set_mem, ha3_mem, ha2_pos addr haddr, a1,
          hsp, brutePosCell_append, brutePosCell_cons, brutePosCell_nil, add_zero],
      fun addr haddr ↦ by
        change addr < (n + 1) ^ k at haddr
        change t.mem (baseNeg + addr) = bruteNegCell k (Φ.constraints.take (t.regs rQ)) addr
        have htrq : t.regs rQ = q + 1 := by simp [t]
        have hsn : s.mem (baseNeg + addr) = bruteNegCell k (Φ.constraints.take q) addr :=
          hs_neg addr haddr
        rw [htrq, htake_succ]
        simp only [t, a5, a4, Data.set_mem, ha3_mem, ha2_neg addr haddr, a1,
          hsn, bruteNegCell_append, bruteNegCell_cons, bruteNegCell_nil, add_zero],
      by
        change t.regs rN = n
        simp only [t, a5, a4, Data.set_regs,
          upd_ne rN rQ (by simp [rN, rQ]), upd_ne rN rPtr (by simp [rN, rPtr])]
        exact (ha3_low rN (by simp [rN]) (by simp [rN])).trans hs_n,
      by
        change t.regs rM = m
        simp only [t, a5, a4, Data.set_regs,
          upd_ne rM rQ (by simp [rM, rQ]), upd_ne rM rPtr (by simp [rM, rPtr])]
        exact (ha3_low rM (by simp [rM]) (by simp [rM])).trans hs_m,
      by change t.regs rPtr = constraintPtr Φ (t.regs rQ)
         simp [t, a5, upd_ne rPtr rQ (by simp [rPtr, rQ])],
      by
        change t.regs rB = n + 1
        simp only [t, a5, a4, Data.set_regs,
          upd_ne rB rQ (by simp [rB, rQ]), upd_ne rB rPtr (by simp [rB, rPtr])]
        exact (ha3_low rB (by simp [rB]) (by simp [rB])).trans hs_b,
      by
        change t.regs rBasePos = basePos
        simp only [t, a5, a4, Data.set_regs,
          upd_ne rBasePos rQ (by simp [rBasePos, rQ]),
          upd_ne rBasePos rPtr (by simp [rBasePos, rPtr])]
        exact (ha3_low rBasePos (by simp [rBasePos]) (by simp [rBasePos])).trans hs_bp,
      by
        change t.regs rBaseNeg = baseNeg
        simp only [t, a5, a4, Data.set_regs,
          upd_ne rBaseNeg rQ (by simp [rBaseNeg, rQ]),
          upd_ne rBaseNeg rPtr (by simp [rBaseNeg, rPtr])]
        exact (ha3_low rBaseNeg (by simp [rBaseNeg]) (by simp [rBaseNeg])).trans hs_bn,
      by
        change t.regs rOne = 1
        simp only [t, a5, a4, Data.set_regs,
          upd_ne rOne rQ (by simp [rOne, rQ]), upd_ne rOne rPtr (by simp [rOne, rPtr])]
        exact (ha3_low rOne (by simp [rOne]) (by simp [rOne])).trans hs_one⟩,
    by change t.regs rQ = q + 1; simp [t]⟩

private lemma exec_brutePass2Body {F : ConstraintFamily} {k w : ℕ} (hk : 1 ≤ k)
    (Φ : CSPInstance F) (hn_pos : 0 < Φ.n)
    (hfit : Fits w ((2 ^ k * 4 ^ familyMaxArity F + familyMaxArity F + F.length + k + 20) * 4 *
      (Φ.scale + 3) ^ k))
    (s : Data (18 + k + max (familyMaxArity F) k))
    (hP2 : BruteP2 k Φ s)
    (hlt_q : s.regs ⟨2, by omega⟩ < s.regs ⟨3, by omega⟩) :
    let W := max (familyMaxArity F) k
    let T_mk := 2 * (k * (5 * k + 1) + 1) + 7 * k + 15
    let C_p2 := 2 ^ k * T_mk + 5 * k + 30
    ∃ t : Data (18 + k + W),
      ExecWithin w (brutePass2Body F k) s t (C_p2 - 2) ∧
      BruteP2 k Φ t ∧ t.regs ⟨2, by omega⟩ = s.regs ⟨2, by omega⟩ + 1 := by
  extract_lets W T_mk C_p2
  let R := 18 + k + W; let n := Φ.n; let m := Φ.constraints.length
  let R_max := familyMaxArity F; let inp := encodeCSPInstance Φ
  let basePos := inp.length + 1; let baseNeg := basePos + (n + 1) ^ k
  let B_top := bruteTopCap F k Φ
  have hb_fits : ∀ v ≤ B_top, Fits w v := fun _ hv ↦ hfit.of_le hv
  obtain ⟨hB_lin, hnm1_B, _, hnk_B, _, hmk_B⟩ := brute_arith_bounds hk Φ
  change (R_max + F.length + k + 20) * 4 ≤ B_top at hB_lin
  change n + m + 1 ≤ B_top at hnm1_B
  change n ^ k ≤ B_top at hnk_B
  change baseNeg + (n + 1) ^ k + 2 ^ k * (4 ^ R_max * m) + 10 ≤ B_top at hmk_B
  let rN : Fin R := ⟨0, by omega⟩
  let rQ : Fin R := ⟨2, by omega⟩
  let rPtr : Fin R := ⟨3, by omega⟩
  let rB : Fin R := ⟨4, by omega⟩
  let rBasePos : Fin R := ⟨5, by omega⟩
  let rBaseNeg : Fin R := ⟨6, by omega⟩
  let rP : Fin R := ⟨7, by omega⟩
  let rAr : Fin R := ⟨8, by omega⟩
  let rBest : Fin R := ⟨9, by omega⟩
  let rFlag : Fin R := ⟨10, by omega⟩
  let rCode : Fin R := ⟨11, by omega⟩
  let rVal : Fin R := ⟨12, by omega⟩
  let rTmp : Fin R := ⟨15, by omega⟩
  let rOne : Fin R := ⟨16, by omega⟩
  let uReg (i : Fin k) : Fin R := ⟨18 + i.val, by omega⟩
  let uSrc (i : ℕ) : Fin R := ⟨if i < k then 18 + i else 0, by split_ifs <;> omega⟩
  obtain ⟨_, hs_pos, hs_neg, hs_n, hs_ptr, hs_b, hs_bp, hs_bn, hs_one, hs_best_le, hs_dom⟩ := hP2
  change ∀ addr < (n + 1) ^ k, s.mem (basePos + addr) = brutePosCell k Φ.constraints addr at hs_pos
  change ∀ addr < (n + 1) ^ k, s.mem (baseNeg + addr) = bruteNegCell k Φ.constraints addr at hs_neg
  change s.regs rN = n at hs_n
  change s.regs rPtr = n ^ k at hs_ptr
  change s.regs rB = n + 1 at hs_b
  change s.regs rBasePos = basePos at hs_bp
  change s.regs rBaseNeg = baseNeg at hs_bn
  change s.regs rOne = 1 at hs_one
  change s.regs rBest ≤ maxCSPVal k Φ at hs_best_le
  let q := s.regs rQ
  have hq : q < n ^ k := by rwa [hs_ptr] at hlt_q
  let s1 := s.set rCode q
  have es1 : ExecWithin (B := .standard) w (.op (.copy rCode rQ)) s s1 1 := ExecWithin.copy
  obtain ⟨s2, es2, hs2_mem, hs2_u, hs2_f⟩ :=
    exec_padDecodeCode (w := w) rCode rN (finR_ne (by decide)) uReg
      (fun a b h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp [uReg] at hv; omega))
      (fun i ↦ finR_ne (by dsimp [rCode, uReg]; omega))
      (fun i ↦ finR_ne (by dsimp [rN, uReg]; omega)) s1
      (by
        simp only [s1, Data.set_regs, upd_ne rN rCode (by simp [rN, rCode]), hs_n]
        exact hn_pos)
      (hb_fits _ (by simp [s1]; omega))
      (hb_fits _ (by simp [s1, upd_ne rN rCode (by simp [rN, rCode]), hs_n]; omega))
  have hs1_n : s1.regs rN = n := by simp [s1, upd_ne rN rCode (by simp [rN, rCode]), hs_n]
  have hs1_c : s1.regs rCode = q := by simp [s1]
  rw [hs1_n, hs1_c] at hs2_u
  obtain ⟨s3, es3, hs3_mem, hs3_flag, hs3_f⟩ :=
    exec_checkStrictCode (w := w) rFlag uSrc k s2
      (fun i hi ↦ finR_ne (by dsimp [rFlag, uSrc]; rw [ite_eq_left hi]; omega))
      (hb_fits 1 (by omega))
  have huSrc_eq : (List.ofFn fun i : Fin k ↦ s2.regs (uSrc i.val)) =
      (List.ofFn fun i : Fin k ↦ decodeBaseVec n k q i) := by
    refine List.ofFn_inj.mpr (funext fun i ↦ ?_)
    have hEq_reg : uSrc i.val = uReg i := Fin.ext (by simp [uSrc, uReg, i.isLt])
    rw [hEq_reg, hs2_u i]
  rw [huSrc_eq] at hs3_flag
  have hs3_low : ∀ reg : Fin R, reg.val < 18 → reg.val ≠ 10 → reg.val ≠ 11 →
      s3.regs reg = s.regs reg := fun reg hlt h10 h11 ↦ by
    rw [hs3_f reg (fun e ↦ h10 (congrArg Fin.val e)),
      hs2_f reg (fun e ↦ h11 (congrArg Fin.val e))
        (fun i e ↦ by have hv := congrArg Fin.val e; dsimp [uReg] at hv; omega)]
    have hne11 : reg ≠ rCode := fun e ↦ h11 (congrArg Fin.val e)
    simp [s1, Function.update_of_ne hne11]
  have hs3_mem_s : s3.mem = s.mem := hs3_mem.trans hs2_mem
  by_cases hpw : (List.ofFn fun i : Fin k ↦ decodeBaseVec n k q i).Pairwise (· < ·)
  · have hc_fl : Cond.Holds (.eq rFlag rOne) s3 := by
      rw [Cond.holds_eq, hs3_flag, ite_eq_left hpw,
        hs3_low rOne (by simp [rOne]) (by simp [rOne]) (by simp [rOne]), hs_one]
    let uFin (i : Fin k) : Fin n := ⟨decodeBaseVec n k q i, decodeBaseVec_lt hn_pos k q i⟩
    have hu_strict : StrictMono uFin := fun a b hab ↦ by
      have hp := List.pairwise_iff_getElem.mp hpw a.val b.val
        (by simp) (by simp) (Fin.lt_def.mp hab)
      simp only [List.getElem_ofFn] at hp
      exact Fin.lt_def.mpr hp
    have hu_inj : Function.Injective uFin := hu_strict.injective
    let S_q : Finset (Fin n) := Finset.univ.image uFin
    have hSq_card : S_q.card = k := by
      rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
    let d1 := s3.set rP 0
    let d2 := d1.set rAr 0
    have ed1 : ExecWithin (B := .standard) w (.op (.const rP 0)) s3 d1 1 :=
      ExecWithin.const (fits_zero w)
    have ed2 : ExecWithin (B := .standard) w (.op (.const rAr 0)) d1 d2 1 :=
      ExecWithin.const (fits_zero w)
    have hd2_u : ∀ i : Fin k, d2.regs (uReg i) = (uFin i).val := fun i ↦ by
      simp only [d2, d1, Data.set_regs,
        upd_ne (uReg i) rAr (by dsimp [uReg, rAr]; omega),
        upd_ne (uReg i) rP (by dsimp [uReg, rP]; omega)]
      rw [hs3_f (uReg i) (finR_ne (by dsimp [uReg, rFlag]; omega)), hs2_u i]
    have hfit_mk : Fits w (baseNeg + (n + 1) ^ k + 2 ^ k * (4 ^ R_max * m) + 10) := hb_fits _ hmk_B
    obtain ⟨d3, ed3, hd3_mem, hd3_ps, hd3_ns, hd3_f⟩ :=
      exec_bruteMaskSumCode uFin (brutePosCell k Φ.constraints) (bruteNegCell k Φ.constraints)
        basePos baseNeg (4 ^ R_max * m) (2 ^ k * (4 ^ R_max * m)) le_rfl
        (fun addr _ ↦ brutePosNegCell_le k Φ.constraints addr)
        (List.range (2 ^ k)) d2 hfit_mk
        (by
          simp only [d2, d1, Data.set_regs,
            upd_ne ⟨0, by omega⟩ rAr (by simp [rAr]), upd_ne ⟨0, by omega⟩ rP (by simp [rP])]
          exact (hs3_low rN (by simp [rN]) (by simp [rN]) (by simp [rN])).trans hs_n)
        (by
          simp only [d2, d1, Data.set_regs,
            upd_ne ⟨4, by omega⟩ rAr (by simp [rAr]), upd_ne ⟨4, by omega⟩ rP (by simp [rP])]
          exact (hs3_low rB (by simp [rB]) (by simp [rB]) (by simp [rB])).trans hs_b)
        (by
          simp only [d2, d1, Data.set_regs,
            upd_ne ⟨5, by omega⟩ rAr (by simp [rAr]), upd_ne ⟨5, by omega⟩ rP (by simp [rP])]
          exact (hs3_low rBasePos (by simp [rBasePos]) (by simp [rBasePos])
            (by simp [rBasePos])).trans hs_bp)
        (by
          simp only [d2, d1, Data.set_regs,
            upd_ne ⟨6, by omega⟩ rAr (by simp [rAr]), upd_ne ⟨6, by omega⟩ rP (by simp [rP])]
          exact (hs3_low rBaseNeg (by simp [rBaseNeg]) (by simp [rBaseNeg])
            (by simp [rBaseNeg])).trans hs_bn)
        hd2_u
        (fun addr ha ↦ by simp [d2, d1, hs3_mem_s, hs_pos addr ha])
        (fun addr ha ↦ by simp [d2, d1, hs3_mem_s, hs_neg addr ha])
        (by simp [d2, d1, upd_ne ⟨7, by omega⟩ rAr (by simp [rAr]), rP])
        (by simp [d2, rAr])
    have hd3_ps_eq : d3.regs rP =
        ∑ U ∈ S_q.powerset, brutePosCell k Φ.constraints (canonSubsetAddr k U) := by
      have hd2_p0 : d2.regs rP = 0 := by simp [d2, d1, upd_ne rP rAr (by simp [rP, rAr])]
      change d3.regs ⟨7, by omega⟩ = _
      rw [hd3_ps]
      change d2.regs rP + _ = _
      rw [hd2_p0, Nat.zero_add]
      exact maskRange_sum_eq_powerset_sum uFin hu_inj
        (fun U ↦ brutePosCell k Φ.constraints (canonSubsetAddr k U))
    have hd3_ns_eq : d3.regs rAr =
        ∑ U ∈ S_q.powerset, bruteNegCell k Φ.constraints (canonSubsetAddr k U) := by
      have hd2_a0 : d2.regs rAr = 0 := by simp [d2]
      change d3.regs ⟨8, by omega⟩ = _
      rw [hd3_ns]
      change d2.regs rAr + _ = _
      rw [hd2_a0, Nat.zero_add]
      exact maskRange_sum_eq_powerset_sum uFin hu_inj
        (fun U ↦ bruteNegCell k Φ.constraints (canonSubsetAddr k U))
    have hev_Sq := (eval_eq_bruteCell_powerset_sum Φ hSq_card).2
    let evVal := Φ.eval (fun u ↦ decide (u ∈ S_q))
    have hev_le_m : evVal ≤ m := List.length_filter_le _ _
    let d4 := d3.set rVal evVal
    have ed4 : ExecWithin w (.op (.bin .sub rVal rP rAr)) d3 d4 1 := by
      have hev : BinOp.sub.eval (d3.regs rP) (d3.regs rAr) = evVal := by
        rw [BinOp.eval, hd3_ps_eq, hd3_ns_eq, hev_Sq]
      have hf : Fits w (BinOp.sub.eval (d3.regs rP) (d3.regs rAr)) := by
        rw [hev]; exact hb_fits _ (by omega)
      simpa only [d4, hev] using (ExecWithin.bin hf : ExecWithin w _ d3 _ 1)
    have hd4_best : d4.regs rBest = s.regs rBest := by
      simp only [d4, Data.set_regs, upd_ne rBest rVal (by simp [rBest, rVal])]
      rw [hd3_f rBest (by dsimp [rBest]; omega) (by simp [rBest])]
      simp only [d2, d1, Data.set_regs,
        upd_ne rBest rAr (by simp [rBest, rAr]), upd_ne rBest rP (by simp [rBest, rP])]
      exact hs3_low rBest (by simp [rBest]) (by simp [rBest]) (by simp [rBest])
    have hex_d5 : ∃ d5 : Data R,
        ExecWithin (B := .standard) w
          (.branch (.lt rBest rVal) (.op (.copy rBest rVal)) (.op (.copy rTmp rTmp)))
          d4 d5 3 ∧
        d5.mem = s.mem ∧
        d5.regs rBest = max (s.regs rBest) evVal ∧
        ∀ reg : Fin R, reg.val < 18 →
          reg.val ∉ ({7, 8, 9, 10, 11, 12, 13, 15} : Finset ℕ) → d5.regs reg = s.regs reg := by
      have hd4_keep : ∀ reg : Fin R, reg.val < 18 →
          reg.val ∉ ({7, 8, 9, 10, 11, 12, 13, 15} : Finset ℕ) → d4.regs reg = s.regs reg :=
        fun reg hlt hnot ↦ by
          have hne12 : reg ≠ rVal := fun e ↦ hnot (by rw [e]; simp [rVal])
          simp only [d4, Data.set_regs, Function.update_of_ne hne12]
          rw [hd3_f reg (by omega)
            (fun hm ↦ hnot (by simp only [Finset.mem_insert,
              Finset.mem_singleton] at hm ⊢; omega))]
          have hne8 : reg ≠ rAr := fun e ↦ hnot (by rw [e]; simp [rAr])
          have hne7 : reg ≠ rP := fun e ↦ hnot (by rw [e]; simp [rP])
          simp only [d2, d1, Data.set_regs, Function.update_of_ne hne8, Function.update_of_ne hne7]
          exact hs3_low reg hlt (fun e ↦ hnot (by rw [e]; simp)) (fun e ↦ hnot (by rw [e]; simp))
      by_cases hlt_b : s.regs rBest < evVal
      · have hc_b : Cond.Holds (.lt rBest rVal) d4 := by
          simp [Cond.holds_lt, hd4_best, d4, hlt_b]
        let d5 := d4.set rBest evVal
        have ec : ExecWithin (B := .standard) w (.op (.copy rBest rVal)) d4 d5 1 := by
          have hd4_v : d4.regs rVal = evVal := by simp [d4]
          rw [show d5 = d4.set rBest (d4.regs rVal) by rw [hd4_v]]; exact ExecWithin.copy
        refine ⟨d5, (alg_branch_pos (c2 := .op (.copy rTmp rTmp)) hc_b ec).mono (by decide),
          by simp [d5, d4, hd3_mem, d2, d1, hs3_mem_s],
          by simp [d5, Nat.max_eq_right hlt_b.le],
          fun reg hlt hnot ↦ ?_⟩
        have hne9 : reg ≠ rBest := fun e ↦ hnot (by rw [e]; simp [rBest])
        simp [d5, Function.update_of_ne hne9, hd4_keep reg hlt hnot]
      · have hc_nb : ¬Cond.Holds (.lt rBest rVal) d4 := by
          simp [Cond.holds_lt, hd4_best, d4, hlt_b]
        let d5 := d4.set rTmp (d4.regs rTmp)
        refine ⟨d5,
          (alg_branch_neg (c1 := .op (.copy rBest rVal)) hc_nb
            (ExecWithin.copy : ExecWithin w _ d4 d5 1)).mono (by decide),
          by simp [d5, d4, hd3_mem, d2, d1, hs3_mem_s],
          by
            simp [d5, upd_ne rBest rTmp (by simp [rBest, rTmp]), hd4_best,
              Nat.max_eq_left (Nat.le_of_not_lt hlt_b)],
          fun reg hlt hnot ↦ ?_⟩
        have hne15 : reg ≠ rTmp := fun e ↦ hnot (by rw [e]; simp [rTmp])
        simp [d5, Function.update_of_ne hne15, hd4_keep reg hlt hnot]
    obtain ⟨d5, ed5, hd5_mem, hd5_best, hd5_keep⟩ := hex_d5
    have eEv : ExecWithin w (bruteEvalTuple F k) s3 d5 (2 ^ k * T_mk + 8) :=
      (ed1.seq (ed2.seq (ed3.seq (ed4.seq ed5)))).mono (by simp [T_mk]; omega)
    have eBr := alg_branch_pos (c2 := .op (.copy rTmp rTmp)) hc_fl eEv
    let t := d5.set rQ (q + 1)
    have et : ExecWithin w (.op (.bin .add rQ rQ rOne)) d5 t 1 := by
      have hev : BinOp.add.eval (d5.regs rQ) (d5.regs rOne) = q + 1 := by
        rw [hd5_keep rQ (by simp [rQ]) (by simp [rQ]),
          hd5_keep rOne (by simp [rOne]) (by simp [rOne]), hs_one]; rfl
      have hf : Fits w (BinOp.add.eval (d5.regs rQ) (d5.regs rOne)) := by
        rw [hev]; exact hb_fits _ (by omega)
      simpa only [t, hev] using (ExecWithin.bin hf : ExecWithin w _ d5 _ 1)
    have hSq_mem : S_q ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSq_card⟩
    have hev_le_max : evVal ≤ maxCSPVal k Φ := by
      rw [maxCSPVal_eq_sup_powersetCard]
      exact Finset.le_sup (f := fun S ↦ Φ.eval (fun u ↦ decide (u ∈ S))) hSq_mem
    refine ⟨t, (es1.seq (es2.seq (es3.seq (eBr.seq et)))).mono (by dsimp [C_p2, T_mk]; omega),
      ⟨by change t.regs rQ ≤ n ^ k
          simp only [t, Data.set_regs, Function.update_self]; exact Nat.succ_le_of_lt hq,
        fun addr ha ↦ by
          change t.mem (basePos + addr) = brutePosCell k Φ.constraints addr
          simp only [t, Data.set_mem, hd5_mem]; exact hs_pos addr ha,
        fun addr ha ↦ by
          change t.mem (baseNeg + addr) = bruteNegCell k Φ.constraints addr
          simp only [t, Data.set_mem, hd5_mem]; exact hs_neg addr ha,
        by change t.regs rN = n
           simp [t, upd_ne rN rQ (by simp [rN, rQ]), hd5_keep rN (by simp [rN]) (by simp [rN]),
             hs_n],
        by change t.regs rPtr = n ^ k
           simp [t, upd_ne rPtr rQ (by simp [rPtr, rQ]),
             hd5_keep rPtr (by simp [rPtr]) (by simp [rPtr]), hs_ptr],
        by change t.regs rB = n + 1
           simp [t, upd_ne rB rQ (by simp [rB, rQ]), hd5_keep rB (by simp [rB]) (by simp [rB]),
             hs_b],
        by change t.regs rBasePos = basePos
           simp [t, upd_ne rBasePos rQ (by simp [rBasePos, rQ]),
             hd5_keep rBasePos (by simp [rBasePos]) (by simp [rBasePos]), hs_bp],
        by change t.regs rBaseNeg = baseNeg
           simp [t, upd_ne rBaseNeg rQ (by simp [rBaseNeg, rQ]),
             hd5_keep rBaseNeg (by simp [rBaseNeg]) (by simp [rBaseNeg]), hs_bn],
        by change t.regs rOne = 1
           simp [t, upd_ne rOne rQ (by simp [rOne, rQ]),
             hd5_keep rOne (by simp [rOne]) (by simp [rOne]), hs_one],
        by change t.regs rBest ≤ maxCSPVal k Φ
           simp [t, upd_ne rBest rQ (by simp [rBest, rQ]), hd5_best, hs_best_le, hev_le_max],
        fun S hS hcode_lt1 ↦ ?_⟩,
      by change t.regs rQ = q + 1; simp [t]⟩
    change padBaseCode n _ < t.regs rQ at hcode_lt1
    change Φ.eval (fun u ↦ decide (u ∈ S)) ≤ t.regs rBest
    simp only [t, Data.set_regs, Function.update_self,
      upd_ne rBest rQ (by simp [rBest, rQ]), hd5_best] at hcode_lt1 ⊢
    let fS (i : Fin k) : ℕ := ((S.sort (· ≤ ·))[i.val]'(by
      rw [Finset.length_sort, (Finset.mem_powersetCard.mp hS).2]; exact i.isLt)).val
    by_cases hEq_q : padBaseCode n fS = q
    · have hdec_eq : decodeBaseVec n k q = fS := by
        rw [← hEq_q]
        exact decodeBaseVec_padBaseCode fS fun i ↦ ((S.sort (· ≤ ·))[i.val]'_).isLt
      have hS_eq : S = S_q := by
        ext v
        simp only [S_q, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro hvS
          have hm : v ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hvS
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hm
          have hidx_k : idx < k := by
            rwa [Finset.length_sort, (Finset.mem_powersetCard.mp hS).2] at hidx
          refine ⟨⟨idx, hidx_k⟩, Fin.ext ?_⟩
          dsimp only [uFin]; rw [congrFun hdec_eq ⟨idx, hidx_k⟩]; dsimp only [fS]; rw [hget]
        · rintro ⟨i, rfl⟩
          have hv_eq : uFin i = (S.sort (· ≤ ·))[i.val]'(by
              rw [Finset.length_sort, (Finset.mem_powersetCard.mp hS).2]; exact i.isLt) :=
            Fin.ext (congrFun hdec_eq i)
          rw [hv_eq]; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      rw [hS_eq]; exact le_max_right _ _
    · change padBaseCode n fS < q + 1 at hcode_lt1
      have hlt_q : padBaseCode Φ.n (fun i : Fin k ↦
          ((S.sort (· ≤ ·))[i.val]'(by
            rw [Finset.length_sort, (Finset.mem_powersetCard.mp hS).2]; exact i.isLt)).val) <
          s.regs rQ := by
        change padBaseCode n fS < q; omega
      exact (hs_dom S hS hlt_q).trans (le_max_left _ _)
  · have hc_nfl : ¬Cond.Holds (.eq rFlag rOne) s3 := by
      rw [Cond.holds_eq, hs3_flag, ite_eq_right hpw,
        hs3_low rOne (by simp [rOne]) (by simp [rOne]) (by simp [rOne]), hs_one]
      decide
    let d5 := s3.set rTmp (s3.regs rTmp)
    have eBr := alg_branch_neg (c1 := bruteEvalTuple F k) hc_nfl
      (ExecWithin.copy : ExecWithin w _ s3 d5 1)
    let t := d5.set rQ (q + 1)
    have et : ExecWithin w (.op (.bin .add rQ rQ rOne)) d5 t 1 := by
      have hev : BinOp.add.eval (d5.regs rQ) (d5.regs rOne) = q + 1 := by
        simp only [d5, Data.set_regs,
          upd_ne rQ rTmp (by simp [rQ, rTmp]), upd_ne rOne rTmp (by simp [rOne, rTmp])]
        rw [hs3_low rQ (by simp [rQ]) (by simp [rQ]) (by simp [rQ]),
          hs3_low rOne (by simp [rOne]) (by simp [rOne]) (by simp [rOne]), hs_one]; rfl
      have hf : Fits w (BinOp.add.eval (d5.regs rQ) (d5.regs rOne)) := by
        rw [hev]; exact hb_fits _ (by omega)
      simpa only [t, hev] using (ExecWithin.bin hf : ExecWithin w _ d5 _ 1)
    refine ⟨t, (es1.seq (es2.seq (es3.seq (eBr.seq et)))).mono (by dsimp [C_p2, T_mk]; omega),
      ⟨by change t.regs rQ ≤ n ^ k
          simp only [t, Data.set_regs, Function.update_self]; exact Nat.succ_le_of_lt hq,
        fun addr ha ↦ by
          change t.mem (basePos + addr) = brutePosCell k Φ.constraints addr
          simp only [t, d5, Data.set_mem, hs3_mem_s]; exact hs_pos addr ha,
        fun addr ha ↦ by
          change t.mem (baseNeg + addr) = bruteNegCell k Φ.constraints addr
          simp only [t, d5, Data.set_mem, hs3_mem_s]; exact hs_neg addr ha,
        by change t.regs rN = n
           simp [t, d5, upd_ne rN rQ (by simp [rN, rQ]),
             hs3_low rN (by simp [rN]) (by simp [rN]) (by simp [rN]), hs_n],
        by change t.regs rPtr = n ^ k
           simp [t, d5, upd_ne rPtr rQ (by simp [rPtr, rQ]),
             hs3_low rPtr (by simp [rPtr]) (by simp [rPtr]) (by simp [rPtr]), hs_ptr],
        by change t.regs rB = n + 1
           simp [t, d5, upd_ne rB rQ (by simp [rB, rQ]),
             hs3_low rB (by simp [rB]) (by simp [rB]) (by simp [rB]), hs_b],
        by change t.regs rBasePos = basePos
           simp [t, d5, upd_ne rBasePos rQ (by simp [rBasePos, rQ]),
             hs3_low rBasePos (by simp [rBasePos]) (by simp [rBasePos]) (by simp [rBasePos]),
               hs_bp],
        by change t.regs rBaseNeg = baseNeg
           simp [t, d5, upd_ne rBaseNeg rQ (by simp [rBaseNeg, rQ]),
             hs3_low rBaseNeg (by simp [rBaseNeg]) (by simp [rBaseNeg]) (by simp [rBaseNeg]),
               hs_bn],
        by change t.regs rOne = 1
           simp [t, d5, upd_ne rOne rQ (by simp [rOne, rQ]),
             hs3_low rOne (by simp [rOne]) (by simp [rOne]) (by simp [rOne]), hs_one],
        by change t.regs rBest ≤ maxCSPVal k Φ
           simp [t, d5, upd_ne rBest rQ (by simp [rBest, rQ]),
             hs3_low rBest (by simp [rBest]) (by simp [rBest]) (by simp [rBest]), hs_best_le],
        fun S hS hcode_lt1 ↦ ?_⟩,
      by change t.regs rQ = q + 1; simp [t]⟩
    change padBaseCode n _ < t.regs rQ at hcode_lt1
    change Φ.eval (fun u ↦ decide (u ∈ S)) ≤ t.regs rBest
    simp only [t, d5, Data.set_regs, Function.update_self,
      upd_ne rBest rQ (by simp [rBest, rQ]), upd_ne rBest rTmp (by simp [rBest, rTmp]),
      hs3_low rBest (by simp [rBest]) (by simp [rBest]) (by simp [rBest])] at hcode_lt1 ⊢
    let fS (i : Fin k) : ℕ := ((S.sort (· ≤ ·))[i.val]'(by
      rw [Finset.length_sort, (Finset.mem_powersetCard.mp hS).2]; exact i.isLt)).val
    have hne_q : padBaseCode n fS ≠ q := fun hEq_q ↦ by
      have hdec_eq : decodeBaseVec n k q = fS := by
        rw [← hEq_q]
        exact decodeBaseVec_padBaseCode fS fun i ↦ ((S.sort (· ≤ ·))[i.val]'_).isLt
      have hS_pw : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
        have hle := S.pairwise_sort (· ≤ ·)
        have hnd := S.sort_nodup (· ≤ ·)
        rw [List.pairwise_iff_getElem] at hle ⊢
        rw [List.Nodup, List.pairwise_iff_getElem] at hnd
        exact fun a b ha hb hab ↦ lt_of_le_of_ne (hle a b ha hb hab) (hnd a b ha hb hab)
      have hpw_fS : (List.ofFn fS).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp only [List.length_ofFn] at ha hb
        simp only [List.getElem_ofFn, fS]
        exact Fin.lt_def.mp (List.pairwise_iff_getElem.mp hS_pw a b
          (by rw [Finset.length_sort, (Finset.mem_powersetCard.mp hS).2]; exact ha)
          (by rw [Finset.length_sort, (Finset.mem_powersetCard.mp hS).2]; exact hb) hab)
      rw [← hdec_eq] at hpw_fS
      exact hpw hpw_fS
    change padBaseCode n fS < q + 1 at hcode_lt1
    have hlt_q : padBaseCode Φ.n (fun i : Fin k ↦
        ((S.sort (· ≤ ·))[i.val]'(by
          rw [Finset.length_sort, (Finset.mem_powersetCard.mp hS).2]; exact i.isLt)).val) <
        s.regs rQ := by
      change padBaseCode n fS < q; omega
    exact hs_dom S hS hlt_q

private lemma exec_bruteMaxCSPCode {F : ConstraintFamily} {k w : ℕ} (hk : 1 ≤ k)
    (Φ : CSPInstance F)
    (hfit : Fits w ((2 ^ k * 4 ^ familyMaxArity F + familyMaxArity F + F.length + k + 20) * 4 *
      (Φ.scale + 3) ^ k)) :
    let W := max (familyMaxArity F) k
    let R := 18 + k + W
    let T_sub := 2 * (W * (5 * W + 1) + 1) + 6 * W + 2 * k + 20
    let C_p1 := 2 ^ familyMaxArity F * T_sub + 12 * F.length + 30
    let T_mk := 2 * (k * (5 * k + 1) + 1) + 7 * k + 15
    let C_p2 := 2 ^ k * T_mk + 5 * k + 30
    ∃ y : Data R,
      ExecWithin w (bruteMaxCSPCode F k) (.init (encodeCSPInstance Φ)) y
        (C_p1 * (Φ.constraints.length + 1) + C_p2 * (Φ.n ^ k + 1) + 4 * k + 40) ∧
      y.regs ⟨17, by omega⟩ = maxCSPVal k Φ := by
  extract_lets W R T_sub C_p1 T_mk C_p2
  let inp := encodeCSPInstance Φ
  let n := Φ.n
  let m := Φ.constraints.length
  let R_max := familyMaxArity F
  let B_top := (2 ^ k * 4 ^ R_max + R_max + F.length + k + 20) * 4 * (Φ.scale + 3) ^ k
  have hb_fits : ∀ v ≤ B_top, Fits w v := fun _ hv ↦ hfit.of_le hv
  obtain ⟨hB_lin, hnm1_B, hbn_B, hnk_B, _, _⟩ := brute_arith_bounds hk Φ
  change (R_max + F.length + k + 20) * 4 ≤ B_top at hB_lin
  change n + m + 1 ≤ B_top at hnm1_B
  change (inp.length + 1) + (n + 1) ^ k + (n + 1) ^ k ≤ B_top at hbn_B
  change n ^ k ≤ B_top at hnk_B
  let rN : Fin R := bruteReg 0
  let rM : Fin R := bruteReg 1
  let rQ : Fin R := bruteReg 2
  let rPtr : Fin R := bruteReg 3
  let rB : Fin R := bruteReg 4
  let rBasePos : Fin R := bruteReg 5
  let rBaseNeg : Fin R := bruteReg 6
  let rBest : Fin R := bruteReg 9
  let rCode : Fin R := bruteReg 11
  let rVal : Fin R := bruteReg 12
  let rTmp : Fin R := bruteReg 15
  let rOne : Fin R := bruteReg 16
  let rAns : Fin R := bruteReg 17
  let x0 : Data R := .init inp
  have hx0_m0 : x0.mem 0 = inp.length := Data.init_mem_zero inp
  have hx0_m1 : x0.mem 1 = n := init_mem_encodeCSPInstance_one Φ
  have hx0_m2 : x0.mem 2 = m := init_mem_encodeCSPInstance_two Φ
  let x1 := ((((x0.set rOne 1).set rN n).set rTmp 2).set rM m).set rVal k
  have eSetup : ∀ {tail : Code .standard R} {z : Data R} {tm : ℕ},
      ExecWithin w tail x1 z tm →
      ExecWithin w
        (.seq (.op (.const rOne 1)) <|
         .seq (.op (.load rN rOne)) <|
         .seq (.op (.const rTmp 2)) <|
         .seq (.op (.load rM rTmp)) <|
         .seq (.op (.const rVal k)) tail) x0 z (5 + tm) := by
    let a1 := x0.set rOne 1
    let a2 := a1.set rN n
    let a3 := a2.set rTmp 2
    let a4 := a3.set rM m
    have c1 : ExecWithin (B := .standard) w (.op (.const rOne 1)) x0 a1 1 :=
      ExecWithin.const (hb_fits 1 (by omega))
    have c2 : ExecWithin (B := .standard) w (.op (.load rN rOne)) a1 a2 1 := by
      have hm : a1.mem (a1.regs rOne) = n := by simp [a1, hx0_m1]
      rw [show a2 = a1.set rN (a1.mem (a1.regs rOne)) by rw [hm]]; exact ExecWithin.load
    have c3 : ExecWithin (B := .standard) w (.op (.const rTmp 2)) a2 a3 1 :=
      ExecWithin.const (hb_fits 2 (by omega))
    have c4 : ExecWithin (B := .standard) w (.op (.load rM rTmp)) a3 a4 1 := by
      have hm : a3.mem (a3.regs rTmp) = m := by simp [a3, a2, a1, hx0_m2]
      rw [show a4 = a3.set rM (a3.mem (a3.regs rTmp)) by rw [hm]]; exact ExecWithin.load
    have c5 : ExecWithin (B := .standard) w (.op (.const rVal k)) a4 x1 1 :=
      ExecWithin.const (hb_fits k (by omega))
    intro _ _ _ htail
    exact (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq htail))))).mono (by omega)
  by_cases hnk : n < k
  · have hc_lt : Cond.Holds (.lt rN rVal) x1 := by
      simp [Cond.holds_lt, x1, upd_ne rN rVal (by simp [rN, rVal]),
        upd_ne rN rM (by simp [rN, rM]), upd_ne rN rTmp (by simp [rN, rTmp]), hnk]
    let y := x1.set rAns 0
    have eBr : ∀ elseC : Code .standard R,
        ExecWithin w (.branch (.lt rN rVal) (.op (.const rAns 0)) elseC) x1 y 3 := fun _ ↦
      ⟨1 + 1, by decide, .branch_pos hc_lt (Exec.const (fits_zero w))⟩
    have hval0 : maxCSPVal k Φ = 0 := (maxCSPVal_and_minCSPVal_eq_zero_of_lt Φ hnk).1
    exact ⟨y, (eSetup (eBr _)).mono (by omega), by simp [y, rAns, hval0]⟩
  · have hkn : k ≤ n := Nat.le_of_not_lt hnk
    have hn_pos : 0 < n := lt_of_lt_of_le hk hkn
    have hc_nlt : ¬Cond.Holds (.lt rN rVal) x1 := by
      simp [Cond.holds_lt, x1, upd_ne rN rVal (by simp [rN, rVal]),
        upd_ne rN rM (by simp [rN, rM]), upd_ne rN rTmp (by simp [rN, rTmp]), hnk]
    let basePos := inp.length + 1
    let baseNeg := basePos + (n + 1) ^ k
    let b1 := x1.set rB (n + 1)
    let b2 := b1.set rTmp 0
    let b3 := b2.set rBasePos inp.length
    let b4 := b3.set rBasePos basePos
    have eb1 : ExecWithin w (.op (.bin .add rB rN rOne)) x1 b1 1 := by
      have hev : BinOp.add.eval (x1.regs rN) (x1.regs rOne) = n + 1 := by
        simp [x1, upd_ne rN rVal (by simp [rN, rVal]), upd_ne rN rM (by simp [rN, rM]),
          upd_ne rN rTmp (by simp [rN, rTmp]), upd_ne rOne rVal (by simp [rOne, rVal]),
          upd_ne rOne rM (by simp [rOne, rM]), upd_ne rOne rTmp (by simp [rOne, rTmp]),
          upd_ne rOne rN (by simp [rOne, rN]), BinOp.eval]
      have hf : Fits w (BinOp.add.eval (x1.regs rN) (x1.regs rOne)) := by
        rw [hev]; exact hb_fits _ (by omega)
      simpa only [b1, hev] using (ExecWithin.bin hf : ExecWithin w _ x1 _ 1)
    have eb2 : ExecWithin (B := .standard) w (.op (.const rTmp 0)) b1 b2 1 :=
      ExecWithin.const (fits_zero w)
    have eb3 : ExecWithin (B := .standard) w (.op (.load rBasePos rTmp)) b2 b3 1 := by
      have hm : b2.mem (b2.regs rTmp) = inp.length := by simp [b2, b1, x1, hx0_m0]
      rw [show b3 = b2.set rBasePos (b2.mem (b2.regs rTmp)) by rw [hm]]; exact ExecWithin.load
    have eb4 : ExecWithin w (.op (.bin .add rBasePos rBasePos rOne)) b3 b4 1 := by
      have hev : BinOp.add.eval (b3.regs rBasePos) (b3.regs rOne) = basePos := by
        simp [b3, b2, b1, x1, upd_ne rOne rBasePos (by simp [rOne, rBasePos]),
          upd_ne rOne rTmp (by simp [rOne, rTmp]), upd_ne rOne rB (by simp [rOne, rB]),
          upd_ne rOne rVal (by simp [rOne, rVal]), upd_ne rOne rM (by simp [rOne, rM]),
          upd_ne rOne rN (by simp [rOne, rN]), basePos, BinOp.eval]
      have hf : Fits w (BinOp.add.eval (b3.regs rBasePos) (b3.regs rOne)) := by
        rw [hev]; exact hb_fits _ (by omega)
      simpa only [b4, hev] using (ExecWithin.bin hf : ExecWithin w _ b3 _ 1)
    have hb4_b : b4.regs rB = n + 1 := by
      simp [b4, b3, b2, b1, upd_ne rB rBasePos (by simp [rB, rBasePos]),
        upd_ne rB rTmp (by simp [rB, rTmp])]
    obtain ⟨b5, eb5, hb5_mem, hb5_code, hb5_f⟩ :=
      exec_powRegCode (w := w) rCode rB k b4 (finR_ne (by decide))
        (hb_fits 1 (by omega))
        (hb_fits _ (by rw [hb4_b]; omega))
    rw [hb4_b] at hb5_code
    let b6 := b5.set rBaseNeg baseNeg
    let b7 := b6.set rQ 0
    let s0 := b7.set rPtr 3
    have eb6 : ExecWithin w (.op (.bin .add rBaseNeg rBasePos rCode)) b5 b6 1 := by
      have hev : BinOp.add.eval (b5.regs rBasePos) (b5.regs rCode) = baseNeg := by
        rw [hb5_f rBasePos (finR_ne (by decide)), hb5_code]
        simp [b4, baseNeg, BinOp.eval]
      have hf : Fits w (BinOp.add.eval (b5.regs rBasePos) (b5.regs rCode)) := by
        rw [hev]; exact hb_fits _ (by dsimp only [baseNeg]; omega)
      simpa only [b6, hev] using (ExecWithin.bin hf : ExecWithin w _ b5 _ 1)
    have eb7 : ExecWithin (B := .standard) w (.op (.const rQ 0)) b6 b7 1 :=
      ExecWithin.const (fits_zero w)
    have es0 : ExecWithin (B := .standard) w (.op (.const rPtr 3)) b7 s0 1 :=
      ExecWithin.const (hb_fits 3 (by omega))
    have hzero_ge_bp : ∀ a, basePos ≤ a → x0.mem a = 0 := fun a ha ↦ by
      cases a with
      | zero => omega
      | succ idx =>
        have hge : inp.length ≤ idx := by dsimp [basePos] at ha; omega
        simp [x0, Data.init_mem_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    have hs0_mem : s0.mem = x0.mem := by simp [s0, b7, b6, hb5_mem, b4, b3, b2, b1, x1]
    have hs0_keep : ∀ reg : Fin R, reg ∉ ({rQ, rPtr, rBaseNeg, rCode, rBasePos, rTmp, rB} :
        Finset (Fin R)) → s0.regs reg = x1.regs reg := fun reg hnot ↦ by
      simp only [s0, b7, b6, Data.set_regs,
        Function.update_of_ne (fun e : reg = rPtr ↦ hnot (by rw [e]; simp)),
        Function.update_of_ne (fun e : reg = rQ ↦ hnot (by rw [e]; simp)),
        Function.update_of_ne (fun e : reg = rBaseNeg ↦ hnot (by rw [e]; simp))]
      rw [hb5_f reg (fun e : reg = rCode ↦ hnot (by rw [e]; simp))]
      simp [b4, b3, b2, b1,
        Function.update_of_ne (fun e : reg = rBasePos ↦ hnot (by rw [e]; simp)),
        Function.update_of_ne (fun e : reg = rTmp ↦ hnot (by rw [e]; simp)),
        Function.update_of_ne (fun e : reg = rB ↦ hnot (by rw [e]; simp))]
    have hs0_q0 : s0.regs rQ = 0 := by
      simp [s0, b7, upd_ne rQ rPtr (by simp [rQ, rPtr])]
    have hP1_init : BruteP1 k Φ s0 :=
      ⟨by change s0.regs rQ ≤ m; rw [hs0_q0]; exact Nat.zero_le m, fun a _ ↦ by rw [hs0_mem],
        fun addr _ ↦ by
          change s0.mem (basePos + addr) = brutePosCell k (Φ.constraints.take (s0.regs rQ)) addr
          rw [hs0_mem, hs0_q0, hzero_ge_bp _ (by omega)]; simp,
        fun addr _ ↦ by
          change s0.mem (baseNeg + addr) = bruteNegCell k (Φ.constraints.take (s0.regs rQ)) addr
          rw [hs0_mem, hs0_q0, hzero_ge_bp _ (by dsimp [baseNeg]; omega)]; simp,
        by
          change s0.regs rN = n
          rw [hs0_keep rN (by simp [rN, rQ, rPtr, rBaseNeg, rCode, rBasePos, rTmp, rB])]
          simp [x1, upd_ne rN rVal (by simp [rN, rVal]),
            upd_ne rN rM (by simp [rN, rM]), upd_ne rN rTmp (by simp [rN, rTmp])],
        by
          change s0.regs rM = m
          rw [hs0_keep rM (by simp [rM, rQ, rPtr, rBaseNeg, rCode, rBasePos, rTmp, rB])]
          simp [x1, upd_ne rM rVal (by simp [rM, rVal])],
        by change s0.regs rPtr = constraintPtr Φ (s0.regs rQ); rw [hs0_q0]; simp [s0],
        by
          change s0.regs rB = n + 1
          simp only [s0, b7, b6, Data.set_regs, upd_ne rB rPtr (by simp [rB, rPtr]),
            upd_ne rB rQ (by simp [rB, rQ]), upd_ne rB rBaseNeg (by simp [rB, rBaseNeg])]
          rw [hb5_f rB (finR_ne (by decide))]; exact hb4_b,
        by
          change s0.regs rBasePos = basePos
          simp only [s0, b7, b6, Data.set_regs, upd_ne rBasePos rPtr (by simp [rBasePos, rPtr]),
            upd_ne rBasePos rQ (by simp [rBasePos, rQ]),
            upd_ne rBasePos rBaseNeg (by simp [rBasePos, rBaseNeg])]
          rw [hb5_f rBasePos (finR_ne (by decide))]; simp [b4],
        by
          change s0.regs rBaseNeg = baseNeg
          simp [s0, b7, b6, upd_ne rBaseNeg rPtr (by simp [rBaseNeg, rPtr]),
            upd_ne rBaseNeg rQ (by simp [rBaseNeg, rQ])],
        by
          change s0.regs rOne = 1
          rw [hs0_keep rOne (by simp [rOne, rQ, rPtr, rBaseNeg, rCode, rBasePos, rTmp, rB])]
          simp [x1, upd_ne rOne rVal (by simp [rOne, rVal]), upd_ne rOne rM (by simp [rOne, rM]),
            upd_ne rOne rTmp (by simp [rOne, rTmp]), upd_ne rOne rN (by simp [rOne, rN])]⟩
    obtain ⟨w1, ew1, hw1_P1, hw1_ge⟩ := alg_loop_count1 (BruteP1 k Φ) (fun s hs ↦ hs.2.2.2.2.2.1)
      (fun s hs hlt ↦ exec_brutePass1Body hk Φ hfit s hs hlt)
      (by change s0.regs rQ ≤ m; rw [hs0_q0]; exact Nat.zero_le m) hP1_init
    have hw1_q : w1.regs rQ = m := le_antisymm hw1_P1.1 (by rwa [hw1_P1.2.2.2.2.2.1] at hw1_ge)
    obtain ⟨_, _, hw1_pos, hw1_neg, hw1_n, _, _, hw1_b, hw1_bp, hw1_bn, hw1_one⟩ := hw1_P1
    change ∀ addr < (n + 1) ^ k, w1.mem (basePos + addr) =
      brutePosCell k (Φ.constraints.take (w1.regs rQ)) addr at hw1_pos
    change ∀ addr < (n + 1) ^ k, w1.mem (baseNeg + addr) =
      bruteNegCell k (Φ.constraints.take (w1.regs rQ)) addr at hw1_neg
    change w1.regs rN = n at hw1_n
    change w1.regs rB = n + 1 at hw1_b
    change w1.regs rBasePos = basePos at hw1_bp
    change w1.regs rBaseNeg = baseNeg at hw1_bn
    change w1.regs rOne = 1 at hw1_one
    rw [hw1_q, List.take_length] at hw1_pos hw1_neg
    obtain ⟨w2, ew2, hw2_mem, hw2_ptr, hw2_f⟩ :=
      exec_powRegCode (w := w) rPtr rN k w1 (finR_ne (by decide))
        (hb_fits 1 (by omega))
        (hb_fits _ (by rw [hw1_n]; omega))
    rw [hw1_n] at hw2_ptr
    let w3 := w2.set rQ 0
    let p0 := w3.set rBest 0
    have ew3 : ExecWithin (B := .standard) w (.op (.const rQ 0)) w2 w3 1 :=
      ExecWithin.const (fits_zero w)
    have ep0 : ExecWithin (B := .standard) w (.op (.const rBest 0)) w3 p0 1 :=
      ExecWithin.const (fits_zero w)
    have hp0_mem : p0.mem = w1.mem := by simp [p0, w3, hw2_mem]
    have hP2_init : BruteP2 k Φ p0 :=
      ⟨by change p0.regs rQ ≤ n ^ k; simp [p0, w3, upd_ne rQ rBest (by simp [rQ, rBest])],
        fun addr ha ↦ by rw [hp0_mem]; exact hw1_pos addr ha,
        fun addr ha ↦ by rw [hp0_mem]; exact hw1_neg addr ha,
        by
          change p0.regs rN = n
          simp only [p0, w3, Data.set_regs,
            upd_ne rN rBest (by simp [rN, rBest]), upd_ne rN rQ (by simp [rN, rQ])]
          exact (hw2_f rN (finR_ne (by decide))).trans hw1_n,
        by
          change p0.regs rPtr = n ^ k
          simp [p0, w3, upd_ne rPtr rBest (by simp [rPtr, rBest]),
            upd_ne rPtr rQ (by simp [rPtr, rQ]), hw2_ptr],
        by
          change p0.regs rB = n + 1
          simp only [p0, w3, Data.set_regs,
            upd_ne rB rBest (by simp [rB, rBest]), upd_ne rB rQ (by simp [rB, rQ])]
          exact (hw2_f rB (finR_ne (by decide))).trans hw1_b,
        by
          change p0.regs rBasePos = basePos
          simp only [p0, w3, Data.set_regs,
            upd_ne rBasePos rBest (by simp [rBasePos, rBest]),
            upd_ne rBasePos rQ (by simp [rBasePos, rQ])]
          exact (hw2_f rBasePos (finR_ne (by decide))).trans hw1_bp,
        by
          change p0.regs rBaseNeg = baseNeg
          simp only [p0, w3, Data.set_regs,
            upd_ne rBaseNeg rBest (by simp [rBaseNeg, rBest]),
            upd_ne rBaseNeg rQ (by simp [rBaseNeg, rQ])]
          exact (hw2_f rBaseNeg (finR_ne (by decide))).trans hw1_bn,
        by
          change p0.regs rOne = 1
          simp only [p0, w3, Data.set_regs,
            upd_ne rOne rBest (by simp [rOne, rBest]), upd_ne rOne rQ (by simp [rOne, rQ])]
          exact (hw2_f rOne (finR_ne (by decide))).trans hw1_one,
        by change p0.regs rBest ≤ maxCSPVal k Φ; simp [p0],
        fun _ _ hlt ↦ by
          change padBaseCode n _ < p0.regs rQ at hlt
          simp [p0, w3, upd_ne rQ rBest (by simp [rQ, rBest])] at hlt⟩
    obtain ⟨pEnd, epEnd, hpEnd_P2, hpEnd_ge⟩ :=
      alg_loop_count1 (BruteP2 k Φ) (fun s hs ↦ hs.2.2.2.2.1)
        (fun s hs hlt ↦ exec_brutePass2Body hk Φ hn_pos hfit s hs hlt)
        (by change p0.regs rQ ≤ n ^ k; simp [p0, w3, upd_ne rQ rBest (by simp [rQ, rBest])])
        hP2_init
    have hpEnd_q : pEnd.regs rQ = n ^ k :=
      le_antisymm hpEnd_P2.1 (by rwa [hpEnd_P2.2.2.2.2.1] at hpEnd_ge)
    let y := pEnd.set rAns (pEnd.regs rBest)
    have ey_copy : ExecWithin (B := .standard) w (.op (.copy rAns rBest)) pEnd y 1 :=
      ExecWithin.copy
    have eMain := eb1.seq (eb2.seq (eb3.seq (eb4.seq (eb5.seq (eb6.seq (eb7.seq (es0.seq
      (ew1.seq (ew2.seq (ew3.seq (ep0.seq (epEnd.seq ey_copy))))))))))))
    have eBr := alg_branch_neg (c1 := .op (.const rAns 0)) hc_nlt eMain
    have hp0_q0 : p0.regs rQ = 0 := by
      simp [p0, w3, upd_ne rQ rBest (by simp [rQ, rBest])]
    refine ⟨y, (eSetup eBr).mono (by
        change 5 + (1 + (1 + (1 + (1 + ((k + 2) + (1 + (1 + (1 + (((m - s0.regs rQ) *
          (C_p1 - 2 + 2) + 2) + ((k + 2) + (1 + (1 + (((n ^ k - p0.regs rQ) *
          (C_p2 - 2 + 2) + 2) + 1)))))))))))) + 2) ≤
          C_p1 * (m + 1) + C_p2 * (n ^ k + 1) + 4 * k + 40
        rw [hs0_q0, hp0_q0, Nat.sub_zero, Nat.sub_zero,
          Nat.mul_comm m _, Nat.mul_comm (n ^ k) _]
        have hCp1 : 2 ≤ C_p1 := by dsimp only [C_p1]; omega
        have hCp2 : 2 ≤ C_p2 := by dsimp only [C_p2]; omega
        rw [Nat.sub_add_cancel hCp1, Nat.sub_add_cancel hCp2,
          Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
        omega),
      ?_⟩
    change y.regs rAns = maxCSPVal k Φ
    simp only [y, Data.set_regs, Function.update_self]
    refine le_antisymm hpEnd_P2.2.2.2.2.2.2.2.2.2.1 ?_
    rw [maxCSPVal_eq_sup_powersetCard]
    refine Finset.sup_le fun S hS ↦ hpEnd_P2.2.2.2.2.2.2.2.2.2.2 S hS ?_
    rw [hpEnd_q]
    exact padBaseCode_lt_pow _ fun i ↦ ((S.sort (· ≤ ·))[i.val]'_).isLt

/-- **Theorem 4.3(3)** (`article.tex:175, 481`, `maxCSP_k(F)`): for every Boolean constraint family
`F` and every `k : ℕ`, `maxCSP_k(F)` is solvable in `O(m + n^k)` Word-RAM time. -/
theorem maxCSPInLinearPlusRate_self (F : ConstraintFamily) (k : ℕ) :
    MaxCSPInLinearPlusRate F k (k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa using maxCSPInLinearPlusRate_zero F
  · have hk : 1 ≤ k := hk_pos
    let W := max (familyMaxArity F) k
    let R := 18 + k + W
    let C_mult := (2 ^ k * 4 ^ familyMaxArity F + familyMaxArity F + F.length + k + 20) * 4
    let C_mult_top := C_mult * 2 ^ k
    let kW := Nat.log 2 (C_mult_top + 1) + 1 + k
    let T_sub := 2 * (W * (5 * W + 1) + 1) + 6 * W + 2 * k + 20
    let C_p1 := 2 ^ familyMaxArity F * T_sub + 12 * F.length + 30
    let T_mk := 2 * (k * (5 * k + 1) + 1) + 7 * k + 15
    let C_p2 := 2 ^ k * T_mk + 5 * k + 30
    let timeFn (Φ : CSPInstance F) (_w : ℕ) : ℕ :=
      C_p1 * (Φ.constraints.length + 1) + C_p2 * (Φ.n ^ k + 1) + 4 * k + 40
    let K_tot := 2 * C_p1 + 2 * C_p2 + 4 * k + 45
    refine ⟨kW, R, (bruteMaxCSPCode F k).program ⟨17, by omega⟩, fun Φ w ↦ timeFn Φ w + 1, K_tot,
      by dsimp [kW]; omega, by dsimp [K_tot]; omega,
      Code.computesInTime_program _ ⟨17, by omega⟩ fun Φ w hw _ ↦ ?_,
      fun Φ w hn _ ↦ ?_⟩
    · have hfit_mult : Fits w (C_mult_top * Φ.scale ^ k) :=
        fits_const_mul_pow_of_logWidth (by have := Φ.three_le_scale; omega) hw
      have hfit : Fits w (C_mult * (Φ.scale + 3) ^ k) :=
        hfit_mult.of_le (by
          have h3 : 3 ≤ Φ.scale := Φ.three_le_scale
          have hsc : (Φ.scale + 3) ^ k ≤ 2 ^ k * Φ.scale ^ k := by
            calc (Φ.scale + 3) ^ k ≤ (2 * Φ.scale) ^ k := Nat.pow_le_pow_left (by omega) k
              _ = 2 ^ k * Φ.scale ^ k := Nat.mul_pow 2 Φ.scale k
          calc C_mult * (Φ.scale + 3) ^ k ≤ C_mult * (2 ^ k * Φ.scale ^ k) :=
              Nat.mul_le_mul_left C_mult hsc
            _ = C_mult_top * Φ.scale ^ k := by dsimp [C_mult_top]; ring)
      exact exec_bruteMaxCSPCode hk Φ hfit
    · rw [Real.rpow_natCast]
      have hnk1 : 1 ≤ Φ.n ^ k := Nat.one_le_pow k Φ.n hn
      have hnat : timeFn Φ w + 1 ≤ K_tot * (Φ.constraints.length + Φ.n ^ k) := by
        dsimp only [timeFn, K_tot]
        nlinarith
      have hc : ((timeFn Φ w + 1 : ℕ) : ℝ) ≤
          ((K_tot * (Φ.constraints.length + Φ.n ^ k) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hc ⊢
      exact hc

/-- **Theorem 4.3(3)** (`article.tex:175, 481`, `minCSP_k(F)`): for every Boolean constraint family
`F` and every `k : ℕ`, `minCSP_k(F)` is solvable in `O(m + n^k)` Word-RAM time. -/
theorem minCSPInLinearPlusRate_self (F : ConstraintFamily) (k : ℕ) :
    MinCSPInLinearPlusRate F k (k : ℝ) :=
  (maxCSPInLinearPlusRate_neg_iff_minCSPInLinearPlusRate (Nat.cast_nonneg k)).mp
    (maxCSPInLinearPlusRate_self (negConstraintFamily F) k)

/-- Set-instance `O(n^k)` corollary of Theorem 4.3(3) when `familyMaxArity F ≤ k`
(`article.tex:481`). -/
theorem maxCSPSetAtRate_self {F : ConstraintFamily} (k : ℕ) (har : familyMaxArity F ≤ k) :
    MaxCSPSetAtRate F k (k : ℝ) :=
  maxCSPSetAtRate_of_linearPlusRate (by exact_mod_cast har) (maxCSPInLinearPlusRate_self F k)

/-- Set-instance `O(n^k)` `minCSP_k(F)` corollary of Theorem 4.3(3) when `familyMaxArity F ≤ k`
(`article.tex:481`). -/
theorem minCSPSetAtRate_self {F : ConstraintFamily} (k : ℕ) (har : familyMaxArity F ≤ k) :
    MinCSPSetAtRate F k (k : ℝ) :=
  (maxCSPSetAtRate_neg_iff_minCSPSetAtRate (Nat.cast_nonneg k)).mp
    (maxCSPSetAtRate_self k (by rwa [familyMaxArity_negConstraintFamily]))

end Papers.arxiv_2505_17314

end
