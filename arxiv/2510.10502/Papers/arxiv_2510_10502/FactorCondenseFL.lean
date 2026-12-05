module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Huang, Jungong Xue, "Exact deflation
   for accurate SVD computation of nonnegative bidiagonal products of arbitrary rank",
   arXiv:2510.10502, https://arxiv.org/abs/2510.10502v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10502.ExtractionFL
public import Papers.arxiv_2510_10502.GivensChaseFL

import TauCeti.Analysis.InnerProductSpace.SingularValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Floating-Point Bidiagonal Factor Updates and Product Condensation

This module formalizes floating-point sequential factor condensation (`leftMulFactorBDFL`,
`rightMulFactorBDFL`, `BidiagProd.leftSplitBDRepFL`, `BidiagProd.rightSplitBDRepFL`,
`BidiagProd.toBDRepFL`) together with exact `RoundEnv.zero` evaluation, positive scaling,
$O(S r \mu)$ compound-minor perturbation bounds (`eq:rk1`), and $O(S r \mu)$ singular-value
bounds (`eq:er1`) for Rong Huang and Jungong Xue (`arXiv:2510.10502v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2510_10502.leftMulFactorBDFL`,
  `Papers.arxiv_2510_10502.rightMulFactorBDFL`: floating-point rectangular bidiagonal factor
  updates preserving unit-normalization, positive scaling, and `(F.numPairs * 121 * (dim + 1))`
  minor accuracy.
* `Papers.arxiv_2510_10502.BidiagProd.leftSplitBDRepFL`,
  `Papers.arxiv_2510_10502.BidiagProd.rightSplitBDRepFL`,
  `Papers.arxiv_2510_10502.BidiagProd.toBDRepFL`: floating-point condensation of left/right
  product splits and full arbitrary-rank bidiagonal product chains along `dims T`.
* `Papers.arxiv_2510_10502.BidiagProd.splitBDRepFL_minor_sv_spec`: combined minor, rank, and
  singular-value accuracy bound at a cut index `T ≤ K`.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 3
  (`\label{lb}`, lines 493–497), Section 4.2 (lines 685–689), and Section 4.3 (`\label{er1}`,
  lines 865–873).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

noncomputable section

/-! ### 1. Floating-point rectangular factor updates (`leftMulFactorBDFL`, `rightMulFactorBDFL`) -/

section FactorUpdatesFL

/-- Floating-point left-multiplication of `B : BDRep n₂ m ℝ` by a rectangular bidiagonal factor
`F : BidiagFactor n₁ n₂ ℝ`. -/
def leftMulFactorBDFL {n₁ n₂ m : ℕ} (F : BidiagFactor n₁ n₂ ℝ) (B : BDRep n₂ m ℝ)
    (ρ : RoundEnv) : BDRep n₁ m ℝ :=
  if F.isUpper then
    (leftMulBiuppBDFL F.firstIdx F.endIdx F.barVal F.offVal B (ρ.sub 0)).resizeRowsFL n₁
      (ρ.sub 1)
  else
    leftMulBilowBDFL F.firstIdx F.endIdx F.barVal F.offVal (B.resizeRowsFL n₁ (ρ.sub 0))
      (ρ.sub 1)

theorem leftMulFactorBDFL_isUnitNormalized {n₁ n₂ m : ℕ} (F : BidiagFactor n₁ n₂ ℝ)
    {B : BDRep n₂ m ℝ} (hB : B.IsUnitNormalized) (ρ : RoundEnv) :
    (leftMulFactorBDFL F B ρ).IsUnitNormalized := by
  dsimp [leftMulFactorBDFL]; split_ifs
  · have hu := leftMulBiuppBDFL_isUnitNormalized F.firstIdx F.endIdx F.barVal F.offVal hB (ρ.sub 0)
    rw [BDRep.resizeRowsFL_eq_resizeRows hu]
    exact BDRep.resizeRows_isUnitNormalized n₁ hu
  · rw [BDRep.resizeRowsFL_eq_resizeRows hB]
    exact leftMulBilowBDFL_isUnitNormalized F.firstIdx F.endIdx F.barVal F.offVal
      (BDRep.resizeRows_isUnitNormalized n₁ hB) (ρ.sub 1)

/-- Full floating-point specification of `leftMulFactorBDFL`. -/
theorem leftMulFactorBDFL_spec {n₁ n₂ m kB : ℕ} (F : BidiagFactor n₁ n₂ ℝ) {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) (hF : F.IsNonneg)
    {B₀ B : BDRep n₂ m ℝ} (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsB : BDRep.PosScaled B₀ B)
    (hrB : HasRelMinorPerturb (stepRelBound kB μ) B₀.eval B.eval) :
    let res₀ := leftMulFactorBDFL F B₀ RoundEnv.zero
    let res := leftMulFactorBDFL F B ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = F.eval * B₀.eval ∧
      BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
      HasRelMinorPerturb (stepRelBound (kB + F.numPairs * (121 * (m + 1))) μ)
        (F.eval * B₀.eval) res.eval := by
  have hB : B.IsNonneg := hpsB.isNonneg hB₀
  have hB_u : B.IsUnitNormalized := hpsB.sameSign.isUnitNormalized hB₀_u
  have hF_cn : F.eval.IsTotallyNonnegRect := F.isTotallyNonnegRect hF
  have hB0_cn : B₀.eval.IsTotallyNonnegRect := B₀.isTotallyNonnegRect hB₀
  have hB_cn : B.eval.IsTotallyNonnegRect := B.isTotallyNonnegRect hB
  dsimp only [leftMulFactorBDFL]; rw [BidiagFactor.eval_def]
  split_ifs with hup
  · have hnp : F.numPairs = min F.endIdx n₂ - F.firstIdx :=
      congrArg (fun b ↦ min F.endIdx (if b then n₂ else n₁) - F.firstIdx) hup
    obtain ⟨hm0_nn, hm0_u, hm0_ev, hm_ps, _, hm_pert⟩ := leftMulBiuppBDFL_spec
      F.firstIdx F.endIdx hμ0 hμ1 (hρ.sub 0) hF.1 hF.2 hB₀ hB₀_u
      (fun _ _ _ ↦ .refl _) (fun _ _ _ ↦ .refl _) hpsB
    have hm_u : (leftMulBiuppBDFL F.firstIdx F.endIdx F.barVal F.offVal B
        (ρ.sub 0)).IsUnitNormalized :=
      leftMulBiuppBDFL_isUnitNormalized _ _ _ _ hB_u (ρ.sub 0)
    rw [RoundEnv.sub_zero, RoundEnv.sub_zero, BDRep.resizeRowsFL_eq_resizeRows hm0_u,
      BDRep.resizeRowsFL_eq_resizeRows hm_u]
    have hps_res := resizeRows_posScaled n₁ hm_ps
    have hres0_nn := BDRep.resizeRows_isNonneg n₁ hm0_nn
    refine ⟨hres0_nn, BDRep.resizeRows_isUnitNormalized n₁ hm0_u, ?_, hps_res,
      hps_res.isNonneg hres0_nn, ?_⟩
    · rw [BDRep.resizeRows_eval, hm0_ev, Matrix.mul_assoc]
    · have hrect := refl_step μ (rectId n₁ n₂ ℝ)
      have hbi_cn : (biupp n₂ F.firstIdx F.endIdx F.barVal F.offVal).IsTotallyNonnegRect :=
        isTotallyNonnegRect_biupp n₂ F.firstIdx F.endIdx hF.1 hF.2
      have h1 : HasRelMinorPerturb (stepRelBound kB μ)
          ((rectId n₁ n₂ ℝ * biupp n₂ F.firstIdx F.endIdx F.barVal F.offVal) * B₀.eval)
          ((rectId n₁ n₂ ℝ * biupp n₂ F.firstIdx F.endIdx F.barVal F.offVal) * B.eval) := by
        simpa only [Nat.zero_add] using HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
          ((isTotallyNonnegRect_rectId n₁ n₂).mul hbi_cn) hB0_cn
          (refl_step μ (rectId n₁ n₂ ℝ * biupp n₂ F.firstIdx F.endIdx F.barVal F.offVal)) hrB
      have h2 : HasRelMinorPerturb
          (stepRelBound ((min F.endIdx n₂ - F.firstIdx) * (60 * (m + 1))) μ)
          ((rectId n₁ n₂ ℝ * biupp n₂ F.firstIdx F.endIdx F.barVal F.offVal) * B.eval)
          ((leftMulBiuppBDFL F.firstIdx F.endIdx F.barVal F.offVal B
            (ρ.sub 0)).resizeRows n₁).eval := by
        rw [BDRep.resizeRows_eval, Matrix.mul_assoc]
        simpa only [Nat.zero_add] using HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
          (isTotallyNonnegRect_rectId n₁ n₂) (hbi_cn.mul hB_cn) hrect hm_pert
      refine (h1.trans_stepRelBound hμ0 hμ1 h2).mono (stepRelBound_mono_left ?_ hμ0 hμ1)
      rw [hnp]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) kB
  · have hnp : F.numPairs = min F.endIdx n₁ - F.firstIdx :=
      congrArg (fun b ↦ min F.endIdx (if b then n₂ else n₁) - F.firstIdx)
        (Bool.eq_false_of_ne_true hup)
    rw [RoundEnv.sub_zero, RoundEnv.sub_zero, BDRep.resizeRowsFL_eq_resizeRows hB₀_u,
      BDRep.resizeRowsFL_eq_resizeRows hB_u]
    have hps_rz := resizeRows_posScaled n₁ hpsB
    obtain ⟨hr0_nn, hr0_u, hr0_ev, hr_ps, hr_nn, hr_pert⟩ := leftMulBilowBDFL_spec
      F.firstIdx F.endIdx hμ0 hμ1 (hρ.sub 1) hF.1 hF.2 (BDRep.resizeRows_isNonneg n₁ hB₀)
      (BDRep.resizeRows_isUnitNormalized n₁ hB₀_u) (fun _ _ _ ↦ .refl _) (fun _ _ _ ↦ .refl _)
      hps_rz
    refine ⟨hr0_nn, hr0_u, ?_, hr_ps, hr_nn, ?_⟩
    · rw [hr0_ev, BDRep.resizeRows_eval, Matrix.mul_assoc]
    · have hbi_cn : (bilow n₁ F.firstIdx F.endIdx F.barVal F.offVal).IsTotallyNonnegRect :=
        isTotallyNonnegRect_bilow n₁ F.firstIdx F.endIdx hF.1 hF.2
      have h1 : HasRelMinorPerturb (stepRelBound kB μ)
          ((bilow n₁ F.firstIdx F.endIdx F.barVal F.offVal * rectId n₁ n₂ ℝ) * B₀.eval)
          ((bilow n₁ F.firstIdx F.endIdx F.barVal F.offVal * rectId n₁ n₂ ℝ) * B.eval) := by
        simpa only [Nat.zero_add] using HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
          (hbi_cn.mul (isTotallyNonnegRect_rectId n₁ n₂)) hB0_cn
          (refl_step μ (bilow n₁ F.firstIdx F.endIdx F.barVal F.offVal * rectId n₁ n₂ ℝ)) hrB
      have h1' : HasRelMinorPerturb (stepRelBound kB μ)
          ((bilow n₁ F.firstIdx F.endIdx F.barVal F.offVal * rectId n₁ n₂ ℝ) * B₀.eval)
          (bilow n₁ F.firstIdx F.endIdx F.barVal F.offVal * (B.resizeRows n₁).eval) := by
        simpa only [Matrix.mul_assoc, BDRep.resizeRows_eval] using h1
      rw [← hnp] at hr_pert
      exact h1'.trans_stepRelBound hμ0 hμ1 hr_pert

/-- Floating-point right-multiplication of `B : BDRep n m₁ ℝ` by a rectangular bidiagonal factor
`F : BidiagFactor m₁ m₂ ℝ` via transpose duality. -/
def rightMulFactorBDFL {n m₁ m₂ : ℕ} (B : BDRep n m₁ ℝ) (F : BidiagFactor m₁ m₂ ℝ)
    (ρ : RoundEnv) : BDRep n m₂ ℝ :=
  (leftMulFactorBDFL F.transpose B.transpose ρ).transpose

theorem rightMulFactorBDFL_isUnitNormalized {n m₁ m₂ : ℕ} {B : BDRep n m₁ ℝ}
    (hB : B.IsUnitNormalized) (F : BidiagFactor m₁ m₂ ℝ) (ρ : RoundEnv) :
    (rightMulFactorBDFL B F ρ).IsUnitNormalized :=
  BDRep.isUnitNormalized_transpose_iff.mpr
    (leftMulFactorBDFL_isUnitNormalized F.transpose (BDRep.isUnitNormalized_transpose_iff.mpr hB) ρ)

private lemma bidiagFactor_transpose_numPairs {n m : ℕ} {R : Type*} (F : BidiagFactor n m R) :
    F.transpose.numPairs = F.numPairs := by
  change min F.endIdx (if !F.isUpper then n else m) - F.firstIdx =
    min F.endIdx (if F.isUpper then m else n) - F.firstIdx
  cases F.isUpper <;> simp

private lemma bidiagFactor_transpose_isNonneg {n m : ℕ} {R : Type*} [Zero R] [Preorder R]
    {F : BidiagFactor n m R} (hF : F.IsNonneg) : F.transpose.IsNonneg := hF

/-- Full floating-point specification of `rightMulFactorBDFL`. -/
theorem rightMulFactorBDFL_spec {n m₁ m₂ kB : ℕ} (F : BidiagFactor m₁ m₂ ℝ) {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) (hF : F.IsNonneg)
    {B₀ B : BDRep n m₁ ℝ} (hB₀ : B₀.IsNonneg) (hB₀_u : B₀.IsUnitNormalized)
    (hpsB : BDRep.PosScaled B₀ B)
    (hrB : HasRelMinorPerturb (stepRelBound kB μ) B₀.eval B.eval) :
    let res₀ := rightMulFactorBDFL B₀ F RoundEnv.zero
    let res := rightMulFactorBDFL B F ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = B₀.eval * F.eval ∧
      BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
      HasRelMinorPerturb (stepRelBound (kB + F.numPairs * (121 * (n + 1))) μ)
        (B₀.eval * F.eval) res.eval := by
  have hrB_tr : HasRelMinorPerturb (stepRelBound kB μ) B₀.transpose.eval B.transpose.eval := by
    rw [BDRep.transpose_eval, BDRep.transpose_eval]; exact hrB.transpose
  obtain ⟨h0_nn, h0_u, h0_ev, h_ps, h_nn, h_pert⟩ := leftMulFactorBDFL_spec F.transpose hμ0 hμ1 hρ
    (bidiagFactor_transpose_isNonneg hF) (BDRep.isNonneg_transpose_iff.mpr hB₀)
    (BDRep.isUnitNormalized_transpose_iff.mpr hB₀_u) hpsB.transpose hrB_tr
  refine ⟨BDRep.isNonneg_transpose_iff.mpr h0_nn, BDRep.isUnitNormalized_transpose_iff.mpr h0_u,
    ?_, h_ps.transpose, BDRep.isNonneg_transpose_iff.mpr h_nn, ?_⟩
  · rw [rightMulFactorBDFL, BDRep.transpose_eval, h0_ev, F.transpose_eval, BDRep.transpose_eval,
      ← Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [← hasRelMinorPerturb_transpose_iff, rightMulFactorBDFL, BDRep.transpose_eval,
      Matrix.transpose_mul, ← BDRep.transpose_eval, ← F.transpose_eval,
      ← bidiagFactor_transpose_numPairs F]
    exact h_pert

end FactorUpdatesFL

/-! ### 2. Floating-point `BidiagProd` splits and minor/singular-value accuracy -/

section BidiagProdCondenseFL

private def leftRangeBDRepFL {K : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims ℝ) (T : ℕ) :
    ∀ (a : ℕ), a ≤ T → RoundEnv → BDRep (dims a) (dims T) ℝ
  | a, ha, ρ =>
    if h : a < T then
      leftMulFactorBDFL (P.factors a) (leftRangeBDRepFL P T (a + 1) h (ρ.sub 0)) (ρ.sub 1)
    else
      (BDRep.identity (dims T) ℝ).castDim (congrArg dims (by omega)) rfl
termination_by a => T - a

private theorem leftRangeBDRepFL_unit {K : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims ℝ) (T : ℕ) :
    ∀ (a : ℕ) (ha : a ≤ T) (ρ : RoundEnv), (leftRangeBDRepFL P T a ha ρ).IsUnitNormalized
  | a, ha, ρ => by
    rw [leftRangeBDRepFL]; split_ifs with h
    · exact leftMulFactorBDFL_isUnitNormalized _ (leftRangeBDRepFL_unit P T (a + 1) h (ρ.sub 0)) _
    · exact BDRep.castDim_isUnitNormalized (congrArg dims (by omega)) rfl fun _ _ _ ↦ Or.inr rfl
termination_by a => T - a

private theorem leftRangeBDRepFL_spec {K : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims ℝ)
    {T : ℕ} (hT : T ≤ K) (hP : P.IsNonneg) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ∀ (a : ℕ) (ha : a ≤ T) (ρ : RoundEnv), ρ.BoundedBy μ →
      let res₀ := leftRangeBDRepFL P T a ha RoundEnv.zero
      let res := leftRangeBDRepFL P T a ha ρ
      res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧
        res₀.eval = chainMatProd dims (fun k ↦ (P.factors k).eval) a T ha ∧
        BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
        HasRelMinorPerturb
          (stepRelBound ((∑ k ∈ Finset.Ico a T, (P.factors k).numPairs) * (121 * (dims T + 1)))
            μ)
          res₀.eval res.eval
  | a, ha, ρ, hρ => by
    rw [leftRangeBDRepFL, leftRangeBDRepFL]
    split_ifs with h
    · obtain ⟨hr0_nn, hr0_u, hr0_ev, hr_ps, _, hr_pert⟩ :=
        leftRangeBDRepFL_spec P hT hP hμ0 hμ1 (a + 1) h (ρ.sub 0) (hρ.sub 0)
      have hFa : (P.factors a).IsNonneg := hP a (lt_of_lt_of_le h hT)
      obtain ⟨h0_nn, h0_u, h0_ev, h_ps, h_nn, h_pert⟩ :=
        leftMulFactorBDFL_spec (P.factors a) hμ0 hμ1 (hρ.sub 1) hFa hr0_nn hr0_u hr_ps hr_pert
      rw [RoundEnv.sub_zero, RoundEnv.sub_zero]
      have hev : (leftMulFactorBDFL (P.factors a) (leftRangeBDRepFL P T (a + 1) h RoundEnv.zero)
          RoundEnv.zero).eval = chainMatProd dims (fun k ↦ (P.factors k).eval) a T ha := by
        rw [h0_ev, hr0_ev, chainMatProd_succ_left _ _ h]
      refine ⟨h0_nn, h0_u, hev, h_ps, h_nn, ?_⟩
      rw [h0_ev]
      have hico : ∑ k ∈ Finset.Ico a T, (P.factors k).numPairs =
          (P.factors a).numPairs + ∑ k ∈ Finset.Ico (a + 1) T, (P.factors k).numPairs :=
        Finset.sum_eq_sum_Ico_succ_bot h fun k ↦ (P.factors k).numPairs
      rw [hico, Nat.add_mul, Nat.add_comm]
      exact h_pert
    · have haT : a = T := by omega
      subst haT
      have hid := BDRep.isNonneg_identity (dims a) ℝ
      refine ⟨BDRep.castDim_isNonneg _ rfl hid.1, BDRep.castDim_isUnitNormalized _ rfl hid.2, ?_,
        BDRep.PosScaled.refl _, BDRep.castDim_isNonneg _ rfl hid.1, ?_⟩
      · rw [BDRep.castDim_eval, BDRep.identity_eval, chainMatProd_self]; rfl
      · rw [Finset.Ico_self, Finset.sum_empty, Nat.zero_mul]
        exact refl_step μ _
termination_by a => T - a

/-- Floating-point condensed bidiagonal representation of the left split factor
$A_2 = B_1 \cdots B_T$. -/
def BidiagProd.leftSplitBDRepFL {K : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims ℝ) (T : ℕ)
    (ρ : RoundEnv) : BDRep (dims 0) (dims T) ℝ :=
  leftRangeBDRepFL P T 0 (Nat.zero_le T) ρ

theorem BidiagProd.leftSplitBDRepFL_isUnitNormalized {K : ℕ} {dims : ℕ → ℕ}
    (P : BidiagProd K dims ℝ) (T : ℕ) (ρ : RoundEnv) :
    (P.leftSplitBDRepFL T ρ).IsUnitNormalized :=
  leftRangeBDRepFL_unit P T 0 (Nat.zero_le T) ρ

/-- Full floating-point specification of `BidiagProd.leftSplitBDRepFL`. -/
theorem BidiagProd.leftSplitBDRepFL_spec {K : ℕ} {dims : ℕ → ℕ} {P : BidiagProd K dims ℝ}
    {T : ℕ} (hT : T ≤ K) (hP : P.IsNonneg) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {ρ : RoundEnv} (hρ : ρ.BoundedBy μ) :
    let res₀ := P.leftSplitBDRepFL T RoundEnv.zero
    let res := P.leftSplitBDRepFL T ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = P.leftSplit T ∧
      BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
      HasRelMinorPerturb (stepRelBound (P.leftPairs T * (121 * (dims T + 1))) μ)
        (P.leftSplit T) res.eval := by
  have h := leftRangeBDRepFL_spec P hT hP hμ0 hμ1 0 (Nat.zero_le T) ρ hρ
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  rw [← BidiagProd.leftSplit_def] at h3; rw [← Finset.range_eq_Ico] at h6
  exact ⟨h1, h2, h3, h4, h5, by rwa [h3] at h6⟩

private def rightRangeBDRepFL {K : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims ℝ) (T : ℕ) :
    ∀ (b : ℕ), T ≤ b → RoundEnv → BDRep (dims T) (dims b) ℝ
  | 0, hT0, _ => (BDRep.identity (dims T) ℝ).castDim rfl (congrArg dims (by omega))
  | b + 1, hTb, ρ =>
    if h : T ≤ b then
      rightMulFactorBDFL (rightRangeBDRepFL P T b h (ρ.sub 0)) (P.factors b) (ρ.sub 1)
    else
      (BDRep.identity (dims T) ℝ).castDim rfl (congrArg dims (by omega))

private theorem rightRangeBDRepFL_unit {K : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims ℝ) (T : ℕ) :
    ∀ (b : ℕ) (hTb : T ≤ b) (ρ : RoundEnv), (rightRangeBDRepFL P T b hTb ρ).IsUnitNormalized
  | 0, _, _ => BDRep.castDim_isUnitNormalized rfl (congrArg dims (by omega)) fun _ _ _ ↦ Or.inr rfl
  | b + 1, hTb, ρ => by
    dsimp [rightRangeBDRepFL]; split_ifs with h
    · exact rightMulFactorBDFL_isUnitNormalized (rightRangeBDRepFL_unit P T b h (ρ.sub 0)) _ _
    · exact BDRep.castDim_isUnitNormalized rfl (congrArg dims (by omega)) fun _ _ _ ↦ Or.inr rfl

private theorem rightRangeBDRepFL_spec {K : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims ℝ) (T : ℕ)
    (hP : P.IsNonneg) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ∀ (b : ℕ) (hTb : T ≤ b), b ≤ K → ∀ (ρ : RoundEnv), ρ.BoundedBy μ →
      let res₀ := rightRangeBDRepFL P T b hTb RoundEnv.zero
      let res := rightRangeBDRepFL P T b hTb ρ
      res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧
        res₀.eval = chainMatProd dims (fun k ↦ (P.factors k).eval) T b hTb ∧
        BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
        HasRelMinorPerturb
          (stepRelBound ((∑ k ∈ Finset.Ico T b, (P.factors k).numPairs) * (121 * (dims T + 1)))
            μ)
          res₀.eval res.eval
  | 0, hT0, _, ρ, _ => by
    have hT : T = 0 := Nat.eq_zero_of_le_zero hT0
    subst hT
    have hid := BDRep.isNonneg_identity (dims 0) ℝ
    have hnn0 : ((BDRep.identity (dims 0) ℝ).castDim rfl rfl).IsNonneg :=
      BDRep.castDim_isNonneg rfl rfl hid.1
    have hu0 : ((BDRep.identity (dims 0) ℝ).castDim rfl rfl).IsUnitNormalized :=
      BDRep.castDim_isUnitNormalized rfl rfl hid.2
    refine ⟨hnn0, hu0, ?_, BDRep.PosScaled.refl _, hnn0, ?_⟩
    · rw [rightRangeBDRepFL, BDRep.castDim_eval, BDRep.identity_eval, chainMatProd_self]; rfl
    · rw [Finset.Ico_self, Finset.sum_empty, Nat.zero_mul]
      exact refl_step μ _
  | b + 1, hTb, hbK, ρ, hρ => by
    dsimp [rightRangeBDRepFL]; split_ifs with h
    · obtain ⟨hr0_nn, hr0_u, hr0_ev, hr_ps, _, hr_pert⟩ :=
        rightRangeBDRepFL_spec P T hP hμ0 hμ1 b h (Nat.le_of_succ_le hbK) (ρ.sub 0) (hρ.sub 0)
      have hFb : (P.factors b).IsNonneg := hP b (Nat.lt_of_succ_le hbK)
      obtain ⟨h0_nn, h0_u, h0_ev, h_ps, h_nn, h_pert⟩ :=
        rightMulFactorBDFL_spec (P.factors b) hμ0 hμ1 (hρ.sub 1) hFb hr0_nn hr0_u hr_ps hr_pert
      rw [RoundEnv.sub_zero, RoundEnv.sub_zero]
      have hev : (rightMulFactorBDFL (rightRangeBDRepFL P T b h RoundEnv.zero) (P.factors b)
          RoundEnv.zero).eval = chainMatProd dims (fun k ↦ (P.factors k).eval) T (b + 1) hTb := by
        rw [h0_ev, hr0_ev, chainMatProd_succ_right _ _ h]
      refine ⟨h0_nn, h0_u, hev, h_ps, h_nn, ?_⟩
      rw [h0_ev, Finset.sum_Ico_succ_top h, Nat.add_mul]
      exact h_pert
    · have hTeq : T = b + 1 := by omega
      subst hTeq
      have hid := BDRep.isNonneg_identity (dims (b + 1)) ℝ
      have hnn0 : ((BDRep.identity (dims (b + 1)) ℝ).castDim rfl rfl).IsNonneg :=
        BDRep.castDim_isNonneg rfl rfl hid.1
      have hu0 : ((BDRep.identity (dims (b + 1)) ℝ).castDim rfl rfl).IsUnitNormalized :=
        BDRep.castDim_isUnitNormalized rfl rfl hid.2
      refine ⟨hnn0, hu0, ?_, BDRep.PosScaled.refl _, hnn0, ?_⟩
      · rw [BDRep.castDim_eval, BDRep.identity_eval, chainMatProd_self]; rfl
      · rw [Finset.Ico_self, Finset.sum_empty, Nat.zero_mul]
        exact refl_step μ _

/-- Floating-point condensed bidiagonal representation of the right split factor
$A_1 = B_{T+1} \cdots B_K$. -/
def BidiagProd.rightSplitBDRepFL {K : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims ℝ) (T : ℕ)
    (hT : T ≤ K) (ρ : RoundEnv) : BDRep (dims T) (dims K) ℝ :=
  rightRangeBDRepFL P T K hT ρ

theorem BidiagProd.rightSplitBDRepFL_isUnitNormalized {K : ℕ} {dims : ℕ → ℕ}
    (P : BidiagProd K dims ℝ) (T : ℕ) (hT : T ≤ K) (ρ : RoundEnv) :
    (P.rightSplitBDRepFL T hT ρ).IsUnitNormalized :=
  rightRangeBDRepFL_unit P T K hT ρ

/-- Full floating-point specification of `BidiagProd.rightSplitBDRepFL`. -/
theorem BidiagProd.rightSplitBDRepFL_spec {K : ℕ} {dims : ℕ → ℕ} {P : BidiagProd K dims ℝ}
    {T : ℕ} (hT : T ≤ K) (hP : P.IsNonneg) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    {ρ : RoundEnv} (hρ : ρ.BoundedBy μ) :
    let res₀ := P.rightSplitBDRepFL T hT RoundEnv.zero
    let res := P.rightSplitBDRepFL T hT ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = P.rightSplit T hT ∧
      BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
      HasRelMinorPerturb (stepRelBound (P.rightPairs T * (121 * (dims T + 1))) μ)
        (P.rightSplit T hT) res.eval := by
  have h := rightRangeBDRepFL_spec P T hP hμ0 hμ1 K hT le_rfl ρ hρ
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  rw [← BidiagProd.rightSplit_def] at h3
  exact ⟨h1, h2, h3, h4, h5, by rwa [h3] at h6⟩

/-- Floating-point condensed bidiagonal representation of an arbitrary-rank bidiagonal product
`P`. -/
def BidiagProd.toBDRepFL {K : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims ℝ) (ρ : RoundEnv) :
    BDRep (dims 0) (dims K) ℝ :=
  if dims K ≤ dims 0 then P.leftSplitBDRepFL K ρ else P.rightSplitBDRepFL 0 (Nat.zero_le K) ρ

theorem BidiagProd.toBDRepFL_isUnitNormalized {K : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims ℝ)
    (ρ : RoundEnv) : P.toBDRepFL ρ |>.IsUnitNormalized := by
  dsimp [BidiagProd.toBDRepFL]; split_ifs
  exacts [P.leftSplitBDRepFL_isUnitNormalized K ρ,
    P.rightSplitBDRepFL_isUnitNormalized 0 (Nat.zero_le K) ρ]

/-- Full floating-point specification of `BidiagProd.toBDRepFL` with `O(S * min n₀ n_K * μ)`
minor error. -/
theorem BidiagProd.toBDRepFL_spec {K : ℕ} {dims : ℕ → ℕ} {P : BidiagProd K dims ℝ}
    (hP : P.IsNonneg) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) {ρ : RoundEnv} (hρ : ρ.BoundedBy μ) :
    let res₀ := P.toBDRepFL RoundEnv.zero
    let res := P.toBDRepFL ρ
    res₀.IsNonneg ∧ res₀.IsUnitNormalized ∧ res₀.eval = P.eval ∧
      BDRep.PosScaled res₀ res ∧ res.IsNonneg ∧
      HasRelMinorPerturb (stepRelBound (P.totalPairs * (121 * (min (dims 0) (dims K) + 1))) μ)
        P.eval res.eval := by
  dsimp [BidiagProd.toBDRepFL]; split_ifs with hle
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := P.leftSplitBDRepFL_spec le_rfl hP hμ0 hμ1 hρ
    have hev : P.leftSplit K = P.eval := by
      rw [P.eval_eq_leftSplit_mul_rightSplit le_rfl, P.rightSplit_self le_rfl, Matrix.mul_one]
    have hp : P.leftPairs K = P.totalPairs := rfl
    rw [hev] at h3; rw [hev, hp] at h6; rw [min_eq_right hle]; exact ⟨h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := P.rightSplitBDRepFL_spec (Nat.zero_le K) hP hμ0 hμ1 hρ
    have hev : P.rightSplit 0 (Nat.zero_le K) = P.eval := by
      rw [P.eval_eq_leftSplit_mul_rightSplit (Nat.zero_le K), P.leftSplit_zero, Matrix.one_mul]
    have h0 : P.leftPairs 0 = 0 := Finset.sum_range_zero _
    have hp : P.rightPairs 0 = P.totalPairs := by
      linarith [P.totalPairs_eq_leftPairs_add_rightPairs (Nat.zero_le K)]
    have hmin : min (dims 0) (dims K) = dims 0 := by omega
    rw [hev] at h3; rw [hev, hp] at h6; rw [hmin]; exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Combined minor, rank, and singular-value perturbation specification (`eq:rk1`, `eq:er1`) for
splitting `P` at cut index `T ≤ K` into `B₂_hat = P.leftSplitBDRepFL T ρ₂` and
`B₁_hat = P.rightSplitBDRepFL T hT ρ₁`. -/
theorem BidiagProd.splitBDRepFL_minor_sv_spec {K : ℕ} {dims : ℕ → ℕ} {P : BidiagProd K dims ℝ}
    {T : ℕ} (hT : T ≤ K) (hP : P.IsNonneg) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (h2Nμ : 2 * ((P.totalPairs * (121 * (dims T + 1)) : ℕ) : ℝ) * μ < 1)
    {ρ₂ ρ₁ : RoundEnv} (hρ₂ : ρ₂.BoundedBy μ) (hρ₁ : ρ₁.BoundedBy μ) :
    let B₂ := P.leftSplitBDRepFL T ρ₂
    let B₁ := P.rightSplitBDRepFL T hT ρ₁
    HasRelMinorPerturb (stepRelBound (P.totalPairs * (121 * (dims T + 1))) μ)
      P.eval (B₂.eval * B₁.eval) ∧
      (B₂.eval * B₁.eval).rank = P.eval.rank ∧
      ∀ i : Fin (min (dims 0) (dims K)),
        SVRelApprox (P.totalPairs * (121 * (dims T + 1))) μ
          ((P.eval.toEuclideanLin).singularValues i)
          (((B₂.eval * B₁.eval).toEuclideanLin).singularValues i) := by
  intro B₂ B₁
  obtain ⟨_, _, _, _, _, hL_pert⟩ := P.leftSplitBDRepFL_spec hT hP hμ0 hμ1 hρ₂
  obtain ⟨_, _, _, _, _, hR_pert⟩ := P.rightSplitBDRepFL_spec hT hP hμ0 hμ1 hρ₁
  have hmul := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
    (P.isTotallyNonnegRect_leftSplit hP hT) (P.isTotallyNonnegRect_rightSplit hP hT)
    hL_pert hR_pert
  rw [← P.eval_eq_leftSplit_mul_rightSplit hT, ← Nat.add_mul,
    ← P.totalPairs_eq_leftPairs_add_rightPairs hT] at hmul
  have hsv := SVRelApprox.of_minorPerturb hμ0 h2Nμ (P.isTotallyNonnegRect hP) hmul
  exact ⟨hmul, hsv.1, hsv.2⟩

end BidiagProdCondenseFL

end
end Papers.arxiv_2510_10502
