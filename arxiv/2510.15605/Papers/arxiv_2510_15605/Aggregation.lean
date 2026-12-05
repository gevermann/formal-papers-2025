module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yelda Gülfırat, Mehmet Ünver, "New
   generalizations of circular complex fuzzy sets and Gaussian weighted aggregation operators",
   arXiv:2510.15605 (v1), https://arxiv.org/abs/2510.15605. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2510_15605.Archimedean
public import Papers.arxiv_2510_15605.Defs
public import Papers.arxiv_2510_15605.GaussianOps
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Fintype.Card

/-!
# Gaussian Weighted Aggregation Operators for CC$q$-ROFVs

This module formalizes the aggregation operators in Section 3 of Gülfırat and Ünver
(arXiv:2510.15605v1):
- The circular complex $q$-rung orthopair fuzzy weighted arithmetic aggregation operator
  (Definition 10, `ccqrofwa`) and its general Archimedean generator coordinate formulas,
- The circular complex $q$-rung orthopair fuzzy weighted geometric aggregation operator
  (Definition 11, `ccqrofwg`) and its general Archimedean generator coordinate formulas,
- Closed-form `erf`/`erfInv` evaluations for the algebraic t-norm radius generator
  `Z(t) = -log t` (repaired Theorem 2, `theorem2_ccqrofwa`, and repaired Theorem 3,
  `theorem3_ccqrofwg`), together with their simplified denominator-free forms,
- Idempotency (`ccqrofwa_const`, `ccqrofwg_const`) for arbitrary Archimedean radius generators,
- Concrete non-vacuity instantiations on Example 1 (`ccqrofwa_example1_nonvacuous`,
  `ccqrofwg_example1_nonvacuous`).

All theorems are proved under standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2510_15605

open unitInterval ENNReal
open TauCeti.Real (erf)

/-! ### Definition 10: CC$q$-ROFWA Aggregation Operator -/

/-- Definition 10: the circular complex `q`-rung orthopair fuzzy weighted arithmetic
(`CCq-ROFWA`) aggregation operator with respect to an Archimedean radius generator `Z` and
nonnegative weights `ω`. -/
noncomputable def ccqrofwa {n : ℕ} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : Fin n → CCQROFV q) : CCQROFV q :=
  (Finset.univ : Finset (Fin n)).fold (ccAdd hq Z) (ccZero hq Z)
    (fun i ↦ ccSmul hq Z (hω i) (A i))

/-- Definitional unfolding of `ccqrofwa` as a `Finset.fold` over `ccAdd` and `ccSmul`. -/
theorem ccqrofwa_def {n : ℕ} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : Fin n → CCQROFV q) :
    ccqrofwa hq Z ω hω A = (Finset.univ : Finset (Fin n)).fold (ccAdd hq Z) (ccZero hq Z)
      (fun i ↦ ccSmul hq Z (hω i) (A i)) := by rfl

private lemma fold_ccAdd_μRe {ι : Type*} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (s : Finset ι) (ω : ι → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : ι → CCQROFV q) :
    (s.fold (ccAdd hq Z) (ccZero hq Z) (fun i ↦ ccSmul hq Z (hω i) (A i))).μRe =
      tconormPseudoInv (qGaussianDualGen q hq)
        (∑ i ∈ s, ENNReal.ofReal (ω i) * qGaussianDualGen q hq (A i).μRe) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [tconormPseudoInv_zero (isTConormGenerator_qGaussianDualGen hq)]
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, ccAdd_μRe, ccSmul_μRe, ih, qGaussConorm_def, qGaussConormSmul_def,
      qGaussianDualGen_tconormPseudoInv, qGaussianDualGen_tconormPseudoInv, Finset.sum_insert ha]

private lemma fold_ccAdd_μIm {ι : Type*} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (s : Finset ι) (ω : ι → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : ι → CCQROFV q) :
    (s.fold (ccAdd hq Z) (ccZero hq Z) (fun i ↦ ccSmul hq Z (hω i) (A i))).μIm =
      tconormPseudoInv (qGaussianDualGen q hq)
        (∑ i ∈ s, ENNReal.ofReal (ω i) * qGaussianDualGen q hq (A i).μIm) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [tconormPseudoInv_zero (isTConormGenerator_qGaussianDualGen hq)]
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, ccAdd_μIm, ccSmul_μIm, ih, qGaussConorm_def, qGaussConormSmul_def,
      qGaussianDualGen_tconormPseudoInv, qGaussianDualGen_tconormPseudoInv, Finset.sum_insert ha]

private lemma fold_ccAdd_νRe {ι : Type*} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (s : Finset ι) (ω : ι → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : ι → CCQROFV q) :
    (s.fold (ccAdd hq Z) (ccZero hq Z) (fun i ↦ ccSmul hq Z (hω i) (A i))).νRe =
      tnormPseudoInv (qGaussianGen q hq)
        (∑ i ∈ s, ENNReal.ofReal (ω i) * qGaussianGen q hq (A i).νRe) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [tnormPseudoInv_zero (isTNormGenerator_qGaussianGen hq)]
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, ccAdd_νRe, ccSmul_νRe, ih, qGaussNorm_def, qGaussNormSmul_def,
      qGaussianGen_tnormPseudoInv, qGaussianGen_tnormPseudoInv, Finset.sum_insert ha]

private lemma fold_ccAdd_νIm {ι : Type*} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (s : Finset ι) (ω : ι → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : ι → CCQROFV q) :
    (s.fold (ccAdd hq Z) (ccZero hq Z) (fun i ↦ ccSmul hq Z (hω i) (A i))).νIm =
      tnormPseudoInv (qGaussianGen q hq)
        (∑ i ∈ s, ENNReal.ofReal (ω i) * qGaussianGen q hq (A i).νIm) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [tnormPseudoInv_zero (isTNormGenerator_qGaussianGen hq)]
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, ccAdd_νIm, ccSmul_νIm, ih, qGaussNorm_def, qGaussNormSmul_def,
      qGaussianGen_tnormPseudoInv, qGaussianGen_tnormPseudoInv, Finset.sum_insert ha]

private lemma fold_ccAdd_r_eq_fold {ι : Type*} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (s : Finset ι) (ω : ι → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : ι → CCQROFV q) :
    (s.fold (ccAdd hq Z) (ccZero hq Z) (fun i ↦ ccSmul hq Z (hω i) (A i))).r =
      s.fold Z.op Z.id (fun i ↦ Z.scale (ω i) (A i).r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.fold_empty, ccZero_r]
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha, ccAdd_r, ccSmul_r, ih]

/-- General generator formula for the real membership coordinate of `ccqrofwa`. -/
theorem ccqrofwa_μRe {n : ℕ} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : Fin n → CCQROFV q) :
    (ccqrofwa hq Z ω hω A).μRe = tconormPseudoInv (qGaussianDualGen q hq)
      (∑ i : Fin n, ENNReal.ofReal (ω i) * qGaussianDualGen q hq (A i).μRe) :=
  fold_ccAdd_μRe hq Z Finset.univ ω hω A

/-- General generator formula for the imaginary membership coordinate of `ccqrofwa`. -/
theorem ccqrofwa_μIm {n : ℕ} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : Fin n → CCQROFV q) :
    (ccqrofwa hq Z ω hω A).μIm = tconormPseudoInv (qGaussianDualGen q hq)
      (∑ i : Fin n, ENNReal.ofReal (ω i) * qGaussianDualGen q hq (A i).μIm) :=
  fold_ccAdd_μIm hq Z Finset.univ ω hω A

/-- General generator formula for the real non-membership coordinate of `ccqrofwa`. -/
theorem ccqrofwa_νRe {n : ℕ} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : Fin n → CCQROFV q) :
    (ccqrofwa hq Z ω hω A).νRe = tnormPseudoInv (qGaussianGen q hq)
      (∑ i : Fin n, ENNReal.ofReal (ω i) * qGaussianGen q hq (A i).νRe) :=
  fold_ccAdd_νRe hq Z Finset.univ ω hω A

/-- General generator formula for the imaginary non-membership coordinate of `ccqrofwa`. -/
theorem ccqrofwa_νIm {n : ℕ} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : Fin n → CCQROFV q) :
    (ccqrofwa hq Z ω hω A).νIm = tnormPseudoInv (qGaussianGen q hq)
      (∑ i : Fin n, ENNReal.ofReal (ω i) * qGaussianGen q hq (A i).νIm) :=
  fold_ccAdd_νIm hq Z Finset.univ ω hω A

/-- General generator formula for the radius coordinate of `ccqrofwa`. -/
theorem ccqrofwa_r {n : ℕ} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : Fin n → CCQROFV q) :
    (ccqrofwa hq Z ω hω A).r =
      Z.pseudoInv (∑ i : Fin n, ENNReal.ofReal (ω i) * Z.toFun (A i).r) := by
  rw [ccqrofwa_def, fold_ccAdd_r_eq_fold, Z.fold_op_scale]

/-! ### Definition 11: CC$q$-ROFWG Aggregation Operator -/

/-- Definition 11: the circular complex `q`-rung orthopair fuzzy weighted geometric
(`CCq-ROFWG`) aggregation operator with respect to an Archimedean radius generator `Z` and
nonnegative weights `ω`. -/
noncomputable def ccqrofwg {n : ℕ} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : Fin n → CCQROFV q) : CCQROFV q :=
  (Finset.univ : Finset (Fin n)).fold (ccMul hq Z) (ccOne hq Z)
    (fun i ↦ ccPow hq Z (hω i) (A i))

/-- Definitional unfolding of `ccqrofwg` as a `Finset.fold` over `ccMul` and `ccPow`. -/
theorem ccqrofwg_def {n : ℕ} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : Fin n → CCQROFV q) :
    ccqrofwg hq Z ω hω A = (Finset.univ : Finset (Fin n)).fold (ccMul hq Z) (ccOne hq Z)
      (fun i ↦ ccPow hq Z (hω i) (A i)) := by rfl

private lemma fold_ccMul_μRe {ι : Type*} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (s : Finset ι) (ω : ι → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : ι → CCQROFV q) :
    (s.fold (ccMul hq Z) (ccOne hq Z) (fun i ↦ ccPow hq Z (hω i) (A i))).μRe =
      tnormPseudoInv (qGaussianGen q hq)
        (∑ i ∈ s, ENNReal.ofReal (ω i) * qGaussianGen q hq (A i).μRe) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [tnormPseudoInv_zero (isTNormGenerator_qGaussianGen hq)]
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, ccMul_μRe, ccPow_μRe, ih, qGaussNorm_def, qGaussNormSmul_def,
      qGaussianGen_tnormPseudoInv, qGaussianGen_tnormPseudoInv, Finset.sum_insert ha]

private lemma fold_ccMul_μIm {ι : Type*} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (s : Finset ι) (ω : ι → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : ι → CCQROFV q) :
    (s.fold (ccMul hq Z) (ccOne hq Z) (fun i ↦ ccPow hq Z (hω i) (A i))).μIm =
      tnormPseudoInv (qGaussianGen q hq)
        (∑ i ∈ s, ENNReal.ofReal (ω i) * qGaussianGen q hq (A i).μIm) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [tnormPseudoInv_zero (isTNormGenerator_qGaussianGen hq)]
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, ccMul_μIm, ccPow_μIm, ih, qGaussNorm_def, qGaussNormSmul_def,
      qGaussianGen_tnormPseudoInv, qGaussianGen_tnormPseudoInv, Finset.sum_insert ha]

private lemma fold_ccMul_νRe {ι : Type*} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (s : Finset ι) (ω : ι → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : ι → CCQROFV q) :
    (s.fold (ccMul hq Z) (ccOne hq Z) (fun i ↦ ccPow hq Z (hω i) (A i))).νRe =
      tconormPseudoInv (qGaussianDualGen q hq)
        (∑ i ∈ s, ENNReal.ofReal (ω i) * qGaussianDualGen q hq (A i).νRe) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [tconormPseudoInv_zero (isTConormGenerator_qGaussianDualGen hq)]
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, ccMul_νRe, ccPow_νRe, ih, qGaussConorm_def, qGaussConormSmul_def,
      qGaussianDualGen_tconormPseudoInv, qGaussianDualGen_tconormPseudoInv, Finset.sum_insert ha]

private lemma fold_ccMul_νIm {ι : Type*} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (s : Finset ι) (ω : ι → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : ι → CCQROFV q) :
    (s.fold (ccMul hq Z) (ccOne hq Z) (fun i ↦ ccPow hq Z (hω i) (A i))).νIm =
      tconormPseudoInv (qGaussianDualGen q hq)
        (∑ i ∈ s, ENNReal.ofReal (ω i) * qGaussianDualGen q hq (A i).νIm) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [tconormPseudoInv_zero (isTConormGenerator_qGaussianDualGen hq)]
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, ccMul_νIm, ccPow_νIm, ih, qGaussConorm_def, qGaussConormSmul_def,
      qGaussianDualGen_tconormPseudoInv, qGaussianDualGen_tconormPseudoInv, Finset.sum_insert ha]

private lemma fold_ccMul_r_eq_fold {ι : Type*} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (s : Finset ι) (ω : ι → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : ι → CCQROFV q) :
    (s.fold (ccMul hq Z) (ccOne hq Z) (fun i ↦ ccPow hq Z (hω i) (A i))).r =
      s.fold Z.op Z.id (fun i ↦ Z.scale (ω i) (A i).r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.fold_empty, ccOne_r]
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha, ccMul_r, ccPow_r, ih]

/-- General generator formula for the real membership coordinate of `ccqrofwg`. -/
theorem ccqrofwg_μRe {n : ℕ} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : Fin n → CCQROFV q) :
    (ccqrofwg hq Z ω hω A).μRe = tnormPseudoInv (qGaussianGen q hq)
      (∑ i : Fin n, ENNReal.ofReal (ω i) * qGaussianGen q hq (A i).μRe) :=
  fold_ccMul_μRe hq Z Finset.univ ω hω A

/-- General generator formula for the imaginary membership coordinate of `ccqrofwg`. -/
theorem ccqrofwg_μIm {n : ℕ} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : Fin n → CCQROFV q) :
    (ccqrofwg hq Z ω hω A).μIm = tnormPseudoInv (qGaussianGen q hq)
      (∑ i : Fin n, ENNReal.ofReal (ω i) * qGaussianGen q hq (A i).μIm) :=
  fold_ccMul_μIm hq Z Finset.univ ω hω A

/-- General generator formula for the real non-membership coordinate of `ccqrofwg`. -/
theorem ccqrofwg_νRe {n : ℕ} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : Fin n → CCQROFV q) :
    (ccqrofwg hq Z ω hω A).νRe = tconormPseudoInv (qGaussianDualGen q hq)
      (∑ i : Fin n, ENNReal.ofReal (ω i) * qGaussianDualGen q hq (A i).νRe) :=
  fold_ccMul_νRe hq Z Finset.univ ω hω A

/-- General generator formula for the imaginary non-membership coordinate of `ccqrofwg`. -/
theorem ccqrofwg_νIm {n : ℕ} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : Fin n → CCQROFV q) :
    (ccqrofwg hq Z ω hω A).νIm = tconormPseudoInv (qGaussianDualGen q hq)
      (∑ i : Fin n, ENNReal.ofReal (ω i) * qGaussianDualGen q hq (A i).νIm) :=
  fold_ccMul_νIm hq Z Finset.univ ω hω A

/-- General generator formula for the radius coordinate of `ccqrofwg`. -/
theorem ccqrofwg_r {n : ℕ} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (A : Fin n → CCQROFV q) :
    (ccqrofwg hq Z ω hω A).r =
      Z.pseudoInv (∑ i : Fin n, ENNReal.ofReal (ω i) * Z.toFun (A i).r) := by
  rw [ccqrofwg_def, fold_ccMul_r_eq_fold, Z.fold_op_scale]

/-! ### Weighted Gaussian Generator Evaluation Helpers -/

private lemma erf_one_pos : 0 < erf 1 := TauCeti.Real.erf_pos zero_lt_one

private lemma coe_gaussianGenInv_sum_weighted {ι : Type*} (s : Finset ι) {ω : ι → ℝ}
    (hω : ∀ i ∈ s, 0 ≤ ω i) (hsum : ∑ i ∈ s, ω i = 1) (u : ι → I) :
    (gaussianGenInv (∑ i ∈ s, ENNReal.ofReal (ω i) * gaussianGen (u i)) : ℝ) =
      Real.erfInv (∏ i ∈ s, (erf (u i : ℝ)) ^ (ω i)) := by
  by_cases hzero : ∃ i ∈ s, 0 < ω i ∧ u i = 0
  · rcases hzero with ⟨i, hi, hωi, hui⟩
    have htop : ∑ j ∈ s, ENNReal.ofReal (ω j) * gaussianGen (u j) = ⊤ := by
      refine ENNReal.sum_eq_top.mpr ⟨i, hi, ?_⟩
      rw [hui, gaussianGen_zero, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hωi).ne']
    have hprod : ∏ j ∈ s, (erf (u j : ℝ)) ^ (ω j) = 0 := by
      refine Finset.prod_eq_zero hi ?_
      rw [hui, Set.Icc.coe_zero, TauCeti.Real.erf_zero, Real.zero_rpow hωi.ne']
    rw [htop, gaussianGenInv_top, Set.Icc.coe_zero, hprod, Real.erfInv_zero]
  · push Not at hzero
    let t : ι → ℝ := fun i ↦
      if ω i = 0 then 0 else ω i * (-Real.log (erf (u i : ℝ) / erf 1))
    have ht_nonneg : ∀ i ∈ s, 0 ≤ t i := by
      intro i hi
      dsimp only [t]
      split_ifs with h0
      · exact le_rfl
      · have hωi : 0 < ω i := lt_of_le_of_ne (hω i hi) (Ne.symm h0)
        have hui : u i ≠ 0 := hzero i hi hωi
        have hu_pos : 0 < (u i : ℝ) :=
          lt_of_le_of_ne (u i).2.1 (fun h ↦ hui (Subtype.ext h.symm))
        have hd_pos : 0 < erf (u i : ℝ) / erf 1 :=
          div_pos (TauCeti.Real.erf_pos hu_pos) erf_one_pos
        have hd_le : erf (u i : ℝ) / erf 1 ≤ 1 :=
          (div_le_one erf_one_pos).mpr (TauCeti.Real.strictMono_erf.monotone (u i).2.2)
        exact mul_nonneg hωi.le (neg_nonneg.mpr (Real.log_nonpos hd_pos.le hd_le))
    have hterm : ∀ i ∈ s,
        ENNReal.ofReal (ω i) * gaussianGen (u i) = ENNReal.ofReal (t i) := by
      intro i hi
      dsimp only [t]
      split_ifs with h0
      · simp [h0]
      · have hωi : 0 < ω i := lt_of_le_of_ne (hω i hi) (Ne.symm h0)
        have hui : u i ≠ 0 := hzero i hi hωi
        rw [gaussianGen_of_ne_zero hui, ← ENNReal.ofReal_mul hωi.le]
    have hsum_enn : ∑ i ∈ s, ENNReal.ofReal (ω i) * gaussianGen (u i) =
        ENNReal.ofReal (∑ i ∈ s, t i) := by
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg ht_nonneg]
    rw [hsum_enn, coe_gaussianGenInv_of_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Finset.sum_nonneg ht_nonneg)]
    congr 1
    have hexp_term : ∀ i ∈ s,
        Real.exp (-t i) = (erf (u i : ℝ)) ^ (ω i) / (erf 1) ^ (ω i) := by
      intro i hi
      dsimp only [t]
      split_ifs with h0
      · simp [h0]
      · have hωi : 0 < ω i := lt_of_le_of_ne (hω i hi) (Ne.symm h0)
        have hui : u i ≠ 0 := hzero i hi hωi
        have hu_pos : 0 < (u i : ℝ) :=
          lt_of_le_of_ne (u i).2.1 (fun h ↦ hui (Subtype.ext h.symm))
        have herf_pos : 0 < erf (u i : ℝ) := TauCeti.Real.erf_pos hu_pos
        have hd_pos : 0 < erf (u i : ℝ) / erf 1 := div_pos herf_pos erf_one_pos
        have hpow : Real.exp (-(ω i * -Real.log (erf (u i : ℝ) / erf 1))) =
            (erf (u i : ℝ) / erf 1) ^ (ω i) := by
          rw [Real.rpow_def_of_pos hd_pos]; congr 1; ring
        rw [hpow, Real.div_rpow herf_pos.le erf_one_pos.le]
    rw [← Finset.sum_neg_distrib, Real.exp_sum, Finset.prod_congr rfl hexp_term,
      Finset.prod_div_distrib, ← Real.rpow_sum_of_pos erf_one_pos, hsum, Real.rpow_one,
      mul_div_cancel₀ _ erf_one_pos.ne']

private lemma prod_div_erf_one_eq {n : ℕ} {ω : Fin n → ℝ} (hsum : ∑ i : Fin n, ω i = 1)
    (f : Fin n → ℝ) :
    ∏ i : Fin n, f i / (erf 1) ^ (ω i - 1 / (n : ℝ)) = ∏ i : Fin n, f i := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hsum
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hexp : ∑ i : Fin n, (ω i - 1 / (n : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one_div_cancel hn_real, sub_self]
  rw [Finset.prod_div_distrib, ← Real.rpow_sum_of_pos erf_one_pos, hexp, Real.rpow_zero, div_one]

private lemma coe_tconormPseudoInv_qGaussianDualGen_sum {n : ℕ} {q : ℝ} (hq : 0 < q)
    {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i) (hsum : ∑ i : Fin n, ω i = 1) (x : Fin n → I) :
    (tconormPseudoInv (qGaussianDualGen q hq)
        (∑ i : Fin n, ENNReal.ofReal (ω i) * qGaussianDualGen q hq (x i)) : ℝ) =
      (1 - Real.erfInv (∏ i : Fin n, (erf (1 - (x i : ℝ) ^ q)) ^ (ω i))) ^ (1 / q) := by
  rw [coe_tconormPseudoInv_qGaussianDualGen]
  have hgen : (∑ i : Fin n, ENNReal.ofReal (ω i) * qGaussianDualGen q hq (x i)) =
      ∑ i : Fin n, ENNReal.ofReal (ω i) * gaussianGen (σ (powUnit hq (x i))) := by
    simp only [qGaussianDualGen_def]
  rw [hgen, coe_gaussianGenInv_sum_weighted Finset.univ (fun i _ ↦ hω i) hsum]
  simp only [coe_symm_eq, coe_powUnit]

private lemma coe_tnormPseudoInv_qGaussianGen_sum {n : ℕ} {q : ℝ} (hq : 0 < q)
    {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i) (hsum : ∑ i : Fin n, ω i = 1) (x : Fin n → I) :
    (tnormPseudoInv (qGaussianGen q hq)
        (∑ i : Fin n, ENNReal.ofReal (ω i) * qGaussianGen q hq (x i)) : ℝ) =
      (Real.erfInv (∏ i : Fin n, (erf ((x i : ℝ) ^ q)) ^ (ω i))) ^ (1 / q) := by
  rw [coe_tnormPseudoInv_qGaussianGen]
  have hgen : (∑ i : Fin n, ENNReal.ofReal (ω i) * qGaussianGen q hq (x i)) =
      ∑ i : Fin n, ENNReal.ofReal (ω i) * gaussianGen (powUnit hq (x i)) := by
    simp only [qGaussianGen_def]
  rw [hgen, coe_gaussianGenInv_sum_weighted Finset.univ (fun i _ ↦ hω i) hsum]
  simp only [coe_powUnit]

/-! ### Theorem 2 (Repaired): Closed Form of `CCq-ROFWA` for `Z(t) = -log t` -/

/-- Simplified closed form of Theorem 2: when `∑ i, ω i = 1`, the normalization factor
`(erf 1) ^ (ω i - 1 / n)` telescopes to `1`, yielding the denominator-free `erf`/`erfInv`
evaluation of `ccqrofwa` for the algebraic t-norm radius generator `Z(t) = -log t`. -/
theorem theorem2_ccqrofwa_simplified {n : ℕ} {q : ℝ} (hq : 0 < q) {ω : Fin n → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (hsum : ∑ i : Fin n, ω i = 1) (A : Fin n → CCQROFV q) :
    ((ccqrofwa hq algebraicTNormGen ω hω A).μRe : ℝ) =
      (1 - Real.erfInv (∏ i : Fin n, (erf (1 - ((A i).μRe : ℝ) ^ q)) ^ (ω i))) ^ (1 / q) ∧
    ((ccqrofwa hq algebraicTNormGen ω hω A).μIm : ℝ) =
      (1 - Real.erfInv (∏ i : Fin n, (erf (1 - ((A i).μIm : ℝ) ^ q)) ^ (ω i))) ^ (1 / q) ∧
    ((ccqrofwa hq algebraicTNormGen ω hω A).νRe : ℝ) =
      (Real.erfInv (∏ i : Fin n, (erf (((A i).νRe : ℝ) ^ q)) ^ (ω i))) ^ (1 / q) ∧
    ((ccqrofwa hq algebraicTNormGen ω hω A).νIm : ℝ) =
      (Real.erfInv (∏ i : Fin n, (erf (((A i).νIm : ℝ) ^ q)) ^ (ω i))) ^ (1 / q) ∧
    ((ccqrofwa hq algebraicTNormGen ω hω A).r : ℝ) =
      ∏ i : Fin n, ((A i).r : ℝ) ^ (ω i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ccqrofwa_μRe, coe_tconormPseudoInv_qGaussianDualGen_sum hq hω hsum (fun i ↦ (A i).μRe)]
  · rw [ccqrofwa_μIm, coe_tconormPseudoInv_qGaussianDualGen_sum hq hω hsum (fun i ↦ (A i).μIm)]
  · rw [ccqrofwa_νRe, coe_tnormPseudoInv_qGaussianGen_sum hq hω hsum (fun i ↦ (A i).νRe)]
  · rw [ccqrofwa_νIm, coe_tnormPseudoInv_qGaussianGen_sum hq hω hsum (fun i ↦ (A i).νIm)]
  · rw [ccqrofwa_def, fold_ccAdd_r_eq_fold]
    exact algebraicTNormGen_fold_eq_prod Finset.univ (fun i _ ↦ hω i) (fun i ↦ (A i).r)

/-- Theorem 2 (repaired): closed-form `erf`/`erfInv` representation of `ccqrofwa` for the
algebraic t-norm radius generator `Z(t) = -log t` and normalized weights `∑ i, ω i = 1`, written
with the explicit per-term denominator `(erf 1) ^ (ω i - 1 / n)`. -/
theorem theorem2_ccqrofwa {n : ℕ} {q : ℝ} (hq : 0 < q) {ω : Fin n → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (hsum : ∑ i : Fin n, ω i = 1) (A : Fin n → CCQROFV q) :
    ((ccqrofwa hq algebraicTNormGen ω hω A).μRe : ℝ) =
      (1 - Real.erfInv (∏ i : Fin n,
        (erf (1 - ((A i).μRe : ℝ) ^ q)) ^ (ω i) / (erf 1) ^ (ω i - 1 / (n : ℝ)))) ^ (1 / q) ∧
    ((ccqrofwa hq algebraicTNormGen ω hω A).μIm : ℝ) =
      (1 - Real.erfInv (∏ i : Fin n,
        (erf (1 - ((A i).μIm : ℝ) ^ q)) ^ (ω i) / (erf 1) ^ (ω i - 1 / (n : ℝ)))) ^ (1 / q) ∧
    ((ccqrofwa hq algebraicTNormGen ω hω A).νRe : ℝ) =
      (Real.erfInv (∏ i : Fin n,
        (erf (((A i).νRe : ℝ) ^ q)) ^ (ω i) / (erf 1) ^ (ω i - 1 / (n : ℝ)))) ^ (1 / q) ∧
    ((ccqrofwa hq algebraicTNormGen ω hω A).νIm : ℝ) =
      (Real.erfInv (∏ i : Fin n,
        (erf (((A i).νIm : ℝ) ^ q)) ^ (ω i) / (erf 1) ^ (ω i - 1 / (n : ℝ)))) ^ (1 / q) ∧
    ((ccqrofwa hq algebraicTNormGen ω hω A).r : ℝ) =
      ∏ i : Fin n, ((A i).r : ℝ) ^ (ω i) := by
  simpa only [prod_div_erf_one_eq hsum] using theorem2_ccqrofwa_simplified hq hω hsum A

/-! ### Theorem 3 (Repaired): Closed Form of `CCq-ROFWG` for `Z(t) = -log t` -/

/-- Simplified closed form of Theorem 3: when `∑ i, ω i = 1`, the normalization factor
`(erf 1) ^ (ω i - 1 / n)` telescopes to `1`, yielding the denominator-free `erf`/`erfInv`
evaluation of `ccqrofwg` for the algebraic t-norm radius generator `Z(t) = -log t`. -/
theorem theorem3_ccqrofwg_simplified {n : ℕ} {q : ℝ} (hq : 0 < q) {ω : Fin n → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (hsum : ∑ i : Fin n, ω i = 1) (A : Fin n → CCQROFV q) :
    ((ccqrofwg hq algebraicTNormGen ω hω A).μRe : ℝ) =
      (Real.erfInv (∏ i : Fin n, (erf (((A i).μRe : ℝ) ^ q)) ^ (ω i))) ^ (1 / q) ∧
    ((ccqrofwg hq algebraicTNormGen ω hω A).μIm : ℝ) =
      (Real.erfInv (∏ i : Fin n, (erf (((A i).μIm : ℝ) ^ q)) ^ (ω i))) ^ (1 / q) ∧
    ((ccqrofwg hq algebraicTNormGen ω hω A).νRe : ℝ) =
      (1 - Real.erfInv (∏ i : Fin n, (erf (1 - ((A i).νRe : ℝ) ^ q)) ^ (ω i))) ^ (1 / q) ∧
    ((ccqrofwg hq algebraicTNormGen ω hω A).νIm : ℝ) =
      (1 - Real.erfInv (∏ i : Fin n, (erf (1 - ((A i).νIm : ℝ) ^ q)) ^ (ω i))) ^ (1 / q) ∧
    ((ccqrofwg hq algebraicTNormGen ω hω A).r : ℝ) =
      ∏ i : Fin n, ((A i).r : ℝ) ^ (ω i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ccqrofwg_μRe, coe_tnormPseudoInv_qGaussianGen_sum hq hω hsum (fun i ↦ (A i).μRe)]
  · rw [ccqrofwg_μIm, coe_tnormPseudoInv_qGaussianGen_sum hq hω hsum (fun i ↦ (A i).μIm)]
  · rw [ccqrofwg_νRe, coe_tconormPseudoInv_qGaussianDualGen_sum hq hω hsum (fun i ↦ (A i).νRe)]
  · rw [ccqrofwg_νIm, coe_tconormPseudoInv_qGaussianDualGen_sum hq hω hsum (fun i ↦ (A i).νIm)]
  · rw [ccqrofwg_def, fold_ccMul_r_eq_fold]
    exact algebraicTNormGen_fold_eq_prod Finset.univ (fun i _ ↦ hω i) (fun i ↦ (A i).r)

/-- Theorem 3 (repaired): closed-form `erf`/`erfInv` representation of `ccqrofwg` for the
algebraic t-norm radius generator `Z(t) = -log t` and normalized weights `∑ i, ω i = 1`, written
with the explicit per-term denominator `(erf 1) ^ (ω i - 1 / n)`. -/
theorem theorem3_ccqrofwg {n : ℕ} {q : ℝ} (hq : 0 < q) {ω : Fin n → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (hsum : ∑ i : Fin n, ω i = 1) (A : Fin n → CCQROFV q) :
    ((ccqrofwg hq algebraicTNormGen ω hω A).μRe : ℝ) =
      (Real.erfInv (∏ i : Fin n,
        (erf (((A i).μRe : ℝ) ^ q)) ^ (ω i) / (erf 1) ^ (ω i - 1 / (n : ℝ)))) ^ (1 / q) ∧
    ((ccqrofwg hq algebraicTNormGen ω hω A).μIm : ℝ) =
      (Real.erfInv (∏ i : Fin n,
        (erf (((A i).μIm : ℝ) ^ q)) ^ (ω i) / (erf 1) ^ (ω i - 1 / (n : ℝ)))) ^ (1 / q) ∧
    ((ccqrofwg hq algebraicTNormGen ω hω A).νRe : ℝ) =
      (1 - Real.erfInv (∏ i : Fin n,
        (erf (1 - ((A i).νRe : ℝ) ^ q)) ^ (ω i) / (erf 1) ^ (ω i - 1 / (n : ℝ)))) ^ (1 / q) ∧
    ((ccqrofwg hq algebraicTNormGen ω hω A).νIm : ℝ) =
      (1 - Real.erfInv (∏ i : Fin n,
        (erf (1 - ((A i).νIm : ℝ) ^ q)) ^ (ω i) / (erf 1) ^ (ω i - 1 / (n : ℝ)))) ^ (1 / q) ∧
    ((ccqrofwg hq algebraicTNormGen ω hω A).r : ℝ) =
      ∏ i : Fin n, ((A i).r : ℝ) ^ (ω i) := by
  simpa only [prod_div_erf_one_eq hsum] using theorem3_ccqrofwg_simplified hq hω hsum A

/-! ### Idempotency and Concrete Evaluation on Example 1 -/

private lemma sum_ofReal_mul_const {n : ℕ} {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (hsum : ∑ i : Fin n, ω i = 1) (c : ℝ≥0∞) :
    ∑ i : Fin n, ENNReal.ofReal (ω i) * c = c := by
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hω i), hsum,
    ENNReal.ofReal_one, one_mul]

/-- Idempotency of `ccqrofwa`: aggregating copies of a single CC`q`-ROFV `A₀` with normalized
weights `∑ i, ω i = 1` recovers `A₀` for any Archimedean radius generator `Z`. -/
theorem ccqrofwa_const {n : ℕ} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i) (hsum : ∑ i : Fin n, ω i = 1) (A₀ : CCQROFV q) :
    ccqrofwa hq Z ω hω (fun _ ↦ A₀) = A₀ := by
  ext
  · rw [ccqrofwa_μRe, sum_ofReal_mul_const hω hsum,
      tconormPseudoInv_apply_self (isTConormGenerator_qGaussianDualGen hq)]
  · rw [ccqrofwa_μIm, sum_ofReal_mul_const hω hsum,
      tconormPseudoInv_apply_self (isTConormGenerator_qGaussianDualGen hq)]
  · rw [ccqrofwa_νRe, sum_ofReal_mul_const hω hsum,
      tnormPseudoInv_apply_self (isTNormGenerator_qGaussianGen hq)]
  · rw [ccqrofwa_νIm, sum_ofReal_mul_const hω hsum,
      tnormPseudoInv_apply_self (isTNormGenerator_qGaussianGen hq)]
  · rw [ccqrofwa_r, sum_ofReal_mul_const hω hsum, Z.pseudoInv_apply_self]

/-- Idempotency of `ccqrofwg`: aggregating copies of a single CC`q`-ROFV `A₀` with normalized
weights `∑ i, ω i = 1` recovers `A₀` for any Archimedean radius generator `Z`. -/
theorem ccqrofwg_const {n : ℕ} {q : ℝ} (hq : 0 < q) (Z : ArchimedeanGenerator)
    {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i) (hsum : ∑ i : Fin n, ω i = 1) (A₀ : CCQROFV q) :
    ccqrofwg hq Z ω hω (fun _ ↦ A₀) = A₀ := by
  ext
  · rw [ccqrofwg_μRe, sum_ofReal_mul_const hω hsum,
      tnormPseudoInv_apply_self (isTNormGenerator_qGaussianGen hq)]
  · rw [ccqrofwg_μIm, sum_ofReal_mul_const hω hsum,
      tnormPseudoInv_apply_self (isTNormGenerator_qGaussianGen hq)]
  · rw [ccqrofwg_νRe, sum_ofReal_mul_const hω hsum,
      tconormPseudoInv_apply_self (isTConormGenerator_qGaussianDualGen hq)]
  · rw [ccqrofwg_νIm, sum_ofReal_mul_const hω hsum,
      tconormPseudoInv_apply_self (isTConormGenerator_qGaussianDualGen hq)]
  · rw [ccqrofwg_r, sum_ofReal_mul_const hω hsum, Z.pseudoInv_apply_self]

/-- Non-vacuity instantiation of Theorem 2 on Example 1 (`q = 2`, `n = 3`) with uniform weights
`ω = (1/3, 1/3, 1/3)`. -/
theorem ccqrofwa_example1_nonvacuous :
    let hq : (0 : ℝ) < 2 := by norm_num
    let ω : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let hω : ∀ i : Fin 3, 0 ≤ ω i := fun _ ↦ by norm_num
    ((ccqrofwa hq algebraicTNormGen ω hω example1.eval).μRe : ℝ) =
      (1 - Real.erfInv (∏ i : Fin 3,
        (erf (1 - ((example1.eval i).μRe : ℝ) ^ (2 : ℝ))) ^ (ω i) /
          (erf 1) ^ (ω i - 1 / (3 : ℝ)))) ^ (1 / (2 : ℝ)) ∧
    ((ccqrofwa hq algebraicTNormGen ω hω example1.eval).μIm : ℝ) =
      (1 - Real.erfInv (∏ i : Fin 3,
        (erf (1 - ((example1.eval i).μIm : ℝ) ^ (2 : ℝ))) ^ (ω i) /
          (erf 1) ^ (ω i - 1 / (3 : ℝ)))) ^ (1 / (2 : ℝ)) ∧
    ((ccqrofwa hq algebraicTNormGen ω hω example1.eval).νRe : ℝ) =
      (Real.erfInv (∏ i : Fin 3,
        (erf (((example1.eval i).νRe : ℝ) ^ (2 : ℝ))) ^ (ω i) /
          (erf 1) ^ (ω i - 1 / (3 : ℝ)))) ^ (1 / (2 : ℝ)) ∧
    ((ccqrofwa hq algebraicTNormGen ω hω example1.eval).νIm : ℝ) =
      (Real.erfInv (∏ i : Fin 3,
        (erf (((example1.eval i).νIm : ℝ) ^ (2 : ℝ))) ^ (ω i) /
          (erf 1) ^ (ω i - 1 / (3 : ℝ)))) ^ (1 / (2 : ℝ)) ∧
    ((ccqrofwa hq algebraicTNormGen ω hω example1.eval).r : ℝ) =
      ∏ i : Fin 3, ((example1.eval i).r : ℝ) ^ (ω i) := by
  simpa using theorem2_ccqrofwa (q := 2) (by norm_num) (ω := fun _ : Fin 3 ↦ 1 / 3)
    (fun _ ↦ by norm_num) (by norm_num) example1.eval

/-- Non-vacuity instantiation of Theorem 3 on Example 1 (`q = 2`, `n = 3`) with uniform weights
`ω = (1/3, 1/3, 1/3)`. -/
theorem ccqrofwg_example1_nonvacuous :
    let hq : (0 : ℝ) < 2 := by norm_num
    let ω : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let hω : ∀ i : Fin 3, 0 ≤ ω i := fun _ ↦ by norm_num
    ((ccqrofwg hq algebraicTNormGen ω hω example1.eval).μRe : ℝ) =
      (Real.erfInv (∏ i : Fin 3,
        (erf (((example1.eval i).μRe : ℝ) ^ (2 : ℝ))) ^ (ω i) /
          (erf 1) ^ (ω i - 1 / (3 : ℝ)))) ^ (1 / (2 : ℝ)) ∧
    ((ccqrofwg hq algebraicTNormGen ω hω example1.eval).μIm : ℝ) =
      (Real.erfInv (∏ i : Fin 3,
        (erf (((example1.eval i).μIm : ℝ) ^ (2 : ℝ))) ^ (ω i) /
          (erf 1) ^ (ω i - 1 / (3 : ℝ)))) ^ (1 / (2 : ℝ)) ∧
    ((ccqrofwg hq algebraicTNormGen ω hω example1.eval).νRe : ℝ) =
      (1 - Real.erfInv (∏ i : Fin 3,
        (erf (1 - ((example1.eval i).νRe : ℝ) ^ (2 : ℝ))) ^ (ω i) /
          (erf 1) ^ (ω i - 1 / (3 : ℝ)))) ^ (1 / (2 : ℝ)) ∧
    ((ccqrofwg hq algebraicTNormGen ω hω example1.eval).νIm : ℝ) =
      (1 - Real.erfInv (∏ i : Fin 3,
        (erf (1 - ((example1.eval i).νIm : ℝ) ^ (2 : ℝ))) ^ (ω i) /
          (erf 1) ^ (ω i - 1 / (3 : ℝ)))) ^ (1 / (2 : ℝ)) ∧
    ((ccqrofwg hq algebraicTNormGen ω hω example1.eval).r : ℝ) =
      ∏ i : Fin 3, ((example1.eval i).r : ℝ) ^ (ω i) := by
  simpa using theorem3_ccqrofwg (q := 2) (by norm_num) (ω := fun _ : Fin 3 ↦ 1 / 3)
    (fun _ ↦ by norm_num) (by norm_num) example1.eval

end Papers.arxiv_2510_15605
