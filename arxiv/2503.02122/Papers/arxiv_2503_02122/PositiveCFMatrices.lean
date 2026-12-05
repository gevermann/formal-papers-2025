module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Jouteur, "Symmetries of the
   q-deformed real projective line", arXiv:2503.02122 (v2), https://arxiv.org/abs/2503.02122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02122.PositiveCFBasic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial `q`-Integers and Elementary Quantized Continued-Fraction Matrices

Develops the polynomial right and left `q`-integers `polyQRight` and `polyQLeft` in `ℤ[X]`,
elementary quantized matrices over `ℤ[q, q⁻¹]` (`laurentRq`, `laurentSq`, `laurentNq`, `laurentJq`,
`laurentLq`, `laurentRqPow`, `laurentLqPow`), their `LambdaRing` matrix-group bridges, step and
pair identities, and ordered quantized continued-fraction matrix products `posCFLaurProd` and
`posCFGLProd`.

## Main declarations

* `polyQRight`, `polyQLeft`, `toLaurent_polyQRight`, `toLaurent_polyQLeft`, `toLaurent_X_pow`,
  `evalOneLaurent_toLaurent`.
* `laurentRq`, `laurentSq`, `laurentNq`, `laurentJq`, `laurentLq`, `laurentRqPow`, `laurentLqPow`.
* `laurentRqPow_mul_laurentJq`, `laurentRqPow_mul_laurentJq_pair`, `matRq_zpow_mul_matJq`,
  `matRq_zpow_mul_matJq_pair`.
* `posCFLaurProd`, `posCFGLProd`, `mk_posCFGLProd_eq_pgl2qHom`.

## Source correspondence

* Section 2.2 (lines 662–720) of `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open LaurentPolynomial Polynomial Matrix
open scoped Matrix MatrixGroups OnePoint

/-! ### 1. Polynomial `q`-Integers -/

/-- Polynomial right `q`-integer `[n]_X^♯ = 1 + X + ⋯ + X^{n-1} ∈ ℤ[X]`. -/
noncomputable def polyQRight (n : ℕ) : ℤ[X] := QAnalogue.polyQInt ℤ n

theorem polyQRight_def (n : ℕ) : polyQRight n = QAnalogue.polyQInt ℤ n := by rfl

@[simp] theorem polyQRight_zero : polyQRight 0 = 0 := QAnalogue.polyQInt_zero ℤ
@[simp] theorem polyQRight_one : polyQRight 1 = 1 := QAnalogue.polyQInt_one ℤ

theorem polyQRight_succ (n : ℕ) : polyQRight (n + 1) = polyQRight n + X ^ n :=
  QAnalogue.polyQInt_succ ℤ n

theorem polyQRight_succ' (n : ℕ) : polyQRight (n + 1) = 1 + X * polyQRight n := by
  rw [polyQRight_def, QAnalogue.polyQInt_def, QAnalogue.qInt_succ', ← QAnalogue.polyQInt_def,
    ← polyQRight_def]

@[simp]
theorem polyQRight_eval_one (n : ℕ) : (polyQRight n).eval 1 = (n : ℤ) := by
  rw [polyQRight_def, QAnalogue.eval_polyQInt, QAnalogue.qInt_one_left]

@[simp]
theorem polyQRight_eval_zero {n : ℕ} (hn : 1 ≤ n) : (polyQRight n).eval 0 = 1 := by
  rcases n with _ | m
  · omega
  · rw [polyQRight_succ', Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_X, zero_mul, add_zero]

theorem polyQRight_natDegree {n : ℕ} (hn : 1 ≤ n) : (polyQRight n).natDegree = n - 1 :=
  QAnalogue.natDegree_polyQInt ℤ hn

theorem polyQRight_monic {n : ℕ} (hn : 1 ≤ n) : (polyQRight n).Monic :=
  QAnalogue.monic_polyQInt ℤ hn

theorem polyQRight_coeff_nonneg (n d : ℕ) : 0 ≤ (polyQRight n).coeff d := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [polyQRight_succ, Polynomial.coeff_add, Polynomial.coeff_X_pow]
    have h01 : 0 ≤ (if d = m then (1 : ℤ) else 0) := by split_ifs <;> omega
    exact add_nonneg ih h01

@[simp]
theorem toLaurent_polyQRight (n : ℕ) :
    Polynomial.toLaurent (polyQRight n) = qIntLaurent (n : ℤ) := by
  rw [polyQRight_def, QAnalogue.polyQInt_def, qIntLaurent_def, qIntZ_def,
    QAnalogue.signedQInt_natCast]
  simpa [val_qLaurentUnit] using QAnalogue.map_qInt Polynomial.toLaurent (X : ℤ[X]) n

/-- Polynomial left `q`-integer `[n]_X^♭ = [n - 1]_X^♯ + X^n ∈ ℤ[X]`. -/
noncomputable def polyQLeft (n : ℕ) : ℤ[X] := polyQRight (n - 1) + X ^ n

theorem polyQLeft_def (n : ℕ) : polyQLeft n = polyQRight (n - 1) + X ^ n := by rfl

@[simp] theorem polyQLeft_zero : polyQLeft 0 = 1 := by simp [polyQLeft_def]
@[simp] theorem polyQLeft_one : polyQLeft 1 = X := by simp [polyQLeft_def]

theorem polyQLeft_eval_one {n : ℕ} (hn : 1 ≤ n) : (polyQLeft n).eval 1 = (n : ℤ) := by
  rw [polyQLeft_def, Polynomial.eval_add, polyQRight_eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow]
  omega

@[simp]
theorem polyQLeft_eval_zero {n : ℕ} (hn : 2 ≤ n) : (polyQLeft n).eval 0 = 1 := by
  have hn1 : 1 ≤ n - 1 := by omega
  have hn0 : n ≠ 0 := by omega
  rw [polyQLeft_def, Polynomial.eval_add, polyQRight_eval_zero hn1, Polynomial.eval_pow,
    Polynomial.eval_X, zero_pow hn0, add_zero]

theorem polyQLeft_monic (n : ℕ) : (polyQLeft n).Monic := by
  rcases n with _ | _ | m
  · simp [Polynomial.monic_one]
  · simp [Polynomial.monic_X]
  · rw [polyQLeft_def]
    refine (Polynomial.monic_X_pow (m + 2)).add_of_right ?_
    calc (polyQRight (m + 1)).degree
        ≤ (polyQRight (m + 1)).natDegree := Polynomial.degree_le_natDegree
      _ = m := by rw [polyQRight_natDegree (Nat.succ_pos m), Nat.succ_sub_one]
      _ < (m + 2 : ℕ) := by exact_mod_cast Nat.lt_add_of_pos_right (by decide : 0 < 2)
      _ = (X ^ (m + 2) : ℤ[X]).degree := (Polynomial.degree_X_pow _).symm

theorem polyQLeft_natDegree (n : ℕ) : (polyQLeft n).natDegree = n := by
  rcases n with _ | _ | m
  · simp
  · simp
  · rw [polyQLeft_def, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · simp
    · rw [Nat.add_sub_cancel, polyQRight_natDegree (Nat.succ_pos m), Polynomial.natDegree_X_pow]
      omega

theorem polyQLeft_coeff_nonneg (n d : ℕ) : 0 ≤ (polyQLeft n).coeff d := by
  rw [polyQLeft_def, Polynomial.coeff_add, Polynomial.coeff_X_pow]
  have h01 : 0 ≤ (if d = n then (1 : ℤ) else 0) := by split_ifs <;> omega
  exact add_nonneg (polyQRight_coeff_nonneg (n - 1) d) h01

theorem toLaurent_polyQLeft {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.toLaurent (polyQLeft n) = qFlatLaurent (n : ℤ) := by
  have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [polyQLeft_def, map_add, map_pow, Polynomial.toLaurent_X, toLaurent_polyQRight, hsub,
    T_pow, mul_one, qFlatLaurent_def, qFlatInt_def, qIntLaurent_def, val_qLaurentUnit_zpow]

/-- Laurent embedding of `X ^ k : ℤ[X]` as `T (k : ℤ) : ℤ[T;T⁻¹]`. -/
theorem toLaurent_X_pow (k : ℕ) : Polynomial.toLaurent (X ^ k : ℤ[X]) = T (k : ℤ) := by
  rw [map_pow, Polynomial.toLaurent_X, T_pow, mul_one]

/-- Evaluating `Polynomial.toLaurent p` at `q = 1` recovers `p.eval 1`. -/
theorem evalOneLaurent_toLaurent (p : ℤ[X]) :
    evalOneLaurent (Polynomial.toLaurent p) = p.eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp

/-! ### 2. Elementary Quantized Matrices and Step Identities -/

/-- Elementary quantized matrix `R_q` over `ℤ[q, q⁻¹]`. -/
noncomputable def laurentRq : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := !![T 1, 1; 0, 1]

/-- Elementary quantized matrix `S_q` over `ℤ[q, q⁻¹]`. -/
noncomputable def laurentSq : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := !![0, -T (-1); 1, 0]

/-- Elementary quantized matrix `N_q` over `ℤ[q, q⁻¹]`. -/
noncomputable def laurentNq : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] :=
  !![-1, 1 - T (-1); T 1 - 1, 1]

/-- Elementary quantized matrix `J_q` over `ℤ[q, q⁻¹]`. -/
noncomputable def laurentJq : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] :=
  !![T 1 - 1, 1; T 1, 1 - T 1]

/-- Elementary quantized matrix `L_q` over `ℤ[q, q⁻¹]`. -/
noncomputable def laurentLq : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := !![T 1, 0; T 1, 1]

theorem laurentRq_def : laurentRq = !![T 1, 1; 0, 1] := by rfl
theorem laurentSq_def : laurentSq = !![0, -T (-1); 1, 0] := by rfl
theorem laurentNq_def : laurentNq = !![-1, 1 - T (-1); T 1 - 1, 1] := by rfl
theorem laurentJq_def : laurentJq = !![T 1 - 1, 1; T 1, 1 - T 1] := by rfl
theorem laurentLq_def : laurentLq = !![T 1, 0; T 1, 1] := by rfl

/-- Integer powers `R_q^a = [[q^a, [a]_q^♯], [0, 1]]` over `ℤ[q, q⁻¹]`. -/
noncomputable def laurentRqPow (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] :=
  !![T a, qIntLaurent a; 0, 1]

/-- Integer powers `L_q^a = [[q^a, 0], [q [a]_q^♯, 1]]` over `ℤ[q, q⁻¹]`. -/
noncomputable def laurentLqPow (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] :=
  !![T a, 0; T 1 * qIntLaurent a, 1]

theorem laurentRqPow_def (a : ℤ) : laurentRqPow a = !![T a, qIntLaurent a; 0, 1] := by rfl
theorem laurentLqPow_def (a : ℤ) :
    laurentLqPow a = !![T a, 0; T 1 * qIntLaurent a, 1] := by rfl

@[simp]
theorem laurentRqPow_zero : laurentRqPow 0 = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [laurentRqPow_def, qIntLaurent_def]

@[simp]
theorem laurentRqPow_one : laurentRqPow 1 = laurentRq := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [laurentRqPow_def, laurentRq_def, qIntLaurent_def]

theorem laurentRqPow_add (a b : ℤ) :
    laurentRqPow (a + b) = laurentRqPow a * laurentRqPow b := by
  have hadd : qIntLaurent (a + b) = qIntLaurent a + T a * qIntLaurent b := by
    simp only [qIntLaurent_def, qIntZ_add, val_qLaurentUnit_zpow]
  have hTab : (T a : ℤ[T;T⁻¹]) * T b = T (a + b) := (T_add a b).symm
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, laurentRqPow_def, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hadd, hTab] <;> ring

@[simp]
theorem laurentLqPow_zero : laurentLqPow 0 = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [laurentLqPow_def, qIntLaurent_def]

@[simp]
theorem laurentLqPow_one : laurentLqPow 1 = laurentLq := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [laurentLqPow_def, laurentLq_def, qIntLaurent_def]

theorem laurentLqPow_add (a b : ℤ) :
    laurentLqPow (a + b) = laurentLqPow a * laurentLqPow b := by
  have hadd : qIntLaurent (a + b) = qIntLaurent b + T b * qIntLaurent a := by
    rw [add_comm a b]
    simp only [qIntLaurent_def, qIntZ_add, val_qLaurentUnit_zpow]
  have hTab : (T a : ℤ[T;T⁻¹]) * T b = T (a + b) := (T_add a b).symm
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, laurentLqPow_def, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hadd, hTab] <;> ring

theorem laurentRq_map_laurentToLambda :
    laurentRq.map laurentToLambda = (matRq : Matrix (Fin 2) (Fin 2) LambdaRing) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [laurentRq_def]

theorem laurentSq_map_laurentToLambda :
    laurentSq.map laurentToLambda = (matSq : Matrix (Fin 2) (Fin 2) LambdaRing) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [laurentSq_def]

theorem laurentNq_map_laurentToLambda :
    laurentNq.map laurentToLambda = (matNq : Matrix (Fin 2) (Fin 2) LambdaRing) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [laurentNq_def]

theorem laurentJq_map_laurentToLambda :
    laurentJq.map laurentToLambda = (matJq : Matrix (Fin 2) (Fin 2) LambdaRing) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [laurentJq_def]

theorem laurentLq_map_laurentToLambda :
    laurentLq.map laurentToLambda = (matLq : Matrix (Fin 2) (Fin 2) LambdaRing) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [laurentLq_def]

theorem laurentRqPow_map_laurentToLambda (a : ℤ) :
    (laurentRqPow a).map laurentToLambda =
      ((matRq ^ a : GL (Fin 2) LambdaRing) : Matrix (Fin 2) (Fin 2) LambdaRing) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [laurentRqPow_def, matRq_zpow]

theorem laurentLqPow_map_laurentToLambda (a : ℤ) :
    (laurentLqPow a).map laurentToLambda =
      ((matLq ^ a : GL (Fin 2) LambdaRing) : Matrix (Fin 2) (Fin 2) LambdaRing) := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [laurentLqPow_def, matLq_zpow]
  · simp [laurentLqPow_def, matLq_zpow]
  · simp [laurentLqPow_def, matLq_zpow]; ring
  · simp [laurentLqPow_def, matLq_zpow]

theorem laurentJq_eq_T_smul_nq_sq :
    laurentJq = (T 1 : ℤ[T;T⁻¹]) • (laurentNq * laurentSq) := by
  have hT : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, laurentJq_def, laurentNq_def, laurentSq_def,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · linear_combination hT
  · linear_combination -hT
  · ring
  · linear_combination (T 1 - 1 : ℤ[T;T⁻¹]) * hT

theorem laurentLq_eq_rq_sq_rq : laurentLq = laurentRq * laurentSq * laurentRq := by
  have hT : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, laurentLq_def, laurentRq_def, laurentSq_def,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · ring
  · linear_combination hT
  · ring
  · ring

theorem laurentJq_sq :
    laurentJq * laurentJq = tLaurent • (1 : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]) := by
  have hT2 : (T 1 : ℤ[T;T⁻¹]) ^ 2 = T 2 := by rw [sq, ← T_add]; norm_num
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, laurentJq_def, tLaurent_def,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, zero_ne_one, one_ne_zero, ↓reduceIte,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · linear_combination hT2
  · ring
  · ring
  · linear_combination hT2

/-- Quantized step matrix formula `R_q^a J_q = [[q [a]_q^♭, 1], [q, 1 - q]]` over `ℤ[q, q⁻¹]`. -/
theorem laurentRqPow_mul_laurentJq (a : ℤ) :
    laurentRqPow a * laurentJq = !![T 1 * qFlatLaurent a, 1; T 1, 1 - T 1] := by
  have h1 : T a * (T 1 - 1) + qIntLaurent a * T 1 = T 1 * qFlatLaurent a := by
    have hT : (T 1 : ℤ[T;T⁻¹]) * T (a - 1) = T a := by rw [← T_add]; congr 1; omega
    have hsub : qIntLaurent (a - 1) = qIntLaurent a - T (a - 1) := by
      rw [qIntLaurent_def, qIntZ_sub_one, val_qLaurentUnit_zpow, qIntLaurent_def]
    rw [qFlatLaurent_def, qFlatInt_def, ← qIntLaurent_def, hsub, val_qLaurentUnit_zpow]
    linear_combination hT
  have h2 : T a + qIntLaurent a * (1 - T 1) = 1 := by
    have hsub : (1 - T 1 : ℤ[T;T⁻¹]) * qIntLaurent a = 1 - T a := by
      rw [qIntLaurent_def, qIntZ_def, ← val_qLaurentUnit, ← val_qLaurentUnit_zpow]
      exact QAnalogue.one_sub_mul_signedQInt qLaurentUnit a
    rw [mul_comm (qIntLaurent a), hsub]; ring
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, laurentRqPow_def, laurentJq_def,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · linear_combination h1
  · linear_combination h2
  · ring
  · ring

/-- Conjugation `J_q R_q^b J_q = t L_q^b` over `ℤ[q, q⁻¹]`. -/
theorem laurentJq_mul_laurentRqPow_mul_laurentJq (b : ℤ) :
    laurentJq * laurentRqPow b * laurentJq = tLaurent • laurentLqPow b := by
  rw [Matrix.mul_assoc, laurentRqPow_mul_laurentJq]
  have hsub : qIntLaurent b * (T 1 - 1) = T b - 1 := by
    rw [qIntLaurent_def, ← val_qLaurentUnit, ← val_qLaurentUnit_zpow]
    exact qIntZ_mul_sub_one qLaurentUnit b
  have hleft : qFlatLaurent b = qIntLaurent b + T b - T (b - 1) := by
    have hpred : qIntLaurent (b - 1) = qIntLaurent b - T (b - 1) := by
      rw [qIntLaurent_def, qIntZ_sub_one, val_qLaurentUnit_zpow, qIntLaurent_def]
    rw [qFlatLaurent_def, qFlatInt_def, ← qIntLaurent_def, hpred, val_qLaurentUnit_zpow]; ring
  have hTb : (T (b - 1) : ℤ[T;T⁻¹]) * T 1 = T b := by rw [← T_add]; congr 1; omega
  have hT2 : (T 1 : ℤ[T;T⁻¹]) ^ 2 = T 2 := by rw [sq, ← T_add]; norm_num
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, laurentJq_def, laurentLqPow_def,
      tLaurent_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · rw [hleft]
    linear_combination T 1 * hsub - (T 1 - 1) * hTb + T b * hT2
  · ring
  · rw [hleft]
    linear_combination -T 1 * (T 1 - 1) * hsub - T 1 * hTb + (T 1 * qIntLaurent b) * hT2
  · linear_combination hT2

/-- Pair identity `(R_q^{a₁} J_q) (R_q^{a₂} J_q) = t R_q^{a₁} L_q^{a₂}` over `ℤ[q, q⁻¹]`. -/
theorem laurentRqPow_mul_laurentJq_pair (a₁ a₂ : ℤ) :
    (laurentRqPow a₁ * laurentJq) * (laurentRqPow a₂ * laurentJq) =
      tLaurent • (laurentRqPow a₁ * laurentLqPow a₂) := by
  calc (laurentRqPow a₁ * laurentJq) * (laurentRqPow a₂ * laurentJq)
      = laurentRqPow a₁ * (laurentJq * laurentRqPow a₂ * laurentJq) := by
          simp only [Matrix.mul_assoc]
    _ = laurentRqPow a₁ * (tLaurent • laurentLqPow a₂) := by
          rw [laurentJq_mul_laurentRqPow_mul_laurentJq]
    _ = tLaurent • (laurentRqPow a₁ * laurentLqPow a₂) := Matrix.mul_smul _ _ _

/-- Step matrix formula `R_q^a J_q = [[q [a]_q^♭, 1], [q, 1 - q]]` in `GL (Fin 2) LambdaRing`. -/
theorem matRq_zpow_mul_matJq (a : ℤ) :
    ((matRq ^ a * matJq : GL (Fin 2) LambdaRing) : Matrix (Fin 2) (Fin 2) LambdaRing) =
      !![qElem * qFlatInt qUnit a, 1; qElem, 1 - qElem] := by
  have hmap := congrArg (Matrix.map · laurentToLambda) (laurentRqPow_mul_laurentJq a)
  rw [Matrix.map_mul, laurentRqPow_map_laurentToLambda, laurentJq_map_laurentToLambda,
    ← Units.val_mul] at hmap
  rw [hmap]
  have hq : laurentToLambda (T 1) = qElem := by rw [qElem_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, map_sub,
      map_one, hq, laurentToLambda_qFlatLaurent]

/-- Conjugation `J_q R_q^b J_q = t L_q^b` in `GL (Fin 2) LambdaRing`. -/
theorem matJq_mul_matRq_zpow_mul_matJq (b : ℤ) :
    matJq * matRq ^ b * matJq =
      Matrix.GeneralLinearGroup.scalar (Fin 2) tUnit * matLq ^ b := by
  have hmap :=
    congrArg (Matrix.map · laurentToLambda) (laurentJq_mul_laurentRqPow_mul_laurentJq b)
  rw [Matrix.map_mul, Matrix.map_mul, laurentJq_map_laurentToLambda,
    laurentRqPow_map_laurentToLambda] at hmap
  have hlq := laurentLqPow_map_laurentToLambda b
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_mul, hmap]
  ext i j
  have hlq_ij := congrArg (fun M : Matrix (Fin 2) (Fin 2) LambdaRing ↦ M i j) hlq
  simp only [Matrix.map_apply] at hlq_ij
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hlq_ij,
    show laurentToLambda tLaurent = (tUnit : LambdaRing) by rw [← tElem_def, ← val_tUnit]]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pair identity `(R_q^{a₁} J_q) (R_q^{a₂} J_q) = t R_q^{a₁} L_q^{a₂}` in
`GL (Fin 2) LambdaRing`. -/
theorem matRq_zpow_mul_matJq_pair (a₁ a₂ : ℤ) :
    (matRq ^ a₁ * matJq) * (matRq ^ a₂ * matJq) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) tUnit * (matRq ^ a₁ * matLq ^ a₂) := by
  calc (matRq ^ a₁ * matJq) * (matRq ^ a₂ * matJq)
      = matRq ^ a₁ * (matJq * matRq ^ a₂ * matJq) := by simp only [mul_assoc]
    _ = matRq ^ a₁ * (Matrix.GeneralLinearGroup.scalar (Fin 2) tUnit * matLq ^ a₂) := by
          rw [matJq_mul_matRq_zpow_mul_matJq]
    _ = Matrix.GeneralLinearGroup.scalar (Fin 2) tUnit * (matRq ^ a₁ * matLq ^ a₂) := by
          simp only [← mul_assoc]; congr 1; apply Units.ext
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
              Fin.sum_univ_two, mul_comm]

/-! ### 3. Ordered Quantized Continued-Fraction Matrix Products -/

/-- Ordered quantized continued-fraction matrix product `R_q^{a₁} J_q ⋯ R_q^{aₙ} J_q` over
`ℤ[q, q⁻¹]`. -/
noncomputable def posCFLaurProd (l : List ℤ) : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] :=
  (l.map fun a ↦ laurentRqPow a * laurentJq).prod

/-- Ordered quantized continued-fraction matrix product `R_q^{a₁} J_q ⋯ R_q^{aₙ} J_q` in
`GL (Fin 2) LambdaRing`. -/
noncomputable def posCFGLProd (l : List ℤ) : GL (Fin 2) LambdaRing :=
  (l.map fun a ↦ matRq ^ a * matJq).prod

theorem posCFLaurProd_def (l : List ℤ) :
    posCFLaurProd l = (l.map fun a ↦ laurentRqPow a * laurentJq).prod := by rfl
theorem posCFGLProd_def (l : List ℤ) :
    posCFGLProd l = (l.map fun a ↦ matRq ^ a * matJq).prod := by rfl

@[simp] theorem posCFLaurProd_nil : posCFLaurProd [] = 1 := by rfl
@[simp] theorem posCFGLProd_nil : posCFGLProd [] = 1 := by rfl
@[simp] theorem posCFLaurProd_cons (a : ℤ) (l : List ℤ) :
    posCFLaurProd (a :: l) = (laurentRqPow a * laurentJq) * posCFLaurProd l := by
  simp [posCFLaurProd_def]
@[simp] theorem posCFGLProd_cons (a : ℤ) (l : List ℤ) :
    posCFGLProd (a :: l) = (matRq ^ a * matJq) * posCFGLProd l := by
  simp [posCFGLProd_def]
@[simp] theorem posCFLaurProd_append (l₁ l₂ : List ℤ) :
    posCFLaurProd (l₁ ++ l₂) = posCFLaurProd l₁ * posCFLaurProd l₂ := by
  simp [posCFLaurProd_def, List.prod_append]
@[simp] theorem posCFGLProd_append (l₁ l₂ : List ℤ) :
    posCFGLProd (l₁ ++ l₂) = posCFGLProd l₁ * posCFGLProd l₂ := by
  simp [posCFGLProd_def, List.prod_append]

theorem posCFGLProd_coe_eq_map (l : List ℤ) :
    (posCFGLProd l : Matrix (Fin 2) (Fin 2) LambdaRing) =
      (posCFLaurProd l).map laurentToLambda := by
  induction l with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> simp
  | cons a rest ih =>
    rw [posCFGLProd_cons, Units.val_mul, Units.val_mul, ih, posCFLaurProd_cons, Matrix.map_mul,
      Matrix.map_mul, laurentRqPow_map_laurentToLambda, laurentJq_map_laurentToLambda]

theorem posCFLaurProd_map_evalOneLaurent (l : List ℤ) :
    (posCFLaurProd l).map evalOneLaurent = GenContFract.continuantMatrix l := by
  induction l with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> simp
  | cons a rest ih =>
    rw [posCFLaurProd_cons, Matrix.map_mul, ih, GenContFract.continuantMatrix_cons,
      laurentRqPow_mul_laurentJq]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Projective compatibility: `[posCFGLProd l] = pgl2qHom [continuantMatrixGL l]` in
`PGL(2, LambdaRing)`. -/
theorem mk_posCFGLProd_eq_pgl2qHom (l : List ℤ) :
    Matrix.ProjGenLinGroup.mk (posCFGLProd l) =
      pgl2qHom (Matrix.ProjGenLinGroup.mk (continuantMatrixGL l)) := by
  rw [mk_continuantMatrixGL]
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [posCFGLProd_cons, map_mul, map_mul, map_zpow, ← pglRq_def, ← pglJq_def, ih]
    simp only [List.map_cons, List.prod_cons, map_mul, map_zpow, pgl2qHom_pglT, pgl2qHom_pglJ]

end Papers.arxiv_2503_02122
