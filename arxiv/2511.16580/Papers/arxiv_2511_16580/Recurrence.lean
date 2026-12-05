module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Mehiri, "Block-Separated
   Overpartitions: Fibonacci Structure and Euler Factorization", arXiv:2511.16580 (v2),
   https://arxiv.org/abs/2511.16580v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2511_16580.Defs

/-!
# Recurrence Structure and Continuant Determinantal Representations

Formalizes Sections 7 and 8 of `main.tex` (`arXiv:2511.16580v2`):
the uncoupled second-order scalar recurrences for `\alpha_n(q) = \widehat{F}_0^{(n)}(q)` and
`\beta_n(q) = \widehat{F}_1^{(n)}(q)` with coefficients `d_n(q) = 1 + q - q^n` and
`c_n(q) = q^{2n-1} + q^n - q`, the exact `11 × 13` coefficient tables and negative-coefficient
witnesses, and the tridiagonal continuant determinantal representations `C_n(q)` and `D_m(q)`
with companion-matrix product form, specialization `\alpha_n(1) = F_{n+1}`, and minor identity.

## Main declarations

- `alphaSeq`, `betaSeq`, `recurrenceD`, `recurrenceC`, `alphaPoly`, `betaPoly`, `coe_alphaPoly`,
  `coe_betaPoly`: power-series and polynomial normalized sequences and recurrence coefficients.
- `alphaSeq_add_two`, `alphaSeq_recurrence`, `X_pow_mul_betaSeq`,
  `coeff_betaSeq_eq_sub_coeff_alphaSeq`, `eval_betaPoly_eq_div`: uncoupled second-order recurrence
  for `\alpha_n(q)` and recovery of `\beta_n(q)`.
- `betaSeq_add_two`, `betaSeq_recurrence`: homogeneous second-order recurrence for `\beta_n(q)`.
- `table_alphaSeq_coeffs`, `table_betaSeq_coeffs`, `coeff_alphaSeq_three_six`,
  `coeff_betaSeq_two_three`, `exists_coeff_alphaSeq_neg`, `exists_coeff_betaSeq_neg`: exact
  `11 × 13` coefficient tables and negative-coefficient witnesses over `ℤ`.
- `tridiagContinuant`, `det_tridiagContinuant_add_two`, `continuantMatrixC`,
  `alphaSeq_eq_det_continuantMatrixC`, `companionMatrix`, `companionProd`,
  `companionProd_mulVec_alphaSeq`, `eval_one_alphaPoly`, `eval_one_betaPoly`: continuant
  determinant for `\alpha_n(q)`, companion-matrix product, and Fibonacci specialization at `q = 1`.
- `continuantMatrixD`, `betaSeq_eq_X_mul_det_continuantMatrixD`,
  `X_pow_mul_betaSeq_eq_det_continuantMatrixC_sub`,
  `coeff_betaSeq_eq_sub_coeff_det_continuantMatrixC`,
  `eval_betaPoly_eq_det_continuantMatrixCPoly_sub_div`,
  `continuantMatrixD_eq_submatrix_continuantMatrixC`,
  `betaSeq_succ_eq_X_mul_det_submatrix_continuantMatrixC`,
  `betaSeq_eq_X_mul_det_submatrix_continuantMatrixC`,
  `betaSeq_one_ne_X_mul_det_submatrix_continuantMatrixC_two`: continuant formulas for `\beta_n(q)`,
  principal `(1, 1)`-minor identification in `C_n(q)`, and `n = 1` index counterexample for
  `C_{n+1}(q)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.16580v2`):

- Section 7 definitions (`main.tex:943-955`): `alphaSeq`, `betaSeq`, `recurrenceD`, `recurrenceC`,
  `alphaPoly`, `betaPoly`, `coe_alphaPoly`, `coe_betaPoly`.
- Proposition 2 `\label{prop:uncouple}` (`main.tex:959-968`): `alphaSeq_zero`, `alphaSeq_one`,
  `alphaSeq_add_two`, `alphaSeq_recurrence`, `X_pow_mul_betaSeq`,
  `coeff_betaSeq_eq_sub_coeff_alphaSeq`, `eval_betaPoly_eq_div`.
- Proposition 3 `\label{prop:beta-homogeneous-shifted}` (`main.tex:987-997`): `betaSeq_zero`,
  `betaSeq_one`, `betaSeq_add_two`, `betaSeq_recurrence`.
- Tables 2 and 3 `\label{tab:F0hat-coeff}`, `\label{tab:F1hat-coeff}` and remark
  (`main.tex:1108-1152`): `table_alphaSeq_coeffs`, `table_betaSeq_coeffs`,
  `coeff_alphaSeq_three_six`, `coeff_betaSeq_two_three`, `exists_coeff_alphaSeq_neg`,
  `exists_coeff_betaSeq_neg`.
- Proposition 4 `\label{prop:an-determinant}` (`main.tex:1160-1179`) and Remark
  (`main.tex:1196-1217`): `tridiagContinuant`, `det_tridiagContinuant_zero`,
  `det_tridiagContinuant_one`, `det_tridiagContinuant_add_two`, `continuantMatrixC`,
  `det_continuantMatrixC_zero`, `alphaSeq_eq_det_continuantMatrixC`, `companionMatrix`,
  `companionProd`, `companionMatrix_mulVec_alphaSeq`, `companionProd_mulVec_alphaSeq`,
  `eval_one_alphaPoly`, `eval_one_betaPoly`.
- Proposition 5 `\label{prop:beta-determinant}` (`main.tex:1226-1249`) and Remark
  (`main.tex:1268-1275`): `continuantMatrixD`, `det_continuantMatrixD_zero`,
  `betaSeq_eq_X_mul_det_continuantMatrixD`, `X_pow_mul_betaSeq_eq_det_continuantMatrixC_sub`,
  `coeff_betaSeq_eq_sub_coeff_det_continuantMatrixC`, `continuantMatrixCPoly`,
  `alphaPoly_eq_det_continuantMatrixCPoly`, `eval_betaPoly_eq_det_continuantMatrixCPoly_sub_div`,
  `continuantMatrixD_eq_submatrix_continuantMatrixC`,
  `betaSeq_succ_eq_X_mul_det_submatrix_continuantMatrixC`,
  `betaSeq_eq_X_mul_det_submatrix_continuantMatrixC`,
  `betaSeq_one_ne_X_mul_det_submatrix_continuantMatrixC_two`.
-/

public section

namespace Papers.arxiv_2511_16580

open PowerSeries
open scoped Finset Matrix Polynomial PowerSeries

/-! ### Normalized Sequences and Recurrence Coefficients -/

/-- The first normalized state sequence `\alpha_n(q) = \widehat{F}_0^{(n)}(q)` in `R⟦X⟧`. -/
noncomputable def alphaSeq (R : Type*) [CommRing R] (n : ℕ) : R⟦X⟧ :=
  (normalizedSeq R n).1

/-- The second normalized state sequence `\beta_n(q) = \widehat{F}_1^{(n)}(q)` in `R⟦X⟧`. -/
noncomputable def betaSeq (R : Type*) [CommRing R] (n : ℕ) : R⟦X⟧ :=
  (normalizedSeq R n).2

/-- The diagonal recurrence coefficient `d_n(q) = 1 + q - q^n` in `R⟦X⟧`. -/
noncomputable def recurrenceD (R : Type*) [CommRing R] (n : ℕ) : R⟦X⟧ :=
  1 + X - X ^ n

/-- The off-diagonal recurrence coefficient `c_n(q) = q^{2n - 1} + q^n - q` in `R⟦X⟧`. -/
noncomputable def recurrenceC (R : Type*) [CommRing R] (n : ℕ) : R⟦X⟧ :=
  X ^ (2 * n - 1) + X ^ n - X

/-- Polynomial realization of the coupled normalized state pair `(\alpha_n(q), \beta_n(q))`. -/
noncomputable def normalizedPoly (R : Type*) [CommRing R] : ℕ → R[X] × R[X]
  | 0 => (1, 0)
  | n + 1 =>
    ((normalizedPoly R n).1 + Polynomial.X ^ (n + 1) * (normalizedPoly R n).2,
      Polynomial.X ^ (n + 1) * (normalizedPoly R n).1 +
        (1 - Polynomial.X ^ (n + 1)) * (normalizedPoly R n).2)

/-- Polynomial realization `\alpha_n(q) \in R[X]` of the first normalized state sequence. -/
noncomputable def alphaPoly (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  (normalizedPoly R n).1

/-- Polynomial realization `\beta_n(q) \in R[X]` of the second normalized state sequence. -/
noncomputable def betaPoly (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  (normalizedPoly R n).2

/-- Polynomial version of the diagonal recurrence coefficient `d_n(q) = 1 + q - q^n`. -/
noncomputable def recurrenceDPoly (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  1 + Polynomial.X - Polynomial.X ^ n

/-- Polynomial version of the off-diagonal recurrence coefficient `c_n(q) = q^{2n-1} + q^n - q`. -/
noncomputable def recurrenceCPoly (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  Polynomial.X ^ (2 * n - 1) + Polynomial.X ^ n - Polynomial.X

@[simp]
theorem alphaSeq_zero (R : Type*) [CommRing R] : alphaSeq R 0 = 1 := by simp [alphaSeq]

@[simp]
theorem betaSeq_zero (R : Type*) [CommRing R] : betaSeq R 0 = 0 := by simp [betaSeq]

theorem alphaSeq_succ (R : Type*) [CommRing R] (n : ℕ) :
    alphaSeq R (n + 1) = alphaSeq R n + X ^ (n + 1) * betaSeq R n := by
  simp [alphaSeq, betaSeq]

theorem betaSeq_succ (R : Type*) [CommRing R] (n : ℕ) :
    betaSeq R (n + 1) = X ^ (n + 1) * alphaSeq R n + (1 - X ^ (n + 1)) * betaSeq R n := by
  simp [alphaSeq, betaSeq]

@[simp]
theorem alphaSeq_one (R : Type*) [CommRing R] : alphaSeq R 1 = 1 := by
  rw [alphaSeq_succ, alphaSeq_zero, betaSeq_zero, mul_zero, add_zero]

@[simp]
theorem betaSeq_one (R : Type*) [CommRing R] : betaSeq R 1 = X := by
  rw [betaSeq_succ, alphaSeq_zero, betaSeq_zero]; ring

@[simp]
theorem recurrenceD_one (R : Type*) [CommRing R] : recurrenceD R 1 = 1 := by
  unfold recurrenceD; ring

@[simp]
theorem recurrenceDPoly_one (R : Type*) [CommRing R] : recurrenceDPoly R 1 = 1 := by
  unfold recurrenceDPoly; ring

@[simp]
theorem alphaPoly_zero (R : Type*) [CommRing R] : alphaPoly R 0 = 1 := by
  unfold alphaPoly normalizedPoly; rfl

@[simp]
theorem betaPoly_zero (R : Type*) [CommRing R] : betaPoly R 0 = 0 := by
  unfold betaPoly normalizedPoly; rfl

theorem alphaPoly_succ (R : Type*) [CommRing R] (n : ℕ) :
    alphaPoly R (n + 1) = alphaPoly R n + Polynomial.X ^ (n + 1) * betaPoly R n := by
  unfold alphaPoly betaPoly; conv_lhs => unfold normalizedPoly

theorem betaPoly_succ (R : Type*) [CommRing R] (n : ℕ) :
    betaPoly R (n + 1) =
      Polynomial.X ^ (n + 1) * alphaPoly R n + (1 - Polynomial.X ^ (n + 1)) * betaPoly R n := by
  unfold alphaPoly betaPoly; conv_lhs => unfold normalizedPoly

@[simp]
theorem alphaPoly_one (R : Type*) [CommRing R] : alphaPoly R 1 = 1 := by
  rw [alphaPoly_succ, alphaPoly_zero, betaPoly_zero, mul_zero, add_zero]

@[simp]
theorem betaPoly_one (R : Type*) [CommRing R] : betaPoly R 1 = Polynomial.X := by
  rw [betaPoly_succ, alphaPoly_zero, betaPoly_zero]; ring

private theorem coe_normalizedPoly (R : Type*) [CommRing R] (n : ℕ) :
    ((alphaPoly R n : R⟦X⟧) = alphaSeq R n) ∧ ((betaPoly R n : R⟦X⟧) = betaSeq R n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · rw [alphaPoly_succ, alphaSeq_succ]; push_cast; rw [ih.1, ih.2]
    · rw [betaPoly_succ, betaSeq_succ]; push_cast; rw [ih.1, ih.2]

/-- Coercing `alphaPoly R n` from `R[X]` to `R⟦X⟧` yields `alphaSeq R n`. -/
theorem coe_alphaPoly (R : Type*) [CommRing R] (n : ℕ) :
    (alphaPoly R n : R⟦X⟧) = alphaSeq R n :=
  (coe_normalizedPoly R n).1

/-- Coercing `betaPoly R n` from `R[X]` to `R⟦X⟧` yields `betaSeq R n`. -/
theorem coe_betaPoly (R : Type*) [CommRing R] (n : ℕ) :
    (betaPoly R n : R⟦X⟧) = betaSeq R n :=
  (coe_normalizedPoly R n).2

/-- Coercing `recurrenceDPoly R n` to `R⟦X⟧` yields `recurrenceD R n`. -/
theorem coe_recurrenceDPoly (R : Type*) [CommRing R] (n : ℕ) :
    (recurrenceDPoly R n : R⟦X⟧) = recurrenceD R n := by
  unfold recurrenceDPoly recurrenceD; push_cast; rfl

/-- Coercing `recurrenceCPoly R n` to `R⟦X⟧` yields `recurrenceC R n`. -/
theorem coe_recurrenceCPoly (R : Type*) [CommRing R] (n : ℕ) :
    (recurrenceCPoly R n : R⟦X⟧) = recurrenceC R n := by
  unfold recurrenceCPoly recurrenceC; push_cast; rfl

/-! ### Uncoupled Second-Order Recurrences for `\alpha_n` and `\beta_n` -/

/-- Homogeneous second-order recurrence for `\alpha_n(q)` in shifted index form `n + 2`. -/
theorem alphaSeq_add_two (R : Type*) [CommRing R] (n : ℕ) :
    alphaSeq R (n + 2) =
      recurrenceD R (n + 2) * alphaSeq R (n + 1) + recurrenceC R (n + 2) * alphaSeq R n := by
  have hsub : 2 * (n + 2) - 1 = 2 * n + 3 := by omega
  rw [alphaSeq_succ R (n + 1), betaSeq_succ R n, alphaSeq_succ R n]
  unfold recurrenceD recurrenceC
  rw [hsub]
  have hp1 : (X : R⟦X⟧) ^ (n + 2) * X ^ (n + 1) = X ^ (2 * n + 3) := by
    rw [← pow_add]; congr 1; omega
  have hp3 : (X : R⟦X⟧) ^ (n + 2) = X * X ^ (n + 1) := by rw [pow_succ']
  rw [← hp1, hp3]
  ring

/-- Homogeneous second-order recurrence for `\alpha_n(q)` for all `n ≥ 2`. -/
theorem alphaSeq_recurrence (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    alphaSeq R n =
      recurrenceD R n * alphaSeq R (n - 1) + recurrenceC R n * alphaSeq R (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using alphaSeq_add_two R m

/-- Division-free form of the recovery identity
`q^{n+1} \beta_n(q) = \alpha_{n+1}(q) - \alpha_n(q)`. -/
theorem X_pow_mul_betaSeq (R : Type*) [CommRing R] (n : ℕ) :
    X ^ (n + 1) * betaSeq R n = alphaSeq R (n + 1) - alphaSeq R n := by
  rw [alphaSeq_succ]; ring

/-- Polynomial form of `X^{n+1} \beta_n(X) = \alpha_{n+1}(X) - \alpha_n(X)`. -/
theorem X_pow_mul_betaPoly (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.X ^ (n + 1) * betaPoly R n = alphaPoly R (n + 1) - alphaPoly R n := by
  rw [alphaPoly_succ]; ring

/-- Coefficient-shift form of `\beta_n(q) = (\alpha_{n+1}(q) - \alpha_n(q)) / q^{n+1}` over any
commutative ring: `[q^k] \beta_n(q) = [q^{k+n+1}] \alpha_{n+1}(q) - [q^{k+n+1}] \alpha_n(q)`. -/
theorem coeff_betaSeq_eq_sub_coeff_alphaSeq (R : Type*) [CommRing R] (n k : ℕ) :
    (betaSeq R n).coeff k =
      (alphaSeq R (n + 1)).coeff (k + n + 1) - (alphaSeq R n).coeff (k + n + 1) := by
  have h := congrArg (PowerSeries.coeff (k + n + 1)) (X_pow_mul_betaSeq R n)
  rw [PowerSeries.coeff_X_pow_mul', map_sub] at h
  have hle : n + 1 ≤ k + n + 1 := by omega
  have hsub : k + n + 1 - (n + 1) = k := by omega
  simpa [hle, hsub] using h

/-- Field evaluation form `\beta_n(q) = (\alpha_{n+1}(q) - \alpha_n(q)) / q^{n+1}` for `q ≠ 0`. -/
theorem eval_betaPoly_eq_div {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n : ℕ) :
    (betaPoly K n).eval q =
      ((alphaPoly K (n + 1)).eval q - (alphaPoly K n).eval q) / q ^ (n + 1) := by
  have h := congrArg (Polynomial.eval q) (X_pow_mul_betaPoly K n)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub] at h
  exact (eq_div_iff (pow_ne_zero (n + 1) hq)).mpr (by rw [mul_comm, h])

/-- Homogeneous second-order recurrence for `\beta_n(q)` in shifted index form `n + 2`. -/
theorem betaSeq_add_two (R : Type*) [CommRing R] (n : ℕ) :
    betaSeq R (n + 2) =
      recurrenceD R (n + 2) * betaSeq R (n + 1) + recurrenceC R (n + 2) * betaSeq R n := by
  have hsub : 2 * (n + 2) - 1 = 2 * n + 3 := by omega
  rw [betaSeq_succ R (n + 1), alphaSeq_succ R n, betaSeq_succ R n]
  unfold recurrenceD recurrenceC
  rw [hsub]
  have hp1 : (X : R⟦X⟧) ^ (n + 2) * X ^ (n + 1) = X ^ (2 * n + 3) := by
    rw [← pow_add]; congr 1; omega
  have hp3 : (X : R⟦X⟧) ^ (n + 2) = X * X ^ (n + 1) := by rw [pow_succ']
  rw [← hp1, hp3]
  ring

/-- Homogeneous second-order recurrence for `\beta_n(q)` for all `n ≥ 2`. -/
theorem betaSeq_recurrence (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    betaSeq R n =
      recurrenceD R n * betaSeq R (n - 1) + recurrenceC R n * betaSeq R (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using betaSeq_add_two R m

/-- Polynomial second-order recurrence for `\alpha_n(X)` in shifted index form `n + 2`. -/
theorem alphaPoly_add_two (R : Type*) [CommRing R] (n : ℕ) :
    alphaPoly R (n + 2) =
      recurrenceDPoly R (n + 2) * alphaPoly R (n + 1) +
        recurrenceCPoly R (n + 2) * alphaPoly R n := by
  apply Polynomial.coe_injective R
  push_cast
  rw [coe_alphaPoly, coe_alphaPoly, coe_alphaPoly, coe_recurrenceDPoly, coe_recurrenceCPoly]
  exact alphaSeq_add_two R n

/-! ### Exact Coefficient Tables and Negative-Coefficient Witnesses -/

private def rowStep (k : ℕ) (r : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  (List.range 13).map fun d ↦
    let prev := r.getD d (0, 0)
    let sh := if k + 1 ≤ d then r.getD (d - (k + 1)) (0, 0) else (0, 0)
    (prev.1 + sh.2, sh.1 + prev.2 - sh.2)

private def normSeqRow : ℕ → List (ℤ × ℤ)
  | 0 => (List.range 13).map fun d ↦ (if d = 0 then 1 else 0, 0)
  | k + 1 => rowStep k (normSeqRow k)

private theorem length_normSeqRow (k : ℕ) : (normSeqRow k).length = 13 := by
  cases k <;> simp [normSeqRow, rowStep]

private theorem normSeqRow_getD (k d : ℕ) (hd : d < 13) :
    (normSeqRow k).getD d (0, 0) =
      (((normalizedSeq ℤ k).1).coeff d, ((normalizedSeq ℤ k).2).coeff d) := by
  induction k generalizing d with
  | zero =>
    simp only [normSeqRow, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hd, Option.map_some, Option.getD_some, normalizedSeq_zero,
      PowerSeries.coeff_one, map_zero]
  | succ k ih =>
    simp only [normSeqRow, rowStep, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hd, Option.map_some, Option.getD_some]
    rw [← List.getD_eq_getElem?_getD, ih d hd]
    have hfst : ((normalizedSeq ℤ (k + 1)).1).coeff d =
        ((normalizedSeq ℤ k).1).coeff d +
          (if k + 1 ≤ d then (normSeqRow k).getD (d - (k + 1)) (0, 0) else (0, 0)).2 := by
      rw [normalizedSeq_succ, map_add, PowerSeries.coeff_X_pow_mul']
      split_ifs with hkd
      · rw [ih (d - (k + 1)) (by omega)]
      · simp
    have hsnd : ((normalizedSeq ℤ (k + 1)).2).coeff d =
        (if k + 1 ≤ d then (normSeqRow k).getD (d - (k + 1)) (0, 0) else (0, 0)).1 +
          ((normalizedSeq ℤ k).2).coeff d -
          (if k + 1 ≤ d then (normSeqRow k).getD (d - (k + 1)) (0, 0) else (0, 0)).2 := by
      have hmul : (1 - X ^ (k + 1)) * (normalizedSeq ℤ k).2 =
          (normalizedSeq ℤ k).2 - X ^ (k + 1) * (normalizedSeq ℤ k).2 := by ring
      rw [normalizedSeq_succ]
      dsimp only
      rw [map_add, hmul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
      split_ifs with hkd
      · rw [ih (d - (k + 1)) (by omega)]; ring
      · ring
    exact Prod.ext hfst.symm hsnd.symm

private theorem map_coeff_alphaSeq_eq (n : ℕ) :
    (List.range 13).map (fun k ↦ (alphaSeq ℤ n).coeff k) = (normSeqRow n).map Prod.fst := by
  refine List.ext_getElem (by simp [length_normSeqRow]) fun i hi _ ↦ ?_
  have hi13 : i < 13 := by simpa using hi
  have hget := normSeqRow_getD n i hi13
  rw [List.getD_eq_getElem _ _ (by rw [length_normSeqRow]; exact hi13)] at hget
  simp only [List.getElem_map, List.getElem_range, alphaSeq]
  exact (congrArg Prod.fst hget).symm

private theorem map_coeff_betaSeq_eq (n : ℕ) :
    (List.range 13).map (fun k ↦ (betaSeq ℤ n).coeff k) = (normSeqRow n).map Prod.snd := by
  refine List.ext_getElem (by simp [length_normSeqRow]) fun i hi _ ↦ ?_
  have hi13 : i < 13 := by simpa using hi
  have hget := normSeqRow_getD n i hi13
  rw [List.getD_eq_getElem _ _ (by rw [length_normSeqRow]; exact hi13)] at hget
  simp only [List.getElem_map, List.getElem_range, betaSeq]
  exact (congrArg Prod.snd hget).symm

private theorem normSeqRow_0 : normSeqRow 0 =
    [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
     (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] := by decide

private theorem normSeqRow_1 : normSeqRow 1 =
    [(1, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
     (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] := by rw [normSeqRow, normSeqRow_0]; decide

private theorem normSeqRow_2 : normSeqRow 2 =
    [(1, 0), (0, 1), (0, 1), (1, -1), (0, 0), (0, 0), (0, 0),
     (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] := by rw [normSeqRow, normSeqRow_1]; decide

private theorem normSeqRow_3 : normSeqRow 3 =
    [(1, 0), (0, 1), (0, 1), (1, 0), (1, -1), (1, -1), (-1, 2),
     (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] := by rw [normSeqRow, normSeqRow_2]; decide

private theorem normSeqRow_4 : normSeqRow 4 =
    [(1, 0), (0, 1), (0, 1), (1, 0), (1, 0), (2, -2), (0, 1),
     (0, 1), (-1, 2), (-1, 2), (2, -3), (0, 0), (0, 0)] := by
  rw [normSeqRow, normSeqRow_3]; decide

private theorem normSeqRow_5 : normSeqRow 5 =
    [(1, 0), (0, 1), (0, 1), (1, 0), (1, 0), (2, -1), (1, 0),
     (1, 0), (-1, 3), (-1, 3), (0, 1), (1, -1), (1, -1)] := by
  rw [normSeqRow, normSeqRow_4]; decide

private theorem normSeqRow_6 : normSeqRow 6 =
    [(1, 0), (0, 1), (0, 1), (1, 0), (1, 0), (2, -1), (1, 1),
     (2, -1), (0, 2), (-1, 4), (0, 2), (0, 2), (1, 0)] := by rw [normSeqRow, normSeqRow_5]; decide

private theorem normSeqRow_7 : normSeqRow 7 =
    [(1, 0), (0, 1), (0, 1), (1, 0), (1, 0), (2, -1), (1, 1),
     (2, 0), (1, 1), (0, 3), (0, 3), (0, 3), (0, 3)] := by rw [normSeqRow, normSeqRow_6]; decide

private theorem normSeqRow_8 : normSeqRow 8 =
    [(1, 0), (0, 1), (0, 1), (1, 0), (1, 0), (2, -1), (1, 1),
     (2, 0), (1, 2), (1, 2), (1, 2), (0, 4), (0, 4)] := by rw [normSeqRow, normSeqRow_7]; decide

private theorem normSeqRow_9 : normSeqRow 9 =
    [(1, 0), (0, 1), (0, 1), (1, 0), (1, 0), (2, -1), (1, 1),
     (2, 0), (1, 2), (1, 3), (2, 1), (1, 3), (0, 5)] := by rw [normSeqRow, normSeqRow_8]; decide

private theorem normSeqRow_10 : normSeqRow 10 =
    [(1, 0), (0, 1), (0, 1), (1, 0), (1, 0), (2, -1), (1, 1),
     (2, 0), (1, 2), (1, 3), (2, 2), (2, 2), (1, 4)] := by rw [normSeqRow, normSeqRow_9]; decide

/-- Exact `11 × 13` table of coefficients `u_{n, k}` of `\alpha_n(q) = \widehat{F}_0^{(n)}(q)`
for `0 ≤ n ≤ 10` and `0 ≤ k ≤ 12`. -/
theorem table_alphaSeq_coeffs :
    (List.range 11).map (fun n ↦ (List.range 13).map (fun k ↦ (alphaSeq ℤ n).coeff k)) =
      [ [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [1, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0],
        [1, 0, 0, 1, 1, 2, 0, 0, -1, -1, 2, 0, 0],
        [1, 0, 0, 1, 1, 2, 1, 1, -1, -1, 0, 1, 1],
        [1, 0, 0, 1, 1, 2, 1, 2, 0, -1, 0, 0, 1],
        [1, 0, 0, 1, 1, 2, 1, 2, 1, 0, 0, 0, 0],
        [1, 0, 0, 1, 1, 2, 1, 2, 1, 1, 1, 0, 0],
        [1, 0, 0, 1, 1, 2, 1, 2, 1, 1, 2, 1, 0],
        [1, 0, 0, 1, 1, 2, 1, 2, 1, 1, 2, 2, 1] ] := by
  simp_rw [map_coeff_alphaSeq_eq]
  change [(normSeqRow 0).map Prod.fst, (normSeqRow 1).map Prod.fst, (normSeqRow 2).map Prod.fst,
    (normSeqRow 3).map Prod.fst, (normSeqRow 4).map Prod.fst, (normSeqRow 5).map Prod.fst,
    (normSeqRow 6).map Prod.fst, (normSeqRow 7).map Prod.fst, (normSeqRow 8).map Prod.fst,
    (normSeqRow 9).map Prod.fst, (normSeqRow 10).map Prod.fst] = _
  rw [normSeqRow_0, normSeqRow_1, normSeqRow_2, normSeqRow_3, normSeqRow_4, normSeqRow_5,
    normSeqRow_6, normSeqRow_7, normSeqRow_8, normSeqRow_9, normSeqRow_10]
  rfl

/-- Exact `11 × 13` table of coefficients `v_{n, k}` of `\beta_n(q) = \widehat{F}_1^{(n)}(q)`
for `0 ≤ n ≤ 10` and `0 ≤ k ≤ 12`. -/
theorem table_betaSeq_coeffs :
    (List.range 11).map (fun n ↦ (List.range 13).map (fun k ↦ (betaSeq ℤ n).coeff k)) =
      [ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 1, 1, 0, -1, -1, 2, 0, 0, 0, 0, 0, 0],
        [0, 1, 1, 0, 0, -2, 1, 1, 2, 2, -3, 0, 0],
        [0, 1, 1, 0, 0, -1, 0, 0, 3, 3, 1, -1, -1],
        [0, 1, 1, 0, 0, -1, 1, -1, 2, 4, 2, 2, 0],
        [0, 1, 1, 0, 0, -1, 1, 0, 1, 3, 3, 3, 3],
        [0, 1, 1, 0, 0, -1, 1, 0, 2, 2, 2, 4, 4],
        [0, 1, 1, 0, 0, -1, 1, 0, 2, 3, 1, 3, 5],
        [0, 1, 1, 0, 0, -1, 1, 0, 2, 3, 2, 2, 4] ] := by
  simp_rw [map_coeff_betaSeq_eq]
  change [(normSeqRow 0).map Prod.snd, (normSeqRow 1).map Prod.snd, (normSeqRow 2).map Prod.snd,
    (normSeqRow 3).map Prod.snd, (normSeqRow 4).map Prod.snd, (normSeqRow 5).map Prod.snd,
    (normSeqRow 6).map Prod.snd, (normSeqRow 7).map Prod.snd, (normSeqRow 8).map Prod.snd,
    (normSeqRow 9).map Prod.snd, (normSeqRow 10).map Prod.snd] = _
  rw [normSeqRow_0, normSeqRow_1, normSeqRow_2, normSeqRow_3, normSeqRow_4, normSeqRow_5,
    normSeqRow_6, normSeqRow_7, normSeqRow_8, normSeqRow_9, normSeqRow_10]
  rfl

/-- Explicit negative coefficient witness for `\alpha_n(q)`: the `q^6`-coefficient of
`\alpha_3(q)` is `-1`. -/
theorem coeff_alphaSeq_three_six : (alphaSeq ℤ 3).coeff 6 = -1 := by
  have h := congrArg Prod.fst (normSeqRow_getD 3 6 (by decide))
  rw [normSeqRow_3] at h
  exact h.symm

/-- Explicit negative coefficient witness for `\beta_n(q)`: the `q^3`-coefficient of
`\beta_2(q)` is `-1`. -/
theorem coeff_betaSeq_two_three : (betaSeq ℤ 2).coeff 3 = -1 := by
  have h := congrArg Prod.snd (normSeqRow_getD 2 3 (by decide))
  rw [normSeqRow_2] at h
  exact h.symm

/-- The normalized sequence `\alpha_n(q)` attains negative coefficients. -/
theorem exists_coeff_alphaSeq_neg : ∃ n k : ℕ, (alphaSeq ℤ n).coeff k < 0 :=
  ⟨3, 6, by rw [coeff_alphaSeq_three_six]; decide⟩

/-- The normalized sequence `\beta_n(q)` attains negative coefficients. -/
theorem exists_coeff_betaSeq_neg : ∃ n k : ℕ, (betaSeq ℤ n).coeff k < 0 :=
  ⟨2, 3, by rw [coeff_betaSeq_two_three]; decide⟩

/-! ### Tridiagonal Continuant Matrices and Determinantal Representations -/

/-- General `m × m` tridiagonal continuant matrix with diagonal `d 1, ..., d m`, superdiagonal `1`,
and subdiagonal `-c 2, ..., -c m`. -/
def tridiagContinuant {R : Type*} [Ring R] (d c : ℕ → R) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then d (i.1 + 1)
    else if i.1 + 1 = j.1 then 1
    else if i.1 = j.1 + 1 then -c (i.1 + 1)
    else 0

theorem tridiagContinuant_apply {R : Type*} [Ring R] (d c : ℕ → R) (m : ℕ) (i j : Fin m) :
    tridiagContinuant d c m i j =
      if i.1 = j.1 then d (i.1 + 1)
      else if i.1 + 1 = j.1 then 1
      else if i.1 = j.1 + 1 then -c (i.1 + 1)
      else 0 := by
  unfold tridiagContinuant; rfl

/-- The `0 × 0` tridiagonal continuant has determinant `1`. -/
theorem det_tridiagContinuant_zero {R : Type*} [CommRing R] (d c : ℕ → R) :
    (tridiagContinuant d c 0).det = 1 :=
  Matrix.det_fin_zero

/-- The `1 × 1` tridiagonal continuant has determinant `d 1`. -/
theorem det_tridiagContinuant_one {R : Type*} [CommRing R] (d c : ℕ → R) :
    (tridiagContinuant d c 1).det = d 1 := by
  rw [Matrix.det_fin_one, tridiagContinuant_apply]; simp

private theorem submatrix_last_last_tridiagContinuant {R : Type*} [Ring R] (d c : ℕ → R) (m : ℕ) :
    (tridiagContinuant d c (m + 2)).submatrix
        (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove =
      tridiagContinuant d c (m + 1) := by
  ext i j
  simp only [Matrix.submatrix_apply, Fin.succAbove_last, tridiagContinuant_apply, Fin.val_castSucc]

private theorem submatrix_last_pred_last_tridiagContinuant {R : Type*} [Ring R] (d c : ℕ → R)
    (m : ℕ) :
    ((tridiagContinuant d c (m + 2)).submatrix
          (Fin.last (m + 1)).succAbove ((Fin.last m).castSucc).succAbove).submatrix
        (Fin.last m).succAbove (Fin.last m).succAbove =
      tridiagContinuant d c m := by
  ext i j
  have hj_lt : (j.castSucc : Fin (m + 1)).castSucc < (Fin.last m).castSucc := j.2
  simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_of_castSucc_lt _ _ hj_lt,
    tridiagContinuant_apply, Fin.val_castSucc]

private theorem det_submatrix_last_pred_tridiagContinuant {R : Type*} [CommRing R] (d c : ℕ → R)
    (m : ℕ) :
    ((tridiagContinuant d c (m + 2)).submatrix
        (Fin.last (m + 1)).succAbove ((Fin.last m).castSucc).succAbove).det =
      (tridiagContinuant d c m).det := by
  set S := (tridiagContinuant d c (m + 2)).submatrix
      (Fin.last (m + 1)).succAbove ((Fin.last m).castSucc).succAbove
  rw [Matrix.det_succ_column S (Fin.last m)]
  have hcol_val : (((Fin.last m).castSucc).succAbove (Fin.last m) : ℕ) = m + 1 := by
    rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]; simp
  rw [Finset.sum_eq_single (Fin.last m)]
  · have hsign : (-1 : R) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 :=
      Even.neg_one_pow ⟨m, by simp⟩
    have hentry : S (Fin.last m) (Fin.last m) = 1 := by
      simp only [S, Matrix.submatrix_apply, Fin.succAbove_last, tridiagContinuant_apply,
        Fin.val_castSucc, Fin.val_last, hcol_val]
      simp
    rw [hsign, hentry, one_mul, one_mul, submatrix_last_pred_last_tridiagContinuant]
  · intro i _ hi
    have hi_lt : i.1 < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2) (fun h ↦ hi (Fin.ext h))
    have hentry : S i (Fin.last m) = 0 := by
      simp only [S, Matrix.submatrix_apply, Fin.succAbove_last, tridiagContinuant_apply,
        Fin.val_castSucc, hcol_val]
      split_ifs <;> first | rfl | omega
    rw [hentry, mul_zero, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Standard continuant determinant recurrence for general tridiagonal continuant matrices. -/
theorem det_tridiagContinuant_add_two {R : Type*} [CommRing R] (d c : ℕ → R) (m : ℕ) :
    (tridiagContinuant d c (m + 2)).det =
      d (m + 2) * (tridiagContinuant d c (m + 1)).det +
        c (m + 2) * (tridiagContinuant d c m).det := by
  set M := tridiagContinuant d c (m + 2)
  rw [Matrix.det_succ_row M (Fin.last (m + 1))]
  have hne : (Fin.last (m + 1) : Fin (m + 2)) ≠ (Fin.last m).castSucc := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv
  rw [Finset.sum_eq_add (Fin.last (m + 1)) ((Fin.last m).castSucc) hne]
  · have hsign1 : (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ)) = 1 :=
      Even.neg_one_pow ⟨m + 1, by simp⟩
    have hsign0 : (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + ((Fin.last m).castSucc : ℕ)) = -1 :=
      Odd.neg_one_pow ⟨m, by simp; omega⟩
    have hentry1 : M (Fin.last (m + 1)) (Fin.last (m + 1)) = d (m + 2) := by
      simp [M, tridiagContinuant_apply]
    have hentry0 : M (Fin.last (m + 1)) ((Fin.last m).castSucc) = -c (m + 2) := by
      simp only [M, tridiagContinuant_apply, Fin.val_last, Fin.val_castSucc]
      have h2 : m + 1 + 1 ≠ m := by omega
      simp [h2]
    rw [hsign1, hentry1, one_mul, submatrix_last_last_tridiagContinuant,
      hsign0, hentry0, neg_mul_neg, one_mul, det_submatrix_last_pred_tridiagContinuant]
  · intro j _ ⟨hj1, hj0⟩
    have hj_lt : j.1 < m := by
      have h1 : j.1 ≠ m + 1 := fun h ↦ hj1 (Fin.ext h)
      have h0 : j.1 ≠ m := fun h ↦ hj0 (Fin.ext h)
      omega
    have hentry : M (Fin.last (m + 1)) j = 0 := by
      simp only [M, tridiagContinuant_apply, Fin.val_last]
      split_ifs <;> first | rfl | omega
    rw [hentry, mul_zero, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- The `m × m` tridiagonal continuant matrix `C_m(q)` over `R⟦X⟧`. -/
noncomputable def continuantMatrixC (R : Type*) [CommRing R] (m : ℕ) :
    Matrix (Fin m) (Fin m) R⟦X⟧ :=
  tridiagContinuant (recurrenceD R) (recurrenceC R) m

/-- Polynomial version of the `m × m` tridiagonal continuant matrix `C_m(q)` over `R[X]`. -/
noncomputable def continuantMatrixCPoly (R : Type*) [CommRing R] (m : ℕ) :
    Matrix (Fin m) (Fin m) R[X] :=
  tridiagContinuant (recurrenceDPoly R) (recurrenceCPoly R) m

/-- Base convention `\det C_0(q) = 1`. -/
theorem det_continuantMatrixC_zero (R : Type*) [CommRing R] :
    (continuantMatrixC R 0).det = 1 :=
  det_tridiagContinuant_zero _ _

/-- Base value `\det C_1(q) = d_1(q) = 1`. -/
theorem det_continuantMatrixC_one (R : Type*) [CommRing R] :
    (continuantMatrixC R 1).det = 1 := by
  rw [continuantMatrixC, det_tridiagContinuant_one, recurrenceD_one]

/-- Continuant recurrence for `\det C_m(q)`. -/
theorem det_continuantMatrixC_add_two (R : Type*) [CommRing R] (m : ℕ) :
    (continuantMatrixC R (m + 2)).det =
      recurrenceD R (m + 2) * (continuantMatrixC R (m + 1)).det +
        recurrenceC R (m + 2) * (continuantMatrixC R m).det :=
  det_tridiagContinuant_add_two _ _ m

/-- Determinantal representation `\alpha_n(q) = \det C_n(q)` for all `n ≥ 0`. -/
theorem alphaSeq_eq_det_continuantMatrixC (R : Type*) [CommRing R] (n : ℕ) :
    alphaSeq R n = (continuantMatrixC R n).det := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [alphaSeq_zero, det_continuantMatrixC_zero]
    | 1 => rw [alphaSeq_one, det_continuantMatrixC_one]
    | m + 2 =>
      rw [alphaSeq_add_two, det_continuantMatrixC_add_two,
        ih (m + 1) (by omega), ih m (by omega)]

/-- Polynomial determinantal representation `\alpha_n(X) = \det C_n(X)` in `R[X]`. -/
theorem alphaPoly_eq_det_continuantMatrixCPoly (R : Type*) [CommRing R] (n : ℕ) :
    alphaPoly R n = (continuantMatrixCPoly R n).det := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [alphaPoly_zero, continuantMatrixCPoly, det_tridiagContinuant_zero]
    | 1 =>
      rw [alphaPoly_one, continuantMatrixCPoly, det_tridiagContinuant_one, recurrenceDPoly_one]
    | m + 2 =>
      rw [alphaPoly_add_two, continuantMatrixCPoly, det_tridiagContinuant_add_two,
        ih (m + 1) (by omega), ih m (by omega)]
      rfl

/-! ### Companion-Matrix Form and Fibonacci Specialization at `q = 1` -/

/-- The `2 × 2` companion matrix `[[d_k(q), c_k(q)], [1, 0]]` associated with the second-order
recurrence for `\alpha_n(q)`. -/
noncomputable def companionMatrix (R : Type*) [CommRing R] (k : ℕ) :
    Matrix (Fin 2) (Fin 2) R⟦X⟧ :=
  Matrix.of ![![recurrenceD R k, recurrenceC R k], ![1, 0]]

/-- Ordered left-product `\prod_{k=2}^{n} [[d_k(q), c_k(q)], [1, 0]]` of companion matrices,
with the empty product (`n ≤ 1`) equal to the identity matrix. -/
noncomputable def companionProd (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin 2) (Fin 2) R⟦X⟧ :=
  ((List.range (n - 1)).reverse.map (fun j ↦ companionMatrix R (j + 2))).prod

@[simp]
theorem companionProd_one (R : Type*) [CommRing R] : companionProd R 1 = 1 := by
  simp [companionProd]

theorem companionProd_add_two (R : Type*) [CommRing R] (n : ℕ) :
    companionProd R (n + 2) = companionMatrix R (n + 2) * companionProd R (n + 1) := by
  simp only [companionProd, Nat.add_sub_cancel]
  rw [show n + 2 - 1 = n + 1 by omega, List.range_succ, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.map_cons, List.prod_cons]

/-- One-step first-order companion-matrix recurrence for `(\alpha_n(q), \alpha_{n-1}(q))^T`. -/
theorem companionMatrix_mulVec_alphaSeq (R : Type*) [CommRing R] (n : ℕ) :
    companionMatrix R (n + 2) *ᵥ ![alphaSeq R (n + 1), alphaSeq R n] =
      ![alphaSeq R (n + 2), alphaSeq R (n + 1)] := by
  ext i
  fin_cases i
  · simp [companionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, alphaSeq_add_two]
  · simp [companionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Companion-matrix product identity expressing `(\alpha_n(q), \alpha_{n-1}(q))^T` from the
initial vector `(1, 1)^T` for all `n ≥ 1`. -/
theorem companionProd_mulVec_alphaSeq (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    companionProd R n *ᵥ ![1, 1] = ![alphaSeq R n, alphaSeq R (n - 1)] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 1 = m + 2 by omega, companionProd_add_two, ← Matrix.mulVec_mulVec]
    have hm : companionProd R (m + 1) *ᵥ ![1, 1] = ![alphaSeq R (m + 1), alphaSeq R m] := by
      simpa using ih
    rw [hm, companionMatrix_mulVec_alphaSeq]
    rfl

private theorem eval_one_normalizedPoly (R : Type*) [CommRing R] (n : ℕ) :
    (alphaPoly R n).eval 1 = (Nat.fib (n + 1) : R) ∧
      (betaPoly R n).eval 1 = (Nat.fib n : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · rw [alphaPoly_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, one_pow, one_mul, ih.1, ih.2, Nat.fib_add_two]
      push_cast; ring
    · rw [betaPoly_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, one_mul, sub_self, zero_mul, add_zero, ih.1]

/-- Specialization at `q = 1`: `\alpha_n(1) = F_{n+1}` for all `n ≥ 0`. -/
theorem eval_one_alphaPoly (R : Type*) [CommRing R] (n : ℕ) :
    (alphaPoly R n).eval 1 = (Nat.fib (n + 1) : R) :=
  (eval_one_normalizedPoly R n).1

/-- Specialization at `q = 1`: `\beta_n(1) = F_n` for all `n ≥ 0`. -/
theorem eval_one_betaPoly (R : Type*) [CommRing R] (n : ℕ) :
    (betaPoly R n).eval 1 = (Nat.fib n : R) :=
  (eval_one_normalizedPoly R n).2

/-! ### Determinantal Representation of `\beta_n(q)` and Minor Identification -/

/-- The shifted `m × m` tridiagonal continuant matrix `D_m(q)` with diagonal `d_2, ..., d_{m+1}`,
superdiagonal `1`, and subdiagonal `-c_3, ..., -c_{m+1}`. -/
noncomputable def continuantMatrixD (R : Type*) [CommRing R] (m : ℕ) :
    Matrix (Fin m) (Fin m) R⟦X⟧ :=
  tridiagContinuant (fun k ↦ recurrenceD R (k + 1)) (fun k ↦ recurrenceC R (k + 1)) m

/-- Base convention `\det D_0(q) = 1`. -/
theorem det_continuantMatrixD_zero (R : Type*) [CommRing R] :
    (continuantMatrixD R 0).det = 1 :=
  det_tridiagContinuant_zero _ _

/-- Base value `\det D_1(q) = d_2(q)`. -/
theorem det_continuantMatrixD_one (R : Type*) [CommRing R] :
    (continuantMatrixD R 1).det = recurrenceD R 2 :=
  det_tridiagContinuant_one _ _

/-- Shifted continuant recurrence for `\det D_m(q)`. -/
theorem det_continuantMatrixD_add_two (R : Type*) [CommRing R] (m : ℕ) :
    (continuantMatrixD R (m + 2)).det =
      recurrenceD R (m + 3) * (continuantMatrixD R (m + 1)).det +
        recurrenceC R (m + 3) * (continuantMatrixD R m).det :=
  det_tridiagContinuant_add_two _ _ m

/-- Shifted determinantal formula `\beta_{m+1}(q) = q \det D_m(q)` for all `m ≥ 0`. -/
theorem betaSeq_succ_eq_X_mul_det_continuantMatrixD (R : Type*) [CommRing R] (m : ℕ) :
    betaSeq R (m + 1) = X * (continuantMatrixD R m).det := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 =>
      rw [betaSeq_add_two R 0, betaSeq_one, betaSeq_zero, mul_zero, add_zero,
        det_continuantMatrixD_one, mul_comm]
    | k + 2 =>
      rw [betaSeq_add_two R (k + 1), det_continuantMatrixD_add_two,
        ih (k + 1) (by omega), ih k (by omega)]
      ring

/-- Determinantal representation `\beta_n(q) = q \det D_{n-1}(q)` for all `n ≥ 1`. -/
theorem betaSeq_eq_X_mul_det_continuantMatrixD (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    betaSeq R n = X * (continuantMatrixD R (n - 1)).det := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using betaSeq_succ_eq_X_mul_det_continuantMatrixD R m

/-- Division-free difference-of-determinants identity
`q^{n+1} \beta_n(q) = \det C_{n+1}(q) - \det C_n(q)` for all `n ≥ 0`. -/
theorem X_pow_mul_betaSeq_eq_det_continuantMatrixC_sub (R : Type*) [CommRing R] (n : ℕ) :
    X ^ (n + 1) * betaSeq R n =
      (continuantMatrixC R (n + 1)).det - (continuantMatrixC R n).det := by
  rw [X_pow_mul_betaSeq, alphaSeq_eq_det_continuantMatrixC, alphaSeq_eq_det_continuantMatrixC]

/-- Coefficient-shift form of `\beta_n(q) = (\det C_{n+1}(q) - \det C_n(q)) / q^{n+1}` over any
commutative ring. -/
theorem coeff_betaSeq_eq_sub_coeff_det_continuantMatrixC (R : Type*) [CommRing R] (n k : ℕ) :
    (betaSeq R n).coeff k =
      (continuantMatrixC R (n + 1)).det.coeff (k + n + 1) -
        (continuantMatrixC R n).det.coeff (k + n + 1) := by
  rw [coeff_betaSeq_eq_sub_coeff_alphaSeq, alphaSeq_eq_det_continuantMatrixC,
    alphaSeq_eq_det_continuantMatrixC]

/-- Field evaluation form of the difference-of-determinants identity
`\beta_n(q) = (\det C_{n+1}(q) - \det C_n(q)) / q^{n+1}` for all `q ≠ 0` and `n ≥ 0`. -/
theorem eval_betaPoly_eq_det_continuantMatrixCPoly_sub_div {K : Type*} [Field K] {q : K}
    (hq : q ≠ 0) (n : ℕ) :
    (betaPoly K n).eval q =
      ((continuantMatrixCPoly K (n + 1)).det.eval q -
          (continuantMatrixCPoly K n).det.eval q) / q ^ (n + 1) := by
  rw [eval_betaPoly_eq_div hq, alphaPoly_eq_det_continuantMatrixCPoly,
    alphaPoly_eq_det_continuantMatrixCPoly]

/-- Principal minor identification: `D_m(q)` is the principal submatrix obtained from `C_{m+1}(q)`
by deleting its first row and first column. -/
theorem continuantMatrixD_eq_submatrix_continuantMatrixC (R : Type*) [CommRing R] (m : ℕ) :
    continuantMatrixD R m = (continuantMatrixC R (m + 1)).submatrix Fin.succ Fin.succ := by
  ext i j
  simp only [continuantMatrixD, continuantMatrixC, Matrix.submatrix_apply,
    tridiagContinuant_apply, Fin.val_succ, Nat.add_right_cancel_iff]

/-- Principal `(1, 1)`-minor representation `\beta_{m+1}(q) = q \det C_{m+1}^{(1, 1)}(q)`, where
`C_{m+1}^{(1, 1)}(q)` is obtained from `C_{m+1}(q)` by deleting its first row and first column. -/
theorem betaSeq_succ_eq_X_mul_det_submatrix_continuantMatrixC (R : Type*) [CommRing R] (m : ℕ) :
    betaSeq R (m + 1) = X * ((continuantMatrixC R (m + 1)).submatrix Fin.succ Fin.succ).det := by
  rw [betaSeq_succ_eq_X_mul_det_continuantMatrixD,
    continuantMatrixD_eq_submatrix_continuantMatrixC]

/-- Principal `(1, 1)`-minor representation `\beta_n(q) = q \det C_n^{(1, 1)}(q)` for all `n ≥ 1`,
where `C_n^{(1, 1)}(q)` is obtained from `C_n(q)` by deleting its first row and first column. -/
theorem betaSeq_eq_X_mul_det_submatrix_continuantMatrixC (R : Type*) [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) :
    betaSeq R n =
      X * ((continuantMatrixC R n).submatrix
        (Fin.cast (Nat.sub_add_cancel hn) ∘ Fin.succ)
        (Fin.cast (Nat.sub_add_cancel hn) ∘ Fin.succ)).det := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using betaSeq_succ_eq_X_mul_det_submatrix_continuantMatrixC R m

/-- Counterexample at `n = 1` showing that `\beta_n(q)` is not `q` times the `(1, 1)`-minor of
`C_{n+1}(q)`: `\beta_1(q) = q` has `q^2`-coefficient `0`, whereas `q` times the `(1, 1)`-minor of
`C_2(q)` equals `\beta_2(q) = q(1 + q - q^2)`, whose `q^2`-coefficient is `1`. -/
theorem betaSeq_one_ne_X_mul_det_submatrix_continuantMatrixC_two :
    betaSeq ℤ 1 ≠ X * ((continuantMatrixC ℤ 2).submatrix Fin.succ Fin.succ).det := by
  intro h
  rw [← betaSeq_succ_eq_X_mul_det_submatrix_continuantMatrixC ℤ 1] at h
  have h1 : (betaSeq ℤ 1).coeff 2 = 0 := by
    have h' := congrArg Prod.snd (normSeqRow_getD 1 2 (by decide))
    rw [normSeqRow_1] at h'
    exact h'.symm
  have h2 : (betaSeq ℤ 2).coeff 2 = 1 := by
    have h' := congrArg Prod.snd (normSeqRow_getD 2 2 (by decide))
    rw [normSeqRow_2] at h'
    exact h'.symm
  have hc := congrArg (fun f : ℤ⟦X⟧ ↦ f.coeff 2) h
  rw [h1, h2] at hc
  exact absurd hc (by decide)

end Papers.arxiv_2511_16580
