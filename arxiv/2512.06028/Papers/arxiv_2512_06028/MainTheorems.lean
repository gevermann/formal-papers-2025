module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamyar Sepehri Pirayvatloo, Kazem Haghnejad
   Azar, "The Relationship Between Euler Numbers and Bernoulli Numbers with Ordered Partitions",
   arXiv:2512.06028 (v1), https://arxiv.org/abs/2512.06028. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_2512_06028.CompositionsAndLemmas
public import Papers.arxiv_2512_06028.Defs

import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.RingTheory.PowerSeries.Exp

/-! # Main Theorems, Determinant Representations, and Errata Verification

This module establishes the main identities of `arXiv:2512.06028v1` connecting the
ordered-partition sequences `K_b(n)` and `K_e(n)` to Bernoulli and Euler numbers, the logarithmic
Gamma expansion coefficients `a_n`, the low-order table for `K_b(1..6)`, the Hessenberg
determinant representations of `K_e(n)` and `K_b(n)`, and concrete counterexamples verifying
the source discrepancies recorded in `README.md#formalization-notes`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_06028

/-! ### Private power series reciprocity and Bernoulli/Euler identities -/

private theorem even_coeff_rec_of_mul_eq_one (P Q : PowerSeries ℚ)
    (hPQ : P * Q = 1) (hP0 : PowerSeries.coeff 0 P = 1)
    (hPodd : ∀ k : ℕ, PowerSeries.coeff (2 * k + 1) P = 0) (n : ℕ) :
    PowerSeries.coeff (2 * (n + 1)) Q =
      -∑ n' ∈ Finset.range (n + 1),
        PowerSeries.coeff (2 * (n + 1 - n')) P * PowerSeries.coeff (2 * n') Q := by
  have h0 : PowerSeries.coeff (2 * (n + 1)) (P * Q) = 0 := by
    rw [hPQ, PowerSeries.coeff_one]
    simp
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a P * PowerSeries.coeff b Q) (2 * (n + 1))] at h0
  have hsplit :
      (∑ k ∈ Finset.range (2 * (n + 1) + 1),
        PowerSeries.coeff k P * PowerSeries.coeff (2 * (n + 1) - k) Q) =
      ∑ m ∈ Finset.range (n + 2),
        PowerSeries.coeff (2 * m) P * PowerSeries.coeff (2 * (n + 1 - m)) Q := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * (n + 1) + 1)) Even]
    have hodd_sum :
        (∑ k ∈ (Finset.range (2 * (n + 1) + 1)).filter (fun k ↦ ¬ Even k),
          PowerSeries.coeff k P * PowerSeries.coeff (2 * (n + 1) - k) Q) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_filter, Nat.not_even_iff_odd] at hk
      obtain ⟨r, rfl⟩ := hk.2
      rw [hPodd r, zero_mul]
    rw [hodd_sum, add_zero]
    refine Finset.sum_nbij' (fun k ↦ k / 2) (fun m ↦ 2 * m) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_range]
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, even_two_mul m⟩
    · intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨r, hr⟩ := hk.2
      omega
    · intro m _
      omega
    · intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨r, hr⟩ := hk.2
      have hk2 : 2 * (k / 2) = k := by omega
      have hsub : 2 * (n + 1) - k = 2 * (n + 1 - k / 2) := by omega
      rw [hk2, hsub]
  rw [hsplit, Finset.sum_range_succ', mul_zero, hP0, one_mul, Nat.sub_zero] at h0
  have hrefl :
      (∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff (2 * (m + 1)) P * PowerSeries.coeff (2 * (n + 1 - (m + 1))) Q) =
      ∑ n' ∈ Finset.range (n + 1),
        PowerSeries.coeff (2 * (n + 1 - n')) P * PowerSeries.coeff (2 * n') Q := by
    rw [← Finset.sum_range_reflect
      (fun m ↦ PowerSeries.coeff (2 * (m + 1)) P * PowerSeries.coeff (2 * (n + 1 - (m + 1))) Q)
      (n + 1)]
    refine Finset.sum_congr rfl fun n' hn' ↦ ?_
    rw [Finset.mem_range] at hn'
    have h1 : 2 * (n + 1 - 1 - n' + 1) = 2 * (n + 1 - n') := by omega
    have h2 : 2 * (n + 1 - (n + 1 - 1 - n' + 1)) = 2 * n' := by omega
    rw [h1, h2]
  rw [hrefl] at h0
  linear_combination h0

private def evenSinhDivXSeries : PowerSeries ℚ :=
  PowerSeries.mk fun m ↦ if Even m then (1 : ℚ) / ((m + 1).factorial : ℚ) else 0

private noncomputable def scaledBernoulliSeries : PowerSeries ℚ :=
  2 • bernoulliPowerSeries ℚ - PowerSeries.rescale 2 (bernoulliPowerSeries ℚ)

private theorem two_mul_X_mul_evenSinhDivXSeries :
    PowerSeries.C 2 * PowerSeries.X * evenSinhDivXSeries =
      PowerSeries.exp ℚ - PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by
  ext m
  cases m with
  | zero =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero,
      map_sub, PowerSeries.evalNegHom, PowerSeries.coeff_rescale]
    simp
  | succ m =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, evenSinhDivXSeries,
      PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_exp, PowerSeries.evalNegHom,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, one_div]
    split_ifs with he
    · have hodd : Odd (m + 1) := he.add_one
      rw [hodd.neg_one_pow]
      ring
    · rw [Nat.not_even_iff_odd] at he
      have heven : Even (m + 1) := he.add_one
      rw [heven.neg_one_pow]
      ring

private theorem scaledBernoulliSeries_mul_evenSinhDivXSeries :
    scaledBernoulliSeries * evenSinhDivXSeries = 1 := by
  have h1 : bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1) = PowerSeries.X :=
    bernoulliPowerSeries_mul_exp_sub_one ℚ
  have h2 :
      PowerSeries.rescale 2 (bernoulliPowerSeries ℚ) *
        (PowerSeries.rescale 2 (PowerSeries.exp ℚ) - 1) = PowerSeries.C 2 * PowerSeries.X := by
    have hr := congrArg (PowerSeries.rescale (2 : ℚ)) h1
    simpa [map_mul, map_sub, map_one, PowerSeries.rescale_X] using hr
  have hexp2 : PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) = (PowerSeries.exp ℚ) ^ 2 := by
    simpa using (PowerSeries.exp_pow_eq_rescale_exp (A := ℚ) 2).symm
  have h3 :
      scaledBernoulliSeries * (PowerSeries.rescale 2 (PowerSeries.exp ℚ) - 1) =
        PowerSeries.C 2 * PowerSeries.X * PowerSeries.exp ℚ := by
    rw [scaledBernoulliSeries, sub_mul, two_smul, add_mul, hexp2]
    have hsq :
        bernoulliPowerSeries ℚ * ((PowerSeries.exp ℚ) ^ 2 - 1) =
          PowerSeries.X * (PowerSeries.exp ℚ + 1) := by
      calc
        bernoulliPowerSeries ℚ * ((PowerSeries.exp ℚ) ^ 2 - 1)
          = (bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1)) * (PowerSeries.exp ℚ + 1) := by
            ring
        _ = PowerSeries.X * (PowerSeries.exp ℚ + 1) := by rw [h1]
    have hC2 : PowerSeries.C (2 : ℚ) = 2 := map_ofNat PowerSeries.C 2
    rw [hsq, ← hexp2, h2, hC2]
    ring
  have h4 :
      PowerSeries.C 2 * PowerSeries.X * evenSinhDivXSeries * PowerSeries.exp ℚ =
        PowerSeries.rescale 2 (PowerSeries.exp ℚ) - 1 := by
    rw [two_mul_X_mul_evenSinhDivXSeries, sub_mul, ← sq, hexp2, mul_comm (PowerSeries.evalNegHom _),
      PowerSeries.exp_mul_exp_neg_eq_one]
  have hprod :
      (scaledBernoulliSeries * evenSinhDivXSeries - 1) *
        (PowerSeries.C 2 * PowerSeries.X * PowerSeries.exp ℚ) = 0 := by
    calc
      (scaledBernoulliSeries * evenSinhDivXSeries - 1) *
          (PowerSeries.C 2 * PowerSeries.X * PowerSeries.exp ℚ)
        = scaledBernoulliSeries *
            (PowerSeries.C 2 * PowerSeries.X * evenSinhDivXSeries * PowerSeries.exp ℚ) -
            PowerSeries.C 2 * PowerSeries.X * PowerSeries.exp ℚ := by ring
      _ = scaledBernoulliSeries * (PowerSeries.rescale 2 (PowerSeries.exp ℚ) - 1) -
            PowerSeries.C 2 * PowerSeries.X * PowerSeries.exp ℚ := by rw [h4]
      _ = 0 := sub_eq_zero.mpr h3
  have hexp_cancel :
      (scaledBernoulliSeries * evenSinhDivXSeries - 1) * (PowerSeries.C 2 * PowerSeries.X) = 0 := by
    calc
      (scaledBernoulliSeries * evenSinhDivXSeries - 1) * (PowerSeries.C 2 * PowerSeries.X)
        = ((scaledBernoulliSeries * evenSinhDivXSeries - 1) *
            (PowerSeries.C 2 * PowerSeries.X * PowerSeries.exp ℚ)) *
            PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by
          rw [mul_assoc _ _ (PowerSeries.evalNegHom _), mul_assoc (PowerSeries.C 2 * PowerSeries.X),
            PowerSeries.exp_mul_exp_neg_eq_one, mul_one]
      _ = 0 := by rw [hprod, zero_mul]
  rw [← sub_eq_zero]
  ext m
  have hm := congrArg (PowerSeries.coeff (m + 1)) hexp_cancel
  rw [← mul_assoc, mul_comm _ (PowerSeries.C 2), mul_assoc, PowerSeries.coeff_C_mul,
    mul_comm _ PowerSeries.X, PowerSeries.coeff_succ_X_mul, map_zero] at hm
  rw [map_zero]
  exact (mul_eq_zero.mp hm).resolve_left two_ne_zero

private theorem coeff_two_mul_scaledBernoulliSeries (n : ℕ) :
    PowerSeries.coeff (2 * n) scaledBernoulliSeries =
      -(((2 : ℚ) ^ (2 * n) - 2) / ((2 * n).factorial : ℚ)) * bernoulli (2 * n) := by
  rw [scaledBernoulliSeries, map_sub, map_nsmul, PowerSeries.coeff_rescale, bernoulliPowerSeries,
    PowerSeries.coeff_mk]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Relation between `K_b(n)` and even Bernoulli numbers `B_{2n}` (Eqs. 11 and 33). -/
theorem bernoulliAuxCoeff_eq_bernoulli_mul (n : ℕ) :
    bernoulliAuxCoeff n =
      -(((2 : ℚ) ^ (2 * n) - 2) / ((2 * n).factorial : ℚ)) * bernoulli (2 * n) := by
  rw [← coeff_two_mul_scaledBernoulliSeries, bernoulliAuxCoeff_eq_bernoulliAuxCoeffRec]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [bernoulliAuxCoeffRec_zero, ← mul_zero 2, coeff_two_mul_scaledBernoulliSeries]
      norm_num
    | succ n =>
      rw [bernoulliAuxCoeffRec_succ,
        even_coeff_rec_of_mul_eq_one evenSinhDivXSeries scaledBernoulliSeries
          (by rw [mul_comm, scaledBernoulliSeries_mul_evenSinhDivXSeries])
          (by simp [evenSinhDivXSeries])
          (fun k ↦ by
            rw [evenSinhDivXSeries, PowerSeries.coeff_mk]
            exact ite_eq_right_iff.mpr fun h ↦ False.elim (Nat.not_even_two_mul_add_one k h))]
      congr 1
      refine Finset.sum_congr rfl fun n' hn' ↦ ?_
      rw [Finset.mem_range] at hn'
      rw [evenSinhDivXSeries, PowerSeries.coeff_mk,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (even_two_mul _)), ih n' (by omega),
        one_div_mul_eq_div]

/-- Explicit expression for `B_{2n}` in terms of `K_b(n)` (Eqs. 11 and 33). -/
theorem bernoulli_two_mul_eq (n : ℕ) :
    bernoulli (2 * n) =
      -(((2 * n).factorial : ℚ) / ((2 : ℚ) ^ (2 * n) - 2)) * bernoulliAuxCoeff n := by
  rw [bernoulliAuxCoeff_eq_bernoulli_mul]
  have hfac : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow : (2 : ℚ) ^ (2 * n) - 2 ≠ 0 := by
    cases n with
    | zero => norm_num
    | succ n =>
      have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ (2 * (n + 1)) := by
        have hnat : 4 ≤ 2 ^ (2 * (n + 1)) := by
          calc
            4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (2 * (n + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast hnat
      linarith
  field_simp [hfac, hpow]

/-! ### Logarithmic Gamma expansion coefficients `a_n` (Eqs. 31–32) -/

/-- Expression for `a_n` in terms of `B_{2n}` (Eq. 31). -/
theorem gammaExpansionCoeff_eq_bernoulli {n : ℕ} (hn : 0 < n) :
    gammaExpansionCoeff n =
      (bernoulli (2 * n) / (2 * n : ℚ)) * (1 - 1 / (2 : ℚ) ^ (2 * n - 1)) := by
  rw [gammaExpansionCoeff_eq_bernoulliAuxCoeff hn, bernoulliAuxCoeff_eq_bernoulli_mul]
  have hfac :
      ((2 * n).factorial : ℚ) = (2 * n : ℚ) * ((2 * n - 1).factorial : ℚ) := by
    have hnat : (2 * n).factorial = (2 * n) * (2 * n - 1).factorial := by
      have heq : 2 * n = (2 * n - 1) + 1 := by omega
      conv_lhs => rw [heq, Nat.factorial_succ, ← heq]
    exact_mod_cast hnat
  have hpow : (2 : ℚ) ^ (2 * n) = 2 * (2 : ℚ) ^ (2 * n - 1) := by
    have heq : 2 * n = (2 * n - 1) + 1 := by omega
    conv_lhs => rw [heq, pow_succ']
  have hne1 : ((2 * n - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : (2 * n : ℚ) ≠ 0 := by positivity
  have hne3 : (2 : ℚ) ^ (2 * n - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [hfac, hpow]
  field_simp [hne1, hne2, hne3]

/-- Exact table of `K_b(1)` through `K_b(6)`. -/
theorem bernoulliAuxCoeff_table :
    bernoulliAuxCoeff 1 = -1 / 6 ∧
    bernoulliAuxCoeff 2 = 7 / 360 ∧
    bernoulliAuxCoeff 3 = -31 / 15120 ∧
    bernoulliAuxCoeff 4 = 127 / 604800 ∧
    bernoulliAuxCoeff 5 = -73 / 3421440 ∧
    bernoulliAuxCoeff 6 = 1414477 / 653837184000 := by
  simp only [bernoulliAuxCoeff_eq_bernoulliAuxCoeffRec]
  have h0 : bernoulliAuxCoeffRec 0 = 1 := bernoulliAuxCoeffRec_zero
  have h1 : bernoulliAuxCoeffRec 1 = -1 / 6 := by
    rw [bernoulliAuxCoeffRec_succ]
    norm_num [Finset.sum_range_succ, Nat.factorial, h0]
  have h2 : bernoulliAuxCoeffRec 2 = 7 / 360 := by
    rw [bernoulliAuxCoeffRec_succ]
    norm_num [Finset.sum_range_succ, Nat.factorial, h0, h1]
  have h3 : bernoulliAuxCoeffRec 3 = -31 / 15120 := by
    rw [bernoulliAuxCoeffRec_succ]
    norm_num [Finset.sum_range_succ, Nat.factorial, h0, h1, h2]
  have h4 : bernoulliAuxCoeffRec 4 = 127 / 604800 := by
    rw [bernoulliAuxCoeffRec_succ]
    norm_num [Finset.sum_range_succ, Nat.factorial, h0, h1, h2, h3]
  have h5 : bernoulliAuxCoeffRec 5 = -73 / 3421440 := by
    rw [bernoulliAuxCoeffRec_succ]
    norm_num [Finset.sum_range_succ, Nat.factorial, h0, h1, h2, h3, h4]
  have h6 : bernoulliAuxCoeffRec 6 = 1414477 / 653837184000 := by
    rw [bernoulliAuxCoeffRec_succ]
    norm_num [Finset.sum_range_succ, Nat.factorial, h0, h1, h2, h3, h4, h5]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ### Hessenberg determinant representations (Eq. 34) -/

private def hessenbergMatrix (a : ℕ → ℚ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of fun i j : Fin (n + 1) ↦
    if j.val = n then
      if i.val = 0 then 1 else 0
    else if i.val < j.val then 0
    else if i.val = j.val then 1
    else a (i.val - j.val)

private def hessenbergSubmatrix (a : ℕ → ℚ) (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j : Fin n ↦
    if i.val + 1 < j.val then 0
    else if i.val + 1 = j.val then 1
    else a (i.val + 1 - j.val)

private theorem val_succAbove_of_lt {n : ℕ} (j : Fin (n + 1)) (i : Fin n) (h : i.val < j.val) :
    (j.succAbove i).val = i.val := by
  rw [Fin.succAbove_of_castSucc_lt j i (Fin.mk_lt_mk.mpr h), Fin.val_castSucc]

private theorem val_succAbove_of_ge {n : ℕ} (j : Fin (n + 1)) (i : Fin n) (h : j.val ≤ i.val) :
    (j.succAbove i).val = i.val + 1 := by
  rw [Fin.succAbove_of_le_castSucc j i (Fin.le_iff_val_le_val.mpr h), Fin.val_succ]

private theorem hessenbergMatrix_submatrix_eq (a : ℕ → ℚ) (n : ℕ) :
    (hessenbergMatrix a (n + 1)).submatrix (Fin.succAbove 0) (Fin.succAbove (Fin.last (n + 1))) =
      hessenbergSubmatrix a (n + 1) := by
  ext i j
  simp only [Matrix.submatrix_apply, hessenbergMatrix, hessenbergSubmatrix, Matrix.of_apply,
    Fin.succAbove_zero, Fin.val_succ, Fin.succAbove_last, Fin.val_castSucc]
  have hj : j.val ≠ n + 1 := Nat.ne_of_lt j.2
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hj h)]

private theorem det_hessenbergMatrix_eq_submatrix (a : ℕ → ℚ) (m : ℕ) :
    (hessenbergMatrix a m).det = (-1 : ℚ) ^ m * (hessenbergSubmatrix a m).det := by
  cases m with
  | zero =>
    rw [Matrix.det_fin_one, Matrix.det_fin_zero]
    simp [hessenbergMatrix]
  | succ n =>
    rw [Matrix.det_succ_column (hessenbergMatrix a (n + 1)) (Fin.last (n + 1)),
      Fin.sum_univ_succ]
    have hrest :
        (∑ i : Fin (n + 1),
          (-1 : ℚ) ^ ((Fin.succ i).val + (Fin.last (n + 1)).val) *
            hessenbergMatrix a (n + 1) (Fin.succ i) (Fin.last (n + 1)) *
            ((hessenbergMatrix a (n + 1)).submatrix (Fin.succAbove (Fin.succ i))
              (Fin.succAbove (Fin.last (n + 1)))).det) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [hessenbergMatrix]
    rw [hrest, add_zero, hessenbergMatrix_submatrix_eq]
    simp [hessenbergMatrix]

private theorem det_hessenbergSubmatrix_minor (a : ℕ → ℚ) (n : ℕ) (j : Fin (n + 1)) :
    ((hessenbergSubmatrix a (n + 1)).submatrix (Fin.succAbove (Fin.last n))
      (Fin.succAbove j)).det =
      (-1 : ℚ) ^ j.val * (hessenbergMatrix a j.val).det := by
  have hjle : j.val ≤ n := Nat.le_of_lt_succ j.2
  let e : Fin j.val ⊕ Fin (n - j.val) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : j.val + (n - j.val) = n))
  let M := (hessenbergSubmatrix a (n + 1)).submatrix (Fin.succAbove (Fin.last n)) (Fin.succAbove j)
  let C : Matrix (Fin (n - j.val)) (Fin j.val) ℚ :=
    Matrix.of fun r c ↦ M (e (Sum.inr r)) (e (Sum.inl c))
  let D : Matrix (Fin (n - j.val)) (Fin (n - j.val)) ℚ :=
    Matrix.of fun r c ↦ M (e (Sum.inr r)) (e (Sum.inr c))
  have hblock :
      M.reindex e.symm e.symm = Matrix.fromBlocks (hessenbergSubmatrix a j.val) 0 C D := by
    ext r c
    rcases r with r | r <;> rcases c with c | c
    · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₁, M, e, Equiv.trans_apply, finSumFinEquiv_apply_left,
        finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.succAbove_last, Fin.val_castSucc,
        hessenbergSubmatrix, Matrix.of_apply]
      rw [val_succAbove_of_lt j _ (by simp [c.2])]
      simp
    · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, M, e, Equiv.trans_apply,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
        Fin.val_castAdd, Fin.succAbove_last, Fin.val_castSucc, hessenbergSubmatrix,
        Matrix.of_apply]
      rw [val_succAbove_of_ge j _ (by simp)]
      simp only [Fin.val_cast, Fin.val_natAdd]
      have hlt : r.val + 1 < j.val + c.val + 1 := by omega
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)
    · simp [C]
    · simp [D]
  have hD_tri : D.IsLowerTriangular := by
    intro r c hrc
    simp only [D, M, e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
      Matrix.submatrix_apply, Fin.succAbove_last, Fin.val_castSucc, Fin.val_cast,
      hessenbergSubmatrix, Matrix.of_apply]
    rw [val_succAbove_of_ge j _ (by simp)]
    simp only [Fin.val_cast, Fin.val_natAdd]
    have hrc' : r.val < c.val := hrc
    have hlt : j.val + r.val + 1 < j.val + c.val + 1 := by omega
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)
  have hD_det : D.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular D hD_tri]
    apply Finset.prod_eq_one
    intro r _
    simp only [D, M, e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
      Matrix.submatrix_apply, Fin.succAbove_last, Fin.val_castSucc, Fin.val_cast,
      hessenbergSubmatrix, Matrix.of_apply]
    rw [val_succAbove_of_ge j _ (by simp)]
    simp only [Fin.val_cast, Fin.val_natAdd]
    have hnotlt : ¬ (j.val + r.val + 1 < j.val + r.val + 1) := lt_irrefl _
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnotlt h)]
    simp
  have hM_det : M.det = (hessenbergSubmatrix a j.val).det := by
    rw [← Matrix.det_reindex_self e.symm M, hblock, Matrix.det_fromBlocks_zero₁₂, hD_det, mul_one]
  rw [hM_det, det_hessenbergMatrix_eq_submatrix, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

private theorem det_hessenbergMatrix_succ (a : ℕ → ℚ) (n : ℕ) :
    (hessenbergMatrix a (n + 1)).det =
      -∑ n' ∈ Finset.range (n + 1), (hessenbergMatrix a n').det * a (n + 1 - n') := by
  rw [det_hessenbergMatrix_eq_submatrix,
    Matrix.det_succ_row (hessenbergSubmatrix a (n + 1)) (Fin.last n)]
  have hsum_fin :
      (∑ j : Fin (n + 1),
        (-1 : ℚ) ^ ((Fin.last n).val + j.val) *
          hessenbergSubmatrix a (n + 1) (Fin.last n) j *
          ((hessenbergSubmatrix a (n + 1)).submatrix (Fin.succAbove (Fin.last n))
            (Fin.succAbove j)).det) =
      ∑ j : Fin (n + 1),
        (-1 : ℚ) ^ n * ((hessenbergMatrix a j.val).det * a (n + 1 - j.val)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [det_hessenbergSubmatrix_minor]
    simp only [hessenbergSubmatrix, Matrix.of_apply, Fin.val_last]
    have hj : j.val < n + 1 := j.2
    have hnotlt : ¬ (n + 1 < j.val) := by omega
    have hnoteq : n + 1 ≠ j.val := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnotlt h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hnoteq h)]
    have hsign : (-1 : ℚ) ^ (n + j.val) * (-1 : ℚ) ^ j.val = (-1 : ℚ) ^ n := by
      rw [← pow_add]
      have hexp : n + j.val + j.val = n + 2 * j.val := by omega
      rw [hexp, pow_add, pow_mul]
      norm_num
    calc
      (-1 : ℚ) ^ (n + j.val) * a (n + 1 - j.val) *
          ((-1 : ℚ) ^ j.val * (hessenbergMatrix a j.val).det)
        = ((-1 : ℚ) ^ (n + j.val) * (-1 : ℚ) ^ j.val) *
            ((hessenbergMatrix a j.val).det * a (n + 1 - j.val)) := by ring
      _ = (-1 : ℚ) ^ n * ((hessenbergMatrix a j.val).det * a (n + 1 - j.val)) := by rw [hsign]
  rw [hsum_fin,
    Fin.sum_univ_eq_sum_range
      (fun k ↦ (-1 : ℚ) ^ n * ((hessenbergMatrix a k).det * a (n + 1 - k))) (n + 1),
    ← Finset.mul_sum, ← mul_assoc, ← pow_add]
  have hexp : n + 1 + n = 2 * n + 1 := by omega
  rw [hexp, pow_succ, pow_mul]
  norm_num

/-- Determinant representation of `K_e(n)` (Eq. 34). -/
theorem det_eulerDetMatrix_eq (n : ℕ) :
    (eulerDetMatrix n).det = eulerAuxCoeff n := by
  have heq :
      ∀ m : ℕ, eulerDetMatrix m = hessenbergMatrix (fun k ↦ 1 / ((2 * k).factorial : ℚ)) m := by
    intro m
    ext i j
    rw [eulerDetMatrix_apply, hessenbergMatrix, Matrix.of_apply]
  rw [heq, eulerAuxCoeff_eq_eulerAuxCoeffRec]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [Matrix.det_fin_one, eulerAuxCoeffRec_zero]
      simp [hessenbergMatrix]
    | succ n =>
      rw [det_hessenbergMatrix_succ, eulerAuxCoeffRec_succ]
      congr 1
      refine Finset.sum_congr rfl fun n' hn' ↦ ?_
      rw [Finset.mem_range] at hn'
      rw [ih n' (by omega), mul_one_div]

/-- Determinant representation of `K_b(n)`. -/
theorem det_bernoulliDetMatrix_eq (n : ℕ) :
    (bernoulliDetMatrix n).det = bernoulliAuxCoeff n := by
  have heq :
      ∀ m : ℕ,
        bernoulliDetMatrix m = hessenbergMatrix (fun k ↦ 1 / ((2 * k + 1).factorial : ℚ)) m := by
    intro m
    ext i j
    rw [bernoulliDetMatrix_apply, hessenbergMatrix, Matrix.of_apply]
  rw [heq, bernoulliAuxCoeff_eq_bernoulliAuxCoeffRec]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [Matrix.det_fin_one, bernoulliAuxCoeffRec_zero]
      simp [hessenbergMatrix]
    | succ n =>
      rw [det_hessenbergMatrix_succ, bernoulliAuxCoeffRec_succ]
      congr 1
      refine Finset.sum_congr rfl fun n' hn' ↦ ?_
      rw [Finset.mem_range] at hn'
      rw [ih n' (by omega), mul_one_div]

/-! ### Euler number connection (Eqs. 12 and 35) and Theorem 1 -/

/-- Relation between `K_e(n)` and even Euler numbers `E_{2n}` (Eqs. 12 and 35). -/
theorem eulerAuxCoeff_eq_eulerNumber_div (n : ℕ) :
    eulerAuxCoeff n = _root_.eulerNumber (2 * n) / ((2 * n).factorial : ℚ) := by
  have hcoeff : PowerSeries.coeff (2 * n) (PowerSeries.euler ℚ) =
      _root_.eulerNumber (2 * n) / ((2 * n).factorial : ℚ) := by
    simp [PowerSeries.coeff_euler]
  rw [← hcoeff, eulerAuxCoeff_eq_eulerAuxCoeffRec]
  clear hcoeff
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [eulerAuxCoeffRec_zero, mul_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_euler]
    | succ n =>
      rw [eulerAuxCoeffRec_succ,
        even_coeff_rec_of_mul_eq_one (PowerSeries.cosh ℚ)
          (PowerSeries.euler ℚ) (PowerSeries.cosh_mul_euler ℚ)
          (by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
            PowerSeries.constantCoeff_cosh])
          (PowerSeries.coeff_cosh_two_mul_add_one (R := ℚ))]
      congr 1
      refine Finset.sum_congr rfl fun n' hn' ↦ ?_
      rw [Finset.mem_range] at hn'
      rw [PowerSeries.coeff_cosh_two_mul (R := ℚ), ih n' (by omega),
        Algebra.algebraMap_self, RingHom.id_apply, one_div_mul_eq_div]

/-- Explicit expression for `E_{2n}` in terms of `K_e(n)` (Eqs. 12 and 35). -/
theorem eulerNumber_two_mul_eq (n : ℕ) :
    _root_.eulerNumber (2 * n) = ((2 * n).factorial : ℚ) * eulerAuxCoeff n := by
  rw [eulerAuxCoeff_eq_eulerNumber_div]
  have hfac : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac]

/-- Main theorem (Theorem 1, Eqs. 9–14): expresses `B_{2n}` and `E_{2n}` in terms of the
ordered-partition sequences `K_b(n)` and `K_e(n)` and equates both sequences with their
recursive definitions. -/
theorem theorem_1 (n : ℕ) :
    bernoulli (2 * n) =
      -(((2 * n).factorial : ℚ) / ((2 : ℚ) ^ (2 * n) - 2)) * bernoulliAuxCoeff n ∧
    _root_.eulerNumber (2 * n) = ((2 * n).factorial : ℚ) * eulerAuxCoeff n ∧
    bernoulliAuxCoeff n = bernoulliAuxCoeffRec n ∧
    eulerAuxCoeff n = eulerAuxCoeffRec n :=
  ⟨bernoulli_two_mul_eq n, eulerNumber_two_mul_eq n,
    bernoulliAuxCoeff_eq_bernoulliAuxCoeffRec n, eulerAuxCoeff_eq_eulerAuxCoeffRec n⟩

/-! ### Compiling counterexamples for `README.md#formalization-notes` -/

private noncomputable def gammaErrataTerm (n : ℕ) : ℝ :=
  (gammaExpansionCoeff (n + 1) : ℝ) /
    ((2 * (n + 1) - 1 : ℝ) * ((3 / 2 : ℝ) ^ (2 * (n + 1) - 1)))

private theorem factorial_ge_eight_mul_twelve_pow :
    ∀ m : ℕ, 35 ≤ m → (8 : ℝ) * (12 : ℝ) ^ (m + 1) ≤ (m.factorial : ℝ) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    have h35 : (8 : ℕ) * 12 ^ (35 + 1) ≤ (35).factorial := by decide
    exact_mod_cast h35
  | succ m hm ih =>
    have hstep : (12 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : 12 ≤ m + 1)
    have hpow : (8 : ℝ) * (12 : ℝ) ^ (m + 1 + 1) = 12 * ((8 : ℝ) * (12 : ℝ) ^ (m + 1)) := by
      ring
    have hfac : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    rw [hpow, hfac]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 12) (m + 1)]

private theorem one_le_abs_gammaErrataTerm {n : ℕ} (hn : 20 ≤ n) :
    1 ≤ |gammaErrataTerm n| := by
  set k := n + 1 with hk_def
  have hk : 1 ≤ k := by omega
  have hzeta_eq := riemannZeta_two_mul_nat (Nat.ne_of_gt hk)
  have hnorm_zeta :
      ‖riemannZeta (2 * k)‖ =
        (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) * |bernoulli (2 * k)| /
          ((2 * k).factorial : ℝ) := by
    rw [hzeta_eq]
    simp [norm_pow, abs_of_pos Real.pi_pos]
  have hzeta_sum : riemannZeta (2 * k) = ∑' m : ℕ, 1 / (m : ℂ) ^ (2 * k) := by
    simpa using zeta_nat_eq_tsum_of_gt_one (by omega : 1 < 2 * k)
  have hre_ge : 1 ≤ (riemannZeta (2 * k)).re := by
    have hsumm : Summable (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ (2 * k)) :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    have hre : (riemannZeta (2 * k)).re = ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (2 * k) := by
      rw [hzeta_sum]
      have hterm :
          ∀ m : ℕ, (1 / (m : ℂ) ^ (2 * k)).re = (1 : ℝ) / (m : ℝ) ^ (2 * k) := by
        intro m
        have hcast : (((1 : ℝ) / (m : ℝ) ^ (2 * k) : ℝ) : ℂ) = 1 / (m : ℂ) ^ (2 * k) := by
          push_cast
          rfl
        rw [← hcast, Complex.ofReal_re]
      have hsummc : Summable (fun m : ℕ ↦ 1 / (m : ℂ) ^ (2 * k)) := by
        simpa using Complex.summable_ofReal.mpr hsumm
      rw [Complex.re_tsum hsummc]
      exact tsum_congr hterm
    rw [hre]
    have h1 := hsumm.le_tsum 1 (fun m _ ↦ by positivity)
    simpa using h1
  have h1_le_norm : 1 ≤ ‖riemannZeta (2 * k)‖ := le_trans hre_ge (Complex.re_le_norm _)
  rw [hnorm_zeta, one_le_div (by positivity)] at h1_le_norm
  have ha := congrArg (Rat.cast (K := ℝ)) (gammaExpansionCoeff_eq_bernoulli hk)
  push_cast at ha
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (2 : ℝ) ^ (2 * k - 1) := by
    have hp : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * k - 1) := by
      have hnat : 2 ≤ 2 ^ (2 * k - 1) := Nat.le_self_pow (by omega) 2
      exact_mod_cast hnat
    have hd : 1 / (2 : ℝ) ^ (2 * k - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hp
    linarith
  have hfac_split :
      ((2 * k).factorial : ℝ) =
        (2 * k : ℝ) * (2 * k - 1 : ℝ) * ((2 * k - 2).factorial : ℝ) := by
    have hnat : (2 * k).factorial = (2 * k) * (2 * k - 1) * (2 * k - 2).factorial := by
      have heq1 : 2 * k = (2 * k - 1) + 1 := by omega
      have heq2 : 2 * k - 1 = (2 * k - 2) + 1 := by omega
      calc
        (2 * k).factorial = (2 * k) * (2 * k - 1).factorial := Nat.factorial_succ _
        _ = (2 * k) * ((2 * k - 1) * (2 * k - 2).factorial) := by
            conv_lhs => rw [heq2, Nat.factorial_succ, ← heq2]
        _ = (2 * k) * (2 * k - 1) * (2 * k - 2).factorial := by ring
    have hcast :
        (((2 * k).factorial : ℕ) : ℝ) =
          ((2 * k : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) * (((2 * k - 2).factorial : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hsub1 : ((2 * k - 1 : ℕ) : ℝ) = (2 * k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hsub1] at hcast
    push_cast at hcast
    exact hcast
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hfac_big := factorial_ge_eight_mul_twelve_pow (2 * k - 2) (by omega)
  have hpow_twelve :
      (2 : ℝ) * Real.pi * ((3 : ℝ) * Real.pi) ^ (2 * k - 1) ≤
        (8 : ℝ) * (12 : ℝ) ^ (2 * k - 2 + 1) := by
    have hexp : 2 * k - 2 + 1 = 2 * k - 1 := by omega
    rw [hexp]
    have h1 : (2 : ℝ) * Real.pi ≤ 8 := by linarith [Real.pi_pos]
    have h2 : ((3 : ℝ) * Real.pi) ^ (2 * k - 1) ≤ (12 : ℝ) ^ (2 * k - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_pos]) _
    nlinarith [pow_pos (by positivity : (0 : ℝ) < 3 * Real.pi) (2 * k - 1)]
  have hk_real : (n : ℝ) + 1 = (k : ℝ) := by simp [hk_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  rw [gammaErrataTerm, hk_real, ← hk_def, ha, abs_div, abs_mul, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * k),
    abs_of_pos (by linarith : (0 : ℝ) < 1 - 1 / (2 : ℝ) ^ (2 * k - 1)),
    abs_of_pos (by positivity : (0 : ℝ) < (2 * k - 1 : ℝ) * ((3 / 2 : ℝ) ^ (2 * k - 1)))]
  rw [one_le_div (by positivity)]
  rw [hfac_split, Rat.cast_abs] at h1_le_norm
  have hden_eq :
      (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) * ((3 / 2 : ℝ) ^ (2 * k - 1)) =
        Real.pi * ((3 : ℝ) * Real.pi) ^ (2 * k - 1) := by
    have hexp : 2 * k = (2 * k - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ']
    have hmulpow : (2 : ℝ) ^ (2 * k - 1) * (3 / 2 : ℝ) ^ (2 * k - 1) = (3 : ℝ) ^ (2 * k - 1) := by
      rw [← mul_pow]
      norm_num
    calc
      (2 : ℝ) ^ (2 * k - 1) * (Real.pi * Real.pi ^ (2 * k - 1)) * (3 / 2 : ℝ) ^ (2 * k - 1)
        = Real.pi * ((2 : ℝ) ^ (2 * k - 1) * (3 / 2 : ℝ) ^ (2 * k - 1)) *
            Real.pi ^ (2 * k - 1) := by ring
      _ = Real.pi * ((3 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k - 1)) := by rw [hmulpow]; ring
      _ = Real.pi * ((3 : ℝ) * Real.pi) ^ (2 * k - 1) := by rw [← mul_pow]
  have hpi_pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) := by positivity
  have hstep1 :
      (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) * ((2 : ℝ) * Real.pi * ((3 : ℝ) * Real.pi) ^ (2 * k - 1)) ≤
        (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) * |↑(bernoulli (2 * k))| := by
    have hle1 : (2 : ℝ) * Real.pi * ((3 : ℝ) * Real.pi) ^ (2 * k - 1) ≤
        ((2 * k - 2).factorial : ℝ) := le_trans hpow_twelve hfac_big
    calc
      (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) * ((2 : ℝ) * Real.pi * ((3 : ℝ) * Real.pi) ^ (2 * k - 1))
        ≤ (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) * ((2 * k - 2).factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ ≤ (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) * |↑(bernoulli (2 * k))| := h1_le_norm
  have hstep2 :
      2 * (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) * ((3 / 2 : ℝ) ^ (2 * k - 1)) ≤
        |↑(bernoulli (2 * k))| := by
    have hrearr :
        (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) *
            ((2 : ℝ) * Real.pi * ((3 : ℝ) * Real.pi) ^ (2 * k - 1)) =
          ((2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k)) *
            (2 * (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) * ((3 / 2 : ℝ) ^ (2 * k - 1))) := by
      calc
        (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) *
            ((2 : ℝ) * Real.pi * ((3 : ℝ) * Real.pi) ^ (2 * k - 1))
          = 2 * (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) *
              (Real.pi * ((3 : ℝ) * Real.pi) ^ (2 * k - 1)) := by ring
        _ = 2 * (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) *
              ((2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) * ((3 / 2 : ℝ) ^ (2 * k - 1))) := by
            rw [hden_eq]
        _ = ((2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k)) *
              (2 * (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) * ((3 / 2 : ℝ) ^ (2 * k - 1))) := by
            ring
    rw [hrearr] at hstep1
    exact le_of_mul_le_mul_left hstep1 hpi_pow_pos
  have hstep3 :
      (2 * (k : ℝ) - 1) * ((3 / 2 : ℝ) ^ (2 * k - 1)) ≤
        |↑(bernoulli (2 * k))| / (2 * (k : ℝ)) * (1 / 2) := by
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    linarith [hstep2]
  exact le_trans hstep3 (mul_le_mul_of_nonneg_left hhalf (by positivity))

/-- Counterexample showing the literal infinite-series formula in Lemma 3 fails at `x = 1`:
the asymptotic series diverges (`tsum` evaluates to `0`), leaving `√π / 2 ≠ e⁻¹ √(2π)`. -/
theorem lemma3_literal_false_at_one :
    Complex.Gamma ((1 : ℂ) + 1 / 2) ≠
      ((1 : ℂ) / Real.exp 1) ^ (1 : ℂ) * Real.sqrt (2 * Real.pi) *
        Complex.exp (-∑' n : ℕ, (gammaExpansionCoeff (n + 1) : ℂ) /
          ((2 * (n + 1) - 1 : ℂ) * ((1 : ℂ) + 1 / 2) ^ (2 * (n + 1) - 1))) := by
  have hnot_sum :
      ¬ Summable (fun n : ℕ ↦ (gammaExpansionCoeff (n + 1) : ℂ) /
        ((2 * (n + 1) - 1 : ℂ) * ((1 : ℂ) + 1 / 2) ^ (2 * (n + 1) - 1))) := by
    intro hsum
    have hlim := hsum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim 1 zero_lt_one
    specialize hN (max N 20) (le_max_left _ _)
    have hterm_cast :
        (gammaExpansionCoeff (max N 20 + 1) : ℂ) /
          ((2 * (max N 20 + 1) - 1 : ℂ) * ((1 : ℂ) + 1 / 2) ^ (2 * (max N 20 + 1) - 1)) =
        ((gammaErrataTerm (max N 20) : ℝ) : ℂ) := by
      have hmax : ((max (N : ℝ) 20 : ℝ) : ℂ) = ((max N 20 : ℕ) : ℂ) :=
        congrArg Complex.ofReal (Nat.cast_max N 20).symm
      rw [gammaErrataTerm]
      push_cast
      rw [hmax]
      ring
    rw [dist_zero_right, hterm_cast, Complex.norm_real, Real.norm_eq_abs] at hN
    linarith [one_le_abs_gammaErrataTerm (le_max_right N 20)]
  rw [tsum_eq_zero_of_not_summable hnot_sum, neg_zero, Complex.exp_zero, mul_one,
    Complex.cpow_one]
  have hlhs : Complex.Gamma ((1 : ℂ) + 1 / 2) = (((Real.sqrt Real.pi / 2 : ℝ)) : ℂ) := by
    rw [add_comm, Complex.Gamma_add_one (1 / 2) (by norm_num), Complex.Gamma_one_half_eq,
      Real.sqrt_eq_rpow, Complex.ofReal_div, Complex.ofReal_cpow Real.pi_nonneg]
    push_cast
    ring
  have hrhs :
      ((1 : ℂ) / Real.exp 1) * Real.sqrt (2 * Real.pi) =
        (((Real.exp 1)⁻¹ * Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    simp [div_eq_mul_inv]
  rw [hlhs, hrhs]
  intro heq
  have hreal : Real.sqrt Real.pi / 2 = (Real.exp 1)⁻¹ * Real.sqrt (2 * Real.pi) :=
    Complex.ofReal_inj.mp heq
  rw [Real.sqrt_mul zero_le_two Real.pi] at hreal
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hexp_pos : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hval : Real.exp 1 = 2 * Real.sqrt 2 := by
    field_simp [hsqrt_pi, hexp_pos] at hreal
    linarith
  have hexp_lt : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by
    calc
      (2 * Real.sqrt 2) ^ 2 = 4 * (Real.sqrt 2) ^ 2 := by ring
      _ = 4 * 2 := by rw [Real.sq_sqrt zero_le_two]
      _ = 8 := by norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- Counterexample showing the unshifted derivative formula in Section 2.6 fails at `x = 1`:
`Γ'(1) = -γ ≠ 1 - γ = Γ(2) ψ(2)`. -/
theorem sec2_6_gamma_deriv_discrepancy :
    deriv Complex.Gamma 1 ≠ Complex.Gamma 2 * Complex.digamma 2 := by
  have hh1 : (harmonic 1 : ℂ) = 1 := by norm_num [harmonic]
  rw [Complex.hasDerivAt_Gamma_one.deriv,
    show (2 : ℂ) = (1 : ℕ) + 1 by norm_num,
    Complex.Gamma_nat_eq_factorial 1,
    Complex.digamma_nat_add_one 1,
    hh1]
  simp only [Nat.factorial_one, Nat.cast_one, one_mul]
  intro h
  have h01 : (0 : ℂ) = 1 := by linear_combination h
  exact zero_ne_one h01

end Papers.arxiv_2512_06028
