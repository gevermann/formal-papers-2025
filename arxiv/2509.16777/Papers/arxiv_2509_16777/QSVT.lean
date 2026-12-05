module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonggeun Park, "Explicit Quantum Circuits
   for Simulating Linear Differential Equations via Dilation", arXiv:2509.16777,
   https://arxiv.org/abs/2509.16777. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2509_16777.QSP
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2509_16777.FejerRiesz

/-!
# QSVT Real-Polynomial Synthesis and Fig. 3 Circuit Semantics (Section 4.1)

Formalization of real definite-parity reflection-QSVT synthesis (`qsp_real_poly_exists`,
`qsp_monomial_exists`) and the multi-qubit Fig. 3 (`fig:qsvt-rh`) QSVT circuit (`cPiNot`,
`qsvtPhaseOp`, `qsvtCircuit`, `qsvt_monomial_block_encoding`, `exists_qsvt_monomial_witness`) of
`arXiv:2509.16777` (`main.tex:838-857`).
-/

public section

open Matrix Polynomial
open scoped BigOperators Kronecker

namespace Papers.arxiv_2509_16777

section RealQSVT

private lemma eval_map_real (P : Polynomial ℝ) (x : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  have hdeg : (P.map (algebraMap ℝ ℂ)).natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Polynomial.eval_eq_sum_range]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Polynomial.coeff_map]

/-- **Real definite-parity QSVT polynomial synthesis theorem** (Section 4.1, `main.tex:838-857`):
For any `d ≥ 1` and any real polynomial `P ∈ ℝ[X]` of degree `≤ d` with definite parity `d % 2`
and `|P(x)| ≤ 1` on `[-1, 1]`, there exist `d` real QSVT phase angles `Φ : Fin d → ℝ` such that
`(qsvtSeqR Φ x false false).re = P.eval x` for all `x ∈ [-1, 1]`. -/
theorem qsp_real_poly_exists {d : ℕ} (hd : 1 ≤ d) (P : Polynomial ℝ)
    (hdeg : P.natDegree ≤ d) (hpar : HasParity d P)
    (hbd : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → |P.eval x| ≤ 1) :
    ∃ Φ : Fin d → ℝ, ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
      (qsvtSeqR Φ x false false).re = P.eval x := by
  -- Express `z^d P((z + z⁻¹)/2)` as a polynomial `H ∈ ℝ[z]` of degree `≤ 2d`,
  -- with `S(w)` such that `S(z²) = z^{2d} - H(z)²`
  set H : Polynomial ℝ := ∑ k ∈ Finset.range (d + 1),
    Polynomial.C (P.coeff k / (2 : ℝ) ^ k) * Polynomial.X ^ (d - k) * (Polynomial.X ^ 2 + 1) ^ k
  have hH_eval : ∀ z : ℂ, z ≠ 0 →
      (H.map (algebraMap ℝ ℂ)).eval z = z ^ d * (P.map (algebraMap ℝ ℂ)).eval ((z + z⁻¹) / 2) := by
    intro z hz
    have hev_H : (H.map (algebraMap ℝ ℂ)).eval z =
        ∑ k ∈ Finset.range (d + 1),
          ((Polynomial.C (P.coeff k / (2 : ℝ) ^ k) * Polynomial.X ^ (d - k) *
            (Polynomial.X ^ 2 + 1) ^ k).map (algebraMap ℝ ℂ)).eval z := by
      change (Polynomial.evalRingHom z) (H.map (algebraMap ℝ ℂ)) = _
      dsimp only [H]
      rw [Polynomial.map_sum, map_sum]; rfl
    rw [hev_H]
    have hdegC : (P.map (algebraMap ℝ ℂ)).natDegree ≤ d :=
      le_trans Polynomial.natDegree_map_le hdeg
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdegC), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.coeff_map, Complex.coe_algebraMap]
    have hpow : z ^ (d - k) * (z ^ 2 + 1) ^ k = z ^ d * (z + z⁻¹) ^ k := by
      have h1 : z ^ 2 + 1 = z * (z + z⁻¹) := by field_simp [hz]
      rw [h1, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk']
    have h2 : ((P.coeff k / (2 : ℝ) ^ k : ℝ) : ℂ) = (P.coeff k : ℂ) / (2 : ℂ) ^ k := by
      push_cast; rfl
    rw [h2, div_pow, mul_assoc, hpow]
    ring
  have hR_even : ∀ k : ℕ, k % 2 = 1 → (Polynomial.X ^ (2 * d) - H ^ 2).coeff k = 0 := by
    -- `H(-z) = H(z)`, so `H(-z)² = H(z)²` and `(X^{2d} - H²)(-z) = (X^{2d} - H²)(z)`
    set R : Polynomial ℝ := Polynomial.X ^ (2 * d) - H ^ 2
    have hcomp : R.comp (-Polynomial.X) = R := by
      refine poly_eq_of_eval_nonzero_real fun r hr ↦ ?_
      have hH_neg : H.eval (-r) = H.eval r := by
        have hP_neg : P.eval (-(r + r⁻¹) / 2) = (-1 : ℝ) ^ d * P.eval ((r + r⁻¹) / 2) := by
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
            Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j % 2 = d % 2
          · rw [neg_div, neg_pow]
            have hsign : (-1 : ℝ) ^ j = (-1 : ℝ) ^ d := by
              rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two d, hj]
            rw [hsign]; ring
          · simp [hasParity_iff.mp hpar j hj]
        have hHr : ((H.eval r : ℝ) : ℂ) =
            (r : ℂ) ^ d * ((P.eval ((r + r⁻¹) / 2) : ℝ) : ℂ) := by
          have h1 := hH_eval (r : ℂ) (Complex.ofReal_ne_zero.mpr hr)
          rw [eval_map_real, show ((r : ℂ) + (r : ℂ)⁻¹) / 2 = (((r + r⁻¹) / 2 : ℝ) : ℂ) by
            push_cast; rfl, eval_map_real] at h1
          exact h1
        have hHnr : ((H.eval (-r) : ℝ) : ℂ) =
            (-(r : ℂ)) ^ d * ((P.eval (-(r + r⁻¹) / 2) : ℝ) : ℂ) := by
          have h1 := hH_eval (-(r : ℂ)) (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr))
          have h2 : (-(r : ℂ) + (-(r : ℂ))⁻¹) / 2 = ((-(r + r⁻¹) / 2 : ℝ) : ℂ) := by
            push_cast; rw [inv_neg]; ring
          rw [h2, show -(r : ℂ) = ((-r : ℝ) : ℂ) by push_cast; rfl, eval_map_real,
            eval_map_real] at h1
          simpa using h1
        have hHr' : H.eval r = r ^ d * P.eval ((r + r⁻¹) / 2) := by exact_mod_cast hHr
        have hHnr' : H.eval (-r) = (-r) ^ d * P.eval (-(r + r⁻¹) / 2) := by exact_mod_cast hHnr
        rw [hHnr', hP_neg, hHr', neg_pow]
        have hsq1 : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
        linear_combination (r ^ d * P.eval ((r + r⁻¹) / 2)) * hsq1
      simp only [R, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
        Polynomial.eval_sub, Polynomial.eval_pow, hH_neg]
      have h1 : (-r) ^ (2 * d) = r ^ (2 * d) := by rw [pow_mul, neg_sq, ← pow_mul]
      rw [h1]
    intro k hk
    have hcoeff_neg : (R.comp (-Polynomial.X)).coeff k = (-1 : ℝ) ^ k * R.coeff k := by
      have hsum : R.comp (-Polynomial.X) =
          ∑ j ∈ Finset.range (R.natDegree + 1),
            Polynomial.C (R.coeff j * (-1 : ℝ) ^ j) * Polynomial.X ^ j := by
        conv_lhs => rw [R.as_sum_range]
        rw [Polynomial.sum_comp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.monomial_comp, neg_pow,
          ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow,
          Polynomial.C_neg, map_one]
        ring
      change (Polynomial.lcoeff ℝ k) (R.comp (-Polynomial.X)) = _
      rw [hsum, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      by_cases hkr : k < R.natDegree + 1
      · simp [Finset.mem_range.mpr hkr, mul_comm]
      · simp [Finset.mem_range, hkr,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < k)]
    have hc := congrArg (fun Q : Polynomial ℝ ↦ Q.coeff k) hcomp
    rw [hcoeff_neg] at hc
    have hneg1 : (-1 : ℝ) ^ k = -1 := by
      rw [neg_one_pow_eq_pow_mod_two, hk, pow_one]
    rw [hneg1, neg_one_mul] at hc
    linarith
  have hH_deg : H.natDegree ≤ 2 * d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc (Polynomial.C (P.coeff k / (2 : ℝ) ^ k) * Polynomial.X ^ (d - k) *
            (Polynomial.X ^ 2 + 1) ^ k).natDegree
        ≤ (Polynomial.C (P.coeff k / (2 : ℝ) ^ k) * Polynomial.X ^ (d - k)).natDegree +
            ((Polynomial.X ^ 2 + 1 : Polynomial ℝ) ^ k).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (d - k) + k * (Polynomial.X ^ 2 + 1 : Polynomial ℝ).natDegree :=
          add_le_add (Polynomial.natDegree_C_mul_X_pow_le _ _) Polynomial.natDegree_pow_le
      _ ≤ (d - k) + k * 2 := by
          gcongr
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
      _ ≤ 2 * d := by omega
  set R : Polynomial ℝ := Polynomial.X ^ (2 * d) - H ^ 2
  have hR_deg : R.natDegree ≤ 4 * d := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp; omega) ?_)
    exact le_trans Polynomial.natDegree_pow_le (by omega)
  set S : Polynomial ℝ :=
    ∑ k ∈ Finset.range (2 * d + 1), Polynomial.C (R.coeff (2 * k)) * Polynomial.X ^ k
  have hS_deg : S.natDegree ≤ 2 * d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hS_sq : ∀ z : ℂ,
      (S.map (algebraMap ℝ ℂ)).eval (z ^ 2) = (R.map (algebraMap ℝ ℂ)).eval z := by
    intro z
    have hev_S : (S.map (algebraMap ℝ ℂ)).eval (z ^ 2) =
        ∑ k ∈ Finset.range (2 * d + 1),
          ((Polynomial.C (R.coeff (2 * k)) * Polynomial.X ^ k).map (algebraMap ℝ ℂ)).eval
            (z ^ 2) := by
      change (Polynomial.evalRingHom (z ^ 2)) (S.map (algebraMap ℝ ℂ)) = _
      dsimp only [S]
      rw [Polynomial.map_sum, map_sum]; rfl
    rw [hev_S]
    have hdegRC : (R.map (algebraMap ℝ ℂ)).natDegree ≤ 4 * d :=
      le_trans Polynomial.natDegree_map_le hR_deg
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdegRC)]
    have hsum_even : ∀ (n : ℕ) (f : ℕ → ℂ),
        ∑ k ∈ Finset.range (2 * n), f k = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
      intro n f
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ihn, add_assoc]
    have hsplit : ∑ k ∈ Finset.range (4 * d + 1), (R.map (algebraMap ℝ ℂ)).coeff k * z ^ k =
        ∑ k ∈ Finset.range (2 * d + 1), (R.coeff (2 * k) : ℂ) * (z ^ 2) ^ k := by
      have hpad : ∑ k ∈ Finset.range (4 * d + 1), (R.map (algebraMap ℝ ℂ)).coeff k * z ^ k =
          ∑ k ∈ Finset.range (2 * (2 * d + 1)), (R.map (algebraMap ℝ ℂ)).coeff k * z ^ k := by
        conv_rhs => rw [show 2 * (2 * d + 1) = (4 * d + 1) + 1 by omega, Finset.sum_range_succ]
        have htop : (R.map (algebraMap ℝ ℂ)).coeff (4 * d + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [htop, zero_mul, add_zero]
      rw [hpad, hsum_even]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hodd : R.coeff (2 * k + 1) = 0 := hR_even (2 * k + 1) (by omega)
      simp [Polynomial.coeff_map, hodd, pow_mul]
    rw [hsplit]
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  have hS_pal : reversePoly (2 * d) S = S := by
    have hR_pal : reversePoly (4 * d) R = R := by
      refine poly_eq_of_eval_nonzero_real fun t ht ↦ ?_
      have hHt : ((H.eval t : ℝ) : ℂ) = (t : ℂ) ^ d * ((P.eval ((t + t⁻¹) / 2) : ℝ) : ℂ) := by
        have h1 := hH_eval (t : ℂ) (Complex.ofReal_ne_zero.mpr ht)
        rw [eval_map_real, show ((t : ℂ) + (t : ℂ)⁻¹) / 2 = (((t + t⁻¹) / 2 : ℝ) : ℂ) by
          push_cast; rfl, eval_map_real] at h1
        exact h1
      have hHtinv : ((H.eval t⁻¹ : ℝ) : ℂ) =
          (t⁻¹ : ℂ) ^ d * ((P.eval ((t⁻¹ + (t⁻¹)⁻¹) / 2) : ℝ) : ℂ) := by
        have h1 := hH_eval (t⁻¹ : ℂ) (inv_ne_zero (Complex.ofReal_ne_zero.mpr ht))
        rw [show (t⁻¹ : ℂ) = ((t⁻¹ : ℝ) : ℂ) by push_cast; rfl, eval_map_real,
          show (((t⁻¹ : ℝ) : ℂ) + ((t⁻¹ : ℝ) : ℂ)⁻¹) / 2 = (((t⁻¹ + (t⁻¹)⁻¹) / 2 : ℝ) : ℂ) by
            push_cast; rfl, eval_map_real] at h1
        simpa using h1
      have h1 : H.eval t = t ^ d * P.eval ((t + t⁻¹) / 2) := by exact_mod_cast hHt
      have h2 : H.eval t⁻¹ = t⁻¹ ^ d * P.eval ((t + t⁻¹) / 2) := by
        have : t⁻¹ + (t⁻¹)⁻¹ = t + t⁻¹ := by rw [inv_inv, add_comm]
        rw [this] at hHtinv; exact_mod_cast hHtinv
      rw [eval_reversePoly_real hR_deg ht]
      simp only [R, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, h1, h2]
      have h4d : t ^ (4 * d) * (t⁻¹) ^ (2 * d) = t ^ (2 * d) := by
        rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ ht), ← pow_add,
          show 2 * d + 2 * d = 4 * d by omega]
      have h4d2 : t ^ (4 * d) * (t⁻¹ ^ d) ^ 2 = t ^ (2 * d) := by
        rw [← pow_mul, mul_comm d 2]; exact h4d
      have htd : (t ^ d) ^ 2 = t ^ (2 * d) := by rw [← pow_mul, mul_comm]
      rw [mul_sub, mul_pow, mul_pow, ← mul_assoc, h4d, h4d2, htd]
    have hcoeff_R : ∀ k ≤ 2 * d, R.coeff (4 * d - 2 * k) = R.coeff (2 * k) := fun k hk ↦ by
      have hc := congrArg (fun Q : Polynomial ℝ ↦ Q.coeff (2 * k)) hR_pal
      rw [coeff_reversePoly] at hc
      have hle : 2 * k ≤ 4 * d := by omega
      simpa [hle] using hc
    have hcoeff_S : ∀ k : ℕ, S.coeff k = if k ≤ 2 * d then R.coeff (2 * k) else 0 := fun k ↦ by
      change (Polynomial.lcoeff ℝ k) S = _
      dsimp only [S]
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      by_cases hk : k ≤ 2 * d
      · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hk]
      · simp [Finset.mem_range, hk, show ¬k < 2 * d + 1 by omega]
    ext k
    rw [coeff_reversePoly, hcoeff_S, hcoeff_S]
    by_cases hk : k ≤ 2 * d
    · have hsub : 2 * d - k ≤ 2 * d := by omega
      have h4 : 2 * (2 * d - k) = 4 * d - 2 * k := by omega
      simp only [hk, hsub, ↓reduceIte, h4, hcoeff_R k hk]
    · simp [hk]
  have hS_unit : ∀ θ : ℝ,
      Complex.exp (-(d : ℂ) * Complex.I * ((2 * θ : ℝ) : ℂ)) *
        (S.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ))) =
      ((1 - (P.eval (Real.cos θ)) ^ 2 : ℝ) : ℂ) := by
    intro θ
    set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hz2 : z ^ 2 = Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) := by
      rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
    have hcos : (z + z⁻¹) / 2 = (Real.cos θ : ℂ) := by
      have h1 : z = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
        rw [show z = Complex.exp ((θ : ℂ) * Complex.I) by simp [z, mul_comm], Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have h2 : z⁻¹ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
        rw [show z⁻¹ = Complex.exp ((-(θ : ℂ)) * Complex.I) by
            simp [z, ← Complex.exp_neg]; congr 1; ring,
          Complex.exp_mul_I]
        have hc : Complex.cos (-(θ : ℂ)) = (Real.cos θ : ℂ) := by
          rw [Complex.cos_neg, ← Complex.ofReal_cos]
        have hs : Complex.sin (-(θ : ℂ)) = -(Real.sin θ : ℂ) := by
          rw [Complex.sin_neg, ← Complex.ofReal_sin]
        rw [hc, hs]; ring
      rw [h2, h1]; ring
    rw [← hz2, hS_sq z]
    simp only [R, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, hH_eval z hz_ne, hcos]
    have hcancel : Complex.exp (-(d : ℂ) * Complex.I * ((2 * θ : ℝ) : ℂ)) * z ^ (2 * d) = 1 := by
      simp only [z, ← Complex.exp_nat_mul, ← Complex.exp_add]
      have : -(d : ℂ) * Complex.I * ((2 * θ : ℝ) : ℂ) +
          (2 * d : ℕ) * (Complex.I * (θ : ℂ)) = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero]
    have hPeval : (P.map (algebraMap ℝ ℂ)).eval (Real.cos θ : ℂ) =
        ((P.eval (Real.cos θ) : ℝ) : ℂ) :=
      eval_map_real P (Real.cos θ)
    rw [hPeval, mul_pow, ← pow_mul, mul_comm d 2, mul_sub, ← mul_assoc, hcancel, one_mul,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  have hS_nn : ∀ φ : ℝ, 0 ≤ (Complex.exp (-(d : ℂ) * Complex.I * (φ : ℂ)) *
      (S.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ)))).re := fun φ ↦ by
    have h := hS_unit (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at h
    rw [h, Complex.ofReal_re]
    have hb := hbd (Real.cos (φ / 2)) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    rw [abs_le] at hb; nlinarith
  -- Apply Fejér–Riesz to `S` to get `q ∈ ℝ[X]` of degree `≤ d`
  obtain ⟨q, hq_deg, hq_eq⟩ := fejer_riesz_real_palindromic d S hS_deg hS_pal hS_nn
  -- Build Chebyshev polynomials `P₂` (degree `≤ d`, parity `d % 2`) and `Qr` (degree `≤ d - 1`)
  set P₂ : Polynomial ℝ := ∑ k ∈ Finset.range (d + 1),
    Polynomial.C (q.coeff k) * Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - (d : ℤ))
  set Qr : Polynomial ℝ := ∑ k ∈ Finset.range (d + 1),
    Polynomial.C (q.coeff k) * Polynomial.Chebyshev.U ℝ (2 * (k : ℤ) - (d : ℤ) - 1)
  have hT_par : ∀ (m : ℤ), HasParity m.natAbs (Polynomial.Chebyshev.T ℝ m) := by
    intro m
    rw [← Polynomial.Chebyshev.T_natAbs]
    induction m.natAbs using Nat.strong_induction_on with
    | ind n ihn =>
      match n with
      | 0 =>
        rw [hasParity_iff]; intro k hk
        simp [Polynomial.Chebyshev.T_zero, Polynomial.coeff_one]; omega
      | 1 =>
        rw [hasParity_iff]; intro k hk
        simp [Polynomial.Chebyshev.T_one, Polynomial.coeff_X]; omega
      | n + 2 =>
        have hrec : Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ) =
            2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.T ℝ (n : ℤ) := by
          simp [Nat.cast_add, Nat.cast_one, Polynomial.Chebyshev.T_add_two]
        rw [hrec, hasParity_iff]
        intro k hk
        rw [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_ofNat_mul]
        have h2 : (Polynomial.Chebyshev.T ℝ (n : ℤ)).coeff k = 0 :=
          hasParity_iff.mp (ihn n (by omega)) k (by omega)
        have h1 : (Polynomial.X * Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).coeff k = 0 := by
          cases k with
          | zero => simp
          | succ k =>
            rw [Polynomial.coeff_X_mul]
            exact hasParity_iff.mp (ihn (n + 1) (by omega)) k (by omega)
        rw [h1, h2]; ring
  have hU_par : ∀ (n : ℕ), HasParity n (Polynomial.Chebyshev.U ℝ (n : ℤ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      match n with
      | 0 =>
        rw [hasParity_iff]; intro k hk
        simp [Polynomial.Chebyshev.U_zero, Polynomial.coeff_one]; omega
      | 1 =>
        rw [hasParity_iff]; intro k hk
        simp [Polynomial.Chebyshev.U_one, Polynomial.coeff_X]; omega
      | n + 2 =>
        have hrec : Polynomial.Chebyshev.U ℝ ((n + 2 : ℕ) : ℤ) =
            2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.U ℝ (n : ℤ) := by
          simp [Nat.cast_add, Nat.cast_one, Polynomial.Chebyshev.U_add_two]
        rw [hrec, hasParity_iff]
        intro k hk
        rw [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_ofNat_mul]
        have h2 : (Polynomial.Chebyshev.U ℝ (n : ℤ)).coeff k = 0 :=
          hasParity_iff.mp (ihn n (by omega)) k (by omega)
        have h1 : (Polynomial.X * Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).coeff k = 0 := by
          cases k with
          | zero => simp
          | succ k =>
            rw [Polynomial.coeff_X_mul]
            exact hasParity_iff.mp (ihn (n + 1) (by omega)) k (by omega)
        rw [h1, h2]; ring
  have hP₂_deg : P₂.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.Chebyshev.natDegree_T]; omega
  have hP₂_par : HasParity d P₂ := by
    rw [hasParity_iff]; intro j hj
    change (Polynomial.lcoeff ℝ j) P₂ = 0
    dsimp only [P₂]; rw [map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    have hpar_m : (2 * (k : ℤ) - (d : ℤ)).natAbs % 2 = d % 2 := by omega
    have h0 := hasParity_iff.mp (hT_par (2 * (k : ℤ) - (d : ℤ))) j (by omega)
    simp [h0]
  have hU_natDeg : ∀ (r : ℕ), (Polynomial.Chebyshev.U ℝ (r : ℤ)).natDegree ≤ r := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind n ihn =>
      match n with
      | 0 => simp [Polynomial.Chebyshev.U_zero]
      | 1 => simp [Polynomial.Chebyshev.U_one]
      | n + 2 =>
        have hrec : Polynomial.Chebyshev.U ℝ ((n + 2 : ℕ) : ℤ) =
            2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.U ℝ (n : ℤ) := by
          simp [Nat.cast_add, Nat.cast_one, Polynomial.Chebyshev.U_add_two]
        rw [hrec]
        refine le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le ?_ (le_trans (ihn n (by omega)) (by omega)))
        exact le_trans Polynomial.natDegree_mul_le (by
          have h2X : (2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
            le_trans Polynomial.natDegree_mul_le (by simp)
          have := ihn (n + 1) (by omega)
          omega)
  have hQr_deg : Qr.natDegree ≤ d - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    set m : ℤ := 2 * (k : ℤ) - (d : ℤ)
    by_cases hm0 : m = 0
    · simp [hm0, Polynomial.Chebyshev.U_neg_one]
    · by_cases hmp : 0 < m
      · obtain ⟨r, hr⟩ : ∃ r : ℕ, m - 1 = (r : ℤ) := ⟨(m - 1).toNat, by omega⟩
        rw [hr]; exact le_trans (hU_natDeg r) (by omega)
      · obtain ⟨r, hr⟩ : ∃ r : ℕ, -m = (r : ℤ) := ⟨(-m).toNat, by omega⟩
        have heq : m - 1 = -(r : ℤ) - 1 := by omega
        rw [heq, Polynomial.Chebyshev.U_neg_sub_one, Polynomial.natDegree_neg]
        obtain ⟨s, hs⟩ : ∃ s : ℕ, (r : ℤ) - 1 = (s : ℤ) := ⟨r - 1, by omega⟩
        rw [hs]; exact le_trans (hU_natDeg s) (by omega)
  have hQr_par : HasParity (d + 1) Qr := by
    rw [hasParity_iff]; intro j hj
    change (Polynomial.lcoeff ℝ j) Qr = 0
    dsimp only [Qr]; rw [map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    set m : ℤ := 2 * (k : ℤ) - (d : ℤ)
    by_cases hm0 : m = 0
    · simp [hm0, Polynomial.Chebyshev.U_neg_one]
    · by_cases hmp : 0 < m
      · obtain ⟨r, hr⟩ : ∃ r : ℕ, m - 1 = (r : ℤ) := ⟨(m - 1).toNat, by omega⟩
        rw [hr, hasParity_iff.mp (hU_par r) j (by omega), mul_zero]
      · obtain ⟨r, hr⟩ : ∃ r : ℕ, -m = (r : ℤ) := ⟨(-m).toNat, by omega⟩
        have heq : m - 1 = -(r : ℤ) - 1 := by omega
        obtain ⟨s, hs⟩ : ∃ s : ℕ, (r : ℤ) - 1 = (s : ℤ) := ⟨r - 1, by omega⟩
        rw [heq, Polynomial.Chebyshev.U_neg_sub_one, hs, Polynomial.coeff_neg,
          hasParity_iff.mp (hU_par s) j (by omega), neg_zero, mul_zero]
  -- Evaluate `P₂(cos θ) + i sin θ Qr(cos θ) = e^{-idθ} q(e^{2iθ})`
  have hPQ_norm : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
      (P₂.eval x) ^ 2 + (1 - x ^ 2) * (Qr.eval x) ^ 2 = 1 - (P.eval x) ^ 2 := by
    intro x hx
    set θ : ℝ := Real.arccos x
    have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
    have hsin : Real.sin θ = Real.sqrt (1 - x ^ 2) := Real.sin_arccos x
    have hsin_sq : Real.sin θ ^ 2 = 1 - x ^ 2 := by
      rw [hsin, Real.sq_sqrt (by nlinarith [hx.1, hx.2])]
    have hq_exp : Complex.exp (-(d : ℂ) * Complex.I * (θ : ℂ)) *
        (q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ))) =
        ((P₂.eval x : ℝ) : ℂ) + Complex.I * ((Real.sin θ * Qr.eval x : ℝ) : ℂ) := by
      have hev_P₂ : P₂.eval x = ∑ k ∈ Finset.range (d + 1),
          (Polynomial.C (q.coeff k) * Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - (d : ℤ))).eval x := by
        change (Polynomial.evalRingHom x) P₂ = _
        dsimp only [P₂]; rw [map_sum]; rfl
      have hev_Qr : Qr.eval x = ∑ k ∈ Finset.range (d + 1),
          (Polynomial.C (q.coeff k) *
            Polynomial.Chebyshev.U ℝ (2 * (k : ℤ) - (d : ℤ) - 1)).eval x := by
        change (Polynomial.evalRingHom x) Qr = _
        dsimp only [Qr]; rw [map_sum]; rfl
      rw [Polynomial.eval_eq_sum_range'
          (Nat.lt_succ_of_le (le_trans Polynomial.natDegree_map_le hq_deg)),
        Finset.mul_sum, hev_P₂, hev_Qr]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, ← hcos,
        Polynomial.Chebyshev.T_real_cos, Finset.mul_sum]
      have hU_sum : ∑ k ∈ Finset.range (d + 1),
          Real.sin θ * (q.coeff k *
            (Polynomial.Chebyshev.U ℝ (2 * (k : ℤ) - (d : ℤ) - 1)).eval (Real.cos θ)) =
          ∑ k ∈ Finset.range (d + 1),
            q.coeff k * Real.sin ((2 * (k : ℤ) - (d : ℤ) : ℤ) * θ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hU := Polynomial.Chebyshev.U_real_cos (n := 2 * (k : ℤ) - (d : ℤ) - 1) (θ := θ)
        rw [show ((2 * (k : ℤ) - (d : ℤ) - 1 : ℤ) : ℝ) + 1 =
            ((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℝ) by push_cast; ring] at hU
        linear_combination q.coeff k * hU
      rw [hU_sum]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Polynomial.coeff_map, Complex.coe_algebraMap, ← Complex.exp_nat_mul]
      have hexp : Complex.exp (-(d : ℂ) * Complex.I * (θ : ℂ)) *
          ((q.coeff k : ℂ) * Complex.exp ((k : ℕ) * (Complex.I * (2 * (θ : ℂ))))) =
          (q.coeff k : ℂ) *
            Complex.exp ((((2 * (k : ℤ) - (d : ℤ) : ℤ) * θ : ℝ) : ℂ) * Complex.I) := by
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    have hnorm_lhs : ‖Complex.exp (-(d : ℂ) * Complex.I * (θ : ℂ)) *
        (q.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)))‖ ^ 2 =
        1 - (P.eval x) ^ 2 := by
      rw [norm_mul]
      have he1 : ‖Complex.exp (-(d : ℂ) * Complex.I * (θ : ℂ))‖ = 1 := by
        have : -(d : ℂ) * Complex.I * (θ : ℂ) = ((-(d * θ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [he1, one_mul, hq_eq (2 * θ), hS_unit θ, Complex.ofReal_re, hcos]
    have hnorm_rhs : ‖((P₂.eval x : ℝ) : ℂ) + Complex.I * ((Real.sin θ * Qr.eval x : ℝ) : ℂ)‖ ^ 2 =
        (P₂.eval x) ^ 2 + (1 - x ^ 2) * (Qr.eval x) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add]
      rw [← hsin_sq]; ring
    rw [hq_exp, hnorm_rhs] at hnorm_lhs
    exact hnorm_lhs
  -- Apply `qsp_complex_exists` to `A = P + i P₂`, `B = Qr`
  set Ac : Polynomial ℂ :=
    P.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * P₂.map (algebraMap ℝ ℂ)
  set Bc : Polynomial ℂ := Qr.map (algebraMap ℝ ℂ)
  have hAc_deg : Ac.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le
      (le_trans Polynomial.natDegree_map_le hdeg)
      (le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans Polynomial.natDegree_map_le hP₂_deg)))
  have hBc_deg : 0 < d → Bc.natDegree ≤ d - 1 := fun _ ↦
    le_trans Polynomial.natDegree_map_le hQr_deg
  have hAc_par : HasParity d Ac := by
    rw [hasParity_iff]; intro k hk
    simp [Ac, Polynomial.coeff_map, hasParity_iff.mp hpar k hk, hasParity_iff.mp hP₂_par k hk]
  have hBc_par : HasParity (d + 1) Bc := by
    rw [hasParity_iff]; intro k hk
    simp [Bc, Polynomial.coeff_map, hasParity_iff.mp hQr_par k hk]
  have hAB_norm : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
      ‖Ac.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Bc.eval (x : ℂ)‖ ^ 2 = 1 := by
    intro x hx
    have hPe : (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := eval_map_real P x
    have hP₂e : (P₂.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P₂.eval x : ℝ) : ℂ) :=
      eval_map_real P₂ x
    have hQe : (Qr.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((Qr.eval x : ℝ) : ℂ) :=
      eval_map_real Qr x
    have hA_sq : ‖Ac.eval (x : ℂ)‖ ^ 2 = (P.eval x) ^ 2 + (P₂.eval x) ^ 2 := by
      simp only [Ac, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hPe, hP₂e,
        Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add]
      ring
    have hB_sq : ‖Bc.eval (x : ℂ)‖ ^ 2 = (Qr.eval x) ^ 2 := by
      simp [Bc, hQe]
    rw [hA_sq, hB_sq]
    linarith [hPQ_norm x hx]
  obtain ⟨Φw, hΦw⟩ := qsp_complex_exists d Ac Bc hAc_deg (by omega) hBc_deg hAc_par hBc_par hAB_norm
  obtain ⟨Φr, hΦr⟩ := qspSeqW_to_qsvtSeqR hd Φw
  refine ⟨Φr, fun x hx ↦ ?_⟩
  rw [hΦr x, (hΦw x hx).1]
  simp only [Ac, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    eval_map_real, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]

/-- Monomial special case of `qsp_real_poly_exists`: for every `β ≥ 1`, there exist `β` QSVT
phases realizing `x^β` on `[-1, 1]` (`main.tex:838-842`, `tab:qsvt-angles-monomial`). -/
theorem qsp_monomial_exists {β : ℕ} (hβ : 1 ≤ β) :
    ∃ Φ : Fin β → ℝ, ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
      (qsvtSeqR Φ x false false).re = x ^ β := by
  have hpar : HasParity β (Polynomial.X ^ β : Polynomial ℝ) := by
    rw [hasParity_iff]; intro k hk
    rw [Polynomial.coeff_X_pow]
    exact ite_eq_right fun h ↦ absurd (by rw [h]) hk
  have hbd : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → |(Polynomial.X ^ β : Polynomial ℝ).eval x| ≤ 1 := by
    intro x hx
    simp only [Polynomial.eval_pow, Polynomial.eval_X, abs_pow]
    exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
  obtain ⟨Φ, hΦ⟩ := qsp_real_poly_exists hβ (Polynomial.X ^ β : Polynomial ℝ)
    (by simp) hpar hbd
  exact ⟨Φ, fun x hx ↦ by simpa using hΦ x hx⟩

end RealQSVT

section QSVTCircuit

/-- The projector-controlled NOT gate `C_Π NOT = X ⊗ Π + I ⊗ (I - Π)` on the signal qubit plus
`(α × ι)` register, where `Π = |a₀⟩⟨a₀| ⊗ I_ι` (`main.tex:843, 855`). -/
noncomputable def cPiNot {α ι : Type*} [DecidableEq α] [DecidableEq ι] (a0 : α) :
    Matrix (Bool × (α × ι)) (Bool × (α × ι)) ℂ :=
  Matrix.of fun ⟨b₁, a₁, i₁⟩ ⟨b₂, a₂, i₂⟩ ↦
    if a₁ = a₂ ∧ i₁ = i₂ then
      if a₁ = a0 then Cslib.Quantum.pauliX b₁ b₂ else (if b₁ = b₂ then 1 else 0)
    else 0

/-- `C_Π NOT` is unitary (in fact Hermitian and involutive). -/
theorem cPiNot_mem_unitaryGroup {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    [DecidableEq ι] (a0 : α) :
    cPiNot (ι := ι) a0 ∈ Matrix.unitaryGroup (Bool × (α × ι)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨b₁, a₁, i₁⟩ ⟨b₂, a₂, i₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, cPiNot, Matrix.of_apply, Matrix.star_apply]
  by_cases hai : a₁ = a₂ ∧ i₁ = i₂
  · rcases hai with ⟨rfl, rfl⟩
    have hsum_a : ∀ b : Bool,
        ∑ a : α, ∑ i : ι,
          (if a₁ = a ∧ i₁ = i then
            if a₁ = a0 then Cslib.Quantum.pauliX b₁ b else if b₁ = b then 1 else 0 else 0) *
          star (if a₁ = a ∧ i₁ = i then
            if a₁ = a0 then Cslib.Quantum.pauliX b₂ b else if b₂ = b then 1 else 0 else 0) =
        (if a₁ = a0 then Cslib.Quantum.pauliX b₁ b else if b₁ = b then 1 else 0) *
        star (if a₁ = a0 then Cslib.Quantum.pauliX b₂ b else if b₂ = b then 1 else 0) := by
      intro b
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single i₁]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; refine Finset.sum_eq_zero fun i _ ↦ ?_; simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum_a]
    by_cases ha0 : a₁ = a0 <;> cases b₁ <;> cases b₂ <;>
      simp [ha0, Cslib.Quantum.pauliX_apply]
  · have hzero : ∀ b : Bool, ∀ a : α, ∀ i : ι,
        (if a₁ = a ∧ i₁ = i then
          if a₁ = a0 then Cslib.Quantum.pauliX b₁ b else if b₁ = b then 1 else 0 else 0) *
        star (if a₂ = a ∧ i₂ = i then
          if a₂ = a0 then Cslib.Quantum.pauliX b₂ b else if b₂ = b then 1 else 0 else 0) = 0 := by
      intro b a i
      by_cases h1 : a₁ = a ∧ i₁ = i
      · have h2 : ¬(a₂ = a ∧ i₂ = i) := fun h2 ↦ hai ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
        simp [h2]
      · simp [h1]
    have hne : (b₁, a₁, i₁) ≠ (b₂, a₂, i₂) := fun heq ↦ hai ⟨by cases heq; rfl, by cases heq; rfl⟩
    rw [Matrix.one_apply_ne hne]
    exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a _ ↦
      Finset.sum_eq_zero fun i _ ↦ hzero b a i

/-- Projector-controlled phase rotation `C_Π NOT · (R_Z(2φ) ⊗ I) · C_Π NOT` (`fig:qsvt-rh`). -/
noncomputable def qsvtPhaseOp {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (a0 : α) (φ : ℝ) : Matrix (Bool × (α × ι)) (Bool × (α × ι)) ℂ :=
  cPiNot a0 * (rzGate (2 * φ) ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ)) * cPiNot a0

/-- Explicit diagonal action of `qsvtPhaseOp`: on `|0⟩_sig` it applies `e^{+iφ(2Π-I)}`, and on
`|1⟩_sig` it applies `e^{-iφ(2Π-I)}`. -/
theorem qsvtPhaseOp_apply {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (a0 : α) (φ : ℝ) (p q : Bool × (α × ι)) :
    qsvtPhaseOp a0 φ p q =
      if p = q then
        if p.1 then
          if p.2.1 = a0 then Complex.exp (Complex.I * (-(φ : ℂ)))
          else Complex.exp (Complex.I * (φ : ℂ))
        else
          if p.2.1 = a0 then Complex.exp (Complex.I * (φ : ℂ))
          else Complex.exp (Complex.I * (-(φ : ℂ)))
      else 0 := by
  rcases p with ⟨b₁, a₁, i₁⟩
  rcases q with ⟨b₂, a₂, i₂⟩
  rw [qsvtPhaseOp, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ b : Bool, ∀ a : α, ∀ i : ι,
      (cPiNot (ι := ι) a0 * (rzGate (2 * φ) ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ)))
        (b₁, a₁, i₁) (b, a, i) =
      if a₁ = a ∧ i₁ = i then
        (if a₁ = a0 then Cslib.Quantum.pauliX b₁ b else if b₁ = b then 1 else 0) *
          rzGate (2 * φ) b b
      else 0 := by
    intro b a i
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, cPiNot, Matrix.of_apply, Matrix.kronecker_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single i]
        · by_cases h : a₁ = a ∧ i₁ = i <;> simp [h]
        · intro i' _ hi'; simp [Matrix.one_apply_ne (show (a, i') ≠ (a, i) by simp [hi'])]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun i' _ ↦ ?_
        simp [Matrix.one_apply_ne (show (a', i') ≠ (a, i) by simp [ha'])]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun i' _ ↦ ?_
      simp [rzGate_apply, hb']
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  by_cases hai : a₁ = a₂ ∧ i₁ = i₂
  · rcases hai with ⟨rfl, rfl⟩
    have hsum : ∀ b : Bool,
        ∑ a : α, ∑ i : ι,
          (if a₁ = a ∧ i₁ = i then
            (if a₁ = a0 then Cslib.Quantum.pauliX b₁ b else if b₁ = b then 1 else 0) *
              rzGate (2 * φ) b b
          else 0) * cPiNot a0 (b, a, i) (b₂, a₁, i₁) =
        (if a₁ = a0 then Cslib.Quantum.pauliX b₁ b else if b₁ = b then 1 else 0) *
          rzGate (2 * φ) b b *
          (if a₁ = a0 then Cslib.Quantum.pauliX b b₂ else if b = b₂ then 1 else 0) := by
      intro b
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single i₁]
        · simp [cPiNot]
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; refine Finset.sum_eq_zero fun i _ ↦ ?_; simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum]
    by_cases ha0 : a₁ = a0 <;> cases b₁ <;> cases b₂ <;>
      simp [ha0, Cslib.Quantum.pauliX_apply, rzGate_apply]
  · have hne : (b₁, a₁, i₁) ≠ (b₂, a₂, i₂) := fun h ↦ hai ⟨by cases h; rfl, by cases h; rfl⟩
    rw [ite_eq_right fun h ↦ absurd h hne]
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h : a₁ = a ∧ i₁ = i
    · have h2 : ¬(a = a₂ ∧ i = i₂) := fun h2 ↦ hai ⟨h.1.trans h2.1, h.2.trans h2.2⟩
      simp [cPiNot, h2]
    · simp [h]

/-- `qsvtPhaseOp` is unitary. -/
theorem qsvtPhaseOp_mem_unitaryGroup {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    [DecidableEq ι] (a0 : α) (φ : ℝ) :
    qsvtPhaseOp (ι := ι) a0 φ ∈ Matrix.unitaryGroup (Bool × (α × ι)) ℂ := by
  have hc := cPiNot_mem_unitaryGroup (ι := ι) a0
  have hrz : rzGate (2 * φ) ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ) ∈
      Matrix.unitaryGroup (Bool × (α × ι)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change (rzGate (2 * φ) ⊗ₖ 1) * (rzGate (2 * φ) ⊗ₖ 1)ᴴ = 1
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp (rzGate_mem_unitaryGroup (2 * φ)),
      Matrix.one_kronecker_one]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hc hrz) hc

/-- Alternating QSVT core sequence (between the two signal-qubit Hadamards in Fig. 3,
`fig:qsvt-rh`): applies `U` first (rightmost), alternating `U` and `Uᴴ` interleaved with
`qsvtPhaseOp a0 (Φ k)`. -/
noncomputable def qsvtCore {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (a0 : α) (U : Matrix (α × ι) (α × ι) ℂ) :
    ∀ {d : ℕ}, (Fin d → ℝ) → Matrix (Bool × (α × ι)) (Bool × (α × ι)) ℂ
  | 0, _ => 1
  | d + 1, Φ =>
      qsvtPhaseOp a0 (Φ 0) *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ (if d % 2 = 0 then U else Uᴴ)) *
        qsvtCore a0 U (fun j ↦ Φ j.succ)

/-- Full Fig. 3 (`fig:qsvt-rh`, `main.tex:845-857`) QSVT circuit unitary `U_{init,Φ}` including the
signal-qubit Hadamard LCU extracting the real part of the QSVT polynomial. -/
noncomputable def qsvtCircuit {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (a0 : α) (U : Matrix (α × ι) (α × ι) ℂ) {d : ℕ} (Φ : Fin d → ℝ) :
    Matrix (Bool × (α × ι)) (Bool × (α × ι)) ℂ :=
  (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ)) *
    qsvtCore a0 U Φ *
    (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ))

/-- `qsvtCircuit` is unitary whenever `U` is unitary. -/
theorem qsvtCircuit_mem_unitaryGroup {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    [DecidableEq ι] (a0 : α) {U : Matrix (α × ι) (α × ι) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (α × ι) ℂ) {d : ℕ} (Φ : Fin d → ℝ) :
    qsvtCircuit a0 U Φ ∈ Matrix.unitaryGroup (Bool × (α × ι)) ℂ := by
  have hH : Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ) ∈
      Matrix.unitaryGroup (Bool × (α × ι)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ 1) * (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ 1)ᴴ = 1
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp hadamardMatrix_mem_unitaryGroup,
      Matrix.one_kronecker_one]
  have hcore : ∀ (k : ℕ) (Ψ : Fin k → ℝ),
      qsvtCore a0 U Ψ ∈ Matrix.unitaryGroup (Bool × (α × ι)) ℂ := by
    intro k
    induction k with
    | zero => intro _; exact Submonoid.one_mem _
    | succ k ih =>
      intro Ψ
      have hUk : (1 : Matrix Bool Bool ℂ) ⊗ₖ (if k % 2 = 0 then U else Uᴴ) ∈
          Matrix.unitaryGroup (Bool × (α × ι)) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]
        change (1 ⊗ₖ _) * (1 ⊗ₖ _)ᴴ = 1
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul]
        split_ifs
        · rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hU,
            Matrix.one_kronecker_one]
        · have hUh : Uᴴ * (Uᴴ)ᴴ = 1 := by
            rw [Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
            exact Matrix.mem_unitaryGroup_iff'.mp hU
          rw [hUh, Matrix.one_kronecker_one]
      exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (qsvtPhaseOp_mem_unitaryGroup a0 (Ψ 0)) hUk)
        (ih _)
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hH (hcore d Φ)) hH

/-- Fiberwise alternating product `E(Φ₀) W E(Φ₁) W ⋯`. -/
private noncomputable def qsvtFiberProd {α : Type*} [Fintype α] [DecidableEq α]
    (a0 : α) (W : Matrix α α ℂ) : ∀ {k : ℕ}, (Fin k → ℝ) → Matrix α α ℂ
  | 0, _ => 1
  | _ + 1, Ψ =>
      (Matrix.diagonal fun a ↦ if a = a0 then Complex.exp (Complex.I * (Ψ 0 : ℂ))
        else Complex.exp (Complex.I * (-(Ψ 0 : ℂ)))) * W *
        qsvtFiberProd a0 W (fun j ↦ Ψ j.succ)

/-- Single-fiber 2D invariant-subspace reduction for a Hermitian unitary `W` on `α` with
`W a0 a0 = x ∈ [-1, 1]`: applying alternating `e^{i φ_k (2 |a0⟩⟨a0| - I)} W` reproduces
`qsvtSeqR Φ x` on the `|a0⟩` subspace. -/
private lemma qsvt_fiber_matrix_entry {α : Type*} [Fintype α] [DecidableEq α] (a0 : α)
    {W : Matrix α α ℂ} (hW_u : W ∈ Matrix.unitaryGroup α ℂ) (hW_herm : W.IsHermitian)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hW00 : W a0 a0 = (x : ℂ))
    {d : ℕ} (Φ : Fin d → ℝ) :
    qsvtFiberProd a0 W Φ a0 a0 = qsvtSeqR Φ x false false := by
  let E : ℝ → Matrix α α ℂ := fun φ ↦
    Matrix.diagonal fun a ↦ if a = a0 then Complex.exp (Complex.I * (φ : ℂ))
      else Complex.exp (Complex.I * (-(φ : ℂ)))
  -- Basis vectors `u = |a0⟩` and `v = (W |a0⟩ - x |a0⟩) / √(1 - x²)` (or `0` if `|x| = 1`)
  set u : α → ℂ := fun a ↦ if a = a0 then 1 else 0
  set s : ℝ := Real.sqrt (1 - x ^ 2)
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs_sq : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x
  have hW_sq : W * W = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hW_u
    rw [Matrix.star_eq_conjTranspose, hW_herm.eq] at h
    exact h
  have hWu : W *ᵥ u = fun a ↦ W a a0 := by
    ext a; simp [Matrix.mulVec, dotProduct, u]
  set v : α → ℂ := fun a ↦ if s = 0 then 0 else ((s⁻¹ : ℝ) : ℂ) * (W a a0 - (x : ℂ) * u a)
  have hv0 : v a0 = 0 := by
    by_cases hs0 : s = 0 <;> simp [v, hs0, u, hW00]
  have hW_u_eq : W *ᵥ u = (x : ℂ) • u + (s : ℂ) • v := by
    ext a
    rw [hWu]
    by_cases hs0 : s = 0
    · have hx_sq : x ^ 2 = 1 := by nlinarith [hs_sq, hs0]
      have hcol : ∑ b : α, ‖W b a0‖ ^ 2 = 1 := by
        have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hW_u) a0) a0
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h1
        have hre := congrArg Complex.re h1
        rw [Complex.re_sum, Complex.one_re] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hmul : star (W b a0) * W b a0 = ((‖W b a0‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
        rw [hmul, Complex.ofReal_re]
      by_cases ha : a = a0
      · subst ha; simp [u, v, hs0, hW00]
      · have hzero : W a a0 = 0 := by
          have hle : ‖W a a0‖ ^ 2 + ‖W a0 a0‖ ^ 2 ≤ ∑ b : α, ‖W b a0‖ ^ 2 := by
            have hmem : a ∈ Finset.univ.erase a0 := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
            have h1 := Finset.single_le_sum (f := fun b ↦ ‖W b a0‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) hmem
            have h2 := Finset.add_sum_erase Finset.univ (fun b ↦ ‖W b a0‖ ^ 2) (Finset.mem_univ a0)
            linarith
          rw [hcol, hW00, Complex.norm_real, Real.norm_eq_abs, sq_abs, hx_sq] at hle
          have : ‖W a a0‖ = 0 := by nlinarith [norm_nonneg (W a a0)]
          exact norm_eq_zero.mp this
        simp [u, v, hs0, ha, hzero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, hs0, ↓reduceIte]
      have hcancel : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ hs0
      calc W a a0 = (x : ℂ) * u a + 1 * (W a a0 - (x : ℂ) * u a) := by ring
        _ = (x : ℂ) * u a + (s : ℂ) * (((s⁻¹ : ℝ) : ℂ) * (W a a0 - (x : ℂ) * u a)) := by
            rw [← mul_assoc, hcancel]
  have hW_v_eq : W *ᵥ v = (s : ℂ) • u + (-(x : ℂ)) • v := by
    by_cases hs0 : s = 0
    · have hv_zero : v = 0 := by ext a; simp [v, hs0]
      rw [hv_zero, hs0, Matrix.mulVec_zero, Complex.ofReal_zero, zero_smul, smul_zero, add_zero]
    · have hv_def : v = ((s⁻¹ : ℝ) : ℂ) • (W *ᵥ u - (x : ℂ) • u) := by
        ext a; simp [v, hs0, hWu]
      conv_lhs =>
        rw [hv_def, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
          Matrix.mulVec_mulVec, hW_sq, Matrix.one_mulVec, hW_u_eq]
      ext a
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      have hs_sqC : (s : ℂ) * (s : ℂ) = 1 - (x : ℂ) ^ 2 := by
        exact_mod_cast (by rw [← sq]; exact hs_sq : s * s = 1 - x ^ 2)
      have hcancel : ((s⁻¹ : ℝ) : ℂ) * (s : ℂ) = 1 := by
        exact_mod_cast inv_mul_cancel₀ hs0
      calc ((s⁻¹ : ℝ) : ℂ) * (u a - (x : ℂ) * ((x : ℂ) * u a + (s : ℂ) * v a))
          = ((s⁻¹ : ℝ) : ℂ) * ((1 - (x : ℂ) ^ 2) * u a) -
              ((s⁻¹ : ℝ) : ℂ) * (s : ℂ) * ((x : ℂ) * v a) := by ring
        _ = ((s⁻¹ : ℝ) : ℂ) * ((s : ℂ) * (s : ℂ) * u a) - 1 * ((x : ℂ) * v a) := by
            rw [← hs_sqC, hcancel]
        _ = (((s⁻¹ : ℝ) : ℂ) * (s : ℂ)) * ((s : ℂ) * u a) + -(x : ℂ) * v a := by ring
        _ = (s : ℂ) * u a + -(x : ℂ) * v a := by rw [hcancel, one_mul]
  have hE_u : ∀ φ : ℝ, E φ *ᵥ u = Complex.exp (Complex.I * (φ : ℂ)) • u := by
    intro φ; ext a
    by_cases ha : a = a0 <;> simp [E, u, ha, Matrix.mulVec_diagonal]
  have hE_v : ∀ φ : ℝ, E φ *ᵥ v = Complex.exp (Complex.I * (-(φ : ℂ))) • v := by
    intro φ; ext a
    by_cases ha : a = a0
    · subst ha; simp [E, hv0, Matrix.mulVec_diagonal]
    · simp [E, ha, Matrix.mulVec_diagonal]
  -- Induction proving `qsvtFiberProd a0 W Ψ *ᵥ u = (qsvtSeqR Ψ x false false) • u + ...`
  have hind : ∀ (k : ℕ) (Ψ : Fin k → ℝ),
      qsvtFiberProd a0 W Ψ *ᵥ u =
        qsvtSeqR Ψ x false false • u + qsvtSeqR Ψ x true false • v ∧
      qsvtFiberProd a0 W Ψ *ᵥ v =
        qsvtSeqR Ψ x false true • u + qsvtSeqR Ψ x true true • v := by
    intro k
    induction k with
    | zero =>
      intro Ψ
      simp [qsvtFiberProd, qsvtSeqR_zero]
    | succ k ih =>
      intro Ψ
      obtain ⟨ihu, ihv⟩ := ih (fun j ↦ Ψ j.succ)
      have hstep : ∀ (a b : ℂ),
          (E (Ψ 0) * W) *ᵥ (a • u + b • v) =
          ((rzGate (-2 * Ψ 0) * qspSignalR x) *ᵥ (fun r : Bool ↦ if r then b else a)) false • u +
          ((rzGate (-2 * Ψ 0) * qspSignalR x) *ᵥ (fun r : Bool ↦ if r then b else a)) true • v := by
        intro a b
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          hW_u_eq, hW_v_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          Matrix.mulVec_smul, Matrix.mulVec_smul, hE_u, hE_v]
        ext c
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, Fintype.sum_bool, rzGate_apply, qspSignalR_false_false,
          qspSignalR_false_true, qspSignalR_true_false, qspSignalR_true_true,
          ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, zero_mul, add_zero, zero_add]
        have hf : ((-(-2 * Ψ 0 / 2) : ℝ) : ℂ) = (Ψ 0 : ℂ) := by push_cast; ring
        have ht : ((-2 * Ψ 0 / 2 : ℝ) : ℂ) = -(Ψ 0 : ℂ) := by push_cast; ring
        rw [hf, ht]; ring
      constructor
      · rw [qsvtFiberProd, ← Matrix.mulVec_mulVec, ihu, hstep, qsvtSeqR_succ]
        congr 2
      · rw [qsvtFiberProd, ← Matrix.mulVec_mulVec, ihv, hstep, qsvtSeqR_succ]
        congr 2
  have h0 := congrFun (hind d Φ).1 a0
  simpa [Matrix.mulVec, dotProduct, u, hv0] using h0

/-- Exact `(false, a0)`-block formula for `qsvtCircuit` (`fig:qsvt-rh`, `main.tex:840-842`):
whenever `U` is a Hermitian unitary on `α × ι` that is block-diagonal in the data register `ι`
with `U (a0, i) (a0, i) = λ i ∈ [-1, 1]`, the `(false, a0)` block of `qsvtCircuit a0 U Φ` is
`diag(Re (qsvtSeqR Φ (λ i) false false))`. -/
theorem qsvtCircuit_block_eq_of_hermitian_blockDiag {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (a0 : α) {U : Matrix (α × ι) (α × ι) ℂ}
    (hU_u : U ∈ Matrix.unitaryGroup (α × ι) ℂ) (hU_herm : U.IsHermitian)
    (hU_diag : ∀ a b i j, i ≠ j → U (a, i) (b, j) = 0)
    (lam : ι → ℝ) (hlam : ∀ i, lam i ∈ Set.Icc (-1 : ℝ) 1)
    (hU_entry : ∀ i, U (a0, i) (a0, i) = (lam i : ℂ))
    {d : ℕ} (Φ : Fin d → ℝ) (i j : ι) :
    qsvtCircuit a0 U Φ (false, a0, i) (false, a0, j) =
      if i = j then (((qsvtSeqR Φ (lam i) false false).re : ℝ) : ℂ) else 0 := by
  -- Evaluate the two Hadamard gates on the signal qubit
  have hH_sand : qsvtCircuit a0 U Φ (false, a0, i) (false, a0, j) =
      (1 / 2 : ℂ) * (qsvtCore a0 U Φ (false, a0, i) (false, a0, j) +
        qsvtCore a0 U Φ (true, a0, i) (true, a0, j) +
        qsvtCore a0 U Φ (false, a0, i) (true, a0, j) +
        qsvtCore a0 U Φ (true, a0, i) (false, a0, j)) := by
    rw [qsvtCircuit, Matrix.mul_apply, Fintype.sum_prod_type]
    have hH0 : ∀ b : Bool, Cslib.Quantum.Gate.hadamardMatrix false b =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := fun b ↦ by
      cases b <;> simp [Cslib.Quantum.Gate.hadamardMatrix]
    have hH0' : ∀ b : Bool, Cslib.Quantum.Gate.hadamardMatrix b false =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := fun b ↦ by
      cases b <;> simp [Cslib.Quantum.Gate.hadamardMatrix]
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      have h : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
      have hc := congrArg Complex.ofReal h
      simpa using hc
    have hstep1 : ∀ b : Bool,
        ∑ p : α × ι, ((Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ)) *
          qsvtCore a0 U Φ) (false, a0, i) (b, p) *
          (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ))
            (b, p) (false, a0, j) =
        ((Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ)) *
          qsvtCore a0 U Φ) (false, a0, i) (b, a0, j) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      intro b
      rw [Finset.sum_eq_single (a0, j)]
      · simp [hH0']
      · intro p _ hp; simp [Matrix.one_apply_ne hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hstep2 : ∀ b : Bool,
        ((Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ)) *
          qsvtCore a0 U Φ) (false, a0, i) (b, a0, j) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (qsvtCore a0 U Φ (false, a0, i) (b, a0, j) +
            qsvtCore a0 U Φ (true, a0, i) (b, a0, j)) := by
      intro b
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      have hc : ∀ b' : Bool,
          ∑ p : α × ι, (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ))
              (false, a0, i) (b', p) * qsvtCore a0 U Φ (b', p) (b, a0, j) =
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * qsvtCore a0 U Φ (b', a0, i) (b, a0, j) := by
        intro b'
        rw [Finset.sum_eq_single (a0, i)]
        · simp [hH0]
        · intro p _ hp; simp [Matrix.one_apply_ne (Ne.symm hp)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hc false, hc true]; ring
    simp_rw [hstep1, hstep2, Fintype.sum_bool]
    linear_combination
      (qsvtCore a0 U Φ (false, a0, i) (false, a0, j) +
        qsvtCore a0 U Φ (true, a0, i) (true, a0, j) +
        qsvtCore a0 U Φ (false, a0, i) (true, a0, j) +
        qsvtCore a0 U Φ (true, a0, i) (false, a0, j)) * hsq
  -- `qsvtCore` is block-diagonal in `(b, i)` and equals `qsvtFiberProd` on each fiber
  let W_i : ι → Matrix α α ℂ := fun k ↦ Matrix.of fun a b ↦ U (a, k) (b, k)
  have hWi_herm : ∀ k, (W_i k).IsHermitian := fun k ↦ by
    ext a b
    have h := congrFun (congrFun hU_herm.eq (a, k)) (b, k)
    simpa [W_i, Matrix.conjTranspose_apply] using h
  have hWi_u : ∀ k, W_i k ∈ Matrix.unitaryGroup α ℂ := fun k ↦ by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU_u) (a, k)) (b, k)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.star_apply] at h ⊢
    have hcollapse : ∀ c : α,
        ∑ r : ι, U (a, k) (c, r) * star (U (b, k) (c, r)) =
        U (a, k) (c, k) * star (U (b, k) (c, k)) := fun c ↦ by
      rw [Finset.sum_eq_single k]
      · intro r _ hrk; simp [hU_diag a c k r (Ne.symm hrk)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hcollapse] at h
    by_cases hab : a = b <;> simpa [W_i, hab, Matrix.one_apply] using h
  let E_of : Bool → ℝ → Matrix α α ℂ := fun b φ ↦
    Matrix.diagonal fun a ↦
      if a = a0 then Complex.exp (Complex.I * ((if b then -φ else φ : ℝ) : ℂ))
      else Complex.exp (Complex.I * ((if b then φ else -φ : ℝ) : ℂ))
  have hcore_entry : ∀ (k : ℕ) (Ψ : Fin k → ℝ) (b₁ b₂ : Bool) (a₁ a₂ : α) (i₁ i₂ : ι),
      qsvtCore a0 U Ψ (b₁, a₁, i₁) (b₂, a₂, i₂) =
        if b₁ = b₂ ∧ i₁ = i₂ then
          qsvtFiberProd a0 (W_i i₁) (fun r ↦ if b₁ then -Ψ r else Ψ r) a₁ a₂
        else 0 := by
    intro k
    induction k with
    | zero =>
      intro Ψ b₁ b₂ a₁ a₂ i₁ i₂
      by_cases hbi : b₁ = b₂ ∧ i₁ = i₂
      · rcases hbi with ⟨rfl, rfl⟩
        by_cases ha : a₁ = a₂ <;> simp [qsvtCore, qsvtFiberProd, ha, Matrix.one_apply]
      · have hne : (b₁, a₁, i₁) ≠ (b₂, a₂, i₂) := fun h ↦ hbi ⟨by cases h; rfl, by cases h; rfl⟩
        simp [qsvtCore, hbi, Matrix.one_apply_ne hne]
    | succ k ih =>
      intro Ψ b₁ b₂ a₁ a₂ i₁ i₂
      rw [qsvtCore]
      have hU_eq : (if k % 2 = 0 then U else Uᴴ) = U := by
        split_ifs <;> [rfl; exact hU_herm.eq]
      rw [hU_eq, Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
      -- First collapse the `qsvtPhaseOp * (1 ⊗ U)` matrix product
      have hstep : ∀ (b' : Bool) (a' : α) (i' : ι),
          (qsvtPhaseOp (ι := ι) a0 (Ψ 0) * ((1 : Matrix Bool Bool ℂ) ⊗ₖ U))
            (b₁, a₁, i₁) (b', a', i') =
          if b₁ = b' ∧ i₁ = i' then
            (E_of b₁ (Ψ 0) a₁ a₁) * W_i i₁ a₁ a'
          else 0 := by
        intro b' a' i'
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single b₁]
        · rw [Finset.sum_eq_single a₁]
          · rw [Finset.sum_eq_single i₁]
            · simp only [qsvtPhaseOp_apply, ↓reduceIte, Matrix.kronecker_apply]
              by_cases hbi : b₁ = b' ∧ i₁ = i'
              · rcases hbi with ⟨rfl, rfl⟩
                cases b₁ <;> by_cases ha0 : a₁ = a0 <;> simp [E_of, W_i, ha0]
              · by_cases hb : b₁ = b'
                · subst hb
                  have hi : i₁ ≠ i' := fun hi ↦ hbi ⟨rfl, hi⟩
                  simp [hi, hU_diag a₁ a' i₁ i' hi]
                · simp [hbi, Matrix.one_apply_ne hb]
            · intro i'' _ hi''; simp [qsvtPhaseOp_apply, Ne.symm hi'']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a'' _ ha''; refine Finset.sum_eq_zero fun i'' _ ↦ ?_
            simp [qsvtPhaseOp_apply, Ne.symm ha'']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b'' _ hb''; refine Finset.sum_eq_zero fun a'' _ ↦ Finset.sum_eq_zero fun i'' _ ↦ ?_
          simp [qsvtPhaseOp_apply, Ne.symm hb'']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hstep, ih]
      by_cases hbi : b₁ = b₂ ∧ i₁ = i₂
      · rcases hbi with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single b₁]
        · rw [Finset.sum_comm]
          rw [Finset.sum_eq_single i₁]
          · simp only [↓reduceIte, and_self]
            rw [qsvtFiberProd, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun a' _ ↦ ?_
            congr 1
            rw [Matrix.mul_apply, Finset.sum_eq_single a₁]
            · cases b₁ <;> by_cases ha0 : a₁ = a0 <;> simp [E_of, ha0]
            · intro c _ hc; simp [Matrix.diagonal_apply_ne _ (Ne.symm hc)]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i' _ hi'; refine Finset.sum_eq_zero fun a' _ ↦ ?_; simp [Ne.symm hi']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b' _ hb'; refine Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun i' _ ↦ ?_
          simp [Ne.symm hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right fun h ↦ absurd h hbi]
        refine Finset.sum_eq_zero fun b' _ ↦ Finset.sum_eq_zero fun a' _ ↦
          Finset.sum_eq_zero fun i' _ ↦ ?_
        by_cases h1 : b₁ = b' ∧ i₁ = i'
        · have h2 : ¬(b' = b₂ ∧ i' = i₂) := fun h2 ↦ hbi ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
          simp [h2]
        · simp [h1]
  rw [hH_sand, hcore_entry, hcore_entry, hcore_entry, hcore_entry]
  by_cases hij : i = j
  · subst hij
    simp only [and_self, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, false_and, add_zero]
    have hpos := qsvt_fiber_matrix_entry a0 (hWi_u i) (hWi_herm i) (hlam i)
      (by simpa [W_i] using hU_entry i) Φ
    have hneg := qsvt_fiber_matrix_entry a0 (hWi_u i) (hWi_herm i) (hlam i)
      (by simpa [W_i] using hU_entry i) (fun r ↦ -Φ r)
    rw [hpos, hneg, qsvtSeqR_neg_phases]
    have hre : qsvtSeqR Φ (lam i) false false + star (qsvtSeqR Φ (lam i) false false) =
        2 * ((qsvtSeqR Φ (lam i) false false).re : ℂ) := by
      rw [Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [hre]; ring
  · simp [hij]

/-- **Main QSVT Real-Polynomial Block-Encoding Theorem** (`fig:qsvt-rh`, `main.tex:838-857`):
Given any Hermitian unitary `U` on `α × ι` that is block-diagonal in `ι` with `|a0⟩`-block
`diag(λ)` (`λ i ∈ [-1, 1]`), and any real definite-parity polynomial `P` of degree `≤ d` (`d ≥ 1`)
with `|P(x)| ≤ 1` on `[-1, 1]`, there exist `d` real QSVT phases `Φ : Fin d → ℝ` such that
`qsvtCircuit a0 U Φ` is unitary and its `(false, a0)`-block equals `diag(P(λ i))`. -/
theorem qsvt_real_poly_block_encoding {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    [DecidableEq ι] (a0 : α) {U : Matrix (α × ι) (α × ι) ℂ}
    (hU_u : U ∈ Matrix.unitaryGroup (α × ι) ℂ) (hU_herm : U.IsHermitian)
    (hU_diag : ∀ a b i j, i ≠ j → U (a, i) (b, j) = 0)
    (lam : ι → ℝ) (hlam : ∀ i, lam i ∈ Set.Icc (-1 : ℝ) 1)
    (hU_entry : ∀ i, U (a0, i) (a0, i) = (lam i : ℂ))
    {d : ℕ} (hd : 1 ≤ d) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ d) (hpar : HasParity d P)
    (hbd : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → |P.eval x| ≤ 1) :
    ∃ Φ : Fin d → ℝ,
      qsvtCircuit a0 U Φ ∈ Matrix.unitaryGroup (Bool × (α × ι)) ℂ ∧
      ∀ i j : ι, qsvtCircuit a0 U Φ (false, a0, i) (false, a0, j) =
        if i = j then ((P.eval (lam i) : ℝ) : ℂ) else 0 := by
  obtain ⟨Φ, hΦ⟩ := qsp_real_poly_exists hd P hdeg hpar hbd
  refine ⟨Φ, qsvtCircuit_mem_unitaryGroup a0 hU_u Φ, fun i j ↦ ?_⟩
  rw [qsvtCircuit_block_eq_of_hermitian_blockDiag a0 hU_u hU_herm hU_diag lam hlam hU_entry Φ i j]
  by_cases hij : i = j
  · subst hij; simp [hΦ (lam i) (hlam i)]
  · simp [hij]

/-- **QSVT Monomial Block-Encoding Theorem** (`main.tex:840-842`, `alg:prep-rh` step 4):
For every `β ≥ 1` and Hermitian block-diagonal unitary block-encoding `U` of `diag(λ)` with
`λ i ∈ [-1, 1]`, there exist `β` QSVT phase angles `Φ : Fin β → ℝ` such that `qsvtCircuit a0 U Φ`
is unitary and its `(false, a0)`-block equals `∑_i λ_i^β |i⟩⟨i|`. -/
theorem qsvt_monomial_block_encoding {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    [DecidableEq ι] (a0 : α) {U : Matrix (α × ι) (α × ι) ℂ}
    (hU_u : U ∈ Matrix.unitaryGroup (α × ι) ℂ) (hU_herm : U.IsHermitian)
    (hU_diag : ∀ a b i j, i ≠ j → U (a, i) (b, j) = 0)
    (lam : ι → ℝ) (hlam : ∀ i, lam i ∈ Set.Icc (-1 : ℝ) 1)
    (hU_entry : ∀ i, U (a0, i) (a0, i) = (lam i : ℂ))
    {β : ℕ} (hβ : 1 ≤ β) :
    ∃ Φ : Fin β → ℝ,
      qsvtCircuit a0 U Φ ∈ Matrix.unitaryGroup (Bool × (α × ι)) ℂ ∧
      ∀ i j : ι, qsvtCircuit a0 U Φ (false, a0, i) (false, a0, j) =
        if i = j then (((lam i) ^ β : ℝ) : ℂ) else 0 := by
  obtain ⟨Φ, hΦ⟩ := qsp_monomial_exists hβ
  refine ⟨Φ, qsvtCircuit_mem_unitaryGroup a0 hU_u Φ, fun i j ↦ ?_⟩
  rw [qsvtCircuit_block_eq_of_hermitian_blockDiag a0 hU_u hU_herm hU_diag lam hlam hU_entry Φ i j]
  by_cases hij : i = j
  · subst hij; simp [hΦ (lam i) (hlam i)]
  · simp [hij]

/-- Non-degenerate concrete witness for `qsvt_monomial_block_encoding` (`β = 3`, `1`-qubit
ancilla, `2`-state data register with distinct eigenvalues `λ = (0, 1/2)`). -/
theorem exists_qsvt_monomial_witness :
    ∃ (U : Matrix (Bool × Fin 2) (Bool × Fin 2) ℂ) (Φ : Fin 3 → ℝ),
      U ∈ Matrix.unitaryGroup (Bool × Fin 2) ℂ ∧
      U.IsHermitian ∧
      qsvtCircuit false U Φ ∈ Matrix.unitaryGroup (Bool × (Bool × Fin 2)) ℂ ∧
      qsvtCircuit false U Φ (false, false, 0) (false, false, 0) = 0 ∧
      qsvtCircuit false U Φ (false, false, 1) (false, false, 1) = (1 / 8 : ℂ) ∧
      qsvtCircuit false U Φ (false, false, 0) (false, false, 1) = 0 := by
  let lam : Fin 2 → ℝ := ![0, (1 / 2 : ℝ)]
  let U : Matrix (Bool × Fin 2) (Bool × Fin 2) ℂ :=
    Matrix.of fun ⟨a, i⟩ ⟨b, j⟩ ↦ if i = j then qspSignalR (lam i) a b else 0
  have hlam : ∀ i, lam i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> simp [lam]; norm_num
  have hU_herm : U.IsHermitian := by
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases hij : i = j
    · subst hij
      have hR := congrFun (congrFun (qspSignalR_isHermitian (lam i)).eq a) b
      simpa [U, Matrix.conjTranspose_apply] using hR
    · simp [U, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hU_u : U ∈ Matrix.unitaryGroup (Bool × Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [U, Matrix.star_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      have hcoll : ∀ c : Bool,
          ∑ k : Fin 2, (if i = k then qspSignalR (lam i) a c else 0) *
            star (if i = k then qspSignalR (lam i) b c else 0) =
          qspSignalR (lam i) a c * star (qspSignalR (lam i) b c) := fun c ↦ by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcoll]
      have hRu := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp
        (qspSignalR_mem_unitaryGroup (hlam i))) a) b
      simp only [Matrix.mul_apply, Matrix.star_apply] at hRu
      by_cases hab : a = b
      · subst hab; simpa using hRu
      · simp only [Matrix.one_apply_ne hab] at hRu
        simpa [Matrix.one_apply_ne (show (a, i) ≠ (b, i) by simp [hab])] using hRu
    · rw [Matrix.one_apply_ne (show (a, i) ≠ (b, j) by simp [hij])]
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij]
      · simp [hik]
  have hU_diag : ∀ a b i j, i ≠ j → U (a, i) (b, j) = 0 := fun a b i j hij ↦ by simp [U, hij]
  have hU_entry : ∀ i, U (false, i) (false, i) = (lam i : ℂ) := fun i ↦ by
    simp [U, qspSignalR_false_false]
  obtain ⟨Φ, hΦ_u, hΦ_blk⟩ := qsvt_monomial_block_encoding (α := Bool) (ι := Fin 2) false
    hU_u hU_herm hU_diag lam hlam hU_entry (β := 3) (by omega)
  refine ⟨U, Φ, hU_u, hU_herm, hΦ_u, ?_, ?_, ?_⟩
  · simpa [lam] using hΦ_blk 0 0
  · rw [hΦ_blk 1 1]; simp [lam]; norm_num
  · simpa using hΦ_blk 0 1

end QSVTCircuit

end Papers.arxiv_2509_16777
