module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Orive, Joaquín Sánchez-Lara,
   Daniel Seco, "Optimal polynomial approximants and orthogonal polynomials on the unit circle.
   An electrostatic approach", arXiv:2507.15488, https://arxiv.org/abs/2507.15488. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15488.GeneralizedJacobiNonHermitian

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-Kind Function and Electrostatic Partner Polynomial for Generalized Jacobi OPUC

Constructs the second-kind Cauchy integral `G_n(z)` (`\eqref{WnABn}`), the polynomial
electrostatic partner `S_n(z)` of degree at most `m - 1`, and the semi-classical second-order
differential equation `A φ_n'' + B_n φ_n' = C_n φ_n + S_n` (`\eqref{SODE}`) from Section 4 of
*Optimal polynomial approximants and orthogonal polynomials on the unit circle. An electrostatic
approach* (`arXiv:2507.15488`).

## Main declarations

* `Papers.«arxiv-2507.15488».genJacobiSecondKind`,
  `Papers.«arxiv-2507.15488».electrostaticPartnerPoly`,
  `Papers.«arxiv-2507.15488».natDegree_electrostaticPartnerPoly_le`,
  `Papers.«arxiv-2507.15488».partner_ode_eval_zero_of_root`,
  `Papers.«arxiv-2507.15488».partner_ode`
-/

namespace Papers.arxiv_2507_15488

open Polynomial MeasureTheory Filter
open scoped Topology

public section
noncomputable section

private lemma natDegree_prod_X_sub_C_le {ι : Type*} (s : Finset ι) (c : ι → ℂ) :
    (∏ j ∈ s, (X - C (c j))).natDegree ≤ s.card :=
  (natDegree_prod_le _ _).trans
    ((Finset.sum_le_card_nsmul s (fun j ↦ (X - C (c j)).natDegree) 1 fun _ _ ↦ by simp).trans_eq
      (by simp))

private lemma natDegree_semiClassicalA_le {m : ℕ} (a : Fin m → Circle) :
    (semiClassicalA a).natDegree ≤ m + 1 := by
  rw [semiClassicalA_def]
  have h1 : (X : ℂ[X]).natDegree ≤ 1 := natDegree_X_le
  have h2 := natDegree_prod_X_sub_C_le Finset.univ (fun j : Fin m ↦ (a j : ℂ))
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  have := natDegree_mul_le (p := (X : ℂ[X])) (q := ∏ j : Fin m, (X - C (a j : ℂ)))
  omega

private lemma natDegree_semiClassicalB_le {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ)
    (n : ℕ) : (semiClassicalB a α n).natDegree ≤ m := by
  rw [semiClassicalB_def]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · have h1 := natDegree_mul_le (p := C (-((n : ℂ) + ∑ j : Fin m, (α j : ℂ))))
      (q := ∏ j : Fin m, (X - C (a j : ℂ)))
    have h2 := natDegree_prod_X_sub_C_le Finset.univ (fun j : Fin m ↦ (a j : ℂ))
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    rw [natDegree_C, zero_add] at h1; exact h1.trans h2
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    have h1 := natDegree_mul_le (p := C (2 * (α j : ℂ)) * X)
      (q := ∏ r ∈ Finset.univ.erase j, (X - C (a r : ℂ)))
    have h2 : (C (2 * (α j : ℂ)) * X).natDegree ≤ 1 :=
      (natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; exact natDegree_X_le)
    have h3 := natDegree_prod_X_sub_C_le (Finset.univ.erase j) (fun r : Fin m ↦ (a r : ℂ))
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at h3
    have hpos : 1 ≤ m := Fin.pos j
    omega

theorem semiClassicalA_eval_ne_zero {m : ℕ} (a : Fin m → Circle) {z : ℂ} (hz0 : z ≠ 0)
    (hza : ∀ j : Fin m, z ≠ (a j : ℂ)) : (semiClassicalA a).eval z ≠ 0 := by
  rw [semiClassicalA_def, eval_mul, eval_X, eval_prod]
  exact mul_ne_zero hz0 (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
    simpa [eval_sub, eval_X, eval_C] using sub_ne_zero.mpr (hza j))

private lemma semiClassical_logDeriv_eq {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) (n : ℕ)
    {z : ℂ} (hz0 : z ≠ 0) (hza : ∀ j : Fin m, z ≠ (a j : ℂ)) :
    (semiClassicalB a α n).eval z / (semiClassicalA a).eval z =
      -((n : ℂ) + ∑ j : Fin m, (α j : ℂ)) / z +
        ∑ j : Fin m, (2 * (α j : ℂ)) / (z - (a j : ℂ)) := by
  have hP : (∏ j : Fin m, (z - (a j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hza j)
  rw [semiClassicalB_def, semiClassicalA_def]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_prod, eval_finsetSum, eval_sub, add_div]
  congr 1
  · field_simp [hz0, hP]
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfac := Finset.mul_prod_erase Finset.univ (fun r : Fin m ↦ z - (a r : ℂ))
      (Finset.mem_univ j)
    have hsub : z - (a j : ℂ) ≠ 0 := sub_ne_zero.mpr (hza j)
    have herase : (∏ r ∈ Finset.univ.erase j, (z - (a r : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ sub_ne_zero.mpr (hza r)
    rw [← hfac]; field_simp [hz0, hsub, herase]

theorem semiClassical_add_deriv_B_div {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) (n : ℕ)
    {z : ℂ} (hz0 : z ≠ 0) (hza : ∀ j : Fin m, z ≠ (a j : ℂ)) :
    ((semiClassicalA a).derivative.eval z + (semiClassicalB a α n).eval z) /
        (2 * (semiClassicalA a).eval z) =
      (((-(n : ℝ) - ∑ j : Fin m, α j + 1) / 2 : ℝ) : ℂ) / z +
        ∑ j : Fin m, ((α j + 1 / 2 : ℝ) : ℂ) / (z - (a j : ℂ)) := by
  have hA : (semiClassicalA a).eval z ≠ 0 := semiClassicalA_eval_ne_zero a hz0 hza
  have hA_eq : semiClassicalA a = C (1 : ℂ) * ∏ i : Fin (m + 1),
      (X - C (Fin.cons (0 : ℂ) (fun j : Fin m ↦ (a j : ℂ)) i)) := by
    rw [semiClassicalA_def, map_one, one_mul, Fin.prod_univ_succ]
    simp [Fin.cons_zero, Fin.cons_succ]
  have hA_div : (semiClassicalA a).derivative.eval z / (semiClassicalA a).eval z =
      z⁻¹ + ∑ j : Fin m, (z - (a j : ℂ))⁻¹ := by
    rw [eval_derivative_div_eval_split_poly one_ne_zero hA_eq (Fin.cases hz0 hza),
      Fin.sum_univ_succ]
    simp [Fin.cons_zero, Fin.cons_succ]
  have hB_div := semiClassical_logDeriv_eq a α n hz0 hza
  rw [show ((semiClassicalA a).derivative.eval z + (semiClassicalB a α n).eval z) /
        (2 * (semiClassicalA a).eval z) =
      ((semiClassicalA a).derivative.eval z / (semiClassicalA a).eval z +
        (semiClassicalB a α n).eval z / (semiClassicalA a).eval z) / 2 by field_simp [hA],
    hA_div, hB_div, add_div, add_div, add_div, ← add_assoc, add_right_comm (z⁻¹ / 2), add_assoc]
  congr 1
  · push_cast; field_simp [hz0]; ring
  · rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : z - (a j : ℂ) ≠ 0 := sub_ne_zero.mpr (hza j)
    push_cast; field_simp [hsub]; ring

/-- Second-kind Cauchy integral function associated to `φ_n` for `genJacobiMeasure a α`. -/
def genJacobiSecondKind {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ∮ t in C(0, 1), (t - z)⁻¹ *
    ((opucPhi (genJacobiMeasure a α) n).eval t *
      ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ))))

/-- Definitional unfolding of `genJacobiSecondKind`. -/
theorem genJacobiSecondKind_def {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) (n : ℕ) (z : ℂ) :
    genJacobiSecondKind a α n z =
      ∮ t in C(0, 1), (t - z)⁻¹ *
        ((opucPhi (genJacobiMeasure a α) n).eval t *
          ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) :=
  (rfl)

private lemma circleIntegrable_opucPhi_weight {m : ℕ} {a : Fin m → Circle}
    (ha : Function.Injective a) {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j) (n : ℕ) :
    CircleIntegrable (fun t ↦ (opucPhi (genJacobiMeasure a α) n).eval t *
      ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) 0 1 :=
  circleIntegrable_mul_weight ha hα n (opucPhi (genJacobiMeasure a α) n).continuous.continuousOn

private lemma hasDerivAt_genJacobiSecondKind {m : ℕ} {a : Fin m → Circle}
    (ha : Function.Injective a) {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j) (n : ℕ)
    {z : ℂ} (hz : z ∉ Metric.sphere (0 : ℂ) 1) :
    HasDerivAt (genJacobiSecondKind a α n)
      (∮ t in C(0, 1), (t - z) ^ (-2 : ℤ) *
        ((opucPhi (genJacobiMeasure a α) n).eval t *
          ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ))))) z :=
  Complex.hasDerivAt_circleIntegral_sub_inv_smul (circleIntegrable_opucPhi_weight ha hα n)
    (by simpa [abs_one] using hz)

private lemma hasDerivAt_genJacobiSecondKind_deriv {m : ℕ} {a : Fin m → Circle}
    (ha : Function.Injective a) {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j) (n : ℕ)
    {z : ℂ} (hz : z ∉ Metric.sphere (0 : ℂ) 1) :
    HasDerivAt
      (fun w ↦ ∮ t in C(0, 1), (t - w) ^ (-2 : ℤ) *
        ((opucPhi (genJacobiMeasure a α) n).eval t *
          ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))))
      ((2 : ℂ) * ∮ t in C(0, 1), (t - z) ^ (-3 : ℤ) *
        ((opucPhi (genJacobiMeasure a α) n).eval t *
          ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ))))) z := by
  have hz' : z ∉ Metric.sphere (0 : ℂ) |1| := by simpa [abs_one] using hz
  simpa only [smul_eq_mul, show (-2 : ℤ) - 1 = -3 by norm_num, Int.cast_neg, Int.cast_ofNat,
    neg_neg] using Complex.hasDerivAt_circleIntegral_sub_zpow_smul (n := -2)
      (circleIntegrable_opucPhi_weight ha hα n) hz'

/-- Polynomial difference quotient `(Q(X) - Q(t)) / (X - t)`. -/
def polyDiffQuo (Q : ℂ[X]) (t : ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range (Q.natDegree + 1),
    C (Q.coeff k) * ∑ i ∈ Finset.range k, C (t ^ (k - 1 - i)) * X ^ i

/-- Desingularized kernel polynomial `K(X, t)` generating `S_n` (`\eqref{SODE}`). -/
def partnerKernelPoly {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) (n : ℕ) (t : ℂ) : ℂ[X] :=
  let φ_n := opucPhi (genJacobiMeasure a α) n
  let A := semiClassicalA a
  let B_n := semiClassicalB a α n
  φ_n * C (φ_n.eval t) * polyDiffQuo (polyDiffQuo A t) t +
    φ_n * C (φ_n.eval t) * polyDiffQuo B_n t +
    C (φ_n.eval t) * polyDiffQuo (A * φ_n.derivative) t -
    C ((A * φ_n.derivative).eval t) * polyDiffQuo φ_n t

private lemma poly_eq_sum_C_mul_X_pow (Q : ℂ[X]) :
    Q = ∑ k ∈ Finset.range (Q.natDegree + 1), C (Q.coeff k) * X ^ k := by
  ext d; rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hd
  · rfl
  · exact coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (not_lt.mp hd))

private lemma mul_polyDiffQuo (Q : ℂ[X]) (t : ℂ) :
    (X - C t) * polyDiffQuo Q t = Q - C (Q.eval t) := by
  have hmon : ∀ k : ℕ, (X - C t) * ∑ i ∈ Finset.range k, C (t ^ (k - 1 - i)) * X ^ i =
      X ^ k - C (t ^ k) := fun k ↦ by
    cases k with
    | zero => simp
    | succ k' =>
      rw [Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.range (k' + 1),
          (X - C t) * (C (t ^ (k' + 1 - 1 - i)) * X ^ i) =
            C (t ^ (k' + 1 - (i + 1))) * X ^ (i + 1) -
              C (t ^ (k' + 1 - i)) * X ^ i := fun i hi ↦ by
        have hik : i ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show k' + 1 - 1 - i = k' - i by omega, show k' + 1 - (i + 1) = k' - i by omega,
          show k' + 1 - i = (k' - i) + 1 by omega, pow_succ (X : ℂ[X]), pow_succ t, map_mul]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun i ↦ C (t ^ (k' + 1 - i)) * X ^ i)]
      simp
  rw [polyDiffQuo, Finset.mul_sum]
  have h1 : ∀ k ∈ Finset.range (Q.natDegree + 1),
      (X - C t) * (C (Q.coeff k) * ∑ i ∈ Finset.range k, C (t ^ (k - 1 - i)) * X ^ i) =
        C (Q.coeff k) * X ^ k - C (Q.coeff k * t ^ k) := fun k _ ↦ by
    rw [mul_left_comm, hmon, mul_sub, map_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← poly_eq_sum_C_mul_X_pow Q, ← map_sum]
  congr 2; conv_rhs => rw [poly_eq_sum_C_mul_X_pow Q]; simp [eval_finsetSum]

private lemma mul_sq_polyDiffQuo2 (Q : ℂ[X]) (t : ℂ) :
    (X - C t) ^ 2 * polyDiffQuo (polyDiffQuo Q t) t =
      Q - C (Q.eval t) - C (Q.derivative.eval t) * (X - C t) := by
  have hev : (polyDiffQuo Q t).eval t = Q.derivative.eval t := by
    have hd := congrArg (fun p : ℂ[X] ↦ p.derivative.eval t) (mul_polyDiffQuo Q t)
    simpa [derivative_mul] using hd
  rw [sq, mul_assoc, mul_polyDiffQuo, hev, mul_sub, mul_polyDiffQuo]; ring

private lemma natDegree_polyDiffQuo_le (Q : ℂ[X]) (t : ℂ) :
    (polyDiffQuo Q t).natDegree ≤ Q.natDegree := by
  rw [polyDiffQuo]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hk_le : k ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine (natDegree_mul_le).trans ?_; rw [natDegree_C, zero_add]
  refine (natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_).trans hk_le
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_C, zero_add, natDegree_X_pow]; exact (Finset.mem_range.mp hi).le

private lemma continuous_coeff_monDiffQuo (k d : ℕ) :
    Continuous fun t : ℂ ↦ (∑ i ∈ Finset.range k, C (t ^ (k - 1 - i)) * X ^ i).coeff d := by
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  split_ifs
  · exact continuous_pow (k - 1 - i)
  · exact continuous_const

private lemma continuous_coeff_polyDiffQuo (Q : ℂ[X]) (d : ℕ) :
    Continuous fun t : ℂ ↦ (polyDiffQuo Q t).coeff d := by
  simp only [polyDiffQuo, finsetSum_coeff]
  exact continuous_finsetSum _ fun k _ ↦ by
    simp only [coeff_C_mul]; exact continuous_const.mul (continuous_coeff_monDiffQuo k d)

private lemma natDegree_partnerKernelPoly_le {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ)
    (n : ℕ) (t : ℂ) : (partnerKernelPoly a α n t).natDegree ≤ n + m + 1 := by
  have hφ : (opucPhi (genJacobiMeasure a α) n).natDegree = n :=
    natDegree_eq_of_degree_eq_some (degree_opucPhi _ n)
  have hA : (semiClassicalA a).natDegree ≤ m + 1 := natDegree_semiClassicalA_le a
  have hB : (semiClassicalB a α n).natDegree ≤ m := natDegree_semiClassicalB_le a α n
  have hφc : (opucPhi (genJacobiMeasure a α) n *
      C ((opucPhi (genJacobiMeasure a α) n).eval t)).natDegree ≤ n :=
    (natDegree_mul_le).trans (by rw [natDegree_C, add_zero, hφ])
  rw [partnerKernelPoly]
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)
  · refine (natDegree_mul_le).trans ?_
    have h2 := (natDegree_polyDiffQuo_le _ t).trans ((natDegree_polyDiffQuo_le _ t).trans hA)
    omega
  · refine (natDegree_mul_le).trans ?_
    have h2 := (natDegree_polyDiffQuo_le (semiClassicalB a α n) t).trans hB
    omega
  · refine (natDegree_mul_le).trans ?_
    rw [natDegree_C, zero_add]
    have h2 := (natDegree_polyDiffQuo_le _ t).trans
      (natDegree_mul_le (p := semiClassicalA a)
        (q := (opucPhi (genJacobiMeasure a α) n).derivative))
    have h3 : (opucPhi (genJacobiMeasure a α) n).derivative.natDegree ≤ n :=
      (natDegree_derivative_le _).trans (by omega)
    omega
  · refine (natDegree_mul_le).trans ?_
    rw [natDegree_C, zero_add]
    have h2 := (natDegree_polyDiffQuo_le (opucPhi (genJacobiMeasure a α) n) t).trans hφ.le
    omega

private lemma continuous_coeff_partnerKernelPoly {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ)
    (n d : ℕ) : Continuous fun t : ℂ ↦ (partnerKernelPoly a α n t).coeff d := by
  let φ_n := opucPhi (genJacobiMeasure a α) n
  let A := semiClassicalA a; let B_n := semiClassicalB a α n
  have hmul : ∀ (P : ℂ[X]) (g : ℂ → ℂ[X]), (∀ e, Continuous fun t ↦ (g t).coeff e) →
      Continuous fun t ↦ (P * g t).coeff d := fun P g hg ↦ by
    have h : (fun t ↦ (P * g t).coeff d) =
        fun t ↦ ∑ ab ∈ Finset.antidiagonal d, P.coeff ab.1 * (g t).coeff ab.2 := by
      ext t; exact coeff_mul P (g t) d
    rw [h]; exact continuous_finsetSum _ fun ab _ ↦ continuous_const.mul (hg ab.2)
  have h1 : Continuous fun t ↦
      (φ_n * C (φ_n.eval t) * polyDiffQuo (polyDiffQuo A t) t).coeff d := by
    simp_rw [mul_assoc]
    refine hmul φ_n _ fun e ↦ ?_
    simp only [coeff_C_mul]
    refine φ_n.continuous.mul ?_
    have hdd : (fun t : ℂ ↦ (polyDiffQuo (polyDiffQuo A t) t).coeff e) =
        fun t ↦ ∑ k ∈ Finset.range (A.natDegree + 1),
          (polyDiffQuo A t).coeff k *
            (∑ i ∈ Finset.range k, C (t ^ (k - 1 - i)) * X ^ i).coeff e := by
      ext t; rw [polyDiffQuo, finsetSum_coeff]; simp only [coeff_C_mul]
      refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right
        (natDegree_polyDiffQuo_le A t) 1)) fun k _ hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hk), zero_mul]
    rw [hdd]
    exact continuous_finsetSum _ fun k _ ↦
      (continuous_coeff_polyDiffQuo A k).mul (continuous_coeff_monDiffQuo k e)
  have h2 : Continuous fun t ↦ (φ_n * C (φ_n.eval t) * polyDiffQuo B_n t).coeff d := by
    simp_rw [mul_assoc]
    exact hmul φ_n _ fun e ↦ by
      simp only [coeff_C_mul]; exact φ_n.continuous.mul (continuous_coeff_polyDiffQuo B_n e)
  have h3 : Continuous fun t ↦ (C (φ_n.eval t) * polyDiffQuo (A * φ_n.derivative) t).coeff d := by
    simp only [coeff_C_mul]; exact φ_n.continuous.mul (continuous_coeff_polyDiffQuo _ d)
  have h4 : Continuous fun t ↦ (C ((A * φ_n.derivative).eval t) * polyDiffQuo φ_n t).coeff d := by
    simp only [coeff_C_mul]
    exact (A * φ_n.derivative).continuous.mul (continuous_coeff_polyDiffQuo _ d)
  simp only [partnerKernelPoly, coeff_sub, coeff_add]
  exact ((h1.add h2).add h3).sub h4

/-- Electrostatic partner polynomial `S_n` of degree at most `m - 1`. -/
def electrostaticPartnerPoly {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) (n : ℕ) : ℂ[X] :=
  ∑ d ∈ Finset.range (n + m + 2),
    C (∮ t in C(0, 1), (partnerKernelPoly a α n t).coeff d *
      ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) * X ^ d

/-- Definitional unfolding of `electrostaticPartnerPoly`. -/
theorem electrostaticPartnerPoly_def {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ) (n : ℕ) :
    electrostaticPartnerPoly a α n =
      ∑ d ∈ Finset.range (n + m + 2),
        C (∮ t in C(0, 1), (partnerKernelPoly a α n t).coeff d *
          ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) * X ^ d :=
  (rfl)

private lemma eval_electrostaticPartnerPoly {m : ℕ} {a : Fin m → Circle}
    (ha : Function.Injective a) {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j) (n : ℕ)
    (z : ℂ) :
    (electrostaticPartnerPoly a α n).eval z =
      ∮ t in C(0, 1), (partnerKernelPoly a α n t).eval z *
        ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ))) := by
  rw [electrostaticPartnerPoly_def, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  have hint_d : ∀ d ∈ Finset.range (n + m + 2),
      CircleIntegrable (fun t : ℂ ↦ ((partnerKernelPoly a α n t).coeff d * z ^ d) *
        ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) 0 1 := fun d _ ↦
    circleIntegrable_mul_weight ha hα n
      ((continuous_coeff_partnerKernelPoly a α n d).mul continuous_const).continuousOn
  have hmul : ∀ d ∈ Finset.range (n + m + 2),
      (∮ t in C(0, 1), (partnerKernelPoly a α n t).coeff d *
        ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) * z ^ d =
      ∮ t in C(0, 1), ((partnerKernelPoly a α n t).coeff d * z ^ d) *
        ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ))) := fun d _ ↦ by
    rw [mul_comm _ (z ^ d), ← circleIntegral.integral_const_mul]
    exact circleIntegral.integral_congr zero_le_one fun t _ ↦ by ring
  rw [Finset.sum_congr rfl hmul, ← circleIntegral.integral_fun_sum hint_d]
  refine circleIntegral.integral_congr zero_le_one fun t _ ↦ ?_
  rw [← Finset.sum_mul]; congr 1
  conv_rhs => rw [poly_eq_sum_C_mul_X_pow (partnerKernelPoly a α n t)]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine (Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right
    (natDegree_partnerKernelPoly_le a α n t) 1)) fun d _ hd ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hd
  rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hd), zero_mul]

private lemma integral_eq_sub_of_hasDerivAt_off_finset {f f' : ℝ → ℂ} :
    ∀ (k : ℕ) {a b : ℝ} (_hab : a ≤ b) (s : Finset ℝ),
      (s.filter (· ∈ Set.Ioo a b)).card ≤ k → ContinuousOn f (Set.Icc a b) →
      (∀ x ∈ Set.Ioo a b, x ∉ s → HasDerivAt f (f' x) x) →
      IntervalIntegrable f' volume a b → ∫ x in a..b, f' x = f b - f a
  | k, a, b, hab, s, hcard, hcont, hderiv, hint => by
    let t := s.filter (· ∈ Set.Ioo a b)
    by_cases ht : t = ∅
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
        (fun x hx ↦ hderiv x hx fun hxs ↦ by
          have : x ∈ t := Finset.mem_filter.mpr ⟨hxs, hx⟩; simp [ht] at this) hint
    · let c₀ := t.min' (Finset.nonempty_iff_ne_empty.mpr ht)
      have hc₀ : c₀ ∈ s ∧ c₀ ∈ Set.Ioo a b := Finset.mem_filter.mp (Finset.min'_mem t _)
      have hac : a ≤ c₀ := hc₀.2.1.le; have hcb : c₀ ≤ b := hc₀.2.2.le
      have hiL : IntervalIntegrable f' volume a c₀ := hint.mono_set
        (by rw [Set.uIcc_of_le hac, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc le_rfl hcb)
      have hiR : IntervalIntegrable f' volume c₀ b := hint.mono_set
        (by rw [Set.uIcc_of_le hcb, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc hac le_rfl)
      have hleft : ∫ x in a..c₀, f' x = f c₀ - f a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac
          (hcont.mono (Set.Icc_subset_Icc le_rfl hcb))
          (fun x hx ↦ hderiv x ⟨hx.1, hx.2.trans hc₀.2.2⟩ fun hxs ↦
            (Finset.min'_le t x
              (Finset.mem_filter.mpr ⟨hxs, hx.1, hx.2.trans hc₀.2.2⟩)).not_gt hx.2)
          hiL
      have hsub_le : s.filter (· ∈ Set.Ioo c₀ b) ⊆ t := fun x hx ↦
        let ⟨h1, h2⟩ := Finset.mem_filter.mp hx
        Finset.mem_filter.mpr ⟨h1, hc₀.2.1.trans h2.1, h2.2⟩
      have hsub : s.filter (· ∈ Set.Ioo c₀ b) ⊂ t :=
        (Finset.ssubset_iff_of_subset hsub_le).mpr
          ⟨c₀, Finset.min'_mem t _, by simp [Finset.mem_filter]⟩
      have hlt : (s.filter (· ∈ Set.Ioo c₀ b)).card < k :=
        (Finset.card_lt_card hsub).trans_le hcard
      cases k with
      | zero => omega
      | succ k' =>
        have hright := integral_eq_sub_of_hasDerivAt_off_finset k' hcb s (Nat.lt_succ_iff.mp hlt)
          (hcont.mono (Set.Icc_subset_Icc hac le_rfl))
          (fun x hx ↦ hderiv x ⟨hc₀.2.1.trans hx.1, hx.2⟩) hiR
        rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR, hleft, hright]; ring

private lemma continuous_sub_mul_norm_rpow (c : ℂ) {r : ℝ} (hr : -1 < r) :
    Continuous fun t : ℂ ↦ (t - c) * ((‖t - c‖ ^ r : ℝ) : ℂ) := by
  rw [continuous_iff_continuousAt]; intro t
  by_cases htc : t = c
  · subst htc
    have hnorm : Filter.Tendsto (fun x : ℂ ↦ ‖(x - t) * ((‖x - t‖ ^ r : ℝ) : ℂ)‖)
        (𝓝 t) (𝓝 0) := by
      have heq : (fun x : ℂ ↦ ‖(x - t) * ((‖x - t‖ ^ r : ℝ) : ℂ)‖) =
          fun x : ℂ ↦ ‖x - t‖ ^ (1 + r) := by
        ext x
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        by_cases hx : x = t
        · subst hx; simp [Real.zero_rpow (by linarith : 1 + r ≠ 0)]
        · have hpos : 0 < ‖x - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
          rw [Real.rpow_add hpos, Real.rpow_one]
      have h0 : (0 : ℝ) = ‖t - t‖ ^ (1 + r) := by
        simp [Real.zero_rpow (by linarith : 1 + r ≠ 0)]
      rw [heq, h0]
      exact ContinuousAt.rpow_const
        ((continuous_id.sub continuous_const).norm.continuousAt) (Or.inr (by linarith))
    have htend := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    change Filter.Tendsto (fun x : ℂ ↦ (x - t) * ((‖x - t‖ ^ r : ℝ) : ℂ)) (𝓝 t)
      (𝓝 ((t - t) * ((‖t - t‖ ^ r : ℝ) : ℂ)))
    simpa [sub_self] using htend
  · exact ((continuous_id.sub continuous_const).continuousAt).mul
      (Complex.continuous_ofReal.continuousAt.comp (ContinuousAt.rpow_const
        ((continuous_id.sub continuous_const).norm.continuousAt)
        (Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr htc)))))

private lemma hasDerivAt_branchPowerFactor (a₀ : Circle) (α₀ : ℝ) {θ : ℝ}
    (hlo : -Real.pi < θ) (hhi : θ < Real.pi) (hne : circleMap 0 1 θ ≠ (a₀ : ℂ)) :
    HasDerivAt (branchPowerFactor a₀ α₀)
      ((2 * (α₀ : ℂ) * (circleMap 0 1 θ - (a₀ : ℂ))⁻¹ - (α₀ : ℂ) * (circleMap 0 1 θ)⁻¹) *
        branchPowerFactor a₀ α₀ (circleMap 0 1 θ))
      (circleMap 0 1 θ) := by
  let t := circleMap 0 1 θ; let τ := Complex.arg (a₀ : ℂ)
  let u := Complex.exp (-Complex.I * (τ / 2))
  have ht_slit : t ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    simp only [t, circleMap, zero_add, Complex.ofReal_one, one_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    by_cases h0 : θ = 0
    · subst h0; left; simp
    · right; rcases lt_or_gt_of_ne h0 with h | h
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt h hlo).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi h hhi).ne'
  have hw_slit : (t - (a₀ : ℂ)) * u ∈ Complex.slitPlane := by
    rw [show t = circleMap 0 1 θ from rfl, coe_eq_circleMap_arg a₀, circleMap_sub_rot,
      Complex.mem_slitPlane_iff]
    right
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
    have hτ := Complex.arg_mem_Ioc (a₀ : ℂ)
    have hneτ : θ ≠ τ := fun h ↦ hne (by rw [coe_eq_circleMap_arg a₀, h])
    have hs1 : Real.sin ((θ - τ) / 2) ≠ 0 := by
      rcases lt_or_gt_of_ne hneτ with h | h
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hlo, hτ.2])).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hhi, hτ.1])).ne'
    exact mul_ne_zero (mul_ne_zero two_ne_zero hs1)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hf1 : HasDerivAt (fun x : ℂ ↦ (x - (a₀ : ℂ)) * u) u t := by
    simpa using ((hasDerivAt_id t).sub_const (a₀ : ℂ)).mul_const u
  have hlog1 : HasDerivAt (fun x : ℂ ↦ Complex.log ((x - (a₀ : ℂ)) * u)) (t - (a₀ : ℂ))⁻¹ t := by
    refine (hf1.clog hw_slit).congr_deriv ?_
    have hu : u ≠ 0 := Complex.exp_ne_zero _
    have hs : t - (a₀ : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hu, hs]
  have h1 := ((hlog1.add_const (Complex.I * (τ / 2))).const_mul (2 * (α₀ : ℂ))).cexp
  have hlog2 : HasDerivAt Complex.log t⁻¹ t := by simpa using (hasDerivAt_id t).clog ht_slit
  have h2 := (hlog2.const_mul (-(α₀ : ℂ))).cexp
  have hfun : branchPowerFactor a₀ α₀ =
      (fun x ↦ Complex.exp (2 * (α₀ : ℂ) *
        (Complex.log ((x - (a₀ : ℂ)) * u) + Complex.I * (τ / 2)))) *
      (fun x ↦ Complex.exp (-(α₀ : ℂ) * Complex.log x)) := by
    ext x; rw [Pi.mul_apply, branchPowerFactor_def]
  rw [hfun]
  exact (h1.mul h2).congr_deriv (by simp only [Pi.mul_apply]; ring)

private lemma hasDerivAt_A_mul_genJacobiWeightC {m : ℕ} (a : Fin m → Circle) (α : Fin m → ℝ)
    (n : ℕ) {θ : ℝ} (hlo : -Real.pi < θ) (hhi : θ < Real.pi)
    (hne : ∀ j : Fin m, circleMap 0 1 θ ≠ (a j : ℂ)) :
    HasDerivAt (fun z ↦ (semiClassicalA a).eval z * genJacobiWeightC a α n z)
      (((semiClassicalA a).derivative.eval (circleMap 0 1 θ) +
          (semiClassicalB a α n).eval (circleMap 0 1 θ)) *
        genJacobiWeightC a α n (circleMap 0 1 θ))
      (circleMap 0 1 θ) := by
  let t := circleMap 0 1 θ
  have ht_ne : t ≠ 0 := by simp [t]
  have hprod : HasDerivAt (fun z ↦ ∏ j : Fin m, branchPowerFactor (a j) (α j) z)
      ((∑ j : Fin m, (2 * (α j : ℂ) * (t - (a j : ℂ))⁻¹ - (α j : ℂ) * t⁻¹)) *
        ∏ j : Fin m, branchPowerFactor (a j) (α j) t) t := by
    refine (HasDerivAt.fun_finsetProd (u := Finset.univ)
      fun j _ ↦ hasDerivAt_branchPowerFactor (a j) (α j) hlo hhi (hne j)).congr_deriv ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfac := Finset.mul_prod_erase Finset.univ
      (fun r : Fin m ↦ branchPowerFactor (a r) (α r) t) (Finset.mem_univ j)
    rw [← hfac, smul_eq_mul]; ring
  have hpow : HasDerivAt (fun z : ℂ ↦ z ^ (-(n : ℤ))) ((-(n : ℂ) * t⁻¹) * t ^ (-(n : ℤ))) t := by
    refine (hasDerivAt_zpow (-(n : ℤ)) t (Or.inl ht_ne)).congr_deriv ?_
    rw [sub_eq_add_neg, zpow_add₀ ht_ne, zpow_neg_one]; push_cast; ring
  have hW : HasDerivAt (genJacobiWeightC a α n)
      (((-((n : ℂ) + ∑ j : Fin m, (α j : ℂ)) / t +
          ∑ j : Fin m, (2 * (α j : ℂ)) / (t - (a j : ℂ)))) *
        genJacobiWeightC a α n t) t := by
    have hfun : genJacobiWeightC a α n =
        (fun z : ℂ ↦ z ^ (-(n : ℤ))) * fun z ↦ ∏ j : Fin m, branchPowerFactor (a j) (α j) z := by
      ext z; rw [Pi.mul_apply, genJacobiWeightC_def]
    rw [hfun]
    refine (hpow.mul hprod).congr_deriv ?_
    simp only [Pi.mul_apply, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul]
    ring
  refine (((semiClassicalA a).hasDerivAt t).mul hW).congr_deriv ?_
  have hB : (semiClassicalA a).eval t *
      (-((n : ℂ) + ∑ j : Fin m, (α j : ℂ)) / t + ∑ j : Fin m, (2 * (α j : ℂ)) / (t - (a j : ℂ))) =
      (semiClassicalB a α n).eval t := by
    rw [← semiClassical_logDeriv_eq a α n ht_ne hne,
      mul_div_cancel₀ _ (semiClassicalA_eval_ne_zero a ht_ne hne)]
  linear_combination hB * genJacobiWeightC a α n t

private lemma circleIntegral_ibp_identity {m : ℕ} {a : Fin m → Circle}
    (ha : Function.Injective a) {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j) (n : ℕ)
    {z : ℂ} (hz : z ∉ Metric.sphere (0 : ℂ) 1) :
    (∮ t in C(0, 1),
      (((semiClassicalA a).derivative.eval t + (semiClassicalB a α n).eval t) *
          ((opucPhi (genJacobiMeasure a α) n).eval t / (t - z)) +
        (semiClassicalA a).eval t *
          (((opucPhi (genJacobiMeasure a α) n).derivative.eval t * (t - z) -
            (opucPhi (genJacobiMeasure a α) n).eval t) / (t - z) ^ 2)) *
        ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) = 0 := by
  let μ := genJacobiMeasure a α; let φ_n := opucPhi μ n
  let A := semiClassicalA a; let B_n := semiClassicalB a α n
  let G : ℂ → ℂ := fun t ↦ A.eval t * ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ))) *
    (φ_n.eval t / (t - z))
  let g' : ℂ → ℂ := fun t ↦
    (A.derivative.eval t + B_n.eval t) * (φ_n.eval t / (t - z)) +
      A.eval t * ((φ_n.derivative.eval t * (t - z) - φ_n.eval t) / (t - z) ^ 2)
  let G' : ℂ → ℂ := fun t ↦ g' t * ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))
  have hsub_ne : ∀ t ∈ Metric.sphere (0 : ℂ) 1, t - z ≠ 0 := fun t ht ↦
    sub_ne_zero.mpr fun h ↦ hz (h ▸ ht)
  have hF_cont : Continuous fun θ : ℝ ↦ G (circleMap 0 1 θ) := by
    have hAw : Continuous fun θ : ℝ ↦
        A.eval (circleMap 0 1 θ) * (genJacobiWeight a α (circleMap 0 1 θ) : ℂ) := by
      have heq : (fun θ : ℝ ↦
            A.eval (circleMap 0 1 θ) * (genJacobiWeight a α (circleMap 0 1 θ) : ℂ)) =
          fun θ ↦ circleMap 0 1 θ * ∏ j : Fin m,
            ((circleMap 0 1 θ - (a j : ℂ)) *
              ((‖circleMap 0 1 θ - (a j : ℂ)‖ ^ (2 * α j) : ℝ) : ℂ)) := by
        ext θ
        simp only [A, semiClassicalA_def, eval_mul, eval_X, eval_prod, eval_sub, eval_C,
          genJacobiWeight_def, Complex.ofReal_prod, ← Finset.prod_mul_distrib, mul_assoc]
      rw [heq]
      exact (continuous_circleMap 0 1).mul (continuous_finsetProd _ fun j _ ↦
        (continuous_sub_mul_norm_rpow (a j : ℂ) (by linarith [hα j])).comp
          (continuous_circleMap 0 1))
    have hrest : Continuous fun θ : ℝ ↦ (circleMap 0 1 θ) ^ (-(n : ℤ)) *
        (φ_n.eval (circleMap 0 1 θ) / (circleMap 0 1 θ - z)) :=
      ((continuous_circleMap 0 1).zpow₀ _ fun _ ↦ Or.inl (by simp)).mul
        ((φ_n.continuous.comp (continuous_circleMap 0 1)).div
          ((continuous_circleMap 0 1).sub continuous_const)
          fun θ ↦ hsub_ne _ (circleMap_mem_sphere 0 zero_le_one θ))
    have heq : (fun θ : ℝ ↦ G (circleMap 0 1 θ)) = fun θ ↦
        (A.eval (circleMap 0 1 θ) * (genJacobiWeight a α (circleMap 0 1 θ) : ℂ)) *
          ((circleMap 0 1 θ) ^ (-(n : ℤ)) *
            (φ_n.eval (circleMap 0 1 θ) / (circleMap 0 1 θ - z))) := by
      ext θ; dsimp only [G]; ring
    rw [heq]; exact hAw.mul hrest
  let S : Finset ℝ := Finset.univ.image fun j : Fin m ↦ Complex.arg (a j : ℂ)
  have hper : Function.Periodic (fun θ : ℝ ↦ deriv (circleMap 0 1) θ • G' (circleMap 0 1 θ))
      (2 * Real.pi) := fun θ ↦ by
    simp only [deriv_circleMap, periodic_circleMap 0 1 θ]
  have hg'_cont : ContinuousOn g' (Metric.sphere (0 : ℂ) 1) :=
    ((A.derivative.continuous.add B_n.continuous).continuousOn.mul
      (φ_n.continuous.continuousOn.div (continuousOn_id.sub continuousOn_const) hsub_ne)).add
      (A.continuous.continuousOn.mul
        (((φ_n.derivative.continuous.continuousOn.mul
          (continuousOn_id.sub continuousOn_const)).sub φ_n.continuous.continuousOn).div
          ((continuousOn_id.sub continuousOn_const).pow 2)
          fun t ht ↦ pow_ne_zero 2 (hsub_ne t ht)))
  have hint_0 : IntervalIntegrable (fun θ : ℝ ↦ deriv (circleMap 0 1) θ • G' (circleMap 0 1 θ))
      volume 0 (2 * Real.pi) :=
    (circleIntegrable_mul_weight ha hα n hg'_cont).out
  have hint_pi : IntervalIntegrable (fun θ : ℝ ↦ deriv (circleMap 0 1) θ • G' (circleMap 0 1 θ))
      volume (-Real.pi) Real.pi := by
    have h0' := (hper.intervalIntegrable_iff (t₁ := -Real.pi) (t₂ := 0)).mpr
      (by simpa using hint_0)
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using h0'
  have hderiv : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, θ ∉ S →
      HasDerivAt (fun x ↦ G (circleMap 0 1 x))
        (deriv (circleMap 0 1) θ • G' (circleMap 0 1 θ)) θ := by
    intro θ hθ hθS
    have hne_c : ∀ j : Fin m, circleMap 0 1 θ ≠ (a j : ℂ) := fun j h ↦ hθS (Finset.mem_image.mpr
      ⟨j, Finset.mem_univ j, by
        have h2 : (Circle.exp θ : ℂ) = (a j : ℂ) := by simpa [circleMap, Circle.coe_exp] using h
        exact (congrArg Complex.arg h2).symm.trans (Circle.arg_exp hθ.1 hθ.2.le)⟩)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_Ioo.sdiff S.finite_toSet.isClosed) θ ⟨hθ, by simpa using hθS⟩
    have havoid : ∀ j : Fin m, Complex.arg (a j : ℂ) ∉ Set.Ioo (θ - δ) (θ + δ) := fun j hj ↦ by
      have hm : Complex.arg (a j : ℂ) ∈ Metric.ball θ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
      exact (hball hm).2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
    have hlo_δ : -Real.pi ≤ θ - δ := by
      by_contra hlt; push Not at hlt
      exact (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith [hθ.1]⟩)).1.1.ne rfl
    have hhi_δ : θ + δ ≤ Real.pi := by
      by_contra hlt; push Not at hlt
      exact (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hθ.2], by linarith⟩)).1.2.ne rfl
    let ph₀ : Circle := genJacobiPhase a α (Circle.exp θ)
    have hloc : (fun x : ℝ ↦ G (circleMap 0 1 x)) =ᶠ[𝓝 θ]
        fun x ↦ (ph₀ : ℂ)⁻¹ *
          ((A.eval (circleMap 0 1 x) * genJacobiWeightC a α n (circleMap 0 1 x)) *
            (φ_n.eval (circleMap 0 1 x) / (circleMap 0 1 x - z))) := by
      filter_upwards [Metric.ball_mem_nhds θ hδ] with x hx
      have hx_ioo : x ∈ Set.Ioo (-Real.pi) Real.pi := (hball hx).1
      have hxb : x ∈ Set.Ioo (θ - δ) (θ + δ) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx; exact ⟨by linarith, by linarith⟩
      have hx_ne : ∀ j : Fin m, Circle.exp x ≠ a j := fun j h ↦ havoid j (by
        rw [← congrArg (fun c : Circle ↦ Complex.arg (c : ℂ)) h,
          Circle.arg_exp hx_ioo.1 hx_ioo.2.le]; exact hxb)
      have hx1 : Circle.exp x ≠ -1 := fun h ↦ hx_ioo.2.ne (by
        have := congrArg (fun c : Circle ↦ Complex.arg (c : ℂ)) h
        rw [Circle.arg_exp hx_ioo.1 hx_ioo.2.le] at this; simpa using this)
      have hph : genJacobiPhase a α (Circle.exp x) = ph₀ :=
        genJacobiPhase_const_on_arc a α hlo_δ hhi_δ havoid hxb ⟨by linarith, by linarith⟩
      have hdiv := genJacobiWeightC_div_phase_eq a α n hx1 hx_ne
      rw [hph, div_eq_inv_mul] at hdiv
      have hcirc : circleMap 0 1 x = (Circle.exp x : ℂ) := by simp [circleMap, Circle.coe_exp]
      dsimp only [G]; rw [hcirc, ← hdiv]; ring
    have hQ : HasDerivAt (fun t : ℂ ↦ φ_n.eval t / (t - z))
        ((φ_n.derivative.eval (circleMap 0 1 θ) * (circleMap 0 1 θ - z) -
          φ_n.eval (circleMap 0 1 θ)) / (circleMap 0 1 θ - z) ^ 2) (circleMap 0 1 θ) := by
      convert (φ_n.hasDerivAt (circleMap 0 1 θ)).div
        ((hasDerivAt_id (circleMap 0 1 θ)).sub_const z)
        (hsub_ne _ (circleMap_mem_sphere 0 zero_le_one θ)) using 1 <;> [rfl; simp]
    have hchain := (((hasDerivAt_A_mul_genJacobiWeightC a α n hθ.1 hθ.2 hne_c).mul hQ).comp θ
      (hasDerivAt_circleMap 0 1 θ)).const_mul (ph₀ : ℂ)⁻¹
    refine (hchain.congr_of_eventuallyEq hloc).congr_deriv ?_
    have hθ1 : Circle.exp θ ≠ -1 := fun h ↦ hθ.2.ne (by
      have := congrArg (fun c : Circle ↦ Complex.arg (c : ℂ)) h
      rw [Circle.arg_exp hθ.1 hθ.2.le] at this; simpa using this)
    have hdivθ := genJacobiWeightC_div_phase_eq a α n hθ1 fun j h ↦
      hne_c j (by simpa [circleMap, Circle.coe_exp] using congrArg ((↑) : Circle → ℂ) h)
    have hcircθ : (Circle.exp θ : ℂ) = circleMap 0 1 θ := by simp [circleMap, Circle.coe_exp]
    rw [hcircθ, div_eq_inv_mul] at hdivθ
    simp only [deriv_circleMap, smul_eq_mul, G', g']
    calc _ = (circleMap 0 1 θ * Complex.I) *
            (((A.derivative.eval (circleMap 0 1 θ) + B_n.eval (circleMap 0 1 θ)) *
                (φ_n.eval (circleMap 0 1 θ) / (circleMap 0 1 θ - z)) +
              A.eval (circleMap 0 1 θ) *
                ((φ_n.derivative.eval (circleMap 0 1 θ) * (circleMap 0 1 θ - z) -
                  φ_n.eval (circleMap 0 1 θ)) / (circleMap 0 1 θ - z) ^ 2)) *
              ((ph₀ : ℂ)⁻¹ * genJacobiWeightC a α n (circleMap 0 1 θ))) := by ring
      _ = _ := by rw [hdivθ]
  have hibp := integral_eq_sub_of_hasDerivAt_off_finset S.card (by linarith [Real.pi_pos]) S
    (Finset.card_filter_le _ _) hF_cont.continuousOn hderiv hint_pi
  have hper_int : (∫ θ in (-Real.pi)..Real.pi, deriv (circleMap 0 1) θ • G' (circleMap 0 1 θ)) =
      ∫ θ in 0..2 * Real.pi, deriv (circleMap 0 1) θ • G' (circleMap 0 1 θ) := by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
      hper.intervalIntegral_add_eq (-Real.pi) 0
  have hpi : circleMap 0 1 Real.pi = circleMap 0 1 (-Real.pi) := by
    simp [circleMap, Complex.exp_neg]
  change (∮ t in C(0, 1), G' t) = 0
  rw [circleIntegral, ← hper_int, hibp, hpi, sub_self]

/-- Fundamental partner-polynomial identity on `ℂ \ sphere 0 1`:
`S_n(z) = A(z)(φ_n(z) \hat{φ_n}'(z) - φ_n'(z) \hat{φ_n}(z)) - B_n(z) φ_n(z) \hat{φ_n}(z)`. -/
theorem electrostaticPartnerPoly_eval_eq {m : ℕ} {a : Fin m → Circle}
    (ha : Function.Injective a) {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j) (n : ℕ)
    {z : ℂ} (hz : z ∉ Metric.sphere (0 : ℂ) 1) :
    (electrostaticPartnerPoly a α n).eval z =
      (semiClassicalA a).eval z *
        ((opucPhi (genJacobiMeasure a α) n).eval z *
          deriv (genJacobiSecondKind a α n) z -
          (opucPhi (genJacobiMeasure a α) n).derivative.eval z *
            genJacobiSecondKind a α n z) -
      (semiClassicalB a α n).eval z *
        (opucPhi (genJacobiMeasure a α) n).eval z *
        genJacobiSecondKind a α n z := by
  let μ := genJacobiMeasure a α; let φ_n := opucPhi μ n
  let A := semiClassicalA a; let B_n := semiClassicalB a α n
  rw [(hasDerivAt_genJacobiSecondKind ha hα n hz).deriv, eval_electrostaticPartnerPoly ha hα n z,
    genJacobiSecondKind_def]
  have hsub_ne : ∀ t ∈ Metric.sphere (0 : ℂ) 1, t - z ≠ 0 := fun t ht ↦
    sub_ne_zero.mpr fun h ↦ hz (h ▸ ht)
  let I1 : ℂ := ∮ t in C(0, 1), (t - z) ^ (-2 : ℤ) *
    (φ_n.eval t * ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ))))
  let I0 : ℂ := ∮ t in C(0, 1), (t - z)⁻¹ *
    (φ_n.eval t * ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ))))
  have h1 : CircleIntegrable (fun t : ℂ ↦
      (A.eval z * φ_n.eval z * (t - z) ^ (-2 : ℤ) * φ_n.eval t) *
        ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) 0 1 :=
    circleIntegrable_mul_weight ha hα n
      ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).zpow₀ (-2)
        fun t ht ↦ Or.inl (hsub_ne t ht))).mul φ_n.continuous.continuousOn)
  have h2 : CircleIntegrable (fun t : ℂ ↦
      ((A.eval z * φ_n.derivative.eval z + B_n.eval z * φ_n.eval z) * (t - z)⁻¹ * φ_n.eval t) *
        ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) 0 1 :=
    circleIntegrable_mul_weight ha hα n
      ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ hsub_ne)).mul
        φ_n.continuous.continuousOn)
  have h12 : CircleIntegrable (fun t : ℂ ↦
      (A.eval z * φ_n.eval z * (t - z) ^ (-2 : ℤ) * φ_n.eval t -
        (A.eval z * φ_n.derivative.eval z + B_n.eval z * φ_n.eval z) * (t - z)⁻¹ * φ_n.eval t) *
        ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) 0 1 :=
    circleIntegrable_mul_weight ha hα n
      (((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).zpow₀ (-2)
        fun t ht ↦ Or.inl (hsub_ne t ht))).mul φ_n.continuous.continuousOn).sub
      ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ hsub_ne)).mul
        φ_n.continuous.continuousOn))
  have hibp_int : CircleIntegrable (fun t : ℂ ↦
      (φ_n.eval z * ((A.derivative.eval t + B_n.eval t) * (φ_n.eval t / (t - z)) +
        A.eval t * ((φ_n.derivative.eval t * (t - z) - φ_n.eval t) / (t - z) ^ 2))) *
        ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) 0 1 :=
    circleIntegrable_mul_weight ha hα n
      (continuousOn_const.mul (((A.derivative.continuous.add B_n.continuous).continuousOn.mul
        (φ_n.continuous.continuousOn.div (continuousOn_id.sub continuousOn_const) hsub_ne)).add
        (A.continuous.continuousOn.mul
          (((φ_n.derivative.continuous.continuousOn.mul
            (continuousOn_id.sub continuousOn_const)).sub φ_n.continuous.continuousOn).div
            ((continuousOn_id.sub continuousOn_const).pow 2)
            fun t ht ↦ pow_ne_zero 2 (hsub_ne t ht)))))
  have hrhs : A.eval z * (φ_n.eval z * I1 - φ_n.derivative.eval z * I0) -
      B_n.eval z * φ_n.eval z * I0 =
      ∮ t in C(0, 1), ((A.eval z * φ_n.eval z * (t - z) ^ (-2 : ℤ) * φ_n.eval t -
        (A.eval z * φ_n.derivative.eval z + B_n.eval z * φ_n.eval z) * (t - z)⁻¹ * φ_n.eval t) *
        ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) := by
    have ha1 : A.eval z * φ_n.eval z * I1 =
        ∮ t in C(0, 1), (A.eval z * φ_n.eval z * (t - z) ^ (-2 : ℤ) * φ_n.eval t) *
          ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ))) := by
      dsimp [I1]; rw [← circleIntegral.integral_const_mul]
      exact circleIntegral.integral_congr zero_le_one fun _ _ ↦ by ring
    have ha2 : (A.eval z * φ_n.derivative.eval z + B_n.eval z * φ_n.eval z) * I0 =
        ∮ t in C(0, 1), ((A.eval z * φ_n.derivative.eval z + B_n.eval z * φ_n.eval z) *
          (t - z)⁻¹ * φ_n.eval t) * ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ))) := by
      dsimp [I0]; rw [← circleIntegral.integral_const_mul]
      exact circleIntegral.integral_congr zero_le_one fun _ _ ↦ by ring
    calc A.eval z * (φ_n.eval z * I1 - φ_n.derivative.eval z * I0) -
          B_n.eval z * φ_n.eval z * I0
        = A.eval z * φ_n.eval z * I1 -
            (A.eval z * φ_n.derivative.eval z + B_n.eval z * φ_n.eval z) * I0 := by ring
      _ = _ := by
          rw [ha1, ha2, ← circleIntegral.integral_sub h1 h2]
          exact circleIntegral.integral_congr zero_le_one fun _ _ ↦ by ring
  have hzero : (∮ t in C(0, 1),
      (φ_n.eval z * ((A.derivative.eval t + B_n.eval t) * (φ_n.eval t / (t - z)) +
        A.eval t * ((φ_n.derivative.eval t * (t - z) - φ_n.eval t) / (t - z) ^ 2))) *
        ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) = 0 := by
    have hmul : (∮ t in C(0, 1),
        (φ_n.eval z * ((A.derivative.eval t + B_n.eval t) * (φ_n.eval t / (t - z)) +
          A.eval t * ((φ_n.derivative.eval t * (t - z) - φ_n.eval t) / (t - z) ^ 2))) *
          ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) =
        φ_n.eval z * (∮ t in C(0, 1),
          ((A.derivative.eval t + B_n.eval t) * (φ_n.eval t / (t - z)) +
            A.eval t * ((φ_n.derivative.eval t * (t - z) - φ_n.eval t) / (t - z) ^ 2)) *
            ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) := by
      rw [← circleIntegral.integral_const_mul]
      exact circleIntegral.integral_congr zero_le_one fun _ _ ↦ by ring
    rw [hmul, circleIntegral_ibp_identity ha hα n hz, mul_zero]
  change _ = A.eval z * (φ_n.eval z * I1 - φ_n.derivative.eval z * I0) -
    B_n.eval z * φ_n.eval z * I0
  rw [hrhs]
  have hadd := circleIntegral.integral_add h12 hibp_int
  rw [hzero, add_zero] at hadd
  rw [← hadd]
  refine circleIntegral.integral_congr zero_le_one fun t ht ↦ ?_
  have htz : t - z ≠ 0 := hsub_ne t (by simpa [abs_one] using ht)
  have hdq_A2 := congrArg (eval z) (mul_sq_polyDiffQuo2 A t)
  have hdq_B := congrArg (eval z) (mul_polyDiffQuo B_n t)
  have hdq_Af := congrArg (eval z) (mul_polyDiffQuo (A * φ_n.derivative) t)
  have hdq_f := congrArg (eval z) (mul_polyDiffQuo φ_n t)
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow] at hdq_A2 hdq_B hdq_Af hdq_f
  have hker : (partnerKernelPoly a α n t).eval z * (t - z) ^ 2 =
      (A.eval z * φ_n.eval z * φ_n.eval t - φ_n.eval z * A.eval t * φ_n.eval t) +
        (φ_n.eval z * (A.derivative.eval t + B_n.eval t) * φ_n.eval t +
          φ_n.eval z * A.eval t * φ_n.derivative.eval t -
          (A.eval z * φ_n.derivative.eval z + B_n.eval z * φ_n.eval z) *
            φ_n.eval t) * (t - z) := by
    rw [partnerKernelPoly]; simp only [eval_sub, eval_add, eval_mul, eval_C]
    calc _ = φ_n.eval z * φ_n.eval t * ((z - t) ^ 2 * (polyDiffQuo (polyDiffQuo A t) t).eval z) +
              φ_n.eval z * φ_n.eval t * (z - t) * ((z - t) * (polyDiffQuo B_n t).eval z) +
              φ_n.eval t * (z - t) * ((z - t) * (polyDiffQuo (A * φ_n.derivative) t).eval z) -
              (A.eval t * φ_n.derivative.eval t) * (z - t) *
                ((z - t) * (polyDiffQuo φ_n t).eval z) := by ring
      _ = _ := by rw [hdq_A2, hdq_B, hdq_Af, hdq_f]; ring
  rw [← add_mul]; congr 1
  have hpow : (t - z) ^ (-2 : ℤ) = ((t - z) ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast]
  rw [hpow]; field_simp [htz]; linear_combination hker

private lemma natDegree_le_of_norm_eval_le {P : ℂ[X]} {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z : ℂ, 2 ≤ ‖z‖ → ‖P.eval z‖ ≤ C * ‖z‖ ^ d) : P.natDegree ≤ d := by
  by_contra hd
  have hd_lt : d < P.natDegree := not_le.mp hd
  have hP0 : P ≠ 0 := fun h0 ↦ by subst h0; simp at hd_lt
  let N := P.natDegree; let S := ∑ k ∈ Finset.range N, ‖P.coeff k‖
  have hlc : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hP0)
  let R := max 2 ((2 * (C + S) + 1) / ‖P.leadingCoeff‖)
  have hR2 : 2 ≤ R := le_max_left _ _; have hR : 0 < R := by linarith
  have hnormR : ‖(R : ℂ)‖ = R := by simp [hR.le]
  have hsplit : P.eval (R : ℂ) =
      P.leadingCoeff * (R : ℂ) ^ N + ∑ k ∈ Finset.range N, P.coeff k * (R : ℂ) ^ k := by
    conv_lhs => rw [poly_eq_sum_C_mul_X_pow P, eval_finsetSum, Finset.sum_range_succ]
    simp only [eval_mul, eval_C, eval_pow, eval_X, add_comm]; rfl
  have hsum_ub : ‖∑ k ∈ Finset.range N, P.coeff k * (R : ℂ) ^ k‖ ≤ S * R ^ (N - 1) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦ by
      rw [norm_mul, norm_pow, hnormR]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith)
        (Nat.le_pred_of_lt (Finset.mem_range.mp hk))) (norm_nonneg _)).trans_eq
      (Finset.sum_mul _ _ _).symm)
  have hrev := norm_sub_le (P.eval (R : ℂ)) (∑ k ∈ Finset.range N, P.coeff k * (R : ℂ) ^ k)
  rw [hsplit, add_sub_cancel_right, norm_mul, norm_pow, hnormR, ← hsplit] at hrev
  have hboundR := hbound (R : ℂ) (by rwa [hnormR]); rw [hnormR] at hboundR
  have hC_ub : C * R ^ d ≤ C * R ^ (N - 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.le_pred_of_lt hd_lt)) hC
  have hbig : C + S < ‖P.leadingCoeff‖ * R := by
    have h1 := (div_le_iff₀ hlc).mp (le_max_right 2 ((2 * (C + S) + 1) / ‖P.leadingCoeff‖))
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hpow : R ^ N = R * R ^ (N - 1) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
  nlinarith [pow_pos hR (N - 1)]

private lemma sub_inv_eq_geom_rem {t z : ℂ} (hz : z ≠ 0) (htz : t ≠ z) :
    ∀ n : ℕ, (t - z)⁻¹ =
      -(∑ k ∈ Finset.range n, t ^ k / z ^ (k + 1)) + t ^ n / (z ^ n * (t - z))
  | 0 => by simp
  | n + 1 => by
    rw [sub_inv_eq_geom_rem hz htz n, Finset.sum_range_succ]
    field_simp [hz, sub_ne_zero.mpr htz]; ring

private lemma sub_inv_sq_eq_geom_rem {t z : ℂ} (hz : z ≠ 0) (htz : t ≠ z) :
    ∀ n : ℕ, (t - z) ^ (-2 : ℤ) =
      (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ) * t ^ k / z ^ (k + 2)) +
        t ^ n * (((n + 1 : ℕ) : ℂ) * z - (n : ℂ) * t) / (z ^ (n + 1) * (t - z) ^ 2)
  | 0 => by
    rw [Finset.sum_range_zero, zero_add, show (-2 : ℤ) = -(2 : ℕ) by norm_num, zpow_neg,
      zpow_natCast]
    push_cast; field_simp [hz, sub_ne_zero.mpr htz]; ring
  | n + 1 => by
    rw [sub_inv_sq_eq_geom_rem hz htz n, Finset.sum_range_succ]
    push_cast; field_simp [hz, sub_ne_zero.mpr htz]; ring

private lemma poly_norm_eval_le_const_mul_pow (P : ℂ[X]) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → ‖P.eval z‖ ≤ K * ‖z‖ ^ P.natDegree := by
  let K : ℝ := ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖
  refine ⟨K, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun z hz ↦ ?_⟩
  conv_lhs => rw [poly_eq_sum_C_mul_X_pow P, eval_finsetSum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦ ?_).trans_eq
    (Finset.sum_mul _ _ _).symm)
  simp only [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (norm_nonneg _)

private lemma norm_secondKind_and_deriv_le {m : ℕ} {a : Fin m → Circle}
    (ha : Function.Injective a) {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j) (n : ℕ) :
    ∃ C₀ ≥ 0, ∃ C₁ ≥ 0, ∀ z : ℂ, 2 ≤ ‖z‖ →
      ‖genJacobiSecondKind a α n z‖ ≤ C₀ * (‖z‖ ^ (n + 1))⁻¹ ∧
      ‖deriv (genJacobiSecondKind a α n) z‖ ≤ C₁ * (‖z‖ ^ (n + 2))⁻¹ := by
  let φ_n := opucPhi (genJacobiMeasure a α) n
  let M : ℝ := ∫ θ in 0..2 * Real.pi,
    ‖φ_n.eval (circleMap 0 1 θ) * (genJacobiWeight a α (circleMap 0 1 θ) : ℂ)‖
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ norm_nonneg _
  have hint_norm : IntervalIntegrable (fun θ : ℝ ↦
      ‖φ_n.eval (circleMap 0 1 θ) * (genJacobiWeight a α (circleMap 0 1 θ) : ℂ)‖)
      volume 0 (2 * Real.pi) :=
    (circleIntegrable_opucPhi_weight ha hα n).norm.congr fun θ _ ↦ by
      set t := circleMap 0 1 θ
      have ht : ‖t‖ = 1 := by simp [t]
      change ‖φ_n.eval t * ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))‖ = _
      rw [← mul_assoc, norm_mul, norm_zpow, ht, one_zpow, mul_one]
  refine ⟨2 * M, by positivity, 4 * (2 * (n : ℝ) + 1) * M, by positivity, fun z hz ↦ ?_⟩
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hz_not : z ∉ Metric.sphere (0 : ℂ) 1 := by rw [mem_sphere_zero_iff_norm]; linarith
  have hsub_ne : ∀ t ∈ Metric.sphere (0 : ℂ) 1, t - z ≠ 0 := fun t ht h ↦
    hz_not (sub_eq_zero.mp h ▸ ht)
  have hsub_lb : ∀ t ∈ Metric.sphere (0 : ℂ) 1, ‖z‖ / 2 ≤ ‖t - z‖ := fun t ht ↦ by
    have h1 := norm_sub_norm_le z t
    rw [norm_sub_rev, mem_sphere_zero_iff_norm.mp ht] at h1; linarith
  have horth_c : ∀ (c : ℕ → ℂ),
      (∮ t in C(0, 1), ((∑ k ∈ Finset.range n, c k * t ^ k) * φ_n.eval t) *
        ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) = 0 := fun c ↦ by
    have ht : ∀ k ∈ Finset.range n, CircleIntegrable (fun t : ℂ ↦ (c k * t ^ k * φ_n.eval t) *
        ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) 0 1 := fun k _ ↦
      circleIntegrable_mul_weight ha hα n
        (((continuous_const.mul (continuous_pow k)).mul φ_n.continuous).continuousOn)
    have hrw : (∮ t in C(0, 1), ((∑ k ∈ Finset.range n, c k * t ^ k) * φ_n.eval t) *
        ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) =
        ∮ t in C(0, 1), ∑ k ∈ Finset.range n, (c k * t ^ k * φ_n.eval t) *
          ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ))) :=
      circleIntegral.integral_congr zero_le_one fun _ _ ↦ by
        rw [Finset.sum_mul, Finset.sum_mul]
    rw [hrw, circleIntegral.integral_fun_sum ht]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hc : (∮ t in C(0, 1), (c k * t ^ k * φ_n.eval t) *
          ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) =
        c k * ∮ t in C(0, 1), t ^ k * φ_n.eval t *
          ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ))) := by
      rw [← circleIntegral.integral_const_mul]
      exact circleIntegral.integral_congr zero_le_one fun _ _ ↦ by ring
    rw [hc, circleIntegral_genJacobiWeight_orthog ha hα n k (Finset.mem_range.mp hk), mul_zero]
  constructor
  · have hrem_int : CircleIntegrable (fun t : ℂ ↦ (t ^ n / (z ^ n * (t - z)) * φ_n.eval t) *
        ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) 0 1 :=
      circleIntegrable_mul_weight ha hα n (((continuous_pow n).continuousOn.div
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
        fun t ht ↦ mul_ne_zero (pow_ne_zero n hz_ne) (hsub_ne t ht)).mul
          φ_n.continuous.continuousOn)
    have hsum_int : CircleIntegrable (fun t : ℂ ↦
        ((∑ k ∈ Finset.range n, (-(z ^ (k + 1))⁻¹) * t ^ k) * φ_n.eval t) *
          ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) 0 1 :=
      circleIntegrable_mul_weight ha hα n ((continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (continuous_pow k)).mul φ_n.continuous).continuousOn
    have hsplit : genJacobiSecondKind a α n z =
        ∮ t in C(0, 1), (t ^ n / (z ^ n * (t - z)) * φ_n.eval t) *
          ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ))) := by
      have hadd := circleIntegral.integral_add hsum_int hrem_int
      rw [horth_c (fun k ↦ -(z ^ (k + 1))⁻¹), zero_add] at hadd
      rw [genJacobiSecondKind_def, ← hadd]
      refine circleIntegral.integral_congr zero_le_one fun t ht ↦ ?_
      rw [sub_inv_eq_geom_rem hz_ne (sub_ne_zero.mp (hsub_ne t (by simpa using ht))) n,
        ← Finset.sum_neg_distrib,
        Finset.sum_congr rfl fun _ _ ↦ (show -(t ^ _ / z ^ (_ + 1)) = (-(z ^ (_ + 1))⁻¹) * t ^ _
          by ring)]
      ring
    rw [hsplit, circleIntegral]
    have hstep := intervalIntegral.integral_mono_on Real.two_pi_pos.le hrem_int.out.norm
      (hint_norm.const_mul (2 * (‖z‖ ^ (n + 1))⁻¹)) fun θ _ ↦ ?_
    · refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans
        (hstep.trans_eq ?_)
      rw [intervalIntegral.integral_const_mul]; dsimp [M]; ring
    · set t := circleMap 0 1 θ
      have ht_mem := circleMap_mem_sphere (0 : ℂ) zero_le_one θ
      have ht_norm : ‖t‖ = 1 := by simp [t]
      have hinv : ‖t - z‖⁻¹ ≤ 2 / ‖z‖ := by
        have := inv_anti₀ (by positivity : 0 < ‖z‖ / 2) (hsub_lb t ht_mem); rwa [inv_div] at this
      calc ‖deriv (circleMap 0 1) θ • ((t ^ n / (z ^ n * (t - z)) * φ_n.eval t) *
              ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ))))‖
          = (‖z‖ ^ n)⁻¹ * ‖t - z‖⁻¹ * ‖φ_n.eval t * (genJacobiWeight a α t : ℂ)‖ := by
            rw [deriv_circleMap, norm_smul, norm_mul, norm_mul, norm_mul, norm_div, norm_mul,
              norm_pow, norm_pow, norm_mul, norm_zpow, norm_mul (φ_n.eval t), ht_norm,
              Complex.norm_I, mul_one, one_pow, one_zpow, mul_one, one_mul, div_eq_mul_inv,
              one_mul, mul_inv]
            ring
        _ ≤ (‖z‖ ^ n)⁻¹ * (2 / ‖z‖) * ‖φ_n.eval t * (genJacobiWeight a α t : ℂ)‖ := by gcongr
        _ = (2 * (‖z‖ ^ (n + 1))⁻¹) * ‖φ_n.eval t * (genJacobiWeight a α t : ℂ)‖ := by
            rw [pow_succ]; ring
  · rw [(hasDerivAt_genJacobiSecondKind ha hα n hz_not).deriv]
    have hrem_int : CircleIntegrable (fun t : ℂ ↦
        (t ^ n * (((n + 1 : ℕ) : ℂ) * z - (n : ℂ) * t) / (z ^ (n + 1) * (t - z) ^ 2) *
          φ_n.eval t) * ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) 0 1 :=
      circleIntegrable_mul_weight ha hα n ((((continuous_pow n).mul
        (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn.div
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
        fun t ht ↦ mul_ne_zero (pow_ne_zero _ hz_ne) (pow_ne_zero 2 (hsub_ne t ht))).mul
        φ_n.continuous.continuousOn)
    have hsum_int : CircleIntegrable (fun t : ℂ ↦
        ((∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℂ) / z ^ (k + 2)) * t ^ k) * φ_n.eval t) *
          ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ)))) 0 1 :=
      circleIntegrable_mul_weight ha hα n ((continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (continuous_pow k)).mul φ_n.continuous).continuousOn
    have hsplit : (∮ t in C(0, 1), (t - z) ^ (-2 : ℤ) *
          (φ_n.eval t * ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ))))) =
        ∮ t in C(0, 1),
          (t ^ n * (((n + 1 : ℕ) : ℂ) * z - (n : ℂ) * t) / (z ^ (n + 1) * (t - z) ^ 2) *
            φ_n.eval t) * ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ))) := by
      have hadd := circleIntegral.integral_add hsum_int hrem_int
      rw [horth_c (fun k ↦ ((k + 1 : ℕ) : ℂ) / z ^ (k + 2)), zero_add] at hadd
      rw [← hadd]
      refine circleIntegral.integral_congr zero_le_one fun t ht ↦ ?_
      rw [sub_inv_sq_eq_geom_rem hz_ne (sub_ne_zero.mp (hsub_ne t (by simpa using ht))) n,
        Finset.sum_congr rfl fun _ _ ↦ (show ((_ + 1 : ℕ) : ℂ) * t ^ _ / z ^ (_ + 2) =
          (((_ + 1 : ℕ) : ℂ) / z ^ (_ + 2)) * t ^ _ by ring)]
      ring
    rw [hsplit, circleIntegral]
    have hstep := intervalIntegral.integral_mono_on Real.two_pi_pos.le hrem_int.out.norm
      (hint_norm.const_mul (4 * (2 * (n : ℝ) + 1) * (‖z‖ ^ (n + 2))⁻¹)) fun θ _ ↦ ?_
    · refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans
        (hstep.trans_eq ?_)
      rw [intervalIntegral.integral_const_mul]; dsimp [M]; ring
    · set t := circleMap 0 1 θ
      have ht_mem := circleMap_mem_sphere (0 : ℂ) zero_le_one θ
      have ht_norm : ‖t‖ = 1 := by simp [t]
      have hnum : ‖((n + 1 : ℕ) : ℂ) * z - (n : ℂ) * t‖ ≤ (2 * (n : ℝ) + 1) * ‖z‖ :=
        (norm_sub_le _ _).trans (by
          rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, ht_norm, mul_one]
          push_cast; nlinarith)
      have hinv : (‖t - z‖ ^ 2)⁻¹ ≤ 4 / ‖z‖ ^ 2 := by
        have hsq : ‖z‖ ^ 2 / 4 ≤ ‖t - z‖ ^ 2 := by
          have := pow_le_pow_left₀ (by linarith : 0 ≤ ‖z‖ / 2) (hsub_lb t ht_mem) 2; linarith
        have := inv_anti₀ (by positivity : 0 < ‖z‖ ^ 2 / 4) hsq; rwa [inv_div] at this
      calc ‖deriv (circleMap 0 1) θ •
              ((t ^ n * (((n + 1 : ℕ) : ℂ) * z - (n : ℂ) * t) / (z ^ (n + 1) * (t - z) ^ 2) *
                φ_n.eval t) * ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ))))‖
          = ‖((n + 1 : ℕ) : ℂ) * z - (n : ℂ) * t‖ * (‖z‖ ^ (n + 1))⁻¹ * (‖t - z‖ ^ 2)⁻¹ *
              ‖φ_n.eval t * (genJacobiWeight a α t : ℂ)‖ := by
            rw [deriv_circleMap, norm_smul, norm_mul, norm_mul, norm_mul, norm_div, norm_mul,
              norm_mul, norm_pow, norm_pow, norm_pow, norm_mul, norm_zpow, norm_mul (φ_n.eval t),
              ht_norm, Complex.norm_I, mul_one, one_pow, one_zpow, one_mul, one_mul, mul_one,
              div_eq_mul_inv, mul_inv]
            ring
        _ ≤ ((2 * (n : ℝ) + 1) * ‖z‖) * (‖z‖ ^ (n + 1))⁻¹ * (4 / ‖z‖ ^ 2) *
              ‖φ_n.eval t * (genJacobiWeight a α t : ℂ)‖ := by gcongr
        _ = (4 * (2 * (n : ℝ) + 1) * (‖z‖ ^ (n + 2))⁻¹) *
              ‖φ_n.eval t * (genJacobiWeight a α t : ℂ)‖ := by
            have hz0 : (‖z‖ : ℝ) ≠ 0 := by linarith
            field_simp [hz0]; ring

private lemma norm_electrostaticPartnerPoly_le {m : ℕ} {a : Fin m → Circle}
    (ha : Function.Injective a) {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j) (n : ℕ) :
    ∃ K ≥ 0, ∀ z : ℂ, 2 ≤ ‖z‖ →
      ‖(electrostaticPartnerPoly a α n).eval z‖ ≤ K * ‖z‖ ^ ((m : ℤ) - 1) := by
  let μ := genJacobiMeasure a α; let φ_n := opucPhi μ n
  obtain ⟨CA, hCA, hA⟩ := poly_norm_eval_le_const_mul_pow (semiClassicalA a)
  obtain ⟨CB, hCB, hB⟩ := poly_norm_eval_le_const_mul_pow (semiClassicalB a α n)
  obtain ⟨Cφ, hCφ, hφ⟩ := poly_norm_eval_le_const_mul_pow φ_n
  obtain ⟨Cφ', hCφ', hφ'⟩ := poly_norm_eval_le_const_mul_pow φ_n.derivative
  obtain ⟨CG0, hCG0, CG1, hCG1, hG⟩ := norm_secondKind_and_deriv_le ha hα n
  have hφ_deg : φ_n.natDegree = n := natDegree_eq_of_degree_eq_some (degree_opucPhi μ n)
  refine ⟨CA * Cφ * CG1 + CA * Cφ' * CG0 + CB * Cφ * CG0, by positivity, fun z hz ↦ ?_⟩
  have hz_not : z ∉ Metric.sphere (0 : ℂ) 1 := by rw [mem_sphere_zero_iff_norm]; linarith
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hz0 : (‖z‖ : ℝ) ≠ 0 := by linarith
  have h1 : ‖(semiClassicalA a).eval z‖ ≤ CA * ‖z‖ ^ (m + 1) :=
    (hA z hz1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hz1 (natDegree_semiClassicalA_le a)) hCA)
  have h2 : ‖(semiClassicalB a α n).eval z‖ ≤ CB * ‖z‖ ^ m :=
    (hB z hz1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hz1 (natDegree_semiClassicalB_le a α n)) hCB)
  have h3 : ‖φ_n.eval z‖ ≤ Cφ * ‖z‖ ^ n := by simpa [hφ_deg] using hφ z hz1
  have h4 : ‖φ_n.derivative.eval z‖ * (‖z‖ ^ (n + 1))⁻¹ ≤ Cφ' * (‖z‖ ^ 2)⁻¹ := by
    cases n with
    | zero =>
      have : φ_n.derivative = 0 := by simp [φ_n, μ]
      rw [this, eval_zero, norm_zero, zero_mul]; positivity
    | succ k =>
      have hdeg : φ_n.derivative.natDegree ≤ k :=
        (natDegree_derivative_le φ_n).trans (by rw [hφ_deg]; omega)
      have hb := (hφ' z hz1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hdeg) hCφ')
      calc ‖φ_n.derivative.eval z‖ * (‖z‖ ^ (k + 1 + 1))⁻¹
          ≤ Cφ' * ‖z‖ ^ k * (‖z‖ ^ (k + 1 + 1))⁻¹ := by gcongr
        _ = Cφ' * (‖z‖ ^ 2)⁻¹ := by field_simp [hz0]; ring
  obtain ⟨hG0, hG1⟩ := hG z hz
  rw [electrostaticPartnerPoly_eval_eq ha hα n hz_not]
  have hp1 : ‖z‖ ^ (m + 1) * (‖z‖ ^ n * (‖z‖ ^ (n + 2))⁻¹) = ‖z‖ ^ ((m : ℤ) - 1) := by
    rw [zpow_sub₀ hz0, zpow_natCast, zpow_one]; field_simp [hz0]; ring
  have hp2 : ‖z‖ ^ (m + 1) * (‖z‖ ^ 2)⁻¹ = ‖z‖ ^ ((m : ℤ) - 1) := by
    rw [zpow_sub₀ hz0, zpow_natCast, zpow_one]; field_simp [hz0]; ring
  have hp3 : ‖z‖ ^ m * ‖z‖ ^ n * (‖z‖ ^ (n + 1))⁻¹ = ‖z‖ ^ ((m : ℤ) - 1) := by
    rw [zpow_sub₀ hz0, zpow_natCast, zpow_one]; field_simp [hz0]; ring
  have hmid : ‖φ_n.derivative.eval z‖ * ‖genJacobiSecondKind a α n z‖ ≤
      Cφ' * (‖z‖ ^ 2)⁻¹ * CG0 := by
    calc ‖φ_n.derivative.eval z‖ * ‖genJacobiSecondKind a α n z‖
        ≤ ‖φ_n.derivative.eval z‖ * (CG0 * (‖z‖ ^ (n + 1))⁻¹) := by gcongr
      _ = ‖φ_n.derivative.eval z‖ * (‖z‖ ^ (n + 1))⁻¹ * CG0 := by ring
      _ ≤ Cφ' * (‖z‖ ^ 2)⁻¹ * CG0 := by gcongr
  calc ‖(semiClassicalA a).eval z * (φ_n.eval z * deriv (genJacobiSecondKind a α n) z -
            φ_n.derivative.eval z * genJacobiSecondKind a α n z) -
          (semiClassicalB a α n).eval z * φ_n.eval z * genJacobiSecondKind a α n z‖
      ≤ ‖(semiClassicalA a).eval z‖ * (‖φ_n.eval z‖ * ‖deriv (genJacobiSecondKind a α n) z‖ +
          ‖φ_n.derivative.eval z‖ * ‖genJacobiSecondKind a α n z‖) +
        ‖(semiClassicalB a α n).eval z‖ * ‖φ_n.eval z‖ * ‖genJacobiSecondKind a α n z‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ (by simp only [norm_mul, le_rfl]))
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        simpa only [norm_mul] using norm_sub_le (φ_n.eval z * deriv (genJacobiSecondKind a α n) z)
          (φ_n.derivative.eval z * genJacobiSecondKind a α n z)
    _ ≤ (CA * ‖z‖ ^ (m + 1)) * ((Cφ * ‖z‖ ^ n) * (CG1 * (‖z‖ ^ (n + 2))⁻¹) +
          Cφ' * (‖z‖ ^ 2)⁻¹ * CG0) +
        (CB * ‖z‖ ^ m) * (Cφ * ‖z‖ ^ n) * (CG0 * (‖z‖ ^ (n + 1))⁻¹) := by gcongr
    _ = (CA * Cφ * CG1) * (‖z‖ ^ (m + 1) * (‖z‖ ^ n * (‖z‖ ^ (n + 2))⁻¹)) +
        (CA * Cφ' * CG0) * (‖z‖ ^ (m + 1) * (‖z‖ ^ 2)⁻¹) +
        (CB * Cφ * CG0) * (‖z‖ ^ m * ‖z‖ ^ n * (‖z‖ ^ (n + 1))⁻¹) := by ring
    _ = (CA * Cφ * CG1 + CA * Cφ' * CG0 + CB * Cφ * CG0) * ‖z‖ ^ ((m : ℤ) - 1) := by
        rw [hp1, hp2, hp3]; ring

/-- Degree bound for the electrostatic partner polynomial: `S_n.natDegree ≤ m - 1`. -/
theorem natDegree_electrostaticPartnerPoly_le {m : ℕ} {a : Fin m → Circle}
    (ha : Function.Injective a) {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j) (n : ℕ) :
    (electrostaticPartnerPoly a α n).natDegree ≤ m - 1 := by
  obtain ⟨K, hK, hbound⟩ := norm_electrostaticPartnerPoly_le ha hα n
  cases m with
  | zero =>
    refine natDegree_le_of_norm_eval_le hK fun z hz ↦ ?_
    refine (hbound z hz).trans ?_
    rw [Nat.cast_zero, zero_sub, zpow_neg_one, pow_zero, mul_one]
    exact mul_le_of_le_one_right hK (inv_le_one_of_one_le₀ (by linarith))
  | succ m' =>
    refine natDegree_le_of_norm_eval_le hK fun z hz ↦ ?_
    simpa [Nat.cast_add, zpow_natCast] using hbound z hz

/-- At every root `w` of `φ_n`, the partner ODE expression
`A * S_n * φ_n'' + ((A' + B_n) * S_n - A * S_n') * φ_n'` vanishes at `w`. -/
theorem partner_ode_eval_zero_of_root {m : ℕ} {a : Fin m → Circle}
    (ha : Function.Injective a) {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j) (n : ℕ)
    {w : ℂ} (hw : (opucPhi (genJacobiMeasure a α) n).eval w = 0) :
    let μ := genJacobiMeasure a α
    let φ_n := opucPhi μ n
    let A := semiClassicalA a
    let B_n := semiClassicalB a α n
    let S_n := electrostaticPartnerPoly a α n
    (A * S_n * φ_n.derivative.derivative +
      ((A.derivative + B_n) * S_n - A * S_n.derivative) * φ_n.derivative).eval w = 0 := by
  have : IsFiniteMeasure (genJacobiMeasure a α) := isFiniteMeasure_genJacobiMeasure ha hα
  have hsupp := infinite_support_genJacobiMeasure ha hα
  have hw_ball : ‖w‖ < 1 := opucPhi_eval_root_norm_lt_one hsupp n hw
  have hw_not : w ∉ Metric.sphere (0 : ℂ) 1 := by rw [mem_sphere_zero_iff_norm]; exact hw_ball.ne
  let μ := genJacobiMeasure a α; let φ_n := opucPhi μ n
  let A := semiClassicalA a; let B_n := semiClassicalB a α n
  let S_n := electrostaticPartnerPoly a α n
  let G0 := genJacobiSecondKind a α n
  let G1 : ℂ → ℂ := fun z ↦ ∮ t in C(0, 1), (t - z) ^ (-2 : ℤ) *
    (φ_n.eval t * ((genJacobiWeight a α t : ℂ) * t ^ (-(n : ℤ))))
  have hS_loc : (fun z : ℂ ↦ S_n.eval z) =ᶠ[𝓝 w]
      fun z ↦ A.eval z * (φ_n.eval z * G1 z - φ_n.derivative.eval z * G0 z) -
        B_n.eval z * φ_n.eval z * G0 z := by
    have hmem : Metric.ball (0 : ℂ) 1 ∈ 𝓝 w :=
      Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right])
    filter_upwards [hmem] with z hz
    have hz_not : z ∉ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]; rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.ne
    rw [electrostaticPartnerPoly_eval_eq ha hα n hz_not,
      (hasDerivAt_genJacobiSecondKind ha hα n hz_not).deriv]
  have hS_eq : S_n.eval w = -A.eval w * φ_n.derivative.eval w * G0 w := by
    have h := electrostaticPartnerPoly_eval_eq ha hα n hw_not
    rw [hw] at h; linear_combination h
  have hRHS := ((A.hasDerivAt w).mul (((φ_n.hasDerivAt w).mul
    (hasDerivAt_genJacobiSecondKind_deriv ha hα n hw_not)).sub
    ((φ_n.derivative.hasDerivAt w).mul (hasDerivAt_genJacobiSecondKind ha hα n hw_not)))).sub
    (((B_n.hasDerivAt w).mul (φ_n.hasDerivAt w)).mul
      (hasDerivAt_genJacobiSecondKind ha hα n hw_not))
  have hS' : S_n.derivative.eval w =
      -G0 w * (A.eval w * φ_n.derivative.derivative.eval w +
        (A.derivative.eval w + B_n.eval w) * φ_n.derivative.eval w) := by
    have huniq := (S_n.hasDerivAt w).unique (hRHS.congr_of_eventuallyEq hS_loc)
    simp only [Pi.mul_apply, Pi.sub_apply] at huniq
    rw [hw] at huniq; linear_combination huniq
  simp only [eval_add, eval_sub, eval_mul]
  rw [hS_eq, hS']; ring

/-- Second-order partner differential equation (`\eqref{SODE}`) when `φ_n` has simple zeros. -/
theorem partner_ode {m : ℕ} {a : Fin m → Circle} (ha : Function.Injective a)
    {α : Fin m → ℝ} (hα : ∀ j, -(1 / 2 : ℝ) < α j) {n : ℕ} {z : Fin n → ℂ}
    (hz : Function.Injective z)
    (hφ : opucPhi (genJacobiMeasure a α) n = ∏ j : Fin n, (X - C (z j))) :
    let μ := genJacobiMeasure a α
    let φ_n := opucPhi μ n
    let A := semiClassicalA a
    let B_n := semiClassicalB a α n
    let S_n := electrostaticPartnerPoly a α n
    ∃ C_n : ℂ[X],
      A * S_n * φ_n.derivative.derivative +
        ((A.derivative + B_n) * S_n - A * S_n.derivative) * φ_n.derivative +
        C_n * φ_n = 0 := by
  let μ := genJacobiMeasure a α; let φ_n := opucPhi μ n
  let A := semiClassicalA a; let B_n := semiClassicalB a α n
  let S_n := electrostaticPartnerPoly a α n
  let Q := A * S_n * φ_n.derivative.derivative +
    ((A.derivative + B_n) * S_n - A * S_n.derivative) * φ_n.derivative
  have hdvd : φ_n ∣ Q := by
    change opucPhi (genJacobiMeasure a α) n ∣ Q; rw [hφ]
    refine Finset.prod_dvd_of_coprime (fun j _ k _ hjk ↦ isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hjk (hz h)))) fun k _ ↦ ?_
    rw [dvd_iff_isRoot, IsRoot]
    exact partner_ode_eval_zero_of_root ha hα n
      (by rw [hφ, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp))
  obtain ⟨q, hq⟩ := hdvd
  exact ⟨-q, by rw [show Q + -q * φ_n = Q - φ_n * q by ring, ← hq, sub_self]⟩

end

end

end Papers.arxiv_2507_15488
