module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nigel Hitchin, "Remarks on the intersection
   of two quadrics", arXiv:2506.23671, https://arxiv.org/abs/2506.23671. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2506_23671.ParabolicHiggs

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Auxiliary Polynomials and Separation-of-Variables Eigenvalues

This module formalizes the polynomial identities and eigenvalue computations in Section 4 of
Nigel Hitchin, *Remarks on the intersection of two quadrics* (`arXiv:2506.23671`).

## Main declarations

- `polePoly`, `auxPoly`, `higgsBPoly`, `higgsAPoly`, `integrablePoly`: the master denominator
  `\prod_j (z - \mu_j)` and cleared-denominator polynomials of the parabolic Higgs field `\Phi(z)`.
- `higgsPoly_sq_add_mul`, `integrablePoly_natDegree_le`, `higgsBPoly_sq_add_mul_eq_zero_iff`:
  the polynomial identity `b(z)^2 + a(z) p(z) = -P(z) I(z)`, degree bound `\deg I \le N - 4`, and
  characterization of vanishing of all Poisson-commuting functions.
- `eigenLinearForm`, `higgsField_mulVec_sympE2_at_root`, `trace_higgsField_sq_at_root`,
  `det_higgsField_at_root`, `integrablePoly_eval_at_root`, `eigenLinearForm_conormal_invariant`:
  eigenvalue computation `\lambda_k = \ell_k(y)` at roots `a_k` of `p(z)` disjoint from `\mu_j`.

## Source correspondence

- `laumon12.tex`, Section 4 (lines 137–165), including equations
  `\label{aux}` (line 141), `\label{eigen}` (line 157), and `\label{linear}` (line 164).
-/

public section

namespace Papers.arxiv_2506_23671

open scoped BigOperators Matrix

section ClearedDenominatorPolynomials

variable {K : Type*} [Field K]

/-- The master denominator polynomial `P(z) = \prod_{j} (z - \mu_j)`. -/
noncomputable def polePoly {N : ℕ} (μ : Fin N → K) : Polynomial K :=
  ∏ j : Fin N, (Polynomial.X - Polynomial.C (μ j))

lemma polePoly_def {N : ℕ} (μ : Fin N → K) :
    polePoly μ = ∏ j : Fin N, (Polynomial.X - Polynomial.C (μ j)) := by rfl

/-- The cleared-denominator polynomial associated to weights `w`:
`\sum_i w_i \prod_{j \ne i} (z - \mu_j)`. -/
private noncomputable def clearedSum {N : ℕ} (μ w : Fin N → K) : Polynomial K :=
  ∑ i : Fin N, Polynomial.C (w i) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (μ j))

/-- The auxiliary polynomial `p(z) = \sum_i x_i^2 \prod_{j \ne i} (z - \mu_j)` whose roots are the
points where `\Phi` preserves the trivial subbundle `\mathcal{O} \subset E`. -/
noncomputable def auxPoly {N : ℕ} (μ x : Fin N → K) : Polynomial K :=
  ∑ i : Fin N, Polynomial.C (x i ^ 2) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (μ j))

lemma auxPoly_def {N : ℕ} (μ x : Fin N → K) :
    auxPoly μ x = ∑ i : Fin N, Polynomial.C (x i ^ 2) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (μ j)) := by rfl

/-- The cleared-denominator diagonal entry `b(z) = \sum_i x_i y_i \prod_{j \ne i} (z - \mu_j)` of
the parabolic Higgs field `\Phi`. -/
noncomputable def higgsBPoly {N : ℕ} (μ x y : Fin N → K) : Polynomial K :=
  ∑ i : Fin N, Polynomial.C (x i * y i) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (μ j))

lemma higgsBPoly_def {N : ℕ} (μ x y : Fin N → K) :
    higgsBPoly μ x y = ∑ i : Fin N, Polynomial.C (x i * y i) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (μ j)) := by rfl

/-- The cleared-denominator lower-left entry `a(z) = -\sum_i y_i^2 \prod_{j \ne i} (z - \mu_j)` of
the parabolic Higgs field `\Phi`. -/
noncomputable def higgsAPoly {N : ℕ} (μ y : Fin N → K) : Polynomial K :=
  -∑ i : Fin N, Polynomial.C (y i ^ 2) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (μ j))

lemma higgsAPoly_def {N : ℕ} (μ y : Fin N → K) :
    higgsAPoly μ y = -∑ i : Fin N, Polynomial.C (y i ^ 2) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (μ j)) := by rfl

/-- The cleared-denominator integrable-system polynomial
`I(z) = \sum_i f_i(x, y) \prod_{j \ne i} (z - \mu_j)`. -/
noncomputable def integrablePoly {N : ℕ} (μ x y : Fin N → K) : Polynomial K :=
  ∑ i : Fin N, Polynomial.C (integrableFn μ x y i) *
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (μ j))

lemma integrablePoly_def {N : ℕ} (μ x y : Fin N → K) :
    integrablePoly μ x y = ∑ i : Fin N, Polynomial.C (integrableFn μ x y i) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (μ j)) := by rfl

/-- The polynomial `polePoly μ` is monic. -/
theorem polePoly_monic {N : ℕ} (μ : Fin N → K) : (polePoly μ).Monic := by
  rw [polePoly_def]
  exact Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (μ j)

/-- The polynomial `polePoly μ` has degree `N`. -/
theorem polePoly_natDegree {N : ℕ} (μ : Fin N → K) : (polePoly μ).natDegree = N := by
  rw [polePoly_def, Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (μ j)]
  simp

/-- Evaluation formula for `polePoly μ`. -/
@[simp]
theorem polePoly_eval {N : ℕ} (μ : Fin N → K) (z : K) :
    (polePoly μ).eval z = ∏ j : Fin N, (z - μ j) := by
  simp [polePoly_def, Polynomial.eval_prod]

/-- Away from the poles `\mu_j`, `polePoly μ` does not vanish. -/
theorem polePoly_eval_ne_zero {N : ℕ} {μ : Fin N → K} {z : K} (hz : ∀ j : Fin N, z ≠ μ j) :
    (polePoly μ).eval z ≠ 0 := by
  rw [polePoly_eval]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hz j)

private lemma eraseProd_monic {N : ℕ} (μ : Fin N → K) (i : Fin N) :
    (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (μ j))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (μ j)

/-- Degree of the deleted pole product `\prod_{j \ne i} (X - \mu_j)`. -/
lemma eraseProd_natDegree {N : ℕ} (μ : Fin N → K) (i : Fin N) :
    (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (μ j))).natDegree = N - 1 := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (μ j)]
  simp

private lemma X_sub_C_mul_eraseProd {N : ℕ} (μ : Fin N → K) (i : Fin N) :
    (Polynomial.X - Polynomial.C (μ i)) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (μ j)) = polePoly μ := by
  rw [polePoly_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

private lemma eraseProd_coeff_recurrence {N : ℕ} (μ : Fin N → K) (i : Fin N) (k : ℕ) :
    (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (μ j))).coeff k =
      (polePoly μ).coeff (k + 1) +
        μ i * (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (μ j))).coeff (k + 1) := by
  have h := congrArg (fun p : Polynomial K ↦ p.coeff (k + 1)) (X_sub_C_mul_eraseProd μ i)
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul] at h
  linear_combination h

/-- Top-down coefficient formula for `\prod_{j \ne i} (X - \mu_j)` in terms of `polePoly μ`. -/
lemma eraseProd_coeff_sub {N : ℕ} (μ : Fin N → K) (i : Fin N) :
    ∀ k : ℕ, k < N →
      (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (μ j))).coeff (N - 1 - k) =
        μ i ^ k +
          ∑ s ∈ Finset.range k, (polePoly μ).coeff (N - k + s) * μ i ^ s := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero, pow_zero, Finset.range_zero, Finset.sum_empty, add_zero]
    have hdeg := eraseProd_natDegree μ i
    have hmon := eraseProd_monic μ i
    rw [← hdeg]
    exact hmon.leadingCoeff
  | succ k ih =>
    intro hk
    have hk' : k < N := by omega
    have hstep : N - 1 - (k + 1) + 1 = N - 1 - k := by omega
    have hrec := eraseProd_coeff_recurrence μ i (N - 1 - (k + 1))
    rw [hstep, ih hk'] at hrec
    rw [hrec, Finset.sum_range_succ']
    have hfirst : N - (k + 1) + 0 = N - 1 - k := by omega
    rw [hfirst, pow_zero, mul_one, mul_add, Finset.mul_sum]
    have hsum : ∑ s ∈ Finset.range k,
        μ i * ((polePoly μ).coeff (N - k + s) * μ i ^ s) =
        ∑ s ∈ Finset.range k, (polePoly μ).coeff (N - (k + 1) + (s + 1)) * μ i ^ (s + 1) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hind : N - (k + 1) + (s + 1) = N - k + s := by omega
      rw [hind, pow_succ]
      ring
    rw [hsum, pow_succ]
    ring

private lemma clearedSum_eval_mu {N : ℕ} (μ w : Fin N → K) (i : Fin N) :
    (clearedSum μ w).eval (μ i) = w i * ∏ j ∈ Finset.univ.erase i, (μ i - μ j) := by
  rw [clearedSum, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hzero : ∑ k ∈ Finset.univ.erase i,
      (Polynomial.C (w k) * ∏ j ∈ Finset.univ.erase k,
        (Polynomial.X - Polynomial.C (μ j))).eval (μ i) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    have hi : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩
    have hprod : ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (μ j)).eval (μ i) = 0 :=
      Finset.prod_eq_zero hi (by simp)
    rw [hprod, mul_zero]
  rw [hzero, add_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp

private lemma clearedSum_eval_eq_mul_sum {N : ℕ} (μ w : Fin N → K) {z : K}
    (hz : ∀ i : Fin N, z ≠ μ i) :
    (clearedSum μ w).eval z = (polePoly μ).eval z * ∑ i : Fin N, w i / (z - μ i) := by
  rw [clearedSum, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
  simp only [Polynomial.coe_evalRingHom]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, polePoly_eval,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hzi : z - μ i ≠ 0 := sub_ne_zero.mpr (hz i)
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  field_simp [hzi]

private lemma clearedSum_eq_zero_iff {N : ℕ} {μ : Fin N → K} (hμ : Function.Injective μ)
    (w : Fin N → K) :
    clearedSum μ w = 0 ↔ ∀ i : Fin N, w i = 0 := by
  constructor
  · intro h i
    have hev := congrArg (Polynomial.eval (μ i)) h
    rw [clearedSum_eval_mu, Polynomial.eval_zero] at hev
    have hprod : ∏ j ∈ Finset.univ.erase i, (μ i - μ j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        sub_ne_zero.mpr fun heq ↦ (Finset.ne_of_mem_erase hj) (hμ heq).symm
    exact (mul_eq_zero.mp hev).resolve_right hprod
  · intro hw
    rw [clearedSum]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hw i]

private lemma clearedSum_coeff_eq_zero_of_ge {N : ℕ} (μ w : Fin N → K) {d : ℕ} (hd : N ≤ d) :
    (clearedSum μ w).coeff d = 0 := by
  rw [clearedSum, ← Polynomial.lcoeff_apply (R := K), map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  have hdeg := eraseProd_natDegree μ i
  have hlt : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (μ j))).natDegree < d := by
    have hpos : 0 < N := Fin.pos i
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

private lemma clearedSum_natDegree_le {N : ℕ} (μ w : Fin N → K) :
    (clearedSum μ w).natDegree ≤ N - 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [clearedSum]
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
    exact clearedSum_coeff_eq_zero_of_ge μ w (by omega)

private lemma clearedSum_coeff_top1 {N : ℕ} (hN : 1 ≤ N) (μ w : Fin N → K) :
    (clearedSum μ w).coeff (N - 1) = ∑ i : Fin N, w i := by
  rw [clearedSum, ← Polynomial.lcoeff_apply (R := K), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  have h := eraseProd_coeff_sub μ i 0 (by omega)
  simp only [Nat.sub_zero, pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] at h
  rw [h, mul_one]

private lemma clearedSum_coeff_top2 {N : ℕ} (hN : 2 ≤ N) (μ w : Fin N → K) :
    (clearedSum μ w).coeff (N - 2) =
      (polePoly μ).coeff (N - 1) * (∑ i : Fin N, w i) + ∑ i : Fin N, μ i * w i := by
  rw [clearedSum, ← Polynomial.lcoeff_apply (R := K), map_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  have h := eraseProd_coeff_sub μ i 1 (by omega)
  have h1 : N - 1 - 1 = N - 2 := by omega
  rw [h1, Finset.sum_range_one, pow_one, pow_zero, mul_one, add_zero] at h
  rw [h]
  ring

private lemma clearedSum_coeff_top3 {N : ℕ} (hN : 3 ≤ N) (μ w : Fin N → K) :
    (clearedSum μ w).coeff (N - 3) =
      (polePoly μ).coeff (N - 2) * (∑ i : Fin N, w i) +
        (polePoly μ).coeff (N - 1) * (∑ i : Fin N, μ i * w i) +
        ∑ i : Fin N, μ i ^ 2 * w i := by
  rw [clearedSum, ← Polynomial.lcoeff_apply (R := K), map_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  have h := eraseProd_coeff_sub μ i 2 (by omega)
  have h2 : N - 1 - 2 = N - 3 := by omega
  have h1 : N - 2 + 1 = N - 1 := by omega
  rw [h2, Finset.sum_range_succ, Finset.sum_range_one, add_zero, h1, pow_zero, pow_one,
    mul_one] at h
  rw [h]
  ring

/-- Evaluation of `auxPoly μ x` at a pole `\mu_i` (Section 4, line 176). -/
theorem auxPoly_eval_mu {N : ℕ} (μ x : Fin N → K) (i : Fin N) :
    (auxPoly μ x).eval (μ i) = x i ^ 2 * ∏ j ∈ Finset.univ.erase i, (μ i - μ j) :=
  clearedSum_eval_mu μ (fun k ↦ x k ^ 2) i

/-- Evaluation of `higgsBPoly μ x y` at a pole `\mu_i`. -/
theorem higgsBPoly_eval_mu {N : ℕ} (μ x y : Fin N → K) (i : Fin N) :
    (higgsBPoly μ x y).eval (μ i) = x i * y i * ∏ j ∈ Finset.univ.erase i, (μ i - μ j) :=
  clearedSum_eval_mu μ (fun k ↦ x k * y k) i

/-- Evaluation of `higgsAPoly μ y` at a pole `\mu_i`. -/
theorem higgsAPoly_eval_mu {N : ℕ} (μ y : Fin N → K) (i : Fin N) :
    (higgsAPoly μ y).eval (μ i) = -(y i ^ 2 * ∏ j ∈ Finset.univ.erase i, (μ i - μ j)) := by
  rw [higgsAPoly_def, Polynomial.eval_neg]
  exact congrArg Neg.neg (clearedSum_eval_mu μ (fun k ↦ y k ^ 2) i)

/-- Evaluation of `integrablePoly μ x y` at a pole `\mu_i`. -/
theorem integrablePoly_eval_mu {N : ℕ} (μ x y : Fin N → K) (i : Fin N) :
    (integrablePoly μ x y).eval (μ i) =
      integrableFn μ x y i * ∏ j ∈ Finset.univ.erase i, (μ i - μ j) :=
  clearedSum_eval_mu μ (integrableFn μ x y) i

/-- For distinct poles `\mu_i` and nonzero `x`, the auxiliary polynomial `auxPoly μ x` is
nonzero. -/
theorem auxPoly_ne_zero {N : ℕ} {μ x : Fin N → K} (hμ : Function.Injective μ) (hx : x ≠ 0) :
    auxPoly μ x ≠ 0 := by
  intro hzero
  have hall : ∀ i : Fin N, x i ^ 2 = 0 :=
    (clearedSum_eq_zero_iff hμ (fun i ↦ x i ^ 2)).mp hzero
  exact hx (funext fun i ↦ eq_zero_of_pow_eq_zero (hall i))

/-- Evaluation formula for `auxPoly μ x` away from the poles `\mu_i`. -/
theorem auxPoly_eval_eq_mul_sum {N : ℕ} (μ x : Fin N → K) {z : K} (hz : ∀ i : Fin N, z ≠ μ i) :
    (auxPoly μ x).eval z = (polePoly μ).eval z * ∑ i : Fin N, x i ^ 2 / (z - μ i) :=
  clearedSum_eval_eq_mul_sum μ (fun k ↦ x k ^ 2) hz

/-- Evaluation formula for `higgsBPoly μ x y` away from the poles `\mu_i`. -/
theorem higgsBPoly_eval_eq_mul_sum {N : ℕ} (μ x y : Fin N → K) {z : K}
    (hz : ∀ i : Fin N, z ≠ μ i) :
    (higgsBPoly μ x y).eval z = (polePoly μ).eval z * ∑ i : Fin N, x i * y i / (z - μ i) :=
  clearedSum_eval_eq_mul_sum μ (fun k ↦ x k * y k) hz

/-- Evaluation formula for `higgsAPoly μ y` away from the poles `\mu_i`. -/
theorem higgsAPoly_eval_eq_mul_sum {N : ℕ} (μ y : Fin N → K) {z : K} (hz : ∀ i : Fin N, z ≠ μ i) :
    (higgsAPoly μ y).eval z = -((polePoly μ).eval z * ∑ i : Fin N, y i ^ 2 / (z - μ i)) := by
  rw [higgsAPoly_def, Polynomial.eval_neg]
  exact congrArg Neg.neg (clearedSum_eval_eq_mul_sum μ (fun k ↦ y k ^ 2) hz)

/-- Evaluation formula for `integrablePoly μ x y` away from the poles `\mu_i`. -/
theorem integrablePoly_eval_eq_mul_sum {N : ℕ} (μ x y : Fin N → K) {z : K}
    (hz : ∀ i : Fin N, z ≠ μ i) :
    (integrablePoly μ x y).eval z =
      (polePoly μ).eval z * ∑ i : Fin N, integrableFn μ x y i / (z - μ i) :=
  clearedSum_eval_eq_mul_sum μ (integrableFn μ x y) hz

/-- Symplectic pairing `\langle \Phi(z) e_2, e_2 \rangle = \sum_i x_i^2 / (z - \mu_i)`
(equation `\label{aux}`, line 141). -/
theorem sympForm_higgsField_sympE2 {N : ℕ} (μ x y : Fin N → K) (z : K) :
    sympForm ((higgsField μ x y z).mulVec sympE2) sympE2 = ∑ i : Fin N, x i ^ 2 / (z - μ i) := by
  rw [higgsField_mulVec_sympE2]
  simp [sympForm_apply]

/-- On `Q \cap Q_1`, the leading two coefficients of `auxPoly μ x` vanish, so
`\deg p \le N - 3` (Section 4, line 143). -/
theorem auxPoly_natDegree_le {N : ℕ} {μ x : Fin N → K} (hx : OnQuadricIntersection μ x) :
    (auxPoly μ x).natDegree ≤ N - 3 := by
  obtain ⟨_, hq, hq1⟩ := (onQuadricIntersection_iff μ x).mp hx
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
  by_cases hN : N ≤ d
  · exact clearedSum_coeff_eq_zero_of_ge μ (fun i ↦ x i ^ 2) hN
  · by_cases h1 : d = N - 1
    · subst h1
      have hpos : 1 ≤ N := by omega
      rw [show auxPoly μ x = clearedSum μ (fun i ↦ x i ^ 2) from rfl,
        clearedSum_coeff_top1 hpos, hq]
    · have h2 : d = N - 2 := by omega
      subst h2
      have hpos2 : 2 ≤ N := by omega
      rw [show auxPoly μ x = clearedSum μ (fun i ↦ x i ^ 2) from rfl,
        clearedSum_coeff_top2 hpos2, hq, hq1, mul_zero, add_zero]

/-- For `3 \le N` and `x \in Q \cap Q_1`, the coefficient of `z^{N-3}` in `auxPoly μ x` is
`\sum_i \mu_i^2 x_i^2`. -/
theorem auxPoly_coeff_top {N : ℕ} (hN : 3 ≤ N) {μ x : Fin N → K}
    (hx : OnQuadricIntersection μ x) :
    (auxPoly μ x).coeff (N - 3) = ∑ i : Fin N, μ i ^ 2 * x i ^ 2 := by
  obtain ⟨_, hq, hq1⟩ := (onQuadricIntersection_iff μ x).mp hx
  rw [show auxPoly μ x = clearedSum μ (fun i ↦ x i ^ 2) from rfl,
    clearedSum_coeff_top3 hN, hq, hq1, mul_zero, mul_zero, zero_add, zero_add]

/-- On the ambient cotangent hyperplane `\sum_i x_i y_i = 0`, `\deg b \le N - 2`. -/
theorem higgsBPoly_natDegree_le {N : ℕ} {μ x y : Fin N → K} (hy : y ∈ cotangentAmbient x) :
    (higgsBPoly μ x y).natDegree ≤ N - 2 := by
  have hxy : ∑ i : Fin N, x i * y i = 0 := mem_cotangentAmbient_iff.mp hy
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
  by_cases hN : N ≤ d
  · exact clearedSum_coeff_eq_zero_of_ge μ (fun i ↦ x i * y i) hN
  · have h1 : d = N - 1 := by omega
    subst h1
    have hpos : 1 ≤ N := by omega
    rw [show higgsBPoly μ x y = clearedSum μ (fun i ↦ x i * y i) from rfl,
      clearedSum_coeff_top1 hpos, hxy]

/-- The polynomial `higgsAPoly μ y` has degree at most `N - 1`. -/
theorem higgsAPoly_natDegree_le {N : ℕ} (μ y : Fin N → K) :
    (higgsAPoly μ y).natDegree ≤ N - 1 := by
  rw [higgsAPoly_def, Polynomial.natDegree_neg]
  exact clearedSum_natDegree_le μ (fun i ↦ y i ^ 2)

/-- Key polynomial identity over any field `K`:
`b(z)^2 + a(z) p(z) = -P(z) I(z)` for distinct poles `\mu_i`. -/
theorem higgsPoly_sq_add_mul {N : ℕ} {μ : Fin N → K} (hμ : Function.Injective μ)
    (x y : Fin N → K) :
    (higgsBPoly μ x y) ^ 2 + higgsAPoly μ y * auxPoly μ x =
      -(polePoly μ) * integrablePoly μ x y := by
  let P : Fin N → Polynomial K :=
    fun i ↦ ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (μ j))
  have hPiPj : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
      P i * P j = Polynomial.C ((μ i - μ j)⁻¹) * polePoly μ * (P i - P j) := by
    intro i j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hμne : μ i - μ j ≠ 0 := sub_ne_zero.mpr fun h ↦ hji (hμ h).symm
    have hmul : Polynomial.C (μ i - μ j) * (P i * P j) = polePoly μ * (P i - P j) := by
      have hdiff : Polynomial.C (μ i - μ j) =
          (Polynomial.X - Polynomial.C (μ j)) - (Polynomial.X - Polynomial.C (μ i)) := by
        rw [map_sub]; ring
      rw [hdiff, sub_mul]
      have h1 : (Polynomial.X - Polynomial.C (μ j)) * (P i * P j) = polePoly μ * P i := by
        calc
          (Polynomial.X - Polynomial.C (μ j)) * (P i * P j)
            = ((Polynomial.X - Polynomial.C (μ j)) * P j) * P i := by ring
          _ = polePoly μ * P i := by rw [X_sub_C_mul_eraseProd μ j]
      have h2 : (Polynomial.X - Polynomial.C (μ i)) * (P i * P j) = polePoly μ * P j := by
        calc
          (Polynomial.X - Polynomial.C (μ i)) * (P i * P j)
            = ((Polynomial.X - Polynomial.C (μ i)) * P i) * P j := by ring
          _ = polePoly μ * P j := by rw [X_sub_C_mul_eraseProd μ i]
      rw [h1, h2, mul_sub]
    calc
      P i * P j = Polynomial.C ((μ i - μ j)⁻¹) * (Polynomial.C (μ i - μ j) * (P i * P j)) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hμne, map_one, one_mul]
      _ = Polynomial.C ((μ i - μ j)⁻¹) * polePoly μ * (P i - P j) := by
          rw [hmul, mul_assoc]
  have hLHS : (higgsBPoly μ x y) ^ 2 + higgsAPoly μ y * auxPoly μ x =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        Polynomial.C (x i * y i * x j * y j - y i ^ 2 * x j ^ 2) * (P i * P j) := by
    rw [higgsBPoly_def, higgsAPoly_def, auxPoly_def, sq, neg_mul, ← sub_eq_add_neg,
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag :
        Polynomial.C (x i * y i) * P i * (Polynomial.C (x i * y i) * P i) -
          Polynomial.C (y i ^ 2) * P i * (Polynomial.C (x i ^ 2) * P i) = 0 := by
      have hc : Polynomial.C (x i * y i) * Polynomial.C (x i * y i) =
          Polynomial.C (y i ^ 2) * Polynomial.C (x i ^ 2) := by
        rw [← map_mul, ← map_mul]; congr 1; ring
      linear_combination (P i * P i) * hc
    rw [hdiag, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sub, sub_mul]
    have h1 : Polynomial.C (x i * y i * x j * y j) =
        Polynomial.C (x i * y i) * Polynomial.C (x j * y j) := by
      rw [← map_mul]; congr 1; ring
    have h2 : Polynomial.C (y i ^ 2 * x j ^ 2) =
        Polynomial.C (y i ^ 2) * Polynomial.C (x j ^ 2) := by
      rw [← map_mul]
    rw [h1, h2]
    ring
  rw [hLHS]
  have hrewrite :
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        Polynomial.C (x i * y i * x j * y j - y i ^ 2 * x j ^ 2) * (P i * P j) =
      polePoly μ * (
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          Polynomial.C ((x i * y i * x j * y j - y i ^ 2 * x j ^ 2) / (μ i - μ j)) * P i) -
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          Polynomial.C ((x i * y i * x j * y j - y i ^ 2 * x j ^ 2) / (μ i - μ j)) * P j)) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hPiPj i j hj, div_eq_mul_inv, map_mul]
    ring
  rw [hrewrite]
  have hswap :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        Polynomial.C ((x i * y i * x j * y j - y i ^ 2 * x j ^ 2) / (μ i - μ j)) * P j) =
      -∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        Polynomial.C ((x i * y i * x j * y j - x i ^ 2 * y j ^ 2) / (μ i - μ j)) * P i := by
    have hite : ∀ i : Fin N,
        ∑ j ∈ Finset.univ.erase i,
          Polynomial.C ((x i * y i * x j * y j - y i ^ 2 * x j ^ 2) / (μ i - μ j)) * P j =
        ∑ j : Fin N, if j = i then 0 else
          Polynomial.C ((x i * y i * x j * y j - y i ^ 2 * x j ^ 2) / (μ i - μ j)) * P j := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦
        (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)).symm
    simp_rw [hite]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [↓reduceIte, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij, ← neg_mul, ← map_neg]
    congr 2
    have hμne : μ j - μ i ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (hμ h).symm
    have hμne' : μ i - μ j ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (hμ h)
    field_simp [hμne, hμne']
    ring
  rw [hswap, sub_neg_eq_add, neg_mul, integrablePoly_def, ← mul_neg]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integrableFn_def, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← add_mul, ← map_add, ← neg_mul, ← map_neg]
  congr 2
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hμne : μ i - μ j ≠ 0 := sub_ne_zero.mpr fun h ↦ hji (hμ h).symm
  field_simp [hμne]
  ring

/-- On `Q \cap Q_1` with `y \in T^*_{[x]} \mathbb{P}^{N-1}`, the integrable-system polynomial
`integrablePoly μ x y` lies in `H^0(\mathbb{P}^1, \mathcal{O}(N - 4))`, i.e., has degree at most
`N - 4` (Section 4, line 159). -/
theorem integrablePoly_natDegree_le {N : ℕ} {μ x y : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) (hy : y ∈ cotangentAmbient x) :
    (integrablePoly μ x y).natDegree ≤ N - 4 := by
  by_cases hI : integrablePoly μ x y = 0
  · simp [hI]
  · have hB : (higgsBPoly μ x y).natDegree ≤ N - 2 := higgsBPoly_natDegree_le hy
    have hA : (higgsAPoly μ y).natDegree ≤ N - 1 := higgsAPoly_natDegree_le μ y
    have hp : (auxPoly μ x).natDegree ≤ N - 3 := auxPoly_natDegree_le hx
    have hN3 : 3 ≤ N := by
      obtain ⟨i, j, k, hij, hik, hjk, _⟩ := support_exists_three_ne_zero hμ hx
      have hcard : ({i, j, k} : Finset (Fin N)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hjk]
        simp [hij, hik]
      have hle := Finset.card_le_univ ({i, j, k} : Finset (Fin N))
      rw [hcard, Fintype.card_fin] at hle
      exact hle
    have hdegLHS : ((higgsBPoly μ x y) ^ 2 + higgsAPoly μ y * auxPoly μ x).natDegree ≤
        2 * N - 4 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · calc
          ((higgsBPoly μ x y) ^ 2).natDegree ≤ 2 * (higgsBPoly μ x y).natDegree :=
            Polynomial.natDegree_pow_le
          _ ≤ 2 * (N - 2) := Nat.mul_le_mul_left 2 hB
          _ = 2 * N - 4 := by omega
      · calc
          (higgsAPoly μ y * auxPoly μ x).natDegree
            ≤ (higgsAPoly μ y).natDegree + (auxPoly μ x).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ (N - 1) + (N - 3) := Nat.add_le_add hA hp
          _ = 2 * N - 4 := by omega
    rw [higgsPoly_sq_add_mul hμ x y, neg_mul, Polynomial.natDegree_neg,
      (polePoly_monic μ).natDegree_mul' hI, polePoly_natDegree] at hdegLHS
    omega

/-- `integrablePoly μ x y` vanishes identically if and only if every `integrableFn μ x y i = 0`. -/
theorem integrablePoly_eq_zero_iff {N : ℕ} {μ : Fin N → K} (hμ : Function.Injective μ)
    (x y : Fin N → K) :
    integrablePoly μ x y = 0 ↔ ∀ i : Fin N, integrableFn μ x y i = 0 :=
  clearedSum_eq_zero_iff hμ (integrableFn μ x y)

/-- `b(z)^2 + a(z) p(z) = 0` if and only if all integrable-system functions `f_i(x, y)` vanish. -/
theorem higgsBPoly_sq_add_mul_eq_zero_iff {N : ℕ} {μ : Fin N → K} (hμ : Function.Injective μ)
    (x y : Fin N → K) :
    (higgsBPoly μ x y) ^ 2 + higgsAPoly μ y * auxPoly μ x = 0 ↔
      ∀ i : Fin N, integrableFn μ x y i = 0 := by
  rw [higgsPoly_sq_add_mul hμ x y, neg_mul, neg_eq_zero, mul_eq_zero]
  have hP : polePoly μ ≠ 0 := (polePoly_monic μ).ne_zero
  simp only [hP, false_or]
  exact integrablePoly_eq_zero_iff hμ x y

end ClearedDenominatorPolynomials

section EigenvaluesAtRoots

variable {K : Type*} [Field K]

/-- The separation-of-variables linear form `\ell_a(y) = \sum_i x_i y_i / (a - \mu_i)` at a root
`a` of `p(z)` (equations `\label{eigen}` and `\label{linear}`). -/
def eigenLinearForm {N : ℕ} (μ x : Fin N → K) (a : K) (y : Fin N → K) : K :=
  ∑ i : Fin N, x i * y i / (a - μ i)

lemma eigenLinearForm_def {N : ℕ} (μ x : Fin N → K) (a : K) (y : Fin N → K) :
    eigenLinearForm μ x a y = ∑ i : Fin N, x i * y i / (a - μ i) := by rfl

lemma eigenLinearForm_add {N : ℕ} (μ x : Fin N → K) (a : K) (y₁ y₂ : Fin N → K) :
    eigenLinearForm μ x a (y₁ + y₂) =
      eigenLinearForm μ x a y₁ + eigenLinearForm μ x a y₂ := by
  rw [eigenLinearForm_def, eigenLinearForm_def, eigenLinearForm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply]
  ring

lemma eigenLinearForm_smul {N : ℕ} (μ x : Fin N → K) (a c : K) (y : Fin N → K) :
    eigenLinearForm μ x a (c • y) = c * eigenLinearForm μ x a y := by
  rw [eigenLinearForm_def, eigenLinearForm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Vanishing of `auxPoly μ x` at `a` disjoint from `\mu` is equivalent to
`\sum_i x_i^2 / (a - \mu_i) = 0`. -/
lemma sum_x_sq_div_eq_zero_of_auxPoly_eval {N : ℕ} {μ x : Fin N → K} {a : K}
    (ha : ∀ i : Fin N, a ≠ μ i) (hp : (auxPoly μ x).eval a = 0) :
    ∑ i : Fin N, x i ^ 2 / (a - μ i) = 0 := by
  rw [auxPoly_eval_eq_mul_sum μ x ha] at hp
  exact (mul_eq_zero.mp hp).resolve_left (polePoly_eval_ne_zero ha)

/-- At a root `a` of `p(z)` disjoint from `\mu`, `v_0 = e_2` is an eigenvector of `\Phi(a)` with
eigenvalue `\lambda = \ell_a(y)` (Section 4, equation `\label{eigen}`). -/
theorem higgsField_mulVec_sympE2_at_root {N : ℕ} {μ x y : Fin N → K} {a : K}
    (ha : ∀ i : Fin N, a ≠ μ i) (hp : (auxPoly μ x).eval a = 0) :
    (higgsField μ x y a).mulVec sympE2 = eigenLinearForm μ x a y • sympE2 := by
  rw [higgsField_mulVec_sympE2, sum_x_sq_div_eq_zero_of_auxPoly_eval ha hp, zero_smul, zero_add,
    eigenLinearForm_def]

/-- At a root `a` of `p(z)` disjoint from `\mu`, `\mathrm{tr}(\Phi(a)^2) = 2 \ell_a(y)^2`
(correcting the sign and factor of `2` in Section 4, line 162, where `\det(\Phi) = -\lambda_k^2`
was written as `\mathrm{tr}(\Phi^2)`). -/
theorem trace_higgsField_sq_at_root {N : ℕ} {μ x y : Fin N → K} {a : K}
    (ha : ∀ i : Fin N, a ≠ μ i) (hp : (auxPoly μ x).eval a = 0) :
    (higgsField μ x y a * higgsField μ x y a).trace = 2 * (eigenLinearForm μ x a y) ^ 2 := by
  have h01 : higgsField μ x y a 0 1 = 0 := by
    rw [higgsField_zero_one]
    exact sum_x_sq_div_eq_zero_of_auxPoly_eval ha hp
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    higgsField_zero_zero, h01, higgsField_one_zero, higgsField_one_one, eigenLinearForm_def]
  ring

/-- At a root `a` of `p(z)` disjoint from `\mu`, `\det(\Phi(a)) = -\ell_a(y)^2`. -/
theorem det_higgsField_at_root {N : ℕ} {μ x y : Fin N → K} {a : K}
    (ha : ∀ i : Fin N, a ≠ μ i) (hp : (auxPoly μ x).eval a = 0) :
    (higgsField μ x y a).det = -(eigenLinearForm μ x a y) ^ 2 := by
  have h01 : higgsField μ x y a 0 1 = 0 := by
    rw [higgsField_zero_one]
    exact sum_x_sq_div_eq_zero_of_auxPoly_eval ha hp
  simp only [Matrix.det_fin_two, higgsField_zero_zero, h01, higgsField_one_zero,
    higgsField_one_one, eigenLinearForm_def]
  ring

/-- Product evaluation identity for `integrablePoly` at a root `a` of `auxPoly μ x`. -/
theorem polePoly_mul_integrablePoly_eval_at_root {N : ℕ} {μ x y : Fin N → K}
    (hμ : Function.Injective μ) {a : K} (ha : ∀ i : Fin N, a ≠ μ i)
    (hp : (auxPoly μ x).eval a = 0) :
    (polePoly μ).eval a * (integrablePoly μ x y).eval a =
      -((polePoly μ).eval a) ^ 2 * (eigenLinearForm μ x a y) ^ 2 := by
  have h := congrArg (Polynomial.eval a) (higgsPoly_sq_add_mul hμ x y)
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_neg,
    hp, mul_zero, add_zero] at h
  rw [higgsBPoly_eval_eq_mul_sum μ x y ha, ← eigenLinearForm_def] at h
  linear_combination h

/-- Evaluation of `integrablePoly μ x y` at a root `a` of `auxPoly μ x` disjoint from `\mu`:
`I(a) = -P(a) \ell_a(y)^2`. -/
theorem integrablePoly_eval_at_root {N : ℕ} {μ x y : Fin N → K}
    (hμ : Function.Injective μ) {a : K} (ha : ∀ i : Fin N, a ≠ μ i)
    (hp : (auxPoly μ x).eval a = 0) :
    (integrablePoly μ x y).eval a = -(polePoly μ).eval a * (eigenLinearForm μ x a y) ^ 2 := by
  have h := polePoly_mul_integrablePoly_eval_at_root hμ ha hp (y := y)
  have hP : (polePoly μ).eval a ≠ 0 := polePoly_eval_ne_zero ha
  apply mul_left_cancel₀ hP
  linear_combination h

/-- The squared linear form `\ell_a(y)^2` equals `-\sum_i f_i(x, y) / (a - \mu_i)` (relating
equation `\label{linear}` directly to the residue functions `integrableFn`). -/
theorem eigenLinearForm_sq_eq_neg_sum_integrableFn {N : ℕ} {μ x y : Fin N → K}
    (hμ : Function.Injective μ) {a : K} (ha : ∀ i : Fin N, a ≠ μ i)
    (hp : (auxPoly μ x).eval a = 0) :
    (eigenLinearForm μ x a y) ^ 2 = -∑ i : Fin N, integrableFn μ x y i / (a - μ i) := by
  have h1 := integrablePoly_eval_at_root hμ ha hp (y := y)
  rw [integrablePoly_eval_eq_mul_sum μ x y ha] at h1
  have hP : (polePoly μ).eval a ≠ 0 := polePoly_eval_ne_zero ha
  apply mul_left_cancel₀ hP
  linear_combination h1

/-- On `Q \cap Q_1`, the linear form `\ell_a` at a root `a` of `auxPoly μ x` vanishes on the
conormal subspace `\mathrm{span}\{x, \mu x\}`, hence descends to `T^*_{[x]} X`. -/
theorem eigenLinearForm_conormal_invariant {N : ℕ} {μ x y w : Fin N → K}
    (hx : OnQuadricIntersection μ x) {a : K} (ha : ∀ i : Fin N, a ≠ μ i)
    (hp : (auxPoly μ x).eval a = 0) (hw : w ∈ conormalSubspace μ x) :
    eigenLinearForm μ x a (y + w) = eigenLinearForm μ x a y := by
  rw [eigenLinearForm_add]
  suffices h0 : eigenLinearForm μ x a w = 0 by rw [h0, add_zero]
  rcases mem_conormalSubspace_iff.mp hw with ⟨t, s, rfl⟩
  rw [eigenLinearForm_add, eigenLinearForm_smul, eigenLinearForm_smul]
  have hsum0 : ∑ i : Fin N, x i ^ 2 / (a - μ i) = 0 :=
    sum_x_sq_div_eq_zero_of_auxPoly_eval ha hp
  have hx0 : eigenLinearForm μ x a x = 0 := by
    rw [eigenLinearForm_def]
    simpa [sq] using hsum0
  have hq : ∑ i : Fin N, x i ^ 2 = 0 := ((onQuadricIntersection_iff μ x).mp hx).2.1
  have hmux0 : eigenLinearForm μ x a (muScale μ x) = 0 := by
    rw [eigenLinearForm_def]
    have hsplit : ∑ i : Fin N, x i * muScale μ x i / (a - μ i) =
        a * (∑ i : Fin N, x i ^ 2 / (a - μ i)) - ∑ i : Fin N, x i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hai : a - μ i ≠ 0 := sub_ne_zero.mpr (ha i)
      simp only [muScale_apply]
      field_simp [hai]
      ring
    rw [hsplit, hsum0, hq]
    ring
  rw [hx0, hmux0]
  ring

end EigenvaluesAtRoots

end Papers.arxiv_2506_23671
