module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Trabelsi, "From Symmetric Toeplitz
   Hamiltonians to Quantum Circuits", arXiv:2508.10167, https://arxiv.org/abs/2508.10167.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2508_10167.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# First-Order Lie–Trotter Product Bounds and Partial-Involution Exponentials (`arXiv:2508.10167`)

Quantitative first-order Lie–Trotter product error bounds and convergence for Section 2.3
(`main.tex:205-209, 222`) and Section 3 (`main.tex:341`) of Rayan Trabelsi,
*"From Symmetric Toeplitz Hamiltonians to Quantum Circuits"* (`arXiv:2508.10167`), together with
closed-form matrix exponentials for partial-involution generators ($A^2 = Q$ with $Q^2 = Q$).

## Main results

* `trotter_list_error_le`, `tendsto_trotter_list`: $O(1 / u)$ operator-norm error bound and
  convergence of the first-order Lie–Trotter product formula for any finite list of matrices.
* `trotter_two_error_le`, `tendsto_trotter_two`: two-matrix specialization (`main.tex:222, 341`).
* `tendsto_trotter_hamiltonian`: Trotter–Suzuki convergence for the symmetric Toeplitz
  decomposition $H = \sum_{k=0}^{2^n - 1} M_k$ (`main.tex:207`).
* `exp_neg_I_smul_of_sq_proj`, `exp_neg_I_smul_of_mul_self_eq_one`: exact matrix exponential
  formulas for generators satisfying $A^2 = Q$ ($Q^2 = Q$, $QA = AQ = A$) and involutions
  $A^2 = 1$.
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2508_10167

/-! ### 1. Quantitative First-Order Lie–Trotter Product Formula -/

section LieTrotter

private lemma real_exp_sub_one_sub_le {r : ℝ} (hr : 0 ≤ r) :
    Real.exp r - 1 - r ≤ r ^ 2 / 2 * Real.exp r := by
  have htsum : Real.exp r = ∑' k : ℕ, r ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsum : Summable fun k : ℕ ↦ r ^ k / (k.factorial : ℝ) := Real.summable_pow_div_factorial r
  have hsplit := hsum.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one] at hsplit
  have hdiff : Real.exp r - 1 - r = ∑' k : ℕ, r ^ (k + 2) / ((k + 2).factorial : ℝ) := by
    rw [htsum]
    linarith
  rw [hdiff, htsum, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) (hsum.comp_injective (add_left_injective 2))
    (hsum.mul_left _)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hfac_le : (2 : ℝ) * (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
    have : 2 * k.factorial ≤ (k + 2).factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      calc
        2 * k.factorial ≤ (k + 2) * k.factorial := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (k + 2) * ((k + 1) * k.factorial) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
    exact_mod_cast this
  have hrk : 0 ≤ r ^ k := pow_nonneg hr k
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  rw [pow_add, div_mul_div_comm, mul_comm (r ^ k) (r ^ 2)]
  exact div_le_div_of_nonneg_left (mul_nonneg hr2 hrk) (by positivity) hfac_le

private lemma real_exp_sub_one_sub_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp a - 1 - a ≤ Real.exp b - 1 - b := by
  have hd : 0 ≤ b - a := sub_nonneg.mpr hab
  have hba : Real.exp b = Real.exp a * Real.exp (b - a) := by
    rw [← Real.exp_add, add_sub_cancel]
  have h1 : 1 ≤ Real.exp a := Real.one_le_exp ha
  have h2 : b - a ≤ Real.exp (b - a) - 1 := by linarith [Real.add_one_le_exp (b - a)]
  nlinarith

section BanachAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private lemma norm_pow_le_of_one (h1 : ‖(1 : A)‖ ≤ 1) (x : A) :
    ∀ k : ℕ, ‖x ^ k‖ ≤ ‖x‖ ^ k
  | 0 => by simpa using h1
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le_of_one h1 x k)
      (norm_nonneg x))

omit [CompleteSpace A] in
private lemma norm_exp_le_of_one (h1 : ‖(1 : A)‖ ≤ 1) (x : A) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsum : Summable fun k : ℕ ↦ ‖x‖ ^ k / (k.factorial : ℝ) :=
    Real.summable_pow_div_factorial ‖x‖
  have hnorm_le : ∀ k : ℕ, ‖((k.factorial : ℝ)⁻¹) • x ^ k‖ ≤ ‖x‖ ^ k / (k.factorial : ℝ) := by
    intro k
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le_of_one h1 x k) (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x)).trans
    (Summable.tsum_le_tsum hnorm_le (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x) hsum)

private lemma norm_exp_sub_one_sub_le_of_one (h1 : ‖(1 : A)‖ ≤ 1) (x : A) :
    ‖NormedSpace.exp x - (1 + x)‖ ≤ Real.exp ‖x‖ - 1 - ‖x‖ := by
  have hsumA : Summable fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • x ^ k :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) x
  have hsplitA := hsumA.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplitA
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
    Nat.factorial_one, pow_one] at hsplitA
  have hdiffA : NormedSpace.exp x - (1 + x) =
      ∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹) • x ^ (k + 2) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (eq_sub_of_add_eq' hsplitA).symm
  have hsumR : Summable fun k : ℕ ↦ ‖x‖ ^ k / (k.factorial : ℝ) :=
    Real.summable_pow_div_factorial ‖x‖
  have hsplitR := hsumR.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplitR
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one] at hsplitR
  have hdiffR : Real.exp ‖x‖ - 1 - ‖x‖ =
      ∑' k : ℕ, ‖x‖ ^ (k + 2) / ((k + 2).factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    linarith
  rw [hdiffA, hdiffR]
  have hsumN : Summable fun k : ℕ ↦ ‖(((k + 2).factorial : ℝ)⁻¹) • x ^ (k + 2)‖ :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x).comp_injective (add_left_injective 2)
  refine (norm_tsum_le_tsum_norm hsumN).trans ?_
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hsumN
    (hsumR.comp_injective (add_left_injective 2))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le_of_one h1 x (k + 2))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

omit [CompleteSpace A] in
private lemma norm_list_prod_exp_le (h1 : ‖(1 : A)‖ ≤ 1) (L : List A) :
    ‖(L.map NormedSpace.exp).prod‖ ≤ Real.exp (L.map norm).sum := by
  induction L with
  | nil => simpa using h1
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Real.exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_exp_le_of_one h1 a) ih (norm_nonneg _)
      (Real.exp_nonneg _))

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private lemma norm_list_sum_le (L : List A) :
    ‖L.sum‖ ≤ (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.sum_cons, List.map_cons]
    linarith [norm_add_le a L.sum]

private lemma norm_list_prod_exp_sub_one_sub_sum_le (h1 : ‖(1 : A)‖ ≤ 1) (L : List A) :
    ‖(L.map NormedSpace.exp).prod - (1 + L.sum)‖ ≤
      Real.exp (L.map norm).sum - 1 - (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    set P := (L.map NormedSpace.exp).prod
    set S := L.sum
    set M := (L.map norm).sum
    have hdecomp :
        NormedSpace.exp a * P - (1 + (a + S)) =
          (NormedSpace.exp a - (1 + a)) * P + (1 + a) * (P - (1 + S)) + a * S := by
      noncomm_ring
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [hdecomp]
    have hP : ‖P‖ ≤ Real.exp M := norm_list_prod_exp_le h1 L
    have hS : ‖S‖ ≤ M := norm_list_sum_le L
    have hM : 0 ≤ M := List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
      exact norm_nonneg y
    have hRa : ‖NormedSpace.exp a - (1 + a)‖ ≤ Real.exp ‖a‖ - 1 - ‖a‖ :=
      norm_exp_sub_one_sub_le_of_one h1 a
    have h1a : ‖(1 : A) + a‖ ≤ 1 + ‖a‖ := by linarith [norm_add_le (1 : A) a]
    have hstep1 : ‖(NormedSpace.exp a - (1 + a)) * P‖ ≤ (Real.exp ‖a‖ - 1 - ‖a‖) * Real.exp M :=
      (norm_mul_le _ _).trans (mul_le_mul hRa hP (norm_nonneg _)
        (by linarith [Real.add_one_le_exp ‖a‖]))
    have hstep2 : ‖(1 + a) * (P - (1 + S))‖ ≤ (1 + ‖a‖) * (Real.exp M - 1 - M) :=
      (norm_mul_le _ _).trans (mul_le_mul h1a ih (norm_nonneg _) (by positivity))
    have hstep3 : ‖a * S‖ ≤ ‖a‖ * M :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hS (norm_nonneg a))
    have htri : ‖(NormedSpace.exp a - (1 + a)) * P + (1 + a) * (P - (1 + S)) + a * S‖ ≤
        ‖(NormedSpace.exp a - (1 + a)) * P‖ + ‖(1 + a) * (P - (1 + S))‖ + ‖a * S‖ := by
      linarith [norm_add_le ((NormedSpace.exp a - (1 + a)) * P + (1 + a) * (P - (1 + S))) (a * S),
        norm_add_le ((NormedSpace.exp a - (1 + a)) * P) ((1 + a) * (P - (1 + S)))]
    have halg : (Real.exp ‖a‖ - 1 - ‖a‖) * Real.exp M + (1 + ‖a‖) * (Real.exp M - 1 - M) +
        ‖a‖ * M = Real.exp (‖a‖ + M) - 1 - (‖a‖ + M) := by
      rw [Real.exp_add]
      ring
    linarith

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private lemma norm_pow_sub_pow_le (h1 : ‖(1 : A)‖ ≤ 1) {X Y : A} {R : ℝ}
    (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R) (hR : 0 ≤ R) :
    ∀ u : ℕ, ‖X ^ (u + 1) - Y ^ (u + 1)‖ ≤ ((u + 1 : ℕ) : ℝ) * R ^ u * ‖X - Y‖
  | 0 => by simp
  | u + 1 => by
    have hdecomp : X ^ (u + 2) - Y ^ (u + 2) =
        X * (X ^ (u + 1) - Y ^ (u + 1)) + (X - Y) * Y ^ (u + 1) := by
      rw [pow_succ' X (u + 1), pow_succ' Y (u + 1)]
      noncomm_ring
    rw [hdecomp]
    have h1' : ‖X * (X ^ (u + 1) - Y ^ (u + 1))‖ ≤
        R * (((u + 1 : ℕ) : ℝ) * R ^ u * ‖X - Y‖) :=
      (norm_mul_le _ _).trans
        (mul_le_mul hX (norm_pow_sub_pow_le h1 hX hY hR u) (norm_nonneg _) hR)
    have hYpow : ‖Y ^ (u + 1)‖ ≤ R ^ (u + 1) :=
      (norm_pow_le_of_one h1 Y (u + 1)).trans (pow_le_pow_left₀ (norm_nonneg Y) hY (u + 1))
    have h2' : ‖(X - Y) * Y ^ (u + 1)‖ ≤ ‖X - Y‖ * R ^ (u + 1) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hYpow (norm_nonneg _))
    have htri := norm_add_le (X * (X ^ (u + 1) - Y ^ (u + 1))) ((X - Y) * Y ^ (u + 1))
    have halg : R * (((u + 1 : ℕ) : ℝ) * R ^ u * ‖X - Y‖) + ‖X - Y‖ * R ^ (u + 1) =
        ((u + 2 : ℕ) : ℝ) * R ^ (u + 1) * ‖X - Y‖ := by
      push_cast
      rw [pow_succ]
      ring
    linarith

private lemma trotter_banach_error_le (h1 : ‖(1 : A)‖ ≤ 1) (L : List A) {u : ℕ} (hu : 1 ≤ u) :
    ‖((L.map fun X ↦ NormedSpace.exp (((u : ℝ)⁻¹) • X)).prod) ^ u - NormedSpace.exp L.sum‖ ≤
      ((L.map norm).sum) ^ 2 * Real.exp (L.map norm).sum / (u : ℝ) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  set M := (L.map norm).sum
  have hM : 0 ≤ M := List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
    exact norm_nonneg y
  have hv_pos : (0 : ℝ) < ((v + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos v)
  let L' : List A := L.map fun X ↦ (((v + 1 : ℕ) : ℝ)⁻¹) • X
  have hL'_prod : (L'.map NormedSpace.exp).prod =
      (L.map fun X ↦ NormedSpace.exp ((((v + 1 : ℕ) : ℝ)⁻¹) • X)).prod := by
    simp [L', List.map_map, Function.comp_def]
  have hL'_sum : L'.sum = (((v + 1 : ℕ) : ℝ)⁻¹) • L.sum := by
    have haux : ∀ K : List A,
        (K.map fun X ↦ (((v + 1 : ℕ) : ℝ)⁻¹) • X).sum = (((v + 1 : ℕ) : ℝ)⁻¹) • K.sum := by
      intro K
      induction K with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, smul_add, ih]
    exact haux L
  have hL'_M : (L'.map norm).sum = M / ((v + 1 : ℕ) : ℝ) := by
    have haux : ∀ K : List A,
        ((K.map fun X ↦ (((v + 1 : ℕ) : ℝ)⁻¹) • X).map norm).sum =
          (K.map norm).sum / ((v + 1 : ℕ) : ℝ) := by
      intro K
      induction K with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hv_pos.le), ih]
        ring
    exact haux L
  have hexp_pow : (NormedSpace.exp L'.sum) ^ (v + 1) = NormedSpace.exp L.sum := by
    rw [← NormedSpace.exp_nsmul, hL'_sum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hv_pos.ne', one_smul]
  rw [← hL'_prod, ← hexp_pow]
  set X := (L'.map NormedSpace.exp).prod
  set Y := NormedSpace.exp L'.sum
  set R := Real.exp (M / ((v + 1 : ℕ) : ℝ))
  have hX : ‖X‖ ≤ R := by
    simpa [X, R, hL'_M] using norm_list_prod_exp_le h1 L'
  have hY : ‖Y‖ ≤ R := by
    refine (norm_exp_le_of_one h1 L'.sum).trans ?_
    exact Real.exp_le_exp.mpr (by simpa [hL'_M] using norm_list_sum_le L')
  have hXY : ‖X - Y‖ ≤ (M / ((v + 1 : ℕ) : ℝ)) ^ 2 * R := by
    have hstep1 : ‖X - (1 + L'.sum)‖ ≤ R - 1 - M / ((v + 1 : ℕ) : ℝ) := by
      simpa [X, R, hL'_M] using norm_list_prod_exp_sub_one_sub_sum_le h1 L'
    have hstep2 : ‖Y - (1 + L'.sum)‖ ≤ R - 1 - M / ((v + 1 : ℕ) : ℝ) := by
      refine (norm_exp_sub_one_sub_le_of_one h1 L'.sum).trans ?_
      exact real_exp_sub_one_sub_mono (norm_nonneg _) (by simpa [hL'_M] using norm_list_sum_le L')
    have htri : ‖X - Y‖ ≤ ‖X - (1 + L'.sum)‖ + ‖Y - (1 + L'.sum)‖ := by
      have : X - Y = (X - (1 + L'.sum)) - (Y - (1 + L'.sum)) := by abel
      rw [this]
      exact norm_sub_le _ _
    have hquad := real_exp_sub_one_sub_le (div_nonneg hM hv_pos.le)
    linarith
  have hpow := norm_pow_sub_pow_le h1 hX hY (Real.exp_nonneg _) v
  have hRpow : R ^ v * R = Real.exp M := by
    rw [← pow_succ, ← Real.exp_nat_mul]
    congr 1
    field_simp [hv_pos.ne']
  calc
    ‖X ^ (v + 1) - Y ^ (v + 1)‖
        ≤ ((v + 1 : ℕ) : ℝ) * R ^ v * ‖X - Y‖ := hpow
    _ ≤ ((v + 1 : ℕ) : ℝ) * R ^ v * ((M / ((v + 1 : ℕ) : ℝ)) ^ 2 * R) := by
      exact mul_le_mul_of_nonneg_left hXY (by positivity)
    _ = M ^ 2 * (R ^ v * R) / ((v + 1 : ℕ) : ℝ) := by
      field_simp [hv_pos.ne']
    _ = M ^ 2 * Real.exp M / ((v + 1 : ℕ) : ℝ) := by rw [hRpow]

end BanachAlgebra

/-- Operator-norm bound on `1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ`. -/
private lemma linfty_opNorm_one_le (n : ℕ) :
    (open scoped Matrix.Norms.Operator in
      ‖(1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖) ≤ 1 := by
  open scoped Matrix.Norms.Operator in
  rw [Matrix.linfty_opNorm_def]
  norm_cast
  refine Finset.sup_le fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Quantitative first-order Lie–Trotter product error bound in the matrix `L∞` operator norm
(`main.tex:207`): for any finite list `L` of `2 ^ n × 2 ^ n` complex matrices and Trotter step
count `u ≥ 1`, the approximation error decays at rate `O(1 / u)`. -/
theorem trotter_list_error_le {n : ℕ} (L : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    {u : ℕ} (hu : 1 ≤ u) :
    (open scoped Matrix.Norms.Operator in
      ‖((L.map fun X ↦ NormedSpace.exp (((u : ℝ)⁻¹) • X)).prod) ^ u -
        NormedSpace.exp L.sum‖) ≤
      (open scoped Matrix.Norms.Operator in
        ((L.map norm).sum) ^ 2 * Real.exp (L.map norm).sum / (u : ℝ)) := by
  open scoped Matrix.Norms.Operator in
  exact trotter_banach_error_le (linfty_opNorm_one_le n) L hu

/-- First-order Lie–Trotter product convergence (`main.tex:207`): as the Trotter step count
`u → ∞`, `((∏_{X ∈ L} exp (u⁻¹ • X)) ^ u)` converges to `exp (∑_{X ∈ L} X)`. -/
theorem tendsto_trotter_list {n : ℕ} (L : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) :
    Filter.Tendsto
      (fun u : ℕ ↦ ((L.map fun X ↦ NormedSpace.exp (((u : ℝ)⁻¹) • X)).prod) ^ u)
      Filter.atTop (𝓝 (NormedSpace.exp L.sum)) := by
  open scoped Matrix.Norms.Operator in
  have htop : Filter.Tendsto
      (fun u : ℕ ↦ ‖((L.map fun X ↦ NormedSpace.exp (((u : ℝ)⁻¹) • X)).prod) ^ u -
        NormedSpace.exp L.sum‖)
      Filter.atTop (𝓝 0) := by
    have hzero : Filter.Tendsto
        (fun u : ℕ ↦ ((L.map norm).sum) ^ 2 * Real.exp (L.map norm).sum / (u : ℝ))
        Filter.atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          (((L.map norm).sum) ^ 2 * Real.exp (L.map norm).sum)
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [Filter.eventually_ge_atTop 1] with u hu
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using trotter_list_error_le L hu
  exact tendsto_iff_norm_sub_tendsto_zero.mpr htop

/-- Two-term first-order Lie–Trotter product error bound (`main.tex:222, 341`). -/
theorem trotter_two_error_le {n : ℕ} (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    {v : ℕ} (hv : 1 ≤ v) :
    (open scoped Matrix.Norms.Operator in
      ‖(NormedSpace.exp (((v : ℝ)⁻¹) • A) * NormedSpace.exp (((v : ℝ)⁻¹) • B)) ^ v -
        NormedSpace.exp (A + B)‖) ≤
      (open scoped Matrix.Norms.Operator in
        (‖A‖ + ‖B‖) ^ 2 * Real.exp (‖A‖ + ‖B‖) / (v : ℝ)) := by
  open scoped Matrix.Norms.Operator in
  simpa using trotter_list_error_le [A, B] hv

/-- Two-term first-order Lie–Trotter convergence (`main.tex:222, 341`):
`(exp (v⁻¹ • A) * exp (v⁻¹ • B)) ^ v → exp (A + B)` as `v → ∞`. -/
theorem tendsto_trotter_two {n : ℕ} (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Filter.Tendsto
      (fun v : ℕ ↦ (NormedSpace.exp (((v : ℝ)⁻¹) • A) * NormedSpace.exp (((v : ℝ)⁻¹) • B)) ^ v)
      Filter.atTop (𝓝 (NormedSpace.exp (A + B))) := by
  simpa using tendsto_trotter_list [A, B]

/-- First-order Trotter–Suzuki convergence for the full symmetric Toeplitz Hamiltonian
decomposition $H = \sum_{k=0}^{2^n-1} M_k$ (`main.tex:205-209`). -/
theorem tendsto_trotter_hamiltonian (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    Filter.Tendsto
      (fun u : ℕ ↦
        (((List.finRange (2 ^ n)).map fun k ↦
          NormedSpace.exp ((-Complex.I * ((t / (u : ℝ)) : ℂ)) • diagComponent n a k.val)).prod) ^ u)
      Filter.atTop (𝓝 (NormedSpace.exp ((-Complex.I * (t : ℂ)) • symmToeplitz (2 ^ n) a))) := by
  let L : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :=
    (List.finRange (2 ^ n)).map fun k ↦ (-Complex.I * (t : ℂ)) • diagComponent n a k.val
  have hsum : L.sum = (-Complex.I * (t : ℂ)) • symmToeplitz (2 ^ n) a := by
    rw [symmToeplitz_eq_sum_diagComponent, Finset.smul_sum]
    dsimp [L]
    rw [← Fin.sum_univ_def]
  have hmap : ∀ u : ℕ,
      (L.map fun X ↦ NormedSpace.exp (((u : ℝ)⁻¹) • X)) =
        (List.finRange (2 ^ n)).map fun k ↦
          NormedSpace.exp ((-Complex.I * ((t / (u : ℝ)) : ℂ)) • diagComponent n a k.val) := by
    intro u
    dsimp [L]
    rw [List.map_map]
    refine List.map_congr_left fun k _ ↦ ?_
    simp only [Function.comp_apply]
    congr 1
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring
  simpa [hsum, hmap] using tendsto_trotter_list L

end LieTrotter

/-! ### 2. Exact Exponential Formulas for Partial-Involution Operators -/

section ExponentialAlgebra

private lemma exp_neg_I_smul_of_sq_proj_banach {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B]
    {A Q : B} (hAA : A * A = Q) (hQQ : Q * Q = Q) (hQA : Q * A = A) (hAQ : A * Q = A) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • A) =
      (1 - Q) + (Real.cos θ : ℂ) • Q - (Complex.I * Real.sin θ) • A := by
  let g : ℂ → B := fun z ↦
    (1 - Q) + Complex.cos z • Q + (Complex.I * Complex.sin z) • A
  let f : ℂ → B := fun z ↦
    NormedSpace.exp (z • ((-Complex.I : ℂ) • A))
  have hg_deriv : ∀ z : ℂ, HasDerivAt g (g z * ((Complex.I : ℂ) • A)) z := by
    intro z
    have hcos : HasDerivAt Complex.cos (-Complex.sin z) z := Complex.hasDerivAt_cos z
    have hsin : HasDerivAt (fun w : ℂ ↦ Complex.I * Complex.sin w)
        (Complex.I * Complex.cos z) z := by
      simpa using (Complex.hasDerivAt_sin z).const_mul Complex.I
    have hd : HasDerivAt g
        ((-Complex.sin z) • Q + (Complex.I * Complex.cos z) • A) z := by
      have h1 := ((hasDerivAt_const z (1 - Q)).fun_add (hcos.smul_const Q)).fun_add
        (hsin.smul_const A)
      simpa [g] using h1
    have heq : (-Complex.sin z) • Q + (Complex.I * Complex.cos z) • A =
        g z * ((Complex.I : ℂ) • A) := by
      dsimp [g]
      rw [add_mul, add_mul, sub_mul, one_mul, mul_smul_comm, mul_smul_comm,
        smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        hQA, hAA, smul_smul, smul_smul, sub_self, zero_add]
      have hI2 : (Complex.I * Complex.sin z) * Complex.I = -Complex.sin z := by
        linear_combination Complex.sin z * Complex.I_sq
      rw [hI2, add_comm]
    rw [← heq]
    exact hd
  have hf_deriv : ∀ z : ℂ, HasDerivAt f (((-Complex.I : ℂ) • A) * f z) z := fun z ↦
    hasDerivAt_exp_smul_const' ((-Complex.I : ℂ) • A) z
  have hprod_deriv : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ g w * f w) 0 z := by
    intro z
    have hmul := (hg_deriv z).mul (hf_deriv z)
    have hzero : g z * ((Complex.I : ℂ) • A) * f z + g z * (((-Complex.I : ℂ) • A) * f z) = 0 := by
      rw [mul_assoc (g z) ((Complex.I : ℂ) • A) (f z), neg_smul, neg_mul, mul_neg, add_neg_cancel]
    rw [hzero] at hmul
    exact hmul
  have hconst : g (θ : ℂ) * f (θ : ℂ) = g 0 * f 0 :=
    is_const_of_deriv_eq_zero (fun z ↦ (hprod_deriv z).differentiableAt)
      (fun z ↦ (hprod_deriv z).deriv) (θ : ℂ) 0
  have h0 : g 0 * f 0 = 1 := by
    dsimp [g, f]
    rw [Complex.cos_zero, Complex.sin_zero, mul_zero, zero_smul, add_zero, one_smul,
      sub_add_cancel, zero_smul, NormedSpace.exp_zero, one_mul]
  rw [h0] at hconst
  have hleft : ((1 - Q) + Complex.cos (θ : ℂ) • Q - (Complex.I * Complex.sin (θ : ℂ)) • A) *
      g (θ : ℂ) = 1 := by
    dsimp [g]
    set c : ℂ := Complex.cos (θ : ℂ)
    set s : ℂ := Complex.I * Complex.sin (θ : ℂ)
    have h1Q : (1 - Q) * (1 - Q) = 1 - Q := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hQQ]
      abel
    have h1Q_Q : (1 - Q) * Q = 0 := by rw [sub_mul, one_mul, hQQ, sub_self]
    have hQ_1Q : Q * (1 - Q) = 0 := by rw [mul_sub, mul_one, hQQ, sub_self]
    have h1Q_A : (1 - Q) * A = 0 := by rw [sub_mul, one_mul, hQA, sub_self]
    have hA_1Q : A * (1 - Q) = 0 := by rw [mul_sub, mul_one, hAQ, sub_self]
    have hcs : c * c - s * s = 1 := by
      have h1 : Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 = 1 :=
        Complex.cos_sq_add_sin_sq (θ : ℂ)
      dsimp [c, s]
      linear_combination h1 - Complex.sin (θ : ℂ) ^ 2 * Complex.I_sq
    have hexpand : ((1 - Q) + c • Q - s • A) * ((1 - Q) + c • Q + s • A) =
        (1 - Q) * (1 - Q) + c • ((1 - Q) * Q) + s • ((1 - Q) * A) +
          (c • (Q * (1 - Q)) + (c * c) • (Q * Q) + (c * s) • (Q * A)) -
          (s • (A * (1 - Q)) + (s * c) • (A * Q) + (s * s) • (A * A)) := by
      rw [sub_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
        mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
        mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, smul_smul, smul_smul]
    rw [hexpand, h1Q, h1Q_Q, h1Q_A, hQ_1Q, hQQ, hQA, hA_1Q, hAQ, hAA]
    simp only [smul_zero]
    rw [mul_comm s c]
    have hsimpl : (1 - Q) + 0 + 0 + (0 + (c * c) • Q + (c * s) • A) -
        (0 + (c * s) • A + (s * s) • Q) = (1 - Q) + (c * c - s * s) • Q := by
      rw [sub_smul]
      abel
    rw [hsimpl, hcs, one_smul, sub_add_cancel]
  have hfθ : f (θ : ℂ) = NormedSpace.exp ((-Complex.I * (θ : ℂ)) • A) := by
    change NormedSpace.exp ((θ : ℂ) • ((-Complex.I : ℂ) • A)) = _
    congr 1
    rw [smul_smul, mul_comm]
  have hres : NormedSpace.exp ((-Complex.I * (θ : ℂ)) • A) =
      (1 - Q) + Complex.cos (θ : ℂ) • Q - (Complex.I * Complex.sin (θ : ℂ)) • A := by
    calc
      NormedSpace.exp ((-Complex.I * (θ : ℂ)) • A) = 1 * f (θ : ℂ) := by rw [hfθ, one_mul]
      _ = (((1 - Q) + Complex.cos (θ : ℂ) • Q - (Complex.I * Complex.sin (θ : ℂ)) • A) *
            g (θ : ℂ)) * f (θ : ℂ) := by rw [hleft]
      _ = ((1 - Q) + Complex.cos (θ : ℂ) • Q - (Complex.I * Complex.sin (θ : ℂ)) • A) *
            (g (θ : ℂ) * f (θ : ℂ)) := by rw [mul_assoc]
      _ = (1 - Q) + Complex.cos (θ : ℂ) • Q - (Complex.I * Complex.sin (θ : ℂ)) • A := by
        rw [hconst, mul_one]
  simpa [Complex.ofReal_cos, Complex.ofReal_sin] using hres

/-- Closed-form exponential of `-i θ A` whenever `A * A = Q` is a projection (`Q * Q = Q`,
`Q * A = A * Q = A`): `exp (-i θ A) = (1 - Q) + cos θ • Q - (i sin θ) • A`. -/
theorem exp_neg_I_smul_of_sq_proj {N : ℕ} {A Q : Matrix (Fin N) (Fin N) ℂ}
    (hAA : A * A = Q) (hQQ : Q * Q = Q) (hQA : Q * A = A) (hAQ : A * Q = A) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • A) =
      (1 - Q) + (Real.cos θ : ℂ) • Q - (Complex.I * Real.sin θ) • A := by
  open scoped Matrix.Norms.Operator in
  exact exp_neg_I_smul_of_sq_proj_banach hAA hQQ hQA hAQ θ

/-- Exponential of an involution (`A * A = 1`): `exp (-i θ A) = cos θ • 1 - (i sin θ) • A`. -/
theorem exp_neg_I_smul_of_mul_self_eq_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A * A = 1) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • A) =
      (Real.cos θ : ℂ) • 1 - (Complex.I * Real.sin θ) • A := by
  have h := exp_neg_I_smul_of_sq_proj hA (Matrix.one_mul 1) (Matrix.one_mul A) (Matrix.mul_one A) θ
  simpa using h

end ExponentialAlgebra

end Papers.arxiv_2508_10167
