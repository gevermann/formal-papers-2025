module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Linh Nguyen, Tuan K. Do,
   Tzu-Chieh Wei, Trung V. Phan, "Quantum Algorithm for Estimating Ollivier-Ricci Curvature",
   arXiv:2512.09822, https://arxiv.org/abs/2512.09822. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2512_09822.BlockEncoding
public import Papers.arxiv_2512_09822.ChebyshevLifting

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev-Binomial Expansions and Positive Power QSVT (Lemma 3.2)

This module builds on `ChebyshevLifting` to establish the exact Chebyshev expansion of
`(1 - x^2)^k`, its Chernoff–Hoeffding tail bound, the ODE remainder bound for the binomial series
of `(1 - t)^r`, and an unconditional standard-axiom proof of **Lemma 3.2** (`lemma: positive`,
`main.tex:247-252`).

## Main definitions

* `binomChebWeight`, `binomPosCoeff`, `binomPartialSum`: binomial-Chebyshev expansion and
  degree-`d` truncated binomial approximation to `(1 - t)^r`.
* `posPowerRealCoeffs`, `posPowerCoeffs`, `posPowerNorm`, `posPowerD`, `posPowerM`,
  `posPowerBlockEncoding`: explicit unitary circuit block-encoding `(M/γ)^c / 2` using `2 * m₀`
  controlled calls to `U_M` / `U_Mᴴ`.

## Main results

* `one_sub_sq_pow_eq_chebyshev` and `sum_binomChebWeight_tail_le`: exact Chebyshev expansion of
  `(1 - x^2)^k` and Chernoff–Hoeffding tail bound `≤ 2 exp(-m₀^2 / k)`.
* `binomPartialSum_bounds`: exact remainder `0 ≤ S_d(u) - (1 - u)^r ≤ u^d`.
* `isApproxBlockEncoding_posPower`: **Lemma 3.2** (`lemma: positive`, `main.tex:247-252`) with
  explicit degree `2 * m₀ = O(κ_M log(1/ε))` and input-error robustness.
* `l2_opNorm_diagProj_mul_posPower`: restricted-support variant for diagonal operators composed
  with a commuting diagonal projector (used in the repaired Lemma 3.3).
-/

public section

namespace Papers.arxiv_2512_09822

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

/-! ### Part 1: Chebyshev bounds, functional calculus, and binomial-Chebyshev expansion -/

/-- For `|x| ≤ 1`, every Chebyshev polynomial satisfies `|T_n(x)| ≤ 1`. -/
theorem abs_chebyshev_T_le_one (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x| ≤ 1 := by
  have hx' := abs_le.mp hx
  rw [← Real.cos_arccos hx'.1 hx'.2, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- Every odd Chebyshev polynomial vanishes at `0`: `T_{2m+1}(0) = 0`. -/
theorem eval_chebyshev_T_odd_zero (m : ℕ) :
    (Polynomial.Chebyshev.T ℝ ((2 * m + 1 : ℕ) : ℤ)).eval 0 = 0 := by
  induction m with
  | zero => simp [Polynomial.Chebyshev.T_one]
  | succ k ih =>
    have hT : Polynomial.Chebyshev.T ℝ ((2 * (k + 1) + 1 : ℕ) : ℤ) =
        2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((2 * k + 2 : ℕ) : ℤ) -
          Polynomial.Chebyshev.T ℝ ((2 * k + 1 : ℕ) : ℤ) := by
      have h := Polynomial.Chebyshev.T_add_two ℝ ((2 * k + 1 : ℕ) : ℤ)
      have heq1 : ((2 * (k + 1) + 1 : ℕ) : ℤ) = ((2 * k + 1 : ℕ) : ℤ) + 2 := by omega
      have heq2 : ((2 * k + 2 : ℕ) : ℤ) = ((2 * k + 1 : ℕ) : ℤ) + 1 := by omega
      rw [heq1, heq2]; exact h
    rw [hT]
    simp

/-- Evaluating a Chebyshev polynomial at a Hermitian matrix `A` agrees with its Hermitian
functional calculus `hA.cfc (fun x ↦ (T ℝ n).eval x)`. -/
theorem aeval_chebyshev_eq_cfc {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) (n : ℕ) :
    Polynomial.aeval A (Polynomial.Chebyshev.T ℂ (n : ℤ)) =
      hA.cfc (fun x ↦ (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, map_one, Polynomial.eval_one]
      exact (cfc_const_one hA).symm
    | 1 =>
      simp only [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.aeval_X, Polynomial.eval_X]
      exact (cfc_id_eq hA).symm
    | m + 2 =>
      have hTC : Polynomial.Chebyshev.T ℂ ((m + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℂ ((m + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.T ℂ (m : ℤ) := by
        push_cast; exact Polynomial.Chebyshev.T_add_two ℂ (m : ℤ)
      have hTR : ∀ x : ℝ, (Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ)).eval x =
          2 * x * (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval x -
            (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x := fun x ↦ by
        have h : Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ) =
            2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ) -
              Polynomial.Chebyshev.T ℝ (m : ℤ) := by
          push_cast; exact Polynomial.Chebyshev.T_add_two ℝ (m : ℤ)
        rw [h]; simp
      rw [hTC, map_sub, map_mul, map_mul, map_ofNat, Polynomial.aeval_X,
        ih (m + 1) (by omega), ih m (by omega)]
      have htwo : (2 : Matrix σ σ ℂ) = hA.cfc (fun _ ↦ 2) := by
        rw [Matrix.IsHermitian.cfc]
        have h2d : Matrix.diagonal
            (RCLike.ofReal ∘ (fun _ : ℝ ↦ (2 : ℝ)) ∘ hA.eigenvalues : σ → ℂ) =
            (2 : ℂ) • (1 : Matrix σ σ ℂ) := by
          ext i j; by_cases h : i = j <;> simp [h]
        rw [h2d, map_smul, map_one]
        ext i j; by_cases h : i = j <;> simp [h, Matrix.ofNat_apply]
      have h2A : (2 : Matrix σ σ ℂ) * A = hA.cfc (fun x ↦ 2 * x) := by
        rw [htwo]
        conv_lhs => arg 2; rw [← cfc_id_eq hA]
        rw [cfc_mul_cfc]; rfl
      rw [h2A, cfc_mul_cfc, cfc_sub_cfc]
      congr 1; ext x; exact (hTR x).symm

/-- Linear combination of real-weighted Chebyshev polynomials on a Hermitian matrix equals its
Hermitian functional calculus. -/
theorem sum_real_chebyshev_eq_cfc {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ ℂ} (hA : A.IsHermitian) {d : ℕ} (c : Fin (d + 1) → ℝ) :
    ∑ j : Fin (d + 1), (c j : ℂ) • Polynomial.aeval A (Polynomial.Chebyshev.T ℂ (j.1 : ℤ)) =
      hA.cfc (fun x ↦ ∑ j : Fin (d + 1), c j * (Polynomial.Chebyshev.T ℝ (j.1 : ℤ)).eval x) := by
  simp_rw [aeval_chebyshev_eq_cfc hA]
  simp only [Matrix.IsHermitian.cfc, ← map_smul, ← map_sum]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Function.comp_apply,
      smul_eq_mul]
    push_cast; rfl
  · simp [hij, Matrix.sum_apply]

private lemma sum_fin_even_only {M : Type*} [AddCommMonoid M] {m₀ : ℕ}
    (f : ℕ → M) (g : Fin (2 * m₀ + 1) → M)
    (heven : ∀ m (hm : m ≤ m₀), g ⟨2 * m, by omega⟩ = f m)
    (hodd : ∀ j : Fin (2 * m₀ + 1), j.1 % 2 ≠ 0 → g j = 0) :
    ∑ j : Fin (2 * m₀ + 1), g j = ∑ m ∈ Finset.range (m₀ + 1), f m := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (2 * m₀ + 1) ↦ j.1 % 2 = 0)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m₀ + 1) ↦ ¬j.1 % 2 = 0), g j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ hodd j (Finset.mem_filter.mp hj).2
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun j _ ↦ j.1 / 2) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ h
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    exact Fin.ext (by omega)
  · intro m hm
    rw [Finset.mem_range] at hm
    exact ⟨⟨2 * m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      by dsimp; omega⟩
  · intro j hj
    have h1 := (Finset.mem_filter.mp hj).2
    have hmk : j = ⟨2 * (j.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
    conv_lhs => rw [hmk]
    exact heven (j.1 / 2) (by omega)

/-- Non-negative Chebyshev weight of `T_{2m}(x)` in the expansion of `(1 - x^2)^k`. -/
noncomputable def binomChebWeight (k m : ℕ) : ℝ :=
  if m = 0 then (Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k)
  else 2 * (Nat.choose (2 * k) (k + m) : ℝ) / (2 : ℝ) ^ (2 * k)

theorem binomChebWeight_nonneg (k m : ℕ) : 0 ≤ binomChebWeight k m := by
  unfold binomChebWeight
  split_ifs <;> positivity

theorem binomChebWeight_eq_zero_of_gt {k m : ℕ} (h : k < m) : binomChebWeight k m = 0 := by
  unfold binomChebWeight
  have hne : m ≠ 0 := by omega
  have hgt : 2 * k < k + m := by omega
  simp [hne, Nat.choose_eq_zero_of_lt hgt]

/-- The binomial-Chebyshev weights sum to `1`: `∑_{m=0}^k binomChebWeight k m = 1`. -/
theorem sum_binomChebWeight (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), binomChebWeight k m = 1 := by
  have hpow : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  have htotal : (∑ j ∈ Finset.range (2 * k + 1), (Nat.choose (2 * k) j : ℝ)) =
      (2 : ℝ) ^ (2 * k) := by
    exact_mod_cast Nat.sum_range_choose (2 * k)
  have hsplit : ∑ j ∈ Finset.range (2 * k + 1), (Nat.choose (2 * k) j : ℝ) =
      (Nat.choose (2 * k) k : ℝ) +
        2 * ∑ m ∈ Finset.range k, (Nat.choose (2 * k) (k + 1 + m) : ℝ) := by
    have h1 : 2 * k + 1 = k + (k + 1) := by omega
    rw [h1, Finset.sum_range_add, Finset.sum_range_succ']
    have href : ∑ j ∈ Finset.range k, (Nat.choose (2 * k) j : ℝ) =
        ∑ m ∈ Finset.range k, (Nat.choose (2 * k) (k + 1 + m) : ℝ) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      have hsym : Nat.choose (2 * k) (k - 1 - m) = Nat.choose (2 * k) (k + 1 + m) :=
        (Nat.choose_symm_of_eq_add (show 2 * k = (k + 1 + m) + (k - 1 - m) by omega)).symm
      rw [hsym]
    have hshift : ∑ m ∈ Finset.range k, (Nat.choose (2 * k) (k + (m + 1)) : ℝ) =
        ∑ m ∈ Finset.range k, (Nat.choose (2 * k) (k + 1 + m) : ℝ) :=
      Finset.sum_congr rfl fun m _ ↦ by congr 2; omega
    rw [href, hshift]; simp only [add_zero]; ring
  rw [Finset.sum_range_succ']
  simp only [binomChebWeight, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  have hsum_eq : ∑ m ∈ Finset.range k,
      2 * (Nat.choose (2 * k) (k + (m + 1)) : ℝ) / (2 : ℝ) ^ (2 * k) =
      (2 * ∑ m ∈ Finset.range k, (Nat.choose (2 * k) (k + 1 + m) : ℝ)) / (2 : ℝ) ^ (2 * k) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ by
      rw [show k + (m + 1) = k + 1 + m by omega]
  rw [hsum_eq, add_comm, ← add_div, ← hsplit, htotal, div_self hpow]

private lemma four_mul_one_sub_sq_mul_T (m : ℤ) (x : ℝ) :
    4 * (1 - x ^ 2) * (Polynomial.Chebyshev.T ℝ m).eval x =
      2 * (Polynomial.Chebyshev.T ℝ m).eval x -
        (Polynomial.Chebyshev.T ℝ (m + 2)).eval x -
        (Polynomial.Chebyshev.T ℝ (m - 2)).eval x := by
  have hmul := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.T_mul_T ℝ m 2)
  have hT2 : (Polynomial.Chebyshev.T ℝ 2).eval x = 2 * x ^ 2 - 1 := by
    rw [Polynomial.Chebyshev.T_two]; simp
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, hT2] at hmul
  linarith

private lemma choose_add_two_eq (n j : ℕ) :
    Nat.choose (n + 2) j =
      (if 2 ≤ j then Nat.choose n (j - 2) else 0) +
        2 * (if 1 ≤ j then Nat.choose n (j - 1) else 0) +
        Nat.choose n j := by
  match j with
  | 0 => simp
  | 1 => simp [Nat.choose_one_right]; omega
  | r + 2 =>
    simp only [show 2 ≤ r + 2 by omega, show 1 ≤ r + 2 by omega, ↓reduceIte,
      Nat.add_sub_cancel, show r + 2 - 1 = r + 1 by omega]
    rw [Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one, show r + 1 + 1 = r + 2 from rfl]
    omega

theorem binomChebWeight_zero_le_half {b : ℕ} (hb : 1 ≤ b) :
    binomChebWeight b 0 ≤ 1 / 2 := by
  have hnat : ∀ n : ℕ, 1 ≤ n → 2 * Nat.choose (2 * n) n ≤ 2 ^ (2 * n) := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => decide
      | succ r =>
        have hih := ih (by omega)
        have hle1 : Nat.choose (2 * (r + 1)) (r + 2) ≤ Nat.choose (2 * (r + 1)) (r + 1) := by
          have h1 := Nat.choose_succ_right_eq (2 * (r + 1)) (r + 1)
          have h2 : 2 * (r + 1) - (r + 1) = r + 1 := by omega
          rw [h2] at h1
          have h3 : Nat.choose (2 * (r + 1)) (r + 2) * (r + 2) ≤
              Nat.choose (2 * (r + 1)) (r + 1) * (r + 2) := by
            nlinarith
          exact Nat.le_of_mul_le_mul_right h3 (by omega)
        have hsym : Nat.choose (2 * (r + 1)) r = Nat.choose (2 * (r + 1)) (r + 2) :=
          (Nat.choose_symm_of_eq_add (show 2 * (r + 1) = (r + 2) + r by omega)).symm
        have hstep := choose_add_two_eq (2 * (r + 1)) (r + 2)
        have h2r : 2 * (r + 1) + 2 = 2 * (r + 2) := by omega
        rw [h2r] at hstep
        simp only [show 2 ≤ r + 2 by omega, show 1 ≤ r + 2 by omega, ↓reduceIte,
          show r + 2 - 2 = r by omega, show r + 2 - 1 = r + 1 by omega] at hstep
        have h4 : Nat.choose (2 * (r + 2)) (r + 2) ≤ 4 * Nat.choose (2 * (r + 1)) (r + 1) := by
          omega
        have hpow : 2 ^ (2 * (r + 2)) = 4 * 2 ^ (2 * (r + 1)) := by
          rw [show 2 * (r + 2) = 2 * (r + 1) + 2 by omega, pow_add]; ring
        change 2 * Nat.choose (2 * (r + 2)) (r + 2) ≤ 2 ^ (2 * (r + 2))
        omega
  have hcast : (2 : ℝ) * (Nat.choose (2 * b) b : ℝ) ≤ (2 : ℝ) ^ (2 * b) := by
    exact_mod_cast hnat b hb
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * b) := by positivity
  simp only [binomChebWeight, ↓reduceIte]
  rw [div_le_div_iff₀ hpos (by norm_num)]
  linarith

private lemma one_sub_sq_pow_eq_symCheb (k : ℕ) (x : ℝ) :
    (1 - x ^ 2) ^ k =
      ((2 : ℝ) ^ (2 * k))⁻¹ * (-1 : ℝ) ^ k *
        ∑ j ∈ Finset.range (2 * k + 1),
          (-1 : ℝ) ^ j * (Nat.choose (2 * k) j : ℝ) *
            (Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) - 2 * (k : ℤ))).eval x := by
  induction k with
  | zero => simp [Polynomial.Chebyshev.T_zero]
  | succ k ih =>
    have hpow : (1 - x ^ 2) ^ (k + 1) = (1 - x ^ 2) * (1 - x ^ 2) ^ k := by ring
    rw [hpow, ih]
    set S : ℝ := ∑ j ∈ Finset.range (2 * k + 1),
      (-1 : ℝ) ^ j * (Nat.choose (2 * k) j : ℝ) *
        (Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) - 2 * (k : ℤ))).eval x
    set S' : ℝ := ∑ j ∈ Finset.range (2 * (k + 1) + 1),
      (-1 : ℝ) ^ j * (Nat.choose (2 * (k + 1)) j : ℝ) *
        (Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) - 2 * ((k + 1 : ℕ) : ℤ))).eval x
    have hstep : -4 * (1 - x ^ 2) * S = S' := by
      let f : ℕ → ℝ := fun j ↦
        (-1 : ℝ) ^ j * (Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) - 2 * ((k + 1 : ℕ) : ℤ))).eval x
      have hLHS : -4 * (1 - x ^ 2) * S =
          (∑ j ∈ Finset.range (2 * k + 1), (Nat.choose (2 * k) j : ℝ) * f (j + 2)) +
          2 * (∑ j ∈ Finset.range (2 * k + 1), (Nat.choose (2 * k) j : ℝ) * f (j + 1)) +
          (∑ j ∈ Finset.range (2 * k + 1), (Nat.choose (2 * k) j : ℝ) * f j) := by
        simp only [S, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hT := four_mul_one_sub_sq_mul_T (2 * (j : ℤ) - 2 * (k : ℤ)) x
        have heq0 : 2 * ((j : ℤ)) - 2 * (k : ℤ) - 2 = 2 * (j : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) := by
          push_cast; ring
        have heq1 : 2 * (j : ℤ) - 2 * (k : ℤ) =
            2 * ((j + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) := by
          push_cast; ring
        have heq2 : 2 * (j : ℤ) - 2 * (k : ℤ) + 2 =
            2 * ((j + 2 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) := by
          push_cast; ring
        have hp1 : (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ j) := by ring
        have hp2 : (-1 : ℝ) ^ (j + 2) = (-1 : ℝ) ^ j := by ring
        simp only [f, ← heq0, ← heq1, ← heq2, hp1, hp2]
        linear_combination -(Nat.choose (2 * k) j : ℝ) * (-1 : ℝ) ^ j * hT
      have hA : ∑ j ∈ Finset.range (2 * k + 1), (Nat.choose (2 * k) j : ℝ) * f (j + 2) =
          ∑ j ∈ Finset.range (2 * (k + 1) + 1),
            ((if 2 ≤ j then Nat.choose (2 * k) (j - 2) else 0 : ℕ) : ℝ) * f j := by
        have hlen : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
        conv_rhs => rw [hlen, Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [show ¬(2 ≤ 0) by omega, show ¬(2 ≤ 1) by omega, ↓reduceIte, Nat.cast_zero,
          zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [show 2 ≤ j + 1 + 1 by omega]
      have hB : ∑ j ∈ Finset.range (2 * k + 1), (Nat.choose (2 * k) j : ℝ) * f (j + 1) =
          ∑ j ∈ Finset.range (2 * (k + 1) + 1),
            ((if 1 ≤ j then Nat.choose (2 * k) (j - 1) else 0 : ℕ) : ℝ) * f j := by
        have hlen : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
        conv_rhs => rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ']
        have hzero : Nat.choose (2 * k) (2 * k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero,
          show 1 ≤ 2 * k + 2 by omega, show 2 * k + 2 - 1 = 2 * k + 1 by omega, hzero]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [show 1 ≤ j + 1 by omega]
      have hC : ∑ j ∈ Finset.range (2 * k + 1), (Nat.choose (2 * k) j : ℝ) * f j =
          ∑ j ∈ Finset.range (2 * (k + 1) + 1), (Nat.choose (2 * k) j : ℝ) * f j := by
        have hlen : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
        conv_rhs => rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ]
        simp [Nat.choose_eq_zero_of_lt (show 2 * k < 2 * k + 2 by omega)]
      rw [hLHS, hA, hB, hC, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc := congrArg (Nat.cast (R := ℝ)) (choose_add_two_eq (2 * k) j)
      have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
      simp only [f, h2k, hc]
      push_cast
      ring
    have h2pow : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (2 : ℝ) ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; norm_num; ring
    rw [h2pow, mul_inv, pow_succ]
    linear_combination -((2 : ℝ) ^ (2 * k))⁻¹ * (-1 : ℝ) ^ k * (4 : ℝ)⁻¹ * hstep

/-- **Exact Chebyshev expansion of `(1 - x^2)^k`**: for all `k : ℕ` and `x : ℝ`,
`(1 - x^2)^k = ∑_{m=0}^k (-1)^m binomChebWeight k m · T_{2m}(x)`. -/
theorem one_sub_sq_pow_eq_chebyshev (k : ℕ) (x : ℝ) :
    (1 - x ^ 2) ^ k =
      ∑ m ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ m * binomChebWeight k m *
          (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x := by
  rw [one_sub_sq_pow_eq_symCheb k x]
  have h1 : 2 * k + 1 = k + (k + 1) := by omega
  rw [h1, Finset.sum_range_add, Finset.sum_range_succ']
  have href : ∑ j ∈ Finset.range k,
      (-1 : ℝ) ^ j * (Nat.choose (2 * k) j : ℝ) *
        (Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) - 2 * (k : ℤ))).eval x =
      ∑ m ∈ Finset.range k,
        (-1 : ℝ) ^ (k + (m + 1)) * (Nat.choose (2 * k) (k + (m + 1)) : ℝ) *
          (Polynomial.Chebyshev.T ℝ (2 * ((k + (m + 1) : ℕ) : ℤ) - 2 * (k : ℤ))).eval x := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hsym : Nat.choose (2 * k) (k - 1 - m) = Nat.choose (2 * k) (k + (m + 1)) :=
      (Nat.choose_symm_of_eq_add (show 2 * k = (k + (m + 1)) + (k - 1 - m) by omega)).symm
    have hsign : (-1 : ℝ) ^ (k - 1 - m) = (-1 : ℝ) ^ (k + (m + 1)) := by
      have heven : Even (2 * (m + 1)) := even_two_mul _
      have hadd : (k - 1 - m) + 2 * (m + 1) = k + (m + 1) := by omega
      rw [← hadd, pow_add, heven.neg_one_pow, mul_one]
    have harg : (2 * ((k - 1 - m : ℕ) : ℤ) - 2 * (k : ℤ)) =
        -(2 * ((k + (m + 1) : ℕ) : ℤ) - 2 * (k : ℤ)) := by
      omega
    rw [hsym, hsign, harg, Polynomial.Chebyshev.T_neg]
  rw [href]
  have harg_eq : ∀ m : ℕ,
      2 * ((k + (m + 1) : ℕ) : ℤ) - 2 * (k : ℤ) = ((2 * (m + 1) : ℕ) : ℤ) := fun m ↦ by omega
  have hmid0 : 2 * (k : ℤ) - 2 * (k : ℤ) = 0 := sub_self _
  rw [Finset.sum_range_succ']
  simp only [binomChebWeight, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.mul_zero, Nat.cast_zero, pow_zero, one_mul, add_zero, hmid0, harg_eq]
  have hterm : ∑ m ∈ Finset.range k,
      (-1 : ℝ) ^ (m + 1) * (2 * (Nat.choose (2 * k) (k + (m + 1)) : ℝ) / (2 : ℝ) ^ (2 * k)) *
        (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval x =
      ((2 : ℝ) ^ (2 * k))⁻¹ * (-1 : ℝ) ^ k *
        (2 * ∑ m ∈ Finset.range k,
          (-1 : ℝ) ^ (k + (m + 1)) * (Nat.choose (2 * k) (k + (m + 1)) : ℝ) *
            (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval x) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsgn : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + (m + 1)) = (-1 : ℝ) ^ (m + 1) := by
      rw [← pow_add, show k + (k + (m + 1)) = 2 * k + (m + 1) by omega, pow_add,
        (even_two_mul k).neg_one_pow, one_mul]
    calc (-1 : ℝ) ^ (m + 1) * (2 * (Nat.choose (2 * k) (k + (m + 1)) : ℝ) / (2 : ℝ) ^ (2 * k)) *
            (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval x
        = ((2 : ℝ) ^ (2 * k))⁻¹ * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + (m + 1))) *
            (2 * (Nat.choose (2 * k) (k + (m + 1)) : ℝ) *
              (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval x) := by
            rw [hsgn, div_eq_mul_inv]; ring
      _ = ((2 : ℝ) ^ (2 * k))⁻¹ * (-1 : ℝ) ^ k *
            (2 * ((-1 : ℝ) ^ (k + (m + 1)) * (Nat.choose (2 * k) (k + (m + 1)) : ℝ) *
              (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval x)) := by ring
  rw [hterm]
  have h0 : ((2 : ℝ) ^ (2 * k))⁻¹ * (-1 : ℝ) ^ k *
      ((-1 : ℝ) ^ k * (Nat.choose (2 * k) k : ℝ) * (Polynomial.Chebyshev.T ℝ 0).eval x) =
      (Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k) * (Polynomial.Chebyshev.T ℝ 0).eval x := by
    have hk : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add, ← two_mul]; exact (even_two_mul k).neg_one_pow
    rw [div_eq_mul_inv]
    calc ((2 : ℝ) ^ (2 * k))⁻¹ * (-1 : ℝ) ^ k *
          ((-1 : ℝ) ^ k * (Nat.choose (2 * k) k : ℝ) * (Polynomial.Chebyshev.T ℝ 0).eval x)
        = ((2 : ℝ) ^ (2 * k))⁻¹ * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
            ((Nat.choose (2 * k) k : ℝ) * (Polynomial.Chebyshev.T ℝ 0).eval x) := by ring
      _ = (Nat.choose (2 * k) k : ℝ) * ((2 : ℝ) ^ (2 * k))⁻¹ *
            (Polynomial.Chebyshev.T ℝ 0).eval x := by rw [hk]; ring
  rw [← h0]; ring

/-- **Chernoff–Hoeffding tail bound** on the binomial-Chebyshev weights:
for `k ≥ 1` and `m₀ ≥ 1`, `∑_{m=m₀}^k binomChebWeight k m ≤ 2 exp(-m₀^2 / k)`. -/
theorem sum_binomChebWeight_tail_le {k m₀ : ℕ} (hk : 1 ≤ k) (hm₀ : 1 ≤ m₀) :
    ∑ m ∈ Finset.Ico m₀ (k + 1), binomChebWeight k m ≤
      2 * Real.exp (-((m₀ : ℝ) ^ 2) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let t : ℝ := 2 * (m₀ : ℝ) / (k : ℝ)
  have ht_nonneg : 0 ≤ t := by positivity
  have hmgf : ∑ j ∈ Finset.range (2 * k + 1),
      (Nat.choose (2 * k) j : ℝ) / (2 : ℝ) ^ (2 * k) *
        Real.exp (t * ((j : ℝ) - (k : ℝ))) ≤
      Real.exp ((k : ℝ) * t ^ 2 / 4) := by
    have hbin : ∑ j ∈ Finset.range (2 * k + 1),
        (Nat.choose (2 * k) j : ℝ) * Real.exp (t * (j : ℝ)) =
        (1 + Real.exp t) ^ (2 * k) := by
      have h := add_pow (Real.exp t) (1 : ℝ) (2 * k)
      rw [add_comm] at h
      rw [h]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, ← Real.exp_nat_mul]
      ring_nf
    have hfact : ∑ j ∈ Finset.range (2 * k + 1),
        (Nat.choose (2 * k) j : ℝ) / (2 : ℝ) ^ (2 * k) *
          Real.exp (t * ((j : ℝ) - (k : ℝ))) =
        ((2 : ℝ) ^ (2 * k))⁻¹ * Real.exp (-(t * (k : ℝ))) *
          ∑ j ∈ Finset.range (2 * k + 1),
            (Nat.choose (2 * k) j : ℝ) * Real.exp (t * (j : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_sub, sub_eq_add_neg, Real.exp_add, div_eq_mul_inv]
      ring
    rw [hfact, hbin]
    have hcosh : Real.exp (-(t / 2)) * (1 + Real.exp t) = 2 * Real.cosh (t / 2) := by
      rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
      have harg : -(t / 2) + t = t / 2 := by ring
      rw [harg]; ring
    have hpow_eq : Real.exp (-(t * (k : ℝ))) * (1 + Real.exp t) ^ (2 * k) =
        (2 * Real.cosh (t / 2)) ^ (2 * k) := by
      rw [← hcosh, mul_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := by positivity
    rw [mul_assoc, hpow_eq]
    calc ((2 : ℝ) ^ (2 * k))⁻¹ * (2 * Real.cosh (t / 2)) ^ (2 * k)
        = (Real.cosh (t / 2)) ^ (2 * k) := by rw [mul_pow]; field_simp [h2pos.ne']
      _ ≤ (Real.exp ((t / 2) ^ 2 / 2)) ^ (2 * k) :=
          pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq (t / 2)) (2 * k)
      _ = Real.exp ((k : ℝ) * t ^ 2 / 4) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hhalf : Real.exp (t * (m₀ : ℝ)) *
      ∑ m ∈ Finset.Ico m₀ (k + 1),
        (Nat.choose (2 * k) (k + m) : ℝ) / (2 : ℝ) ^ (2 * k) ≤
      Real.exp ((k : ℝ) * t ^ 2 / 4) := by
    rw [Finset.mul_sum]
    calc ∑ m ∈ Finset.Ico m₀ (k + 1),
          Real.exp (t * (m₀ : ℝ)) *
            ((Nat.choose (2 * k) (k + m) : ℝ) / (2 : ℝ) ^ (2 * k))
        ≤ ∑ m ∈ Finset.Ico m₀ (k + 1),
            (Nat.choose (2 * k) (k + m) : ℝ) / (2 : ℝ) ^ (2 * k) *
              Real.exp (t * (m : ℝ)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [Finset.mem_Ico] at hm
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm.1) ht_nonneg
      _ = ∑ j ∈ Finset.Ico (k + m₀) (2 * k + 1),
            (Nat.choose (2 * k) j : ℝ) / (2 : ℝ) ^ (2 * k) *
              Real.exp (t * ((j : ℝ) - (k : ℝ))) := by
          refine Finset.sum_bij (fun m _ ↦ k + m) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
          · intro m₁ _ m₂ _ h; omega
          · intro j hj; rw [Finset.mem_Ico] at hj
            exact ⟨j - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m _; congr 2; push_cast; ring
      _ ≤ ∑ j ∈ Finset.range (2 * k + 1),
            (Nat.choose (2 * k) j : ℝ) / (2 : ℝ) ^ (2 * k) *
              Real.exp (t * ((j : ℝ) - (k : ℝ))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
          intro j hj; rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr hj.2
      _ ≤ Real.exp ((k : ℝ) * t ^ 2 / 4) := hmgf
  have hwt_eq : ∑ m ∈ Finset.Ico m₀ (k + 1), binomChebWeight k m =
      2 * ∑ m ∈ Finset.Ico m₀ (k + 1),
        (Nat.choose (2 * k) (k + m) : ℝ) / (2 : ℝ) ^ (2 * k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    have hne : m ≠ 0 := by omega
    simp [binomChebWeight, hne, mul_div_assoc]
  rw [hwt_eq]
  have hsub : ∑ m ∈ Finset.Ico m₀ (k + 1),
      (Nat.choose (2 * k) (k + m) : ℝ) / (2 : ℝ) ^ (2 * k) ≤
      Real.exp (-((m₀ : ℝ) ^ 2) / (k : ℝ)) := by
    have hle := mul_le_mul_of_nonneg_left hhalf (Real.exp_pos (-(t * (m₀ : ℝ)))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      ← Real.exp_add] at hle
    refine hle.trans (le_of_eq ?_)
    congr 1; simp only [t]; field_simp [hk_pos.ne']; ring
  linarith

/-! ### Part 2: Binomial series for `(1 - t)^r` and Lemma 3.2 (`lemma: positive`) -/

/-- Positive binomial series coefficients `a_k` for `(1 - t)^r = 1 - ∑_{k ≥ 1} a_k t^k`. -/
noncomputable def binomPosCoeff (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => r
  | k + 1 => binomPosCoeff r k * ((k : ℝ) - r) / ((k + 1 : ℝ))

theorem binomPosCoeff_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ {k : ℕ}, 1 ≤ k → 0 < binomPosCoeff r k
  | 1, _ => by simpa [binomPosCoeff] using hr0
  | k + 2, _ => by
    have ih := binomPosCoeff_pos hr0 hr1 (k := k + 1) (by omega)
    simp only [binomPosCoeff]
    have hnum : 0 < ((k + 1 : ℕ) : ℝ) - r := by push_cast; linarith
    positivity

theorem binomPosCoeff_step (r : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) * binomPosCoeff r (k + 1) =
      ((k : ℝ) - r) * binomPosCoeff r k := by
  cases k with
  | zero => omega
  | succ m =>
    simp only [binomPosCoeff]
    have hne : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    push_cast at hne ⊢
    field_simp [hne]

theorem mul_binomPosCoeff_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ {d : ℕ}, 1 ≤ d → ((d + 1 : ℕ) : ℝ) * binomPosCoeff r (d + 1) ≤ r
  | 1, _ => by
    rw [binomPosCoeff_step r (k := 1) le_rfl]
    simp only [binomPosCoeff, Nat.cast_one]
    nlinarith
  | d + 2, _ => by
    have ih := mul_binomPosCoeff_le hr0 hr1 (d := d + 1) (by omega)
    rw [binomPosCoeff_step r (k := d + 2) (by omega)]
    have hpos := binomPosCoeff_pos hr0 hr1 (k := d + 2) (by omega)
    have hle : ((d + 2 : ℕ) : ℝ) - r ≤ ((d + 2 : ℕ) : ℝ) := by linarith
    calc (((d + 2 : ℕ) : ℝ) - r) * binomPosCoeff r (d + 2)
        ≤ ((d + 2 : ℕ) : ℝ) * binomPosCoeff r (d + 2) :=
          mul_le_mul_of_nonneg_right hle hpos.le
      _ ≤ r := ih

/-- Exact telescoping identity `∑_{k=1}^d a_k = 1 - (d + 1) a_{d+1} / r` (`d ≥ 1`). -/
theorem sum_binomPosCoeff_eq {r : ℝ} (hr0 : 0 < r) :
    ∀ {d : ℕ}, 1 ≤ d →
      ∑ k ∈ Finset.Icc 1 d, binomPosCoeff r k =
        1 - ((d + 1 : ℕ) : ℝ) * binomPosCoeff r (d + 1) / r
  | 1, _ => by
    have h2 := binomPosCoeff_step r (k := 1) le_rfl
    simp only [Finset.Icc_self, Finset.sum_singleton, binomPosCoeff, Nat.cast_one] at h2 ⊢
    rw [h2]; field_simp [hr0.ne']; ring
  | d + 2, _ => by
    have ih := sum_binomPosCoeff_eq hr0 (d := d + 1) (by omega)
    have hIcc : Finset.Icc 1 (d + 2) = insert (d + 2) (Finset.Icc 1 (d + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    have hstep := binomPosCoeff_step r (k := d + 2) (by omega)
    rw [hstep]; field_simp [hr0.ne']; push_cast; ring

theorem sum_binomPosCoeff_le_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {d : ℕ} (hd : 1 ≤ d) :
    ∑ k ∈ Finset.Icc 1 d, binomPosCoeff r k ≤ 1 := by
  rw [sum_binomPosCoeff_eq hr0 hd]
  have hpos := binomPosCoeff_pos hr0 hr1 (k := d + 1) (by omega)
  have hnn : 0 ≤ ((d + 1 : ℕ) : ℝ) * binomPosCoeff r (d + 1) / r := by positivity
  linarith

/-- Degree-`d` truncated binomial polynomial `S_d(t) = 1 - ∑_{k=1}^d a_k t^k` for `(1 - t)^r`. -/
noncomputable def binomPartialSum (r : ℝ) (d : ℕ) (t : ℝ) : ℝ :=
  1 - ∑ k ∈ Finset.Icc 1 d, binomPosCoeff r k * t ^ k

/-- Exact ODE remainder bound `0 ≤ S_d(u) - (1 - u)^r ≤ u^d` for `0 < r < 1`, `d ≥ 1`,
and `0 ≤ u < 1`. -/
theorem binomPartialSum_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {d : ℕ} (hd : 1 ≤ d)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 ≤ binomPartialSum r d u - (1 - u) ^ r ∧
      binomPartialSum r d u - (1 - u) ^ r ≤ u ^ d := by
  let S := binomPartialSum r d
  let S' : ℝ → ℝ := fun t ↦ -∑ k ∈ Finset.Icc 1 d, binomPosCoeff r k * ((k : ℝ) * t ^ (k - 1))
  have hS_deriv : ∀ t : ℝ, HasDerivAt S (S' t) t := fun t ↦ by
    have hsum : HasDerivAt (fun x ↦ ∑ k ∈ Finset.Icc 1 d, binomPosCoeff r k * x ^ k)
        (∑ k ∈ Finset.Icc 1 d, binomPosCoeff r k * ((k : ℝ) * t ^ (k - 1))) t := by
      have h := HasDerivAt.fun_sum (u := Finset.Icc 1 d)
        (A := fun k x ↦ binomPosCoeff r k * x ^ k)
        (A' := fun k ↦ binomPosCoeff r k * ((k : ℝ) * t ^ (k - 1)))
        (fun k _ ↦ (hasDerivAt_pow k t).const_mul (binomPosCoeff r k))
      simpa using h
    convert (hasDerivAt_const t (1 : ℝ)).fun_sub hsum using 1
    · rfl
    · simp [S']
  have hode : ∀ t : ℝ, (1 - t) * S' t + r * S t =
      ((d + 1 : ℕ) : ℝ) * binomPosCoeff r (d + 1) * t ^ d := by
    intro t
    have hsplit : ∑ k ∈ Finset.Icc 1 d, binomPosCoeff r k * ((k : ℝ) * t ^ (k - 1)) =
        r + ∑ k ∈ Finset.Icc 1 (d - 1),
          ((k + 1 : ℕ) : ℝ) * binomPosCoeff r (k + 1) * t ^ k := by
      have h1 : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp)]
      simp only [binomPosCoeff, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro m hm; rw [Finset.mem_Icc] at hm
        exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hk1 : k - 1 + 1 = k := by omega
        rw [hk1]; ring
    have hsplit2 : ∑ k ∈ Finset.Icc 1 d, binomPosCoeff r k * ((k : ℝ) - r) * t ^ k =
        (∑ k ∈ Finset.Icc 1 (d - 1),
          ((k + 1 : ℕ) : ℝ) * binomPosCoeff r (k + 1) * t ^ k) +
        ((d + 1 : ℕ) : ℝ) * binomPosCoeff r (d + 1) * t ^ d := by
      have h1 : Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        rw [binomPosCoeff_step r hk.1]; ring
      · rw [binomPosCoeff_step r hd]; ring
    have ht_mul : t * ∑ k ∈ Finset.Icc 1 d, binomPosCoeff r k * ((k : ℝ) * t ^ (k - 1)) =
        ∑ k ∈ Finset.Icc 1 d, binomPosCoeff r k * (k : ℝ) * t ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hpow : t * t ^ (k - 1) = t ^ k := by
        cases k with
        | zero => omega
        | succ m => simp [pow_succ']
      calc t * (binomPosCoeff r k * ((k : ℝ) * t ^ (k - 1)))
          = binomPosCoeff r k * (k : ℝ) * (t * t ^ (k - 1)) := by ring
        _ = binomPosCoeff r k * (k : ℝ) * t ^ k := by rw [hpow]
    have hcomb : (∑ k ∈ Finset.Icc 1 d, binomPosCoeff r k * (k : ℝ) * t ^ k) -
        r * (∑ k ∈ Finset.Icc 1 d, binomPosCoeff r k * t ^ k) =
        ∑ k ∈ Finset.Icc 1 d, binomPosCoeff r k * ((k : ℝ) - r) * t ^ k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [S, S', binomPartialSum]
    calc (1 - t) * -(∑ k ∈ Finset.Icc 1 d, binomPosCoeff r k * ((k : ℝ) * t ^ (k - 1))) +
            r * (1 - ∑ k ∈ Finset.Icc 1 d, binomPosCoeff r k * t ^ k)
        = r - (∑ k ∈ Finset.Icc 1 d, binomPosCoeff r k * ((k : ℝ) * t ^ (k - 1))) +
            ((t * ∑ k ∈ Finset.Icc 1 d, binomPosCoeff r k * ((k : ℝ) * t ^ (k - 1))) -
              r * ∑ k ∈ Finset.Icc 1 d, binomPosCoeff r k * t ^ k) := by ring
      _ = r - (r + ∑ k ∈ Finset.Icc 1 (d - 1),
            ((k + 1 : ℕ) : ℝ) * binomPosCoeff r (k + 1) * t ^ k) +
            ((∑ k ∈ Finset.Icc 1 (d - 1),
              ((k + 1 : ℕ) : ℝ) * binomPosCoeff r (k + 1) * t ^ k) +
            ((d + 1 : ℕ) : ℝ) * binomPosCoeff r (d + 1) * t ^ d) := by
            rw [ht_mul, hcomb, hsplit, hsplit2]
      _ = ((d + 1 : ℕ) : ℝ) * binomPosCoeff r (d + 1) * t ^ d := by ring
  let g : ℝ → ℝ := fun t ↦ (1 - t) ^ (-r) * S t - 1
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt g ((1 - t) ^ (-r - 1) *
        (((d + 1 : ℕ) : ℝ) * binomPosCoeff r (d + 1) * t ^ d)) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun x ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun x ↦ (1 - x) ^ (-r))
        ((-1) * (-r) * (1 - t) ^ (-r - 1)) t :=
      HasDerivAt.rpow_const h1 (Or.inl h1t.ne')
    have h3 : HasDerivAt g
        (((-1) * (-r) * (1 - t) ^ (-r - 1)) * S t + (1 - t) ^ (-r) * S' t) t := by
      simpa [g] using (h2.fun_mul (hS_deriv t)).fun_sub (hasDerivAt_const t (1 : ℝ))
    have hrpow : (1 - t) ^ (-r) = (1 - t) ^ (-r - 1) * (1 - t) := by
      rw [← Real.rpow_add_one h1t.ne']; ring_nf
    have heq : ((-1) * (-r) * (1 - t) ^ (-r - 1)) * S t + (1 - t) ^ (-r) * S' t =
        (1 - t) ^ (-r - 1) * (((d + 1 : ℕ) : ℝ) * binomPosCoeff r (d + 1) * t ^ d) := by
      rw [← hode t, hrpow]; ring
    rwa [heq] at h3
  have hg0 : g 0 = 0 := by
    have hS0 : S 0 = 1 := by
      simp only [S, binomPartialSum]
      have hzero : ∑ k ∈ Finset.Icc 1 d, binomPosCoeff r k * (0 : ℝ) ^ k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        simp [zero_pow (show k ≠ 0 by omega)]
      linarith
    simp [g, hS0]
  have h1u_pos : 0 < 1 - u := by linarith
  have hg_nonneg : 0 ≤ g u := by
    have hmono : MonotoneOn g (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
      · exact fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Icc 0 u := interior_subset ht
        rw [(hg_deriv t ht').deriv]
        have h1t : 0 < 1 - t := by linarith [ht'.2]
        have hpos := binomPosCoeff_pos hr0 hr1 (k := d + 1) (by omega)
        have htp : 0 ≤ t ^ d := pow_nonneg ht'.1 d
        have hrp : 0 ≤ (1 - t) ^ (-r - 1) := Real.rpow_nonneg h1t.le _
        positivity
    rw [← hg0]
    exact hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hg_upper : g u ≤ u ^ d * (1 - u) ^ (-r) := by
    let hfun : ℝ → ℝ := fun t ↦ u ^ d * ((1 - t) ^ (-r) - 1) - g t
    have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt hfun
          ((1 - t) ^ (-r - 1) *
            (r * u ^ d - ((d + 1 : ℕ) : ℝ) * binomPosCoeff r (d + 1) * t ^ d)) t := fun t ht ↦ by
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have h1 : HasDerivAt (fun x ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have h2 : HasDerivAt (fun x ↦ (1 - x) ^ (-r) - 1)
          ((-1) * (-r) * (1 - t) ^ (-r - 1)) t := by
        simpa using
          (HasDerivAt.rpow_const (p := -r) h1 (Or.inl h1t.ne')).fun_sub (hasDerivAt_const t (1 : ℝ))
      have h3 := (h2.const_mul (u ^ d)).fun_sub (hg_deriv t ht)
      convert h3 using 1; ring
    have hh_mono : MonotoneOn hfun (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
      · exact fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht ↦ (hh_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Icc 0 u := interior_subset ht
        rw [(hh_deriv t ht').deriv]
        have h1t : 0 < 1 - t := by linarith [ht'.2]
        have hcoeff := mul_binomPosCoeff_le hr0 hr1 hd
        have hpow_le : t ^ d ≤ u ^ d := pow_le_pow_left₀ ht'.1 ht'.2 d
        have hprod : ((d + 1 : ℕ) : ℝ) * binomPosCoeff r (d + 1) * t ^ d ≤ r * u ^ d :=
          mul_le_mul hcoeff hpow_le (pow_nonneg ht'.1 d) hr0.le
        exact mul_nonneg (Real.rpow_nonneg h1t.le _) (sub_nonneg.mpr hprod)
    have hh0 : hfun 0 = 0 := by simp [hfun, hg0]
    have hhu : 0 ≤ hfun u := by
      rw [← hh0]; exact hh_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    have hu_pow_nn : 0 ≤ u ^ d := pow_nonneg hu0 d
    dsimp [hfun] at hhu
    linarith
  have hmul_eq : (1 - u) ^ r * g u = S u - (1 - u) ^ r := by
    simp only [g, mul_sub, mul_one, ← mul_assoc, ← Real.rpow_add h1u_pos,
      add_neg_cancel, Real.rpow_zero, one_mul]
  have hmul_rhs : (1 - u) ^ r * (u ^ d * (1 - u) ^ (-r)) = u ^ d := by
    rw [mul_left_comm, ← Real.rpow_add h1u_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  constructor
  · rw [← hmul_eq]
    exact mul_nonneg (Real.rpow_nonneg h1u_pos.le r) hg_nonneg
  · rw [← hmul_eq, ← hmul_rhs]
    exact mul_le_mul_of_nonneg_left hg_upper (Real.rpow_nonneg h1u_pos.le r)

/-- Real Chebyshev coefficients for the degree-`2 m₀` polynomial approximating `x^c / 2`. -/
noncomputable def posPowerRealCoeffs (c : ℝ) (d m₀ : ℕ) : Fin (2 * m₀ + 1) → ℝ := fun j ↦
  if j.1 = 0 then
    (1 - ∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * binomChebWeight k 0) / 2
  else if j.1 % 2 = 0 then
    -(-1 : ℝ) ^ (j.1 / 2) *
      (∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * binomChebWeight k (j.1 / 2)) / 2
  else 0

/-- Complex Chebyshev coefficients for `posPowerBlockEncoding`. -/
noncomputable def posPowerCoeffs (c : ℝ) (d m₀ : ℕ) : Fin (2 * m₀ + 1) → ℂ := fun j ↦
  (posPowerRealCoeffs c d m₀ j : ℂ)

/-- ℓ₁-norm of `posPowerCoeffs c d m₀`. -/
noncomputable def posPowerNorm (c : ℝ) (d m₀ : ℕ) : ℝ :=
  ∑ j : Fin (2 * m₀ + 1), ‖posPowerCoeffs c d m₀ j‖

theorem posPowerNorm_bounds {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {d : ℕ} (hd : 1 ≤ d) (m₀ : ℕ) :
    0 < posPowerNorm c d m₀ ∧ posPowerNorm c d m₀ ≤ 1 := by
  have hr0 : 0 < c / 2 := by linarith
  have hr1 : c / 2 < 1 := by linarith
  have hsum_lt : ∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k < 1 := by
    rw [sum_binomPosCoeff_eq hr0 hd]
    have hpos := binomPosCoeff_pos hr0 hr1 (k := d + 1) (by omega)
    have hstrict : 0 < ((d + 1 : ℕ) : ℝ) * binomPosCoeff (c / 2) (d + 1) / (c / 2) := by
      positivity
    linarith
  have hwt0_le : ∀ k ∈ Finset.Icc 1 d, binomChebWeight k 0 ≤ 1 := fun k _ ↦ by
    rw [← sum_binomChebWeight k]
    exact Finset.single_le_sum (fun m _ ↦ binomChebWeight_nonneg k m)
      (Finset.mem_range.mpr (by omega))
  have hsum0_lt : ∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * binomChebWeight k 0 < 1 := by
    calc ∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * binomChebWeight k 0
        ≤ ∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          simpa using mul_le_mul_of_nonneg_left (hwt0_le k (Finset.mem_Icc.mpr hk))
            (binomPosCoeff_pos hr0 hr1 hk.1).le
      _ < 1 := hsum_lt
  have hL_eq : posPowerNorm c d m₀ =
      (1 - ∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * binomChebWeight k 0) / 2 +
      ∑ m ∈ Finset.range m₀,
        (∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * binomChebWeight k (m + 1)) / 2 := by
    rw [posPowerNorm]
    have hev := sum_fin_even_only (m₀ := m₀)
      (f := fun m ↦ if m = 0 then
          (1 - ∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * binomChebWeight k 0) / 2
        else (∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * binomChebWeight k m) / 2)
      (g := fun j ↦ ‖posPowerCoeffs c d m₀ j‖)
      (fun m hm ↦ by
        simp only [posPowerCoeffs, posPowerRealCoeffs, Complex.norm_real, Real.norm_eq_abs]
        cases m with
        | zero =>
          simp only [Nat.mul_zero, ↓reduceIte]
          exact abs_of_pos (by linarith)
        | succ r =>
          have hne : 2 * (r + 1) ≠ 0 := by omega
          have hmod : 2 * (r + 1) % 2 = 0 := by omega
          have hdiv : 2 * (r + 1) / 2 = r + 1 := by omega
          simp only [hne, hmod, hdiv, ↓reduceIte, show r + 1 ≠ 0 by omega]
          have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 d,
              binomPosCoeff (c / 2) k * binomChebWeight k (r + 1) :=
            Finset.sum_nonneg fun k hk ↦ mul_nonneg
              (binomPosCoeff_pos hr0 hr1 (Finset.mem_Icc.mp hk).1).le
              (binomChebWeight_nonneg k (r + 1))
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_neg, abs_pow,
            abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hnn])
      (fun j hj ↦ by
        have hne0 : j.1 ≠ 0 := by omega
        simp [posPowerCoeffs, posPowerRealCoeffs, hne0, hj])
    rw [hev, Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_comm]
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.range m₀,
      (∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * binomChebWeight k (m + 1)) / 2 :=
    Finset.sum_nonneg fun m _ ↦ div_nonneg (Finset.sum_nonneg fun k hk ↦ mul_nonneg
      (binomPosCoeff_pos hr0 hr1 (Finset.mem_Icc.mp hk).1).le
      (binomChebWeight_nonneg k (m + 1))) (by norm_num)
  constructor
  · rw [hL_eq]; linarith
  · rw [hL_eq]
    have hswap : ∑ m ∈ Finset.range m₀,
        (∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * binomChebWeight k (m + 1)) / 2 =
        (∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k *
          ∑ m ∈ Finset.range m₀, binomChebWeight k (m + 1)) / 2 := by
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
    have hinner_le : ∀ k ∈ Finset.Icc 1 d,
        ∑ m ∈ Finset.range m₀, binomChebWeight k (m + 1) ≤ 1 - binomChebWeight k 0 := by
      intro k _
      have hsub : ∑ m ∈ Finset.range m₀, binomChebWeight k (m + 1) ≤
          ∑ m ∈ Finset.range k, binomChebWeight k (m + 1) := by
        by_cases hmk : m₀ ≤ k
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmk)
            (fun m _ _ ↦ binomChebWeight_nonneg k (m + 1))
        · have hkm : k ≤ m₀ := by omega
          rw [← Finset.sum_subset (Finset.range_mono hkm)]
          intro m _ hm
          rw [Finset.mem_range] at hm
          exact binomChebWeight_eq_zero_of_gt (by omega)
      have htot := sum_binomChebWeight k
      rw [Finset.sum_range_succ'] at htot
      linarith
    have htail_le : ∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k *
        ∑ m ∈ Finset.range m₀, binomChebWeight k (m + 1) ≤
        ∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * (1 - binomChebWeight k 0) :=
      Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hinner_le k hk)
        (binomPosCoeff_pos hr0 hr1 (Finset.mem_Icc.mp hk).1).le
    have hcomb : (∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * (1 - binomChebWeight k 0)) =
        (∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k) -
        (∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * binomChebWeight k 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h0_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * binomChebWeight k 0 :=
      Finset.sum_nonneg fun k hk ↦ mul_nonneg
        (binomPosCoeff_pos hr0 hr1 (Finset.mem_Icc.mp hk).1).le (binomChebWeight_nonneg k 0)
    rw [hswap]; linarith

/-- Scalar evaluation of the truncated positive-power Chebyshev polynomial. -/
noncomputable def posPowerPolyEval (c : ℝ) (d m₀ : ℕ) (x : ℝ) : ℝ :=
  ∑ j : Fin (2 * m₀ + 1),
    posPowerRealCoeffs c d m₀ j * (Polynomial.Chebyshev.T ℝ (j.1 : ℤ)).eval x

/-- Pointwise approximation error of `posPowerPolyEval c d m₀ x` to `x^c / 2` on `[1/κ, 1]`. -/
theorem abs_posPowerPolyEval_sub_le {c κ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hκ : 1 ≤ κ)
    {d : ℕ} (hd : 1 ≤ d) (m₀ : ℕ) {x : ℝ} (hx_lo : κ⁻¹ ≤ x) (hx_hi : x ≤ 1) :
    |posPowerPolyEval c d m₀ x - x ^ c / 2| ≤
      Real.exp (-(d : ℝ) / κ ^ 2) / 2 + Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (d : ℝ)) := by
  have hr0 : 0 < c / 2 := by linarith
  have hr1 : c / 2 < 1 := by linarith
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hx_pos : 0 < x := lt_of_lt_of_le (inv_pos.mpr hκ_pos) hx_lo
  have habs_x : |x| ≤ 1 := abs_le.mpr ⟨by linarith, hx_hi⟩
  have hpoly_eq : posPowerPolyEval c d m₀ x =
      (1 - ∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k *
        ∑ m ∈ Finset.range (m₀ + 1),
          (-1 : ℝ) ^ m * binomChebWeight k m *
            (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x) / 2 := by
    rw [posPowerPolyEval]
    have hev := sum_fin_even_only (m₀ := m₀)
      (f := fun m ↦ if m = 0 then
          (1 - ∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * binomChebWeight k 0) / 2
        else
          -(-1 : ℝ) ^ m *
            (∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * binomChebWeight k m) / 2 *
            (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x)
      (g := fun j ↦ posPowerRealCoeffs c d m₀ j * (Polynomial.Chebyshev.T ℝ (j.1 : ℤ)).eval x)
      (fun m _ ↦ by
        simp only [posPowerRealCoeffs]
        cases m with
        | zero => simp [Polynomial.Chebyshev.T_zero]
        | succ r =>
          have hne : 2 * (r + 1) ≠ 0 := by omega
          have hmod : 2 * (r + 1) % 2 = 0 := by omega
          have hdiv : 2 * (r + 1) / 2 = r + 1 := by omega
          simp only [hne, hmod, hdiv, ↓reduceIte, show r + 1 ≠ 0 by omega])
      (fun j hj ↦ by
        have hne0 : j.1 ≠ 0 := by omega
        simp [posPowerRealCoeffs, hne0, hj])
    rw [hev, Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    have htail : ∑ m ∈ Finset.range m₀,
        -(-1 : ℝ) ^ (m + 1) *
          (∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * binomChebWeight k (m + 1)) / 2 *
          (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval x =
        -(∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k *
          ∑ m ∈ Finset.range m₀,
            (-1 : ℝ) ^ (m + 1) * binomChebWeight k (m + 1) *
              (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval x) / 2 := by
      calc ∑ m ∈ Finset.range m₀,
            -(-1 : ℝ) ^ (m + 1) *
              (∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * binomChebWeight k (m + 1)) / 2 *
              (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval x
          = -(∑ m ∈ Finset.range m₀, ∑ k ∈ Finset.Icc 1 d,
              binomPosCoeff (c / 2) k *
                ((-1 : ℝ) ^ (m + 1) * binomChebWeight k (m + 1) *
                  (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval x)) / 2 := by
            rw [← Finset.sum_neg_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = -(∑ k ∈ Finset.Icc 1 d, ∑ m ∈ Finset.range m₀,
              binomPosCoeff (c / 2) k *
                ((-1 : ℝ) ^ (m + 1) * binomChebWeight k (m + 1) *
                  (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval x)) / 2 := by
            rw [Finset.sum_comm]
        _ = _ := by
            congr 2; refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    rw [htail]
    have hcomb : ∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k *
        ∑ m ∈ Finset.range (m₀ + 1),
          (-1 : ℝ) ^ m * binomChebWeight k m *
            (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x =
        (∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * binomChebWeight k 0) +
        (∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k *
          ∑ m ∈ Finset.range m₀,
            (-1 : ℝ) ^ (m + 1) * binomChebWeight k (m + 1) *
              (Polynomial.Chebyshev.T ℝ ((2 * (m + 1) : ℕ) : ℤ)).eval x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_range_succ', mul_add]
      simp [Polynomial.Chebyshev.T_zero, add_comm]
    rw [hcomb]; ring
  have htrunc : |posPowerPolyEval c d m₀ x - binomPartialSum (c / 2) d (1 - x ^ 2) / 2| ≤
      Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (d : ℝ)) := by
    have hdiff : posPowerPolyEval c d m₀ x - binomPartialSum (c / 2) d (1 - x ^ 2) / 2 =
        (∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k *
          ∑ m ∈ Finset.Ico (m₀ + 1) (k + 1),
            (-1 : ℝ) ^ m * binomChebWeight k m *
              (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x) / 2 := by
      rw [hpoly_eq, binomPartialSum]
      have heach : ∀ k ∈ Finset.Icc 1 d,
          (1 - x ^ 2) ^ k -
            ∑ m ∈ Finset.range (m₀ + 1),
              (-1 : ℝ) ^ m * binomChebWeight k m *
                (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x =
          ∑ m ∈ Finset.Ico (m₀ + 1) (k + 1),
            (-1 : ℝ) ^ m * binomChebWeight k m *
              (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x := by
        intro k _
        rw [one_sub_sq_pow_eq_chebyshev k x]
        by_cases hmk : m₀ + 1 ≤ k + 1
        · have hsplit := Finset.sum_range_add_sum_Ico
            (fun m ↦ (-1 : ℝ) ^ m * binomChebWeight k m *
              (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x) hmk
          linarith
        · have hkm : k + 1 ≤ m₀ + 1 := by omega
          have hIco : Finset.Ico (m₀ + 1) (k + 1) = ∅ := Finset.Ico_eq_empty (by omega)
          rw [hIco, Finset.sum_empty, sub_eq_zero]
          refine Finset.sum_subset (Finset.range_mono hkm) fun m _ hm ↦ ?_
          rw [Finset.mem_range] at hm
          simp [binomChebWeight_eq_zero_of_gt (show k < m by omega)]
      have hsum_sub :
          (∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k * (1 - x ^ 2) ^ k) -
          (∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k *
            ∑ m ∈ Finset.range (m₀ + 1),
              (-1 : ℝ) ^ m * binomChebWeight k m *
                (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x) =
          ∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k *
            ∑ m ∈ Finset.Ico (m₀ + 1) (k + 1),
              (-1 : ℝ) ^ m * binomChebWeight k m *
                (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← mul_sub, heach k hk]
      linarith
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum_abs : |∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k *
        ∑ m ∈ Finset.Ico (m₀ + 1) (k + 1),
          (-1 : ℝ) ^ m * binomChebWeight k m *
            (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x| ≤
        2 * Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (d : ℝ)) := by
      calc |∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k *
            ∑ m ∈ Finset.Ico (m₀ + 1) (k + 1),
              (-1 : ℝ) ^ m * binomChebWeight k m *
                (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x|
          ≤ ∑ k ∈ Finset.Icc 1 d, |binomPosCoeff (c / 2) k *
              ∑ m ∈ Finset.Ico (m₀ + 1) (k + 1),
                (-1 : ℝ) ^ m * binomChebWeight k m *
                  (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k *
              (2 * Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (d : ℝ))) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            have ha_pos := binomPosCoeff_pos hr0 hr1 hk.1
            rw [abs_mul, abs_of_pos ha_pos]
            refine mul_le_mul_of_nonneg_left ?_ ha_pos.le
            calc |∑ m ∈ Finset.Ico (m₀ + 1) (k + 1),
                  (-1 : ℝ) ^ m * binomChebWeight k m *
                    (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x|
                ≤ ∑ m ∈ Finset.Ico (m₀ + 1) (k + 1),
                    |(-1 : ℝ) ^ m * binomChebWeight k m *
                      (Polynomial.Chebyshev.T ℝ ((2 * m : ℕ) : ℤ)).eval x| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ m ∈ Finset.Ico (m₀ + 1) (k + 1), binomChebWeight k m := by
                  refine Finset.sum_le_sum fun m _ ↦ ?_
                  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                    abs_of_nonneg (binomChebWeight_nonneg k m)]
                  simpa using mul_le_mul_of_nonneg_left (abs_chebyshev_T_le_one (2 * m) habs_x)
                    (binomChebWeight_nonneg k m)
              _ ≤ 2 * Real.exp (-(((m₀ + 1 : ℕ) : ℝ) ^ 2) / (k : ℝ)) :=
                  sum_binomChebWeight_tail_le hk.1 (by omega)
              _ ≤ 2 * Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (d : ℝ)) := by
                  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
                  push_cast
                  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
                  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
                  have hkd : (k : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hk.2
                  rw [neg_div, neg_div, neg_le_neg_iff]
                  exact div_le_div_of_nonneg_left (by positivity) hk_pos hkd
        _ = (∑ k ∈ Finset.Icc 1 d, binomPosCoeff (c / 2) k) *
              (2 * Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (d : ℝ))) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (2 * Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (d : ℝ))) :=
            mul_le_mul_of_nonneg_right (sum_binomPosCoeff_le_one hr0 hr1 hd) (by positivity)
        _ = 2 * Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (d : ℝ)) := one_mul _
    linarith
  have hbin_err : |binomPartialSum (c / 2) d (1 - x ^ 2) / 2 - x ^ c / 2| ≤
      Real.exp (-(d : ℝ) / κ ^ 2) / 2 := by
    have hu0 : 0 ≤ 1 - x ^ 2 := by nlinarith
    have hu1 : 1 - x ^ 2 < 1 := by nlinarith
    have hpow_eq : (1 - (1 - x ^ 2)) ^ (c / 2) = x ^ c := by
      rw [show 1 - (1 - x ^ 2) = x ^ 2 by ring, ← Real.rpow_natCast x 2,
        ← Real.rpow_mul hx_pos.le]
      congr 1; push_cast; ring
    have hbnd := binomPartialSum_bounds hr0 hr1 hd hu0 hu1
    rw [hpow_eq] at hbnd
    have hdiff_eq : binomPartialSum (c / 2) d (1 - x ^ 2) / 2 - x ^ c / 2 =
        (binomPartialSum (c / 2) d (1 - x ^ 2) - x ^ c) / 2 := by ring
    rw [hdiff_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hbnd.1]
    have hu_le : 1 - x ^ 2 ≤ Real.exp (-(1 / κ ^ 2)) := by
      have hsq : κ⁻¹ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hκ_pos.le) hx_lo 2
      have hinv : 1 / κ ^ 2 = κ⁻¹ ^ 2 := by rw [one_div, inv_pow]
      have hexp := Real.add_one_le_exp (-(1 / κ ^ 2))
      linarith
    have hpow_le : (1 - x ^ 2) ^ d ≤ Real.exp (-(d : ℝ) / κ ^ 2) := by
      calc (1 - x ^ 2) ^ d
          ≤ (Real.exp (-(1 / κ ^ 2))) ^ d := pow_le_pow_left₀ hu0 hu_le d
        _ = Real.exp ((d : ℝ) * -(1 / κ ^ 2)) := (Real.exp_nat_mul _ d).symm
        _ = Real.exp (-(d : ℝ) / κ ^ 2) := by congr 1; ring
    linarith [hbnd.2]
  calc |posPowerPolyEval c d m₀ x - x ^ c / 2|
      = |(posPowerPolyEval c d m₀ x - binomPartialSum (c / 2) d (1 - x ^ 2) / 2) +
          (binomPartialSum (c / 2) d (1 - x ^ 2) / 2 - x ^ c / 2)| := by ring_nf
    _ ≤ |posPowerPolyEval c d m₀ x - binomPartialSum (c / 2) d (1 - x ^ 2) / 2| +
          |binomPartialSum (c / 2) d (1 - x ^ 2) / 2 - x ^ c / 2| := abs_add_le _ _
    _ ≤ Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (d : ℝ)) + Real.exp (-(d : ℝ) / κ ^ 2) / 2 :=
        add_le_add htrunc hbin_err
    _ = Real.exp (-(d : ℝ) / κ ^ 2) / 2 + Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (d : ℝ)) := add_comm _ _

/-- Binomial degree `d = max 1 ⌈κ^2 log(4 / ε)⌉` for Lemma 3.2. -/
noncomputable def posPowerD (κ ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (κ ^ 2 * Real.log (4 / ε)))

theorem one_le_posPowerD (κ ε : ℝ) : 1 ≤ posPowerD κ ε := le_max_left 1 _

/-- Half Chebyshev degree `m₀ = ⌈√(d · log(4 / ε))⌉` for Lemma 3.2 (total degree `2 m₀`). -/
noncomputable def posPowerM (κ ε : ℝ) : ℕ :=
  Nat.ceil (Real.sqrt ((posPowerD κ ε : ℝ) * Real.log (4 / ε)))

/-- Explicit unitary circuit for **Lemma 3.2 (`lemma: positive`, `main.tex:247-252`)** implementing
`posPowerPolyEval c d m₀ (B)` using `2 * m₀` controlled calls to `U` / `Uᴴ`. -/
noncomputable def posPowerBlockEncoding {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (a₀ : α) (c : ℝ) (d m₀ : ℕ)
    (U : Matrix (α × σ) (α × σ) ℂ) :
    Matrix ((Fin 2 × (Fin (2 * m₀ + 1) × (Fin 2 × α))) × σ)
           ((Fin 2 × (Fin (2 * m₀ + 1) × (Fin 2 × α))) × σ) ℂ :=
  scaleBlockEncoding (posPowerNorm c d m₀)⁻¹
    (chebyshevPolyBlockEncoding ((0 : Fin 2), a₀) (2 * m₀) (posPowerCoeffs c d m₀)
      (hermitianizeBlockEncoding U))

theorem posPowerBlockEncoding_isExact {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (a₀ : α) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {d : ℕ} (hd : 1 ≤ d) (m₀ : ℕ) {U : Matrix (α × σ) (α × σ) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ) :
    IsExactBlockEncoding ((0 : Fin 2), ((0 : Fin (2 * m₀ + 1)), ((0 : Fin 2), a₀)))
      (posPowerBlockEncoding a₀ c d m₀ U)
      (∑ j : Fin (2 * m₀ + 1),
        posPowerCoeffs c d m₀ j •
          Polynomial.aeval (topLeftBlock ((0 : Fin 2), a₀) (hermitianizeBlockEncoding U))
            (Polynomial.Chebyshev.T ℂ (j.1 : ℤ))) := by
  have hL := posPowerNorm_bounds hc0 hc1 hd m₀
  have hinv_ge : 1 ≤ (posPowerNorm c d m₀)⁻¹ := (one_le_inv₀ hL.1).mpr hL.2
  have hU_herm : hermitianizeBlockEncoding U ∈ Matrix.unitaryGroup ((Fin 2 × α) × σ) ℂ :=
    hermitianizeBlockEncoding_mem_unitaryGroup hU
  have hB_herm := isHermitian_topLeftBlock_hermitianize a₀ U
  have hpoly : IsExactBlockEncoding ((0 : Fin (2 * m₀ + 1)), ((0 : Fin 2), a₀))
      (chebyshevPolyBlockEncoding ((0 : Fin 2), a₀) (2 * m₀) (posPowerCoeffs c d m₀)
        (hermitianizeBlockEncoding U))
      (((posPowerNorm c d m₀ : ℝ) : ℂ)⁻¹ • ∑ j : Fin (2 * m₀ + 1),
        posPowerCoeffs c d m₀ j •
          Polynomial.aeval (topLeftBlock ((0 : Fin 2), a₀) (hermitianizeBlockEncoding U))
            (Polynomial.Chebyshev.T ℂ (j.1 : ℤ))) :=
    { unitary := chebyshevPolyBlockEncoding_mem_unitaryGroup ((0 : Fin 2), a₀) (2 * m₀)
        (posPowerCoeffs c d m₀) hU_herm
      block_eq := topLeftBlock_chebyshevPolyBlockEncoding ((0 : Fin 2), a₀) (2 * m₀)
        (posPowerCoeffs c d m₀) hL.1 hU_herm hB_herm }
  have hscaled := hpoly.scale hinv_ge
  have hcancel : (((posPowerNorm c d m₀)⁻¹⁻¹ : ℝ) : ℂ) •
      (((posPowerNorm c d m₀ : ℝ) : ℂ)⁻¹ • ∑ j : Fin (2 * m₀ + 1),
        posPowerCoeffs c d m₀ j •
          Polynomial.aeval (topLeftBlock ((0 : Fin 2), a₀) (hermitianizeBlockEncoding U))
            (Polynomial.Chebyshev.T ℂ (j.1 : ℤ))) =
      ∑ j : Fin (2 * m₀ + 1),
        posPowerCoeffs c d m₀ j •
          Polynomial.aeval (topLeftBlock ((0 : Fin 2), a₀) (hermitianizeBlockEncoding U))
            (Polynomial.Chebyshev.T ℂ (j.1 : ℤ)) := by
    rw [inv_inv, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL.1.ne'), one_smul]
  rw [hcancel] at hscaled
  exact hscaled

theorem posPowerBlockEncoding_topLeftBlock {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (a₀ : α) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {d : ℕ} (hd : 1 ≤ d) (m₀ : ℕ) {U : Matrix (α × σ) (α × σ) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ) :
    topLeftBlock ((0 : Fin 2), ((0 : Fin (2 * m₀ + 1)), ((0 : Fin 2), a₀)))
      (posPowerBlockEncoding a₀ c d m₀ U) =
      ∑ j : Fin (2 * m₀ + 1),
        posPowerCoeffs c d m₀ j •
          Polynomial.aeval (topLeftBlock ((0 : Fin 2), a₀) (hermitianizeBlockEncoding U))
            (Polynomial.Chebyshev.T ℂ (j.1 : ℤ)) :=
  (posPowerBlockEncoding_isExact a₀ hc0 hc1 hd m₀ hU).block_eq

theorem posPowerBlockEncoding_mem_unitaryGroup {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (a₀ : α) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {d : ℕ} (hd : 1 ≤ d) (m₀ : ℕ) {U : Matrix (α × σ) (α × σ) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ) :
    posPowerBlockEncoding a₀ c d m₀ U ∈
      Matrix.unitaryGroup ((Fin 2 × (Fin (2 * m₀ + 1) × (Fin 2 × α))) × σ) ℂ :=
  (posPowerBlockEncoding_isExact a₀ hc0 hc1 hd m₀ hU).unitary

/-- Operator-norm difference between `posPowerBlockEncoding` on an `ε₀`-approximate input `U` and
the ideal polynomial `hA.cfc (posPowerPolyEval c d m₀)`. -/
theorem l2_opNorm_posPowerBlockEncoding_sub_cfc {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {ε₀ c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {d : ℕ} (hd : 1 ≤ d) (m₀ : ℕ) {U : Matrix (α × σ) (α × σ) ℂ} {A : Matrix σ σ ℂ}
    (hU : IsApproxBlockEncoding a₀ ε₀ U A) (hA : A.IsHermitian) (hAn : ‖A‖ ≤ 1) :
    ‖topLeftBlock ((0 : Fin 2), ((0 : Fin (2 * m₀ + 1)), ((0 : Fin 2), a₀)))
        (posPowerBlockEncoding a₀ c d m₀ U) -
      hA.cfc (posPowerPolyEval c d m₀)‖ ≤
      6 * (m₀ : ℝ) * Real.sqrt ε₀ := by
  have hL := posPowerNorm_bounds hc0 hc1 hd m₀
  have hUH := hU.hermitianize hA
  set B := topLeftBlock ((0 : Fin 2), a₀) (hermitianizeBlockEncoding U)
  have hB_herm : B.IsHermitian := isHermitian_topLeftBlock_hermitianize a₀ U
  have hB_norm : ‖B‖ ≤ 1 :=
    (l2_opNorm_topLeftBlock_le _ _).trans (l2_opNorm_le_one_of_unitary hUH.unitary)
  have hBA : ‖B - A‖ ≤ ε₀ := hUH.norm_sub_le
  rw [posPowerBlockEncoding_topLeftBlock a₀ hc0 hc1 hd m₀ hU.unitary]
  have hcfc : hA.cfc (posPowerPolyEval c d m₀) =
      ∑ j : Fin (2 * m₀ + 1),
        posPowerCoeffs c d m₀ j • Polynomial.aeval A (Polynomial.Chebyshev.T ℂ (j.1 : ℤ)) :=
    (sum_real_chebyshev_eq_cfc hA (posPowerRealCoeffs c d m₀)).symm
  rw [hcfc, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  calc ‖∑ j : Fin (2 * m₀ + 1),
          posPowerCoeffs c d m₀ j •
            (Polynomial.aeval B (Polynomial.Chebyshev.T ℂ (j.1 : ℤ)) -
              Polynomial.aeval A (Polynomial.Chebyshev.T ℂ (j.1 : ℤ)))‖
      ≤ ∑ j : Fin (2 * m₀ + 1),
          ‖posPowerCoeffs c d m₀ j‖ *
            ‖Polynomial.aeval B (Polynomial.Chebyshev.T ℂ (j.1 : ℤ)) -
              Polynomial.aeval A (Polynomial.Chebyshev.T ℂ (j.1 : ℤ))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_smul]
    _ ≤ ∑ j : Fin (2 * m₀ + 1),
          ‖posPowerCoeffs c d m₀ j‖ * (3 * (j.1 : ℝ) * Real.sqrt ‖B - A‖) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (l2_opNorm_aeval_chebyshev_sub_le hA hB_herm hAn hB_norm j.1) (norm_nonneg _)
    _ ≤ ∑ j : Fin (2 * m₀ + 1),
          ‖posPowerCoeffs c d m₀ j‖ * (6 * (m₀ : ℝ) * Real.sqrt ε₀) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hj : (j.1 : ℝ) ≤ 2 * (m₀ : ℝ) := by exact_mod_cast (show j.1 ≤ 2 * m₀ by omega)
        have hsqrt : Real.sqrt ‖B - A‖ ≤ Real.sqrt ε₀ := Real.sqrt_le_sqrt hBA
        have h1 : 3 * (j.1 : ℝ) ≤ 6 * (m₀ : ℝ) := by linarith
        exact mul_le_mul h1 hsqrt (Real.sqrt_nonneg _) (by positivity)
    _ = posPowerNorm c d m₀ * (6 * (m₀ : ℝ) * Real.sqrt ε₀) := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (6 * (m₀ : ℝ) * Real.sqrt ε₀) := mul_le_mul_of_nonneg_right hL.2 (by positivity)
    _ = 6 * (m₀ : ℝ) * Real.sqrt ε₀ := one_mul _

/-- Helper proving the chosen parameters `posPowerD κ ε` and `posPowerM κ ε` yield uniform
polynomial approximation error `≤ ε / 2` on `[1/κ, 1]`. -/
theorem abs_posPowerPolyEval_param_le {c κ ε : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ} (hx_lo : κ⁻¹ ≤ x) (hx_hi : x ≤ 1) :
    |posPowerPolyEval c (posPowerD κ ε) (posPowerM κ ε) x - x ^ c / 2| ≤ ε / 2 := by
  set d := posPowerD κ ε
  set m₀ := posPowerM κ ε
  have hd : 1 ≤ d := le_max_left _ _
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have h4ε : 1 < 4 / ε := by rw [one_lt_div hε0]; linarith
  have hlog_pos : 0 < Real.log (4 / ε) := Real.log_pos h4ε
  have hd_ge : κ ^ 2 * Real.log (4 / ε) ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hm_ge : Real.sqrt ((d : ℝ) * Real.log (4 / ε)) ≤ (m₀ : ℝ) + 1 := by
    have h1 : Real.sqrt ((d : ℝ) * Real.log (4 / ε)) ≤ (m₀ : ℝ) := Nat.le_ceil _
    linarith
  have hterm1 : Real.exp (-(d : ℝ) / κ ^ 2) / 2 ≤ ε / 4 := by
    have harg : -(d : ℝ) / κ ^ 2 ≤ -Real.log (4 / ε) := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      linarith
    have hexp : Real.exp (-(d : ℝ) / κ ^ 2) ≤ ε / 4 := by
      calc Real.exp (-(d : ℝ) / κ ^ 2)
          ≤ Real.exp (-Real.log (4 / ε)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (Real.log (4 / ε)))⁻¹ := Real.exp_neg _
        _ = (4 / ε)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = ε / 4 := by field_simp [hε0.ne']
    linarith
  have hterm2 : Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (d : ℝ)) ≤ ε / 4 := by
    have hsq : (d : ℝ) * Real.log (4 / ε) ≤ ((m₀ : ℝ) + 1) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm_ge 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have harg : -((m₀ + 1 : ℝ) ^ 2) / (d : ℝ) ≤ -Real.log (4 / ε) := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hd_pos]
      linarith
    calc Real.exp (-((m₀ + 1 : ℝ) ^ 2) / (d : ℝ))
        ≤ Real.exp (-Real.log (4 / ε)) := Real.exp_le_exp.mpr harg
      _ = (Real.exp (Real.log (4 / ε)))⁻¹ := Real.exp_neg _
      _ = (4 / ε)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = ε / 4 := by field_simp [hε0.ne']
  exact (abs_posPowerPolyEval_sub_le hc0 hc1 hκ hd m₀ hx_lo hx_hi).trans (by linarith)

/-- **Lemma 3.2 (`lemma: positive`, `main.tex:247-252`)**: Given an `ε₀`-approximate unitary block
encoding `U` of a positive Hermitian operator `A` (`M / γ`) with spectrum in `[1 / κ_M, 1]`,
`posPowerBlockEncoding` constructs an `ε`-approximate unitary block encoding of `A^c / 2` using
`2 * posPowerM κ_M ε = O(κ_M log(1 / ε))` calls to `U` / `Uᴴ`, whenever
`6 * posPowerM κ_M ε * √ε₀ ≤ ε / 2`. -/
theorem isApproxBlockEncoding_posPower {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {κ c ε ε₀ : ℝ}
    (hκ : 1 ≤ κ) (hc0 : 0 < c) (hc1 : c < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {U : Matrix (α × σ) (α × σ) ℂ} {A : Matrix σ σ ℂ}
    (hU : IsApproxBlockEncoding a₀ ε₀ U A) (hA : A.IsHermitian)
    (hspec : ∀ i, κ⁻¹ ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1)
    (hε₀ : 6 * (posPowerM κ ε : ℝ) * Real.sqrt ε₀ ≤ ε / 2) :
    IsApproxBlockEncoding ((0 : Fin 2), ((0 : Fin (2 * posPowerM κ ε + 1)), ((0 : Fin 2), a₀)))
      ε (posPowerBlockEncoding a₀ c (posPowerD κ ε) (posPowerM κ ε) U)
      ((2⁻¹ : ℂ) • hA.cfc (fun x ↦ x ^ c)) where
  unitary := posPowerBlockEncoding_mem_unitaryGroup a₀ hc0 hc1 (le_max_left _ _) _ hU.unitary
  error_nonneg := hε0.le
  norm_sub_le := by
    have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
    have hAn : ‖A‖ ≤ 1 := by
      rw [← cfc_id_eq hA]
      refine l2_opNorm_cfc_le hA id zero_le_one fun i ↦ ?_
      have hi := hspec i
      have hpos : 0 ≤ hA.eigenvalues i := (inv_nonneg.mpr hκ_pos.le).trans hi.1
      simpa [abs_of_nonneg hpos] using hi.2
    have hpert := l2_opNorm_posPowerBlockEncoding_sub_cfc hc0 hc1 (d := posPowerD κ ε)
      (le_max_left 1 _) (posPowerM κ ε) hU hA hAn
    have hhalf_cfc : (2⁻¹ : ℂ) • hA.cfc (fun x ↦ x ^ c) = hA.cfc (fun x ↦ x ^ c / 2) := by
      simp only [Matrix.IsHermitian.cfc, ← map_smul]
      congr 1; ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, Function.comp_apply, smul_eq_mul]
        push_cast; ring
      · simp [hij]
    have hpoly_err : ‖hA.cfc (posPowerPolyEval c (posPowerD κ ε) (posPowerM κ ε)) -
        (2⁻¹ : ℂ) • hA.cfc (fun x ↦ x ^ c)‖ ≤ ε / 2 := by
      rw [hhalf_cfc, cfc_sub_cfc]
      refine l2_opNorm_cfc_le hA _ (by linarith) fun i ↦ ?_
      exact abs_posPowerPolyEval_param_le hc0 hc1 hκ hε0 hε1 (hspec i).1 (hspec i).2
    calc ‖topLeftBlock _ (posPowerBlockEncoding a₀ c (posPowerD κ ε) (posPowerM κ ε) U) -
            (2⁻¹ : ℂ) • hA.cfc (fun x ↦ x ^ c)‖
        = ‖(topLeftBlock _ (posPowerBlockEncoding a₀ c (posPowerD κ ε) (posPowerM κ ε) U) -
              hA.cfc (posPowerPolyEval c (posPowerD κ ε) (posPowerM κ ε))) +
            (hA.cfc (posPowerPolyEval c (posPowerD κ ε) (posPowerM κ ε)) -
              (2⁻¹ : ℂ) • hA.cfc (fun x ↦ x ^ c))‖ := by abel_nf
      _ ≤ ‖topLeftBlock _ (posPowerBlockEncoding a₀ c (posPowerD κ ε) (posPowerM κ ε) U) -
              hA.cfc (posPowerPolyEval c (posPowerD κ ε) (posPowerM κ ε))‖ +
          ‖hA.cfc (posPowerPolyEval c (posPowerD κ ε) (posPowerM κ ε)) -
              (2⁻¹ : ℂ) • hA.cfc (fun x ↦ x ^ c)‖ := norm_add_le _ _
      _ ≤ 6 * (posPowerM κ ε : ℝ) * Real.sqrt ε₀ + ε / 2 := add_le_add hpert hpoly_err
      _ ≤ ε / 2 + ε / 2 := by linarith
      _ = ε := by ring

/-- Restricted-support diagonal variant of Lemma 3.2: when `A = diag(f)` has `0 ≤ f i ≤ 1`,
`f i ≥ κ⁻¹` on a predicate `S i`, and `P = diag(1_S)`, composing `P` with `posPowerBlockEncoding`
annihilates `¬S i` (including zero diagonal entries) and approximates `(1/2) diag(1_S · f^c)` to
error `ε`. Used to repair Lemma 3.3 (`lemma: key`). -/
theorem l2_opNorm_diagProj_mul_posPower {α σ : Type*} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] {a₀ : α} {κ c ε ε₀ : ℝ}
    (hκ : 1 ≤ κ) (hc0 : 0 < c) (hc1 : c < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (f : σ → ℝ) (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    (S : σ → Prop) [DecidablePred S] (hS : ∀ i, S i → κ⁻¹ ≤ f i)
    {U : Matrix (α × σ) (α × σ) ℂ}
    (hU : IsApproxBlockEncoding a₀ ε₀ U (Matrix.diagonal fun i ↦ (f i : ℂ)))
    (hε₀ : 6 * (posPowerM κ ε : ℝ) * Real.sqrt ε₀ ≤ ε / 2) :
    let P : Matrix σ σ ℂ := Matrix.diagonal fun i ↦ if S i then 1 else 0
    ‖P * topLeftBlock ((0 : Fin 2), ((0 : Fin (2 * posPowerM κ ε + 1)), ((0 : Fin 2), a₀)))
          (posPowerBlockEncoding a₀ c (posPowerD κ ε) (posPowerM κ ε) U) -
        (2⁻¹ : ℂ) • Matrix.diagonal (fun i ↦ if S i then ((f i ^ c : ℝ) : ℂ) else 0)‖ ≤ ε := by
  intro P
  set A : Matrix σ σ ℂ := Matrix.diagonal fun i ↦ (f i : ℂ)
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; ext i; simp
  have hAn : ‖A‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf0 i), hf1 i]
  have hPn : ‖P‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; by_cases h : S i <;> simp [h]
  set Q := topLeftBlock ((0 : Fin 2), ((0 : Fin (2 * posPowerM κ ε + 1)), ((0 : Fin 2), a₀)))
    (posPowerBlockEncoding a₀ c (posPowerD κ ε) (posPowerM κ ε) U)
  have hpert := l2_opNorm_posPowerBlockEncoding_sub_cfc hc0 hc1 (d := posPowerD κ ε)
    (le_max_left 1 _) (posPowerM κ ε) hU hA hAn
  have hcfc_diag : hA.cfc (posPowerPolyEval c (posPowerD κ ε) (posPowerM κ ε)) =
      Matrix.diagonal fun i ↦ (posPowerPolyEval c (posPowerD κ ε) (posPowerM κ ε) (f i) : ℂ) := by
    rw [show posPowerPolyEval c (posPowerD κ ε) (posPowerM κ ε) = fun x ↦
        ∑ j : Fin (2 * posPowerM κ ε + 1),
          posPowerRealCoeffs c (posPowerD κ ε) (posPowerM κ ε) j *
            (Polynomial.Chebyshev.T ℝ (j.1 : ℤ)).eval x from rfl,
      ← sum_real_chebyshev_eq_cfc hA (posPowerRealCoeffs c (posPowerD κ ε) (posPowerM κ ε))]
    have haeval_diag : ∀ n : ℕ,
        Polynomial.aeval A (Polynomial.Chebyshev.T ℂ (n : ℤ)) =
          Matrix.diagonal fun i ↦ (((Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (f i) : ℝ) : ℂ) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        match n with
        | 0 =>
          ext i j; by_cases h : i = j <;> simp [h, Polynomial.Chebyshev.T_zero]
        | 1 =>
          ext i j; by_cases h : i = j <;> simp [h, Polynomial.Chebyshev.T_one, A]
        | m + 2 =>
          have hTC : Polynomial.Chebyshev.T ℂ ((m + 2 : ℕ) : ℤ) =
              2 * Polynomial.X * Polynomial.Chebyshev.T ℂ ((m + 1 : ℕ) : ℤ) -
                Polynomial.Chebyshev.T ℂ (m : ℤ) := by
            push_cast; exact Polynomial.Chebyshev.T_add_two ℂ (m : ℤ)
          have hTR : ∀ x : ℝ, (Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ)).eval x =
              2 * x * (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval x -
                (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x := fun x ↦ by
            have h : Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ) =
                2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ) -
                  Polynomial.Chebyshev.T ℝ (m : ℤ) := by
              push_cast; exact Polynomial.Chebyshev.T_add_two ℝ (m : ℤ)
            rw [h]; simp
          rw [hTC, map_sub, map_mul, map_mul, map_ofNat, Polynomial.aeval_X,
            ih (m + 1) (by omega), ih m (by omega)]
          have h2A : (2 : Matrix σ σ ℂ) * A = Matrix.diagonal fun i ↦ ((2 * f i : ℝ) : ℂ) := by
            have h2d : (2 : Matrix σ σ ℂ) = Matrix.diagonal (fun _ ↦ (2 : ℂ)) := by
              ext i j; by_cases h : i = j <;> simp [h, Matrix.ofNat_apply]
            rw [h2d, Matrix.diagonal_mul_diagonal]
            congr 1; ext i; push_cast; rfl
          rw [h2A, Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub]
          congr 1; ext i; rw [hTR]; push_cast; ring
    simp_rw [haeval_diag]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      push_cast; rfl
    · simp [hij, Matrix.sum_apply]
  have hdiag_err : ‖P * hA.cfc (posPowerPolyEval c (posPowerD κ ε) (posPowerM κ ε)) -
      (2⁻¹ : ℂ) • Matrix.diagonal (fun i ↦ if S i then ((f i ^ c : ℝ) : ℂ) else 0)‖ ≤ ε / 2 := by
    rw [hcfc_diag, Matrix.diagonal_mul_diagonal]
    have hsmul : (2⁻¹ : ℂ) • Matrix.diagonal (fun i ↦ if S i then ((f i ^ c : ℝ) : ℂ) else 0) =
        Matrix.diagonal fun i ↦ if S i then ((f i ^ c / 2 : ℝ) : ℂ) else 0 := by
      ext i j; by_cases hij : i = j
      · subst hij; by_cases h : S i <;> simp [h]; ring
      · simp [hij]
    have hsub : (Matrix.diagonal fun i ↦
          (if S i then (1 : ℂ) else 0) *
            (posPowerPolyEval c (posPowerD κ ε) (posPowerM κ ε) (f i) : ℂ)) -
        (Matrix.diagonal fun i ↦ if S i then ((f i ^ c / 2 : ℝ) : ℂ) else 0) =
        Matrix.diagonal fun i ↦
          (if S i then (1 : ℂ) else 0) *
            (posPowerPolyEval c (posPowerD κ ε) (posPowerM κ ε) (f i) : ℂ) -
          (if S i then ((f i ^ c / 2 : ℝ) : ℂ) else 0) :=
      Matrix.diagonal_sub _ _
    rw [hsmul, hsub, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by linarith)]
    intro i
    by_cases hSi : S i
    · simp only [hSi, ↓reduceIte, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact abs_posPowerPolyEval_param_le hc0 hc1 hκ hε0 hε1 (hS i hSi) (hf1 i)
    · simp [hSi]; linarith
  calc ‖P * Q - (2⁻¹ : ℂ) • Matrix.diagonal (fun i ↦ if S i then ((f i ^ c : ℝ) : ℂ) else 0)‖
      = ‖P * (Q - hA.cfc (posPowerPolyEval c (posPowerD κ ε) (posPowerM κ ε))) +
          (P * hA.cfc (posPowerPolyEval c (posPowerD κ ε) (posPowerM κ ε)) -
            (2⁻¹ : ℂ) • Matrix.diagonal (fun i ↦ if S i then ((f i ^ c : ℝ) : ℂ) else 0))‖ := by
          rw [mul_sub]; abel_nf
    _ ≤ ‖P * (Q - hA.cfc (posPowerPolyEval c (posPowerD κ ε) (posPowerM κ ε)))‖ +
        ‖P * hA.cfc (posPowerPolyEval c (posPowerD κ ε) (posPowerM κ ε)) -
          (2⁻¹ : ℂ) • Matrix.diagonal (fun i ↦ if S i then ((f i ^ c : ℝ) : ℂ) else 0)‖ :=
        norm_add_le _ _
    _ ≤ ‖P‖ * ‖Q - hA.cfc (posPowerPolyEval c (posPowerD κ ε) (posPowerM κ ε))‖ + ε / 2 :=
        add_le_add (Matrix.l2_opNorm_mul _ _) hdiag_err
    _ ≤ 1 * (6 * (posPowerM κ ε : ℝ) * Real.sqrt ε₀) + ε / 2 :=
        add_le_add (mul_le_mul hPn hpert (norm_nonneg _) zero_le_one) le_rfl
    _ ≤ ε := by linarith

end Papers.arxiv_2512_09822
