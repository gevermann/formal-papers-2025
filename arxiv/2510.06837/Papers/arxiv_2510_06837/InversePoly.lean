module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Setty, "A Quantum Linear Systems
   Pathway for Solving Differential Equations", arXiv:2510.06837,
   https://arxiv.org/abs/2510.06837, DOI: https://doi.org/10.1088/1751-8121/ae5cef. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2510_06837.FejerRiesz
public import Papers.arxiv_2510_06837.QSP

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Chebyshev Polynomial Approximation of the Inverse Function (`arXiv:2510.06837`, Appendix B)

This module formalizes Appendix B (`sec:inverse_function`) of Abhishek Setty,
*A Quantum Linear Systems Pathway for Solving Differential Equations* (`arXiv:2510.06837`),
under standard Lean axioms:

- The smooth target inversion function `invTargetFn b x = (1 - (1 - x^2)^b) / x`
  (`eq:inverse_function`) and its $\epsilon$-approximation bound to $1/x$ on
  $[-1, 1] \setminus (-1/\kappa, 1/\kappa)$ when $b \ge \kappa^2 \log(\kappa/\epsilon)$.
- The odd Chebyshev expansion `invChebyshevPoly b d` (`eq:1/x_function`), its exact polynomial
  identity $x \cdot P_{b, b-1}(x) = 1 - (1 - x^2)^b$ for all $b \ge 1$, its parity and degree
  properties, and the Chernoff binomial tail bound
  $2^{-2b} \sum_{i=m}^b \binom{2b}{b+i} \le e^{-m^2/b}$.
- The truncation bound $|P_{b, d}(x) - f_b(x)| \le \epsilon$ for $d \ge \sqrt{b \log(4b/\epsilon)}$,
  yielding the $2\epsilon$-approximation to $1/x$ on $[-1, 1] \setminus (-1/\kappa, 1/\kappa)$ with
  explicit $O(\kappa \log(\kappa/\epsilon))$ degree bound.
- Explicit positive normalization $\beta > 0$ (`eq:beta`) so that $\beta P_{b, d}$ satisfies
  Theorem 1 (`theorem_qsp`) and reflection-convention real-part QSP realization
  (`exists_qspReflection_realPart_eq`).
-/

public section

namespace Papers.arxiv_2510_06837

open Polynomial

/-! ### Target Inversion Function (`eq:inverse_function`) -/

/-- The target inversion function $f_b(x) = \frac{1 - (1 - x^2)^b}{x}$ (`eq:inverse_function`). -/
noncomputable def invTargetFn (b : ℕ) (x : ℝ) : ℝ :=
  (1 - (1 - x ^ 2) ^ b) / x

/-- Pointwise $\epsilon$-approximation of $1/x$ by `invTargetFn b` on
$[-1, 1] \setminus (-1/\kappa, 1/\kappa)$ when $b \ge \kappa^2 \log(\kappa/\epsilon)$. -/
theorem invTargetFn_approx_inv {κ ε : ℝ} {b : ℕ} (hκ : 1 ≤ κ) (hε : 0 < ε)
    (hb : κ ^ 2 * Real.log (κ / ε) ≤ (b : ℝ))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hxκ : 1 / κ ≤ |x|) :
    |invTargetFn b x - 1 / x| ≤ ε := by
  have hκ_pos : 0 < κ := by linarith
  have hx_abs_pos : 0 < |x| := lt_of_lt_of_le (one_div_pos.mpr hκ_pos) hxκ
  have hx_ne : x ≠ 0 := abs_pos.mp hx_abs_pos
  have hdiff : invTargetFn b x - 1 / x = -(1 - x ^ 2) ^ b / x := by
    simp only [invTargetFn]
    field_simp [hx_ne]
    ring
  have hx2_le : x ^ 2 ≤ 1 := by
    have : |x| ≤ 1 := abs_le.mpr hx
    nlinarith [sq_abs x]
  have h1mx2_nonneg : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr hx2_le
  have h1mx2_le : 1 - x ^ 2 ≤ Real.exp (-(1 / κ ^ 2)) := by
    have hinv_le : 1 / κ ^ 2 ≤ x ^ 2 := by
      have h1 : (1 / κ) ^ 2 ≤ |x| ^ 2 := by
        nlinarith [one_div_nonneg.mpr hκ_pos.le]
      rwa [one_div_pow, sq_abs] at h1
    have hexp := Real.add_one_le_exp (-(1 / κ ^ 2))
    linarith
  have hpow_le : (1 - x ^ 2) ^ b ≤ ε / κ := by
    calc (1 - x ^ 2) ^ b
        ≤ (Real.exp (-(1 / κ ^ 2))) ^ b := pow_le_pow_left₀ h1mx2_nonneg h1mx2_le b
      _ = Real.exp ((b : ℝ) * (-(1 / κ ^ 2))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-Real.log (κ / ε)) := by
          apply Real.exp_le_exp.mpr
          have hκ2_pos : 0 < κ ^ 2 := sq_pos_of_pos hκ_pos
          have hdiv : Real.log (κ / ε) ≤ (b : ℝ) / κ ^ 2 := (le_div_iff₀' hκ2_pos).mpr hb
          linarith [show (b : ℝ) * -(1 / κ ^ 2) = -((b : ℝ) / κ ^ 2) by ring]
      _ = ε / κ := by
          rw [Real.exp_neg, Real.exp_log (div_pos hκ_pos hε), inv_div]
  rw [hdiff, abs_div, abs_neg, abs_pow, abs_of_nonneg h1mx2_nonneg]
  calc (1 - x ^ 2) ^ b / |x|
      ≤ (ε / κ) / (1 / κ) := by
        exact div_le_div₀ (div_nonneg hε.le hκ_pos.le) hpow_le
          (one_div_pos.mpr hκ_pos) hxκ
    _ = ε := by field_simp [hκ_pos.ne']

/-! ### Chebyshev Polynomial Expansion (`eq:1/x_function`) -/

/-- Coefficient of $T_{2j+1}(x)$ in `eq:1/x_function`:
$4 (-1)^j 2^{-2b} \sum_{i = j+1}^{b} \binom{2b}{b + i}$. -/
noncomputable def invChebyshevCoeff (b j : ℕ) : ℝ :=
  4 * (-1 : ℝ) ^ j * (2 : ℝ) ^ (-(2 * b : ℤ)) *
    ∑ i ∈ Finset.Icc (j + 1) b, (Nat.choose (2 * b) (b + i) : ℝ)

/-- Truncated Chebyshev polynomial approximation of $1/x$ (`eq:1/x_function`):
$P_{b, d}(x) = \sum_{j = 0}^{d} c_{b, j} T_{2j+1}(x)$. -/
noncomputable def invChebyshevPoly (b d : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (d + 1),
    C (invChebyshevCoeff b j) * Polynomial.Chebyshev.T ℝ (2 * j + 1 : ℤ)

/-- `invChebyshevCoeff b j` vanishes whenever `b ≤ j`. -/
theorem invChebyshevCoeff_eq_zero_of_le {b j : ℕ} (h : b ≤ j) :
    invChebyshevCoeff b j = 0 := by
  have hempty : Finset.Icc (j + 1) b = ∅ := Finset.Icc_eq_empty (by omega)
  simp [invChebyshevCoeff, hempty]

/-- Every Chebyshev polynomial $T_n$ (for $n \in \mathbb{N}$) has parity $n \bmod 2$ and
degree $\le n$. -/
private theorem chebyshev_T_hasParity_and_natDegree (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).natDegree ≤ n ∧
      HasParity n (Polynomial.Chebyshev.T ℝ (n : ℤ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · refine ⟨by simp [Polynomial.Chebyshev.T_zero], ?_⟩
      rw [hasParity_iff]
      intro k hk
      cases k with
      | zero => exact absurd rfl hk
      | succ k => simp [Polynomial.Chebyshev.T_zero, Polynomial.coeff_one]
    · refine ⟨by simp [Polynomial.Chebyshev.T_one], ?_⟩
      rw [hasParity_iff]
      intro k hk
      rcases k with _ | _ | k
      · simp [Polynomial.Chebyshev.T_one]
      · exact absurd rfl hk
      · simp [Polynomial.Chebyshev.T_one, Polynomial.coeff_X]
    · have hrec : Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ) =
          C (2 : ℝ) * (X * Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)) -
            Polynomial.Chebyshev.T ℝ (n : ℤ) := by
        have h := Polynomial.Chebyshev.T_add_two ℝ (n : ℤ)
        push_cast at h ⊢
        rw [h]; simp only [map_ofNat]; ring
      obtain ⟨hdeg1, hpar1⟩ := ih (n + 1) (by omega)
      obtain ⟨hdeg0, hpar0⟩ := ih n (by omega)
      rw [hrec]
      refine ⟨?_, ?_⟩
      · have hX : (X * Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).natDegree ≤ n + 2 :=
          (Polynomial.natDegree_mul_le).trans (by simp; omega)
        have hC : (C (2 : ℝ) * (X * Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ))).natDegree ≤
            n + 2 := (Polynomial.natDegree_C_mul_le _ _).trans hX
        exact (Polynomial.natDegree_sub_le _ _).trans (by omega)
      · exact hasParity_sub (hasParity_C_mul _ (hasParity_X_mul hpar1))
          (hasParity_mod_eq (by omega) hpar0)

/-- The polynomial `invChebyshevPoly b d` has degree at most `2 * d + 1`. -/
theorem natDegree_invChebyshevPoly_le (b d : ℕ) :
    (invChebyshevPoly b d).natDegree ≤ 2 * d + 1 := by
  unfold invChebyshevPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hT := (chebyshev_T_hasParity_and_natDegree (2 * j + 1)).1
  have hcast : ((2 * j + 1 : ℕ) : ℤ) = (2 * j + 1 : ℤ) := by push_cast; rfl
  rw [hcast] at hT
  exact (Polynomial.natDegree_C_mul_le _ _).trans (hT.trans (by omega))

/-- The polynomial `invChebyshevPoly b d` has odd parity (`HasParity (2 * d + 1)`). -/
theorem hasParity_invChebyshevPoly (b d : ℕ) :
    HasParity (2 * d + 1) (invChebyshevPoly b d) := by
  rw [hasParity_iff]
  intro k hk
  unfold invChebyshevPoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hT := (chebyshev_T_hasParity_and_natDegree (2 * j + 1)).2
  have hcast : ((2 * j + 1 : ℕ) : ℤ) = (2 * j + 1 : ℤ) := by push_cast; rfl
  rw [hcast] at hT
  have hpar : HasParity (2 * d + 1)
      (C (invChebyshevCoeff b j) * Polynomial.Chebyshev.T ℝ (2 * j + 1 : ℤ)) :=
    hasParity_C_mul _ (hasParity_mod_eq (by omega) hT)
  exact hpar.coeff_eq_zero hk

/-- Evaluation of `invChebyshevPoly b d` at `x ∈ [-1, 1]` as a cosine sum. -/
private theorem eval_invChebyshevPoly_cos (b d : ℕ) (θ : ℝ) :
    (invChebyshevPoly b d).eval (Real.cos θ) =
      ∑ j ∈ Finset.range (d + 1), invChebyshevCoeff b j * Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ) := by
  unfold invChebyshevPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  have hcos := Polynomial.Chebyshev.T_real_cos θ (2 * j + 1 : ℤ)
  rw [hcos]
  congr 2

/-- Telescoping trigonometric identity:
$2 \cos\theta \sum_{j=0}^{i-1} (-1)^j \cos((2j+1)\theta) = 1 - (-1)^i \cos(2i\theta)$. -/
private theorem two_cos_mul_alt_sum_cos_odd (θ : ℝ) (i : ℕ) :
    2 * Real.cos θ *
        ∑ j ∈ Finset.range i, (-1 : ℝ) ^ j * Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ) =
      1 - (-1 : ℝ) ^ i * Real.cos (((2 * i : ℕ) : ℝ) * θ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hprod : 2 * Real.cos θ * Real.cos (((2 * i + 1 : ℕ) : ℝ) * θ) =
        Real.cos (((2 * (i + 1) : ℕ) : ℝ) * θ) + Real.cos (((2 * i : ℕ) : ℝ) * θ) := by
      have h1 := Real.cos_add (((2 * i + 1 : ℕ) : ℝ) * θ) θ
      have h2 := Real.cos_sub (((2 * i + 1 : ℕ) : ℝ) * θ) θ
      have harg1 : ((2 * i + 1 : ℕ) : ℝ) * θ + θ = ((2 * (i + 1) : ℕ) : ℝ) * θ := by
        push_cast; ring
      have harg2 : ((2 * i + 1 : ℕ) : ℝ) * θ - θ = ((2 * i : ℕ) : ℝ) * θ := by
        push_cast; ring
      rw [harg1] at h1
      rw [harg2] at h2
      linarith
    calc 1 - (-1 : ℝ) ^ i * Real.cos (((2 * i : ℕ) : ℝ) * θ) +
          2 * Real.cos θ * ((-1 : ℝ) ^ i * Real.cos (((2 * i + 1 : ℕ) : ℝ) * θ))
        = 1 - (-1 : ℝ) ^ i * Real.cos (((2 * i : ℕ) : ℝ) * θ) +
          (-1 : ℝ) ^ i * (2 * Real.cos θ * Real.cos (((2 * i + 1 : ℕ) : ℝ) * θ)) := by ring
      _ = 1 - (-1 : ℝ) ^ i * Real.cos (((2 * i : ℕ) : ℝ) * θ) +
          (-1 : ℝ) ^ i * (Real.cos (((2 * (i + 1) : ℕ) : ℝ) * θ) +
            Real.cos (((2 * i : ℕ) : ℝ) * θ)) := by rw [hprod]
      _ = 1 - (-1 : ℝ) ^ (i + 1) * Real.cos (((2 * (i + 1) : ℕ) : ℝ) * θ) := by
          rw [pow_succ]; ring

/-- Symmetry of central binomial sum:
$\binom{2b}{b} + 2 \sum_{i=1}^b \binom{2b}{b + i} = 2^{2b}$. -/
private theorem central_choose_add_two_mul_tail (b : ℕ) :
    (Nat.choose (2 * b) b : ℝ) +
      2 * ∑ i ∈ Finset.Icc 1 b, (Nat.choose (2 * b) (b + i) : ℝ) = (2 : ℝ) ^ (2 * b) := by
  have hsum_nat : ∑ k ∈ Finset.range (2 * b + 1), Nat.choose (2 * b) k = 2 ^ (2 * b) :=
    Nat.sum_range_choose (2 * b)
  have hsplit : ∑ k ∈ Finset.range (2 * b + 1), Nat.choose (2 * b) k =
      (∑ k ∈ Finset.range b, Nat.choose (2 * b) k) + Nat.choose (2 * b) b +
        ∑ i ∈ Finset.Icc 1 b, Nat.choose (2 * b) (b + i) := by
    have h1 : Finset.range (2 * b + 1) = Finset.range (b + 1) ∪ Finset.Icc (b + 1) (2 * b) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (b + 1)) (Finset.Icc (b + 1) (2 * b)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2; omega
    rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_bij (fun k _ ↦ k - b) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
    · intro i hi
      refine ⟨b + i, ?_, by omega⟩
      simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; congr 1; omega
  have hleft : ∑ k ∈ Finset.range b, Nat.choose (2 * b) k =
      ∑ i ∈ Finset.Icc 1 b, Nat.choose (2 * b) (b + i) := by
    refine Finset.sum_bij (fun k _ ↦ b - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_range] at hk1 hk2; omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      refine ⟨b - i, ?_, by omega⟩
      simp only [Finset.mem_range]; omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      rw [← Nat.choose_symm (show k ≤ 2 * b by omega)]
      congr 1; omega
  have hnat : Nat.choose (2 * b) b + 2 * ∑ i ∈ Finset.Icc 1 b, Nat.choose (2 * b) (b + i) =
      2 ^ (2 * b) := by
    linarith [hsum_nat, hsplit, hleft]
  exact_mod_cast hnat

private theorem two_zpow_neg_two_mul (b : ℕ) :
    (2 : ℝ) ^ (-(2 * b : ℤ)) = ((2 : ℝ) ^ (2 * b))⁻¹ := by
  rw [show -(2 * (b : ℤ)) = -((2 * b : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

/-- Trigonometric binomial identity:
$(1 - \cos^2 \theta)^b = 2^{-2b} \binom{2b}{b} + 2^{-2b} \sum_{i=1}^b 2 (-1)^i \binom{2b}{b+i}
\cos(2i\theta)$. -/
private theorem one_sub_cos_sq_pow_eq_fourier (b : ℕ) (θ : ℝ) :
    (1 - Real.cos θ ^ 2) ^ b =
      (2 : ℝ) ^ (-(2 * b : ℤ)) * (Nat.choose (2 * b) b : ℝ) +
      (2 : ℝ) ^ (-(2 * b : ℤ)) *
        ∑ i ∈ Finset.Icc 1 b,
          2 * (-1 : ℝ) ^ i * (Nat.choose (2 * b) (b + i) : ℝ) *
            Real.cos (((2 * i : ℕ) : ℝ) * θ) := by
  have hsin_sq : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hpow_sin : (1 - Real.cos θ ^ 2) ^ b = Real.sin θ ^ (2 * b) := by
    rw [hsin_sq, ← pow_mul]
  rw [hpow_sin]
  have hcomplex : ((Real.sin θ ^ (2 * b) : ℝ) : ℂ) =
      (((2 : ℝ) ^ (-(2 * b : ℤ)) : ℝ) : ℂ) *
        (((Nat.choose (2 * b) b : ℝ) : ℂ) +
          ∑ i ∈ Finset.Icc 1 b,
            ((2 * (-1 : ℝ) ^ i * (Nat.choose (2 * b) (b + i) : ℝ) *
              Real.cos (((2 * i : ℕ) : ℝ) * θ) : ℝ) : ℂ)) := by
    have hsin_c : ((Real.sin θ : ℝ) : ℂ) =
        (Complex.exp (Complex.I * θ) - Complex.exp (-(Complex.I * θ))) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin]
      field_simp [Complex.I_ne_zero]
      ring_nf
      simp [Complex.I_sq]
    rw [Complex.ofReal_pow, hsin_c, div_pow]
    have hdenom : (2 * Complex.I) ^ (2 * b) = ((-1 : ℂ) ^ b) * ((2 : ℂ) ^ (2 * b)) := by
      rw [mul_pow, pow_mul Complex.I, Complex.I_sq]; ring
    rw [hdenom, sub_eq_add_neg, add_pow]
    have hsplit : ∑ k ∈ Finset.range (2 * b + 1),
          Complex.exp (Complex.I * ↑θ) ^ k * (-Complex.exp (-(Complex.I * ↑θ))) ^ (2 * b - k) *
            ↑((2 * b).choose k) =
        ((-1 : ℂ) ^ b * ↑((2 * b).choose b)) +
          ∑ i ∈ Finset.Icc 1 b,
            ((-1 : ℂ) ^ b * (2 * (-1 : ℂ) ^ i * ↑((2 * b).choose (b + i)) *
              ((Real.cos (((2 * i : ℕ) : ℝ) * θ) : ℝ) : ℂ))) := by
      have hterm : ∀ k ∈ Finset.range (2 * b + 1),
          Complex.exp (Complex.I * ↑θ) ^ k * (-Complex.exp (-(Complex.I * ↑θ))) ^ (2 * b - k) *
            ↑((2 * b).choose k) =
          (-1 : ℂ) ^ (2 * b - k) * ↑((2 * b).choose k) *
            Complex.exp (Complex.I * (((2 * (k : ℤ) - 2 * (b : ℤ)) : ℤ) : ℂ) * ↑θ) := by
        intro k hk
        rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        have hexp_mul : Complex.exp (↑k * (Complex.I * ↑θ)) *
            Complex.exp (↑(2 * b - k) * -(Complex.I * ↑θ)) =
            Complex.exp (Complex.I * (((2 * (k : ℤ) - 2 * (b : ℤ)) : ℤ) : ℂ) * ↑θ) := by
          rw [← Complex.exp_add]
          congr 1
          have hkle : k ≤ 2 * b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [Nat.cast_sub hkle]
          push_cast; ring
        calc Complex.exp (↑k * (Complex.I * ↑θ)) *
              ((-1 : ℂ) ^ (2 * b - k) * Complex.exp (↑(2 * b - k) * -(Complex.I * ↑θ))) *
              ↑((2 * b).choose k)
            = (-1 : ℂ) ^ (2 * b - k) * ↑((2 * b).choose k) *
                (Complex.exp (↑k * (Complex.I * ↑θ)) *
                  Complex.exp (↑(2 * b - k) * -(Complex.I * ↑θ))) := by ring
          _ = (-1 : ℂ) ^ (2 * b - k) * ↑((2 * b).choose k) *
                Complex.exp (Complex.I * (((2 * (k : ℤ) - 2 * (b : ℤ)) : ℤ) : ℂ) * ↑θ) := by
              rw [hexp_mul]
      rw [Finset.sum_congr rfl hterm]
      have h1 : Finset.range (2 * b + 1) = Finset.range (b + 1) ∪ Finset.Icc (b + 1) (2 * b) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range (b + 1)) (Finset.Icc (b + 1) (2 * b)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2; omega
      rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
      have hmid : (-1 : ℂ) ^ (2 * b - b) * ↑((2 * b).choose b) *
          Complex.exp (Complex.I * ↑(2 * (b : ℤ) - 2 * (b : ℤ)) * ↑θ) =
          (-1 : ℂ) ^ b * ↑((2 * b).choose b) := by
        have hsub : 2 * b - b = b := by omega
        rw [hsub]; simp
      have hright : ∑ k ∈ Finset.Icc (b + 1) (2 * b),
            (-1 : ℂ) ^ (2 * b - k) * ↑((2 * b).choose k) *
              Complex.exp (Complex.I * ↑(2 * (k : ℤ) - 2 * (b : ℤ)) * ↑θ) =
          ∑ i ∈ Finset.Icc 1 b,
            (-1 : ℂ) ^ b * (-1 : ℂ) ^ i * ↑((2 * b).choose (b + i)) *
              Complex.exp (Complex.I * (((2 * i : ℕ) : ℝ) * θ : ℂ)) := by
        refine Finset.sum_bij (fun k _ ↦ k - b) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
        · intro i hi
          refine ⟨b + i, ?_, by omega⟩
          simp only [Finset.mem_Icc] at hi ⊢; omega
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          have hki : b + (k - b) = k := by omega
          have hsign : (-1 : ℂ) ^ (2 * b - k) = (-1 : ℂ) ^ b * (-1 : ℂ) ^ (k - b) := by
            have hparity : (2 * b - k) + 2 * (k - b) = b + (k - b) := by omega
            have h2 : (-1 : ℂ) ^ (2 * (k - b)) = 1 := by rw [pow_mul]; norm_num
            calc (-1 : ℂ) ^ (2 * b - k)
                = (-1 : ℂ) ^ (2 * b - k) * (-1 : ℂ) ^ (2 * (k - b)) := by rw [h2, mul_one]
              _ = (-1 : ℂ) ^ ((2 * b - k) + 2 * (k - b)) := (pow_add _ _ _).symm
              _ = (-1 : ℂ) ^ (b + (k - b)) := by rw [hparity]
              _ = (-1 : ℂ) ^ b * (-1 : ℂ) ^ (k - b) := pow_add _ _ _
          rw [hki, hsign]
          congr 2
          have hcast : (2 * (k : ℤ) - 2 * (b : ℤ) : ℤ) = ((2 * (k - b) : ℕ) : ℤ) := by omega
          rw [hcast]; push_cast; ring
      have hleft : ∑ k ∈ Finset.range b,
            (-1 : ℂ) ^ (2 * b - k) * ↑((2 * b).choose k) *
              Complex.exp (Complex.I * ↑(2 * (k : ℤ) - 2 * (b : ℤ)) * ↑θ) =
          ∑ i ∈ Finset.Icc 1 b,
            (-1 : ℂ) ^ b * (-1 : ℂ) ^ i * ↑((2 * b).choose (b + i)) *
              Complex.exp (-(Complex.I * (((2 * i : ℕ) : ℝ) * θ : ℂ))) := by
        refine Finset.sum_bij (fun k _ ↦ b - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
        · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_range] at hk1 hk2; omega
        · intro i hi
          simp only [Finset.mem_Icc] at hi
          refine ⟨b - i, ?_, by omega⟩
          simp only [Finset.mem_range]; omega
        · intro k hk
          simp only [Finset.mem_range] at hk
          have hsymm : (2 * b).choose k = (2 * b).choose (b + (b - k)) := by
            rw [← Nat.choose_symm (show k ≤ 2 * b by omega)]
            congr 1; omega
          have hsign : (-1 : ℂ) ^ (2 * b - k) = (-1 : ℂ) ^ b * (-1 : ℂ) ^ (b - k) := by
            have heq : 2 * b - k = b + (b - k) := by omega
            rw [heq, pow_add]
          rw [hsymm, hsign]
          congr 2
          have hcast : (2 * (k : ℤ) - 2 * (b : ℤ) : ℤ) = -((2 * (b - k) : ℕ) : ℤ) := by omega
          rw [hcast]; push_cast; ring
      rw [hmid, hright, hleft]
      have hpair : (∑ i ∈ Finset.Icc 1 b,
            (-1 : ℂ) ^ b * (-1 : ℂ) ^ i * ↑((2 * b).choose (b + i)) *
              Complex.exp (-(Complex.I * (((2 * i : ℕ) : ℝ) * θ : ℂ)))) +
          (∑ i ∈ Finset.Icc 1 b,
            (-1 : ℂ) ^ b * (-1 : ℂ) ^ i * ↑((2 * b).choose (b + i)) *
              Complex.exp (Complex.I * (((2 * i : ℕ) : ℝ) * θ : ℂ))) =
          ∑ i ∈ Finset.Icc 1 b,
            (-1 : ℂ) ^ b * (2 * (-1 : ℂ) ^ i * ↑((2 * b).choose (b + i)) *
              ((Real.cos (((2 * i : ℕ) : ℝ) * θ) : ℝ) : ℂ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcos : ((Real.cos (((2 * i : ℕ) : ℝ) * θ) : ℝ) : ℂ) =
            (Complex.exp (Complex.I * (((2 * i : ℕ) : ℝ) * θ : ℂ)) +
              Complex.exp (-(Complex.I * (((2 * i : ℕ) : ℝ) * θ : ℂ)))) / 2 := by
          rw [Complex.ofReal_cos, Complex.cos]
          push_cast; ring_nf
        rw [hcos]; ring
      linear_combination hpair
    rw [hsplit]
    have hneg1_ne : (-1 : ℂ) ^ b ≠ 0 := pow_ne_zero b (by norm_num)
    have hzpow : (((2 : ℝ) ^ (-(2 * b : ℤ)) : ℝ) : ℂ) = ((2 : ℂ) ^ (2 * b))⁻¹ := by
      rw [two_zpow_neg_two_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [hzpow, ← Finset.mul_sum, ← mul_add, mul_div_mul_left _ _ hneg1_ne, div_eq_inv_mul]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.add_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.re_sum] at hre
  rw [hre, mul_add]

/-- Exact polynomial identity for the untruncated Chebyshev expansion (`eq:1/x_function` at
$d = b - 1$): for every $b \ge 1$ and $x \in \mathbb{R}$,
$x \cdot P_{b, b - 1}(x) = 1 - (1 - x^2)^b$. -/
theorem mul_eval_invChebyshevPoly_full {b : ℕ} (hb : 1 ≤ b) (x : ℝ) :
    x * (invChebyshevPoly b (b - 1)).eval x = 1 - (1 - x ^ 2) ^ b := by
  have honIcc : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      y * (invChebyshevPoly b (b - 1)).eval y = 1 - (1 - y ^ 2) ^ b := by
    intro y hy
    set θ := Real.arccos y
    have hycos : Real.cos θ = y := Real.cos_arccos hy.1 hy.2
    rw [← hycos, eval_invChebyshevPoly_cos]
    have hbm1 : b - 1 + 1 = b := by omega
    rw [hbm1]
    have hswap :
        Real.cos θ * ∑ j ∈ Finset.range b,
          invChebyshevCoeff b j * Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ) =
        (2 : ℝ) ^ (-(2 * b : ℤ)) * ∑ i ∈ Finset.Icc 1 b,
          (Nat.choose (2 * b) (b + i) : ℝ) *
            (2 * (2 * Real.cos θ *
              ∑ j ∈ Finset.range i, (-1 : ℝ) ^ j * Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ))) := by
      simp only [invChebyshevCoeff]
      rw [Finset.mul_sum, Finset.mul_sum]
      calc ∑ j ∈ Finset.range b,
              Real.cos θ * (4 * (-1 : ℝ) ^ j * (2 : ℝ) ^ (-(2 * b : ℤ)) *
                (∑ i ∈ Finset.Icc (j + 1) b, (Nat.choose (2 * b) (b + i) : ℝ)) *
                Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ))
          = ∑ j ∈ Finset.range b, ∑ i ∈ Finset.Icc (j + 1) b,
              (2 : ℝ) ^ (-(2 * b : ℤ)) * (Nat.choose (2 * b) (b + i) : ℝ) *
                (4 * Real.cos θ * (-1 : ℝ) ^ j * Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            calc Real.cos θ * (4 * (-1 : ℝ) ^ j * (2 : ℝ) ^ (-(2 * b : ℤ)) *
                    (∑ i ∈ Finset.Icc (j + 1) b, (Nat.choose (2 * b) (b + i) : ℝ)) *
                    Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ))
                = (4 * Real.cos θ * (-1 : ℝ) ^ j * (2 : ℝ) ^ (-(2 * b : ℤ)) *
                    Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ)) *
                    ∑ i ∈ Finset.Icc (j + 1) b, (Nat.choose (2 * b) (b + i) : ℝ) := by ring
              _ = ∑ i ∈ Finset.Icc (j + 1) b,
                    (2 : ℝ) ^ (-(2 * b : ℤ)) * (Nat.choose (2 * b) (b + i) : ℝ) *
                      (4 * Real.cos θ * (-1 : ℝ) ^ j *
                        Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i ∈ Finset.Icc 1 b, ∑ j ∈ Finset.range i,
              (2 : ℝ) ^ (-(2 * b : ℤ)) * (Nat.choose (2 * b) (b + i) : ℝ) *
                (4 * Real.cos θ * (-1 : ℝ) ^ j * Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ)) := by
            rw [Finset.sum_sigma', Finset.sum_sigma']
            refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
            · rintro ⟨j, i⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢; omega
            · rintro ⟨j1, i1⟩ _ ⟨j2, i2⟩ _ h
              cases h; rfl
            · rintro ⟨i, j⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
              refine ⟨⟨j, i⟩, ?_, rfl⟩
              simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; omega
            · rintro ⟨j, i⟩ _; rfl
        _ = ∑ i ∈ Finset.Icc 1 b,
              (2 : ℝ) ^ (-(2 * b : ℤ)) * ((Nat.choose (2 * b) (b + i) : ℝ) *
                (2 * (2 * Real.cos θ * ∑ j ∈ Finset.range i,
                  (-1 : ℝ) ^ j * Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ)))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hswap]
    have htele :
        (2 : ℝ) ^ (-(2 * b : ℤ)) * ∑ i ∈ Finset.Icc 1 b,
          (Nat.choose (2 * b) (b + i) : ℝ) *
            (2 * (2 * Real.cos θ *
              ∑ j ∈ Finset.range i, (-1 : ℝ) ^ j * Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ))) =
        (2 : ℝ) ^ (-(2 * b : ℤ)) *
          (2 * ∑ i ∈ Finset.Icc 1 b, (Nat.choose (2 * b) (b + i) : ℝ)) -
        (2 : ℝ) ^ (-(2 * b : ℤ)) *
          ∑ i ∈ Finset.Icc 1 b,
            2 * (-1 : ℝ) ^ i * (Nat.choose (2 * b) (b + i) : ℝ) *
              Real.cos (((2 * i : ℕ) : ℝ) * θ) := by
      have hinner : ∀ i ∈ Finset.Icc 1 b,
          (Nat.choose (2 * b) (b + i) : ℝ) *
            (2 * (2 * Real.cos θ *
              ∑ j ∈ Finset.range i, (-1 : ℝ) ^ j * Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ))) =
          2 * (Nat.choose (2 * b) (b + i) : ℝ) -
            2 * (-1 : ℝ) ^ i * (Nat.choose (2 * b) (b + i) : ℝ) *
              Real.cos (((2 * i : ℕ) : ℝ) * θ) := by
        intro i _
        rw [two_cos_mul_alt_sum_cos_odd]; ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
    rw [htele]
    have hcentral := central_choose_add_two_mul_tail b
    have hfourier := one_sub_cos_sq_pow_eq_fourier b θ
    have hpow_cancel : (2 : ℝ) ^ (-(2 * b : ℤ)) * (2 : ℝ) ^ (2 * b) = 1 := by
      rw [two_zpow_neg_two_mul, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
    have hsum1 : (2 : ℝ) ^ (-(2 * b : ℤ)) *
        (2 * ∑ i ∈ Finset.Icc 1 b, (Nat.choose (2 * b) (b + i) : ℝ)) =
        1 - (2 : ℝ) ^ (-(2 * b : ℤ)) * (Nat.choose (2 * b) b : ℝ) := by
      have h1 : 2 * ∑ i ∈ Finset.Icc 1 b, (Nat.choose (2 * b) (b + i) : ℝ) =
          (2 : ℝ) ^ (2 * b) - (Nat.choose (2 * b) b : ℝ) := by linarith
      rw [h1, mul_sub, hpow_cancel]
    linarith [hsum1, hfourier]
  -- Lift from `[-1, 1]` to all `x : ℝ` because both sides are polynomials.
  set Q : ℝ[X] := X * invChebyshevPoly b (b - 1) - (1 - (1 - X ^ 2) ^ b)
  suffices hQ : Q = 0 by
    have hev := congrArg (Polynomial.eval x) hQ
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_zero, sub_eq_zero] at hev
    exact hev
  by_contra hne
  have hsub : Set.Icc (-1 : ℝ) 1 ⊆ (Q.roots.toFinset : Set ℝ) := by
    intro y hy
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
      Polynomial.IsRoot.def, Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_pow, sub_eq_zero]
    exact honIcc y hy
  exact (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1))
    ((Q.roots.toFinset.finite_toSet).subset hsub)

/-- For every $b \ge 1$ and $x \ne 0$, the untruncated Chebyshev expansion equals `invTargetFn b x`
exactly. -/
theorem eval_invChebyshevPoly_full_eq_invTargetFn {b : ℕ} (hb : 1 ≤ b) {x : ℝ} (hx : x ≠ 0) :
    (invChebyshevPoly b (b - 1)).eval x = invTargetFn b x := by
  have h := mul_eval_invChebyshevPoly_full hb x
  rw [invTargetFn, eq_div_iff hx, mul_comm]
  exact h

/-! ### Chernoff Binomial Tail Bound & Truncation Error -/

/-- Elementary sub-Gaussian inequality $\cosh t \le e^{t^2 / 2}$ for all $t \in \mathbb{R}$. -/
private theorem real_cosh_le_exp_sq_div_two (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  suffices hnonneg : ∀ s : ℝ, 0 ≤ s → Real.cosh s ≤ Real.exp (s ^ 2 / 2) by
    rcases le_total 0 t with ht | ht
    · exact hnonneg t ht
    · have := hnonneg (-t) (neg_nonneg.mpr ht)
      simpa [Real.cosh_neg] using this
  intro s hs
  have hcosh_pos : ∀ u : ℝ, 0 < Real.cosh u := Real.cosh_pos
  have hg_mono : MonotoneOn (fun u : ℝ ↦ u - Real.sinh u / Real.cosh u) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.sub (Real.continuous_sinh.div Real.continuous_cosh
        fun u ↦ (hcosh_pos u).ne')).continuousOn
    · intro u _
      exact ((hasDerivAt_id u).sub
        ((Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u)
          (hcosh_pos u).ne')).differentiableAt.differentiableWithinAt
    · intro u _
      have hd : HasDerivAt (fun x : ℝ ↦ x - Real.sinh x / Real.cosh x)
          (1 - (Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u) / Real.cosh u ^ 2) u :=
        (hasDerivAt_id u).sub
          ((Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (hcosh_pos u).ne')
      rw [hd.deriv]
      have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
      have hnum : Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u = 1 := by
        nlinarith [hcs]
      rw [hnum]
      have hge1 : 1 ≤ Real.cosh u ^ 2 := by nlinarith [hcs, sq_nonneg (Real.sinh u)]
      have hdiv_le : 1 / Real.cosh u ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos (hcosh_pos u))).mpr hge1
      linarith
  have hg_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - Real.sinh u / Real.cosh u := by
    intro u hu
    have h0 := hg_mono (le_refl 0 : (0 : ℝ) ∈ Set.Ici 0) hu hu
    simpa [Real.sinh_zero, Real.cosh_zero] using h0
  have hf_mono : MonotoneOn (fun u : ℝ ↦ u ^ 2 / 2 - Real.log (Real.cosh u)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_pow 2).div_const 2).sub
        (Real.continuous_cosh.log fun u ↦ (hcosh_pos u).ne')).continuousOn
    · intro u _
      have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := by
        have h := ((hasDerivAt_pow 2 u).div_const 2)
        convert h using 1; ring
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (Real.cosh x))
          (Real.sinh u / Real.cosh u) u :=
        (Real.hasDerivAt_cosh u).log (hcosh_pos u).ne'
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro u hu
      have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := by
        have h := ((hasDerivAt_pow 2 u).div_const 2)
        convert h using 1; ring
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (Real.cosh x))
          (Real.sinh u / Real.cosh u) u :=
        (Real.hasDerivAt_cosh u).log (hcosh_pos u).ne'
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - Real.log (Real.cosh x))
          (u - Real.sinh u / Real.cosh u) u := hd1.sub hd2
      rw [hd.deriv]
      have hu_pos : 0 < u := by simpa [interior_Ici] using hu
      exact hg_nonneg u hu_pos.le
  have hf_nonneg : 0 ≤ s ^ 2 / 2 - Real.log (Real.cosh s) := by
    have h0 := hf_mono (le_refl 0 : (0 : ℝ) ∈ Set.Ici 0) hs hs
    simpa [Real.cosh_zero, Real.log_one] using h0
  have hlog_le : Real.log (Real.cosh s) ≤ s ^ 2 / 2 := by linarith
  calc Real.cosh s = Real.exp (Real.log (Real.cosh s)) := (Real.exp_log (hcosh_pos s)).symm
    _ ≤ Real.exp (s ^ 2 / 2) := Real.exp_le_exp.mpr hlog_le

/-- Chernoff–Hoeffding tail bound for the symmetric binomial distribution $\mathrm{Bin}(2b, 1/2)$:
for all $b \ge 1$ and $m \in \mathbb{N}$,
$2^{-2b} \sum_{i = m}^{b} \binom{2b}{b + i} \le \exp(-m^2 / b)$. -/
theorem binomial_tail_le_exp {b : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    (2 : ℝ) ^ (-(2 * b : ℤ)) * ∑ i ∈ Finset.Icc m b, (Nat.choose (2 * b) (b + i) : ℝ) ≤
      Real.exp (-((m : ℝ) ^ 2 / (b : ℝ))) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  let t : ℝ := 2 * (m : ℝ) / (b : ℝ)
  have ht_nonneg : 0 ≤ t := by positivity
  have hmgf : ∑ k ∈ Finset.range (2 * b + 1),
      (Nat.choose (2 * b) k : ℝ) * Real.exp (t * ((k : ℝ) - (b : ℝ))) ≤
      (2 : ℝ) ^ (2 * b) * Real.exp ((b : ℝ) * t ^ 2 / 4) := by
    have hbinom : ∑ k ∈ Finset.range (2 * b + 1),
        (Nat.choose (2 * b) k : ℝ) * Real.exp (t * ((k : ℝ) - (b : ℝ))) =
        (2 * Real.cosh (t / 2)) ^ (2 * b) := by
      have h1 : (2 * Real.cosh (t / 2)) ^ (2 * b) =
          (Real.exp (t / 2) + Real.exp (-(t / 2))) ^ (2 * b) := by
        rw [Real.cosh_eq]; congr 1; ring
      rw [h1, add_pow]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ 2 * b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      rw [mul_comm _ ((Nat.choose (2 * b) k : ℝ))]
      congr 2
      rw [Nat.cast_sub hkle]; push_cast; ring
    rw [hbinom, mul_pow]
    gcongr
    calc Real.cosh (t / 2) ^ (2 * b)
        ≤ (Real.exp ((t / 2) ^ 2 / 2)) ^ (2 * b) :=
          pow_le_pow_left₀ (Real.cosh_pos _).le (real_cosh_le_exp_sq_div_two (t / 2)) (2 * b)
      _ = Real.exp (((2 * b : ℕ) : ℝ) * ((t / 2) ^ 2 / 2)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((b : ℝ) * t ^ 2 / 4) := by congr 1; push_cast; ring
  have htail_le : Real.exp (t * (m : ℝ)) *
      ∑ i ∈ Finset.Icc m b, (Nat.choose (2 * b) (b + i) : ℝ) ≤
      ∑ k ∈ Finset.range (2 * b + 1),
        (Nat.choose (2 * b) k : ℝ) * Real.exp (t * ((k : ℝ) - (b : ℝ))) := by
    calc Real.exp (t * (m : ℝ)) * ∑ i ∈ Finset.Icc m b, (Nat.choose (2 * b) (b + i) : ℝ)
        = ∑ i ∈ Finset.Icc m b, (Nat.choose (2 * b) (b + i) : ℝ) * Real.exp (t * (m : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ ≤ ∑ i ∈ Finset.Icc m b, (Nat.choose (2 * b) (b + i) : ℝ) * Real.exp (t * (i : ℝ)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hmi : (m : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hi).1
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmi ht_nonneg)) (Nat.cast_nonneg _)
      _ = ∑ k ∈ Finset.Icc (b + m) (2 * b),
            (Nat.choose (2 * b) k : ℝ) * Real.exp (t * ((k : ℝ) - (b : ℝ))) := by
          refine Finset.sum_bij (fun i _ ↦ b + i) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
          · intro i1 _ i2 _ h; omega
          · intro k hk
            simp only [Finset.mem_Icc] at hk
            refine ⟨k - b, ?_, by omega⟩
            simp only [Finset.mem_Icc]; omega
          · intro i _; push_cast; ring_nf
      _ ≤ ∑ k ∈ Finset.range (2 * b + 1),
            (Nat.choose (2 * b) k : ℝ) * Real.exp (t * ((k : ℝ) - (b : ℝ))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ by positivity)
          intro k hk
          simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  have hcombined : Real.exp (t * (m : ℝ)) *
      ∑ i ∈ Finset.Icc m b, (Nat.choose (2 * b) (b + i) : ℝ) ≤
      (2 : ℝ) ^ (2 * b) * Real.exp ((b : ℝ) * t ^ 2 / 4) := htail_le.trans hmgf
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * b) := by positivity
  have hexp_pos : 0 < Real.exp (t * (m : ℝ)) := Real.exp_pos _
  have hdiv : (2 : ℝ) ^ (-(2 * b : ℤ)) *
      ∑ i ∈ Finset.Icc m b, (Nat.choose (2 * b) (b + i) : ℝ) ≤
      Real.exp ((b : ℝ) * t ^ 2 / 4) / Real.exp (t * (m : ℝ)) := by
    rw [two_zpow_neg_two_mul, inv_mul_eq_div, div_le_div_iff₀ h2pos hexp_pos]
    linarith [hcombined]
  calc (2 : ℝ) ^ (-(2 * b : ℤ)) * ∑ i ∈ Finset.Icc m b, (Nat.choose (2 * b) (b + i) : ℝ)
      ≤ Real.exp ((b : ℝ) * t ^ 2 / 4) / Real.exp (t * (m : ℝ)) := hdiv
    _ = Real.exp ((b : ℝ) * t ^ 2 / 4 - t * (m : ℝ)) := (Real.exp_sub _ _).symm
    _ = Real.exp (-((m : ℝ) ^ 2 / (b : ℝ))) := by
        congr 1
        simp only [t]
        field_simp [hb_pos.ne']
        ring

/-- Bound on each Chebyshev coefficient `invChebyshevCoeff b j`:
$|c_{b, j}| \le 4 \exp(-(j + 1)^2 / b)$. -/
theorem abs_invChebyshevCoeff_le {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    |invChebyshevCoeff b j| ≤ 4 * Real.exp (-(((j + 1 : ℕ) : ℝ) ^ 2 / (b : ℝ))) := by
  have htail_nonneg : 0 ≤ (2 : ℝ) ^ (-(2 * b : ℤ)) *
      ∑ i ∈ Finset.Icc (j + 1) b, (Nat.choose (2 * b) (b + i) : ℝ) := by
    have hsum : 0 ≤ ∑ i ∈ Finset.Icc (j + 1) b, (Nat.choose (2 * b) (b + i) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * b : ℤ)) := by positivity
    exact mul_nonneg h2 hsum
  have habs : |invChebyshevCoeff b j| =
      4 * ((2 : ℝ) ^ (-(2 * b : ℤ)) *
        ∑ i ∈ Finset.Icc (j + 1) b, (Nat.choose (2 * b) (b + i) : ℝ)) := by
    unfold invChebyshevCoeff
    calc |4 * (-1 : ℝ) ^ j * (2 : ℝ) ^ (-(2 * b : ℤ)) *
            ∑ i ∈ Finset.Icc (j + 1) b, (Nat.choose (2 * b) (b + i) : ℝ)|
        = |(-1 : ℝ) ^ j * (4 * ((2 : ℝ) ^ (-(2 * b : ℤ)) *
            ∑ i ∈ Finset.Icc (j + 1) b, (Nat.choose (2 * b) (b + i) : ℝ)))| := by
          congr 1; ring
      _ = |(-1 : ℝ) ^ j| * |4 * ((2 : ℝ) ^ (-(2 * b : ℤ)) *
            ∑ i ∈ Finset.Icc (j + 1) b, (Nat.choose (2 * b) (b + i) : ℝ))| := abs_mul _ _
      _ = 4 * ((2 : ℝ) ^ (-(2 * b : ℤ)) *
            ∑ i ∈ Finset.Icc (j + 1) b, (Nat.choose (2 * b) (b + i) : ℝ)) := by
          rw [abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (mul_nonneg (by norm_num) htail_nonneg)]
  rw [habs]
  exact mul_le_mul_of_nonneg_left (binomial_tail_le_exp hb (j + 1)) (by norm_num)

/-- Truncation error bound for `invChebyshevPoly b d` relative to the full polynomial
`invChebyshevPoly b (b - 1)` on $[-1, 1]$: for $b \ge 1$, $\epsilon > 0$, and
$\sqrt{b \log(4b/\epsilon)} \le d$,
$|P_{b, d}(x) - P_{b, b - 1}(x)| \le \epsilon$ for all $x \in [-1, 1]$. -/
theorem invChebyshevPoly_truncation_error {b d : ℕ} {ε : ℝ} (hb : 1 ≤ b) (hε : 0 < ε)
    (hd : Real.sqrt ((b : ℝ) * Real.log (4 * (b : ℝ) / ε)) ≤ (d : ℝ))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(invChebyshevPoly b d).eval x - (invChebyshevPoly b (b - 1)).eval x| ≤ ε := by
  by_cases hdb : b - 1 ≤ d
  · have heq : invChebyshevPoly b d = invChebyshevPoly b (b - 1) := by
      unfold invChebyshevPoly
      have hsub : Finset.range (b - 1 + 1) ⊆ Finset.range (d + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      intro j hj hnot
      simp only [Finset.mem_range] at hj hnot
      have hbj : b ≤ j := by omega
      simp [invChebyshevCoeff_eq_zero_of_le hbj]
    rw [heq, sub_self, abs_zero]
    exact hε.le
  · push Not at hdb
    have hdiff : (invChebyshevPoly b (b - 1)).eval x - (invChebyshevPoly b d).eval x =
        ∑ j ∈ Finset.Ico (d + 1) b,
          invChebyshevCoeff b j * (Polynomial.Chebyshev.T ℝ (2 * j + 1 : ℤ)).eval x := by
      unfold invChebyshevPoly
      rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
      have hbm1 : b - 1 + 1 = b := by omega
      rw [hbm1]
      have hsplit : Finset.range b = Finset.range (d + 1) ∪ Finset.Ico (d + 1) b := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (d + 1)) (Finset.Ico (d + 1) b) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
      rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C]
    rw [abs_sub_comm, hdiff]
    have hT_le : ∀ j : ℕ, |(Polynomial.Chebyshev.T ℝ (2 * j + 1 : ℤ)).eval x| ≤ 1 := by
      intro j
      have hcos := Polynomial.Chebyshev.T_real_cos (Real.arccos x) (2 * j + 1 : ℤ)
      rw [Real.cos_arccos hx.1 hx.2] at hcos
      rw [hcos]
      exact Real.abs_cos_le_one _
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd2 : (b : ℝ) * Real.log (4 * (b : ℝ) / ε) ≤ (d : ℝ) ^ 2 := by
      rcases le_or_gt ((b : ℝ) * Real.log (4 * (b : ℝ) / ε)) 0 with hle | hpos
      · exact hle.trans (sq_nonneg _)
      · calc (b : ℝ) * Real.log (4 * (b : ℝ) / ε)
            = (Real.sqrt ((b : ℝ) * Real.log (4 * (b : ℝ) / ε))) ^ 2 :=
              (Real.sq_sqrt hpos.le).symm
          _ ≤ (d : ℝ) ^ 2 := by
              nlinarith [Real.sqrt_nonneg ((b : ℝ) * Real.log (4 * (b : ℝ) / ε))]
    have hexp_d : Real.exp (-((d : ℝ) ^ 2 / (b : ℝ))) ≤ ε / (4 * (b : ℝ)) := by
      have hdiv : Real.log (4 * (b : ℝ) / ε) ≤ (d : ℝ) ^ 2 / (b : ℝ) :=
        (le_div_iff₀' hb_pos).mpr hd2
      calc Real.exp (-((d : ℝ) ^ 2 / (b : ℝ)))
          ≤ Real.exp (-Real.log (4 * (b : ℝ) / ε)) := Real.exp_le_exp.mpr (by linarith)
        _ = ε / (4 * (b : ℝ)) := by
            rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hε), inv_div]
    calc |∑ j ∈ Finset.Ico (d + 1) b,
            invChebyshevCoeff b j * (Polynomial.Chebyshev.T ℝ (2 * j + 1 : ℤ)).eval x|
        ≤ ∑ j ∈ Finset.Ico (d + 1) b,
            |invChebyshevCoeff b j * (Polynomial.Chebyshev.T ℝ (2 * j + 1 : ℤ)).eval x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico (d + 1) b, 4 * Real.exp (-((d : ℝ) ^ 2 / (b : ℝ))) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [abs_mul]
          calc |invChebyshevCoeff b j| * |(Polynomial.Chebyshev.T ℝ (2 * j + 1 : ℤ)).eval x|
              ≤ |invChebyshevCoeff b j| * 1 :=
                mul_le_mul_of_nonneg_left (hT_le j) (abs_nonneg _)
            _ = |invChebyshevCoeff b j| := mul_one _
            _ ≤ 4 * Real.exp (-(((j + 1 : ℕ) : ℝ) ^ 2 / (b : ℝ))) :=
                abs_invChebyshevCoeff_le hb j
            _ ≤ 4 * Real.exp (-((d : ℝ) ^ 2 / (b : ℝ))) := by
                have hdj : (d : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
                  have := (Finset.mem_Ico.mp hj).1
                  exact_mod_cast (show d ≤ j + 1 by omega)
                have hsq : (d : ℝ) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
                gcongr
      _ = ((Finset.Ico (d + 1) b).card : ℝ) * (4 * Real.exp (-((d : ℝ) ^ 2 / (b : ℝ)))) := by
          simp
      _ ≤ (b : ℝ) * (4 * (ε / (4 * (b : ℝ)))) := by
          have hcard : ((Finset.Ico (d + 1) b).card : ℝ) ≤ (b : ℝ) := by
            rw [Nat.card_Ico]; exact_mod_cast (show b - (d + 1) ≤ b by omega)
          have h1 : 4 * Real.exp (-((d : ℝ) ^ 2 / (b : ℝ))) ≤ 4 * (ε / (4 * (b : ℝ))) := by
            gcongr
          exact mul_le_mul hcard h1 (by positivity) hb_pos.le
      _ = ε := by field_simp [hb_pos.ne']

/-- Main Appendix B approximation theorem (`eq:1/x_function`):
for $\kappa \ge 1$, $\epsilon > 0$, $b \ge 1$ with $b \ge \kappa^2 \log(\kappa/\epsilon)$, and
$d \ge \sqrt{b \log(4b/\epsilon)}$, `invChebyshevPoly b d` is a $2\epsilon$-approximation to
$1/x$ over $[-1, 1] \setminus (-1/\kappa, 1/\kappa)$. -/
theorem invChebyshevPoly_approx_inv {κ ε : ℝ} {b d : ℕ}
    (hκ : 1 ≤ κ) (hε : 0 < ε) (hb1 : 1 ≤ b)
    (hb : κ ^ 2 * Real.log (κ / ε) ≤ (b : ℝ))
    (hd : Real.sqrt ((b : ℝ) * Real.log (4 * (b : ℝ) / ε)) ≤ (d : ℝ))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hxκ : 1 / κ ≤ |x|) :
    |(invChebyshevPoly b d).eval x - 1 / x| ≤ 2 * ε := by
  have hx_ne : x ≠ 0 := abs_pos.mp (lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hxκ)
  have h1 := invChebyshevPoly_truncation_error hb1 hε hd hx
  rw [eval_invChebyshevPoly_full_eq_invTargetFn hb1 hx_ne] at h1
  have h2 := invTargetFn_approx_inv hκ hε hb hx hxκ
  calc |(invChebyshevPoly b d).eval x - 1 / x|
      = |((invChebyshevPoly b d).eval x - invTargetFn b x) + (invTargetFn b x - 1 / x)| := by
        ring_nf
    _ ≤ |(invChebyshevPoly b d).eval x - invTargetFn b x| + |invTargetFn b x - 1 / x| :=
        abs_add_le _ _
    _ ≤ ε + ε := add_le_add h1 h2
    _ = 2 * ε := by ring

/-! ### Explicit $O(\kappa \log(\kappa / \epsilon))$ Degree Bound & QSP Rescaling (`eq:beta`) -/

/-- Canonical parameter choice $b(\epsilon, \kappa) = \max(1, \lceil \kappa^2 \log(\kappa/\epsilon)
\rceil)$ matching Appendix B. -/
noncomputable def invParamB (κ ε : ℝ) : ℕ :=
  max 1 ⌈κ ^ 2 * Real.log (κ / ε)⌉₊

/-- Canonical summation cutoff $d(\epsilon, \kappa) = \lceil \sqrt{b \log(4b/\epsilon)} \rceil$
matching Appendix B (`main.tex:468`). -/
noncomputable def invParamD (κ ε : ℝ) : ℕ :=
  ⌈Real.sqrt ((invParamB κ ε : ℝ) * Real.log (4 * (invParamB κ ε : ℝ) / ε))⌉₊

/-- `invParamB κ ε` is at least `1`. -/
theorem one_le_invParamB (κ ε : ℝ) : 1 ≤ invParamB κ ε :=
  le_max_left _ _

/-- `invParamB κ ε` upper-bounds $\kappa^2 \log(\kappa/\epsilon)$. -/
theorem le_invParamB (κ ε : ℝ) : κ ^ 2 * Real.log (κ / ε) ≤ (invParamB κ ε : ℝ) :=
  le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))

/-- `invParamD κ ε` upper-bounds $\sqrt{b \log(4b/\epsilon)}$. -/
theorem le_invParamD (κ ε : ℝ) :
    Real.sqrt ((invParamB κ ε : ℝ) * Real.log (4 * (invParamB κ ε : ℝ) / ε)) ≤
      (invParamD κ ε : ℝ) :=
  Nat.le_ceil _

/-- Explicit $O(\kappa \log(\kappa / \epsilon))$ upper bound on `invParamD κ ε` for
$\kappa \ge 1$ and $0 < \epsilon \le 1/2$. -/
theorem invParamD_le_const_mul_kappa_log {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) (hε_le : ε ≤ 1 / 2) :
    (invParamD κ ε : ℝ) ≤ 7 * (κ * Real.log (κ / ε)) := by
  have hκ_pos : 0 < κ := by linarith
  have hratio : 2 ≤ κ / ε := by
    rw [le_div_iff₀ hε]; linarith
  have hlog2 : Real.log 2 ≤ Real.log (κ / ε) := Real.log_le_log (by norm_num) hratio
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (κ / ε) := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have := Real.log_le_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at this
    linarith
  have hκlog_ge : (1 / 2 : ℝ) ≤ κ * Real.log (κ / ε) := by nlinarith
  have hκ2log_ge : (1 / 2 : ℝ) ≤ κ ^ 2 * Real.log (κ / ε) := by nlinarith
  have hb_le : (invParamB κ ε : ℝ) ≤ 3 * (κ ^ 2 * Real.log (κ / ε)) := by
    unfold invParamB
    rcases le_total 1 ⌈κ ^ 2 * Real.log (κ / ε)⌉₊ with h | h
    · rw [max_eq_right h]
      have hceil : (⌈κ ^ 2 * Real.log (κ / ε)⌉₊ : ℝ) < κ ^ 2 * Real.log (κ / ε) + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      linarith
    · rw [max_eq_left h]
      push_cast; linarith
  have hb_pos : (0 : ℝ) < (invParamB κ ε : ℝ) := by
    have : 1 ≤ invParamB κ ε := le_max_left _ _
    exact_mod_cast (show 0 < invParamB κ ε by omega)
  have hlog_le_self : Real.log (κ / ε) ≤ κ / ε := by
    have := Real.log_le_sub_one_of_pos (div_pos hκ_pos hε)
    linarith
  have h4b_le : 4 * (invParamB κ ε : ℝ) / ε ≤ 12 * (κ / ε) ^ 3 := by
    have h1 : 4 * (invParamB κ ε : ℝ) / ε ≤ 12 * (κ ^ 2 * Real.log (κ / ε)) / ε :=
      div_le_div_of_nonneg_right (by linarith) hε.le
    have h2 : 12 * (κ ^ 2 * Real.log (κ / ε)) / ε ≤ 12 * (κ ^ 2 * (κ / ε)) / ε := by
      gcongr
    have h3 : 12 * (κ ^ 2 * (κ / ε)) / ε ≤ 12 * (κ / ε) ^ 3 := by
      have h1_le_invε : 1 ≤ 1 / ε := (one_le_div hε).mpr (by linarith)
      calc 12 * (κ ^ 2 * (κ / ε)) / ε
          = 12 * ((κ / ε) ^ 2 * κ) := by field_simp [hε.ne']
        _ ≤ 12 * ((κ / ε) ^ 2 * (κ * (1 / ε))) := by
            have : κ ≤ κ * (1 / ε) := le_mul_of_one_le_right hκ_pos.le h1_le_invε
            gcongr
        _ = 12 * (κ / ε) ^ 3 := by ring
    exact h1.trans (h2.trans h3)
  have hlog4b_le : Real.log (4 * (invParamB κ ε : ℝ) / ε) ≤ 7 * Real.log (κ / ε) := by
    have h1 : Real.log (4 * (invParamB κ ε : ℝ) / ε) ≤ Real.log (12 * (κ / ε) ^ 3) :=
      Real.log_le_log (div_pos (by positivity) hε) h4b_le
    have h12 : Real.log 12 ≤ 4 * Real.log 2 := by
      have hlt : (12 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 12) hlt
      rwa [Real.log_pow] at this
    rw [Real.log_mul (by norm_num) (pow_ne_zero 3 (div_pos hκ_pos hε).ne'), Real.log_pow] at h1
    push_cast at h1 ⊢
    linarith
  have hprod_le : (invParamB κ ε : ℝ) * Real.log (4 * (invParamB κ ε : ℝ) / ε) ≤
      (5 * (κ * Real.log (κ / ε))) ^ 2 := by
    have hlog_nonneg : 0 ≤ Real.log (κ / ε) := by linarith
    have hlog4b_pos : Real.log (4 * (invParamB κ ε : ℝ) / ε) ≤ 7 * Real.log (κ / ε) := hlog4b_le
    calc (invParamB κ ε : ℝ) * Real.log (4 * (invParamB κ ε : ℝ) / ε)
        ≤ (3 * (κ ^ 2 * Real.log (κ / ε))) * (7 * Real.log (κ / ε)) := by
          rcases le_or_gt (Real.log (4 * (invParamB κ ε : ℝ) / ε)) 0 with hneg | hpos
          · exact (mul_nonpos_of_nonneg_of_nonpos hb_pos.le hneg).trans (by positivity)
          · exact mul_le_mul hb_le hlog4b_pos hpos.le (by positivity)
      _ = 21 * (κ * Real.log (κ / ε)) ^ 2 := by ring
      _ ≤ (5 * (κ * Real.log (κ / ε))) ^ 2 := by nlinarith [sq_nonneg (κ * Real.log (κ / ε))]
  have hsqrt_le : Real.sqrt ((invParamB κ ε : ℝ) * Real.log (4 * (invParamB κ ε : ℝ) / ε)) ≤
      5 * (κ * Real.log (κ / ε)) := by
    calc Real.sqrt ((invParamB κ ε : ℝ) * Real.log (4 * (invParamB κ ε : ℝ) / ε))
        ≤ Real.sqrt ((5 * (κ * Real.log (κ / ε))) ^ 2) := Real.sqrt_le_sqrt hprod_le
      _ = 5 * (κ * Real.log (κ / ε)) := Real.sqrt_sq (by linarith)
  have hd_ceil : (invParamD κ ε : ℝ) <
      Real.sqrt ((invParamB κ ε : ℝ) * Real.log (4 * (invParamB κ ε : ℝ) / ε)) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  linarith

/-- Explicit L1-based supremum bound on `invChebyshevPoly b d` over $[-1, 1]$. -/
noncomputable def invPolyL1Bound (b d : ℕ) : ℝ :=
  max 1 (∑ j ∈ Finset.range (d + 1), |invChebyshevCoeff b j|)

/-- Positive normalization factor $\beta = (\mathrm{invPolyL1Bound}\; b\; d)^{-1} \in (0, 1]$
(`eq:beta`) ensuring $|\beta P_{b, d}(x)| \le 1$ for all $x \in [-1, 1]$. -/
noncomputable def invPolyScale (b d : ℕ) : ℝ :=
  (invPolyL1Bound b d)⁻¹

/-- `invPolyScale b d` is strictly positive and at most `1`. -/
theorem invPolyScale_pos (b d : ℕ) : 0 < invPolyScale b d := by
  unfold invPolyScale invPolyL1Bound
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

/-- `invPolyScale b d ≤ 1`. -/
theorem invPolyScale_le_one (b d : ℕ) : invPolyScale b d ≤ 1 := by
  unfold invPolyScale invPolyL1Bound
  exact inv_le_one_of_one_le₀ (le_max_left _ _)

/-- Explicit lower bound `1 / (4 * (d + 1)) ≤ invPolyScale b d` for all $b \ge 1$. -/
theorem invPolyScale_ge {b : ℕ} (hb : 1 ≤ b) (d : ℕ) :
    1 / (4 * ((d + 1 : ℕ) : ℝ)) ≤ invPolyScale b d := by
  unfold invPolyScale invPolyL1Bound
  have hsum : ∑ j ∈ Finset.range (d + 1), |invChebyshevCoeff b j| ≤ 4 * ((d + 1 : ℕ) : ℝ) := by
    calc ∑ j ∈ Finset.range (d + 1), |invChebyshevCoeff b j|
        ≤ ∑ _j ∈ Finset.range (d + 1), (4 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 := abs_invChebyshevCoeff_le hb j
          have h2 : Real.exp (-(((j + 1 : ℕ) : ℝ) ^ 2 / (b : ℝ))) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 / (b : ℝ) := by positivity
            linarith
          linarith
      _ = 4 * ((d + 1 : ℕ) : ℝ) := by simp [mul_comm]
  have hmax : max 1 (∑ j ∈ Finset.range (d + 1), |invChebyshevCoeff b j|) ≤
      4 * ((d + 1 : ℕ) : ℝ) := by
    refine max_le ?_ hsum
    have : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
    linarith
  rw [one_div]
  exact inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax

/-- Boundedness of the rescaled inverse polynomial `C (invPolyScale b d) * invChebyshevPoly b d`
on $[-1, 1]$. -/
theorem abs_eval_rescaled_invChebyshevPoly_le_one (b d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(C (invPolyScale b d) * invChebyshevPoly b d).eval x| ≤ 1 := by
  have hpos : 0 < invPolyL1Bound b d := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hpoly : |(invChebyshevPoly b d).eval x| ≤ invPolyL1Bound b d := by
    unfold invChebyshevPoly invPolyL1Bound
    rw [Polynomial.eval_finsetSum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) (le_max_right _ _)
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
    have hcos := Polynomial.Chebyshev.T_real_cos (Real.arccos x) (2 * j + 1 : ℤ)
    rw [Real.cos_arccos hx.1 hx.2] at hcos
    rw [hcos]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos (invPolyScale_pos b d)]
  unfold invPolyScale
  rw [inv_mul_le_iff₀ hpos, mul_one]
  exact hpoly

/-- Full QSP realization of the rescaled inverse polynomial $\mathrm{Poly}(x) = \beta P_{b, d}(x)$
(`eq:beta`): for any $\beta > 0$ bounding $|\beta P_{b, d}(x)| \le 1$ on $[-1, 1]$, there exist
both $W_X$-convention phases $\vec{\phi'}$ (`theorem_qsp`) and reflection-convention phases
$\vec{\phi}$ (`exists_qspReflection_realPart_eq`) realizing $\beta P_{b, d}$, with
$|\beta^{-1} (\beta P_{b, d}(x)) - 1/x| \le 2\epsilon$ on $[-1, 1] \setminus (-1/\kappa, 1/\kappa)$.
-/
theorem exists_qsp_inverse_poly {κ ε β : ℝ} {b d : ℕ}
    (hκ : 1 ≤ κ) (hε : 0 < ε) (hb1 : 1 ≤ b)
    (hb : κ ^ 2 * Real.log (κ / ε) ≤ (b : ℝ))
    (hd : Real.sqrt ((b : ℝ) * Real.log (4 * (b : ℝ) / ε)) ≤ (d : ℝ))
    (hβ : 0 < β) (hbdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |β * (invChebyshevPoly b d).eval x| ≤ 1) :
    let Poly : ℝ[X] := C β * invChebyshevPoly b d
    (∃ φ' : Fin (2 * d + 2) → ℝ, ∀ a ∈ Set.Icc (-1 : ℝ) 1,
        ((Poly.eval a : ℝ) : ℂ) = plusExpect (qspWX φ' a)) ∧
    (∃ φ : Fin (2 * d + 2) → ℝ, ∀ a ∈ Set.Icc (-1 : ℝ) 1,
        ((Poly.eval a : ℝ) : ℂ) =
          (1 / 2 : ℂ) * (qspReflection φ a 0 0 + qspReflection (-φ) a 0 0)) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, 1 / κ ≤ |x| →
        |Poly.eval x - β * (1 / x)| ≤ 2 * β * ε ∧
        |β⁻¹ * Poly.eval x - 1 / x| ≤ 2 * ε) := by
  intro Poly
  have hdeg : Poly.natDegree ≤ 2 * d + 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_invChebyshevPoly_le b d)
  have hpar : HasParity (2 * d + 1) Poly :=
    hasParity_C_mul _ (hasParity_invChebyshevPoly b d)
  have hPoly_bdd : ∀ a ∈ Set.Icc (-1 : ℝ) 1, |Poly.eval a| ≤ 1 := by
    intro a ha
    simpa [Poly] using hbdd a ha
  refine ⟨(theorem_qsp (2 * d + 1) Poly).mpr ⟨hdeg, hpar, hPoly_bdd⟩,
    exists_qspReflection_realPart_eq (2 * d + 1) Poly hdeg hpar hPoly_bdd, ?_⟩
  intro x hx hxκ
  have happ := invChebyshevPoly_approx_inv hκ hε hb1 hb hd hx hxκ
  have hev : Poly.eval x = β * (invChebyshevPoly b d).eval x := by simp [Poly]
  refine ⟨?_, ?_⟩
  · rw [hev, ← mul_sub, abs_mul, abs_of_pos hβ]
    calc β * |(invChebyshevPoly b d).eval x - 1 / x|
        ≤ β * (2 * ε) := mul_le_mul_of_nonneg_left happ hβ.le
      _ = 2 * β * ε := by ring
  · rw [hev, inv_mul_cancel_left₀ hβ.ne']
    exact happ

/-- Joint non-vacuity witness matching the Appendix B numerical example (`main.tex:479`):
$\kappa = 4$, $\epsilon = 1/10$, using `invParamB 4 (1/10)`, `invParamD 4 (1/10)`, and
$\beta = \mathrm{invPolyScale}\; b\; d$. -/
theorem invChebyshevPoly_nonvacuity_witness :
    let b := invParamB 4 (1 / 10)
    let d := invParamD 4 (1 / 10)
    let β := invPolyScale b d
    0 < β ∧
    (∃ φ : Fin (2 * d + 2) → ℝ, ∀ a ∈ Set.Icc (-1 : ℝ) 1,
      (((C β * invChebyshevPoly b d).eval a : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (qspReflection φ a 0 0 + qspReflection (-φ) a 0 0)) ∧
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, (1 / 4 : ℝ) ≤ |x| →
      |β⁻¹ * (C β * invChebyshevPoly b d).eval x - 1 / x| ≤ 1 / 5 := by
  intro b d β
  have hb1 : 1 ≤ b := le_max_left _ _
  have hb : (4 : ℝ) ^ 2 * Real.log (4 / (1 / 10 : ℝ)) ≤ (b : ℝ) := by
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
  have hd : Real.sqrt ((b : ℝ) * Real.log (4 * (b : ℝ) / (1 / 10 : ℝ))) ≤ (d : ℝ) :=
    Nat.le_ceil _
  have hβ : 0 < β := invPolyScale_pos b d
  have hbdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |β * (invChebyshevPoly b d).eval x| ≤ 1 := by
    intro x hx
    simpa [Polynomial.eval_mul, Polynomial.eval_C] using
      abs_eval_rescaled_invChebyshevPoly_le_one b d hx
  obtain ⟨_, hrefl, herr⟩ :=
    exists_qsp_inverse_poly (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) < 1 / 10)
      hb1 hb hd hβ hbdd
  refine ⟨hβ, hrefl, fun x hx hx4 ↦ ?_⟩
  have h2 := (herr x hx hx4).2
  linarith

end Papers.arxiv_2510_06837
