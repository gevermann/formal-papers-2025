module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Villa-Morales, Manuel Ramírez-Aranda,
   "An Application of Fractional Calculus to Column Theory", arXiv:2507.00021 (v1),
   https://arxiv.org/abs/2507.00021. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00021.ExistenceAndApproximation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Classical Euler Limit and Unconditional Non-Vacuity Witness ($\alpha = 1$)

Formalizes the classical specialization ($\alpha = 1$) in Section 1 and the unconditional
non-vacuity witness in Section 4.2 of José Villa-Morales and Manuel Ramírez-Aranda,
*An Application of Fractional Calculus to Column Theory* (`arXiv:2507.00021v1`):

1. **Classical $\alpha = 1$ limit series and Euler eigenvalue ($s_0 = \pi^2$)**: proves that
   $a_k = \frac{1}{(2k + 1)!}$ when $\alpha = 1$, identifies $x\,p_\infty(x^2) = \sin x$ for all
   $x \in \mathbb{R}$, and establishes that $s_0 = \pi^2$ is the smallest positive root of
   $p_\infty$ at $\alpha = 1$ (recovering Euler's classical critical load
   $P = \frac{EI\,\pi^2}{l^2}$).
2. **Unconditional non-vacuity witness**: constructs an explicit rational/IVT witness at
   $\alpha = 1$, $n_0 = 4$ with $r_0 \in (0, 10]$ and $r_1 \in (0, r_0)$ satisfying both
   `AssumptionA` and `AssumptionB`.

## Main declarations

- `Papers.arxiv_2507_00021.exists_assumptionA_and_assumptionB_classical`: unconditional
  non-vacuity witness at $\alpha = 1, n_0 = 4$.
- `Papers.arxiv_2507_00021.limitSeries_one_mul_self_eq_sin`: classical trigonometric identity
  $x\,p_\infty(x^2) = \sin x$ at $\alpha = 1$.
- `Papers.arxiv_2507_00021.isSmallestPosRoot_limitSeries_one`: characterization of $s_0 = \pi^2$
  as the smallest positive root of $p_\infty$ at $\alpha = 1$.

## Source correspondence

- `Vigas2_v2.tex` Section 1 (eq. `\label{fcpandeo}`, classical limit $\alpha = 1$):
  `limitSeries_one_mul_self_eq_sin`, `isSmallestPosRoot_limitSeries_one`.
- `Vigas2_v2.tex` Section 3 / Section 4.2 (`AssumptionA`, `AssumptionB`):
  `exists_assumptionA_and_assumptionB_classical`.

-/

@[expose] public section

namespace Papers.arxiv_2507_00021

/-! ### Classical Coefficients and Non-Vacuity Witness ($\alpha = 1, n_0 = 4$) -/

private lemma seriesCoeff_one_eq_inv_factorial (k : ℕ) :
    seriesCoeff 1 k = ((2 * k + 1).factorial : ℝ)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [seriesCoeff_succ, ih]
    have hsub : 2 * (k : ℝ) + 3 - 1 = 2 * (k : ℝ) + 2 := by ring
    have hg1 : Real.Gamma (2 * (k : ℝ) + 4) =
        (2 * (k : ℝ) + 3) * ((2 * (k : ℝ) + 2) * Real.Gamma (2 * (k : ℝ) + 2)) := by
      rw [show 2 * (k : ℝ) + 4 = (2 * (k : ℝ) + 3) + 1 by ring,
        Real.Gamma_add_one (show 2 * (k : ℝ) + 3 ≠ 0 by linarith [Nat.cast_nonneg (α := ℝ) k]),
        show 2 * (k : ℝ) + 3 = (2 * (k : ℝ) + 2) + 1 by ring,
        Real.Gamma_add_one (show 2 * (k : ℝ) + 2 ≠ 0 by linarith [Nat.cast_nonneg (α := ℝ) k])]
    have hGpos : Real.Gamma (2 * (k : ℝ) + 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
    have hfac : ((2 * (k + 1) + 1).factorial : ℝ) =
        ((2 * k + 3 : ℕ) : ℝ) * (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ)) := by
      have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
    rw [hsub, hg1, hfac]
    push_cast
    have hk1 : (2 * (k : ℝ) + 3) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk2 : (2 * (k : ℝ) + 2) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hkf : ((2 * k + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hGpos, hk1, hk2, hkf]

private lemma approxPoly_one_four_eval (x : ℝ) :
    approxPoly 1 4 x = 1 - x / 6 + x ^ 2 / 120 - x ^ 3 / 5040 + x ^ 4 / 362880 := by
  rw [approxPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [seriesCoeff_one_eq_inv_factorial]
  norm_num [Nat.factorial]
  ring

/-- **Unconditional non-vacuity of `AssumptionA` and `AssumptionB`**: at $\alpha = 1$ and
$n_0 = 4$, there exist $r_0 \in (0, 10]$ and $r_1 \in (0, r_0)$ satisfying `AssumptionB 1 4 r₀ r₁`
(and hence `AssumptionA 1 4 r₀`). -/
theorem exists_assumptionA_and_assumptionB_classical :
    ∃ r₀ r₁ : ℝ, AssumptionB 1 4 r₀ r₁ := by
  have hp4_10 : approxPoly 1 4 10 ≤ 0 := by
    rw [approxPoly_one_four_eval]
    norm_num
  set r₀ : ℝ := truncRoot 1 4 10
  obtain ⟨hr₀_mem, hr₀_root⟩ := truncRoot_isSmallestPosRoot 4 (by norm_num : (0 : ℝ) < 10) hp4_10
  have hA : AssumptionA 1 4 r₀ := by
    refine ⟨⟨2, rfl⟩, hr₀_root, ?_⟩
    have hG14 : Real.Gamma (2 * ((4 : ℕ) : ℝ) + 6) /
        Real.Gamma (2 * ((4 : ℕ) : ℝ) + 5 - 1) = 156 := by
      have h1 : 2 * ((4 : ℕ) : ℝ) + 6 = (13 : ℝ) + 1 := by norm_num
      have h2 : 2 * ((4 : ℕ) : ℝ) + 5 - 1 = (11 : ℝ) + 1 := by norm_num
      rw [h1, h2, show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num,
        show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num,
        Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    rw [ge_iff_le, hG14]
    linarith [hr₀_mem.2]
  obtain ⟨hr₁_mem, hr₁_root⟩ := exists_odd_root_zero le_rfl hA
  refine ⟨r₀, truncRoot 1 5 r₀, hA, hr₁_root, ?_, ?_⟩
  · intro x hx
    have hderiv_eq : deriv (approxPoly 1 4) x =
        -1 / 6 + x / 60 - x ^ 2 / 1680 + x ^ 3 / 90720 := by
      have hfun : approxPoly 1 4 =
          fun t : ℝ ↦ 1 - t / 6 + t ^ 2 / 120 - t ^ 3 / 5040 + t ^ 4 / 362880 :=
        funext approxPoly_one_four_eval
      have hd : HasDerivAt
          (fun t : ℝ ↦ 1 - t / 6 + t ^ 2 / 120 - t ^ 3 / 5040 + t ^ 4 / 362880)
          (0 - 1 / 6 + (2 : ℕ) * x ^ 1 / 120 - (3 : ℕ) * x ^ 2 / 5040 +
            (4 : ℕ) * x ^ 3 / 362880) x :=
        ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).div_const 6)).add
          ((hasDerivAt_pow 2 x).div_const 120)).sub
          ((hasDerivAt_pow 3 x).div_const 5040)).add
          ((hasDerivAt_pow 4 x).div_const 362880)
      rw [hfun, hd.deriv]
      norm_num
      ring
    rw [hderiv_eq]
    have hx0 : 0 ≤ x := hr₁_mem.1.le.trans hx.1
    have hx10 : x ≤ 10 := hx.2.trans hr₀_mem.2
    have hsq : 0 ≤ x ^ 2 := sq_nonneg x
    nlinarith
  · have hG14 : (((4 : ℕ) : ℝ) + 1) / (((4 : ℕ) : ℝ) + 2) *
        (Real.Gamma (2 * ((4 : ℕ) : ℝ) + 6) /
          Real.Gamma (2 * ((4 : ℕ) : ℝ) + 5 - 1)) = 130 := by
      have h1 : 2 * ((4 : ℕ) : ℝ) + 6 = (13 : ℝ) + 1 := by norm_num
      have h2 : 2 * ((4 : ℕ) : ℝ) + 5 - 1 = (11 : ℝ) + 1 := by norm_num
      rw [h1, h2, show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num,
        show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num,
        Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    rw [ge_iff_le, hG14]
    linarith [hr₀_mem.2]

/-! ### Classical $\alpha = 1$ Trigonometric Identity and Buckling Eigenvalue ($s_0 = \pi^2$) -/

/-- Classical specialization of the limit series $p_\infty$ at $\alpha = 1$:
$x\,p_\infty(x^2) = \sin x$ for every $x \in \mathbb{R}$. -/
theorem limitSeries_one_mul_self_eq_sin (x : ℝ) :
    x * limitSeries 1 (x ^ 2) = Real.sin x := by
  have hs := summable_limitSeries_term (by norm_num : (0 : ℝ) < 1) le_rfl (x ^ 2)
  have hmul : x * limitSeries 1 (x ^ 2) =
      ∑' k : ℕ, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
    rw [limitSeries_def, ← hs.tsum_mul_left]
    congr 1
    ext k
    rw [seriesCoeff_one_eq_inv_factorial, ← pow_mul, div_eq_mul_inv, pow_add, pow_one]
    ring
  rw [hmul, (Real.hasSum_sin x).tsum_eq]

/-- **Classical buckling eigenvalue at $\alpha = 1$**: $s_0 = \pi^2$ is the smallest positive
root of $p_\infty$ when $\alpha = 1$, recovering Euler's classical buckling eigenvalue. -/
theorem isSmallestPosRoot_limitSeries_one :
    IsSmallestPosRoot (limitSeries 1) (Real.pi ^ 2) := by
  refine ⟨sq_pos_of_pos Real.pi_pos, ?_, ?_⟩
  · have hpi := limitSeries_one_mul_self_eq_sin Real.pi
    rw [Real.sin_pi] at hpi
    exact (mul_eq_zero.mp hpi).resolve_left Real.pi_pos.ne'
  · intro x hx0 hxpi hfx
    set t : ℝ := Real.sqrt x
    have ht0 : 0 < t := Real.sqrt_pos.mpr hx0
    have htsq : t ^ 2 = x := Real.sq_sqrt hx0.le
    have htpi : t < Real.pi := by nlinarith [Real.pi_pos]
    have hsin_eq : Real.sin t = 0 := by
      have h := limitSeries_one_mul_self_eq_sin t
      rw [htsq, hfx, mul_zero] at h
      exact h.symm
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
    linarith

/-- **Classical Euler critical buckling load ($\alpha = 1$)**: for $E > 0$, $I > 0$, $P > 0$,
$l > 0$, and $b_1 \ne 0$, the beam length $l$ is the smallest positive zero of the $\alpha = 1$
deflection profile if and only if $P =
  \frac{EI\,\pi^2}{l^2}$ (`Section 1`, eq. `\label{fcpandeo}`). -/
theorem isSmallestPosRoot_bucklingSol_one_iff {E I P l b₁ : ℝ}
    (hE : 0 < E) (hI : 0 < I) (hP : 0 < P) (hl : 0 < l) (hb₁ : b₁ ≠ 0) :
    IsSmallestPosRoot (bucklingSol 1 (bucklingParam E I P 1) b₁) l ↔
      P = E * I * Real.pi ^ 2 / l ^ 2 := by
  rw [isSmallestPosRoot_bucklingSol_iff hE hI hP hl zero_lt_one le_rfl hb₁
    isSmallestPosRoot_limitSeries_one, criticalBucklingForce_one]

end Papers.arxiv_2507_00021
