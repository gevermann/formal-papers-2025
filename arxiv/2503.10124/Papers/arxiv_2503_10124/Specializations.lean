module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Spivey's type
   recurrence relation for Lah-Bell polynomials", arXiv:2503.10124,
   https://arxiv.org/abs/2503.10124v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10124.DegenerateRLahBell
public import Papers.arxiv_2503_10124.RLahBell

/-!
# Specialization Bridges and Joint Hierarchy Witnesses for Lah-Bell Families

This module formalizes under standard Lean axioms the cross-section specialization bridges at
$\lambda = 1$ and $r = 0$ connecting the $\lambda$-analogues of $r$-Lah numbers and $r$-Lah-Bell
polynomials to $r$-Lah-Bell polynomials and ordinary Lah-Bell polynomials in Taekyun Kim and
Dae San Kim, *Spivey's type recurrence relation for Lah-Bell polynomials* (`arXiv:2503.10124v1`,
`arXiv:2503.10124`), together with joint intended-domain convergence and strict separation
witnesses across all three polynomial families.

## Main declarations

- `Papers.arxiv_2503_10124.degRLahNumber_one_left`,
  `Papers.arxiv_2503_10124.degRLahBellPoly_one_left`,
  `Papers.arxiv_2503_10124.degRLahBellNumber_one_left`,
  `Papers.arxiv_2503_10124.degRLahBellPolynomial_one_left`: specialization identities at
  $\lambda = 1$ recovering $L^r(n, k)$, $\mathrm{LB}_n^{(r)}(x)$, $\mathrm{LB}_n^{(r)}$, and
  $\mathrm{LB}_n^{(r)}(X)$ from their $\lambda$-analogues.
- `Papers.arxiv_2503_10124.degRLahBellPoly_one_zero`,
  `Papers.arxiv_2503_10124.degRLahBellNumber_one_zero`,
  `Papers.arxiv_2503_10124.degRLahBellPolynomial_one_zero`,
  `Papers.arxiv_2503_10124.degRLahBellSeries_one_left`,
  `Papers.arxiv_2503_10124.degRLahBellSeries_one_zero`: specialization identities at
  $(\lambda, r) = (1, 0)$ and formal exponential generating series bridges.
- `Papers.arxiv_2503_10124.lahBell_hierarchy_separation`,
  `Papers.arxiv_2503_10124.exists_lahBell_hierarchy_witness`: explicit separation values and
  joint non-vacuity witness on $\mathbb{R}$ satisfying all analytic and algebraic hypotheses
  across Sections 1--3 simultaneously.

## Source correspondence

Source file: `main.tex`, Sections 1--3:

- Section 3 to Section 2 at $\lambda = 1$ ↔ `degRLahNumber_one_left`, `degRLahBellPoly_one_left`,
  `degRLahBellNumber_one_left`, `degRLahBellPolynomial_one_left`, `degRLahBellSeries_one_left`.
- Section 3 to Section 1 at $\lambda = 1$
  and $r = 0$ ↔ `degRLahBellPoly_one_zero`, `degRLahBellNumber_one_zero`,
  `degRLahBellPolynomial_one_zero`, `degRLahBellSeries_one_zero`.
- Joint intended-domain non-vacuity and separation across Sections 1--3 ↔
  `lahBell_hierarchy_separation`, `exists_lahBell_hierarchy_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2503_10124

/-! ### Specialization bridges at $\lambda = 1$ and $r = 0$ -/

/-- At $\lambda = 1$, the $\lambda$-analogue of the $r$-Lah number $L_1^r(n, k)$ recovers the
unsigned $r$-Lah number $L^r(n, k)$ in any commutative ring $A$. -/
@[simp, grind =]
theorem degRLahNumber_one_left {A : Type*} [CommRing A] (r n k : ℕ) :
    degRLahNumber (1 : A) r n k = (rLahNumber r n k : A) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [degRLahNumber_zero_zero, rLahNumber_zero_zero, Nat.cast_one]
    | succ k => rw [degRLahNumber_zero_succ, rLahNumber_zero_succ, Nat.cast_zero]
  | succ n ih =>
    cases k with
    | zero => rw [degRLahNumber_succ_zero, rLahNumber_succ_zero, ih 0]; push_cast; ring
    | succ k =>
      rw [degRLahNumber_succ_succ, rLahNumber_succ_succ, ih (k + 1), ih k]; push_cast; ring

/-- At $\lambda = 1$, the $\lambda$-analogue of the $r$-Lah-Bell polynomial
$\mathrm{LB}_{n, 1}^{(r)}(x)$ recovers the $r$-Lah-Bell polynomial $\mathrm{LB}_n^{(r)}(x)$. -/
@[simp, grind =]
theorem degRLahBellPoly_one_left {A : Type*} [CommRing A] (r : ℕ) (x : A) (n : ℕ) :
    degRLahBellPoly (1 : A) r x n = rLahBellPoly r x n := by
  rw [degRLahBellPoly_def, rLahBellPoly_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [degRLahNumber_one_left]

/-- At $\lambda = 1$, the $\lambda$-analogue of the $r$-Lah-Bell number $\mathrm{LB}_{n, 1}^{(r)}$
recovers the $r$-Lah-Bell number $\mathrm{LB}_n^{(r)}$. -/
@[simp, grind =]
theorem degRLahBellNumber_one_left {A : Type*} [CommRing A] (r n : ℕ) :
    degRLahBellNumber (1 : A) r n = (rLahBellNumber r n : A) := by
  rw [degRLahBellNumber_def, degRLahBellPoly_one_left, rLahBellPoly_one_arg]

/-- At $\lambda = 1$, the formal polynomial $\mathrm{LB}_{n, 1}^{(r)}(X) \in A[X]$ recovers the
formal $r$-Lah-Bell polynomial $\mathrm{LB}_n^{(r)}(X)$. -/
@[simp, grind =]
theorem degRLahBellPolynomial_one_left (A : Type*) [CommRing A] (r n : ℕ) :
    degRLahBellPolynomial A 1 r n = rLahBellPolynomial A r n := by
  rw [degRLahBellPolynomial_def, rLahBellPolynomial_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [degRLahNumber_one_left]

/-- At $\lambda = 1$ and $r = 0$, the $\lambda$-analogue of the $r$-Lah-Bell polynomial
$\mathrm{LB}_{n, 1}^{(0)}(x)$ recovers the Lah-Bell polynomial $\mathrm{LB}_n(x)$. -/
@[simp high, grind =]
theorem degRLahBellPoly_one_zero {A : Type*} [CommRing A] (x : A) (n : ℕ) :
    degRLahBellPoly (1 : A) 0 x n = lahBellPoly x n := by
  rw [degRLahBellPoly_one_left, rLahBellPoly_zero_left]

/-- At $\lambda = 1$ and $r = 0$, the $\lambda$-analogue of the $r$-Lah-Bell number
$\mathrm{LB}_{n, 1}^{(0)}$ recovers the Lah-Bell number $\mathrm{LB}_n$. -/
@[simp high, grind =]
theorem degRLahBellNumber_one_zero {A : Type*} [CommRing A] (n : ℕ) :
    degRLahBellNumber (1 : A) 0 n = (lahBellNumber n : A) := by
  rw [degRLahBellNumber_one_left, rLahBellNumber_zero_left]

/-- At $\lambda = 1$ and $r = 0$, the formal polynomial $\mathrm{LB}_{n, 1}^{(0)}(X) \in A[X]$
recovers the formal Lah-Bell polynomial $\mathrm{LB}_n(X)$. -/
@[simp high, grind =]
theorem degRLahBellPolynomial_one_zero (A : Type*) [CommRing A] (n : ℕ) :
    degRLahBellPolynomial A 1 0 n = lahBellPolynomial A n := by
  rw [degRLahBellPolynomial_one_left, rLahBellPolynomial_zero_left]

/-- At $\lambda = 1$, `degRLahBellSeries` coincides with the formal exponential generating series
of the $r$-Lah-Bell polynomials. -/
theorem degRLahBellSeries_one_left {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (x : R) :
    degRLahBellSeries (1 : R) r x =
      (PowerSeries.invUnitsSub (1 : Rˣ)) ^ r *
        (PowerSeries.exp R).subst (PowerSeries.C x * (PowerSeries.invUnitsSub (1 : Rˣ) - 1)) := by
  rw [subst_exp_rLahBellPoly]; ext n
  rw [coeff_degRLahBellSeries, PowerSeries.coeff_mk, degRLahBellPoly_one_left, Algebra.smul_def,
    one_div]

/-- At $\lambda = 1$ and $r = 0$, `degRLahBellSeries` coincides with the formal exponential
generating series of the Lah-Bell polynomials. -/
theorem degRLahBellSeries_one_zero {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    degRLahBellSeries (1 : R) 0 x =
      (PowerSeries.exp R).subst (PowerSeries.C x * (PowerSeries.invUnitsSub (1 : Rˣ) - 1)) := by
  rw [degRLahBellSeries_one_left, pow_zero, one_mul]

/-! ### Joint intended-domain hierarchy witness and pairwise separation -/

/-- Explicit evaluations and strict pairwise separation of the three Lah-Bell polynomial families
at $(\lambda, r, x, m) = \left(\frac{1}{2}, 2, 3, 2\right)$ over $\mathbb{R}$. -/
theorem lahBell_hierarchy_separation :
    degRLahBellPoly (1 / 2 : ℝ) 2 3 2 = 29 ∧ rLahBellPoly 2 (3 : ℝ) 2 = 33 ∧
      lahBellPoly (3 : ℝ) 2 = 15 ∧ degRLahBellPoly (1 / 2 : ℝ) 2 3 2 ≠ rLahBellPoly 2 (3 : ℝ) 2 ∧
      rLahBellPoly 2 (3 : ℝ) 2 ≠ lahBellPoly (3 : ℝ) 2 ∧
      degRLahBellPoly (1 / 2 : ℝ) 2 3 2 ≠ lahBellPoly (3 : ℝ) 2 := by
  have hdeg : degRLahBellPoly (1 / 2 : ℝ) 2 3 2 = 29 := by
    rw [degRLahBellPoly_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [degRLahNumber_succ_succ, degRLahNumber_succ_zero, degRLahNumber_zero_zero,
      degRLahNumber_zero_succ]
  have hr : rLahBellPoly 2 (3 : ℝ) 2 = 33 := by rw [rLahBellPoly_two]; norm_num
  have hlah : lahBellPoly (3 : ℝ) 2 = 15 := by rw [lahBellPoly_two]; norm_num
  refine ⟨hdeg, hr, hlah, ?_, ?_, ?_⟩ <;> linarith

/-- Joint intended-domain non-vacuity and strict separation witness on $\mathbb{R}$ exhibiting
$(\lambda, r, x, t, m, n) = \left(\frac{1}{2}, 2, 3, \frac{1}{3}, 2, 3\right)$ satisfying all
analytic and algebraic hypotheses simultaneously, verifying `HasSum` convergence for all real
exponential generating and Dobinski-like series, and establishing strict pairwise separation across
all three Lah-Bell polynomial families. -/
theorem exists_lahBell_hierarchy_witness :
    ∃ (lam : ℝ) (r : ℕ) (x t : ℝ) (m n : ℕ),
      lam ≠ 0 ∧ lam ≠ 1 ∧ |t| < 1 ∧ |lam * t| < 1 ∧ 1 ≤ r ∧ 2 ≤ m ∧ 2 ≤ n ∧
      HasSum (fun k : ℕ ↦ lahBellPoly x k * (t ^ k / (k.factorial : ℝ)))
        (Real.exp (x * (1 / (1 - t) - 1))) ∧
      HasSum (fun k : ℕ ↦ rLahBellPoly r x k * (t ^ k / (k.factorial : ℝ)))
        ((1 / (1 - t)) ^ r * Real.exp (x * (1 / (1 - t) - 1))) ∧
      HasSum (fun k : ℕ ↦ degRLahBellPoly lam r x k * (t ^ k / (k.factorial : ℝ)))
        (Real.exp (x / lam * (1 / (1 - lam * t) - 1)) * (1 / (1 - lam * t)) ^ ((r : ℝ) / lam)) ∧
      HasSum (fun k : ℕ ↦
          (degenerateAscFactorial lam (lam * (k : ℝ) + (r : ℝ)) n / (k.factorial : ℝ)) *
            (x / lam) ^ k)
        (Real.exp (x / lam) * degRLahBellPoly lam r x n) ∧
      degRLahBellPoly lam r x m ≠ rLahBellPoly r x m ∧
      rLahBellPoly r x m ≠ lahBellPoly x m ∧ degRLahBellPoly lam r x m ≠ lahBellPoly x m ∧
      degRLahBellPoly (1 / 2 : ℝ) 2 3 2 ≠ rLahBellPoly 2 (3 : ℝ) 2 ∧
      rLahBellPoly 2 (3 : ℝ) 2 ≠ lahBellPoly (3 : ℝ) 2 ∧
      degRLahBellPoly (1 / 2 : ℝ) 2 3 2 ≠ lahBellPoly (3 : ℝ) 2 := by
  have hsep := lahBell_hierarchy_separation
  have hlam0 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hlam1 : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have ht : |(1 / 3 : ℝ)| < 1 := by norm_num
  have hlamt : |(1 / 2 : ℝ) * (1 / 3 : ℝ)| < 1 := by norm_num
  refine ⟨1 / 2, 2, 3, 1 / 3, 2, 3, hlam0, hlam1, ht, hlamt, by omega, by omega, by omega,
    hasSum_lahBellPoly_div_factorial 3 ht, hasSum_rLahBellPoly_div_factorial 2 3 ht,
    hasSum_degRLahBellPoly_div_factorial hlam0 hlamt 2 3,
    hasSum_degRLahBellPoly_dobinski hlam0 2 3 3,
    hsep.2.2.2.1, hsep.2.2.2.2.1, hsep.2.2.2.2.2, hsep.2.2.2.1, hsep.2.2.2.2.1, hsep.2.2.2.2.2⟩

end Papers.arxiv_2503_10124
