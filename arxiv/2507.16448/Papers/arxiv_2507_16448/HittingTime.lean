module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Palmowski, Lewis Ramsden,
   Apostolos D. Papaioannou, "Finite-Time Ruin for the Compound Markov Binomial Risk Model",
   arXiv:2507.16448, https://arxiv.org/abs/2507.16448. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16448.GoodLagrange
public import Papers.arxiv_2507_16448.TimeReversal

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Multivariate Lagrangian Operators, Power Series, and Proposition 3 Expansions

Formalization under standard Lean axioms of the multivariate Good–Lagrange operators,
convergent generating power series, and Proposition 3 scalar Good–Lagrange expansions (with pole
and radius of convergence counterexamples) for the compound Markov binomial risk model from
`arXiv:2507.16448v1` (`BallotV5-Submitted.tex`, Section 4.1):

1. **Model-level Good–Lagrange operators**: `gammaLeft` ($\boldsymbol{\Gamma}^\shortleftarrow$),
   `gammaRight` ($\boldsymbol{\Gamma}^\shortrightarrow$), `lagrangeCoeffB` ($b(\vec{x})$),
   `lagrangeRho` ($\rho(n)$), `lagrangeMatB` ($\mathbf{B}(\vec{x}, a)$), `lagrangeMatQ`
   ($\mathbf{Q}(n, a)$), `lagrangeMatC` ($\mathbf{C}(\vec{x}, a)$), and `lagrangeMatV`
   ($\mathbf{V}(n, a)$).
2. **Convergent power-series representations**: polydisk-convergent multivariate power series
   `rightGenMatMvPowerSeries` and `leftGenMatMvPowerSeries` for
   $\widehat{\boldsymbol{\Lambda}}^\shortleftarrow$ and
   $\widehat{\boldsymbol{\Lambda}}^\shortrightarrow$, and unit-disk univariate power series
   `lundbergGPowerSeries` and `lundbergRPowerSeries` for $\mathbf{G}_v$ and $\mathbf{R}_v$.
3. **Scalar Good–Lagrange expansions of $\mathbf{G}_v$ and sharpness counterexamples**:
   `lundbergG_lagrange_expansion_local`, `lundbergG_lagrange_expansion_on_Icc`,
   `not_exists_power_series_lundbergG_pole_at_zero`, and
   `not_hasSum_lagrangeRho_twoStateClaimLaw_at_one`.

## Main declarations

* `Papers.arxiv_2507_16448.gammaLeft`, `Papers.arxiv_2507_16448.gammaRight`,
  `Papers.arxiv_2507_16448.lagrangeCoeffB`, `Papers.arxiv_2507_16448.lagrangeRho`,
  `Papers.arxiv_2507_16448.lagrangeMatB`, `Papers.arxiv_2507_16448.lagrangeMatQ`,
  `Papers.arxiv_2507_16448.lagrangeMatC`, `Papers.arxiv_2507_16448.lagrangeMatV`.
* `Papers.arxiv_2507_16448.rightGenMatMvPowerSeries`,
  `Papers.arxiv_2507_16448.leftGenMatMvPowerSeries`,
  `Papers.arxiv_2507_16448.lundbergGPowerSeries`,
  `Papers.arxiv_2507_16448.lundbergRPowerSeries`.
* `Papers.arxiv_2507_16448.lundbergG_lagrange_expansion_local`,
  `Papers.arxiv_2507_16448.lundbergG_lagrange_expansion_on_Icc`,
  `Papers.arxiv_2507_16448.not_exists_power_series_lundbergG_pole_at_zero`,
  `Papers.arxiv_2507_16448.not_hasSum_lagrangeRho_twoStateClaimLaw_at_one`.

## Source correspondence

Section 4.1 (`Multivariate Lagrangian inversion`, lines 288–320) of
`BallotV5-Submitted.tex` (`arXiv:2507.16448v1`):
* Proposition 3 (`\label{prop:Lag}`, Eqs. `\eqref{eg:General}`–`\eqref{eq:b}`): `gammaLeft`,
  `lagrangeCoeffB`, `lagrangeRho`, `lundbergG_lagrange_expansion_local`,
  `lundbergG_lagrange_expansion_on_Icc`.

## Formalization Notes

In Proposition 3 (`\label{prop:Lag}`, lines 296–307) of `arXiv:2507.16448v1`, the expansion
$f(\mathbf{G}_v) = \sum_{n=0}^\infty v^n \rho(n)$ is stated "For some meromorphic function
$f : \mathbb{R}^{N \times N} \to [0, \infty)$" without excluding a pole at $\mathbf{0}$ or
restricting the domain of convergence in $v$:

1. *Analyticity at $\mathbf{0}$*: Since $\mathbf{G}_0 = \mathbf{0}$ and $b(\vec{x})$ evaluates
   iterated partial derivatives at $\mathbf{0}$, a non-negative rational meromorphic function with a
   pole at $\mathbf{0}$ need not admit a power-series expansion in non-negative powers of $v$ near
   $0$. On `twoStateClaimLaw` (satisfying $\lambda_{ij}(0) > 0$ for all $i, j$ and
   $\det \boldsymbol{\Lambda}(0) \neq 0$), `not_exists_power_series_lundbergG_pole_at_zero` verifies
   that $f(\mathbf{M}) = (M_{00}^2)^{-1}$ admits no expansion $\sum_{n=0}^\infty v^n \rho(n)$ on
   $(0, \delta)$ for any $\delta > 0$.
2. *Radius of convergence in $v$*: Even when $f : \mathbb{R}^{N \times N} \to [0, \infty)$ is
   rational, everywhere non-negative, and analytic on a polydisk around $\mathbf{0}$, the series
   $\sum_{n=0}^\infty v^n \rho(n)$ converges locally near $v = 0$ rather than automatically up to
   $v = 1$ when $f$ has poles inside the range of $\mathbf{G}_v$. For `twoStateClaimLaw` and
   $f(\mathbf{M}) = ((1 - 3 M_{00})^2)^{-1}$ (analytic on $|M_{ij}| < 1/3$),
   `not_hasSum_lagrangeRho_twoStateClaimLaw_at_one` proves $\rho(n) \ge (3/2)^n$ for all
   $n \in \mathbb{N}$, so $\sum_{n=0}^\infty 1^n \rho(n)$ diverges.
3. *Repaired statements*: For $f$ analytic on a polydisk around $\mathbf{0}$,
   `lundbergG_lagrange_expansion_local` proves convergence on $|v| < \delta$ ($0 < \delta \le 1$),
   and `lundbergG_lagrange_expansion_on_Icc` proves convergence throughout $v \in [0, 1]$ whenever
   $f(\mathbf{G}_v)$ has an absolutely summable power-series expansion on $[0, 1]$ (which holds
   unconditionally for all matrix-power functionals $\mathbf{M} \mapsto \mathbf{M}^a$).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2507_16448

/-! ### 1. Model-level Good–Lagrange operators for `κ : E → PMF (ℕ × E)` -/

section ModelLagrangeOperators

/-- Right logarithmic Jacobian matrix $\boldsymbol{\Gamma}^\shortleftarrow(M)$ associated with
`rightGenMat κ`. -/
noncomputable def gammaLeft {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) : Matrix E E ℝ → Matrix (E × E) (E × E) ℝ :=
  gammaMatrix (rightGenMat κ)

/-- Unfolding identity for `gammaLeft`. -/
theorem gammaLeft_def {E : Type*} [Fintype E] [DecidableEq E] (κ : E → PMF (ℕ × E)) :
    gammaLeft κ = gammaMatrix (rightGenMat κ) := by rfl

/-- Entry formula for `gammaLeft`:
$\gamma^\shortleftarrow_{ij,kl}(M) =
M_{ij} D_{kl}\{\ln \widehat{\lambda}^\shortleftarrow_{ij}(M)\}$. -/
@[simp, grind =]
theorem gammaLeft_apply {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (M : Matrix E E ℝ) (p q : E × E) :
    gammaLeft κ M p q =
      M p.1 p.2 * matrixPartialDeriv q.1 q.2 (fun X ↦ Real.log (rightGenMat κ X p.1 p.2)) M := by
  rw [gammaLeft_def, gammaMatrix_apply]

/-- Left logarithmic Jacobian matrix $\boldsymbol{\Gamma}^\shortrightarrow(M)$ associated with
`leftGenMat κ`. -/
noncomputable def gammaRight {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) : Matrix E E ℝ → Matrix (E × E) (E × E) ℝ :=
  gammaMatrix (leftGenMat κ)

/-- Unfolding identity for `gammaRight`. -/
theorem gammaRight_def {E : Type*} [Fintype E] [DecidableEq E] (κ : E → PMF (ℕ × E)) :
    gammaRight κ = gammaMatrix (leftGenMat κ) := by rfl

/-- Entry formula for `gammaRight`:
$\gamma^\shortrightarrow_{ij,kl}(M) =
M_{ij} D_{kl}\{\ln \widehat{\lambda}^\shortrightarrow_{ij}(M)\}$. -/
@[simp, grind =]
theorem gammaRight_apply {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (M : Matrix E E ℝ) (p q : E × E) :
    gammaRight κ M p q =
      M p.1 p.2 * matrixPartialDeriv q.1 q.2 (fun X ↦ Real.log (leftGenMat κ X p.1 p.2)) M := by
  rw [gammaRight_def, gammaMatrix_apply]

/-- Scalar Good–Lagrange iterated partial derivative coefficient $b(\vec{x})$ at $M = 0$ for
`rightGenMat κ`. -/
noncomputable def lagrangeCoeffB {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (f : Matrix E E ℝ → ℝ) (x : E × E → ℕ) : ℝ :=
  goodLagrangeB f (rightGenMat κ) x

/-- Unfolding identity for `lagrangeCoeffB`. -/
theorem lagrangeCoeffB_def {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (f : Matrix E E ℝ → ℝ) (x : E × E → ℕ) :
    lagrangeCoeffB κ f x = goodLagrangeB f (rightGenMat κ) x := by rfl

/-- Explicit iterated matrix partial derivative expression for `lagrangeCoeffB`. -/
theorem lagrangeCoeffB_eq_iteratedMatrixPartialDeriv {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (f : Matrix E E ℝ → ℝ) (x : E × E → ℕ) :
    lagrangeCoeffB κ f x =
      iteratedMatrixPartialDeriv x
        (fun M ↦ f M * (∏ p : E × E, rightGenMat κ M p.1 p.2 ^ x p) *
          (1 - gammaLeft κ M).det) 0 := by
  rw [lagrangeCoeffB_def, goodLagrangeB_def, ← gammaLeft_def]

/-- Degree-$n$ scalar multivariate Good–Lagrange coefficient $\rho(n)$ for a functional $f$ of the
right Lundberg matrix. -/
noncomputable def lagrangeRho {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (f : Matrix E E ℝ → ℝ) (n : ℕ) : ℝ :=
  goodLagrangeRho f (rightGenMat κ) n

/-- Unfolding identity for `lagrangeRho`. -/
theorem lagrangeRho_def {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (f : Matrix E E ℝ → ℝ) (n : ℕ) :
    lagrangeRho κ f n = goodLagrangeRho f (rightGenMat κ) n := by rfl

/-- Multi-index sum expansion of `lagrangeRho` in terms of `lagrangeCoeffB`. -/
theorem lagrangeRho_eq_sum {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (f : Matrix E E ℝ → ℝ) (n : ℕ) :
    lagrangeRho κ f n =
      ∑ x ∈ multiIndices E n,
        lagrangeCoeffB κ f x / ∏ p : E × E, (Nat.factorial (x p) : ℝ) := by
  rw [lagrangeRho_def, goodLagrangeRho_def]
  simp_rw [← lagrangeCoeffB_def]

/-- Matrix-valued Good–Lagrange inner derivative coefficient $\mathbf{B}(\vec{x}, a)$ associated
with `rightGenMat κ` and $M^a$. -/
noncomputable def lagrangeMatB {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (x : E × E → ℕ) (a : ℕ) : Matrix E E ℝ :=
  goodLagrangeMatB (rightGenMat κ) x a

/-- Unfolding identity for `lagrangeMatB`. -/
theorem lagrangeMatB_def {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (x : E × E → ℕ) (a : ℕ) :
    lagrangeMatB κ x a = goodLagrangeMatB (rightGenMat κ) x a := by rfl

/-- Entry evaluation for `lagrangeMatB` via `lagrangeCoeffB`. -/
@[simp, grind =]
theorem lagrangeMatB_apply {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (x : E × E → ℕ) (a : ℕ) (i j : E) :
    lagrangeMatB κ x a i j = lagrangeCoeffB κ (fun M ↦ (M ^ a) i j) x := by
  rw [lagrangeMatB_def, goodLagrangeMatB_apply, lagrangeCoeffB_def]

/-- Right multivariate Good–Lagrange matrix $\mathbf{Q}(n, a)$ giving the degree-$n$ Lagrange
coefficient of $\mathbf{G}_v^a$. -/
noncomputable def lagrangeMatQ {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (n a : ℕ) : Matrix E E ℝ :=
  goodLagrangeMat (rightGenMat κ) n a

/-- Unfolding identity for `lagrangeMatQ`. -/
theorem lagrangeMatQ_def {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (n a : ℕ) :
    lagrangeMatQ κ n a = goodLagrangeMat (rightGenMat κ) n a := by rfl

/-- Entry evaluation for `lagrangeMatQ` via `lagrangeRho`. -/
@[simp, grind =]
theorem lagrangeMatQ_apply {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (n a : ℕ) (i j : E) :
    lagrangeMatQ κ n a i j = lagrangeRho κ (fun M ↦ (M ^ a) i j) n := by
  rw [lagrangeMatQ_def, goodLagrangeMat_apply, lagrangeRho_def]

/-- Multi-index matrix sum formula for `lagrangeMatQ`. -/
theorem lagrangeMatQ_eq_sum {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (n a : ℕ) :
    lagrangeMatQ κ n a =
      ∑ x ∈ multiIndices E n,
        (∏ p : E × E, (Nat.factorial (x p) : ℝ))⁻¹ • lagrangeMatB κ x a := by
  rw [lagrangeMatQ_def, goodLagrangeMat_eq_sum]
  simp_rw [← lagrangeMatB_def]

/-- Matrix-valued Good–Lagrange inner derivative coefficient $\mathbf{C}(\vec{x}, a)$ associated
with `leftGenMat κ` and $M^a$. -/
noncomputable def lagrangeMatC {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (x : E × E → ℕ) (a : ℕ) : Matrix E E ℝ :=
  goodLagrangeMatB (leftGenMat κ) x a

/-- Unfolding identity for `lagrangeMatC`. -/
theorem lagrangeMatC_def {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (x : E × E → ℕ) (a : ℕ) :
    lagrangeMatC κ x a = goodLagrangeMatB (leftGenMat κ) x a := by rfl

/-- Entry evaluation for `lagrangeMatC` via `goodLagrangeB`. -/
@[simp, grind =]
theorem lagrangeMatC_apply {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (x : E × E → ℕ) (a : ℕ) (i j : E) :
    lagrangeMatC κ x a i j = goodLagrangeB (fun M ↦ (M ^ a) i j) (leftGenMat κ) x := by
  rw [lagrangeMatC_def, goodLagrangeMatB_apply]

/-- Left multivariate Good–Lagrange matrix $\mathbf{V}(n, a)$ giving the degree-$n$ Lagrange
coefficient of $\mathbf{R}_v^a$. -/
noncomputable def lagrangeMatV {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (n a : ℕ) : Matrix E E ℝ :=
  goodLagrangeMat (leftGenMat κ) n a

/-- Unfolding identity for `lagrangeMatV`. -/
theorem lagrangeMatV_def {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (n a : ℕ) :
    lagrangeMatV κ n a = goodLagrangeMat (leftGenMat κ) n a := by rfl

/-- Entry evaluation for `lagrangeMatV` via `goodLagrangeRho`. -/
@[simp, grind =]
theorem lagrangeMatV_apply {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (n a : ℕ) (i j : E) :
    lagrangeMatV κ n a i j = goodLagrangeRho (fun M ↦ (M ^ a) i j) (leftGenMat κ) n := by
  rw [lagrangeMatV_def, goodLagrangeMat_apply]

/-- Multi-index matrix sum formula for `lagrangeMatV`. -/
theorem lagrangeMatV_eq_sum {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (n a : ℕ) :
    lagrangeMatV κ n a =
      ∑ x ∈ multiIndices E n,
        (∏ p : E × E, (Nat.factorial (x p) : ℝ))⁻¹ • lagrangeMatC κ x a := by
  rw [lagrangeMatV_def, goodLagrangeMat_eq_sum]
  simp_rw [← lagrangeMatC_def]

end ModelLagrangeOperators

/-! ### 2. Convergent power series for `rightGenMat`, `leftGenMat`, `lundbergG`, and `lundbergR` -/

section ConvergentPowerSeries

private lemma degree_eq_sum_univ {E : Type*} [Fintype E] (d : E × E →₀ ℕ) :
    d.degree = ∑ q : E × E, d q := by
  change ∑ q ∈ d.support, d q = ∑ q : E × E, d q
  exact Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ Finsupp.notMem_support_iff.mp hq

private lemma abs_matrixMonomial_le_pow {E : Type*} [Fintype E] (d : E × E →₀ ℕ)
    {M : Matrix E E ℝ} {s : ℝ} (_hs0 : 0 ≤ s) (hM : ∀ i j : E, |M i j| ≤ s) :
    |matrixMonomial d M| ≤ s ^ d.degree := by
  rw [matrixMonomial_def, Finset.abs_prod, degree_eq_sum_univ]
  have hpow : ∀ u : Finset (E × E), (∏ p ∈ u, s ^ d p) = s ^ (∑ p ∈ u, d p) := fun u ↦ by
    classical
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
  rw [← hpow Finset.univ]
  gcongr with p; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM p.1 p.2) (d p)

private lemma coeff_matrixVar_pow_nonneg_and_homog {E : Type*} [Fintype E] [DecidableEq E] :
    ∀ (m : ℕ) (i j : E) (d : E × E →₀ ℕ),
      0 ≤ MvPowerSeries.coeff d ((matrixVarMvPowerSeries E ^ m) i j) ∧
        ((∑ q : E × E, d q) ≠ m →
          MvPowerSeries.coeff d ((matrixVarMvPowerSeries E ^ m) i j) = 0)
  | 0, i, j, d => by
    have h0 : ((matrixVarMvPowerSeries E ^ 0) i j) =
        (1 : Matrix E E (MvPowerSeries (E × E) ℝ)) i j := by rw [pow_zero]
    rw [h0]
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, MvPowerSeries.coeff_one]
      exact ⟨by split_ifs <;> norm_num, fun hsum ↦ ite_eq_right fun h ↦ hsum (by simp [h])⟩
    · rw [Matrix.one_apply_ne hij, map_zero]; exact ⟨le_rfl, fun _ ↦ rfl⟩
  | m + 1, i, j, d => by
    have hsucc : ((matrixVarMvPowerSeries E ^ (m + 1)) i j) =
        ∑ l : E, (matrixVarMvPowerSeries E ^ m) i l * MvPowerSeries.X (l, j) := by
      rw [pow_succ, Matrix.mul_apply]; simp [matrixVarMvPowerSeries_def]
    rw [hsucc, map_sum]
    refine ⟨Finset.sum_nonneg fun l _ ↦ ?_, fun hsum ↦ Finset.sum_eq_zero fun l _ ↦ ?_⟩
    · rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_nonneg fun pq _ ↦ mul_nonneg
        (coeff_matrixVar_pow_nonneg_and_homog m i l pq.1).1 ?_
      rw [MvPowerSeries.coeff_X]; split_ifs <;> norm_num
    · rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      rw [Finset.mem_antidiagonal] at hpq
      by_cases hX : pq.2 = Finsupp.single (l, j) 1
      · have hdeg1 : ∑ q : E × E, pq.1 q ≠ m := by
          have hadd : (∑ q : E × E, pq.1 q) + (∑ q : E × E, pq.2 q) = ∑ q : E × E, d q := by
            rw [← Finset.sum_add_distrib, ← hpq]; rfl
          have hs2 : ∑ q : E × E, pq.2 q = 1 := by simp [hX]
          omega
        rw [(coeff_matrixVar_pow_nonneg_and_homog m i l pq.1).2 hdeg1, zero_mul]
      · rw [MvPowerSeries.coeff_X, ite_eq_right hX, mul_zero]

/-- Formal multivariate power series representing the $(p_1, p_2)$-entry of `rightGenMat κ`. -/
noncomputable def rightGenMatMvPowerSeries {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (p : E × E) : MvPowerSeries (E × E) ℝ :=
  fun d ↦ ∑ l : E,
    claimMat κ (∑ q : E × E, d q) p.1 l *
      MvPowerSeries.coeff d ((matrixVarMvPowerSeries E ^ (∑ q : E × E, d q)) l p.2)

/-- Unfolding identity for `rightGenMatMvPowerSeries`. -/
theorem rightGenMatMvPowerSeries_def {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (p : E × E) :
    rightGenMatMvPowerSeries κ p = fun d ↦ ∑ l : E,
      claimMat κ (∑ q : E × E, d q) p.1 l *
        MvPowerSeries.coeff d ((matrixVarMvPowerSeries E ^ (∑ q : E × E, d q)) l p.2) := by rfl

/-- Coefficient evaluation for `rightGenMatMvPowerSeries`. -/
@[simp, grind =]
theorem coeff_rightGenMatMvPowerSeries {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (p : E × E) (d : E × E →₀ ℕ) :
    MvPowerSeries.coeff d (rightGenMatMvPowerSeries κ p) =
      ∑ l : E, claimMat κ (∑ q : E × E, d q) p.1 l *
        MvPowerSeries.coeff d ((matrixVarMvPowerSeries E ^ (∑ q : E × E, d q)) l p.2) := by
  rw [MvPowerSeries.coeff_apply]; rfl

/-- Formal multivariate power series representing the $(p_1, p_2)$-entry of `leftGenMat κ`. -/
noncomputable def leftGenMatMvPowerSeries {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (p : E × E) : MvPowerSeries (E × E) ℝ :=
  fun d ↦ ∑ l : E,
    MvPowerSeries.coeff d ((matrixVarMvPowerSeries E ^ (∑ q : E × E, d q)) p.1 l) *
      claimMat κ (∑ q : E × E, d q) l p.2

/-- Unfolding identity for `leftGenMatMvPowerSeries`. -/
theorem leftGenMatMvPowerSeries_def {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (p : E × E) :
    leftGenMatMvPowerSeries κ p = fun d ↦ ∑ l : E,
      MvPowerSeries.coeff d ((matrixVarMvPowerSeries E ^ (∑ q : E × E, d q)) p.1 l) *
        claimMat κ (∑ q : E × E, d q) l p.2 := by rfl

/-- Coefficient evaluation for `leftGenMatMvPowerSeries`. -/
@[simp, grind =]
theorem coeff_leftGenMatMvPowerSeries {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (p : E × E) (d : E × E →₀ ℕ) :
    MvPowerSeries.coeff d (leftGenMatMvPowerSeries κ p) =
      ∑ l : E, MvPowerSeries.coeff d ((matrixVarMvPowerSeries E ^ (∑ q : E × E, d q)) p.1 l) *
        claimMat κ (∑ q : E × E, d q) l p.2 := by
  rw [MvPowerSeries.coeff_apply]; rfl

/-- The constant coefficient of `rightGenMatMvPowerSeries κ (i, j)` equals `claimMat κ 0 i j`. -/
@[simp, grind =]
theorem constantCoeff_rightGenMatMvPowerSeries {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (i j : E) :
    MvPowerSeries.constantCoeff (rightGenMatMvPowerSeries κ (i, j)) = claimMat κ 0 i j := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_rightGenMatMvPowerSeries]
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero, pow_zero]
  rw [Finset.sum_eq_single j]
  · simp [Matrix.one_apply_eq]
  · intro l _ hlj; simp [Matrix.one_apply_ne hlj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- The constant coefficient of `leftGenMatMvPowerSeries κ (i, j)` equals `claimMat κ 0 i j`. -/
@[simp, grind =]
theorem constantCoeff_leftGenMatMvPowerSeries {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (i j : E) :
    MvPowerSeries.constantCoeff (leftGenMatMvPowerSeries κ (i, j)) = claimMat κ 0 i j := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_leftGenMatMvPowerSeries]
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero, pow_zero]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply_eq]
  · intro l _ hli; simp [Matrix.one_apply_ne (Ne.symm hli)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private noncomputable def weightedMatrixPowSeries {E : Type*} [Fintype E] [DecidableEq E]
    (w : ℕ → ℝ) (a b : E) : MvPowerSeries (E × E) ℝ :=
  fun d ↦ w (∑ q : E × E, d q) *
    MvPowerSeries.coeff d ((matrixVarMvPowerSeries E ^ (∑ q : E × E, d q)) a b)

private lemma coeff_weightedMatrixPowSeries {E : Type*} [Fintype E] [DecidableEq E]
    (w : ℕ → ℝ) (a b : E) (d : E × E →₀ ℕ) :
    MvPowerSeries.coeff d (weightedMatrixPowSeries w a b) =
      w (∑ q : E × E, d q) *
        MvPowerSeries.coeff d ((matrixVarMvPowerSeries E ^ (∑ q : E × E, d q)) a b) := by
  rw [MvPowerSeries.coeff_apply]; rfl

private lemma constMatrix_pow_le {E : Type*} [Fintype E] [DecidableEq E]
    {s : ℝ} (hs0 : 0 ≤ s) :
    ∀ (m : ℕ) (a b : E),
      ((Matrix.of fun _ _ : E ↦ s) ^ m) a b ≤ (((Fintype.card E : ℝ) + 1) * s) ^ m
  | 0, a, b => by
    rw [pow_zero, pow_zero]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  | 1, _, _ => by
    rw [pow_one, pow_one, Matrix.of_apply]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card E)]
  | m + 2, a, b => by
    let r : ℝ := ((Fintype.card E : ℝ) + 1) * s
    have hr0 : 0 ≤ r := by positivity
    rw [pow_succ (Matrix.of fun _ _ : E ↦ s) (m + 1), Matrix.mul_apply]
    calc ∑ k : E, ((Matrix.of fun _ _ : E ↦ s) ^ (m + 1)) a k *
            (Matrix.of fun _ _ : E ↦ s) k b
        ≤ ∑ _ : E, r ^ (m + 1) * s := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (constMatrix_pow_le hs0 (m + 1) a k) hs0
      _ = r ^ (m + 1) * ((Fintype.card E : ℝ) * s) := by simp; ring
      _ ≤ r ^ (m + 1) * r := mul_le_mul_of_nonneg_left
          (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card E)]) (pow_nonneg hr0 _)
      _ = r ^ (m + 2) := (pow_succ r (m + 1)).symm

private lemma abs_matrix_pow_le_constMatrix_pow {E : Type*} [Fintype E] [DecidableEq E]
    {M : Matrix E E ℝ} {s : ℝ} (hs0 : 0 ≤ s) (hM : ∀ i j : E, |M i j| ≤ s) :
    ∀ (m : ℕ) (a b : E), |(M ^ m) a b| ≤ ((Matrix.of fun _ _ : E ↦ s) ^ m) a b
  | 0, a, b => by
    rw [pow_zero, pow_zero]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  | m + 1, a, b => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, Matrix.of_apply]
    exact mul_le_mul (abs_matrix_pow_le_constMatrix_pow hs0 hM m a k) (hM k b)
      (abs_nonneg _) ((abs_nonneg _).trans (abs_matrix_pow_le_constMatrix_pow hs0 hM m a k))

private lemma convergesOnPolydisk_weightedMatrixPowSeries {E : Type*} [Fintype E] [DecidableEq E]
    {w : ℕ → ℝ} (hw_nn : ∀ m, 0 ≤ w m) (hw_sum : Summable w) (a b : E) :
    let R : ℝ := (2 * ((Fintype.card E : ℝ) + 1))⁻¹
    ConvergesOnPolydisk (weightedMatrixPowSeries w a b) R ∧
      ∀ M : Matrix E E ℝ, InPolydisk R M →
        Summable (fun m : ℕ ↦ w m * (M ^ m) a b) ∧
          evalMatrixMvPowerSeries (weightedMatrixPowSeries w a b) M =
            ∑' m : ℕ, w m * (M ^ m) a b := by
  intro R
  have hN1_pos : 0 < (Fintype.card E : ℝ) + 1 := by positivity
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hR_mul : ((Fintype.card E : ℝ) + 1) * R = 1 / 2 := by
    dsimp [R]; field_simp
  have hdouble : ∀ {s : ℝ}, 0 ≤ s → s < R →
      Summable fun md : ℕ × (E × E →₀ ℕ) ↦
        w md.1 * (MvPowerSeries.coeff md.2 ((matrixVarMvPowerSeries E ^ md.1) a b) *
          s ^ md.2.degree) := by
    intro s hs0 hsR
    let S : Matrix E E ℝ := Matrix.of fun _ _ ↦ s
    let r : ℝ := ((Fintype.card E : ℝ) + 1) * s
    have hr0 : 0 ≤ r := by positivity
    have hr_lt_half : r < 1 / 2 := by dsimp [r]; nlinarith
    have hs_lt_one : s < 1 := by dsimp [r] at hr_lt_half; nlinarith
    have hS_in : InPolydisk 1 S := (inPolydisk_def 1 S).mpr fun _ _ ↦ by
      simpa [S, abs_of_nonneg hs0] using hs_lt_one
    have hmon_S : ∀ d : E × E →₀ ℕ, matrixMonomial d S = s ^ d.degree := fun d ↦ by
      rw [matrixMonomial_def, degree_eq_sum_univ]
      have hpow : ∀ u : Finset (E × E), (∏ q ∈ u, s ^ d q) = s ^ (∑ q ∈ u, d q) := fun u ↦ by
        induction u using Finset.induction_on with
        | empty => simp
        | insert x u hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, pow_add, ih]
      simpa [S] using hpow Finset.univ
    have hrow : ∀ m : ℕ,
        HasSum (fun d : E × E →₀ ℕ ↦
          w m * (MvPowerSeries.coeff d ((matrixVarMvPowerSeries E ^ m) a b) * s ^ d.degree))
          (w m * (S ^ m) a b) := fun m ↦ by
      obtain ⟨hm_conv, hm_eval⟩ := convergesOnPolydisk_matrixVar_pow zero_lt_one m a b
      have hs_m := (summable_eval_of_inPolydisk hm_conv hS_in).of_norm.hasSum
      rw [← evalMatrixMvPowerSeries_def, hm_eval S hS_in] at hs_m
      simp_rw [hmon_S] at hs_m
      exact hs_m.mul_left (w m)
    rw [summable_prod_of_nonneg fun md ↦ mul_nonneg (hw_nn md.1)
      (mul_nonneg (coeff_matrixVar_pow_nonneg_and_homog md.1 a b md.2).1 (pow_nonneg hs0 _))]
    refine ⟨fun m ↦ (hrow m).summable, ?_⟩
    simp_rw [fun m ↦ (hrow m).tsum_eq]
    refine Summable.of_nonneg_of_le
      (fun m ↦ by
        rw [← (hrow m).tsum_eq]
        exact tsum_nonneg fun d ↦ mul_nonneg (hw_nn m)
          (mul_nonneg (coeff_matrixVar_pow_nonneg_and_homog m a b d).1 (pow_nonneg hs0 _)))
      (fun m ↦ ?_) hw_sum
    have hle1 : (S ^ m) a b ≤ 1 :=
      (constMatrix_pow_le hs0 m a b).trans (pow_le_one₀ hr0 (by linarith))
    exact mul_le_of_le_one_right (hw_nn m) hle1
  have hconv : ConvergesOnPolydisk (weightedMatrixPowSeries w a b) R := by
    rw [convergesOnPolydisk_def]
    refine ⟨hR_pos, fun s hs0 hsR ↦ ?_⟩
    have hswap := ((summable_prod_of_nonneg (f := fun dm : (E × E →₀ ℕ) × ℕ ↦
        w dm.2 * (MvPowerSeries.coeff dm.1 ((matrixVarMvPowerSeries E ^ dm.2) a b) *
          s ^ dm.1.degree))
      (fun dm ↦ mul_nonneg (hw_nn dm.2)
        (mul_nonneg (coeff_matrixVar_pow_nonneg_and_homog dm.2 a b dm.1).1
          (pow_nonneg hs0 _)))).mp (hdouble hs0 hsR).prod_symm).2
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hs0 _)) (fun d ↦ ?_) hswap
    rw [tsum_eq_single (∑ q : E × E, d q)]
    · have hnn : 0 ≤ MvPowerSeries.coeff d (weightedMatrixPowSeries w a b) := by
        rw [coeff_weightedMatrixPowSeries]
        exact mul_nonneg (hw_nn _) (coeff_matrixVar_pow_nonneg_and_homog _ a b d).1
      rw [abs_of_nonneg hnn, coeff_weightedMatrixPowSeries, mul_assoc]
    · intro m hm
      rw [(coeff_matrixVar_pow_nonneg_and_homog m a b d).2 (Ne.symm hm), zero_mul, mul_zero]
  refine ⟨hconv, fun M hM ↦ ?_⟩
  have hM_lt : ∀ i j : E, |M i j| < R := (inPolydisk_def R M).mp hM
  let hne : (Finset.univ : Finset (E × E)).Nonempty := ⟨(a, b), Finset.mem_univ _⟩
  let s : ℝ := Finset.univ.sup' hne fun p : E × E ↦ |M p.1 p.2|
  have hs0 : 0 ≤ s := (abs_nonneg _).trans
    (Finset.le_sup' (f := fun p : E × E ↦ |M p.1 p.2|) (Finset.mem_univ (a, b)))
  have hsR : s < R := (Finset.sup'_lt_iff hne).mpr fun p _ ↦ hM_lt p.1 p.2
  have hMs : ∀ i j : E, |M i j| ≤ s :=
    fun i j ↦ Finset.le_sup' (f := fun p : E × E ↦ |M p.1 p.2|) (Finset.mem_univ (i, j))
  have hr_lt_one : ((Fintype.card E : ℝ) + 1) * s < 1 := by nlinarith
  have hm_sum : Summable fun m : ℕ ↦ w m * (M ^ m) a b := by
    refine Summable.of_norm_bounded hw_sum fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn m)]
    have hpow_le : |(M ^ m) a b| ≤ 1 :=
      ((abs_matrix_pow_le_constMatrix_pow hs0 hMs m a b).trans
        (constMatrix_pow_le hs0 m a b)).trans (pow_le_one₀ (by positivity) hr_lt_one.le)
    exact mul_le_of_le_one_right (hw_nn m) hpow_le
  let term : ℕ × (E × E →₀ ℕ) → ℝ := fun md ↦
    w md.1 * (MvPowerSeries.coeff md.2 ((matrixVarMvPowerSeries E ^ md.1) a b) *
      matrixMonomial md.2 M)
  have hterm_norm : Summable fun md : ℕ × (E × E →₀ ℕ) ↦ ‖term md‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun md ↦ ?_) (hdouble hs0 hsR)
    dsimp only [term]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw_nn md.1),
      abs_of_nonneg (coeff_matrixVar_pow_nonneg_and_homog md.1 a b md.2).1]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_matrixMonomial_le_pow md.2 hs0 hMs)
        (coeff_matrixVar_pow_nonneg_and_homog md.1 a b md.2).1)
      (hw_nn md.1)
  have hrow_M : ∀ m : ℕ, (∑' d : E × E →₀ ℕ, term (m, d)) = w m * (M ^ m) a b := fun m ↦ by
    dsimp only [term]
    rw [tsum_mul_left, ← evalMatrixMvPowerSeries_def,
      (convergesOnPolydisk_matrixVar_pow hR_pos m a b).2 M hM]
  have hcol_M : ∀ d : E × E →₀ ℕ,
      (∑' m : ℕ, term (m, d)) =
        MvPowerSeries.coeff d (weightedMatrixPowSeries w a b) * matrixMonomial d M := fun d ↦ by
    dsimp only [term]
    rw [tsum_eq_single (∑ q : E × E, d q)]
    · rw [coeff_weightedMatrixPowSeries, mul_assoc]
    · intro m hm
      rw [(coeff_matrixVar_pow_nonneg_and_homog m a b d).2 (Ne.symm hm), zero_mul, mul_zero]
  refine ⟨hm_sum, ?_⟩
  rw [evalMatrixMvPowerSeries_def]
  simp_rw [← hcol_M, ← hrow_M]
  exact Summable.tsum_comm (f := fun m d ↦ term (m, d)) hterm_norm.of_norm

private lemma convergesOnPolydisk_finset_sum {ι E : Type*} [Fintype E]
    (s : Finset ι) {f : ι → MvPowerSeries (E × E) ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ i ∈ s, ConvergesOnPolydisk (f i) R) :
    ConvergesOnPolydisk (∑ i ∈ s, f i) R ∧
      ∀ M : Matrix E E ℝ, InPolydisk R M →
        evalMatrixMvPowerSeries (∑ i ∈ s, f i) M =
          ∑ i ∈ s, evalMatrixMvPowerSeries (f i) M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using convergesOnPolydisk_C 0 hR, fun _ _ ↦ ?_⟩
    simp [evalMatrixMvPowerSeries_def]
  | insert a s ha ih =>
    obtain ⟨hs_conv, hs_eval⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_conv := hf a (Finset.mem_insert_self a s)
    refine ⟨by rw [Finset.sum_insert ha]; exact convergesOnPolydisk_add ha_conv hs_conv,
      fun M hM ↦ ?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      evalMatrixMvPowerSeries_add ha_conv hs_conv hM, hs_eval M hM]

/-- On the open matrix polydisk of radius $R = (2(|E| + 1))^{-1}$, every entry series
`rightGenMatMvPowerSeries κ p` converges absolutely and evaluates to `rightGenMat κ M`. -/
theorem convergesOnPolydisk_rightGenMatMvPowerSeries {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) :
    let R : ℝ := (2 * ((Fintype.card E : ℝ) + 1))⁻¹
    0 < R ∧
      (∀ p : E × E, ConvergesOnPolydisk (rightGenMatMvPowerSeries κ p) R) ∧
      ∀ M : Matrix E E ℝ, InPolydisk R M → ∀ i j : E,
        rightGenMat κ M i j = evalMatrixMvPowerSeries (rightGenMatMvPowerSeries κ (i, j)) M := by
  intro R
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hsum_eq : ∀ p : E × E, rightGenMatMvPowerSeries κ p =
      ∑ l : E, weightedMatrixPowSeries (fun m ↦ claimMat κ m p.1 l) l p.2 := fun p ↦ by
    ext d; rw [coeff_rightGenMatMvPowerSeries, map_sum]; rfl
  refine ⟨hR_pos, fun p ↦ ?_, fun M hM i j ↦ ?_⟩
  · rw [hsum_eq p]
    exact (convergesOnPolydisk_finset_sum Finset.univ hR_pos fun l _ ↦
      (convergesOnPolydisk_weightedMatrixPowSeries
        (fun m ↦ claimMat_nonneg κ m p.1 l) (summable_claimMat κ p.1 l) l p.2).1).1
  · rw [hsum_eq (i, j), (convergesOnPolydisk_finset_sum Finset.univ hR_pos fun l _ ↦
      (convergesOnPolydisk_weightedMatrixPowSeries
        (fun m ↦ claimMat_nonneg κ m i l) (summable_claimMat κ i l) l j).1).2 M hM]
    have hl := fun l : E ↦ (convergesOnPolydisk_weightedMatrixPowSeries
      (fun m ↦ claimMat_nonneg κ m i l) (summable_claimMat κ i l) l j).2 M hM
    simp_rw [fun l ↦ (hl l).2]
    rw [← Summable.tsum_finsetSum fun l _ ↦ (hl l).1, rightGenMat_apply]; rfl

/-- On the open matrix polydisk of radius $R = (2(|E| + 1))^{-1}$, every entry series
`leftGenMatMvPowerSeries κ p` converges absolutely and evaluates to `leftGenMat κ M`. -/
theorem convergesOnPolydisk_leftGenMatMvPowerSeries {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) :
    let R : ℝ := (2 * ((Fintype.card E : ℝ) + 1))⁻¹
    0 < R ∧
      (∀ p : E × E, ConvergesOnPolydisk (leftGenMatMvPowerSeries κ p) R) ∧
      ∀ M : Matrix E E ℝ, InPolydisk R M → ∀ i j : E,
        leftGenMat κ M i j = evalMatrixMvPowerSeries (leftGenMatMvPowerSeries κ (i, j)) M := by
  intro R
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hsum_eq : ∀ p : E × E, leftGenMatMvPowerSeries κ p =
      ∑ l : E, weightedMatrixPowSeries (fun m ↦ claimMat κ m l p.2) p.1 l := fun p ↦ by
    ext d; rw [coeff_leftGenMatMvPowerSeries, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  refine ⟨hR_pos, fun p ↦ ?_, fun M hM i j ↦ ?_⟩
  · rw [hsum_eq p]
    exact (convergesOnPolydisk_finset_sum Finset.univ hR_pos fun l _ ↦
      (convergesOnPolydisk_weightedMatrixPowSeries
        (fun m ↦ claimMat_nonneg κ m l p.2) (summable_claimMat κ l p.2) p.1 l).1).1
  · rw [hsum_eq (i, j), (convergesOnPolydisk_finset_sum Finset.univ hR_pos fun l _ ↦
      (convergesOnPolydisk_weightedMatrixPowSeries
        (fun m ↦ claimMat_nonneg κ m l j) (summable_claimMat κ l j) i l).1).2 M hM]
    have hl := fun l : E ↦ (convergesOnPolydisk_weightedMatrixPowSeries
      (fun m ↦ claimMat_nonneg κ m l j) (summable_claimMat κ l j) i l).2 M hM
    simp_rw [fun l ↦ (hl l).2]
    rw [← Summable.tsum_finsetSum fun l _ ↦ (hl l).1, leftGenMat_apply]
    exact tsum_congr fun m ↦ Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- Univariate formal power series representing the $(p_1, p_2)$-entry of `lundbergG κ v`. -/
noncomputable def lundbergGPowerSeries {E : Type*} [Fintype E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] (κ : E → PMF (ℕ × E)) (p : E × E) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ upperHitProb κ n 1 p.1 p.2

/-- Unfolding identity for `lundbergGPowerSeries`. -/
theorem lundbergGPowerSeries_def {E : Type*} [Fintype E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] (κ : E → PMF (ℕ × E)) (p : E × E) :
    lundbergGPowerSeries κ p = PowerSeries.mk fun n ↦ upperHitProb κ n 1 p.1 p.2 := by rfl

/-- Coefficient evaluation for `lundbergGPowerSeries`. -/
@[simp, grind =]
theorem coeff_lundbergGPowerSeries {E : Type*} [Fintype E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] (κ : E → PMF (ℕ × E)) (p : E × E) (n : ℕ) :
    PowerSeries.coeff n (lundbergGPowerSeries κ p) = upperHitProb κ n 1 p.1 p.2 :=
  PowerSeries.coeff_mk n _

/-- `lundbergGPowerSeries κ p` has zero constant coefficient, converges on $(-1, 1)$, and evaluates
entrywise to `lundbergG κ v`. -/
theorem univariateConvergesOn_lundbergGPowerSeries {E : Type*} [Fintype E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] (κ : E → PMF (ℕ × E)) :
    (∀ p : E × E, PowerSeries.constantCoeff (lundbergGPowerSeries κ p) = 0) ∧
      (∀ p : E × E, UnivariateConvergesOn (lundbergGPowerSeries κ p) 1) ∧
      ∀ v : ℝ, |v| < 1 → ∀ i j : E,
        lundbergG κ v i j = evalUnivariate (lundbergGPowerSeries κ (i, j)) v := by
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun v _ i j ↦ ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_lundbergGPowerSeries,
      upperHitProb_eq_zero_of_lt κ Nat.zero_lt_one, Matrix.zero_apply]
  · rw [univariateConvergesOn_def]
    refine ⟨zero_lt_one, fun s hs0 hs1 ↦ ?_⟩
    have hsum1 : Summable fun n : ℕ ↦ upperHitProb κ n 1 p.1 p.2 := by
      simpa using summable_upperHitProb_mul_pow κ ⟨zero_le_one, le_rfl⟩ 1 p.1 p.2
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hs0 _))
      (fun n ↦ ?_) hsum1
    rw [coeff_lundbergGPowerSeries, abs_of_nonneg (upperHitProb_nonneg κ n 1 p.1 p.2)]
    exact mul_le_of_le_one_right (upperHitProb_nonneg κ n 1 p.1 p.2) (pow_le_one₀ hs0 hs1.le)
  · rw [lundbergG_apply, evalUnivariate_def]; simp_rw [coeff_lundbergGPowerSeries]

/-- Univariate formal power series representing the $(p_1, p_2)$-entry of
`lundbergR κ π hπ hπ_pos v`. -/
noncomputable def lundbergRPowerSeries {E : Type*} [Fintype E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] (κ : E → PMF (ℕ × E)) (π : PMF E)
    (hπ : IsStationary κ π) (hπ_pos : ∀ i : E, 0 < pmfVec π i) (p : E × E) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦
    (pmfVec π p.2 / pmfVec π p.1) * upperHitProb (revKernel κ π hπ hπ_pos) n 1 p.2 p.1

/-- Unfolding identity for `lundbergRPowerSeries`. -/
theorem lundbergRPowerSeries_def {E : Type*} [Fintype E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] (κ : E → PMF (ℕ × E)) (π : PMF E)
    (hπ : IsStationary κ π) (hπ_pos : ∀ i : E, 0 < pmfVec π i) (p : E × E) :
    lundbergRPowerSeries κ π hπ hπ_pos p =
      PowerSeries.mk fun n ↦ (pmfVec π p.2 / pmfVec π p.1) *
        upperHitProb (revKernel κ π hπ hπ_pos) n 1 p.2 p.1 := by rfl

/-- Coefficient evaluation for `lundbergRPowerSeries`. -/
@[simp, grind =]
theorem coeff_lundbergRPowerSeries {E : Type*} [Fintype E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] (κ : E → PMF (ℕ × E)) (π : PMF E)
    (hπ : IsStationary κ π) (hπ_pos : ∀ i : E, 0 < pmfVec π i) (p : E × E) (n : ℕ) :
    PowerSeries.coeff n (lundbergRPowerSeries κ π hπ hπ_pos p) =
      (pmfVec π p.2 / pmfVec π p.1) * upperHitProb (revKernel κ π hπ hπ_pos) n 1 p.2 p.1 :=
  PowerSeries.coeff_mk n _

/-- `lundbergRPowerSeries κ π hπ hπ_pos p` has zero constant coefficient, converges on $(-1, 1)$,
and evaluates entrywise to `lundbergR κ π hπ hπ_pos v`. -/
theorem univariateConvergesOn_lundbergRPowerSeries {E : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E] (κ : E → PMF (ℕ × E)) (π : PMF E)
    (hπ : IsStationary κ π) (hπ_pos : ∀ i : E, 0 < pmfVec π i) :
    (∀ p : E × E, PowerSeries.constantCoeff (lundbergRPowerSeries κ π hπ hπ_pos p) = 0) ∧
      (∀ p : E × E, UnivariateConvergesOn (lundbergRPowerSeries κ π hπ hπ_pos p) 1) ∧
      ∀ v : ℝ, |v| < 1 → ∀ i j : E,
        lundbergR κ π hπ hπ_pos v i j =
          evalUnivariate (lundbergRPowerSeries κ π hπ hπ_pos (i, j)) v := by
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun v _ i j ↦ ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_lundbergRPowerSeries,
      upperHitProb_eq_zero_of_lt _ Nat.zero_lt_one, Matrix.zero_apply, mul_zero]
  · rw [univariateConvergesOn_def]
    refine ⟨zero_lt_one, fun s hs0 hs1 ↦ ?_⟩
    have hs := summable_upperHitProb_mul_pow (revKernel κ π hπ hπ_pos)
      ⟨zero_le_one, le_rfl⟩ 1 p.2 p.1
    have hsum1 : Summable fun n : ℕ ↦
        (pmfVec π p.2 / pmfVec π p.1) * upperHitProb (revKernel κ π hπ hπ_pos) n 1 p.2 p.1 := by
      simpa using hs.mul_left (pmfVec π p.2 / pmfVec π p.1)
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hs0 _))
      (fun n ↦ ?_) hsum1
    have hnn_term : 0 ≤ (pmfVec π p.2 / pmfVec π p.1) *
        upperHitProb (revKernel κ π hπ hπ_pos) n 1 p.2 p.1 :=
      mul_nonneg (div_nonneg (pmfVec_nonneg π p.2) (hπ_pos p.1).le)
        (upperHitProb_nonneg _ n 1 p.2 p.1)
    rw [coeff_lundbergRPowerSeries, abs_of_nonneg hnn_term]
    exact mul_le_of_le_one_right hnn_term (pow_le_one₀ hs0 hs1.le)
  · rw [lundbergR_apply, lundbergG_apply, evalUnivariate_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_; rw [coeff_lundbergRPowerSeries]; ring

end ConvergentPowerSeries

/-! ### 3. Scalar Good–Lagrange expansion for `lundbergG` and sharpness counterexamples -/

section ScalarLagrangeAndCounterexamples

private lemma convergesOnPolydisk_mono_of_le {E : Type*}
    {P : MvPowerSeries (E × E) ℝ} {r R : ℝ} (hr : 0 < r) (hle : r ≤ R)
    (hP : ConvergesOnPolydisk P R) : ConvergesOnPolydisk P r := by
  rw [convergesOnPolydisk_def] at hP ⊢
  exact ⟨hr, fun s hs0 hsr ↦ hP.2 s hs0 (lt_of_lt_of_le hsr hle)⟩

private lemma inPolydisk_mono_of_le {E : Type*} {r R : ℝ} (hle : r ≤ R) {M : Matrix E E ℝ}
    (hM : InPolydisk r M) : InPolydisk R M := by
  rw [inPolydisk_def] at hM ⊢
  exact fun i j ↦ lt_of_lt_of_le (hM i j) hle

/-- **Local multivariate Good–Lagrange expansion for `lundbergG κ`**: under $\lambda_{ij}(0) > 0$
for all $i, j \in E$, if $f$ is represented by a convergent multivariate power series $F$ on a
polydisk of radius $R > 0$ around $0$, then there exists $0 < \delta \le 1$ such that
$\sum_{n=0}^\infty v^n \,\mathrm{lagrangeRho}\,\kappa\,f\,n = f(\mathbf{G}_v)$ for
$|v| < \delta$. -/
theorem lundbergG_lagrange_expansion_local {E : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j)
    {f : Matrix E E ℝ → ℝ} {F : MvPowerSeries (E × E) ℝ} {R : ℝ}
    (hR : 0 < R) (hF_conv : ConvergesOnPolydisk F R)
    (hf_eval : ∀ M, InPolydisk R M → f M = evalMatrixMvPowerSeries F M) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ v : ℝ, |v| < δ →
      HasSum (fun n : ℕ ↦ v ^ n * lagrangeRho κ f n) (f (lundbergG κ v)) := by
  obtain ⟨hRφ_pos, hφ_conv, hφ_eval⟩ := convergesOnPolydisk_rightGenMatMvPowerSeries κ
  obtain ⟨hg0, hg_conv, hG_eval⟩ := univariateConvergesOn_lundbergGPowerSeries κ
  let R₀ : ℝ := min R ((2 * ((Fintype.card E : ℝ) + 1))⁻¹)
  have hR₀_pos : 0 < R₀ := lt_min hR hRφ_pos
  have hφ0 : ∀ p : E × E, MvPowerSeries.constantCoeff (rightGenMatMvPowerSeries κ p) ≠ 0 :=
    fun p ↦ by rw [constantCoeff_rightGenMatMvPowerSeries]; exact (h0 p.1 p.2).ne'
  obtain ⟨_, δ, hδ_pos, hδ_le, _, hsum⟩ := analytic_good_lagrange_local hR₀_pos
    (convergesOnPolydisk_mono_of_le hR₀_pos (min_le_left _ _) hF_conv)
    (fun M hM ↦ hf_eval M (inPolydisk_mono_of_le (min_le_left _ _) hM))
    (fun p ↦ convergesOnPolydisk_mono_of_le hR₀_pos (min_le_right _ _) (hφ_conv p))
    (fun M hM i j ↦ hφ_eval M (inPolydisk_mono_of_le (min_le_right _ _) hM) i j)
    hφ0 zero_lt_one hg0 hg_conv hG_eval zero_lt_one
    (fun v hv0 hv1 ↦ lundbergG_eq_smul_rightGenMat κ ⟨hv0, hv1.le⟩)
  simp_rw [← lagrangeRho_def] at hsum
  exact ⟨δ, hδ_pos, hδ_le, hsum⟩

/-- **Global multivariate Good–Lagrange expansion on `[0, 1]` for `lundbergG κ`**: under
$\lambda_{ij}(0) > 0$ for all $i, j \in E$ and polydisk analyticity of $f$ at $0$, if
$f(\mathbf{G}_v) = \sum_{n=0}^\infty v^n c_n$ on $v \in [0, 1]$ with $\sum_{n=0}^\infty |c_n| <
\infty$, then $c_n = \mathrm{lagrangeRho}\,\kappa\,f\,n$ for all $n \in \mathbb{N}$ and the
Good–Lagrange series sums to $f(\mathbf{G}_v)$ throughout $[0, 1]$. -/
theorem lundbergG_lagrange_expansion_on_Icc {E : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ i j : E, 0 < claimMat κ 0 i j)
    {f : Matrix E E ℝ → ℝ} {F : MvPowerSeries (E × E) ℝ} {R : ℝ}
    (hR : 0 < R) (hF_conv : ConvergesOnPolydisk F R)
    (hf_eval : ∀ M, InPolydisk R M → f M = evalMatrixMvPowerSeries F M)
    {c : ℕ → ℝ} (hc_sum : Summable fun n : ℕ ↦ |c n|)
    (hc_eval : ∀ v ∈ Set.Icc (0 : ℝ) 1, HasSum (fun n : ℕ ↦ v ^ n * c n) (f (lundbergG κ v))) :
    (∀ n : ℕ, c n = lagrangeRho κ f n) ∧
      ∀ v ∈ Set.Icc (0 : ℝ) 1,
        HasSum (fun n : ℕ ↦ v ^ n * lagrangeRho κ f n) (f (lundbergG κ v)) := by
  obtain ⟨hRφ_pos, hφ_conv, hφ_eval⟩ := convergesOnPolydisk_rightGenMatMvPowerSeries κ
  obtain ⟨hg0, hg_conv, hG_eval⟩ := univariateConvergesOn_lundbergGPowerSeries κ
  let R₀ : ℝ := min R ((2 * ((Fintype.card E : ℝ) + 1))⁻¹)
  have hR₀_pos : 0 < R₀ := lt_min hR hRφ_pos
  have hφ0 : ∀ p : E × E, MvPowerSeries.constantCoeff (rightGenMatMvPowerSeries κ p) ≠ 0 :=
    fun p ↦ by rw [constantCoeff_rightGenMatMvPowerSeries]; exact (h0 p.1 p.2).ne'
  obtain ⟨hc_eq, hsum⟩ := analytic_good_lagrange_on_Icc hR₀_pos
    (convergesOnPolydisk_mono_of_le hR₀_pos (min_le_left _ _) hF_conv)
    (fun M hM ↦ hf_eval M (inPolydisk_mono_of_le (min_le_left _ _) hM))
    (fun p ↦ convergesOnPolydisk_mono_of_le hR₀_pos (min_le_right _ _) (hφ_conv p))
    (fun M hM i j ↦ hφ_eval M (inPolydisk_mono_of_le (min_le_right _ _) hM) i j)
    hφ0 zero_lt_one hg0 hg_conv hG_eval zero_lt_one
    (fun v hv0 hv1 ↦ lundbergG_eq_smul_rightGenMat κ ⟨hv0, hv1.le⟩) hc_sum hc_eval
  simp_rw [← lagrangeRho_def] at hc_eq hsum
  exact ⟨hc_eq, hsum⟩

/-- Two-state Markov binomial counterexample to unguarded meromorphicity at $0$: for
`twoStateClaimLaw` (satisfying $\lambda_{ij}(0) > 0$ and $\det \boldsymbol{\Lambda}(0) \neq 0$) and
$f(M) = (M_{00}^2)^{-1}$ (pole at $0$), no coefficients $\rho : \mathbb{N} \to \mathbb{R}$ and
$\delta > 0$ satisfy $\sum_{n=0}^\infty v^n \rho(n) = f(\mathbf{G}_v)$ on $(0, \delta)$. -/
theorem not_exists_power_series_lundbergG_pole_at_zero :
    let f : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun M ↦ (M 0 0 ^ 2)⁻¹
    (∀ M : Matrix (Fin 2) (Fin 2) ℝ, 0 ≤ f M) ∧
      ¬ ∃ (ρ : ℕ → ℝ) (δ : ℝ), 0 < δ ∧
        ∀ v ∈ Set.Ioo (0 : ℝ) δ,
          HasSum (fun n : ℕ ↦ v ^ n * ρ n) (f (lundbergG twoStateClaimLaw v)) := by
  intro f
  refine ⟨fun M ↦ inv_nonneg.mpr (sq_nonneg _), ?_⟩
  rintro ⟨ρ, δ, hδ, hsum⟩
  let δ₁ : ℝ := min δ 1
  have hδ₁ : 0 < δ₁ := lt_min hδ zero_lt_one
  let v₁ : ℝ := δ₁ / 2
  have hv₁_pos : 0 < v₁ := half_pos hδ₁
  have hsum_v₁ : Summable fun n : ℕ ↦ |ρ n| * v₁ ^ n := by
    let v₂ : ℝ := 3 * δ₁ / 4
    have hv₂_def : v₂ = 3 * δ₁ / 4 := rfl
    have hv₁_def : v₁ = δ₁ / 2 := rfl
    have hv₂_pos : 0 < v₂ := by linarith
    have hv₂_lt_δ₁ : v₂ < δ₁ := by linarith
    have hv₂_mem : v₂ ∈ Set.Ioo (0 : ℝ) δ := ⟨hv₂_pos, hv₂_lt_δ₁.trans_le (min_le_left _ _)⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((hsum v₂ hv₂_mem).summable.tendsto_atTop_zero.eventually
        (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one))
    let r : ℝ := v₁ / v₂
    have hr_nn : 0 ≤ r := div_nonneg hv₁_pos.le hv₂_pos.le
    have hr_lt1 : r < 1 := (div_lt_one hv₂_pos).mpr (by linarith)
    refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ ↦ r ^ n)
      (summable_geometric_of_lt_one hr_nn hr_lt1) ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hdist : dist (v₂ ^ n * ρ n) 0 < 1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (pow_pos hv₂_pos n)] at hdist
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hv₁_pos.le n))]
    have hv₁_eq : v₁ ^ n = r ^ n * v₂ ^ n := by rw [← mul_pow, div_mul_cancel₀ _ hv₂_pos.ne']
    rw [hv₁_eq]
    calc |ρ n| * (r ^ n * v₂ ^ n) = r ^ n * (v₂ ^ n * |ρ n|) := by ring
      _ ≤ r ^ n * 1 := mul_le_mul_of_nonneg_left hdist.le (pow_nonneg hr_nn n)
      _ = r ^ n := mul_one _
  let M_bound : ℝ := ∑' n : ℕ, |ρ n| * v₁ ^ n
  have hM_nn : 0 ≤ M_bound :=
    tsum_nonneg fun n ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hv₁_pos.le n)
  let v₀ : ℝ := min (v₁ / 2) (1 / (M_bound + 2))
  have hv₀_pos : 0 < v₀ := lt_min (half_pos hv₁_pos) (div_pos zero_lt_one (by linarith))
  have hv₀_le_v₁ : v₀ ≤ v₁ := (min_le_left _ _).trans (half_lt_self hv₁_pos).le
  have hv₀_lt_δ₁ : v₀ < δ₁ := lt_of_le_of_lt hv₀_le_v₁ (half_lt_self hδ₁)
  have hv₀_le_one : v₀ ≤ 1 := (hv₀_lt_δ₁.trans_le (min_le_right _ _)).le
  have hv₀_mem : v₀ ∈ Set.Ioo (0 : ℝ) δ := ⟨hv₀_pos, hv₀_lt_δ₁.trans_le (min_le_left _ _)⟩
  have hG_pos : 0 < lundbergG twoStateClaimLaw v₀ 0 0 := by
    have h1_le := (summable_upperHitProb_mul_pow twoStateClaimLaw ⟨hv₀_pos.le, hv₀_le_one⟩
      1 0 0).le_tsum 1 fun k _ ↦
        mul_nonneg (pow_nonneg hv₀_pos.le k) (upperHitProb_nonneg _ k 1 0 0)
    rw [pow_one, upperHitProb_one_one] at h1_le
    exact lt_of_lt_of_le (mul_pos hv₀_pos (twoStateClaimLaw_properties.1 0 0)) h1_le
  have hG_le_v₀ : lundbergG twoStateClaimLaw v₀ 0 0 ≤ v₀ := by
    rw [lundbergG_apply]
    have hterm_le : ∀ n : ℕ, v₀ ^ n * upperHitProb twoStateClaimLaw n 1 0 0 ≤
        v₀ * ∑ j : Fin 2, upperHitProb twoStateClaimLaw n 1 0 j := fun n ↦ by
      cases n with
      | zero =>
        have h00 : upperHitProb twoStateClaimLaw 0 1 0 0 = 0 := by
          rw [upperHitProb_eq_zero_of_lt _ Nat.zero_lt_one, Matrix.zero_apply]
        rw [h00, mul_zero]
        exact mul_nonneg hv₀_pos.le (Finset.sum_nonneg fun j _ ↦ upperHitProb_nonneg _ 0 1 0 j)
      | succ k =>
        have hpow_le : v₀ ^ (k + 1) ≤ v₀ := by
          rw [pow_succ']
          exact mul_le_of_le_one_right hv₀_pos.le (pow_le_one₀ hv₀_pos.le hv₀_le_one)
        exact mul_le_mul hpow_le (Finset.single_le_sum
          (fun j _ ↦ upperHitProb_nonneg _ (k + 1) 1 0 j) (Finset.mem_univ 0))
          (upperHitProb_nonneg _ (k + 1) 1 0 0) hv₀_pos.le
    calc ∑' n : ℕ, v₀ ^ n * upperHitProb twoStateClaimLaw n 1 0 0
        ≤ ∑' n : ℕ, v₀ * ∑ j : Fin 2, upperHitProb twoStateClaimLaw n 1 0 j :=
          (summable_upperHitProb_mul_pow twoStateClaimLaw
            ⟨hv₀_pos.le, hv₀_le_one⟩ 1 0 0).tsum_le_tsum hterm_le
            ((summable_sum_upperHitProb twoStateClaimLaw 1 0).mul_left v₀)
      _ = v₀ * ∑' n : ℕ, ∑ j : Fin 2, upperHitProb twoStateClaimLaw n 1 0 j := tsum_mul_left
      _ ≤ v₀ * 1 := mul_le_mul_of_nonneg_left
          (tsum_sum_upperHitProb_le_one twoStateClaimLaw 1 0) hv₀_pos.le
      _ = v₀ := mul_one v₀
  have hval : (∑' n : ℕ, v₀ ^ n * ρ n) = (lundbergG twoStateClaimLaw v₀ 0 0 ^ 2)⁻¹ :=
    (hsum v₀ hv₀_mem).tsum_eq
  have hle_M : (lundbergG twoStateClaimLaw v₀ 0 0 ^ 2)⁻¹ ≤ M_bound := by
    rw [← hval]
    have hnorm_sum : Summable fun n : ℕ ↦ ‖v₀ ^ n * ρ n‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_v₁
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hv₀_pos n), mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv₀_pos.le hv₀_le_v₁ n) (abs_nonneg _)
    exact (Real.le_norm_self _).trans ((norm_tsum_le_tsum_norm hnorm_sum).trans
      (hnorm_sum.tsum_le_tsum (fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hv₀_pos n), mul_comm]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hv₀_pos.le hv₀_le_v₁ n) (abs_nonneg _)) hsum_v₁))
  have hv₀_inv_le : (v₀ ^ 2)⁻¹ ≤ (lundbergG twoStateClaimLaw v₀ 0 0 ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos hG_pos 2) (pow_le_pow_left₀ hG_pos.le hG_le_v₀ 2)
  have hv₀_le_inv : v₀ ≤ 1 / (M_bound + 2) := min_le_right _ _
  have hsq_le : v₀ ^ 2 ≤ 1 / (M_bound + 2) := by
    calc v₀ ^ 2 = v₀ * v₀ := sq v₀
      _ ≤ v₀ * 1 := mul_le_mul_of_nonneg_left hv₀_le_one hv₀_pos.le
      _ ≤ 1 / (M_bound + 2) := by linarith
  have hinv_ge : M_bound + 2 ≤ (v₀ ^ 2)⁻¹ := by
    simpa [one_div_one_div] using one_div_le_one_div_of_le (pow_pos hv₀_pos 2) hsq_le
  linarith

private lemma powerSeries_coeff_pow_eq_zero_of_lt {h : PowerSeries ℝ}
    (hh0 : PowerSeries.constantCoeff h = 0) :
    ∀ (m k : ℕ), k < m → PowerSeries.coeff k (h ^ m) = 0
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, k, hk => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [Finset.mem_antidiagonal] at hpq
    by_cases hpq2 : pq.2 = 0
    · rw [hpq2, PowerSeries.coeff_zero_eq_constantCoeff, hh0, mul_zero]
    · rw [powerSeries_coeff_pow_eq_zero_of_lt hh0 m pq.1 (by omega), zero_mul]

private lemma powerSeries_coeff_pow_self {h : PowerSeries ℝ}
    (hh0 : PowerSeries.constantCoeff h = 0) :
    ∀ n : ℕ, PowerSeries.coeff n (h ^ n) = (PowerSeries.coeff 1 h) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (n, 1)]
    · rw [powerSeries_coeff_pow_self hh0 n, pow_succ]
    · intro pq hpq hne
      rw [Finset.mem_antidiagonal] at hpq
      by_cases hpq2 : pq.2 = 0
      · rw [hpq2, PowerSeries.coeff_zero_eq_constantCoeff, hh0, mul_zero]
      · have hlt : pq.1 < n := by
          have : pq.2 ≠ 1 := fun h1 ↦ hne (Prod.ext (by omega) h1)
          omega
        rw [powerSeries_coeff_pow_eq_zero_of_lt hh0 n pq.1 hlt, zero_mul]
    · intro hmem
      have hm : (n, 1) ∈ Finset.antidiagonal (n + 1) := Finset.mem_antidiagonal.mpr rfl
      exact absurd hm hmem

private lemma powerSeries_coeff_prod_nonneg {ι : Type*} (s : Finset ι)
    {g : ι → PowerSeries ℝ} (hg : ∀ i ∈ s, ∀ k : ℕ, 0 ≤ PowerSeries.coeff k (g i)) :
    ∀ k : ℕ, 0 ≤ PowerSeries.coeff k (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k; rw [Finset.prod_empty, PowerSeries.coeff_one]; split_ifs <;> norm_num
  | insert a s ha ih =>
    intro k; rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun pq _ ↦ mul_nonneg (hg a (Finset.mem_insert_self a s) pq.1)
      (ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)) pq.2)

/-- Two-state Markov binomial counterexample to automatic convergence at $v = 1$: for
`twoStateClaimLaw` and $f(M) = ((1 - 3 M_{00})^2)^{-1}$ (non-negative everywhere and analytic on
$|M_{ij}| < 1/3$), $(3/2)^n \le \mathrm{lagrangeRho}\,\mathrm{twoStateClaimLaw}\,f\,n$ for all
$n \in \mathbb{N}$, so `lagrangeRho twoStateClaimLaw f` is not summable and does not sum to
$f(\mathbf{G}_1)$ at $v = 1$. -/
theorem not_hasSum_lagrangeRho_twoStateClaimLaw_at_one :
    let f : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun M ↦ ((1 - 3 * M 0 0) ^ 2)⁻¹
    (∀ M : Matrix (Fin 2) (Fin 2) ℝ, 0 ≤ f M) ∧
      (∃ (F : MvPowerSeries (Fin 2 × Fin 2) ℝ),
        ConvergesOnPolydisk F (1 / 3) ∧
          ∀ M : Matrix (Fin 2) (Fin 2) ℝ, InPolydisk (1 / 3) M →
            f M = evalMatrixMvPowerSeries F M) ∧
      (∀ n : ℕ, ((3 : ℝ) / 2) ^ n ≤ lagrangeRho twoStateClaimLaw f n) ∧
      ¬ Summable (lagrangeRho twoStateClaimLaw f) ∧
      ¬ HasSum (fun n : ℕ ↦ (1 : ℝ) ^ n * lagrangeRho twoStateClaimLaw f n)
          (f (lundbergG twoStateClaimLaw 1)) := by
  intro f
  let p₀ : Fin 2 × Fin 2 := (0, 0)
  let G₀ : MvPowerSeries (Fin 2 × Fin 2) ℝ :=
    fun d ↦ if d = Finsupp.single p₀ (d p₀) then (3 : ℝ) ^ d p₀ else 0
  have hinj : Function.Injective (Finsupp.single p₀ : ℕ → (Fin 2 × Fin 2 →₀ ℕ)) :=
    Finsupp.single_injective p₀
  have hG₀_nn : ∀ d : Fin 2 × Fin 2 →₀ ℕ, 0 ≤ MvPowerSeries.coeff d G₀ := fun d ↦ by
    rw [MvPowerSeries.coeff_apply]; dsimp only [G₀]; split_ifs <;> positivity
  have hG₀_single : ∀ k : ℕ, MvPowerSeries.coeff (Finsupp.single p₀ k) G₀ = (3 : ℝ) ^ k :=
    fun k ↦ by rw [MvPowerSeries.coeff_apply]; simp [G₀]
  have hG₀_conv : ConvergesOnPolydisk G₀ (1 / 3) := by
    rw [convergesOnPolydisk_def]
    refine ⟨by norm_num, fun r hr0 hr_lt ↦ ?_⟩
    have hext := (summable_extend_zero hinj).mpr
      (summable_geometric_of_lt_one (r := 3 * r) (by positivity) (by linarith))
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _))
      (fun d ↦ ?_) hext
    rw [abs_of_nonneg (hG₀_nn d)]
    by_cases hd : d = Finsupp.single p₀ (d p₀)
    · let k : ℕ := d p₀
      have hdk : d = Finsupp.single p₀ k := hd
      have hdeg : (Finsupp.single p₀ k).degree = k := by rw [degree_eq_sum_univ]; simp
      rw [hdk, hinj.extend_apply, hG₀_single k, hdeg, ← mul_pow]
    · have hnot_mem : d ∉ Set.range (Finsupp.single p₀) := by rintro ⟨k, rfl⟩; simp at hd
      rw [Function.extend_apply' _ _ _ hnot_mem, MvPowerSeries.coeff_apply]
      dsimp only [G₀]; rw [ite_eq_right hd]; simp
  have hG₀_eval : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, InPolydisk (1 / 3) M →
      evalMatrixMvPowerSeries G₀ M = (1 - 3 * M 0 0)⁻¹ := fun M hM ↦ by
    rw [evalMatrixMvPowerSeries_def]
    have hsupp : Function.support (fun d ↦ MvPowerSeries.coeff d G₀ * matrixMonomial d M) ⊆
        Set.range (Finsupp.single p₀) := fun d hd ↦ by
      have hc_ne : MvPowerSeries.coeff d G₀ ≠ 0 := left_ne_zero_of_mul (Function.mem_support.mp hd)
      rw [MvPowerSeries.coeff_apply] at hc_ne; dsimp only [G₀] at hc_ne
      by_cases heq : d = Finsupp.single p₀ (d p₀)
      · exact ⟨d p₀, heq.symm⟩
      · exact absurd (ite_eq_right heq) hc_ne
    rw [← hinj.tsum_eq hsupp]
    have hterm : ∀ k : ℕ, MvPowerSeries.coeff (Finsupp.single p₀ k) G₀ *
        matrixMonomial (Finsupp.single p₀ k) M = (3 * M 0 0) ^ k := fun k ↦ by
      rw [hG₀_single k, matrixMonomial_def, Finset.prod_eq_single p₀]
      · simp [p₀, mul_pow]
      · intro q _ hqp; simp [Finsupp.single_eq_of_ne hqp]
      · intro hp; exact absurd (Finset.mem_univ p₀) hp
    simp_rw [hterm]
    have h00 : |M 0 0| < 1 / 3 := (inPolydisk_def (1 / 3) M).mp hM 0 0
    exact tsum_geometric_of_abs_lt_one (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith)
  let F : MvPowerSeries (Fin 2 × Fin 2) ℝ := G₀ ^ 2
  have hF_conv : ConvergesOnPolydisk F (1 / 3) := convergesOnPolydisk_pow hG₀_conv 2
  have hF_eval : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, InPolydisk (1 / 3) M →
      f M = evalMatrixMvPowerSeries F M := fun M hM ↦ by
    rw [evalMatrixMvPowerSeries_pow hG₀_conv hM 2, hG₀_eval M hM, inv_pow]
  have hF_nn : ∀ d : Fin 2 × Fin 2 →₀ ℕ, 0 ≤ MvPowerSeries.coeff d F := fun d ↦ by
    rw [show F = G₀ * G₀ from sq G₀, MvPowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun pq _ ↦ mul_nonneg (hG₀_nn pq.1) (hG₀_nn pq.2)
  have hF_single : ∀ n : ℕ, (3 : ℝ) ^ n ≤ MvPowerSeries.coeff (Finsupp.single p₀ n) F := fun n ↦ by
    rw [show F = G₀ * G₀ from sq G₀, MvPowerSeries.coeff_mul]
    have hmem : (Finsupp.single p₀ n, (0 : Fin 2 × Fin 2 →₀ ℕ)) ∈
        Finset.antidiagonal (Finsupp.single p₀ n) := by simp
    have hle := Finset.single_le_sum (fun pq _ ↦ mul_nonneg (hG₀_nn pq.1) (hG₀_nn pq.2)) hmem
    have h0_eq : MvPowerSeries.coeff 0 G₀ = 1 := by simpa using hG₀_single 0
    simpa [hG₀_single n, h0_eq] using hle
  obtain ⟨hRφ_pos, hφ_conv, hφ_eval⟩ :=
    convergesOnPolydisk_rightGenMatMvPowerSeries twoStateClaimLaw
  obtain ⟨hg0, hg_conv, hG_eval⟩ := univariateConvergesOn_lundbergGPowerSeries twoStateClaimLaw
  let R₀ : ℝ := min (1 / 3) ((2 * ((Fintype.card (Fin 2) : ℝ) + 1))⁻¹)
  have hR₀_pos : 0 < R₀ := lt_min (by norm_num) hRφ_pos
  have hφ0 : ∀ p : Fin 2 × Fin 2,
      MvPowerSeries.constantCoeff (rightGenMatMvPowerSeries twoStateClaimLaw p) ≠ 0 :=
    fun p ↦ by
      rw [constantCoeff_rightGenMatMvPowerSeries]
      exact (twoStateClaimLaw_properties.1 p.1 p.2).ne'
  obtain ⟨hg_eq_formal, _⟩ := analytic_good_lagrange_local hR₀_pos
    (convergesOnPolydisk_mono_of_le hR₀_pos (min_le_left _ _) hF_conv)
    (fun M hM ↦ hF_eval M (inPolydisk_mono_of_le (min_le_left _ _) hM))
    (fun p ↦ convergesOnPolydisk_mono_of_le hR₀_pos (min_le_right _ _) (hφ_conv p))
    (fun M hM i j ↦ hφ_eval M (inPolydisk_mono_of_le (min_le_right _ _) hM) i j)
    hφ0 zero_lt_one hg0 hg_conv hG_eval zero_lt_one
    (fun v hv0 hv1 ↦ lundbergG_eq_smul_rightGenMat twoStateClaimLaw ⟨hv0, hv1.le⟩)
  let g := lundbergGPowerSeries twoStateClaimLaw
  have hg_pow_nn : ∀ (p : Fin 2 × Fin 2) (e k : ℕ), 0 ≤ PowerSeries.coeff k (g p ^ e) := by
    intro p e
    induction e with
    | zero => intro k; rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> norm_num
    | succ e ih =>
      intro k; rw [pow_succ, PowerSeries.coeff_mul]
      exact Finset.sum_nonneg fun pq _ ↦ mul_nonneg (ih pq.1)
        (by rw [coeff_lundbergGPowerSeries]; exact upperHitProb_nonneg _ pq.2 1 p.1 p.2)
  have hg_p₀_one : PowerSeries.coeff 1 (g p₀) = 1 / 2 := by
    have hw00 : twoStateWeights 0 (0, 0) = ENNReal.ofReal (1 / 2) := rfl
    rw [coeff_lundbergGPowerSeries, upperHitProb_one_one]
    change (twoStateWeights 0 (0, 0)).toReal = 1 / 2
    rw [hw00, ENNReal.toReal_ofReal (by norm_num)]
  have hrho_ge : ∀ n : ℕ, ((3 : ℝ) / 2) ^ n ≤ lagrangeRho twoStateClaimLaw f n := fun n ↦ by
    have hcoeff_rho := multivariate_good_lagrange_powerSeries_coeff F
      (rightGenMatMvPowerSeries twoStateClaimLaw) f (rightGenMat twoStateClaimLaw) hR₀_pos
      (convergesOnPolydisk_mono_of_le hR₀_pos (min_le_left _ _) hF_conv)
      (fun p ↦ convergesOnPolydisk_mono_of_le hR₀_pos (min_le_right _ _) (hφ_conv p))
      (fun M hM ↦ hF_eval M (inPolydisk_mono_of_le (min_le_left _ _) hM))
      (fun M hM i j ↦ hφ_eval M (inPolydisk_mono_of_le (min_le_right _ _) hM) i j) hφ0 n
    rw [lagrangeRho_def, ← hcoeff_rho, ← hg_eq_formal]
    have hhasSubst_g : MvPowerSeries.HasSubst g := MvPowerSeries.hasSubst_of_constantCoeff_zero hg0
    have hfin := MvPowerSeries.coeff_subst_finite hhasSubst_g F (Finsupp.single () n)
    rw [PowerSeries.coeff, MvPowerSeries.coeff_subst hhasSubst_g, finsum_eq_sum _ hfin]
    let d₀ : Fin 2 × Fin 2 →₀ ℕ := Finsupp.single p₀ n
    let termFn : (Fin 2 × Fin 2 →₀ ℕ) → ℝ := fun d ↦
      MvPowerSeries.coeff d F •
        MvPowerSeries.coeff (Finsupp.single () n) (d.prod fun p e ↦ g p ^ e)
    have hd₀_g : MvPowerSeries.coeff (Finsupp.single () n) (d₀.prod fun p e ↦ g p ^ e) =
        (1 / 2 : ℝ) ^ n := by
      change MvPowerSeries.coeff (Finsupp.single () n)
        ((Finsupp.single p₀ n).prod fun p e ↦ g p ^ e) = (1 / 2 : ℝ) ^ n
      rw [Finsupp.prod_single_index (by simp), ← PowerSeries.coeff,
        powerSeries_coeff_pow_self (hg0 p₀) n, hg_p₀_one]
    have hd₀_term_ge : ((3 : ℝ) / 2) ^ n ≤ termFn d₀ := by
      dsimp only [termFn]
      rw [smul_eq_mul, hd₀_g, show ((3 : ℝ) / 2) ^ n = (3 : ℝ) ^ n * (1 / 2 : ℝ) ^ n by
        rw [← mul_pow]; norm_num]
      exact mul_le_mul_of_nonneg_right (hF_single n) (by positivity)
    have hd₀_mem : d₀ ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr (ne_of_gt (lt_of_lt_of_le (by positivity) hd₀_term_ge))
    refine hd₀_term_ge.trans (Finset.single_le_sum (f := termFn) (fun d _ ↦ ?_) hd₀_mem)
    dsimp only [termFn]; rw [smul_eq_mul, ← PowerSeries.coeff]
    have hd_eq : (d.prod fun p e ↦ g p ^ e) = ∏ p : Fin 2 × Fin 2, g p ^ d p := by
      change (∏ p ∈ d.support, g p ^ d p) = ∏ p : Fin 2 × Fin 2, g p ^ d p
      exact Finset.prod_subset (Finset.subset_univ _) fun p _ hp ↦ by
        rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
    rw [hd_eq]
    exact mul_nonneg (hF_nn d)
      (powerSeries_coeff_prod_nonneg Finset.univ (fun p _ k ↦ hg_pow_nn p (d p) k) n)
  have hnot_sum : ¬ Summable (lagrangeRho twoStateClaimLaw f) := fun hs ↦ by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hs.tendsto_atTop_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one))
    have hdist : dist (lagrangeRho twoStateClaimLaw f N) 0 < 1 := hN N le_rfl
    have hge1 : (1 : ℝ) ≤ lagrangeRho twoStateClaimLaw f N :=
      (one_le_pow₀ (by norm_num)).trans (hrho_ge N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hdist
    linarith
  exact ⟨fun M ↦ inv_nonneg.mpr (sq_nonneg _), ⟨F, hF_conv, hF_eval⟩, hrho_ge, hnot_sum,
    fun hh ↦ hnot_sum (by simpa using hh.summable)⟩

end ScalarLagrangeAndCounterexamples

end Papers.arxiv_2507_16448
