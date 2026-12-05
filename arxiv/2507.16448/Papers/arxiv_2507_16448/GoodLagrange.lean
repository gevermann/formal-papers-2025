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

public import Papers.arxiv_2507_16448.MatrixPowerSeries

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Analytic Multivariate Good–Lagrange Expansions (Proposition 3)

This module develops, under standard Lean axioms, the local and global analytic multivariate
Good–Lagrange power-series expansions for scalar and matrix-power functionals of matrix-valued
power-series solutions to $G(v) = v \Phi(G(v))$, establishing Proposition 3
and its matrix-power specialization from Section 4.1 of `arXiv:2507.16448v1`.

## Main declarations

- `Papers.arxiv_2507_16448.goodLagrangeB`,
  `Papers.arxiv_2507_16448.goodLagrangeRho`: the iterated matrix partial derivative coefficient
  $b(\vec{x})$ at $M = 0$ and the multivariate Good–Lagrange homogeneous sum $\rho(n)$.
- `Papers.arxiv_2507_16448.goodLagrangeMatB`,
  `Papers.arxiv_2507_16448.goodLagrangeMat`: matrix-valued Good–Lagrange inner coefficients
  $\mathbf{B}(\vec{x}, a)$ and power coefficients $\mathbf{Q}(n, a)$ / $\mathbf{V}(n, a)$ for
  matrix powers $M^a$.
- `Papers.arxiv_2507_16448.multivariate_good_lagrange_powerSeries_coeff`,
  `Papers.arxiv_2507_16448.matrix_pow_formalGoodLagrange_coeff`: exact identities matching
  $[v^n]\,F(\mathrm{formalGoodLagrange}\,\varphi)$ with `goodLagrangeRho f Φ n` and
  $[v^k]\,((\mathrm{formalGoodLagrange}\,\varphi)^a)_{mn}$ with `goodLagrangeMat Φ k a m n`.
- `Papers.arxiv_2507_16448.analytic_good_lagrange_local`,
  `Papers.arxiv_2507_16448.analytic_good_lagrange_on_Icc`,
  `Papers.arxiv_2507_16448.analytic_good_lagrange_coeff_eq`: local and global $[0, 1]$
  multivariate Good–Lagrange expansions $f(G(v)) = \sum_{n=0}^\infty v^n \rho(n)$ and exact
  identification of power-series coefficients.
- `Papers.arxiv_2507_16448.analytic_good_lagrange_matrix_pow_on_Icc`,
  `Papers.arxiv_2507_16448.analytic_good_lagrange_matrix_pow_coeff`: global $[0, 1]$
  multivariate Good–Lagrange expansion and coefficient matching for matrix powers $G(v)^a$.
- `Papers.arxiv_2507_16448.not_exists_nonneg_power_series_for_pole_at_zero`: explicit $1 \times 1$
  counterexample showing that a meromorphic function with a pole at $\mathbf{0}$ cannot admit a
  non-negative power-series expansion in $v$ around $0$.

## Source correspondence

Section 4.1 (`Multivariate Lagrangian inversion`) of `arXiv:2507.16448v1`
(`BallotV5-Submitted.tex`): Proposition 3 (`\label{prop:Lag}`, Eq. (4.2)–(4.4)) and its
matrix-power specialization.

## Formalization Notes

In Proposition 3 of `arXiv:2507.16448v1`, the hypothesis states "for some
meromorphic function $f : \mathbb{R}^{N \times N} \to [0, \infty)$" without excluding a pole at
$\mathbf{0}$ or specifying the convergence domain in $v$: a meromorphic function with a pole at
$\mathbf{0}$ (such as $f(\mathbf{M}) = M_{11}^{-2}$, verified in
`not_exists_nonneg_power_series_for_pole_at_zero`) cannot be expanded in non-negative powers
$\sum_{n=0}^\infty v^n \rho(n)$ near $v = 0$, since $\mathbf{G}_0 = \mathbf{0}$ and the iterated
partial derivatives at $\mathbf{0}$ in $b(\vec{x})$ require analyticity at $\mathbf{0}$. Here we
formalize Proposition 3 for functions $f$ analytic on a matrix polydisk around $\mathbf{0}$
(`ConvergesOnPolydisk F R`), locally on a positive disk around $v = 0$ and globally on
$v \in [0, 1]$ whenever $f(\mathbf{G}_v)$ admits an absolutely summable power-series expansion on
$[0, 1]$ (as holds for all hitting-time generating functions in the paper).
-/

public section

namespace Papers.arxiv_2507_16448

/-! ### Section 1: Good–Lagrange derivative coefficients `goodLagrangeB` and `goodLagrangeRho` -/

/-- The Good–Lagrange multivariate derivative coefficient
$$b(\vec{x}) = \left[\prod_{i,j \in E} D_{ij}^{x_{ij}}\!\left(
  f(M) \cdot \left(\prod_{i,j \in E} \Phi_{ij}(M)^{x_{ij}}\right) \cdot \det(I - \Gamma_\Phi(M))
\right)\right]_{M = 0}.$$ -/
noncomputable def goodLagrangeB {E : Type*} [Fintype E] [DecidableEq E]
    (f : Matrix E E ℝ → ℝ) (Φ : Matrix E E ℝ → Matrix E E ℝ) (x : E × E → ℕ) : ℝ :=
  iteratedMatrixPartialDeriv x
    (fun M ↦ f M * (∏ p : E × E, Φ M p.1 p.2 ^ x p) * (1 - gammaMatrix Φ M).det) 0

/-- Explicit unfolding lemma for `goodLagrangeB`. -/
theorem goodLagrangeB_def {E : Type*} [Fintype E] [DecidableEq E]
    (f : Matrix E E ℝ → ℝ) (Φ : Matrix E E ℝ → Matrix E E ℝ) (x : E × E → ℕ) :
    goodLagrangeB f Φ x =
      iteratedMatrixPartialDeriv x
        (fun M ↦ f M * (∏ p : E × E, Φ M p.1 p.2 ^ x p) * (1 - gammaMatrix Φ M).det) 0 := by
  rfl

/-- At the zero multi-index, `goodLagrangeB f Φ 0 = f 0`. -/
@[simp]
theorem goodLagrangeB_zero {E : Type*} [Fintype E] [DecidableEq E]
    (f : Matrix E E ℝ → ℝ) (Φ : Matrix E E ℝ → Matrix E E ℝ) :
    goodLagrangeB f Φ 0 = f 0 := by
  simp [goodLagrangeB_def]

/-- Degree-$n$ multivariate Good–Lagrange coefficient
$$\rho(n) = \sum_{x \in \mathrm{multiIndices}\,E\,n}
  \frac{b(\vec{x})}{\prod_{p \in E \times E} x_p!}.$$ -/
noncomputable def goodLagrangeRho {E : Type*} [Fintype E] [DecidableEq E]
    (f : Matrix E E ℝ → ℝ) (Φ : Matrix E E ℝ → Matrix E E ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ multiIndices E n,
    goodLagrangeB f Φ x / ∏ p : E × E, (Nat.factorial (x p) : ℝ)

/-- Explicit unfolding lemma for `goodLagrangeRho`. -/
theorem goodLagrangeRho_def {E : Type*} [Fintype E] [DecidableEq E]
    (f : Matrix E E ℝ → ℝ) (Φ : Matrix E E ℝ → Matrix E E ℝ) (n : ℕ) :
    goodLagrangeRho f Φ n =
      ∑ x ∈ multiIndices E n,
        goodLagrangeB f Φ x / ∏ p : E × E, (Nat.factorial (x p) : ℝ) := by
  rfl

/-- At $n = 0$, `goodLagrangeRho f Φ 0 = f 0`. -/
@[simp]
theorem goodLagrangeRho_zero {E : Type*} [Fintype E] [DecidableEq E]
    (f : Matrix E E ℝ → ℝ) (Φ : Matrix E E ℝ → Matrix E E ℝ) :
    goodLagrangeRho f Φ 0 = f 0 := by
  simp [goodLagrangeRho_def]

/-- Matrix-valued Good–Lagrange inner coefficient $\mathbf{B}(\vec{x}, a)$ obtained by applying
`goodLagrangeB` entrywise to $M \mapsto (M^a)_{mn}$. -/
noncomputable def goodLagrangeMatB {E : Type*} [Fintype E] [DecidableEq E]
    (Φ : Matrix E E ℝ → Matrix E E ℝ) (x : E × E → ℕ) (a : ℕ) : Matrix E E ℝ :=
  Matrix.of fun m n : E ↦ goodLagrangeB (fun M ↦ (M ^ a) m n) Φ x

/-- Explicit unfolding lemma for `goodLagrangeMatB`. -/
theorem goodLagrangeMatB_def {E : Type*} [Fintype E] [DecidableEq E]
    (Φ : Matrix E E ℝ → Matrix E E ℝ) (x : E × E → ℕ) (a : ℕ) :
    goodLagrangeMatB Φ x a =
      Matrix.of fun m n : E ↦ goodLagrangeB (fun M ↦ (M ^ a) m n) Φ x := by
  rfl

/-- Entry formula for `goodLagrangeMatB`. -/
@[simp, grind =]
theorem goodLagrangeMatB_apply {E : Type*} [Fintype E] [DecidableEq E]
    (Φ : Matrix E E ℝ → Matrix E E ℝ) (x : E × E → ℕ) (a : ℕ) (m n : E) :
    goodLagrangeMatB Φ x a m n = goodLagrangeB (fun M ↦ (M ^ a) m n) Φ x := by
  rfl

/-- Matrix-valued degree-$k$ Good–Lagrange coefficient matrix (representing $\mathbf{Q}(k, a)$ and
$\mathbf{V}(k, a)$ in Section 4.1). -/
noncomputable def goodLagrangeMat {E : Type*} [Fintype E] [DecidableEq E]
    (Φ : Matrix E E ℝ → Matrix E E ℝ) (k a : ℕ) : Matrix E E ℝ :=
  Matrix.of fun m n : E ↦ goodLagrangeRho (fun M ↦ (M ^ a) m n) Φ k

/-- Explicit unfolding lemma for `goodLagrangeMat`. -/
theorem goodLagrangeMat_def {E : Type*} [Fintype E] [DecidableEq E]
    (Φ : Matrix E E ℝ → Matrix E E ℝ) (k a : ℕ) :
    goodLagrangeMat Φ k a =
      Matrix.of fun m n : E ↦ goodLagrangeRho (fun M ↦ (M ^ a) m n) Φ k := by
  rfl

/-- Entry formula for `goodLagrangeMat`. -/
@[simp, grind =]
theorem goodLagrangeMat_apply {E : Type*} [Fintype E] [DecidableEq E]
    (Φ : Matrix E E ℝ → Matrix E E ℝ) (k a : ℕ) (m n : E) :
    goodLagrangeMat Φ k a m n = goodLagrangeRho (fun M ↦ (M ^ a) m n) Φ k := by
  rfl

/-- `goodLagrangeMat Φ k a` equals the normalized matrix sum over `multiIndices E k`. -/
theorem goodLagrangeMat_eq_sum {E : Type*} [Fintype E] [DecidableEq E]
    (Φ : Matrix E E ℝ → Matrix E E ℝ) (k a : ℕ) :
    goodLagrangeMat Φ k a =
      ∑ x ∈ multiIndices E k,
        (∏ p : E × E, (Nat.factorial (x p) : ℝ))⁻¹ • goodLagrangeMatB Φ x a := by
  ext m n
  rw [goodLagrangeMat_apply, goodLagrangeRho_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, goodLagrangeMatB_apply, div_eq_inv_mul]

/-! ### Section 2: Bridge from analytic `goodLagrangeRho` to formal Good–Lagrange coefficients -/

private lemma convergesOnPolydisk_mono {E : Type*}
    {P : MvPowerSeries (E × E) ℝ} {r R : ℝ} (hr : 0 < r) (hle : r ≤ R)
    (hP : ConvergesOnPolydisk P R) : ConvergesOnPolydisk P r := by
  rw [convergesOnPolydisk_def] at hP ⊢
  exact ⟨hr, fun s hs0 hsr ↦ hP.2 s hs0 (lt_of_lt_of_le hsr hle)⟩

private lemma inPolydisk_mono {E : Type*} {r R : ℝ} (hle : r ≤ R) {M : Matrix E E ℝ}
    (hM : InPolydisk r M) : InPolydisk R M := by
  rw [inPolydisk_def] at hM ⊢
  exact fun i j ↦ lt_of_lt_of_le (hM i j) hle

private lemma zero_inPolydisk {E : Type*} {r : ℝ} (hr : 0 < r) :
    InPolydisk r (0 : Matrix E E ℝ) := by
  rw [inPolydisk_def]
  intro _ _; simpa using hr

/-- When $f$ and $\Phi$ are represented near $0$ by convergent multivariate power series $F$ and
$\varphi$ with $\varphi_p(0) \neq 0$, `goodLagrangeB f Φ x` equals $\left(\prod_p x_p!\right)$
times the formal monomial coefficient
$[X^x]\!\left(F \cdot \det(1 - \Gamma(\varphi)) \cdot \prod_p \varphi_p^{x_p}\right)$. -/
theorem goodLagrangeB_eq_factorial_mul_coeff {E : Type*} [Fintype E] [DecidableEq E]
    (F : MvPowerSeries (E × E) ℝ) (φ : E × E → MvPowerSeries (E × E) ℝ)
    (f : Matrix E E ℝ → ℝ) (Φ : Matrix E E ℝ → Matrix E E ℝ)
    {R : ℝ} (hR : 0 < R)
    (hF_conv : ConvergesOnPolydisk F R)
    (hφ_conv : ∀ p : E × E, ConvergesOnPolydisk (φ p) R)
    (hf_eval : ∀ M, InPolydisk R M → f M = evalMatrixMvPowerSeries F M)
    (hφ_eval : ∀ M, InPolydisk R M → ∀ i j : E,
      Φ M i j = evalMatrixMvPowerSeries (φ (i, j)) M)
    (hφ0 : ∀ p : E × E, MvPowerSeries.constantCoeff (φ p) ≠ 0)
    (x : E × E → ℕ) :
    goodLagrangeB f Φ x =
      (∏ p : E × E, (Nat.factorial (x p) : ℝ)) *
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm x)
          (F * (1 - formalGamma φ).det * ∏ p : E × E, φ p ^ x p) := by
  obtain ⟨r, hr_pos, hr_le_R, hdet_conv, hdet_eval⟩ :=
    eval_formalGamma_det_eq φ Φ hR hφ_conv hφ_eval hφ0
  have hF_r := convergesOnPolydisk_mono hr_pos hr_le_R hF_conv
  have hprod_conv : ConvergesOnPolydisk (∏ p : E × E, φ p ^ x p) r :=
    convergesOnPolydisk_finset_prod Finset.univ hr_pos
      (fun p _ ↦ convergesOnPolydisk_pow
        (convergesOnPolydisk_mono hr_pos hr_le_R (hφ_conv p)) (x p))
  have htot_conv : ConvergesOnPolydisk
      (F * (1 - formalGamma φ).det * ∏ p : E × E, φ p ^ x p) r :=
    convergesOnPolydisk_mul (convergesOnPolydisk_mul hF_r hdet_conv) hprod_conv
  have hev : Filter.EventuallyEq (nhds (0 : Matrix E E ℝ))
      (fun M ↦ f M * (∏ p : E × E, Φ M p.1 p.2 ^ x p) * (1 - gammaMatrix Φ M).det)
      (evalMatrixMvPowerSeries (F * (1 - formalGamma φ).det * ∏ p : E × E, φ p ^ x p)) := by
    filter_upwards [(inPolydisk_isOpen r).mem_nhds (zero_inPolydisk hr_pos)] with M hM
    have hM_R := inPolydisk_mono hr_le_R hM
    rw [evalMatrixMvPowerSeries_mul (convergesOnPolydisk_mul hF_r hdet_conv) hprod_conv hM,
      evalMatrixMvPowerSeries_mul hF_r hdet_conv hM,
      evalMatrixMvPowerSeries_finset_prod Finset.univ hr_pos
        (fun p _ ↦ convergesOnPolydisk_pow
          (convergesOnPolydisk_mono hr_pos hr_le_R (hφ_conv p)) (x p)) hM,
      hf_eval M hM_R, hdet_eval M hM]
    have hprod_eq : (∏ p : E × E, Φ M p.1 p.2 ^ x p) =
        ∏ p : E × E, evalMatrixMvPowerSeries (φ p ^ x p) M := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [evalMatrixMvPowerSeries_pow
        (convergesOnPolydisk_mono hr_pos hr_le_R (hφ_conv p)) hM (x p),
        hφ_eval M hM_R p.1 p.2]
    rw [hprod_eq]
    ring
  rw [goodLagrangeB_def, iteratedMatrixPartialDeriv_congr_nhds x hev,
    iteratedMatrixPartialDeriv_eval_zero_eq_factorial_mul_coeff htot_conv x]

/-- Under convergent power-series representations of $f$ and $\Phi$, `goodLagrangeRho f Φ n` equals
the degree-$n$ coefficient of the formal composition $F(\mathrm{formalGoodLagrange}\,\varphi)$. -/
theorem multivariate_good_lagrange_powerSeries_coeff {E : Type*} [Fintype E] [DecidableEq E]
    (F : MvPowerSeries (E × E) ℝ) (φ : E × E → MvPowerSeries (E × E) ℝ)
    (f : Matrix E E ℝ → ℝ) (Φ : Matrix E E ℝ → Matrix E E ℝ)
    {R : ℝ} (hR : 0 < R)
    (hF_conv : ConvergesOnPolydisk F R)
    (hφ_conv : ∀ p : E × E, ConvergesOnPolydisk (φ p) R)
    (hf_eval : ∀ M, InPolydisk R M → f M = evalMatrixMvPowerSeries F M)
    (hφ_eval : ∀ M, InPolydisk R M → ∀ i j : E,
      Φ M i j = evalMatrixMvPowerSeries (φ (i, j)) M)
    (hφ0 : ∀ p : E × E, MvPowerSeries.constantCoeff (φ p) ≠ 0)
    (n : ℕ) :
    PowerSeries.coeff n (MvPowerSeries.subst (formalGoodLagrange φ) F) =
      goodLagrangeRho f Φ n := by
  rw [goodLagrangeRho_def, formal_good_lagrange_coeff F φ hφ0 n, multiIndices_eq_sigmaMultiIndices]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [goodLagrangeB_eq_factorial_mul_coeff F φ f Φ hR hF_conv hφ_conv hf_eval hφ_eval hφ0 x]
  have hfac_ne : (∏ p : E × E, (Nat.factorial (x p) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (x p))
  exact (mul_div_cancel_left₀ _ hfac_ne).symm

/-- Formal multivariate matrix of coordinate indeterminates $X_{ij}$ on $E \times E$. -/
noncomputable def matrixVarMvPowerSeries (E : Type*) : Matrix E E (MvPowerSeries (E × E) ℝ) :=
  Matrix.of fun i j : E ↦ MvPowerSeries.X (i, j)

/-- Explicit unfolding lemma for `matrixVarMvPowerSeries`. -/
theorem matrixVarMvPowerSeries_def (E : Type*) :
    matrixVarMvPowerSeries E = Matrix.of fun i j : E ↦ MvPowerSeries.X (i, j) := by
  rfl

/-- Every entry of `matrixVarMvPowerSeries E ^ a` converges on any polydisk of radius $R > 0$ and
evaluates to `(M ^ a) m n`. -/
theorem convergesOnPolydisk_matrixVar_pow {E : Type*} [Fintype E] [DecidableEq E]
    {R : ℝ} (hR : 0 < R) (a : ℕ) :
    ∀ m n : E,
      ConvergesOnPolydisk ((matrixVarMvPowerSeries E ^ a) m n) R ∧
        ∀ M : Matrix E E ℝ, InPolydisk R M →
          evalMatrixMvPowerSeries ((matrixVarMvPowerSeries E ^ a) m n) M = (M ^ a) m n := by
  induction a with
  | zero =>
    intro m n
    have hps : ((matrixVarMvPowerSeries E ^ 0) m n) =
        (1 : Matrix E E (MvPowerSeries (E × E) ℝ)) m n := by rw [pow_zero]
    have hre : ∀ M : Matrix E E ℝ, (M ^ 0) m n = (1 : Matrix E E ℝ) m n := fun _ ↦ by rw [pow_zero]
    rw [hps]
    simp_rw [hre]
    by_cases hmn : m = n
    · subst hmn
      have h1_ps : (1 : Matrix E E (MvPowerSeries (E × E) ℝ)) m m = 1 := Matrix.one_apply_eq m
      have h1_re : (1 : Matrix E E ℝ) m m = 1 := Matrix.one_apply_eq m
      rw [h1_ps, h1_re]
      exact ⟨convergesOnPolydisk_C 1 hR, fun M _ ↦ evalMatrixMvPowerSeries_one M⟩
    · have h0_ps : (1 : Matrix E E (MvPowerSeries (E × E) ℝ)) m n = 0 := Matrix.one_apply_ne hmn
      have h0_re : (1 : Matrix E E ℝ) m n = 0 := Matrix.one_apply_ne hmn
      rw [h0_ps, h0_re]
      refine ⟨by simpa using convergesOnPolydisk_C 0 hR, fun M _ ↦ ?_⟩
      simp [evalMatrixMvPowerSeries_def]
  | succ a ih =>
    intro m n
    have hps : ((matrixVarMvPowerSeries E ^ (a + 1)) m n) =
        ∑ k : E, (matrixVarMvPowerSeries E ^ a) m k * matrixVarMvPowerSeries E k n := by
      rw [pow_succ]; rfl
    have hre : ∀ M : Matrix E E ℝ, (M ^ (a + 1)) m n = ∑ k : E, (M ^ a) m k * M k n := fun _ ↦ by
      rw [pow_succ]; rfl
    rw [hps]
    simp_rw [hre]
    have hterm : ∀ k : E,
        ConvergesOnPolydisk
            ((matrixVarMvPowerSeries E ^ a) m k * matrixVarMvPowerSeries E k n) R ∧
          ∀ M, InPolydisk R M →
            evalMatrixMvPowerSeries
                ((matrixVarMvPowerSeries E ^ a) m k * matrixVarMvPowerSeries E k n) M =
              (M ^ a) m k * M k n := fun k ↦ by
      have hk1 := (ih m k).1
      have hk2 : ConvergesOnPolydisk (matrixVarMvPowerSeries E k n) R :=
        convergesOnPolydisk_X (k, n) hR
      refine ⟨convergesOnPolydisk_mul hk1 hk2, fun M hM ↦ ?_⟩
      rw [evalMatrixMvPowerSeries_mul hk1 hk2 hM, (ih m k).2 M hM]
      simp [matrixVarMvPowerSeries_def]
    have hsum : ∀ s : Finset E,
        ConvergesOnPolydisk
            (∑ k ∈ s, (matrixVarMvPowerSeries E ^ a) m k * matrixVarMvPowerSeries E k n) R ∧
          ∀ M, InPolydisk R M →
            evalMatrixMvPowerSeries
                (∑ k ∈ s, (matrixVarMvPowerSeries E ^ a) m k * matrixVarMvPowerSeries E k n) M =
              ∑ k ∈ s, (M ^ a) m k * M k n := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨by simpa using convergesOnPolydisk_C 0 hR, fun _ _ ↦ ?_⟩
        simp [evalMatrixMvPowerSeries_def]
      | insert k s hk ihs =>
        rw [Finset.sum_insert hk]
        refine ⟨convergesOnPolydisk_add (hterm k).1 ihs.1, fun M hM ↦ ?_⟩
        rw [Finset.sum_insert hk, evalMatrixMvPowerSeries_add (hterm k).1 ihs.1 hM,
          (hterm k).2 M hM, ihs.2 M hM]
    exact hsum Finset.univ

/-- Entrywise formal power-series identity for matrix powers of `formalGoodLagrange φ`:
$[v^k]\,((\mathrm{formalGoodLagrange}\,\varphi)^a)_{mn} =
\mathrm{goodLagrangeMat}\,\Phi\,k\,a\,m\,n$. -/
theorem matrix_pow_formalGoodLagrange_coeff {E : Type*} [Fintype E] [DecidableEq E]
    (φ : E × E → MvPowerSeries (E × E) ℝ)
    (Φ : Matrix E E ℝ → Matrix E E ℝ)
    {R : ℝ} (hR : 0 < R)
    (hφ_conv : ∀ p : E × E, ConvergesOnPolydisk (φ p) R)
    (hφ_eval : ∀ M, InPolydisk R M → ∀ i j : E,
      Φ M i j = evalMatrixMvPowerSeries (φ (i, j)) M)
    (hφ0 : ∀ p : E × E, MvPowerSeries.constantCoeff (φ p) ≠ 0)
    (a k : ℕ) (m n : E) :
    PowerSeries.coeff k
        (((Matrix.of fun i j : E ↦ formalGoodLagrange φ (i, j)) ^ a) m n) =
      goodLagrangeMat Φ k a m n := by
  have hpow_eq : ∀ b : ℕ,
      (Matrix.of fun i j : E ↦ formalGoodLagrange φ (i, j)) ^ b =
        Matrix.of fun i j : E ↦
          MvPowerSeries.subst (formalGoodLagrange φ) (((matrixVarMvPowerSeries E) ^ b) i j) := by
    intro b
    induction b with
    | zero =>
      ext i j d
      have hps : ((matrixVarMvPowerSeries E ^ 0) i j) =
          (1 : Matrix E E (MvPowerSeries (E × E) ℝ)) i j := by rw [pow_zero]
      have hgl : (((Matrix.of fun u v : E ↦ formalGoodLagrange φ (u, v)) ^ 0) i j) =
          (1 : Matrix E E (PowerSeries ℝ)) i j := by rw [pow_zero]
      rw [hgl, Matrix.of_apply, hps]
      have hsubst1 : MvPowerSeries.subst (formalGoodLagrange φ)
          (1 : MvPowerSeries (E × E) ℝ) = 1 := by
        rw [← MvPowerSeries.substAlgHom_apply (hasSubst_formalGoodLagrange φ), map_one]
      have hsubst0 : MvPowerSeries.subst (formalGoodLagrange φ)
          (0 : MvPowerSeries (E × E) ℝ) = 0 := by
        rw [← MvPowerSeries.substAlgHom_apply (hasSubst_formalGoodLagrange φ), map_zero]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq, Matrix.one_apply_eq, hsubst1]
      · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, hsubst0]
    | succ b ih =>
      rw [pow_succ, ih]
      ext i j d
      have hps : ((matrixVarMvPowerSeries E ^ (b + 1)) i j) =
          ∑ l : E, (matrixVarMvPowerSeries E ^ b) i l * matrixVarMvPowerSeries E l j := by
        rw [pow_succ]; rfl
      have hmul : (Matrix.of (fun u v : E ↦
          MvPowerSeries.subst (formalGoodLagrange φ) (((matrixVarMvPowerSeries E) ^ b) u v)) *
            Matrix.of (fun u v : E ↦ formalGoodLagrange φ (u, v))) i j =
          ∑ l : E, MvPowerSeries.subst (formalGoodLagrange φ)
            (((matrixVarMvPowerSeries E) ^ b) i l) * formalGoodLagrange φ (l, j) := rfl
      rw [hmul, Matrix.of_apply, hps]
      have hsum_subst : MvPowerSeries.subst (formalGoodLagrange φ)
          (∑ l : E, (matrixVarMvPowerSeries E ^ b) i l * matrixVarMvPowerSeries E l j) =
          ∑ l : E, MvPowerSeries.subst (formalGoodLagrange φ)
            (((matrixVarMvPowerSeries E) ^ b) i l) * formalGoodLagrange φ (l, j) := by
        have hstep : ∀ s : Finset E,
            MvPowerSeries.subst (formalGoodLagrange φ)
              (∑ l ∈ s, (matrixVarMvPowerSeries E ^ b) i l * matrixVarMvPowerSeries E l j) =
              ∑ l ∈ s, MvPowerSeries.subst (formalGoodLagrange φ)
                (((matrixVarMvPowerSeries E) ^ b) i l) * formalGoodLagrange φ (l, j) := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, Finset.sum_empty,
              ← MvPowerSeries.substAlgHom_apply (hasSubst_formalGoodLagrange φ), map_zero]
          | insert l s hl ihs =>
            rw [Finset.sum_insert hl, Finset.sum_insert hl,
              MvPowerSeries.subst_add (hasSubst_formalGoodLagrange φ),
              MvPowerSeries.subst_mul (hasSubst_formalGoodLagrange φ), ihs]
            congr 2
            rw [matrixVarMvPowerSeries_def, Matrix.of_apply,
              MvPowerSeries.subst_X (hasSubst_formalGoodLagrange φ)]
        exact hstep Finset.univ
      rw [hsum_subst]
  rw [hpow_eq a, Matrix.of_apply, goodLagrangeMat_apply]
  exact multivariate_good_lagrange_powerSeries_coeff
    (((matrixVarMvPowerSeries E) ^ a) m n) φ (fun M ↦ (M ^ a) m n) Φ hR
    (convergesOnPolydisk_matrixVar_pow hR a m n).1 hφ_conv
    (fun M hM ↦ ((convergesOnPolydisk_matrixVar_pow hR a m n).2 M hM).symm) hφ_eval hφ0 k

/-! ### Section 3: Analytic composition and local Good–Lagrange inversion -/

/-- Univariate power-series convergence on $(-r_v, r_v)$: for every $0 \le s < r_v$,
$\sum_{n=0}^\infty |c_n| s^n < \infty$. -/
def UnivariateConvergesOn (g : PowerSeries ℝ) (rv : ℝ) : Prop :=
  0 < rv ∧ ∀ s : ℝ, 0 ≤ s → s < rv →
    Summable fun n : ℕ ↦ |PowerSeries.coeff n g| * s ^ n

/-- Explicit unfolding lemma for `UnivariateConvergesOn`. -/
theorem univariateConvergesOn_def (g : PowerSeries ℝ) (rv : ℝ) :
    UnivariateConvergesOn g rv ↔
      0 < rv ∧ ∀ s : ℝ, 0 ≤ s → s < rv →
        Summable fun n : ℕ ↦ |PowerSeries.coeff n g| * s ^ n := by
  rfl

/-- Evaluation of a univariate formal power series $g \in \mathbb{R}\llbracket X \rrbracket$ at
$v \in \mathbb{R}$. -/
noncomputable def evalUnivariate (g : PowerSeries ℝ) (v : ℝ) : ℝ :=
  ∑' n : ℕ, v ^ n * PowerSeries.coeff n g

/-- Explicit unfolding lemma for `evalUnivariate`. -/
theorem evalUnivariate_def (g : PowerSeries ℝ) (v : ℝ) :
    evalUnivariate g v = ∑' n : ℕ, v ^ n * PowerSeries.coeff n g := by
  rfl

private lemma summable_univariate_of_lt {g : PowerSeries ℝ} {rv : ℝ}
    (hg : UnivariateConvergesOn g rv) {v : ℝ} (hv : |v| < rv) :
    Summable fun n : ℕ ↦ ‖v ^ n * PowerSeries.coeff n g‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hg.2 |v| (abs_nonneg v) hv)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]

private lemma mem_eball_zero_of_abs_lt {v r : ℝ} (hr : 0 < r) (hv : |v| < r) :
    v ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal r) := by
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hv

private lemma hasFPowerSeriesOnBall_of_univariateConvergesOn {g : PowerSeries ℝ} {rv : ℝ}
    (hg : UnivariateConvergesOn g rv) :
    HasFPowerSeriesOnBall (evalUnivariate g)
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ PowerSeries.coeff n g)
      0 (ENNReal.ofReal rv) := by
  have hrad : ENNReal.ofReal rv ≤
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ PowerSeries.coeff n g).radius := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr ↦ ?_
    have hr_real : (r : ℝ) < rv :=
      (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).mp hr
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _))
      (fun n ↦ ?_) (hg.2 (r : ℝ) r.coe_nonneg hr_real)
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hg.1, fun {v} hv ↦ ?_⟩
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs] at hv
  have habs : |v| < rv := (ENNReal.ofReal_lt_ofReal_iff hg.1).mp hv
  rw [zero_add, evalUnivariate_def]
  have hs := (summable_univariate_of_lt hg habs).of_norm.hasSum
  refine hs.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

private lemma univariate_coeff_eq_of_eventuallyEq {g₁ g₂ : PowerSeries ℝ} {rv₁ rv₂ : ℝ}
    (hg₁ : UnivariateConvergesOn g₁ rv₁) (hg₂ : UnivariateConvergesOn g₂ rv₂)
    {δ : ℝ} (hδ : 0 < δ) (h_eq : ∀ v : ℝ, |v| < δ → evalUnivariate g₁ v = evalUnivariate g₂ v) :
    g₁ = g₂ := by
  have hp₁ := (hasFPowerSeriesOnBall_of_univariateConvergesOn hg₁).hasFPowerSeriesAt
  have hp₂ := (hasFPowerSeriesOnBall_of_univariateConvergesOn hg₂).hasFPowerSeriesAt
  have hev : evalUnivariate g₁ =ᶠ[nhds 0] evalUnivariate g₂ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with v hv
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hv
    exact h_eq v hv
  have hser := hp₁.eq_formalMultilinearSeries_of_eventually hp₂ hev
  ext n
  have hcn := congrArg (fun p ↦ p.coeff n) hser
  simpa [FormalMultilinearSeries.coeff_ofScalars] using hcn

private lemma summable_nat_antidiagonal_of_mul {f₁ f₂ : ℕ → ℝ}
    (hf₁ : Summable f₁) (hf₂ : Summable f₂)
    (hnn₁ : ∀ n, 0 ≤ f₁ n) (hnn₂ : ∀ n, 0 ≤ f₂ n) :
    Summable fun n : ℕ ↦ ∑ pq ∈ Finset.antidiagonal n, f₁ pq.1 * f₂ pq.2 := by
  have hprod : Summable fun pq : ℕ × ℕ ↦ f₁ pq.1 * f₂ pq.2 :=
    hf₁.mul_of_nonneg hf₂ hnn₁ hnn₂
  exact summable_sum_mul_antidiagonal_of_summable_mul hprod

private lemma summable_prod_finsupp_nat_of_nonneg {α : Type*}
    {f : (α →₀ ℕ) × ℕ → ℝ} (hnn : ∀ p, 0 ≤ f p) :
    Summable f ↔
      (∀ d : α →₀ ℕ, Summable fun n : ℕ ↦ f (d, n)) ∧
        Summable fun d : α →₀ ℕ ↦ ∑' n : ℕ, f (d, n) :=
  summable_prod_of_nonneg hnn

private lemma summable_prod_nat_finsupp_of_nonneg {α : Type*}
    {f : ℕ × (α →₀ ℕ) → ℝ} (hnn : ∀ p, 0 ≤ f p) :
    Summable f ↔
      (∀ n : ℕ, Summable fun d : α →₀ ℕ ↦ f (n, d)) ∧
        Summable fun n : ℕ ↦ ∑' d : α →₀ ℕ, f (n, d) :=
  summable_prod_of_nonneg hnn

private lemma univariateConvergesOn_mul {g₁ g₂ : PowerSeries ℝ} {rv : ℝ}
    (hg₁ : UnivariateConvergesOn g₁ rv) (hg₂ : UnivariateConvergesOn g₂ rv) :
    UnivariateConvergesOn (g₁ * g₂) rv ∧
      ∀ v : ℝ, |v| < rv →
        evalUnivariate (g₁ * g₂) v = evalUnivariate g₁ v * evalUnivariate g₂ v := by
  refine ⟨⟨hg₁.1, fun s hs0 hsrv ↦ ?_⟩, fun v hv ↦ ?_⟩
  · have hanti := summable_nat_antidiagonal_of_mul (hg₁.2 s hs0 hsrv) (hg₂.2 s hs0 hsrv)
      (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hs0 _))
      (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hs0 _))
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hs0 _))
      (fun n ↦ ?_) hanti
    rw [PowerSeries.coeff_mul]
    have h1 : |∑ pq ∈ Finset.antidiagonal n,
        PowerSeries.coeff pq.1 g₁ * PowerSeries.coeff pq.2 g₂| * s ^ n ≤
        (∑ pq ∈ Finset.antidiagonal n,
          |PowerSeries.coeff pq.1 g₁| * |PowerSeries.coeff pq.2 g₂|) * s ^ n := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs0 _)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun pq _ ↦ ?_)
      rw [abs_mul]
    have h2 : (∑ pq ∈ Finset.antidiagonal n,
        |PowerSeries.coeff pq.1 g₁| * |PowerSeries.coeff pq.2 g₂|) * s ^ n =
        ∑ pq ∈ Finset.antidiagonal n,
          (|PowerSeries.coeff pq.1 g₁| * s ^ pq.1) *
            (|PowerSeries.coeff pq.2 g₂| * s ^ pq.2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      rw [Finset.mem_antidiagonal] at hpq
      rw [← hpq, pow_add]; ring
    exact le_trans h1 h2.le
  · have hs₁ := summable_univariate_of_lt hg₁ hv
    have hs₂ := summable_univariate_of_lt hg₂ hv
    symm
    rw [evalUnivariate_def g₁, evalUnivariate_def g₂, evalUnivariate_def,
      hs₁.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hs₂.of_norm
        (summable_mul_of_summable_norm hs₁ hs₂)]
    refine tsum_congr fun n ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.mul_sum]
    change (∑ pq ∈ Finset.antidiagonal n, _) = ∑ pq ∈ Finset.antidiagonal n, _
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    rw [Finset.mem_antidiagonal] at hpq
    rw [← hpq, pow_add]; ring

private lemma univariateConvergesOn_pow {g : PowerSeries ℝ} {rv : ℝ}
    (hg : UnivariateConvergesOn g rv) (k : ℕ) :
    UnivariateConvergesOn (g ^ k) rv ∧
      ∀ v : ℝ, |v| < rv → evalUnivariate (g ^ k) v = evalUnivariate g v ^ k := by
  induction k with
  | zero =>
    refine ⟨⟨hg.1, fun _ _ _ ↦ summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        rw [Finset.mem_singleton] at hn
        rw [pow_zero, PowerSeries.coeff_one, ite_eq_right hn, abs_zero, zero_mul]⟩,
      fun _ _ ↦ by
        rw [pow_zero, pow_zero, evalUnivariate_def, tsum_eq_single 0]
        · simp
        · intro n hn; rw [PowerSeries.coeff_one, ite_eq_right hn, mul_zero]⟩
  | succ k ih =>
    obtain ⟨hk_conv, hk_eval⟩ := ih
    obtain ⟨hmul_conv, hmul_eval⟩ := univariateConvergesOn_mul hk_conv hg
    exact ⟨by rwa [pow_succ], fun v hv ↦ by rw [pow_succ, pow_succ, hmul_eval v hv, hk_eval v hv]⟩

private lemma univariateConvergesOn_finset_prod {ι : Type*} (s : Finset ι)
    {f : ι → PowerSeries ℝ} {rv : ℝ} (hrv : 0 < rv)
    (hf : ∀ i ∈ s, UnivariateConvergesOn (f i) rv) :
    UnivariateConvergesOn (∏ i ∈ s, f i) rv ∧
      ∀ v : ℝ, |v| < rv →
        evalUnivariate (∏ i ∈ s, f i) v = ∏ i ∈ s, evalUnivariate (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using univariateConvergesOn_pow (g := 1)
      ⟨hrv, fun _ _ _ ↦ summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        rw [Finset.mem_singleton] at hn
        rw [PowerSeries.coeff_one, ite_eq_right hn, abs_zero, zero_mul]⟩ 0
  | insert a s ha ih =>
    obtain ⟨hs_conv, hs_eval⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_conv := hf a (Finset.mem_insert_self a s)
    obtain ⟨hmul_conv, hmul_eval⟩ := univariateConvergesOn_mul ha_conv hs_conv
    refine ⟨by rwa [Finset.prod_insert ha], fun v hv ↦ ?_⟩
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hmul_eval v hv, hs_eval v hv]

/-- Analytic power-series substitution: if $P$ converges on the matrix polydisk of radius $R$,
each univariate series $g_p$ has $g_p(0) = 0$ and converges on $(-r_v, r_v)$, then on a positive
sub-radius $\delta \le r_v$, `MvPowerSeries.subst g P` converges and evaluates to
`evalMatrixMvPowerSeries P (fun i j ↦ evalUnivariate (g (i, j)) v)`. -/
theorem exists_univariateConvergesOn_subst {E : Type*} [Fintype E]
    {P : MvPowerSeries (E × E) ℝ} {R : ℝ} (hP : ConvergesOnPolydisk P R)
    {g : E × E → PowerSeries ℝ} {rv : ℝ} (hrv : 0 < rv)
    (hg0 : ∀ p : E × E, PowerSeries.constantCoeff (g p) = 0)
    (hg_conv : ∀ p : E × E, UnivariateConvergesOn (g p) rv) :
    ∃ δ > 0, δ ≤ rv ∧
      (∀ v : ℝ, |v| < δ → InPolydisk R (Matrix.of fun i j ↦ evalUnivariate (g (i, j)) v)) ∧
      UnivariateConvergesOn (MvPowerSeries.subst g P) δ ∧
      ∀ v : ℝ, |v| < δ →
        evalUnivariate (MvPowerSeries.subst g P) v =
          evalMatrixMvPowerSeries P (Matrix.of fun i j ↦ evalUnivariate (g (i, j)) v) := by
  classical
  have hP_def := (convergesOnPolydisk_def P R).mp hP
  let g_abs : E × E → PowerSeries ℝ := fun p ↦ PowerSeries.mk fun n ↦ |PowerSeries.coeff n (g p)|
  have hg_abs_coeff : ∀ p n, PowerSeries.coeff n (g_abs p) = |PowerSeries.coeff n (g p)| :=
    fun p n ↦ PowerSeries.coeff_mk n _
  have hg_abs_conv : ∀ p, UnivariateConvergesOn (g_abs p) rv := fun p ↦
    ⟨hrv, fun s hs0 hsrv ↦ by simp_rw [hg_abs_coeff, abs_abs]; exact (hg_conv p).2 s hs0 hsrv⟩
  let s_mid : ℝ := rv / 2
  have hs_mid0 : 0 < s_mid := half_pos hrv
  have hs_mid_lt : s_mid < rv := half_lt_self hrv
  have hsmall_p : ∀ p : E × E, ∃ δp > 0, δp ≤ s_mid ∧
      evalUnivariate (g_abs p) δp < R / 2 := fun p ↦ by
    have hsum_mid := (hg_conv p).2 s_mid hs_mid0.le hs_mid_lt
    have htend : Filter.Tendsto
        (fun m : ℕ ↦ ∑' n : ℕ, |PowerSeries.coeff n (g p)| * (s_mid / ((m : ℝ) + 2)) ^ n)
        Filter.atTop (nhds 0) := by
      rw [show (0 : ℝ) = ∑' _ : ℕ, (0 : ℝ) from tsum_zero.symm]
      refine tendsto_tsum_of_dominated_convergence hsum_mid (fun n ↦ ?_)
        (Filter.Eventually.of_forall fun m n ↦ ?_)
      · cases n with
        | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, hg0 p]
        | succ n =>
          have hbase : Filter.Tendsto (fun m : ℕ ↦ s_mid / ((m : ℝ) + 2)) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
          simpa using (hbase.pow (n + 1)).const_mul |PowerSeries.coeff (n + 1) (g p)|
      · have hs_le : s_mid / ((m : ℝ) + 2) ≤ s_mid :=
          div_le_self hs_mid0.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
        have hs_nn : 0 ≤ s_mid / ((m : ℝ) + 2) := div_nonneg hs_mid0.le (by positivity)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hs_nn _))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_nn hs_le _) (abs_nonneg _)
    obtain ⟨M_idx, hM_idx⟩ := Filter.eventually_atTop.mp
      (htend.eventually (gt_mem_nhds (half_pos hP_def.1)))
    let δp := s_mid / ((M_idx : ℝ) + 2)
    refine ⟨δp, div_pos hs_mid0 (by positivity),
      div_le_self hs_mid0.le (by linarith [Nat.cast_nonneg (α := ℝ) M_idx]), ?_⟩
    have heq_ev : evalUnivariate (g_abs p) δp =
        ∑' n : ℕ, |PowerSeries.coeff n (g p)| * δp ^ n := by
      rw [evalUnivariate_def]
      refine tsum_congr fun n ↦ ?_
      rw [hg_abs_coeff, mul_comm]
    rw [heq_ev]
    exact hM_idx M_idx le_rfl
  choose δp hδp_pos hδp_le hδp_lt using hsmall_p
  let δ : ℝ := if hne : (Finset.univ : Finset (E × E)).Nonempty then
      Finset.univ.inf' hne δp else s_mid
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun p _ ↦ hδp_pos p
    · exact hs_mid0
  have hδ_le_mid : δ ≤ s_mid := by
    dsimp only [δ]; split_ifs with hne
    · obtain ⟨p₀, hp₀⟩ := hne
      exact le_trans (Finset.inf'_le δp hp₀) (hδp_le p₀)
    · exact le_rfl
  have hδ_lt_rv : δ < rv := lt_of_le_of_lt hδ_le_mid hs_mid_lt
  have hδ_le_δp : ∀ p : E × E, δ ≤ δp p := fun p ↦ by
    dsimp only [δ]; split_ifs with hne
    · exact Finset.inf'_le δp (Finset.mem_univ p)
    · exact absurd ⟨p, Finset.mem_univ p⟩ hne
  have heval_abs_bound : ∀ (p : E × E) {s : ℝ}, 0 ≤ s → s ≤ δ →
      evalUnivariate (g_abs p) s < R / 2 := fun p {s} hs0 hsδ ↦ by
    have hs_lt : s < rv := lt_of_le_of_lt hsδ hδ_lt_rv
    have hδp_lt_rv : δp p < rv := lt_of_le_of_lt (hδp_le p) hs_mid_lt
    have hs_le_p : s ≤ δp p := le_trans hsδ (hδ_le_δp p)
    have hle : evalUnivariate (g_abs p) s ≤ evalUnivariate (g_abs p) (δp p) := by
      rw [evalUnivariate_def, evalUnivariate_def]
      refine (summable_univariate_of_lt (hg_abs_conv p)
        (by rwa [abs_of_nonneg hs0])).of_norm.tsum_le_tsum (fun n ↦ ?_)
        (summable_univariate_of_lt (hg_abs_conv p)
          (by rwa [abs_of_nonneg (hδp_pos p).le])).of_norm
      rw [hg_abs_coeff]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0 hs_le_p n) (abs_nonneg _)
    exact lt_of_le_of_lt hle (hδp_lt p)
  have hInPoly : ∀ v : ℝ, |v| < δ →
      InPolydisk R (Matrix.of fun i j ↦ evalUnivariate (g (i, j)) v) :=
    fun v hv ↦ by
      rw [inPolydisk_def]
      intro i j
      rw [Matrix.of_apply]
      have hv_rv : |v| < rv := lt_trans hv hδ_lt_rv
      have habs_le : |evalUnivariate (g (i, j)) v| ≤ evalUnivariate (g_abs (i, j)) |v| := by
        rw [evalUnivariate_def, evalUnivariate_def]
        refine le_trans (norm_tsum_le_tsum_norm (summable_univariate_of_lt (hg_conv (i, j)) hv_rv))
          (le_of_eq (tsum_congr fun n ↦ ?_))
        rw [Real.norm_eq_abs, abs_mul, abs_pow, hg_abs_coeff]
      exact lt_trans (lt_of_le_of_lt habs_le
        (heval_abs_bound (i, j) (abs_nonneg v) hv.le)) (half_lt_self hP_def.1)
  have hpow_le : ∀ (p : E × E) (k n : ℕ),
      |PowerSeries.coeff n (g p ^ k)| ≤ PowerSeries.coeff n (g_abs p ^ k) ∧
        0 ≤ PowerSeries.coeff n (g_abs p ^ k) := by
    intro p k
    induction k with
    | zero =>
      intro n; rw [pow_zero, pow_zero, PowerSeries.coeff_one]
      split_ifs <;> norm_num
    | succ k ih =>
      intro n
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      have hnn : 0 ≤ ∑ pq ∈ Finset.antidiagonal n,
          PowerSeries.coeff pq.1 (g_abs p ^ k) * PowerSeries.coeff pq.2 (g_abs p) :=
        Finset.sum_nonneg fun pq _ ↦
          mul_nonneg (ih pq.1).2 (by rw [hg_abs_coeff]; positivity)
      refine ⟨le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun pq _ ↦ ?_), hnn⟩
      rw [abs_mul, hg_abs_coeff]
      exact mul_le_mul_of_nonneg_right (ih pq.1).1 (abs_nonneg _)
  have hprod_le : ∀ (s : Finset (E × E)) (d : E × E →₀ ℕ) (n : ℕ),
      |PowerSeries.coeff n (∏ p ∈ s, g p ^ d p)| ≤
        PowerSeries.coeff n (∏ p ∈ s, g_abs p ^ d p) ∧
      0 ≤ PowerSeries.coeff n (∏ p ∈ s, g_abs p ^ d p) := by
    intro s d
    induction s using Finset.induction_on with
    | empty =>
      intro n; simp only [Finset.prod_empty, PowerSeries.coeff_one]
      split_ifs <;> norm_num
    | insert a s ha ih =>
      intro n
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      have hnn : 0 ≤ ∑ pq ∈ Finset.antidiagonal n,
          PowerSeries.coeff pq.1 (g_abs a ^ d a) *
            PowerSeries.coeff pq.2 (∏ p ∈ s, g_abs p ^ d p) :=
        Finset.sum_nonneg fun pq _ ↦ mul_nonneg (hpow_le a (d a) pq.1).2 (ih pq.2).2
      refine ⟨le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun pq _ ↦ ?_), hnn⟩
      rw [abs_mul]
      exact mul_le_mul (hpow_le a (d a) pq.1).1 (ih pq.2).1 (abs_nonneg _)
        (hpow_le a (d a) pq.1).2
  have hd_prod_eq : ∀ (h : E × E → PowerSeries ℝ) (d : E × E →₀ ℕ),
      (d.prod fun p e ↦ h p ^ e) = ∏ p : E × E, h p ^ d p := fun h d ↦ by
    change (∏ p ∈ d.support, h p ^ d p) = ∏ p : E × E, h p ^ d p
    exact Finset.prod_subset (Finset.subset_univ _) fun p _ hp ↦ by
      rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
  have hhasSubst_g : MvPowerSeries.HasSubst g :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero hg0
  have hdouble_sum : ∀ {s : ℝ}, 0 ≤ s → s < δ →
      Summable fun dn : (E × E →₀ ℕ) × ℕ ↦
        |MvPowerSeries.coeff dn.1 P| *
          (PowerSeries.coeff dn.2 (∏ p : E × E, g_abs p ^ dn.1 p) * s ^ dn.2) := by
    intro s hs0 hsδ
    have hs_rv : |s| < rv := by rw [abs_of_nonneg hs0]; exact lt_trans hsδ hδ_lt_rv
    let Ms_abs : Matrix E E ℝ := Matrix.of fun i j ↦ evalUnivariate (g_abs (i, j)) s
    have hMs_apply : ∀ i j : E, Ms_abs i j = evalUnivariate (g_abs (i, j)) s := fun _ _ ↦ rfl
    have hMs_nn : ∀ i j : E, 0 ≤ Ms_abs i j := fun i j ↦ by
      rw [hMs_apply, evalUnivariate_def]
      exact tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg hs0 n) (by rw [hg_abs_coeff]; positivity)
    have hrow : ∀ d : E × E →₀ ℕ,
        HasSum (fun n : ℕ ↦
          PowerSeries.coeff n (∏ p : E × E, g_abs p ^ d p) * s ^ n)
          (matrixMonomial d Ms_abs) := fun d ↦ by
      obtain ⟨hp_conv, hp_eval⟩ := univariateConvergesOn_finset_prod Finset.univ hrv
        (fun p _ ↦ (univariateConvergesOn_pow (hg_abs_conv p) (d p)).1)
      have hs_u := (summable_univariate_of_lt hp_conv hs_rv).of_norm
      have hev := hp_eval s hs_rv
      rw [evalUnivariate_def] at hev
      have hmon : (∏ p : E × E, evalUnivariate (g_abs p ^ d p) s) =
          matrixMonomial d Ms_abs := by
        rw [matrixMonomial_def]
        exact Finset.prod_congr rfl fun p _ ↦ by
          rw [hMs_apply]
          exact (univariateConvergesOn_pow (hg_abs_conv p) (d p)).2 s hs_rv
      rw [hmon] at hev
      exact (hev ▸ hs_u.hasSum).congr_fun fun n ↦ by ring
    rw [summable_prod_finsupp_nat_of_nonneg (fun dn ↦ mul_nonneg (abs_nonneg _)
      (mul_nonneg (hprod_le Finset.univ dn.1 dn.2).2 (pow_nonneg hs0 _)))]
    refine ⟨fun d ↦ ((hrow d).mul_left |MvPowerSeries.coeff d P|).summable, ?_⟩
    have htsum_row : ∀ d : E × E →₀ ℕ,
        (∑' n : ℕ, |MvPowerSeries.coeff d P| *
          (PowerSeries.coeff n (∏ p : E × E, g_abs p ^ d p) * s ^ n)) =
        |MvPowerSeries.coeff d P| * matrixMonomial d Ms_abs := fun d ↦
      ((hrow d).mul_left |MvPowerSeries.coeff d P|).tsum_eq
    simp_rw [htsum_row]
    refine Summable.of_nonneg_of_le
      (fun d ↦ by
        rw [matrixMonomial_def]
        exact mul_nonneg (abs_nonneg _)
          (Finset.prod_nonneg fun p _ ↦ pow_nonneg (hMs_nn p.1 p.2) _))
      (fun d ↦ ?_) (hP_def.2 (R / 2) (half_pos hP_def.1).le (half_lt_self hP_def.1))
    have hmon_le : matrixMonomial d Ms_abs ≤ (R / 2) ^ d.degree := by
      rw [matrixMonomial_def]
      have hdeg : d.degree = ∑ p : E × E, d p :=
        Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ Finsupp.notMem_support_iff.mp hp
      rw [hdeg]
      have hpow_sum : ∀ S : Finset (E × E),
          (∏ p ∈ S, (R / 2) ^ d p) = (R / 2) ^ (∑ p ∈ S, d p) := by
        intro S; induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
      rw [← hpow_sum Finset.univ]
      have hprod_le_S : ∀ S : Finset (E × E),
          (∏ q ∈ S, Ms_abs q.1 q.2 ^ d q) ≤ ∏ q ∈ S, (R / 2) ^ d q := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert q S hq ih =>
          rw [Finset.prod_insert hq, Finset.prod_insert hq]
          refine mul_le_mul (pow_le_pow_left₀ (hMs_nn q.1 q.2) ?_ (d q)) ih
            (Finset.prod_nonneg fun r _ ↦ pow_nonneg (hMs_nn r.1 r.2) _)
            (pow_nonneg (half_pos hP_def.1).le _)
          rw [hMs_apply]; exact (heval_abs_bound q hs0 hsδ.le).le
      exact hprod_le_S Finset.univ
    exact mul_le_mul_of_nonneg_left hmon_le (abs_nonneg _)
  have hsubst_conv : UnivariateConvergesOn (MvPowerSeries.subst g P) δ := by
    refine ⟨hδ_pos, fun s hs0 hsδ ↦ ?_⟩
    have hswap := (summable_prod_nat_finsupp_of_nonneg (f := fun nd : ℕ × (E × E →₀ ℕ) ↦
      |MvPowerSeries.coeff nd.2 P| *
        (PowerSeries.coeff nd.1 (∏ p : E × E, g_abs p ^ nd.2 p) * s ^ nd.1))
      (fun nd ↦ mul_nonneg (abs_nonneg _)
        (mul_nonneg (hprod_le Finset.univ nd.2 nd.1).2 (pow_nonneg hs0 _)))).mp
      (hdouble_sum hs0 hsδ).prod_symm
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hs0 _)) (fun n ↦ ?_) hswap.2
    rw [PowerSeries.coeff, MvPowerSeries.coeff_subst hhasSubst_g]
    have hfin := MvPowerSeries.coeff_subst_finite hhasSubst_g P (Finsupp.single () n)
    rw [finsum_eq_sum _ hfin]
    have h1 : |∑ d ∈ hfin.toFinset, MvPowerSeries.coeff d P •
          MvPowerSeries.coeff (Finsupp.single () n) (d.prod fun p e ↦ g p ^ e)| * s ^ n ≤
        (∑ d ∈ hfin.toFinset,
          |MvPowerSeries.coeff d P| *
            PowerSeries.coeff n (∏ p : E × E, g_abs p ^ d p)) * s ^ n := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs0 _)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ ↦ ?_)
      rw [smul_eq_mul, abs_mul, hd_prod_eq g d, ← PowerSeries.coeff]
      exact mul_le_mul_of_nonneg_left (hprod_le Finset.univ d n).1 (abs_nonneg _)
    have h2 : (∑ d ∈ hfin.toFinset,
          |MvPowerSeries.coeff d P| *
            PowerSeries.coeff n (∏ p : E × E, g_abs p ^ d p)) * s ^ n =
        ∑ d ∈ hfin.toFinset,
          |MvPowerSeries.coeff d P| *
            (PowerSeries.coeff n (∏ p : E × E, g_abs p ^ d p) * s ^ n) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ ↦ by ring
    have h3 : (∑ d ∈ hfin.toFinset,
          |MvPowerSeries.coeff d P| *
            (PowerSeries.coeff n (∏ p : E × E, g_abs p ^ d p) * s ^ n)) ≤
        ∑' d : E × E →₀ ℕ,
          |MvPowerSeries.coeff d P| *
            (PowerSeries.coeff n (∏ p : E × E, g_abs p ^ d p) * s ^ n) :=
      (hswap.1 n).sum_le_tsum hfin.toFinset fun d _ ↦
        mul_nonneg (abs_nonneg _)
          (mul_nonneg (hprod_le Finset.univ d n).2 (pow_nonneg hs0 _))
    exact le_trans (le_trans h1 h2.le) h3
  refine ⟨δ, hδ_pos, hδ_lt_rv.le, hInPoly, hsubst_conv, fun v hv ↦ ?_⟩
  have hv_rv : |v| < rv := lt_trans hv hδ_lt_rv
  let Mv : Matrix E E ℝ := Matrix.of fun i j ↦ evalUnivariate (g (i, j)) v
  have hMv_apply : ∀ i j : E, Mv i j = evalUnivariate (g (i, j)) v := fun _ _ ↦ rfl
  let term : (E × E →₀ ℕ) × ℕ → ℝ := fun dn ↦
    MvPowerSeries.coeff dn.1 P *
      (v ^ dn.2 * PowerSeries.coeff dn.2 (∏ p : E × E, g p ^ dn.1 p))
  have hterm_norm : Summable fun dn : (E × E →₀ ℕ) × ℕ ↦ ‖term dn‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun dn ↦ ?_)
      (hdouble_sum (abs_nonneg v) hv)
    dsimp only [term]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |v| ^ dn.2 * |PowerSeries.coeff dn.2 (∏ p : E × E, g p ^ dn.1 p)|
        ≤ |v| ^ dn.2 * PowerSeries.coeff dn.2 (∏ p : E × E, g_abs p ^ dn.1 p) :=
          mul_le_mul_of_nonneg_left (hprod_le Finset.univ dn.1 dn.2).1 (pow_nonneg (abs_nonneg v) _)
      _ = PowerSeries.coeff dn.2 (∏ p : E × E, g_abs p ^ dn.1 p) * |v| ^ dn.2 := mul_comm _ _
  have hterm_sum : Summable term := hterm_norm.of_norm
  have hrow_v : ∀ d : E × E →₀ ℕ,
      (∑' n : ℕ, term (d, n)) = MvPowerSeries.coeff d P * matrixMonomial d Mv :=
    fun d ↦ by
      dsimp only [term]
      rw [tsum_mul_left]
      congr 1
      obtain ⟨_, hp_eval⟩ := univariateConvergesOn_finset_prod Finset.univ hrv
        (fun p _ ↦ (univariateConvergesOn_pow (hg_conv p) (d p)).1)
      rw [← evalUnivariate_def, hp_eval v hv_rv, matrixMonomial_def]
      exact Finset.prod_congr rfl fun p _ ↦ by
        rw [hMv_apply]
        exact (univariateConvergesOn_pow (hg_conv p) (d p)).2 v hv_rv
  have hcol_v : ∀ n : ℕ,
      (∑' d : E × E →₀ ℕ, term (d, n)) =
        v ^ n * PowerSeries.coeff n (MvPowerSeries.subst g P) := fun n ↦ by
    dsimp only [term]
    have hfin := MvPowerSeries.coeff_subst_finite hhasSubst_g P (Finsupp.single () n)
    rw [PowerSeries.coeff, MvPowerSeries.coeff_subst hhasSubst_g, finsum_eq_sum _ hfin,
      Finset.mul_sum, tsum_eq_sum (s := hfin.toFinset)]
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [smul_eq_mul, hd_prod_eq g d, ← PowerSeries.coeff]
      ring
    · intro d hd
      have h0 : MvPowerSeries.coeff d P •
          MvPowerSeries.coeff (Finsupp.single () n) (d.prod fun p e ↦ g p ^ e) = 0 := by
        by_contra hne
        exact hd (hfin.mem_toFinset.mpr hne)
      rw [smul_eq_mul, hd_prod_eq g d, ← PowerSeries.coeff] at h0
      rcases mul_eq_zero.mp h0 with hP0 | hg0'
      · simp [hP0]
      · simp [hg0']
  change evalUnivariate (MvPowerSeries.subst g P) v = evalMatrixMvPowerSeries P Mv
  rw [evalUnivariate_def, evalMatrixMvPowerSeries_def]
  simp_rw [← hcol_v, ← hrow_v]
  exact Summable.tsum_comm (f := fun d n ↦ term (d, n)) hterm_sum

/-- **Local Analytic Multivariate Good–Lagrange Expansion**:
Suppose $f$ and $\Phi$ are represented on a matrix polydisk of radius $R > 0$ by convergent
multivariate power series $F$ and $\varphi$ with $\Phi_{ij}(0) \neq 0$, and $G(v)$ converges
entrywise on $(-r_v, r_v)$ with $G(0) = 0$ and satisfies $G(v) = v \bullet \Phi(G(v))$ for
$0 \le v < r_{\mathrm{eq}}$. Then $g = \mathrm{formalGoodLagrange}\,\varphi$, and there exists
$\delta > 0$ such that for all $|v| < \delta$,
$$f(G(v)) = \sum_{n=0}^\infty v^n \,\mathrm{goodLagrangeRho}\,f\,\Phi\,n.$$ -/
theorem analytic_good_lagrange_local {E : Type*} [Fintype E] [DecidableEq E]
    {F : MvPowerSeries (E × E) ℝ} {φ : E × E → MvPowerSeries (E × E) ℝ}
    {f : Matrix E E ℝ → ℝ} {Φ : Matrix E E ℝ → Matrix E E ℝ}
    {R : ℝ} (hR : 0 < R)
    (hF_conv : ConvergesOnPolydisk F R)
    (hF_eval : ∀ M, InPolydisk R M → f M = evalMatrixMvPowerSeries F M)
    (hφ_conv : ∀ p : E × E, ConvergesOnPolydisk (φ p) R)
    (hφ_eval : ∀ M, InPolydisk R M → ∀ i j : E,
      Φ M i j = evalMatrixMvPowerSeries (φ (i, j)) M)
    (hφ0 : ∀ p : E × E, MvPowerSeries.constantCoeff (φ p) ≠ 0)
    {g : E × E → PowerSeries ℝ} {G : ℝ → Matrix E E ℝ} {rv : ℝ} (hrv : 0 < rv)
    (hg0 : ∀ p : E × E, PowerSeries.constantCoeff (g p) = 0)
    (hg_conv : ∀ p : E × E, UnivariateConvergesOn (g p) rv)
    (hG_eval : ∀ v : ℝ, |v| < rv → ∀ i j : E, G v i j = evalUnivariate (g (i, j)) v)
    {r_eq : ℝ} (hr_eq : 0 < r_eq)
    (hG_fixed : ∀ v : ℝ, 0 ≤ v → v < r_eq → G v = v • Φ (G v)) :
    g = formalGoodLagrange φ ∧
      ∃ δ > 0, δ ≤ rv ∧
        UnivariateConvergesOn (MvPowerSeries.subst g F) δ ∧
        ∀ v : ℝ, |v| < δ →
          HasSum (fun n : ℕ ↦ v ^ n * goodLagrangeRho f Φ n) (f (G v)) := by
  have hsubst_φ : ∀ p : E × E, ∃ δp > 0, δp ≤ rv ∧
      (∀ v : ℝ, |v| < δp → InPolydisk R (Matrix.of fun i j ↦ evalUnivariate (g (i, j)) v)) ∧
      UnivariateConvergesOn (MvPowerSeries.subst g (φ p)) δp ∧
      ∀ v : ℝ, |v| < δp →
        evalUnivariate (MvPowerSeries.subst g (φ p)) v =
          evalMatrixMvPowerSeries (φ p) (Matrix.of fun i j ↦ evalUnivariate (g (i, j)) v) :=
    fun p ↦ exists_univariateConvergesOn_subst (hφ_conv p) hrv hg0 hg_conv
  choose δφ hδφ_pos hδφ_le hδφ_poly hδφ_conv hδφ_eval using hsubst_φ
  have hg_eq_formal : g = formalGoodLagrange φ := by
    have hg_fp : ∀ p : E × E, g p = PowerSeries.X * MvPowerSeries.subst g (φ p) := fun p ↦ by
      let δ₀ : ℝ := min (δφ p) r_eq
      have hδ₀_pos : 0 < δ₀ := lt_min (hδφ_pos p) hr_eq
      let rhs : PowerSeries ℝ := PowerSeries.X * MvPowerSeries.subst g (φ p)
      have hX_conv : UnivariateConvergesOn PowerSeries.X (δφ p) :=
        ⟨hδφ_pos p, fun _ _ _ ↦ summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
          rw [Finset.mem_singleton] at hn
          rw [PowerSeries.coeff_X, ite_eq_right hn, abs_zero, zero_mul]⟩
      obtain ⟨hrhs_conv, hrhs_eval⟩ := univariateConvergesOn_mul hX_conv (hδφ_conv p)
      have heval_X : ∀ v : ℝ, evalUnivariate PowerSeries.X v = v := fun v ↦ by
        rw [evalUnivariate_def, tsum_eq_single 1]
        · simp
        · intro n hn; rw [PowerSeries.coeff_X, ite_eq_right hn, mul_zero]
      have hg_δ₀ : UnivariateConvergesOn (g p) δ₀ :=
        ⟨hδ₀_pos, fun s hs0 hs_lt ↦
          (hg_conv p).2 s hs0 (lt_of_lt_of_le (lt_of_lt_of_le hs_lt (min_le_left _ _)) (hδφ_le p))⟩
      have hrhs_δ₀ : UnivariateConvergesOn rhs δ₀ :=
        ⟨hδ₀_pos, fun s hs0 hs_lt ↦
          hrhs_conv.2 s hs0 (lt_of_lt_of_le hs_lt (min_le_left _ _))⟩
      have han₁ : AnalyticOnNhd ℝ (evalUnivariate (g p)) (Set.Ioo (-δ₀) δ₀) := fun v hv ↦
        (hasFPowerSeriesOnBall_of_univariateConvergesOn hg_δ₀).analyticOnNhd v
          (mem_eball_zero_of_abs_lt hδ₀_pos (abs_lt.mpr hv))
      have han₂ : AnalyticOnNhd ℝ (evalUnivariate rhs) (Set.Ioo (-δ₀) δ₀) := fun v hv ↦
        (hasFPowerSeriesOnBall_of_univariateConvergesOn hrhs_δ₀).analyticOnNhd v
          (mem_eball_zero_of_abs_lt hδ₀_pos (abs_lt.mpr hv))
      have h_agree_pos : ∀ v : ℝ, 0 ≤ v → v < δ₀ →
          evalUnivariate (g p) v = evalUnivariate rhs v := fun v hv0 hv_lt ↦ by
        have hv_δφ : |v| < δφ p := by
          rw [abs_of_nonneg hv0]; exact lt_of_lt_of_le hv_lt (min_le_left _ _)
        have hv_rv : |v| < rv := lt_of_lt_of_le hv_δφ (hδφ_le p)
        have hv_req : v < r_eq := lt_of_lt_of_le hv_lt (min_le_right _ _)
        have hG_eq_ev : G v = Matrix.of fun i j ↦ evalUnivariate (g (i, j)) v := by
          ext i j; exact hG_eval v hv_rv i j
        have hGv_in : InPolydisk R (G v) := by
          rw [hG_eq_ev]; exact hδφ_poly p v hv_δφ
        calc evalUnivariate (g p) v
            = G v p.1 p.2 := (hG_eval v hv_rv p.1 p.2).symm
          _ = (v • Φ (G v)) p.1 p.2 := by rw [← hG_fixed v hv0 hv_req]
          _ = v * evalMatrixMvPowerSeries (φ p) (G v) := by
              rw [Matrix.smul_apply, smul_eq_mul, hφ_eval (G v) hGv_in p.1 p.2]
          _ = evalUnivariate PowerSeries.X v *
                evalUnivariate (MvPowerSeries.subst g (φ p)) v := by
              rw [heval_X, hG_eq_ev, hδφ_eval p v hv_δφ]
          _ = evalUnivariate rhs v := (hrhs_eval v hv_δφ).symm
      have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith, hδ₀_pos⟩
      have h0_closure : (0 : ℝ) ∈ closure ({v : ℝ |
          evalUnivariate (g p) v = evalUnivariate rhs v} \ {0}) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        let v₁ : ℝ := min (δ₀ / 2) (ε / 2)
        have hv₁_pos : 0 < v₁ := lt_min (half_pos hδ₀_pos) (half_pos hε)
        have hv₁_lt_δ₀ : v₁ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
        have hv₁_lt_ε : v₁ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
        refine ⟨v₁, ⟨h_agree_pos v₁ hv₁_pos.le hv₁_lt_δ₀, hv₁_pos.ne'⟩, ?_⟩
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hv₁_pos]
        exact hv₁_lt_ε
      have heq_on :=
        han₁.eqOn_of_preconnected_of_mem_closure han₂ isPreconnected_Ioo h0_mem h0_closure
      exact univariate_coeff_eq_of_eventuallyEq hg_δ₀ hrhs_δ₀ hδ₀_pos fun v hv ↦
        heq_on (abs_lt.mp hv)
    exact (existsUnique_formalGoodLagrange φ).unique ⟨hg0, hg_fp⟩
      ⟨constantCoeff_formalGoodLagrange φ, formalGoodLagrange_eq φ⟩
  obtain ⟨δ, hδ_pos, hδ_le_rv, hδ_poly, hδ_conv, hδ_eval⟩ :=
    exists_univariateConvergesOn_subst hF_conv hrv hg0 hg_conv
  refine ⟨hg_eq_formal, δ, hδ_pos, hδ_le_rv, hδ_conv, fun v hv ↦ ?_⟩
  have hv_rv : |v| < rv := lt_of_lt_of_le hv hδ_le_rv
  have hG_eq_ev : G v = Matrix.of fun i j ↦ evalUnivariate (g (i, j)) v := by
    ext i j; exact hG_eval v hv_rv i j
  have hGv_in : InPolydisk R (G v) := by rw [hG_eq_ev]; exact hδ_poly v hv
  have hf_eq : f (G v) = evalUnivariate (MvPowerSeries.subst g F) v := by
    rw [hF_eval (G v) hGv_in, hG_eq_ev, ← hδ_eval v hv]
  rw [hf_eq]
  have hs := (summable_univariate_of_lt hδ_conv hv).of_norm.hasSum
  refine hs.congr_fun fun n ↦ ?_
  rw [hg_eq_formal,
    multivariate_good_lagrange_powerSeries_coeff F φ f Φ hR hF_conv hφ_conv hF_eval hφ_eval hφ0 n]

/-! ### Section 4: Global Good–Lagrange expansion on `[0, 1]` and matrix powers -/

/-- **Global Analytic Multivariate Good–Lagrange Expansion on `[0, 1]`**:
Suppose $f$ and $\Phi$ admit convergent power-series representations $F$ and $\varphi$ on a
matrix polydisk around $0$ with $\Phi_{ij}(0) \neq 0$, $G(v)$ admits an entrywise convergent
power-series representation on $(-r_v, r_v)$ solving $G(v) = v \bullet \Phi(G(v))$ for small
$v \ge 0$, and $f(G(v))$ has an absolutely summable power-series representation
$\sum_{n=0}^\infty v^n c_n$ on $[0, 1]$ (as holds for every hitting-time generating function in the
paper, where $c_n \ge 0$ and $\sum_{n=0}^\infty c_n \le 1$). Then:
1. Every coefficient $c_n$ equals `goodLagrangeRho f Φ n`: $c_n = \rho(n)$.
2. For every $v \in [0, 1]$, $\sum_{n=0}^\infty v^n \rho(n) = f(G(v))$. -/
theorem analytic_good_lagrange_on_Icc {E : Type*} [Fintype E] [DecidableEq E]
    {F : MvPowerSeries (E × E) ℝ} {φ : E × E → MvPowerSeries (E × E) ℝ}
    {f : Matrix E E ℝ → ℝ} {Φ : Matrix E E ℝ → Matrix E E ℝ}
    {R : ℝ} (hR : 0 < R)
    (hF_conv : ConvergesOnPolydisk F R)
    (hF_eval : ∀ M, InPolydisk R M → f M = evalMatrixMvPowerSeries F M)
    (hφ_conv : ∀ p : E × E, ConvergesOnPolydisk (φ p) R)
    (hφ_eval : ∀ M, InPolydisk R M → ∀ i j : E,
      Φ M i j = evalMatrixMvPowerSeries (φ (i, j)) M)
    (hφ0 : ∀ p : E × E, MvPowerSeries.constantCoeff (φ p) ≠ 0)
    {g : E × E → PowerSeries ℝ} {G : ℝ → Matrix E E ℝ} {rv : ℝ} (hrv : 0 < rv)
    (hg0 : ∀ p : E × E, PowerSeries.constantCoeff (g p) = 0)
    (hg_conv : ∀ p : E × E, UnivariateConvergesOn (g p) rv)
    (hG_eval : ∀ v : ℝ, |v| < rv → ∀ i j : E, G v i j = evalUnivariate (g (i, j)) v)
    {r_eq : ℝ} (hr_eq : 0 < r_eq)
    (hG_fixed : ∀ v : ℝ, 0 ≤ v → v < r_eq → G v = v • Φ (G v))
    {c : ℕ → ℝ} (hc_sum : Summable fun n : ℕ ↦ |c n|)
    (hc_eval : ∀ v ∈ Set.Icc (0 : ℝ) 1, HasSum (fun n : ℕ ↦ v ^ n * c n) (f (G v))) :
    (∀ n : ℕ, c n = goodLagrangeRho f Φ n) ∧
      ∀ v ∈ Set.Icc (0 : ℝ) 1, HasSum (fun n : ℕ ↦ v ^ n * goodLagrangeRho f Φ n) (f (G v)) := by
  obtain ⟨hg_eq, δ, hδ_pos, _, hsubst_conv, hlocal⟩ :=
    analytic_good_lagrange_local hR hF_conv hF_eval hφ_conv hφ_eval hφ0
      hrv hg0 hg_conv hG_eval hr_eq hG_fixed
  let δ₁ : ℝ := min δ 1
  have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos zero_lt_one
  let C_ser : PowerSeries ℝ := PowerSeries.mk c
  have hC_coeff : ∀ n : ℕ, PowerSeries.coeff n C_ser = c n := fun n ↦ PowerSeries.coeff_mk n c
  have hC_conv : UnivariateConvergesOn C_ser 1 := by
    refine ⟨zero_lt_one, fun s hs0 hs1 ↦ ?_⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hs0 _))
      (fun n ↦ ?_) hc_sum
    rw [hC_coeff n]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hs0 hs1.le)
  have hC_δ₁ : UnivariateConvergesOn C_ser δ₁ :=
    ⟨hδ₁_pos, fun s hs0 hs_lt ↦ hC_conv.2 s hs0 (lt_of_lt_of_le hs_lt (min_le_right _ _))⟩
  have hsubst_δ₁ : UnivariateConvergesOn (MvPowerSeries.subst g F) δ₁ :=
    ⟨hδ₁_pos, fun s hs0 hs_lt ↦ hsubst_conv.2 s hs0 (lt_of_lt_of_le hs_lt (min_le_left _ _))⟩
  have han₁ : AnalyticOnNhd ℝ (evalUnivariate C_ser) (Set.Ioo (-δ₁) δ₁) := fun v hv ↦
    (hasFPowerSeriesOnBall_of_univariateConvergesOn hC_δ₁).analyticOnNhd v
      (mem_eball_zero_of_abs_lt hδ₁_pos (abs_lt.mpr hv))
  have han₂ : AnalyticOnNhd ℝ (evalUnivariate (MvPowerSeries.subst g F)) (Set.Ioo (-δ₁) δ₁) :=
    fun v hv ↦
      (hasFPowerSeriesOnBall_of_univariateConvergesOn hsubst_δ₁).analyticOnNhd v
        (mem_eball_zero_of_abs_lt hδ₁_pos (abs_lt.mpr hv))
  have h_agree_pos : ∀ v : ℝ, 0 ≤ v → v < δ₁ →
      evalUnivariate C_ser v = evalUnivariate (MvPowerSeries.subst g F) v := fun v hv0 hv_lt ↦ by
    have hv_Icc : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv0, (lt_of_lt_of_le hv_lt (min_le_right _ _)).le⟩
    have hv_δ : |v| < δ := by rw [abs_of_nonneg hv0]; exact lt_of_lt_of_le hv_lt (min_le_left _ _)
    have h1 : evalUnivariate C_ser v = f (G v) := by
      rw [evalUnivariate_def]
      simp_rw [hC_coeff]
      exact (hc_eval v hv_Icc).tsum_eq
    have h2 : evalUnivariate (MvPowerSeries.subst g F) v = f (G v) := by
      rw [evalUnivariate_def]
      have hrho := fun n ↦
        multivariate_good_lagrange_powerSeries_coeff F φ f Φ hR hF_conv hφ_conv
          hF_eval hφ_eval hφ0 n
      simp_rw [hg_eq, hrho]
      exact (hlocal v hv_δ).tsum_eq
    exact h1.trans h2.symm
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ₁) δ₁ := ⟨by linarith, hδ₁_pos⟩
  have h0_closure : (0 : ℝ) ∈ closure ({v : ℝ |
      evalUnivariate C_ser v = evalUnivariate (MvPowerSeries.subst g F) v} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let v₁ : ℝ := min (δ₁ / 2) (ε / 2)
    have hv₁_pos : 0 < v₁ := lt_min (half_pos hδ₁_pos) (half_pos hε)
    have hv₁_lt_δ₁ : v₁ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos)
    have hv₁_lt_ε : v₁ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    refine ⟨v₁, ⟨h_agree_pos v₁ hv₁_pos.le hv₁_lt_δ₁, hv₁_pos.ne'⟩, ?_⟩
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hv₁_pos]
    exact hv₁_lt_ε
  have heq_on := han₁.eqOn_of_preconnected_of_mem_closure han₂ isPreconnected_Ioo h0_mem h0_closure
  have hser_eq : C_ser = MvPowerSeries.subst g F :=
    univariate_coeff_eq_of_eventuallyEq hC_δ₁ hsubst_δ₁ hδ₁_pos fun v hv ↦ heq_on (abs_lt.mp hv)
  have hcoeff_eq : ∀ n : ℕ, c n = goodLagrangeRho f Φ n := fun n ↦ by
    have hcn := congrArg (PowerSeries.coeff n) hser_eq
    rw [hC_coeff n, hg_eq,
      multivariate_good_lagrange_powerSeries_coeff F φ f Φ hR hF_conv hφ_conv
        hF_eval hφ_eval hφ0 n] at hcn
    exact hcn
  refine ⟨hcoeff_eq, fun v hv ↦ ?_⟩
  have hcongr : (fun n : ℕ ↦ v ^ n * goodLagrangeRho f Φ n) = fun n : ℕ ↦ v ^ n * c n := by
    ext n; rw [hcoeff_eq n]
  rw [hcongr]
  exact hc_eval v hv

/-- Convenience projection of `analytic_good_lagrange_on_Icc` extracting the coefficient identity
$c_n = \mathrm{goodLagrangeRho}\,f\,\Phi\,n$. -/
theorem analytic_good_lagrange_coeff_eq {E : Type*} [Fintype E] [DecidableEq E]
    {F : MvPowerSeries (E × E) ℝ} {φ : E × E → MvPowerSeries (E × E) ℝ}
    {f : Matrix E E ℝ → ℝ} {Φ : Matrix E E ℝ → Matrix E E ℝ}
    {R : ℝ} (hR : 0 < R)
    (hF_conv : ConvergesOnPolydisk F R)
    (hF_eval : ∀ M, InPolydisk R M → f M = evalMatrixMvPowerSeries F M)
    (hφ_conv : ∀ p : E × E, ConvergesOnPolydisk (φ p) R)
    (hφ_eval : ∀ M, InPolydisk R M → ∀ i j : E,
      Φ M i j = evalMatrixMvPowerSeries (φ (i, j)) M)
    (hφ0 : ∀ p : E × E, MvPowerSeries.constantCoeff (φ p) ≠ 0)
    {g : E × E → PowerSeries ℝ} {G : ℝ → Matrix E E ℝ} {rv : ℝ} (hrv : 0 < rv)
    (hg0 : ∀ p : E × E, PowerSeries.constantCoeff (g p) = 0)
    (hg_conv : ∀ p : E × E, UnivariateConvergesOn (g p) rv)
    (hG_eval : ∀ v : ℝ, |v| < rv → ∀ i j : E, G v i j = evalUnivariate (g (i, j)) v)
    {r_eq : ℝ} (hr_eq : 0 < r_eq)
    (hG_fixed : ∀ v : ℝ, 0 ≤ v → v < r_eq → G v = v • Φ (G v))
    {c : ℕ → ℝ} (hc_sum : Summable fun n : ℕ ↦ |c n|)
    (hc_eval : ∀ v ∈ Set.Icc (0 : ℝ) 1, HasSum (fun n : ℕ ↦ v ^ n * c n) (f (G v)))
    (n : ℕ) :
    c n = goodLagrangeRho f Φ n :=
  (analytic_good_lagrange_on_Icc hR hF_conv hF_eval hφ_conv hφ_eval hφ0
    hrv hg0 hg_conv hG_eval hr_eq hG_fixed hc_sum hc_eval).1 n

/-- **Matrix-Power Multivariate Good–Lagrange Expansion on `[0, 1]`**:
Suppose $\Phi$ admits a convergent power-series representation $\varphi$ on a matrix polydisk around
$0$ with $\Phi_{ij}(0) \neq 0$, $G(v)$ admits an entrywise convergent power-series representation
solving $G(v) = v \bullet \Phi(G(v))$ for small $v \ge 0$, and $G(v)^a$ has an entrywise
absolutely summable power-series expansion $\sum_{n=0}^\infty v^n C_n$ on $v \in [0, 1]$. Then:
1. $C_n = \mathrm{goodLagrangeMat}\,\Phi\,n\,a$ for every $n \in \mathbb{N}$.
2. Entrywise for all $v \in [0, 1]$ and $i, j \in E$,
   $(G(v)^a)_{ij} = \sum_{n=0}^\infty v^n \,\mathrm{goodLagrangeMat}\,\Phi\,n\,a\,i\,j$. -/
theorem analytic_good_lagrange_matrix_pow_on_Icc {E : Type*} [Fintype E] [DecidableEq E]
    {φ : E × E → MvPowerSeries (E × E) ℝ} {Φ : Matrix E E ℝ → Matrix E E ℝ}
    {R : ℝ} (hR : 0 < R)
    (hφ_conv : ∀ p : E × E, ConvergesOnPolydisk (φ p) R)
    (hφ_eval : ∀ M, InPolydisk R M → ∀ i j : E,
      Φ M i j = evalMatrixMvPowerSeries (φ (i, j)) M)
    (hφ0 : ∀ p : E × E, MvPowerSeries.constantCoeff (φ p) ≠ 0)
    {g : E × E → PowerSeries ℝ} {G : ℝ → Matrix E E ℝ} {rv : ℝ} (hrv : 0 < rv)
    (hg0 : ∀ p : E × E, PowerSeries.constantCoeff (g p) = 0)
    (hg_conv : ∀ p : E × E, UnivariateConvergesOn (g p) rv)
    (hG_eval : ∀ v : ℝ, |v| < rv → ∀ i j : E, G v i j = evalUnivariate (g (i, j)) v)
    {r_eq : ℝ} (hr_eq : 0 < r_eq)
    (hG_fixed : ∀ v : ℝ, 0 ≤ v → v < r_eq → G v = v • Φ (G v))
    (a : ℕ) {C : ℕ → Matrix E E ℝ}
    (hC_sum : ∀ i j : E, Summable fun n : ℕ ↦ |C n i j|)
    (hC_eval : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ i j : E,
      HasSum (fun n : ℕ ↦ v ^ n * C n i j) ((G v ^ a) i j)) :
    (∀ n : ℕ, C n = goodLagrangeMat Φ n a) ∧
      ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ i j : E,
        HasSum (fun n : ℕ ↦ v ^ n * goodLagrangeMat Φ n a i j) ((G v ^ a) i j) := by
  have hentry : ∀ i j : E,
      (∀ n : ℕ, C n i j = goodLagrangeMat Φ n a i j) ∧
        ∀ v ∈ Set.Icc (0 : ℝ) 1,
          HasSum (fun n : ℕ ↦ v ^ n * goodLagrangeMat Φ n a i j) ((G v ^ a) i j) :=
    fun i j ↦ by
      obtain ⟨hc, hsum⟩ := analytic_good_lagrange_on_Icc hR
        (convergesOnPolydisk_matrixVar_pow hR a i j).1
        (fun M hM ↦ ((convergesOnPolydisk_matrixVar_pow hR a i j).2 M hM).symm)
        hφ_conv hφ_eval hφ0 hrv hg0 hg_conv hG_eval hr_eq hG_fixed
        (hC_sum i j) (fun v hv ↦ hC_eval v hv i j)
      simp_rw [← goodLagrangeMat_apply] at hc hsum
      exact ⟨hc, hsum⟩
  exact ⟨fun n ↦ Matrix.ext fun i j ↦ (hentry i j).1 n, fun v hv i j ↦ (hentry i j).2 v hv⟩

/-- Convenience projection of `analytic_good_lagrange_matrix_pow_on_Icc` extracting the exact
matrix coefficient identity $C_n = \mathrm{goodLagrangeMat}\,\Phi\,n\,a$. -/
theorem analytic_good_lagrange_matrix_pow_coeff {E : Type*} [Fintype E] [DecidableEq E]
    {φ : E × E → MvPowerSeries (E × E) ℝ} {Φ : Matrix E E ℝ → Matrix E E ℝ}
    {R : ℝ} (hR : 0 < R)
    (hφ_conv : ∀ p : E × E, ConvergesOnPolydisk (φ p) R)
    (hφ_eval : ∀ M, InPolydisk R M → ∀ i j : E,
      Φ M i j = evalMatrixMvPowerSeries (φ (i, j)) M)
    (hφ0 : ∀ p : E × E, MvPowerSeries.constantCoeff (φ p) ≠ 0)
    {g : E × E → PowerSeries ℝ} {G : ℝ → Matrix E E ℝ} {rv : ℝ} (hrv : 0 < rv)
    (hg0 : ∀ p : E × E, PowerSeries.constantCoeff (g p) = 0)
    (hg_conv : ∀ p : E × E, UnivariateConvergesOn (g p) rv)
    (hG_eval : ∀ v : ℝ, |v| < rv → ∀ i j : E, G v i j = evalUnivariate (g (i, j)) v)
    {r_eq : ℝ} (hr_eq : 0 < r_eq)
    (hG_fixed : ∀ v : ℝ, 0 ≤ v → v < r_eq → G v = v • Φ (G v))
    (a : ℕ) {C : ℕ → Matrix E E ℝ}
    (hC_sum : ∀ i j : E, Summable fun n : ℕ ↦ |C n i j|)
    (hC_eval : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ i j : E,
      HasSum (fun n : ℕ ↦ v ^ n * C n i j) ((G v ^ a) i j))
    (n : ℕ) :
    C n = goodLagrangeMat Φ n a :=
  (analytic_good_lagrange_matrix_pow_on_Icc hR hφ_conv hφ_eval hφ0 hrv hg0 hg_conv hG_eval
    hr_eq hG_fixed a hC_sum hC_eval).1 n

/-! ### Section 5: Counterexample to unguarded meromorphic functions with a pole at `0` -/

/-- Explicit $1 \times 1$ compound binomial counterexample showing why analyticity at $\mathbf{0}$
(absence of a pole at $\mathbf{0}$) is required: with constant claim-zero probability
$\Phi \equiv 1$ (`G v = v • 1`, corresponding to deterministic zero claims $C_k \equiv 0$, so
$\Lambda(0) = [1]$ has strictly positive entries and is invertible), the non-negative meromorphic
function $f(M) = (M_{00})^{-2}$ on $\mathbb{R}^{1 \times 1} \setminus \{0\}$ satisfies
$f(G_v) = v^{-2} \to +\infty$ as $v \to 0^+$, so no power series in non-negative powers
$\sum_{n=0}^\infty v^n \rho(n)$ can equal $f(G_v)$ on $(0, \delta)$ for any $\delta > 0$. -/
theorem not_exists_nonneg_power_series_for_pole_at_zero :
    let G : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun v ↦ v • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Φ : Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    (∀ v : ℝ, G v = v • Φ (G v)) ∧
    ¬ ∃ (ρ : ℕ → ℝ) (δ : ℝ), 0 < δ ∧
      ∀ v ∈ Set.Ioo (0 : ℝ) δ,
        HasSum (fun n : ℕ ↦ v ^ n * ρ n) ((G v 0 0) ^ (2 : ℕ))⁻¹ := by
  refine ⟨fun _ ↦ rfl, ?_⟩
  rintro ⟨ρ, δ, hδ, hsum⟩
  let v₁ : ℝ := δ / 2
  have hv₁_pos : 0 < v₁ := half_pos hδ
  have hsum_v₁ : Summable fun n : ℕ ↦ |ρ n| * v₁ ^ n := by
    let v₂ : ℝ := 3 * δ / 4
    have hv₂_pos : 0 < v₂ := by dsimp [v₂]; linarith
    have hv₂_mem : v₂ ∈ Set.Ioo (0 : ℝ) δ := ⟨hv₂_pos, by dsimp [v₂]; linarith⟩
    have htend0 := (hsum v₂ hv₂_mem).summable.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (htend0.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one))
    let r : ℝ := v₁ / v₂
    have hr_nn : 0 ≤ r := div_nonneg hv₁_pos.le hv₂_pos.le
    have hr_lt1 : r < 1 := (div_lt_one hv₂_pos).mpr (by dsimp [v₁, v₂]; linarith)
    refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ ↦ r ^ n)
      (summable_geometric_of_lt_one hr_nn hr_lt1) ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hdist : dist (v₂ ^ n * ρ n) 0 < 1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (pow_pos hv₂_pos n)] at hdist
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hv₁_pos.le n))]
    have hv₁_eq : v₁ ^ n = r ^ n * v₂ ^ n := by
      rw [← mul_pow, div_mul_cancel₀ _ hv₂_pos.ne']
    rw [hv₁_eq]
    calc |ρ n| * (r ^ n * v₂ ^ n) = r ^ n * (v₂ ^ n * |ρ n|) := by ring
      _ ≤ r ^ n * 1 := mul_le_mul_of_nonneg_left hdist.le (pow_nonneg hr_nn n)
      _ = r ^ n := mul_one _
  let M_bound : ℝ := ∑' n : ℕ, |ρ n| * v₁ ^ n
  have hM_nn : 0 ≤ M_bound :=
    tsum_nonneg fun n ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hv₁_pos.le n)
  let v₀ : ℝ := min (v₁ / 2) (1 / (M_bound + 2))
  have hv₀_pos : 0 < v₀ := lt_min (half_pos hv₁_pos) (div_pos zero_lt_one (by linarith))
  have hv₀_le_v₁ : v₀ ≤ v₁ := le_trans (min_le_left _ _) (half_lt_self hv₁_pos).le
  have hv₀_mem : v₀ ∈ Set.Ioo (0 : ℝ) δ := ⟨hv₀_pos, lt_of_le_of_lt hv₀_le_v₁ (half_lt_self hδ)⟩
  have hval := (hsum v₀ hv₀_mem).tsum_eq
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hval
  have hle_M : (v₀ ^ 2)⁻¹ ≤ M_bound := by
    rw [← hval]
    have hnorm_sum : Summable fun n : ℕ ↦ ‖v₀ ^ n * ρ n‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_v₁
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hv₀_pos n), mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv₀_pos.le hv₀_le_v₁ n) (abs_nonneg _)
    calc ∑' n : ℕ, v₀ ^ n * ρ n
        ≤ ‖∑' n : ℕ, v₀ ^ n * ρ n‖ := Real.le_norm_self _
      _ ≤ ∑' n : ℕ, ‖v₀ ^ n * ρ n‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ M_bound := hnorm_sum.tsum_le_tsum (fun n ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hv₀_pos n), mul_comm]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hv₀_pos.le hv₀_le_v₁ n) (abs_nonneg _)) hsum_v₁
  have hv₀_le_inv : v₀ ≤ 1 / (M_bound + 2) := min_le_right _ _
  have hv₀_le_one : v₀ ≤ 1 := le_trans hv₀_le_inv ((div_le_one (by linarith)).mpr (by linarith))
  have hsq_le : v₀ ^ 2 ≤ 1 / (M_bound + 2) := by
    calc v₀ ^ 2 = v₀ * v₀ := sq v₀
      _ ≤ v₀ * 1 := mul_le_mul_of_nonneg_left hv₀_le_one hv₀_pos.le
      _ = v₀ := mul_one v₀
      _ ≤ 1 / (M_bound + 2) := hv₀_le_inv
  have hinv_ge : M_bound + 2 ≤ (v₀ ^ 2)⁻¹ := by
    have h1 := one_div_le_one_div_of_le (pow_pos hv₀_pos 2) hsq_le
    simpa [one_div_one_div] using h1
  linarith

end Papers.arxiv_2507_16448
