module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Xuan Vu, "Computing Polynomial
   Representation in Subrings of Multivariate Polynomial Rings", arXiv:2504.21708 (v1),
   https://arxiv.org/abs/2504.21708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
public import TauCeti.RingTheory.MvPowerSeries.Order
public import Papers.arxiv_2504_21708.StraightLineProgram

import Mathlib.Data.Nat.Log

/-!
# Newton-Hensel Lifting for Multivariate Polynomial Systems

This module formalizes Section 2 ("Newton-Hensel lifting") of Thi Xuan Vu,
*Computing Polynomial Representation in Subrings of Multivariate Polynomial Rings*
(`arXiv:2504.21708v1`).

Given a system of $n$ polynomials $P = (p_1, \dots, p_n)$ in $K[\mathbf{x}, \mathbf{u}]^n$, where
$\mathbf{x} = (x_1, \dots, x_n)$ are the primary variables (`Sum.inl : Fin n → Fin n ⊕ Fin m`) and
$\mathbf{u} = (u_1, \dots, u_m)$ are the parameter variables (`Sum.inr : Fin m → Fin n ⊕ Fin m`),
together with a point $\alpha \in K^n$ satisfying $P(\alpha, \mathbf{0}) = \mathbf{0}$ and
$\det \mathrm{Jac}_{\mathbf{x}}(P)(\alpha, \mathbf{0}) \in K^\times$, Newton-Hensel iteration lifted
in the formal power series ring $K[[\mathbf{u}]]$ produces a quadratically convergent sequence
$\mathbf{v}^{(k)} \in K[[\mathbf{u}]]^n$ converging to the unique power series solution
$\mathbf{v} \in K[[\mathbf{u}]]^n$ of $P(\mathbf{v}, \mathbf{u}) = \mathbf{0}$ with constant term
$\mathbf{v}(\mathbf{0}) = \alpha$.

## Main declarations

- `Papers.«arxiv-2504.21708».specZeroU`, `Papers.«arxiv-2504.21708».evalAtZeroU`,
  `Papers.«arxiv-2504.21708».evalSeries`, `Papers.«arxiv-2504.21708».evalSeriesVec`,
  `Papers.«arxiv-2504.21708».constantCoeff_evalSeries`: specialization of $p \in K[\mathbf{x},
  \mathbf{u}]$ at $\mathbf{u} = \mathbf{0}$, evaluation at $(\alpha, \mathbf{0})$, and substitution
  of formal power series $\mathbf{v} \in K[[\mathbf{u}]]^n$.
- `Papers.«arxiv-2504.21708».polyJacobianX`, `Papers.«arxiv-2504.21708».jacobianXAtZero`,
  `Papers.«arxiv-2504.21708».jacobianXAtZero_eq_jacobiMatrixAt_specZeroU`,
  `Papers.«arxiv-2504.21708».jacobianXSeries`,
  `Papers.«arxiv-2504.21708».constantCoeff_det_jacobianXSeries`: partial Jacobian matrix with
  respect to $\mathbf{x}$ over $K[\mathbf{x}, \mathbf{u}]$, evaluated at $(\alpha, \mathbf{0})$ and
  at $(\mathbf{v}, \mathbf{u}) \in K[[\mathbf{u}]]^{n + m}$.
- `Papers.«arxiv-2504.21708».le_order_mulVec`,
  `Papers.«arxiv-2504.21708».le_order_evalSeries_sub`,
  `Papers.«arxiv-2504.21708».two_mul_le_order_evalSeries_sub_linear`: first-order Lipschitz order
  bound and second-order multivariate Taylor order bound in $K[[\mathbf{u}]]$.
- `Papers.«arxiv-2504.21708».newtonLiftSeq`, `Papers.«arxiv-2504.21708».liftingAlg`,
  `Papers.«arxiv-2504.21708».liftingAlgRaw`: Newton-Hensel lifting sequence $\mathbf{v}^{(k)}$ and
  degree-truncated lifting algorithm outputs.
- `Papers.«arxiv-2504.21708».constantCoeff_newtonLiftSeq`,
  `Papers.«arxiv-2504.21708».constantCoeff_det_jacobianXSeries_newtonLiftSeq`,
  `Papers.«arxiv-2504.21708».isUnit_det_jacobianXSeries_newtonLiftSeq`,
  `Papers.«arxiv-2504.21708».two_pow_le_order_evalSeries_newtonLiftSeq`,
  `Papers.«arxiv-2504.21708».two_pow_le_order_newtonLiftSeq_succ_sub`: well-definedness and
  quadratic order convergence of the Newton-Hensel lifting sequence.
- `Papers.«arxiv-2504.21708».newtonPowerSeriesSol`,
  `Papers.«arxiv-2504.21708».existsUnique_powerSeries_sol`,
  `Papers.«arxiv-2504.21708».two_pow_le_order_newtonLiftSeq_sub_sol`,
  `Papers.«arxiv-2504.21708».truncTotal_newtonLiftSeq_eq_truncTotal_sol_of_lt`,
  `Papers.«arxiv-2504.21708».coeff_newtonLiftSeq_eq_coeff_sol_of_lt`: existence, uniqueness, and
  truncation accuracy of the formal power series root $\mathbf{v} \in K[[\mathbf{u}]]^n$.
- `Papers.«arxiv-2504.21708».truncIdeal`, `Papers.«arxiv-2504.21708».mem_truncIdeal_iff`,
  `Papers.«arxiv-2504.21708».sub_truncTotal_mem_truncIdeal`,
  `Papers.«arxiv-2504.21708».truncTotal_evalSeries_newtonLiftSeq_mem_truncIdeal`: monomial
  truncation ideal $\langle \mathbf{u} \rangle^\delta$ and ideal-membership characterization.
- `Papers.«arxiv-2504.21708».liftingStepCost`, `Papers.«arxiv-2504.21708».liftingTotalCost`,
  `Papers.«arxiv-2504.21708».liftingTotalCost_le_of_monotone`,
  `Papers.«arxiv-2504.21708».liftingTotalCost_le_two_mul_of_superadditive`,
  `Papers.«arxiv-2504.21708».liftingTruncatedCost`,
  `Papers.«arxiv-2504.21708».liftingTruncatedCost_le_of_monotone`,
  `Papers.«arxiv-2504.21708».liftingTruncatedCost_le_two_mul_log`,
  `Papers.«arxiv-2504.21708».isSoftONat_liftingTruncatedCost`,
  `Papers.«arxiv-2504.21708».proposition_2_1`: arithmetic operation counts, superadditive geometric
  bound, uniform $\tilde{O}((n L + n^4) \mathcal{M}(\max(1, \delta), m))$ asymptotic bound over all
  $(n, L, m, \delta)$ with $m > 0$, and bundled Proposition 2.1 over arbitrary field extensions
  $E / K$ (including $\overline{K}$).

## Source correspondence

- `main.tex` (Section 2, lines 268–493):
  - Proposition 2.1 (lines 281–298):
    `proposition_2_1`, `existsUnique_powerSeries_sol`, `two_pow_le_order_newtonLiftSeq_sub_sol`,
    `truncTotal_newtonLiftSeq_eq_truncTotal_sol_of_lt`, `liftingAlg_eq_truncTotal_sol`,
    `isSoftONat_liftingTruncatedCost`.
  - Algorithm 1 (lines 301–343):
    `newtonLiftSeq`, `liftingAlg`, `liftingAlgRaw`.
  - Example 2.2 and truncation-convention witnesses live in
    `Papers.«arxiv-2504.21708».NewtonHenselExamples`.
  - Lemma 2.3 (lines 374–434):
    `constantCoeff_newtonLiftSeq`, `constantCoeff_det_jacobianXSeries_newtonLiftSeq`,
    `isUnit_det_jacobianXSeries_newtonLiftSeq`,
    `constantCoeff_det_jacobianXSeries_newtonLiftSeq_ne_zero`,
    `two_pow_le_order_evalSeries_newtonLiftSeq`, `two_pow_le_order_newtonLiftSeq_succ_sub`.
  - Lemma 2.4 (lines 464–491):
    `liftingStepCost`, `liftingTotalCost`, `liftingTotalCost_le_of_monotone`,
    `liftingTotalCost_le_two_mul_of_superadditive`, `liftingTruncatedCost`,
    `liftingTruncatedCost_le_of_monotone`, `liftingTruncatedCost_le_two_mul_log`,
    `isSoftONat_liftingTruncatedCost`.

## Formalization notes

In `arXiv:2504.21708v1`, line 276 defines $\langle \mathbf{u} \rangle^\delta$ as the ideal generated
by all monomials of total degree $\ge \delta + 1$ (so reduction modulo $\langle \mathbf{u}
\rangle^\delta$ retains all terms of degree $\le \delta$). Under this $\delta + 1$ convention:
1. Lemma 2.3(b) (line 377) asserts $p_i(\mathbf{v}^{(k)}, \mathbf{u}) = 0 \bmod \langle \mathbf{u}
   \rangle^{2^k}$, which at $k = 0$ requires all terms of degree $\le 1$ of $p_i(\alpha,
   \mathbf{u})$ to vanish; this fails on Example 2.2 (`errata_lemma2_2_k0_degree_one_nonzero`),
   where $p_1(-1, 3, u_1, u_2) = -u_1$ has degree-$1$ coefficient $-1 \neq 0$. The sharp invariant
   that holds for all $k \ge 0$ is vanishing of all terms of degree $< 2^k$, i.e., order $\ge 2^k$
   (`two_pow_le_order_evalSeries_newtonLiftSeq`).
2. Proposition 2.1 (line 291) and Algorithm 1 (lines 327, 341) use $\lceil \log_2(\delta) \rceil$
   iterations to obtain agreement modulo $\langle \mathbf{u} \rangle^\delta$ (terms of degree
   $\le \delta$); at $\delta = 2$, $\lceil \log_2(2) \rceil = 1$ iteration produces the purely
   linear first iterate $\mathbf{v}^{(1)}$, whose degree-$2$ coefficient of $u_1^2$ on Example 2.2
   is $0 \neq 5/64$ (`errata_prop2_1_delta2_clog_one_degree_two_mismatch`). After $k$ iterations,
   $\mathbf{v}^{(k)}$ agrees with $\mathbf{v}$ on all terms of degree $< 2^k$
   (`two_pow_le_order_newtonLiftSeq_sub_sol`), so agreement up to degree $\le \delta$ holds at
   $k = \lceil \log_2(\delta + 1) \rceil$ (`liftingAlg_eq_truncTotal_sol`), while
   $k = \lceil \log_2(\delta) \rceil$ gives agreement on all terms of degree $< \delta$
   (`truncTotal_liftingAlgRaw_eq_truncTotal_sol`).
3. Lemma 2.4 (lines 464–491) states the complexity bound $O((n L + n^4) \mathcal{M}(\delta, m))$
   by citing monotonicity of $\mathcal{M}$. Monotonicity alone yields a
   $(\lceil \log_2(\delta + 1) \rceil + 1)$ logarithmic factor
   (`liftingTruncatedCost_le_two_mul_log`,
   `isSoftONat_liftingTruncatedCost`), whereas collapsing the geometric sum to
   $2 (n L + n^4) \mathcal{M}(2^{K+1}, m)$ (`liftingTotalCost_le_two_mul_of_superadditive`) requires
   superadditivity under doubling ($2 \mathcal{M}(d, m) \le \mathcal{M}(2 d, m)$), and bounding
   $\mathcal{M}(2^{K+1}, m)$ in terms of $\mathcal{M}(\delta, m)$ requires bounded doubling of
   $\mathcal{M}$.
-/

public section

namespace Papers.arxiv_2504_21708

open Matrix

/-! ### 1. Polynomial Evaluation in Power Series and Partial Jacobians -/

section EvalAndJacobian

variable {K : Type*} [CommRing K] {n m : ℕ}

/-- Specialization $p(\mathbf{x}, 0, \dots, 0) \in K[\mathbf{x}]$ of a polynomial
$p \in K[\mathbf{x}, \mathbf{u}]$, setting all parameter variables $\mathbf{u}$ (`Sum.inr`) to
$0$. -/
noncomputable def specZeroU (p : MvPolynomial (Fin n ⊕ Fin m) K) : MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X 0) p

/-- Definitional expansion of `specZeroU`. -/
theorem specZeroU_def (p : MvPolynomial (Fin n ⊕ Fin m) K) :
    specZeroU p = MvPolynomial.aeval (Sum.elim MvPolynomial.X 0) p := by rfl

/-- Specializing a constant polynomial `C a` at $\mathbf{u} = \mathbf{0}$ yields `C a`. -/
@[simp, grind =] theorem specZeroU_C (a : K) :
    specZeroU (MvPolynomial.C a : MvPolynomial (Fin n ⊕ Fin m) K) = MvPolynomial.C a := by
  simp [specZeroU]

/-- Specializing `0` at $\mathbf{u} = \mathbf{0}$ yields `0`. -/
@[simp] theorem specZeroU_zero : specZeroU (0 : MvPolynomial (Fin n ⊕ Fin m) K) = 0 := by
  simp [specZeroU]

/-- Specializing `1` at $\mathbf{u} = \mathbf{0}$ yields `1`. -/
@[simp] theorem specZeroU_one : specZeroU (1 : MvPolynomial (Fin n ⊕ Fin m) K) = 1 := by
  simp [specZeroU]

/-- Specializing an $\mathbf{x}$-variable `X (Sum.inl i)` at $\mathbf{u} = \mathbf{0}$ yields
`X i`. -/
@[simp, grind =] theorem specZeroU_X_inl (i : Fin n) :
    specZeroU (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin m) K) =
      MvPolynomial.X i := by simp [specZeroU]

/-- Specializing a $\mathbf{u}$-variable `X (Sum.inr l)` at $\mathbf{u} = \mathbf{0}$ yields
`0`. -/
@[simp, grind =] theorem specZeroU_X_inr (l : Fin m) :
    specZeroU (MvPolynomial.X (Sum.inr l) : MvPolynomial (Fin n ⊕ Fin m) K) = 0 := by
  simp [specZeroU]

/-- `specZeroU` preserves addition. -/
@[simp] theorem specZeroU_add (p q : MvPolynomial (Fin n ⊕ Fin m) K) :
    specZeroU (p + q) = specZeroU p + specZeroU q := map_add _ p q

/-- `specZeroU` preserves subtraction. -/
@[simp] theorem specZeroU_sub (p q : MvPolynomial (Fin n ⊕ Fin m) K) :
    specZeroU (p - q) = specZeroU p - specZeroU q := map_sub _ p q

/-- `specZeroU` preserves negation. -/
@[simp] theorem specZeroU_neg (p : MvPolynomial (Fin n ⊕ Fin m) K) :
    specZeroU (-p) = -specZeroU p := map_neg _ p

/-- `specZeroU` preserves multiplication. -/
@[simp] theorem specZeroU_mul (p q : MvPolynomial (Fin n ⊕ Fin m) K) :
    specZeroU (p * q) = specZeroU p * specZeroU q := map_mul _ p q

/-- `specZeroU` commutes with partial differentiation with respect to the primary variables
$\mathbf{x}$. -/
theorem pderiv_specZeroU (j : Fin n) (p : MvPolynomial (Fin n ⊕ Fin m) K) :
    MvPolynomial.pderiv j (specZeroU p) = specZeroU (MvPolynomial.pderiv (Sum.inl j) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p s ih =>
    rcases s with i | l
    · simp only [specZeroU_mul, specZeroU_X_inl, MvPolynomial.pderiv_mul, ih,
        specZeroU_add, MvPolynomial.pderiv_X]
      congr 1
      by_cases hji : j = i
      · subst hji; simp
      · have hne : (Sum.inl j : Fin n ⊕ Fin m) ≠ Sum.inl i := fun h ↦ hji (Sum.inl.inj h)
        simp [Pi.single_eq_of_ne (Ne.symm hji), Pi.single_eq_of_ne (Ne.symm hne)]
    · simp [MvPolynomial.pderiv_X]

/-- Evaluation $p(\alpha, 0, \dots, 0) \in K$ of a polynomial $p \in K[\mathbf{x}, \mathbf{u}]$ at
$\mathbf{x} = \alpha$ and $\mathbf{u} = \mathbf{0}$. -/
noncomputable def evalAtZeroU (p : MvPolynomial (Fin n ⊕ Fin m) K) (α : Fin n → K) : K :=
  MvPolynomial.eval (Sum.elim α 0) p

/-- Definitional expansion of `evalAtZeroU`. -/
theorem evalAtZeroU_def (p : MvPolynomial (Fin n ⊕ Fin m) K) (α : Fin n → K) :
    evalAtZeroU p α = MvPolynomial.eval (Sum.elim α 0) p := by rfl

/-- Evaluating `C a` at $(\alpha, \mathbf{0})$ returns `a`. -/
@[simp, grind =] theorem evalAtZeroU_C (a : K) (α : Fin n → K) :
    evalAtZeroU (MvPolynomial.C a : MvPolynomial (Fin n ⊕ Fin m) K) α = a := by simp [evalAtZeroU]

/-- Evaluating `0` at $(\alpha, \mathbf{0})$ returns `0`. -/
@[simp] theorem evalAtZeroU_zero (α : Fin n → K) :
    evalAtZeroU (0 : MvPolynomial (Fin n ⊕ Fin m) K) α = 0 := by simp [evalAtZeroU]

/-- Evaluating `1` at $(\alpha, \mathbf{0})$ returns `1`. -/
@[simp] theorem evalAtZeroU_one (α : Fin n → K) :
    evalAtZeroU (1 : MvPolynomial (Fin n ⊕ Fin m) K) α = 1 := by simp [evalAtZeroU]

/-- Evaluating `X (Sum.inl i)` at $(\alpha, \mathbf{0})$ returns `α i`. -/
@[simp, grind =] theorem evalAtZeroU_X_inl (i : Fin n) (α : Fin n → K) :
    evalAtZeroU (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin m) K) α = α i := by
  simp [evalAtZeroU]

/-- Evaluating `X (Sum.inr l)` at $(\alpha, \mathbf{0})$ returns `0`. -/
@[simp, grind =] theorem evalAtZeroU_X_inr (l : Fin m) (α : Fin n → K) :
    evalAtZeroU (MvPolynomial.X (Sum.inr l) : MvPolynomial (Fin n ⊕ Fin m) K) α = 0 := by
  simp [evalAtZeroU]

/-- `evalAtZeroU` preserves addition. -/
@[simp] theorem evalAtZeroU_add (p q : MvPolynomial (Fin n ⊕ Fin m) K) (α : Fin n → K) :
    evalAtZeroU (p + q) α = evalAtZeroU p α + evalAtZeroU q α := map_add _ p q

/-- `evalAtZeroU` preserves subtraction. -/
@[simp] theorem evalAtZeroU_sub (p q : MvPolynomial (Fin n ⊕ Fin m) K) (α : Fin n → K) :
    evalAtZeroU (p - q) α = evalAtZeroU p α - evalAtZeroU q α := map_sub _ p q

/-- `evalAtZeroU` preserves negation. -/
@[simp] theorem evalAtZeroU_neg (p : MvPolynomial (Fin n ⊕ Fin m) K) (α : Fin n → K) :
    evalAtZeroU (-p) α = -evalAtZeroU p α := map_neg _ p

/-- `evalAtZeroU` preserves multiplication. -/
@[simp] theorem evalAtZeroU_mul (p q : MvPolynomial (Fin n ⊕ Fin m) K) (α : Fin n → K) :
    evalAtZeroU (p * q) α = evalAtZeroU p α * evalAtZeroU q α := map_mul _ p q

/-- `evalAtZeroU p α` coincides with evaluating `specZeroU p` at `α`. -/
theorem evalAtZeroU_eq_eval_specZeroU (p : MvPolynomial (Fin n ⊕ Fin m) K) (α : Fin n → K) :
    evalAtZeroU p α = MvPolynomial.eval α (specZeroU p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p s ih => rcases s with i | l <;> simp [ih]

/-- Evaluation $p(\mathbf{v}, \mathbf{u}) \in K[[\mathbf{u}]]$ of a polynomial
$p \in K[\mathbf{x}, \mathbf{u}]$ at a vector of formal power series
$\mathbf{v} = (v_1, \dots, v_n) \in K[[\mathbf{u}]]^n$ and the power series variables
$\mathbf{u} = (X_1, \dots, X_m)$. -/
noncomputable def evalSeries (p : MvPolynomial (Fin n ⊕ Fin m) K)
    (v : Fin n → MvPowerSeries (Fin m) K) : MvPowerSeries (Fin m) K :=
  MvPolynomial.aeval (Sum.elim v MvPowerSeries.X) p

/-- Definitional expansion of `evalSeries`. -/
theorem evalSeries_def (p : MvPolynomial (Fin n ⊕ Fin m) K)
    (v : Fin n → MvPowerSeries (Fin m) K) :
    evalSeries p v = MvPolynomial.aeval (Sum.elim v MvPowerSeries.X) p := by rfl

/-- Evaluating a constant polynomial `C a` at $(\mathbf{v}, \mathbf{u})$ yields the constant power
series `C a`. -/
@[simp, grind =] theorem evalSeries_C (a : K) (v : Fin n → MvPowerSeries (Fin m) K) :
    evalSeries (MvPolynomial.C a : MvPolynomial (Fin n ⊕ Fin m) K) v = MvPowerSeries.C a := by
  simp [evalSeries]; rfl

/-- Evaluating `0` at $(\mathbf{v}, \mathbf{u})$ yields `0`. -/
@[simp] theorem evalSeries_zero (v : Fin n → MvPowerSeries (Fin m) K) :
    evalSeries (0 : MvPolynomial (Fin n ⊕ Fin m) K) v = 0 := by simp [evalSeries]

/-- Evaluating `1` at $(\mathbf{v}, \mathbf{u})$ yields `1`. -/
@[simp] theorem evalSeries_one (v : Fin n → MvPowerSeries (Fin m) K) :
    evalSeries (1 : MvPolynomial (Fin n ⊕ Fin m) K) v = 1 := by simp [evalSeries]

/-- Evaluating an $\mathbf{x}$-variable `X (Sum.inl i)` at $(\mathbf{v}, \mathbf{u})$ returns
`v i`. -/
@[simp, grind =] theorem evalSeries_X_inl (i : Fin n) (v : Fin n → MvPowerSeries (Fin m) K) :
    evalSeries (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin m) K) v = v i := by
  simp [evalSeries]

/-- Evaluating a $\mathbf{u}$-variable `X (Sum.inr l)` at $(\mathbf{v}, \mathbf{u})$ returns the
power series indeterminate `MvPowerSeries.X l`. -/
@[simp, grind =] theorem evalSeries_X_inr (l : Fin m) (v : Fin n → MvPowerSeries (Fin m) K) :
    evalSeries (MvPolynomial.X (Sum.inr l) : MvPolynomial (Fin n ⊕ Fin m) K) v =
      MvPowerSeries.X l := by simp [evalSeries]

/-- `evalSeries` preserves addition. -/
@[simp] theorem evalSeries_add (p q : MvPolynomial (Fin n ⊕ Fin m) K)
    (v : Fin n → MvPowerSeries (Fin m) K) :
    evalSeries (p + q) v = evalSeries p v + evalSeries q v := map_add _ p q

/-- `evalSeries` preserves subtraction. -/
@[simp] theorem evalSeries_sub (p q : MvPolynomial (Fin n ⊕ Fin m) K)
    (v : Fin n → MvPowerSeries (Fin m) K) :
    evalSeries (p - q) v = evalSeries p v - evalSeries q v := map_sub _ p q

/-- `evalSeries` preserves negation. -/
@[simp] theorem evalSeries_neg (p : MvPolynomial (Fin n ⊕ Fin m) K)
    (v : Fin n → MvPowerSeries (Fin m) K) :
    evalSeries (-p) v = -evalSeries p v := map_neg _ p

/-- `evalSeries` preserves multiplication. -/
@[simp] theorem evalSeries_mul (p q : MvPolynomial (Fin n ⊕ Fin m) K)
    (v : Fin n → MvPowerSeries (Fin m) K) :
    evalSeries (p * q) v = evalSeries p v * evalSeries q v := map_mul _ p q

/-- `evalSeries` preserves powers. -/
@[simp] theorem evalSeries_pow (p : MvPolynomial (Fin n ⊕ Fin m) K) (d : ℕ)
    (v : Fin n → MvPowerSeries (Fin m) K) :
    evalSeries (p ^ d) v = evalSeries p v ^ d := map_pow _ p d

/-- `evalSeries` preserves finite sums. -/
theorem evalSeries_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin m) K) (v : Fin n → MvPowerSeries (Fin m) K) :
    evalSeries (∑ i ∈ s, f i) v = ∑ i ∈ s, evalSeries (f i) v := map_sum _ f s

/-- Componentwise evaluation $(p_1(\mathbf{v}, \mathbf{u}), \dots, p_n(\mathbf{v}, \mathbf{u}))$ of
a polynomial system $P \in K[\mathbf{x}, \mathbf{u}]^n$ at a formal power series vector
$\mathbf{v} \in K[[\mathbf{u}]]^n$. -/
noncomputable def evalSeriesVec (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (v : Fin n → MvPowerSeries (Fin m) K) : Fin n → MvPowerSeries (Fin m) K :=
  fun i ↦ evalSeries (P i) v

/-- Definitional expansion of `evalSeriesVec`. -/
theorem evalSeriesVec_def (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (v : Fin n → MvPowerSeries (Fin m) K) :
    evalSeriesVec P v = fun i ↦ evalSeries (P i) v := by rfl

/-- Componentwise application of `evalSeriesVec`. -/
@[simp, grind =] theorem evalSeriesVec_apply (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (v : Fin n → MvPowerSeries (Fin m) K) (i : Fin n) :
    evalSeriesVec P v i = evalSeries (P i) v := by rfl

/-- The constant coefficient of $p(\mathbf{v}, \mathbf{u})$ equals $p(\mathbf{v}(\mathbf{0}),
\mathbf{0})$. -/
theorem constantCoeff_evalSeries (p : MvPolynomial (Fin n ⊕ Fin m) K)
    (v : Fin n → MvPowerSeries (Fin m) K) :
    MvPowerSeries.constantCoeff (evalSeries p v) =
      evalAtZeroU p (fun i ↦ MvPowerSeries.constantCoeff (v i)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p s ih => rcases s with i | l <;> simp [ih]

/-- The partial Jacobian matrix $\mathrm{Jac}_{\mathbf{x}}(P) \in M_{n \times n}(K[\mathbf{x},
\mathbf{u}])$ of a polynomial system $P = (p_1, \dots, p_n)$ with respect to the primary variables
$\mathbf{x} = (x_1, \dots, x_n)$. -/
noncomputable def polyJacobianX (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin m) K) :=
  Matrix.of fun i j ↦ MvPolynomial.pderiv (Sum.inl j) (P i)

/-- Definitional expansion of `polyJacobianX`. -/
theorem polyJacobianX_def (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) :
    polyJacobianX P = Matrix.of fun i j ↦ MvPolynomial.pderiv (Sum.inl j) (P i) := by rfl

/-- The `(i, j)`-entry of `polyJacobianX P` is $\frac{\partial p_i}{\partial x_j}$. -/
@[simp, grind =] theorem polyJacobianX_apply (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (i j : Fin n) : polyJacobianX P i j = MvPolynomial.pderiv (Sum.inl j) (P i) := by rfl

/-- The partial Jacobian matrix $\mathrm{Jac}_{\mathbf{x}}(P)(\alpha, \mathbf{0}) \in
M_{n \times n}(K)$ evaluated at $\mathbf{x} = \alpha$ and $\mathbf{u} = \mathbf{0}$. -/
noncomputable def jacobianXAtZero (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) (α : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  (polyJacobianX P).map (fun q ↦ evalAtZeroU q α)

/-- Definitional expansion of `jacobianXAtZero`. -/
theorem jacobianXAtZero_def (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) (α : Fin n → K) :
    jacobianXAtZero P α = (polyJacobianX P).map (fun q ↦ evalAtZeroU q α) := by rfl

/-- The `(i, j)`-entry of `jacobianXAtZero P α` is $\frac{\partial p_i}{\partial x_j}(\alpha,
\mathbf{0})$. -/
@[simp, grind =] theorem jacobianXAtZero_apply (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (α : Fin n → K) (i j : Fin n) :
    jacobianXAtZero P α i j = evalAtZeroU (MvPolynomial.pderiv (Sum.inl j) (P i)) α := by rfl

/-- `jacobianXAtZero P α` coincides with `TauCeti.jacobiMatrixAt` of the $\mathbf{u} = \mathbf{0}$
specialized polynomial system `fun i ↦ specZeroU (P i)` at `α`. -/
theorem jacobianXAtZero_eq_jacobiMatrixAt_specZeroU
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) (α : Fin n → K) :
    jacobianXAtZero P α = TauCeti.jacobiMatrixAt (fun i ↦ specZeroU (P i)) α := by
  ext i j
  rw [jacobianXAtZero_apply, TauCeti.jacobiMatrixAt_apply, pderiv_specZeroU,
    evalAtZeroU_eq_eval_specZeroU]

/-- The partial Jacobian matrix $\mathrm{Jac}_{\mathbf{x}}(P)(\mathbf{v}, \mathbf{u}) \in
M_{n \times n}(K[[\mathbf{u}]])$ evaluated at a formal power series vector
$\mathbf{v} \in K[[\mathbf{u}]]^n$. -/
noncomputable def jacobianXSeries (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (v : Fin n → MvPowerSeries (Fin m) K) :
    Matrix (Fin n) (Fin n) (MvPowerSeries (Fin m) K) :=
  (polyJacobianX P).map (fun q ↦ evalSeries q v)

/-- Definitional expansion of `jacobianXSeries`. -/
theorem jacobianXSeries_def (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (v : Fin n → MvPowerSeries (Fin m) K) :
    jacobianXSeries P v = (polyJacobianX P).map (fun q ↦ evalSeries q v) := by rfl

/-- The `(i, j)`-entry of `jacobianXSeries P v` is $\frac{\partial p_i}{\partial x_j}(\mathbf{v},
\mathbf{u})$. -/
@[simp, grind =] theorem jacobianXSeries_apply (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (v : Fin n → MvPowerSeries (Fin m) K) (i j : Fin n) :
    jacobianXSeries P v i j = evalSeries (MvPolynomial.pderiv (Sum.inl j) (P i)) v := by rfl

/-- Applying `MvPowerSeries.constantCoeff` entrywise to `jacobianXSeries P v` recovers
`jacobianXAtZero P (fun i ↦ MvPowerSeries.constantCoeff (v i))`. -/
theorem mapMatrix_constantCoeff_jacobianXSeries (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (v : Fin n → MvPowerSeries (Fin m) K) :
    (MvPowerSeries.constantCoeff : MvPowerSeries (Fin m) K →+* K).mapMatrix
      (jacobianXSeries P v) =
      jacobianXAtZero P (fun i ↦ MvPowerSeries.constantCoeff (v i)) := by
  ext i j; simp [constantCoeff_evalSeries]

/-- The constant coefficient of $\det \mathrm{Jac}_{\mathbf{x}}(P)(\mathbf{v}, \mathbf{u})$ equals
$\det \mathrm{Jac}_{\mathbf{x}}(P)(\mathbf{v}(\mathbf{0}), \mathbf{0})$. -/
theorem constantCoeff_det_jacobianXSeries (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (v : Fin n → MvPowerSeries (Fin m) K) :
    MvPowerSeries.constantCoeff (jacobianXSeries P v).det =
      (jacobianXAtZero P (fun i ↦ MvPowerSeries.constantCoeff (v i))).det := by
  rw [RingHom.map_det, mapMatrix_constantCoeff_jacobianXSeries]

end EvalAndJacobian

/-! ### 2. Taylor Expansion and Order Lemmas in $K[[\mathbf{u}]]$ -/

section TaylorOrder

variable {K : Type*} [CommRing K] {n m : ℕ}

/-- Multiplying a power series of order at least `d` on the right by any power series preserves
order at least `d`. -/
private lemma le_order_mul_right {d : ℕ∞} {f : MvPowerSeries (Fin m) K} (hf : d ≤ f.order)
    (g : MvPowerSeries (Fin m) K) : d ≤ (f * g).order := by
  simpa using (add_le_add hf zero_le).trans MvPowerSeries.le_order_mul

/-- Multiplying a power series of order at least `d` on the left by any power series preserves
order at least `d`. -/
private lemma le_order_mul_left {d : ℕ∞} (f : MvPowerSeries (Fin m) K)
    {g : MvPowerSeries (Fin m) K} (hg : d ≤ g.order) : d ≤ (f * g).order := by
  rw [mul_comm]; exact le_order_mul_right hg f

/-- A finite sum of power series each of order at least `d` has order at least `d`. -/
private lemma le_order_finset_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) K)
    {d : ℕ∞} (hf : ∀ i ∈ s, d ≤ (f i).order) :
    d ≤ (∑ i ∈ s, f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact MvPowerSeries.le_order_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Matrix-vector multiplication over $K[[\mathbf{u}]]$ preserves a common lower bound `d` on the
orders of the vector components. -/
theorem le_order_mulVec {d : ℕ∞}
    (A : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin m) K))
    {u : Fin n → MvPowerSeries (Fin m) K} (hu : ∀ j, d ≤ (u j).order) (i : Fin n) :
    d ≤ (A.mulVec u i).order := by
  rw [Matrix.mulVec, dotProduct]
  exact le_order_finset_sum Finset.univ _ fun j _ ↦ le_order_mul_left (A i j) (hu j)

/-- **First-order Lipschitz order bound for `evalSeries`**: if `d ≤ (w j - v j).order` for all
$j \in \{1, \dots, n\}$, then $d \le \mathrm{order}(p(\mathbf{w}, \mathbf{u}) - p(\mathbf{v},
\mathbf{u}))$ for every $p \in K[\mathbf{x}, \mathbf{u}]$. -/
theorem le_order_evalSeries_sub {d : ℕ∞} {w v : Fin n → MvPowerSeries (Fin m) K}
    (hwv : ∀ j, d ≤ (w j - v j).order) (p : MvPolynomial (Fin n ⊕ Fin m) K) :
    d ≤ (evalSeries p w - evalSeries p v).order := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq =>
    have heq : evalSeries (p + q) w - evalSeries (p + q) v =
        (evalSeries p w - evalSeries p v) + (evalSeries q w - evalSeries q v) := by
      simp only [evalSeries_add]; ring
    rw [heq]; exact MvPowerSeries.le_order_add ihp ihq
  | mul_X p s ih =>
    rcases s with j | l
    · have heq : evalSeries (p * MvPolynomial.X (Sum.inl j)) w -
          evalSeries (p * MvPolynomial.X (Sum.inl j)) v =
          (evalSeries p w - evalSeries p v) * w j + evalSeries p v * (w j - v j) := by
        simp only [evalSeries_mul, evalSeries_X_inl]; ring
      rw [heq]
      exact MvPowerSeries.le_order_add
        (le_order_mul_right ih (w j)) (le_order_mul_left (evalSeries p v) (hwv j))
    · have heq : evalSeries (p * MvPolynomial.X (Sum.inr l)) w -
          evalSeries (p * MvPolynomial.X (Sum.inr l)) v =
          (evalSeries p w - evalSeries p v) * MvPowerSeries.X l := by
        simp only [evalSeries_mul, evalSeries_X_inr]; ring
      rw [heq]; exact le_order_mul_right ih (MvPowerSeries.X l)

/-- **Second-order multivariate Taylor order bound for `evalSeries`**: if `d ≤ (w j - v j).order`
for all $j \in \{1, \dots, n\}$, then for every $p \in K[\mathbf{x}, \mathbf{u}]$, the first-order
Taylor remainder
$p(\mathbf{w}, \mathbf{u}) - \bigl(p(\mathbf{v}, \mathbf{u}) + \sum_{j=1}^n \frac{\partial
p}{\partial x_j}(\mathbf{v}, \mathbf{u}) (w_j - v_j)\bigr)$
has order at least $2 d$. -/
theorem two_mul_le_order_evalSeries_sub_linear {d : ℕ∞}
    {w v : Fin n → MvPowerSeries (Fin m) K} (hwv : ∀ j, d ≤ (w j - v j).order)
    (p : MvPolynomial (Fin n ⊕ Fin m) K) :
    2 * d ≤ (evalSeries p w - (evalSeries p v +
      ∑ j : Fin n, evalSeries (MvPolynomial.pderiv (Sum.inl j) p) v * (w j - v j))).order := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq =>
    have heq :
        evalSeries (p + q) w - (evalSeries (p + q) v +
          ∑ j : Fin n, evalSeries (MvPolynomial.pderiv (Sum.inl j) (p + q)) v * (w j - v j)) =
        (evalSeries p w - (evalSeries p v +
          ∑ j : Fin n, evalSeries (MvPolynomial.pderiv (Sum.inl j) p) v * (w j - v j))) +
        (evalSeries q w - (evalSeries q v +
          ∑ j : Fin n, evalSeries (MvPolynomial.pderiv (Sum.inl j) q) v * (w j - v j))) := by
      simp only [evalSeries_add, map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [heq]; exact MvPowerSeries.le_order_add ihp ihq
  | mul_X p s ih =>
    rcases s with j₀ | l
    · have hsum :
          ∑ j : Fin n,
            evalSeries (MvPolynomial.pderiv (Sum.inl j) (p * MvPolynomial.X (Sum.inl j₀))) v *
              (w j - v j) =
          (∑ j : Fin n, evalSeries (MvPolynomial.pderiv (Sum.inl j) p) v * (w j - v j)) * v j₀ +
            evalSeries p v * (w j₀ - v j₀) := by
        have hX : ∑ j : Fin n,
            evalSeries (p * MvPolynomial.pderiv (Sum.inl j)
              (MvPolynomial.X (Sum.inl j₀) : MvPolynomial (Fin n ⊕ Fin m) K)) v * (w j - v j) =
            evalSeries p v * (w j₀ - v j₀) := by
          rw [Finset.sum_eq_single j₀]
          · simp [MvPolynomial.pderiv_X]
          · intro j _ hjj₀
            have hne : (Sum.inl j₀ : Fin n ⊕ Fin m) ≠ Sum.inl j :=
              fun h ↦ hjj₀ (Sum.inl.inj h.symm)
            simp [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne]
          · exact fun h ↦ (h (Finset.mem_univ j₀)).elim
        calc
          ∑ j : Fin n,
              evalSeries (MvPolynomial.pderiv (Sum.inl j) (p * MvPolynomial.X (Sum.inl j₀))) v *
                (w j - v j)
            = ∑ j : Fin n,
                (evalSeries (MvPolynomial.pderiv (Sum.inl j) p) v * v j₀ * (w j - v j) +
                  evalSeries (p * MvPolynomial.pderiv (Sum.inl j)
                    (MvPolynomial.X (Sum.inl j₀))) v * (w j - v j)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [MvPolynomial.pderiv_mul, evalSeries_add, evalSeries_mul, evalSeries_X_inl,
                add_mul]
          _ = (∑ j : Fin n, evalSeries (MvPolynomial.pderiv (Sum.inl j) p) v * (w j - v j)) * v j₀ +
                evalSeries p v * (w j₀ - v j₀) := by
              rw [Finset.sum_add_distrib, hX, Finset.sum_mul]
              congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have heq :
          evalSeries (p * MvPolynomial.X (Sum.inl j₀)) w -
            (evalSeries (p * MvPolynomial.X (Sum.inl j₀)) v +
              ∑ j : Fin n,
                evalSeries (MvPolynomial.pderiv (Sum.inl j) (p * MvPolynomial.X (Sum.inl j₀))) v *
                  (w j - v j)) =
          (evalSeries p w - (evalSeries p v +
            ∑ j : Fin n, evalSeries (MvPolynomial.pderiv (Sum.inl j) p) v * (w j - v j))) * v j₀ +
            (evalSeries p w - evalSeries p v) * (w j₀ - v j₀) := by
        rw [hsum, evalSeries_mul, evalSeries_mul, evalSeries_X_inl, evalSeries_X_inl]; ring
      rw [heq]
      refine MvPowerSeries.le_order_add (le_order_mul_right ih (v j₀)) ?_
      rw [two_mul]
      exact (add_le_add (le_order_evalSeries_sub hwv p) (hwv j₀)).trans MvPowerSeries.le_order_mul
    · have hsum :
          ∑ j : Fin n,
            evalSeries (MvPolynomial.pderiv (Sum.inl j) (p * MvPolynomial.X (Sum.inr l))) v *
              (w j - v j) =
          (∑ j : Fin n, evalSeries (MvPolynomial.pderiv (Sum.inl j) p) v * (w j - v j)) *
            MvPowerSeries.X l := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hne : (Sum.inr l : Fin n ⊕ Fin m) ≠ Sum.inl j := Sum.inr_ne_inl
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne,
          mul_zero, add_zero, evalSeries_mul, evalSeries_X_inr]; ring
      have heq :
          evalSeries (p * MvPolynomial.X (Sum.inr l)) w -
            (evalSeries (p * MvPolynomial.X (Sum.inr l)) v +
              ∑ j : Fin n,
                evalSeries (MvPolynomial.pderiv (Sum.inl j) (p * MvPolynomial.X (Sum.inr l))) v *
                  (w j - v j)) =
          (evalSeries p w - (evalSeries p v +
            ∑ j : Fin n, evalSeries (MvPolynomial.pderiv (Sum.inl j) p) v * (w j - v j))) *
              MvPowerSeries.X l := by
        rw [hsum, evalSeries_mul, evalSeries_mul, evalSeries_X_inr, evalSeries_X_inr]; ring
      rw [heq]; exact le_order_mul_right ih (MvPowerSeries.X l)

end TaylorOrder

/-! ### 3. Algorithm 1 and Lemma 2.2: Newton-Hensel Lifting Sequence and Quadratic Convergence -/

section NewtonLiftSeq

variable {K : Type*} [CommRing K] {n m : ℕ}

/-- The Newton-Hensel lifting sequence $\mathbf{v}^{(k)} \in K[[\mathbf{u}]]^n$ attached to a
polynomial system $P \in K[\mathbf{x}, \mathbf{u}]^n$ and initial point $\alpha \in K^n$:
$\mathbf{v}^{(0)} = \alpha$ and
$\mathbf{v}^{(k+1)} = \mathbf{v}^{(k)} - \mathrm{Jac}_{\mathbf{x}}(P)(\mathbf{v}^{(k)},
\mathbf{u})^{-1} P(\mathbf{v}^{(k)}, \mathbf{u})$. -/
noncomputable def newtonLiftSeq (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) (α : Fin n → K) :
    ℕ → (Fin n → MvPowerSeries (Fin m) K)
  | 0 => fun i ↦ MvPowerSeries.C (α i)
  | k + 1 =>
      let v := newtonLiftSeq P α k
      v - (jacobianXSeries P v)⁻¹.mulVec (evalSeriesVec P v)

/-- Definitional formula for `newtonLiftSeq` at $k = 0$. -/
@[simp, grind =] theorem newtonLiftSeq_zero (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (α : Fin n → K) : newtonLiftSeq P α 0 = fun i ↦ MvPowerSeries.C (α i) := by rfl

/-- Componentwise formula for `newtonLiftSeq` at $k = 0$. -/
@[simp, grind =] theorem newtonLiftSeq_zero_apply (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (α : Fin n → K) (i : Fin n) : newtonLiftSeq P α 0 i = MvPowerSeries.C (α i) := by rfl

/-- Recurrence formula for `newtonLiftSeq` at $k + 1$. -/
theorem newtonLiftSeq_succ (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) (α : Fin n → K) (k : ℕ) :
    newtonLiftSeq P α (k + 1) = newtonLiftSeq P α k -
      (jacobianXSeries P (newtonLiftSeq P α k))⁻¹.mulVec
        (evalSeriesVec P (newtonLiftSeq P α k)) := by rfl

/-- Componentwise recurrence formula for `newtonLiftSeq` at $k + 1$. -/
theorem newtonLiftSeq_succ_apply (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (α : Fin n → K) (k : ℕ) (i : Fin n) :
    newtonLiftSeq P α (k + 1) i = newtonLiftSeq P α k i -
      ((jacobianXSeries P (newtonLiftSeq P α k))⁻¹.mulVec
        (evalSeriesVec P (newtonLiftSeq P α k))) i := by rfl

/-- The difference $\mathbf{v}^{(k+1)} - \mathbf{v}^{(k)}$ equals
$-\mathrm{Jac}_{\mathbf{x}}(P)(\mathbf{v}^{(k)}, \mathbf{u})^{-1} P(\mathbf{v}^{(k)},
\mathbf{u})$. -/
theorem newtonLiftSeq_succ_sub (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (α : Fin n → K) (k : ℕ) :
    newtonLiftSeq P α (k + 1) - newtonLiftSeq P α k =
      -(jacobianXSeries P (newtonLiftSeq P α k))⁻¹.mulVec
        (evalSeriesVec P (newtonLiftSeq P α k)) := sub_sub_cancel_left _ _

/-- The degree-$\le \delta$ polynomial output of the Newton-Hensel lifting algorithm, truncating
$\mathbf{v}^{(\lceil \log_2(\delta + 1) \rceil)}$ to total degree $\le \delta$ (via
`MvPowerSeries.truncTotal (δ + 1)`). -/
noncomputable def liftingAlg (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (α : Fin n → K) (δ : ℕ) : Fin n → MvPolynomial (Fin m) K :=
  fun i ↦ MvPowerSeries.truncTotal (δ + 1) (newtonLiftSeq P α (Nat.clog 2 (δ + 1)) i)

/-- Definitional expansion of `liftingAlg`. -/
theorem liftingAlg_def (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) (α : Fin n → K) (δ : ℕ) :
    liftingAlg P α δ =
      fun i ↦ MvPowerSeries.truncTotal (δ + 1) (newtonLiftSeq P α (Nat.clog 2 (δ + 1)) i) := by
  rfl

/-- Componentwise expansion of `liftingAlg`. -/
@[simp, grind =] theorem liftingAlg_apply (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (α : Fin n → K) (δ : ℕ) (i : Fin n) :
    liftingAlg P α δ i =
      MvPowerSeries.truncTotal (δ + 1) (newtonLiftSeq P α (Nat.clog 2 (δ + 1)) i) := by rfl

/-- The raw iterate $\mathbf{v}^{(\lceil \log_2(\delta) \rceil)} \in K[[\mathbf{u}]]^n$ after
$\lceil \log_2(\delta) \rceil$ Newton-Hensel steps. -/
noncomputable def liftingAlgRaw (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (α : Fin n → K) (δ : ℕ) : Fin n → MvPowerSeries (Fin m) K :=
  newtonLiftSeq P α (Nat.clog 2 δ)

/-- Definitional expansion of `liftingAlgRaw`. -/
theorem liftingAlgRaw_def (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) (α : Fin n → K) (δ : ℕ) :
    liftingAlgRaw P α δ = newtonLiftSeq P α (Nat.clog 2 δ) := by rfl

/-- Componentwise expansion of `liftingAlgRaw`. -/
@[simp, grind =] theorem liftingAlgRaw_apply (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (α : Fin n → K) (δ : ℕ) (i : Fin n) :
    liftingAlgRaw P α δ i = newtonLiftSeq P α (Nat.clog 2 δ) i := by rfl

/-- Simultaneous inductive invariant for the Newton-Hensel lifting sequence: at every iteration
$k \ge 0$, the constant term of $\mathbf{v}^{(k)}$ is $\alpha$ and every component of
$P(\mathbf{v}^{(k)}, \mathbf{u})$ has order at least $2^k$. -/
private theorem newtonLiftSeq_invariant {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K}
    {α : Fin n → K} (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det) (k : ℕ) :
    (∀ i, MvPowerSeries.constantCoeff (newtonLiftSeq P α k i) = α i) ∧
      (∀ i, (2 ^ k : ℕ∞) ≤ (evalSeries (P i) (newtonLiftSeq P α k)).order) := by
  induction k with
  | zero =>
    refine ⟨fun i ↦ by simp, fun i ↦ ?_⟩
    rw [pow_zero]; refine MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr ?_
    rw [constantCoeff_evalSeries]; simpa using hroot i
  | succ k ih =>
    obtain ⟨hconst, hord⟩ := ih
    set vk := newtonLiftSeq P α k
    set vk1 := newtonLiftSeq P α (k + 1)
    have hdet_vk : IsUnit (jacobianXSeries P vk).det := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_det_jacobianXSeries]
      simpa [hconst] using hdet
    have hstep_ord : ∀ j, (2 ^ k : ℕ∞) ≤ (vk1 j - vk j).order := fun j ↦ by
      have hsub : vk1 j - vk j = -((jacobianXSeries P vk)⁻¹.mulVec (evalSeriesVec P vk) j) := by
        simp [vk1, vk, newtonLiftSeq_succ_apply]
      rw [hsub, MvPowerSeries.order_neg]
      exact le_order_mulVec (jacobianXSeries P vk)⁻¹ hord j
    have hconst1 : ∀ i, MvPowerSeries.constantCoeff (vk1 i) = α i := fun i ↦ by
      have h1 : (1 : ℕ∞) ≤ (2 ^ k : ℕ∞) := by exact_mod_cast Nat.one_le_two_pow
      have hzero : MvPowerSeries.constantCoeff (vk1 i - vk i) = 0 :=
        MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mp (h1.trans (hstep_ord i))
      rw [map_sub, sub_eq_zero] at hzero; exact hzero.trans (hconst i)
    have hlin_cancel : ∀ i,
        evalSeries (P i) vk +
          ∑ j : Fin n,
            evalSeries (MvPolynomial.pderiv (Sum.inl j) (P i)) vk * (vk1 j - vk j) = 0 := by
      have hvec : (jacobianXSeries P vk).mulVec (vk1 - vk) = -evalSeriesVec P vk := by
        rw [newtonLiftSeq_succ_sub, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hdet_vk, Matrix.one_mulVec]
      intro i; have hi := congrFun hvec i
      simp only [Matrix.mulVec, dotProduct, jacobianXSeries_apply, Pi.sub_apply, Pi.neg_apply,
        evalSeriesVec_apply] at hi
      rw [hi, add_neg_cancel]
    refine ⟨hconst1, fun i ↦ ?_⟩
    have htaylor := two_mul_le_order_evalSeries_sub_linear hstep_ord (P i)
    rwa [hlin_cancel i, sub_zero, ← pow_succ'] at htaylor

/-- Every Newton-Hensel iterate $\mathbf{v}^{(k)}$ has constant coefficient vector $\alpha$:
$\mathbf{v}^{(k)}(\mathbf{0}) = \alpha$. -/
theorem constantCoeff_newtonLiftSeq {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K}
    {α : Fin n → K} (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det) (k : ℕ) (i : Fin n) :
    MvPowerSeries.constantCoeff (newtonLiftSeq P α k i) = α i :=
  (newtonLiftSeq_invariant hroot hdet k).1 i

/-- The constant coefficient of $\det \mathrm{Jac}_{\mathbf{x}}(P)(\mathbf{v}^{(k)}, \mathbf{u})$
equals $\det \mathrm{Jac}_{\mathbf{x}}(P)(\alpha, \mathbf{0})$ for every $k \in \mathbb{N}$. -/
theorem constantCoeff_det_jacobianXSeries_newtonLiftSeq
    {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K} {α : Fin n → K}
    (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det) (k : ℕ) :
    MvPowerSeries.constantCoeff (jacobianXSeries P (newtonLiftSeq P α k)).det =
      (jacobianXAtZero P α).det := by
  rw [constantCoeff_det_jacobianXSeries]
  congr 2; funext i; exact constantCoeff_newtonLiftSeq hroot hdet k i

/-- The Jacobian determinant $\det \mathrm{Jac}_{\mathbf{x}}(P)(\mathbf{v}^{(k)}, \mathbf{u})$ is
invertible in $K[[\mathbf{u}]]$ (and its constant term is invertible in $K[[\mathbf{u}]] /
\langle \mathbf{u} \rangle \cong K$) for every $k \in \mathbb{N}$. -/
theorem isUnit_det_jacobianXSeries_newtonLiftSeq
    {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K} {α : Fin n → K}
    (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det) (k : ℕ) :
    IsUnit (jacobianXSeries P (newtonLiftSeq P α k)).det := by
  rwa [MvPowerSeries.isUnit_iff_constantCoeff,
    constantCoeff_det_jacobianXSeries_newtonLiftSeq hroot hdet k]

/-- Over a field $F$, the constant coefficient of
$\det \mathrm{Jac}_{\mathbf{x}}(P)(\mathbf{v}^{(k)}, \mathbf{u})$ is nonzero for every
$k \in \mathbb{N}$. -/
theorem constantCoeff_det_jacobianXSeries_newtonLiftSeq_ne_zero
    {F : Type*} [Field F] {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) F} {α : Fin n → F}
    (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : (jacobianXAtZero P α).det ≠ 0) (k : ℕ) :
    MvPowerSeries.constantCoeff (jacobianXSeries P (newtonLiftSeq P α k)).det ≠ 0 := by
  rwa [constantCoeff_det_jacobianXSeries_newtonLiftSeq hroot (isUnit_iff_ne_zero.mpr hdet) k]

/-- Quadratic residual convergence of the Newton-Hensel sequence: at iteration $k$, every component
$p_i(\mathbf{v}^{(k)}, \mathbf{u})$ has order at least $2^k$. -/
theorem two_pow_le_order_evalSeries_newtonLiftSeq
    {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K} {α : Fin n → K}
    (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det) (k : ℕ) (i : Fin n) :
    (2 ^ k : ℕ∞) ≤ (evalSeries (P i) (newtonLiftSeq P α k)).order :=
  (newtonLiftSeq_invariant hroot hdet k).2 i

/-- Equivalent truncation form of quadratic residual convergence: all terms of total degree
$< 2^k$ in $p_i(\mathbf{v}^{(k)}, \mathbf{u})$ vanish. -/
theorem truncTotal_evalSeries_newtonLiftSeq_eq_zero
    {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K} {α : Fin n → K}
    (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det) (k : ℕ) (i : Fin n) :
    MvPowerSeries.truncTotal (2 ^ k) (evalSeries (P i) (newtonLiftSeq P α k)) = 0 := by
  ext e; rw [MvPowerSeries.coeff_truncTotal_eq_ite]; simp only [AddMonoidAlgebra.coeff_zero]
  split_ifs with he
  · exact MvPowerSeries.coeff_of_lt_order
      (lt_of_lt_of_le (by exact_mod_cast he)
        (two_pow_le_order_evalSeries_newtonLiftSeq hroot hdet k i))
  · rfl

/-- Step difference order bound: $\mathbf{v}^{(k+1)} - \mathbf{v}^{(k)}$ has order at least $2^k$
in every component. -/
theorem two_pow_le_order_newtonLiftSeq_succ_sub
    {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K} {α : Fin n → K}
    (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det) (k : ℕ) (i : Fin n) :
    (2 ^ k : ℕ∞) ≤ (newtonLiftSeq P α (k + 1) i - newtonLiftSeq P α k i).order := by
  have hsub : newtonLiftSeq P α (k + 1) i - newtonLiftSeq P α k i =
      -((jacobianXSeries P (newtonLiftSeq P α k))⁻¹.mulVec
        (evalSeriesVec P (newtonLiftSeq P α k)) i) := by simp [newtonLiftSeq_succ_apply]
  rw [hsub, MvPowerSeries.order_neg]
  exact le_order_mulVec (jacobianXSeries P (newtonLiftSeq P α k))⁻¹
    (two_pow_le_order_evalSeries_newtonLiftSeq hroot hdet k) i

end NewtonLiftSeq

/-! ### 4. Proposition 2.1 and Lemma 2.3: Power Series Solution, Truncation, and Complexity -/

section PowerSeriesSolution

variable {K : Type*} [CommRing K] {n m : ℕ}

/-- Stabilization of coefficients along `newtonLiftSeq`: for any multi-index $e$ with
$\deg(e) < 2^k$ and any $l \ge k$, the coefficient of $\mathbf{u}^e$ in $\mathbf{v}^{(l)}_i$ equals
that in $\mathbf{v}^{(k)}_i$. -/
theorem coeff_newtonLiftSeq_eq_of_le
    {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K} {α : Fin n → K}
    (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det)
    {e : Fin m →₀ ℕ} {k l : ℕ} (he : e.degree < 2 ^ k) (hkl : k ≤ l) (i : Fin n) :
    MvPowerSeries.coeff e (newtonLiftSeq P α l i) =
      MvPowerSeries.coeff e (newtonLiftSeq P α k i) := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ r hkr ih =>
    have he_r : (e.degree : ℕ∞) < (2 ^ r : ℕ∞) := by
      exact_mod_cast lt_of_lt_of_le he (Nat.pow_le_pow_right (by omega) hkr)
    have hdiff0 :
        MvPowerSeries.coeff e (newtonLiftSeq P α (r + 1) i - newtonLiftSeq P α r i) = 0 :=
      MvPowerSeries.coeff_of_lt_order
        (lt_of_lt_of_le he_r (two_pow_le_order_newtonLiftSeq_succ_sub hroot hdet r i))
    rw [map_sub, sub_eq_zero] at hdiff0; exact hdiff0.trans ih

/-- The formal power series solution $\mathbf{v} = (v_1, \dots, v_n) \in K[[\mathbf{u}]]^n$ obtained
as the coefficientwise limit of the Newton-Hensel lifting sequence `newtonLiftSeq P α`. -/
noncomputable def newtonPowerSeriesSol (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (α : Fin n → K) : Fin n → MvPowerSeries (Fin m) K :=
  fun i e ↦ MvPowerSeries.coeff e (newtonLiftSeq P α e.degree i)

/-- Definitional expansion of `newtonPowerSeriesSol`. -/
theorem newtonPowerSeriesSol_def (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) (α : Fin n → K) :
    newtonPowerSeriesSol P α =
      fun i e ↦ MvPowerSeries.coeff e (newtonLiftSeq P α e.degree i) := by rfl

/-- The coefficient of $\mathbf{u}^e$ in `newtonPowerSeriesSol P α i` is the stabilized coefficient
at iteration $\deg(e)$. -/
@[simp, grind =] theorem coeff_newtonPowerSeriesSol (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K)
    (α : Fin n → K) (i : Fin n) (e : Fin m →₀ ℕ) :
    MvPowerSeries.coeff e (newtonPowerSeriesSol P α i) =
      MvPowerSeries.coeff e (newtonLiftSeq P α e.degree i) := by rfl

/-- For any multi-index $e$ with $\deg(e) < 2^k$, the coefficient of $\mathbf{u}^e$ in the $k$-th
Newton-Hensel iterate $\mathbf{v}^{(k)}_i$ equals the coefficient of $\mathbf{u}^e$ in
$\mathbf{v}_i$. -/
theorem coeff_newtonLiftSeq_eq_coeff_sol_of_lt
    {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K} {α : Fin n → K}
    (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det)
    {e : Fin m →₀ ℕ} {k : ℕ} (he : e.degree < 2 ^ k) (i : Fin n) :
    MvPowerSeries.coeff e (newtonLiftSeq P α k i) =
      MvPowerSeries.coeff e (newtonPowerSeriesSol P α i) := by
  rw [coeff_newtonPowerSeriesSol]
  rcases le_or_gt k e.degree with hke | hek
  · exact (coeff_newtonLiftSeq_eq_of_le hroot hdet he hke i).symm
  · exact coeff_newtonLiftSeq_eq_of_le hroot hdet Nat.lt_two_pow_self hek.le i

/-- The $k$-th Newton-Hensel iterate $\mathbf{v}^{(k)}$ agrees with the limit series
`newtonPowerSeriesSol P α` up to order at least $2^k$. -/
theorem two_pow_le_order_newtonLiftSeq_sub_sol
    {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K} {α : Fin n → K}
    (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det) (k : ℕ) (i : Fin n) :
    (2 ^ k : ℕ∞) ≤ (newtonLiftSeq P α k i - newtonPowerSeriesSol P α i).order := by
  refine MvPowerSeries.nat_le_order fun e he ↦ ?_
  rw [map_sub, sub_eq_zero]; exact coeff_newtonLiftSeq_eq_coeff_sol_of_lt hroot hdet he i

/-- The constant coefficient of `newtonPowerSeriesSol P α i` is `α i`:
$\mathbf{v}(\mathbf{0}) = \alpha$. -/
theorem constantCoeff_newtonPowerSeriesSol
    {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K} {α : Fin n → K}
    (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det) (i : Fin n) :
    MvPowerSeries.constantCoeff (newtonPowerSeriesSol P α i) = α i := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_newtonPowerSeriesSol, map_zero,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_newtonLiftSeq hroot hdet 0 i

/-- The formal power series vector `newtonPowerSeriesSol P α` is an exact solution of the system:
$p_i(\mathbf{v}, \mathbf{u}) = 0$ for all $i \in \{1, \dots, n\}$. -/
theorem evalSeries_newtonPowerSeriesSol
    {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K} {α : Fin n → K}
    (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det) (i : Fin n) :
    evalSeries (P i) (newtonPowerSeriesSol P α) = 0 := by
  ext e; rw [map_zero]
  set k := e.degree
  have hsub : (2 ^ k : ℕ∞) ≤
      (evalSeries (P i) (newtonLiftSeq P α k) -
        evalSeries (P i) (newtonPowerSeriesSol P α)).order :=
    le_order_evalSeries_sub (two_pow_le_order_newtonLiftSeq_sub_sol hroot hdet k) (P i)
  have hord : (2 ^ k : ℕ∞) ≤ (evalSeries (P i) (newtonPowerSeriesSol P α)).order := by
    have heq : evalSeries (P i) (newtonPowerSeriesSol P α) =
        evalSeries (P i) (newtonLiftSeq P α k) -
          (evalSeries (P i) (newtonLiftSeq P α k) -
            evalSeries (P i) (newtonPowerSeriesSol P α)) := by ring
    rw [heq]
    exact MvPowerSeries.le_order_sub
      (two_pow_le_order_evalSeries_newtonLiftSeq hroot hdet k i) hsub
  exact MvPowerSeries.coeff_of_lt_order
    (lt_of_lt_of_le (by exact_mod_cast (Nat.lt_two_pow_self : e.degree < 2 ^ k)) hord)

/-- **Quantitative approximation criterion for the formal power series root**: if a power series
vector $\mathbf{w} \in K[[\mathbf{u}]]^n$ has constant term $\mathbf{w}(\mathbf{0}) = \alpha$ and
residual order $\mathrm{order}(p_i(\mathbf{w}, \mathbf{u})) \ge d$ for all $i$, then
$\mathrm{order}(w_i - v_i) \ge d$ for all $i$, where $\mathbf{v} = \mathrm{newtonPowerSeriesSol}\,
P\, \alpha$. -/
theorem le_order_sub_sol_of_le_order_evalSeries
    {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K} {α : Fin n → K}
    (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det)
    {w : Fin n → MvPowerSeries (Fin m) K}
    (hw₀ : ∀ i, MvPowerSeries.constantCoeff (w i) = α i)
    {d : ℕ} (hP : ∀ i, (d : ℕ∞) ≤ (evalSeries (P i) w).order) :
    ∀ i, (d : ℕ∞) ≤ (w i - newtonPowerSeriesSol P α i).order := by
  set v := newtonPowerSeriesSol P α
  have hv₀ : ∀ i, MvPowerSeries.constantCoeff (v i) = α i :=
    constantCoeff_newtonPowerSeriesSol hroot hdet
  have hvP : ∀ i, evalSeries (P i) v = 0 := evalSeries_newtonPowerSeriesSol hroot hdet
  have hdet_v : IsUnit (jacobianXSeries P v).det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_det_jacobianXSeries]
    simpa [hv₀] using hdet
  have hstep : ∀ r : ℕ, r ≤ d → ∀ i, (r : ℕ∞) ≤ (w i - v i).order := by
    intro r
    induction r with
    | zero => intro _ _; exact zero_le
    | succ r ih =>
      intro hrd
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · intro i
        simpa using MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (by simp [hw₀ i, hv₀ i])
      · have ihr : ∀ j, (r : ℕ∞) ≤ (w j - v j).order := ih (by omega)
        have hJ_ord : ∀ j, ((r + 1 : ℕ) : ℕ∞) ≤
            ((jacobianXSeries P v).mulVec (w - v) j).order := fun j ↦ by
          have htaylor := two_mul_le_order_evalSeries_sub_linear ihr (P j)
          rw [hvP j, zero_add] at htaylor
          have h2r : ((r + 1 : ℕ) : ℕ∞) ≤ 2 * (r : ℕ∞) := by
            exact_mod_cast (by omega : r + 1 ≤ 2 * r)
          have hPj : ((r + 1 : ℕ) : ℕ∞) ≤ (evalSeries (P j) w).order :=
            (by exact_mod_cast hrd : ((r + 1 : ℕ) : ℕ∞) ≤ (d : ℕ∞)).trans (hP j)
          have heq : (jacobianXSeries P v).mulVec (w - v) j =
              evalSeries (P j) w -
                (evalSeries (P j) w -
                  ∑ l : Fin n,
                    evalSeries (MvPolynomial.pderiv (Sum.inl l) (P j)) v * (w l - v l)) := by
            simp only [Matrix.mulVec, dotProduct, jacobianXSeries_apply, Pi.sub_apply]; ring
          rw [heq]; exact MvPowerSeries.le_order_sub hPj (h2r.trans htaylor)
        intro i
        have hinv : w - v =
            (jacobianXSeries P v)⁻¹.mulVec ((jacobianXSeries P v).mulVec (w - v)) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_v, Matrix.one_mulVec]
        rw [show w i - v i = (w - v) i from rfl, hinv]
        exact le_order_mulVec (jacobianXSeries P v)⁻¹ hJ_ord i
  exact hstep d le_rfl

/-- Any formal power series vector $\mathbf{w} \in K[[\mathbf{u}]]^n$ satisfying
$\mathbf{w}(\mathbf{0}) = \alpha$ and $P(\mathbf{w}, \mathbf{u}) = \mathbf{0}$ coincides with
`newtonPowerSeriesSol P α`. -/
theorem eq_newtonPowerSeriesSol_of_evalSeries_eq_zero
    {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K} {α : Fin n → K}
    (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det)
    {w : Fin n → MvPowerSeries (Fin m) K}
    (hw₀ : ∀ i, MvPowerSeries.constantCoeff (w i) = α i)
    (hwP : ∀ i, evalSeries (P i) w = 0) :
    w = newtonPowerSeriesSol P α := by
  funext i; ext e
  have hord : ((e.degree + 1 : ℕ) : ℕ∞) ≤ (w i - newtonPowerSeriesSol P α i).order :=
    le_order_sub_sol_of_le_order_evalSeries hroot hdet hw₀ (fun j ↦ by simp [hwP j]) i
  have hzero : MvPowerSeries.coeff e (w i - newtonPowerSeriesSol P α i) = 0 :=
    MvPowerSeries.coeff_of_lt_order
      (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self e.degree) hord)
  rwa [map_sub, sub_eq_zero] at hzero

/-- **Existence and uniqueness of the formal power series solution**: if $\alpha \in K^n$ is a root
of $P(\mathbf{x}, \mathbf{0}) = \mathbf{0}$ and $\det \mathrm{Jac}_{\mathbf{x}}(P)(\alpha,
\mathbf{0})$ is a unit in $K$, there exists a unique formal power series vector
$\mathbf{v} \in K[[\mathbf{u}]]^n$ such that $\mathbf{v}(\mathbf{0}) = \alpha$ and
$p_i(\mathbf{v}, \mathbf{u}) = 0$ for all $i \in \{1, \dots, n\}$. -/
theorem existsUnique_powerSeries_sol
    {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K} {α : Fin n → K}
    (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det) :
    ∃! v : Fin n → MvPowerSeries (Fin m) K,
      (∀ i, MvPowerSeries.constantCoeff (v i) = α i) ∧
        (∀ i, evalSeries (P i) v = 0) := by
  refine ⟨newtonPowerSeriesSol P α,
    ⟨constantCoeff_newtonPowerSeriesSol hroot hdet,
      evalSeries_newtonPowerSeriesSol hroot hdet⟩, ?_⟩
  rintro w ⟨hw₀, hwP⟩
  exact eq_newtonPowerSeriesSol_of_evalSeries_eq_zero hroot hdet hw₀ hwP

/-- If $d \le 2^k$, the degree-$< d$ truncation `MvPowerSeries.truncTotal d` of the $k$-th
Newton-Hensel iterate $\mathbf{v}^{(k)}$ equals that of the exact power series solution
$\mathbf{v}$. -/
theorem truncTotal_newtonLiftSeq_eq_truncTotal_sol_of_le
    {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K} {α : Fin n → K}
    (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det)
    {d k : ℕ} (hd : d ≤ 2 ^ k) (i : Fin n) :
    MvPowerSeries.truncTotal d (newtonLiftSeq P α k i) =
      MvPowerSeries.truncTotal d (newtonPowerSeriesSol P α i) := by
  ext e
  rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite]
  split_ifs with he
  · exact coeff_newtonLiftSeq_eq_coeff_sol_of_lt hroot hdet (lt_of_lt_of_le he hd) i
  · rfl

/-- If $\delta < 2^k$, the degree-$\le \delta$ truncation `MvPowerSeries.truncTotal (δ + 1)` of the
$k$-th Newton-Hensel iterate $\mathbf{v}^{(k)}$ equals that of the exact power series solution
$\mathbf{v}$. -/
theorem truncTotal_newtonLiftSeq_eq_truncTotal_sol_of_lt
    {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K} {α : Fin n → K}
    (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det)
    {δ k : ℕ} (hδ : δ < 2 ^ k) (i : Fin n) :
    MvPowerSeries.truncTotal (δ + 1) (newtonLiftSeq P α k i) =
      MvPowerSeries.truncTotal (δ + 1) (newtonPowerSeriesSol P α i) :=
  truncTotal_newtonLiftSeq_eq_truncTotal_sol_of_le hroot hdet hδ i

/-- The lifting algorithm output `liftingAlg P α δ` (using $\lceil \log_2(\delta + 1) \rceil$ steps)
equals the degree-$\le \delta$ truncation `MvPowerSeries.truncTotal (δ + 1)` of the unique power
series solution $\mathbf{v}$. -/
theorem liftingAlg_eq_truncTotal_sol
    {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K} {α : Fin n → K}
    (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det) (δ : ℕ) (i : Fin n) :
    liftingAlg P α δ i =
      MvPowerSeries.truncTotal (δ + 1) (newtonPowerSeriesSol P α i) :=
  truncTotal_newtonLiftSeq_eq_truncTotal_sol_of_le hroot hdet
    (Nat.le_pow_clog (by omega) (δ + 1)) i

/-- The raw iterate `liftingAlgRaw P α δ` (using $\lceil \log_2(\delta) \rceil$ steps) agrees with
the unique power series solution $\mathbf{v}$ on all terms of total degree $< \delta$ (via
`MvPowerSeries.truncTotal δ`). -/
theorem truncTotal_liftingAlgRaw_eq_truncTotal_sol
    {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K} {α : Fin n → K}
    (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det) (δ : ℕ) (i : Fin n) :
    MvPowerSeries.truncTotal δ (liftingAlgRaw P α δ i) =
      MvPowerSeries.truncTotal δ (newtonPowerSeriesSol P α i) :=
  truncTotal_newtonLiftSeq_eq_truncTotal_sol_of_le hroot hdet
    (Nat.le_pow_clog (by omega) δ) i

end PowerSeriesSolution

section LiftingComplexity

/-- Arithmetic operation cost bound $(n L + n^4) \mathcal{M}(2^{k+1}, m)$ in $K$ for computing the
$(k+1)$-st Newton-Hensel iterate $\mathbf{v}^{(k+1)}$ from $\mathbf{v}^{(k)}$, where $L$ is the
straight-line program evaluation cost of $P$ and $\mathcal{M}(d, m)$ is the cost of a single
operation in $K[[u_1, \dots, u_m]]$ truncated at degree $d$. -/
def liftingStepCost (n L m : ℕ) (M : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  (n * L + n ^ 4) * M (2 ^ (k + 1)) m

/-- Definitional expansion of `liftingStepCost`. -/
theorem liftingStepCost_def (n L m : ℕ) (M : ℕ → ℕ → ℕ) (k : ℕ) :
    liftingStepCost n L m M k = (n * L + n ^ 4) * M (2 ^ (k + 1)) m := by rfl

/-- Cumulative arithmetic operation cost bound
$(n L + n^4) \sum_{k=0}^{K_{\mathrm{steps}}} \mathcal{M}(2^{k+1}, m)$ in $K$ across iterations
$k = 0, \dots, K_{\mathrm{steps}}$. -/
def liftingTotalCost (n L m : ℕ) (M : ℕ → ℕ → ℕ) (K_steps : ℕ) : ℕ :=
  (n * L + n ^ 4) * ∑ k ∈ Finset.range (K_steps + 1), M (2 ^ (k + 1)) m

/-- Definitional expansion of `liftingTotalCost`. -/
theorem liftingTotalCost_def (n L m : ℕ) (M : ℕ → ℕ → ℕ) (K_steps : ℕ) :
    liftingTotalCost n L m M K_steps =
      (n * L + n ^ 4) * ∑ k ∈ Finset.range (K_steps + 1), M (2 ^ (k + 1)) m := by rfl

/-- `liftingTotalCost` equals the sum of `liftingStepCost` over $k \in \{0, \dots,
K_{\mathrm{steps}}\}$. -/
theorem liftingTotalCost_eq_sum_liftingStepCost (n L m : ℕ) (M : ℕ → ℕ → ℕ) (K_steps : ℕ) :
    liftingTotalCost n L m M K_steps =
      ∑ k ∈ Finset.range (K_steps + 1), liftingStepCost n L m M k := by
  simp [liftingTotalCost, liftingStepCost, Finset.mul_sum]

/-- If the multivariate power series multiplication cost $\mathcal{M}(\cdot, m)$ is monotone in its
degree precision argument, the cumulative lifting cost up to step $K_{\mathrm{steps}}$ is bounded by
$(K_{\mathrm{steps}} + 1) (n L + n^4) \mathcal{M}(2^{K_{\mathrm{steps}} + 1}, m)$. -/
theorem liftingTotalCost_le_of_monotone (n L m : ℕ) (M : ℕ → ℕ → ℕ) (K_steps : ℕ)
    (hM : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → M d₁ m ≤ M d₂ m) :
    liftingTotalCost n L m M K_steps ≤
      (K_steps + 1) * ((n * L + n ^ 4) * M (2 ^ (K_steps + 1)) m) := by
  rw [liftingTotalCost, ← mul_assoc, mul_comm (K_steps + 1), mul_assoc]
  refine Nat.mul_le_mul_left (n * L + n ^ 4) ?_
  calc
    ∑ k ∈ Finset.range (K_steps + 1), M (2 ^ (k + 1)) m
      ≤ ∑ _k ∈ Finset.range (K_steps + 1), M (2 ^ (K_steps + 1)) m := by
        refine Finset.sum_le_sum fun k hk ↦ hM ?_
        rw [Finset.mem_range] at hk
        exact Nat.pow_le_pow_right (by omega) (by omega)
    _ = (K_steps + 1) * M (2 ^ (K_steps + 1)) m := by simp

/-- **Geometric-series bound for Lemma 2.4 (`main.tex:488`)**: if the power series multiplication
cost $\mathcal{M}(\cdot, m)$ is superadditive under doubling ($2 \mathcal{M}(d, m) \le
\mathcal{M}(2 d, m)$), then the sum over iterations $k = 0, \dots, K_{\mathrm{steps}}$ collapses to
at most $2 (n L + n^4) \mathcal{M}(2^{K_{\mathrm{steps}} + 1}, m)$. -/
theorem liftingTotalCost_le_two_mul_of_superadditive (n L m : ℕ) (M : ℕ → ℕ → ℕ) (K_steps : ℕ)
    (hsuper : ∀ d : ℕ, 2 * M d m ≤ M (2 * d) m) :
    liftingTotalCost n L m M K_steps ≤
      2 * ((n * L + n ^ 4) * M (2 ^ (K_steps + 1)) m) := by
  have hsum : ∀ K : ℕ,
      ∑ k ∈ Finset.range (K + 1), M (2 ^ (k + 1)) m ≤ 2 * M (2 ^ (K + 1)) m := by
    intro K
    induction K with
    | zero => simp; omega
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hdoub : 2 * M (2 ^ (K + 1)) m ≤ M (2 ^ (K + 2)) m := by
        simpa [pow_succ, mul_comm] using hsuper (2 ^ (K + 1))
      calc
        (∑ k ∈ Finset.range (K + 1), M (2 ^ (k + 1)) m) + M (2 ^ (K + 2)) m
          ≤ 2 * M (2 ^ (K + 1)) m + M (2 ^ (K + 2)) m := Nat.add_le_add_right ih _
        _ ≤ M (2 ^ (K + 2)) m + M (2 ^ (K + 2)) m := Nat.add_le_add_right hdoub _
        _ = 2 * M (2 ^ (K + 2)) m := by ring
  rw [liftingTotalCost, ← mul_assoc, mul_comm 2, mul_assoc]
  exact Nat.mul_le_mul_left (n * L + n ^ 4) (hsum K_steps)

/-- Capped arithmetic operation cost bound for Algorithm 1 at target precision $\delta$, where each
Newton-Hensel iteration $k = 0, \dots, \lceil \log_2(\delta + 1) \rceil$ truncates series
multiplications at $\min(2^{k+1}, \max(1, \delta))$ rather than overshooting the target precision
$\delta$. -/
def liftingTruncatedCost (n L m : ℕ) (M : ℕ → ℕ → ℕ) (δ : ℕ) : ℕ :=
  (n * L + n ^ 4) *
    ∑ k ∈ Finset.range (Nat.clog 2 (δ + 1) + 1), M (min (2 ^ (k + 1)) (max 1 δ)) m

/-- Definitional expansion of `liftingTruncatedCost`. -/
theorem liftingTruncatedCost_def (n L m : ℕ) (M : ℕ → ℕ → ℕ) (δ : ℕ) :
    liftingTruncatedCost n L m M δ =
      (n * L + n ^ 4) *
        ∑ k ∈ Finset.range (Nat.clog 2 (δ + 1) + 1), M (min (2 ^ (k + 1)) (max 1 δ)) m := by
  rfl

/-- If the multivariate power series multiplication cost $\mathcal{M}(\cdot, m)$ is monotone in its
degree precision argument, the capped lifting cost at precision $\delta$ is bounded by
$(\lceil \log_2(\delta + 1) \rceil + 1) (n L + n^4) \mathcal{M}(\max(1, \delta), m)$. -/
theorem liftingTruncatedCost_le_of_monotone (n L m : ℕ) (M : ℕ → ℕ → ℕ) (δ : ℕ)
    (hM : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → M d₁ m ≤ M d₂ m) :
    liftingTruncatedCost n L m M δ ≤
      (Nat.clog 2 (δ + 1) + 1) * ((n * L + n ^ 4) * M (max 1 δ) m) := by
  rw [liftingTruncatedCost, ← mul_assoc, mul_comm (Nat.clog 2 (δ + 1) + 1), mul_assoc]
  refine Nat.mul_le_mul_left (n * L + n ^ 4) ?_
  calc
    ∑ k ∈ Finset.range (Nat.clog 2 (δ + 1) + 1), M (min (2 ^ (k + 1)) (max 1 δ)) m
      ≤ ∑ _k ∈ Finset.range (Nat.clog 2 (δ + 1) + 1), M (max 1 δ) m :=
        Finset.sum_le_sum fun _ _ ↦ hM (min_le_right _ _)
    _ = (Nat.clog 2 (δ + 1) + 1) * M (max 1 δ) m := by simp

/-- **Explicit log-factor bound for Algorithm 1 (Lemma 2.4 / Proposition 2.1)**: for any
monotone, at-least-linear series multiplication cost $\mathcal{M}(\cdot, m)$, the capped lifting
cost satisfies $\mathrm{liftingTruncatedCost}(n, L, m, \mathcal{M}, \delta) \le 2 B (\lfloor \log_2
B \rfloor + 2)$, where $B = (n L + n^4) \mathcal{M}(\max(1, \delta), m)$, with absolute constant
$2$ independent of $n, L, m, \delta$. -/
theorem liftingTruncatedCost_le_two_mul_log (n L m δ : ℕ) (M : ℕ → ℕ → ℕ)
    (hmono : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → M d₁ m ≤ M d₂ m)
    (hlin : ∀ d : ℕ, d ≤ M d m) :
    let B := (n * L + n ^ 4) * M (max 1 δ) m
    liftingTruncatedCost n L m M δ ≤ 2 * B * (Nat.log 2 B + 2) := by
  intro B
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [liftingTruncatedCost]
  · set δ' := max 1 δ
    have hδ'_le_B : δ' ≤ B := by
      have h1 : 1 ≤ n * L + n ^ 4 := by
        have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
        omega
      calc
        δ' ≤ M δ' m := hlin δ'
        _ = 1 * M δ' m := (one_mul _).symm
        _ ≤ (n * L + n ^ 4) * M δ' m := Nat.mul_le_mul_right _ h1
    have hclog_le : Nat.clog 2 (δ + 1) + 1 ≤ 2 * (Nat.log 2 B + 2) := by
      have hδ1 : δ + 1 ≤ 2 * δ' := by omega
      have h1 : Nat.clog 2 (δ + 1) ≤ Nat.clog 2 (2 * δ') := Nat.clog_mono_right 2 hδ1
      have h2 : Nat.clog 2 (2 * δ') ≤ Nat.log 2 (2 * δ') + 1 := by
        rw [Nat.clog_le_iff_le_pow one_lt_two]
        exact le_of_lt (Nat.lt_pow_succ_log_self one_lt_two (2 * δ'))
      have h3 : Nat.log 2 (2 * δ') = Nat.log 2 δ' + 1 := by
        rw [mul_comm, Nat.log_mul_base one_lt_two (by omega : δ' ≠ 0)]
      have h4 : Nat.log 2 δ' ≤ Nat.log 2 B := Nat.log_mono_right hδ'_le_B
      omega
    calc
      liftingTruncatedCost n L m M δ
        ≤ (Nat.clog 2 (δ + 1) + 1) * B :=
          liftingTruncatedCost_le_of_monotone n L m M δ hmono
      _ ≤ (2 * (Nat.log 2 B + 2)) * B := Nat.mul_le_mul_right B hclog_le
      _ = 2 * B * (Nat.log 2 B + 2) := by ring

/-- **Uniform soft-O asymptotic complexity bound for Algorithm 1 (Proposition 2.1,
`main.tex:295`)**: for any series multiplication cost function $\mathcal{M}(d, m)$ that is monotone
in $d$ and at least linear in $d$ whenever $m > 0$, the capped lifting cost lies in
$\tilde{O}((n L + n^4) \mathcal{M}(\max(1, \delta), m))$ uniformly over all $(n, L, m, \delta)$
with $m > 0$ (absolute constant $C = 2$, exponent $k = 1$, with no doubling hypothesis). -/
theorem isSoftONat_liftingTruncatedCost (M : ℕ → ℕ → ℕ)
    (hmono : ∀ (m : ℕ) {d₁ d₂ : ℕ}, d₁ ≤ d₂ → M d₁ m ≤ M d₂ m)
    (hlin : ∀ d m : ℕ, 0 < m → d ≤ M d m) :
    IsSoftONat
      (fun p : ℕ × ℕ × ℕ+ × ℕ ↦ liftingTruncatedCost p.1 p.2.1 p.2.2.1.val M p.2.2.2)
      (fun p : ℕ × ℕ × ℕ+ × ℕ ↦
        (p.1 * p.2.1 + p.1 ^ 4) * M (max 1 p.2.2.2) p.2.2.1.val) := by
  rw [isSoftONat_def]
  refine ⟨2, 1, by positivity, ?_⟩
  rintro ⟨n, L, m, δ⟩
  simpa only [pow_one] using
    liftingTruncatedCost_le_two_mul_log n L m.val δ M (hmono m.val) (fun d ↦ hlin d m.val m.pos)

/-- **Proposition 2.1 (`main.tex:281–298`)**: let $K$ be a field, $E / K$
be any field extension (in particular $E = \overline{K}$), $P = (p_1, \dots, p_n) \in
K[\mathbf{x}, \mathbf{u}]^n$, and $\alpha \in E^n$ be a root of $P(\mathbf{x}, \mathbf{0}) =
\mathbf{0}$ at which $\mathrm{Jac}_{\mathbf{x}}(P)(\alpha, \mathbf{0})$ has full rank $n$.
Writing $P_E$ for the base-change of $P$ to $E[\mathbf{x}, \mathbf{u}]^n$:
1. There exists a unique formal power series vector $\mathbf{v} \in E[[\mathbf{u}]]^n$ such that
   $\mathbf{v}(\mathbf{0}) = \alpha$ and $P_E(\mathbf{v}, \mathbf{u}) = \mathbf{0}$.
2. For every precision $\delta \in \mathbb{N}$, `liftingAlg P_E α δ` (taking
   $\lceil \log_2(\delta + 1) \rceil$ steps; see Formalization notes) equals the degree-$\le \delta$
   truncation `MvPowerSeries.truncTotal (δ + 1)` of $\mathbf{v}$, and `liftingAlgRaw P_E α δ`
   (taking $\lceil \log_2(\delta) \rceil$ steps) equals `MvPowerSeries.truncTotal δ` of
   $\mathbf{v}$.
3. For any series multiplication cost model `model : SeriesMulCostModel` that is at least linear
   for positive parameter counts $m' > 0$, the capped lifting cost lies in
   $\tilde{O}((n' L + n'^4) \mathcal{M}(\max(1, \delta), m'))$ uniformly over all
   $(n', L, m', \delta)$ with $m' > 0$. -/
theorem proposition_2_1 {K E : Type*} [Field K] [Field E] [Algebra K E] {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K) (α : Fin n → E)
    (hroot : ∀ i : Fin n, evalAtZeroU (MvPolynomial.map (algebraMap K E) (P i)) α = 0)
    (hrank : (jacobianXAtZero (fun i ↦ MvPolynomial.map (algebraMap K E) (P i)) α).rank = n)
    (model : SeriesMulCostModel)
    (hlin : ∀ d m' : ℕ, 0 < m' → d ≤ model.M d m') :
    let P_E : Fin n → MvPolynomial (Fin n ⊕ Fin m) E :=
      fun i ↦ MvPolynomial.map (algebraMap K E) (P i)
    (∃! v : Fin n → MvPowerSeries (Fin m) E,
      (∀ i, MvPowerSeries.constantCoeff (v i) = α i) ∧
        (∀ i, evalSeries (P_E i) v = 0)) ∧
      (∀ (δ : ℕ) (i : Fin n),
        liftingAlg P_E α δ i = MvPowerSeries.truncTotal (δ + 1) (newtonPowerSeriesSol P_E α i) ∧
        MvPowerSeries.truncTotal δ (liftingAlgRaw P_E α δ i) =
          MvPowerSeries.truncTotal δ (newtonPowerSeriesSol P_E α i)) ∧
      IsSoftONat
        (fun p : ℕ × ℕ × ℕ+ × ℕ ↦ liftingTruncatedCost p.1 p.2.1 p.2.2.1.val model.M p.2.2.2)
        (fun p : ℕ × ℕ × ℕ+ × ℕ ↦
          (p.1 * p.2.1 + p.1 ^ 4) * model.M (max 1 p.2.2.2) p.2.2.1.val) := by
  intro P_E
  have hdet_ne : (jacobianXAtZero P_E α).det ≠ 0 := by
    intro h0
    have hsurj : (jacobianXAtZero P_E α).mulVec.Surjective :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr (hrank.trans (Fintype.card_fin n).symm)
    obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hsurj
    have hd := congrArg Matrix.det hB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  have hdet : IsUnit (jacobianXAtZero P_E α).det := isUnit_iff_ne_zero.mpr hdet_ne
  refine ⟨existsUnique_powerSeries_sol hroot hdet, fun δ i ↦
    ⟨liftingAlg_eq_truncTotal_sol hroot hdet δ i,
     truncTotal_liftingAlgRaw_eq_truncTotal_sol hroot hdet δ i⟩,
    isSoftONat_liftingTruncatedCost model.M (fun m' {_ _} hd ↦ model.mono_deg m' hd) hlin⟩

end LiftingComplexity

/-! ### 5. Monomial Truncation Ideal $\langle u_1, \dots, u_m \rangle^\delta$ -/

section TruncIdeal

/-- The monomial truncation ideal
$\langle u_1, \dots, u_m \rangle^\delta :=
\langle u_1^{t_1} \cdots u_m^{t_m} \mid t_1 + \cdots + t_m \ge \delta + 1 \rangle
\subset K[\mathbf{u}]$ (`main.tex:274-278`). -/
noncomputable def truncIdeal (K : Type*) [CommRing K] (m δ : ℕ) :
    Ideal (MvPolynomial (Fin m) K) :=
  Ideal.span { q | ∃ t : Fin m →₀ ℕ, δ + 1 ≤ t.degree ∧ q = MvPolynomial.monomial t 1 }

/-- Definitional expansion of `truncIdeal`. -/
theorem truncIdeal_def (K : Type*) [CommRing K] (m δ : ℕ) :
    truncIdeal K m δ =
      Ideal.span { q | ∃ t : Fin m →₀ ℕ, δ + 1 ≤ t.degree ∧ q = MvPolynomial.monomial t 1 } := by
  rfl

/-- A polynomial $p \in K[u_1, \dots, u_m]$ belongs to `truncIdeal K m δ` if and only if every
coefficient of $p$ of total degree at most $\delta$ vanishes (`main.tex:274-278`). -/
theorem mem_truncIdeal_iff {K : Type*} [CommRing K] {m δ : ℕ} (p : MvPolynomial (Fin m) K) :
    p ∈ truncIdeal K m δ ↔ ∀ t : Fin m →₀ ℕ, t.degree ≤ δ → p.coeff t = 0 := by
  rw [truncIdeal_def]
  constructor
  · intro hp
    induction hp using Submodule.span_induction with
    | mem q hq =>
      rcases hq with ⟨s, hs, rfl⟩
      intro t ht
      rw [MvPolynomial.coeff_monomial]
      exact ite_eq_right_iff.mpr fun hst ↦ by subst hst; omega
    | zero => intro _ _; simp
    | add x y _ _ ihx ihy =>
      intro t ht
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihx t ht, ihy t ht, add_zero]
    | smul a x _ ihx =>
      intro t ht
      rw [smul_eq_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun uv huv ↦ ?_
      have huv' : uv.1 + uv.2 = t := Finset.mem_antidiagonal.mp huv
      have hv : uv.2.degree ≤ δ := by
        have hdeg : uv.2.degree ≤ (uv.1 + uv.2).degree := by
          rw [map_add]; exact Nat.le_add_left uv.2.degree uv.1.degree
        exact hdeg.trans (huv' ▸ ht)
      rw [ihx uv.2 hv, mul_zero]
  · intro hp
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun t ht ↦ ?_
    have hne : p.coeff t ≠ 0 := MvPolynomial.mem_support_iff.mp ht
    have hdeg : δ + 1 ≤ t.degree := by by_contra hle; exact hne (hp t (by omega))
    rw [← mul_one (p.coeff t), ← MvPolynomial.C_mul_monomial]
    exact Ideal.mul_mem_left _ (MvPolynomial.C (p.coeff t)) (Ideal.subset_span ⟨t, hdeg, rfl⟩)

/-- Subtracting the degree-$\le \delta$ truncation `MvPowerSeries.truncTotal (δ + 1)` from a
polynomial $p \in K[\mathbf{u}]$ leaves a remainder in `truncIdeal K m δ`. -/
theorem sub_truncTotal_mem_truncIdeal {K : Type*} [CommRing K] {m : ℕ}
    (p : MvPolynomial (Fin m) K) (δ : ℕ) :
    p - MvPowerSeries.truncTotal (δ + 1) (p : MvPowerSeries (Fin m) K) ∈
      truncIdeal K m δ := by
  rw [mem_truncIdeal_iff]
  intro t ht
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    MvPowerSeries.coeff_truncTotal (p := (p : MvPowerSeries (Fin m) K)) (Nat.lt_succ_of_le ht)]
  exact sub_self (p.coeff t)

/-- **Ideal-membership form of Lemma 2.3(b) (`main.tex:377`)**: for
every $k \ge 1$ and every truncation bound $D \in \mathbb{N}$, the degree-$< D$ polynomial
truncation of $p_i(\mathbf{v}^{(k)}, \mathbf{u})$ lies in `truncIdeal K m (2 ^ k - 1)`. -/
theorem truncTotal_evalSeries_newtonLiftSeq_mem_truncIdeal {K : Type*} [CommRing K] {n m : ℕ}
    {P : Fin n → MvPolynomial (Fin n ⊕ Fin m) K} {α : Fin n → K}
    (hroot : ∀ i, evalAtZeroU (P i) α = 0)
    (hdet : IsUnit (jacobianXAtZero P α).det)
    {k : ℕ} (hk : 1 ≤ k) (D : ℕ) (i : Fin n) :
    MvPowerSeries.truncTotal D (evalSeries (P i) (newtonLiftSeq P α k)) ∈
      truncIdeal K m (2 ^ k - 1) := by
  rw [mem_truncIdeal_iff]
  intro t ht
  rw [MvPowerSeries.coeff_truncTotal_eq_ite]
  split_ifs with hD
  · have hpos : 0 < 2 ^ k := lt_of_lt_of_le zero_lt_two (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk)
    have hlt : (t.degree : ℕ∞) < (2 ^ k : ℕ∞) := by
      exact_mod_cast lt_of_le_of_lt ht (Nat.sub_lt hpos zero_lt_one)
    exact MvPowerSeries.coeff_of_lt_order
      (lt_of_lt_of_le hlt (two_pow_le_order_evalSeries_newtonLiftSeq hroot hdet k i))
  · rfl

end TruncIdeal

end Papers.arxiv_2504_21708
