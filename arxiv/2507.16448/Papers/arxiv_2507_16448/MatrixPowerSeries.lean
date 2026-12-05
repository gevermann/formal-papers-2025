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

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2507_16448.FormalGoodLagrange

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Multivariate Good–Lagrange Inversion and Matrix Partial Derivative Engine

This module develops, under standard Lean axioms, the matrix-entry directional partial
derivative calculus, convergent multivariate power-series evaluation on matrix polydisks,
term-by-term iterated partial differentiation, and local and global analytic multivariate
Good–Lagrange expansions required for hitting-time generating functions of compound Markov
binomial risk processes.

## Main declarations

- `Papers.arxiv_2507_16448.multiIndices`, `Papers.arxiv_2507_16448.mem_multiIndices`:
  finite set of matrix multi-indices $x : E \times E \to \mathbb{N}$ of total degree $n$.
- `Papers.arxiv_2507_16448.matrixPartialDeriv`,
  `Papers.arxiv_2507_16448.iteratedMatrixPartialDeriv`,
  `Papers.arxiv_2507_16448.gammaMatrix`: entrywise directional partial derivatives $D_{ij}$,
  iterated partial derivatives $\prod_{i,j} D_{ij}^{x_{ij}}$, and logarithmic Jacobian matrix
  $\gamma_{ij,kl}(M) = M_{ij} D_{kl}\{\ln \Phi_{ij}(M)\}$.
- `Papers.arxiv_2507_16448.evalMatrixMvPowerSeries`,
  `Papers.arxiv_2507_16448.ConvergesOnPolydisk`,
  `Papers.arxiv_2507_16448.iteratedMatrixPartialDeriv_eval_zero_eq_factorial_mul_coeff`,
  `Papers.arxiv_2507_16448.eval_formalGamma_det_eq`: convergent multivariate power-series
  evaluation on open matrix polydisks, Taylor coefficient extraction at $0$ via iterated
  matrix partial derivatives, and agreement of the formal and analytic logarithmic Jacobian
  determinants.

## Source correspondence

Section 4.1 (`Multivariate Lagrangian inversion`) of `arXiv:2507.16448v1`
(`BallotV5-Submitted.tex`): multi-index sums, differential operators $D_{ij}$, logarithmic
Jacobian matrix $\boldsymbol{\Gamma}$, and multivariate Lagrangian expansion formulas for scalar
and matrix-power functionals of solutions to $\mathbf{G}_v = v \boldsymbol{\Phi}(\mathbf{G}_v)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_16448

/-! ### Section 1: Matrix multi-indices and directional partial derivatives -/

section MatrixPartialDeriv

/-- Matrix multi-indices $x : E \times E \to \mathbb{N}$ of total degree $n$, indexing the sum
$\sum_{x_{11} + \cdots + x_{NN} = n}$ in the multivariate Good–Lagrange expansion. -/
def multiIndices (E : Type*) [Fintype E] [DecidableEq E] (n : ℕ) : Finset (E × E → ℕ) :=
  (Fintype.piFinset fun _ : E × E ↦ Finset.range (n + 1)).filter fun x ↦ ∑ p : E × E, x p = n

/-- Explicit unfolding lemma for `multiIndices`. -/
theorem multiIndices_def (E : Type*) [Fintype E] [DecidableEq E] (n : ℕ) :
    multiIndices E n =
      (Fintype.piFinset fun _ : E × E ↦ Finset.range (n + 1)).filter fun x ↦
        ∑ p : E × E, x p = n := by
  rfl

/-- `multiIndices E n` coincides with `sigmaMultiIndices (E × E) n`. -/
theorem multiIndices_eq_sigmaMultiIndices (E : Type*) [Fintype E] [DecidableEq E] (n : ℕ) :
    multiIndices E n = sigmaMultiIndices (E × E) n := by
  rw [multiIndices_def, sigmaMultiIndices_def]

/-- Membership in `multiIndices E n` holds if and only if $\sum_{p \in E \times E} x_p = n$. -/
@[simp, grind =]
theorem mem_multiIndices {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ} {x : E × E → ℕ} :
    x ∈ multiIndices E n ↔ ∑ p : E × E, x p = n := by
  rw [multiIndices_eq_sigmaMultiIndices, mem_sigmaMultiIndices]

/-- At total degree $0$, the only matrix multi-index is the zero function. -/
@[simp]
theorem multiIndices_zero (E : Type*) [Fintype E] [DecidableEq E] :
    multiIndices E 0 = {0} := by
  ext x
  simp only [mem_multiIndices, Finset.mem_singleton, Finset.sum_eq_zero_iff, Finset.mem_univ,
    true_imp_iff]
  exact funext_iff.symm

/-- Directional partial derivative $D_{ij} F(M) = \left.\frac{d}{dt} F(M + t E_{ij})\right|_{t=0}$
of a real-valued matrix function $F : \mathrm{Matrix}\,E\,E\,\mathbb{R} \to \mathbb{R}$ with
respect to entry $(i, j)$. -/
noncomputable def matrixPartialDeriv {E : Type*} [DecidableEq E] (i j : E)
    (F : Matrix E E ℝ → ℝ) (M : Matrix E E ℝ) : ℝ :=
  lineDeriv ℝ F M (Matrix.single i j 1)

/-- Explicit unfolding lemma for `matrixPartialDeriv`. -/
theorem matrixPartialDeriv_def {E : Type*} [DecidableEq E] (i j : E)
    (F : Matrix E E ℝ → ℝ) (M : Matrix E E ℝ) :
    matrixPartialDeriv i j F M = lineDeriv ℝ F M (Matrix.single i j 1) := by
  rfl

/-- Rewrites `matrixPartialDeriv i j F M` as the one-variable derivative along the line
$t \mapsto M + t E_{ij}$ at $t = 0$. -/
@[simp, grind =]
theorem matrixPartialDeriv_apply {E : Type*} [DecidableEq E] (i j : E)
    (F : Matrix E E ℝ → ℝ) (M : Matrix E E ℝ) :
    matrixPartialDeriv i j F M = deriv (fun t : ℝ ↦ F (M + t • Matrix.single i j 1)) 0 := by
  rfl

/-- If $t \mapsto F(M + t E_{ij})$ has derivative $d$ at $t = 0$, then
`matrixPartialDeriv i j F M = d`. -/
theorem matrixPartialDeriv_of_hasDerivAt {E : Type*} [DecidableEq E] {i j : E}
    {F : Matrix E E ℝ → ℝ} {M : Matrix E E ℝ} {d : ℝ}
    (h : HasDerivAt (fun t : ℝ ↦ F (M + t • Matrix.single i j 1)) d 0) :
    matrixPartialDeriv i j F M = d :=
  h.deriv

/-- Local congruence of `matrixPartialDeriv` when two matrix functions agree near $M$. -/
theorem matrixPartialDeriv_congr_nhds {E : Type*} [DecidableEq E] {i j : E}
    {F₁ F₂ : Matrix E E ℝ → ℝ} {M : Matrix E E ℝ}
    (h : Filter.EventuallyEq (nhds M) F₁ F₂) :
    matrixPartialDeriv i j F₁ M = matrixPartialDeriv i j F₂ M := by
  rw [matrixPartialDeriv_apply, matrixPartialDeriv_apply]
  have ht : Continuous (fun t : ℝ ↦ M + t • Matrix.single i j (1 : ℝ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht0 := ht.tendsto 0
  simp only [zero_smul, add_zero] at ht0
  exact (h.comp_tendsto ht0).deriv_eq

/-- The matrix partial derivative of a constant function is zero. -/
theorem matrixPartialDeriv_const {E : Type*} [DecidableEq E] (i j : E) (c : ℝ)
    (M : Matrix E E ℝ) :
    matrixPartialDeriv i j (fun _ ↦ c) M = 0 := by simp [matrixPartialDeriv_apply]

/-- Directional derivative of the matrix entry coordinate $X \mapsto X_{ab}$ along $E_{ij}$. -/
theorem hasDerivAt_matrix_entry_line {E : Type*} [DecidableEq E] (i j a b : E)
    (M : Matrix E E ℝ) :
    HasDerivAt (fun t : ℝ ↦ (M + t • Matrix.single i j (1 : ℝ)) a b)
      (if i = a ∧ j = b then 1 else 0) 0 := by
  have hlin : (fun t : ℝ ↦ (M + t • Matrix.single i j (1 : ℝ)) a b) =
      fun t : ℝ ↦ M a b + t * (if i = a ∧ j = b then 1 else 0) := by
    ext t; simp [Matrix.single_apply]
  rw [hlin]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if i = a ∧ j = b then (1 : ℝ) else 0)).const_add
    (M a b)

/-- Entrywise partial derivative of $X \mapsto X_{ab}$ with respect to $X_{ij}$. -/
theorem matrixPartialDeriv_entry {E : Type*} [DecidableEq E] (i j a b : E) (M : Matrix E E ℝ) :
    matrixPartialDeriv i j (fun X ↦ X a b) M = if i = a ∧ j = b then 1 else 0 :=
  matrixPartialDeriv_of_hasDerivAt (hasDerivAt_matrix_entry_line i j a b M)

/-- Addition rule for `matrixPartialDeriv` along differentiable lines. -/
theorem matrixPartialDeriv_add {E : Type*} [DecidableEq E] {i j : E}
    {F G : Matrix E E ℝ → ℝ} {M : Matrix E E ℝ}
    (hF : DifferentiableAt ℝ (fun t : ℝ ↦ F (M + t • Matrix.single i j 1)) 0)
    (hG : DifferentiableAt ℝ (fun t : ℝ ↦ G (M + t • Matrix.single i j 1)) 0) :
    matrixPartialDeriv i j (fun X ↦ F X + G X) M =
      matrixPartialDeriv i j F M + matrixPartialDeriv i j G M :=
  matrixPartialDeriv_of_hasDerivAt (hF.hasDerivAt.add hG.hasDerivAt)

/-- Scalar multiplication rule for `matrixPartialDeriv`. -/
theorem matrixPartialDeriv_const_mul {E : Type*} [DecidableEq E] (i j : E) (c : ℝ)
    (F : Matrix E E ℝ → ℝ) (M : Matrix E E ℝ) :
    matrixPartialDeriv i j (fun X ↦ c * F X) M = c * matrixPartialDeriv i j F M := by
  simp only [matrixPartialDeriv_apply, deriv_const_mul_field]

/-- Product rule for `matrixPartialDeriv` along differentiable lines. -/
theorem matrixPartialDeriv_mul {E : Type*} [DecidableEq E] {i j : E}
    {F G : Matrix E E ℝ → ℝ} {M : Matrix E E ℝ}
    (hF : DifferentiableAt ℝ (fun t : ℝ ↦ F (M + t • Matrix.single i j 1)) 0)
    (hG : DifferentiableAt ℝ (fun t : ℝ ↦ G (M + t • Matrix.single i j 1)) 0) :
    matrixPartialDeriv i j (fun X ↦ F X * G X) M =
      matrixPartialDeriv i j F M * G M + F M * matrixPartialDeriv i j G M := by
  simpa [matrixPartialDeriv_apply] using (hF.hasDerivAt.fun_mul hG.hasDerivAt).deriv

/-- Logarithmic derivative rule for `matrixPartialDeriv` when $F(M) \neq 0$. -/
theorem matrixPartialDeriv_log {E : Type*} [DecidableEq E] {i j : E}
    {F : Matrix E E ℝ → ℝ} {M : Matrix E E ℝ} {d : ℝ}
    (hF : HasDerivAt (fun t : ℝ ↦ F (M + t • Matrix.single i j 1)) d 0) (hne : F M ≠ 0) :
    matrixPartialDeriv i j (fun X ↦ Real.log (F X)) M = d / F M := by
  have h0 : F (M + (0 : ℝ) • Matrix.single i j 1) ≠ 0 := by simpa using hne
  simpa [matrixPartialDeriv_apply] using (hF.log h0).deriv

/-- Iterated matrix partial derivative operator $\prod_{(i,j) \in E \times E} D_{ij}^{x_{ij}} F$,
defined by folding `(matrixPartialDeriv (e k).1 (e k).2)^[x (e k)]` across the canonical
enumeration of $E \times E$. -/
noncomputable def iteratedMatrixPartialDeriv {E : Type*} [Fintype E] [DecidableEq E]
    (x : E × E → ℕ) (F : Matrix E E ℝ → ℝ) : Matrix E E ℝ → ℝ :=
  let e := (Fintype.equivFin (E × E)).symm
  (List.finRange (Fintype.card (E × E))).foldr
    (fun k acc ↦ (matrixPartialDeriv (e k).1 (e k).2)^[x (e k)] acc) F

/-- Explicit unfolding lemma for `iteratedMatrixPartialDeriv`. -/
theorem iteratedMatrixPartialDeriv_def {E : Type*} [Fintype E] [DecidableEq E]
    (x : E × E → ℕ) (F : Matrix E E ℝ → ℝ) :
    iteratedMatrixPartialDeriv x F =
      let e := (Fintype.equivFin (E × E)).symm
      (List.finRange (Fintype.card (E × E))).foldr
        (fun k acc ↦ (matrixPartialDeriv (e k).1 (e k).2)^[x (e k)] acc) F := by rfl

/-- Iterating zero partial derivatives leaves the function $F$ unchanged. -/
@[simp]
theorem iteratedMatrixPartialDeriv_zero {E : Type*} [Fintype E] [DecidableEq E]
    (F : Matrix E E ℝ → ℝ) :
    iteratedMatrixPartialDeriv (0 : E × E → ℕ) F = F := by
  rw [iteratedMatrixPartialDeriv_def]
  dsimp only [Pi.zero_apply, Function.iterate_zero, id_eq]
  induction List.finRange (Fintype.card (E × E)) with
  | nil => rfl
  | cons _ _ ih => exact ih

private lemma matrixPartialDeriv_iterate_congr_nhds {E : Type*} [DecidableEq E]
    (i j : E) :
    ∀ (m : ℕ) {F₁ F₂ : Matrix E E ℝ → ℝ} {M : Matrix E E ℝ},
      Filter.EventuallyEq (nhds M) F₁ F₂ →
        Filter.EventuallyEq (nhds M)
          ((matrixPartialDeriv i j)^[m] F₁) ((matrixPartialDeriv i j)^[m] F₂)
  | 0, _, _, _, h => h
  | m + 1, F₁, F₂, M, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ih := matrixPartialDeriv_iterate_congr_nhds i j m h
    filter_upwards [eventually_eventuallyEq_nhds.mpr ih] with X hX
    exact matrixPartialDeriv_congr_nhds hX

/-- Local congruence of `iteratedMatrixPartialDeriv` on neighborhoods. -/
theorem iteratedMatrixPartialDeriv_congr_nhds {E : Type*} [Fintype E] [DecidableEq E]
    (x : E × E → ℕ) {F₁ F₂ : Matrix E E ℝ → ℝ} {M : Matrix E E ℝ}
    (h : Filter.EventuallyEq (nhds M) F₁ F₂) :
    iteratedMatrixPartialDeriv x F₁ M = iteratedMatrixPartialDeriv x F₂ M := by
  suffices Filter.EventuallyEq (nhds M)
      (iteratedMatrixPartialDeriv x F₁) (iteratedMatrixPartialDeriv x F₂) from this.eq_of_nhds
  rw [iteratedMatrixPartialDeriv_def, iteratedMatrixPartialDeriv_def]
  let e := (Fintype.equivFin (E × E)).symm
  change Filter.EventuallyEq (nhds M)
    ((List.finRange (Fintype.card (E × E))).foldr
      (fun k acc ↦ (matrixPartialDeriv (e k).1 (e k).2)^[x (e k)] acc) F₁)
    ((List.finRange (Fintype.card (E × E))).foldr
      (fun k acc ↦ (matrixPartialDeriv (e k).1 (e k).2)^[x (e k)] acc) F₂)
  induction List.finRange (Fintype.card (E × E)) with
  | nil => exact h
  | cons k ks ih => exact matrixPartialDeriv_iterate_congr_nhds (e k).1 (e k).2 (x (e k)) ih

/-- The logarithmic Jacobian matrix $\boldsymbol{\Gamma}(M)$ on $E \times E$ with entries
$\gamma_{ij,kl}(M) = M_{ij} D_{kl}\{\ln \Phi_{ij}(M)\}$. -/
noncomputable def gammaMatrix {E : Type*} [DecidableEq E]
    (Φ : Matrix E E ℝ → Matrix E E ℝ) (M : Matrix E E ℝ) : Matrix (E × E) (E × E) ℝ :=
  fun p q ↦ M p.1 p.2 * matrixPartialDeriv q.1 q.2 (fun X ↦ Real.log (Φ X p.1 p.2)) M

/-- Explicit unfolding lemma for `gammaMatrix`. -/
theorem gammaMatrix_def {E : Type*} [DecidableEq E]
    (Φ : Matrix E E ℝ → Matrix E E ℝ) (M : Matrix E E ℝ) :
    gammaMatrix Φ M =
      fun p q ↦ M p.1 p.2 * matrixPartialDeriv q.1 q.2 (fun X ↦ Real.log (Φ X p.1 p.2)) M := by
  rfl

/-- Entry formula for `gammaMatrix`. -/
@[simp, grind =]
theorem gammaMatrix_apply {E : Type*} [DecidableEq E]
    (Φ : Matrix E E ℝ → Matrix E E ℝ) (M : Matrix E E ℝ) (p q : E × E) :
    gammaMatrix Φ M p q =
      M p.1 p.2 * matrixPartialDeriv q.1 q.2 (fun X ↦ Real.log (Φ X p.1 p.2)) M := by rfl

/-- At $M = 0$, every entry of `gammaMatrix Φ 0` vanishes. -/
@[simp]
theorem gammaMatrix_zero {E : Type*} [DecidableEq E] (Φ : Matrix E E ℝ → Matrix E E ℝ) :
    gammaMatrix Φ (0 : Matrix E E ℝ) = 0 := by ext p q; simp [gammaMatrix_apply]

/-- Explicit value of `gammaMatrix Φ M p q` when $\Phi_{p_1,p_2}(M) \neq 0$ and the directional
derivative along $E_{q_1,q_2}$ is $d$. -/
theorem gammaMatrix_apply_of_hasDerivAt {E : Type*} [DecidableEq E]
    {Φ : Matrix E E ℝ → Matrix E E ℝ} {M : Matrix E E ℝ} {p q : E × E} {d : ℝ}
    (hΦ : HasDerivAt (fun t : ℝ ↦ Φ (M + t • Matrix.single q.1 q.2 1) p.1 p.2) d 0)
    (hne : Φ M p.1 p.2 ≠ 0) :
    gammaMatrix Φ M p q = M p.1 p.2 * d * (Φ M p.1 p.2)⁻¹ := by
  rw [gammaMatrix_apply, matrixPartialDeriv_log hΦ hne, div_eq_mul_inv, mul_assoc]

end MatrixPartialDeriv

/-! ### Section 2: Convergent multivariate power series on matrix polydisks -/

section ConvergentBridge

/-- Monomial evaluation $\prod_{p \in E \times E} M_p^{d_p}$ on a real matrix $M$. -/
def matrixMonomial {E : Type*} [Fintype E] (d : E × E →₀ ℕ) (M : Matrix E E ℝ) : ℝ :=
  ∏ p : E × E, M p.1 p.2 ^ d p

/-- Explicit unfolding lemma for `matrixMonomial`. -/
theorem matrixMonomial_def {E : Type*} [Fintype E] (d : E × E →₀ ℕ) (M : Matrix E E ℝ) :
    matrixMonomial d M = ∏ p : E × E, M p.1 p.2 ^ d p := by rfl

@[simp]
private lemma matrixMonomial_zero_index {E : Type*} [Fintype E] (M : Matrix E E ℝ) :
    matrixMonomial (0 : E × E →₀ ℕ) M = 1 := by simp [matrixMonomial]

private lemma matrixMonomial_add_index {E : Type*} [Fintype E] (d₁ d₂ : E × E →₀ ℕ)
    (M : Matrix E E ℝ) :
    matrixMonomial (d₁ + d₂) M = matrixMonomial d₁ M * matrixMonomial d₂ M := by
  simp only [matrixMonomial, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

private lemma matrixMonomial_zero_matrix {E : Type*} [Fintype E] {d : E × E →₀ ℕ} (hd : d ≠ 0) :
    matrixMonomial d (0 : Matrix E E ℝ) = 0 := by
  obtain ⟨p, hp⟩ := Finsupp.ne_iff.mp hd
  have hp0 : d p ≠ 0 := by simpa using hp
  exact Finset.prod_eq_zero (Finset.mem_univ p) (zero_pow hp0)

/-- Evaluation of a formal multivariate power series
$P \in \mathrm{MvPowerSeries}\,(E \times E)\,\mathbb{R}$ at a real matrix $M$ via unconditional
summation of monomial terms. -/
noncomputable def evalMatrixMvPowerSeries {E : Type*} [Fintype E]
    (P : MvPowerSeries (E × E) ℝ) (M : Matrix E E ℝ) : ℝ :=
  ∑' d : E × E →₀ ℕ, MvPowerSeries.coeff d P * matrixMonomial d M

/-- Explicit unfolding lemma for `evalMatrixMvPowerSeries`. -/
theorem evalMatrixMvPowerSeries_def {E : Type*} [Fintype E]
    (P : MvPowerSeries (E × E) ℝ) (M : Matrix E E ℝ) :
    evalMatrixMvPowerSeries P M =
      ∑' d : E × E →₀ ℕ, MvPowerSeries.coeff d P * matrixMonomial d M := by rfl

/-- Evaluating `evalMatrixMvPowerSeries P` at the zero matrix recovers `constantCoeff P`. -/
@[simp, grind =]
theorem evalMatrixMvPowerSeries_zero {E : Type*} [Fintype E]
    (P : MvPowerSeries (E × E) ℝ) :
    evalMatrixMvPowerSeries P 0 = MvPowerSeries.constantCoeff P := by
  rw [evalMatrixMvPowerSeries_def, tsum_eq_single 0]
  · simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · intro d hd; rw [matrixMonomial_zero_matrix hd, mul_zero]

/-- Open matrix polydisk $\{M : \forall i,j,\, |M_{ij}| < R\}$ of radius $R$. -/
def InPolydisk {E : Type*} (R : ℝ) (M : Matrix E E ℝ) : Prop :=
  ∀ i j : E, |M i j| < R

/-- Explicit unfolding lemma for `InPolydisk`. -/
theorem inPolydisk_def {E : Type*} (R : ℝ) (M : Matrix E E ℝ) :
    InPolydisk R M ↔ ∀ i j : E, |M i j| < R := Iff.rfl

/-- Absolute convergence of a formal multivariate power series $P$ on the open matrix polydisk of
radius $R > 0$: for every $0 \le r < R$, $\sum_d |P_d| r^{|d|} < \infty$. -/
def ConvergesOnPolydisk {E : Type*} (P : MvPowerSeries (E × E) ℝ) (R : ℝ) : Prop :=
  0 < R ∧ ∀ r : ℝ, 0 ≤ r → r < R →
    Summable fun d : E × E →₀ ℕ ↦ |MvPowerSeries.coeff d P| * r ^ d.degree

/-- Explicit unfolding lemma for `ConvergesOnPolydisk`. -/
theorem convergesOnPolydisk_def {E : Type*} (P : MvPowerSeries (E × E) ℝ) (R : ℝ) :
    ConvergesOnPolydisk P R ↔
      0 < R ∧ ∀ r : ℝ, 0 ≤ r → r < R →
        Summable fun d : E × E →₀ ℕ ↦ |MvPowerSeries.coeff d P| * r ^ d.degree := Iff.rfl

/-- The open matrix polydisk `{M | InPolydisk R M}` is open in `Matrix E E ℝ`. -/
theorem inPolydisk_isOpen {E : Type*} [Finite E] (R : ℝ) :
    IsOpen {M : Matrix E E ℝ | InPolydisk R M} := by
  have heq : {M : Matrix E E ℝ | InPolydisk R M} =
      ⋂ p : E × E, {M : Matrix E E ℝ | |M p.1 p.2| < R} := by
    ext M; simp [InPolydisk, Prod.forall]
  rw [heq]
  exact isOpen_iInter_of_finite fun p ↦
    isOpen_lt ((continuous_apply p.2).comp (continuous_apply p.1)).abs continuous_const

private lemma abs_matrixMonomial_le {E : Type*} [Fintype E] (d : E × E →₀ ℕ)
    {M : Matrix E E ℝ} {r : ℝ} (_hr0 : 0 ≤ r) (hM : ∀ i j : E, |M i j| ≤ r) :
    |matrixMonomial d M| ≤ r ^ d.degree := by
  rw [matrixMonomial_def, Finset.abs_prod]
  have hdeg : d.degree = ∑ p : E × E, d p :=
    Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ Finsupp.notMem_support_iff.mp hp
  rw [hdeg]
  have hpow_sum : ∀ s : Finset (E × E), (∏ p ∈ s, r ^ d p) = r ^ (∑ p ∈ s, d p) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
  rw [← hpow_sum Finset.univ]
  gcongr with p
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM p.1 p.2) (d p)

private lemma exists_radius_between {E : Type*} [Finite E] {R : ℝ} (hR : 0 < R)
    {M : Matrix E E ℝ} (hM : InPolydisk R M) :
    ∃ r : ℝ, 0 ≤ r ∧ r < R ∧ ∀ i j : E, |M i j| ≤ r := by
  let _ : Fintype E := Fintype.ofFinite E
  by_cases hne : Nonempty (E × E)
  · let r₀ := Finset.univ.sup' Finset.univ_nonempty (fun p : E × E ↦ |M p.1 p.2|)
    refine ⟨r₀, le_trans (abs_nonneg _) (Finset.le_sup' (f := fun p : E × E ↦ |M p.1 p.2|)
      (Finset.mem_univ (Classical.arbitrary (E × E)))),
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun p _ ↦ hM p.1 p.2,
      fun i j ↦ Finset.le_sup' (f := fun p : E × E ↦ |M p.1 p.2|) (Finset.mem_univ (i, j))⟩
  · exact ⟨0, le_rfl, hR, fun i j ↦ False.elim (hne ⟨(i, j)⟩)⟩

/-- Norm summability of monomial terms on the open matrix polydisk of convergence. -/
theorem summable_eval_of_inPolydisk {E : Type*} [Fintype E]
    {P : MvPowerSeries (E × E) ℝ} {R : ℝ} (hP : ConvergesOnPolydisk P R)
    {M : Matrix E E ℝ} (hM : InPolydisk R M) :
    Summable fun d : E × E →₀ ℕ ↦ ‖MvPowerSeries.coeff d P * matrixMonomial d M‖ := by
  obtain ⟨r, hr0, hrR, hMr⟩ := exists_radius_between hP.1 hM
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_) (hP.2 r hr0 hrR)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_matrixMonomial_le d hr0 hMr) (abs_nonneg _)

/-- Polydisk convergence of constants. -/
theorem convergesOnPolydisk_C {E : Type*} (c : ℝ) {R : ℝ} (hR : 0 < R) :
    ConvergesOnPolydisk (MvPowerSeries.C c : MvPowerSeries (E × E) ℝ) R := by
  classical
  refine ⟨hR, fun r _ _ ↦ summable_of_ne_finset_zero (s := {0}) fun d hd ↦ ?_⟩
  rw [Finset.mem_singleton] at hd
  rw [MvPowerSeries.coeff_C, ite_eq_right hd, abs_zero, zero_mul]

/-- Polydisk convergence of coordinate variables $X_p$. -/
theorem convergesOnPolydisk_X {E : Type*} (p : E × E) {R : ℝ} (hR : 0 < R) :
    ConvergesOnPolydisk (MvPowerSeries.X p : MvPowerSeries (E × E) ℝ) R := by
  classical
  refine ⟨hR, fun r _ _ ↦ summable_of_ne_finset_zero (s := {Finsupp.single p 1}) fun d hd ↦ ?_⟩
  rw [Finset.mem_singleton] at hd
  rw [MvPowerSeries.coeff_X, ite_eq_right hd, abs_zero, zero_mul]

/-- Evaluating the unit formal power series $1$ at any matrix yields $1$. -/
@[simp]
theorem evalMatrixMvPowerSeries_one {E : Type*} [Fintype E] (M : Matrix E E ℝ) :
    evalMatrixMvPowerSeries (1 : MvPowerSeries (E × E) ℝ) M = 1 := by
  classical
  rw [evalMatrixMvPowerSeries_def, tsum_eq_single 0]
  · simp
  · intro d hd; rw [MvPowerSeries.coeff_one, ite_eq_right hd, zero_mul]

/-- Evaluating the formal coordinate $X_p$ at a matrix $M$ yields the entry $M_{p_1, p_2}$. -/
@[simp]
theorem evalMatrixMvPowerSeries_X {E : Type*} [Fintype E]
    (p : E × E) (M : Matrix E E ℝ) :
    evalMatrixMvPowerSeries (MvPowerSeries.X p : MvPowerSeries (E × E) ℝ) M = M p.1 p.2 := by
  classical
  rw [evalMatrixMvPowerSeries_def, tsum_eq_single (Finsupp.single p 1)]
  · rw [MvPowerSeries.coeff_index_single_self_X, one_mul, matrixMonomial_def,
      Finset.prod_eq_single p]
    · simp
    · intro q _ hqp; simp [Finsupp.single_eq_of_ne hqp]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · intro d hd; rw [MvPowerSeries.coeff_X, ite_eq_right hd, zero_mul]

/-- Sum of two series convergent on a polydisk converges on the polydisk. -/
theorem convergesOnPolydisk_add {E : Type*}
    {P Q : MvPowerSeries (E × E) ℝ} {R : ℝ}
    (hP : ConvergesOnPolydisk P R) (hQ : ConvergesOnPolydisk Q R) :
    ConvergesOnPolydisk (P + Q) R := by
  refine ⟨hP.1, fun r hr0 hrR ↦ ?_⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _))
    (fun d ↦ ?_) ((hP.2 r hr0 hrR).add (hQ.2 r hr0 hrR))
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hr0 _)

/-- Additivity of `evalMatrixMvPowerSeries` on the open polydisk of convergence. -/
theorem evalMatrixMvPowerSeries_add {E : Type*} [Fintype E]
    {P Q : MvPowerSeries (E × E) ℝ} {R : ℝ}
    (hP : ConvergesOnPolydisk P R) (hQ : ConvergesOnPolydisk Q R)
    {M : Matrix E E ℝ} (hM : InPolydisk R M) :
    evalMatrixMvPowerSeries (P + Q) M =
      evalMatrixMvPowerSeries P M + evalMatrixMvPowerSeries Q M := by
  simp only [evalMatrixMvPowerSeries_def, map_add, add_mul]
  exact (summable_eval_of_inPolydisk hP hM).of_norm.tsum_add
    (summable_eval_of_inPolydisk hQ hM).of_norm

/-- Negation preserves `ConvergesOnPolydisk`. -/
theorem convergesOnPolydisk_neg {E : Type*}
    {P : MvPowerSeries (E × E) ℝ} {R : ℝ} (hP : ConvergesOnPolydisk P R) :
    ConvergesOnPolydisk (-P) R := by
  refine ⟨hP.1, fun r hr0 hrR ↦ ?_⟩
  simpa [map_neg, abs_neg] using hP.2 r hr0 hrR

/-- Subtraction rule for `evalMatrixMvPowerSeries` on the open polydisk of convergence. -/
theorem evalMatrixMvPowerSeries_sub {E : Type*} [Fintype E]
    {P Q : MvPowerSeries (E × E) ℝ} {R : ℝ}
    (hP : ConvergesOnPolydisk P R) (hQ : ConvergesOnPolydisk Q R)
    {M : Matrix E E ℝ} (hM : InPolydisk R M) :
    evalMatrixMvPowerSeries (P - Q) M =
      evalMatrixMvPowerSeries P M - evalMatrixMvPowerSeries Q M := by
  rw [sub_eq_add_neg, evalMatrixMvPowerSeries_add hP (convergesOnPolydisk_neg hQ) hM,
    sub_eq_add_neg]
  congr 1
  simp only [evalMatrixMvPowerSeries_def, map_neg, neg_mul, tsum_neg]

/-- Cauchy product of two series convergent on a polydisk converges on the polydisk. -/
theorem convergesOnPolydisk_mul {E : Type*}
    {P Q : MvPowerSeries (E × E) ℝ} {R : ℝ}
    (hP : ConvergesOnPolydisk P R) (hQ : ConvergesOnPolydisk Q R) :
    ConvergesOnPolydisk (P * Q) R := by
  classical
  refine ⟨hP.1, fun r hr0 hrR ↦ ?_⟩
  let fP : (E × E →₀ ℕ) → ℝ := fun d ↦ |MvPowerSeries.coeff d P| * r ^ d.degree
  let fQ : (E × E →₀ ℕ) → ℝ := fun d ↦ |MvPowerSeries.coeff d Q| * r ^ d.degree
  have hprod : Summable fun pq : (E × E →₀ ℕ) × (E × E →₀ ℕ) ↦ fP pq.1 * fQ pq.2 :=
    (hP.2 r hr0 hrR).mul_of_nonneg (hQ.2 r hr0 hrR)
      (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _))
      (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _))
  have hanti : Summable fun d : E × E →₀ ℕ ↦
      ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal d, fP pq.1 * fQ pq.2 :=
    summable_sum_mul_antidiagonal_of_summable_mul hprod
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _))
    (fun d ↦ ?_) hanti
  rw [MvPowerSeries.coeff_mul]
  calc |∑ pq ∈ Finset.antidiagonal d, MvPowerSeries.coeff pq.1 P * MvPowerSeries.coeff pq.2 Q| *
        r ^ d.degree
      ≤ (∑ pq ∈ Finset.antidiagonal d,
          |MvPowerSeries.coeff pq.1 P| * |MvPowerSeries.coeff pq.2 Q|) * r ^ d.degree := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 _)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun pq _ ↦ ?_)
        rw [abs_mul]
    _ = ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal d, fP pq.1 * fQ pq.2 := by
        rw [Finset.sum_mul]
        change (∑ pq ∈ Finset.antidiagonal d, _) = ∑ pq ∈ Finset.antidiagonal d, _
        refine Finset.sum_congr rfl fun pq hpq ↦ ?_
        rw [Finset.mem_antidiagonal] at hpq
        have hdeg : d.degree = pq.1.degree + pq.2.degree := by rw [← hpq, map_add]
        simp only [fP, fQ, hdeg, pow_add]; ring

/-- Multiplicativity of `evalMatrixMvPowerSeries` on the open polydisk of convergence. -/
theorem evalMatrixMvPowerSeries_mul {E : Type*} [Fintype E]
    {P Q : MvPowerSeries (E × E) ℝ} {R : ℝ}
    (hP : ConvergesOnPolydisk P R) (hQ : ConvergesOnPolydisk Q R)
    {M : Matrix E E ℝ} (hM : InPolydisk R M) :
    evalMatrixMvPowerSeries (P * Q) M =
      evalMatrixMvPowerSeries P M * evalMatrixMvPowerSeries Q M := by
  classical
  have hsP := summable_eval_of_inPolydisk hP hM
  have hsQ := summable_eval_of_inPolydisk hQ hM
  symm
  rw [evalMatrixMvPowerSeries_def P, evalMatrixMvPowerSeries_def Q, evalMatrixMvPowerSeries_def,
    hsP.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hsQ.of_norm
      (summable_mul_of_summable_norm hsP hsQ)]
  refine tsum_congr fun d ↦ ?_
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  change (∑ pq ∈ Finset.antidiagonal d, _) = ∑ pq ∈ Finset.antidiagonal d, _
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  rw [Finset.mem_antidiagonal] at hpq
  rw [← hpq, matrixMonomial_add_index]; ring

/-- Natural powers preserve `ConvergesOnPolydisk`. -/
theorem convergesOnPolydisk_pow {E : Type*}
    {P : MvPowerSeries (E × E) ℝ} {R : ℝ} (hP : ConvergesOnPolydisk P R) :
    ∀ k : ℕ, ConvergesOnPolydisk (P ^ k) R
  | 0 => convergesOnPolydisk_C 1 hP.1
  | k + 1 => by rw [pow_succ]; exact convergesOnPolydisk_mul (convergesOnPolydisk_pow hP k) hP

/-- Power rule for `evalMatrixMvPowerSeries` on the open polydisk of convergence. -/
theorem evalMatrixMvPowerSeries_pow {E : Type*} [Fintype E]
    {P : MvPowerSeries (E × E) ℝ} {R : ℝ} (hP : ConvergesOnPolydisk P R)
    {M : Matrix E E ℝ} (hM : InPolydisk R M) :
    ∀ k : ℕ, evalMatrixMvPowerSeries (P ^ k) M = evalMatrixMvPowerSeries P M ^ k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_succ, evalMatrixMvPowerSeries_mul (convergesOnPolydisk_pow hP k) hP hM,
      evalMatrixMvPowerSeries_pow hP hM k]

/-- Finite products preserve `ConvergesOnPolydisk`. -/
theorem convergesOnPolydisk_finset_prod {ι E : Type*}
    (s : Finset ι) {f : ι → MvPowerSeries (E × E) ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ i ∈ s, ConvergesOnPolydisk (f i) R) :
    ConvergesOnPolydisk (∏ i ∈ s, f i) R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convergesOnPolydisk_C 1 hR
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact convergesOnPolydisk_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite product rule for `evalMatrixMvPowerSeries` on the open polydisk of convergence. -/
theorem evalMatrixMvPowerSeries_finset_prod {ι E : Type*} [Fintype E]
    (s : Finset ι) {f : ι → MvPowerSeries (E × E) ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ i ∈ s, ConvergesOnPolydisk (f i) R)
    {M : Matrix E E ℝ} (hM : InPolydisk R M) :
    evalMatrixMvPowerSeries (∏ i ∈ s, f i) M =
      ∏ i ∈ s, evalMatrixMvPowerSeries (f i) M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      evalMatrixMvPowerSeries_mul (hf a (Finset.mem_insert_self a s))
        (convergesOnPolydisk_finset_prod s hR fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hM,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma hasDerivAt_matrixMonomial_line {E : Type*} [Fintype E] [DecidableEq E]
    (d : E × E →₀ ℕ) (i j : E) (M : Matrix E E ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ matrixMonomial d (M + s • Matrix.single i j 1))
      ((d (i, j) : ℝ) *
        matrixMonomial (d - Finsupp.single (i, j) 1) (M + t • Matrix.single i j 1)) t := by
  let p₀ : E × E := (i, j)
  have hsplit : ∀ s : ℝ, matrixMonomial d (M + s • Matrix.single i j 1) =
      (M i j + s) ^ d p₀ * ∏ q ∈ Finset.univ.erase p₀, (M q.1 q.2) ^ d q := fun s ↦ by
    rw [matrixMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀)]
    congr 1
    · simp [p₀]
    · refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hne : q ≠ p₀ := (Finset.mem_erase.mp hq).1
      have hsingle : (Matrix.single i j (1 : ℝ)) q.1 q.2 = 0 := by
        simp only [Matrix.single_apply]
        split_ifs with h
        · exact absurd (Prod.ext h.1.symm h.2.symm) hne
        · rfl
      change (M q.1 q.2 + s * (Matrix.single i j (1 : ℝ)) q.1 q.2) ^ d q = _
      rw [hsingle, mul_zero, add_zero]
  simp_rw [hsplit]
  by_cases hd0 : d p₀ = 0
  · have hsub0 : d (i, j) = 0 := hd0
    simp only [hd0, pow_zero, one_mul, hsub0, Nat.cast_zero, zero_mul]
    exact hasDerivAt_const t _
  · have hpow : HasDerivAt (fun s : ℝ ↦ (M i j + s) ^ d p₀)
        ((d p₀ : ℝ) * (M i j + t) ^ (d p₀ - 1)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ M i j + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add (M i j)
      convert hlin.pow (d p₀) using 1
      ring
    have hmul := hpow.mul_const (∏ q ∈ Finset.univ.erase p₀, (M q.1 q.2) ^ d q)
    convert hmul using 1
    let d' : E × E →₀ ℕ := d - Finsupp.single p₀ 1
    let Mt : Matrix E E ℝ := M + t • Matrix.single i j 1
    change (d (i, j) : ℝ) * matrixMonomial d' Mt = _
    have hp₀ : d' p₀ = d p₀ - 1 := by simp [d', p₀]
    have hMij : Mt p₀.1 p₀.2 = M i j + t := by
      simp [Mt, p₀, Matrix.add_apply]
    have hrest : (∏ q ∈ Finset.univ.erase p₀, Mt q.1 q.2 ^ d' q) =
        ∏ q ∈ Finset.univ.erase p₀, (M q.1 q.2) ^ d q := by
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hne : q ≠ p₀ := (Finset.mem_erase.mp hq).1
      have hsingle : (Matrix.single i j (1 : ℝ)) q.1 q.2 = 0 := by
        simp only [Matrix.single_apply]
        split_ifs with h
        · exact absurd (Prod.ext h.1.symm h.2.symm) hne
        · rfl
      have hfq : d' q = d q := by simp [d', Finsupp.single_eq_of_ne hne]
      have hMq : Mt q.1 q.2 = M q.1 q.2 := by
        change M q.1 q.2 + t * (Matrix.single i j (1 : ℝ)) q.1 q.2 = M q.1 q.2
        rw [hsingle, mul_zero, add_zero]
      rw [hMq, hfq]
    rw [matrixMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀),
      hMij, hp₀, hrest]
    ring

/-- Formal partial derivatives preserve `ConvergesOnPolydisk`. -/
theorem convergesOnPolydisk_pderiv {E : Type*}
    (p : E × E) {P : MvPowerSeries (E × E) ℝ} {R : ℝ} (hP : ConvergesOnPolydisk P R) :
    ConvergesOnPolydisk (MvPowerSeries.pderiv p P) R := by
  classical
  refine ⟨hP.1, fun r hr0 hrR ↦ ?_⟩
  let s : ℝ := (r + R) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hs0 : 0 < s := by dsimp [s]; linarith [hP.1]
  have hsR : s < R := by dsimp [s]; linarith
  by_cases hr_zero : r = 0
  · subst hr_zero
    refine summable_of_ne_finset_zero (s := {0}) fun d hd ↦ ?_
    rw [Finset.mem_singleton] at hd
    have hdeg_ne : d.degree ≠ 0 := by
      obtain ⟨q, hq⟩ := Finsupp.ne_iff.mp hd
      have hq0 : d q ≠ 0 := by simpa using hq
      have hle : d q ≤ d.degree :=
        Finset.single_le_sum (f := fun z ↦ d z) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hq0)
      omega
    simp [zero_pow hdeg_ne]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    let θ : ℝ := r / s
    have hθ0 : 0 < θ := div_pos hr_pos hs0
    have hθ1 : θ < 1 := (div_lt_one hs0).mpr hrs
    obtain ⟨C, hC_pos, hbound⟩ : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (k : ℝ) * θ ^ k ≤ C := by
      have htend : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) * θ ^ k) Filter.atTop (nhds 0) := by
        simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hθ0.le hθ1
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
        (htend.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
      let M₀ : ℝ := ((Finset.range (K + 1)).image (fun k : ℕ ↦ (k : ℝ) * θ ^ k)).max'
        (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩ _)
      refine ⟨max 1 M₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun k ↦ ?_⟩
      by_cases hk : k ≤ K
      · exact le_trans (Finset.le_max' (Finset.image (fun k : ℕ ↦ (k : ℝ) * θ ^ k)
          (Finset.range (K + 1))) ((k : ℝ) * θ ^ k) (Finset.mem_image.mpr
          ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)) (le_max_right _ _)
      · have hdist : dist ((k : ℝ) * θ ^ k) 0 < 1 := hK k (le_of_not_ge hk)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg
          (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hθ0.le k))] at hdist
        exact le_trans hdist.le (le_max_left _ _)
    have hsum_s : Summable fun e : E × E →₀ ℕ ↦
        (C / r) * (|MvPowerSeries.coeff e P| * s ^ e.degree) :=
      (hP.2 s hs0.le hsR).mul_left (C / r)
    have hinj : Function.Injective (fun d : E × E →₀ ℕ ↦ d + Finsupp.single p 1) :=
      fun d₁ d₂ h ↦ add_right_cancel h
    have hcomp := hsum_s.comp_injective hinj
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _))
      (fun d ↦ ?_) hcomp
    rw [MvPowerSeries.coeff_pderiv, abs_mul]
    have hcast : |(d p : ℝ) + 1| = ((d p + 1 : ℕ) : ℝ) := by
      push_cast; exact abs_of_nonneg (by positivity)
    rw [hcast]
    have hdeg_add : (d + Finsupp.single p 1).degree = d.degree + 1 := by
      rw [map_add, Finsupp.degree_single]
    have hle_deg : (d p + 1 : ℕ) ≤ d.degree + 1 := by
      have hp_le : d p ≤ d.degree := by
        by_cases hp0 : d p = 0
        · simp [hp0]
        · exact Finset.single_le_sum (f := fun z ↦ d z) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hp0)
      omega
    have hr_eq : r ^ (d.degree + 1) = θ ^ (d.degree + 1) * s ^ (d.degree + 1) := by
      rw [← mul_pow, div_mul_cancel₀ _ hs0.ne']
    have hk_le : ((d p + 1 : ℕ) : ℝ) * r ^ d.degree ≤ (C / r) * s ^ (d.degree + 1) := by
      have h1 : ((d p + 1 : ℕ) : ℝ) * θ ^ (d.degree + 1) ≤ C :=
        le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle_deg) (pow_nonneg hθ0.le _))
          (hbound (d.degree + 1))
      calc ((d p + 1 : ℕ) : ℝ) * r ^ d.degree
          = (((d p + 1 : ℕ) : ℝ) * r ^ (d.degree + 1)) / r := by
            rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hr_pos.ne']
        _ = (((d p + 1 : ℕ) : ℝ) * θ ^ (d.degree + 1)) * s ^ (d.degree + 1) / r := by
            rw [hr_eq, mul_assoc]
        _ ≤ C * s ^ (d.degree + 1) / r := by gcongr
        _ = (C / r) * s ^ (d.degree + 1) := by ring
    dsimp only [Function.comp_def]
    rw [hdeg_add]
    calc |MvPowerSeries.coeff (d + Finsupp.single p 1) P| * ((d p + 1 : ℕ) : ℝ) * r ^ d.degree
        = |MvPowerSeries.coeff (d + Finsupp.single p 1) P| *
            (((d p + 1 : ℕ) : ℝ) * r ^ d.degree) := by ring
      _ ≤ |MvPowerSeries.coeff (d + Finsupp.single p 1) P| *
            ((C / r) * s ^ (d.degree + 1)) :=
          mul_le_mul_of_nonneg_left hk_le (abs_nonneg _)
      _ = C / r * (|MvPowerSeries.coeff (d + Finsupp.single p 1) P| * s ^ (d.degree + 1)) := by
          ring

/-- Term-by-term directional differentiation of `evalMatrixMvPowerSeries` on the open polydisk. -/
theorem hasDerivAt_evalMatrixMvPowerSeries_line {E : Type*} [Fintype E] [DecidableEq E]
    {P : MvPowerSeries (E × E) ℝ} {R : ℝ} (hP : ConvergesOnPolydisk P R)
    (i j : E) {M : Matrix E E ℝ} (hM : InPolydisk R M) :
    HasDerivAt (fun t : ℝ ↦ evalMatrixMvPowerSeries P (M + t • Matrix.single i j 1))
      (evalMatrixMvPowerSeries (MvPowerSeries.pderiv (i, j) P) M) 0 := by
  obtain ⟨r₀, hr₀0, hr₀R, hMr₀⟩ := exists_radius_between hP.1 hM
  let δ : ℝ := (R - r₀) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let r₁ : ℝ := r₀ + δ
  have hr₁0 : 0 ≤ r₁ := by dsimp [r₁, δ]; linarith
  have hr₁R : r₁ < R := by dsimp [r₁, δ]; linarith
  have hP' : ConvergesOnPolydisk (MvPowerSeries.pderiv (i, j) P) R :=
    convergesOnPolydisk_pderiv (i, j) hP
  let g : (E × E →₀ ℕ) → ℝ → ℝ := fun d t ↦
    MvPowerSeries.coeff d P * matrixMonomial d (M + t • Matrix.single i j 1)
  let g' : (E × E →₀ ℕ) → ℝ → ℝ := fun d t ↦
    MvPowerSeries.coeff d P * ((d (i, j) : ℝ) *
      matrixMonomial (d - Finsupp.single (i, j) 1) (M + t • Matrix.single i j 1))
  let u : (E × E →₀ ℕ) → ℝ := fun d ↦
    |MvPowerSeries.coeff d P| * ((d (i, j) : ℝ) * r₁ ^ (d - Finsupp.single (i, j) 1).degree)
  have hu : Summable u := by
    let u_pos : (E × E →₀ ℕ) → ℝ := fun e ↦
      (|MvPowerSeries.coeff (e + Finsupp.single (i, j) 1) P| * ((e (i, j) : ℝ) + 1)) *
        r₁ ^ e.degree
    have hu_pos : Summable u_pos := by
      refine Summable.of_nonneg_of_le
        (fun e ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) (pow_nonneg hr₁0 _))
        (fun e ↦ ?_) (hP'.2 r₁ hr₁0 hr₁R)
      rw [MvPowerSeries.coeff_pderiv, abs_mul]
      have hcast : |(e (i, j) : ℝ) + 1| = (e (i, j) : ℝ) + 1 := abs_of_nonneg (by positivity)
      rw [hcast]
    have hinj : Function.Injective (fun e : E × E →₀ ℕ ↦ e + Finsupp.single (i, j) 1) :=
      fun e₁ e₂ h ↦ add_right_cancel h
    have h_ext : Summable (Function.extend (fun e ↦ e + Finsupp.single (i, j) 1) u_pos 0) :=
      (summable_extend_zero hinj).mpr hu_pos
    refine Summable.of_nonneg_of_le (fun d ↦ ?_) (fun d ↦ ?_) h_ext
    · simp only [u]
      exact mul_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr₁0 _))
    · by_cases hdij : d (i, j) = 0
      · simp only [u, hdij, Nat.cast_zero, zero_mul, mul_zero]
        by_cases hd : d ∈ Set.range (fun e ↦ e + Finsupp.single (i, j) 1)
        · rcases hd with ⟨e, rfl⟩
          rw [hinj.extend_apply]
          exact mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) (pow_nonneg hr₁0 _)
        · rw [Function.extend_apply' _ _ _ hd]; rfl
      · let e : E × E →₀ ℕ := d - Finsupp.single (i, j) 1
        have hde : e + Finsupp.single (i, j) 1 = d := Finsupp.sub_add_single_one_cancel hdij
        rw [← hde, hinj.extend_apply]
        have he_sub : (e + Finsupp.single (i, j) 1) - Finsupp.single (i, j) 1 = e := by
          ext q; simp
        let e1 : E × E →₀ ℕ := e + Finsupp.single (i, j) 1
        have he_ij : e1 (i, j) = e (i, j) + 1 := by simp [e1]
        change |MvPowerSeries.coeff e1 P| *
          ((e1 (i, j) : ℝ) * r₁ ^ (e1 - Finsupp.single (i, j) 1).degree) ≤ u_pos e
        dsimp only [u_pos, e1]
        rw [he_sub, he_ij]
        push_cast; exact le_of_eq (by ring)
  have hg : ∀ d t, t ∈ Set.Ioo (-δ) δ → HasDerivAt (g d) (g' d t) t := fun d t _ ↦
    (hasDerivAt_matrixMonomial_line d i j M t).const_mul (MvPowerSeries.coeff d P)
  have hg' : ∀ d t, t ∈ Set.Ioo (-δ) δ → ‖g' d t‖ ≤ u d := fun d t ht ↦ by
    let Mt : Matrix E E ℝ := M + t • Matrix.single i j 1
    have hMt : ∀ a b : E, |Mt a b| ≤ r₁ := fun a b ↦ by
      simp only [Mt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have habs_t : |t| ≤ δ := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
      have hsingle : |(Matrix.single i j (1 : ℝ)) a b| ≤ 1 := by
        simp only [Matrix.single_apply]; split_ifs <;> norm_num
      calc |M a b + t * (Matrix.single i j 1) a b|
          ≤ |M a b| + |t * (Matrix.single i j 1) a b| := abs_add_le _ _
        _ = |M a b| + |t| * |(Matrix.single i j 1) a b| := by rw [abs_mul]
        _ ≤ r₀ + δ * 1 := add_le_add (hMr₀ a b)
            (mul_le_mul habs_t hsingle (abs_nonneg _) hδ.le)
        _ = r₁ := by ring
    simp only [g', u, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_matrixMonomial_le _ hr₁0 hMt) (Nat.cast_nonneg _))
      (abs_nonneg _)
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hg0 : Summable fun d ↦ g d 0 := by
    simpa [g] using (summable_eval_of_inPolydisk hP hM).of_norm
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hg hg' h0_mem hg0 h0_mem
  have hfn_eq : (fun t : ℝ ↦ evalMatrixMvPowerSeries P (M + t • Matrix.single i j 1)) =
      fun z ↦ ∑' d : E × E →₀ ℕ, g d z := rfl
  rw [hfn_eq]
  convert htsum using 1
  simp only [g', zero_smul, add_zero]
  rw [evalMatrixMvPowerSeries_def]
  let f_shift : (E × E →₀ ℕ) → (E × E →₀ ℕ) := fun e ↦ e + Finsupp.single (i, j) 1
  have hf_inj : Function.Injective f_shift := fun e₁ e₂ h ↦ add_right_cancel h
  symm
  rw [← hf_inj.tsum_eq (f := fun d ↦ MvPowerSeries.coeff d P *
    ((d (i, j) : ℝ) * matrixMonomial (d - Finsupp.single (i, j) 1) M))]
  · refine tsum_congr fun e ↦ ?_
    have he_sub : f_shift e - Finsupp.single (i, j) 1 = e := by ext q; simp [f_shift]
    have he_ij : f_shift e (i, j) = e (i, j) + 1 := by simp [f_shift]
    rw [he_sub, MvPowerSeries.coeff_pderiv, he_ij]
    push_cast; ring
  · intro d hd
    rw [Function.mem_support] at hd
    have hdij : d (i, j) ≠ 0 := fun h0 ↦ hd (by simp [h0])
    exact ⟨d - Finsupp.single (i, j) 1, Finsupp.sub_add_single_one_cancel hdij⟩

/-- `matrixPartialDeriv i j` of `evalMatrixMvPowerSeries P` on the polydisk equals
`evalMatrixMvPowerSeries (pderiv (i, j) P)`. -/
theorem matrixPartialDeriv_evalMatrixMvPowerSeries {E : Type*} [Fintype E] [DecidableEq E]
    {P : MvPowerSeries (E × E) ℝ} {R : ℝ} (hP : ConvergesOnPolydisk P R)
    (i j : E) {M : Matrix E E ℝ} (hM : InPolydisk R M) :
    matrixPartialDeriv i j (evalMatrixMvPowerSeries P) M =
      evalMatrixMvPowerSeries (MvPowerSeries.pderiv (i, j) P) M :=
  matrixPartialDeriv_of_hasDerivAt (hasDerivAt_evalMatrixMvPowerSeries_line hP i j hM)

private lemma matrixPartialDeriv_iterate_conv {E : Type*} (i j : E)
    (m : ℕ) {P : MvPowerSeries (E × E) ℝ} {R : ℝ} (hP : ConvergesOnPolydisk P R) :
    ConvergesOnPolydisk ((MvPowerSeries.pderiv (i, j))^[m] P) R := by
  induction m with
  | zero => exact hP
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact convergesOnPolydisk_pderiv (i, j) ih

private lemma matrixPartialDeriv_iterate_eval {E : Type*} [Fintype E] [DecidableEq E]
    (i j : E) (m : ℕ) {P : MvPowerSeries (E × E) ℝ} {R : ℝ} (hP : ConvergesOnPolydisk P R) :
    ∀ M, InPolydisk R M →
      ((matrixPartialDeriv i j)^[m] (evalMatrixMvPowerSeries P)) M =
        evalMatrixMvPowerSeries ((MvPowerSeries.pderiv (i, j))^[m] P) M := by
  induction m with
  | zero => exact fun _ _ ↦ rfl
  | succ m ih =>
    intro M hM
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hev : Filter.EventuallyEq (nhds M)
        ((matrixPartialDeriv i j)^[m] (evalMatrixMvPowerSeries P))
        (evalMatrixMvPowerSeries ((MvPowerSeries.pderiv (i, j))^[m] P)) := by
      filter_upwards [(inPolydisk_isOpen R).mem_nhds hM] with X hX
      exact ih X hX
    rw [matrixPartialDeriv_congr_nhds hev,
      matrixPartialDeriv_evalMatrixMvPowerSeries
        (matrixPartialDeriv_iterate_conv i j m hP) i j hM]

private lemma coeff_iterate_pderiv {σ : Type*} (p : σ)
    (m : ℕ) (d : σ →₀ ℕ) (P : MvPowerSeries σ ℝ) :
    MvPowerSeries.coeff d ((MvPowerSeries.pderiv p)^[m] P) =
      (∏ k ∈ Finset.range m, ((d p + 1 + k : ℕ) : ℝ)) *
        MvPowerSeries.coeff (d + Finsupp.single p m) P := by
  induction m generalizing d with
  | zero => simp
  | succ m ih =>
    classical
    let d1 : σ →₀ ℕ := d + Finsupp.single p 1
    rw [Function.iterate_succ_apply', MvPowerSeries.coeff_pderiv, ih d1]
    have hadd : d1 + Finsupp.single p m = d + Finsupp.single p (m + 1) := by
      simp only [d1, add_assoc, ← Finsupp.single_add, add_comm 1 m]
    have hdp : d1 p = d p + 1 := by simp [d1]
    rw [hadd, Finset.prod_range_succ']
    have hprod : (∏ k ∈ Finset.range m, ((d1 p + 1 + k : ℕ) : ℝ)) =
        ∏ k ∈ Finset.range m, ((d p + 1 + (k + 1) : ℕ) : ℝ) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [hdp]; congr 1; omega
    rw [hprod]
    push_cast
    ring

private lemma prod_range_one_add_eq_factorial (m : ℕ) :
    (∏ k ∈ Finset.range m, ((0 + 1 + k : ℕ) : ℝ)) = (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast; ring

/-- Evaluating `iteratedMatrixPartialDeriv x (evalMatrixMvPowerSeries P)` at $0$ extracts
$\left(\prod_{p \in E \times E} x_p!\right) \cdot [X^x]\,P$. -/
theorem iteratedMatrixPartialDeriv_eval_zero_eq_factorial_mul_coeff
    {E : Type*} [Fintype E] [DecidableEq E]
    {P : MvPowerSeries (E × E) ℝ} {R : ℝ} (hP : ConvergesOnPolydisk P R)
    (x : E × E → ℕ) :
    iteratedMatrixPartialDeriv x (evalMatrixMvPowerSeries P) 0 =
      (∏ p : E × E, (Nat.factorial (x p) : ℝ)) *
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm x) P := by
  let e := (Fintype.equivFin (E × E)).symm
  let foldA := fun (L : List (Fin (Fintype.card (E × E)))) ↦
    L.foldr (fun k acc ↦ (matrixPartialDeriv (e k).1 (e k).2)^[x (e k)] acc)
      (evalMatrixMvPowerSeries P)
  let foldF := fun (L : List (Fin (Fintype.card (E × E)))) ↦
    L.foldr (fun k acc ↦ (MvPowerSeries.pderiv (e k))^[x (e k)] acc) P
  have hfold_conv : ∀ L : List (Fin (Fintype.card (E × E))),
      ConvergesOnPolydisk (foldF L) R := fun L ↦ by
    induction L with
    | nil => exact hP
    | cons k ks ih => exact matrixPartialDeriv_iterate_conv (e k).1 (e k).2 (x (e k)) ih
  have hfold_eval : ∀ (L : List (Fin (Fintype.card (E × E)))) (M : Matrix E E ℝ),
      InPolydisk R M → foldA L M = evalMatrixMvPowerSeries (foldF L) M := by
    intro L
    induction L with
    | nil => exact fun _ _ ↦ rfl
    | cons k ks ih =>
      intro M hM
      change ((matrixPartialDeriv (e k).1 (e k).2)^[x (e k)] (foldA ks)) M =
        evalMatrixMvPowerSeries ((MvPowerSeries.pderiv (e k))^[x (e k)] (foldF ks)) M
      have hev : Filter.EventuallyEq (nhds M) (foldA ks) (evalMatrixMvPowerSeries (foldF ks)) := by
        filter_upwards [(inPolydisk_isOpen R).mem_nhds hM] with X hX
        exact ih X hX
      have hit := matrixPartialDeriv_iterate_congr_nhds (e k).1 (e k).2 (x (e k)) hev
      rw [hit.eq_of_nhds,
        matrixPartialDeriv_iterate_eval (e k).1 (e k).2 (x (e k)) (hfold_conv ks) M hM]
  have h0_in : InPolydisk R (0 : Matrix E E ℝ) := fun _ _ ↦ by simpa using hP.1
  have hval := hfold_eval (List.finRange (Fintype.card (E × E))) 0 h0_in
  rw [iteratedMatrixPartialDeriv_def]
  change foldA (List.finRange (Fintype.card (E × E))) 0 = _
  rw [hval, evalMatrixMvPowerSeries_zero, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hfold_coeff : ∀ (L : List (Fin (Fintype.card (E × E)))) (hnd : L.Nodup)
      (d : E × E →₀ ℕ) (hd : ∀ k ∈ L, d (e k) = 0),
      MvPowerSeries.coeff d (foldF L) =
        (∏ k ∈ L.toFinset, (Nat.factorial (x (e k)) : ℝ)) *
          MvPowerSeries.coeff
            (d + ∑ k ∈ L.toFinset, (Finsupp.single (e k) (x (e k)) : E × E →₀ ℕ)) P := by
    intro L
    induction L with
    | nil => intro _ d _; simp [foldF]
    | cons k ks ih =>
      intro hnd d hd
      rw [List.nodup_cons] at hnd
      have hk_zero : d (e k) = 0 := hd k List.mem_cons_self
      let d_next : E × E →₀ ℕ := d + Finsupp.single (e k) (x (e k))
      have hd_shift : ∀ j ∈ ks, d_next (e j) = 0 := fun j hj ↦ by
        have hne : e j ≠ e k := fun hejk ↦ hnd.1 ((e.injective hejk) ▸ hj)
        simp [d_next, Finsupp.single_eq_of_ne hne, hd j (List.mem_cons_of_mem k hj)]
      change MvPowerSeries.coeff d ((MvPowerSeries.pderiv (e k))^[x (e k)] (foldF ks)) = _
      rw [coeff_iterate_pderiv (e k) (x (e k)) d (foldF ks), hk_zero,
        prod_range_one_add_eq_factorial, ih hnd.2 d_next hd_shift]
      have hnotmem : k ∉ ks.toFinset := by simpa using hnd.1
      rw [List.toFinset_cons, Finset.prod_insert hnotmem, Finset.sum_insert hnotmem]
      simp only [d_next, add_assoc]
      ring
  rw [hfold_coeff (List.finRange (Fintype.card (E × E))) (List.nodup_finRange _) 0 (fun _ _ ↦ rfl),
    zero_add]
  congr 1
  · have huniv : (List.finRange (Fintype.card (E × E))).toFinset = Finset.univ := by
      ext k; simp
    rw [huniv]
    exact Equiv.prod_comp e fun p ↦ (Nat.factorial (x p) : ℝ)
  · have hidx : (∑ k ∈ (List.finRange (Fintype.card (E × E))).toFinset,
        (Finsupp.single (e k) (x (e k)) : E × E →₀ ℕ)) = Finsupp.equivFunOnFinite.symm x := by
      ext p
      have huniv : (List.finRange (Fintype.card (E × E))).toFinset = Finset.univ := by
        ext k; simp
      rw [huniv, Finsupp.equivFunOnFinite_symm_apply_apply]
      have hsum_app : ∀ s : Finset (Fin (Fintype.card (E × E))),
          (∑ k ∈ s, (Finsupp.single (e k) (x (e k)) : E × E →₀ ℕ)) p =
            ∑ k ∈ s, (Finsupp.single (e k) (x (e k)) : E × E →₀ ℕ) p := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
      rw [hsum_app, Finset.sum_eq_single (e.symm p)]
      · simp
      · intro k _ hk
        have hne : p ≠ e k := fun h ↦ hk (e.injective (by simp [h]))
        exact Finsupp.single_eq_of_ne hne
      · intro hp; exact absurd (Finset.mem_univ _) hp
    rw [hidx]

/-- Geometric power-series majorization: if `P` converges on a polydisk of radius $R$ and
$P(0) \neq 0$, then `invPhi φ p = P⁻¹` converges on a positive smaller polydisk, and evaluates to
`(evalMatrixMvPowerSeries P M)⁻¹`. -/
theorem exists_convergesOnPolydisk_inv_and_eval {E : Type*} [Fintype E]
    {P : MvPowerSeries (E × E) ℝ} {R : ℝ}
    (hP : ConvergesOnPolydisk P R) (hc0 : MvPowerSeries.constantCoeff P ≠ 0) :
    ∃ r > 0, r ≤ R ∧ ConvergesOnPolydisk P⁻¹ r ∧
      ∀ M, InPolydisk r M →
        evalMatrixMvPowerSeries P M ≠ 0 ∧
          evalMatrixMvPowerSeries P⁻¹ M = (evalMatrixMvPowerSeries P M)⁻¹ := by
  classical
  let c₀ : ℝ := MvPowerSeries.constantCoeff P
  have hc₀_abs : 0 < |c₀| := abs_pos.mpr hc0
  let Q : MvPowerSeries (E × E) ℝ := 1 - MvPowerSeries.C c₀⁻¹ * P
  have hQ0 : MvPowerSeries.constantCoeff Q = 0 := by
    simp [Q, c₀, inv_mul_cancel₀ hc0]
  have hQ_conv : ConvergesOnPolydisk Q R := by
    refine convergesOnPolydisk_add (convergesOnPolydisk_C 1 hP.1)
      (convergesOnPolydisk_neg (convergesOnPolydisk_mul (convergesOnPolydisk_C c₀⁻¹ hP.1) hP))
  let r_mid : ℝ := R / 2
  have hr_mid0 : 0 < r_mid := half_pos hP.1
  have hr_midR : r_mid < R := half_lt_self hP.1
  have hsum_mid : Summable fun d : E × E →₀ ℕ ↦ |MvPowerSeries.coeff d Q| * r_mid ^ d.degree :=
    hQ_conv.2 r_mid hr_mid0.le hr_midR
  have hQ_coeff0 : MvPowerSeries.coeff 0 Q = 0 := by
    rwa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  have htend0 : Filter.Tendsto
      (fun n : ℕ ↦ ∑' d : E × E →₀ ℕ,
        |MvPowerSeries.coeff d Q| * (r_mid / ((n : ℝ) + 2)) ^ d.degree)
      Filter.atTop (nhds 0) := by
    have hzero : (0 : ℝ) = ∑' _ : E × E →₀ ℕ, (0 : ℝ) := tsum_zero.symm
    rw [hzero]
    refine tendsto_tsum_of_dominated_convergence hsum_mid (fun d ↦ ?_) ?_
    · by_cases hd0 : d = 0
      · subst hd0; simp [hQ_coeff0]
      · have hdeg_pos : 0 < d.degree := by
          obtain ⟨p, hp⟩ := Finsupp.ne_iff.mp hd0
          have hp0 : d p ≠ 0 := by simpa using hp
          have hle : d p ≤ d.degree :=
            Finset.single_le_sum (f := fun z ↦ d z) (fun _ _ ↦ Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hp0)
          omega
        have hbase : Filter.Tendsto (fun n : ℕ ↦ r_mid / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
        simpa [zero_pow hdeg_pos.ne'] using (hbase.pow d.degree).const_mul |MvPowerSeries.coeff d Q|
    · refine Filter.Eventually.of_forall fun n d ↦ ?_
      have hs_le : r_mid / ((n : ℝ) + 2) ≤ r_mid :=
        div_le_self hr_mid0.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hs_nn : 0 ≤ r_mid / ((n : ℝ) + 2) := div_nonneg hr_mid0.le (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hs_nn _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_nn hs_le _) (abs_nonneg _)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (htend0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let r₁ : ℝ := r_mid / ((N : ℝ) + 2)
  have hr₁_pos : 0 < r₁ := div_pos hr_mid0 (by positivity)
  have hr₁_lt_R : r₁ < R := lt_of_le_of_lt
    (div_le_self hr_mid0.le (by linarith [Nat.cast_nonneg (α := ℝ) N])) hr_midR
  let Qabs : MvPowerSeries (E × E) ℝ := fun d ↦ |MvPowerSeries.coeff d Q|
  have hQ_pow_zero : ∀ {d : E × E →₀ ℕ} {k : ℕ}, d.degree < k →
      MvPowerSeries.coeff d (Q ^ k) = 0 ∧ MvPowerSeries.coeff d (Qabs ^ k) = 0 := by
    intro d k
    induction k generalizing d with
    | zero => intro hk; exact absurd hk (Nat.not_lt_zero _)
    | succ k ih =>
      intro hk
      rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
      refine ⟨Finset.sum_eq_zero fun pq hpq ↦ ?_, Finset.sum_eq_zero fun pq hpq ↦ ?_⟩
      · rw [Finset.mem_antidiagonal] at hpq
        by_cases hq0 : pq.2 = 0
        · rw [hq0, hQ_coeff0, mul_zero]
        · have hq_pos : 0 < pq.2.degree := by
            obtain ⟨p, hp⟩ := Finsupp.ne_iff.mp hq0
            have hp0 : pq.2 p ≠ 0 := by simpa using hp
            have hle : pq.2 p ≤ pq.2.degree :=
              Finset.single_le_sum (f := fun z ↦ pq.2 z) (fun _ _ ↦ Nat.zero_le _)
                (Finsupp.mem_support_iff.mpr hp0)
            omega
          have hp_lt : pq.1.degree < k := by
            have hdeg := congrArg Finsupp.degree hpq
            rw [map_add] at hdeg
            omega
          rw [(ih hp_lt).1, zero_mul]
      · rw [Finset.mem_antidiagonal] at hpq
        by_cases hq0 : pq.2 = 0
        · have h0 : MvPowerSeries.coeff 0 Qabs = 0 := by
            change |MvPowerSeries.coeff 0 Q| = 0; simp [hQ_coeff0]
          rw [hq0, h0, mul_zero]
        · have hq_pos : 0 < pq.2.degree := by
            obtain ⟨p, hp⟩ := Finsupp.ne_iff.mp hq0
            have hp0 : pq.2 p ≠ 0 := by simpa using hp
            have hle : pq.2 p ≤ pq.2.degree :=
              Finset.single_le_sum (f := fun z ↦ pq.2 z) (fun _ _ ↦ Nat.zero_le _)
                (Finsupp.mem_support_iff.mpr hp0)
            omega
          have hp_lt : pq.1.degree < k := by
            have hdeg := congrArg Finsupp.degree hpq
            rw [map_add] at hdeg
            omega
          rw [(ih hp_lt).2, zero_mul]
  have hQ_pow_le : ∀ (k : ℕ) (d : E × E →₀ ℕ),
      |MvPowerSeries.coeff d (Q ^ k)| ≤ MvPowerSeries.coeff d (Qabs ^ k) ∧
        0 ≤ MvPowerSeries.coeff d (Qabs ^ k) := by
    intro k
    induction k with
    | zero =>
      intro d; rw [pow_zero, pow_zero, MvPowerSeries.coeff_one]
      split_ifs <;> norm_num
    | succ k ih =>
      intro d
      rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
      have hnn : 0 ≤ ∑ pq ∈ Finset.antidiagonal d,
          MvPowerSeries.coeff pq.1 (Qabs ^ k) * MvPowerSeries.coeff pq.2 Qabs :=
        Finset.sum_nonneg fun pq _ ↦ mul_nonneg (ih pq.1).2 (abs_nonneg _)
      refine ⟨le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun pq _ ↦ ?_), hnn⟩
      rw [abs_mul]
      exact mul_le_mul (ih pq.1).1 le_rfl (abs_nonneg _) (ih pq.1).2
  let S_inv : MvPowerSeries (E × E) ℝ := fun d ↦
    c₀⁻¹ * ∑ k ∈ Finset.range (d.degree + 1), MvPowerSeries.coeff d (Q ^ k)
  have hS_inv_eq : P * S_inv = 1 := by
    have h1 : (1 - Q) * S_inv = MvPowerSeries.C c₀⁻¹ * (P * S_inv) := by
      have hQ_sub : 1 - Q = MvPowerSeries.C c₀⁻¹ * P := by simp [Q]
      rw [hQ_sub, mul_assoc]
    have hgeom : (1 - Q) * S_inv = MvPowerSeries.C c₀⁻¹ := by
      ext d
      let N_deg := d.degree + 1
      have hcoeff_S : ∀ e : E × E →₀ ℕ, e.degree ≤ d.degree →
          MvPowerSeries.coeff e S_inv =
            MvPowerSeries.coeff e (MvPowerSeries.C c₀⁻¹ * ∑ k ∈ Finset.range N_deg, Q ^ k) := by
        intro e he
        rw [MvPowerSeries.coeff_C_mul, map_sum]
        change c₀⁻¹ * ∑ k ∈ Finset.range (e.degree + 1), MvPowerSeries.coeff e (Q ^ k) = _
        congr 1
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
        rw [Finset.mem_range] at hnot
        exact (hQ_pow_zero (by omega)).1
      have hdiff : MvPowerSeries.coeff d ((1 - Q) * S_inv) =
          MvPowerSeries.coeff d
            ((1 - Q) * (MvPowerSeries.C c₀⁻¹ * ∑ k ∈ Finset.range N_deg, Q ^ k)) := by
        rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun pq hpq ↦ ?_
        rw [Finset.mem_antidiagonal] at hpq
        have hle : pq.2.degree ≤ d.degree := by
          have hdeg := congrArg Finsupp.degree hpq; rw [map_add] at hdeg; omega
        rw [hcoeff_S pq.2 hle]
      rw [hdiff]
      have hmul_c : (1 - Q) * (MvPowerSeries.C c₀⁻¹ * ∑ k ∈ Finset.range N_deg, Q ^ k) =
          MvPowerSeries.C c₀⁻¹ * ((1 - Q) * ∑ k ∈ Finset.range N_deg, Q ^ k) := by ring
      have htel : (1 - Q) * ∑ k ∈ Finset.range N_deg, Q ^ k = 1 - Q ^ N_deg := by
        simpa [mul_comm (1 - Q)] using geom_sum_mul_neg Q N_deg
      rw [hmul_c, htel, mul_sub, mul_one, map_sub, MvPowerSeries.coeff_C_mul,
        (hQ_pow_zero (Nat.lt_succ_self d.degree)).1, mul_zero, sub_zero]
    have hmul_c0 : MvPowerSeries.C c₀ * (MvPowerSeries.C c₀⁻¹ * (P * S_inv)) =
        MvPowerSeries.C c₀ * MvPowerSeries.C c₀⁻¹ := by
      rw [← h1, hgeom]
    have hinv_c : MvPowerSeries.C c₀ * MvPowerSeries.C c₀⁻¹ = (1 : MvPowerSeries (E × E) ℝ) := by
      rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
    rw [← mul_assoc, hinv_c, one_mul] at hmul_c0
    exact hmul_c0
  have hP_inv_eq : P⁻¹ = S_inv :=
    (MvPowerSeries.inv_eq_iff_mul_eq_one hc0).mpr (mul_comm P S_inv ▸ hS_inv_eq)
  have hPinv_conv : ConvergesOnPolydisk P⁻¹ r₁ := by
    refine ⟨hr₁_pos, fun r hr0 hrr₁ ↦ ?_⟩
    have hQ_conv_r : Summable fun d : E × E →₀ ℕ ↦ |MvPowerSeries.coeff d Q| * r ^ d.degree :=
      hQ_conv.2 r hr0 (lt_trans hrr₁ hr₁_lt_R)
    have hsum_r_lt : (∑' d : E × E →₀ ℕ, |MvPowerSeries.coeff d Q| * r ^ d.degree) < 1 / 2 := by
      have hle_sum : (∑' d : E × E →₀ ℕ, |MvPowerSeries.coeff d Q| * r ^ d.degree) ≤
          ∑' d : E × E →₀ ℕ, |MvPowerSeries.coeff d Q| * r₁ ^ d.degree :=
        hQ_conv_r.tsum_le_tsum (fun d ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hr0 hrr₁.le _) (abs_nonneg _)) (hQ_conv.2 r₁ hr₁_pos.le hr₁_lt_R)
      exact lt_of_le_of_lt hle_sum (hN N le_rfl)
    let q : ℝ := ∑' d : E × E →₀ ℕ, |MvPowerSeries.coeff d Q| * r ^ d.degree
    have hq_nn : 0 ≤ q := tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)
    have hq_lt1 : q < 1 := lt_trans hsum_r_lt (by norm_num)
    have hQabs_conv_r : ConvergesOnPolydisk Qabs r₁ :=
      ⟨hr₁_pos, fun s hs0 hsr₁ ↦ by
        have hs := hQ_conv.2 s hs0 (lt_trans hsr₁ hr₁_lt_R)
        refine Summable.of_nonneg_of_le
          (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hs0 _)) (fun d ↦ ?_) hs
        change |(|MvPowerSeries.coeff d Q|)| * s ^ d.degree ≤ _
        rw [abs_abs]⟩
    have hpow_summable : ∀ k : ℕ,
        Summable fun d : E × E →₀ ℕ ↦ MvPowerSeries.coeff d (Qabs ^ k) * r ^ d.degree := fun k ↦ by
      have hconv := convergesOnPolydisk_pow hQabs_conv_r k
      refine Summable.of_nonneg_of_le
        (fun d ↦ mul_nonneg (hQ_pow_le k d).2 (pow_nonneg hr0 _)) (fun d ↦ ?_)
        (hconv.2 r hr0 hrr₁)
      rw [abs_of_nonneg (hQ_pow_le k d).2]
    have hpow_tsum : ∀ k : ℕ,
        (∑' d : E × E →₀ ℕ, MvPowerSeries.coeff d (Qabs ^ k) * r ^ d.degree) = q ^ k := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero, pow_zero, tsum_eq_single 0]
        · simp
        · intro d hd; rw [MvPowerSeries.coeff_one, ite_eq_right hd, zero_mul]
      | succ k ih =>
        rw [pow_succ, pow_succ, ← ih]
        have hmul :
            (∑' d : E × E →₀ ℕ, MvPowerSeries.coeff d (Qabs ^ k) * r ^ d.degree) * q =
              ∑' d : E × E →₀ ℕ,
                ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal d,
                  (MvPowerSeries.coeff pq.1 (Qabs ^ k) * r ^ pq.1.degree) *
                    (|MvPowerSeries.coeff pq.2 Q| * r ^ pq.2.degree) := by
          refine (hpow_summable k).tsum_mul_tsum_eq_tsum_sum_antidiagonal hQ_conv_r ?_
          exact (hpow_summable k).mul_of_nonneg hQ_conv_r
            (fun d ↦ mul_nonneg (hQ_pow_le k d).2 (pow_nonneg hr0 _))
            (fun d ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _))
        rw [hmul]
        refine tsum_congr fun d ↦ ?_
        rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
        change (∑ pq ∈ Finset.antidiagonal d, _) = ∑ pq ∈ Finset.antidiagonal d, _
        refine Finset.sum_congr rfl fun pq hpq ↦ ?_
        rw [Finset.mem_antidiagonal] at hpq
        have hdeg : d.degree = pq.1.degree + pq.2.degree := by rw [← hpq, map_add]
        have hqabs : MvPowerSeries.coeff pq.2 Qabs = |MvPowerSeries.coeff pq.2 Q| := rfl
        rw [hqabs, hdeg, pow_add]; ring
    have hgeom_q : Summable fun k : ℕ ↦ q ^ k := summable_geometric_of_lt_one hq_nn hq_lt1
    have hsum_rows : ∀ (d : E × E →₀ ℕ),
        (∑ k ∈ Finset.range (d.degree + 1), MvPowerSeries.coeff d (Qabs ^ k) * r ^ d.degree) ≤
          ∑' k : ℕ, MvPowerSeries.coeff d (Qabs ^ k) * r ^ d.degree := by
      intro d
      have hsumm_d : Summable fun k : ℕ ↦ MvPowerSeries.coeff d (Qabs ^ k) * r ^ d.degree :=
        summable_of_ne_finset_zero (s := Finset.range (d.degree + 1)) fun k hk ↦ by
          rw [Finset.mem_range, not_lt] at hk
          rw [(hQ_pow_zero hk).2, zero_mul]
      exact hsumm_d.sum_le_tsum (Finset.range (d.degree + 1))
        fun k _ ↦ mul_nonneg (hQ_pow_le k d).2 (pow_nonneg hr0 _)
    have hswap : Summable fun d : E × E →₀ ℕ ↦
        ∑' k : ℕ, MvPowerSeries.coeff d (Qabs ^ k) * r ^ d.degree := by
      have hnorm : Summable fun p : ℕ × (E × E →₀ ℕ) ↦
          MvPowerSeries.coeff p.2 (Qabs ^ p.1) * r ^ p.2.degree :=
        (summable_prod_of_nonneg
          (fun p ↦ mul_nonneg (hQ_pow_le p.1 p.2).2 (pow_nonneg hr0 _))).mpr
          ⟨hpow_summable, by simpa [hpow_tsum] using hgeom_q⟩
      have hnorm' : Summable fun p : (E × E →₀ ℕ) × ℕ ↦
          MvPowerSeries.coeff p.1 (Qabs ^ p.2) * r ^ p.1.degree := hnorm.prod_symm
      exact ((summable_prod_of_nonneg
        (fun p ↦ mul_nonneg (hQ_pow_le p.2 p.1).2 (pow_nonneg hr0 _))).mp hnorm').2
    refine Summable.of_nonneg_of_le
      (fun d ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)) (fun d ↦ ?_)
      (hswap.mul_left |c₀⁻¹|)
    rw [hP_inv_eq]
    have hcoeff_bound : |MvPowerSeries.coeff d S_inv| ≤
        |c₀⁻¹| * ∑ k ∈ Finset.range (d.degree + 1), MvPowerSeries.coeff d (Qabs ^ k) := by
      change |c₀⁻¹ * ∑ k ∈ Finset.range (d.degree + 1), MvPowerSeries.coeff d (Q ^ k)| ≤ _
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum fun k _ ↦ (hQ_pow_le k d).1)
    calc |MvPowerSeries.coeff d S_inv| * r ^ d.degree
        ≤ (|c₀⁻¹| * ∑ k ∈ Finset.range (d.degree + 1), MvPowerSeries.coeff d (Qabs ^ k)) *
            r ^ d.degree :=
          mul_le_mul_of_nonneg_right hcoeff_bound (pow_nonneg hr0 _)
      _ = |c₀⁻¹| * ((∑ k ∈ Finset.range (d.degree + 1), MvPowerSeries.coeff d (Qabs ^ k)) *
            r ^ d.degree) := by ring
      _ = |c₀⁻¹| * ∑ k ∈ Finset.range (d.degree + 1),
            MvPowerSeries.coeff d (Qabs ^ k) * r ^ d.degree := by rw [Finset.sum_mul]
      _ ≤ |c₀⁻¹| * ∑' k : ℕ, MvPowerSeries.coeff d (Qabs ^ k) * r ^ d.degree :=
          mul_le_mul_of_nonneg_left (hsum_rows d) (abs_nonneg _)
  refine ⟨r₁, hr₁_pos, hr₁_lt_R.le, hPinv_conv, fun M hM ↦ ?_⟩
  have hprod_eval : evalMatrixMvPowerSeries P M * evalMatrixMvPowerSeries P⁻¹ M = 1 := by
    rw [← evalMatrixMvPowerSeries_mul (⟨hr₁_pos, fun s hs0 hsr₁ ↦
        hP.2 s hs0 (lt_trans hsr₁ hr₁_lt_R)⟩) hPinv_conv hM,
      MvPowerSeries.mul_inv_cancel _ hc0, evalMatrixMvPowerSeries_one]
  have hne : evalMatrixMvPowerSeries P M ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hprod_eval; exact zero_ne_one hprod_eval
  exact ⟨hne, eq_inv_of_mul_eq_one_right hprod_eval⟩

/-- Determinant of a matrix of convergent power series converges on the polydisk and evaluates
to the determinant of the evaluated matrix. -/
theorem convergesOnPolydisk_det_and_eval {σ E : Type*} [Fintype σ] [DecidableEq σ] [Fintype E]
    (A : Matrix σ σ (MvPowerSeries (E × E) ℝ)) {R : ℝ} (hR : 0 < R)
    (hA : ∀ u v : σ, ConvergesOnPolydisk (A u v) R) :
    ConvergesOnPolydisk A.det R ∧
      ∀ M, InPolydisk R M →
        evalMatrixMvPowerSeries A.det M =
          (Matrix.of fun u v : σ ↦ evalMatrixMvPowerSeries (A u v) M).det := by
  classical
  have hsum_conv : ∀ (s : Finset (Equiv.Perm σ)) (f : Equiv.Perm σ → MvPowerSeries (E × E) ℝ),
      (∀ π ∈ s, ConvergesOnPolydisk (f π) R) →
        ConvergesOnPolydisk (∑ π ∈ s, f π) R ∧
          ∀ M, InPolydisk R M →
            evalMatrixMvPowerSeries (∑ π ∈ s, f π) M =
              ∑ π ∈ s, evalMatrixMvPowerSeries (f π) M := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨?_, fun M _ ↦ ?_⟩
      · simpa using convergesOnPolydisk_C 0 hR
      · simp [evalMatrixMvPowerSeries_def]
    | insert a s ha ih =>
      obtain ⟨hconv_s, heval_s⟩ := ih (fun π hπ ↦ hf π (Finset.mem_insert_of_mem hπ))
      have ha_conv := hf a (Finset.mem_insert_self a s)
      refine ⟨by rw [Finset.sum_insert ha]; exact convergesOnPolydisk_add ha_conv hconv_s,
        fun M hM ↦ ?_⟩
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        evalMatrixMvPowerSeries_add ha_conv hconv_s hM, heval_s M hM]
  have hterm : ∀ π : Equiv.Perm σ,
      ConvergesOnPolydisk ((Equiv.Perm.sign π : ℤ) • ∏ u : σ, A (π u) u) R ∧
        ∀ M, InPolydisk R M →
          evalMatrixMvPowerSeries ((Equiv.Perm.sign π : ℤ) • ∏ u : σ, A (π u) u) M =
            (Equiv.Perm.sign π : ℤ) • ∏ u : σ, evalMatrixMvPowerSeries (A (π u) u) M := by
    intro π
    have hprod_conv := convergesOnPolydisk_finset_prod Finset.univ hR
      (fun u _ ↦ hA (π u) u)
    have hprod_eval : ∀ M, InPolydisk R M →
        evalMatrixMvPowerSeries (∏ u : σ, A (π u) u) M =
          ∏ u : σ, evalMatrixMvPowerSeries (A (π u) u) M :=
      fun M hM ↦ evalMatrixMvPowerSeries_finset_prod Finset.univ hR (fun u _ ↦ hA (π u) u) hM
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hsign | hsign
    · simp only [hsign, Units.val_one, one_zsmul]
      exact ⟨hprod_conv, hprod_eval⟩
    · simp only [hsign, Units.val_neg, Units.val_one, neg_one_zsmul]
      refine ⟨convergesOnPolydisk_neg hprod_conv, fun M hM ↦ ?_⟩
      have hneg : evalMatrixMvPowerSeries (-∏ u : σ, A (π u) u) M =
          -evalMatrixMvPowerSeries (∏ u : σ, A (π u) u) M := by
        simp only [evalMatrixMvPowerSeries_def, map_neg, neg_mul, tsum_neg]
      rw [hneg, hprod_eval M hM]
  rw [Matrix.det_apply]
  simp_rw [Units.smul_def]
  obtain ⟨hconv, heval⟩ := hsum_conv Finset.univ
    (fun π ↦ (Equiv.Perm.sign π : ℤ) • ∏ u : σ, A (π u) u)
    (fun π _ ↦ (hterm π).1)
  refine ⟨hconv, fun M hM ↦ ?_⟩
  rw [heval M hM, Matrix.det_apply]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Units.smul_def, (hterm π).2 M hM]
  rfl

/-- On a sufficiently small polydisk around $0$, `(1 - formalGamma φ).det` converges and evaluates
pointwise to `(1 - gammaMatrix Φ M).det` whenever `Φ` agrees entrywise with
`evalMatrixMvPowerSeries φ`. -/
theorem eval_formalGamma_det_eq {E : Type*} [Fintype E] [DecidableEq E]
    (φ : E × E → MvPowerSeries (E × E) ℝ)
    (Φ : Matrix E E ℝ → Matrix E E ℝ)
    {R : ℝ} (hR : 0 < R)
    (hφ_conv : ∀ p : E × E, ConvergesOnPolydisk (φ p) R)
    (hφ_eval : ∀ M, InPolydisk R M → ∀ i j : E,
      Φ M i j = evalMatrixMvPowerSeries (φ (i, j)) M)
    (hφ0 : ∀ p : E × E, MvPowerSeries.constantCoeff (φ p) ≠ 0) :
    ∃ r > 0, r ≤ R ∧ ConvergesOnPolydisk (1 - formalGamma φ).det r ∧
      ∀ M, InPolydisk r M →
        evalMatrixMvPowerSeries (1 - formalGamma φ).det M = (1 - gammaMatrix Φ M).det := by
  have hinv_all : ∀ p : E × E, ∃ rp > 0, rp ≤ R ∧ ConvergesOnPolydisk (invPhi φ p) rp ∧
      ∀ M, InPolydisk rp M →
        evalMatrixMvPowerSeries (φ p) M ≠ 0 ∧
          evalMatrixMvPowerSeries (invPhi φ p) M = (evalMatrixMvPowerSeries (φ p) M)⁻¹ := by
    intro p
    rw [invPhi_def]
    exact exists_convergesOnPolydisk_inv_and_eval (hφ_conv p) (hφ0 p)
  choose rp hrp_pos hrp_le hrp_conv hrp_eval using hinv_all
  let r : ℝ := if hne : (Finset.univ : Finset (E × E)).Nonempty then
      Finset.univ.inf' hne rp else R
  have hr_pos : 0 < r := by
    dsimp only [r]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun p _ ↦ hrp_pos p
    · exact hR
  have hr_le_R : r ≤ R := by
    dsimp only [r]; split_ifs with hne
    · obtain ⟨p₀, hp₀⟩ := hne
      exact le_trans (Finset.inf'_le rp hp₀) (hrp_le p₀)
    · exact le_rfl
  have hr_le_rp : ∀ p : E × E, r ≤ rp p := fun p ↦ by
    dsimp only [r]; split_ifs with hne
    · exact Finset.inf'_le rp (Finset.mem_univ p)
    · exact absurd ⟨p, Finset.mem_univ p⟩ hne
  have hmono : ∀ {P : MvPowerSeries (E × E) ℝ} {r' : ℝ}, r ≤ r' →
      ConvergesOnPolydisk P r' → ConvergesOnPolydisk P r :=
    fun hle hP ↦ ⟨hr_pos, fun s hs0 hsr ↦ hP.2 s hs0 (lt_of_lt_of_le hsr hle)⟩
  have hEntry : ∀ p q : E × E,
      ConvergesOnPolydisk ((1 - formalGamma φ) p q) r ∧
        ∀ M, InPolydisk r M →
          evalMatrixMvPowerSeries ((1 - formalGamma φ) p q) M =
            (1 - gammaMatrix Φ M) p q := by
    intro p q
    have hX := convergesOnPolydisk_X p hr_pos
    have hpd := hmono hr_le_R (convergesOnPolydisk_pderiv q (hφ_conv p))
    have hinv := hmono (hr_le_rp p) (hrp_conv p)
    have hgamma_conv : ConvergesOnPolydisk (formalGamma φ p q) r := by
      rw [formalGamma_apply]
      exact convergesOnPolydisk_mul (convergesOnPolydisk_mul hX hpd) hinv
    have hsub_entry : ∀ (A B : Matrix (E × E) (E × E) (MvPowerSeries (E × E) ℝ))
        (u v : E × E), (A - B) u v = A u v - B u v := fun _ _ _ _ ↦ rfl
    have h1_sub_conv : ConvergesOnPolydisk ((1 - formalGamma φ) p q) r := by
      rw [hsub_entry]
      by_cases hpq : p = q
      · subst hpq
        have h1_eq : (1 : Matrix (E × E) (E × E) (MvPowerSeries (E × E) ℝ)) p p = 1 :=
          Matrix.one_apply_eq p
        rw [h1_eq]
        exact convergesOnPolydisk_add (convergesOnPolydisk_C 1 hr_pos)
          (convergesOnPolydisk_neg hgamma_conv)
      · have h1_ne : (1 : Matrix (E × E) (E × E) (MvPowerSeries (E × E) ℝ)) p q = 0 :=
          Matrix.one_apply_ne hpq
        rw [h1_ne, zero_sub]
        exact convergesOnPolydisk_neg hgamma_conv
    refine ⟨h1_sub_conv, fun M hM ↦ ?_⟩
    have hM_R : InPolydisk R M := fun i j ↦ lt_of_lt_of_le (hM i j) hr_le_R
    have hM_rp : InPolydisk (rp p) M := fun i j ↦ lt_of_lt_of_le (hM i j) (hr_le_rp p)
    have heval_gamma : evalMatrixMvPowerSeries (formalGamma φ p q) M = gammaMatrix Φ M p q := by
      rw [formalGamma_apply, evalMatrixMvPowerSeries_mul (convergesOnPolydisk_mul hX hpd) hinv hM,
        evalMatrixMvPowerSeries_mul hX hpd hM, evalMatrixMvPowerSeries_X,
        (hrp_eval p M hM_rp).2]
      have hderiv_line : HasDerivAt
          (fun t : ℝ ↦ Φ (M + t • Matrix.single q.1 q.2 1) p.1 p.2)
          (evalMatrixMvPowerSeries (MvPowerSeries.pderiv q (φ p)) M) 0 := by
        have hev_line : Filter.EventuallyEq (nhds (0 : ℝ))
            (fun t : ℝ ↦ evalMatrixMvPowerSeries (φ p) (M + t • Matrix.single q.1 q.2 1))
            (fun t : ℝ ↦ Φ (M + t • Matrix.single q.1 q.2 1) p.1 p.2) := by
          have ht : Continuous (fun t : ℝ ↦ M + t • Matrix.single q.1 q.2 (1 : ℝ)) :=
            continuous_const.add (continuous_id.smul continuous_const)
          have hmem : {X : Matrix E E ℝ | InPolydisk R X} ∈ nhds M :=
            (inPolydisk_isOpen R).mem_nhds hM_R
          have ht0 := ht.tendsto 0
          simp only [zero_smul, add_zero] at ht0
          filter_upwards [ht0 hmem] with t ht_in
          exact (hφ_eval _ ht_in p.1 p.2).symm
        exact (hasDerivAt_evalMatrixMvPowerSeries_line
          (hφ_conv p) q.1 q.2 hM_R).congr_of_eventuallyEq hev_line.symm
      have hΦ_ne : Φ M p.1 p.2 ≠ 0 := by
        rw [hφ_eval M hM_R p.1 p.2]
        exact (hrp_eval p M hM_rp).1
      rw [gammaMatrix_apply_of_hasDerivAt hderiv_line hΦ_ne, hφ_eval M hM_R p.1 p.2]
    have hsub_real : (1 - gammaMatrix Φ M) p q =
        (1 : Matrix (E × E) (E × E) ℝ) p q - gammaMatrix Φ M p q := rfl
    rw [hsub_entry, hsub_real]
    by_cases hpq : p = q
    · subst hpq
      have h1_ps : (1 : Matrix (E × E) (E × E) (MvPowerSeries (E × E) ℝ)) p p = 1 :=
        Matrix.one_apply_eq p
      have h1_re : (1 : Matrix (E × E) (E × E) ℝ) p p = 1 := Matrix.one_apply_eq p
      have h1_conv : ConvergesOnPolydisk (1 : MvPowerSeries (E × E) ℝ) r :=
        convergesOnPolydisk_C 1 hr_pos
      rw [h1_ps, h1_re, evalMatrixMvPowerSeries_sub h1_conv hgamma_conv hM,
        evalMatrixMvPowerSeries_one, heval_gamma]
    · have h1_ps : (1 : Matrix (E × E) (E × E) (MvPowerSeries (E × E) ℝ)) p q = 0 :=
        Matrix.one_apply_ne hpq
      have h1_re : (1 : Matrix (E × E) (E × E) ℝ) p q = 0 := Matrix.one_apply_ne hpq
      rw [h1_ps, h1_re, zero_sub, zero_sub]
      have hneg : evalMatrixMvPowerSeries (-formalGamma φ p q) M =
          -evalMatrixMvPowerSeries (formalGamma φ p q) M := by
        simp only [evalMatrixMvPowerSeries_def, map_neg, neg_mul, tsum_neg]
      rw [hneg, heval_gamma]
  obtain ⟨hdet_conv, hdet_eval⟩ := convergesOnPolydisk_det_and_eval (1 - formalGamma φ) hr_pos
    (fun p q ↦ (hEntry p q).1)
  refine ⟨r, hr_pos, hr_le_R, hdet_conv, fun M hM ↦ ?_⟩
  rw [hdet_eval M hM]
  congr 1; ext p q; exact (hEntry p q).2 M hM

end ConvergentBridge

end Papers.arxiv_2507_16448
