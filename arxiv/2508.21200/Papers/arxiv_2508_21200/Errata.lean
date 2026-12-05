module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davoud Mirzaei, Behnam Hashemi, and Vahid
   Azimi-Mousolou, "LREI: A fast numerical solver for quantum Landau–Lifshitz equations",
   arXiv:2508.21200 (v1), https://arxiv.org/abs/2508.21200v1 (DOI: 10.1137/25m1792852). Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Adams
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2508_21200.ContinuousDynamics
public import Papers.arxiv_2508_21200.Defs

/-!
# Pure-State Closed-Form Solutions and Two-Step Adams–Bashforth Discrepancies

Formal counterexamples, sharp repaired statements, and valid special cases for the two statement
discrepancies in Mirzaei, Hashemi, and Azimi-Mousolou, *LREI: A fast numerical solver for quantum
Landau–Lifshitz equations* (`arXiv:2508.21200v1`).

## Main declarations (in `namespace Papers.arxiv_2508_21200`)

- `qLLEffHamiltonian`, `qLLPropagator`,
  `conjTranspose_qLLEffHamiltonian_of_isHermitian`, `conjTranspose_qLLPropagator`,
  `hasDerivAt_qLLPropagator`: effective non-Hermitian Hamiltonian
  $\tilde{H} = (1 - \mathrm{i}\kappa)H$ and propagator
  $U(t) = \exp(-\frac{\mathrm{i}}{\hslash}\tilde{H}t)$, together with adjoint and derivative laws.
- `pureStateExactQLLLiteralNum`, `pureStateExactQLLLiteral`,
  `trace_pureStateExactQLLLiteralNum`,
  `not_isQLLSolution_pureStateExactQLLLiteral_fin_two`: literal formula from equation
  `\eqref{eq:exact_q-LL}` (missing the Hermitian adjoint on the right factor), its constant-trace
  similarity collapse, and a single-qubit counterexample satisfying all original hypotheses while
  failing `IsQLLSolution`.
- `pureStateExactQLLNum`, `pureStateExactQLL`,
  `trace_im_pureStateExactQLLNum_eq_zero`, `trace_re_pureStateExactQLLNum_pos`,
  `trace_pureStateExactQLLNum_ne_zero`, `isPureDensityMatrix_pureStateExactQLL`,
  `isQLLSolution_pureStateExactQLL`, `isQLLSolution_iff_eq_pureStateExactQLL`,
  `pureStateExactQLLLiteral_zero_kappa_eq`,
  `isQLLSolution_pureStateExactQLLLiteral_zero_kappa`,
  `isQLLSolution_pureStateExactQLLLiteral_iff_commute`,
  `isQLLGSolution_pureStateExactQLL_rescaled`: repaired pure-state closed-form trajectory,
  strict trace positivity guarding division, pure-state invariance, global q-LL existence and
  uniqueness, agreement with the literal formula at $\kappa = 0$, commutator characterization at
  $\kappa \ne 0$, and rescaled pure-state q-LLG solution for $t \mapsto t / (1 + \kappa^2)$.
- `ab2ErroneousWeights`, `not_isConsistent_adamsBashforth_ab2ErroneousWeights`,
  `not_isConsistentOfOrder_one_adamsBashforth_ab2ErroneousWeights`,
  `not_isConsistentOfOrder_two_adamsBashforth_ab2ErroneousWeights`,
  `tendsto_ab2ErroneousWeights_qLL_step_error`,
  `ab2ErroneousWeights_qLL_counterexample_fin_two`: literal $2$-step Adams–Bashforth weights
  $(b_1, b_2) = (\frac{3}{2}, -\frac{3}{2})$, inconsistency proofs, and domain-authentic pure-state
  q-LL step-error divergence $h^{-1}(\rho_{2,\mathrm{err}}(h) - \rho(2h)) \to
  -\mathrm{qLLRHS}(1, \frac{1}{2}, H, \rho_0) \ne 0$.
- `ab2RepairedWeights`, `adamsBashforth_ab2RepairedWeights_eq_ab2`,
  `isConsistentOfOrder_two_adamsBashforth_iff_eq_ab2RepairedWeights`,
  `errorConstant_three_adamsBashforth_ab2RepairedWeights`,
  `tendsto_ab2RepairedWeights_qLL_step_error_zero`,
  `ab2RepairedWeights_global_error_bound`,
  `ab2RepairedWeights_matrix_global_error_bound`: repaired $2$-step Adams–Bashforth weights
  $(b_1, b_2) = (\frac{3}{2}, -\frac{1}{2})$, unique order-$2$ consistency characterization, exact
  leading error constant $\frac{5}{12}$, vanishing $h^{-1}$-scaled one-step q-LL error, and global
  $\mathcal{O}(h^2)$ convergence bounds.

## Source correspondence

- `main_doc.tex`: Section 1 (`\label{eq:exact_q-LL}`, lines
  179–185) and Section 3.8 (`\label{sect:ab}`, lines 553–559).

## Formalization notes

See `Papers/arxiv_2508_21200/README.md` (under `## Formalization Notes`) for full documentation
of both statement discrepancies:

1. **Missing adjoint in pure-state closed-form q-LL formula**
   (`main_doc.tex`, Section 1, lines
   180–185): Equation `\eqref{eq:exact_q-LL}` writes
   the right exponential factor as $\exp(\frac{\mathrm{i}}{\hslash}\tilde{H}t)$ instead of
   $(\exp(-\frac{\mathrm{i}}{\hslash}\tilde{H}t))^{\mathrm{H}} =
   \exp(\frac{\mathrm{i}}{\hslash}\tilde{H}^{\mathrm{H}}t)$ with
   $\tilde{H} = (1 - \mathrm{i}\kappa)H$. Because $\exp(-\frac{\mathrm{i}}{\hslash}\tilde{H}t)$ and
   $\exp(\frac{\mathrm{i}}{\hslash}\tilde{H}t)$ are matrix inverses, the literal numerator has
   constant trace $\mathrm{Tr}(\rho_0)$ and evolves by similarity with non-Hermitian generator
   $\frac{\mathrm{i} + \kappa}{\hslash}H$, failing `IsQLLSolution` whenever $\kappa \ne 0$
   and $[\rho_0, H] \ne 0$ (`not_isQLLSolution_pureStateExactQLLLiteral_fin_two`, and sharply
   characterized for $\kappa \ne 0$ by $[\rho_0, H] = 0$ in
   `isQLLSolution_pureStateExactQLLLiteral_iff_commute`). Replacing
   the right factor with $(\exp(-\frac{\mathrm{i}}{\hslash}\tilde{H}t))^{\mathrm{H}}$ yields the
   unique global pure-state q-LL solution (`isQLLSolution_pureStateExactQLL`,
   `isQLLSolution_iff_eq_pureStateExactQLL`), agrees with the literal formula when
   $\kappa = 0$ (`pureStateExactQLLLiteral_zero_kappa_eq`), and produces the exact rescaled
   pure-state q-LLG trajectory (`isQLLGSolution_pureStateExactQLL_rescaled`).
2. **Second coefficient in $2$-step Adams–Bashforth**
   (`main_doc.tex`, Section 3.8, line 557):
   Section 3.8 prints the $2$-step Adams–Bashforth
   weights as $b_1 = \frac{3}{2}$, $b_2 = -\frac{3}{2}$ alongside accuracy $\mathcal{O}(h^m)$.
   Since $\frac{3}{2} + (-\frac{3}{2}) = 0 \ne 1$, these weights fail consistency of every positive
   order (`not_isConsistent_adamsBashforth_ab2ErroneousWeights`,
   `not_isConsistentOfOrder_two_adamsBashforth_ab2ErroneousWeights`) and incur a nonvanishing
   $\mathcal{O}(h)$ one-step discrepancy on exact pure-state q-LL trajectories
   (`ab2ErroneousWeights_qLL_counterexample_fin_two`). Setting $b_2 = -\frac{1}{2}$
   uniquely characterizes order-$2$ explicit $2$-step Adams–Bashforth consistency
   (`isConsistentOfOrder_two_adamsBashforth_iff_eq_ab2RepairedWeights`) with third-order
   error constant $\frac{5}{12}$ and unconditional global $\mathcal{O}(h^2)$ convergence
   (`ab2RepairedWeights_global_error_bound`,
   `ab2RepairedWeights_matrix_global_error_bound`).
-/

public section

namespace Papers.arxiv_2508_21200

open Filter Matrix
open scoped Matrix Topology Matrix.Norms.Frobenius

section MatrixCalculusHelpers
private lemma tendsto_finset_sum_local {α β ι : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private noncomputable def errEntryCLM {m n : Type*} (i : m) (j : n) : Matrix m n ℂ →L[ℝ] ℂ :=
  { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_apply_apply i j }
private noncomputable def errSingleCLM {m n : Type*} [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) : ℂ →L[ℝ] Matrix m n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.single i j
      map_add' := fun x y ↦ by ext a b; by_cases h : i = a ∧ j = b <;> simp [Matrix.single, h]
      map_smul' := fun r x ↦ by ext a b; by_cases h : i = a ∧ j = b <;> simp [Matrix.single, h] }
private noncomputable def frobEntryCLM {m n : Type*} [Fintype m] [Fintype n]
    (i : m) (j : n) : Matrix m n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private lemma matrix_eq_sum_errSingleCLM {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    A = ∑ i : m, ∑ j : n, errSingleCLM i j (A i j) := by
  ext a b; simp only [Matrix.sum_apply, errSingleCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.single]
  rw [Finset.sum_eq_single a]
  · exact ((Finset.sum_eq_single b (fun j _ hjb ↦ by simp [hjb])
      (fun hb ↦ absurd (Finset.mem_univ b) hb)).trans (by simp)).symm
  · intro i _ hia; exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha
private lemma hasDerivAt_matrix_entrywise_iff {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℂ} {f' : Matrix m n ℂ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun s ↦ f s i j) (f' i j) t := by
  classical
  cases nonempty_fintype m; cases nonempty_fintype n
  refine ⟨fun hf i j ↦ (errEntryCLM i j).hasFDerivAt.comp_hasDerivAt t hf, fun h ↦ ?_⟩
  rw [show f = fun s ↦ ∑ i : m, ∑ j : n, errSingleCLM i j (f s i j) from
    funext fun s ↦ matrix_eq_sum_errSingleCLM (f s), matrix_eq_sum_errSingleCLM f']
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
    (errSingleCLM i j).hasFDerivAt.comp_hasDerivAt t (h i j)
private lemma hasDerivAt_matrix_mul {n : Type*} [Fintype n]
    {A B : ℝ → Matrix n n ℂ} {A' B' : Matrix n n ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  rw [hasDerivAt_matrix_entrywise_iff] at hA hB ⊢; intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦ (hA i k).mul (hB k j)
private lemma hasDerivAt_matrix_conjTranspose {n : Type*} [Finite n]
    {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ (A s)ᴴ) (A'ᴴ) t := by
  rw [hasDerivAt_matrix_entrywise_iff] at hA ⊢
  exact fun i j ↦ Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hA j i)
private lemma hasDerivAt_matrix_trace {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ (A s).trace) A'.trace t := by
  rw [hasDerivAt_matrix_entrywise_iff] at hA
  simpa only [Matrix.trace, Matrix.diag_apply] using HasDerivAt.fun_sum fun i _ ↦ hA i i
private lemma hasDerivAt_matrix_smul {n : Type*} [Finite n]
    {c : ℝ → ℂ} {c' : ℂ} {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ} {t : ℝ}
    (hc : HasDerivAt c c' t) (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ c s • A s) (c t • A' + c' • A t) t := by
  rw [hasDerivAt_matrix_entrywise_iff] at hA ⊢; intro i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (hc.mul (hA i j)).congr_deriv (by ring)
private lemma tendsto_matrix_iff {α m n : Type*} [Finite m] [Finite n]
    {F : α → Matrix m n ℂ} {l : Filter α} {M : Matrix m n ℂ} :
    Tendsto F l (𝓝 M) ↔ ∀ i j, Tendsto (fun a ↦ F a i j) l (𝓝 (M i j)) := by
  classical
  cases nonempty_fintype m; cases nonempty_fintype n
  refine ⟨fun h i j ↦ ((errEntryCLM i j).continuous.tendsto M).comp h, fun h ↦ ?_⟩
  rw [show F = fun a ↦ ∑ i : m, ∑ j : n, errSingleCLM i j (F a i j) from
    funext fun a ↦ matrix_eq_sum_errSingleCLM (F a), matrix_eq_sum_errSingleCLM M]
  exact tendsto_finset_sum_local Finset.univ fun i _ ↦
    tendsto_finset_sum_local Finset.univ fun j _ ↦
      ((errSingleCLM i j).continuous.tendsto (M i j)).comp (h i j)
end MatrixCalculusHelpers

/-! ### 1. Effective Non-Hermitian Hamiltonian and Matrix-Exponential Propagator -/

section EffectiveHamiltonianAndPropagator
/-- Effective non-Hermitian Hamiltonian $\tilde{H} = (1 - \mathrm{i}\kappa)H$ governing pure-state
quantum Landau–Lifshitz propagation. -/
noncomputable def qLLEffHamiltonian {n : Type*} (kappa : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 - Complex.I * (kappa : ℂ)) • H
/-- Definitional formula for `qLLEffHamiltonian`. -/
lemma qLLEffHamiltonian_def {n : Type*} (kappa : ℝ) (H : Matrix n n ℂ) :
    qLLEffHamiltonian kappa H = (1 - Complex.I * (kappa : ℂ)) • H := by rfl
@[simp, grind =]
lemma qLLEffHamiltonian_apply {n : Type*} (kappa : ℝ) (H : Matrix n n ℂ) (i j : n) :
    qLLEffHamiltonian kappa H i j = (1 - Complex.I * (kappa : ℂ)) * H i j := by rfl
@[simp]
lemma qLLEffHamiltonian_zero_kappa {n : Type*} (H : Matrix n n ℂ) :
    qLLEffHamiltonian 0 H = H := by simp [qLLEffHamiltonian_def]
@[simp]
lemma qLLEffHamiltonian_zero_right {n : Type*} (kappa : ℝ) :
    qLLEffHamiltonian kappa (0 : Matrix n n ℂ) = 0 := by simp [qLLEffHamiltonian_def]
/-- Conjugate transpose of the effective non-Hermitian Hamiltonian:
$(\tilde{H})^{\mathrm{H}} = (1 + \mathrm{i}\kappa)H^{\mathrm{H}}$. -/
theorem conjTranspose_qLLEffHamiltonian {n : Type*} (kappa : ℝ) (H : Matrix n n ℂ) :
    (qLLEffHamiltonian kappa H)ᴴ = (1 + Complex.I * (kappa : ℂ)) • Hᴴ := by
  rw [qLLEffHamiltonian_def, conjTranspose_smul]; congr 1; simp [sub_eq_add_neg, mul_comm]
/-- When $H$ is Hermitian, the adjoint of $\tilde{H} = (1 - \mathrm{i}\kappa)H$ equals
$(1 + \mathrm{i}\kappa)H$. -/
theorem conjTranspose_qLLEffHamiltonian_of_isHermitian {n : Type*} {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (kappa : ℝ) :
    (qLLEffHamiltonian kappa H)ᴴ = (1 + Complex.I * (kappa : ℂ)) • H := by
  rw [conjTranspose_qLLEffHamiltonian, hH.eq]
section Propagator
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Non-unitary matrix-exponential propagator
$U(t) = \exp(-\frac{\mathrm{i}}{\hslash}\tilde{H}t)$ for pure-state quantum Landau–Lifshitz
evolution. -/
noncomputable def qLLPropagator (hbar kappa : ℝ) (H : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((-(Complex.I / (hbar : ℂ)) * (t : ℂ)) • qLLEffHamiltonian kappa H)
/-- Definitional formula for `qLLPropagator`. -/
lemma qLLPropagator_def (hbar kappa : ℝ) (H : Matrix n n ℂ) (t : ℝ) :
    qLLPropagator hbar kappa H t =
      NormedSpace.exp ((-(Complex.I / (hbar : ℂ)) * (t : ℂ)) • qLLEffHamiltonian kappa H) := by rfl
@[simp, grind =]
lemma qLLPropagator_apply (hbar kappa : ℝ) (H : Matrix n n ℂ) (t : ℝ) (i j : n) :
    qLLPropagator hbar kappa H t i j =
      NormedSpace.exp
        ((-(Complex.I / (hbar : ℂ)) * (t : ℂ)) • qLLEffHamiltonian kappa H) i j := by rfl

/-- At initial time $t = 0$, the propagator `qLLPropagator` equals the identity matrix. -/
theorem qLLPropagator_zero (hbar kappa : ℝ) (H : Matrix n n ℂ) :
    qLLPropagator hbar kappa H 0 = 1 := by
  rw [qLLPropagator_def]; simp only [Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero]
/-- Conjugate transpose of `qLLPropagator`:
$(\exp(-\frac{\mathrm{i}}{\hslash}\tilde{H}t))^{\mathrm{H}} =
\exp(\frac{\mathrm{i}}{\hslash}\tilde{H}^{\mathrm{H}}t)$. -/
theorem conjTranspose_qLLPropagator (hbar kappa : ℝ) (H : Matrix n n ℂ) (t : ℝ) :
    (qLLPropagator hbar kappa H t)ᴴ =
      NormedSpace.exp (((Complex.I / (hbar : ℂ)) * (t : ℂ)) • (qLLEffHamiltonian kappa H)ᴴ) := by
  rw [qLLPropagator_def, ← Matrix.exp_conjTranspose, conjTranspose_smul]; congr 2
  simp only [star_mul', star_neg, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring
/-- For Hermitian $H$, the adjoint propagator equals
$\exp(\frac{\mathrm{i}}{\hslash}t(1 + \mathrm{i}\kappa)H)$. -/
theorem conjTranspose_qLLPropagator_of_isHermitian {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hbar kappa : ℝ) (t : ℝ) :
    (qLLPropagator hbar kappa H t)ᴴ =
      NormedSpace.exp
        (((Complex.I / (hbar : ℂ)) * (t : ℂ)) • ((1 + Complex.I * (kappa : ℂ)) • H)) := by
  rw [conjTranspose_qLLPropagator, conjTranspose_qLLEffHamiltonian_of_isHermitian hH]
/-- Right matrix-exponential inverse identity $U(t) \exp(\frac{\mathrm{i}}{\hslash}\tilde{H}t) = I$.
-/
theorem qLLPropagator_mul_exp_pos (hbar kappa : ℝ) (H : Matrix n n ℂ) (t : ℝ) :
    qLLPropagator hbar kappa H t *
        NormedSpace.exp (((Complex.I / (hbar : ℂ)) * (t : ℂ)) • qLLEffHamiltonian kappa H) = 1 := by
  let A : Matrix n n ℂ := ((Complex.I / (hbar : ℂ)) * (t : ℂ)) • qLLEffHamiltonian kappa H
  have hneg : (-(Complex.I / (hbar : ℂ)) * (t : ℂ)) • qLLEffHamiltonian kappa H = -A := by
    simp only [A, neg_mul, neg_smul]
  rw [qLLPropagator_def, hneg, ← Matrix.exp_add_of_commute (-A) A (Commute.refl A).neg_left,
    neg_add_cancel, NormedSpace.exp_zero]
/-- Left matrix-exponential inverse identity $\exp(\frac{\mathrm{i}}{\hslash}\tilde{H}t) U(t) = I$.
-/
theorem exp_pos_mul_qLLPropagator (hbar kappa : ℝ) (H : Matrix n n ℂ) (t : ℝ) :
    NormedSpace.exp (((Complex.I / (hbar : ℂ)) * (t : ℂ)) • qLLEffHamiltonian kappa H) *
        qLLPropagator hbar kappa H t = 1 := by
  let A : Matrix n n ℂ := ((Complex.I / (hbar : ℂ)) * (t : ℂ)) • qLLEffHamiltonian kappa H
  have hneg : (-(Complex.I / (hbar : ℂ)) * (t : ℂ)) • qLLEffHamiltonian kappa H = -A := by
    simp only [A, neg_mul, neg_smul]
  rw [qLLPropagator_def, hneg, ← Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right,
    add_neg_cancel, NormedSpace.exp_zero]
/-- For every $t \in \mathbb{R}$, `qLLPropagator hbar kappa H t` is an invertible matrix. -/
theorem isUnit_qLLPropagator (hbar kappa : ℝ) (H : Matrix n n ℂ) (t : ℝ) :
    IsUnit (qLLPropagator hbar kappa H t) := by rw [qLLPropagator_def]; exact Matrix.isUnit_exp _

private lemma hasDerivAt_exp_complex_mul_real_smul (c : ℂ) (M : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((c * (s : ℂ)) • M))
      (NormedSpace.exp ((c * (t : ℂ)) • M) * (c • M)) t := by
  rw [hasDerivAt_matrix_entrywise_iff]; intro i j
  have hentry :=
    (frobEntryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (c • M) t)
  refine (hentry.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · symm; refine congr_arg (fun A : Matrix n n ℂ ↦ NormedSpace.exp A i j) ?_; ext a b
    change s • (c * M a b) = (c * (s : ℂ)) * M a b; rw [Complex.real_smul]; ring
  · refine congr_arg (fun A : Matrix n n ℂ ↦ (NormedSpace.exp A * (c • M)) i j) ?_; ext a b
    change t • (c * M a b) = (c * (t : ℂ)) * M a b; rw [Complex.real_smul]; ring

private lemma hasDerivAt_exp_complex_mul_real_smul' (c : ℂ) (M : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((c * (s : ℂ)) • M))
      ((c • M) * NormedSpace.exp ((c * (t : ℂ)) • M)) t :=
  (hasDerivAt_exp_complex_mul_real_smul c M t).congr_deriv
    ((((Commute.refl M).smul_left c).smul_right (c * (t : ℂ))).exp_right.eq.symm)

/-- Time derivative of `qLLPropagator`:
$\frac{d}{dt}U(t) = (-\frac{\mathrm{i}}{\hslash}\tilde{H}) U(t)$. -/
theorem hasDerivAt_qLLPropagator (hbar kappa : ℝ) (H : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (qLLPropagator hbar kappa H)
      ((-(Complex.I / (hbar : ℂ)) • qLLEffHamiltonian kappa H) *
        qLLPropagator hbar kappa H t) t := by
  rw [show qLLPropagator hbar kappa H =
      fun s : ℝ ↦ NormedSpace.exp ((-(Complex.I / (hbar : ℂ)) * (s : ℂ)) •
        qLLEffHamiltonian kappa H) from funext fun s ↦ qLLPropagator_def hbar kappa H s]
  exact hasDerivAt_exp_complex_mul_real_smul' (-(Complex.I / (hbar : ℂ)))
    (qLLEffHamiltonian kappa H) t
end Propagator
end EffectiveHamiltonianAndPropagator

/-! ### 2. Literal Pure-State Formula and Compiling Counterexample -/

section LiteralFormulaAndCounterexample

section GeneralLiteral

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Unnormalized literal numerator
$\exp(-\frac{\mathrm{i}}{\hslash}\tilde{H}t)\,\rho_0\,\exp(\frac{\mathrm{i}}{\hslash}\tilde{H}t)$
formed without taking the Hermitian adjoint of the right exponential factor. -/
noncomputable def pureStateExactQLLLiteralNum (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ) (t : ℝ) :
    Matrix n n ℂ :=
  qLLPropagator hbar kappa H t * ρ₀ *
    NormedSpace.exp (((Complex.I / (hbar : ℂ)) * (t : ℂ)) • qLLEffHamiltonian kappa H)
/-- Definitional formula for `pureStateExactQLLLiteralNum`. -/
lemma pureStateExactQLLLiteralNum_def (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ) (t : ℝ) :
    pureStateExactQLLLiteralNum hbar kappa H ρ₀ t =
      qLLPropagator hbar kappa H t * ρ₀ *
        NormedSpace.exp (((Complex.I / (hbar : ℂ)) * (t : ℂ)) • qLLEffHamiltonian kappa H) := by rfl
@[simp, grind =]
lemma pureStateExactQLLLiteralNum_apply (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ) (t : ℝ) (i j : n) :
    pureStateExactQLLLiteralNum hbar kappa H ρ₀ t i j =
      (qLLPropagator hbar kappa H t * ρ₀ *
        NormedSpace.exp
          (((Complex.I / (hbar : ℂ)) * (t : ℂ)) • qLLEffHamiltonian kappa H)) i j := by rfl

/-- At $t = 0$, the literal numerator `pureStateExactQLLLiteralNum` equals $\rho_0$. -/
theorem pureStateExactQLLLiteralNum_zero (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ) :
    pureStateExactQLLLiteralNum hbar kappa H ρ₀ 0 = ρ₀ := by
  rw [pureStateExactQLLLiteralNum_def, qLLPropagator_zero, Matrix.one_mul]
  simp only [Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero, Matrix.mul_one]
/-- Because $\exp(-\frac{\mathrm{i}}{\hslash}\tilde{H}t)$ and
$\exp(\frac{\mathrm{i}}{\hslash}\tilde{H}t)$ are mutual inverses, the literal numerator is a
similarity transform of $\rho_0$ and preserves $\mathrm{Tr}(\rho_0)$ for all $t \in \mathbb{R}$. -/
@[simp]
theorem trace_pureStateExactQLLLiteralNum (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ) (t : ℝ) :
    (pureStateExactQLLLiteralNum hbar kappa H ρ₀ t).trace = ρ₀.trace := by
  rw [pureStateExactQLLLiteralNum_def, Matrix.trace_mul_cycle,
    exp_pos_mul_qLLPropagator hbar kappa H t, Matrix.one_mul]

/-- Literal trace-normalized trajectory formed from `pureStateExactQLLLiteralNum` (omitting the
Hermitian adjoint on the right exponential factor). -/
noncomputable def pureStateExactQLLLiteral (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ) (t : ℝ) :
    Matrix n n ℂ :=
  (pureStateExactQLLLiteralNum hbar kappa H ρ₀ t).trace⁻¹ •
    pureStateExactQLLLiteralNum hbar kappa H ρ₀ t
/-- Definitional formula for `pureStateExactQLLLiteral`. -/
lemma pureStateExactQLLLiteral_def (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ) (t : ℝ) :
    pureStateExactQLLLiteral hbar kappa H ρ₀ t =
      (pureStateExactQLLLiteralNum hbar kappa H ρ₀ t).trace⁻¹ •
        pureStateExactQLLLiteralNum hbar kappa H ρ₀ t := by rfl
@[simp, grind =]
lemma pureStateExactQLLLiteral_apply (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ) (t : ℝ) (i j : n) :
    pureStateExactQLLLiteral hbar kappa H ρ₀ t i j =
      (pureStateExactQLLLiteralNum hbar kappa H ρ₀ t).trace⁻¹ *
        pureStateExactQLLLiteralNum hbar kappa H ρ₀ t i j := by rfl
/-- Whenever $\mathrm{Tr}(\rho_0) = 1$, the trace denominator in `pureStateExactQLLLiteral` is
identically $1$, so `pureStateExactQLLLiteral` collapses to `pureStateExactQLLLiteralNum`. -/
theorem pureStateExactQLLLiteral_eq_num_of_trace_eq_one (hbar kappa : ℝ) (H : Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.trace = 1) (t : ℝ) :
    pureStateExactQLLLiteral hbar kappa H ρ₀ t = pureStateExactQLLLiteralNum hbar kappa H ρ₀ t := by
  rw [pureStateExactQLLLiteral_def, trace_pureStateExactQLLLiteralNum, hρ₀, inv_one, one_smul]
/-- Time derivative of `pureStateExactQLLLiteralNum`: evolving by similarity conjugation, it
satisfies the linear commutator ODE $\dot{N}_{\mathrm{lit}}(t) =
[N_{\mathrm{lit}}(t), \frac{\mathrm{i}}{\hslash}\tilde{H}]$. -/
theorem hasDerivAt_pureStateExactQLLLiteralNum (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (pureStateExactQLLLiteralNum hbar kappa H ρ₀)
      ⁅pureStateExactQLLLiteralNum hbar kappa H ρ₀ t,
        (Complex.I / (hbar : ℂ)) • qLLEffHamiltonian kappa H⁆ t := by
  have hleft : HasDerivAt (fun s ↦ qLLPropagator hbar kappa H s * ρ₀)
      (((-(Complex.I / (hbar : ℂ)) • qLLEffHamiltonian kappa H) *
        qLLPropagator hbar kappa H t) * ρ₀) t :=
    (hasDerivAt_matrix_mul (hasDerivAt_qLLPropagator hbar kappa H t)
      (hasDerivAt_const t ρ₀)).congr_deriv (by rw [Matrix.mul_zero, add_zero])
  have hright :=
    hasDerivAt_exp_complex_mul_real_smul (Complex.I / (hbar : ℂ)) (qLLEffHamiltonian kappa H) t
  have hprod := hasDerivAt_matrix_mul hleft hright
  rw [show (fun s ↦ (qLLPropagator hbar kappa H s * ρ₀) *
      NormedSpace.exp (((Complex.I / (hbar : ℂ)) * (s : ℂ)) • qLLEffHamiltonian kappa H)) =
      pureStateExactQLLLiteralNum hbar kappa H ρ₀ from
    funext fun s ↦ (pureStateExactQLLLiteralNum_def hbar kappa H ρ₀ s).symm] at hprod
  refine hprod.congr_deriv ?_
  rw [pureStateExactQLLLiteralNum_def, Ring.lie_def]
  simp only [Matrix.mul_assoc, neg_smul, Matrix.neg_mul]; abel
end GeneralLiteral

private lemma isHermitian_pauliX_fin_two :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else 1).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma lie_single_zero_pauliX_zero_one :
    ⁅pureStateDensity (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)),
      Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else 1⁆ 0 1 = 1 := by
  simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two]
private lemma qLLRHS_pauliX_single_zero_apply_zero_one (kappa : ℝ) :
    qLLRHS 1 kappa (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else 1)
      (pureStateDensity (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))) 0 1 =
        Complex.I - (kappa : ℂ) := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then (0 : ℂ) else 1
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := pureStateDensity (EuclideanSpace.single (0 : Fin 2) 1)
  have h1 : ⁅ρ₀, H⁆ 0 1 = 1 := lie_single_zero_pauliX_zero_one
  have h2 : ⁅ρ₀, ⁅ρ₀, H⁆⁆ 0 1 = 1 := by
    simp [ρ₀, H, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two]
  rw [qLLRHS_apply]
  change (Complex.I / ((1 : ℝ) : ℂ)) * ⁅ρ₀, H⁆ 0 1 -
      ((kappa : ℂ) / ((1 : ℝ) : ℂ)) * ⁅ρ₀, ⁅ρ₀, H⁆⁆ 0 1 = Complex.I - (kappa : ℂ)
  rw [h1, h2]; simp

/-- Counterexample to `pureStateExactQLLLiteral` on `Matrix (Fin 2) (Fin 2) ℂ`: for $\hslash = 1$,
$\kappa = 1$, $H = \sigma_x$ (Hermitian), and $\rho_0 = |0\rangle\langle 0|$ (a pure density
matrix), `pureStateExactQLLLiteralNum` has unit trace for all $t \in \mathbb{R}$, yet
`pureStateExactQLLLiteral 1 1 H ρ₀` does not solve the q-LL initial-value problem. -/
theorem not_isQLLSolution_pureStateExactQLLLiteral_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then (0 : ℂ) else 1
    let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := pureStateDensity (EuclideanSpace.single (0 : Fin 2) 1)
    (1 : ℝ) ≠ 0 ∧ H.IsHermitian ∧ IsPureDensityMatrix ρ₀ ∧
      (∀ t : ℝ, (pureStateExactQLLLiteralNum 1 1 H ρ₀ t).trace = 1) ∧
      ¬ IsQLLSolution 1 1 H ρ₀ (pureStateExactQLLLiteral 1 1 H ρ₀) := by
  intro H ρ₀
  have hH : H.IsHermitian := isHermitian_pauliX_fin_two
  have hρ₀ : IsPureDensityMatrix ρ₀ := isPureDensityMatrix_single_zero_fin_two
  have htr : ∀ t : ℝ, (pureStateExactQLLLiteralNum 1 1 H ρ₀ t).trace = 1 := fun t ↦ by
    rw [trace_pureStateExactQLLLiteralNum, hρ₀.trace_eq_one]
  refine ⟨one_ne_zero, hH, hρ₀, htr, fun hsol ↦ ?_⟩
  have heq_fn : pureStateExactQLLLiteral 1 1 H ρ₀ = pureStateExactQLLLiteralNum 1 1 H ρ₀ :=
    funext fun t ↦ pureStateExactQLLLiteral_eq_num_of_trace_eq_one 1 1 H hρ₀.trace_eq_one t
  have hd_ode : HasDerivAt (pureStateExactQLLLiteralNum 1 1 H ρ₀) (qLLRHS 1 1 H ρ₀) 0 := by
    have hd0 := hsol.hasDerivAt 0; rwa [hsol.init, heq_fn] at hd0
  have hd_lit : HasDerivAt (pureStateExactQLLLiteralNum 1 1 H ρ₀)
      ⁅ρ₀, (Complex.I / ((1 : ℝ) : ℂ)) • qLLEffHamiltonian 1 H⁆ 0 := by
    simpa only [pureStateExactQLLLiteralNum_zero] using
      hasDerivAt_pureStateExactQLLLiteralNum 1 1 H ρ₀ 0
  have hentry := congr_fun (congr_fun (hd_lit.unique hd_ode) 0) 1
  have hlhs : ⁅ρ₀, (Complex.I / ((1 : ℝ) : ℂ)) • qLLEffHamiltonian 1 H⁆ 0 1 = Complex.I + 1 := by
    have hsmul : (Complex.I / ((1 : ℝ) : ℂ)) • qLLEffHamiltonian 1 H = (Complex.I + 1 : ℂ) • H := by
      rw [qLLEffHamiltonian_def, smul_smul]; congr 1
      simp only [Complex.ofReal_one, div_one, mul_one]; ring_nf; simp [add_comm]
    rw [hsmul, show ⁅ρ₀, (Complex.I + 1 : ℂ) • H⁆ = (Complex.I + 1 : ℂ) • ⁅ρ₀, H⁆ by
      simp only [Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub],
      Matrix.smul_apply, smul_eq_mul,
      show ⁅ρ₀, H⁆ 0 1 = 1 from lie_single_zero_pauliX_zero_one, mul_one]
  have hrhs : qLLRHS 1 1 H ρ₀ 0 1 = Complex.I - 1 := by
    simpa only [Complex.ofReal_one] using qLLRHS_pauliX_single_zero_apply_zero_one 1
  rw [hlhs, hrhs] at hentry
  have him : (1 : ℝ) = -1 := by simpa using congr_arg Complex.re hentry
  norm_num at him
end LiteralFormulaAndCounterexample

/-! ### 3. Repaired Pure-State Closed-Form Solution, Uniqueness, and q-LLG Rescaling -/

section RepairedPureStateSolution

private lemma qLLRHS_eq_of_isPureDensityMatrix {n : Type*} [Fintype n] (hbar kappa : ℝ)
    (H : Matrix n n ℂ) {ρ : Matrix n n ℂ} (hρ : IsPureDensityMatrix ρ) :
    qLLRHS hbar kappa H ρ = (Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆ -
      ((kappa : ℂ) / (hbar : ℂ)) • (H * ρ + ρ * H) +
      ((2 * (kappa : ℂ) / (hbar : ℂ)) * (H * ρ).trace) • ρ := by
  have hdbl : ⁅ρ, ⁅ρ, H⁆⁆ = (H * ρ + ρ * H) - ((2 : ℂ) * (H * ρ).trace) • ρ := by
    calc ⁅ρ, ⁅ρ, H⁆⁆ = (ρ * ρ) * H + H * (ρ * ρ) - (ρ * H * ρ + ρ * H * ρ) := by
          simp only [Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = (H * ρ + ρ * H) - ((2 : ℂ) * (H * ρ).trace) • ρ := by
          rw [hρ.mul_self, hρ.mul_mul_self H]; ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [qLLRHS_def, hdbl, smul_sub, smul_smul, sub_sub_eq_add_sub, add_sub_right_comm]; congr 2; ring
private lemma mul_pureStateDensity_mul_conjTranspose {n : Type*} [Fintype n]
    (U : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) :
    U * pureStateDensity ψ * Uᴴ = pureStateDensity (WithLp.toLp 2 (U *ᵥ ψ.ofLp)) := by
  ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, pureStateDensity_apply, mulVec,
    dotProduct, star_sum, star_mul']
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Repaired unnormalized pure-state numerator $N(t) = U(t)\,\rho_0\,U(t)^{\mathrm{H}}$ formed by
conjugating $\rho_0$ with `qLLPropagator` and its Hermitian adjoint. -/
noncomputable def pureStateExactQLLNum (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ) (t : ℝ) :
    Matrix n n ℂ := qLLPropagator hbar kappa H t * ρ₀ * (qLLPropagator hbar kappa H t)ᴴ
/-- Definitional formula for `pureStateExactQLLNum`. -/
lemma pureStateExactQLLNum_def (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ) (t : ℝ) :
    pureStateExactQLLNum hbar kappa H ρ₀ t =
      qLLPropagator hbar kappa H t * ρ₀ * (qLLPropagator hbar kappa H t)ᴴ := by rfl
@[simp, grind =]
lemma pureStateExactQLLNum_apply (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ) (t : ℝ) (i j : n) :
    pureStateExactQLLNum hbar kappa H ρ₀ t i j =
      (qLLPropagator hbar kappa H t * ρ₀ * (qLLPropagator hbar kappa H t)ᴴ) i j := by rfl
/-- At $t = 0$, the repaired numerator `pureStateExactQLLNum` equals $\rho_0$. -/
theorem pureStateExactQLLNum_zero (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ) :
    pureStateExactQLLNum hbar kappa H ρ₀ 0 = ρ₀ := by
  rw [pureStateExactQLLNum_def, qLLPropagator_zero, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one]
/-- Exponential form of `pureStateExactQLLNum` displaying the right factor
$\exp(\frac{\mathrm{i}}{\hslash}\tilde{H}^{\mathrm{H}}t)$. -/
theorem pureStateExactQLLNum_eq_mul_exp_conjTranspose (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ)
    (t : ℝ) :
    pureStateExactQLLNum hbar kappa H ρ₀ t = qLLPropagator hbar kappa H t * ρ₀ *
      NormedSpace.exp (((Complex.I / (hbar : ℂ)) * (t : ℂ)) • (qLLEffHamiltonian kappa H)ᴴ) := by
  rw [pureStateExactQLLNum_def, conjTranspose_qLLPropagator]
/-- When $H$ is Hermitian, the right factor of `pureStateExactQLLNum` equals
$\exp(\frac{\mathrm{i}}{\hslash}t(1 + \mathrm{i}\kappa)H)$. -/
theorem pureStateExactQLLNum_eq_of_isHermitian {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hbar kappa : ℝ) (ρ₀ : Matrix n n ℂ) (t : ℝ) :
    pureStateExactQLLNum hbar kappa H ρ₀ t = qLLPropagator hbar kappa H t * ρ₀ *
      NormedSpace.exp
        (((Complex.I / (hbar : ℂ)) * (t : ℂ)) • ((1 + Complex.I * (kappa : ℂ)) • H)) := by
  rw [pureStateExactQLLNum_def, conjTranspose_qLLPropagator_of_isHermitian hH]

/-- Repaired closed-form pure-state quantum Landau–Lifshitz trajectory
$\rho(t) = \mathrm{Tr}(U(t)\rho_0 U(t)^{\mathrm{H}})^{-1} U(t)\rho_0 U(t)^{\mathrm{H}}$. -/
noncomputable def pureStateExactQLL (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ) (t : ℝ) :
    Matrix n n ℂ :=
  (pureStateExactQLLNum hbar kappa H ρ₀ t).trace⁻¹ • pureStateExactQLLNum hbar kappa H ρ₀ t
/-- Definitional formula for `pureStateExactQLL`. -/
lemma pureStateExactQLL_def (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ) (t : ℝ) :
    pureStateExactQLL hbar kappa H ρ₀ t =
      (pureStateExactQLLNum hbar kappa H ρ₀ t).trace⁻¹ •
        pureStateExactQLLNum hbar kappa H ρ₀ t := by rfl
@[simp, grind =]
lemma pureStateExactQLL_apply (hbar kappa : ℝ) (H ρ₀ : Matrix n n ℂ) (t : ℝ) (i j : n) :
    pureStateExactQLL hbar kappa H ρ₀ t i j =
      (pureStateExactQLLNum hbar kappa H ρ₀ t).trace⁻¹ *
        pureStateExactQLLNum hbar kappa H ρ₀ t i j := by rfl
/-- When $\mathrm{Tr}(\rho_0) = 1$, `pureStateExactQLL` satisfies $\rho(0) = \rho_0$. -/
theorem pureStateExactQLL_zero_of_trace_eq_one (hbar kappa : ℝ) (H : Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : ρ₀.trace = 1) :
    pureStateExactQLL hbar kappa H ρ₀ 0 = ρ₀ := by
  rw [pureStateExactQLL_def, pureStateExactQLLNum_zero, hρ₀, inv_one, one_smul]

private lemma exists_nonzero_pureStateDensity_pureStateExactQLLNum (hbar kappa : ℝ)
    (H : Matrix n n ℂ) {ρ₀ : Matrix n n ℂ} (hρ₀ : IsPureDensityMatrix ρ₀) (t : ℝ) :
    ∃ φ : EuclideanSpace ℂ n,
      φ ≠ 0 ∧ pureStateExactQLLNum hbar kappa H ρ₀ t = pureStateDensity φ := by
  obtain ⟨ψ, hψ_norm, rfl⟩ := IsPureDensityMatrix.exists_unit_pureStateDensity.mp hρ₀
  let U := qLLPropagator hbar kappa H t
  let φ : EuclideanSpace ℂ n := WithLp.toLp 2 (U *ᵥ ψ.ofLp)
  refine ⟨φ, ?_, ?_⟩
  · intro hφ0; have hmul0 : U *ᵥ ψ.ofLp = 0 := by simpa only [φ, WithLp.toLp_eq_zero] using hφ0
    have hψ0_lp : ψ.ofLp = 0 := by
      calc ψ.ofLp = (1 : Matrix n n ℂ) *ᵥ ψ.ofLp := (one_mulVec ψ.ofLp).symm
        _ = (NormedSpace.exp (((Complex.I / (hbar : ℂ)) * (t : ℂ)) • qLLEffHamiltonian kappa H) *
              U) *ᵥ ψ.ofLp := by rw [exp_pos_mul_qLLPropagator hbar kappa H t]
        _ = NormedSpace.exp (((Complex.I / (hbar : ℂ)) * (t : ℂ)) • qLLEffHamiltonian kappa H) *ᵥ
              (U *ᵥ ψ.ofLp) := (mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul0, mulVec_zero]
    have hψ0 : ψ = 0 := by ext i; exact congr_fun hψ0_lp i
    rw [hψ0, norm_zero] at hψ_norm; exact zero_ne_one hψ_norm
  · rw [pureStateExactQLLNum_def]; exact mul_pureStateDensity_mul_conjTranspose U ψ

/-- For any pure initial state $\rho_0$, the trace of `pureStateExactQLLNum hbar kappa H ρ₀ t` has
zero imaginary part for all $t \in \mathbb{R}$. -/
theorem trace_im_pureStateExactQLLNum_eq_zero (hbar kappa : ℝ) (H : Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : IsPureDensityMatrix ρ₀) (t : ℝ) :
    (pureStateExactQLLNum hbar kappa H ρ₀ t).trace.im = 0 := by
  obtain ⟨φ, -, hN⟩ := exists_nonzero_pureStateDensity_pureStateExactQLLNum hbar kappa H hρ₀ t
  rw [hN, trace_pureStateDensity]; simp [sq]
/-- For any pure initial state $\rho_0$, the trace of `pureStateExactQLLNum hbar kappa H ρ₀ t` has
strictly positive real part for all $t \in \mathbb{R}$. -/
theorem trace_re_pureStateExactQLLNum_pos (hbar kappa : ℝ) (H : Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : IsPureDensityMatrix ρ₀) (t : ℝ) :
    0 < (pureStateExactQLLNum hbar kappa H ρ₀ t).trace.re := by
  obtain ⟨φ, hφ_ne, hN⟩ := exists_nonzero_pureStateDensity_pureStateExactQLLNum hbar kappa H hρ₀ t
  rw [hN, trace_pureStateDensity]
  have hre : ((‖φ‖ : ℂ) ^ 2).re = ‖φ‖ ^ 2 := by simp [sq]
  rw [hre]; exact pow_pos (norm_pos_iff.mpr hφ_ne) 2
/-- For any pure initial state $\rho_0$, the trace denominator
`(pureStateExactQLLNum hbar kappa H ρ₀ t).trace` is nonzero for all $t \in \mathbb{R}$. -/
theorem trace_pureStateExactQLLNum_ne_zero (hbar kappa : ℝ) (H : Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : IsPureDensityMatrix ρ₀) (t : ℝ) :
    (pureStateExactQLLNum hbar kappa H ρ₀ t).trace ≠ 0 := by
  intro h0; have hpos := trace_re_pureStateExactQLLNum_pos hbar kappa H hρ₀ t
  rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
/-- Pure-state invariance: for every pure initial state $\rho_0$ and all $t \in \mathbb{R}$,
`pureStateExactQLL hbar kappa H ρ₀ t` is a pure density matrix. -/
theorem isPureDensityMatrix_pureStateExactQLL (hbar kappa : ℝ) (H : Matrix n n ℂ)
    {ρ₀ : Matrix n n ℂ} (hρ₀ : IsPureDensityMatrix ρ₀) (t : ℝ) :
    IsPureDensityMatrix (pureStateExactQLL hbar kappa H ρ₀ t) := by
  obtain ⟨φ, hφ_ne, hN⟩ := exists_nonzero_pureStateDensity_pureStateExactQLLNum hbar kappa H hρ₀ t
  let u : EuclideanSpace ℂ n := ‖φ‖⁻¹ • φ
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg φ)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hφ_ne)]
  have hscale : pureStateExactQLL hbar kappa H ρ₀ t = pureStateDensity u := by
    rw [pureStateExactQLL_def, hN, trace_pureStateDensity]; ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, pureStateDensity_apply, u, PiLp.smul_apply,
      Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [hscale]; exact isPureDensityMatrix_pureStateDensity hu_norm

private lemma hasDerivAt_pureStateExactQLLNum {hbar : ℝ} (kappa : ℝ) {H : Matrix n n ℂ}
    (hhbar : hbar ≠ 0) (hH : H.IsHermitian) (ρ₀ : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (pureStateExactQLLNum hbar kappa H ρ₀)
      ((Complex.I / (hbar : ℂ)) • ⁅pureStateExactQLLNum hbar kappa H ρ₀ t, H⁆ -
        ((kappa : ℂ) / (hbar : ℂ)) •
          (H * pureStateExactQLLNum hbar kappa H ρ₀ t +
            pureStateExactQLLNum hbar kappa H ρ₀ t * H)) t := by
  have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  let M : Matrix n n ℂ := -(Complex.I / (hbar : ℂ)) • qLLEffHamiltonian kappa H
  have hU := hasDerivAt_qLLPropagator hbar kappa H t
  have hU_left : HasDerivAt (fun s ↦ qLLPropagator hbar kappa H s * ρ₀)
      ((M * qLLPropagator hbar kappa H t) * ρ₀) t :=
    (hasDerivAt_matrix_mul hU (hasDerivAt_const t ρ₀)).congr_deriv
      (by rw [Matrix.mul_zero, add_zero])
  have hU_adj : HasDerivAt (fun s ↦ (qLLPropagator hbar kappa H s)ᴴ)
      ((qLLPropagator hbar kappa H t)ᴴ * Mᴴ) t :=
    (hasDerivAt_matrix_conjTranspose hU).congr_deriv (conjTranspose_mul M _)
  have hprod := hasDerivAt_matrix_mul hU_left hU_adj
  rw [show (fun s ↦ (qLLPropagator hbar kappa H s * ρ₀) * (qLLPropagator hbar kappa H s)ᴴ) =
      pureStateExactQLLNum hbar kappa H ρ₀ from
    funext fun s ↦ (pureStateExactQLLNum_def hbar kappa H ρ₀ s).symm] at hprod
  refine hprod.congr_deriv ?_
  have hM : M = (-(Complex.I / (hbar : ℂ)) - (kappa : ℂ) / (hbar : ℂ)) • H := by
    rw [show M = -(Complex.I / (hbar : ℂ)) • qLLEffHamiltonian kappa H from rfl,
      qLLEffHamiltonian_def, smul_smul]; congr 1
    field_simp [hhbarC]; ring_nf; simp only [Complex.I_sq]; ring
  have hMadj : Mᴴ = ((Complex.I / (hbar : ℂ)) - (kappa : ℂ) / (hbar : ℂ)) • H := by
    rw [hM, conjTranspose_smul, hH.eq]; congr 1
    simp only [star_sub, star_neg, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  set N := pureStateExactQLLNum hbar kappa H ρ₀ t
  have hN_def : (M * qLLPropagator hbar kappa H t) * ρ₀ * (qLLPropagator hbar kappa H t)ᴴ +
      qLLPropagator hbar kappa H t * ρ₀ * ((qLLPropagator hbar kappa H t)ᴴ * Mᴴ) =
      M * N + N * Mᴴ := by simp only [N, pureStateExactQLLNum_def, Matrix.mul_assoc]
  rw [hN_def, hMadj, hM, Ring.lie_def]; ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_apply, smul_eq_mul]; ring

/-- For every $\hslash \ne 0$, Hermitian Hamiltonian $H$, and pure initial density matrix $\rho_0$,
`pureStateExactQLL hbar kappa H ρ₀` solves the quantum Landau–Lifshitz initial-value problem
globally on $\mathbb{R}$. -/
theorem isQLLSolution_pureStateExactQLL {hbar kappa : ℝ} {H ρ₀ : Matrix n n ℂ}
    (hhbar : hbar ≠ 0) (hH : H.IsHermitian) (hρ₀ : IsPureDensityMatrix ρ₀) :
    IsQLLSolution hbar kappa H ρ₀ (pureStateExactQLL hbar kappa H ρ₀) := by
  rw [isQLLSolution_iff]
  refine ⟨pureStateExactQLL_zero_of_trace_eq_one hbar kappa H hρ₀.trace_eq_one, fun t ↦ ?_⟩
  let N_fn := pureStateExactQLLNum hbar kappa H ρ₀; let N := N_fn t
  let z_fn : ℝ → ℂ := fun s ↦ (N_fn s).trace; let z : ℂ := z_fn t
  have hz_ne : z ≠ 0 := trace_pureStateExactQLLNum_ne_zero hbar kappa H hρ₀ t
  have hN_deriv := hasDerivAt_pureStateExactQLLNum kappa hhbar hH ρ₀ t
  have hz_deriv : HasDerivAt z_fn (-(((2 * (kappa : ℂ)) / (hbar : ℂ)) * (H * N).trace)) t := by
    refine (hasDerivAt_matrix_trace hN_deriv).congr_deriv ?_
    rw [Matrix.trace_sub, Matrix.trace_smul, trace_lie_eq_zero, smul_zero, zero_sub,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_comm N H, smul_eq_mul]; ring
  have hinv_deriv : HasDerivAt (fun s ↦ (z_fn s)⁻¹)
      ((((2 * (kappa : ℂ)) / (hbar : ℂ)) * (H * N).trace) / z ^ 2) t :=
    (hz_deriv.fun_inv hz_ne).congr_deriv (by rw [neg_neg])
  have hquot := hasDerivAt_matrix_smul hinv_deriv hN_deriv
  rw [show (fun s ↦ (z_fn s)⁻¹ • N_fn s) = pureStateExactQLL hbar kappa H ρ₀ from
    funext fun s ↦ (pureStateExactQLL_def hbar kappa H ρ₀ s).symm] at hquot
  refine hquot.congr_deriv ?_
  set ρt := pureStateExactQLL hbar kappa H ρ₀ t
  have hρt_pure : IsPureDensityMatrix ρt :=
    isPureDensityMatrix_pureStateExactQLL hbar kappa H hρ₀ t
  have hN_eq : N = z • ρt := by dsimp only [ρt]; rw [pureStateExactQLL_def, smul_inv_smul₀ hz_ne]
  have htr_HN : (H * N).trace = z * (H * ρt).trace := by
    rw [hN_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [qLLRHS_eq_of_isPureDensityMatrix hbar kappa H hρt_pure, htr_HN]
  change z⁻¹ • ((Complex.I / (hbar : ℂ)) • ⁅N, H⁆ - ((kappa : ℂ) / (hbar : ℂ)) • (H * N + N * H)) +
      (2 * (kappa : ℂ) / (hbar : ℂ) * (z * (H * ρt).trace) / z ^ 2) • N = _
  rw [hN_eq]
  have hlie_z : ⁅z • ρt, H⁆ = z • ⁅ρt, H⁆ := by
    simp only [Ring.lie_def, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  have hanticomm_z : H * (z • ρt) + (z • ρt) * H = z • (H * ρt + ρt * H) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_add]
  rw [hlie_z, hanticomm_z]; ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; field_simp [hz_ne]
/-- Global characterization and uniqueness of pure-state q-LL trajectories: for $\hslash \ne 0$,
Hermitian $H$, and pure $\rho_0$, a curve $\rho : \mathbb{R} \to M_n(\mathbb{C})$ solves the q-LL
initial-value problem if and only if $\rho$ equals `pureStateExactQLL hbar kappa H ρ₀`. -/
theorem isQLLSolution_iff_eq_pureStateExactQLL {hbar kappa : ℝ} {H ρ₀ : Matrix n n ℂ}
    {ρ : ℝ → Matrix n n ℂ} (hhbar : hbar ≠ 0) (hH : H.IsHermitian)
    (hρ₀ : IsPureDensityMatrix ρ₀) :
    IsQLLSolution hbar kappa H ρ₀ ρ ↔ ρ = pureStateExactQLL hbar kappa H ρ₀ :=
  ⟨fun hρ ↦ hρ.unique (isQLLSolution_pureStateExactQLL hhbar hH hρ₀),
   fun h ↦ h ▸ isQLLSolution_pureStateExactQLL hhbar hH hρ₀⟩
/-- When $H$ is Hermitian and $\kappa = 0$, $\tilde{H} = H = \tilde{H}^{\mathrm{H}}$, so
`pureStateExactQLLLiteralNum` coincides with `pureStateExactQLLNum` for all $t \in \mathbb{R}$. -/
theorem pureStateExactQLLLiteralNum_zero_kappa_eq {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hbar : ℝ) (ρ₀ : Matrix n n ℂ) (t : ℝ) :
    pureStateExactQLLLiteralNum hbar 0 H ρ₀ t = pureStateExactQLLNum hbar 0 H ρ₀ t := by
  rw [pureStateExactQLLLiteralNum_def, pureStateExactQLLNum_eq_mul_exp_conjTranspose,
    qLLEffHamiltonian_zero_kappa, hH.eq]
/-- When $H$ is Hermitian and $\kappa = 0$, `pureStateExactQLLLiteral` coincides identically with
`pureStateExactQLL` (unitary von Neumann evolution). -/
theorem pureStateExactQLLLiteral_zero_kappa_eq {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hbar : ℝ) (ρ₀ : Matrix n n ℂ) (t : ℝ) :
    pureStateExactQLLLiteral hbar 0 H ρ₀ t = pureStateExactQLL hbar 0 H ρ₀ t := by
  rw [pureStateExactQLLLiteral_def, pureStateExactQLL_def,
    pureStateExactQLLLiteralNum_zero_kappa_eq hH]
/-- In the undamped von Neumann limit $\kappa = 0$, `pureStateExactQLLLiteral` solves the q-LL
initial-value problem globally for $\hslash \ne 0$, Hermitian $H$, and pure $\rho_0$. -/
theorem isQLLSolution_pureStateExactQLLLiteral_zero_kappa {hbar : ℝ} {H ρ₀ : Matrix n n ℂ}
    (hhbar : hbar ≠ 0) (hH : H.IsHermitian) (hρ₀ : IsPureDensityMatrix ρ₀) :
    IsQLLSolution hbar 0 H ρ₀ (pureStateExactQLLLiteral hbar 0 H ρ₀) := by
  rw [show pureStateExactQLLLiteral hbar 0 H ρ₀ = pureStateExactQLL hbar 0 H ρ₀ from
    funext fun t ↦ pureStateExactQLLLiteral_zero_kappa_eq hH hbar ρ₀ t]
  exact isQLLSolution_pureStateExactQLL hhbar hH hρ₀
/-- Sharp characterization of the literal formula `\eqref{eq:exact_q-LL}` for nonzero damping:
when $\hslash \ne 0$, $H$ is Hermitian, $\rho_0$ is a pure density matrix, and $\kappa \ne 0$,
`pureStateExactQLLLiteral hbar kappa H ρ₀` solves the q-LL initial-value problem if and only if
$[\rho_0, H] = 0$. -/
theorem isQLLSolution_pureStateExactQLLLiteral_iff_commute {hbar kappa : ℝ} {H ρ₀ : Matrix n n ℂ}
    (hhbar : hbar ≠ 0) (hH : H.IsHermitian) (hρ₀ : IsPureDensityMatrix ρ₀)
    (hkappa : kappa ≠ 0) :
    IsQLLSolution hbar kappa H ρ₀ (pureStateExactQLLLiteral hbar kappa H ρ₀) ↔ ⁅ρ₀, H⁆ = 0 := by
  have heq_fn : pureStateExactQLLLiteral hbar kappa H ρ₀ =
      pureStateExactQLLLiteralNum hbar kappa H ρ₀ :=
    funext fun t ↦ pureStateExactQLLLiteral_eq_num_of_trace_eq_one hbar kappa H hρ₀.trace_eq_one t
  refine ⟨fun hsol ↦ ?_, fun hcomm ↦ ?_⟩
  · have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
    have hkappaC : (kappa : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkappa
    have hd_ode :
        HasDerivAt (pureStateExactQLLLiteralNum hbar kappa H ρ₀) (qLLRHS hbar kappa H ρ₀) 0 := by
      have hd0 := hsol.hasDerivAt 0; rwa [hsol.init, heq_fn] at hd0
    have hd_lit : HasDerivAt (pureStateExactQLLLiteralNum hbar kappa H ρ₀)
        ⁅ρ₀, (Complex.I / (hbar : ℂ)) • qLLEffHamiltonian kappa H⁆ 0 := by
      simpa only [pureStateExactQLLLiteralNum_zero] using
        hasDerivAt_pureStateExactQLLLiteralNum hbar kappa H ρ₀ 0
    have heq_deriv := hd_lit.unique hd_ode
    have hsmul : (Complex.I / (hbar : ℂ)) • qLLEffHamiltonian kappa H =
        (Complex.I / (hbar : ℂ) + (kappa : ℂ) / (hbar : ℂ)) • H := by
      rw [qLLEffHamiltonian_def, smul_smul]; congr 1
      field_simp [hhbarC]; ring_nf; simp only [Complex.I_sq]; ring
    have hlhs : ⁅ρ₀, (Complex.I / (hbar : ℂ)) • qLLEffHamiltonian kappa H⁆ =
        (Complex.I / (hbar : ℂ)) • ⁅ρ₀, H⁆ + ((kappa : ℂ) / (hbar : ℂ)) • ⁅ρ₀, H⁆ := by
      rw [hsmul, Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ← Ring.lie_def,
        add_smul]
    rw [hlhs, qLLRHS_def] at heq_deriv
    have hscaled : ((kappa : ℂ) / (hbar : ℂ)) • (⁅ρ₀, H⁆ + ⁅ρ₀, ⁅ρ₀, H⁆⁆) = 0 := by
      rw [smul_add, ← sub_eq_zero]
      calc ((kappa : ℂ) / (hbar : ℂ)) • ⁅ρ₀, H⁆ +
              ((kappa : ℂ) / (hbar : ℂ)) • ⁅ρ₀, ⁅ρ₀, H⁆⁆ - 0
          = ((Complex.I / (hbar : ℂ)) • ⁅ρ₀, H⁆ + ((kappa : ℂ) / (hbar : ℂ)) • ⁅ρ₀, H⁆) -
              ((Complex.I / (hbar : ℂ)) • ⁅ρ₀, H⁆ -
                ((kappa : ℂ) / (hbar : ℂ)) • ⁅ρ₀, ⁅ρ₀, H⁆⁆) := by abel
        _ = 0 := sub_eq_zero.mpr heq_deriv
    have hsum : ⁅ρ₀, H⁆ + ⁅ρ₀, ⁅ρ₀, H⁆⁆ = 0 :=
      (smul_eq_zero.mp hscaled).resolve_left (div_ne_zero hkappaC hhbarC)
    have h2 : (2 : ℂ) • (ρ₀ * H - (H * ρ₀).trace • ρ₀) = 0 := by
      have hid : ⁅ρ₀, H⁆ + ⁅ρ₀, ⁅ρ₀, H⁆⁆ = (2 : ℂ) • (ρ₀ * H - (H * ρ₀).trace • ρ₀) := by
        calc ⁅ρ₀, H⁆ + ⁅ρ₀, ⁅ρ₀, H⁆⁆
            = (ρ₀ * H - H * ρ₀) +
                ((ρ₀ * ρ₀) * H - ρ₀ * H * ρ₀ - ρ₀ * H * ρ₀ + H * (ρ₀ * ρ₀)) := by
              simp only [Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
          _ = (2 : ℂ) • (ρ₀ * H - (H * ρ₀).trace • ρ₀) := by
              rw [hρ₀.mul_self, hρ₀.mul_mul_self H]
              ext i j
              simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      exact hid.symm.trans hsum
    have hmul_left : ρ₀ * H = (H * ρ₀).trace • ρ₀ :=
      sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (by norm_num))
    have htr_star : star (H * ρ₀).trace = (H * ρ₀).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hH.eq, hρ₀.isHermitian.eq,
        Matrix.trace_mul_comm]
    have hmul_right : H * ρ₀ = (H * ρ₀).trace • ρ₀ := by
      calc H * ρ₀ = Hᴴ * ρ₀ᴴ := by rw [hH.eq, hρ₀.isHermitian.eq]
        _ = (ρ₀ * H)ᴴ := (conjTranspose_mul ρ₀ H).symm
        _ = ((H * ρ₀).trace • ρ₀)ᴴ := by rw [hmul_left]
        _ = star (H * ρ₀).trace • ρ₀ᴴ := conjTranspose_smul _ _
        _ = (H * ρ₀).trace • ρ₀ := by rw [htr_star, hρ₀.isHermitian.eq]
    exact sub_eq_zero.mpr (hmul_left.trans hmul_right.symm)
  · have hcomm_mul : Commute ρ₀ H := sub_eq_zero.mp hcomm
    have hconst : pureStateExactQLLLiteral hbar kappa H ρ₀ = fun _ ↦ ρ₀ := by
      funext t
      rw [heq_fn, pureStateExactQLLLiteralNum_def]
      have hcomm_arg : Commute ρ₀
          ((-(Complex.I / (hbar : ℂ)) * (t : ℂ)) • qLLEffHamiltonian kappa H) := by
        rw [qLLEffHamiltonian_def, smul_smul]
        exact hcomm_mul.smul_right _
      have hcomm_U : qLLPropagator hbar kappa H t * ρ₀ = ρ₀ * qLLPropagator hbar kappa H t := by
        rw [qLLPropagator_def]
        exact hcomm_arg.exp_right.eq.symm
      rw [hcomm_U, Matrix.mul_assoc, qLLPropagator_mul_exp_pos hbar kappa H t, Matrix.mul_one]
    rw [hconst, isQLLSolution_iff]
    refine ⟨rfl, fun t ↦ ?_⟩
    have hrhs : qLLRHS hbar kappa H ρ₀ = 0 := by
      rw [qLLRHS_def, hcomm]
      simp only [Ring.lie_def, Matrix.mul_zero, Matrix.zero_mul, sub_self, smul_zero]
    rw [hrhs]
    exact hasDerivAt_const t ρ₀
/-- Closed-form pure-state quantum Landau–Lifshitz–Gilbert trajectory via time rescaling
$t \mapsto t / (1 + \kappa^2)$: for $\hslash \ne 0$, Hermitian $H$, and pure $\rho_0$, rescaling
`pureStateExactQLL` by $(1 + \kappa^2)^{-1}$ solves `IsQLLGSolution` globally on $\mathbb{R}$. -/
theorem isQLLGSolution_pureStateExactQLL_rescaled {hbar kappa : ℝ} {H ρ₀ : Matrix n n ℂ}
    (hhbar : hbar ≠ 0) (hH : H.IsHermitian) (hρ₀ : IsPureDensityMatrix ρ₀) :
    IsQLLGSolution hbar kappa H ρ₀
      (fun t ↦ pureStateExactQLL hbar kappa H ρ₀ (t / (1 + kappa ^ 2)))
      (fun t ↦ ((1 + kappa ^ 2)⁻¹ : ℝ) •
        qLLRHS hbar kappa H (pureStateExactQLL hbar kappa H ρ₀ (t / (1 + kappa ^ 2)))) :=
  (isQLLSolution_pureStateExactQLL hhbar hH hρ₀).to_isQLLGSolution_of_isPureDensityMatrix
    hhbar hH hρ₀
end RepairedPureStateSolution

/-! ### 4. Erroneous Two-Step Adams–Bashforth Weights and q-LL Counterexample -/

section ErroneousAB2

private lemma tendsto_adamsBashforthStep_two_qLL_step_error {n : Type*} [Fintype n]
    (b : Fin 2 → ℝ) {hbar kappa : ℝ} {H ρ₀ : Matrix n n ℂ} {ρ : ℝ → Matrix n n ℂ}
    (hρ : IsQLLSolution hbar kappa H ρ₀ ρ) :
    Tendsto (fun h : ℝ ↦ (h : ℂ)⁻¹ • (LinearMultistep.adamsBashforthStep b h (ρ h)
      ![qLLRHS hbar kappa H (ρ h), qLLRHS hbar kappa H (ρ 0)] - ρ (2 * h)))
      (nhdsWithin 0 {0}ᶜ) (𝓝 ((b 0 + b 1 - 1 : ℝ) • qLLRHS hbar kappa H ρ₀)) := by
  rw [tendsto_matrix_iff]; intro i j
  obtain ⟨hinit, hderiv_all⟩ := isQLLSolution_iff_entrywise.mp hρ
  let v₀ : ℂ := qLLRHS hbar kappa H ρ₀ i j
  have hd0 : HasDerivAt (fun s : ℝ ↦ ρ s i j) v₀ 0 := by
    simpa only [v₀, hinit] using hderiv_all 0 i j
  have hlin : HasDerivAt (fun h : ℝ ↦ (2 : ℝ) * h) (2 : ℝ) 0 := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
  have hd0_mul : HasDerivAt (fun s : ℝ ↦ ρ s i j) v₀ ((2 : ℝ) * 0) := by
    simpa only [mul_zero] using hd0
  have hd_diff : HasDerivAt (fun h : ℝ ↦ ρ h i j - ρ (2 * h) i j) (-v₀) 0 :=
    (hd0.sub (hd0_mul.scomp 0 hlin)).congr_deriv (by simp only [Complex.real_smul]; push_cast; ring)
  have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • (ρ h i j - ρ (2 * h) i j))
      (nhdsWithin 0 {0}ᶜ) (𝓝 (-v₀)) :=
    hd_diff.tendsto_slope_zero.congr fun h ↦ by simp only [zero_add, mul_zero, sub_self, sub_zero]
  have hρ_tendsto : ∀ a c : n, Tendsto (fun h : ℝ ↦ ρ h a c) (𝓝 0) (𝓝 (ρ 0 a c)) :=
    fun a c ↦ (hderiv_all 0 a c).continuousAt.tendsto
  have hlie_tendsto : ∀ a c : n, Tendsto (fun h : ℝ ↦ ⁅ρ h, H⁆ a c) (𝓝 0) (𝓝 (⁅ρ 0, H⁆ a c)) :=
    fun a c ↦ by
      simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply]
      exact (tendsto_finset_sum_local Finset.univ fun k _ ↦
          (hρ_tendsto a k).mul tendsto_const_nhds).sub
        (tendsto_finset_sum_local Finset.univ fun k _ ↦ tendsto_const_nhds.mul (hρ_tendsto k c))
  have hdbl_tendsto :
      Tendsto (fun h : ℝ ↦ ⁅ρ h, ⁅ρ h, H⁆⁆ i j) (𝓝 0) (𝓝 (⁅ρ 0, ⁅ρ 0, H⁆⁆ i j)) := by
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply]
    exact (tendsto_finset_sum_local Finset.univ fun k _ ↦
        (hρ_tendsto i k).mul (hlie_tendsto k j)).sub
      (tendsto_finset_sum_local Finset.univ fun k _ ↦ (hlie_tendsto i k).mul (hρ_tendsto k j))
  have hf_tendsto : Tendsto (fun h : ℝ ↦ qLLRHS hbar kappa H (ρ h) i j) (𝓝 0) (𝓝 v₀) := by
    have hrhs := (tendsto_const_nhds (x := Complex.I / (hbar : ℂ)).mul (hlie_tendsto i j)).sub
      (tendsto_const_nhds (x := (kappa : ℂ) / (hbar : ℂ)).mul hdbl_tendsto)
    simpa only [qLLRHS_apply, hinit, v₀] using hrhs
  have hw_tendsto : Tendsto (fun h : ℝ ↦ (b 0 : ℂ) * qLLRHS hbar kappa H (ρ h) i j +
      (b 1 : ℂ) * qLLRHS hbar kappa H (ρ 0) i j)
      (nhdsWithin 0 {0}ᶜ) (𝓝 ((b 0 + b 1 : ℝ) • v₀)) := by
    have hfull := (hf_tendsto.const_mul (b 0 : ℂ)).add
      (tendsto_const_nhds (x := (b 1 : ℂ) * qLLRHS hbar kappa H (ρ 0) i j))
    have hval : (b 0 : ℂ) * v₀ + (b 1 : ℂ) * qLLRHS hbar kappa H (ρ 0) i j =
        (b 0 + b 1 : ℝ) • v₀ := by
      rw [hinit]; change (b 0 : ℂ) * v₀ + (b 1 : ℂ) * v₀ = ((b 0 + b 1 : ℝ) : ℂ) * v₀
      push_cast; ring
    rw [hval] at hfull; exact tendsto_nhdsWithin_of_tendsto_nhds hfull
  have hsum : Tendsto (fun h : ℝ ↦ h⁻¹ • (ρ h i j - ρ (2 * h) i j) +
      ((b 0 : ℂ) * qLLRHS hbar kappa H (ρ h) i j + (b 1 : ℂ) * qLLRHS hbar kappa H (ρ 0) i j))
      (nhdsWithin 0 {0}ᶜ) (𝓝 (((b 0 + b 1 - 1 : ℝ) • qLLRHS hbar kappa H ρ₀) i j)) := by
    have hlim : -v₀ + (b 0 + b 1 : ℝ) • v₀ =
        ((b 0 + b 1 - 1 : ℝ) • qLLRHS hbar kappa H ρ₀) i j := by
      change -v₀ + ((b 0 + b 1 : ℝ) : ℂ) * v₀ = ((b 0 + b 1 - 1 : ℝ) : ℂ) * v₀; push_cast; ring
    simpa only [hlim] using hslope.add hw_tendsto
  refine hsum.congr' ?_; filter_upwards [eventually_mem_nhdsWithin] with h hh
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hh)
  rw [Matrix.smul_apply, Matrix.sub_apply, LinearMultistep.adamsBashforthStep_apply,
    Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul]
  field_simp [hh_ne]; ring

/-- Erroneous $2$-step Adams–Bashforth lag-weight vector
$(b_1, b_2) = (\frac{3}{2}, -\frac{3}{2})$. -/
noncomputable def ab2ErroneousWeights : Fin 2 → ℝ := ![3 / 2, -3 / 2]
/-- Definitional formula for `ab2ErroneousWeights`. -/
lemma ab2ErroneousWeights_def : ab2ErroneousWeights = ![3 / 2, -3 / 2] := by rfl
@[simp, grind =]
lemma ab2ErroneousWeights_zero : ab2ErroneousWeights 0 = 3 / 2 := by rfl
@[simp, grind =]
lemma ab2ErroneousWeights_one : ab2ErroneousWeights 1 = -3 / 2 := by rfl

/-- The lag weights $(b_1, b_2) = (\frac{3}{2}, -\frac{3}{2})$ sum to $0$ rather than $1$. -/
theorem sum_ab2ErroneousWeights : ∑ ℓ : Fin 2, ab2ErroneousWeights ℓ = 0 := by
  rw [Fin.sum_univ_two, ab2ErroneousWeights_zero, ab2ErroneousWeights_one]; norm_num
/-- The explicit $2$-step Adams–Bashforth scheme with weights $(\frac{3}{2}, -\frac{3}{2})$ is
inconsistent. -/
theorem not_isConsistent_adamsBashforth_ab2ErroneousWeights :
    ¬ (LinearMultistep.adamsBashforth 2 ab2ErroneousWeights).IsConsistent := by
  rw [ab2ErroneousWeights_def]
  exact LinearMultistep.not_isConsistent_adamsBashforth_two_neg_three_halves.1
/-- The explicit $2$-step Adams–Bashforth scheme with weights $(\frac{3}{2}, -\frac{3}{2})$ fails
Dahlquist convergence even on constant complex scalar ODEs. -/
theorem not_isConvergentOnConstantComplexODEs_adamsBashforth_ab2ErroneousWeights :
    ¬ (LinearMultistep.adamsBashforth 2 ab2ErroneousWeights).IsConvergentOnConstantComplexODEs := by
  rw [ab2ErroneousWeights_def]
  exact LinearMultistep.not_isConsistent_adamsBashforth_two_neg_three_halves.2
/-- The explicit $2$-step Adams–Bashforth scheme with weights $(\frac{3}{2}, -\frac{3}{2})$ is not
consistent of order $1$. -/
theorem not_isConsistentOfOrder_one_adamsBashforth_ab2ErroneousWeights :
    ¬ (LinearMultistep.adamsBashforth 2 ab2ErroneousWeights).IsConsistentOfOrder 1 := by
  intro h1; apply not_isConsistent_adamsBashforth_ab2ErroneousWeights
  rw [LinearMultistep.isConsistent_def]
  exact ⟨LinearMultistep.isConsistentOfOrder_iff.mp h1 0 (by decide),
    LinearMultistep.isConsistentOfOrder_iff.mp h1 1 le_rfl⟩
/-- The explicit $2$-step Adams–Bashforth scheme with weights $(\frac{3}{2}, -\frac{3}{2})$ is not
consistent of order $2$. -/
theorem not_isConsistentOfOrder_two_adamsBashforth_ab2ErroneousWeights :
    ¬ (LinearMultistep.adamsBashforth 2 ab2ErroneousWeights).IsConsistentOfOrder 2 := by
  rw [LinearMultistep.isConsistentOfOrder_two_adamsBashforth_two_iff, ab2ErroneousWeights_zero,
    ab2ErroneousWeights_one]; norm_num

/-- For any exact trajectory $\rho$ solving `IsQLLSolution hbar kappa H ρ₀ ρ`, one $2$-step
Adams–Bashforth update with `ab2ErroneousWeights` from exact starting states $\rho(0)$ and
$\rho(h)$ incurs a nonvanishing first-order defect:
$h^{-1}(\rho_{2,\mathrm{err}}(h) - \rho(2h)) \to -\mathrm{qLLRHS}(\hslash, \kappa, H, \rho_0)$ as
$h \to 0$ ($h \ne 0$). -/
theorem tendsto_ab2ErroneousWeights_qLL_step_error {n : Type*} [Fintype n]
    {hbar kappa : ℝ} {H ρ₀ : Matrix n n ℂ} {ρ : ℝ → Matrix n n ℂ}
    (hρ : IsQLLSolution hbar kappa H ρ₀ ρ) :
    Tendsto (fun h : ℝ ↦ (h : ℂ)⁻¹ •
      (LinearMultistep.adamsBashforthStep ab2ErroneousWeights h (ρ h)
        ![qLLRHS hbar kappa H (ρ h), qLLRHS hbar kappa H (ρ 0)] - ρ (2 * h)))
      (nhdsWithin 0 {0}ᶜ) (𝓝 (-qLLRHS hbar kappa H ρ₀)) := by
  have hlim := tendsto_adamsBashforthStep_two_qLL_step_error ab2ErroneousWeights hρ
  have hcoef : (ab2ErroneousWeights 0 + ab2ErroneousWeights 1 - 1 : ℝ) •
      qLLRHS hbar kappa H ρ₀ = -qLLRHS hbar kappa H ρ₀ := by
    rw [ab2ErroneousWeights_zero, ab2ErroneousWeights_one,
      show (3 / 2 + -3 / 2 - 1 : ℝ) = -1 by norm_num, neg_one_smul]
  rwa [hcoef] at hlim

/-- Domain-authentic q-LL counterexample on `Matrix (Fin 2) (Fin 2) ℂ` for `ab2ErroneousWeights`:
for $\hslash = 1$, $\kappa = \frac{1}{2}$, $H = \sigma_x$, and $\rho_0 = |0\rangle\langle 0|$,
$\rho(t) = \mathrm{pureStateExactQLL}\ 1\ (\frac{1}{2})\ H\ \rho_0\ t$ solves the q-LL equation
with $\mathrm{qLLRHS}(1, \frac{1}{2}, H, \rho_0) \ne 0$, and the $h^{-1}$-scaled one-step error
from exact starting states $\rho(0), \rho(h)$ converges to
$-\mathrm{qLLRHS}(1, \frac{1}{2}, H, \rho_0) \ne 0$ rather than $0$. -/
theorem ab2ErroneousWeights_qLL_counterexample_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then (0 : ℂ) else 1
    let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := pureStateDensity (EuclideanSpace.single (0 : Fin 2) 1)
    let ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := pureStateExactQLL 1 (1 / 2) H ρ₀
    let ρ₂_err : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun h ↦
      LinearMultistep.adamsBashforthStep ab2ErroneousWeights h (ρ h)
        ![qLLRHS 1 (1 / 2) H (ρ h), qLLRHS 1 (1 / 2) H (ρ 0)]
    H.IsHermitian ∧ IsPureDensityMatrix ρ₀ ∧ IsQLLSolution 1 (1 / 2) H ρ₀ ρ ∧
      qLLRHS 1 (1 / 2) H ρ₀ ≠ 0 ∧ -qLLRHS 1 (1 / 2) H ρ₀ ≠ 0 ∧
      Tendsto (fun h : ℝ ↦ (h : ℂ)⁻¹ • (ρ₂_err h - ρ (2 * h)))
        (nhdsWithin 0 {0}ᶜ) (𝓝 (-qLLRHS 1 (1 / 2) H ρ₀)) := by
  intro H ρ₀ ρ ρ₂_err
  have hH : H.IsHermitian := isHermitian_pauliX_fin_two
  have hρ₀ : IsPureDensityMatrix ρ₀ := isPureDensityMatrix_single_zero_fin_two
  have hsol := isQLLSolution_pureStateExactQLL (kappa := 1 / 2) one_ne_zero hH hρ₀
  have hrhs_ne : qLLRHS 1 (1 / 2) H ρ₀ ≠ 0 := by
    intro h0; have h01 := congr_fun (congr_fun h0 0) 1
    rw [qLLRHS_pauliX_single_zero_apply_zero_one (1 / 2), Matrix.zero_apply] at h01
    have him := congr_arg Complex.im h01; simp at him
  exact ⟨hH, hρ₀, hsol, hrhs_ne, neg_ne_zero.mpr hrhs_ne,
    tendsto_ab2ErroneousWeights_qLL_step_error hsol⟩
end ErroneousAB2

/-! ### 5. Repaired Two-Step Adams–Bashforth Method (`b_1 = 3/2`, `b_2 = -1/2`) -/

section RepairedAB2

/-- Repaired $2$-step explicit Adams–Bashforth lag-weight vector
$(b_1, b_2) = (\frac{3}{2}, -\frac{1}{2})$. -/
noncomputable def ab2RepairedWeights : Fin 2 → ℝ := ![3 / 2, -1 / 2]
/-- Definitional formula for `ab2RepairedWeights`. -/
lemma ab2RepairedWeights_def : ab2RepairedWeights = ![3 / 2, -1 / 2] := by rfl
@[simp, grind =]
lemma ab2RepairedWeights_zero : ab2RepairedWeights 0 = 3 / 2 := by rfl
@[simp, grind =]
lemma ab2RepairedWeights_one : ab2RepairedWeights 1 = -1 / 2 := by rfl
/-- The explicit $2$-step Adams–Bashforth scheme with `ab2RepairedWeights` coincides with the
canonical method `LinearMultistep.ab2`. -/
theorem adamsBashforth_ab2RepairedWeights_eq_ab2 :
    LinearMultistep.adamsBashforth 2 ab2RepairedWeights = LinearMultistep.ab2 := by
  rw [ab2RepairedWeights_def, LinearMultistep.ab2_def]
/-- Sharp uniqueness of the repaired $2$-step Adams–Bashforth weights: an explicit $2$-step
Adams–Bashforth method `adamsBashforth 2 b` is consistent of order $2$ if and only if
$b = \mathrm{ab2RepairedWeights} = (\frac{3}{2}, -\frac{1}{2})$. -/
theorem isConsistentOfOrder_two_adamsBashforth_iff_eq_ab2RepairedWeights {b : Fin 2 → ℝ} :
    (LinearMultistep.adamsBashforth 2 b).IsConsistentOfOrder 2 ↔ b = ab2RepairedWeights := by
  rw [LinearMultistep.isConsistentOfOrder_two_adamsBashforth_two_iff]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun hb ↦ ?_⟩
  · ext i; fin_cases i
    · exact h0
    · exact h1
  · rw [hb]; exact ⟨ab2RepairedWeights_zero, ab2RepairedWeights_one⟩
/-- The repaired $2$-step Adams–Bashforth scheme `adamsBashforth 2 ab2RepairedWeights` is
consistent of order $2$. -/
theorem isConsistentOfOrder_two_adamsBashforth_ab2RepairedWeights :
    (LinearMultistep.adamsBashforth 2 ab2RepairedWeights).IsConsistentOfOrder 2 := by
  rw [adamsBashforth_ab2RepairedWeights_eq_ab2]; exact LinearMultistep.isConsistentOfOrder_ab2
/-- Exact leading third-order error constant $C_3 = \frac{5}{12}$ of the repaired $2$-step
Adams–Bashforth scheme. -/
theorem errorConstant_three_adamsBashforth_ab2RepairedWeights :
    (LinearMultistep.adamsBashforth 2 ab2RepairedWeights).errorConstant 3 = 5 / 12 := by
  rw [adamsBashforth_ab2RepairedWeights_eq_ab2]; exact LinearMultistep.errorConstant_ab2_three
/-- Sharpness of order $2$: the repaired $2$-step Adams–Bashforth scheme is not consistent of order
$3$. -/
theorem not_isConsistentOfOrder_three_adamsBashforth_ab2RepairedWeights :
    ¬ (LinearMultistep.adamsBashforth 2 ab2RepairedWeights).IsConsistentOfOrder 3 := by
  rw [adamsBashforth_ab2RepairedWeights_eq_ab2]
  exact LinearMultistep.not_isConsistentOfOrder_ab2_three

/-- For any exact q-LL trajectory $\rho$, one $2$-step Adams–Bashforth update with
`ab2RepairedWeights` has vanishing $h^{-1}$-scaled local truncation error
$h^{-1}(\rho_{2,\mathrm{rep}}(h) - \rho(2h)) \to 0$ as $h \to 0$ ($h \ne 0$). -/
theorem tendsto_ab2RepairedWeights_qLL_step_error_zero {n : Type*} [Fintype n]
    {hbar kappa : ℝ} {H ρ₀ : Matrix n n ℂ} {ρ : ℝ → Matrix n n ℂ}
    (hρ : IsQLLSolution hbar kappa H ρ₀ ρ) :
    Tendsto (fun h : ℝ ↦ (h : ℂ)⁻¹ •
      (LinearMultistep.adamsBashforthStep ab2RepairedWeights h (ρ h)
        ![qLLRHS hbar kappa H (ρ h), qLLRHS hbar kappa H (ρ 0)] - ρ (2 * h)))
      (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
  have hlim := tendsto_adamsBashforthStep_two_qLL_step_error ab2RepairedWeights hρ
  have hcoef : (ab2RepairedWeights 0 + ab2RepairedWeights 1 - 1 : ℝ) •
      qLLRHS hbar kappa H ρ₀ = 0 := by
    rw [ab2RepairedWeights_zero, ab2RepairedWeights_one,
      show (3 / 2 + -1 / 2 - 1 : ℝ) = 0 by norm_num, zero_smul]
  rwa [hcoef] at hlim

/-- Exact Taylor truncation defect factor $\frac{9}{4}$ for `ab2RepairedWeights` at order $p = 2$.
-/
theorem adamsBashforthDefectFactor_ab2RepairedWeights_two :
    LinearMultistep.adamsBashforthDefectFactor ab2RepairedWeights 2 = 9 / 4 := by
  rw [LinearMultistep.adamsBashforthDefectFactor_eq (by decide) ab2RepairedWeights 2,
    Fin.sum_univ_two, ab2RepairedWeights_zero, ab2RepairedWeights_one]
  simp only [Fin.val_zero, Fin.val_one, Nat.factorial]; norm_num

/-- Unconditional Banach-space $\mathcal{O}(h^2)$ global error bound for `ab2RepairedWeights`: for
any $L$-Lipschitz vector field $f : E \to E$, $C^3$ exact trajectory $y$ with
$\|y^{(3)}(s)\| \le M_{\mathrm{bound}}$ on $[0, (N + 1)h]$, and step size $h > 0$, the discrete
trajectory generated by `adamsBashforthStep ab2RepairedWeights` satisfies a global
$\mathcal{O}(h^2)$ error bound with stability rate $4 L$ and local error factor
$\frac{9}{2} M_{\mathrm{bound}} h^2$. -/
theorem ab2RepairedWeights_global_error_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {f : E → E} {L : NNReal} (hf : LipschitzWith L f)
    {y : ℝ → E} (hy : ContDiff ℝ (3 : ℕ) y)
    {ySeq : ℕ → E} {h M_bound : ℝ} (hh : 0 < h)
    (hy_ode : ∀ s ∈ Set.Icc 0 (((N + 1 : ℕ) : ℝ) * h), deriv y s = f (y s))
    (hy_bound : ∀ s ∈ Set.Icc 0 (((N + 1 : ℕ) : ℝ) * h), ‖iteratedDeriv 3 y s‖ ≤ M_bound)
    (hsol : ∀ m < N, ySeq (m + 2) = LinearMultistep.adamsBashforthStep ab2RepairedWeights h
      (ySeq (m + 1)) (fun ℓ ↦ f (ySeq (m + 1 - (ℓ : ℕ))))) :
    ∀ m ≤ N, ∀ r : Fin 2,
      ‖ySeq (m + (r : ℕ)) - y (((m + (r : ℕ) : ℕ) : ℝ) * h)‖ ≤
        Real.exp ((4 * (L : ℝ)) * (m : ℝ) * h) *
            ‖fun j : Fin 2 ↦ ySeq (j : ℕ) - y ((j : ℝ) * h)‖ +
          (9 / 2 : ℝ) * M_bound * h ^ 2 * gronwallEnvelope (4 * (L : ℝ)) ((m : ℝ) * h) := by
  have hgen := LinearMultistep.adamsBashforth_global_error_bound (k := 2) (p := 2) (N := N)
    (by decide) (by decide) isConsistentOfOrder_two_adamsBashforth_ab2RepairedWeights hf hy hh
    hy_ode hy_bound hsol
  have hB : (∑ ℓ : Fin 2, |ab2RepairedWeights ℓ|) = 2 := by
    rw [Fin.sum_univ_two, ab2RepairedWeights_zero, ab2RepairedWeights_one]; norm_num
  intro m hm r; have hr := hgen m hm r
  rw [hB, adamsBashforthDefectFactor_ab2RepairedWeights_two,
    show (2 : ℝ) * 2 * (L : ℝ) = 4 * (L : ℝ) by ring,
    show 2 * (M_bound * (9 / 4 : ℝ)) * h ^ 2 = (9 / 2 : ℝ) * M_bound * h ^ 2 by ring] at hr
  exact hr

/-- Matrix specialization of `ab2RepairedWeights_global_error_bound` on `Matrix n n ℂ` equipped
with the Frobenius norm: the repaired $2$-step Adams–Bashforth scheme achieves unconditional global
$\mathcal{O}(h^2)$ accuracy on Lipschitz matrix evolution problems. -/
theorem ab2RepairedWeights_matrix_global_error_bound
    {n : Type*} [Fintype n] [DecidableEq n]
    {N : ℕ} {f : Matrix n n ℂ → Matrix n n ℂ} {L : NNReal} (hf : LipschitzWith L f)
    {ρ : ℝ → Matrix n n ℂ} (hρ : ContDiff ℝ (3 : ℕ) ρ)
    {ρSeq : ℕ → Matrix n n ℂ} {h M_bound : ℝ} (hh : 0 < h)
    (hρ_ode : ∀ s ∈ Set.Icc 0 (((N + 1 : ℕ) : ℝ) * h), deriv ρ s = f (ρ s))
    (hρ_bound : ∀ s ∈ Set.Icc 0 (((N + 1 : ℕ) : ℝ) * h), ‖iteratedDeriv 3 ρ s‖ ≤ M_bound)
    (hsol : ∀ m < N, ρSeq (m + 2) = LinearMultistep.adamsBashforthStep ab2RepairedWeights h
      (ρSeq (m + 1)) (fun ℓ ↦ f (ρSeq (m + 1 - (ℓ : ℕ))))) :
    ∀ m ≤ N, ∀ r : Fin 2,
      ‖ρSeq (m + (r : ℕ)) - ρ (((m + (r : ℕ) : ℕ) : ℝ) * h)‖ ≤
        Real.exp ((4 * (L : ℝ)) * (m : ℝ) * h) *
            ‖fun j : Fin 2 ↦ ρSeq (j : ℕ) - ρ ((j : ℝ) * h)‖ +
          (9 / 2 : ℝ) * M_bound * h ^ 2 * gronwallEnvelope (4 * (L : ℝ)) ((m : ℝ) * h) :=
  ab2RepairedWeights_global_error_bound hf hρ hh hρ_ode hρ_bound hsol
end RepairedAB2
end Papers.arxiv_2508_21200
