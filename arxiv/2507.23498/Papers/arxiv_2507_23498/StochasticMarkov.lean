module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason J. Bramburger, "On the lattice
   property of the Koopman operator spectrum", arXiv:2507.23498 (v1),
   https://arxiv.org/abs/2507.23498. Original paper copyright (c) 2025 Jason J. Bramburger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Dynamics.KoopmanOperator.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2507_23498.Basic
public import Papers.arxiv_2507_23498.Defs
public import TauCeti.LinearAlgebra.Eigenspace.Matrix
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Stochastic Koopman Operators and Finite Markov Chains

Formalizes Section 2 (`(2.1)`–`(2.3)`) of Jason J. Bramburger,
*On the lattice property of the Koopman operator spectrum* (`arXiv:2507.23498v1`), inside
`namespace Papers.arxiv_2507_23498`:

1. **General measurable-space & Markov-chain stochastic Koopman operators (`(2.1)`)**:
   the Markov-kernel operator `kernelKoopman` (`x ↦ ∫ y, f y ∂(κ x)`), constant preservation,
   sup-norm contractivity, Dirac determinism (`Kernel.id`), compatibility with
   `Matrix.rowStochastic.toKernel` (`markovKernelKoopman`), the one-step Dirac expectation
   `integral_eval_one_markovChainLaw_dirac`, the conditional expectation identity
   `condExp_eval_succ_markovChainLaw` (`𝔼[f(x_{n+1}) | x_n] = (kernelKoopman κ f)(x_n)` a.e.),
   and the bridges `stochasticKoopman_eq_kernelKoopman` and `condExp_stochasticKoopman` to
   `MeasureTheory.stochasticKoopman` on bounded continuous observables `M →ᵇ ℂ`.
2. **Finite Markov kernel operator (`(2.2)`) and `L² ≃ ℂ^m` bridge**:
   transition-probability identities `markovChainLaw_transition_prob` and
   `cond_markovChainLaw_transition_prob` (`p_{i,j} = ℙ(x_{n+1} = j | x_n = i)`), conditional
   expectation bridges `condExp_markovChainLaw_eq_markovKernelKoopman` and
   `condExp_markovChainLaw_eq_markovKernelKoopman_mulVec`, the finite matrix-vector law
   `(K f)(i) = (P *ᵥ f)(i)`, constant preservation, contractivity, `Lp ℂ 2 μ ≃ₗ[ℂ] (Fin m → ℂ)`,
   and the continuous linear operator `markovKernelKoopmanL2CLM` on `Lp ℂ 2 μ`.
3. **Spectral theory of row-stochastic matrices and $L^2(\mu)$ Markov Koopman operators**:
   exact equality `spectrum ℂ (markovKernelKoopmanL2CLM μ hsupp P) = spectrum ℂ P_ℂ`, equivalence
   with matrix eigenvalues, spectral finiteness, `1 ∈ σ(P)`, and Gershgorin bound `‖c‖ ≤ 1`.
4. **Sharp non-lattice criterion (line 155 repaired)**:
   if a finite row-stochastic matrix has an eigenvalue `c ≠ 0` with `‖c‖ ≠ 1`, then its
   spectrum cannot be multiplicatively closed (`∃ r ≥ 1, c ^ r ∉ spectrum ℂ`).
5. **Example `(2.3)`**:
   the two-state Markov transition matrix `[[9 / 10, 1 / 10], [1 / 2, 1 / 2]]` has spectrum
   `{2 / 5, 1}` (both as a matrix and as the $L^2(\mu)$ stochastic Koopman operator), which is not
   closed under multiplication (`(2 / 5) * (2 / 5) = 4 / 25 ∉ σ`).

## Main declarations (in `Papers.arxiv_2507_23498`)

- `kernelKoopman`, `kernelKoopman_const`, `norm_kernelKoopman_apply_le`, `kernelKoopman_id`,
  `kernelKoopman_toKernel`, `integral_eval_one_markovChainLaw_dirac`,
  `condExp_eval_succ_markovChainLaw`, `stochasticKoopman_eq_kernelKoopman`,
  `condExp_stochasticKoopman`.
- `markovChainLaw_transition_prob`, `cond_markovChainLaw_transition_prob`,
  `condExp_markovChainLaw_eq_markovKernelKoopman`,
  `condExp_markovChainLaw_eq_markovKernelKoopman_mulVec`,
  `markovKernelKoopman_eq_mulVec`, `markovKernelKoopman_const`,
  `norm_markovKernelKoopman_apply_le`, `markovKernelKoopman_one`,
  `lpFinLinearEquiv`, `lpFinLinearEquiv_apply`, `lpFinLinearEquiv_symm_apply`,
  `markovKernelKoopmanL2CLM`, `lpFinLinearEquiv_markovKernelKoopmanL2CLM`.
- `spectrum_markovKernelKoopmanL2CLM`, `markovMatrix_mem_spectrum_iff_eigenpair`,
  `markovMatrix_spectrum_eq_toLin`, `markovMatrix_finite_spectrum`,
  `one_mem_spectrum_markovMatrix`, `norm_le_one_of_mem_spectrum_markovMatrix`.
- `not_mul_closed_spectrum_markovMatrix_of_ne_zero_of_norm_ne_one`,
  `not_mul_closed_spectrum_markovKernelKoopmanL2CLM_of_ne_zero_of_norm_ne_one`.
- `spectrum_koopmanExampleMarkovMat`, `not_mul_closed_spectrum_koopmanExampleMarkovMat`,
  `not_mul_closed_spectrum_koopmanExampleMarkovMatL2`.

## Source correspondence

Corresponds to `KoopSpec.tex` (`arXiv:2507.23498v1`):

- Section 2, Eq. `(2.1)` (lines 142–146): `kernelKoopman`, `kernelKoopman_const`,
  `norm_kernelKoopman_apply_le`, `kernelKoopman_id`, `integral_eval_one_markovChainLaw_dirac`,
  `condExp_eval_succ_markovChainLaw`, `stochasticKoopman_eq_kernelKoopman`, and
  `condExp_stochasticKoopman` (bridging to `MeasureTheory.stochasticKoopman` in
  `PaperLib.Dynamics.KoopmanOperator.Basic`).
- Section 2, Example 2.1 & Eq. `(2.2)` (lines 148–154): `kernelKoopman_toKernel`,
  `markovChainLaw_transition_prob`, `cond_markovChainLaw_transition_prob`,
  `condExp_markovChainLaw_eq_markovKernelKoopman`,
  `condExp_markovChainLaw_eq_markovKernelKoopman_mulVec`, `markovKernelKoopman_eq_mulVec`,
  `lpFinLinearEquiv`, `markovKernelKoopmanL2CLM`, `lpFinLinearEquiv_markovKernelKoopmanL2CLM`,
  `spectrum_markovKernelKoopmanL2CLM`, `markovMatrix_mem_spectrum_iff_eigenpair`,
  `markovMatrix_spectrum_eq_toLin`, `markovMatrix_finite_spectrum`,
  `one_mem_spectrum_markovMatrix`, `norm_le_one_of_mem_spectrum_markovMatrix`.
- Section 2, sharp non-lattice criterion (line 155 repaired):
  `not_mul_closed_spectrum_markovMatrix_of_ne_zero_of_norm_ne_one`,
  `not_mul_closed_spectrum_markovKernelKoopmanL2CLM_of_ne_zero_of_norm_ne_one`.
- Section 2, Eq. `(2.3)` (lines 156–162): `spectrum_koopmanExampleMarkovMat`,
  `not_mul_closed_spectrum_koopmanExampleMarkovMat`,
  `not_mul_closed_spectrum_koopmanExampleMarkovMatL2`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2507_23498/Counterexamples.lean` for
the `λ = 0` omission in the literal non-lattice criterion at line 155 (`[[1, 0], [1, 0]]`).
-/

public section

namespace Papers.arxiv_2507_23498

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ComplexConjugate ENNReal NNReal

/-! ### 1. General kernel & Markov-chain stochastic Koopman operator (`(2.1)`) -/

section GeneralStochasticKoopman

/-- **Eq. `(2.1)` Markov-kernel form**: for a transition kernel `κ : Kernel M M` on a
measurable space `M`, the discrete-time stochastic Koopman operator acts on observables
`f : M → ℂ` by `x ↦ ∫ y, f y ∂(κ x)`. -/
noncomputable def kernelKoopman {M : Type*} [MeasurableSpace M]
    (κ : Kernel M M) (f : M → ℂ) (x : M) : ℂ :=
  ∫ y, f y ∂(κ x)

/-- Definitional expansion of `kernelKoopman`. -/
lemma kernelKoopman_def {M : Type*} [MeasurableSpace M]
    (κ : Kernel M M) (f : M → ℂ) :
    kernelKoopman κ f = fun x ↦ ∫ y, f y ∂(κ x) := by
  rfl

/-- Pointwise evaluation of `kernelKoopman`. -/
@[simp, grind =]
lemma kernelKoopman_apply {M : Type*} [MeasurableSpace M]
    (κ : Kernel M M) (f : M → ℂ) (x : M) :
    kernelKoopman κ f x = ∫ y, f y ∂(κ x) := by
  rfl

/-- Any Markov kernel fixes constant observables under `kernelKoopman`. -/
theorem kernelKoopman_const {M : Type*} [MeasurableSpace M]
    (κ : Kernel M M) [IsMarkovKernel κ] (c : ℂ) :
    kernelKoopman κ (fun _ ↦ c) = fun _ ↦ c := by
  ext x
  rw [kernelKoopman_apply, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul]

/-- Pointwise sup-norm contractivity of `kernelKoopman` for a Markov kernel. -/
theorem norm_kernelKoopman_apply_le {M : Type*} [MeasurableSpace M]
    (κ : Kernel M M) [IsMarkovKernel κ] {f : M → ℂ} {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) (x : M) :
    ‖kernelKoopman κ f x‖ ≤ C := by
  rw [kernelKoopman_apply]
  calc ‖∫ y, f y ∂(κ x)‖
      ≤ C * (κ x).real Set.univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall hC)
    _ = C := by rw [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]

/-- Deterministic specialization: the identity Markov kernel `Kernel.id` fixes every strongly
measurable observable. -/
theorem kernelKoopman_id {M : Type*} [MeasurableSpace M] {f : M → ℂ}
    (hf : StronglyMeasurable f) :
    kernelKoopman (Kernel.id : Kernel M M) f = f := by
  ext x
  rw [kernelKoopman_apply, Kernel.id_apply, integral_dirac' f x hf]

/-- Compatibility with finite-state Markov matrices: `kernelKoopman` of
`Matrix.rowStochastic.toKernel P` agrees identically with `markovKernelKoopman P`. -/
theorem kernelKoopman_toKernel {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Matrix.rowStochastic ℝ≥0 α) (f : α → ℂ) :
    kernelKoopman (Matrix.rowStochastic.toKernel P) f = markovKernelKoopman P f := by
  ext i
  rw [kernelKoopman_apply, markovKernelKoopman_apply]

/-- One-step expectation identity for a Markov chain started deterministically at `x`:
`𝔼_x[f(x₁)] = (kernelKoopman κ f)(x)`. -/
theorem integral_eval_one_markovChainLaw_dirac {M : Type*} [MeasurableSpace M]
    (κ : Kernel M M) [IsMarkovKernel κ] {f : M → ℂ} (hf : StronglyMeasurable f) (x : M) :
    ∫ w : ℕ → M, f (w 1) ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x) κ) =
      kernelKoopman κ f x := by
  have heval1 : Measurable (fun w : ℕ → M ↦ w 1) := measurable_pi_apply 1
  calc ∫ w : ℕ → M, f (w 1) ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x) κ)
      = ∫ y, f y ∂((TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).map
          fun w ↦ w 1) :=
        (integral_map heval1.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ y, f y ∂(κ ∘ₘ Measure.dirac x) := by
        rw [TauCeti.Probability.markovChainLaw_map_eval_succ (Measure.dirac x) κ 0,
          TauCeti.Probability.markovChainLaw_map_eval_zero (Measure.dirac x) κ]
    _ = kernelKoopman κ f x := by
        rw [Measure.dirac_bind (Kernel.measurable κ), kernelKoopman_apply]

/-- **Eq. `(2.1)` conditional expectation law**: for a Markov chain `(x_n)` with finite initial
distribution `ν` and transition kernel `κ`, the conditional expectation of `f(x_{n+1})` given `x_n`
equals `(kernelKoopman κ f)(x_n)` almost everywhere. -/
theorem condExp_eval_succ_markovChainLaw {M : Type*} [MeasurableSpace M]
    (ν : Measure M) [IsFiniteMeasure ν] (κ : Kernel M M) [IsMarkovKernel κ]
    (n : ℕ) {f : M → ℂ} (hf : StronglyMeasurable f)
    (hf_int : Integrable (fun w : ℕ → M ↦ f (w (n + 1)))
      (TauCeti.Probability.markovChainLaw ν κ)) :
    (TauCeti.Probability.markovChainLaw ν κ)[fun w : ℕ → M ↦ f (w (n + 1)) |
      MeasurableSpace.comap (fun w : ℕ → M ↦ w n) inferInstance] =ᵐ[
        TauCeti.Probability.markovChainLaw ν κ]
      fun w ↦ kernelKoopman κ f (w n) := by
  set P := TauCeti.Probability.markovChainLaw ν κ
  have hm₁₂ : MeasurableSpace.comap (fun w : ℕ → M ↦ w n) inferInstance ≤
      Filtration.piLE (X := fun _ : ℕ ↦ M) n :=
    Measurable.comap_le (Filtration.adapted_piLE (X := fun _ : ℕ ↦ M) n)
  have hm₂ : Filtration.piLE (X := fun _ : ℕ ↦ M) n ≤ MeasurableSpace.pi :=
    (Filtration.piLE (X := fun _ : ℕ ↦ M)).le n
  let g : (ℕ → M) → ℂ := fun y ↦ f (y 1)
  have hg_sm : StronglyMeasurable g := hf.comp_measurable (measurable_pi_apply 1)
  have hcomp : (fun w : ℕ → M ↦ g ((TauCeti.Probability.shift M)^[n] w)) =
      fun w ↦ f (w (n + 1)) := by
    funext w
    dsimp [g]
    rw [TauCeti.Probability.shift_iterate_apply, Nat.add_comm 1 n]
  have hshift_law : P.map (TauCeti.Probability.shift M)^[n] =
      TauCeti.Probability.markovChainLaw ((κ ^ n : Kernel M M) ∘ₘ ν) κ :=
    Measure.markovChainLaw_map_shift_iterate ν κ n
  have hg_int : Integrable g
      (TauCeti.Probability.markovChainLaw ((κ ^ n : Kernel M M) ∘ₘ ν) κ) := by
    rw [← hshift_law]
    refine (integrable_map_measure hg_sm.aestronglyMeasurable
      (TauCeti.Probability.measurable_shift_iterate n).aemeasurable).mpr ?_
    simpa only [Function.comp_def, hcomp] using hf_int
  have h_piLE : P[fun w : ℕ → M ↦ f (w (n + 1)) | Filtration.piLE n] =ᵐ[P]
      fun w ↦ kernelKoopman κ f (w n) := by
    have hmarkov := Measure.condExp_shift_iterate_markovChainLaw ν κ n hg_int
    simp_rw [hcomp] at hmarkov
    filter_upwards [hmarkov] with w hw
    rw [hw]
    exact integral_eval_one_markovChainLaw_dirac κ hf (w n)
  have h_tower : P[P[fun w : ℕ → M ↦ f (w (n + 1)) | Filtration.piLE n] |
        MeasurableSpace.comap (fun w : ℕ → M ↦ w n) inferInstance] =ᵐ[P]
      P[fun w : ℕ → M ↦ f (w (n + 1)) |
        MeasurableSpace.comap (fun w : ℕ → M ↦ w n) inferInstance] :=
    condExp_condExp_of_le hm₁₂ hm₂
  have h_congr : P[P[fun w : ℕ → M ↦ f (w (n + 1)) | Filtration.piLE n] |
        MeasurableSpace.comap (fun w : ℕ → M ↦ w n) inferInstance] =ᵐ[P]
      P[fun w : ℕ → M ↦ kernelKoopman κ f (w n) |
        MeasurableSpace.comap (fun w : ℕ → M ↦ w n) inferInstance] :=
    condExp_congr_ae h_piLE
  have hk_sm : StronglyMeasurable[MeasurableSpace.comap (fun w : ℕ → M ↦ w n) inferInstance]
      (fun w : ℕ → M ↦ kernelKoopman κ f (w n)) := by
    have hker : StronglyMeasurable (kernelKoopman κ f) := by
      rw [kernelKoopman_def]
      exact hf.integral_kernel (κ := κ)
    exact hker.comp_measurable (comap_measurable _)
  have hk_int : Integrable (fun w : ℕ → M ↦ kernelKoopman κ f (w n)) P :=
    integrable_condExp.congr h_piLE
  have h_self : P[fun w : ℕ → M ↦ kernelKoopman κ f (w n) |
        MeasurableSpace.comap (fun w : ℕ → M ↦ w n) inferInstance] =
      fun w ↦ kernelKoopman κ f (w n) :=
    condExp_of_stronglyMeasurable (hm₁₂.trans hm₂) hk_sm hk_int
  exact h_tower.symm.trans (h_congr.trans (EventuallyEq.of_eq h_self))

/-- Compatibility of `MeasureTheory.stochasticKoopman` on `M →ᵇ ℂ` with `kernelKoopman`:
whenever a transition kernel `κ` satisfies `κ x = P.map (fun ω ↦ step ω x)` for each `x`,
`MeasureTheory.stochasticKoopman P step hf_cont hf_meas φ x = kernelKoopman κ (fun y ↦ φ y) x`. -/
theorem stochasticKoopman_eq_kernelKoopman {M Ω : Type*}
    [TopologicalSpace M] [FirstCountableTopology M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (step : Ω → M → M)
    (hf_cont : ∀ ω, Continuous (step ω)) (hf_meas : ∀ x, Measurable (fun ω ↦ step ω x))
    (κ : Kernel M M) (hκ : ∀ x, κ x = P.map (fun ω ↦ step ω x))
    (φ : M →ᵇ ℂ) (x : M) :
    MeasureTheory.stochasticKoopman P step hf_cont hf_meas φ x =
      kernelKoopman κ (fun y ↦ φ y) x := by
  rw [MeasureTheory.stochasticKoopman_apply, kernelKoopman_apply, hκ x]
  exact (integral_map (hf_meas x).aemeasurable
    φ.continuous.stronglyMeasurable.aestronglyMeasurable).symm

/-- **Eq. `(2.1)` conditional expectation for `MeasureTheory.stochasticKoopman`**: for a Markov
chain `(x_n)` whose transition kernel `κ` is the pushforward law `P.map (step · x)` of a random
map `(Ω, P, step)`, the conditional expectation of `φ(x_{n+1})` given `x_n` agrees almost
everywhere with `(MeasureTheory.stochasticKoopman P step hf_cont hf_meas φ)(x_n)`. -/
theorem condExp_stochasticKoopman {M Ω : Type*}
    [TopologicalSpace M] [FirstCountableTopology M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (step : Ω → M → M)
    (hf_cont : ∀ ω, Continuous (step ω)) (hf_meas : ∀ x, Measurable (fun ω ↦ step ω x))
    (ν : Measure M) [IsFiniteMeasure ν] (κ : Kernel M M) [IsMarkovKernel κ]
    (hκ : ∀ x, κ x = P.map (fun ω ↦ step ω x)) (n : ℕ) (φ : M →ᵇ ℂ) :
    (TauCeti.Probability.markovChainLaw ν κ)[fun w : ℕ → M ↦ φ (w (n + 1)) |
      MeasurableSpace.comap (fun w : ℕ → M ↦ w n) inferInstance] =ᵐ[
        TauCeti.Probability.markovChainLaw ν κ]
      fun w ↦ MeasureTheory.stochasticKoopman P step hf_cont hf_meas φ (w n) := by
  have hφ_sm : StronglyMeasurable (fun y : M ↦ φ y) := φ.continuous.stronglyMeasurable
  have hφ_int : Integrable (fun w : ℕ → M ↦ φ (w (n + 1)))
      (TauCeti.Probability.markovChainLaw ν κ) :=
    Integrable.of_bound
      (hφ_sm.comp_measurable (measurable_pi_apply (n + 1))).aestronglyMeasurable ‖φ‖
      (Eventually.of_forall fun w ↦ φ.norm_coe_le_norm (w (n + 1)))
  filter_upwards [condExp_eval_succ_markovChainLaw ν κ n hφ_sm hφ_int] with w hw
  rw [hw, stochasticKoopman_eq_kernelKoopman P step hf_cont hf_meas κ hκ φ (w n)]

end GeneralStochasticKoopman

/-! ### 2. Finite Markov kernel Koopman operator (`(2.2)`) and `L² ≃ ℂ^m` bridge -/

section FiniteMarkovOperator

/-- **Transition probability identity in Example 2.1**: for a finite-state Markov chain `(x_n)`
with transition matrix `P : Matrix.rowStochastic ℝ≥0 α`, the joint event `{x_n = i} ∩ {x_{n+1} = j}`
has measure `P i j * ℙ(x_n = i)`. -/
theorem markovChainLaw_transition_prob {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [SFinite ν] (P : Matrix.rowStochastic ℝ≥0 α)
    (n : ℕ) (i j : α) :
    TauCeti.Probability.markovChainLaw ν (Matrix.rowStochastic.toKernel P)
        ({w : ℕ → α | w n = i} ∩ {w : ℕ → α | w (n + 1) = j}) =
      (P.val i j : ℝ≥0∞) *
        TauCeti.Probability.markovChainLaw ν (Matrix.rowStochastic.toKernel P)
          {w : ℕ → α | w n = i} := by
  have hB : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ α) n] {w : ℕ → α | w n = i} :=
    (measurableSet_singleton i).preimage (Filtration.adapted_piLE (X := fun _ : ℕ ↦ α) n)
  have hC : MeasurableSet ({j} : Set α) := measurableSet_singleton j
  have hset : ({w : ℕ → α | w n = i} ∩ {w : ℕ → α | w (n + 1) = j}) =
      {w : ℕ → α | w n = i} ∩ (fun w : ℕ → α ↦ w (n + 1)) ⁻¹' {j} := rfl
  rw [hset, Measure.markovChainLaw_inter_preimage_eval_succ ν (Matrix.rowStochastic.toKernel P)
    n hB hC]
  have hcongr : ∀ w ∈ {w : ℕ → α | w n = i},
      Matrix.rowStochastic.toKernel P (w n) {j} = (P.val i j : ℝ≥0∞) := by
    intro w hw
    rw [Set.mem_ofPred_eq] at hw
    rw [hw, Matrix.rowStochastic.toKernel_apply_singleton]
  rw [setLIntegral_congr_fun (Filtration.le _ n _ hB) hcongr, setLIntegral_const]

/-- **Conditional transition probability `p_{i,j} = ℙ(x_{n+1} = j | x_n = i)` in Example 2.1**:
whenever `{x_n = i}` has nonzero measure, conditioning `markovChainLaw ν (toKernel P)` on
`{x_n = i}` assigns mass `P i j` to `{x_{n+1} = j}`. -/
theorem cond_markovChainLaw_transition_prob {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsFiniteMeasure ν] (P : Matrix.rowStochastic ℝ≥0 α)
    (n : ℕ) {i : α}
    (hpos : TauCeti.Probability.markovChainLaw ν (Matrix.rowStochastic.toKernel P)
      {w : ℕ → α | w n = i} ≠ 0) (j : α) :
    ((TauCeti.Probability.markovChainLaw ν (Matrix.rowStochastic.toKernel P))[|
        {w : ℕ → α | w n = i}] {w : ℕ → α | w (n + 1) = j}) = (P.val i j : ℝ≥0∞) := by
  have hB : MeasurableSet {w : ℕ → α | w n = i} :=
    (measurableSet_singleton i).preimage (measurable_pi_apply n)
  rw [ProbabilityTheory.cond_apply hB, markovChainLaw_transition_prob ν P n i j,
    mul_left_comm, ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), mul_one]

/-- **Eq. `(2.2)`**: the Markov kernel conditional expectation `markovKernelKoopman P f i`
equals the matrix-vector product `(P *ᵥ f) i`. -/
theorem markovKernelKoopman_eq_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Matrix.rowStochastic ℝ≥0 α) (f : α → ℂ) (i : α) :
    markovKernelKoopman P f i =
      ((P.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ)) *ᵥ f) i := by
  rw [markovKernelKoopman_apply, integral_fintype Integrable.of_finite, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [measureReal_def, Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal,
    Complex.real_smul, Matrix.map_apply]

/-- **Bridge from Eq. `(2.1)` to `markovKernelKoopman`**: for any finite-state Markov chain `(x_n)`
with transition matrix `P : Matrix.rowStochastic ℝ≥0 α`, the conditional expectation
`𝔼[f(x_{n+1}) | x_n]` equals `(markovKernelKoopman P f)(x_n)` almost everywhere. -/
theorem condExp_markovChainLaw_eq_markovKernelKoopman {α : Type*} [Fintype α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsFiniteMeasure ν] (P : Matrix.rowStochastic ℝ≥0 α)
    (n : ℕ) (f : α → ℂ) :
    (TauCeti.Probability.markovChainLaw ν (Matrix.rowStochastic.toKernel P))[
        fun w : ℕ → α ↦ f (w (n + 1)) |
        MeasurableSpace.comap (fun w : ℕ → α ↦ w n) inferInstance] =ᵐ[
          TauCeti.Probability.markovChainLaw ν (Matrix.rowStochastic.toKernel P)]
      fun w ↦ markovKernelKoopman P f (w n) := by
  have hf_sm : StronglyMeasurable f := (measurable_of_finite f).stronglyMeasurable
  have hf_int : Integrable (fun w : ℕ → α ↦ f (w (n + 1)))
      (TauCeti.Probability.markovChainLaw ν (Matrix.rowStochastic.toKernel P)) :=
    Integrable.of_bound
      (hf_sm.comp_measurable (measurable_pi_apply (n + 1))).aestronglyMeasurable
      (∑ j : α, ‖f j‖) (Eventually.of_forall fun w ↦
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (w (n + 1))))
  filter_upwards [condExp_eval_succ_markovChainLaw ν (Matrix.rowStochastic.toKernel P) n hf_sm
    hf_int] with w hw
  rw [hw, kernelKoopman_toKernel]

/-- **Bridge from Eq. `(2.1)` to Eq. `(2.2)`**: for any finite-state Markov chain `(x_n)` with
transition matrix `P : Matrix.rowStochastic ℝ≥0 α`, the conditional expectation
`𝔼[f(x_{n+1}) | x_n]` equals `(P *ᵥ f)(x_n)` almost everywhere. -/
theorem condExp_markovChainLaw_eq_markovKernelKoopman_mulVec {α : Type*} [Fintype α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsFiniteMeasure ν] (P : Matrix.rowStochastic ℝ≥0 α)
    (n : ℕ) (f : α → ℂ) :
    (TauCeti.Probability.markovChainLaw ν (Matrix.rowStochastic.toKernel P))[
        fun w : ℕ → α ↦ f (w (n + 1)) |
        MeasurableSpace.comap (fun w : ℕ → α ↦ w n) inferInstance] =ᵐ[
          TauCeti.Probability.markovChainLaw ν (Matrix.rowStochastic.toKernel P)]
      fun w ↦ ((P.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ)) *ᵥ f) (w n) := by
  filter_upwards [condExp_markovChainLaw_eq_markovKernelKoopman ν P n f] with w hw
  rw [hw, markovKernelKoopman_eq_mulVec]

/-- Constant observables are fixed by `markovKernelKoopman`. -/
theorem markovKernelKoopman_const {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Matrix.rowStochastic ℝ≥0 α) (c : ℂ) :
    markovKernelKoopman P (fun _ ↦ c) = fun _ ↦ c := by
  ext i
  rw [markovKernelKoopman_apply, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul]

/-- Pointwise sup-norm contractivity of `markovKernelKoopman`. -/
theorem norm_markovKernelKoopman_apply_le {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Matrix.rowStochastic ℝ≥0 α) {f : α → ℂ} {C : ℝ} (hC : ∀ j, ‖f j‖ ≤ C) (i : α) :
    ‖markovKernelKoopman P f i‖ ≤ C := by
  rw [markovKernelKoopman_apply]
  calc ‖∫ j, f j ∂(Matrix.rowStochastic.toKernel P i)‖
      ≤ C * (Matrix.rowStochastic.toKernel P i).real Set.univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall hC)
    _ = C := by rw [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]

/-- Deterministic identity transition matrix `1` acts as the identity on observables. -/
theorem markovKernelKoopman_one {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℂ) :
    markovKernelKoopman (1 : Matrix.rowStochastic ℝ≥0 α) f = f := by
  ext i
  rw [markovKernelKoopman_apply, Matrix.rowStochastic.toKernel_one,
    ProbabilityTheory.Kernel.id_apply, integral_dirac _ i]

/-- Explicit `ℂ`-linear isomorphism `Lp ℂ 2 μ ≃ₗ[ℂ] (Fin m → ℂ)` for any full-support finite
measure `μ` on `Fin m`, formalizing `L^2(M, μ) ≅ ℂ^m` (`line 149`). -/
noncomputable def lpFinLinearEquiv {m : ℕ} (μ : Measure (Fin m)) [IsFiniteMeasure μ]
    (hsupp : ∀ i : Fin m, μ {i} ≠ 0) : Lp ℂ 2 μ ≃ₗ[ℂ] (Fin m → ℂ) := by
  refine LinearEquiv.ofBijective
    { toFun := fun φ i ↦ ⇑φ i
      map_add' := fun φ ψ ↦ funext fun i ↦ by
        by_contra hne
        exact hsupp i (measure_mono_null (fun x hx ↦ by subst hx; exact hne)
          (ae_iff.mp (Lp.coeFn_add φ ψ)))
      map_smul' := fun c φ ↦ funext fun i ↦ by
        by_contra hne
        exact hsupp i (measure_mono_null (fun x hx ↦ by subst hx; exact hne)
          (ae_iff.mp (Lp.coeFn_smul c φ))) } ⟨?_, ?_⟩
  · intro φ ψ hfg
    refine Lp.ext_iff.mpr (EventuallyEq.of_eq hfg)
  · intro f
    have hf_mem : MemLp f 2 μ :=
      MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable
        (∑ j : Fin m, ‖f j‖) (Eventually.of_forall fun j ↦
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j))
    refine ⟨hf_mem.toLp f, funext fun i ↦ ?_⟩
    by_contra hne
    exact hsupp i (measure_mono_null (fun x hx ↦ by subst hx; exact hne)
      (ae_iff.mp hf_mem.coeFn_toLp))

/-- Evaluation of `lpFinLinearEquiv`: `(lpFinLinearEquiv μ hsupp φ) i = (φ : Fin m → ℂ) i`. -/
@[simp]
theorem lpFinLinearEquiv_apply {m : ℕ} (μ : Measure (Fin m)) [IsFiniteMeasure μ]
    (hsupp : ∀ i : Fin m, μ {i} ≠ 0) (φ : Lp ℂ 2 μ) (i : Fin m) :
    lpFinLinearEquiv μ hsupp φ i = (φ : Fin m → ℂ) i := by
  rfl

/-- Evaluation of `(lpFinLinearEquiv μ hsupp).symm`: as an `L²` function, its coordinate values
agree with `f : Fin m → ℂ`. -/
@[simp]
theorem lpFinLinearEquiv_symm_apply {m : ℕ} (μ : Measure (Fin m)) [IsFiniteMeasure μ]
    (hsupp : ∀ i : Fin m, μ {i} ≠ 0) (f : Fin m → ℂ) (i : Fin m) :
    (((lpFinLinearEquiv μ hsupp).symm f : Lp ℂ 2 μ) : Fin m → ℂ) i = f i := by
  rw [← lpFinLinearEquiv_apply μ hsupp, LinearEquiv.apply_symm_apply]

/-- Bounded $L^2(\mu)$ stochastic Koopman operator induced by `P : Matrix.rowStochastic ℝ≥0 (Fin m)`
for any full-support finite measure `μ` on `Fin m`. -/
noncomputable def markovKernelKoopmanL2CLM {m : ℕ} (μ : Measure (Fin m)) [IsFiniteMeasure μ]
    (hsupp : ∀ i : Fin m, μ {i} ≠ 0) (P : Matrix.rowStochastic ℝ≥0 (Fin m)) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  have : FiniteDimensional ℂ (Lp ℂ 2 μ) := (lpFinLinearEquiv μ hsupp).symm.finiteDimensional
  LinearMap.toContinuousLinearMap
    { toFun := fun φ ↦
        (lpFinLinearEquiv μ hsupp).symm (markovKernelKoopman P (lpFinLinearEquiv μ hsupp φ))
      map_add' := fun φ ψ ↦ by
        rw [map_add]
        have hlin :
            markovKernelKoopman P (lpFinLinearEquiv μ hsupp φ + lpFinLinearEquiv μ hsupp ψ) =
              markovKernelKoopman P (lpFinLinearEquiv μ hsupp φ) +
                markovKernelKoopman P (lpFinLinearEquiv μ hsupp ψ) := by
          ext i
          simp only [Pi.add_apply, markovKernelKoopman_eq_mulVec, mulVec_add]
        rw [hlin, map_add]
      map_smul' := fun c φ ↦ by
        rw [map_smul]
        have hlin : markovKernelKoopman P (c • lpFinLinearEquiv μ hsupp φ) =
            c • markovKernelKoopman P (lpFinLinearEquiv μ hsupp φ) := by
          ext i
          simp only [Pi.smul_apply, markovKernelKoopman_eq_mulVec, mulVec_smul]
        rw [hlin, map_smul, RingHom.id_apply] }

/-- Conjugation identity `(lpFinLinearEquiv μ hsupp) (K φ) = P *ᵥ lpFinLinearEquiv μ hsupp φ`
showing that `markovKernelKoopmanL2CLM` acts identically to `Matrix.toLin' P_ℂ`. -/
@[simp]
theorem lpFinLinearEquiv_markovKernelKoopmanL2CLM {m : ℕ} (μ : Measure (Fin m))
    [IsFiniteMeasure μ] (hsupp : ∀ i : Fin m, μ {i} ≠ 0)
    (P : Matrix.rowStochastic ℝ≥0 (Fin m)) (φ : Lp ℂ 2 μ) :
    lpFinLinearEquiv μ hsupp (markovKernelKoopmanL2CLM μ hsupp P φ) =
      (P.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ)) *ᵥ lpFinLinearEquiv μ hsupp φ := by
  ext i
  have : FiniteDimensional ℂ (Lp ℂ 2 μ) := (lpFinLinearEquiv μ hsupp).symm.finiteDimensional
  dsimp only [markovKernelKoopmanL2CLM]
  rw [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.apply_symm_apply, markovKernelKoopman_eq_mulVec]

end FiniteMarkovOperator

/-! ### 3. Spectral characterization, Gershgorin bound, and sharp non-lattice criterion -/

section MarkovSpectrum

/-- Spectrum-eigenvalue equivalence for a finite row-stochastic transition matrix. -/
theorem markovMatrix_mem_spectrum_iff_eigenpair {m : ℕ} (P : Matrix.rowStochastic ℝ≥0 (Fin m))
    (c : ℂ) :
    c ∈ spectrum ℂ (P.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ)) ↔
      ∃ v : Fin m → ℂ, v ≠ 0 ∧ (P.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ)) *ᵥ v = c • v :=
  Matrix.mem_spectrum_iff_exists_mulVec_eq_smul

/-- Spectrum of `Matrix.toLin'` coincides with the matrix spectrum of `P`. -/
theorem markovMatrix_spectrum_eq_toLin {m : ℕ} (P : Matrix.rowStochastic ℝ≥0 (Fin m)) :
    spectrum ℂ (Matrix.toLin' (P.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ))) =
      spectrum ℂ (P.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ)) :=
  Matrix.spectrum_toLin' _

/-- Exact identification of the $L^2(\mu)$ stochastic Koopman spectrum with the matrix spectrum
of `P` for any full-support finite measure `μ` on `Fin m` (`line 153`). -/
theorem spectrum_markovKernelKoopmanL2CLM {m : ℕ} (μ : Measure (Fin m)) [IsFiniteMeasure μ]
    (hsupp : ∀ i : Fin m, μ {i} ≠ 0) (P : Matrix.rowStochastic ℝ≥0 (Fin m)) :
    spectrum ℂ (markovKernelKoopmanL2CLM μ hsupp P) =
      spectrum ℂ (P.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ)) := by
  let A : Matrix (Fin m) (Fin m) ℂ := P.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ)
  let e : Lp ℂ 2 μ ≃ₗ[ℂ] (Fin m → ℂ) := lpFinLinearEquiv μ hsupp
  let K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := markovKernelKoopmanL2CLM μ hsupp P
  have hconj : ∀ φ : Lp ℂ 2 μ, e (K φ) = Matrix.toLin' A (e φ) := fun φ ↦ by
    dsimp only [A, e, K]
    rw [lpFinLinearEquiv_markovKernelKoopmanL2CLM, Matrix.toLin'_apply]
  ext c
  rw [mem_spectrum_iff_not_bijective, markovMatrix_mem_spectrum_iff_eigenpair]
  constructor
  · intro hnb
    have hnb_lin : ¬ Function.Bijective (Matrix.toLin' A - c • (1 : Module.End ℂ (Fin m → ℂ))) := by
      intro hbij
      refine hnb ⟨fun φ₁ φ₂ hfeq ↦ e.injective ?_, fun ψ ↦ ?_⟩
      · apply hbij.1
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, ← hconj]
        have hsub : K φ₁ - c • φ₁ = K φ₂ - c • φ₂ := by
          simpa only [sub_apply, smul_apply, one_apply_eq_self] using hfeq
        simpa only [map_sub, map_smul] using congrArg e hsub
      · obtain ⟨v, hv⟩ := hbij.2 (e ψ)
        refine ⟨e.symm v, ?_⟩
        apply e.injective
        simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul]
        rw [hconj, LinearEquiv.apply_symm_apply]
        simpa only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] using hv
    have hninj : ¬ Function.Injective (Matrix.toLin' A - c • (1 : Module.End ℂ (Fin m → ℂ))) :=
      fun hinj ↦ hnb_lin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    rw [injective_iff_map_eq_zero] at hninj
    push Not at hninj
    obtain ⟨v, hv_eq, hv_ne⟩ := hninj
    refine ⟨v, hv_ne, ?_⟩
    have hv' : Matrix.toLin' A v - c • v = 0 := by
      simpa only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] using hv_eq
    simpa only [Matrix.toLin'_apply] using sub_eq_zero.mp hv'
  · rintro ⟨v, hv_ne, hAv⟩
    intro hbij
    have hker : (K - c • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) (e.symm v) = 0 := by
      apply e.injective
      simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, map_zero]
      rw [hconj, LinearEquiv.apply_symm_apply, Matrix.toLin'_apply, hAv, sub_self]
    have h0 : e.symm v = 0 := hbij.1 (hker.trans (map_zero _).symm)
    exact hv_ne (by simpa using congrArg e h0)

/-- Any finite row-stochastic matrix has only finitely many eigenvalues in its spectrum. -/
theorem markovMatrix_finite_spectrum {m : ℕ} (P : Matrix.rowStochastic ℝ≥0 (Fin m)) :
    (spectrum ℂ (P.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ))).Finite :=
  Matrix.finite_spectrum _

/-- Every nonempty finite row-stochastic matrix has `1` in its complex spectrum. -/
theorem one_mem_spectrum_markovMatrix {m : ℕ} (hm : 0 < m) (P : Matrix.rowStochastic ℝ≥0 (Fin m)) :
    (1 : ℂ) ∈ spectrum ℂ (P.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ)) := by
  rw [markovMatrix_mem_spectrum_iff_eigenpair]
  refine ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congr_fun h0 ⟨0, hm⟩), ?_⟩
  ext i
  simp only [mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul, Matrix.map_apply]
  have hsum := Matrix.sum_row_of_mem_rowStochastic P.property i
  have hcast : (∑ j : Fin m, ((P.val i j : ℝ) : ℂ)) = ((∑ j : Fin m, P.val i j : ℝ≥0) : ℂ) := by
    push_cast; rfl
  rw [hcast, hsum]
  simp

/-- Gershgorin spectral disk bound: every eigenvalue `c` of a finite row-stochastic matrix
satisfies `‖c‖ ≤ 1`. -/
theorem norm_le_one_of_mem_spectrum_markovMatrix {m : ℕ} (P : Matrix.rowStochastic ℝ≥0 (Fin m))
    {c : ℂ} (hc : c ∈ spectrum ℂ (P.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ))) :
    ‖c‖ ≤ 1 := by
  let A : Matrix (Fin m) (Fin m) ℂ := P.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ)
  rw [← markovMatrix_spectrum_eq_toLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hc
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hc
  rw [Metric.mem_closedBall, dist_eq_norm] at hk
  have hrow : ∑ j : Fin m, (P.val k j : ℝ) = 1 := by
    have hsum := Matrix.sum_row_of_mem_rowStochastic P.property k
    have hcast : (∑ j : Fin m, (P.val k j : ℝ)) = ((∑ j : Fin m, P.val k j : ℝ≥0) : ℝ) := by
      push_cast; rfl
    rw [hcast, hsum, NNReal.coe_one]
  have hoff : ∑ j ∈ Finset.univ.erase k, ‖A k j‖ = 1 - (P.val k k : ℝ) := by
    have hnorm : ∀ j, ‖A k j‖ = (P.val k j : ℝ) := fun j ↦ by
      dsimp [A]
      rw [Complex.norm_real, Real.norm_of_nonneg (P.val k j).coe_nonneg]
    simp_rw [hnorm]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (P.val k j : ℝ)) (Finset.mem_univ k)] at hrow
    linarith
  have hdiag : ‖A k k‖ = (P.val k k : ℝ) := by
    dsimp [A]
    rw [Complex.norm_real, Real.norm_of_nonneg (P.val k k).coe_nonneg]
  calc ‖c‖ = ‖(c - A k k) + A k k‖ := by ring_nf
    _ ≤ ‖c - A k k‖ + ‖A k k‖ := norm_add_le _ _
    _ ≤ (1 - (P.val k k : ℝ)) + (P.val k k : ℝ) := add_le_add (hoff ▸ hk) hdiag.le
    _ = 1 := by ring

/-- **Sharp repaired non-lattice criterion (line 155)**: if a finite row-stochastic matrix `P`
admits a nonzero eigenvalue `c ≠ 0` with `‖c‖ ≠ 1` (hence `0 < ‖c‖ < 1`), then its spectrum is
not multiplicatively closed (`∃ r ≥ 1, c ^ r ∉ spectrum ℂ`). -/
theorem not_mul_closed_spectrum_markovMatrix_of_ne_zero_of_norm_ne_one {m : ℕ}
    (P : Matrix.rowStochastic ℝ≥0 (Fin m)) {c : ℂ}
    (hc_mem : c ∈ spectrum ℂ (P.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ)))
    (hc_ne : c ≠ 0) (hc_norm : ‖c‖ ≠ 1) :
    ¬ (∀ ⦃x y : ℂ⦄,
      x ∈ spectrum ℂ (P.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ)) →
      y ∈ spectrum ℂ (P.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ)) →
      x * y ∈ spectrum ℂ (P.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ))) := by
  intro hclosed
  have hc_lt : ‖c‖ < 1 :=
    lt_of_le_of_ne (norm_le_one_of_mem_spectrum_markovMatrix P hc_mem) hc_norm
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have hpow_mem : ∀ r : ℕ, c ^ (r + 1) ∈ spectrum ℂ (P.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ)) := by
    intro r
    induction r with
    | zero => simpa using hc_mem
    | succ r ih =>
      rw [pow_succ]
      exact hclosed ih hc_mem
  have hinj : Function.Injective (fun r : ℕ ↦ c ^ (r + 1)) := by
    have hlt_norm : ∀ a b : ℕ, a < b → c ^ (a + 1) = c ^ (b + 1) → False :=
      fun a b hab heq ↦ by
        have hnorm_eq : ‖c ^ (a + 1)‖ = ‖c ^ (b + 1)‖ := congrArg norm heq
        rw [norm_pow, norm_pow] at hnorm_eq
        have hpow_lt : ‖c‖ ^ (b + 1) < ‖c‖ ^ (a + 1) :=
          pow_lt_pow_right_of_lt_one₀ hc_pos hc_lt (by omega)
        linarith
    intro r s hrs
    rcases lt_trichotomy r s with hlt | rfl | hlt
    · exact False.elim (hlt_norm r s hlt hrs)
    · rfl
    · exact False.elim (hlt_norm s r hlt hrs.symm)
  have hinf : (Set.range (fun r : ℕ ↦ c ^ (r + 1))).Infinite :=
    Set.infinite_range_of_injective hinj
  exact hinf ((markovMatrix_finite_spectrum P).subset (Set.range_subset_iff.mpr hpow_mem))

/-- $L^2(\mu)$ operator version of the sharp non-lattice criterion (`line 155`): for any
full-support finite measure `μ` on `Fin m`, if `markovKernelKoopmanL2CLM μ hsupp P` has a
spectral value `c ≠ 0` with `‖c‖ ≠ 1`, its spectrum is not multiplicatively closed. -/
theorem not_mul_closed_spectrum_markovKernelKoopmanL2CLM_of_ne_zero_of_norm_ne_one {m : ℕ}
    (μ : Measure (Fin m)) [IsFiniteMeasure μ] (hsupp : ∀ i : Fin m, μ {i} ≠ 0)
    (P : Matrix.rowStochastic ℝ≥0 (Fin m)) {c : ℂ}
    (hc_mem : c ∈ spectrum ℂ (markovKernelKoopmanL2CLM μ hsupp P))
    (hc_ne : c ≠ 0) (hc_norm : ‖c‖ ≠ 1) :
    ¬ (∀ ⦃x y : ℂ⦄,
      x ∈ spectrum ℂ (markovKernelKoopmanL2CLM μ hsupp P) →
      y ∈ spectrum ℂ (markovKernelKoopmanL2CLM μ hsupp P) →
      x * y ∈ spectrum ℂ (markovKernelKoopmanL2CLM μ hsupp P)) := by
  rw [spectrum_markovKernelKoopmanL2CLM μ hsupp P] at hc_mem ⊢
  exact not_mul_closed_spectrum_markovMatrix_of_ne_zero_of_norm_ne_one P hc_mem hc_ne hc_norm

end MarkovSpectrum

/-! ### 4. Example `(2.3)`: `[[9 / 10, 1 / 10], [1 / 2, 1 / 2]]` -/

section ExampleTwoState

/-- The spectrum of the two-state transition matrix `koopmanExampleMarkovMat`
(`[[9 / 10, 1 / 10], [1 / 2, 1 / 2]]`) equals `{(2 / 5 : ℂ), 1}`. -/
theorem spectrum_koopmanExampleMarkovMat :
    spectrum ℂ (koopmanExampleMarkovMat.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ)) =
      {(2 / 5 : ℂ), 1} := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    koopmanExampleMarkovMat.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ)
  have hA00 : A 0 0 = (9 / 10 : ℂ) := by
    simp only [A, Matrix.map_apply, koopmanExampleMarkovMat_0_0]; norm_num
  have hA01 : A 0 1 = (1 / 10 : ℂ) := by
    simp only [A, Matrix.map_apply, koopmanExampleMarkovMat_0_1]; norm_num
  have hA10 : A 1 0 = (1 / 2 : ℂ) := by
    simp only [A, Matrix.map_apply, koopmanExampleMarkovMat_1_0]; norm_num
  have hA11 : A 1 1 = (1 / 2 : ℂ) := by
    simp only [A, Matrix.map_apply, koopmanExampleMarkovMat_1_1]; norm_num
  ext c
  rw [markovMatrix_mem_spectrum_iff_eigenpair]
  constructor
  · rintro ⟨v, hv_ne, hAv⟩
    have hr0 : A 0 0 * v 0 + A 0 1 * v 1 = c * v 0 := by
      simpa only [A, mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] using
        congr_fun hAv 0
    have hr1 : A 1 0 * v 0 + A 1 1 * v 1 = c * v 1 := by
      simpa only [A, mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] using
        congr_fun hAv 1
    rw [hA00, hA01] at hr0
    rw [hA10, hA11] at hr1
    have hdet0 : (c - 2 / 5) * (c - 1) * v 0 = 0 := by
      linear_combination -(c - 1 / 2) * hr0 - (1 / 10) * hr1
    have hdet1 : (c - 2 / 5) * (c - 1) * v 1 = 0 := by
      linear_combination -(1 / 2) * hr0 - (c - 9 / 10) * hr1
    have hpoly : (c - 2 / 5) * (c - 1) = 0 := by
      by_contra hne
      apply hv_ne
      ext i
      fin_cases i
      · exact (mul_eq_zero.mp hdet0).resolve_left hne
      · exact (mul_eq_zero.mp hdet1).resolve_left hne
    rcases mul_eq_zero.mp hpoly with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2)
  · intro hc
    rcases hc with rfl | rfl
    · refine ⟨![1, -5], fun h0 ↦ one_ne_zero (congr_fun h0 0), ?_⟩
      ext i
      fin_cases i <;>
        simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    · refine ⟨![1, 1], fun h0 ↦ one_ne_zero (congr_fun h0 0), ?_⟩
      ext i
      fin_cases i <;>
        simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- **Example `(2.3)` fails multiplicative closure**: `(2 / 5 : ℂ)` lies in the spectrum of
`koopmanExampleMarkovMat`, yet `(2 / 5) * (2 / 5) = 4 / 25` does not. -/
theorem not_mul_closed_spectrum_koopmanExampleMarkovMat :
    ¬ (∀ ⦃x y : ℂ⦄,
      x ∈ spectrum ℂ (koopmanExampleMarkovMat.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ)) →
      y ∈ spectrum ℂ (koopmanExampleMarkovMat.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ)) →
      x * y ∈ spectrum ℂ (koopmanExampleMarkovMat.val.map fun x : ℝ≥0 ↦ ((x : ℝ) : ℂ))) := by
  refine not_mul_closed_spectrum_markovMatrix_of_ne_zero_of_norm_ne_one koopmanExampleMarkovMat
    (c := (2 / 5 : ℂ)) ?_ (by norm_num) ?_
  · rw [spectrum_koopmanExampleMarkovMat]
    simp
  · norm_num

/-- **Example `(2.3)` on $L^2(\mu)$**: for any full-support finite measure `μ` on `Fin 2`, the
stochastic Koopman operator `markovKernelKoopmanL2CLM μ hsupp koopmanExampleMarkovMat` has
spectrum `{(2 / 5 : ℂ), 1}`, which fails multiplicative closure. -/
theorem not_mul_closed_spectrum_koopmanExampleMarkovMatL2 (μ : Measure (Fin 2))
    [IsFiniteMeasure μ] (hsupp : ∀ i : Fin 2, μ {i} ≠ 0) :
    spectrum ℂ (markovKernelKoopmanL2CLM μ hsupp koopmanExampleMarkovMat) = {(2 / 5 : ℂ), 1} ∧
      ¬ (∀ ⦃x y : ℂ⦄,
        x ∈ spectrum ℂ (markovKernelKoopmanL2CLM μ hsupp koopmanExampleMarkovMat) →
        y ∈ spectrum ℂ (markovKernelKoopmanL2CLM μ hsupp koopmanExampleMarkovMat) →
        x * y ∈ spectrum ℂ (markovKernelKoopmanL2CLM μ hsupp koopmanExampleMarkovMat)) := by
  rw [spectrum_markovKernelKoopmanL2CLM μ hsupp koopmanExampleMarkovMat]
  exact ⟨spectrum_koopmanExampleMarkovMat, not_mul_closed_spectrum_koopmanExampleMarkovMat⟩

end ExampleTwoState

end Papers.arxiv_2507_23498
