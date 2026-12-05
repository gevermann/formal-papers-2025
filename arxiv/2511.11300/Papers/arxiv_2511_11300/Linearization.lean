module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abrar Ahmed Naqash, Fardeen Ahmad Sofi,
   Mohammad Haris Khan, Sundus Abdi, "Solving a Nonlinear Eigenvalue Equation in Quantum
   Information Theory: A Hybrid Approach to Entanglement Quantification", arXiv:2511.11300 (v1),
   https://arxiv.org/abs/2511.11300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11300.Defs
public import Papers.arxiv_2511_11300.Benchmarks
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Perturbative Ansatz and First-Order Linearization of the GME Eigenvalue System

This module formalizes the perturbative formulation and first-order tangent-space linearization of
the coupled nonlinear eigenvalue equations for the geometric measure of entanglement, under
standard Lean axioms:

* First-order local factor perturbations $\ket{\phi_i(\varepsilon)} = \ket{\phi_i^{(0)}} +
  \varepsilon \ket{\delta\phi_i}$ (`perturbedFactor`), exact norm-squared expansion, and first-order
  normalization condition $\mathrm{Re}\langle \phi_i^{(0)}, \delta\phi_i \rangle = 0$.
* Parallel and tangent projectors $Q_i = \ket{\phi_i^{(0)}}\bra{\phi_i^{(0)}}$ (`parallelProj`) and
  $P_i = \mathrm{id} - Q_i$ (`tangentProj`), idempotency, mutual orthogonality, symmetry, and
  tangent-space characterization $\langle \phi_i^{(0)}, \xi \rangle = 0$.
* Zeroth-order Rayleigh eigenvalue $\lambda_i^{(0)} = \langle \phi_i^{(0)}, M_i^{(0)}\phi_i^{(0)}
  \rangle$ (`zerothOrderEigenvalue`) and its subsystem-independent equality with $\Lambda_0^2$.
* Full first-order linearized eigenvalue equation (`FirstOrderEigenEq`), directional derivative of
  the nonlinear eigenvalue residual at $\varepsilon = 0$, gauge-removal identities on a stationary
  background, equivalence with the coupled tangent-space linear system plus scalar eigenvalue shift,
  and unique tangent-space solvability whenever $\Lambda_0^2 > 0$.
* First-order partial-contraction and reduced-operator variations (`deltaContraction`,
  `deltaReducedOp`, `deltaReducedOpCLM`), exact Fréchet/directional derivatives of the perturbed
  partial contraction, rank-one reduced operator, and nonlinear eigenvalue residual along
  $\varepsilon \mapsto (\psi_0 + \varepsilon\delta\psi, \phi_0 + \varepsilon\delta\phi)$
  (`hasDerivAt_partialContraction_perturbed`, `hasDerivAt_reducedOpCLM_perturbed`,
  `perturbedEigenvalueResidual_zero_and_hasDerivAt`,
  `hasDerivAt_perturbedEigenvalueResidual_zero_iff_firstOrderEigenEq`), subsystem-independent
  reality and consistency of the scalar shift
  $\Delta\lambda = \langle \phi_i^{(0)}, \Delta M_i \phi_i^{(0)} \rangle$ across all $i$,
  decoupling around an exact product reference state, and a concrete non-degenerate three-qubit
  GHZ witness (`ghz3State_firstOrder_witness`).

## Main declarations

* `Papers.arxiv_2511_11300.perturbedFactor`
* `Papers.arxiv_2511_11300.parallelProj`, `Papers.arxiv_2511_11300.tangentProj`
* `Papers.arxiv_2511_11300.zerothOrderEigenvalue`
* `Papers.arxiv_2511_11300.FirstOrderEigenEq`
* `Papers.arxiv_2511_11300.firstOrderEigenEq_iff_tangent_and_scalarShift`
* `Papers.arxiv_2511_11300.existsUnique_tangent_solution_of_pos_sqProductOverlap`
* `Papers.arxiv_2511_11300.deltaContraction`, `Papers.arxiv_2511_11300.deltaReducedOp`,
  `Papers.arxiv_2511_11300.deltaReducedOpCLM`
* `Papers.arxiv_2511_11300.hasDerivAt_partialContraction_perturbed`,
  `Papers.arxiv_2511_11300.hasDerivAt_reducedOpCLM_perturbed`
* `Papers.arxiv_2511_11300.perturbedEigenvalueResidual_zero_and_hasDerivAt`,
  `Papers.arxiv_2511_11300.hasDerivAt_perturbedEigenvalueResidual_zero_iff_firstOrderEigenEq`
* `Papers.arxiv_2511_11300.inner_deltaReducedOp_eq_common_shift`,
  `Papers.arxiv_2511_11300.inner_deltaReducedOp_congr_subsystem`
* `Papers.arxiv_2511_11300.ghz3State_firstOrder_witness`

## Source correspondence

* `arXiv:2511.11300v1` (`main.tex`), Subsections 3.1--3.2
  (lines 226--320): `\label{eq:perturbation}` (Eq. 15), Eq. 16, `\label{eq:firstorder_full}`
  (Eq. 17), `\label{eq:linearized}` (Eq. 18), `\label{eq:dlambda_scalar}` (Eq. 19), and zeroth-order
  eigenvalue Eq. 20 (lines 306--315).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_11300

open QuantumInformation InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace TensorProduct PiTensorProduct

/-! ### Perturbative factor ansatz and first-order normalization -/

section PerturbativeAnsatz

variable {ι : Type*} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)]

/-- First-order perturbative factor parameterization
`φ_i(ε) = φ₀ i + (ε : ℂ) • δφ i` around a reference product tuple `φ₀`. -/
def perturbedFactor (φ₀ δφ : ∀ i, H i) (ε : ℝ) (i : ι) : H i :=
  φ₀ i + (ε : ℂ) • δφ i

theorem perturbedFactor_def (φ₀ δφ : ∀ i, H i) :
    perturbedFactor φ₀ δφ = fun (ε : ℝ) i ↦ φ₀ i + (ε : ℂ) • δφ i := by
  rfl

@[simp]
theorem perturbedFactor_apply (φ₀ δφ : ∀ i, H i) (ε : ℝ) (i : ι) :
    perturbedFactor φ₀ δφ ε i = φ₀ i + (ε : ℂ) • δφ i := by
  rfl

/-- At `ε = 0`, `perturbedFactor φ₀ δφ 0 i` equals the reference factor `φ₀ i`. -/
theorem perturbedFactor_zero (φ₀ δφ : ∀ i, H i) (i : ι) :
    perturbedFactor φ₀ δφ 0 i = φ₀ i := by
  simp

/-- Directional derivative of `ε ↦ perturbedFactor φ₀ δφ ε i` equals `δφ i` at every `ε₀ : ℝ`. -/
theorem hasDerivAt_perturbedFactor (φ₀ δφ : ∀ i, H i) (ε₀ : ℝ) (i : ι) :
    HasDerivAt (fun ε : ℝ ↦ perturbedFactor φ₀ δφ ε i) (δφ i) ε₀ := by
  have hsmul : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ) • δφ i) (δφ i) ε₀ := by
    have hd : HasDerivAt (fun ε : ℝ ↦ ε • δφ i) ((1 : ℝ) • δφ i) ε₀ :=
      (hasDerivAt_id' ε₀).smul_const (δφ i)
    simpa [Complex.coe_smul] using hd
  simpa using hsmul.const_add (φ₀ i)

private theorem norm_sq_perturbedFactor_unnormalized (φ₀ δφ : ∀ i, H i) (ε : ℝ) (i : ι) :
    ‖perturbedFactor φ₀ δφ ε i‖ ^ 2 =
      ‖φ₀ i‖ ^ 2 + 2 * ε * (⟪φ₀ i, δφ i⟫_ℂ).re + ε ^ 2 * ‖δφ i‖ ^ 2 := by
  rw [perturbedFactor_apply, @norm_add_sq ℂ, inner_smul_right, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  have hre : ((ε : ℂ) * ⟪φ₀ i, δφ i⟫_ℂ).re = ε * (⟪φ₀ i, δφ i⟫_ℂ).re := by
    simp [Complex.mul_re]
  change ‖φ₀ i‖ ^ 2 + 2 * ((ε : ℂ) * ⟪φ₀ i, δφ i⟫_ℂ).re + ε ^ 2 * ‖δφ i‖ ^ 2 = _
  rw [hre]
  ring

/-- Exact quadratic expansion of `‖perturbedFactor φ₀ δφ ε i‖ ^ 2` around a normalized factor
`φ₀ i`. -/
theorem norm_sq_perturbedFactor {φ₀ : ∀ i, H i} (δφ : ∀ i, H i) (ε : ℝ) {i : ι}
    (hφ₀ : IsNormalizedState (φ₀ i)) :
    ‖perturbedFactor φ₀ δφ ε i‖ ^ 2 =
      1 + 2 * ε * (⟪φ₀ i, δφ i⟫_ℂ).re + ε ^ 2 * ‖δφ i‖ ^ 2 := by
  rw [norm_sq_perturbedFactor_unnormalized, hφ₀.norm_sq_eq_one]

/-- The derivative of `ε ↦ ‖perturbedFactor φ₀ δφ ε i‖ ^ 2` at `ε = 0` equals
`2 * (⟪φ₀ i, δφ i⟫_ℂ).re`. -/
theorem hasDerivAt_norm_sq_perturbedFactor_zero (φ₀ δφ : ∀ i, H i) (i : ι) :
    HasDerivAt (fun ε : ℝ ↦ ‖perturbedFactor φ₀ δφ ε i‖ ^ 2) (2 * (⟪φ₀ i, δφ i⟫_ℂ).re) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hlin : (fun h : ℝ ↦
      ‖perturbedFactor φ₀ δφ (0 + h) i‖ ^ 2 - ‖perturbedFactor φ₀ δφ 0 i‖ ^ 2 -
        h • (2 * (⟪φ₀ i, δφ i⟫_ℂ).re)) =
      fun h : ℝ ↦ (h * ‖δφ i‖ ^ 2) * h := by
    ext h
    simp only [zero_add, norm_sq_perturbedFactor_unnormalized, smul_eq_mul]
    ring
  rw [hlin]
  refine (?_ : (fun h : ℝ ↦ (h * ‖δφ i‖ ^ 2) * h) =o[nhds 0] fun h : ℝ ↦ 1 * h).congr'
      Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun _ ↦ one_mul _)
  refine Asymptotics.IsLittleO.mul_isBigO ?_ (Asymptotics.isBigO_refl (fun h : ℝ ↦ h) _)
  rw [Asymptotics.isLittleO_one_iff]
  have hcont : Continuous fun h : ℝ ↦ h * ‖δφ i‖ ^ 2 := continuous_id'.mul continuous_const
  simpa using hcont.tendsto (0 : ℝ)

/-- First-order normalization characterization: `ε ↦ ‖perturbedFactor φ₀ δφ ε i‖ ^ 2` has zero
derivative at `ε = 0` if and only if `(⟪φ₀ i, δφ i⟫_ℂ).re = 0`. -/
theorem hasDerivAt_norm_sq_perturbedFactor_zero_iff (φ₀ δφ : ∀ i, H i) (i : ι) :
    HasDerivAt (fun ε : ℝ ↦ ‖perturbedFactor φ₀ δφ ε i‖ ^ 2) 0 0 ↔
      (⟪φ₀ i, δφ i⟫_ℂ).re = 0 := by
  constructor
  · intro h0
    have heq := (hasDerivAt_norm_sq_perturbedFactor_zero φ₀ δφ i).unique h0
    linarith
  · intro hre
    have hd := hasDerivAt_norm_sq_perturbedFactor_zero φ₀ δφ i
    rwa [hre, mul_zero] at hd

/-- Under the first-order tangent condition `(⟪φ₀ i, δφ i⟫_ℂ).re = 0` on a normalized factor
`φ₀ i`, the normalization error `‖perturbedFactor φ₀ δφ ε i‖ ^ 2 - 1` is purely `O(ε^2)`. -/
theorem norm_sq_perturbedFactor_sub_one {φ₀ δφ : ∀ i, H i} (ε : ℝ) {i : ι}
    (hφ₀ : IsNormalizedState (φ₀ i)) (horth : (⟪φ₀ i, δφ i⟫_ℂ).re = 0) :
    ‖perturbedFactor φ₀ δφ ε i‖ ^ 2 - 1 = ε ^ 2 * ‖δφ i‖ ^ 2 := by
  rw [norm_sq_perturbedFactor δφ ε hφ₀, horth]
  ring

end PerturbativeAnsatz

/-! ### Parallel and tangent space projectors -/

section Projectors

variable {ι : Type*} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)]

omit [∀ i, InnerProductSpace ℂ (H i)] in
private theorem isNormalizedState_of_unitTuple {φ₀ : ∀ i, H i} (hφ₀ : IsUnitFactorTuple φ₀)
    (i : ι) : IsNormalizedState (φ₀ i) := by
  rw [isUnitFactorTuple_def] at hφ₀
  exact hφ₀ i

/-- Parallel projector `Q_i = |φ₀ i⟩⟨φ₀ i|` onto the reference factor `φ₀ i`. -/
def parallelProj (φ₀ : ∀ i, H i) (i : ι) : H i →ₗ[ℂ] H i :=
  (rankOne ℂ (φ₀ i) (φ₀ i)).toLinearMap

theorem parallelProj_def (φ₀ : ∀ i, H i) (i : ι) :
    parallelProj φ₀ i = (rankOne ℂ (φ₀ i) (φ₀ i)).toLinearMap := by
  rfl

@[simp]
theorem parallelProj_apply (φ₀ : ∀ i, H i) (i : ι) (ξ : H i) :
    parallelProj φ₀ i ξ = ⟪φ₀ i, ξ⟫_ℂ • φ₀ i := by
  rfl

/-- Tangent-space projector `P_i = id - Q_i` orthogonal to the reference factor `φ₀ i`. -/
def tangentProj (φ₀ : ∀ i, H i) (i : ι) : H i →ₗ[ℂ] H i :=
  LinearMap.id - parallelProj φ₀ i

theorem tangentProj_def (φ₀ : ∀ i, H i) (i : ι) :
    tangentProj φ₀ i = LinearMap.id - parallelProj φ₀ i := by
  rfl

@[simp]
theorem tangentProj_apply (φ₀ : ∀ i, H i) (i : ι) (ξ : H i) :
    tangentProj φ₀ i ξ = ξ - ⟪φ₀ i, ξ⟫_ℂ • φ₀ i := by
  rfl

/-- Resolution of the identity `Q_i + P_i = id`. -/
@[simp]
theorem parallelProj_add_tangentProj (φ₀ : ∀ i, H i) (i : ι) :
    parallelProj φ₀ i + tangentProj φ₀ i = LinearMap.id := by
  rw [tangentProj_def, add_sub_cancel]

/-- `parallelProj φ₀ i` is symmetric (`LinearMap.IsSymmetric`). -/
theorem parallelProj_isSymmetric (φ₀ : ∀ i, H i) (i : ι) :
    (parallelProj φ₀ i).IsSymmetric :=
  ((ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
    (isPositive_rankOne_self (φ₀ i))).isSymmetric

/-- `tangentProj φ₀ i` is symmetric (`LinearMap.IsSymmetric`). -/
theorem tangentProj_isSymmetric (φ₀ : ∀ i, H i) (i : ι) :
    (tangentProj φ₀ i).IsSymmetric :=
  LinearMap.IsSymmetric.id.sub (parallelProj_isSymmetric φ₀ i)

/-- Action of `parallelProj φ₀ i` on `φ₀ i` when `φ₀` is a unit-norm factor tuple. -/
theorem parallelProj_self {φ₀ : ∀ i, H i} (hφ₀ : IsUnitFactorTuple φ₀) (i : ι) :
    parallelProj φ₀ i (φ₀ i) = φ₀ i := by
  rw [parallelProj_apply, (isNormalizedState_of_unitTuple hφ₀ i).inner_self_eq_one, one_smul]

/-- `tangentProj φ₀ i` annihilates `φ₀ i` when `φ₀` is a unit-norm factor tuple. -/
theorem tangentProj_self {φ₀ : ∀ i, H i} (hφ₀ : IsUnitFactorTuple φ₀) (i : ι) :
    tangentProj φ₀ i (φ₀ i) = 0 := by
  rw [tangentProj_apply, (isNormalizedState_of_unitTuple hφ₀ i).inner_self_eq_one, one_smul,
    sub_self]

/-- Every vector in the image of `tangentProj φ₀ i` is complex-orthogonal to `φ₀ i`. -/
theorem inner_tangentProj_right {φ₀ : ∀ i, H i} (hφ₀ : IsUnitFactorTuple φ₀) (i : ι) (ξ : H i) :
    ⟪φ₀ i, tangentProj φ₀ i ξ⟫_ℂ = 0 := by
  rw [tangentProj_apply, inner_sub_right, inner_smul_right,
    (isNormalizedState_of_unitTuple hφ₀ i).inner_self_eq_one, mul_one, sub_self]

/-- Idempotency `Q_i ∘ Q_i = Q_i` for a unit-norm factor tuple `φ₀`. -/
theorem parallelProj_comp_parallelProj {φ₀ : ∀ i, H i} (hφ₀ : IsUnitFactorTuple φ₀) (i : ι) :
    parallelProj φ₀ i ∘ₗ parallelProj φ₀ i = parallelProj φ₀ i := by
  ext ξ
  simp only [LinearMap.comp_apply, parallelProj_apply, inner_smul_right,
    (isNormalizedState_of_unitTuple hφ₀ i).inner_self_eq_one, mul_one]

/-- Mutual annihilation `P_i ∘ Q_i = 0` for a unit-norm factor tuple `φ₀`. -/
theorem tangentProj_comp_parallelProj {φ₀ : ∀ i, H i} (hφ₀ : IsUnitFactorTuple φ₀) (i : ι) :
    tangentProj φ₀ i ∘ₗ parallelProj φ₀ i = 0 := by
  rw [tangentProj_def, LinearMap.sub_comp, LinearMap.id_comp, parallelProj_comp_parallelProj hφ₀,
    sub_self]

/-- Mutual annihilation `Q_i ∘ P_i = 0` for a unit-norm factor tuple `φ₀`. -/
theorem parallelProj_comp_tangentProj {φ₀ : ∀ i, H i} (hφ₀ : IsUnitFactorTuple φ₀) (i : ι) :
    parallelProj φ₀ i ∘ₗ tangentProj φ₀ i = 0 := by
  rw [tangentProj_def, LinearMap.comp_sub, LinearMap.comp_id, parallelProj_comp_parallelProj hφ₀,
    sub_self]

/-- Idempotency `P_i ∘ P_i = P_i` for a unit-norm factor tuple `φ₀`. -/
theorem tangentProj_comp_tangentProj {φ₀ : ∀ i, H i} (hφ₀ : IsUnitFactorTuple φ₀) (i : ι) :
    tangentProj φ₀ i ∘ₗ tangentProj φ₀ i = tangentProj φ₀ i := by
  nth_rw 1 [tangentProj_def]
  rw [LinearMap.sub_comp, LinearMap.id_comp, parallelProj_comp_tangentProj hφ₀, sub_zero]

/-- Characterization of the fixed-point subspace of `tangentProj φ₀ i`: for unit-norm `φ₀`,
`P_i ξ = ξ` if and only if `⟪φ₀ i, ξ⟫_ℂ = 0`. -/
theorem tangentProj_eq_self_iff {φ₀ : ∀ i, H i} (hφ₀ : IsUnitFactorTuple φ₀) (i : ι) (ξ : H i) :
    tangentProj φ₀ i ξ = ξ ↔ ⟪φ₀ i, ξ⟫_ℂ = 0 := by
  rw [tangentProj_apply, sub_eq_self, smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (isNormalizedState_of_unitTuple hφ₀ i).ne_zero, Or.inl⟩

/-- Every tangent perturbation `δφ` (`tangentProj φ₀ i (δφ i) = δφ i`) around a unit-norm factor
tuple `φ₀` satisfies first-order real normalization and preserves unit norm up to `O(ε^2)`. -/
theorem norm_sq_perturbedFactor_of_tangentProj_eq_self {φ₀ δφ : ∀ i, H i}
    (hφ₀ : IsUnitFactorTuple φ₀) {i : ι} (hP : tangentProj φ₀ i (δφ i) = δφ i) (ε : ℝ) :
    (⟪φ₀ i, δφ i⟫_ℂ).re = 0 ∧ ‖perturbedFactor φ₀ δφ ε i‖ ^ 2 - 1 = ε ^ 2 * ‖δφ i‖ ^ 2 := by
  have horth : (⟪φ₀ i, δφ i⟫_ℂ).re = 0 := by
    rw [(tangentProj_eq_self_iff hφ₀ i (δφ i)).mp hP, Complex.zero_re]
  exact ⟨horth, norm_sq_perturbedFactor_sub_one ε (isNormalizedState_of_unitTuple hφ₀ i) horth⟩

end Projectors

/-! ### Zeroth-order eigenvalue, first-order linearization, and unique tangent solution -/

section FirstOrderSystem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

/-- Zeroth-order Rayleigh eigenvalue `⟨φ₀ i, M_i(φ₀) (φ₀ i)⟩_ℂ` at reference tuple `φ₀`. -/
def zerothOrderEigenvalue (ψ : ⨂[ℂ] j, H j) (i : ι) (φ₀ : ∀ j, H j) : ℂ :=
  ⟪φ₀ i, reducedOp ψ i φ₀ (φ₀ i)⟫_ℂ

theorem zerothOrderEigenvalue_def (ψ : ⨂[ℂ] j, H j) (i : ι) (φ₀ : ∀ j, H j) :
    zerothOrderEigenvalue ψ i φ₀ = ⟪φ₀ i, reducedOp ψ i φ₀ (φ₀ i)⟫_ℂ := by
  rfl

@[simp]
theorem zerothOrderEigenvalue_apply (ψ : ⨂[ℂ] j, H j) (i : ι) (φ₀ : ∀ j, H j) :
    zerothOrderEigenvalue ψ i φ₀ = ⟪φ₀ i, reducedOp ψ i φ₀ (φ₀ i)⟫_ℂ := by
  rfl

/-- `zerothOrderEigenvalue ψ i φ₀` equals `(sqProductOverlap ψ φ₀ : ℂ)` for every subsystem `i`. -/
theorem zerothOrderEigenvalue_eq_sqProductOverlap (ψ : ⨂[ℂ] j, H j) (i : ι) (φ₀ : ∀ j, H j) :
    zerothOrderEigenvalue ψ i φ₀ = (sqProductOverlap ψ φ₀ : ℂ) := by
  rw [zerothOrderEigenvalue_apply, inner_self_reducedOp]

/-- Subsystem independence of `zerothOrderEigenvalue` across all `i, j : ι`. -/
theorem zerothOrderEigenvalue_congr_subsystem (ψ : ⨂[ℂ] k, H k) (i j : ι) (φ₀ : ∀ k, H k) :
    zerothOrderEigenvalue ψ i φ₀ = zerothOrderEigenvalue ψ j φ₀ := by
  rw [zerothOrderEigenvalue_eq_sqProductOverlap, zerothOrderEigenvalue_eq_sqProductOverlap]

/-- Full first-order linearized eigenvalue equation
`(M_i^(0) - lam₀ id) δφ_i + (ΔM_i - dlam id) φ₀_i = 0` on subsystem `i`. -/
def FirstOrderEigenEq (ψ : ⨂[ℂ] j, H j) (φ₀ δφ : ∀ j, H j)
    (ΔM : ∀ j, H j →ₗ[ℂ] H j) (lam₀ dlam : ℝ) (i : ι) : Prop :=
  (reducedOp ψ i φ₀ - (lam₀ : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i)) (δφ i) +
    (ΔM i - (dlam : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i)) (φ₀ i) = 0

theorem firstOrderEigenEq_def (ψ : ⨂[ℂ] j, H j) (φ₀ δφ : ∀ j, H j)
    (ΔM : ∀ j, H j →ₗ[ℂ] H j) (lam₀ dlam : ℝ) (i : ι) :
    FirstOrderEigenEq ψ φ₀ δφ ΔM lam₀ dlam i =
      ((reducedOp ψ i φ₀ - (lam₀ : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i)) (δφ i) +
        (ΔM i - (dlam : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i)) (φ₀ i) = 0) := by
  rfl

@[simp]
theorem firstOrderEigenEq_iff (ψ : ⨂[ℂ] j, H j) (φ₀ δφ : ∀ j, H j)
    (ΔM : ∀ j, H j →ₗ[ℂ] H j) (lam₀ dlam : ℝ) (i : ι) :
    FirstOrderEigenEq ψ φ₀ δφ ΔM lam₀ dlam i ↔
      (reducedOp ψ i φ₀ - (lam₀ : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i)) (δφ i) +
        (ΔM i - (dlam : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i)) (φ₀ i) = 0 := by
  rfl

private theorem hasDerivAt_clm_apply_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {M_ε : ℝ → E →L[ℂ] E} {ΔM : E →L[ℂ] E} {u : ℝ → E} {u' : E} {x : ℝ}
    (hM : HasDerivAt M_ε ΔM x) (hu : HasDerivAt u u' x) :
    HasDerivAt (fun ε : ℝ ↦ M_ε ε (u ε)) (M_ε x u' + ΔM (u x)) x := by
  let B : IsBoundedBilinearMap ℝ (fun p : (E →L[ℂ] E) × E ↦ p.1 p.2) :=
    { add_left := fun _ _ _ ↦ rfl
      smul_left := fun _ _ _ ↦ rfl
      add_right := fun f v w ↦ f.map_add v w
      smul_right := fun r f v ↦ by
        rw [← Complex.coe_smul, f.map_smul, Complex.coe_smul]
      bound := ⟨1, zero_lt_one, fun f v ↦ by
        rw [one_mul]
        exact f.le_opNorm v⟩ }
  rw [← hasDerivWithinAt_univ]
  exact B.toContinuousLinearMap.hasDerivWithinAt_of_bilinear hM.hasDerivWithinAt
    hu.hasDerivWithinAt

/-- Along any differentiable operator curve `M_ε : ℝ → (H i →L[ℂ] H i)` anchored at the rank-one
reduced operator `M_i(φ₀)` with derivative `ΔM_CLM` at `ε = 0`, on a stationary background
`M_i(φ₀)(φ₀ i) = lam₀ • φ₀ i`, the nonlinear eigenvalue residual vanishes at `ε = 0` and has exact
first-order derivative `(M_i(φ₀) - lam₀ id)(δφ i) + (ΔM_CLM - dlam id)(φ₀ i)` at `ε = 0`. -/
theorem eigenvalueResidual_zero_and_hasDerivAt (ψ : ⨂[ℂ] j, H j) (φ₀ δφ : ∀ j, H j)
    (lam₀ dlam : ℝ) (i : ι) (M_ε : ℝ → H i →L[ℂ] H i) (ΔM_CLM : H i →L[ℂ] H i)
    (hM₀ : M_ε 0 = rankOne ℂ (partialContraction ψ i φ₀) (partialContraction ψ i φ₀))
    (hM' : HasDerivAt M_ε ΔM_CLM 0)
    (hstat : reducedOp ψ i φ₀ (φ₀ i) = (lam₀ : ℂ) • φ₀ i) :
    M_ε 0 (perturbedFactor φ₀ δφ 0 i) -
        ((lam₀ + 0 * dlam : ℝ) : ℂ) • perturbedFactor φ₀ δφ 0 i = 0 ∧
      HasDerivAt
        (fun ε : ℝ ↦
          M_ε ε (perturbedFactor φ₀ δφ ε i) -
            ((lam₀ + ε * dlam : ℝ) : ℂ) • perturbedFactor φ₀ δφ ε i)
        ((reducedOp ψ i φ₀ - (lam₀ : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i)) (δφ i) +
          (ΔM_CLM.toLinearMap - (dlam : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i)) (φ₀ i)) 0 := by
  have hM₀_apply : ∀ v : H i, M_ε 0 v = reducedOp ψ i φ₀ v := by
    intro v
    rw [hM₀, reducedOp_def]
    rfl
  refine ⟨?_, ?_⟩
  · rw [perturbedFactor_zero, zero_mul, add_zero, hM₀_apply, hstat, sub_self]
  · have hleft : HasDerivAt (fun ε : ℝ ↦ M_ε ε (perturbedFactor φ₀ δφ ε i))
        (reducedOp ψ i φ₀ (δφ i) + ΔM_CLM.toLinearMap (φ₀ i)) 0 := by
      have hd := hasDerivAt_clm_apply_real hM' (hasDerivAt_perturbedFactor φ₀ δφ 0 i)
      rwa [perturbedFactor_zero, hM₀_apply] at hd
    have hlam : HasDerivAt (fun ε : ℝ ↦ lam₀ + ε * dlam) dlam 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const dlam).const_add lam₀
    have hright : HasDerivAt
        (fun ε : ℝ ↦ ((lam₀ + ε * dlam : ℝ) : ℂ) • perturbedFactor φ₀ δφ ε i)
        ((lam₀ : ℂ) • δφ i + (dlam : ℂ) • φ₀ i) 0 := by
      have hfun : (fun ε : ℝ ↦ ((lam₀ + ε * dlam : ℝ) : ℂ) • perturbedFactor φ₀ δφ ε i) =
          fun ε : ℝ ↦ (lam₀ + ε * dlam) • perturbedFactor φ₀ δφ ε i := by
        ext ε
        rw [Complex.coe_smul]
      rw [hfun]
      have hd := hlam.fun_smul (hasDerivAt_perturbedFactor φ₀ δφ 0 i)
      rwa [perturbedFactor_zero, zero_mul, add_zero, ← Complex.coe_smul, ← Complex.coe_smul] at hd
    convert hleft.fun_sub hright using 1
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe]
    abel

/-- Right gauge-removal identity on a stationary product state:
`(M_i(φ₀) - Λ₀^2 id) ∘ Q_i = 0`. -/
theorem sub_reducedOp_comp_parallelProj_eq_zero {ψ : ⨂[ℂ] j, H j} {φ₀ : ∀ j, H j}
    (hstat : IsStationaryProductState ψ φ₀) (i : ι) :
    (reducedOp ψ i φ₀ - (sqProductOverlap ψ φ₀ : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i)) ∘ₗ
      parallelProj φ₀ i = 0 := by
  have heig := ((isStationaryProductState_iff ψ φ₀).mp hstat).2 i
  ext ξ
  simp [parallelProj_apply, map_smul, heig]

/-- Left gauge-removal identity on a stationary product state:
`Q_i ∘ (M_i(φ₀) - Λ₀^2 id) = 0`. -/
theorem parallelProj_comp_sub_reducedOp_eq_zero {ψ : ⨂[ℂ] j, H j} {φ₀ : ∀ j, H j}
    (hstat : IsStationaryProductState ψ φ₀) (i : ι) :
    parallelProj φ₀ i ∘ₗ
      (reducedOp ψ i φ₀ - (sqProductOverlap ψ φ₀ : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i)) = 0 := by
  have heig := ((isStationaryProductState_iff ψ φ₀).mp hstat).2 i
  ext ξ
  simp only [LinearMap.comp_apply, parallelProj_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.zero_apply]
  have hsymm : ⟪φ₀ i, reducedOp ψ i φ₀ ξ⟫_ℂ = (sqProductOverlap ψ φ₀ : ℂ) * ⟪φ₀ i, ξ⟫_ℂ := by
    rw [← (reducedOp_isSymmetric ψ i φ₀) (φ₀ i) ξ, heig, inner_smul_left, Complex.conj_ofReal]
  rw [inner_sub_right, inner_smul_right, hsymm, sub_self, zero_smul]

/-- Exact equivalence of the full first-order eigenvalue equation with the projected tangent-space
linear system together with the scalar eigenvalue shift formula on any normalized stationary
background. -/
theorem firstOrderEigenEq_iff_tangent_and_scalarShift {ψ : ⨂[ℂ] j, H j} {φ₀ : ∀ j, H j}
    (hstat : IsStationaryProductState ψ φ₀) (δφ : ∀ j, H j) (ΔM : ∀ j, H j →ₗ[ℂ] H j)
    (dlam : ℝ) (i : ι) :
    FirstOrderEigenEq ψ φ₀ δφ ΔM (sqProductOverlap ψ φ₀) dlam i ↔
      tangentProj φ₀ i
          ((reducedOp ψ i φ₀ - (sqProductOverlap ψ φ₀ : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i))
            (tangentProj φ₀ i (δφ i))) =
        -tangentProj φ₀ i (ΔM i (φ₀ i)) ∧
      (dlam : ℂ) = ⟪φ₀ i, ΔM i (φ₀ i)⟫_ℂ := by
  have hunit : IsUnitFactorTuple φ₀ := ((isStationaryProductState_iff ψ φ₀).mp hstat).1
  let L : H i →ₗ[ℂ] H i :=
    reducedOp ψ i φ₀ - (sqProductOverlap ψ φ₀ : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i)
  have hLQ : ∀ ξ : H i, L (parallelProj φ₀ i ξ) = 0 := fun ξ ↦ by
    simpa [L] using LinearMap.congr_fun (sub_reducedOp_comp_parallelProj_eq_zero hstat i) ξ
  have hQL : ∀ ξ : H i, parallelProj φ₀ i (L ξ) = 0 := fun ξ ↦ by
    simpa [L] using LinearMap.congr_fun (parallelProj_comp_sub_reducedOp_eq_zero hstat i) ξ
  have hLP : L (tangentProj φ₀ i (δφ i)) = L (δφ i) := by
    rw [tangentProj_apply, ← parallelProj_apply, map_sub, hLQ, sub_zero]
  rw [firstOrderEigenEq_iff]
  change L (δφ i) + (ΔM i - (dlam : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i)) (φ₀ i) = 0 ↔
    tangentProj φ₀ i (L (tangentProj φ₀ i (δφ i))) = -tangentProj φ₀ i (ΔM i (φ₀ i)) ∧
      (dlam : ℂ) = ⟪φ₀ i, ΔM i (φ₀ i)⟫_ℂ
  let R : H i := L (δφ i) + (ΔM i - (dlam : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i)) (φ₀ i)
  have hR_iff : R = 0 ↔ tangentProj φ₀ i R = 0 ∧ parallelProj φ₀ i R = 0 := by
    refine ⟨fun h0 ↦ by simp [h0], fun ⟨hP, hQ⟩ ↦ ?_⟩
    calc
      R = (parallelProj φ₀ i + tangentProj φ₀ i) R := by rw [parallelProj_add_tangentProj]; rfl
      _ = parallelProj φ₀ i R + tangentProj φ₀ i R := LinearMap.add_apply _ _ _
      _ = 0 := by rw [hP, hQ, add_zero]
  have hPR : tangentProj φ₀ i R =
      tangentProj φ₀ i (L (tangentProj φ₀ i (δφ i))) + tangentProj φ₀ i (ΔM i (φ₀ i)) := by
    simp only [R, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, tangentProj_self hunit, smul_zero, sub_zero]
    rw [hLP]
  have hQR : parallelProj φ₀ i R = (⟪φ₀ i, ΔM i (φ₀ i)⟫_ℂ - (dlam : ℂ)) • φ₀ i := by
    simp only [R, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, hQL, zero_add, parallelProj_self hunit]
    rw [parallelProj_apply, sub_smul]
  rw [hR_iff, hPR, hQR, add_eq_zero_iff_eq_neg, smul_eq_zero]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    exact (sub_eq_zero.mp (h.resolve_right (isNormalizedState_of_unitTuple hunit i).ne_zero)).symm
  · intro h
    left
    rw [h, sub_self]

/-- On a stationary background with strictly positive squared overlap `Λ₀^2 > 0`, the partial
contraction satisfies `partialContraction ψ i φ₀ = ⟪⨂ₜ φ₀, ψ⟫_ℂ • φ₀ i`. -/
theorem partialContraction_eq_overlap_smul_of_pos {ψ : ⨂[ℂ] j, H j} {φ₀ : ∀ j, H j}
    (hstat : IsStationaryProductState ψ φ₀) (hpos : 0 < sqProductOverlap ψ φ₀) (i : ι) :
    partialContraction ψ i φ₀ = ⟪⨂ₜ[ℂ] j, φ₀ j, ψ⟫_ℂ • φ₀ i := by
  have heig := ((isStationaryProductState_iff ψ φ₀).mp hstat).2 i
  rw [reducedOp_apply] at heig
  have hconj_inner : ⟪partialContraction ψ i φ₀, φ₀ i⟫_ℂ =
      starRingEnd ℂ ⟪⨂ₜ[ℂ] j, φ₀ j, ψ⟫_ℂ := by
    rw [← inner_conj_symm (partialContraction ψ i φ₀) (φ₀ i), inner_self_partialContraction]
  have hc_norm_sq : (sqProductOverlap ψ φ₀ : ℂ) =
      starRingEnd ℂ ⟪⨂ₜ[ℂ] j, φ₀ j, ψ⟫_ℂ * ⟪⨂ₜ[ℂ] j, φ₀ j, ψ⟫_ℂ := by
    rw [sqProductOverlap_def, RCLike.conj_mul]
    norm_cast
  have hc_ne : starRingEnd ℂ ⟪⨂ₜ[ℂ] j, φ₀ j, ψ⟫_ℂ ≠ 0 := by
    rw [map_ne_zero]
    intro hc0
    have h0 : sqProductOverlap ψ φ₀ = 0 := by
      rw [sqProductOverlap_def, hc0, norm_zero, sq, mul_zero]
    linarith
  rw [hconj_inner, hc_norm_sq, ← smul_smul] at heig
  exact smul_right_inj hc_ne |>.mp heig

/-- On a stationary background with `0 < sqProductOverlap ψ φ₀`, the reduced operator equals
`Λ₀^2 • Q_i`. -/
theorem reducedOp_eq_sqProductOverlap_smul_parallelProj {ψ : ⨂[ℂ] j, H j} {φ₀ : ∀ j, H j}
    (hstat : IsStationaryProductState ψ φ₀) (hpos : 0 < sqProductOverlap ψ φ₀) (i : ι) :
    reducedOp ψ i φ₀ = (sqProductOverlap ψ φ₀ : ℂ) • parallelProj φ₀ i := by
  have hv := partialContraction_eq_overlap_smul_of_pos hstat hpos i
  ext ξ
  rw [reducedOp_apply, hv, inner_smul_left, smul_smul]
  simp only [LinearMap.smul_apply, parallelProj_apply, smul_smul]
  congr 1
  have hnorm : starRingEnd ℂ ⟪⨂ₜ[ℂ] j, φ₀ j, ψ⟫_ℂ * ⟪⨂ₜ[ℂ] j, φ₀ j, ψ⟫_ℂ =
      (sqProductOverlap ψ φ₀ : ℂ) := by
    rw [sqProductOverlap_def, RCLike.conj_mul]
    norm_cast
  trans (starRingEnd ℂ ⟪⨂ₜ[ℂ] j, φ₀ j, ψ⟫_ℂ * ⟪⨂ₜ[ℂ] j, φ₀ j, ψ⟫_ℂ) * ⟪φ₀ i, ξ⟫_ℂ
  · ring
  · rw [hnorm]

/-- On a stationary background with `0 < sqProductOverlap ψ φ₀`, the tangent-projected linearized
operator simplifies to `-Λ₀^2 • P_i`. -/
theorem tangentProj_comp_sub_reducedOp_comp_tangentProj {ψ : ⨂[ℂ] j, H j} {φ₀ : ∀ j, H j}
    (hstat : IsStationaryProductState ψ φ₀) (hpos : 0 < sqProductOverlap ψ φ₀) (i : ι) :
    tangentProj φ₀ i ∘ₗ
      (reducedOp ψ i φ₀ - (sqProductOverlap ψ φ₀ : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i)) ∘ₗ
        tangentProj φ₀ i = -(sqProductOverlap ψ φ₀ : ℂ) • tangentProj φ₀ i := by
  have hunit : IsUnitFactorTuple φ₀ := ((isStationaryProductState_iff ψ φ₀).mp hstat).1
  rw [reducedOp_eq_sqProductOverlap_smul_parallelProj hstat hpos i]
  have hdiff : (sqProductOverlap ψ φ₀ : ℂ) • parallelProj φ₀ i -
      (sqProductOverlap ψ φ₀ : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i) =
      -(sqProductOverlap ψ φ₀ : ℂ) • tangentProj φ₀ i := by
    ext ξ
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, neg_smul,
      LinearMap.neg_apply, tangentProj_apply, parallelProj_apply, smul_sub, neg_sub]
  rw [hdiff, LinearMap.smul_comp, LinearMap.comp_smul, tangentProj_comp_tangentProj hunit,
    tangentProj_comp_tangentProj hunit]

/-- Unique solvability of the projected first-order tangent equation whenever `Λ₀^2 > 0`: for any
operator variation `ΔM`, there exists a unique tangent vector `ξ` (`⟪φ₀ i, ξ⟫_ℂ = 0`) solving
`P_i (M_i(φ₀) - Λ₀^2 id) P_i ξ = -P_i (ΔM_i φ₀_i)`, explicitly given by
`ξ = ((sqProductOverlap ψ φ₀)⁻¹ : ℂ) • tangentProj φ₀ i (ΔM i (φ₀ i))`. -/
theorem existsUnique_tangent_solution_of_pos_sqProductOverlap {ψ : ⨂[ℂ] j, H j} {φ₀ : ∀ j, H j}
    (hstat : IsStationaryProductState ψ φ₀) (hpos : 0 < sqProductOverlap ψ φ₀)
    (ΔM : ∀ j, H j →ₗ[ℂ] H j) (i : ι) :
    ∃! ξ : H i,
      ⟪φ₀ i, ξ⟫_ℂ = 0 ∧
        tangentProj φ₀ i
          ((reducedOp ψ i φ₀ - (sqProductOverlap ψ φ₀ : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i))
            (tangentProj φ₀ i ξ)) = -tangentProj φ₀ i (ΔM i (φ₀ i)) := by
  have hunit : IsUnitFactorTuple φ₀ := ((isStationaryProductState_iff ψ φ₀).mp hstat).1
  have hcomp := tangentProj_comp_sub_reducedOp_comp_tangentProj hstat hpos i
  have hne : (sqProductOverlap ψ φ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  let ξ₀ : H i := ((sqProductOverlap ψ φ₀ : ℂ))⁻¹ • tangentProj φ₀ i (ΔM i (φ₀ i))
  have horth₀ : ⟪φ₀ i, ξ₀⟫_ℂ = 0 := by
    rw [inner_smul_right, inner_tangentProj_right hunit, mul_zero]
  refine ⟨ξ₀, ⟨horth₀, ?_⟩, ?_⟩
  · have happ := LinearMap.congr_fun hcomp ξ₀
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply] at happ
    rw [happ, (tangentProj_eq_self_iff hunit i ξ₀).mpr horth₀, smul_smul, mul_inv_cancel₀ hne,
      one_smul]
  · rintro ξ ⟨horth, heq⟩
    have happ := LinearMap.congr_fun hcomp ξ
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply] at happ
    rw [happ, (tangentProj_eq_self_iff hunit i ξ).mpr horth, neg_inj] at heq
    rw [show ξ₀ = ((sqProductOverlap ψ φ₀ : ℂ))⁻¹ • tangentProj φ₀ i (ΔM i (φ₀ i)) from rfl,
      ← heq, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Explicit closed-form formula for the tangent solution
`((sqProductOverlap ψ φ₀)⁻¹ : ℂ) • tangentProj φ₀ i (ΔM i (φ₀ i))` when `Λ₀^2 > 0`. -/
theorem tangent_solution_spec_of_pos_sqProductOverlap {ψ : ⨂[ℂ] j, H j} {φ₀ : ∀ j, H j}
    (hstat : IsStationaryProductState ψ φ₀) (hpos : 0 < sqProductOverlap ψ φ₀)
    (ΔM : ∀ j, H j →ₗ[ℂ] H j) (i : ι) :
    let ξ₀ : H i := ((sqProductOverlap ψ φ₀)⁻¹ : ℂ) • tangentProj φ₀ i (ΔM i (φ₀ i))
    ⟪φ₀ i, ξ₀⟫_ℂ = 0 ∧
      tangentProj φ₀ i
        ((reducedOp ψ i φ₀ - (sqProductOverlap ψ φ₀ : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i))
          (tangentProj φ₀ i ξ₀)) = -tangentProj φ₀ i (ΔM i (φ₀ i)) := by
  have hunit : IsUnitFactorTuple φ₀ := ((isStationaryProductState_iff ψ φ₀).mp hstat).1
  have hne : (sqProductOverlap ψ φ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  let ξ₀ : H i := ((sqProductOverlap ψ φ₀)⁻¹ : ℂ) • tangentProj φ₀ i (ΔM i (φ₀ i))
  have horth : ⟪φ₀ i, ξ₀⟫_ℂ = 0 := by
    rw [inner_smul_right, inner_tangentProj_right hunit, mul_zero]
  have hcomp := LinearMap.congr_fun (tangentProj_comp_sub_reducedOp_comp_tangentProj hstat hpos i)
    ξ₀
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply] at hcomp
  refine ⟨horth, ?_⟩
  rw [hcomp, (tangentProj_eq_self_iff hunit i ξ₀).mpr horth, smul_smul, mul_inv_cancel₀ hne,
    one_smul]

end FirstOrderSystem

/-! ### First-order operator variation and consistency of the scalar shift across subsystems -/

section OperatorVariation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

/-- First-order variation `δv_i` of `partialContraction` induced by a state perturbation
`ψ(ε) = ψ₀ + ε δψ` and factor perturbations `φ(ε) = φ₀ + ε δφ`. -/
def deltaContraction (ψ₀ δψ : ⨂[ℂ] k, H k) (φ₀ δφ : ∀ k, H k) (i : ι) : H i :=
  partialContraction δψ i φ₀ +
    ∑ j ∈ Finset.univ.erase i, partialContraction ψ₀ i (Function.update φ₀ j (δφ j))

theorem deltaContraction_def (ψ₀ δψ : ⨂[ℂ] k, H k) (φ₀ δφ : ∀ k, H k) (i : ι) :
    deltaContraction ψ₀ δψ φ₀ δφ i =
      partialContraction δψ i φ₀ +
        ∑ j ∈ Finset.univ.erase i, partialContraction ψ₀ i (Function.update φ₀ j (δφ j)) := by
  rfl

@[simp]
theorem deltaContraction_apply (ψ₀ δψ : ⨂[ℂ] k, H k) (φ₀ δφ : ∀ k, H k) (i : ι) :
    deltaContraction ψ₀ δψ φ₀ δφ i =
      partialContraction δψ i φ₀ +
        ∑ j ∈ Finset.univ.erase i, partialContraction ψ₀ i (Function.update φ₀ j (δφ j)) := by
  rfl

/-- First-order variation `ΔM_i = |δv_i⟩⟨v_i^{(0)}| + |v_i^{(0)}⟩⟨δv_i|` of the subsystem reduced
operator `reducedOp`. -/
def deltaReducedOp (ψ₀ δψ : ⨂[ℂ] k, H k) (φ₀ δφ : ∀ k, H k) (i : ι) : H i →ₗ[ℂ] H i :=
  (rankOne ℂ (deltaContraction ψ₀ δψ φ₀ δφ i) (partialContraction ψ₀ i φ₀) +
    rankOne ℂ (partialContraction ψ₀ i φ₀) (deltaContraction ψ₀ δψ φ₀ δφ i)).toLinearMap

theorem deltaReducedOp_def (ψ₀ δψ : ⨂[ℂ] k, H k) (φ₀ δφ : ∀ k, H k) (i : ι) :
    deltaReducedOp ψ₀ δψ φ₀ δφ i =
      (rankOne ℂ (deltaContraction ψ₀ δψ φ₀ δφ i) (partialContraction ψ₀ i φ₀) +
        rankOne ℂ (partialContraction ψ₀ i φ₀) (deltaContraction ψ₀ δψ φ₀ δφ i)).toLinearMap := by
  rfl

@[simp]
theorem deltaReducedOp_apply (ψ₀ δψ : ⨂[ℂ] k, H k) (φ₀ δφ : ∀ k, H k) (i : ι) (ξ : H i) :
    deltaReducedOp ψ₀ δψ φ₀ δφ i ξ =
      ⟪partialContraction ψ₀ i φ₀, ξ⟫_ℂ • deltaContraction ψ₀ δψ φ₀ δφ i +
        ⟪deltaContraction ψ₀ δψ φ₀ δφ i, ξ⟫_ℂ • partialContraction ψ₀ i φ₀ := by
  rfl

/-- `deltaReducedOp` is symmetric (`LinearMap.IsSymmetric`). -/
theorem deltaReducedOp_isSymmetric (ψ₀ δψ : ⨂[ℂ] k, H k) (φ₀ δφ : ∀ k, H k) (i : ι) :
    (deltaReducedOp ψ₀ δψ φ₀ δφ i).IsSymmetric := by
  intro x y
  simp only [deltaReducedOp_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_conj_symm]
  ring

/-- Common first-order eigenvalue shift theorem: on a stationary product background `φ₀` for `ψ₀`,
under any first-order normalized factor perturbations `δφ` (`∀ j, (⟪φ₀ j, δφ j⟫_ℂ).re = 0`) and
any state perturbation `δψ`, the diagonal expectation `⟪φ₀ i, deltaReducedOp ψ₀ δψ φ₀ δφ i (φ₀ i)⟫`
is real, independent of `δφ`, and identical across all subsystems `i : ι`. -/
theorem inner_deltaReducedOp_eq_common_shift {ψ₀ : ⨂[ℂ] k, H k} (δψ : ⨂[ℂ] k, H k)
    {φ₀ δφ : ∀ k, H k} (hstat : IsStationaryProductState ψ₀ φ₀)
    (horth : ∀ j, (⟪φ₀ j, δφ j⟫_ℂ).re = 0) (i : ι) :
    ⟪φ₀ i, deltaReducedOp ψ₀ δψ φ₀ δφ i (φ₀ i)⟫_ℂ =
      ((2 * (starRingEnd ℂ ⟪⨂ₜ[ℂ] k, φ₀ k, ψ₀⟫_ℂ * ⟪⨂ₜ[ℂ] k, φ₀ k, δψ⟫_ℂ).re : ℝ) : ℂ) := by
  have heig := ((isStationaryProductState_iff ψ₀ φ₀).mp hstat).2
  let v₀ : H i := partialContraction ψ₀ i φ₀
  let δv : H i := deltaContraction ψ₀ δψ φ₀ δφ i
  have hexp : ⟪φ₀ i, deltaReducedOp ψ₀ δψ φ₀ δφ i (φ₀ i)⟫_ℂ =
      ((2 * (starRingEnd ℂ ⟪φ₀ i, v₀⟫_ℂ * ⟪φ₀ i, δv⟫_ℂ).re : ℝ) : ℂ) := by
    rw [deltaReducedOp_apply, inner_add_right, inner_smul_right, inner_smul_right]
    have hc1 : ⟪v₀, φ₀ i⟫_ℂ = starRingEnd ℂ ⟪φ₀ i, v₀⟫_ℂ :=
      (inner_conj_symm v₀ (φ₀ i)).symm
    have hc2 : ⟪δv, φ₀ i⟫_ℂ = starRingEnd ℂ ⟪φ₀ i, δv⟫_ℂ :=
      (inner_conj_symm δv (φ₀ i)).symm
    change ⟪v₀, φ₀ i⟫_ℂ * ⟪φ₀ i, δv⟫_ℂ + ⟪δv, φ₀ i⟫_ℂ * ⟪φ₀ i, v₀⟫_ℂ = _
    rw [hc1, hc2]
    let z : ℂ := starRingEnd ℂ ⟪φ₀ i, v₀⟫_ℂ * ⟪φ₀ i, δv⟫_ℂ
    have hconj : starRingEnd ℂ ⟪φ₀ i, δv⟫_ℂ * ⟪φ₀ i, v₀⟫_ℂ = starRingEnd ℂ z := by
      simp [z, mul_comm]
    change z + starRingEnd ℂ ⟪φ₀ i, δv⟫_ℂ * ⟪φ₀ i, v₀⟫_ℂ = ((2 * z.re : ℝ) : ℂ)
    rw [hconj]
    apply Complex.ext <;> simp [two_mul]
  rw [hexp]
  congr 2
  have hv₀_inner : ⟪φ₀ i, v₀⟫_ℂ = ⟪⨂ₜ[ℂ] k, φ₀ k, ψ₀⟫_ℂ :=
    inner_self_partialContraction ψ₀ i φ₀
  have hδv_inner : ⟪φ₀ i, δv⟫_ℂ = ⟪⨂ₜ[ℂ] k, φ₀ k, δψ⟫_ℂ +
      ∑ j ∈ Finset.univ.erase i, ⟪δφ j, partialContraction ψ₀ j φ₀⟫_ℂ := by
    change ⟪φ₀ i, deltaContraction ψ₀ δψ φ₀ δφ i⟫_ℂ = _
    rw [deltaContraction_apply, inner_add_right, inner_self_partialContraction, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hφi : φ₀ i = Function.update φ₀ j (δφ j) i := (Function.update_of_ne hji.symm _ _).symm
    rw [hφi, inner_self_partialContraction, ← inner_partialContraction]
  rw [hv₀_inner, hδv_inner, mul_add, Complex.add_re, Finset.mul_sum, Complex.re_sum]
  suffices hsum_zero :
      (∑ j ∈ Finset.univ.erase i,
        (starRingEnd ℂ ⟪⨂ₜ[ℂ] k, φ₀ k, ψ₀⟫_ℂ * ⟪δφ j, partialContraction ψ₀ j φ₀⟫_ℂ).re) = 0 by
    rw [hsum_zero, add_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hc_j : starRingEnd ℂ ⟪⨂ₜ[ℂ] k, φ₀ k, ψ₀⟫_ℂ = ⟪partialContraction ψ₀ j φ₀, φ₀ j⟫_ℂ := by
    rw [← inner_conj_symm (partialContraction ψ₀ j φ₀) (φ₀ j), inner_self_partialContraction]
  have hterm : starRingEnd ℂ ⟪⨂ₜ[ℂ] k, φ₀ k, ψ₀⟫_ℂ * ⟪δφ j, partialContraction ψ₀ j φ₀⟫_ℂ =
      (sqProductOverlap ψ₀ φ₀ : ℂ) * ⟪δφ j, φ₀ j⟫_ℂ := by
    rw [hc_j, ← inner_smul_right, ← reducedOp_apply, heig j, inner_smul_right]
  rw [hterm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← inner_conj_symm (δφ j) (φ₀ j), Complex.conj_re, horth j, mul_zero]

/-- Subsystem consistency of the first-order eigenvalue shift: for all subsystems `i, j : ι`,
`⟪φ₀ i, ΔM_i (φ₀ i)⟫_ℂ = ⟪φ₀ j, ΔM_j (φ₀ j)⟫_ℂ` on a stationary background under first-order
normalized factor perturbations. -/
theorem inner_deltaReducedOp_congr_subsystem {ψ₀ : ⨂[ℂ] k, H k} (δψ : ⨂[ℂ] k, H k)
    {φ₀ δφ : ∀ k, H k} (hstat : IsStationaryProductState ψ₀ φ₀)
    (horth : ∀ k, (⟪φ₀ k, δφ k⟫_ℂ).re = 0) (i j : ι) :
    ⟪φ₀ i, deltaReducedOp ψ₀ δψ φ₀ δφ i (φ₀ i)⟫_ℂ =
      ⟪φ₀ j, deltaReducedOp ψ₀ δψ φ₀ δφ j (φ₀ j)⟫_ℂ := by
  rw [inner_deltaReducedOp_eq_common_shift δψ hstat horth i,
    inner_deltaReducedOp_eq_common_shift δψ hstat horth j]

/-- For a fixed target state (`δψ = 0`), the first-order scalar shift vanishes identically on any
stationary product background under first-order normalized factor perturbations. -/
theorem inner_deltaReducedOp_zero_eq_zero {ψ₀ : ⨂[ℂ] k, H k} {φ₀ δφ : ∀ k, H k}
    (hstat : IsStationaryProductState ψ₀ φ₀) (horth : ∀ j, (⟪φ₀ j, δφ j⟫_ℂ).re = 0) (i : ι) :
    ⟪φ₀ i, deltaReducedOp ψ₀ 0 φ₀ δφ i (φ₀ i)⟫_ℂ = 0 := by
  rw [inner_deltaReducedOp_eq_common_shift 0 hstat horth i, inner_zero_right, mul_zero,
    Complex.zero_re, mul_zero, Complex.ofReal_zero]

/-- Decoupled Rayleigh--Schrödinger specialization around an exact pure product state
`ψ₀ = ⨂ₜ[ℂ] k, φ₀ k`: when `∀ j, ⟪φ₀ j, δφ j⟫_ℂ = 0`, `deltaContraction` reduces to
`partialContraction δψ i φ₀`, completely decoupling the factor perturbations across subsystems. -/
theorem deltaContraction_tprod_of_inner_eq_zero (δψ : ⨂[ℂ] k, H k) {φ₀ δφ : ∀ k, H k}
    (horth : ∀ j, ⟪φ₀ j, δφ j⟫_ℂ = 0) (i : ι) :
    deltaContraction (⨂ₜ[ℂ] k, φ₀ k) δψ φ₀ δφ i = partialContraction δψ i φ₀ := by
  rw [deltaContraction_apply]
  suffices hsum :
      ∑ j ∈ Finset.univ.erase i,
        partialContraction (⨂ₜ[ℂ] k, φ₀ k) i (Function.update φ₀ j (δφ j)) = 0 by
    rw [hsum, add_zero]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [partialContraction_tprod]
  have hji : j ∈ ({i}ᶜ : Set ι) := Set.mem_compl_singleton_iff.mpr (Finset.ne_of_mem_erase hj)
  have hprod : (∏ k : ({i}ᶜ : Set ι), ⟪Function.update φ₀ j (δφ j) k, φ₀ k⟫_ℂ) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨j, hji⟩) ?_
    simp only [Function.update_self]
    rw [← inner_conj_symm (δφ j) (φ₀ j), horth j, map_zero]
  rw [hprod, zero_smul]

/-- Continuous-linear-map version of the first-order variation
`ΔM_i = |δv_i⟩⟨v_i^{(0)}| + |v_i^{(0)}⟩⟨δv_i|` of the subsystem reduced operator `reducedOp`. -/
def deltaReducedOpCLM (ψ₀ δψ : ⨂[ℂ] k, H k) (φ₀ δφ : ∀ k, H k) (i : ι) : H i →L[ℂ] H i :=
  rankOne ℂ (deltaContraction ψ₀ δψ φ₀ δφ i) (partialContraction ψ₀ i φ₀) +
    rankOne ℂ (partialContraction ψ₀ i φ₀) (deltaContraction ψ₀ δψ φ₀ δφ i)

theorem deltaReducedOpCLM_def (ψ₀ δψ : ⨂[ℂ] k, H k) (φ₀ δφ : ∀ k, H k) (i : ι) :
    deltaReducedOpCLM ψ₀ δψ φ₀ δφ i =
      rankOne ℂ (deltaContraction ψ₀ δψ φ₀ δφ i) (partialContraction ψ₀ i φ₀) +
        rankOne ℂ (partialContraction ψ₀ i φ₀) (deltaContraction ψ₀ δψ φ₀ δφ i) := by
  rfl

@[simp]
theorem deltaReducedOpCLM_apply (ψ₀ δψ : ⨂[ℂ] k, H k) (φ₀ δφ : ∀ k, H k) (i : ι) (ξ : H i) :
    deltaReducedOpCLM ψ₀ δψ φ₀ δφ i ξ =
      ⟪partialContraction ψ₀ i φ₀, ξ⟫_ℂ • deltaContraction ψ₀ δψ φ₀ δφ i +
        ⟪deltaContraction ψ₀ δψ φ₀ δφ i, ξ⟫_ℂ • partialContraction ψ₀ i φ₀ := by
  rfl

@[simp]
theorem deltaReducedOpCLM_toLinearMap (ψ₀ δψ : ⨂[ℂ] k, H k) (φ₀ δφ : ∀ k, H k) (i : ι) :
    (deltaReducedOpCLM ψ₀ δψ φ₀ δφ i).toLinearMap = deltaReducedOp ψ₀ δψ φ₀ δφ i := by
  rfl

private theorem partialContraction_add (ψ₁ ψ₂ : ⨂[ℂ] k, H k) (i : ι) (φ : ∀ k, H k) :
    partialContraction (ψ₁ + ψ₂) i φ =
      partialContraction ψ₁ i φ + partialContraction ψ₂ i φ := by
  simp [partialContraction_def]

private theorem partialContraction_smul (c : ℂ) (ψ : ⨂[ℂ] k, H k) (i : ι) (φ : ∀ k, H k) :
    partialContraction (c • ψ) i φ = c • partialContraction ψ i φ := by
  simp [partialContraction_def]

private theorem hasDerivAt_partialContraction_fixedState (ψ : ⨂[ℂ] k, H k) (φ₀ δφ : ∀ k, H k)
    (i : ι) :
    HasDerivAt (fun ε : ℝ ↦ partialContraction ψ i (perturbedFactor φ₀ δφ ε))
      (∑ j ∈ Finset.univ.erase i, partialContraction ψ i (Function.update φ₀ j (δφ j))) 0 := by
  induction ψ using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    have hf : ∀ k : ({i}ᶜ : Set ι),
        HasDerivAt (fun ε : ℝ ↦ ⟪perturbedFactor φ₀ δφ ε k, x k⟫_ℂ) ⟪δφ k, x k⟫_ℂ 0 := by
      intro k
      have hfun : (fun ε : ℝ ↦ ⟪perturbedFactor φ₀ δφ ε k, x k⟫_ℂ) =
          fun ε : ℝ ↦ ⟪φ₀ k, x k⟫_ℂ + ε • ⟪δφ k, x k⟫_ℂ := by
        ext ε
        rw [perturbedFactor_apply, inner_add_left, inner_smul_left, Complex.conj_ofReal,
          Complex.real_smul]
      rw [hfun]
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ⟪δφ k, x k⟫_ℂ).const_add ⟪φ₀ k, x k⟫_ℂ
    have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset ({i}ᶜ : Set ι)))
      (fun k _ ↦ hf k)
    have hvec := (hprod.smul_const (x i)).fun_const_smul c
    have hfun : (fun ε : ℝ ↦
        partialContraction (c • ⨂ₜ[ℂ] k, x k) i (perturbedFactor φ₀ δφ ε)) =
        fun ε : ℝ ↦ c • (∏ k : ({i}ᶜ : Set ι), ⟪perturbedFactor φ₀ δφ ε k, x k⟫_ℂ) • x i := by
      ext ε
      rw [partialContraction_smul, partialContraction_tprod]
    rw [hfun]
    convert hvec using 1
    rw [Finset.sum_smul, Finset.smul_sum]
    symm
    refine Finset.sum_bij (fun (j : ({i}ᶜ : Set ι)) _ ↦ j.1)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, Finset.ne_of_mem_erase hj⟩, Finset.mem_univ _, rfl⟩)
      fun j _ ↦ ?_
    rw [partialContraction_smul, partialContraction_tprod]
    congr 2
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k : ({i}ᶜ : Set ι) ↦ ⟪Function.update φ₀ j.1 (δφ j.1) k, x k⟫_ℂ) (Finset.mem_univ j)]
    simp only [Function.update_self, smul_eq_mul]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkj : k.1 ≠ j.1 := Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hk)
    rw [perturbedFactor_zero, Function.update_of_ne hkj]
  | add ψ₁ ψ₂ ih₁ ih₂ =>
    have hfun : (fun ε : ℝ ↦ partialContraction (ψ₁ + ψ₂) i (perturbedFactor φ₀ δφ ε)) =
        fun ε : ℝ ↦
          partialContraction ψ₁ i (perturbedFactor φ₀ δφ ε) +
            partialContraction ψ₂ i (perturbedFactor φ₀ δφ ε) := by
      ext ε
      exact partialContraction_add ψ₁ ψ₂ i (perturbedFactor φ₀ δφ ε)
    rw [hfun]
    convert ih₁.fun_add ih₂ using 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact partialContraction_add ψ₁ ψ₂ i (Function.update φ₀ j (δφ j))

/-- Exact directional derivative at `ε = 0` of the perturbed partial contraction
`ε ↦ partialContraction (ψ₀ + ε δψ) i (perturbedFactor φ₀ δφ ε)`, proving that it equals
`deltaContraction ψ₀ δψ φ₀ δφ i`. -/
theorem hasDerivAt_partialContraction_perturbed (ψ₀ δψ : ⨂[ℂ] k, H k) (φ₀ δφ : ∀ k, H k)
    (i : ι) :
    HasDerivAt (fun ε : ℝ ↦
      partialContraction (ψ₀ + (ε : ℂ) • δψ) i (perturbedFactor φ₀ δφ ε))
      (deltaContraction ψ₀ δψ φ₀ δφ i) 0 := by
  have hfun : (fun ε : ℝ ↦
      partialContraction (ψ₀ + (ε : ℂ) • δψ) i (perturbedFactor φ₀ δφ ε)) =
      fun ε : ℝ ↦
        partialContraction ψ₀ i (perturbedFactor φ₀ δφ ε) +
          ε • partialContraction δψ i (perturbedFactor φ₀ δφ ε) := by
    ext ε
    rw [partialContraction_add, partialContraction_smul, Complex.coe_smul]
  rw [hfun]
  have h1 := hasDerivAt_partialContraction_fixedState ψ₀ φ₀ δφ i
  have h2 := (hasDerivAt_id' (0 : ℝ)).fun_smul
    (hasDerivAt_partialContraction_fixedState δψ φ₀ δφ i)
  convert h1.fun_add h2 using 1
  have hφ0 : perturbedFactor φ₀ δφ 0 = φ₀ := funext (perturbedFactor_zero φ₀ δφ)
  rw [deltaContraction_apply, hφ0, zero_smul, one_smul, zero_add, add_comm]

private theorem isBoundedBilinearMap_rankOne_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] :
    IsBoundedBilinearMap ℝ (fun p : E × E ↦ rankOne ℂ p.1 p.2) :=
  { add_left := fun u₁ u₂ v ↦ by
      ext ξ
      simp [rankOne_apply]
    smul_left := fun r u v ↦ by
      ext ξ
      rw [rankOne_apply, smul_apply, rankOne_apply, ← Complex.coe_smul, ← Complex.coe_smul,
        smul_comm]
    add_right := fun u v₁ v₂ ↦ by
      ext ξ
      simp [rankOne_apply]
    smul_right := fun r u v ↦ by
      ext ξ
      rw [rankOne_apply, smul_apply, rankOne_apply, ← Complex.coe_smul, ← Complex.coe_smul,
        inner_smul_left, Complex.conj_ofReal, smul_smul]
    bound := ⟨1, zero_lt_one, fun u v ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (norm_nonneg u) (norm_nonneg v)) fun ξ ↦ ?_
      rw [rankOne_apply, norm_smul]
      calc
        ‖⟪v, ξ⟫_ℂ‖ * ‖u‖ ≤ (‖v‖ * ‖ξ‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm v ξ) (norm_nonneg u)
        _ = ‖u‖ * ‖v‖ * ‖ξ‖ := by ring⟩ }

/-- Exact directional derivative at `ε = 0` of the perturbed rank-one reduced operator curve
`ε ↦ |v_i(ε)⟩⟨v_i(ε)|`, proving that it equals `deltaReducedOpCLM ψ₀ δψ φ₀ δφ i`. -/
theorem hasDerivAt_reducedOpCLM_perturbed (ψ₀ δψ : ⨂[ℂ] k, H k) (φ₀ δφ : ∀ k, H k) (i : ι) :
    HasDerivAt
      (fun ε : ℝ ↦
        rankOne ℂ
          (partialContraction (ψ₀ + (ε : ℂ) • δψ) i (perturbedFactor φ₀ δφ ε))
          (partialContraction (ψ₀ + (ε : ℂ) • δψ) i (perturbedFactor φ₀ δφ ε)))
      (rankOne ℂ (deltaContraction ψ₀ δψ φ₀ δφ i) (partialContraction ψ₀ i φ₀) +
        rankOne ℂ (partialContraction ψ₀ i φ₀) (deltaContraction ψ₀ δψ φ₀ δφ i)) 0 := by
  have hv := hasDerivAt_partialContraction_perturbed ψ₀ δψ φ₀ δφ i
  have hB := (isBoundedBilinearMap_rankOne_real (E := H i)).toContinuousLinearMap
    |>.hasDerivWithinAt_of_bilinear (hv.hasDerivWithinAt (s := Set.univ))
      (hv.hasDerivWithinAt (s := Set.univ))
  rw [hasDerivWithinAt_univ] at hB
  have hφ0 : perturbedFactor φ₀ δφ 0 = φ₀ := funext (perturbedFactor_zero φ₀ δφ)
  have hv0 : partialContraction (ψ₀ + ((0 : ℝ) : ℂ) • δψ) i (perturbedFactor φ₀ δφ 0) =
      partialContraction ψ₀ i φ₀ := by
    rw [hφ0, Complex.ofReal_zero, zero_smul, add_zero]
  simp only [IsBoundedBilinearMap.toContinuousLinearMap_apply] at hB
  rwa [hv0, add_comm] at hB

/-- On any stationary background `hstat : IsStationaryProductState ψ₀ φ₀`, the actual nonlinear
eigenvalue residual along the perturbed curve
`ε ↦ (ψ₀ + ε δψ, perturbedFactor φ₀ δφ ε, sqProductOverlap ψ₀ φ₀ + ε dlam)` vanishes at `ε = 0`
and has exact derivative at `ε = 0` equal to the left-hand side of
`FirstOrderEigenEq ψ₀ φ₀ δφ (deltaReducedOp ψ₀ δψ φ₀ δφ) (sqProductOverlap ψ₀ φ₀) dlam i`. -/
theorem perturbedEigenvalueResidual_zero_and_hasDerivAt {ψ₀ : ⨂[ℂ] k, H k} (δψ : ⨂[ℂ] k, H k)
    {φ₀ : ∀ k, H k} (δφ : ∀ k, H k) (dlam : ℝ) (hstat : IsStationaryProductState ψ₀ φ₀) (i : ι) :
    reducedOp (ψ₀ + ((0 : ℝ) : ℂ) • δψ) i (perturbedFactor φ₀ δφ 0) (perturbedFactor φ₀ δφ 0 i) -
        ((sqProductOverlap ψ₀ φ₀ + 0 * dlam : ℝ) : ℂ) • perturbedFactor φ₀ δφ 0 i = 0 ∧
      HasDerivAt
        (fun ε : ℝ ↦
          reducedOp (ψ₀ + (ε : ℂ) • δψ) i (perturbedFactor φ₀ δφ ε) (perturbedFactor φ₀ δφ ε i) -
            ((sqProductOverlap ψ₀ φ₀ + ε * dlam : ℝ) : ℂ) • perturbedFactor φ₀ δφ ε i)
        ((reducedOp ψ₀ i φ₀ - (sqProductOverlap ψ₀ φ₀ : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i))
            (δφ i) +
          (deltaReducedOp ψ₀ δψ φ₀ δφ i -
            (dlam : ℂ) • (LinearMap.id : H i →ₗ[ℂ] H i)) (φ₀ i)) 0 := by
  let M_ε : ℝ → H i →L[ℂ] H i := fun ε ↦
    rankOne ℂ
      (partialContraction (ψ₀ + (ε : ℂ) • δψ) i (perturbedFactor φ₀ δφ ε))
      (partialContraction (ψ₀ + (ε : ℂ) • δψ) i (perturbedFactor φ₀ δφ ε))
  have hM_apply : ∀ (ε : ℝ) (v : H i),
      M_ε ε v = reducedOp (ψ₀ + (ε : ℂ) • δψ) i (perturbedFactor φ₀ δφ ε) v := fun ε v ↦ by
    rw [reducedOp_def]
    rfl
  have hφ0 : perturbedFactor φ₀ δφ 0 = φ₀ := funext (perturbedFactor_zero φ₀ δφ)
  have hM₀ : M_ε 0 = rankOne ℂ (partialContraction ψ₀ i φ₀) (partialContraction ψ₀ i φ₀) := by
    simp only [M_ε, hφ0, Complex.ofReal_zero, zero_smul, add_zero]
  have hM' : HasDerivAt M_ε (deltaReducedOpCLM ψ₀ δψ φ₀ δφ i) 0 :=
    hasDerivAt_reducedOpCLM_perturbed ψ₀ δψ φ₀ δφ i
  have hstat_i : reducedOp ψ₀ i φ₀ (φ₀ i) = (sqProductOverlap ψ₀ φ₀ : ℂ) • φ₀ i :=
    ((isStationaryProductState_iff ψ₀ φ₀).mp hstat).2 i
  have hres := eigenvalueResidual_zero_and_hasDerivAt ψ₀ φ₀ δφ (sqProductOverlap ψ₀ φ₀) dlam i M_ε
    (deltaReducedOpCLM ψ₀ δψ φ₀ δφ i) hM₀ hM' hstat_i
  simpa only [hM_apply, deltaReducedOpCLM_toLinearMap] using hres

/-- Exact characterization of `FirstOrderEigenEq` on a stationary background: the nonlinear
eigenvalue residual along the perturbed curve `ε ↦ (ψ₀ + ε δψ, φ₀ + ε δφ, Λ₀² + ε dlam)` has
zero derivative at `ε = 0` if and only if
`FirstOrderEigenEq ψ₀ φ₀ δφ (deltaReducedOp ψ₀ δψ φ₀ δφ) (sqProductOverlap ψ₀ φ₀) dlam i`. -/
theorem hasDerivAt_perturbedEigenvalueResidual_zero_iff_firstOrderEigenEq {ψ₀ : ⨂[ℂ] k, H k}
    (δψ : ⨂[ℂ] k, H k) {φ₀ : ∀ k, H k} (δφ : ∀ k, H k) (dlam : ℝ)
    (hstat : IsStationaryProductState ψ₀ φ₀) (i : ι) :
    HasDerivAt
        (fun ε : ℝ ↦
          reducedOp (ψ₀ + (ε : ℂ) • δψ) i (perturbedFactor φ₀ δφ ε) (perturbedFactor φ₀ δφ ε i) -
            ((sqProductOverlap ψ₀ φ₀ + ε * dlam : ℝ) : ℂ) • perturbedFactor φ₀ δφ ε i)
        0 0 ↔
      FirstOrderEigenEq ψ₀ φ₀ δφ (deltaReducedOp ψ₀ δψ φ₀ δφ) (sqProductOverlap ψ₀ φ₀) dlam i := by
  have hd := (perturbedEigenvalueResidual_zero_and_hasDerivAt δψ δφ dlam hstat i).2
  rw [firstOrderEigenEq_iff]
  constructor
  · intro h0
    exact hd.unique h0
  · intro heq
    rwa [heq] at hd

end OperatorVariation

/-! ### Concrete non-degenerate three-qubit GHZ first-order linearization witness -/

section GHZ3Witness

private theorem cons_three_two_lin {α : Type*} (a b c : α) : ![a, b, c] 2 = c :=
  rfl

private theorem partialContraction_ghz3State_ket0 (i : Fin 3) :
    partialContraction ghz3State i (fun _ : Fin 3 ↦ qubitKet0) =
      ((Real.sqrt 2)⁻¹ : ℂ) • qubitKet0 := by
  rw [ghz3State_def, ghzState_def, partialContraction_smul, partialContraction_add,
    partialContraction_tprod, partialContraction_tprod]
  have hp0 : (∏ _ : ({i}ᶜ : Set (Fin 3)), ⟪qubitKet0, qubitKet0⟫_ℂ) = 1 :=
    Finset.prod_eq_one fun _ _ ↦ inner_qubitKet0_self
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hex : ∃ j : Fin 3, j ≠ i := by
    rcases hi with rfl | rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨j, hji⟩ := hex
  have hp1 : (∏ _ : ({i}ᶜ : Set (Fin 3)), ⟪qubitKet0, qubitKet1⟫_ℂ) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨j, hji⟩) inner_qubitKet0_qubitKet1
  rw [hp0, hp1, one_smul, zero_smul, add_zero]

private theorem sum_update_partialContraction_ghz3State_eq_zero {δφ : Fin 3 → SingleQubit}
    (horth : ∀ j : Fin 3, ⟪qubitKet0, δφ j⟫_ℂ = 0) (i : Fin 3) :
    ∑ j ∈ Finset.univ.erase i,
        partialContraction ghz3State i (Function.update (fun _ : Fin 3 ↦ qubitKet0) j (δφ j)) =
      0 := by
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  rw [ghz3State_def, ghzState_def, partialContraction_smul, partialContraction_add,
    partialContraction_tprod, partialContraction_tprod]
  have hp0 :
      (∏ k : ({i}ᶜ : Set (Fin 3)),
        ⟪Function.update (fun _ : Fin 3 ↦ qubitKet0) j (δφ j) k, qubitKet0⟫_ℂ) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨j, hji⟩) ?_
    simp only [Function.update_self]
    rw [← inner_conj_symm (δφ j) qubitKet0, horth j, map_zero]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have hex : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    rcases hi with rfl | rfl | rfl <;> rcases hj3 with rfl | rfl | rfl
    · exact absurd rfl hji
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact absurd rfl hji
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact absurd rfl hji
  obtain ⟨k, hki, hkj⟩ := hex
  have hp1 :
      (∏ m : ({i}ᶜ : Set (Fin 3)),
        ⟪Function.update (fun _ : Fin 3 ↦ qubitKet0) j (δφ j) m, qubitKet1⟫_ℂ) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨k, hki⟩) ?_
    simp only [Function.update_of_ne hkj, inner_qubitKet0_qubitKet1]
  rw [hp0, hp1, zero_smul, zero_smul, add_zero, smul_zero]

/-- Concrete non-degenerate witness instantiating `FirstOrderEigenEq`,
`firstOrderEigenEq_iff_tangent_and_scalarShift`,
`existsUnique_tangent_solution_of_pos_sqProductOverlap`, and
`inner_deltaReducedOp_eq_common_shift` on the three-qubit GHZ state `ghz3State` around the
stationary product state `|000⟩` with nonzero state perturbation `|000⟩ + |100⟩`, nonzero tangent
perturbation `(√2 |1⟩, 0, 0)`, and nonzero scalar eigenvalue shift `√2`. -/
theorem ghz3State_firstOrder_witness :
    let φ₀ : Fin 3 → SingleQubit := fun _ ↦ qubitKet0
    let δψ : ⨂[ℂ] _ : Fin 3, SingleQubit :=
      (⨂ₜ[ℂ] _ : Fin 3, qubitKet0) +
        (⨂ₜ[ℂ] i : Fin 3, ![qubitKet1, qubitKet0, qubitKet0] i)
    let δφ : Fin 3 → SingleQubit := ![(Real.sqrt 2 : ℂ) • qubitKet1, 0, 0]
    let dlam : ℝ := Real.sqrt 2
    IsStationaryProductState ghz3State φ₀ ∧
      0 < sqProductOverlap ghz3State φ₀ ∧
      δψ ≠ 0 ∧
      δφ 0 ≠ 0 ∧
      dlam ≠ 0 ∧
      (∀ i : Fin 3, ⟪φ₀ i, δφ i⟫_ℂ = 0) ∧
      (∀ i : Fin 3,
        FirstOrderEigenEq ghz3State φ₀ δφ (deltaReducedOp ghz3State δψ φ₀ δφ)
          (sqProductOverlap ghz3State φ₀) dlam i) ∧
      (∀ i : Fin 3,
        ⟪φ₀ i, deltaReducedOp ghz3State δψ φ₀ δφ i (φ₀ i)⟫_ℂ = (dlam : ℂ)) ∧
      (∀ i : Fin 3,
        (∃! ξ : SingleQubit,
          ⟪φ₀ i, ξ⟫_ℂ = 0 ∧
            tangentProj φ₀ i
              ((reducedOp ghz3State i φ₀ -
                (sqProductOverlap ghz3State φ₀ : ℂ) •
                  (LinearMap.id : SingleQubit →ₗ[ℂ] SingleQubit))
                (tangentProj φ₀ i ξ)) =
              -tangentProj φ₀ i (deltaReducedOp ghz3State δψ φ₀ δφ i (φ₀ i))) ∧
        (∀ ξ : SingleQubit,
          (⟪φ₀ i, ξ⟫_ℂ = 0 ∧
            tangentProj φ₀ i
              ((reducedOp ghz3State i φ₀ -
                (sqProductOverlap ghz3State φ₀ : ℂ) •
                  (LinearMap.id : SingleQubit →ₗ[ℂ] SingleQubit))
                (tangentProj φ₀ i ξ)) =
              -tangentProj φ₀ i (deltaReducedOp ghz3State δψ φ₀ δφ i (φ₀ i))) →
            ξ = δφ i)) := by
  intro φ₀ δψ δφ dlam
  have hstat : IsStationaryProductState ghz3State φ₀ :=
    ket0Tuple_isStationaryProductState_ghzState (by decide : 2 ≤ 3)
  have hunit : IsUnitFactorTuple φ₀ := ((isStationaryProductState_iff ghz3State φ₀).mp hstat).1
  have hsq : sqProductOverlap ghz3State φ₀ = 1 / 2 :=
    sqProductOverlap_ghzState_ket0 (by decide : 1 ≤ 3)
  have hpos : 0 < sqProductOverlap ghz3State φ₀ := by
    rw [hsq]
    norm_num
  have hdlam_ne : dlam ≠ 0 := by
    dsimp only [dlam]
    positivity
  have horth : ∀ i : Fin 3, ⟪φ₀ i, δφ i⟫_ℂ = 0 := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · simp only [φ₀, δφ, Matrix.cons_val_zero, inner_smul_right, inner_qubitKet0_qubitKet1,
        mul_zero]
    · simp only [φ₀, δφ, Matrix.cons_val_one, Matrix.cons_val_zero, inner_zero_right]
    · simp only [φ₀, δφ, cons_three_two_lin, inner_zero_right]
  have horth_re : ∀ i : Fin 3, (⟪φ₀ i, δφ i⟫_ℂ).re = 0 := fun i ↦ by
    rw [horth i, Complex.zero_re]
  have hδφ0_ne : δφ 0 ≠ 0 := by
    simp only [δφ, Matrix.cons_val_zero]
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hdlam_ne) qubitKet1_isNormalizedState.ne_zero
  have hinner_ghz : ⟪⨂ₜ[ℂ] k, φ₀ k, ghz3State⟫_ℂ = ((Real.sqrt 2)⁻¹ : ℂ) := by
    rw [← inner_self_partialContraction ghz3State (0 : Fin 3) φ₀,
      partialContraction_ghz3State_ket0 0, inner_smul_right]
    simp [φ₀]
  have hinner_δψ : ⟪⨂ₜ[ℂ] k, φ₀ k, δψ⟫_ℂ = 1 := by
    simp only [δψ, φ₀, inner_add_right, PiTensorProduct.inner_tprod, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, cons_three_two_lin, inner_qubitKet0_self,
      inner_qubitKet0_qubitKet1, mul_one, add_zero]
  have hδψ_ne : δψ ≠ 0 := by
    intro h0
    have h1 : (1 : ℂ) = 0 := by
      calc
        (1 : ℂ) = ⟪⨂ₜ[ℂ] k, φ₀ k, δψ⟫_ℂ := hinner_δψ.symm
        _ = 0 := by rw [h0, inner_zero_right]
    exact one_ne_zero h1
  have hshift : ∀ i : Fin 3,
      ⟪φ₀ i, deltaReducedOp ghz3State δψ φ₀ δφ i (φ₀ i)⟫_ℂ = (dlam : ℂ) := by
    intro i
    rw [inner_deltaReducedOp_eq_common_shift δψ hstat horth_re i, hinner_ghz, hinner_δψ, mul_one,
      map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv, Complex.ofReal_re]
    congr 1
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    have hne : Real.sqrt 2 ≠ 0 := hdlam_ne
    dsimp only [dlam]
    field_simp
    linarith
  have hδv : ∀ i : Fin 3,
      deltaContraction ghz3State δψ φ₀ δφ i = partialContraction δψ i φ₀ := by
    intro i
    rw [deltaContraction_apply, sum_update_partialContraction_ghz3State_eq_zero horth i, add_zero]
  have hδv0 : deltaContraction ghz3State δψ φ₀ δφ 0 = qubitKet0 + qubitKet1 := by
    rw [hδv 0]
    simp only [δψ, partialContraction_add, partialContraction_tprod, φ₀, Matrix.cons_val_zero]
    have hp0 : (∏ _ : ({(0 : Fin 3)}ᶜ : Set (Fin 3)), ⟪qubitKet0, qubitKet0⟫_ℂ) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ inner_qubitKet0_self
    have hp1 :
        (∏ k : ({(0 : Fin 3)}ᶜ : Set (Fin 3)),
          ⟪qubitKet0, ![qubitKet1, qubitKet0, qubitKet0] k.1⟫_ℂ) = 1 := by
      refine Finset.prod_eq_one fun k _ ↦ ?_
      rcases k with ⟨m, hm⟩
      have hm3 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm3 with rfl | rfl | rfl
      · exact absurd rfl hm
      · simp [Matrix.cons_val_one]
      · simp [cons_three_two_lin]
    rw [hp0, hp1, one_smul, one_smul]
  have hδv1 : deltaContraction ghz3State δψ φ₀ δφ 1 = qubitKet0 := by
    rw [hδv 1]
    simp only [δψ, partialContraction_add, partialContraction_tprod, φ₀, Matrix.cons_val_one]
    have hp0 : (∏ _ : ({(1 : Fin 3)}ᶜ : Set (Fin 3)), ⟪qubitKet0, qubitKet0⟫_ℂ) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ inner_qubitKet0_self
    have hp1 :
        (∏ k : ({(1 : Fin 3)}ᶜ : Set (Fin 3)),
          ⟪qubitKet0, ![qubitKet1, qubitKet0, qubitKet0] k.1⟫_ℂ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, by decide⟩)
        (by simp [Matrix.cons_val_zero, inner_qubitKet0_qubitKet1])
    rw [hp0, hp1, one_smul, zero_smul, add_zero]
  have hδv2 : deltaContraction ghz3State δψ φ₀ δφ 2 = qubitKet0 := by
    rw [hδv 2]
    simp only [δψ, partialContraction_add, partialContraction_tprod, φ₀, cons_three_two_lin]
    have hp0 : (∏ _ : ({(2 : Fin 3)}ᶜ : Set (Fin 3)), ⟪qubitKet0, qubitKet0⟫_ℂ) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ inner_qubitKet0_self
    have hp1 :
        (∏ k : ({(2 : Fin 3)}ᶜ : Set (Fin 3)),
          ⟪qubitKet0, ![qubitKet1, qubitKet0, qubitKet0] k.1⟫_ℂ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, by decide⟩)
        (by simp [Matrix.cons_val_zero, inner_qubitKet0_qubitKet1])
    rw [hp0, hp1, one_smul, zero_smul, add_zero]
  have htan : ∀ i : Fin 3,
      tangentProj φ₀ i
        ((reducedOp ghz3State i φ₀ -
          (sqProductOverlap ghz3State φ₀ : ℂ) •
            (LinearMap.id : SingleQubit →ₗ[ℂ] SingleQubit))
          (tangentProj φ₀ i (δφ i))) =
        -tangentProj φ₀ i (deltaReducedOp ghz3State δψ φ₀ δφ i (φ₀ i)) := by
    intro i
    have hcomp := LinearMap.congr_fun
      (tangentProj_comp_sub_reducedOp_comp_tangentProj hstat hpos i) (δφ i)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply] at hcomp
    rw [hcomp, (tangentProj_eq_self_iff hunit i (δφ i)).mpr (horth i), hsq]
    have hΔM_tan : tangentProj φ₀ i (deltaReducedOp ghz3State δψ φ₀ δφ i (φ₀ i)) =
        ((Real.sqrt 2)⁻¹ : ℂ) • tangentProj φ₀ i (deltaContraction ghz3State δψ φ₀ δφ i) := by
      rw [deltaReducedOp_apply, partialContraction_ghz3State_ket0 i, map_add, map_smul, map_smul,
        map_smul]
      have hP0 : tangentProj φ₀ i qubitKet0 = 0 := tangentProj_self hunit i
      rw [hP0, smul_zero, smul_zero, add_zero, inner_smul_left, map_inv₀, Complex.conj_ofReal]
      simp only [φ₀, inner_qubitKet0_self, mul_one]
    rw [hΔM_tan]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · rw [hδv0, map_add, tangentProj_self hunit 0, zero_add]
      have hP1 : tangentProj φ₀ 0 qubitKet1 = qubitKet1 :=
        (tangentProj_eq_self_iff hunit 0 qubitKet1).mpr inner_qubitKet0_qubitKet1
      rw [hP1]
      simp only [δφ, Matrix.cons_val_zero, smul_smul, ← neg_smul]
      congr 1
      have hscalar : -((1 / 2 : ℝ) * Real.sqrt 2) = -(Real.sqrt 2)⁻¹ := by
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
        have hne : Real.sqrt 2 ≠ 0 := hdlam_ne
        field_simp
        linarith
      exact_mod_cast hscalar
    · rw [hδv1, tangentProj_self hunit 1, smul_zero, neg_zero]
      simp [δφ, Matrix.cons_val_one]
    · rw [hδv2, tangentProj_self hunit 2, smul_zero, neg_zero]
      simp [δφ, cons_three_two_lin]
  have hfeq : ∀ i : Fin 3,
      FirstOrderEigenEq ghz3State φ₀ δφ (deltaReducedOp ghz3State δψ φ₀ δφ)
        (sqProductOverlap ghz3State φ₀) dlam i := fun i ↦
    (firstOrderEigenEq_iff_tangent_and_scalarShift hstat δφ
      (deltaReducedOp ghz3State δψ φ₀ δφ) dlam i).mpr ⟨htan i, (hshift i).symm⟩
  have huniq : ∀ i : Fin 3,
      (∃! ξ : SingleQubit,
        ⟪φ₀ i, ξ⟫_ℂ = 0 ∧
          tangentProj φ₀ i
            ((reducedOp ghz3State i φ₀ -
              (sqProductOverlap ghz3State φ₀ : ℂ) •
                (LinearMap.id : SingleQubit →ₗ[ℂ] SingleQubit))
              (tangentProj φ₀ i ξ)) =
            -tangentProj φ₀ i (deltaReducedOp ghz3State δψ φ₀ δφ i (φ₀ i))) ∧
      (∀ ξ : SingleQubit,
        (⟪φ₀ i, ξ⟫_ℂ = 0 ∧
          tangentProj φ₀ i
            ((reducedOp ghz3State i φ₀ -
              (sqProductOverlap ghz3State φ₀ : ℂ) •
                (LinearMap.id : SingleQubit →ₗ[ℂ] SingleQubit))
              (tangentProj φ₀ i ξ)) =
            -tangentProj φ₀ i (deltaReducedOp ghz3State δψ φ₀ δφ i (φ₀ i))) →
          ξ = δφ i) := by
    intro i
    have hex := existsUnique_tangent_solution_of_pos_sqProductOverlap hstat hpos
      (deltaReducedOp ghz3State δψ φ₀ δφ) i
    refine ⟨hex, fun ξ hξ ↦ ?_⟩
    obtain ⟨ξ₀, _, hξ₀_uniq⟩ := hex
    exact (hξ₀_uniq ξ hξ).trans (hξ₀_uniq (δφ i) ⟨horth i, htan i⟩).symm
  exact ⟨hstat, hpos, hδψ_ne, hδφ0_ne, hdlam_ne, horth, hfeq, hshift, huniq⟩

end GHZ3Witness

end Papers.arxiv_2511_11300
