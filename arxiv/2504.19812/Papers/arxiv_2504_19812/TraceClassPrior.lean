module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   Jixian Li, Timbwaoga A. J. Ouermi, Chris R. Johnson, "Hyper-differential sensitivity analysis
   with respect to model discrepancy: Prior distributions", arXiv:2504.19812,
   https://arxiv.org/abs/2504.19812. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Papers.arxiv_2504_19812.PriorCovariance
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Trace-Class Elliptic Prior Covariances and Ritz–Galerkin Refinement Limit

This module formalizes the squared-inverse elliptic covariance matrices
`W_u⁻¹ = α_u E_u⁻¹ M_u E_u⁻¹` and `W_z⁻¹ = α_z E_z⁻¹ M_z E_z⁻¹`, their square-root factors
`T = √α E⁻¹ M^{1/2}`, stationary and transient space-time Kronecker covariance operators (including
the Kronecker `ellipticCov` representation), and the discretization refinement limit theorem for
`Tr_{M_θ}(W_θ⁻¹)` in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
for Joseph Hart, Bart van Bloemen Waanders, Jixian Li, Timbwaoga A. J. Ouermi, and Chris R.
Johnson, *Hyper-differential sensitivity analysis with respect to model discrepancy: Prior
distributions* (`arXiv:2504.19812`, `main.tex`).

## Main declarations

* `Papers.arxiv-2504.19812.ellipticCov`, `Papers.arxiv-2504.19812.ellipticFactor`,
  `Papers.arxiv-2504.19812.ellipticFactor_mul_transpose`,
  `Papers.arxiv-2504.19812.posDef_ellipticCov`,
  `Papers.arxiv-2504.19812.weightedTrace_ellipticCov_pos`: squared-inverse elliptic covariance,
  exact square-root factorization `T Tᵀ = α E⁻¹ M E⁻¹`, positive definiteness, and strict
  positivity of the weighted trace.
* `Papers.arxiv-2504.19812.stationaryOperator`, `Papers.arxiv-2504.19812.posDef_stationaryOperator`,
  `Papers.arxiv-2504.19812.transientTimeCov`, `Papers.arxiv-2504.19812.posDef_transientTimeCov`,
  `Papers.arxiv-2504.19812.transientSpaceTimeCov`,
  `Papers.arxiv-2504.19812.transientSpaceTimeCov_scale_invariant`,
  `Papers.arxiv-2504.19812.weightedTrace_transientSpaceTimeCov`,
  `Papers.arxiv-2504.19812.transientTimeElliptic`,
  `Papers.arxiv-2504.19812.posDef_transientTimeElliptic`,
  `Papers.arxiv-2504.19812.transientSpaceTimeCov_eq_ellipticCov_kronecker`: stationary and
  transient space-time Kronecker covariance operators, hyperparameter scaling invariance, trace
  multiplicativity, and equivalence with `ellipticCov α_u (E_time ⊗ₖ E_s) (M_t ⊗ₖ M_s)`.
* `Papers.arxiv-2504.19812.tendsto_galerkinEllipticSolve`,
  `Papers.arxiv-2504.19812.tendsto_weightedTrace_priorCovariance_ritzGalerkin`,
  `Papers.arxiv-2504.19812.tendsto_weightedTrace_priorCovariance_general`,
  `Papers.arxiv-2504.19812.exists_l2_traceClass_refinement_witness`: Ritz–Galerkin variational
  convergence on complete real Hilbert energy spaces `V ↪ Z` via `IsCoercive` Lax–Milgram
  (`IsCoercive.solutionOfFunctional`, `ContinuousLinearMap.gelfandDual`),
  `Matrix.galerkinStiffness`, and `Matrix.gram ℝ`, together with an infinite-support non-constant
  `ℓ²(ℕ)` refinement witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.19812`):
* Section 3.3 (`eqn:Wu_Wz_def`, lines 312–319) and Section 3.4 (line 349): `ellipticCov`,
  `ellipticFactor`, `ellipticFactor_mul_transpose`, `posDef_ellipticCov`,
  `weightedTrace_ellipticCov_pos`, `quadForm_ellipticCov`.
* Section 3.3 (Theorem 2, `thm:trace_class_cov`, lines 320–336) and Appendix B
  (`proof_thm:trace_class_cov`, lines 764–776): `weightedTrace_priorCovariance_elliptic`,
  `tendsto_galerkinEllipticSolve`, `tendsto_weightedTrace_priorCovariance_ritzGalerkin`,
  `tendsto_weightedTrace_priorCovariance_general`, `exists_l2_traceClass_refinement_witness`.
  Note that line 771 of `main.tex` omits the constant scalar factor `α_z` in the intermediate
  algebraic step `z̃ᵀ M_z W_z⁻¹ M_z z̃ = ‖E_z⁻¹ M_z z̃‖_{M_z}²` (which does not affect the
  existence or finiteness of the limit in Theorem 2); our theorems retain the exact factor `α_z`.
* Section 3.3 (Stationary & Transient problems, lines 338–347) and Section 4.2 (line 384):
  `stationaryOperator`, `posDef_stationaryOperator`, `transientTimeCov`, `posDef_transientTimeCov`,
  `transientSpaceTimeCov`, `transientSpaceTimeCov_scale_invariant`,
  `weightedTrace_transientSpaceTimeCov`, `transientTimeElliptic`, `posDef_transientTimeElliptic`,
  `transientSpaceTimeCov_eq_ellipticCov_kronecker`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2504_19812/Errata.lean`:
* Appendix B (`proof_thm:trace_class_cov`, `main.tex:771–773`): writes
  `z̃ᵀ M_z W_z⁻¹ M_z z̃ = ‖E_z⁻¹ M_z z̃‖_{M_z}²` (and limit `‖ℰ_z⁻¹ z̃‖_Z²`), omitting the scalar
  `α_z` from `eqn:Wu_Wz_def` (`main.tex:316`). The formalization retains the exact factor `α_z`.
-/

public section

namespace Papers.arxiv_2504_19812

open Filter Topology
open scoped Matrix Kronecker RealInnerProductSpace MatrixOrder

/-! ### 1. Elliptic squared-inverse covariances and square-root factors -/

section EllipticCovariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared-inverse elliptic covariance matrix `W⁻¹ = α E⁻¹ M E⁻¹`. -/
noncomputable def ellipticCov (α : ℝ) (E M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  α • (E⁻¹ * M * E⁻¹)

theorem ellipticCov_def (α : ℝ) (E M : Matrix ι ι ℝ) :
    ellipticCov α E M = α • (E⁻¹ * M * E⁻¹) := by rfl

/-- Square-root covariance factor `T = √α E⁻¹ M^{1/2}` built with the positive-semidefinite matrix
square root `CFC.sqrt M`. -/
noncomputable def ellipticFactor (α : ℝ) (E M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Real.sqrt α • (E⁻¹ * CFC.sqrt M)

theorem ellipticFactor_def (α : ℝ) (E M : Matrix ι ι ℝ) :
    ellipticFactor α E M = Real.sqrt α • (E⁻¹ * CFC.sqrt M) := by rfl

/-- For `α ≥ 0`, symmetric `E`, and positive-semidefinite `M`, the factor `T = √α E⁻¹ M^{1/2}`
satisfies `T Tᵀ = α E⁻¹ M E⁻¹`. -/
theorem ellipticFactor_mul_transpose {α : ℝ} (hα : 0 ≤ α)
    {E M : Matrix ι ι ℝ} (hE_symm : E.IsSymm) (hM : M.PosSemidef) :
    ellipticFactor α E M * (ellipticFactor α E M)ᵀ = ellipticCov α E M := by
  have hEinv_symm : (E⁻¹)ᵀ = E⁻¹ :=
    (Matrix.transpose_nonsing_inv E).trans (congrArg Inv.inv hE_symm.eq)
  rw [ellipticFactor_def, ellipticCov_def, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hα, Matrix.transpose_mul, hEinv_symm]
  congr 1
  calc E⁻¹ * CFC.sqrt M * ((CFC.sqrt M)ᵀ * E⁻¹)
      = E⁻¹ * (CFC.sqrt M * (CFC.sqrt M)ᵀ) * E⁻¹ := by simp only [Matrix.mul_assoc]
    _ = E⁻¹ * M * E⁻¹ := by rw [hM.sqrt_mul_transpose_sqrt]

private lemma posDef_conj_symm {A S : Matrix ι ι ℝ} (hA : A.PosDef) (hS_symm : S.IsSymm)
    (hS_unit : IsUnit S.det) : (S * A * S).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      hS_symm.eq, hA.isHermitian.isSymm.eq, Matrix.mul_assoc]
  · have hy : S.mulVec x ≠ 0 := fun h0 ↦ hx <| by
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS_unit] using congrArg S⁻¹.mulVec h0
    have heq : star x ⬝ᵥ (S * A * S).mulVec x = star (S.mulVec x) ⬝ᵥ A.mulVec (S.mulVec x) := by
      simp only [star_trivial]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm.eq]
    rw [heq]; exact (Matrix.posDef_iff_dotProduct_mulVec.1 hA).2 hy

/-- Positive definiteness of `α E⁻¹ M E⁻¹` when `α > 0`, `E` is symmetric and nonsingular, and `M`
is positive definite. -/
theorem posDef_ellipticCov {α : ℝ} (hα : 0 < α)
    {E M : Matrix ι ι ℝ} (hE_symm : E.IsSymm) (hE_unit : IsUnit E.det) (hM : M.PosDef) :
    (ellipticCov α E M).PosDef := by
  have hEinv_symm : E⁻¹.IsSymm :=
    (Matrix.transpose_nonsing_inv E).trans (congrArg Inv.inv hE_symm.eq)
  have hEinv_unit : IsUnit E⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hE_unit.ringInverse
  rw [ellipticCov_def]; exact (posDef_conj_symm hM hEinv_symm hEinv_unit).smul hα

/-- Strict positivity of `Tr_M(α E⁻¹ M E⁻¹)` on a nonempty index type when `α > 0`, `E` is
symmetric and nonsingular, and `M` is positive definite. -/
theorem weightedTrace_ellipticCov_pos [Nonempty ι] {α : ℝ} (hα : 0 < α)
    {E M : Matrix ι ι ℝ} (hE_symm : E.IsSymm) (hE_unit : IsUnit E.det) (hM : M.PosDef) :
    0 < weightedTrace M (ellipticCov α E M) :=
  weightedTrace_pos_of_posDef hM (posDef_ellipticCov hα hE_symm hE_unit hM)

/-- Quadratic form identity `z̃ᵀ M_z (α_z E_z⁻¹ M_z E_z⁻¹) M_z z̃ = α_z ‖E_z⁻¹ M_z z̃‖_{M_z}²` for
symmetric `E_z` and `M_z`. -/
theorem quadForm_ellipticCov (α_z : ℝ) {E_z M_z : Matrix ι ι ℝ}
    (hEz_symm : E_z.IsSymm) (hMz_symm : M_z.IsSymm) (z_tilde : ι → ℝ) :
    z_tilde ⬝ᵥ (M_z * ellipticCov α_z E_z M_z * M_z).mulVec z_tilde =
      α_z * weightedNormSq M_z ((E_z⁻¹ * M_z).mulVec z_tilde) := by
  have hEinv_symm : (E_z⁻¹)ᵀ = E_z⁻¹ :=
    (Matrix.transpose_nonsing_inv E_z).trans (congrArg Inv.inv hEz_symm.eq)
  rw [ellipticCov_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, weightedNormSq_def]
  congr 1
  calc z_tilde ⬝ᵥ (M_z * (E_z⁻¹ * M_z * E_z⁻¹) * M_z).mulVec z_tilde
      = z_tilde ⬝ᵥ (M_z * E_z⁻¹).mulVec (M_z.mulVec ((E_z⁻¹ * M_z).mulVec z_tilde)) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = ((M_z * E_z⁻¹)ᵀ.mulVec z_tilde) ⬝ᵥ M_z.mulVec ((E_z⁻¹ * M_z).mulVec z_tilde) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = ((E_z⁻¹ * M_z).mulVec z_tilde) ⬝ᵥ M_z.mulVec ((E_z⁻¹ * M_z).mulVec z_tilde) := by
        rw [Matrix.transpose_mul, hEinv_symm, hMz_symm.eq]

/-- Weighted trace of `W_θ⁻¹` specialized to `W_z⁻¹ = α_z E_z⁻¹ M_z E_z⁻¹`:
`Tr_{M_θ}(W_θ⁻¹) = (1 + α_z ‖E_z⁻¹ M_z z̃‖_{M_z}² + Tr_{M_z}(W_z⁻¹)) * Tr_{M_u}(W_u⁻¹)`. -/
theorem weightedTrace_priorCovariance_elliptic {ι_u ι_z : Type*}
    [Fintype ι_u] [Fintype ι_z] [DecidableEq ι_z]
    (M_u W_u_inv : Matrix ι_u ι_u ℝ)
    (α_z : ℝ) {E_z M_z : Matrix ι_z ι_z ℝ} (hEz_symm : E_z.IsSymm) (hMz_symm : M_z.IsSymm)
    (z_tilde : ι_z → ℝ) :
    weightedTrace (paramMass M_u M_z)
        (priorCovariance W_u_inv (ellipticCov α_z E_z M_z) M_z z_tilde) =
      (1 + α_z * weightedNormSq M_z ((E_z⁻¹ * M_z).mulVec z_tilde) +
        weightedTrace M_z (ellipticCov α_z E_z M_z)) * weightedTrace M_u W_u_inv := by
  rw [weightedTrace_priorCovariance, quadForm_ellipticCov α_z hEz_symm hMz_symm z_tilde]

end EllipticCovariance

/-! ### 2. Stationary and transient covariance operators -/

section StationaryAndTransient

/-- Stationary elliptic discretization matrix `E = β K + M` combining stiffness matrix `K` and
mass matrix `M`. -/
def stationaryOperator {ι : Type*} (β : ℝ) (K M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  β • K + M

theorem stationaryOperator_def {ι : Type*} (β : ℝ) (K M : Matrix ι ι ℝ) :
    stationaryOperator β K M = β • K + M := by rfl

@[simp, grind =]
theorem stationaryOperator_apply {ι : Type*} (β : ℝ) (K M : Matrix ι ι ℝ) (i j : ι) :
    stationaryOperator β K M i j = β * K i j + M i j := by rfl

/-- `stationaryOperator β K M` is positive definite whenever `β ≥ 0`, `K` is positive semidefinite,
and `M` is positive definite. -/
theorem posDef_stationaryOperator {ι : Type*} [Finite ι] {β : ℝ} (hβ : 0 ≤ β)
    {K M : Matrix ι ι ℝ} (hK : K.PosSemidef) (hM : M.PosDef) :
    (stationaryOperator β K M).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [stationaryOperator_def, add_comm, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hM.isHermitian.add (hK.smul hβ).isHermitian, fun x hx ↦ ?_⟩
  have hMx : 0 < star x ⬝ᵥ M.mulVec x := (Matrix.posDef_iff_dotProduct_mulVec.1 hM).2 hx
  have hKx : 0 ≤ star x ⬝ᵥ (β • K).mulVec x :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.1 (hK.smul hβ)).2 x
  rw [Matrix.add_mulVec, dotProduct_add]
  linarith

/-- Temporal covariance matrix `W_t⁻¹ = D(α_t)^{1/2} E_t⁻¹ D(α_t)^{1/2}` with time-dependent
variance weighting `α_t`. -/
noncomputable def transientTimeCov {ι_t : Type*} [Fintype ι_t] [DecidableEq ι_t]
    (α_t : ι_t → ℝ) (E_t : Matrix ι_t ι_t ℝ) : Matrix ι_t ι_t ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (α_t i)) * E_t⁻¹ *
    Matrix.diagonal (fun i ↦ Real.sqrt (α_t i))

theorem transientTimeCov_def {ι_t : Type*} [Fintype ι_t] [DecidableEq ι_t]
    (α_t : ι_t → ℝ) (E_t : Matrix ι_t ι_t ℝ) :
    transientTimeCov α_t E_t =
      Matrix.diagonal (fun i ↦ Real.sqrt (α_t i)) * E_t⁻¹ *
        Matrix.diagonal (fun i ↦ Real.sqrt (α_t i)) := by rfl

/-- Space-time Kronecker covariance matrix `W_u⁻¹ = α_u W_t⁻¹ ⊗ W_s⁻¹` for transient problems. -/
noncomputable def transientSpaceTimeCov {ι_t ι_s : Type*} [Fintype ι_t] [DecidableEq ι_t]
    [Fintype ι_s] [DecidableEq ι_s]
    (α_u : ℝ) (α_t : ι_t → ℝ) (E_t : Matrix ι_t ι_t ℝ) (E_s M_s : Matrix ι_s ι_s ℝ) :
    Matrix (ι_t × ι_s) (ι_t × ι_s) ℝ :=
  α_u • (transientTimeCov α_t E_t ⊗ₖ ellipticCov 1 E_s M_s)

theorem transientSpaceTimeCov_def {ι_t ι_s : Type*} [Fintype ι_t] [DecidableEq ι_t]
    [Fintype ι_s] [DecidableEq ι_s]
    (α_u : ℝ) (α_t : ι_t → ℝ) (E_t : Matrix ι_t ι_t ℝ) (E_s M_s : Matrix ι_s ι_s ℝ) :
    transientSpaceTimeCov α_u α_t E_t E_s M_s =
      α_u • (transientTimeCov α_t E_t ⊗ₖ ellipticCov 1 E_s M_s) := by rfl

/-- Scaling `α_t` by `c > 0` and `α_u` by `c⁻¹` leaves `transientSpaceTimeCov` unchanged. -/
theorem transientSpaceTimeCov_scale_invariant {ι_t ι_s : Type*} [Fintype ι_t] [DecidableEq ι_t]
    [Fintype ι_s] [DecidableEq ι_s]
    {c : ℝ} (hc : 0 < c) (α_u : ℝ) (α_t : ι_t → ℝ)
    (E_t : Matrix ι_t ι_t ℝ) (E_s M_s : Matrix ι_s ι_s ℝ) :
    transientSpaceTimeCov (c⁻¹ * α_u) (fun i ↦ c * α_t i) E_t E_s M_s =
      transientSpaceTimeCov α_u α_t E_t E_s M_s := by
  have hdiag : Matrix.diagonal (fun i ↦ Real.sqrt (c * α_t i)) =
      Real.sqrt c • Matrix.diagonal (fun i ↦ Real.sqrt (α_t i)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Real.sqrt_mul hc.le]
    · simp [h]
  have htime : transientTimeCov (fun i ↦ c * α_t i) E_t = c • transientTimeCov α_t E_t := by
    rw [transientTimeCov_def, transientTimeCov_def, hdiag, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, Real.mul_self_sqrt hc.le]
  rw [transientSpaceTimeCov_def, transientSpaceTimeCov_def, htime, Matrix.smul_kronecker,
    smul_smul]
  congr 1
  field_simp [hc.ne']

/-- Weighted trace multiplicativity `Tr_{M_t ⊗ M_s}(α_u W_t⁻¹ ⊗ W_s⁻¹) =
α_u Tr_{M_t}(W_t⁻¹) Tr_{M_s}(W_s⁻¹)` for transient space-time Kronecker covariances. -/
theorem weightedTrace_transientSpaceTimeCov {ι_t ι_s : Type*} [Fintype ι_t] [DecidableEq ι_t]
    [Fintype ι_s] [DecidableEq ι_s]
    (α_u : ℝ) (α_t : ι_t → ℝ) (M_t E_t : Matrix ι_t ι_t ℝ) (E_s M_s : Matrix ι_s ι_s ℝ) :
    weightedTrace (M_t ⊗ₖ M_s) (transientSpaceTimeCov α_u α_t E_t E_s M_s) =
      α_u * weightedTrace M_t (transientTimeCov α_t E_t) *
        weightedTrace M_s (ellipticCov 1 E_s M_s) := by
  rw [transientSpaceTimeCov_def, weightedTrace_smul, weightedTrace_def,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, weightedTrace_def, weightedTrace_def,
    mul_assoc]

private lemma posDef_cfcSqrt {ι : Type*} [Fintype ι]
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef := by
  set Q := CFC.sqrt A
  set R := CFC.sqrt Q
  have hQ_psd : Q.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)
  have hQ_symm : Qᵀ = Q := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ_psd.isHermitian.eq
  have hR_symm : Rᵀ = R := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR_psd.isHermitian.eq
  have hQQ : Q * Q = A := by simpa [Q, hQ_symm] using hA.posSemidef.sqrt_mul_transpose_sqrt
  have hRR : R * R = Q := by simpa [R, hR_symm] using hQ_psd.sqrt_mul_transpose_sqrt
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hQ_psd.isHermitian, fun x hx ↦ ?_⟩
  have hy : R.mulVec x ≠ 0 := fun h0 ↦ by
    have hQ0 : Q.mulVec x = 0 := by rw [← hRR, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    have hA0 : A.mulVec x = 0 := by rw [← hQQ, ← Matrix.mulVec_mulVec, hQ0, Matrix.mulVec_zero]
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.1 hA).2 hx
    rw [hA0, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have heq : star x ⬝ᵥ Q.mulVec x = ∑ i : ι, (R.mulVec x i) ^ 2 := by
    simp only [star_trivial]; rw [← hRR, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hR_symm, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  rw [heq]; exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀,
    sq_pos_of_ne_zero hi₀⟩

/-- Positive definiteness of `transientTimeCov α_t E_t` when `∀ i, 0 < α_t i` and `E_t.PosDef`. -/
theorem posDef_transientTimeCov {ι_t : Type*} [Fintype ι_t] [DecidableEq ι_t]
    {α_t : ι_t → ℝ} (hα_t : ∀ i, 0 < α_t i) {E_t : Matrix ι_t ι_t ℝ} (hEt : E_t.PosDef) :
    (transientTimeCov α_t E_t).PosDef := by
  have hD_pd : (Matrix.diagonal fun i ↦ Real.sqrt (α_t i)).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ Real.sqrt_pos.mpr (hα_t i)
  exact posDef_conj_symm hEt.inv (Matrix.diagonal_transpose _)
    ((Matrix.isUnit_iff_isUnit_det _).1 hD_pd.isUnit)

/-- Equivalent temporal elliptic matrix
`E_time = M_t^{1/2} (M_t^{1/2} W_t⁻¹ M_t^{1/2})^{-1/2} M_t^{1/2}` satisfying
`E_time⁻¹ M_t E_time⁻¹ = W_t⁻¹` so that the transient space-time Kronecker covariance takes the
squared-inverse elliptic form `α_u (E_time ⊗ E_s)⁻¹ (M_t ⊗ M_s) (E_time ⊗ E_s)⁻¹`. -/
noncomputable def transientTimeElliptic {ι_t : Type*} [Fintype ι_t] [DecidableEq ι_t]
    (α_t : ι_t → ℝ) (E_t M_t : Matrix ι_t ι_t ℝ) : Matrix ι_t ι_t ℝ :=
  CFC.sqrt M_t * (CFC.sqrt (CFC.sqrt M_t * transientTimeCov α_t E_t * CFC.sqrt M_t))⁻¹ *
    CFC.sqrt M_t

theorem transientTimeElliptic_def {ι_t : Type*} [Fintype ι_t] [DecidableEq ι_t]
    (α_t : ι_t → ℝ) (E_t M_t : Matrix ι_t ι_t ℝ) :
    transientTimeElliptic α_t E_t M_t =
      CFC.sqrt M_t * (CFC.sqrt (CFC.sqrt M_t * transientTimeCov α_t E_t * CFC.sqrt M_t))⁻¹ *
        CFC.sqrt M_t := by rfl

/-- Positive definiteness of `transientTimeElliptic α_t E_t M_t` when `∀ i, 0 < α_t i`,
`E_t.PosDef`, and `M_t.PosDef`. -/
theorem posDef_transientTimeElliptic {ι_t : Type*} [Fintype ι_t] [DecidableEq ι_t]
    {α_t : ι_t → ℝ} (hα_t : ∀ i, 0 < α_t i)
    {E_t M_t : Matrix ι_t ι_t ℝ} (hEt : E_t.PosDef) (hMt : M_t.PosDef) :
    (transientTimeElliptic α_t E_t M_t).PosDef := by
  have hS_pd : (CFC.sqrt M_t).PosDef := posDef_cfcSqrt hMt
  have hS_unit : IsUnit (CFC.sqrt M_t).det := (Matrix.isUnit_iff_isUnit_det _).1 hS_pd.isUnit
  have hA_pd := posDef_conj_symm (posDef_transientTimeCov hα_t hEt) hS_pd.isHermitian.isSymm hS_unit
  exact posDef_conj_symm (posDef_cfcSqrt hA_pd).inv hS_pd.isHermitian.isSymm hS_unit

/-- Kronecker squared-inverse elliptic representation of the transient space-time covariance:
when `∀ i, 0 < α_t i`, `E_t.PosDef`, `M_t.PosDef`, and `E_s` is nonsingular, setting
`E_time = transientTimeElliptic α_t E_t M_t` yields
`transientSpaceTimeCov α_u α_t E_t E_s M_s = ellipticCov α_u (E_time ⊗ₖ E_s) (M_t ⊗ₖ M_s)`. -/
theorem transientSpaceTimeCov_eq_ellipticCov_kronecker {ι_t ι_s : Type*}
    [Fintype ι_t] [DecidableEq ι_t] [Fintype ι_s] [DecidableEq ι_s]
    (α_u : ℝ) {α_t : ι_t → ℝ} (hα_t : ∀ i, 0 < α_t i)
    {E_t M_t : Matrix ι_t ι_t ℝ} (hEt : E_t.PosDef) (hMt : M_t.PosDef)
    {E_s : Matrix ι_s ι_s ℝ} (hEs_unit : IsUnit E_s.det) (M_s : Matrix ι_s ι_s ℝ) :
    transientSpaceTimeCov α_u α_t E_t E_s M_s =
      ellipticCov α_u (transientTimeElliptic α_t E_t M_t ⊗ₖ E_s) (M_t ⊗ₖ M_s) := by
  set S := CFC.sqrt M_t
  set W_t_inv := transientTimeCov α_t E_t
  set A := S * W_t_inv * S
  set Q := CFC.sqrt A
  have hS_pd : S.PosDef := posDef_cfcSqrt hMt
  have hS_unit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).1 hS_pd.isUnit
  have hSS : S * S = M_t := by
    simpa [S, hS_pd.isHermitian.isSymm.eq] using hMt.posSemidef.sqrt_mul_transpose_sqrt
  have hA_pd : A.PosDef := posDef_conj_symm (posDef_transientTimeCov hα_t hEt)
    hS_pd.isHermitian.isSymm hS_unit
  have hQ_pd : Q.PosDef := posDef_cfcSqrt hA_pd
  have hQ_unit : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).1 hQ_pd.isUnit
  have hQQ : Q * Q = A := by
    simpa [Q, hQ_pd.isHermitian.isSymm.eq] using hA_pd.posSemidef.sqrt_mul_transpose_sqrt
  set E_time := transientTimeElliptic α_t E_t M_t
  have hEtime_inv : E_time⁻¹ = S⁻¹ * Q * S⁻¹ := Matrix.inv_eq_right_inv <| by
    change (S * Q⁻¹ * S) * (S⁻¹ * Q * S⁻¹) = 1
    calc (S * Q⁻¹ * S) * (S⁻¹ * Q * S⁻¹)
        = S * Q⁻¹ * (S * S⁻¹) * Q * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S * (Q⁻¹ * Q) * S⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hS_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hQ_unit, Matrix.mul_one,
          Matrix.mul_nonsing_inv _ hS_unit]
  have hEtime_unit : IsUnit E_time.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (posDef_transientTimeElliptic hα_t hEt hMt).isUnit
  have hkron_inv : (E_time ⊗ₖ E_s)⁻¹ = E_time⁻¹ ⊗ₖ E_s⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hEtime_unit,
      Matrix.mul_nonsing_inv _ hEs_unit, Matrix.one_kronecker_one]
  have htime_cov : E_time⁻¹ * M_t * E_time⁻¹ = W_t_inv := by
    rw [hEtime_inv, ← hSS]
    calc (S⁻¹ * Q * S⁻¹) * (S * S) * (S⁻¹ * Q * S⁻¹)
        = S⁻¹ * Q * (S⁻¹ * S) * (S * S⁻¹) * Q * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (Q * Q) * S⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hS_unit, Matrix.mul_nonsing_inv _ hS_unit,
            Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (S⁻¹ * S) * W_t_inv * (S * S⁻¹) := by rw [hQQ]; simp only [A, Matrix.mul_assoc]
      _ = W_t_inv := by rw [Matrix.nonsing_inv_mul _ hS_unit,
          Matrix.mul_nonsing_inv _ hS_unit, Matrix.one_mul, Matrix.mul_one]
  rw [ellipticCov_def, hkron_inv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    htime_cov, transientSpaceTimeCov_def, ellipticCov_def, one_smul]

end StationaryAndTransient

/-! ### 3. Ritz–Galerkin variational convergence and refinement limit of `Tr_{M_θ}(W_θ⁻¹)` -/

section TraceClassRefinementLimit

/-- Céa's lemma and Ritz–Galerkin strong convergence for discrete elliptic solves on a complete real
Hilbert energy space `V` continuously embedded into a Hilbert space `Z` via `j : V →L[ℝ] Z`: if
`a : V →L[ℝ] V →L[ℝ] ℝ` is symmetric and `IsCoercive`, the Lax–Milgram variational inverse solution
`u⋆ = ha_coerc.solutionOfFunctional (j.gelfandDual z_lim)` satisfies `a u⋆ w = ⟪z_lim, j w⟫`,
`∑ k, c_approx n k • ψ n k → u⋆` in `V`, and `∑ k, z_tilde n k • j (ψ n k) → z_lim` in `Z`, then
the discrete Ritz–Galerkin solves with coordinate vectors `(E_z(n)⁻¹ * M_z(n)) z̃_n` converge in
`Z` to `j u⋆`. -/
theorem tendsto_galerkinEllipticSolve
    {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {ι_z : ℕ → Type*} [∀ n, Fintype (ι_z n)] [∀ n, DecidableEq (ι_z n)]
    (j : V →L[ℝ] Z)
    {a : V →L[ℝ] V →L[ℝ] ℝ} (ha_symm : ∀ u v, a u v = a v u) (ha_coerc : IsCoercive a)
    (ψ : ∀ n, ι_z n → V) (hψ_li : ∀ n, LinearIndependent ℝ (ψ n))
    (z_tilde : ∀ n, ι_z n → ℝ) (z_lim : Z)
    (hz : Tendsto (fun n ↦ ∑ k : ι_z n, z_tilde n k • j (ψ n k)) atTop (𝓝 z_lim))
    {c_approx : ∀ n, ι_z n → ℝ}
    (happrox : Tendsto (fun n ↦ ∑ k : ι_z n, c_approx n k • ψ n k)
      atTop (𝓝 (ha_coerc.solutionOfFunctional (j.gelfandDual z_lim)))) :
    Tendsto
      (fun n ↦ ∑ k : ι_z n,
        (((Matrix.galerkinStiffness a.toLinearMap₁₂ (ψ n))⁻¹ *
          Matrix.gram ℝ (j ∘ ψ n)).mulVec (z_tilde n) k) • j (ψ n k))
      atTop (𝓝 (j (ha_coerc.solutionOfFunctional (j.gelfandDual z_lim)))) := by
  obtain ⟨c_coerc, hc_pos, ha_coerc_raw⟩ := id ha_coerc
  have ha_coerc_sq (v : V) : c_coerc * ‖v‖ ^ 2 ≤ a v v := by
    simpa [sq, mul_assoc] using ha_coerc_raw v
  set u : V := ha_coerc.solutionOfFunctional (j.gelfandDual z_lim)
  let E_n : ∀ n, Matrix (ι_z n) (ι_z n) ℝ := fun n ↦ Matrix.galerkinStiffness a.toLinearMap₁₂ (ψ n)
  let d : ∀ n, ι_z n → ℝ := fun n ↦ (E_n n)⁻¹ * Matrix.gram ℝ (j ∘ ψ n) |>.mulVec (z_tilde n)
  let u_n : ℕ → V := fun n ↦ ∑ k : ι_z n, d n k • ψ n k
  let v_n : ℕ → V := fun n ↦ ∑ k : ι_z n, c_approx n k • ψ n k
  let z_n : ℕ → Z := fun n ↦ ∑ k : ι_z n, z_tilde n k • j (ψ n k)
  have hcea (n : ℕ) :
      ‖u_n n - v_n n‖ ≤
        c_coerc⁻¹ * (‖z_n n - z_lim‖ * ‖j‖ + ‖a‖ * ‖u - v_n n‖) := by
    have hEn_pd : (E_n n).PosDef := Matrix.posDef_galerkinStiffness (hψ_li n)
      (fun x _ y _ ↦ ha_symm x y) hc_pos (fun w _ ↦ ha_coerc_sq w)
    have hEn_unit : IsUnit (E_n n).det := (Matrix.isUnit_iff_isUnit_det _).1 hEn_pd.isUnit
    have hEn_d : (E_n n).mulVec (d n) = (Matrix.gram ℝ (j ∘ ψ n)).mulVec (z_tilde n) := by
      simp only [d, ← Matrix.mul_assoc, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hEn_unit, Matrix.one_mul]
    set w_n : V := u_n n - v_n n
    have hw_span : w_n = ∑ i : ι_z n, (d n i - c_approx n i) • ψ n i := by
      simp [w_n, u_n, v_n, sub_smul, Finset.sum_sub_distrib]
    have hdisc : a (u_n n) w_n = ⟪z_n n, j w_n⟫ := by
      have hbasis (i : ι_z n) : a (u_n n) (ψ n i) = ⟪z_n n, j (ψ n i)⟫ := by
        have hlhs : a (u_n n) (ψ n i) = ((E_n n).mulVec (d n)) i := by
          simpa [E_n, u_n] using
            (Matrix.mulVec_galerkinStiffness_apply a.toLinearMap₁₂ (ψ n) (d n) i).symm
        have hrhs : ((Matrix.gram ℝ (j ∘ ψ n)).mulVec (z_tilde n)) i = ⟪z_n n, j (ψ n i)⟫ := by
          simp only [Matrix.mulVec, dotProduct, Matrix.gram_apply, Function.comp_apply, z_n,
            sum_inner, real_inner_smul_left]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm]; ring
        rw [hlhs, hEn_d, hrhs]
      rw [hw_span]
      simp only [map_sum, map_smul, smul_eq_mul, inner_sum, real_inner_smul_right, hbasis]
    have hgal : a w_n w_n = ⟪z_n n - z_lim, j w_n⟫ + a (u - v_n n) w_n := by
      have hu_eq : a u w_n = ⟪z_lim, j w_n⟫ := by
        rw [ha_coerc.apply_solutionOfFunctional_eq, ContinuousLinearMap.gelfandDual_apply]
      have hsplit : u_n n - v_n n = (u_n n - u) + (u - v_n n) := by abel
      have hlin : a w_n w_n = (a (u_n n) w_n - a u w_n) + a (u - v_n n) w_n := by
        calc a w_n w_n
            = a ((u_n n - u) + (u - v_n n)) w_n := by rw [← hsplit]
          _ = (a (u_n n) w_n - a u w_n) + a (u - v_n n) w_n := by simp [map_sub]
      rw [hlin, hdisc, hu_eq, inner_sub_left]
    by_cases hw0 : ‖w_n‖ = 0
    · rw [hw0]
      exact mul_nonneg (inv_nonneg.2 hc_pos.le)
        (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    · have hw_pos : 0 < ‖w_n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
      have h1 : c_coerc * ‖w_n‖ ^ 2 ≤
          (‖z_n n - z_lim‖ * ‖j‖ + ‖a‖ * ‖u - v_n n‖) * ‖w_n‖ := by
        calc c_coerc * ‖w_n‖ ^ 2
            ≤ a w_n w_n := ha_coerc_sq w_n
          _ = ⟪z_n n - z_lim, j w_n⟫ + a (u - v_n n) w_n := hgal
          _ ≤ ‖z_n n - z_lim‖ * ‖j w_n‖ + ‖a (u - v_n n) w_n‖ :=
              add_le_add (real_inner_le_norm _ _) (le_abs_self _)
          _ ≤ ‖z_n n - z_lim‖ * (‖j‖ * ‖w_n‖) + ‖a‖ * ‖u - v_n n‖ * ‖w_n‖ := by
              gcongr
              · exact j.le_opNorm w_n
              · exact a.le_opNorm₂ (u - v_n n) w_n
          _ = (‖z_n n - z_lim‖ * ‖j‖ + ‖a‖ * ‖u - v_n n‖) * ‖w_n‖ := by ring
      have h2 : c_coerc * ‖w_n‖ ≤ ‖z_n n - z_lim‖ * ‖j‖ + ‖a‖ * ‖u - v_n n‖ := by
        have hsq : c_coerc * ‖w_n‖ * ‖w_n‖ ≤
            (‖z_n n - z_lim‖ * ‖j‖ + ‖a‖ * ‖u - v_n n‖) * ‖w_n‖ := by
          simpa [sq, mul_assoc] using h1
        exact le_of_mul_le_mul_right hsq hw_pos
      exact (le_inv_mul_iff₀ hc_pos).2 h2
  have hdiff_zero : Tendsto (fun n ↦ u_n n - v_n n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrhs0 : Tendsto
        (fun n ↦ c_coerc⁻¹ * (‖z_n n - z_lim‖ * ‖j‖ + ‖a‖ * ‖u - v_n n‖))
        atTop (𝓝 0) := by
      have hz0 : Tendsto (fun n ↦ ‖z_n n - z_lim‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.1 (by simpa [sub_self] using hz.sub_const z_lim)
      have hv0 : Tendsto (fun n ↦ ‖u - v_n n‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.1
          (by simpa [u, v_n, sub_self] using (tendsto_const_nhds (x := u)).sub happrox)
      simpa using tendsto_const_nhds.mul
        ((hz0.mul_const ‖j‖).add (tendsto_const_nhds.mul hv0))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hcea hrhs0
  have hu_conv : Tendsto u_n atTop (𝓝 u) := by
    simpa [u_n, v_n, u] using hdiff_zero.add happrox
  have hj_conv : Tendsto (fun n ↦ j (u_n n)) atTop (𝓝 (j u)) :=
    (j.continuous.tendsto u).comp hu_conv
  convert hj_conv using 1
  funext n
  simp [u_n, d, E_n, map_sum, map_smul]

/-- General sequence refinement limit for `Tr_{M_θ}(W_θ⁻¹)`: if `Tr_{M_u(n)}(W_u(n)⁻¹) → L_u`,
`Tr_{M_z(n)}(W_z(n)⁻¹) → L_z`, and `‖E_z(n)⁻¹ M_z(n) z̃(n)‖_{M_z(n)}² → L_op`, then
`Tr_{M_θ(n)}(W_θ(n)⁻¹)` converges to `(1 + α_z * L_op + L_z) * L_u`. -/
theorem tendsto_weightedTrace_priorCovariance_general
    {ι_u ι_z : ℕ → Type*}
    [∀ n, Fintype (ι_u n)] [∀ n, Fintype (ι_z n)] [∀ n, DecidableEq (ι_z n)]
    (M_u W_u_inv : ∀ n, Matrix (ι_u n) (ι_u n) ℝ)
    (α_z : ℝ) (E_z M_z : ∀ n, Matrix (ι_z n) (ι_z n) ℝ)
    (hEz_symm : ∀ n, (E_z n).IsSymm) (hMz_symm : ∀ n, (M_z n).IsSymm)
    (z_tilde : ∀ n, ι_z n → ℝ)
    {L_u L_z L_op : ℝ}
    (hLu : Tendsto (fun n ↦ weightedTrace (M_u n) (W_u_inv n)) atTop (𝓝 L_u))
    (hLz : Tendsto (fun n ↦ weightedTrace (M_z n) (ellipticCov α_z (E_z n) (M_z n)))
      atTop (𝓝 L_z))
    (hLop : Tendsto (fun n ↦ weightedNormSq (M_z n) (((E_z n)⁻¹ * M_z n).mulVec (z_tilde n)))
      atTop (𝓝 L_op)) :
    Tendsto (fun n ↦ weightedTrace (paramMass (M_u n) (M_z n))
        (priorCovariance (W_u_inv n) (ellipticCov α_z (E_z n) (M_z n)) (M_z n) (z_tilde n)))
      atTop (𝓝 ((1 + α_z * L_op + L_z) * L_u)) := by
  have heq : (fun n ↦ weightedTrace (paramMass (M_u n) (M_z n))
        (priorCovariance (W_u_inv n) (ellipticCov α_z (E_z n) (M_z n)) (M_z n) (z_tilde n))) =
      fun n ↦ (1 + α_z * weightedNormSq (M_z n) (((E_z n)⁻¹ * M_z n).mulVec (z_tilde n)) +
        weightedTrace (M_z n) (ellipticCov α_z (E_z n) (M_z n))) *
        weightedTrace (M_u n) (W_u_inv n) := by
    funext n
    exact weightedTrace_priorCovariance_elliptic (M_u n) (W_u_inv n) α_z
      (hEz_symm n) (hMz_symm n) (z_tilde n)
  rw [heq]
  exact (((tendsto_const_nhds.add (tendsto_const_nhds.mul hLop)).add hLz).mul hLu)

/-- Hilbert-space Ritz–Galerkin discretization refinement limit for `Tr_{M_θ}(W_θ⁻¹)`: given a
real Hilbert space `U` with Galerkin bases `η n` (`M_u(n) = Matrix.gram ℝ (η n)`), a real Hilbert
space `Z` with complete Hilbert energy space `V` continuously embedded via `j : V →L[ℝ] Z`,
symmetric `IsCoercive` elliptic form `a : V →L[ℝ] V →L[ℝ] ℝ`, Galerkin bases `ψ n` in `V`
approximating `V` (`∀ v : V, ∃ c, ∑ k, c n k • ψ n k → v`) and generating
`M_z(n) = Matrix.gram ℝ (j ∘ ψ n)` and `E_z(n) = Matrix.galerkinStiffness a.toLinearMap₁₂ (ψ n)`,
and discrete optimization solutions `z̃_h(n) → z_lim` in `Z`, if `Tr_{M_u(n)}(W_u(n)⁻¹) → L_u` and
`Tr_{M_z(n)}(W_z(n)⁻¹) → L_z`, then `Tr_{M_θ(n)}(W_θ(n)⁻¹)` converges to
`(1 + α_z * ‖j (ha_coerc.solutionOfFunctional (j.gelfandDual z_lim))‖² + L_z) * L_u`. -/
theorem tendsto_weightedTrace_priorCovariance_ritzGalerkin
    {U V Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {ι_u ι_z : ℕ → Type*}
    [∀ n, Fintype (ι_u n)] [∀ n, Fintype (ι_z n)] [∀ n, DecidableEq (ι_z n)]
    (η : ∀ n, ι_u n → U)
    (W_u_inv : ∀ n, Matrix (ι_u n) (ι_u n) ℝ)
    (j : V →L[ℝ] Z)
    {a : V →L[ℝ] V →L[ℝ] ℝ} (ha_symm : ∀ u v, a u v = a v u) (ha_coerc : IsCoercive a)
    (ψ : ∀ n, ι_z n → V) (hψ_li : ∀ n, LinearIndependent ℝ (ψ n))
    (hdense : ∀ v : V, ∃ c : ∀ n, ι_z n → ℝ,
      Tendsto (fun n ↦ ∑ k : ι_z n, c n k • ψ n k) atTop (𝓝 v))
    (α_z : ℝ) (z_tilde : ∀ n, ι_z n → ℝ) (z_lim : Z)
    (hz : Tendsto (fun n ↦ ∑ k : ι_z n, z_tilde n k • j (ψ n k)) atTop (𝓝 z_lim))
    {L_u L_z : ℝ}
    (hLu : Tendsto (fun n ↦ weightedTrace (Matrix.gram ℝ (η n)) (W_u_inv n)) atTop (𝓝 L_u))
    (hLz : Tendsto (fun n ↦ weightedTrace (Matrix.gram ℝ (j ∘ ψ n))
        (ellipticCov α_z (Matrix.galerkinStiffness a.toLinearMap₁₂ (ψ n))
          (Matrix.gram ℝ (j ∘ ψ n))))
      atTop (𝓝 L_z)) :
    Tendsto (fun n ↦ weightedTrace
        (paramMass (Matrix.gram ℝ (η n)) (Matrix.gram ℝ (j ∘ ψ n)))
        (priorCovariance (W_u_inv n)
          (ellipticCov α_z (Matrix.galerkinStiffness a.toLinearMap₁₂ (ψ n))
            (Matrix.gram ℝ (j ∘ ψ n)))
          (Matrix.gram ℝ (j ∘ ψ n)) (z_tilde n)))
      atTop (𝓝 ((1 + α_z * ‖j (ha_coerc.solutionOfFunctional (j.gelfandDual z_lim))‖ ^ 2 + L_z) *
        L_u)) := by
  obtain ⟨c_approx, happrox⟩ := hdense (ha_coerc.solutionOfFunctional (j.gelfandDual z_lim))
  have hsolve := tendsto_galerkinEllipticSolve j ha_symm ha_coerc ψ hψ_li z_tilde z_lim hz happrox
  have hLop : Tendsto
      (fun n ↦ weightedNormSq (Matrix.gram ℝ (j ∘ ψ n))
        (((Matrix.galerkinStiffness a.toLinearMap₁₂ (ψ n))⁻¹ *
          Matrix.gram ℝ (j ∘ ψ n)).mulVec (z_tilde n)))
      atTop (𝓝 (‖j (ha_coerc.solutionOfFunctional (j.gelfandDual z_lim))‖ ^ 2)) := by
    have heq : (fun n ↦ weightedNormSq (Matrix.gram ℝ (j ∘ ψ n))
          (((Matrix.galerkinStiffness a.toLinearMap₁₂ (ψ n))⁻¹ *
            Matrix.gram ℝ (j ∘ ψ n)).mulVec (z_tilde n))) =
        fun n ↦ ‖∑ k : ι_z n,
          (((Matrix.galerkinStiffness a.toLinearMap₁₂ (ψ n))⁻¹ *
            Matrix.gram ℝ (j ∘ ψ n)).mulVec (z_tilde n) k) • j (ψ n k)‖ ^ 2 := by
      funext n
      exact weightedNormSq_gram (j ∘ ψ n) _
    rw [heq]
    exact hsolve.norm.pow 2
  exact tendsto_weightedTrace_priorCovariance_general
    (fun n ↦ Matrix.gram ℝ (η n)) W_u_inv α_z
    (fun n ↦ Matrix.galerkinStiffness a.toLinearMap₁₂ (ψ n)) (fun n ↦ Matrix.gram ℝ (j ∘ ψ n))
    (fun n ↦ Matrix.isSymm_galerkinStiffness (ψ n) ha_symm)
    (fun n ↦ (Matrix.isHermitian_gram (𝕜 := ℝ) (j ∘ ψ n)).isSymm)
    z_tilde hLu hLz hLop

/-! ### 4. Infinite-dimensional `ℓ²(ℕ)` witness for the trace-class refinement limit -/

private noncomputable def l2DiagShiftInvLinear :
    lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun v := ⟨fun k ↦ v k / ((k : ℝ) + 1), by
    refine memℓp_gen ?_
    have hv := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).1 (lp.memℓp v)
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hv
    have hk_pos : 0 < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hle : ‖v k / ((k : ℝ) + 1)‖ ≤ ‖v k‖ := by
      rw [norm_div, Real.norm_of_nonneg hk_pos.le]
      exact div_le_self (norm_nonneg _) hk1
    exact Real.rpow_le_rpow (norm_nonneg _) hle (by norm_num)⟩
  map_add' u v := by ext k; exact add_div (u k) (v k) ((k : ℝ) + 1)
  map_smul' c v := by ext k; simp [mul_div_assoc]

private noncomputable def l2DiagShiftInv :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  l2DiagShiftInvLinear.mkContinuous 1 fun v ↦ by
    rw [one_mul]
    have hsq : ‖l2DiagShiftInvLinear v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine Summable.tsum_le_tsum (fun k ↦ ?_)
        (lp.summable_inner _ _) (lp.summable_inner _ _)
      have hk_pos : 0 < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      simp only [l2DiagShiftInvLinear, LinearMap.coe_mk, AddHom.coe_mk, real_inner_self_eq_norm_sq]
      have hle : ‖v k / ((k : ℝ) + 1)‖ ≤ ‖v k‖ := by
        rw [norm_div, Real.norm_of_nonneg hk_pos.le]
        exact div_le_self (norm_nonneg _) hk1
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- Genuine infinite-dimensional Hilbert-space witness on `U = V = Z = ℓ²(ℕ)` verifying all
hypotheses of `tendsto_weightedTrace_priorCovariance_ritzGalerkin` simultaneously: the Sobolev-like
embedding `j(v)_k = v_k / (k + 1)` induces unbounded Galerkin elliptic matrices
`E_z(n) = diag((k + 1)²)` on the `Z`-orthonormal basis `e_0, …, e_n`, `z_lim_k = (k + 1)⁻¹` has
strictly nonzero infinite support (`∀ k, z_lim k ≠ 0`) with non-constant finite-element truncations
`z_tilde n`, `span(ψ n)` approximates every vector in `V`, and `Tr_{M_θ(n)}(W_θ(n)⁻¹)` converges to
`(1 + ‖j(ℰ_z⁻¹ z_lim)‖² + L_z) * L_u > 0`. -/
theorem exists_l2_traceClass_refinement_witness :
    ∃ (η ψ : ∀ n, Fin (n + 1) → lp (fun _ : ℕ ↦ ℝ) 2)
      (W_u_inv : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (j : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (a : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ)
      (ha_coerc : IsCoercive a)
      (z_tilde : ∀ n, Fin (n + 1) → ℝ)
      (z_lim : lp (fun _ : ℕ ↦ ℝ) 2)
      (L_u L_z : ℝ),
      0 < L_u ∧ 0 < L_z ∧ (∀ k : ℕ, z_lim k ≠ 0) ∧
      (∀ n, LinearIndependent ℝ (ψ n)) ∧
      (∀ v : lp (fun _ : ℕ ↦ ℝ) 2, ∃ c : ∀ n, Fin (n + 1) → ℝ,
        Tendsto (fun n ↦ ∑ k : Fin (n + 1), c n k • ψ n k) atTop (𝓝 v)) ∧
      Tendsto (fun n ↦ weightedTrace
          (paramMass (Matrix.gram ℝ (η n)) (Matrix.gram ℝ (j ∘ ψ n)))
          (priorCovariance (W_u_inv n)
            (ellipticCov 1 (Matrix.galerkinStiffness a.toLinearMap₁₂ (ψ n))
              (Matrix.gram ℝ (j ∘ ψ n)))
            (Matrix.gram ℝ (j ∘ ψ n)) (z_tilde n)))
        atTop (𝓝 ((1 + 1 * ‖j (ha_coerc.solutionOfFunctional (j.gelfandDual z_lim))‖ ^ 2 + L_z) *
          L_u)) := by
  have hsum2 : Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹) := by
    have hshift : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.2 (by norm_num)
    norm_cast at hshift
    simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hshift
  have hsum4 : Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 4)⁻¹) := by
    have hshift : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (4 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.2 (by norm_num)
    norm_cast at hshift
    simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hshift
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ lp.single 2 k 1
  let η : ∀ n, Fin (n + 1) → lp (fun _ : ℕ ↦ ℝ) 2 := fun n i ↦ e i.1
  let ψ : ∀ n, Fin (n + 1) → lp (fun _ : ℕ ↦ ℝ) 2 := fun n i ↦ (((i.1 : ℝ) + 1)) • e i.1
  let j := l2DiagShiftInv
  let a : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ := innerSL ℝ
  have ha_coerc : IsCoercive a := ⟨1, zero_lt_one, fun v ↦ by
    change 1 * ‖v‖ * ‖v‖ ≤ ⟪v, v⟫
    rw [one_mul, real_inner_self_eq_norm_sq, sq]⟩
  let W_u_inv : ∀ n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun n ↦
    Matrix.diagonal fun i ↦ (((i.1 : ℝ) + 1) ^ 2)⁻¹
  let z_lim : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun k ↦ (((k : ℝ) + 1))⁻¹, by
    refine memℓp_gen ?_
    refine hsum2.congr fun k ↦ ?_
    have hk_pos : 0 < (k : ℝ) + 1 := by positivity
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (inv_nonneg.2 hk_pos.le),
      inv_pow]⟩
  let z_tilde : ∀ n, Fin (n + 1) → ℝ := fun _ i ↦ z_lim i.1
  have hj_apply (v : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) : j v k = v k / ((k : ℝ) + 1) := rfl
  have hsingle_smul (k : ℕ) (r : ℝ) : r • e k = lp.single 2 k r := by
    ext m
    by_cases hmk : m = k
    · subst hmk; simp [e]
    · simp [e, Pi.single_eq_of_ne hmk]
  have hj_ψ (n : ℕ) (i : Fin (n + 1)) : j (ψ n i) = e i.1 := by
    ext k
    have hk : ((i.1 : ℝ) + 1) ≠ 0 := by positivity
    by_cases hik : k = i.1
    · subst hik; simp [hj_apply, ψ, e, mul_inv_cancel₀ hk]
    · simp [hj_apply, ψ, e, Pi.single_eq_of_ne hik]
  have hgram_e (n : ℕ) : Matrix.gram ℝ (η n) = 1 := by
    ext i k
    rw [Matrix.gram_apply, Matrix.one_apply]
    by_cases h : i = k
    · subst h; simp only [↓reduceIte]
      change ⟪e i.1, e i.1⟫ = 1; dsimp only [e]; rw [lp.inner_single_left]; simp
    · have hval : i.1 ≠ k.1 := fun heq ↦ h (Fin.ext heq)
      simp only [h, ↓reduceIte]
      change ⟪e i.1, e k.1⟫ = 0
      dsimp only [e]; rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hval]; simp
  have hgram_jψ (n : ℕ) : Matrix.gram ℝ (j ∘ ψ n) = 1 := by
    rw [show j ∘ ψ n = η n from funext (hj_ψ n), hgram_e]
  have hψ_li (n : ℕ) : LinearIndependent ℝ (ψ n) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v i.1) hc
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, ψ, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply] at h0
    have hsum : (∑ x : Fin (n + 1), c x * (((x.1 : ℝ) + 1) * (e x.1) i.1)) =
        c i * ((i.1 : ℝ) + 1) := by
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro b _ hbi
        have hne : i.1 ≠ b.1 := fun heq ↦ hbi (Fin.ext heq.symm)
        simp [e, Pi.single_eq_of_ne hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at h0
    have hpos : ((i.1 : ℝ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h0).resolve_right hpos
  have hgal (n : ℕ) :
      Matrix.galerkinStiffness a.toLinearMap₁₂ (ψ n) =
        Matrix.diagonal fun i : Fin (n + 1) ↦ ((i.1 : ℝ) + 1) ^ 2 := by
    ext i k
    rw [Matrix.galerkinStiffness_apply]
    change ⟪ψ n k, ψ n i⟫ = _
    by_cases hik : i = k
    · subst hik
      simp only [ψ, e, real_inner_smul_left, real_inner_smul_right, lp.inner_single_left,
        lp.single_apply_self, Matrix.diagonal_apply_eq]
      simp [sq]
    · have hne : i.1 ≠ k.1 := fun heq ↦ hik (Fin.ext heq)
      rw [Matrix.diagonal_apply_ne _ hik]
      simp only [ψ, e, real_inner_smul_left, real_inner_smul_right, lp.inner_single_left,
        lp.single_apply]
      simp [Pi.single_eq_of_ne hne.symm]
  have hdense (v : lp (fun _ : ℕ ↦ ℝ) 2) : ∃ c : ∀ n, Fin (n + 1) → ℝ,
      Tendsto (fun n ↦ ∑ k : Fin (n + 1), c n k • ψ n k) atTop (𝓝 v) := by
    refine ⟨fun _ i ↦ v i.1 * (((i.1 : ℝ) + 1))⁻¹, ?_⟩
    have heq : (fun n ↦ ∑ i : Fin (n + 1), (v i.1 * (((i.1 : ℝ) + 1))⁻¹) • ψ n i) =
        fun n ↦ ∑ k ∈ Finset.range (n + 1), lp.single 2 k (v k) := by
      funext n
      have hterm (i : Fin (n + 1)) :
          (v i.1 * (((i.1 : ℝ) + 1))⁻¹) • ψ n i = lp.single 2 i.1 (v i.1) := by
        have hk : ((i.1 : ℝ) + 1) ≠ 0 := by positivity
        dsimp only [ψ]
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hk, mul_one, hsingle_smul]
      simp_rw [hterm]
      exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ lp.single 2 k (v k)) (n + 1)
    rw [heq]
    exact (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) v).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
  have hz_conv : Tendsto (fun n ↦ ∑ i : Fin (n + 1), z_tilde n i • j (ψ n i))
      atTop (𝓝 z_lim) := by
    have heq : (fun n ↦ ∑ i : Fin (n + 1), z_tilde n i • j (ψ n i)) =
        fun n ↦ ∑ k ∈ Finset.range (n + 1), lp.single 2 k (z_lim k) := by
      funext n
      simp_rw [hj_ψ, z_tilde, hsingle_smul]
      exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ lp.single 2 k (z_lim k)) (n + 1)
    rw [heq]
    exact (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) z_lim).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
  let L_u : ℝ := ∑' k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹
  let L_z : ℝ := ∑' k : ℕ, (((k : ℝ) + 1) ^ 4)⁻¹
  have hLu_pos : 0 < L_u := hsum2.tsum_pos (fun k ↦ by positivity) 0 (by norm_num)
  have hLz_pos : 0 < L_z := hsum4.tsum_pos (fun k ↦ by positivity) 0 (by norm_num)
  have hLu_tendsto :
      Tendsto (fun n ↦ weightedTrace (Matrix.gram ℝ (η n)) (W_u_inv n)) atTop (𝓝 L_u) := by
    have heq : (fun n ↦ weightedTrace (Matrix.gram ℝ (η n)) (W_u_inv n)) =
        fun n ↦ ∑ k ∈ Finset.range (n + 1), (((k : ℝ) + 1) ^ 2)⁻¹ := by
      funext n
      rw [hgram_e, weightedTrace_def, Matrix.one_mul, Matrix.trace]
      simp only [W_u_inv, Matrix.diag_apply, Matrix.diagonal_apply_eq]
      exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹) (n + 1)
    rw [heq]
    exact hsum2.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hLz_tendsto :
      Tendsto (fun n ↦ weightedTrace (Matrix.gram ℝ (j ∘ ψ n))
        (ellipticCov 1 (Matrix.galerkinStiffness a.toLinearMap₁₂ (ψ n))
          (Matrix.gram ℝ (j ∘ ψ n)))) atTop (𝓝 L_z) := by
    have heq : (fun n ↦ weightedTrace (Matrix.gram ℝ (j ∘ ψ n))
          (ellipticCov 1 (Matrix.galerkinStiffness a.toLinearMap₁₂ (ψ n))
            (Matrix.gram ℝ (j ∘ ψ n)))) =
        fun n ↦ ∑ k ∈ Finset.range (n + 1), (((k : ℝ) + 1) ^ 4)⁻¹ := by
      funext n
      have hinv : (Matrix.diagonal fun i : Fin (n + 1) ↦ ((i.1 : ℝ) + 1) ^ 2)⁻¹ =
          Matrix.diagonal fun i : Fin (n + 1) ↦ (((i.1 : ℝ) + 1) ^ 2)⁻¹ := by
        apply Matrix.inv_eq_right_inv
        rw [Matrix.diagonal_mul_diagonal]
        ext i k
        by_cases h : i = k
        · subst h
          have hpos : (((i.1 : ℝ) + 1) ^ 2) ≠ 0 := by positivity
          simp [mul_inv_cancel₀ hpos]
        · simp [h]
      rw [hgram_jψ, hgal, ellipticCov_def, one_smul, Matrix.mul_one, hinv,
        Matrix.diagonal_mul_diagonal, weightedTrace_def, Matrix.one_mul, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq]
      rw [Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹ * (((k : ℝ) + 1) ^ 2)⁻¹) (n + 1)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_inv]; congr 1; ring
    rw [heq]
    exact hsum4.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hzlim_supp (k : ℕ) : z_lim k ≠ 0 := inv_ne_zero (by positivity)
  have hmain := tendsto_weightedTrace_priorCovariance_ritzGalerkin
    η W_u_inv j (fun u v ↦ real_inner_comm v u) ha_coerc ψ hψ_li hdense 1 z_tilde z_lim hz_conv
    hLu_tendsto hLz_tendsto
  exact ⟨η, ψ, W_u_inv, j, a, ha_coerc, z_tilde, z_lim, L_u, L_z, hLu_pos, hLz_pos, hzlim_supp,
    hψ_li, hdense, hmain⟩

end TraceClassRefinementLimit

end Papers.arxiv_2504_19812
