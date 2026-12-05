module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Tucek, Miloslav Capek, Lukas Jelinek,
   "Density-Based Topology Optimization for Characteristic Modes Manipulation",
   arXiv:2502.03985v1, https://arxiv.org/abs/2502.03985v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_03985/README.md.
-/

public import Papers.arxiv_2502_03985.GeneralizedEigenmodes
public import Papers.arxiv_2502_03985.MaterialInterpolation
public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real Adjoint Sensitivity Analysis and Implicit Eigenbranch for Lossy CMA

This module formalizes the state-space parametrization, unit-radiated-power and phase-anchoring
normalization constraints, the `(2N + 2)`-component real governing residual, the augmented
Lagrangian, the `(2N + 2) × (2N + 2)` real block adjoint system, direct sensitivity elimination,
and the implicit-function-theorem smooth eigenbranch bridge to `AdjointSensitivity.FirstOrder` for
lossy characteristic mode analysis (CMA) in Jonas Tucek, Miloslav Capek, and Lukas Jelinek,
*Density-Based Topology Optimization for Characteristic Modes Manipulation* (`arXiv:2502.03985v1`,
Appendix B `\label{app:adjoint}`, ll. 1112–1192).

Singularity and invertibility criteria,
the reduced `(N + 1) × (N + 1)` complex adjoint system, and concrete objective sensitivity
instantiations are proved in `Papers.arxiv_2502_03985.AdjointReduction`.

## Main declarations

* `Papers.arxiv_2502_03985.packState`, `Papers.arxiv_2502_03985.stateRe`,
  `Papers.arxiv_2502_03985.stateIm`, `Papers.arxiv_2502_03985.stateLam`,
  `Papers.arxiv_2502_03985.stateDelta`, `Papers.arxiv_2502_03985.stateComplex`,
  `Papers.arxiv_2502_03985.stateXi`: flat state-vector packing on `n ⊕ n ⊕ Fin 2` for
  `(I_Re, I_Im, λ, δ)` and complex reconstruction `I = I_Re + i I_Im`, `ξ = λ - i δ`.
* `Papers.arxiv_2502_03985.IsNormalizedCMAMode`,
  `Papers.arxiv_2502_03985.IsPhaseAnchoredMode`,
  `Papers.arxiv_2502_03985.IsMaxNormIndex`,
  `Papers.arxiv_2502_03985.exists_normalized_phaseAnchored_lossyCMAMode`: unit radiated-power and
  max-entry phase-anchoring constraints and canonical complex scalar rescaling of any lossy CMA
  mode.
* `Papers.arxiv_2502_03985.cmaStateResidual`,
  `Papers.arxiv_2502_03985.cmaStateResidual_eq_zero_iff`: real `(2N + 2)`-component governing
  residual equivalent to `IsLossyCMAMode ∧ IsNormalizedCMAMode ∧ IsPhaseAnchoredMode`.
* `Papers.arxiv_2502_03985.augmentedLagrangian`,
  `Papers.arxiv_2502_03985.cmaAdjointMatrix`,
  `Papers.arxiv_2502_03985.cmaAdjointRHS`,
  `Papers.arxiv_2502_03985.hasDerivAt_augmentedLagrangian`,
  `Papers.arxiv_2502_03985.hasDerivAt_comp_of_cmaAdjointMatrix`,
  `Papers.arxiv_2502_03985.exists_eq26_delta_bracket_sign_discrepancy`: augmented Lagrangian,
  `(2N + 2) × (2N + 2)` block adjoint operator and right-hand side, exact total derivative, direct
  elimination of state derivatives, and `2 × 2` feasible eigenbranch witness for the `∂δ/∂ρ`
  bracket sign in Eq. (26).
* `Papers.arxiv_2502_03985.flipSign4`,
  `Papers.arxiv_2502_03985.contDiffOn_cmaStateResidual`,
  `Papers.arxiv_2502_03985.partialJacX_cmaStateResidual_transpose`,
  `Papers.arxiv_2502_03985.partialJacU_cmaStateResidual_transpose_mulVec`,
  `Papers.arxiv_2502_03985.isUnit_partialJacX_cmaStateResidual_iff`,
  `Papers.arxiv_2502_03985.isFirstOrderAdjoint_cmaStateResidual_iff`,
  `Papers.arxiv_2502_03985.cmaImplicitStateChart`,
  `Papers.arxiv_2502_03985.exists_cmaImplicitStateChart_and_coordGrad`: exact transpose Jacobian
  factorization and smooth `C^∞` implicit CMA eigenbranch via `AdjointSensitivity.FirstOrder`.

## Source correspondence

* Appendix B, `\label{eq:normalization}` and `\label{eq:angle constraint}`
  (`main.tex` ll. 1116–1127): `IsNormalizedCMAMode`, `IsPhaseAnchoredMode`, `IsMaxNormIndex`,
  `exists_normalized_phaseAnchored_lossyCMAMode`, `cmaStateResidual`,
  `cmaStateResidual_eq_zero_iff`.
* Appendix B, `\label{eq:Lagrangian}` and `\label{eq:gradient general}` (`main.tex` ll. 1130–1150):
  `augmentedLagrangian`, `augmentedLagrangian_eq_expanded`, `hasDerivAt_augmentedLagrangian`,
  `exists_eq26_delta_bracket_sign_discrepancy`.
* Appendix B, `\label{eq:Adjoint equation}` and reduced gradient (`main.tex` ll. 1152–1191):
  `cmaAdjointMatrix`, `cmaAdjointRHS`, `hasDerivAt_comp_of_cmaAdjointMatrix`,
  `partialJacX_cmaStateResidual_transpose`, `partialJacU_cmaStateResidual_transpose_mulVec`,
  `isFirstOrderAdjoint_cmaStateResidual_iff`, `cmaImplicitStateChart`,
  `exists_cmaImplicitStateChart_and_coordGrad`.

## Formalization Notes

* Appendix B, Eq. (26) (`\label{eq:gradient general}`, `main.tex` l. 1142, `arXiv:2502.03985v1`):
  differentiating the augmented Lagrangian `L` of Eq. (25) yields the `∂δ/∂ρ` coefficient
  `+[\partial f/\partial \delta - z_{\mathrm{Re}}^{\mathrm{T}} R_0 I_{\mathrm{Im}} +
  z_{\mathrm{Im}}^{\mathrm{T}} R_0 I_{\mathrm{Re}}]` (`hasDerivAt_augmentedLagrangian`), whereas the
  displayed bracket in Eq. (26) prints the negated expression
  `[-\partial f/\partial \delta + z_{\mathrm{Re}}^{\mathrm{T}} R_0 I_{\mathrm{Im}} -
  z_{\mathrm{Im}}^{\mathrm{T}} R_0 I_{\mathrm{Re}}]` (`exists_eq26_delta_bracket_sign_discrepancy`).
  Because setting either bracket to zero imposes the same fourth adjoint equation, the downstream
  adjoint matrix and right-hand side in Eqs. (28)–(30) remain unaffected.
-/

public section

namespace Papers.arxiv_2502_03985

open Matrix Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. State Packing, Normalization Constraints, and CMA Residual -/

section StateAndResidual

/-- Pack real state components `(IRe, IIm, lam, delta)` into a flat vector on `n ⊕ n ⊕ Fin 2`. -/
def packState {n : Type*} (IRe IIm : n → ℝ) (lam delta : ℝ) : (n ⊕ n ⊕ Fin 2) → ℝ
  | Sum.inl i => IRe i
  | Sum.inr (Sum.inl i) => IIm i
  | Sum.inr (Sum.inr 0) => lam
  | Sum.inr (Sum.inr 1) => delta

/-- Real-current slice `I_Re` of a packed state vector on `n ⊕ n ⊕ Fin 2`. -/
def stateRe {n : Type*} (x : (n ⊕ n ⊕ Fin 2) → ℝ) (i : n) : ℝ := x (Sum.inl i)

/-- Imaginary-current slice `I_Im` of a packed state vector on `n ⊕ n ⊕ Fin 2`. -/
def stateIm {n : Type*} (x : (n ⊕ n ⊕ Fin 2) → ℝ) (i : n) : ℝ := x (Sum.inr (Sum.inl i))

/-- Modal reactance parameter `λ` of a packed state vector on `n ⊕ n ⊕ Fin 2`. -/
def stateLam {n : Type*} (x : (n ⊕ n ⊕ Fin 2) → ℝ) : ℝ := x (Sum.inr (Sum.inr 0))

/-- Modal dissipation factor `δ` of a packed state vector on `n ⊕ n ⊕ Fin 2`. -/
def stateDelta {n : Type*} (x : (n ⊕ n ⊕ Fin 2) → ℝ) : ℝ := x (Sum.inr (Sum.inr 1))

/-- Complex modal current vector `I = I_Re + i I_Im` reconstructed from a packed state vector. -/
def stateComplex {n : Type*} (x : (n ⊕ n ⊕ Fin 2) → ℝ) (i : n) : ℂ := ⟨stateRe x i, stateIm x i⟩

/-- Complex characteristic number `ξ = λ - i δ` reconstructed from a packed state vector. -/
def stateXi {n : Type*} (x : (n ⊕ n ⊕ Fin 2) → ℝ) : ℂ := ⟨stateLam x, -stateDelta x⟩

theorem stateRe_def {n : Type*} (x : (n ⊕ n ⊕ Fin 2) → ℝ) :
    stateRe x = fun i ↦ x (Sum.inl i) := by rfl

theorem stateIm_def {n : Type*} (x : (n ⊕ n ⊕ Fin 2) → ℝ) :
    stateIm x = fun i ↦ x (Sum.inr (Sum.inl i)) := by rfl

theorem stateLam_def {n : Type*} (x : (n ⊕ n ⊕ Fin 2) → ℝ) :
    stateLam x = x (Sum.inr (Sum.inr 0)) := by rfl

theorem stateDelta_def {n : Type*} (x : (n ⊕ n ⊕ Fin 2) → ℝ) :
    stateDelta x = x (Sum.inr (Sum.inr 1)) := by rfl

theorem stateComplex_def {n : Type*} (x : (n ⊕ n ⊕ Fin 2) → ℝ) :
    stateComplex x = fun i ↦ ⟨stateRe x i, stateIm x i⟩ := by rfl

theorem stateXi_def {n : Type*} (x : (n ⊕ n ⊕ Fin 2) → ℝ) :
    stateXi x = ⟨stateLam x, -stateDelta x⟩ := by rfl

@[simp, grind =] theorem packState_inl {n : Type*} (IRe IIm : n → ℝ) (lam delta : ℝ) (i : n) :
    packState IRe IIm lam delta (Sum.inl i) = IRe i := by rfl

@[simp, grind =] theorem packState_inr_inl {n : Type*} (IRe IIm : n → ℝ) (lam delta : ℝ) (i : n) :
    packState IRe IIm lam delta (Sum.inr (Sum.inl i)) = IIm i := by rfl

@[simp, grind =] theorem packState_inr_inr_zero {n : Type*} (IRe IIm : n → ℝ) (lam delta : ℝ) :
    packState IRe IIm lam delta (Sum.inr (Sum.inr 0)) = lam := by rfl

@[simp, grind =] theorem packState_inr_inr_one {n : Type*} (IRe IIm : n → ℝ) (lam delta : ℝ) :
    packState IRe IIm lam delta (Sum.inr (Sum.inr 1)) = delta := by rfl

@[simp, grind =] theorem stateRe_packState {n : Type*} (IRe IIm : n → ℝ) (lam delta : ℝ) :
    stateRe (packState IRe IIm lam delta) = IRe := by rfl

@[simp, grind =] theorem stateIm_packState {n : Type*} (IRe IIm : n → ℝ) (lam delta : ℝ) :
    stateIm (packState IRe IIm lam delta) = IIm := by rfl

@[simp, grind =] theorem stateLam_packState {n : Type*} (IRe IIm : n → ℝ) (lam delta : ℝ) :
    stateLam (packState IRe IIm lam delta) = lam := by rfl

@[simp, grind =] theorem stateDelta_packState {n : Type*} (IRe IIm : n → ℝ) (lam delta : ℝ) :
    stateDelta (packState IRe IIm lam delta) = delta := by rfl

@[simp, grind =] theorem packState_state {n : Type*} (x : (n ⊕ n ⊕ Fin 2) → ℝ) :
    packState (stateRe x) (stateIm x) (stateLam x) (stateDelta x) = x := by
  ext idx; rcases idx with i | i | k <;> [rfl; rfl; fin_cases k <;> rfl]

@[simp, grind =] theorem stateComplex_apply {n : Type*} (x : (n ⊕ n ⊕ Fin 2) → ℝ) (i : n) :
    stateComplex x i = ⟨stateRe x i, stateIm x i⟩ := by rfl

@[simp, grind =] theorem stateComplex_packState {n : Type*} (IRe IIm : n → ℝ) (lam delta : ℝ) :
    stateComplex (packState IRe IIm lam delta) = fun i ↦ ⟨IRe i, IIm i⟩ := by rfl

@[simp, grind =] theorem stateXi_packState {n : Type*} (IRe IIm : n → ℝ) (lam delta : ℝ) :
    stateXi (packState IRe IIm lam delta) = ⟨lam, -delta⟩ := by rfl

@[simp] theorem packState_zero {n : Type*} : packState (0 : n → ℝ) 0 0 0 = 0 := by
  ext idx; rcases idx with i | i | k <;> [rfl; rfl; fin_cases k <;> rfl]

/-- Characterization of when a packed state vector `packState IRe IIm lam delta` vanishes. -/
theorem packState_eq_zero_iff {n : Type*} {IRe IIm : n → ℝ} {lam delta : ℝ} :
    packState IRe IIm lam delta = 0 ↔ IRe = 0 ∧ IIm = 0 ∧ lam = 0 ∧ delta = 0 := by
  refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, ?_, ?_⟩, ?_⟩
  · simpa using congrFun h (Sum.inl i)
  · simpa using congrFun h (Sum.inr (Sum.inl i))
  · simpa using congrFun h (Sum.inr (Sum.inr 0))
  · simpa using congrFun h (Sum.inr (Sum.inr 1))
  · rintro ⟨rfl, rfl, rfl, rfl⟩; exact packState_zero

/-- Dot product of two packed state vectors decomposes into the sum of blockwise pairings. -/
theorem dotProduct_packState {n : Type*} [Fintype n]
    (uRe uIm vRe vIm : n → ℝ) (uLam uDelta vLam vDelta : ℝ) :
    packState uRe uIm uLam uDelta ⬝ᵥ packState vRe vIm vLam vDelta =
      uRe ⬝ᵥ vRe + uIm ⬝ᵥ vIm + uLam * vLam + uDelta * vDelta := by
  simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue,
    packState_inl, packState_inr_inl, packState_inr_inr_zero, packState_inr_inr_one]
  ring

/-- Unit radiated-power normalization constraint $I^{\mathrm{H}} R_0 I = 1$ for a complex modal
current vector `I`. -/
def IsNormalizedCMAMode {n : Type*} [Fintype n] (R₀ : Matrix n n ℝ) (I : n → ℂ) : Prop :=
  hermitianForm R₀ I I = 1

theorem isNormalizedCMAMode_def {n : Type*} [Fintype n] (R₀ : Matrix n n ℝ) (I : n → ℂ) :
    IsNormalizedCMAMode R₀ I = (hermitianForm R₀ I I = 1) := by rfl

@[simp, grind =] theorem isNormalizedCMAMode_iff {n : Type*} [Fintype n]
    {R₀ : Matrix n n ℝ} {I : n → ℂ} :
    IsNormalizedCMAMode R₀ I ↔ hermitianForm R₀ I I = 1 := by rfl

/-- Phase-anchoring constraint $\mathrm{Im}(I_k) = 0$ fixing the complex phase of `I` at coordinate
`k`. -/
def IsPhaseAnchoredMode {n : Type*} (k : n) (I : n → ℂ) : Prop := (I k).im = 0

theorem isPhaseAnchoredMode_def {n : Type*} (k : n) (I : n → ℂ) :
    IsPhaseAnchoredMode k I = ((I k).im = 0) := by rfl

@[simp, grind =] theorem isPhaseAnchoredMode_iff {n : Type*} {k : n} {I : n → ℂ} :
    IsPhaseAnchoredMode k I ↔ (I k).im = 0 := by rfl

/-- Maximum-magnitude coordinate condition $\forall j, \|I_j\| \le \|I_k\|$. -/
def IsMaxNormIndex {n : Type*} (k : n) (I : n → ℂ) : Prop := ∀ j, ‖I j‖ ≤ ‖I k‖

theorem isMaxNormIndex_def {n : Type*} (k : n) (I : n → ℂ) :
    IsMaxNormIndex k I = (∀ j, ‖I j‖ ≤ ‖I k‖) := by rfl

@[simp, grind =] theorem isMaxNormIndex_iff {n : Type*} {k : n} {I : n → ℂ} :
    IsMaxNormIndex k I ↔ ∀ j, ‖I j‖ ≤ ‖I k‖ := by rfl

/-- Any lossy CMA mode with positive-definite `R₀` admits a nonzero complex scalar rescaling `c • I`
satisfying unit radiated power and phase anchoring with `0 < ((c • I) k).re` at a max-norm entry. -/
theorem exists_normalized_phaseAnchored_lossyCMAMode {n : Type*} [Fintype n]
    {R₀ X₀ Rρ : Matrix n n ℝ} {ξ : ℂ} {I : n → ℂ}
    (hR₀ : R₀.PosDef) (hMode : IsLossyCMAMode R₀ X₀ Rρ ξ I) :
    ∃ (k : n) (c : ℂ), c ≠ 0 ∧ IsLossyCMAMode R₀ X₀ Rρ ξ (c • I) ∧
      IsNormalizedCMAMode R₀ (c • I) ∧ IsPhaseAnchoredMode k (c • I) ∧
      0 < ((c • I) k).re ∧ IsMaxNormIndex k (c • I) := by
  obtain ⟨k₀, hk₀_ne⟩ : ∃ k₀ : n, I k₀ ≠ 0 := by
    by_contra! hzero; exact hMode.ne_zero (funext hzero)
  obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image (Finset.univ : Finset n)
    (fun j ↦ ‖I j‖) ⟨k₀, Finset.mem_univ k₀⟩
  have hk_norm_pos : 0 < ‖I k‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hk₀_ne) (hkmax k₀ (Finset.mem_univ k₀))
  have hP_pos : 0 < realHermitianQuad R₀ I := realHermitianQuad_pos_of_posDef hR₀ hMode.ne_zero
  let s : ℝ := Real.sqrt (realHermitianQuad R₀ I)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hP_pos
  let c : ℂ := ((s⁻¹ : ℝ) : ℂ) * (star (I k) / (‖I k‖ : ℂ))
  have hk_ne : I k ≠ 0 := norm_ne_zero_iff.mp hk_norm_pos.ne'
  have hc_ne : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hs_pos.ne'))
    (div_ne_zero (star_ne_zero.mpr hk_ne) (Complex.ofReal_ne_zero.mpr hk_norm_pos.ne'))
  have hc_norm : ‖c‖ = s⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), norm_div,
      Complex.star_def, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg hk_norm_pos.le, div_self hk_norm_pos.ne', mul_one]
  have hc_normSq : Complex.normSq c = (realHermitianQuad R₀ I)⁻¹ := by
    rw [Complex.normSq_eq_norm_sq, hc_norm, inv_pow, Real.sq_sqrt hP_pos.le]
  have hR₀_symm : R₀.IsSymm := isHermitian_iff_isSymm.mp hR₀.isHermitian
  have hNorm : IsNormalizedCMAMode R₀ (c • I) := by
    rw [isNormalizedCMAMode_iff, hermitianForm_self_eq_ofReal_realHermitianQuad hR₀_symm,
      realHermitianQuad_smul, hc_normSq, inv_mul_cancel₀ hP_pos.ne', Complex.ofReal_one]
  have hck_eq : (c • I) k = ((s⁻¹ * ‖I k‖ : ℝ) : ℂ) := by
    have hmul : star (I k) * I k = ((‖I k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Pi.smul_apply, smul_eq_mul, c, mul_assoc, div_mul_eq_mul_div, hmul, sq]
    push_cast
    rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hk_norm_pos.ne')]
  refine ⟨k, c, hc_ne, hMode.smul hc_ne, hNorm,
    by rw [isPhaseAnchoredMode_iff, hck_eq, Complex.ofReal_im],
    by rw [hck_eq, Complex.ofReal_re]; exact mul_pos (inv_pos.mpr hs_pos) hk_norm_pos,
    fun j ↦ ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul, norm_mul] using
    mul_le_mul_of_nonneg_left (hkmax j (Finset.mem_univ j)) (norm_nonneg c)

/-- Real `(2N + 2)`-component CMA state residual on `n ⊕ n ⊕ Fin 2` encoding the real and imaginary
parts of `(X₀ - i R_ρ(ρ)) I = (λ - i δ) R₀ I`, unit radiated power
`I_Reᵀ R₀ I_Re + I_Imᵀ R₀ I_Im - 1`, and phase anchoring `I_Im k`. -/
noncomputable def cmaStateResidual {t n : Type*} [Fintype t] [Fintype n]
    (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ) (k : n)
    (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) : (n ⊕ n ⊕ Fin 2) → ℝ :=
  let Rρ := materialMatrix Rvac Rmet Ψ ρ
  packState
    ((X₀ - stateLam x • R₀) *ᵥ stateRe x + (Rρ - stateDelta x • R₀) *ᵥ stateIm x)
    ((-Rρ + stateDelta x • R₀) *ᵥ stateRe x + (X₀ - stateLam x • R₀) *ᵥ stateIm x)
    (stateRe x ⬝ᵥ (R₀ *ᵥ stateRe x) + stateIm x ⬝ᵥ (R₀ *ᵥ stateIm x) - 1)
    (stateIm x k)

theorem cmaStateResidual_def {t n : Type*} [Fintype t] [Fintype n]
    (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ) (k : n)
    (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) :
    cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x ρ =
      packState
        ((X₀ - stateLam x • R₀) *ᵥ stateRe x +
          (materialMatrix Rvac Rmet Ψ ρ - stateDelta x • R₀) *ᵥ stateIm x)
        ((-materialMatrix Rvac Rmet Ψ ρ + stateDelta x • R₀) *ᵥ stateRe x +
          (X₀ - stateLam x • R₀) *ᵥ stateIm x)
        (stateRe x ⬝ᵥ (R₀ *ᵥ stateRe x) + stateIm x ⬝ᵥ (R₀ *ᵥ stateIm x) - 1)
        (stateIm x k) := by rfl

@[simp, grind =] theorem cmaStateResidual_inl {t n : Type*} [Fintype t] [Fintype n]
    (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ) (k : n)
    (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) (i : n) :
    cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x ρ (Sum.inl i) =
      ((X₀ - stateLam x • R₀) *ᵥ stateRe x +
        (materialMatrix Rvac Rmet Ψ ρ - stateDelta x • R₀) *ᵥ stateIm x) i := by rfl

@[simp, grind =] theorem cmaStateResidual_inr_inl {t n : Type*} [Fintype t] [Fintype n]
    (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ) (k : n)
    (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) (i : n) :
    cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x ρ (Sum.inr (Sum.inl i)) =
      ((-materialMatrix Rvac Rmet Ψ ρ + stateDelta x • R₀) *ᵥ stateRe x +
        (X₀ - stateLam x • R₀) *ᵥ stateIm x) i := by rfl

@[simp, grind =] theorem cmaStateResidual_inr_inr_zero {t n : Type*} [Fintype t] [Fintype n]
    (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ) (k : n)
    (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) :
    cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x ρ (Sum.inr (Sum.inr 0)) =
      stateRe x ⬝ᵥ (R₀ *ᵥ stateRe x) + stateIm x ⬝ᵥ (R₀ *ᵥ stateIm x) - 1 := by rfl

@[simp, grind =] theorem cmaStateResidual_inr_inr_one {t n : Type*} [Fintype t] [Fintype n]
    (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ) (k : n)
    (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) :
    cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x ρ (Sum.inr (Sum.inr 1)) = stateIm x k := by rfl

/-- Real and imaginary part decomposition of the complex shifted generalized eigenvalue residual
`((X₀ - i Rρ) - (λ - i δ) R₀) (uRe + i uIm)`. -/
theorem lossySystemMatrix_sub_mulVec_re_im {n : Type*} [Fintype n]
    (R₀ X₀ Rρ : Matrix n n ℝ) (uRe uIm : n → ℝ) (lam delta : ℝ) (i : n) :
    let M := lossySystemMatrix X₀ Rρ - (⟨lam, -delta⟩ : ℂ) • R₀.map Complex.ofReal
    let u : n → ℂ := fun j ↦ ⟨uRe j, uIm j⟩
    ((M *ᵥ u) i).re = ((X₀ - lam • R₀) *ᵥ uRe + (Rρ - delta • R₀) *ᵥ uIm) i ∧
      ((M *ᵥ u) i).im = ((-Rρ + delta • R₀) *ᵥ uRe + (X₀ - lam • R₀) *ᵥ uIm) i := by
  intro M u
  have hentry (j : n) :
      M i j = ⟨X₀ i j - lam * R₀ i j, -Rρ i j + delta * R₀ i j⟩ := by
    apply Complex.ext <;> simp [M, lossySystemMatrix_apply]
  constructor
  · simp only [mulVec, dotProduct, Complex.re_sum, Pi.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hentry j]
    simp only [u, Complex.mul_re]
    ring
  · simp only [mulVec, dotProduct, Complex.im_sum, Pi.add_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hentry j]
    simp only [u, Complex.mul_im]
    ring

/-- For symmetric `R₀`, the real state residual `cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x ρ` vanishes
if and only if `(stateXi x, stateComplex x)` is a normalized, phase-anchored lossy CMA mode. -/
theorem cmaStateResidual_eq_zero_iff {t n : Type*} [Fintype t] [Fintype n]
    {R₀ X₀ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ)
    (k : n) (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) :
    cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x ρ = 0 ↔
      IsLossyCMAMode R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ) (stateXi x) (stateComplex x) ∧
        IsNormalizedCMAMode R₀ (stateComplex x) ∧
        IsPhaseAnchoredMode k (stateComplex x) := by
  let Rρ := materialMatrix Rvac Rmet Ψ ρ
  have heq : (lossySystemMatrix X₀ Rρ *ᵥ stateComplex x =
      stateXi x • (R₀.map Complex.ofReal *ᵥ stateComplex x)) ↔
      ((X₀ - stateLam x • R₀) *ᵥ stateRe x + (Rρ - stateDelta x • R₀) *ᵥ stateIm x = 0 ∧
        (-Rρ + stateDelta x • R₀) *ᵥ stateRe x + (X₀ - stateLam x • R₀) *ᵥ stateIm x = 0) := by
    have hre_im (i : n) :
        (((lossySystemMatrix X₀ Rρ - stateXi x • R₀.map Complex.ofReal) *ᵥ stateComplex x) i).re =
          ((X₀ - stateLam x • R₀) *ᵥ stateRe x + (Rρ - stateDelta x • R₀) *ᵥ stateIm x) i ∧
        (((lossySystemMatrix X₀ Rρ - stateXi x • R₀.map Complex.ofReal) *ᵥ stateComplex x) i).im =
          ((-Rρ + stateDelta x • R₀) *ᵥ stateRe x + (X₀ - stateLam x • R₀) *ᵥ stateIm x) i :=
      lossySystemMatrix_sub_mulVec_re_im R₀ X₀ Rρ (stateRe x) (stateIm x)
        (stateLam x) (stateDelta x) i
    rw [← sub_eq_zero, ← smul_mulVec, ← sub_mulVec]
    refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ funext fun i ↦ ?_⟩
    · rw [← (hre_im i).1, congrFun h i, Pi.zero_apply, Complex.zero_re]; rfl
    · rw [← (hre_im i).2, congrFun h i, Pi.zero_apply, Complex.zero_im]; rfl
    · exact Complex.ext
        (by rw [(hre_im i).1, congrFun h1 i]; rfl)
        (by rw [(hre_im i).2, congrFun h2 i]; rfl)
  have hre_eq : (fun i ↦ (stateComplex x i).re) = stateRe x := rfl
  have him_eq : (fun i ↦ (stateComplex x i).im) = stateIm x := rfl
  rw [cmaStateResidual_def, packState_eq_zero_iff, isLossyCMAMode_iff, isNormalizedCMAMode_iff,
    isPhaseAnchoredMode_iff, hermitianForm_self_eq_ofReal_realHermitianQuad hR₀,
    realHermitianQuad_eq_add_dotProduct, hre_eq, him_eq, heq,
    show (stateRe x ⬝ᵥ (R₀ *ᵥ stateRe x) + stateIm x ⬝ᵥ (R₀ *ᵥ stateIm x) - 1 = 0 ↔
      ((stateRe x ⬝ᵥ (R₀ *ᵥ stateRe x) + stateIm x ⬝ᵥ (R₀ *ᵥ stateIm x) : ℝ) : ℂ) = 1) by
      rw [sub_eq_zero, ← Complex.ofReal_one, Complex.ofReal_inj]]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨fun h0 ↦ ?_, h1, h2⟩, h3, h4⟩,
    fun ⟨⟨_, h1, h2⟩, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  have hz : stateRe x = 0 ∧ stateIm x = 0 :=
    ⟨funext fun i ↦ congrArg Complex.re (congrFun h0 i),
     funext fun i ↦ congrArg Complex.im (congrFun h0 i)⟩
  rw [hz.1, hz.2] at h3; simp at h3

end StateAndResidual

/-! ### 2. Augmented Lagrangian, Adjoint Matrix, and Direct Sensitivity Elimination -/

section AugmentedLagrangian

/-- Augmented Lagrangian `L(x, ρ, w) = f(x, ρ) + g(x, ρ) · w` pairing an objective `f` with the
governing CMA state residual `cmaStateResidual` against Lagrange multipliers `w`. -/
noncomputable def augmentedLagrangian {t n : Type*} [Fintype t] [Fintype n]
    (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ) (k : n)
    (f : ((n ⊕ n ⊕ Fin 2) → ℝ) → (t → ℝ) → ℝ)
    (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) (w : (n ⊕ n ⊕ Fin 2) → ℝ) : ℝ :=
  f x ρ + cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x ρ ⬝ᵥ w

theorem augmentedLagrangian_def {t n : Type*} [Fintype t] [Fintype n]
    (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ) (k : n)
    (f : ((n ⊕ n ⊕ Fin 2) → ℝ) → (t → ℝ) → ℝ)
    (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) (w : (n ⊕ n ⊕ Fin 2) → ℝ) :
    augmentedLagrangian R₀ X₀ Rvac Rmet Ψ k f x ρ w =
      f x ρ + cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x ρ ⬝ᵥ w := by rfl

/-- Identification of `augmentedLagrangian` with `AdjointSensitivity.reducedLagrangian`. -/
theorem augmentedLagrangian_eq_reducedLagrangian {t n : Type*} [Fintype t] [Fintype n]
    (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ) (k : n)
    (f : ((n ⊕ n ⊕ Fin 2) → ℝ) → (t → ℝ) → ℝ)
    (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) (w : (n ⊕ n ⊕ Fin 2) → ℝ) :
    augmentedLagrangian R₀ X₀ Rvac Rmet Ψ k f x ρ w =
      AdjointSensitivity.reducedLagrangian f (cmaStateResidual R₀ X₀ Rvac Rmet Ψ k) x ρ w := by
  rw [augmentedLagrangian_def, AdjointSensitivity.reducedLagrangian_def]

/-- Block-expanded formula for `augmentedLagrangian` in terms of `z_Re`, `z_Im`, `a`, and `b`. -/
theorem augmentedLagrangian_eq_expanded {t n : Type*} [Fintype t] [Fintype n]
    (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ) (k : n)
    (f : ((n ⊕ n ⊕ Fin 2) → ℝ) → (t → ℝ) → ℝ)
    (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) (w : (n ⊕ n ⊕ Fin 2) → ℝ) :
    augmentedLagrangian R₀ X₀ Rvac Rmet Ψ k f x ρ w =
      f x ρ +
        stateRe w ⬝ᵥ ((X₀ - stateLam x • R₀) *ᵥ stateRe x +
          (materialMatrix Rvac Rmet Ψ ρ - stateDelta x • R₀) *ᵥ stateIm x) +
        stateIm w ⬝ᵥ ((-materialMatrix Rvac Rmet Ψ ρ + stateDelta x • R₀) *ᵥ stateRe x +
          (X₀ - stateLam x • R₀) *ᵥ stateIm x) +
        stateLam w * (stateRe x ⬝ᵥ (R₀ *ᵥ stateRe x) + stateIm x ⬝ᵥ (R₀ *ᵥ stateIm x) - 1) +
        stateDelta w * stateIm x k := by
  rw [augmentedLagrangian_def, cmaStateResidual_def]
  conv_lhs => rhs; rhs; rw [← packState_state w]
  rw [dotProduct_packState, dotProduct_comm _ (stateRe w), dotProduct_comm _ (stateIm w),
    mul_comm _ (stateLam w), mul_comm _ (stateDelta w)]
  ring

@[simp] theorem augmentedLagrangian_eq_of_feasible {t n : Type*} [Fintype t] [Fintype n]
    (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ) (k : n)
    (f : ((n ⊕ n ⊕ Fin 2) → ℝ) → (t → ℝ) → ℝ) {x : (n ⊕ n ⊕ Fin 2) → ℝ} {ρ : t → ℝ}
    (hres : cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x ρ = 0) (w : (n ⊕ n ⊕ Fin 2) → ℝ) :
    augmentedLagrangian R₀ X₀ Rvac Rmet Ψ k f x ρ w = f x ρ := by
  simp [augmentedLagrangian_def, hres]

/-- The `(2N + 2) × (2N + 2)` real block adjoint coefficient matrix `A` on `n ⊕ n ⊕ Fin 2`. -/
noncomputable def cmaAdjointMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (R₀ X₀ Rρ : Matrix n n ℝ) (k : n) (IRe IIm : n → ℝ) (lam delta : ℝ) :
    Matrix (n ⊕ n ⊕ Fin 2) (n ⊕ n ⊕ Fin 2) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inl j => (X₀ - lam • R₀) i j
    | Sum.inl i, Sum.inr (Sum.inl j) => (-Rρ + delta • R₀) i j
    | Sum.inl i, Sum.inr (Sum.inr 0) => 2 * (R₀ *ᵥ IRe) i
    | Sum.inl _, Sum.inr (Sum.inr 1) => 0
    | Sum.inr (Sum.inl i), Sum.inl j => (Rρ - delta • R₀) i j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => (X₀ - lam • R₀) i j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr 0) => 2 * (R₀ *ᵥ IIm) i
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr 1) => if i = k then 1 else 0
    | Sum.inr (Sum.inr 0), Sum.inl j => -(IRe ᵥ* R₀) j
    | Sum.inr (Sum.inr 0), Sum.inr (Sum.inl j) => -(IIm ᵥ* R₀) j
    | Sum.inr (Sum.inr 0), Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inr 1), Sum.inl j => (IIm ᵥ* R₀) j
    | Sum.inr (Sum.inr 1), Sum.inr (Sum.inl j) => -(IRe ᵥ* R₀) j
    | Sum.inr (Sum.inr 1), Sum.inr (Sum.inr _) => 0

theorem cmaAdjointMatrix_def {n : Type*} [Fintype n] [DecidableEq n]
    (R₀ X₀ Rρ : Matrix n n ℝ) (k : n) (IRe IIm : n → ℝ) (lam delta : ℝ) :
    cmaAdjointMatrix R₀ X₀ Rρ k IRe IIm lam delta = Matrix.of fun r c ↦ match r, c with
      | Sum.inl i, Sum.inl j => (X₀ - lam • R₀) i j
      | Sum.inl i, Sum.inr (Sum.inl j) => (-Rρ + delta • R₀) i j
      | Sum.inl i, Sum.inr (Sum.inr 0) => 2 * (R₀ *ᵥ IRe) i
      | Sum.inl _, Sum.inr (Sum.inr 1) => 0
      | Sum.inr (Sum.inl i), Sum.inl j => (Rρ - delta • R₀) i j
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => (X₀ - lam • R₀) i j
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inr 0) => 2 * (R₀ *ᵥ IIm) i
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inr 1) => if i = k then 1 else 0
      | Sum.inr (Sum.inr 0), Sum.inl j => -(IRe ᵥ* R₀) j
      | Sum.inr (Sum.inr 0), Sum.inr (Sum.inl j) => -(IIm ᵥ* R₀) j
      | Sum.inr (Sum.inr 0), Sum.inr (Sum.inr _) => 0
      | Sum.inr (Sum.inr 1), Sum.inl j => (IIm ᵥ* R₀) j
      | Sum.inr (Sum.inr 1), Sum.inr (Sum.inl j) => -(IRe ᵥ* R₀) j
      | Sum.inr (Sum.inr 1), Sum.inr (Sum.inr _) => 0 := by rfl

/-- Action of `cmaAdjointMatrix` on a packed adjoint vector `packState zRe zIm a b`. -/
theorem cmaAdjointMatrix_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (R₀ X₀ Rρ : Matrix n n ℝ) (k : n) (IRe IIm : n → ℝ) (lam delta : ℝ)
    (zRe zIm : n → ℝ) (a b : ℝ) :
    cmaAdjointMatrix R₀ X₀ Rρ k IRe IIm lam delta *ᵥ packState zRe zIm a b =
      packState
        ((X₀ - lam • R₀) *ᵥ zRe + (-Rρ + delta • R₀) *ᵥ zIm + (2 * a) • (R₀ *ᵥ IRe))
        ((Rρ - delta • R₀) *ᵥ zRe + (X₀ - lam • R₀) *ᵥ zIm +
          (2 * a) • (R₀ *ᵥ IIm) + b • Pi.single k 1)
        (-((IRe ᵥ* R₀) ⬝ᵥ zRe + (IIm ᵥ* R₀) ⬝ᵥ zIm))
        ((IIm ᵥ* R₀) ⬝ᵥ zRe - (IRe ᵥ* R₀) ⬝ᵥ zIm) := by
  ext idx
  rcases idx with i | i | m
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue,
      cmaAdjointMatrix_def, of_apply, packState_inl, packState_inr_inl, packState_inr_inr_zero,
      packState_inr_inr_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
    ring
  · have hk : (if i = k then (1 : ℝ) else 0) * b = (b • (Pi.single k 1 : n → ℝ)) i := by
      simp [Pi.single_apply, eq_comm]
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue,
      cmaAdjointMatrix_def, of_apply, packState_inl, packState_inr_inl, packState_inr_inr_zero,
      packState_inr_inr_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk]
    ring
  · fin_cases m
    · simp only [Fin.zero_eta, Fin.isValue, packState_inr_inr_zero, mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two, cmaAdjointMatrix_def, of_apply, packState_inl,
        packState_inr_inl, neg_mul, Finset.sum_neg_distrib, zero_mul, add_zero]
      ring
    · simp only [Fin.mk_one, Fin.isValue, packState_inr_inr_one, mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two, cmaAdjointMatrix_def, of_apply, packState_inl,
        packState_inr_inl, neg_mul, Finset.sum_neg_distrib, zero_mul, add_zero]
      ring

/-- Adjoint right-hand side vector `F = - [∂f/∂I_Re, ∂f/∂I_Im, ∂f/∂λ, -∂f/∂δ]ᵀ` on
`n ⊕ n ⊕ Fin 2`. -/
def cmaAdjointRHS {n : Type*} (df_IRe df_IIm : n → ℝ) (df_lam df_delta : ℝ) :
    (n ⊕ n ⊕ Fin 2) → ℝ :=
  packState (-df_IRe) (-df_IIm) (-df_lam) df_delta

theorem cmaAdjointRHS_def {n : Type*} (df_IRe df_IIm : n → ℝ) (df_lam df_delta : ℝ) :
    cmaAdjointRHS df_IRe df_IIm df_lam df_delta =
      packState (-df_IRe) (-df_IIm) (-df_lam) df_delta := by rfl

@[simp, grind =] theorem cmaAdjointRHS_inl {n : Type*}
    (df_IRe df_IIm : n → ℝ) (df_lam df_delta : ℝ) (i : n) :
    cmaAdjointRHS df_IRe df_IIm df_lam df_delta (Sum.inl i) = -df_IRe i := by rfl

@[simp, grind =] theorem cmaAdjointRHS_inr_inl {n : Type*}
    (df_IRe df_IIm : n → ℝ) (df_lam df_delta : ℝ) (i : n) :
    cmaAdjointRHS df_IRe df_IIm df_lam df_delta (Sum.inr (Sum.inl i)) = -df_IIm i := by rfl

@[simp, grind =] theorem cmaAdjointRHS_inr_inr_zero {n : Type*}
    (df_IRe df_IIm : n → ℝ) (df_lam df_delta : ℝ) :
    cmaAdjointRHS df_IRe df_IIm df_lam df_delta (Sum.inr (Sum.inr 0)) = -df_lam := by rfl

@[simp, grind =] theorem cmaAdjointRHS_inr_inr_one {n : Type*}
    (df_IRe df_IIm : n → ℝ) (df_lam df_delta : ℝ) :
    cmaAdjointRHS df_IRe df_IIm df_lam df_delta (Sum.inr (Sum.inr 1)) = df_delta := by rfl

private lemma hasDerivAt_dotProduct_const_mulVec_symm {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {v : ℝ → n → ℝ} {dv : n → ℝ} {r₀ : ℝ}
    (hv : ∀ i, HasDerivAt (fun r ↦ v r i) (dv i) r₀) (z : n → ℝ) :
    HasDerivAt (fun r ↦ z ⬝ᵥ (A *ᵥ v r)) ((A *ᵥ z) ⬝ᵥ dv) r₀ := by
  have heq : (fun r ↦ z ⬝ᵥ (A *ᵥ v r)) = fun r ↦ ∑ i : n, (A *ᵥ z) i * v r i := by
    ext r; rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq]; rfl
  rw [heq]; exact HasDerivAt.fun_sum fun i _ ↦ (hv i).const_mul ((A *ᵥ z) i)

private lemma hasDerivAt_dotProduct_quad_symm {n : Type*} [Fintype n]
    {R₀ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) {v : ℝ → n → ℝ} {dv : n → ℝ} {r₀ : ℝ}
    (hv : ∀ i, HasDerivAt (fun r ↦ v r i) (dv i) r₀) :
    HasDerivAt (fun r ↦ v r ⬝ᵥ (R₀ *ᵥ v r)) ((2 : ℝ) • (R₀ *ᵥ v r₀) ⬝ᵥ dv) r₀ := by
  have heq : (fun r ↦ v r ⬝ᵥ (R₀ *ᵥ v r)) =
      fun r ↦ ∑ i : n, v r i * ∑ j : n, R₀ i j * v r j := by
    ext r; simp [dotProduct, mulVec]
  rw [heq]
  have hinner (i : n) :
      HasDerivAt (fun r ↦ ∑ j : n, R₀ i j * v r j) (∑ j : n, R₀ i j * dv j) r₀ :=
    HasDerivAt.fun_sum fun j _ ↦ (hv j).const_mul (R₀ i j)
  have hsum :
      HasDerivAt (fun r ↦ ∑ i : n, v r i * ∑ j : n, R₀ i j * v r j)
        (∑ i : n, (dv i * (∑ j : n, R₀ i j * v r₀ j) + v r₀ i * ∑ j : n, R₀ i j * dv j)) r₀ :=
    HasDerivAt.fun_sum fun i _ ↦ (hv i).fun_mul (hinner i)
  refine hsum.congr_deriv ?_
  have hsplit :
      (∑ i : n, (dv i * (∑ j : n, R₀ i j * v r₀ j) + v r₀ i * ∑ j : n, R₀ i j * dv j)) =
        dv ⬝ᵥ (R₀ *ᵥ v r₀) + v r₀ ⬝ᵥ (R₀ *ᵥ dv) := by
    simp only [dotProduct, mulVec, Finset.sum_add_distrib]
  have hcomm : v r₀ ⬝ᵥ (R₀ *ᵥ dv) = dv ⬝ᵥ (R₀ *ᵥ v r₀) := hR₀.dotProduct_mulVec_comm
  rw [hsplit, hcomm, dotProduct_comm dv]
  simp [two_mul, smul_dotProduct]

private lemma hasDerivAt_dotProduct_mat_mulVec_comp {t n : Type*} [Fintype t] [Fintype n]
    {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet) (Ψ : t → Matrix n n ℝ)
    (hΨ : ∀ j, (Ψ j).IsSymm) {ρ : ℝ → t → ℝ} {dρ : t → ℝ}
    {v : ℝ → n → ℝ} {dv : n → ℝ} {r₀ : ℝ}
    (hρ2 : ∀ j, ρ r₀ j ≠ 2) (hdρ : ∀ j, HasDerivAt (fun r ↦ ρ r j) (dρ j) r₀)
    (hv : ∀ i, HasDerivAt (fun r ↦ v r i) (dv i) r₀) (z : n → ℝ) :
    HasDerivAt (fun r ↦ z ⬝ᵥ (materialMatrix Rvac Rmet Ψ (ρ r) *ᵥ v r))
      (∑ j, surfaceResistivityDeriv Rvac Rmet (ρ r₀ j) * dρ j * (z ⬝ᵥ (Ψ j *ᵥ v r₀)) +
        (materialMatrix Rvac Rmet Ψ (ρ r₀) *ᵥ z) ⬝ᵥ dv) r₀ := by
  have heq : (fun r ↦ z ⬝ᵥ (materialMatrix Rvac Rmet Ψ (ρ r) *ᵥ v r)) =
      fun r ↦ ∑ j : t, surfaceResistivity Rvac Rmet (ρ r j) * (z ⬝ᵥ (Ψ j *ᵥ v r)) := by
    ext r; simp [materialMatrix_def, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec]
  rw [heq]
  have hterm (j : t) :
      HasDerivAt (fun r ↦ surfaceResistivity Rvac Rmet (ρ r j) * (z ⬝ᵥ (Ψ j *ᵥ v r)))
        (surfaceResistivityDeriv Rvac Rmet (ρ r₀ j) * dρ j * (z ⬝ᵥ (Ψ j *ᵥ v r₀)) +
          surfaceResistivity Rvac Rmet (ρ r₀ j) * ((Ψ j *ᵥ z) ⬝ᵥ dv)) r₀ := by
    have hsr : HasDerivAt (fun r ↦ surfaceResistivity Rvac Rmet (ρ r j))
        (surfaceResistivityDeriv Rvac Rmet (ρ r₀ j) * dρ j) r₀ :=
      HasDerivAt.comp r₀ (hasDerivAt_surfaceResistivity hvac hmet (hρ2 j)) (hdρ j)
    exact (hsr.fun_mul (hasDerivAt_dotProduct_const_mulVec_symm (hΨ j) hv z)).congr_deriv
      (by ring)
  have hall :
      HasDerivAt (fun r ↦ ∑ j : t, surfaceResistivity Rvac Rmet (ρ r j) * (z ⬝ᵥ (Ψ j *ᵥ v r)))
        (∑ j : t, (surfaceResistivityDeriv Rvac Rmet (ρ r₀ j) * dρ j * (z ⬝ᵥ (Ψ j *ᵥ v r₀)) +
          surfaceResistivity Rvac Rmet (ρ r₀ j) * ((Ψ j *ᵥ z) ⬝ᵥ dv))) r₀ :=
    HasDerivAt.fun_sum fun j _ ↦ hterm j
  refine hall.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  congr 1
  rw [materialMatrix_def, Matrix.sum_mulVec, sum_dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]

/-- Exact total-derivative decomposition of `augmentedLagrangian` along any differentiable state
and design curve `(x r, ρ r)`. The `∂δ/∂r` (`stateDelta (dx r₀)`) coefficient equals
`+(df_delta - zRe ⬝ᵥ (R₀ *ᵥ IIm₀) + zIm ⬝ᵥ (R₀ *ᵥ IRe₀))`. -/
theorem hasDerivAt_augmentedLagrangian {t n : Type*} [Fintype t] [Fintype n] [DecidableEq n]
    {R₀ X₀ : Matrix n n ℝ} {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet)
    (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm) (Ψ : t → Matrix n n ℝ) (hΨ : ∀ j, (Ψ j).IsSymm)
    (k : n) (f : ((n ⊕ n ⊕ Fin 2) → ℝ) → (t → ℝ) → ℝ)
    {x dx : ℝ → (n ⊕ n ⊕ Fin 2) → ℝ} {ρ : ℝ → t → ℝ} {dρ : t → ℝ} {r₀ : ℝ}
    {df_IRe df_IIm : n → ℝ} {df_lam df_delta df_ρ : ℝ}
    (hρ2 : ∀ j, ρ r₀ j ≠ 2) (hdρ : ∀ j, HasDerivAt (fun r ↦ ρ r j) (dρ j) r₀)
    (hx : ∀ idx, HasDerivAt (fun r ↦ x r idx) (dx r₀ idx) r₀)
    (hf : HasDerivAt (fun r ↦ f (x r) (ρ r))
      (df_IRe ⬝ᵥ stateRe (dx r₀) + df_IIm ⬝ᵥ stateIm (dx r₀) +
        df_lam * stateLam (dx r₀) + df_delta * stateDelta (dx r₀) + df_ρ) r₀)
    (w : (n ⊕ n ⊕ Fin 2) → ℝ) :
    let IRe₀ := stateRe (x r₀)
    let IIm₀ := stateIm (x r₀)
    let lam₀ := stateLam (x r₀)
    let delta₀ := stateDelta (x r₀)
    let Rρ₀ := materialMatrix Rvac Rmet Ψ (ρ r₀)
    let zRe := stateRe w
    let zIm := stateIm w
    let a := stateLam w
    let b := stateDelta w
    HasDerivAt (fun r ↦ augmentedLagrangian R₀ X₀ Rvac Rmet Ψ k f (x r) (ρ r) w)
      (df_ρ +
        ∑ j, (surfaceResistivityDeriv Rvac Rmet (ρ r₀ j) * dρ j) *
          (zRe ⬝ᵥ (Ψ j *ᵥ IIm₀) - zIm ⬝ᵥ (Ψ j *ᵥ IRe₀)) +
        (df_lam - zRe ⬝ᵥ (R₀ *ᵥ IRe₀) - zIm ⬝ᵥ (R₀ *ᵥ IIm₀)) * stateLam (dx r₀) +
        (df_delta - zRe ⬝ᵥ (R₀ *ᵥ IIm₀) + zIm ⬝ᵥ (R₀ *ᵥ IRe₀)) * stateDelta (dx r₀) +
        (df_IRe + (X₀ - lam₀ • R₀) *ᵥ zRe + (-Rρ₀ + delta₀ • R₀) *ᵥ zIm +
          (2 * a) • (R₀ *ᵥ IRe₀)) ⬝ᵥ stateRe (dx r₀) +
        (df_IIm + (Rρ₀ - delta₀ • R₀) *ᵥ zRe + (X₀ - lam₀ • R₀) *ᵥ zIm +
          (2 * a) • (R₀ *ᵥ IIm₀) + b • Pi.single k 1) ⬝ᵥ stateIm (dx r₀)) r₀ := by
  intro IRe₀ IIm₀ lam₀ delta₀ Rρ₀ zRe zIm a b
  have hIRe : ∀ i, HasDerivAt (fun r ↦ stateRe (x r) i) (stateRe (dx r₀) i) r₀ :=
    fun i ↦ hx (Sum.inl i)
  have hIIm : ∀ i, HasDerivAt (fun r ↦ stateIm (x r) i) (stateIm (dx r₀) i) r₀ :=
    fun i ↦ hx (Sum.inr (Sum.inl i))
  have hlam : HasDerivAt (fun r ↦ stateLam (x r)) (stateLam (dx r₀)) r₀ :=
    hx (Sum.inr (Sum.inr 0))
  have hdelta : HasDerivAt (fun r ↦ stateDelta (x r)) (stateDelta (dx r₀)) r₀ :=
    hx (Sum.inr (Sum.inr 1))
  have ht2a := hasDerivAt_dotProduct_const_mulVec_symm hX₀ hIRe zRe
  have ht2b := hlam.fun_mul (hasDerivAt_dotProduct_const_mulVec_symm hR₀ hIRe zRe)
  have ht2c := hasDerivAt_dotProduct_mat_mulVec_comp hvac hmet Ψ hΨ hρ2 hdρ hIIm zRe
  have ht2d := hdelta.fun_mul (hasDerivAt_dotProduct_const_mulVec_symm hR₀ hIIm zRe)
  have ht3a := hasDerivAt_dotProduct_mat_mulVec_comp hvac hmet Ψ hΨ hρ2 hdρ hIRe zIm
  have ht3b := hdelta.fun_mul (hasDerivAt_dotProduct_const_mulVec_symm hR₀ hIRe zIm)
  have ht3c := hasDerivAt_dotProduct_const_mulVec_symm hX₀ hIIm zIm
  have ht3d := hlam.fun_mul (hasDerivAt_dotProduct_const_mulVec_symm hR₀ hIIm zIm)
  have ht4 := (((hasDerivAt_dotProduct_quad_symm hR₀ hIRe).fun_add
    (hasDerivAt_dotProduct_quad_symm hR₀ hIIm)).sub_const 1).const_mul a
  have ht5 := (hIIm k).const_mul b
  have hexpand :
      (fun r ↦ augmentedLagrangian R₀ X₀ Rvac Rmet Ψ k f (x r) (ρ r) w) =
        fun r ↦ f (x r) (ρ r) +
          (zRe ⬝ᵥ (X₀ *ᵥ stateRe (x r)) - stateLam (x r) * (zRe ⬝ᵥ (R₀ *ᵥ stateRe (x r))) +
            zRe ⬝ᵥ (materialMatrix Rvac Rmet Ψ (ρ r) *ᵥ stateIm (x r)) -
            stateDelta (x r) * (zRe ⬝ᵥ (R₀ *ᵥ stateIm (x r)))) +
          (-(zIm ⬝ᵥ (materialMatrix Rvac Rmet Ψ (ρ r) *ᵥ stateRe (x r))) +
            stateDelta (x r) * (zIm ⬝ᵥ (R₀ *ᵥ stateRe (x r))) +
            zIm ⬝ᵥ (X₀ *ᵥ stateIm (x r)) - stateLam (x r) * (zIm ⬝ᵥ (R₀ *ᵥ stateIm (x r)))) +
          a * (stateRe (x r) ⬝ᵥ (R₀ *ᵥ stateRe (x r)) +
            stateIm (x r) ⬝ᵥ (R₀ *ᵥ stateIm (x r)) - 1) + b * stateIm (x r) k := by
    ext r; rw [augmentedLagrangian_eq_expanded]
    simp only [sub_mulVec, add_mulVec, neg_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub,
      dotProduct_neg, dotProduct_smul, smul_eq_mul, zRe, zIm, a, b]
    ring
  rw [hexpand]
  have hall := (((hf.fun_add (((ht2a.fun_sub ht2b).fun_add ht2c).fun_sub ht2d)).fun_add
    (((ht3a.neg.fun_add ht3b).fun_add ht3c).fun_sub ht3d)).fun_add ht4).fun_add ht5
  refine hall.congr_deriv ?_
  have hdot_k : (b • (Pi.single k 1 : n → ℝ)) ⬝ᵥ stateIm (dx r₀) = b * stateIm (dx r₀) k := by
    simp [smul_dotProduct]
  have hsum_split :
      (∑ j, (surfaceResistivityDeriv Rvac Rmet (ρ r₀ j) * dρ j) *
        (zRe ⬝ᵥ (Ψ j *ᵥ IIm₀) - zIm ⬝ᵥ (Ψ j *ᵥ IRe₀))) =
        ∑ j, surfaceResistivityDeriv Rvac Rmet (ρ r₀ j) * dρ j * (zRe ⬝ᵥ (Ψ j *ᵥ IIm₀)) -
          ∑ j, surfaceResistivityDeriv Rvac Rmet (ρ r₀ j) * dρ j * (zIm ⬝ᵥ (Ψ j *ᵥ IRe₀)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_split]
  simp only [sub_mulVec, add_mulVec, neg_mulVec, smul_mulVec, add_dotProduct, sub_dotProduct,
    neg_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm zRe, dotProduct_comm zIm,
    single_dotProduct, one_mul, IRe₀, IIm₀, lam₀, delta₀, Rρ₀]
  ring

/-- Direct `HasDerivAt` adjoint sensitivity elimination along any differentiable feasible curve
`(x r, ρ r)` when `w` solves the `(2N + 2) × (2N + 2)` linear system `A w = F`. -/
theorem hasDerivAt_comp_of_cmaAdjointMatrix {t n : Type*} [Fintype t] [Fintype n] [DecidableEq n]
    {R₀ X₀ : Matrix n n ℝ} {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet)
    (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm) (Ψ : t → Matrix n n ℝ) (hΨ : ∀ j, (Ψ j).IsSymm)
    (k : n) (f : ((n ⊕ n ⊕ Fin 2) → ℝ) → (t → ℝ) → ℝ)
    {x dx : ℝ → (n ⊕ n ⊕ Fin 2) → ℝ} {ρ : ℝ → t → ℝ} {dρ : t → ℝ} {r₀ : ℝ}
    {df_IRe df_IIm : n → ℝ} {df_lam df_delta df_ρ : ℝ} {w : (n ⊕ n ⊕ Fin 2) → ℝ}
    (hρ2 : ∀ j, ρ r₀ j ≠ 2) (hdρ : ∀ j, HasDerivAt (fun r ↦ ρ r j) (dρ j) r₀)
    (hx : ∀ idx, HasDerivAt (fun r ↦ x r idx) (dx r₀ idx) r₀)
    (hf : HasDerivAt (fun r ↦ f (x r) (ρ r))
      (df_IRe ⬝ᵥ stateRe (dx r₀) + df_IIm ⬝ᵥ stateIm (dx r₀) +
        df_lam * stateLam (dx r₀) + df_delta * stateDelta (dx r₀) + df_ρ) r₀)
    (hFeas : ∀ᶠ r in 𝓝 r₀, cmaStateResidual R₀ X₀ Rvac Rmet Ψ k (x r) (ρ r) = 0)
    (hAdj : cmaAdjointMatrix R₀ X₀ (materialMatrix Rvac Rmet Ψ (ρ r₀)) k
      (stateRe (x r₀)) (stateIm (x r₀)) (stateLam (x r₀)) (stateDelta (x r₀)) *ᵥ w =
      cmaAdjointRHS df_IRe df_IIm df_lam df_delta) :
    HasDerivAt (fun r ↦ f (x r) (ρ r))
      (df_ρ + ∑ j, (surfaceResistivityDeriv Rvac Rmet (ρ r₀ j) * dρ j) *
        (stateRe w ⬝ᵥ (Ψ j *ᵥ stateIm (x r₀)) - stateIm w ⬝ᵥ (Ψ j *ᵥ stateRe (x r₀)))) r₀ := by
  have hL := hasDerivAt_augmentedLagrangian hvac hmet hR₀ hX₀ Ψ hΨ k f hρ2 hdρ hx hf w
  have hev : (fun r ↦ f (x r) (ρ r)) =ᶠ[𝓝 r₀]
      fun r ↦ augmentedLagrangian R₀ X₀ Rvac Rmet Ψ k f (x r) (ρ r) w :=
    hFeas.mono fun r hr ↦ (augmentedLagrangian_eq_of_feasible R₀ X₀ Rvac Rmet Ψ k f hr w).symm
  have hmul :
      cmaAdjointMatrix R₀ X₀ (materialMatrix Rvac Rmet Ψ (ρ r₀)) k
          (stateRe (x r₀)) (stateIm (x r₀)) (stateLam (x r₀)) (stateDelta (x r₀)) *ᵥ
          packState (stateRe w) (stateIm w) (stateLam w) (stateDelta w) =
        cmaAdjointRHS df_IRe df_IIm df_lam df_delta := by simpa [packState_state] using hAdj
  rw [cmaAdjointMatrix_mulVec] at hmul
  have hsymm_dot (u v : n → ℝ) : v ⬝ᵥ (u ᵥ* R₀) = v ⬝ᵥ (R₀ *ᵥ u) := by
    congr 1; rw [← mulVec_transpose, hR₀.eq]
  have h1 : (X₀ - stateLam (x r₀) • R₀) *ᵥ stateRe w +
      (-materialMatrix Rvac Rmet Ψ (ρ r₀) + stateDelta (x r₀) • R₀) *ᵥ stateIm w +
      (2 * stateLam w) • (R₀ *ᵥ stateRe (x r₀)) = -df_IRe :=
    funext fun i ↦ by simpa using congrFun hmul (Sum.inl i)
  have h2 : (materialMatrix Rvac Rmet Ψ (ρ r₀) - stateDelta (x r₀) • R₀) *ᵥ stateRe w +
      (X₀ - stateLam (x r₀) • R₀) *ᵥ stateIm w +
      (2 * stateLam w) • (R₀ *ᵥ stateIm (x r₀)) + stateDelta w • Pi.single k 1 = -df_IIm :=
    funext fun i ↦ by simpa using congrFun hmul (Sum.inr (Sum.inl i))
  have h3 : -(stateRe w ⬝ᵥ (R₀ *ᵥ stateRe (x r₀)) +
      stateIm w ⬝ᵥ (R₀ *ᵥ stateIm (x r₀))) = -df_lam := by
    have h := congrFun hmul (Sum.inr (Sum.inr 0))
    simp only [packState_inr_inr_zero, cmaAdjointRHS_inr_inr_zero] at h
    rw [dotProduct_comm _ (stateRe w), dotProduct_comm _ (stateIm w), hsymm_dot, hsymm_dot] at h
    exact h
  have h4 : stateRe w ⬝ᵥ (R₀ *ᵥ stateIm (x r₀)) - stateIm w ⬝ᵥ (R₀ *ᵥ stateRe (x r₀)) =
      df_delta := by
    have h := congrFun hmul (Sum.inr (Sum.inr 1))
    simp only [packState_inr_inr_one, cmaAdjointRHS_inr_inr_one] at h
    rw [dotProduct_comm _ (stateRe w), dotProduct_comm _ (stateIm w), hsymm_dot, hsymm_dot] at h
    exact h
  have hb1 : df_IRe + (X₀ - stateLam (x r₀) • R₀) *ᵥ stateRe w +
      (-materialMatrix Rvac Rmet Ψ (ρ r₀) + stateDelta (x r₀) • R₀) *ᵥ stateIm w +
      (2 * stateLam w) • (R₀ *ᵥ stateRe (x r₀)) = 0 := by
    calc df_IRe + (X₀ - stateLam (x r₀) • R₀) *ᵥ stateRe w +
          (-materialMatrix Rvac Rmet Ψ (ρ r₀) + stateDelta (x r₀) • R₀) *ᵥ stateIm w +
          (2 * stateLam w) • (R₀ *ᵥ stateRe (x r₀))
        = df_IRe + ((X₀ - stateLam (x r₀) • R₀) *ᵥ stateRe w +
          (-materialMatrix Rvac Rmet Ψ (ρ r₀) + stateDelta (x r₀) • R₀) *ᵥ stateIm w +
          (2 * stateLam w) • (R₀ *ᵥ stateRe (x r₀))) := by abel
      _ = df_IRe + (-df_IRe) := by rw [h1]
      _ = 0 := add_neg_cancel _
  have hb2 : df_IIm + (materialMatrix Rvac Rmet Ψ (ρ r₀) - stateDelta (x r₀) • R₀) *ᵥ stateRe w +
      (X₀ - stateLam (x r₀) • R₀) *ᵥ stateIm w +
      (2 * stateLam w) • (R₀ *ᵥ stateIm (x r₀)) + stateDelta w • Pi.single k 1 = 0 := by
    calc df_IIm + (materialMatrix Rvac Rmet Ψ (ρ r₀) - stateDelta (x r₀) • R₀) *ᵥ stateRe w +
          (X₀ - stateLam (x r₀) • R₀) *ᵥ stateIm w +
          (2 * stateLam w) • (R₀ *ᵥ stateIm (x r₀)) + stateDelta w • Pi.single k 1
        = df_IIm + ((materialMatrix Rvac Rmet Ψ (ρ r₀) - stateDelta (x r₀) • R₀) *ᵥ stateRe w +
          (X₀ - stateLam (x r₀) • R₀) *ᵥ stateIm w +
          (2 * stateLam w) • (R₀ *ᵥ stateIm (x r₀)) + stateDelta w • Pi.single k 1) := by abel
      _ = df_IIm + (-df_IIm) := by rw [h2]
      _ = 0 := add_neg_cancel _
  refine (hL.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hb1, hb2, show df_lam - stateRe w ⬝ᵥ (R₀ *ᵥ stateRe (x r₀)) -
    stateIm w ⬝ᵥ (R₀ *ᵥ stateIm (x r₀)) = 0 by linarith,
    show df_delta - stateRe w ⬝ᵥ (R₀ *ᵥ stateIm (x r₀)) +
      stateIm w ⬝ᵥ (R₀ *ᵥ stateRe (x r₀)) = 0 by linarith]
  simp

/-- Smooth `2 × 2` positive-definite feasible CMA eigenbranch witness certifying that the negated
`∂δ/∂r` bracket `[-∂f/∂δ + z_Reᵀ R₀ I_Im - z_Imᵀ R₀ I_Re]` yields `-trueDeriv ≠ trueDeriv` at an
interior design density `ρ₀ = 1 / 2` with nonsingular `cmaAdjointMatrix`. -/
theorem exists_eq26_delta_bracket_sign_discrepancy :
    ∃ (R₀ X₀ : Matrix (Fin 2) (Fin 2) ℝ) (Rvac Rmet : ℝ)
      (Ψ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (x : ℝ → (Fin 2 ⊕ Fin 2 ⊕ Fin 2) → ℝ) (ρ : ℝ → Fin 2 → ℝ)
      (w : (Fin 2 ⊕ Fin 2 ⊕ Fin 2) → ℝ) (ddelta : ℝ),
      R₀.PosDef ∧ X₀.IsSymm ∧ 0 < Rmet ∧ Rmet < Rvac ∧
      (∀ j, (Ψ j).PosSemidef ∧ (Ψ j).IsSymm) ∧
      (∀ j, ρ (1 / 2) j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ r, cmaStateResidual R₀ X₀ Rvac Rmet Ψ 0 (x r) (ρ r) = 0) ∧
      IsUnit (cmaAdjointMatrix R₀ X₀ (materialMatrix Rvac Rmet Ψ (ρ (1 / 2))) 0
        (stateRe (x (1 / 2))) (stateIm (x (1 / 2)))
        (stateLam (x (1 / 2))) (stateDelta (x (1 / 2)))) ∧
      HasDerivAt (fun r ↦ stateDelta (x r)) ddelta (1 / 2) ∧ ddelta ≠ 0 ∧
      (let f : ((Fin 2 ⊕ Fin 2 ⊕ Fin 2) → ℝ) → (Fin 2 → ℝ) → ℝ := fun y _ ↦ stateDelta y
       let IRe₀ := stateRe (x (1 / 2))
       let IIm₀ := stateIm (x (1 / 2))
       let trueDeriv :=
         (1 - stateRe w ⬝ᵥ (R₀ *ᵥ IIm₀) + stateIm w ⬝ᵥ (R₀ *ᵥ IRe₀)) * ddelta
       let printedDeriv :=
         (-1 + stateRe w ⬝ᵥ (R₀ *ᵥ IIm₀) - stateIm w ⬝ᵥ (R₀ *ᵥ IRe₀)) * ddelta
       HasDerivAt (fun r ↦ augmentedLagrangian R₀ X₀ Rvac Rmet Ψ 0 f (x r) (ρ r) w)
         trueDeriv (1 / 2) ∧
       printedDeriv = -trueDeriv ∧ printedDeriv ≠ trueDeriv) := by
  let R₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0
  let Ψ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let ρ : ℝ → Fin 2 → ℝ := fun r _ ↦ r
  let x : ℝ → (Fin 2 ⊕ Fin 2 ⊕ Fin 2) → ℝ :=
    fun r ↦ packState ![1, 0] 0 1 (2 * surfaceResistivity 3 1 r)
  let w : (Fin 2 ⊕ Fin 2 ⊕ Fin 2) → ℝ := 0
  let ddelta : ℝ := 2 * surfaceResistivityDeriv 3 1 (1 / 2)
  have hX₀_symm : X₀.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [X₀]
  have hR₀_symm : R₀.IsSymm :=
    isHermitian_iff_isSymm.mp (PosDef.one (n := Fin 2) (R := ℝ)).isHermitian
  have hmat (r : ℝ) : materialMatrix 3 1 Ψ (ρ r) = (2 * surfaceResistivity 3 1 r) • 1 := by
    ext i j
    simp [materialMatrix_apply, Ψ, ρ, two_mul, add_mul]
  have hres (r : ℝ) : cmaStateResidual R₀ X₀ 3 1 Ψ 0 (x r) (ρ r) = 0 := by
    rw [cmaStateResidual_def, hmat r, packState_eq_zero_iff]
    refine ⟨?_, ?_, ?_, by simp [x]⟩
    · ext i; fin_cases i <;> simp [x, X₀, R₀, mulVec, dotProduct, Fin.sum_univ_two]
    · ext i; fin_cases i <;> simp [x, X₀, R₀]
    · simp [x, R₀, dotProduct, mulVec, Fin.sum_univ_two]
  have hUnit : IsUnit (cmaAdjointMatrix R₀ X₀ (materialMatrix 3 1 Ψ (ρ (1 / 2))) 0
      (stateRe (x (1 / 2))) (stateIm (x (1 / 2)))
      (stateLam (x (1 / 2))) (stateDelta (x (1 / 2)))) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hv0' : cmaAdjointMatrix R₀ X₀ (materialMatrix 3 1 Ψ (ρ (1 / 2))) 0
        (stateRe (x (1 / 2))) (stateIm (x (1 / 2)))
        (stateLam (x (1 / 2))) (stateDelta (x (1 / 2))) *ᵥ
        packState (stateRe v) (stateIm v) (stateLam v) (stateDelta v) = 0 := by
      simpa [packState_state] using hv0
    rw [hmat (1 / 2), cmaAdjointMatrix_mulVec] at hv0'
    obtain ⟨h1, h2, h3, h4⟩ := packState_eq_zero_iff.mp hv0'
    have hzRe0 : stateRe v 0 = 0 := by
      simpa [x, R₀, vecMul, dotProduct, Fin.sum_univ_two] using h3
    have hzIm0 : stateIm v 0 = 0 := by
      simpa [x, R₀, vecMul, dotProduct, Fin.sum_univ_two] using h4
    have ha : stateLam v = 0 := by
      have h10 := congrFun h1 0
      simp [x, X₀, R₀, mulVec, dotProduct, Matrix.one_apply] at h10
      linarith
    have hzRe1 : stateRe v 1 = 0 := by
      simpa [x, X₀, R₀, mulVec, dotProduct, Matrix.one_apply, ha,
        (by norm_num : (-1 : ℝ) - 1 ≠ 0)] using congrFun h1 1
    have hzIm1 : stateIm v 1 = 0 := by
      simpa [x, X₀, R₀, mulVec, dotProduct, Matrix.one_apply, ha,
        (by norm_num : (-1 : ℝ) - 1 ≠ 0)] using congrFun h2 1
    have hb : stateDelta v = 0 := by
      have h20 := congrFun h2 0
      simp [x, X₀, R₀, mulVec, dotProduct, Matrix.one_apply, ha] at h20
      linarith
    apply hv_ne
    rw [← packState_state v, packState_eq_zero_iff]
    exact ⟨funext fun i ↦ by fin_cases i <;> simp [hzRe0, hzRe1],
      funext fun i ↦ by fin_cases i <;> simp [hzIm0, hzIm1], ha, hb⟩
  have hddelta : HasDerivAt (fun r ↦ stateDelta (x r)) ddelta (1 / 2) :=
    (hasDerivAt_surfaceResistivity (by norm_num) (by norm_num) (by norm_num)).const_mul 2
  have hddelta_neg : ddelta < 0 :=
    mul_neg_of_pos_of_neg two_pos
      (surfaceResistivityDeriv_neg (by norm_num) (by norm_num) (by norm_num))
  refine ⟨R₀, X₀, 3, 1, Ψ, x, ρ, w, ddelta, PosDef.one, hX₀_symm, by norm_num, by norm_num,
    fun _ ↦ ⟨PosDef.one.posSemidef, hR₀_symm⟩,
    fun _ ↦ ⟨by norm_num [ρ], by norm_num [ρ]⟩, hres, hUnit, hddelta, hddelta_neg.ne, ?_⟩
  dsimp only
  have hL : HasDerivAt
      (fun r ↦ augmentedLagrangian R₀ X₀ 3 1 Ψ 0 (fun y _ ↦ stateDelta y) (x r) (ρ r) w)
      ((1 - stateRe w ⬝ᵥ (R₀ *ᵥ stateIm (x (1 / 2))) +
        stateIm w ⬝ᵥ (R₀ *ᵥ stateRe (x (1 / 2)))) * ddelta) (1 / 2) := by
    have heq : (fun r ↦ augmentedLagrangian R₀ X₀ 3 1 Ψ 0 (fun y _ ↦ stateDelta y) (x r) (ρ r) w) =
        fun r ↦ stateDelta (x r) := by
      ext r; simp [augmentedLagrangian_def, w]
    rw [heq]
    simpa [w, stateRe_def, stateIm_def] using hddelta
  refine ⟨hL, by ring, ?_⟩
  simp only [w, stateRe_def, stateIm_def, Pi.zero_apply]
  have hzero : (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := rfl
  simp only [hzero, zero_dotProduct, sub_zero, add_zero, one_mul, neg_one_mul]
  linarith

end AugmentedLagrangian

/-! ### 3. Bridge to `AdjointSensitivity.FirstOrder` and Smooth IFT Eigenbranch -/

section FirstOrderBridge

/-- Diagonal sign-flip matrix `(1, 1, 1, -1)` matching the fourth row of `(partialJacX res x ρ)ᵀ`
to `cmaAdjointMatrix`. -/
def flipSign4 (n : Type*) [DecidableEq n] : Matrix (n ⊕ n ⊕ Fin 2) (n ⊕ n ⊕ Fin 2) ℝ :=
  Matrix.diagonal fun idx ↦ match idx with
    | Sum.inr (Sum.inr 1) => -1
    | _ => 1

theorem flipSign4_def (n : Type*) [DecidableEq n] :
    flipSign4 n = Matrix.diagonal fun idx ↦ match idx with
      | Sum.inr (Sum.inr 1) => -1
      | _ => 1 := by rfl

@[simp] theorem flipSign4_mul_flipSign4 (n : Type*) [Fintype n] [DecidableEq n] :
    flipSign4 n * flipSign4 n = 1 := by
  rw [flipSign4_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; rcases i with i | i | k <;> [simp; simp; fin_cases k <;> simp]
  · simp [Matrix.diagonal_apply_ne, hij]

/-- `flipSign4 n` is an involutive unit in the matrix ring. -/
theorem isUnit_flipSign4 (n : Type*) [Fintype n] [DecidableEq n] : IsUnit (flipSign4 n) :=
  ⟨⟨flipSign4 n, flipSign4 n, flipSign4_mul_flipSign4 n, flipSign4_mul_flipSign4 n⟩, rfl⟩

/-- Action of `flipSign4 n` on a negated gradient vector `-g` equals `cmaAdjointRHS`. -/
theorem flipSign4_mulVec_neg {n : Type*} [Fintype n] [DecidableEq n]
    (g : (n ⊕ n ⊕ Fin 2) → ℝ) :
    flipSign4 n *ᵥ (-g) = cmaAdjointRHS (stateRe g) (stateIm g) (stateLam g) (stateDelta g) := by
  ext idx
  rcases idx with i | i | k
  · simp [flipSign4_def, Matrix.mulVec_diagonal, stateRe_def]
  · simp [flipSign4_def, Matrix.mulVec_diagonal, stateIm_def]
  · fin_cases k <;> simp [flipSign4_def, Matrix.mulVec_diagonal, stateLam_def, stateDelta_def]

private lemma contDiffOn_surfaceResistivity_Iio {Rvac Rmet : ℝ}
    (hvac : 0 < Rvac) (hmet : 0 < Rmet) :
    ContDiffOn ℝ ⊤ (surfaceResistivity Rvac Rmet) (Set.Iio 2) := by
  have hratio : Rmet / Rvac ≠ 0 := (div_pos hmet hvac).ne'
  have hexp : ContDiffOn ℝ ⊤ interpExponent (Set.Iio 2) := by
    have heq : interpExponent = fun ρ ↦ ρ / (2 - ρ) := funext interpExponent_def
    rw [heq]
    exact contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id) fun x hx ↦
      sub_ne_zero.mpr (ne_of_gt hx)
  have hsr : surfaceResistivity Rvac Rmet = fun ρ ↦ Rvac * (Rmet / Rvac) ^ interpExponent ρ :=
    funext (surfaceResistivity_def Rvac Rmet)
  rw [hsr]
  exact contDiffOn_const.mul (contDiffOn_const.rpow hexp fun _ _ ↦ hratio)

private lemma contDiff_linearProj {ι : Type*} [Fintype ι] (idx : ι) :
    ContDiff ℝ ⊤ (fun v : ι → ℝ ↦ v idx) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) idx).contDiff

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `Function.uncurry (cmaStateResidual ...)` on the open domain
`Set.univ ×ˢ {ρ | ∀ i, ρ i < 2}`. -/
theorem contDiffOn_cmaStateResidual {t n : Type*} [Fintype t] [Fintype n]
    (R₀ X₀ : Matrix n n ℝ) {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet)
    (Ψ : t → Matrix n n ℝ) (k : n) :
    ContDiffOn ℝ ⊤ (Function.uncurry (cmaStateResidual R₀ X₀ Rvac Rmet Ψ k))
      (Set.univ ×ˢ {ρ : t → ℝ | ∀ i, ρ i < 2}) := by
  let Ω : Set (((n ⊕ n ⊕ Fin 2) → ℝ) × (t → ℝ)) := Set.univ ×ˢ {ρ : t → ℝ | ∀ i, ρ i < 2}
  have hRe (i : n) : ContDiffOn ℝ ⊤ (fun p : _ × (t → ℝ) ↦ stateRe p.1 i) Ω :=
    ((contDiff_linearProj (Sum.inl i)).comp contDiff_fst).contDiffOn
  have hIm (i : n) : ContDiffOn ℝ ⊤ (fun p : _ × (t → ℝ) ↦ stateIm p.1 i) Ω :=
    ((contDiff_linearProj (Sum.inr (Sum.inl i))).comp contDiff_fst).contDiffOn
  have hLam : ContDiffOn ℝ ⊤ (fun p : ((n ⊕ n ⊕ Fin 2) → ℝ) × (t → ℝ) ↦ stateLam p.1) Ω :=
    ((contDiff_linearProj (Sum.inr (Sum.inr 0))).comp contDiff_fst).contDiffOn
  have hDelta : ContDiffOn ℝ ⊤ (fun p : ((n ⊕ n ⊕ Fin 2) → ℝ) × (t → ℝ) ↦ stateDelta p.1) Ω :=
    ((contDiff_linearProj (Sum.inr (Sum.inr 1))).comp contDiff_fst).contDiffOn
  have hRρ (a b : n) : ContDiffOn ℝ ⊤
      (fun p : ((n ⊕ n ⊕ Fin 2) → ℝ) × (t → ℝ) ↦ materialMatrix Rvac Rmet Ψ p.2 a b) Ω := by
    have heq : (fun p : ((n ⊕ n ⊕ Fin 2) → ℝ) × (t → ℝ) ↦ materialMatrix Rvac Rmet Ψ p.2 a b) =
        fun p ↦ ∑ i : t, surfaceResistivity Rvac Rmet (p.2 i) * Ψ i a b := by
      ext p; simp [materialMatrix_apply]
    rw [heq]
    refine ContDiffOn.sum fun i _ ↦ ?_
    have hcomp : ContDiffOn ℝ ⊤ (fun p : ((n ⊕ n ⊕ Fin 2) → ℝ) × (t → ℝ) ↦
        surfaceResistivity Rvac Rmet (p.2 i)) Ω :=
      (contDiffOn_surfaceResistivity_Iio hvac hmet).comp
        ((contDiff_linearProj i).comp contDiff_snd).contDiffOn
        (fun p hp ↦ hp.2 i)
    exact hcomp.mul contDiffOn_const
  refine contDiffOn_pi.mpr fun idx ↦ ?_
  rcases idx with i | i | m
  · have heq : (fun p : ((n ⊕ n ⊕ Fin 2) → ℝ) × (t → ℝ) ↦
        Function.uncurry (cmaStateResidual R₀ X₀ Rvac Rmet Ψ k) p (Sum.inl i)) =
        fun p ↦ (∑ j : n, (X₀ i j - stateLam p.1 * R₀ i j) * stateRe p.1 j) +
          ∑ j : n, (materialMatrix Rvac Rmet Ψ p.2 i j - stateDelta p.1 * R₀ i j) *
            stateIm p.1 j := by ext p; simp [Function.uncurry, mulVec, dotProduct]
    rw [heq]
    exact (ContDiffOn.sum fun j _ ↦
      (contDiffOn_const.sub (hLam.mul contDiffOn_const)).mul (hRe j)).add
      (ContDiffOn.sum fun j _ ↦ ((hRρ i j).sub (hDelta.mul contDiffOn_const)).mul (hIm j))
  · have heq : (fun p : ((n ⊕ n ⊕ Fin 2) → ℝ) × (t → ℝ) ↦
        Function.uncurry (cmaStateResidual R₀ X₀ Rvac Rmet Ψ k) p (Sum.inr (Sum.inl i))) =
        fun p ↦ (∑ j : n, (-materialMatrix Rvac Rmet Ψ p.2 i j +
            stateDelta p.1 * R₀ i j) * stateRe p.1 j) +
          ∑ j : n, (X₀ i j - stateLam p.1 * R₀ i j) * stateIm p.1 j := by
      ext p; simp [Function.uncurry, mulVec, dotProduct]
    rw [heq]
    exact (ContDiffOn.sum fun j _ ↦
      ((hRρ i j).neg.add (hDelta.mul contDiffOn_const)).mul (hRe j)).add
      (ContDiffOn.sum fun j _ ↦ (contDiffOn_const.sub (hLam.mul contDiffOn_const)).mul (hIm j))
  · fin_cases m
    · change ContDiffOn ℝ ⊤
        (fun p : ((n ⊕ n ⊕ Fin 2) → ℝ) × (t → ℝ) ↦
          (∑ i : n, stateRe p.1 i * ∑ j : n, R₀ i j * stateRe p.1 j) +
            (∑ i : n, stateIm p.1 i * ∑ j : n, R₀ i j * stateIm p.1 j) - 1) Ω
      exact ((ContDiffOn.sum fun i _ ↦ (hRe i).mul (ContDiffOn.sum fun j _ ↦
        contDiffOn_const.mul (hRe j))).add (ContDiffOn.sum fun i _ ↦ (hIm i).mul
        (ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (hIm j)))).sub contDiffOn_const
    · exact hIm k

private lemma fderiv_coord_eq_deriv_line {ι : Type*} [Finite ι] [DecidableEq ι]
    {φ : (ι → ℝ) → ℝ} {x : ι → ℝ} (hφ : DifferentiableAt ℝ φ x) (j : ι) {d : ℝ}
    (hline : HasDerivAt (fun s : ℝ ↦ φ (x + s • Pi.single j 1)) d 0) :
    fderiv ℝ φ x (Pi.single j 1) = d := by
  cases nonempty_fintype ι
  have hx : HasDerivAt (fun s : ℝ ↦ x + s • (Pi.single j 1 : ι → ℝ)) (Pi.single j 1) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j 1 : ι → ℝ)).const_add x
  have hφ' : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • (Pi.single j 1 : ι → ℝ)) := by
    simpa using hφ.hasFDerivAt
  exact (hφ'.comp_hasDerivAt 0 hx).unique hline

private lemma differentiableAt_cmaStateResidual_x {t n : Type*} [Fintype t] [Fintype n]
    (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ) (k : n)
    (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) (idx : n ⊕ n ⊕ Fin 2) :
    DifferentiableAt ℝ (fun x' ↦ cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x' ρ idx) x := by
  have hRe (i : n) : Differentiable ℝ (fun x' : (n ⊕ n ⊕ Fin 2) → ℝ ↦ stateRe x' i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inl i)).differentiable
  have hIm (i : n) : Differentiable ℝ (fun x' : (n ⊕ n ⊕ Fin 2) → ℝ ↦ stateIm x' i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inr (Sum.inl i))).differentiable
  have hLam : Differentiable ℝ (fun x' : (n ⊕ n ⊕ Fin 2) → ℝ ↦ stateLam x') :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inr (Sum.inr 0))).differentiable
  have hDelta : Differentiable ℝ (fun x' : (n ⊕ n ⊕ Fin 2) → ℝ ↦ stateDelta x') :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inr (Sum.inr 1))).differentiable
  let Rρ := materialMatrix Rvac Rmet Ψ ρ
  rcases idx with i | i | m
  · have heq : (fun x' ↦ cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x' ρ (Sum.inl i)) =
        fun x' ↦ (∑ j : n, (X₀ i j - stateLam x' * R₀ i j) * stateRe x' j) +
          ∑ j : n, (Rρ i j - stateDelta x' * R₀ i j) * stateIm x' j := by
      ext x'; simp [mulVec, dotProduct, Rρ]
    rw [heq]
    exact ((Differentiable.fun_sum fun j _ ↦
      ((differentiable_const _).sub (hLam.mul (differentiable_const _))).mul (hRe j)).add
      (Differentiable.fun_sum fun j _ ↦
        ((differentiable_const _).sub (hDelta.mul (differentiable_const _))).mul (hIm j))) x
  · have heq : (fun x' ↦ cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x' ρ (Sum.inr (Sum.inl i))) =
        fun x' ↦ (∑ j : n, (-Rρ i j + stateDelta x' * R₀ i j) * stateRe x' j) +
          ∑ j : n, (X₀ i j - stateLam x' * R₀ i j) * stateIm x' j := by
      ext x'; simp [mulVec, dotProduct, Rρ]
    rw [heq]
    exact ((Differentiable.fun_sum fun j _ ↦
      ((differentiable_const _).add (hDelta.mul (differentiable_const _))).mul (hRe j)).add
      (Differentiable.fun_sum fun j _ ↦
        ((differentiable_const _).sub (hLam.mul (differentiable_const _))).mul (hIm j))) x
  · fin_cases m
    · change DifferentiableAt ℝ
        (fun x' : (n ⊕ n ⊕ Fin 2) → ℝ ↦
          (∑ i : n, stateRe x' i * ∑ j : n, R₀ i j * stateRe x' j) +
            (∑ i : n, stateIm x' i * ∑ j : n, R₀ i j * stateIm x' j) - 1) x
      exact (((Differentiable.fun_sum fun i _ ↦ (hRe i).mul (Differentiable.fun_sum fun j _ ↦
        (differentiable_const _).mul (hRe j))).add (Differentiable.fun_sum fun i _ ↦
        (hIm i).mul (Differentiable.fun_sum fun j _ ↦
          (differentiable_const _).mul (hIm j)))).sub (differentiable_const _)) x
    · exact hIm k x

/-- Exact transpose Jacobian identity `(∇_x g(x, ρ))ᵀ = flipSign4 n * cmaAdjointMatrix ...` when
`R₀`, `X₀`, and every element matrix `Ψ j` are symmetric. -/
theorem partialJacX_cmaStateResidual_transpose {t n : Type*} [Fintype t] [Fintype n] [DecidableEq n]
    {R₀ X₀ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm)
    (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ) (hΨ : ∀ j, (Ψ j).IsSymm)
    (k : n) (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) :
    (AdjointSensitivity.partialJacX (cmaStateResidual R₀ X₀ Rvac Rmet Ψ k) x ρ)ᵀ =
      flipSign4 n * cmaAdjointMatrix R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ) k
        (stateRe x) (stateIm x) (stateLam x) (stateDelta x) := by
  set Rρ := materialMatrix Rvac Rmet Ψ ρ
  have hRρ : Rρ.IsSymm := isSymm_materialMatrix Rvac Rmet Ψ ρ hΨ
  have hline (r c : n ⊕ n ⊕ Fin 2) :
      AdjointSensitivity.partialJacX (cmaStateResidual R₀ X₀ Rvac Rmet Ψ k) x ρ r c =
        let v : (n ⊕ n ⊕ Fin 2) → ℝ := Pi.single c 1
        match r with
        | Sum.inl i => ((X₀ - stateLam x • R₀) *ᵥ stateRe v +
            (Rρ - stateDelta x • R₀) *ᵥ stateIm v -
            stateLam v • (R₀ *ᵥ stateRe x) - stateDelta v • (R₀ *ᵥ stateIm x)) i
        | Sum.inr (Sum.inl i) => ((-Rρ + stateDelta x • R₀) *ᵥ stateRe v +
            (X₀ - stateLam x • R₀) *ᵥ stateIm v +
            stateDelta v • (R₀ *ᵥ stateRe x) - stateLam v • (R₀ *ᵥ stateIm x)) i
        | Sum.inr (Sum.inr 0) => 2 * (R₀ *ᵥ stateRe x) ⬝ᵥ stateRe v +
            2 * (R₀ *ᵥ stateIm x) ⬝ᵥ stateIm v
        | Sum.inr (Sum.inr 1) => stateIm v k := by
    rw [AdjointSensitivity.partialJacX_apply]
    refine fderiv_coord_eq_deriv_line
      (differentiableAt_cmaStateResidual_x R₀ X₀ Rvac Rmet Ψ k x ρ r) c ?_
    set v : (n ⊕ n ⊕ Fin 2) → ℝ := Pi.single c 1
    have haff (a b : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s * b) b 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
    have hRe : ∀ i, HasDerivAt (fun s : ℝ ↦ stateRe (x + s • v) i) (stateRe v i) 0 :=
      fun i ↦ haff _ _
    have hIm : ∀ i, HasDerivAt (fun s : ℝ ↦ stateIm (x + s • v) i) (stateIm v i) 0 :=
      fun i ↦ haff _ _
    have hLam : HasDerivAt (fun s : ℝ ↦ stateLam (x + s • v)) (stateLam v) 0 := haff _ _
    have hDelta : HasDerivAt (fun s : ℝ ↦ stateDelta (x + s • v)) (stateDelta v) 0 := haff _ _
    have hmulVec_re (A : Matrix n n ℝ) (y : ℝ → n → ℝ) (dy : n → ℝ)
        (hy : ∀ j, HasDerivAt (fun s ↦ y s j) (dy j) 0) (i : n) :
        HasDerivAt (fun s ↦ (A *ᵥ y s) i) ((A *ᵥ dy) i) 0 :=
      HasDerivAt.fun_sum fun j _ ↦ (hy j).const_mul (A i j)
    rcases r with i | i | m
    · have h1 := (hmulVec_re X₀ _ _ hRe i).sub (hLam.fun_mul (hmulVec_re R₀ _ _ hRe i))
      have h2 := (hmulVec_re Rρ _ _ hIm i).sub (hDelta.fun_mul (hmulVec_re R₀ _ _ hIm i))
      refine ((h1.fun_add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp [sub_mulVec, smul_mulVec]; rfl)).congr_deriv ?_
      simp [sub_mulVec, smul_mulVec, stateRe_def, stateIm_def]; ring
    · have h1 := (hmulVec_re Rρ _ _ hRe i).neg.add (hDelta.fun_mul (hmulVec_re R₀ _ _ hRe i))
      have h2 := (hmulVec_re X₀ _ _ hIm i).sub (hLam.fun_mul (hmulVec_re R₀ _ _ hIm i))
      refine ((h1.fun_add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp [add_mulVec, neg_mulVec, sub_mulVec, smul_mulVec]; rfl)).congr_deriv ?_
      simp [add_mulVec, neg_mulVec, sub_mulVec, smul_mulVec]; ring
    · fin_cases m
      · refine (((hasDerivAt_dotProduct_quad_symm hR₀ hRe).fun_add
          (hasDerivAt_dotProduct_quad_symm hR₀ hIm)).sub_const 1).congr_deriv ?_
        simp [smul_dotProduct, stateRe_def, stateIm_def]
      · exact hIm k
  ext r c
  rw [Matrix.transpose_apply, hline c r, flipSign4_def, Matrix.diagonal_mul]
  rcases r with i | i | m <;> rcases c with j | j | p
  · simp [cmaAdjointMatrix_def, hX₀.apply i j, hR₀.apply i j, stateRe_def, stateIm_def,
      stateLam_def, stateDelta_def, mulVec, dotProduct, Pi.single_apply, eq_comm]
  · simp [cmaAdjointMatrix_def, hRρ.apply i j, hR₀.apply i j, stateRe_def, stateIm_def,
      stateLam_def, stateDelta_def, mulVec, dotProduct, Pi.single_apply, eq_comm]
  · fin_cases p
    · simp [cmaAdjointMatrix_def, stateRe_def, stateIm_def, stateLam_def, stateDelta_def,
        dotProduct, mulVec, vecMul, Pi.single_apply, eq_comm]
    · simp [cmaAdjointMatrix_def, stateRe_def, stateIm_def, stateLam_def, stateDelta_def]
  · simp [cmaAdjointMatrix_def, hRρ.apply i j, hR₀.apply i j, stateRe_def, stateIm_def,
      stateLam_def, stateDelta_def, mulVec, dotProduct, Pi.single_apply, eq_comm]
  · simp [cmaAdjointMatrix_def, hX₀.apply i j, hR₀.apply i j, stateRe_def, stateIm_def,
      stateLam_def, stateDelta_def, mulVec, dotProduct, Pi.single_apply, eq_comm]
  · fin_cases p
    · simp [cmaAdjointMatrix_def, stateRe_def, stateIm_def, stateLam_def, stateDelta_def,
        dotProduct, mulVec, vecMul, Pi.single_apply, eq_comm]
    · simp [cmaAdjointMatrix_def, stateRe_def, stateIm_def, stateLam_def, stateDelta_def,
        Pi.single_apply, eq_comm]
  · fin_cases m <;> simp [cmaAdjointMatrix_def, stateRe_def, stateIm_def, stateLam_def,
      stateDelta_def, mulVec, vecMul, dotProduct, fun a ↦ hR₀.apply j a, mul_comm]
  · fin_cases m <;> simp [cmaAdjointMatrix_def, stateRe_def, stateIm_def, stateLam_def,
      stateDelta_def, mulVec, vecMul, dotProduct, fun a ↦ hR₀.apply j a, mul_comm]
  · fin_cases m <;> fin_cases p <;> simp [cmaAdjointMatrix_def, stateRe_def, stateIm_def,
      stateLam_def, stateDelta_def]

/-- Action of the transpose parameter Jacobian `(∇_ρ g(x, ρ))ᵀ` on a multiplier vector `w`,
matching the explicit bilinear sensitivity `Rs'(ρ_j) (z_Reᵀ Ψ_j I_Im - z_Imᵀ Ψ_j I_Re)`. -/
theorem partialJacU_cmaStateResidual_transpose_mulVec {t n : Type*} [Fintype t] [Fintype n]
    [DecidableEq t] {R₀ X₀ : Matrix n n ℝ} {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet)
    (Ψ : t → Matrix n n ℝ) (k : n) (x : (n ⊕ n ⊕ Fin 2) → ℝ) {ρ : t → ℝ}
    (hρ : ∀ j, ρ j ≠ 2) (w : (n ⊕ n ⊕ Fin 2) → ℝ) (j : t) :
    ((AdjointSensitivity.partialJacU (cmaStateResidual R₀ X₀ Rvac Rmet Ψ k) x ρ)ᵀ *ᵥ w) j =
      surfaceResistivityDeriv Rvac Rmet (ρ j) *
        (stateRe w ⬝ᵥ (Ψ j *ᵥ stateIm x) - stateIm w ⬝ᵥ (Ψ j *ᵥ stateRe x)) := by
  have hentry (r : n ⊕ n ⊕ Fin 2) :
      AdjointSensitivity.partialJacU (cmaStateResidual R₀ X₀ Rvac Rmet Ψ k) x ρ r j =
        match r with
        | Sum.inl i => surfaceResistivityDeriv Rvac Rmet (ρ j) * (Ψ j *ᵥ stateIm x) i
        | Sum.inr (Sum.inl i) => -surfaceResistivityDeriv Rvac Rmet (ρ j) * (Ψ j *ᵥ stateRe x) i
        | Sum.inr (Sum.inr _) => 0 := by
    rw [AdjointSensitivity.partialJacU_apply]
    have hdiff : DifferentiableAt ℝ
        (fun ρ' ↦ cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x ρ' r) ρ := by
      have hm (a b : n) : DifferentiableAt ℝ (fun ρ' ↦ materialMatrix Rvac Rmet Ψ ρ' a b) ρ := by
        have heq : (fun ρ' : t → ℝ ↦ materialMatrix Rvac Rmet Ψ ρ' a b) =
            fun ρ' ↦ ∑ s : t, surfaceResistivity Rvac Rmet (ρ' s) * Ψ s a b := by
          ext ρ'; simp [materialMatrix_apply]
        rw [heq]
        exact DifferentiableAt.fun_sum fun s _ ↦
          ((hasDerivAt_surfaceResistivity hvac hmet (hρ s)).differentiableAt.comp ρ
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) s).differentiableAt)).mul_const _
      rcases r with i | i | m
      · have heq : (fun ρ' ↦ cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x ρ' (Sum.inl i)) =
            fun ρ' ↦ (((X₀ - stateLam x • R₀) *ᵥ stateRe x) i -
              (stateDelta x • R₀ *ᵥ stateIm x) i) +
              ∑ a : n, materialMatrix Rvac Rmet Ψ ρ' i a * stateIm x a := by
          ext ρ'
          simp only [cmaStateResidual_inl, Pi.add_apply, sub_mulVec, Pi.sub_apply,
            smul_mulVec, Pi.smul_apply]
          have hm_mul : (materialMatrix Rvac Rmet Ψ ρ' *ᵥ stateIm x) i =
              ∑ a : n, materialMatrix Rvac Rmet Ψ ρ' i a * stateIm x a := rfl
          rw [hm_mul]; ring
        rw [heq]; exact (DifferentiableAt.fun_sum fun a _ ↦ (hm i a).mul_const _).const_add _
      · have heq : (fun ρ' ↦ cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x ρ' (Sum.inr (Sum.inl i))) =
            fun ρ' ↦ ((stateDelta x • R₀ *ᵥ stateRe x) i +
              ((X₀ - stateLam x • R₀) *ᵥ stateIm x) i) -
              ∑ a : n, materialMatrix Rvac Rmet Ψ ρ' i a * stateRe x a := by
          ext ρ'
          simp only [cmaStateResidual_inr_inl, Pi.add_apply, add_mulVec, neg_mulVec, Pi.neg_apply,
            smul_mulVec, Pi.smul_apply]
          have hm_mul : (materialMatrix Rvac Rmet Ψ ρ' *ᵥ stateRe x) i =
              ∑ a : n, materialMatrix Rvac Rmet Ψ ρ' i a * stateRe x a := rfl
          rw [hm_mul]; ring
        rw [heq]; exact (DifferentiableAt.fun_sum fun a _ ↦ (hm i a).mul_const _).const_sub _
      · fin_cases m <;> exact differentiableAt_const _
    refine fderiv_coord_eq_deriv_line hdiff j ?_
    have hupd (s : ℝ) : ρ + s • Pi.single j (1 : ℝ) = Function.update ρ j (ρ j + s) := by
      ext u; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Function.update_apply]; split_ifs with h <;> [subst h; skip] <;> ring
    have hentry_line (i a : n) :
        HasDerivAt (fun s ↦ materialMatrix Rvac Rmet Ψ (Function.update ρ j (ρ j + s)) i a)
          (surfaceResistivityDeriv Rvac Rmet (ρ j) * Ψ j i a) 0 := by
      have hshift : HasDerivAt (fun s : ℝ ↦ ρ j + s) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (ρ j)
      have hcoord : HasDerivAt (fun u ↦ materialMatrix Rvac Rmet Ψ (Function.update ρ j u) i a)
          (surfaceResistivityDeriv Rvac Rmet (ρ j) * Ψ j i a) (ρ j + 0) := by
        rw [add_zero]
        exact hasDerivAt_materialMatrix_coord_apply hvac hmet Ψ ρ (hρ j) i a
      exact (hcoord.comp 0 hshift).congr_deriv (mul_one _)
    rcases r with i | i | m
    · have hsum_im : HasDerivAt
          (fun s ↦ ∑ a : n, materialMatrix Rvac Rmet Ψ (Function.update ρ j (ρ j + s)) i a *
            stateIm x a)
          (∑ a : n, surfaceResistivityDeriv Rvac Rmet (ρ j) * Ψ j i a * stateIm x a) 0 :=
        HasDerivAt.fun_sum fun a _ ↦ (hentry_line i a).mul_const (stateIm x a)
      have hconst := hsum_im.const_add
        (((X₀ - stateLam x • R₀) *ᵥ stateRe x) i - (stateDelta x • R₀ *ᵥ stateIm x) i)
      refine (hconst.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp only [cmaStateResidual_inl, hupd s, Pi.add_apply, sub_mulVec, Pi.sub_apply,
          smul_mulVec, Pi.smul_apply]
        have hm_mul : (materialMatrix Rvac Rmet Ψ (Function.update ρ j (ρ j + s)) *ᵥ stateIm x) i =
            ∑ a : n, materialMatrix Rvac Rmet Ψ (Function.update ρ j (ρ j + s)) i a *
              stateIm x a := rfl
        rw [hm_mul]; ring
      · simp only [mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    · have hsum_re : HasDerivAt
          (fun s ↦ ∑ a : n, materialMatrix Rvac Rmet Ψ (Function.update ρ j (ρ j + s)) i a *
            stateRe x a)
          (∑ a : n, surfaceResistivityDeriv Rvac Rmet (ρ j) * Ψ j i a * stateRe x a) 0 :=
        HasDerivAt.fun_sum fun a _ ↦ (hentry_line i a).mul_const (stateRe x a)
      have hconst := hsum_re.const_sub
        ((stateDelta x • R₀ *ᵥ stateRe x) i + ((X₀ - stateLam x • R₀) *ᵥ stateIm x) i)
      refine (hconst.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp only [cmaStateResidual_inr_inl, hupd s, Pi.add_apply, add_mulVec, neg_mulVec,
          Pi.neg_apply, smul_mulVec, Pi.smul_apply]
        have hm_mul : (materialMatrix Rvac Rmet Ψ (Function.update ρ j (ρ j + s)) *ᵥ stateRe x) i =
            ∑ a : n, materialMatrix Rvac Rmet Ψ (Function.update ρ j (ρ j + s)) i a *
              stateRe x a := rfl
        rw [hm_mul]; ring
      · simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    · fin_cases m <;> exact (hasDerivAt_const 0 _).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, hentry, zero_mul, add_zero, Fin.isValue, stateRe_def,
    stateIm_def, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Equivalence between invertibility of `AdjointSensitivity.partialJacX` and invertibility of
`cmaAdjointMatrix`. -/
theorem isUnit_partialJacX_cmaStateResidual_iff {t n : Type*} [Fintype t] [Fintype n]
    [DecidableEq n] {R₀ X₀ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm)
    (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ) (hΨ : ∀ j, (Ψ j).IsSymm)
    (k : n) (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) :
    IsUnit (AdjointSensitivity.partialJacX (cmaStateResidual R₀ X₀ Rvac Rmet Ψ k) x ρ) ↔
      IsUnit (cmaAdjointMatrix R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ) k
        (stateRe x) (stateIm x) (stateLam x) (stateDelta x)) := by
  rw [← Matrix.isUnit_transpose, partialJacX_cmaStateResidual_transpose hR₀ hX₀ Rvac Rmet Ψ hΨ,
    Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, IsUnit.mul_iff]
  have hflip : IsUnit (flipSign4 n).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_flipSign4 n)
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hflip, h⟩⟩

/-- Equivalence between `AdjointSensitivity.IsFirstOrderAdjoint` for `cmaStateResidual` and the
`(2N + 2) × (2N + 2)` linear system `cmaAdjointMatrix ... *ᵥ w = cmaAdjointRHS ...`. -/
theorem isFirstOrderAdjoint_cmaStateResidual_iff {t n : Type*} [Fintype t] [Fintype n]
    [DecidableEq n] {R₀ X₀ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm)
    (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ) (hΨ : ∀ j, (Ψ j).IsSymm)
    (k : n) (f : ((n ⊕ n ⊕ Fin 2) → ℝ) → (t → ℝ) → ℝ)
    (x : (n ⊕ n ⊕ Fin 2) → ℝ) (ρ : t → ℝ) (w : (n ⊕ n ⊕ Fin 2) → ℝ) :
    AdjointSensitivity.IsFirstOrderAdjoint f (cmaStateResidual R₀ X₀ Rvac Rmet Ψ k) x ρ w ↔
      cmaAdjointMatrix R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ) k
        (stateRe x) (stateIm x) (stateLam x) (stateDelta x) *ᵥ w =
        cmaAdjointRHS
          (stateRe (AdjointSensitivity.partialGradX f x ρ))
          (stateIm (AdjointSensitivity.partialGradX f x ρ))
          (stateLam (AdjointSensitivity.partialGradX f x ρ))
          (stateDelta (AdjointSensitivity.partialGradX f x ρ)) := by
  rw [AdjointSensitivity.isFirstOrderAdjoint_iff,
    partialJacX_cmaStateResidual_transpose hR₀ hX₀ Rvac Rmet Ψ hΨ,
    ← Matrix.mulVec_mulVec, ← flipSign4_mulVec_neg]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc _ = (flipSign4 n * flipSign4 n) *ᵥ _ := by rw [flipSign4_mul_flipSign4, Matrix.one_mulVec]
      _ = flipSign4 n *ᵥ (flipSign4 n *ᵥ _) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = flipSign4 n *ᵥ (-AdjointSensitivity.partialGradX f x ρ) := by rw [h]
  · rw [h, Matrix.mulVec_mulVec, flipSign4_mul_flipSign4, Matrix.one_mulVec]

private lemma isOpen_box_lt_two {t : Type*} [Finite t] :
    IsOpen {ρ : t → ℝ | ∀ i, ρ i < 2} := by
  have heq : {ρ : t → ℝ | ∀ i, ρ i < 2} = Set.univ.pi fun _ ↦ Set.Iio 2 := by ext ρ; simp
  rw [heq]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Iio

/-- Smooth `C^∞` implicit CMA eigenbranch around any nonsingular lossy CMA mode
(`IsUnit (cmaAdjointMatrix ...)`, `ρ₀ i < 2`), constructed via
`AdjointSensitivity.ImplicitStateChart.ofRegularZero`. -/
noncomputable def cmaImplicitStateChart {t n : Type*} [Fintype t] [Fintype n] [DecidableEq n]
    {R₀ X₀ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm)
    {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet)
    (Ψ : t → Matrix n n ℝ) (hΨ : ∀ j, (Ψ j).IsSymm) (k : n)
    {x₀ : (n ⊕ n ⊕ Fin 2) → ℝ} {ρ₀ : t → ℝ}
    (hρ₀ : ∀ i, ρ₀ i < 2) (hx₀ : cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x₀ ρ₀ = 0)
    (hA : IsUnit (cmaAdjointMatrix R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ₀) k
      (stateRe x₀) (stateIm x₀) (stateLam x₀) (stateDelta x₀))) :
    AdjointSensitivity.ImplicitStateChart (cmaStateResidual R₀ X₀ Rvac Rmet Ψ k) ∞ :=
  AdjointSensitivity.ImplicitStateChart.ofRegularZero
    (isOpen_univ.prod isOpen_box_lt_two)
    ((contDiffOn_cmaStateResidual R₀ X₀ hvac hmet Ψ k).of_le le_top)
    (by simp) ⟨Set.mem_univ _, hρ₀⟩ hx₀
    ((isUnit_partialJacX_cmaStateResidual_iff hR₀ hX₀ Rvac Rmet Ψ hΨ k x₀ ρ₀).mpr hA)

/-- Existence of a local `C^∞` implicit CMA state chart and exact reduced coordinate gradient
`∂f(x(ρ), ρ)/∂ρ_j = ∂f/∂ρ_j + Rs'(ρ_j) (z_Reᵀ Ψ_j I_Im - z_Imᵀ Ψ_j I_Re)` around any nonsingular
lossy CMA mode. -/
theorem exists_cmaImplicitStateChart_and_coordGrad {t n : Type*} [Fintype t] [Fintype n]
    [DecidableEq t] [DecidableEq n] {R₀ X₀ : Matrix n n ℝ} (hR₀ : R₀.IsSymm) (hX₀ : X₀.IsSymm)
    {Rvac Rmet : ℝ} (hvac : 0 < Rvac) (hmet : 0 < Rmet)
    (Ψ : t → Matrix n n ℝ) (hΨ : ∀ j, (Ψ j).IsSymm) (k : n)
    (f : ((n ⊕ n ⊕ Fin 2) → ℝ) → (t → ℝ) → ℝ)
    {x₀ : (n ⊕ n ⊕ Fin 2) → ℝ} {ρ₀ : t → ℝ}
    (hρ₀ : ∀ i, ρ₀ i < 2) (hx₀ : cmaStateResidual R₀ X₀ Rvac Rmet Ψ k x₀ ρ₀ = 0)
    (hA : IsUnit (cmaAdjointMatrix R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ₀) k
      (stateRe x₀) (stateIm x₀) (stateLam x₀) (stateDelta x₀)))
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x₀, ρ₀)) :
    ∃ (chart : AdjointSensitivity.ImplicitStateChart (cmaStateResidual R₀ X₀ Rvac Rmet Ψ k) ∞)
      (w : (n ⊕ n ⊕ Fin 2) → ℝ),
      ρ₀ ∈ chart.domain ∧ chart.stateMap ρ₀ = x₀ ∧
      cmaAdjointMatrix R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ₀) k
        (stateRe x₀) (stateIm x₀) (stateLam x₀) (stateDelta x₀) *ᵥ w =
        cmaAdjointRHS
          (stateRe (AdjointSensitivity.partialGradX f x₀ ρ₀))
          (stateIm (AdjointSensitivity.partialGradX f x₀ ρ₀))
          (stateLam (AdjointSensitivity.partialGradX f x₀ ρ₀))
          (stateDelta (AdjointSensitivity.partialGradX f x₀ ρ₀)) ∧
      ∀ j, AdjointSensitivity.coordGrad (fun ρ' ↦ f (chart.stateMap ρ') ρ') ρ₀ j =
        AdjointSensitivity.partialGradU f x₀ ρ₀ j +
          surfaceResistivityDeriv Rvac Rmet (ρ₀ j) *
            (stateRe w ⬝ᵥ (Ψ j *ᵥ stateIm x₀) - stateIm w ⬝ᵥ (Ψ j *ᵥ stateRe x₀)) := by
  let Ω : Set (((n ⊕ n ⊕ Fin 2) → ℝ) × (t → ℝ)) := Set.univ ×ˢ {ρ : t → ℝ | ∀ i, ρ i < 2}
  have hΩ : IsOpen Ω := isOpen_univ.prod isOpen_box_lt_two
  have hcd : ContDiffOn ℝ ∞ (Function.uncurry (cmaStateResidual R₀ X₀ Rvac Rmet Ψ k)) Ω :=
    (contDiffOn_cmaStateResidual R₀ X₀ hvac hmet Ψ k).of_le le_top
  have hmem : (x₀, ρ₀) ∈ Ω := ⟨Set.mem_univ _, hρ₀⟩
  have hJ : IsUnit (AdjointSensitivity.partialJacX (cmaStateResidual R₀ X₀ Rvac Rmet Ψ k) x₀ ρ₀) :=
    (isUnit_partialJacX_cmaStateResidual_iff hR₀ hX₀ Rvac Rmet Ψ hΨ k x₀ ρ₀).mpr hA
  let chart := AdjointSensitivity.ImplicitStateChart.ofRegularZero hΩ hcd (by simp) hmem hx₀ hJ
  have hρ_dom : ρ₀ ∈ chart.domain :=
    AdjointSensitivity.ImplicitStateChart.mem_domain_ofRegularZero hΩ hcd (by simp) hmem hx₀ hJ
  have hmap_self : chart.stateMap ρ₀ = x₀ :=
    AdjointSensitivity.ImplicitStateChart.stateMap_ofRegularZero_self hΩ hcd (by simp) hmem hx₀ hJ
  let w := AdjointSensitivity.firstOrderAdjoint f (cmaStateResidual R₀ X₀ Rvac Rmet Ψ k) x₀ ρ₀
  have hAdj0 := AdjointSensitivity.isFirstOrderAdjoint_firstOrderAdjoint
    (c := f) (g := cmaStateResidual R₀ X₀ Rvac Rmet Ψ k) (x := x₀) (u := ρ₀) hJ
  have hAdj : AdjointSensitivity.IsFirstOrderAdjoint f
      (cmaStateResidual R₀ X₀ Rvac Rmet Ψ k) (chart.stateMap ρ₀) ρ₀ w := by rwa [hmap_self]
  have hgrad := AdjointSensitivity.coordGrad_reduced_of_isFirstOrderAdjoint
    (chart.eventually_eq_zero hρ_dom) (by rwa [hmap_self])
    ((hcd.contDiffAt (hΩ.mem_nhds (by rwa [hmap_self]))).differentiableAt (by simp))
    (chart.differentiableAt_stateMap hρ_dom (by simp)) hAdj
  refine ⟨chart, w, hρ_dom, hmap_self,
    (isFirstOrderAdjoint_cmaStateResidual_iff hR₀ hX₀ Rvac Rmet Ψ hΨ k f x₀ ρ₀ w).mp hAdj0,
    fun j ↦ ?_⟩
  rw [congrFun hgrad j, hmap_self, Pi.add_apply,
    partialJacU_cmaStateResidual_transpose_mulVec hvac hmet Ψ k x₀ (fun i ↦ (hρ₀ i).ne) w j]

end FirstOrderBridge

end Papers.arxiv_2502_03985

end
