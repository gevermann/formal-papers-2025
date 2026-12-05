module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shan Jin, Yuhan Huang, Shaojun Wu, Guanyu
   Zhou, Chang-Ling Zou, Luyan Sun, Xiaoting Wang, "Fixed-point quantum continuous search
   algorithm with optimal query complexity", arXiv:2502.15556, https://arxiv.org/abs/2502.15556,
   DOI: https://doi.org/10.1007/s11433-024-2629-1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Continuous Search Problem (CSP) States, Phase Inversions, and 2D Subspace Reduction

This module formalizes the Hilbert-space and $L^2(\mu; \mathbb{C})$ foundations of Section 2.1
(`sec_algorithm_design`, `main.tex:124-199`) of `arXiv:2502.15556` (*Fixed-point quantum continuous
search algorithm with optimal query complexity*).

## Main definitions

- `phaseInversion`: Selective phase-inversion operator
  $R_v(\alpha) = I - (1 - e^{i\alpha}) |v\rangle\langle v|$ on a complex Hilbert space
  (`main.tex:175-176`).
- `phaseInversionEquiv`: Unitary `LinearIsometryEquiv` realization of $R_v(\alpha)$ for unit `v`.
- `groverIter`, `groverSeq`: Grover iteration $G(\alpha, \beta) = R_\varphi(\alpha) R_t(\beta)$
  and $q$-step product $U^{(q)} = G(\alpha_q, \beta_q) \cdots G(\alpha_1, \beta_1)$
  (`main.tex:170-172`).
- `indicatorProj`: Orthogonal projection $P_Q : L^2(\mu; \mathbb{C}) \to L^2(\mu; \mathbb{C})$ onto
  a measurable target region $Q$.
- `phaseOracle`: Continuous-variable phase oracle $O_Q(\alpha) = I - (1 - e^{i\alpha}) P_Q$
  (`main.tex:510-516`).
- `uniformState`, `targetState`, `nonTargetState`, `targetOverlap`: Equal superposition
  $|\varphi_e\rangle$, target state $|t\rangle$, orthogonal complement state $|\bar t\rangle$, and
  overlap $\lambda = |\langle t | \varphi \rangle|^2$ (`main.tex:131-150`).
- `twoDimSubspace`, `phaseInversionInitialMatrix`, `phaseInversionTargetMatrix`: The 2D invariant
  subspace $\mathcal{T} = \mathrm{span}_{\mathbb{C}}\{|\bar t\rangle, |t\rangle\}$ and its explicit
  $2 \times 2$ matrix representations (`main.tex:151-198`, Eqs. (1)–(3)).

## Main results

- `initialState_decomp`: Eq. (1),
  $|\varphi\rangle = \sqrt{\bar\lambda}|\bar t\rangle + \sqrt{\lambda}|t\rangle$.
- `targetOverlap_eq_setIntegral`, `targetOverlap_uniformState`:
  $\lambda = \int_Q |\varphi(x)|^2 \, d\mu$ and $\lambda = \mu(Q) / \mu(A)$ for the equal
  superposition state.
- `matrix_phaseInversion_initialState`, `matrix_phaseInversion_targetState`: Eqs. (2) and (3),
  exact $2 \times 2$ matrix action of $R_\varphi(\alpha)$ and $R_t(\beta)$ on $\mathcal{T}$.
- `groverSeq_mem_twoDimSubspace`: Invariance of $\mathcal{T}$ under all intermediate iterations
  $U^{(l)} |\varphi\rangle$.
- `sum_norm_sq_indicatorProj_le`: For pairwise disjoint measurable regions $Q_1, \dots, Q_n$,
  $\sum_i \|P_{Q_i}\psi\|^2 \le \|\psi\|^2$.
-/

public section

namespace Papers.arxiv_2502_15556

open MeasureTheory Complex
open scoped InnerProductSpace ENNReal

section HilbertPhaseInversion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pythagorean identity $\|x + y\|^2 = \|x\|^2 + \|y\|^2$ for orthogonal vectors in a complex
inner product space. -/
theorem norm_add_sq_of_inner_eq_zero {x y : H} (hxy : ⟪x, y⟫_ℂ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hyx : ⟪y, x⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hxy, map_zero]
  have h : ⟪x + y, x + y⟫_ℂ = ⟪x, x⟫_ℂ + ⟪y, y⟫_ℂ := by
    rw [inner_add_left, inner_add_right, inner_add_right, hxy, hyx, add_zero, zero_add]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re] at hre
  exact hre

/-- The selective phase-inversion operator $R_v(\alpha) = I - (1 - e^{i\alpha}) |v\rangle\langle v|$
on a complex inner product space (`main.tex:175-176`). -/
noncomputable def phaseInversion (v : H) (α : ℝ) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H -
    (1 - Complex.exp (Complex.I * (α : ℂ))) • InnerProductSpace.rankOne ℂ v v

/-- Pointwise evaluation of `phaseInversion`. -/
theorem phaseInversion_apply (v : H) (α : ℝ) (x : H) :
    phaseInversion v α x = x - ((1 - Complex.exp (Complex.I * (α : ℂ))) * ⟪v, x⟫_ℂ) • v := by
  simp [phaseInversion, InnerProductSpace.rankOne_apply, smul_smul]

/-- Action of $R_v(\alpha)$ on the reference unit vector $v$: $R_v(\alpha) v = e^{i\alpha} v$. -/
theorem phaseInversion_self {v : H} (hv : ‖v‖ = 1) (α : ℝ) :
    phaseInversion v α v = Complex.exp (Complex.I * (α : ℂ)) • v := by
  have hvv : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  rw [phaseInversion_apply, hvv, mul_one, sub_smul, one_smul, sub_sub_cancel]

/-- Action of $R_v(\alpha)$ on any vector orthogonal to $v$. -/
theorem phaseInversion_of_inner_eq_zero {v x : H} (hvx : ⟪v, x⟫_ℂ = 0) (α : ℝ) :
    phaseInversion v α x = x := by
  simp [phaseInversion_apply, hvx]

/-- Composition identity $R_v(\alpha) \circ R_v(\beta) = R_v(\alpha + \beta)$ for unit `v`. -/
theorem phaseInversion_comp_phaseInversion {v : H} (hv : ‖v‖ = 1) (α β : ℝ) :
    (phaseInversion v α).comp (phaseInversion v β) = phaseInversion v (α + β) := by
  have hvv : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  ext x
  simp only [ContinuousLinearMap.comp_apply, phaseInversion_apply]
  rw [inner_sub_right, inner_smul_right, hvv, mul_one, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [sub_sub, ← add_smul]
  congr 2
  ring

/-- At angle $0$, $R_v(0) = I$. -/
theorem phaseInversion_zero (v : H) : phaseInversion v 0 = ContinuousLinearMap.id ℂ H := by
  ext x
  simp [phaseInversion_apply]

/-- For a unit vector `v`, $R_v(\alpha)$ preserves inner products. -/
theorem inner_phaseInversion {v : H} (hv : ‖v‖ = 1) (α : ℝ) (x y : H) :
    ⟪phaseInversion v α x, phaseInversion v α y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hvv : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  simp only [phaseInversion_apply, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, hvv, mul_one]
  have hconj : starRingEnd ℂ (Complex.exp (Complex.I * (α : ℂ))) =
      Complex.exp (-(Complex.I * (α : ℂ))) := by
    rw [← Complex.exp_conj]
    simp
  have hmul : Complex.exp (-(Complex.I * (α : ℂ))) * Complex.exp (Complex.I * (α : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hinner : ⟪x, v⟫_ℂ = starRingEnd ℂ ⟪v, x⟫_ℂ := (inner_conj_symm x v).symm
  rw [hinner]
  simp only [map_mul, map_sub, map_one, hconj]
  linear_combination (starRingEnd ℂ ⟪v, x⟫_ℂ * ⟪v, y⟫_ℂ) * hmul

/-- For a unit vector `v`, $R_v(\alpha)$ preserves norms. -/
theorem norm_phaseInversion {v : H} (hv : ‖v‖ = 1) (α : ℝ) (x : H) :
    ‖phaseInversion v α x‖ = ‖x‖ := by
  have hsq : ‖phaseInversion v α x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 := inner_phaseInversion hv α x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  nlinarith [norm_nonneg (phaseInversion v α x), norm_nonneg x]

/-- Unitary `LinearIsometryEquiv` realization of $R_v(\alpha)$ for a unit vector `v`. -/
noncomputable def phaseInversionEquiv {v : H} (hv : ‖v‖ = 1) (α : ℝ) : H ≃ₗᵢ[ℂ] H where
  toFun := phaseInversion v α
  invFun := phaseInversion v (-α)
  left_inv x := by
    have h := ContinuousLinearMap.ext_iff.mp (phaseInversion_comp_phaseInversion hv (-α) α) x
    simpa [neg_add_cancel, phaseInversion_zero] using h
  right_inv x := by
    have h := ContinuousLinearMap.ext_iff.mp (phaseInversion_comp_phaseInversion hv α (-α)) x
    simpa [add_neg_cancel, phaseInversion_zero] using h
  map_add' := (phaseInversion v α).map_add
  map_smul' := (phaseInversion v α).map_smul
  norm_map' := norm_phaseInversion hv α

/-- Evaluation of `phaseInversionEquiv` matches `phaseInversion`. -/
theorem phaseInversionEquiv_apply {v : H} (hv : ‖v‖ = 1) (α : ℝ) (x : H) :
    phaseInversionEquiv hv α x = phaseInversion v α x := by
  rfl

/-- Inverse of `phaseInversionEquiv` is `phaseInversionEquiv` with negated angle. -/
theorem phaseInversionEquiv_symm {v : H} (hv : ‖v‖ = 1) (α : ℝ) :
    (phaseInversionEquiv hv α).symm = phaseInversionEquiv hv (-α) := by
  ext x
  rfl

/-- Unitary conjugation identity $U R_s(\alpha) U^\dagger = R_{U s}(\alpha)$ (Fig. 1 and
Appendix A, `main.tex:119, 452`). -/
theorem phaseInversion_conj_unitary (U : H ≃ₗᵢ[ℂ] H) (s : H) (α : ℝ) (x : H) :
    U (phaseInversion s α (U.symm x)) = phaseInversion (U s) α x := by
  simp only [phaseInversion_apply, map_sub, map_smul, LinearIsometryEquiv.apply_symm_apply]
  have hinner : ⟪s, U.symm x⟫_ℂ = ⟪U s, x⟫_ℂ := by
    rw [← U.inner_map_map s (U.symm x), LinearIsometryEquiv.apply_symm_apply]
  rw [hinner]

/-- Single Grover iteration $G(\alpha, \beta) = R_\varphi(\alpha) R_t(\beta)$ (`main.tex:172`). -/
noncomputable def groverIter {φ t : H} (hφ : ‖φ‖ = 1) (ht : ‖t‖ = 1) (α β : ℝ) : H ≃ₗᵢ[ℂ] H :=
  (phaseInversionEquiv ht β).trans (phaseInversionEquiv hφ α)

/-- Evaluation of `groverIter`. -/
theorem groverIter_apply {φ t : H} (hφ : ‖φ‖ = 1) (ht : ‖t‖ = 1) (α β : ℝ) (x : H) :
    groverIter hφ ht α β x = phaseInversion φ α (phaseInversion t β x) := by
  rfl

/-- Sequence of $q$ Grover iterations
$U^{(q)} = G(\alpha_q, \beta_q) \cdots G(\alpha_1, \beta_1)$ (`main.tex:170`), where
`α k` and `β k` correspond to the paper's 1-indexed $(\alpha_{k+1}, \beta_{k+1})$. -/
noncomputable def groverSeq {φ t : H} (hφ : ‖φ‖ = 1) (ht : ‖t‖ = 1)
    (α β : ℕ → ℝ) : ℕ → H ≃ₗᵢ[ℂ] H
  | 0 => LinearIsometryEquiv.refl ℂ H
  | q + 1 => (groverSeq hφ ht α β q).trans (groverIter hφ ht (α q) (β q))

/-- Base step of `groverSeq`. -/
@[simp]
theorem groverSeq_zero {φ t : H} (hφ : ‖φ‖ = 1) (ht : ‖t‖ = 1) (α β : ℕ → ℝ) :
    groverSeq hφ ht α β 0 = LinearIsometryEquiv.refl ℂ H := by
  rfl

/-- Inductive step of `groverSeq`:
$U^{(q+1)} x = G(\alpha_q, \beta_q) (U^{(q)} x)$. -/
theorem groverSeq_succ_apply {φ t : H} (hφ : ‖φ‖ = 1) (ht : ‖t‖ = 1)
    (α β : ℕ → ℝ) (q : ℕ) (x : H) :
    groverSeq hφ ht α β (q + 1) x = groverIter hφ ht (α q) (β q) (groverSeq hφ ht α β q x) := by
  rfl

/-- The two-dimensional subspace
$\mathcal{T} = \mathrm{span}_{\mathbb{C}}\{|\bar t\rangle, |t\rangle\}$ (`main.tex:150`). -/
def twoDimSubspace (tbar t : H) : Submodule ℂ H :=
  Submodule.span ℂ ({tbar, t} : Set H)

/-- Explicit $2 \times 2$ matrix of $R_\varphi(\alpha)$ on $\mathcal{T}$ in the basis
$(|\bar t\rangle, |t\rangle)$ (`main.tex:182-187`, Eq. (2)). -/
noncomputable def phaseInversionInitialMatrix (lam : ℝ) (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℂ := 1 - Complex.exp (Complex.I * (α : ℂ))
  let b : ℂ := ((Real.sqrt (1 - lam) : ℝ) : ℂ)
  let a : ℂ := ((Real.sqrt lam : ℝ) : ℂ)
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 - c * (b * b)
    | 0, 1 => -(c * (b * a))
    | 1, 0 => -(c * (a * b))
    | 1, 1 => 1 - c * (a * a)

/-- Entry formulas for `phaseInversionInitialMatrix`. -/
theorem phaseInversionInitialMatrix_entries (lam α : ℝ) :
    let c : ℂ := 1 - Complex.exp (Complex.I * (α : ℂ))
    let b : ℂ := ((Real.sqrt (1 - lam) : ℝ) : ℂ)
    let a : ℂ := ((Real.sqrt lam : ℝ) : ℂ)
    phaseInversionInitialMatrix lam α 0 0 = 1 - c * (b * b) ∧
    phaseInversionInitialMatrix lam α 0 1 = -(c * (b * a)) ∧
    phaseInversionInitialMatrix lam α 1 0 = -(c * (a * b)) ∧
    phaseInversionInitialMatrix lam α 1 1 = 1 - c * (a * a) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit $2 \times 2$ matrix of $R_t(\beta)$ on $\mathcal{T}$ in the basis
$(|\bar t\rangle, |t\rangle)$ (`main.tex:190-195`, Eq. (3)). -/
noncomputable def phaseInversionTargetMatrix (β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => Complex.exp (Complex.I * (β : ℂ))

/-- Entry formulas for `phaseInversionTargetMatrix`. -/
theorem phaseInversionTargetMatrix_entries (β : ℝ) :
    phaseInversionTargetMatrix β 0 0 = 1 ∧
    phaseInversionTargetMatrix β 0 1 = 0 ∧
    phaseInversionTargetMatrix β 1 0 = 0 ∧
    phaseInversionTargetMatrix β 1 1 = Complex.exp (Complex.I * (β : ℂ)) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Linear combination in $\mathcal{T}$ from coordinate vector `v : Fin 2 → ℂ`. -/
def fromTwoDimCoords (tbar t : H) (v : Fin 2 → ℂ) : H :=
  v 0 • tbar + v 1 • t

/-- Expansion of `fromTwoDimCoords` as a linear combination of `tbar` and `t`. -/
theorem fromTwoDimCoords_eq (tbar t : H) (v : Fin 2 → ℂ) :
    fromTwoDimCoords tbar t v = v 0 • tbar + v 1 • t := by
  rfl

/-- Every vector `fromTwoDimCoords tbar t v` lies in $\mathcal{T}$. -/
theorem fromTwoDimCoords_mem (tbar t : H) (v : Fin 2 → ℂ) :
    fromTwoDimCoords tbar t v ∈ twoDimSubspace tbar t := by
  refine Submodule.add_mem _ ?_ ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- Coordinate extraction for an orthonormal pair $(|\bar t\rangle, |t\rangle)$. -/
theorem inner_tbar_fromTwoDimCoords {tbar t : H} (htbar : ‖tbar‖ = 1) (horth : ⟪tbar, t⟫_ℂ = 0)
    (v : Fin 2 → ℂ) :
    ⟪tbar, fromTwoDimCoords tbar t v⟫_ℂ = v 0 := by
  simp [fromTwoDimCoords, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, htbar,
    horth]

/-- Target coordinate extraction for an orthonormal pair $(|\bar t\rangle, |t\rangle)$. -/
theorem inner_t_fromTwoDimCoords {tbar t : H} (ht : ‖t‖ = 1) (horth : ⟪tbar, t⟫_ℂ = 0)
    (v : Fin 2 → ℂ) :
    ⟪t, fromTwoDimCoords tbar t v⟫_ℂ = v 1 := by
  have horth' : ⟪t, tbar⟫_ℂ = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  simp [fromTwoDimCoords, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ht,
    horth']

/-- Eq. (2) (`main.tex:182-187`): action of $R_\varphi(\alpha)$ on $\mathcal{T}$ coincides with
`phaseInversionInitialMatrix lam α`. -/
theorem matrix_phaseInversion_initialState {tbar t φ : H}
    (htbar : ‖tbar‖ = 1) (ht : ‖t‖ = 1) (horth : ⟪tbar, t⟫_ℂ = 0)
    {lam : ℝ} (hφ : φ = ((Real.sqrt (1 - lam) : ℝ) : ℂ) • tbar + ((Real.sqrt lam : ℝ) : ℂ) • t)
    (α : ℝ) (v : Fin 2 → ℂ) :
    phaseInversion φ α (fromTwoDimCoords tbar t v) =
      fromTwoDimCoords tbar t ((phaseInversionInitialMatrix lam α).mulVec v) := by
  have hinner : ⟪φ, fromTwoDimCoords tbar t v⟫_ℂ =
      ((Real.sqrt (1 - lam) : ℝ) : ℂ) * v 0 + ((Real.sqrt lam : ℝ) : ℂ) * v 1 := by
    rw [hφ, inner_add_left, inner_smul_left, inner_smul_left,
      inner_tbar_fromTwoDimCoords htbar horth, inner_t_fromTwoDimCoords ht horth]
    simp
  rw [phaseInversion_apply, hinner, hφ]
  simp only [fromTwoDimCoords, phaseInversionInitialMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, smul_add, smul_smul]
  rw [sub_eq_add_neg, neg_add, add_add_add_comm, ← neg_smul, ← neg_smul, ← add_smul, ← add_smul]
  congr 1 <;> (congr 1; ring)

/-- Eq. (3) (`main.tex:190-195`): action of $R_t(\beta)$ on $\mathcal{T}$ coincides with
`phaseInversionTargetMatrix β`. -/
theorem matrix_phaseInversion_targetState {tbar t : H}
    (ht : ‖t‖ = 1) (horth : ⟪tbar, t⟫_ℂ = 0) (β : ℝ) (v : Fin 2 → ℂ) :
    phaseInversion t β (fromTwoDimCoords tbar t v) =
      fromTwoDimCoords tbar t ((phaseInversionTargetMatrix β).mulVec v) := by
  rw [phaseInversion_apply, inner_t_fromTwoDimCoords ht horth]
  simp only [fromTwoDimCoords, phaseInversionTargetMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, one_mul, zero_mul, add_zero, zero_add]
  rw [add_sub_assoc, ← sub_smul]
  congr 2
  ring

/-- Matrix product of $q$ Grover iterations on $\mathcal{T}$. -/
noncomputable def groverMatrixSeq (lam : ℝ) (α β : ℕ → ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | q + 1 =>
    phaseInversionInitialMatrix lam (α q) * phaseInversionTargetMatrix (β q) *
      groverMatrixSeq lam α β q

/-- Base step of `groverMatrixSeq`. -/
@[simp]
theorem groverMatrixSeq_zero (lam : ℝ) (α β : ℕ → ℝ) :
    groverMatrixSeq lam α β 0 = 1 := by
  rfl

/-- Inductive step of `groverMatrixSeq`. -/
theorem groverMatrixSeq_succ (lam : ℝ) (α β : ℕ → ℝ) (q : ℕ) :
    groverMatrixSeq lam α β (q + 1) =
      phaseInversionInitialMatrix lam (α q) * phaseInversionTargetMatrix (β q) *
        groverMatrixSeq lam α β q := by
  rfl

/-- The $q$-step Grover sequence $U^{(q)}$ on $\mathcal{T}$ is represented exactly by
`groverMatrixSeq lam α β q`. -/
theorem groverSeq_fromTwoDimCoords {tbar t φ : H}
    (htbar : ‖tbar‖ = 1) (ht : ‖t‖ = 1) (hφ_norm : ‖φ‖ = 1) (horth : ⟪tbar, t⟫_ℂ = 0)
    {lam : ℝ} (hφ : φ = ((Real.sqrt (1 - lam) : ℝ) : ℂ) • tbar + ((Real.sqrt lam : ℝ) : ℂ) • t)
    (α β : ℕ → ℝ) (q : ℕ) (v : Fin 2 → ℂ) :
    groverSeq hφ_norm ht α β q (fromTwoDimCoords tbar t v) =
      fromTwoDimCoords tbar t ((groverMatrixSeq lam α β q).mulVec v) := by
  induction q with
  | zero =>
    simp [groverSeq_zero, groverMatrixSeq_zero]
  | succ q ih =>
    rw [groverSeq_succ_apply, ih, groverIter_apply,
      matrix_phaseInversion_targetState ht horth,
      matrix_phaseInversion_initialState htbar ht horth hφ,
      groverMatrixSeq_succ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- All intermediate states $|\varphi^{(l)}\rangle = U^{(l)} |\varphi\rangle$ remain in the 2D
subspace $\mathcal{T}$ (`main.tex:198`). -/
theorem groverSeq_mem_twoDimSubspace {tbar t φ : H}
    (htbar : ‖tbar‖ = 1) (ht : ‖t‖ = 1) (hφ_norm : ‖φ‖ = 1) (horth : ⟪tbar, t⟫_ℂ = 0)
    {lam : ℝ} (hφ : φ = ((Real.sqrt (1 - lam) : ℝ) : ℂ) • tbar + ((Real.sqrt lam : ℝ) : ℂ) • t)
    (α β : ℕ → ℝ) (l : ℕ) :
    groverSeq hφ_norm ht α β l φ ∈ twoDimSubspace tbar t := by
  let v₀ : Fin 2 → ℂ := ![((Real.sqrt (1 - lam) : ℝ) : ℂ), ((Real.sqrt lam : ℝ) : ℂ)]
  have hv₀ : φ = fromTwoDimCoords tbar t v₀ := by
    simpa [fromTwoDimCoords, v₀] using hφ
  have heq : groverSeq hφ_norm ht α β l φ =
      fromTwoDimCoords tbar t ((groverMatrixSeq lam α β l).mulVec v₀) := by
    conv_lhs => arg 2; rw [hv₀]
    exact groverSeq_fromTwoDimCoords htbar ht hφ_norm horth hφ α β l v₀
  rw [heq]
  exact fromTwoDimCoords_mem tbar t _

end HilbertPhaseInversion

section L2SpaceCSP

variable {X : Type*} [MeasurableSpace X]

/-- Orthogonal projection $P_Q : L^2(X, \mu; \mathbb{C}) \to L^2(X, \mu; \mathbb{C})$ restricting
a wavefunction to a measurable region $Q \subseteq X$. -/
noncomputable def indicatorProj (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦
        ((Lp.memLp ψ).indicator hQ.nullMeasurableSet).toLp (Q.indicator ψ)
      map_add' := fun ψ₁ ψ₂ ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (ψ₁ + ψ₂)).indicator hQ.nullMeasurableSet),
          MemLp.coeFn_toLp ((Lp.memLp ψ₁).indicator hQ.nullMeasurableSet),
          MemLp.coeFn_toLp ((Lp.memLp ψ₂).indicator hQ.nullMeasurableSet),
          Lp.coeFn_add ψ₁ ψ₂,
          Lp.coeFn_add (((Lp.memLp ψ₁).indicator hQ.nullMeasurableSet).toLp (Q.indicator ψ₁))
            (((Lp.memLp ψ₂).indicator hQ.nullMeasurableSet).toLp (Q.indicator ψ₂))]
          with x h12 h1 h2 hadd1 hadd2
        rw [h12, hadd2, Pi.add_apply, h1, h2]
        by_cases hx : x ∈ Q
        · simp only [Set.indicator_of_mem hx]
          exact hadd1
        · simp [Set.indicator_of_notMem hx]
      map_smul' := fun c ψ ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • ψ)).indicator hQ.nullMeasurableSet),
          MemLp.coeFn_toLp ((Lp.memLp ψ).indicator hQ.nullMeasurableSet),
          Lp.coeFn_smul c ψ,
          Lp.coeFn_smul c (((Lp.memLp ψ).indicator hQ.nullMeasurableSet).toLp (Q.indicator ψ))]
          with x hcs hs hsmul1 hsmul2
        rw [hcs, RingHom.id_apply, hsmul2, Pi.smul_apply, hs]
        by_cases hx : x ∈ Q
        · simp only [Set.indicator_of_mem hx]
          exact hsmul1
        · simp [Set.indicator_of_notMem hx] }
    1
    (fun ψ ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top ψ) ?_
      calc
        eLpNorm (((Lp.memLp ψ).indicator hQ.nullMeasurableSet).toLp (Q.indicator ψ)) 2 μ
            = eLpNorm (Q.indicator ψ) 2 μ :=
          eLpNorm_congr_ae (MemLp.coeFn_toLp ((Lp.memLp ψ).indicator hQ.nullMeasurableSet))
        _ ≤ eLpNorm ψ 2 μ := eLpNorm_indicator_le (f := (ψ : X → ℂ)) hQ.nullMeasurableSet)

/-- Almost-everywhere formula for `indicatorProj`. -/
theorem indicatorProj_coeFn (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q) (ψ : Lp ℂ 2 μ) :
    (indicatorProj μ Q hQ ψ : X → ℂ) =ᵐ[μ] Q.indicator ψ :=
  MemLp.coeFn_toLp ((Lp.memLp ψ).indicator hQ.nullMeasurableSet)

/-- Idempotence of `indicatorProj`: $P_Q^2 = P_Q$. -/
theorem indicatorProj_idem (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q) (ψ : Lp ℂ 2 μ) :
    indicatorProj μ Q hQ (indicatorProj μ Q hQ ψ) = indicatorProj μ Q hQ ψ := by
  apply Lp.ext
  filter_upwards [indicatorProj_coeFn μ Q hQ (indicatorProj μ Q hQ ψ),
    indicatorProj_coeFn μ Q hQ ψ] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ Q
  · simp [Set.indicator_of_mem hx, h2]
  · simp [Set.indicator_of_notMem hx, h2]

/-- Self-adjointness of `indicatorProj`:
$\langle P_Q \psi, \phi \rangle = \langle \psi, P_Q \phi \rangle$. -/
theorem inner_indicatorProj_left (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q)
    (ψ φ : Lp ℂ 2 μ) :
    ⟪indicatorProj μ Q hQ ψ, φ⟫_ℂ = ⟪ψ, indicatorProj μ Q hQ φ⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [indicatorProj_coeFn μ Q hQ ψ, indicatorProj_coeFn μ Q hQ φ] with x hψ hφ
  rw [hψ, hφ]
  by_cases hx : x ∈ Q
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/-- Set-integral representation of $\langle \psi, P_Q \phi \rangle$. -/
theorem inner_indicatorProj_right_eq_setIntegral (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q)
    (ψ φ : Lp ℂ 2 μ) :
    ⟪ψ, indicatorProj μ Q hQ φ⟫_ℂ = ∫ x in Q, ⟪ψ x, φ x⟫_ℂ ∂μ := by
  rw [L2.inner_def, ← integral_indicator hQ]
  refine integral_congr_ae ?_
  filter_upwards [indicatorProj_coeFn μ Q hQ φ] with x hφ
  rw [hφ]
  by_cases hx : x ∈ Q
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/-- Squared $L^2$ norm of $P_Q \psi$ equals the set integral $\int_Q |\psi(x)|^2 \, d\mu$. -/
theorem norm_sq_indicatorProj_eq_setIntegral (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q)
    (ψ : Lp ℂ 2 μ) :
    ‖indicatorProj μ Q hQ ψ‖ ^ 2 = ∫ x in Q, ‖ψ x‖ ^ 2 ∂μ := by
  have h1 : ⟪indicatorProj μ Q hQ ψ, indicatorProj μ Q hQ ψ⟫_ℂ =
      ∫ x in Q, ⟪ψ x, ψ x⟫_ℂ ∂μ := by
    rw [inner_indicatorProj_left, indicatorProj_idem, inner_indicatorProj_right_eq_setIntegral]
  rw [inner_self_eq_norm_sq_to_K] at h1
  have hre := congrArg Complex.re h1
  have hlhs : (RCLike.ofReal (K := ℂ) ‖indicatorProj μ Q hQ ψ‖ ^ 2).re =
      ‖indicatorProj μ Q hQ ψ‖ ^ 2 := by
    simp [← Complex.ofReal_pow]
  rw [hlhs] at hre
  rw [hre]
  have hint : Integrable (fun x ↦ ⟪ψ x, ψ x⟫_ℂ) (μ.restrict Q) :=
    (L2.integrable_inner ψ ψ).integrableOn
  change RCLike.re (∫ x in Q, ⟪ψ x, ψ x⟫_ℂ ∂μ) = _
  rw [← integral_re hint]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

/-- Orthogonality of projections onto disjoint measurable regions. -/
theorem inner_indicatorProj_of_disjoint (μ : Measure X) {Q₁ Q₂ : Set X} (hQ₁ : MeasurableSet Q₁)
    (hQ₂ : MeasurableSet Q₂) (hd : Disjoint Q₁ Q₂) (ψ φ : Lp ℂ 2 μ) :
    ⟪indicatorProj μ Q₁ hQ₁ ψ, indicatorProj μ Q₂ hQ₂ φ⟫_ℂ = 0 := by
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪indicatorProj μ Q₁ hQ₁ ψ x, indicatorProj μ Q₂ hQ₂ φ x⟫_ℂ) =ᵐ[μ]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [indicatorProj_coeFn μ Q₁ hQ₁ ψ, indicatorProj_coeFn μ Q₂ hQ₂ φ] with x h1 h2
    rw [h1, h2]
    by_cases hx : x ∈ Q₁
    · have hx2 : x ∉ Q₂ := Set.disjoint_left.mp hd hx
      simp [Set.indicator_of_mem hx, Set.indicator_of_notMem hx2]
    · simp [Set.indicator_of_notMem hx]
  rw [integral_congr_ae hae, integral_zero]

/-- Decomposition $P_Q \psi + P_{Q^c} \psi = \psi$. -/
theorem indicatorProj_add_compl (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q)
    (ψ : Lp ℂ 2 μ) :
    indicatorProj μ Q hQ ψ + indicatorProj μ Qᶜ hQ.compl ψ = ψ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (indicatorProj μ Q hQ ψ) (indicatorProj μ Qᶜ hQ.compl ψ),
    indicatorProj_coeFn μ Q hQ ψ, indicatorProj_coeFn μ Qᶜ hQ.compl ψ] with x hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2]
  by_cases hx : x ∈ Q
  · simp [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
  · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx)]

/-- Pythagorean identity $\|P_Q \psi\|^2 + \|P_{Q^c} \psi\|^2 = \|\psi\|^2$. -/
theorem norm_sq_indicatorProj_add_compl (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q)
    (ψ : Lp ℂ 2 μ) :
    ‖indicatorProj μ Q hQ ψ‖ ^ 2 + ‖indicatorProj μ Qᶜ hQ.compl ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have horth : ⟪indicatorProj μ Q hQ ψ, indicatorProj μ Qᶜ hQ.compl ψ⟫_ℂ = 0 :=
    inner_indicatorProj_of_disjoint μ hQ hQ.compl disjoint_compl_right ψ ψ
  have h := norm_add_sq_of_inner_eq_zero horth
  rw [indicatorProj_add_compl] at h
  linarith

/-- Projection onto a finite disjoint union equals the sum of projections. -/
theorem indicatorProj_biUnion (μ : Measure X) {ι : Type*} (s : Finset ι) {Q : ι → Set X}
    (hQ : ∀ i, MeasurableSet (Q i))
    (hd : Set.Pairwise (s : Set ι) (fun i j ↦ Disjoint (Q i) (Q j))) (ψ : Lp ℂ 2 μ) :
    indicatorProj μ (⋃ i ∈ s, Q i) (Finset.measurableSet_biUnion s fun i _ ↦ hQ i) ψ =
      ∑ i ∈ s, indicatorProj μ (Q i) (hQ i) ψ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    apply Lp.ext
    filter_upwards [indicatorProj_coeFn μ (⋃ i ∈ (∅ : Finset ι), Q i)
      (Finset.measurableSet_biUnion ∅ fun i _ ↦ hQ i) ψ, Lp.coeFn_zero ℂ 2 μ] with x h1 h0
    rw [h1, h0]
    simp
  | insert a s ha ih =>
    have hds : Set.Pairwise (s : Set ι) (fun i j ↦ Disjoint (Q i) (Q j)) :=
      hd.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hdisj : Disjoint (Q a) (⋃ i ∈ s, Q i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (ne_of_mem_of_not_mem hi ha).symm
    have hstep : indicatorProj μ (⋃ i ∈ insert a s, Q i)
        (Finset.measurableSet_biUnion (insert a s) fun i _ ↦ hQ i) ψ =
        indicatorProj μ (Q a) (hQ a) ψ +
          indicatorProj μ (⋃ i ∈ s, Q i) (Finset.measurableSet_biUnion s fun i _ ↦ hQ i) ψ := by
      apply Lp.ext
      filter_upwards [indicatorProj_coeFn μ _ _ ψ,
        Lp.coeFn_add (indicatorProj μ (Q a) (hQ a) ψ)
          (indicatorProj μ (⋃ i ∈ s, Q i) (Finset.measurableSet_biUnion s fun i _ ↦ hQ i) ψ),
        indicatorProj_coeFn μ (Q a) (hQ a) ψ,
        indicatorProj_coeFn μ (⋃ i ∈ s, Q i) (Finset.measurableSet_biUnion s fun i _ ↦ hQ i) ψ]
        with x hU hadd h1 h2
      rw [hU, hadd, Pi.add_apply, h1, h2]
      have hset : (⋃ i ∈ insert a s, Q i) = Q a ∪ ⋃ i ∈ s, Q i := by
        ext y; simp
      rw [hset]
      by_cases hxa : x ∈ Q a
      · have hxs : x ∉ ⋃ i ∈ s, Q i := Set.disjoint_left.mp hdisj hxa
        simp [Set.indicator_of_mem hxa, Set.indicator_of_notMem hxs,
          Set.indicator_of_mem (Set.mem_union_left _ hxa)]
      · by_cases hxs : x ∈ ⋃ i ∈ s, Q i
        · simp [Set.indicator_of_notMem hxa, Set.indicator_of_mem hxs,
            Set.indicator_of_mem (Set.mem_union_right _ hxs)]
        · have hxU : x ∉ Q a ∪ ⋃ i ∈ s, Q i := by simp [hxa, hxs]
          simp [Set.indicator_of_notMem hxa, Set.indicator_of_notMem hxs,
            Set.indicator_of_notMem hxU]
    rw [hstep, ih hds, Finset.sum_insert ha]

/-- For pairwise disjoint measurable subsets $Q_1, \dots, Q_n$,
$\sum_{i} \|P_{Q_i} \psi\|^2 \le \|\psi\|^2$. -/
theorem sum_norm_sq_indicatorProj_le (μ : Measure X) {ι : Type*} [Fintype ι] {Q : ι → Set X}
    (hQ : ∀ i, MeasurableSet (Q i))
    (hd : Pairwise (fun i j ↦ Disjoint (Q i) (Q j))) (ψ : Lp ℂ 2 μ) :
    ∑ i, ‖indicatorProj μ (Q i) (hQ i) ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  have hsum : ‖∑ i : ι, indicatorProj μ (Q i) (hQ i) ψ‖ ^ 2 =
      ∑ i : ι, ‖indicatorProj μ (Q i) (hQ i) ψ‖ ^ 2 := by
    have hre : ⟪∑ i : ι, indicatorProj μ (Q i) (hQ i) ψ,
          ∑ j : ι, indicatorProj μ (Q j) (hQ j) ψ⟫_ℂ =
        ∑ i : ι, ⟪indicatorProj μ (Q i) (hQ i) ψ, indicatorProj μ (Q i) (hQ i) ψ⟫_ℂ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · intro j _ hji
        exact inner_indicatorProj_of_disjoint μ (hQ i) (hQ j) (hd hji.symm) ψ ψ
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp_rw [inner_self_eq_norm_sq_to_K] at hre
    have hre' := congrArg Complex.re hre
    simp only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re] at hre'
    exact hre'
  rw [← hsum]
  have hU : ∑ i : ι, indicatorProj μ (Q i) (hQ i) ψ =
      indicatorProj μ (⋃ i ∈ (Finset.univ : Finset ι), Q i)
        (Finset.measurableSet_biUnion Finset.univ (fun i _ ↦ hQ i)) ψ := by
    symm
    exact indicatorProj_biUnion μ Finset.univ hQ (fun i _ j _ hij ↦ hd hij) ψ
  rw [hU]
  have h2 := norm_sq_indicatorProj_add_compl μ (⋃ i ∈ (Finset.univ : Finset ι), Q i)
    (Finset.measurableSet_biUnion Finset.univ (fun i _ ↦ hQ i)) ψ
  linarith [sq_nonneg ‖indicatorProj μ (⋃ i ∈ (Finset.univ : Finset ι), Q i)ᶜ
    (Finset.measurableSet_biUnion Finset.univ (fun i _ ↦ hQ i)).compl ψ‖]

/-- Continuous-variable phase oracle $O_Q(\alpha) = I - (1 - e^{i\alpha}) P_Q$ (`main.tex:510-516`),
flipping the phase by $e^{i\alpha}$ on $Q$ and acting trivially off $Q$. -/
noncomputable def phaseOracleCLM (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q) (α : ℝ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) -
    (1 - Complex.exp (Complex.I * (α : ℂ))) • indicatorProj μ Q hQ

/-- Pointwise evaluation of `phaseOracleCLM`. -/
theorem phaseOracleCLM_apply (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q) (α : ℝ)
    (ψ : Lp ℂ 2 μ) :
    phaseOracleCLM μ Q hQ α ψ =
      ψ - (1 - Complex.exp (Complex.I * (α : ℂ))) • indicatorProj μ Q hQ ψ := by
  rfl

/-- Almost-everywhere piecewise formula for $O_Q(\alpha)$ (`main.tex:511-515`). -/
theorem phaseOracleCLM_coeFn (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q) (α : ℝ)
    (ψ : Lp ℂ 2 μ) :
    (phaseOracleCLM μ Q hQ α ψ : X → ℂ) =ᵐ[μ]
      fun x ↦ Q.indicator (fun y ↦ Complex.exp (Complex.I * (α : ℂ)) * ψ y) x +
        Qᶜ.indicator (fun y ↦ ψ y) x := by
  filter_upwards [Lp.coeFn_sub ψ
      ((1 - Complex.exp (Complex.I * (α : ℂ))) • indicatorProj μ Q hQ ψ),
    Lp.coeFn_smul (1 - Complex.exp (Complex.I * (α : ℂ))) (indicatorProj μ Q hQ ψ),
    indicatorProj_coeFn μ Q hQ ψ] with x hsub hsmul hproj
  rw [phaseOracleCLM_apply, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hproj]
  by_cases hx : x ∈ Q
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx),
      add_zero, smul_eq_mul]
    ring
  · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx)]

/-- Composition law $O_Q(\alpha) \circ O_Q(\beta) = O_Q(\alpha + \beta)$. -/
theorem phaseOracleCLM_comp (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q) (α β : ℝ) :
    (phaseOracleCLM μ Q hQ α).comp (phaseOracleCLM μ Q hQ β) = phaseOracleCLM μ Q hQ (α + β) := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, phaseOracleCLM_apply, map_sub, map_smul,
    indicatorProj_idem, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [sub_sub, smul_sub, smul_smul, ← sub_smul, ← add_smul]
  congr 2
  ring

/-- At angle $0$, $O_Q(0) = I$. -/
theorem phaseOracleCLM_zero (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q) :
    phaseOracleCLM μ Q hQ 0 = ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  simp [phaseOracleCLM_apply]

/-- Norm preservation of $O_Q(\alpha)$. -/
theorem norm_phaseOracleCLM (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q) (α : ℝ)
    (ψ : Lp ℂ 2 μ) :
    ‖phaseOracleCLM μ Q hQ α ψ‖ = ‖ψ‖ := by
  have hdecomp : phaseOracleCLM μ Q hQ α ψ =
      Complex.exp (Complex.I * (α : ℂ)) • indicatorProj μ Q hQ ψ +
        indicatorProj μ Qᶜ hQ.compl ψ := by
    rw [phaseOracleCLM_apply]
    have hsplit := (indicatorProj_add_compl μ Q hQ ψ).symm
    calc
      ψ - (1 - Complex.exp (Complex.I * (α : ℂ))) • indicatorProj μ Q hQ ψ
          = (indicatorProj μ Q hQ ψ + indicatorProj μ Qᶜ hQ.compl ψ) -
              (1 - Complex.exp (Complex.I * (α : ℂ))) • indicatorProj μ Q hQ ψ := by
        rw [← hsplit]
      _ = (indicatorProj μ Q hQ ψ -
            (1 - Complex.exp (Complex.I * (α : ℂ))) • indicatorProj μ Q hQ ψ) +
            indicatorProj μ Qᶜ hQ.compl ψ := by
        abel
      _ = Complex.exp (Complex.I * (α : ℂ)) • indicatorProj μ Q hQ ψ +
            indicatorProj μ Qᶜ hQ.compl ψ := by
        congr 1
        rw [sub_smul, one_smul, sub_sub_cancel]
  have horth : ⟪Complex.exp (Complex.I * (α : ℂ)) • indicatorProj μ Q hQ ψ,
      indicatorProj μ Qᶜ hQ.compl ψ⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_indicatorProj_of_disjoint μ hQ hQ.compl disjoint_compl_right,
      mul_zero]
  have hsq : ‖phaseOracleCLM μ Q hQ α ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_of_inner_eq_zero horth, norm_smul]
    have hexp : ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := by
      simp
    rw [hexp, one_mul, norm_sq_indicatorProj_add_compl]
  nlinarith [norm_nonneg (phaseOracleCLM μ Q hQ α ψ), norm_nonneg ψ]

/-- Unitary `LinearIsometryEquiv` realization of the CV phase oracle $O_Q(\alpha)$. -/
noncomputable def phaseOracle (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q) (α : ℝ) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun := phaseOracleCLM μ Q hQ α
  invFun := phaseOracleCLM μ Q hQ (-α)
  left_inv ψ := by
    have h := ContinuousLinearMap.ext_iff.mp (phaseOracleCLM_comp μ Q hQ (-α) α) ψ
    simpa [neg_add_cancel, phaseOracleCLM_zero] using h
  right_inv ψ := by
    have h := ContinuousLinearMap.ext_iff.mp (phaseOracleCLM_comp μ Q hQ α (-α)) ψ
    simpa [add_neg_cancel, phaseOracleCLM_zero] using h
  map_add' := (phaseOracleCLM μ Q hQ α).map_add
  map_smul' := (phaseOracleCLM μ Q hQ α).map_smul
  norm_map' := norm_phaseOracleCLM μ Q hQ α

/-- Almost-everywhere piecewise formula for `phaseOracle`. -/
theorem phaseOracle_coeFn (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q) (α : ℝ)
    (ψ : Lp ℂ 2 μ) :
    (phaseOracle μ Q hQ α ψ : X → ℂ) =ᵐ[μ]
      fun x ↦ Q.indicator (fun y ↦ Complex.exp (Complex.I * (α : ℂ)) * ψ y) x +
        Qᶜ.indicator (fun y ↦ ψ y) x :=
  phaseOracleCLM_coeFn μ Q hQ α ψ

/-- Exact perturbation identity
$\|O_Q(\alpha)\psi - \psi\| = \|e^{i\alpha} - 1\| \cdot \|P_Q\psi\|$. -/
theorem norm_phaseOracle_sub_self (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q) (α : ℝ)
    (ψ : Lp ℂ 2 μ) :
    ‖phaseOracle μ Q hQ α ψ - ψ‖ =
      ‖Complex.exp (Complex.I * (α : ℂ)) - 1‖ * ‖indicatorProj μ Q hQ ψ‖ := by
  change ‖phaseOracleCLM μ Q hQ α ψ - ψ‖ = _
  rw [phaseOracleCLM_apply, sub_sub_cancel_left, norm_neg, norm_smul]
  have hneg : ‖1 - Complex.exp (Complex.I * (α : ℂ))‖ =
      ‖Complex.exp (Complex.I * (α : ℂ)) - 1‖ := by
    rw [← norm_neg, neg_sub]
  rw [hneg]

/-- Perturbation bound $\|O_Q(\alpha)\psi - \psi\| \le 2 \|P_Q\psi\|$ (`main.tex:544`),
attained at $\alpha = \pi$ (`main.tex:548`). -/
theorem norm_phaseOracle_sub_self_le (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q) (α : ℝ)
    (ψ : Lp ℂ 2 μ) :
    ‖phaseOracle μ Q hQ α ψ - ψ‖ ≤ 2 * ‖indicatorProj μ Q hQ ψ‖ := by
  rw [norm_phaseOracle_sub_self]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc
    ‖Complex.exp (Complex.I * (α : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (α : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 1 + 1 := by
      have hexp : ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := by
        simp
      simp [hexp]
    _ = 2 := by norm_num

/-- Equality at $\alpha = \pi$: $\|O_Q(\pi)\psi - \psi\| = 2 \|P_Q\psi\|$ (`main.tex:548`). -/
theorem norm_phaseOracle_pi_sub_self (μ : Measure X) (Q : Set X) (hQ : MeasurableSet Q)
    (ψ : Lp ℂ 2 μ) :
    ‖phaseOracle μ Q hQ Real.pi ψ - ψ‖ = 2 * ‖indicatorProj μ Q hQ ψ‖ := by
  rw [norm_phaseOracle_sub_self]
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  rw [hexp]
  norm_num

/-- Equal superposition initial state $|\varphi_e\rangle = \frac{1}{\sqrt{\mu(A)}} \mathbf{1}_A$
on a measurable search region $A$ of finite positive measure (`main.tex:134`). -/
noncomputable def uniformState (μ : Measure X) (A : Set X) (hA : MeasurableSet A)
    (hA_lt : μ A ≠ ∞) : Lp ℂ 2 μ :=
  indicatorConstLp 2 hA hA_lt (((Real.sqrt (μ.real A))⁻¹ : ℝ) : ℂ)

/-- The equal superposition state $|\varphi_e\rangle$ is normalized when $0 < \mu(A) < \infty$. -/
theorem norm_uniformState (μ : Measure X) {A : Set X} (hA : MeasurableSet A) (hA_pos : 0 < μ A)
    (hA_lt : μ A ≠ ∞) :
    ‖uniformState μ A hA hA_lt‖ = 1 := by
  rw [uniformState, norm_indicatorConstLp (by simp) (by simp)]
  have hreal_pos : 0 < μ.real A := ENNReal.toReal_pos hA_pos.ne' hA_lt
  have hsqrt_pos : 0 < Real.sqrt (μ.real A) := Real.sqrt_pos.mpr hreal_pos
  have hpow : μ.real A ^ (1 / (2 : ℝ≥0∞).toReal) = Real.sqrt (μ.real A) := by
    rw [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
  rw [hpow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
    inv_mul_cancel₀ hsqrt_pos.ne']

/-- The overlap integral $I_1 = \int_Q |\varphi(x)|^2 \, d\mu = \|P_Q \varphi\|^2$
(`main.tex:140-142`). -/
noncomputable def targetOverlap {μ : Measure X} (Q : Set X) (hQ : MeasurableSet Q)
    (φ : Lp ℂ 2 μ) : ℝ :=
  ‖indicatorProj μ Q hQ φ‖ ^ 2

/-- Norm-squared characterization of `targetOverlap`. -/
theorem targetOverlap_eq_norm_sq {μ : Measure X} (Q : Set X) (hQ : MeasurableSet Q)
    (φ : Lp ℂ 2 μ) :
    targetOverlap Q hQ φ = ‖indicatorProj μ Q hQ φ‖ ^ 2 := by
  rfl

/-- Overlap equals the set integral $\int_Q |\varphi(x)|^2 \, d\mu$ (`main.tex:142`). -/
theorem targetOverlap_eq_setIntegral {μ : Measure X} (Q : Set X) (hQ : MeasurableSet Q)
    (φ : Lp ℂ 2 μ) :
    targetOverlap Q hQ φ = ∫ x in Q, ‖φ x‖ ^ 2 ∂μ :=
  norm_sq_indicatorProj_eq_setIntegral μ Q hQ φ

/-- Target overlap lies in $[0, 1]$ for a normalized state $\varphi$. -/
theorem targetOverlap_mem_Icc {μ : Measure X} {Q : Set X} (hQ : MeasurableSet Q) {φ : Lp ℂ 2 μ}
    (hφ : ‖φ‖ = 1) :
    targetOverlap Q hQ φ ∈ Set.Icc 0 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  have h := norm_sq_indicatorProj_add_compl μ Q hQ φ
  rw [hφ, one_pow] at h
  unfold targetOverlap
  linarith [sq_nonneg ‖indicatorProj μ Qᶜ hQ.compl φ‖]

/-- Target state $|t\rangle = \frac{1}{\sqrt{I_1}} P_Q |\varphi\rangle$ (`main.tex:138`). -/
noncomputable def targetState {μ : Measure X} (Q : Set X) (hQ : MeasurableSet Q)
    (φ : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (((Real.sqrt (targetOverlap Q hQ φ))⁻¹ : ℝ) : ℂ) • indicatorProj μ Q hQ φ

/-- Target state $|t\rangle$ lies in the range of $P_Q$. -/
theorem indicatorProj_targetState {μ : Measure X} (Q : Set X) (hQ : MeasurableSet Q)
    (φ : Lp ℂ 2 μ) :
    indicatorProj μ Q hQ (targetState Q hQ φ) = targetState Q hQ φ := by
  rw [targetState, map_smul, indicatorProj_idem]

/-- Orthogonal non-target state
$|\bar t\rangle = \frac{1}{\sqrt{1 - I_1}} P_{Q^c} |\varphi\rangle$ (`main.tex:148`). -/
noncomputable def nonTargetState {μ : Measure X} (Q : Set X) (hQ : MeasurableSet Q)
    (φ : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (((Real.sqrt (targetOverlap Qᶜ hQ.compl φ))⁻¹ : ℝ) : ℂ) • indicatorProj μ Qᶜ hQ.compl φ

/-- The non-target overlap $\bar\lambda = \|P_{Q^c}\varphi\|^2$ satisfies
$\bar\lambda = 1 - \lambda$ for normalized $\varphi$. -/
theorem compl_targetOverlap_eq_one_sub {μ : Measure X} {Q : Set X} (hQ : MeasurableSet Q)
    {φ : Lp ℂ 2 μ} (hφ : ‖φ‖ = 1) :
    targetOverlap Qᶜ hQ.compl φ = 1 - targetOverlap Q hQ φ := by
  have h := norm_sq_indicatorProj_add_compl μ Q hQ φ
  rw [hφ, one_pow] at h
  unfold targetOverlap
  linarith

/-- The target state $|t\rangle$ is normalized whenever $\lambda > 0$. -/
theorem norm_targetState {μ : Measure X} {Q : Set X} (hQ : MeasurableSet Q) {φ : Lp ℂ 2 μ}
    (hlam : 0 < targetOverlap Q hQ φ) :
    ‖targetState Q hQ φ‖ = 1 := by
  rw [targetState, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hsqrt : Real.sqrt (targetOverlap Q hQ φ) = ‖indicatorProj μ Q hQ φ‖ :=
    Real.sqrt_sq (norm_nonneg _)
  rw [hsqrt]
  have hpos : 0 < ‖indicatorProj μ Q hQ φ‖ := by
    rw [← hsqrt]
    exact Real.sqrt_pos.mpr hlam
  exact inv_mul_cancel₀ hpos.ne'

/-- The orthogonal non-target state $|\bar t\rangle$ is normalized whenever $\lambda < 1$. -/
theorem norm_nonTargetState {μ : Measure X} {Q : Set X} (hQ : MeasurableSet Q) {φ : Lp ℂ 2 μ}
    (hφ : ‖φ‖ = 1) (hlam : targetOverlap Q hQ φ < 1) :
    ‖nonTargetState Q hQ φ‖ = 1 := by
  apply norm_targetState hQ.compl
  rw [compl_targetOverlap_eq_one_sub hQ hφ]
  linarith

/-- Orthogonality $\langle \bar t | t \rangle = 0$ (`main.tex:146`). -/
theorem inner_nonTargetState_targetState {μ : Measure X} (Q : Set X) (hQ : MeasurableSet Q)
    (φ : Lp ℂ 2 μ) :
    ⟪nonTargetState Q hQ φ, targetState Q hQ φ⟫_ℂ = 0 := by
  simp only [nonTargetState, targetState, inner_smul_left, inner_smul_right]
  rw [inner_indicatorProj_of_disjoint μ hQ.compl hQ disjoint_compl_left, mul_zero, mul_zero]

/-- Overlap identity $|\langle t | \varphi \rangle|^2 = \lambda$ (`main.tex:142`). -/
theorem norm_sq_inner_targetState {μ : Measure X} {Q : Set X} (hQ : MeasurableSet Q) {φ : Lp ℂ 2 μ}
    (hlam : 0 < targetOverlap Q hQ φ) :
    ‖⟪targetState Q hQ φ, φ⟫_ℂ‖ ^ 2 = targetOverlap Q hQ φ := by
  have hinner : ⟪targetState Q hQ φ, φ⟫_ℂ = ((Real.sqrt (targetOverlap Q hQ φ) : ℝ) : ℂ) := by
    rw [targetState, inner_smul_left, ← indicatorProj_idem μ Q hQ φ, inner_indicatorProj_left]
    rw [inner_self_eq_norm_sq_to_K]
    have hsqrt : Real.sqrt (targetOverlap Q hQ φ) = ‖indicatorProj μ Q hQ φ‖ :=
      Real.sqrt_sq (norm_nonneg _)
    have hpos : 0 < ‖indicatorProj μ Q hQ φ‖ := by
      rw [← hsqrt]; exact Real.sqrt_pos.mpr hlam
    rw [hsqrt]
    simp only [Complex.conj_ofReal]
    have hreal : ‖indicatorProj μ Q hQ φ‖⁻¹ * ‖indicatorProj μ Q hQ φ‖ ^ 2 =
        ‖indicatorProj μ Q hQ φ‖ := by
      field_simp [hpos.ne']
    have hcast : ((‖indicatorProj μ Q hQ φ‖⁻¹ : ℝ) : ℂ) *
        (RCLike.ofReal (K := ℂ) ‖indicatorProj μ Q hQ φ‖) ^ 2 =
        ((‖indicatorProj μ Q hQ φ‖ : ℝ) : ℂ) := by
      simpa using congrArg Complex.ofReal hreal
    exact hcast
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hlam.le]

/-- Eq. (1) (`main.tex:151-157`):
$|\varphi\rangle = \sqrt{1-\lambda} |\bar t\rangle + \sqrt{\lambda} |t\rangle$. -/
theorem initialState_decomp {μ : Measure X} {Q : Set X} (hQ : MeasurableSet Q) {φ : Lp ℂ 2 μ}
    (hφ : ‖φ‖ = 1) (hlam0 : 0 < targetOverlap Q hQ φ) (hlam1 : targetOverlap Q hQ φ < 1) :
    φ = ((Real.sqrt (1 - targetOverlap Q hQ φ) : ℝ) : ℂ) • nonTargetState Q hQ φ +
        ((Real.sqrt (targetOverlap Q hQ φ) : ℝ) : ℂ) • targetState Q hQ φ := by
  have hcompl : targetOverlap Qᶜ hQ.compl φ = 1 - targetOverlap Q hQ φ :=
    compl_targetOverlap_eq_one_sub hQ hφ
  have hpos1 : Real.sqrt (targetOverlap Q hQ φ) ≠ 0 := (Real.sqrt_pos.mpr hlam0).ne'
  have hpos2 : Real.sqrt (1 - targetOverlap Q hQ φ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith)).ne'
  simp only [nonTargetState, targetState, hcompl, smul_smul]
  have hc1 : ((Real.sqrt (1 - targetOverlap Q hQ φ) : ℝ) : ℂ) *
      (((Real.sqrt (1 - targetOverlap Q hQ φ))⁻¹ : ℝ) : ℂ) = 1 := by
    norm_cast
    exact mul_inv_cancel₀ hpos2
  have hc2 : ((Real.sqrt (targetOverlap Q hQ φ) : ℝ) : ℂ) *
      (((Real.sqrt (targetOverlap Q hQ φ))⁻¹ : ℝ) : ℂ) = 1 := by
    norm_cast
    exact mul_inv_cancel₀ hpos1
  rw [hc1, hc2, one_smul, one_smul, add_comm, indicatorProj_add_compl]

/-- For the equal superposition state $|\varphi_e\rangle$ on $A$ and $Q \subseteq A$,
the overlap equals the measure ratio $\lambda_0 = \mu(Q) / \mu(A)$ (`main.tex:144`). -/
theorem targetOverlap_uniformState (μ : Measure X) {A Q : Set X} (hA : MeasurableSet A)
    (hQ : MeasurableSet Q) (hQA : Q ⊆ A) (hA_pos : 0 < μ A) (hA_lt : μ A ≠ ∞) :
    targetOverlap Q hQ (uniformState μ A hA hA_lt) = μ.real Q / μ.real A := by
  rw [targetOverlap_eq_setIntegral, uniformState]
  have hreal_pos : 0 < μ.real A := ENNReal.toReal_pos hA_pos.ne' hA_lt
  have hae : (fun x ↦ ‖(indicatorConstLp 2 hA hA_lt
      (((Real.sqrt (μ.real A))⁻¹ : ℝ) : ℂ) : X → ℂ) x‖ ^ 2) =ᵐ[μ.restrict Q]
      fun _ ↦ (μ.real A)⁻¹ := by
    have hcoe := ae_restrict_of_ae (μ := μ) (s := Q)
      (indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hA_lt)
        (c := (((Real.sqrt (μ.real A))⁻¹ : ℝ) : ℂ)))
    filter_upwards [hcoe, ae_restrict_mem hQ] with x hx hxQ
    rw [hx, Set.indicator_of_mem (hQA hxQ), Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_pow, Real.sq_sqrt hreal_pos.le]
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, div_eq_mul_inv]

/-- On the 2D subspace $\mathcal{T}$, the phase oracle $O_Q(\beta)$ agrees with the target
phase-inversion operator $R_t(\beta)$ (`main.tex:220-230`). -/
theorem phaseOracle_eq_phaseInversion_on_twoDim {μ : Measure X} {Q : Set X} (hQ : MeasurableSet Q)
    {φ : Lp ℂ 2 μ} (hlam0 : 0 < targetOverlap Q hQ φ) (β : ℝ) (v : Fin 2 → ℂ) :
    phaseOracle μ Q hQ β (fromTwoDimCoords (nonTargetState Q hQ φ) (targetState Q hQ φ) v) =
      phaseInversion (targetState Q hQ φ) β
        (fromTwoDimCoords (nonTargetState Q hQ φ) (targetState Q hQ φ) v) := by
  have ht : ‖targetState Q hQ φ‖ = 1 := norm_targetState hQ hlam0
  have horth : ⟪nonTargetState Q hQ φ, targetState Q hQ φ⟫_ℂ = 0 :=
    inner_nonTargetState_targetState Q hQ φ
  have hPtbar : indicatorProj μ Q hQ (nonTargetState Q hQ φ) = 0 := by
    apply Lp.ext
    filter_upwards [indicatorProj_coeFn μ Q hQ (nonTargetState Q hQ φ),
      Lp.coeFn_smul (((Real.sqrt (targetOverlap Qᶜ hQ.compl φ))⁻¹ : ℝ) : ℂ)
        (indicatorProj μ Qᶜ hQ.compl φ),
      indicatorProj_coeFn μ Qᶜ hQ.compl φ, Lp.coeFn_zero ℂ 2 μ] with x h1 hsmul h2 h0
    rw [h1, h0]
    by_cases hx : x ∈ Q
    · rw [Set.indicator_of_mem hx, nonTargetState, hsmul, Pi.smul_apply, h2]
      simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
    · simp [Set.indicator_of_notMem hx]
  have hPt : indicatorProj μ Q hQ (targetState Q hQ φ) = targetState Q hQ φ := by
    rw [targetState, map_smul, indicatorProj_idem]
  rw [matrix_phaseInversion_targetState ht horth]
  change phaseOracleCLM μ Q hQ β (fromTwoDimCoords _ _ v) = _
  rw [phaseOracleCLM_apply]
  simp only [fromTwoDimCoords, map_add, map_smul, hPtbar, hPt, smul_zero, zero_add,
    phaseInversionTargetMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    one_mul, zero_mul, add_zero, zero_add, smul_smul]
  rw [add_sub_assoc, ← sub_smul]
  congr 2
  ring

end L2SpaceCSP

end Papers.arxiv_2502_15556

end
