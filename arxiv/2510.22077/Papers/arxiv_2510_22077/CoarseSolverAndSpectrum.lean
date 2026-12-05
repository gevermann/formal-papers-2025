module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangan Li, Yashar Mehmani, "Preconditioning
   and Reduced-Order Modeling of Navier-Stokes Equations in Complex Porous Microstructures",
   arXiv:2510.22077, https://arxiv.org/abs/2510.22077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Papers.arxiv_2510_22077.ColumnSumReduction
public import Papers.arxiv_2510_22077.GlobalPrecond
public import Papers.arxiv_2510_22077.MonolithicPrecond

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Geometric Near-Interface Decoupling, Coarse-Scale Newton Solver, and Spectral Properties

Formalizes three mathematical components of `arXiv:2510.22077`:
1. The algebraic mechanism behind the geometric monolithic preconditioners `gPLMM` and `gPNM`:
   disabling the linearized inertia stencil near contact interfaces leaves the column-sum closure
   operator `\mathcal{C}` acting solely on the Stokes/viscous part (`eq:mod_res`).
2. The coarse-scale Newton solver (Algorithm `alg:coarse_scale`, `eq:coarse_scale_sys`–
   `eq:coarse_scale_up`) and Remark 2: exact residual recursion for the linear Stokes equations,
   one-step convergence to `\hat{P}(\hat{R}\hat{A}\hat{P})⁻¹\hat{R}\hat{b}`, and the necessary
   and sufficient criterion `(\hat{R}\tilde{J}\hat{P})⁻¹ J_c = I` for universal one-step
   convergence.
3. Spectral properties of the error-propagation matrices (`5a_PrecSteady.tex:60-67`): eigenvalues
   of an idempotent projection `E_G` lie in `{0, 1}`, whereas non-normal error-propagation
   factors `E_L` and `E_G` with spectra inside the unit disk can produce `E = E_L E_G` with
   spectral radius `> 1` (and conversely `ρ(E_L E_G) < 1` despite `ρ(E_G) > 1`), contrasted with
   Euclidean-contractive factors.

## Main declarations

- **Near-interface inertia decoupling**: `IsNearInterfaceDecoupled`,
  `colSumClosureOp_of_isNearInterfaceDecoupled`,
  `colSumClosureOp_add_of_isNearInterfaceDecoupled`,
  `colSumClosureOp_eq_self_iff_isNearInterfaceDecoupled`,
  `transformedMatrix_add_of_isNearInterfaceDecoupled`,
  `sub_transformedMatrix_add_of_isNearInterfaceDecoupled`,
  `exists_isNearInterfaceDecoupled_nonzero_witness`.
- **Coarse-scale Newton solver & Remark 2**: `coarseResidual`, `coarseJacobian`,
  `coarseNewtonStep`, `coarseNewtonIter`, `coarseNewtonIterSeq`, `coarseNewtonIterSeq_const`,
  `coarseResidual_coarseNewtonStep_linear`, `coarseResidual_coarseNewtonIter_linear`,
  `coarseNewtonStep_linear_exact_zero`, `coarseResidual_coarseNewtonStep_linear_exact`,
  `coarseNewtonIter_linear_exact_eq_one`, `coarseNewtonIterSeq_linear_exact_eq_one`,
  `coarseNewton_oneStep_iff_inv_mul_eq_one`.
- **Spectral properties**: `spectrum_subset_zero_one_of_isIdempotent`,
  `eigenvalue_zero_or_one_of_isIdempotent`, `spectrum_errorPropMatrix_petrovGalerkin_subset`,
  `exists_nonNormal_errorProp_spectrum_outside_unitDisk`,
  `exists_monolithic_errorProp_spectrum_outside_unitDisk`,
  `exists_errorProp_spectrum_inside_unitDisk_of_outer_EG`,
  `exists_monolithic_errorProp_spectrum_inside_unitDisk_of_mismatched_MG`,
  `norm_eigenvalue_le_one_of_contractive_mul`.

## Source correspondence

- `3_MultiPrecon.tex`:
  - Section 4 (`\label{sec:mono_geom}`, `\label{eq:mod_res}`, lines 413–432):
    `IsNearInterfaceDecoupled`, `colSumClosureOp_add_of_isNearInterfaceDecoupled`,
    `colSumClosureOp_eq_self_iff_isNearInterfaceDecoupled`,
    `transformedMatrix_add_of_isNearInterfaceDecoupled`,
    `sub_transformedMatrix_add_of_isNearInterfaceDecoupled`,
    `exists_isNearInterfaceDecoupled_nonzero_witness`.
  - Section 5 (`\label{sec:coarse_solver}`, `\label{eq:approx_formula}`,
    `\label{eq:coarse_scale_sys}`, `\label{eq:coarse_rJ}`, `\label{eq:coarse_scale_up}`,
    `\label{alg:coarse_scale}`, Remark 2 at line 509): `coarseResidual`, `coarseJacobian`,
    `coarseNewtonStep`, `coarseNewtonIter`, `coarseNewtonIterSeq`,
    `coarseResidual_coarseNewtonStep_linear`, `coarseNewtonStep_linear_exact_zero`,
    `coarseNewtonIterSeq_linear_exact_eq_one`, `coarseNewton_oneStep_iff_inv_mul_eq_one`.
- `5a_PrecSteady.tex`:
  - Lines 60–67 (`\label{eq:err_prop}`): `spectrum_subset_zero_one_of_isIdempotent`,
    `spectrum_errorPropMatrix_petrovGalerkin_subset`,
    `exists_nonNormal_errorProp_spectrum_outside_unitDisk`,
    `exists_monolithic_errorProp_spectrum_outside_unitDisk`,
    `exists_errorProp_spectrum_inside_unitDisk_of_outer_EG`,
    `exists_monolithic_errorProp_spectrum_inside_unitDisk_of_mismatched_MG`.

## Formalization notes

- Note on `3_MultiPrecon.tex:509` (Remark 2): the alternative coarse Jacobian written in prose as
  `W \mathcal{C}(Wᵀ \tilde{J}^k W) Wᵀ` omits the surrounding coarse restriction and prolongation
  `\hat{R} (\cdot) \hat{P}`; the dimensionally conformable coarse Jacobian is
  `\hat{R} (W \mathcal{C}(Wᵀ \tilde{J}^k W) Wᵀ) \hat{P}`, matching `\label{eq:iMG}` and the
  subsequent criterion `(\hat{R} \tilde{J}^k \hat{P})⁻¹ J_c^k = I`.
-/

public section

namespace Papers.arxiv_2510_22077

open Matrix

/-! ### 1. Geometric Near-Interface Inertia Decoupling (`gPLMM` / `gPNM`) -/

section GeometricDecoupling

variable {I_p I_c FIdx R : Type*}
  {U_p : I_p → Type*} {U_c : I_c → Type*}

/-- A permuted Jacobian perturbation `J_inert` is **near-interface decoupled** if it has no
coupling from `(p, c)` into contact-interface faces `f` (`J_inert.toBlocks₁₂ = 0`) and no
cross-primary-grid coupling between distinct primary grids `i ≠ j`. This models removing the
inertia term `u · ∇ u` from fine-grid faces in a neighborhood of every contact interface. -/
def IsNearInterfaceDecoupled [Zero R]
    (J_inert : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) : Prop :=
  J_inert.toBlocks₁₂ = 0 ∧
    ∀ (i j : I_p), i ≠ j → ∀ (k : U_p i) (l : U_p j),
      J_inert.toBlocks₁₁.toBlocks₁₁ ⟨i, k⟩ ⟨j, l⟩ = 0

/-- Definitional expansion of `IsNearInterfaceDecoupled`. -/
theorem isNearInterfaceDecoupled_iff [Zero R]
    (J_inert : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    IsNearInterfaceDecoupled J_inert ↔
      J_inert.toBlocks₁₂ = 0 ∧
        ∀ (i j : I_p), i ≠ j → ∀ (k : U_p i) (l : U_p j),
          J_inert.toBlocks₁₁.toBlocks₁₁ ⟨i, k⟩ ⟨j, l⟩ = 0 := by rfl

variable [Fintype I_p] [DecidableEq I_p] [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)]
  [DecidableEq I_c] [∀ j, DecidableEq (U_c j)] [Fintype FIdx]

/-- Any near-interface decoupled Jacobian perturbation is a fixed point of the column-sum closure
operator: `\mathcal{C}(J_inert) = J_inert`. -/
theorem colSumClosureOp_of_isNearInterfaceDecoupled [CommSemiring R]
    {J_inert : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R}
    (h : IsNearInterfaceDecoupled J_inert) :
    colSumClosureOp J_inert = J_inert := by
  rcases h with ⟨h12, hpp⟩
  have hstep1 : reduceStep1PC J_inert = J_inert.toBlocks₁₁ := by
    have hcsum_p : csum (J_inert.toBlocks₁₂.submatrix Sum.inl id) = 0 := by
      ext i; simp [h12]
    have hcsum_c : csum (J_inert.toBlocks₁₂.submatrix Sum.inr id) = 0 := by
      ext j; simp [h12]
    simp only [reduceStep1PC_def, hcsum_p, hcsum_c, Pi.zero_def, Matrix.diagonal_zero, add_zero]
    exact fromBlocks_toBlocks J_inert.toBlocks₁₁
  have hlump : primaryBlockLump J_inert.toBlocks₁₁.toBlocks₁₁ = J_inert.toBlocks₁₁.toBlocks₁₁ := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases hij : i = j
    · subst hij
      have hzero : ∀ k' : U_p i, ∑ j' ∈ Finset.univ.erase i,
          ∑ l' : U_p j', J_inert.toBlocks₁₁.toBlocks₁₁ ⟨i, k'⟩ ⟨j', l'⟩ = 0 :=
        fun k' ↦ Finset.sum_eq_zero fun j' hj' ↦ Finset.sum_eq_zero fun l' _ ↦
          hpp i j' (Finset.mem_erase.mp hj').1.symm k' l'
      rw [primaryBlockLump_def, Matrix.blockDiagonal'_apply]
      simp only [↓reduceDIte, cast_eq, primaryLocalBlock_def, Matrix.add_apply,
        Matrix.blockDiagExtract_apply, hzero, Matrix.diagonal_zero, Matrix.zero_apply, add_zero]
    · simp [primaryBlockLump_def, Matrix.blockDiagonal'_apply, hij, hpp i j hij k l]
  have hstep2 : reduceStep2PC J_inert = J_inert.toBlocks₁₁ := by
    rw [reduceStep2PC_def, hstep1, hlump]
    exact fromBlocks_toBlocks J_inert.toBlocks₁₁
  rw [colSumClosureOp_apply, hstep2, ← h12]
  exact fromBlocks_toBlocks J_inert

/-- **Exact near-interface Stokes closure preservation**: when the modified Jacobian decomposes as
`\tilde{J}_w = J_stokes + J_inert` with `J_inert` disabled near contact interfaces
(`IsNearInterfaceDecoupled J_inert`), the linear column-sum closure operator modifies only the
viscous/Stokes part: `\mathcal{C}(J_stokes + J_inert) = \mathcal{C}(J_stokes) + J_inert`. -/
theorem colSumClosureOp_add_of_isNearInterfaceDecoupled [CommSemiring R]
    (J_stokes : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R)
    {J_inert : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R}
    (h : IsNearInterfaceDecoupled J_inert) :
    colSumClosureOp (J_stokes + J_inert) = colSumClosureOp J_stokes + J_inert := by
  rw [map_add, colSumClosureOp_of_isNearInterfaceDecoupled h]

/-- **Fixed-point characterization of the column-sum closure operator**: `\mathcal{C}(J) = J` if
and only if `J` is near-interface decoupled (`J.toBlocks₁₂ = 0` and no cross-primary coupling
between distinct primary grids `i ≠ j`). -/
theorem colSumClosureOp_eq_self_iff_isNearInterfaceDecoupled [CommSemiring R]
    (J : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    colSumClosureOp J = J ↔ IsNearInterfaceDecoupled J := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, colSumClosureOp_of_isNearInterfaceDecoupled⟩
  · rw [← h, colSumClosureOp_apply]
    rfl
  · intro i j hij k l
    have hentry := congr_fun (congr_fun
      (congr_arg Matrix.toBlocks₁₁ (congr_arg Matrix.toBlocks₁₁ h)) ⟨i, k⟩) ⟨j, l⟩
    have hzero : (colSumClosureOp J).toBlocks₁₁.toBlocks₁₁ ⟨i, k⟩ ⟨j, l⟩ = 0 := by
      rw [colSumClosureOp_apply]
      simp only [reduceStep2PC_def, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
        primaryBlockLump_def, Matrix.blockDiagonal'_apply, hij, ↓reduceDIte]
    exact hentry.symm.trans hzero

/-- **Transformed-matrix near-interface inertia invariance**: when `Wᵀ * W = 1` and `J_inert` is
near-interface decoupled, applying `\check{(\cdot)} = W \mathcal{C}(Wᵀ (\cdot) W) Wᵀ` to
`W * J_stokes * Wᵀ + W * J_inert * Wᵀ` modifies only the Stokes part:
`\check{A}_w = \check{J}_stokes + W J_inert Wᵀ`. -/
theorem transformedMatrix_add_of_isNearInterfaceDecoupled
    {Fine : Type*} [Fintype Fine] [DecidableEq FIdx] [Fintype I_c] [∀ j, Fintype (U_c j)]
    [CommRing R]
    {W : Matrix Fine (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R}
    (hWtW : Wᵀ * W = 1)
    (J_stokes J_inert : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R)
    (h : IsNearInterfaceDecoupled J_inert) :
    transformedMatrix W (W * J_stokes * Wᵀ + W * J_inert * Wᵀ) =
      transformedMatrix W (W * J_stokes * Wᵀ) + W * J_inert * Wᵀ := by
  have hconj : ∀ J : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R,
      Wᵀ * (W * J * Wᵀ) * W = J := fun J ↦ by
    calc Wᵀ * (W * J * Wᵀ) * W
        = (Wᵀ * W) * J * (Wᵀ * W) := by simp only [Matrix.mul_assoc]
      _ = 1 * J * 1 := by rw [hWtW]
      _ = J := by rw [Matrix.one_mul, Matrix.mul_one]
  have hinner : Wᵀ * (W * J_stokes * Wᵀ + W * J_inert * Wᵀ) * W = J_stokes + J_inert := by
    rw [Matrix.mul_add, Matrix.add_mul, hconj J_stokes, hconj J_inert]
  rw [transformedMatrix_def, transformedMatrix_def, hinner, hconj J_stokes,
    colSumClosureOp_add_of_isNearInterfaceDecoupled J_stokes h, Matrix.mul_add, Matrix.add_mul]

/-- **Exact near-interface residual-difference invariance**: when `Wᵀ * W = 1` and `J_inert` is
near-interface decoupled, the difference `\hat{A}_w - \check{A}_w` between the full modified
Jacobian `W (J_stokes + J_inert) Wᵀ` and its closure-transformed counterpart
`\check{A}_w = W \mathcal{C}(Wᵀ \hat{A}_w W) Wᵀ` depends solely on `J_stokes`:
`\hat{A}_w - \check{A}_w = W J_stokes Wᵀ - \check{J}_stokes`. -/
theorem sub_transformedMatrix_add_of_isNearInterfaceDecoupled
    {Fine : Type*} [Fintype Fine] [DecidableEq FIdx] [Fintype I_c] [∀ j, Fintype (U_c j)]
    [CommRing R]
    {W : Matrix Fine (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R}
    (hWtW : Wᵀ * W = 1)
    (J_stokes J_inert : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R)
    (h : IsNearInterfaceDecoupled J_inert) :
    (W * J_stokes * Wᵀ + W * J_inert * Wᵀ) -
        transformedMatrix W (W * J_stokes * Wᵀ + W * J_inert * Wᵀ) =
      (W * J_stokes * Wᵀ) - transformedMatrix W (W * J_stokes * Wᵀ) := by
  rw [transformedMatrix_add_of_isNearInterfaceDecoupled hWtW J_stokes J_inert h,
    add_sub_add_right_eq_sub]

/-- **Non-trivial near-interface decoupling witness**: there exist real `4 × 4` block matrices
`J_stokes` and `J_inert` over `(((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 1, Fin 1)) ⊕ Fin 1)` such
that `J_inert ≠ 0` (with nonzero intra-primary entry at `⟨0, 0⟩, ⟨0, 0⟩` and nonzero interface
entry), `IsNearInterfaceDecoupled J_inert`, `colSumClosureOp J_stokes ≠ J_stokes`, and
`colSumClosureOp (J_stokes + J_inert) = colSumClosureOp J_stokes + J_inert`. -/
theorem exists_isNearInterfaceDecoupled_nonzero_witness :
    ∃ J_stokes J_inert :
      Matrix (((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 1, Fin 1)) ⊕ Fin 1)
        (((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 1, Fin 1)) ⊕ Fin 1) ℝ,
      J_inert ≠ 0 ∧
      IsNearInterfaceDecoupled J_inert ∧
      colSumClosureOp J_stokes ≠ J_stokes ∧
      colSumClosureOp (J_stokes + J_inert) = colSumClosureOp J_stokes + J_inert := by
  let J_stokes : Matrix (((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 1, Fin 1)) ⊕ Fin 1)
      (((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 1, Fin 1)) ⊕ Fin 1) ℝ :=
    Matrix.of fun r c ↦ match r, c with
      | Sum.inl (Sum.inl ⟨0, 0⟩), Sum.inr 0 => 1
      | _, _ => 0
  let J_inert : Matrix (((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 1, Fin 1)) ⊕ Fin 1)
      (((Σ _ : Fin 2, Fin 1) ⊕ (Σ _ : Fin 1, Fin 1)) ⊕ Fin 1) ℝ :=
    Matrix.of fun r c ↦ match r, c with
      | Sum.inl (Sum.inl ⟨0, 0⟩), Sum.inl (Sum.inl ⟨0, 0⟩) => 1
      | Sum.inr 0, Sum.inr 0 => 1
      | _, _ => 0
  have hne : J_inert ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 (Sum.inl (Sum.inl ⟨0, 0⟩))) (Sum.inl (Sum.inl ⟨0, 0⟩))
    change (1 : ℝ) = 0 at h00
    exact one_ne_zero h00
  have hdec : IsNearInterfaceDecoupled J_inert := by
    refine ⟨?_, ?_⟩
    · ext x f
      rcases x with (⟨i, k⟩ | ⟨i, k⟩) <;> fin_cases i <;> fin_cases k <;> fin_cases f <;> rfl
    · intro i j hij k l
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp_all [Matrix.toBlocks₁₁, J_inert]
  have hstokes : colSumClosureOp J_stokes ≠ J_stokes := by
    intro hfix
    have h01 := congr_fun (congr_fun hfix (Sum.inl (Sum.inl ⟨0, 0⟩))) (Sum.inr 0)
    rw [colSumClosureOp_apply] at h01
    change (0 : ℝ) = 1 at h01
    exact zero_ne_one h01
  exact ⟨J_stokes, J_inert, hne, hdec, hstokes,
    colSumClosureOp_add_of_isNearInterfaceDecoupled J_stokes hdec⟩

end GeometricDecoupling

/-! ### 2. Coarse-Scale Newton Solver (Algorithm `alg:coarse_scale`) and Remark 2 -/

section CoarseScaleSolver

variable {Fine Coarse R : Type*} [Fintype Fine]

/-- Coarse-scale residual `r_c = \hat{R} \tilde{r}` (`eq:coarse_scale_def1`). -/
def coarseResidual [Semiring R] (R_hat : Matrix Coarse Fine R) (r_tilde : Fine → R) : Coarse → R :=
  R_hat *ᵥ r_tilde

/-- Definitional expansion of `coarseResidual`. -/
theorem coarseResidual_def [Semiring R] (R_hat : Matrix Coarse Fine R) (r_tilde : Fine → R) :
    coarseResidual R_hat r_tilde = R_hat *ᵥ r_tilde := by rfl

/-- Coarse-scale Jacobian `J_c = \hat{R} \tilde{J} \hat{P}` (`eq:coarse_scale_def2`). -/
def coarseJacobian [Semiring R] (R_hat : Matrix Coarse Fine R) (J_tilde : Matrix Fine Fine R)
    (P_hat : Matrix Fine Coarse R) : Matrix Coarse Coarse R :=
  Matrix.amgCoarseMatrix R_hat J_tilde P_hat

/-- Definitional expansion of `coarseJacobian`. -/
theorem coarseJacobian_def [Semiring R] (R_hat : Matrix Coarse Fine R)
    (J_tilde : Matrix Fine Fine R) (P_hat : Matrix Fine Coarse R) :
    coarseJacobian R_hat J_tilde P_hat = Matrix.amgCoarseMatrix R_hat J_tilde P_hat := by rfl

variable [Fintype Coarse]

/-- One coarse-scale Newton update step (`eq:coarse_scale_sys` + `eq:coarse_scale_up`) using
coarse Jacobian `J_c`:
`\delta_c = -J_c⁻¹ (\hat{R} \tilde{r}(x))`, `x' = x + \hat{P} \delta_c`. -/
noncomputable def coarseNewtonStep [DecidableEq Coarse] [CommRing R]
    (R_hat : Matrix Coarse Fine R) (P_hat : Matrix Fine Coarse R)
    (r_tilde : (Fine → R) → (Fine → R)) (J_c : Matrix Coarse Coarse R) (x : Fine → R) :
    Fine → R :=
  x + P_hat *ᵥ (-(J_c⁻¹ *ᵥ coarseResidual R_hat (r_tilde x)))

/-- Definitional expansion of `coarseNewtonStep`. -/
theorem coarseNewtonStep_def [DecidableEq Coarse] [CommRing R]
    (R_hat : Matrix Coarse Fine R) (P_hat : Matrix Fine Coarse R)
    (r_tilde : (Fine → R) → (Fine → R)) (J_c : Matrix Coarse Coarse R) (x : Fine → R) :
    coarseNewtonStep R_hat P_hat r_tilde J_c x =
      x + P_hat *ᵥ (-(J_c⁻¹ *ᵥ coarseResidual R_hat (r_tilde x))) := by rfl

/-- `k`-th iterate of the coarse-scale Newton inner loop with fixed coarse Jacobian `J_c`. -/
noncomputable def coarseNewtonIter [DecidableEq Coarse] [CommRing R]
    (R_hat : Matrix Coarse Fine R) (P_hat : Matrix Fine Coarse R)
    (r_tilde : (Fine → R) → (Fine → R)) (J_c : Matrix Coarse Coarse R)
    (k : ℕ) (x₀ : Fine → R) : Fine → R :=
  (coarseNewtonStep R_hat P_hat r_tilde J_c)^[k] x₀

/-- Definitional expansion of `coarseNewtonIter`. -/
theorem coarseNewtonIter_def [DecidableEq Coarse] [CommRing R]
    (R_hat : Matrix Coarse Fine R) (P_hat : Matrix Fine Coarse R)
    (r_tilde : (Fine → R) → (Fine → R)) (J_c : Matrix Coarse Coarse R)
    (k : ℕ) (x₀ : Fine → R) :
    coarseNewtonIter R_hat P_hat r_tilde J_c k x₀ =
      (coarseNewtonStep R_hat P_hat r_tilde J_c)^[k] x₀ := by rfl

@[simp] theorem coarseNewtonIter_zero [DecidableEq Coarse] [CommRing R]
    (R_hat : Matrix Coarse Fine R) (P_hat : Matrix Fine Coarse R)
    (r_tilde : (Fine → R) → (Fine → R)) (J_c : Matrix Coarse Coarse R) (x₀ : Fine → R) :
    coarseNewtonIter R_hat P_hat r_tilde J_c 0 x₀ = x₀ := by
  rw [coarseNewtonIter_def]; rfl

theorem coarseNewtonIter_succ [DecidableEq Coarse] [CommRing R]
    (R_hat : Matrix Coarse Fine R) (P_hat : Matrix Fine Coarse R)
    (r_tilde : (Fine → R) → (Fine → R)) (J_c : Matrix Coarse Coarse R) (k : ℕ) (x₀ : Fine → R) :
    coarseNewtonIter R_hat P_hat r_tilde J_c (k + 1) x₀ =
      coarseNewtonStep R_hat P_hat r_tilde J_c
        (coarseNewtonIter R_hat P_hat r_tilde J_c k x₀) := by
  rw [coarseNewtonIter_def, coarseNewtonIter_def, Function.iterate_succ_apply']

/-- `k`-th iterate of the coarse-scale Newton inner loop (`alg:coarse_scale`) where the coarse
Jacobian `J_c : ℕ → Matrix Coarse Coarse R` may vary with iteration `k`. -/
noncomputable def coarseNewtonIterSeq [DecidableEq Coarse] [CommRing R]
    (R_hat : Matrix Coarse Fine R) (P_hat : Matrix Fine Coarse R)
    (r_tilde : (Fine → R) → (Fine → R)) (J_c : ℕ → Matrix Coarse Coarse R) :
    ℕ → (Fine → R) → (Fine → R)
  | 0, x₀ => x₀
  | k + 1, x₀ =>
    coarseNewtonStep R_hat P_hat r_tilde (J_c k)
      (coarseNewtonIterSeq R_hat P_hat r_tilde J_c k x₀)

/-- Definitional expansion of `coarseNewtonIterSeq`. -/
theorem coarseNewtonIterSeq_def [DecidableEq Coarse] [CommRing R]
    (R_hat : Matrix Coarse Fine R) (P_hat : Matrix Fine Coarse R)
    (r_tilde : (Fine → R) → (Fine → R)) (J_c : ℕ → Matrix Coarse Coarse R)
    (k : ℕ) (x₀ : Fine → R) :
    coarseNewtonIterSeq R_hat P_hat r_tilde J_c k x₀ =
      Nat.rec x₀ (fun m ih ↦ coarseNewtonStep R_hat P_hat r_tilde (J_c m) ih) k := by
  induction k with
  | zero => rfl
  | succ m ih => rw [coarseNewtonIterSeq, ih]

/-- Zero-th iterate of `coarseNewtonIterSeq` equals the initial guess `x₀`. -/
@[simp] theorem coarseNewtonIterSeq_zero [DecidableEq Coarse] [CommRing R]
    (R_hat : Matrix Coarse Fine R) (P_hat : Matrix Fine Coarse R)
    (r_tilde : (Fine → R) → (Fine → R)) (J_c : ℕ → Matrix Coarse Coarse R) (x₀ : Fine → R) :
    coarseNewtonIterSeq R_hat P_hat r_tilde J_c 0 x₀ = x₀ := by
  simp [coarseNewtonIterSeq]

/-- Step recurrence for `coarseNewtonIterSeq`. -/
theorem coarseNewtonIterSeq_succ [DecidableEq Coarse] [CommRing R]
    (R_hat : Matrix Coarse Fine R) (P_hat : Matrix Fine Coarse R)
    (r_tilde : (Fine → R) → (Fine → R)) (J_c : ℕ → Matrix Coarse Coarse R)
    (k : ℕ) (x₀ : Fine → R) :
    coarseNewtonIterSeq R_hat P_hat r_tilde J_c (k + 1) x₀ =
      coarseNewtonStep R_hat P_hat r_tilde (J_c k)
        (coarseNewtonIterSeq R_hat P_hat r_tilde J_c k x₀) := by
  simp [coarseNewtonIterSeq]

/-- When the coarse Jacobian is constant (`J_c k = J_c₀`), `coarseNewtonIterSeq` reduces to
`coarseNewtonIter`. -/
theorem coarseNewtonIterSeq_const [DecidableEq Coarse] [CommRing R]
    (R_hat : Matrix Coarse Fine R) (P_hat : Matrix Fine Coarse R)
    (r_tilde : (Fine → R) → (Fine → R)) (J_c₀ : Matrix Coarse Coarse R)
    (k : ℕ) (x₀ : Fine → R) :
    coarseNewtonIterSeq R_hat P_hat r_tilde (fun _ ↦ J_c₀) k x₀ =
      coarseNewtonIter R_hat P_hat r_tilde J_c₀ k x₀ := by
  induction k with
  | zero => rw [coarseNewtonIterSeq_zero, coarseNewtonIter_zero]
  | succ m ih => rw [coarseNewtonIterSeq_succ, coarseNewtonIter_succ, ih]

variable [DecidableEq Coarse] [CommRing R]

/-- **Exact one-step coarse residual recursion for the linear Stokes equations**
`\tilde{r}(x) = \hat{A} x - \hat{b}`:
`r_c(x₁) = (I - (\hat{R} \hat{A} \hat{P}) J_c⁻¹) r_c(x₀)`. -/
theorem coarseResidual_coarseNewtonStep_linear
    (R_hat : Matrix Coarse Fine R) (A_hat : Matrix Fine Fine R) (P_hat : Matrix Fine Coarse R)
    (J_c : Matrix Coarse Coarse R) (b_hat x : Fine → R) :
    let r_lin : (Fine → R) → (Fine → R) := fun v ↦ A_hat *ᵥ v - b_hat
    let x₁ := coarseNewtonStep R_hat P_hat r_lin J_c x
    coarseResidual R_hat (r_lin x₁) =
      (1 - coarseJacobian R_hat A_hat P_hat * J_c⁻¹) *ᵥ coarseResidual R_hat (r_lin x) := by
  intro r_lin x₁
  rw [coarseResidual_def]
  change R_hat *ᵥ (A_hat *ᵥ (x + P_hat *ᵥ (-(J_c⁻¹ *ᵥ (R_hat *ᵥ (A_hat *ᵥ x - b_hat))))) - b_hat) =
    (1 - coarseJacobian R_hat A_hat P_hat * J_c⁻¹) *ᵥ (R_hat *ᵥ (A_hat *ᵥ x - b_hat))
  rw [mulVec_add, add_sub_right_comm, mulVec_add, mulVec_neg, mulVec_neg, mulVec_neg,
    mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.sub_mulVec, one_mulVec,
    coarseJacobian_def, Matrix.amgCoarseMatrix_def]
  simp only [Matrix.mul_assoc, sub_eq_add_neg]

/-- **Closed-form `k`-step coarse residual recursion for the linear Stokes equations**:
`r_c(x_k) = (I - (\hat{R} \hat{A} \hat{P}) J_c⁻¹)^k r_c(x₀)`. -/
theorem coarseResidual_coarseNewtonIter_linear
    (R_hat : Matrix Coarse Fine R) (A_hat : Matrix Fine Fine R) (P_hat : Matrix Fine Coarse R)
    (J_c : Matrix Coarse Coarse R) (b_hat x₀ : Fine → R) (k : ℕ) :
    let r_lin : (Fine → R) → (Fine → R) := fun v ↦ A_hat *ᵥ v - b_hat
    coarseResidual R_hat (r_lin (coarseNewtonIter R_hat P_hat r_lin J_c k x₀)) =
      (1 - coarseJacobian R_hat A_hat P_hat * J_c⁻¹) ^ k *ᵥ coarseResidual R_hat (r_lin x₀) := by
  intro r_lin
  induction k with
  | zero => simp [coarseNewtonIter_zero]
  | succ m ih =>
    rw [coarseNewtonIter_succ, coarseResidual_coarseNewtonStep_linear, ih, mulVec_mulVec,
      ← pow_succ']

/-- **Remark 2 (single-step Stokes solution)**: starting from `\hat{x}^0 = 0` with
`J_c = \hat{R} \hat{A} \hat{P}`, one coarse Newton step yields
`\hat{x}^1 = \hat{P} (\hat{R} \hat{A} \hat{P})⁻¹ \hat{R} \hat{b}`, matching
`\label{eq:approx_formula}` with `M_G⁻¹ = \hat{P}(\hat{R}\hat{A}\hat{P})⁻¹\hat{R}`. -/
theorem coarseNewtonStep_linear_exact_zero
    (R_hat : Matrix Coarse Fine R) (A_hat : Matrix Fine Fine R) (P_hat : Matrix Fine Coarse R)
    (b_hat : Fine → R) :
    let r_lin : (Fine → R) → (Fine → R) := fun v ↦ A_hat *ᵥ v - b_hat
    coarseNewtonStep R_hat P_hat r_lin (coarseJacobian R_hat A_hat P_hat) 0 =
      globalPrecondInv R_hat A_hat P_hat *ᵥ b_hat := by
  intro r_lin
  rw [coarseNewtonStep_def, coarseResidual_def, coarseJacobian_def, globalPrecondInv_def,
    Matrix.amgCoarseCorrection_def]
  simp [r_lin, mulVec_neg, mulVec_mulVec, Matrix.mul_assoc]

/-- **Remark 2 (zero coarse residual after one step)**: for the linear Stokes equations with
`J_c = \hat{R} \hat{A} \hat{P}` invertible, the coarse residual vanishes after one Newton step
from any initial guess `x₀`. -/
theorem coarseResidual_coarseNewtonStep_linear_exact
    {R_hat : Matrix Coarse Fine R} {A_hat : Matrix Fine Fine R} {P_hat : Matrix Fine Coarse R}
    (hAc : IsUnit (coarseJacobian R_hat A_hat P_hat)) (b_hat x₀ : Fine → R) :
    let r_lin : (Fine → R) → (Fine → R) := fun v ↦ A_hat *ᵥ v - b_hat
    let x₁ := coarseNewtonStep R_hat P_hat r_lin (coarseJacobian R_hat A_hat P_hat) x₀
    coarseResidual R_hat (r_lin x₁) = 0 := by
  intro r_lin x₁
  have hdet : IsUnit (coarseJacobian R_hat A_hat P_hat).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hAc
  rw [coarseResidual_coarseNewtonStep_linear, Matrix.mul_nonsing_inv _ hdet, sub_self, zero_mulVec]

/-- **Remark 2 (stationary convergence after step 1)**: for the linear Stokes equations with
invertible `J_c = \hat{R} \hat{A} \hat{P}`, all iterates `k ≥ 1` equal the first iterate `x₁`. -/
theorem coarseNewtonIter_linear_exact_eq_one
    {R_hat : Matrix Coarse Fine R} {A_hat : Matrix Fine Fine R} {P_hat : Matrix Fine Coarse R}
    (hAc : IsUnit (coarseJacobian R_hat A_hat P_hat)) (b_hat x₀ : Fine → R) :
    let r_lin : (Fine → R) → (Fine → R) := fun v ↦ A_hat *ᵥ v - b_hat
    ∀ {k : ℕ}, 1 ≤ k →
      coarseNewtonIter R_hat P_hat r_lin (coarseJacobian R_hat A_hat P_hat) k x₀ =
        coarseNewtonStep R_hat P_hat r_lin (coarseJacobian R_hat A_hat P_hat) x₀ := by
  intro r_lin k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    rw [zero_add, coarseNewtonIter_succ, coarseNewtonIter_zero]
  | succ j ih =>
    have hstep : j + 1 + 1 = (j + 1) + 1 := rfl
    rw [hstep, coarseNewtonIter_succ, ih (Nat.succ_le_succ (Nat.zero_le j))]
    rw [coarseNewtonStep_def, coarseResidual_coarseNewtonStep_linear_exact hAc b_hat x₀]
    simp

/-- **Remark 2 (stationary convergence after step 1 for sequence iterates)**: for the linear Stokes
equations with constant invertible `J_c k = \hat{R} \hat{A} \hat{P}`, all iterates `k ≥ 1` of
`coarseNewtonIterSeq` equal the first iterate `x₁`. -/
theorem coarseNewtonIterSeq_linear_exact_eq_one
    {R_hat : Matrix Coarse Fine R} {A_hat : Matrix Fine Fine R} {P_hat : Matrix Fine Coarse R}
    (hAc : IsUnit (coarseJacobian R_hat A_hat P_hat)) (b_hat x₀ : Fine → R) :
    let r_lin : (Fine → R) → (Fine → R) := fun v ↦ A_hat *ᵥ v - b_hat
    ∀ {k : ℕ}, 1 ≤ k →
      coarseNewtonIterSeq R_hat P_hat r_lin
          (fun _ ↦ coarseJacobian R_hat A_hat P_hat) k x₀ =
        coarseNewtonStep R_hat P_hat r_lin (coarseJacobian R_hat A_hat P_hat) x₀ := by
  intro r_lin k hk
  rw [coarseNewtonIterSeq_const]
  exact coarseNewtonIter_linear_exact_eq_one hAc b_hat x₀ hk

/-- **Remark 2 exact necessary and sufficient condition for one-step convergence**: assuming
`J_exact = \hat{R} \hat{A} \hat{P}` and `J_c` are invertible and `\hat{R}` is surjective, one
coarse Newton step from `x₀ = 0` annihilates the coarse residual for every right-hand side
`\hat{b}` if and only if `(\hat{R} \hat{A} \hat{P})⁻¹ J_c = I` (equivalently
`J_c = \hat{R} \hat{A} \hat{P}`). -/
theorem coarseNewton_oneStep_iff_inv_mul_eq_one
    {R_hat : Matrix Coarse Fine R} {A_hat : Matrix Fine Fine R} {P_hat : Matrix Fine Coarse R}
    {J_c : Matrix Coarse Coarse R}
    (hExact : IsUnit (coarseJacobian R_hat A_hat P_hat))
    (hJc : IsUnit J_c)
    (hR : Function.Surjective R_hat.mulVec) :
    (∀ b_hat : Fine → R,
      let r_lin : (Fine → R) → (Fine → R) := fun v ↦ A_hat *ᵥ v - b_hat
      coarseResidual R_hat (r_lin (coarseNewtonStep R_hat P_hat r_lin J_c 0)) = 0) ↔
      (coarseJacobian R_hat A_hat P_hat)⁻¹ * J_c = 1 := by
  set J_ex := coarseJacobian R_hat A_hat P_hat
  have hEx_det : IsUnit J_ex.det := (Matrix.isUnit_iff_isUnit_det _).mp hExact
  have hJc_det : IsUnit J_c.det := (Matrix.isUnit_iff_isUnit_det _).mp hJc
  constructor
  · intro hone
    have hmat : 1 - J_ex * J_c⁻¹ = 0 := by
      ext i j
      obtain ⟨b, hb⟩ := hR (-(Pi.single j 1))
      have h0 := hone b
      dsimp only at h0
      rw [coarseResidual_coarseNewtonStep_linear] at h0
      have hr0 : coarseResidual R_hat (A_hat *ᵥ 0 - b) = Pi.single j 1 := by
        rw [coarseResidual_def, mulVec_zero, zero_sub, mulVec_neg, hb, neg_neg]
      rw [hr0] at h0
      have hi := congr_fun h0 i
      rw [mulVec_single] at hi
      simpa using hi
    have heq : J_ex * J_c⁻¹ = 1 := (sub_eq_zero.mp hmat).symm
    calc J_ex⁻¹ * J_c = J_ex⁻¹ * (1 * J_c) := by rw [Matrix.one_mul]
      _ = J_ex⁻¹ * ((J_ex * J_c⁻¹) * J_c) := by rw [heq]
      _ = (J_ex⁻¹ * J_ex) * (J_c⁻¹ * J_c) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hEx_det, Matrix.nonsing_inv_mul _ hJc_det,
          Matrix.one_mul]
  · intro hinv b_hat
    dsimp only
    have hJc_eq : J_c = J_ex := by
      calc J_c = (J_ex * J_ex⁻¹) * J_c := by rw [Matrix.mul_nonsing_inv _ hEx_det, Matrix.one_mul]
        _ = J_ex * (J_ex⁻¹ * J_c) := by rw [Matrix.mul_assoc]
        _ = J_ex := by rw [hinv, Matrix.mul_one]
    rw [coarseResidual_coarseNewtonStep_linear, hJc_eq, Matrix.mul_nonsing_inv _ hEx_det,
      sub_self, zero_mulVec]

end CoarseScaleSolver

/-! ### 3. Spectral Properties of Idempotent `E_G` and Non-Normal Error Propagation `E = E_L E_G` -/

section SpectralProperties

/-- Any eigenvalue (spectrum element) of an idempotent matrix `P * P = P` over a field `K` is
either `0` or `1`. -/
theorem spectrum_subset_zero_one_of_isIdempotent {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] {P : Matrix I I K} (hP : P * P = P) :
    spectrum K P ⊆ ({0, 1} : Set K) := by
  intro μ hμ
  by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  rcases hnot with ⟨h0, h1⟩
  have hinv : (μ • (1 : Matrix I I K) - P) *
      (μ⁻¹ • (1 : Matrix I I K) + (μ * (μ - 1))⁻¹ • P) = 1 := by
    have hsub_ne : μ - 1 ≠ 0 := sub_ne_zero.mpr h1
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, hP, smul_sub, smul_smul, inv_mul_cancel₀ h0, one_smul]
    have hcoeff : ((μ * (μ - 1))⁻¹ * μ - (μ * (μ - 1))⁻¹ - μ⁻¹) = 0 := by
      field_simp [h0, hsub_ne]
      ring
    calc (1 : Matrix I I K) - μ⁻¹ • P +
            (((μ * (μ - 1))⁻¹ * μ) • P - (μ * (μ - 1))⁻¹ • P)
        = 1 + ((μ * (μ - 1))⁻¹ * μ - (μ * (μ - 1))⁻¹ - μ⁻¹) • P := by
          rw [sub_smul, sub_smul]; abel
      _ = 1 := by rw [hcoeff, zero_smul, add_zero]
  have hunit : IsUnit (algebraMap K (Matrix I I K) μ - P) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_exists_inv.mpr ⟨(μ⁻¹ • (1 : Matrix I I K) + (μ * (μ - 1))⁻¹ • P).det, by
        rw [← Matrix.det_mul, hinv, Matrix.det_one]⟩)
  exact hμ hunit

/-- Every eigenvector eigenvalue of an idempotent matrix `P * P = P` over a field `K` equals `0`
or `1`. -/
theorem eigenvalue_zero_or_one_of_isIdempotent {I K : Type*} [Fintype I] [Field K]
    {P : Matrix I I K} (hP : P * P = P) {μ : K} {v : I → K} (hv : v ≠ 0) (heig : P *ᵥ v = μ • v) :
    μ = 0 ∨ μ = 1 := by
  have hsq : (μ * μ) • v = μ • v := by
    calc (μ * μ) • v = μ • (μ • v) := mul_smul μ μ v
      _ = μ • (P *ᵥ v) := by rw [heig]
      _ = P *ᵥ (μ • v) := (mulVec_smul P μ v).symm
      _ = P *ᵥ (P *ᵥ v) := by rw [heig]
      _ = (P * P) *ᵥ v := by rw [mulVec_mulVec]
      _ = P *ᵥ v := by rw [hP]
      _ = μ • v := heig
  have hzero : (μ * (μ - 1)) • v = 0 := by
    have hsub : (μ * μ - μ) • v = 0 := by
      rw [sub_smul, hsq, sub_self]
    simpa [mul_sub, mul_one] using hsub
  rcases smul_eq_zero.mp hzero with hmul | hv0
  · rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · exact (hv hv0).elim

/-- **Eigenvalues of `E_G` under the Remark-1 simplification**: when `\hat{R}\hat{A}\hat{P}` is
invertible and `M_G⁻¹ = \hat{P}(\hat{R}\hat{A}\hat{P})⁻¹\hat{R}`, every eigenvalue of
`E_G = I - M_G⁻¹ \hat{A}` lies in `{0, 1}`. -/
theorem spectrum_errorPropMatrix_petrovGalerkin_subset {Fine Coarse K : Type*}
    [Fintype Fine] [DecidableEq Fine] [Fintype Coarse] [DecidableEq Coarse] [Field K]
    {R_hat : Matrix Coarse Fine K} {A_hat : Matrix Fine Fine K} {P_hat : Matrix Fine Coarse K}
    (hAc : IsUnit (Matrix.amgCoarseMatrix R_hat A_hat P_hat)) :
    spectrum K (errorPropMatrix A_hat (globalPrecondInv R_hat A_hat P_hat)) ⊆ ({0, 1} : Set K) :=
  spectrum_subset_zero_one_of_isIdempotent (isIdempotent_errorPropMatrix_petrovGalerkin hAc)

private lemma mem_spectrum_map_fin_two_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔
      (z - M 0 0) * (z - M 1 1) - M 0 1 * M 1 0 = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.det_fin_two]
  simp only [Matrix.algebraMap_eq_diagonal, Matrix.sub_apply, Matrix.diagonal_apply,
    Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, Matrix.map_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  have hring : (z - (algebraMap ℝ ℂ) (M 0 0)) * (z - (algebraMap ℝ ℂ) (M 1 1)) -
      (0 - (algebraMap ℝ ℂ) (M 0 1)) * (0 - (algebraMap ℝ ℂ) (M 1 0)) =
      (z - M 0 0) * (z - M 1 1) - M 0 1 * M 1 0 := by
    change (z - M 0 0) * (z - M 1 1) - (0 - M 0 1) * (0 - M 1 0) =
      (z - M 0 0) * (z - M 1 1) - M 0 1 * M 1 0
    ring
  exact iff_of_eq (congr_arg (· = 0) hring)

/-- **Non-normal spectral-radius amplification witness (`5a_PrecSteady.tex:67`)**: there exist
non-normal real `2 × 2` matrices `E_G` (an oblique projection with complex spectrum `⊆ {0, 1}`)
and `E_L` (with complex spectrum `⊆ {z | ‖z‖ < 1}`), such that `E = E_L E_G` has an eigenvalue
`5/2` strictly outside the closed unit disk (`1 < ‖(5/2 : ℂ)‖`). -/
theorem exists_nonNormal_errorProp_spectrum_outside_unitDisk :
    ∃ E_G E_L : Matrix (Fin 2) (Fin 2) ℝ,
      E_G * E_G = E_G ∧
      E_G * E_Gᵀ ≠ E_Gᵀ * E_G ∧
      E_L * E_Lᵀ ≠ E_Lᵀ * E_L ∧
      spectrum ℂ (E_G.map (algebraMap ℝ ℂ)) ⊆ ({0, 1} : Set ℂ) ∧
      (∀ z ∈ spectrum ℂ (E_L.map (algebraMap ℝ ℂ)), ‖z‖ < 1) ∧
      ∃ z ∈ spectrum ℂ ((E_L * E_G).map (algebraMap ℝ ℂ)), 1 < ‖z‖ := by
  let E_G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 4
    | 1, 0 => 0
    | 1, 1 => 0
  let E_L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (1 / 2 : ℝ)
    | 0, 1 => 0
    | 1, 0 => (1 / 2 : ℝ)
    | 1, 1 => (1 / 2 : ℝ)
  have hEG_idem : E_G * E_G = E_G := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E_G, Matrix.mul_apply, Fin.sum_univ_two]
  have hEG_nonNormal : E_G * E_Gᵀ ≠ E_Gᵀ * E_G := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [E_G, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hEL_nonNormal : E_L * E_Lᵀ ≠ E_Lᵀ * E_L := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [E_L, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hEG_spec : spectrum ℂ (E_G.map (algebraMap ℝ ℂ)) ⊆ ({0, 1} : Set ℂ) := by
    refine spectrum_subset_zero_one_of_isIdempotent ?_
    rw [← Matrix.map_mul, hEG_idem]
  have hEL_spec : ∀ z ∈ spectrum ℂ (E_L.map (algebraMap ℝ ℂ)), ‖z‖ < 1 := by
    intro z hz
    rw [mem_spectrum_map_fin_two_iff] at hz
    simp only [E_L, Matrix.of_apply, Fin.isValue, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_one, Complex.ofReal_zero, zero_mul, sub_zero, mul_self_eq_zero,
      sub_eq_zero] at hz
    rw [hz]; norm_num
  have hprod_eig : (5 / 2 : ℂ) ∈ spectrum ℂ ((E_L * E_G).map (algebraMap ℝ ℂ)) := by
    rw [mem_spectrum_map_fin_two_iff]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, E_L, E_G, Matrix.of_apply, Fin.isValue]
    push_cast; ring
  refine ⟨E_G, E_L, hEG_idem, hEG_nonNormal, hEL_nonNormal, hEG_spec, hEL_spec,
    (5 / 2 : ℂ), hprod_eig, by norm_num⟩

/-- **Monolithic two-level spectral-radius amplification witness (`5a_PrecSteady.tex:67`)**:
there exist an invertible `2 × 2` system matrix `A_hat`, coarse transfer operators `R_hat`,
`P_hat` with invertible `R_hat * A_hat * P_hat`, and subdomain restrictions `R_sub` such that the
Petrov–Galerkin global error-propagation matrix
`E_G = errorPropMatrix A_hat (globalPrecondInv R_hat A_hat P_hat)` is idempotent with spectrum in
`{0, 1}`, the Galerkin additive-Schwarz smoother error-propagation matrix
`E_L = errorPropMatrix A_hat (galerkinAdditiveSchwarzInv A_hat R_sub)` has spectrum strictly inside
the open unit disk, yet their product `E_L * E_G` has a complex eigenvalue `4/3` with norm `> 1`. -/
theorem exists_monolithic_errorProp_spectrum_outside_unitDisk :
    ∃ (A_hat : Matrix (Fin 2) (Fin 2) ℝ)
      (R_hat : Matrix (Fin 1) (Fin 2) ℝ)
      (P_hat : Matrix (Fin 2) (Fin 1) ℝ)
      (R_sub : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ),
      IsUnit A_hat ∧
      IsUnit (Matrix.amgCoarseMatrix R_hat A_hat P_hat) ∧
      let E_G := errorPropMatrix A_hat (globalPrecondInv R_hat A_hat P_hat)
      let E_L := errorPropMatrix A_hat (galerkinAdditiveSchwarzInv A_hat R_sub)
      E_G * E_G = E_G ∧
      spectrum ℂ (E_G.map (algebraMap ℝ ℂ)) ⊆ ({0, 1} : Set ℂ) ∧
      (∀ z ∈ spectrum ℂ (E_L.map (algebraMap ℝ ℂ)), ‖z‖ < 1) ∧
      ∃ z ∈ spectrum ℂ ((E_L * E_G).map (algebraMap ℝ ℂ)), 1 < ‖z‖ := by
  let A_hat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then 2 else if i = 0 then 8 else 0
  let R_hat : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let P_hat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  let R_sub : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ :=
    fun s ↦ Matrix.of fun _ j ↦ if j = s then 1 else 0
  have hA_unit : IsUnit A_hat :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_fin_two]; simp [A_hat])
  have hAc_mul_inv : Matrix.amgCoarseMatrix R_hat A_hat P_hat *
      (Matrix.of fun (_ _ : Fin 1) ↦ (-1 / 6 : ℝ)) = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.amgCoarseMatrix_def, R_hat, A_hat, P_hat, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hAc_inv : (Matrix.amgCoarseMatrix R_hat A_hat P_hat)⁻¹ =
      Matrix.of fun (_ _ : Fin 1) ↦ (-1 / 6 : ℝ) :=
    Matrix.inv_eq_right_inv hAc_mul_inv
  have hAc_unit : IsUnit (Matrix.amgCoarseMatrix R_hat A_hat P_hat) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_exists_inv.mpr ⟨_, by rw [← Matrix.det_mul, hAc_mul_inv, Matrix.det_one]⟩)
  set E_G := errorPropMatrix A_hat (globalPrecondInv R_hat A_hat P_hat)
  have hEG_idem : E_G * E_G = E_G := isIdempotent_errorPropMatrix_petrovGalerkin hAc_unit
  have hEG_spec : spectrum ℂ (E_G.map (algebraMap ℝ ℂ)) ⊆ ({0, 1} : Set ℂ) := by
    refine spectrum_subset_zero_one_of_isIdempotent ?_
    rw [← Matrix.map_mul, hEG_idem]
  have hEG_eq : E_G = Matrix.of fun i _ ↦ if i = 0 then (4 / 3 : ℝ) else (-1 / 3 : ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
    · simp [E_G, errorPropMatrix_def, globalPrecondInv_def, Matrix.amgCoarseCorrection_def,
        hAc_inv, P_hat, R_hat, A_hat, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
  have hloc_inv : ∀ s : Fin 2,
      (Matrix.amgCoarseMatrix (R_sub s) A_hat (R_sub s)ᵀ)⁻¹ =
        Matrix.of fun (_ _ : Fin 1) ↦ (1 / 2 : ℝ) := by
    intro s; refine Matrix.inv_eq_right_inv ?_
    fin_cases s <;>
    · ext i j; fin_cases i; fin_cases j
      simp [Matrix.amgCoarseMatrix_def, R_sub, A_hat, Matrix.mul_apply, Fin.sum_univ_two]
  set E_L := errorPropMatrix A_hat (galerkinAdditiveSchwarzInv A_hat R_sub)
  have hEL_eq : E_L = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (-4 : ℝ) else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [E_L, errorPropMatrix_def, galerkinAdditiveSchwarzInv_def,
        Matrix.additiveSchwarzPrecondInv_def, hloc_inv] <;>
      simp [R_sub, A_hat, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hEL_spec : ∀ z ∈ spectrum ℂ (E_L.map (algebraMap ℝ ℂ)), ‖z‖ < 1 := by
    intro z hz
    rw [mem_spectrum_map_fin_two_iff] at hz
    simp only [hEL_eq, Matrix.of_apply, Fin.isValue, true_and, false_and, ↓reduceIte,
      one_ne_zero, zero_ne_one, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_ofNat,
      sub_zero, mul_zero, mul_self_eq_zero] at hz
    rw [hz]; norm_num
  have hprod_eig : (4 / 3 : ℂ) ∈ spectrum ℂ ((E_L * E_G).map (algebraMap ℝ ℂ)) := by
    rw [mem_spectrum_map_fin_two_iff]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hEL_eq, hEG_eq, Matrix.of_apply,
      Fin.isValue, true_and, false_and, ↓reduceIte, one_ne_zero, zero_ne_one]
    push_cast; ring
  exact ⟨A_hat, R_hat, P_hat, R_sub, hA_unit, hAc_unit, hEG_idem, hEG_spec, hEL_spec,
    (4 / 3 : ℂ), hprod_eig, by norm_num⟩

/-- **Spectral-radius reduction witness (`5a_PrecSteady.tex:67`)**: there exist real `2 × 2`
matrices `E_G` (having an eigenvalue `2` outside the unit disk) and `E_L` (with complex spectrum
inside the open unit disk) such that every complex eigenvalue of `E_L * E_G` lies strictly inside
the open unit disk. -/
theorem exists_errorProp_spectrum_inside_unitDisk_of_outer_EG :
    ∃ E_G E_L : Matrix (Fin 2) (Fin 2) ℝ,
      (∃ z ∈ spectrum ℂ (E_G.map (algebraMap ℝ ℂ)), 1 < ‖z‖) ∧
      (∀ z ∈ spectrum ℂ (E_L.map (algebraMap ℝ ℂ)), ‖z‖ < 1) ∧
      (∀ z ∈ spectrum ℂ ((E_L * E_G).map (algebraMap ℝ ℂ)), ‖z‖ < 1) := by
  let E_G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 0
  let E_L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (1 / 4 : ℝ)
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => (1 / 2 : ℝ)
  have hEG_two : (2 : ℂ) ∈ spectrum ℂ (E_G.map (algebraMap ℝ ℂ)) := by
    intro hunit
    have hdet_unit := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hdet0 : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (2 : ℂ) -
        E_G.map (algebraMap ℝ ℂ)).det = 0 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.algebraMap_eq_diagonal, Matrix.sub_apply, Matrix.diagonal_apply,
        Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, Matrix.map_apply, E_G,
        Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
      push_cast
      ring
    exact hdet_unit.ne_zero hdet0
  have hEL_spec : ∀ z ∈ spectrum ℂ (E_L.map (algebraMap ℝ ℂ)), ‖z‖ < 1 := by
    intro z hz
    have hdet0 : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z -
        E_L.map (algebraMap ℝ ℂ)).det = 0 := by
      by_contra hne
      exact hz ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne))
    have hdet_eval : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z -
        E_L.map (algebraMap ℝ ℂ)).det = (z - (1 / 4 : ℂ)) * (z - (1 / 2 : ℂ)) := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.algebraMap_eq_diagonal, Matrix.sub_apply, Matrix.diagonal_apply,
        Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, Matrix.map_apply, E_L,
        Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
      push_cast
      ring
    rw [hdet_eval, mul_eq_zero] at hdet0
    rcases hdet0 with h1 | h2
    · rw [sub_eq_zero.mp h1]; norm_num
    · rw [sub_eq_zero.mp h2]; norm_num
  have hprod_spec : ∀ z ∈ spectrum ℂ ((E_L * E_G).map (algebraMap ℝ ℂ)), ‖z‖ < 1 := by
    intro z hz
    have hdet0 : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z -
        (E_L * E_G).map (algebraMap ℝ ℂ)).det = 0 := by
      by_contra hne
      exact hz ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne))
    have hdet_eval : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z -
        (E_L * E_G).map (algebraMap ℝ ℂ)).det = (z - (1 / 2 : ℂ)) * z := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.algebraMap_eq_diagonal, Matrix.sub_apply, Matrix.diagonal_apply,
        Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, Matrix.map_apply,
        Matrix.mul_apply, Fin.sum_univ_two, E_L, E_G, Matrix.of_apply, Fin.isValue, ↓reduceIte,
        zero_ne_one, one_ne_zero]
      push_cast
      ring
    rw [hdet_eval, mul_eq_zero] at hdet0
    rcases hdet0 with h1 | h2
    · rw [sub_eq_zero.mp h1]; norm_num
    · rw [h2]; norm_num
  exact ⟨E_G, E_L, ⟨(2 : ℂ), hEG_two, by norm_num⟩, hEL_spec, hprod_spec⟩

/-- **Monolithic two-level spectral-radius reduction witness (`5a_PrecSteady.tex:67`)**:
there exist invertible `2 × 2` matrices `A_hat` and `A_prec`, coarse transfer operators `R_hat`,
`P_hat` with invertible `R_hat * A_prec * P_hat`, and subdomain restrictions `R_sub` such that the
global error-propagation matrix
`E_G = errorPropMatrix A_hat (globalPrecondInv R_hat A_prec P_hat)` has an eigenvalue `-5/3`
strictly outside the unit disk (`1 < ‖(-5/3 : ℂ)‖`), the Galerkin additive-Schwarz smoother
error-propagation matrix `E_L = errorPropMatrix A_hat (galerkinAdditiveSchwarzInv A_hat R_sub)`
has spectrum `{±1/2}` strictly inside the open unit disk, and every complex eigenvalue of the
monolithic product `E_L * E_G` lies strictly inside the open unit disk (specifically in
`{-1/2, -5/6}`). -/
theorem exists_monolithic_errorProp_spectrum_inside_unitDisk_of_mismatched_MG :
    ∃ (A_hat A_prec : Matrix (Fin 2) (Fin 2) ℝ)
      (R_hat : Matrix (Fin 1) (Fin 2) ℝ)
      (P_hat : Matrix (Fin 2) (Fin 1) ℝ)
      (R_sub : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ),
      IsUnit A_hat ∧
      IsUnit A_prec ∧
      IsUnit (Matrix.amgCoarseMatrix R_hat A_prec P_hat) ∧
      let E_G := errorPropMatrix A_hat (globalPrecondInv R_hat A_prec P_hat)
      let E_L := errorPropMatrix A_hat (galerkinAdditiveSchwarzInv A_hat R_sub)
      (∃ z ∈ spectrum ℂ (E_G.map (algebraMap ℝ ℂ)), 1 < ‖z‖) ∧
      (∀ z ∈ spectrum ℂ (E_L.map (algebraMap ℝ ℂ)), ‖z‖ < 1) ∧
      (∀ z ∈ spectrum ℂ ((E_L * E_G).map (algebraMap ℝ ℂ)), ‖z‖ < 1) := by
  let A_hat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then 2 else 1
  let A_prec : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (3 / 8 : ℝ) else 0
  let R_hat : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let P_hat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  let R_sub : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ :=
    fun s ↦ Matrix.of fun _ j ↦ if j = s then 1 else 0
  have hA_unit : IsUnit A_hat :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_fin_two]; simp [A_hat]; norm_num)
  have hAprec_unit : IsUnit A_prec :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_fin_two]; simp [A_prec])
  have hAc_mul_inv : Matrix.amgCoarseMatrix R_hat A_prec P_hat *
      (Matrix.of fun (_ _ : Fin 1) ↦ (8 / 3 : ℝ)) = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.amgCoarseMatrix_def, R_hat, A_prec, P_hat, Matrix.mul_apply, Fin.sum_univ_two]
  have hAc_inv : (Matrix.amgCoarseMatrix R_hat A_prec P_hat)⁻¹ =
      Matrix.of fun (_ _ : Fin 1) ↦ (8 / 3 : ℝ) :=
    Matrix.inv_eq_right_inv hAc_mul_inv
  have hAc_unit : IsUnit (Matrix.amgCoarseMatrix R_hat A_prec P_hat) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_exists_inv.mpr ⟨_, by rw [← Matrix.det_mul, hAc_mul_inv, Matrix.det_one]⟩)
  set E_G := errorPropMatrix A_hat (globalPrecondInv R_hat A_prec P_hat)
  have hEG_eq : E_G = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (-13 / 3 : ℝ)
      | 0, 1 => (-8 / 3 : ℝ)
      | 1, 0 => (16 / 3 : ℝ)
      | 1, 1 => (11 / 3 : ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
    · simp [E_G, errorPropMatrix_def, globalPrecondInv_def, Matrix.amgCoarseCorrection_def,
        hAc_inv, P_hat, R_hat, A_hat, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
  have hEG_eig : (-5 / 3 : ℂ) ∈ spectrum ℂ (E_G.map (algebraMap ℝ ℂ)) := by
    rw [mem_spectrum_map_fin_two_iff, hEG_eq]
    simp only [Matrix.of_apply, Fin.isValue]
    push_cast; ring
  have hloc_inv : ∀ s : Fin 2,
      (Matrix.amgCoarseMatrix (R_sub s) A_hat (R_sub s)ᵀ)⁻¹ =
        Matrix.of fun (_ _ : Fin 1) ↦ (1 / 2 : ℝ) := by
    intro s; refine Matrix.inv_eq_right_inv ?_
    fin_cases s <;>
    · ext i j; fin_cases i; fin_cases j
      simp [Matrix.amgCoarseMatrix_def, R_sub, A_hat, Matrix.mul_apply, Fin.sum_univ_two]
  set E_L := errorPropMatrix A_hat (galerkinAdditiveSchwarzInv A_hat R_sub)
  have hEL_eq : E_L = Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else (-1 / 2 : ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [E_L, errorPropMatrix_def, galerkinAdditiveSchwarzInv_def,
        Matrix.additiveSchwarzPrecondInv_def, hloc_inv]
      simp [R_sub, A_hat, Matrix.mul_apply, Fin.sum_univ_two, neg_div, one_div]
  have hEL_spec : ∀ z ∈ spectrum ℂ (E_L.map (algebraMap ℝ ℂ)), ‖z‖ < 1 := by
    intro z hz
    rw [mem_spectrum_map_fin_two_iff, hEL_eq] at hz
    have hfac : (z - (1 / 2 : ℂ)) * (z + (1 / 2 : ℂ)) = 0 := by
      have hz' : (z - ((0 : ℝ) : ℂ)) * (z - ((0 : ℝ) : ℂ)) -
          ((-1 / 2 : ℝ) : ℂ) * ((-1 / 2 : ℝ) : ℂ) = 0 := by
        simpa [Matrix.of_apply] using hz
      calc (z - (1 / 2 : ℂ)) * (z + (1 / 2 : ℂ))
          = (z - ((0 : ℝ) : ℂ)) * (z - ((0 : ℝ) : ℂ)) -
              ((-1 / 2 : ℝ) : ℂ) * ((-1 / 2 : ℝ) : ℂ) := by
            push_cast; ring
        _ = 0 := hz'
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rw [sub_eq_zero.mp h1]; norm_num
    · rw [add_eq_zero_iff_eq_neg.mp h2]; norm_num
  have hprod_spec : ∀ z ∈ spectrum ℂ ((E_L * E_G).map (algebraMap ℝ ℂ)), ‖z‖ < 1 := by
    intro z hz
    rw [mem_spectrum_map_fin_two_iff] at hz
    have hfac : (z + (1 / 2 : ℂ)) * (z + (5 / 6 : ℂ)) = 0 := by
      have hz' : (z - (algebraMap ℝ ℂ) ((E_L * E_G) 0 0)) *
          (z - (algebraMap ℝ ℂ) ((E_L * E_G) 1 1)) -
          (algebraMap ℝ ℂ) ((E_L * E_G) 0 1) *
          (algebraMap ℝ ℂ) ((E_L * E_G) 1 0) = 0 := hz
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hEL_eq, hEG_eq, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero] at hz'
      calc (z + (1 / 2 : ℂ)) * (z + (5 / 6 : ℂ))
          = (z - (algebraMap ℝ ℂ) ((0 : ℝ) * (-13 / 3) + (-1 / 2) * (16 / 3))) *
              (z - (algebraMap ℝ ℂ) ((-1 / 2) * (-8 / 3) + (0 : ℝ) * (11 / 3))) -
              (algebraMap ℝ ℂ) ((0 : ℝ) * (-8 / 3) + (-1 / 2) * (11 / 3)) *
              (algebraMap ℝ ℂ) ((-1 / 2) * (-13 / 3) + (0 : ℝ) * (16 / 3)) := by
            push_cast; ring
        _ = 0 := hz'
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rw [add_eq_zero_iff_eq_neg.mp h1]; norm_num
    · rw [add_eq_zero_iff_eq_neg.mp h2]; norm_num
  exact ⟨A_hat, A_prec, R_hat, P_hat, R_sub, hA_unit, hAprec_unit, hAc_unit,
    ⟨(-5 / 3 : ℂ), hEG_eig, by norm_num⟩, hEL_spec, hprod_spec⟩

/-- **Euclidean-contractive contrast**: if both `E_L` and `E_G` are contractive in the Euclidean
norm (as holds whenever `E_L` and `E_G` are normal matrices with spectra in the closed unit disk),
then every eigenvector eigenvalue `μ` of `E_L * E_G` satisfies `‖μ‖ ≤ 1`. -/
theorem norm_eigenvalue_le_one_of_contractive_mul {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] {E_L E_G : Matrix I I 𝕜}
    (hL : ∀ v : EuclideanSpace 𝕜 I, ‖E_L.toEuclideanLin v‖ ≤ ‖v‖)
    (hG : ∀ v : EuclideanSpace 𝕜 I, ‖E_G.toEuclideanLin v‖ ≤ ‖v‖)
    {μ : 𝕜} {v : EuclideanSpace 𝕜 I} (hv : v ≠ 0)
    (heig : (E_L * E_G).toEuclideanLin v = μ • v) :
    ‖μ‖ ≤ 1 := by
  have hmul : (E_L * E_G).toEuclideanLin v = E_L.toEuclideanLin (E_G.toEuclideanLin v) :=
    WithLp.ofLp_injective 2 (by
      change (E_L * E_G) *ᵥ v.ofLp = E_L *ᵥ (E_G *ᵥ v.ofLp)
      rw [mulVec_mulVec])
  have hle : ‖μ‖ * ‖v‖ ≤ 1 * ‖v‖ := by
    calc ‖μ‖ * ‖v‖ = ‖μ • v‖ := (norm_smul μ v).symm
      _ = ‖(E_L * E_G).toEuclideanLin v‖ := by rw [heig]
      _ = ‖E_L.toEuclideanLin (E_G.toEuclideanLin v)‖ := by rw [hmul]
      _ ≤ ‖E_G.toEuclideanLin v‖ := hL _
      _ ≤ ‖v‖ := hG v
      _ = 1 * ‖v‖ := (one_mul _).symm
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hv)

end SpectralProperties

end Papers.arxiv_2510_22077
