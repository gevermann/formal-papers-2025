module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius Herb, Felix Fritzen, "Accelerating
   Conjugate Gradient Solvers for Homogenization Problems with Unitary Neural Operators",
   arXiv:2508.02681, https://arxiv.org/abs/2508.02681v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSubspaceCorrection.PreconditionedCG
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Iterative Solvers, Preconditioned Conjugate Gradients, and FANS for Parametric PDEs

Formalization of Section 3 (and Section 6.1 iteration bound) of Julius Herb and Felix Fritzen,
*Accelerating Conjugate Gradient Solvers for Homogenization Problems with Unitary Neural Operators*
(`arXiv:2508.02681v2`, 2026-02-04), under standard Lean axioms.

## Main declarations
* `galerkinRhs`, `galerkinWeakForm_iff_mulVec_eq`, `galerkinStiffness_isSymm_posDef_existsUnique`.
* `precLinearSystem_iff`, `precLinearSystem_one`, `jacobiPrecond`, `posDef_jacobiPrecond`,
  `jacobiPrecond_mul_self_diag`.
* `PCGState`, `pcgInit`, `pcgStep`, `pcgRunIter`, `pcgRunTol`, `pcgRunTol_res_le_iff_forall_abs_le`,
  `toLp_pcgRunIter_sol_eq_pcgIterate`, `pcgRunIter_sol_eq_of_card_le`,
  `norm_pcgRunTol_res_le_of_card_le`.
* `cgRate`, `cgItersEst`, `spectralCond_eq_l2CondNumber`, `energyNorm_pcgRunIter_sub_le`,
  `two_mul_cgRate_pow_le_of_cgItersEst_le`, `cholesky_splitPrecond_posDef_and_spectrum_eq`,
  `exists_cholesky_transpose_order_counterexample`.
* `lippmannPerturbation`, `lippmannIterStep`, `moulinecSuquetStep2D`, `fansPrecond2D`,
  `fansPrecond2DLin`, `fansPrecondMatrix2D`, `fansPrecondMatrix2D_mulVec_uncurry`.

## Source correspondence
* `main.tex` (`arXiv:2508.02681v2`, 2026-02-04):
  * , , :
    `galerkinRhs`, `galerkinWeakForm_iff_mulVec_eq`, `galerkinStiffness_isSymm_posDef_existsUnique`.
  * , , , ,
    , : `precLinearSystem_iff`–`cgItersEst`,
    `spectralCond_eq_l2CondNumber`–`exists_cholesky_transpose_order_counterexample`.
  * , –,
    –:
    `lippmannPerturbation`–`fansPrecond2D_eq_sum_circConv2D`.

## Formalization Notes
* Section 3.2, line 1078 (`arXiv:2508.02681v2`): for `P = L * Lᵀ`, the congruent matrix sharing the
  spectrum of `P * A` is `Lᵀ * A * L` (`cholesky_splitPrecond_posDef_and_spectrum_eq`), whereas
  `L * A * Lᵀ` can differ in trace, characteristic polynomial, and spectrum
  (`exists_cholesky_transpose_order_counterexample`).
-/

public section
namespace Papers.arxiv_2508_02681
open scoped BigOperators InnerProductSpace Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-! ### Section 3.1: Galerkin Finite Element Discretization -/

section GalerkinDiscretization
variable {I V : Type*} [AddCommGroup V] [Module ℝ V]
/-- Discrete Galerkin right-hand-side vector `f_i = l(φ_i)` for `l : V →ₗ[ℝ] ℝ` and `φ : I → V`. -/
def galerkinRhs (l : V →ₗ[ℝ] ℝ) (φ : I → V) : I → ℝ := fun i ↦ l (φ i)
theorem galerkinRhs_def (l : V →ₗ[ℝ] ℝ) (φ : I → V) : galerkinRhs l φ = fun i ↦ l (φ i) := by rfl
@[simp, grind =] theorem galerkinRhs_apply (l : V →ₗ[ℝ] ℝ) (φ : I → V) (i : I) :
    galerkinRhs l φ i = l (φ i) := by rfl
/-- Equivalence between the discrete Galerkin problem on `Submodule.span ℝ (Set.range φ)` and
`Matrix.galerkinStiffness a φ *ᵥ u = galerkinRhs l φ`. -/
theorem galerkinWeakForm_iff_mulVec_eq [Fintype I] (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (l : V →ₗ[ℝ] ℝ)
    (φ : I → V) (u : I → ℝ) :
    (∀ w ∈ Submodule.span ℝ (Set.range φ), a (∑ j, u j • φ j) w = l w) ↔
      Matrix.galerkinStiffness a φ *ᵥ u = galerkinRhs l φ := by
  refine ⟨fun hw ↦ funext fun i ↦ ?_, fun hEq w hw ↦ ?_⟩
  · rw [Matrix.mulVec_galerkinStiffness_apply, galerkinRhs_apply]
    exact hw (φ i) (Submodule.subset_span ⟨i, rfl⟩)
  · refine Submodule.span_induction (fun _ ⟨i, hφ⟩ ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
      (fun c x _ hx ↦ by rw [map_smul, map_smul, hx]) hw
    subst hφ; simpa [Matrix.mulVec_galerkinStiffness_apply] using congr_fun hEq i
end GalerkinDiscretization

section CoerciveGalerkin
variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- For symmetric coercive `a` on `V` and linearly independent `φ : I → V`,
`Matrix.galerkinStiffness a φ` is symmetric positive definite and uniquely solvable. -/
theorem galerkinStiffness_isSymm_posDef_existsUnique {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (l : V →ₗ[ℝ] ℝ)
    {φ : I → V} (hli : LinearIndependent ℝ φ) (hsym : ∀ u v : V, a u v = a v u) {α : ℝ}
    (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) :
    (Matrix.galerkinStiffness a φ).IsSymm ∧ (Matrix.galerkinStiffness a φ).PosDef ∧
      ∃! u : I → ℝ, Matrix.galerkinStiffness a φ *ᵥ u = galerkinRhs l φ := by
  classical
  have hPD := Matrix.posDef_galerkinStiffness hli (fun u _ v _ ↦ hsym u v) hα (fun w _ ↦ hcoer w)
  have hdet := (Matrix.galerkinStiffness a φ).isUnit_iff_isUnit_det.mp hPD.isUnit
  refine ⟨Matrix.isSymm_galerkinStiffness φ hsym, hPD,
    (Matrix.galerkinStiffness a φ)⁻¹ *ᵥ galerkinRhs l φ, ?_, fun u hu ↦ ?_⟩
  · dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · rw [← hu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
end CoerciveGalerkin

/-! ### Section 3.2: Left Preconditioning and Jacobi Preconditioner -/

section PreconditioningAndJacobi
/-- Left-preconditioned system equivalence `(P * A) *ᵥ u = P *ᵥ f ↔ A *ᵥ u = f` for `P > 0`. -/
theorem precLinearSystem_iff {I : Type*} [Fintype I] {A P : Matrix I I ℝ} (hP : P.PosDef)
    (f u : I → ℝ) : (P * A) *ᵥ u = P *ᵥ f ↔ A *ᵥ u = f := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← Matrix.mulVec_mulVec, h]⟩
  rw [← Matrix.mulVec_mulVec] at h; by_contra hne
  have hpos := hP.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [Matrix.mulVec_sub, h, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
/-- Unpreconditioned specialization `P = 1` of the left-preconditioned system. -/
theorem precLinearSystem_one {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
    (f u : I → ℝ) : ((1 : Matrix I I ℝ) * A) *ᵥ u = (1 : Matrix I I ℝ) *ᵥ f ↔ A *ᵥ u = f := by
  rw [Matrix.one_mul, Matrix.one_mulVec]
section JacobiDefs
variable {I : Type*} [DecidableEq I] (A : Matrix I I ℝ)
/-- Jacobi diagonal preconditioner `P_Jac = diagonal (fun i ↦ (A i i)⁻¹)`. -/
noncomputable def jacobiPrecond : Matrix I I ℝ := Matrix.diagonal fun i ↦ (A i i)⁻¹
theorem jacobiPrecond_def : jacobiPrecond A = Matrix.diagonal fun i ↦ (A i i)⁻¹ := by rfl
@[simp, grind =] theorem jacobiPrecond_apply_same (i : I) :
    jacobiPrecond A i i = (A i i)⁻¹ := by simp [jacobiPrecond_def]
/-- Piecewise entry formula `(P_Jac)_{ij} = if i = j then 1 / A_{ij} else 0`. -/
theorem jacobiPrecond_apply_ite (i j : I) :
    jacobiPrecond A i j = if i = j then 1 / A i j else 0 := by
  by_cases hij : i = j <;> simp [jacobiPrecond_def, hij, one_div]
/-- Symmetry of `jacobiPrecond A`. -/
theorem isSymm_jacobiPrecond : (jacobiPrecond A).IsSymm := Matrix.isSymm_diagonal _
end JacobiDefs
/-- Strict positivity of every diagonal entry `A i i` of a real positive definite matrix `A`. -/
theorem posDef_diag_pos {I : Type*} [Finite I] {A : Matrix I I ℝ} (hA : A.PosDef) (i : I) :
    0 < A i i := by
  cases nonempty_fintype I; classical
  have he : (Pi.single i (1 : ℝ) : I → ℝ) ≠ 0 := fun h0 ↦ by simpa using congr_fun h0 i
  simpa [Matrix.mulVec_single, mul_one] using hA.dotProduct_mulVec_pos he
/-- For positive definite `A`, `jacobiPrecond A` is symmetric positive definite. -/
theorem posDef_jacobiPrecond {I : Type*} [Finite I] [DecidableEq I] {A : Matrix I I ℝ}
    (hA : A.PosDef) : (jacobiPrecond A).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun i ↦ inv_pos.mpr (posDef_diag_pos hA i)
/-- Unit-diagonal scaling of Jacobi preconditioning: `(jacobiPrecond A * A) i i = 1`. -/
@[simp] theorem jacobiPrecond_mul_self_diag {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) (i : I) : (jacobiPrecond A * A) i i = 1 := by
  rw [jacobiPrecond_def, Matrix.diagonal_mul, inv_mul_cancel₀ (posDef_diag_pos hA i).ne']
end PreconditioningAndJacobi

/-! ### Section 3.2: Algorithm 1 — Hestenes–Stiefel PCG State, Recurrence, and Krylov Optimality -/

/-- Algorithmic state `(sol, res, searchDir, gamma)` of the Hestenes–Stiefel PCG loop. -/
@[ext] structure PCGState (I : Type*) where
  /-- Approximate solution `u`, residual `r = f - A u`, search direction `d`, and `γ = r ⬝ᵥ P r`. -/
  sol : I → ℝ
  /-- Current residual vector `r = f - A u`. -/
  res : I → ℝ
  /-- Current `A`-conjugate search direction vector `d`. -/
  searchDir : I → ℝ
  /-- Stored preconditioned residual inner product `γ`. -/
  gamma : ℝ

section PCGRecurrence
variable {I : Type*} [Fintype I]
section Trajectories
variable (A P : Matrix I I ℝ) (f u₀ : I → ℝ)
/-- Initialization state `(u₀, f - A *ᵥ u₀, 0, 1)` prior to the PCG loop. -/
def pcgInit : PCGState I := ⟨u₀, f - A *ᵥ u₀, 0, 1⟩
theorem pcgInit_def : pcgInit A f u₀ = ⟨u₀, f - A *ᵥ u₀, 0, 1⟩ := by rfl
@[simp, grind =] theorem pcgInit_sol : (pcgInit A f u₀).sol = u₀ := by rfl
@[simp, grind =] theorem pcgInit_res : (pcgInit A f u₀).res = f - A *ᵥ u₀ := by rfl
/-- Single Hestenes–Stiefel PCG iteration body updating `s`, `γ₁`, `d`, `p`, `α`, `r`, and `u`. -/
noncomputable def pcgStep (st : PCGState I) : PCGState I :=
  let s := P *ᵥ st.res; let γ₁ := st.res ⬝ᵥ s
  let d' := s + (γ₁ / st.gamma) • st.searchDir; let p := A *ᵥ d'
  ⟨st.sol + (γ₁ / (d' ⬝ᵥ p)) • d', st.res - (γ₁ / (d' ⬝ᵥ p)) • p, d', γ₁⟩
theorem pcgStep_def (st : PCGState I) : pcgStep A P st =
    let s := P *ᵥ st.res; let γ₁ := st.res ⬝ᵥ s; let d' := s + (γ₁ / st.gamma) • st.searchDir
    ⟨st.sol + (γ₁ / (d' ⬝ᵥ (A *ᵥ d'))) • d', st.res - (γ₁ / (d' ⬝ᵥ (A *ᵥ d'))) • (A *ᵥ d'),
      d', γ₁⟩ := by rfl
@[simp, grind =] theorem pcgStep_gamma (st : PCGState I) :
    (pcgStep A P st).gamma = st.res ⬝ᵥ (P *ᵥ st.res) := by rfl
@[simp, grind =] theorem pcgStep_searchDir (st : PCGState I) : (pcgStep A P st).searchDir =
    P *ᵥ st.res + ((st.res ⬝ᵥ (P *ᵥ st.res)) / st.gamma) • st.searchDir := by rfl
/-- Exact-arithmetic `m`-step PCG trajectory halting cleanly once the residual vanishes. -/
noncomputable def pcgRunIter : ℕ → PCGState I
  | 0 => pcgInit A f u₀
  | m + 1 => let st := pcgRunIter m; if ‖st.res‖ = 0 then st else pcgStep A P st
@[simp, grind =] theorem pcgRunIter_zero : pcgRunIter A P f u₀ 0 = pcgInit A f u₀ := by rfl
theorem pcgRunIter_succ (m : ℕ) : pcgRunIter A P f u₀ (m + 1) =
    if ‖(pcgRunIter A P f u₀ m).res‖ = 0 then pcgRunIter A P f u₀ m
    else pcgStep A P (pcgRunIter A P f u₀ m) := by rfl
theorem pcgRunIter_succ_of_res_eq_zero {m : ℕ} (h : (pcgRunIter A P f u₀ m).res = 0) :
    pcgRunIter A P f u₀ (m + 1) = pcgRunIter A P f u₀ m := by simp [pcgRunIter_succ, h]
theorem pcgRunIter_succ_of_res_ne_zero {m : ℕ} (h : (pcgRunIter A P f u₀ m).res ≠ 0) :
    pcgRunIter A P f u₀ (m + 1) = pcgStep A P (pcgRunIter A P f u₀ m) := by
  simp [pcgRunIter_succ, h]
private lemma pcgRunIter_step_fields {m : ℕ} (h : (pcgRunIter A P f u₀ m).res ≠ 0) :
    let st := pcgRunIter A P f u₀
    (st (m + 1)).gamma = (st m).res ⬝ᵥ (P *ᵥ (st m).res) ∧
      (st (m + 1)).searchDir =
        P *ᵥ (st m).res + ((st (m + 1)).gamma / (st m).gamma) • (st m).searchDir ∧
      (st (m + 1)).sol = (st m).sol + ((st (m + 1)).gamma /
        ((st (m + 1)).searchDir ⬝ᵥ (A *ᵥ (st (m + 1)).searchDir))) • (st (m + 1)).searchDir ∧
      (st (m + 1)).res = (st m).res - ((st (m + 1)).gamma /
        ((st (m + 1)).searchDir ⬝ᵥ (A *ᵥ (st (m + 1)).searchDir))) •
        (A *ᵥ (st (m + 1)).searchDir) := by
  intro st; have hs : st (m + 1) = pcgStep A P (st m) := pcgRunIter_succ_of_res_ne_zero A P f u₀ h
  have hγ : (st (m + 1)).gamma = (st m).res ⬝ᵥ (P *ᵥ (st m).res) := by rw [hs]; rfl
  have hd : (st (m + 1)).searchDir =
      P *ᵥ (st m).res + ((st (m + 1)).gamma / (st m).gamma) • (st m).searchDir := by
    conv_lhs => rw [hs, pcgStep_searchDir]
    rw [← hγ]
  refine ⟨hγ, hd, ?_, ?_⟩ <;> (conv_lhs => rw [hs]) <;> dsimp only [pcgStep] <;> rw [← hγ, ← hd]
/-- Tolerance-halting PCG trajectory executing `pcgStep A P` while `‖r‖_∞ > ε`. -/
noncomputable def pcgRunTol (ε : ℝ) : ℕ → PCGState I
  | 0 => pcgInit A f u₀
  | m + 1 => let st := pcgRunTol ε m; if ‖st.res‖ ≤ ε then st else pcgStep A P st
@[simp, grind =] theorem pcgRunTol_zero_step (ε : ℝ) :
    pcgRunTol A P f u₀ ε 0 = pcgInit A f u₀ := by rfl
theorem pcgRunTol_succ (ε : ℝ) (m : ℕ) : pcgRunTol A P f u₀ ε (m + 1) =
    if ‖(pcgRunTol A P f u₀ ε m).res‖ ≤ ε then pcgRunTol A P f u₀ ε m
    else pcgStep A P (pcgRunTol A P f u₀ ε m) := by rfl
/-- Stopping condition `‖r‖ ≤ ε` in `pcgRunTol` coincides with `∀ i, |r_i| ≤ ε` (`‖r‖_∞ ≤ ε`). -/
theorem pcgRunTol_res_le_iff_forall_abs_le {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) :
    ‖(pcgRunTol A P f u₀ ε m).res‖ ≤ ε ↔ ∀ i : I, |(pcgRunTol A P f u₀ ε m).res i| ≤ ε := by
  simpa only [Real.norm_eq_abs] using
    pi_norm_le_iff_of_nonneg (x := (pcgRunTol A P f u₀ ε m).res) hε
/-- Exact residual invariant `r^{(m)} = f - A u^{(m)}` for `pcgRunIter` at every step `m`. -/
theorem pcgRunIter_res_eq (m : ℕ) :
    (pcgRunIter A P f u₀ m).res = f - A *ᵥ (pcgRunIter A P f u₀ m).sol := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : (pcgRunIter A P f u₀ m).res = 0
    · rw [pcgRunIter_succ_of_res_eq_zero A P f u₀ h, ih]
    · obtain ⟨_, _, hsol, hres⟩ := pcgRunIter_step_fields A P f u₀ h
      rw [hres, hsol, ih, Matrix.mulVec_add, Matrix.mulVec_smul]; abel
/-- Stationarity of `pcgRunIter` for all `m ≥ k` once `(pcgRunIter A P f u₀ k).res = 0`. -/
theorem pcgRunIter_eq_of_res_eq_zero {k m : ℕ} (hk : (pcgRunIter A P f u₀ k).res = 0)
    (hkm : k ≤ m) : pcgRunIter A P f u₀ m = pcgRunIter A P f u₀ k := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [pcgRunIter_succ_of_res_eq_zero A P f u₀ (by rw [ih, hk]), ih]
end Trajectories
/-- Non-breakdown positivity for a single Hestenes–Stiefel PCG step when `A, P > 0`. -/
theorem pcgStep_nonbreakdown_pos {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef)
    {st : PCGState I} (hres : st.res ≠ 0) (hγ : 0 < st.gamma) (horth : st.res ⬝ᵥ st.searchDir = 0) :
    let γ₁ := st.res ⬝ᵥ (P *ᵥ st.res); let d' := (pcgStep A P st).searchDir
    0 < γ₁ ∧ 0 < γ₁ / st.gamma ∧ 0 < d' ⬝ᵥ (A *ᵥ d') ∧ 0 < γ₁ / (d' ⬝ᵥ (A *ᵥ d')) := by
  intro γ₁ d'; have hγ₁ : 0 < γ₁ := by simpa [γ₁, star_trivial] using hP.dotProduct_mulVec_pos hres
  have hrd' : st.res ⬝ᵥ d' = γ₁ := by
    dsimp only [d', γ₁]
    rw [pcgStep_searchDir, dotProduct_add, dotProduct_smul, horth, smul_eq_mul, mul_zero, add_zero]
  have hd'_ne : d' ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hrd'; exact hγ₁.ne hrd'
  have hd'Ad' : 0 < d' ⬝ᵥ (A *ᵥ d') := by simpa [star_trivial] using hA.dotProduct_mulVec_pos hd'_ne
  exact ⟨hγ₁, div_pos hγ₁ hγ, hd'Ad', div_pos hγ₁ hd'Ad'⟩
/-- Along `pcgRunIter`, `gamma` remains strictly positive for every `m : ℕ`. -/
theorem pcgRunIter_gamma_pos (A : Matrix I I ℝ) {P : Matrix I I ℝ} (hP : P.PosDef)
    (f u₀ : I → ℝ) (m : ℕ) : 0 < (pcgRunIter A P f u₀ m).gamma := by
  induction m with
  | zero => exact zero_lt_one
  | succ m ih =>
    rw [pcgRunIter_succ]; split_ifs with h0
    · exact ih
    · rw [pcgStep_gamma]; simpa [star_trivial] using
        hP.dotProduct_mulVec_pos (norm_ne_zero_iff.mp h0)
end PCGRecurrence

/-! ### Exact Equivalence Between Hestenes–Stiefel `pcgRunIter` and Krylov `Matrix.pcgIterate` -/

section PCGOrthogonality
private lemma krylovSubspace_succ_le {M : Type*} [AddCommGroup M] [Module ℝ M]
    {f : Module.End ℝ M} {v : M} {k : ℕ} {W : Submodule ℝ M} (hv : v ∈ W)
    (hmap : (f.krylovSubspace v k).map f ≤ W) : f.krylovSubspace v (k + 1) ≤ W := by
  rw [Module.End.krylovSubspace_def, Submodule.span_le]; rintro _ ⟨_ | j, hj, rfl⟩
  · simpa using hv
  · dsimp only; rw [pow_succ', _root_.mul_apply_eq_comp]
    exact hmap (Submodule.mem_map_of_mem
      (f.pow_apply_mem_krylovSubspace v (Nat.lt_of_succ_lt_succ hj)))

variable {I : Type*} [Fintype I]
private lemma preRes_mem_krylov_succ (A P : Matrix I I ℝ) (f u₀ u : I → ℝ) {k : ℕ}
    (hu : u - u₀ ∈ Module.End.krylovSubspace (P * A).mulVecLin (P *ᵥ (f - A *ᵥ u₀)) k) :
    P *ᵥ (f - A *ᵥ u) ∈
      Module.End.krylovSubspace (P * A).mulVecLin (P *ᵥ (f - A *ᵥ u₀)) (k + 1) := by
  have heq : P *ᵥ (f - A *ᵥ u) = P *ᵥ (f - A *ᵥ u₀) - (P * A).mulVecLin (u - u₀) := by
    rw [show f - A *ᵥ u = (f - A *ᵥ u₀) - A *ᵥ (u - u₀) by rw [Matrix.mulVec_sub]; abel,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec]; rfl
  rw [heq]; refine Submodule.sub_mem _ (Module.End.mem_krylovSubspace_self (Nat.succ_pos k)) ?_
  have hmap := Submodule.mem_map_of_mem (f := (P * A).mulVecLin) hu
  rw [Module.End.krylovSubspace_def, Submodule.map_span] at hmap
  rw [Module.End.krylovSubspace_def]; refine Submodule.span_mono ?_ hmap
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  exact ⟨j + 1, Nat.succ_lt_succ hj, by dsimp only; rw [pow_succ', _root_.mul_apply_eq_comp]⟩
private lemma dotProduct_eq_zero_of_mem_span {r v : I → ℝ} {S : Set (I → ℝ)}
    (hv : v ∈ Submodule.span ℝ S) (h : ∀ w ∈ S, r ⬝ᵥ w = 0) : r ⬝ᵥ v = 0 :=
  Submodule.span_induction h (by simp)
    (fun x y _ _ hx hy ↦ by rw [dotProduct_add, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [dotProduct_smul, hx, smul_eq_mul, mul_zero]) hv
private noncomputable def pcgDirSpan (A P : Matrix I I ℝ) (f u₀ : I → ℝ) (m : ℕ) :
    Submodule ℝ (I → ℝ) :=
  Submodule.span ℝ ((fun j ↦ (pcgRunIter A P f u₀ (j + 1)).searchDir) '' Set.Iio m)
private lemma pcgDirSpan_mono (A P : Matrix I I ℝ) (f u₀ : I → ℝ) {k m : ℕ} (hkm : k ≤ m) :
    pcgDirSpan A P f u₀ k ≤ pcgDirSpan A P f u₀ m :=
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hkm))
private lemma searchDir_mem_pcgDirSpan (A P : Matrix I I ℝ) (f u₀ : I → ℝ) (m : ℕ) :
    (pcgRunIter A P f u₀ m).searchDir ∈ pcgDirSpan A P f u₀ m := by
  cases m with
  | zero => simp [pcgInit_def]
  | succ k => exact Submodule.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩
private lemma preRes_mem_pcgDirSpan (A P : Matrix I I ℝ) (f u₀ : I → ℝ) {j m : ℕ} (hjm : j < m)
    (hrj : (pcgRunIter A P f u₀ j).res ≠ 0) :
    P *ᵥ (pcgRunIter A P f u₀ j).res ∈ pcgDirSpan A P f u₀ m := by
  rw [eq_sub_of_add_eq (pcgRunIter_step_fields A P f u₀ hrj).2.1.symm]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, hjm, rfl⟩) (Submodule.smul_mem _ _
    (pcgDirSpan_mono A P f u₀ hjm.le (searchDir_mem_pcgDirSpan A P f u₀ j)))
private lemma pcgRunIter_invariants_of_res_ne_zero {A P : Matrix I I ℝ}
    (hA : A.PosDef) (hP : P.PosDef) (f u₀ : I → ℝ) :
    ∀ m : ℕ, (∀ k < m, (pcgRunIter A P f u₀ k).res ≠ 0) →
      pcgDirSpan A P f u₀ m =
        Module.End.krylovSubspace (P * A).mulVecLin (P *ᵥ (f - A *ᵥ u₀)) m ∧
      (pcgRunIter A P f u₀ m).sol - u₀ ∈ pcgDirSpan A P f u₀ m ∧
      (∀ j < m, (pcgRunIter A P f u₀ m).res ⬝ᵥ (pcgRunIter A P f u₀ (j + 1)).searchDir = 0) ∧
      (∀ i j, i < j → j < m → (pcgRunIter A P f u₀ (i + 1)).searchDir ⬝ᵥ
          (A *ᵥ (pcgRunIter A P f u₀ (j + 1)).searchDir) = 0) ∧
      (∀ j < m, 0 < (pcgRunIter A P f u₀ (j + 1)).searchDir ⬝ᵥ
        (A *ᵥ (pcgRunIter A P f u₀ (j + 1)).searchDir)) := by
  have hAsym : A.IsSymm := hA.isHermitian.isSymm; have hPsym : P.IsSymm := hP.isHermitian.isSymm
  let st := pcgRunIter A P f u₀; intro m; induction m with
  | zero => intro _; simp [pcgDirSpan]
  | succ m ih =>
    intro hne
    have hne_m : ∀ k < m, (st k).res ≠ 0 := fun k hk ↦ hne k (Nat.lt_succ_of_lt hk)
    have hrm_ne : (st m).res ≠ 0 := hne m (Nat.lt_succ_self m)
    obtain ⟨hDV_m, hsol_m, horth_d_m, hconj_m, hpos_m⟩ := ih hne_m
    obtain ⟨hγ_succ_eq, hd_succ_eq, hsol_eq, hres_eq⟩ := pcgRunIter_step_fields A P f u₀ hrm_ne
    have horth_m : ∀ j < m, (st m).res ⬝ᵥ (P *ᵥ (st j).res) = 0 := fun j hj ↦
      dotProduct_eq_zero_of_mem_span (preRes_mem_pcgDirSpan A P f u₀ hj (hne_m j hj))
        fun _ ⟨k, hk, hEq⟩ ↦ hEq ▸ horth_d_m k hk
    have hrd_m : (st m).res ⬝ᵥ (st m).searchDir = 0 :=
      dotProduct_eq_zero_of_mem_span (searchDir_mem_pcgDirSpan A P f u₀ m)
        fun _ ⟨k, hk, hEq⟩ ↦ hEq ▸ horth_d_m k hk
    have hγ_m_pos : 0 < (st m).gamma := pcgRunIter_gamma_pos A hP f u₀ m
    obtain ⟨_, _, hd_succ_pos_step, _⟩ := pcgStep_nonbreakdown_pos hA hP hrm_ne hγ_m_pos hrd_m
    have hd_succ_pos : 0 < (st (m + 1)).searchDir ⬝ᵥ (A *ᵥ (st (m + 1)).searchDir) := by
      simpa only [st, pcgRunIter_succ_of_res_ne_zero A P f u₀ hrm_ne] using hd_succ_pos_step
    have hrd_succ : (st m).res ⬝ᵥ (st (m + 1)).searchDir = (st (m + 1)).gamma := by
      change (st m).res ⬝ᵥ (pcgRunIter A P f u₀ (m + 1)).searchDir = _
      rw [hd_succ_eq, dotProduct_add, dotProduct_smul, hrd_m, smul_eq_mul, mul_zero, add_zero,
        hγ_succ_eq]
    have hAd_formula : ∀ j < m, let αj := (st (j + 1)).gamma /
          ((st (j + 1)).searchDir ⬝ᵥ (A *ᵥ (st (j + 1)).searchDir))
        A *ᵥ (st (j + 1)).searchDir = αj⁻¹ • ((st j).res - (st (j + 1)).res) := by
      intro j hj αj
      have hαj_pos : 0 < αj := div_pos (pcgRunIter_gamma_pos A hP f u₀ (j + 1)) (hpos_m j hj)
      rw [show (st j).res - (st (j + 1)).res = αj • (A *ᵥ (st (j + 1)).searchDir) by
        change _ - (pcgRunIter A P f u₀ (j + 1)).res = _
        rw [(pcgRunIter_step_fields A P f u₀ (hne_m j hj)).2.2.2]; dsimp only [αj, st]; abel,
        smul_smul, inv_mul_cancel₀ hαj_pos.ne', one_smul]
    have hconj_new : ∀ i < m, (st (i + 1)).searchDir ⬝ᵥ (A *ᵥ (st (m + 1)).searchDir) = 0 := by
      intro i hi; rw [← hAsym.dotProduct_mulVec_comm]
      change (pcgRunIter A P f u₀ (m + 1)).searchDir ⬝ᵥ _ = 0
      rw [hd_succ_eq, add_dotProduct, smul_dotProduct, smul_eq_mul]
      set αi := (st (i + 1)).gamma / ((st (i + 1)).searchDir ⬝ᵥ (A *ᵥ (st (i + 1)).searchDir))
      have hterm1 : (P *ᵥ (st m).res) ⬝ᵥ (A *ᵥ (st (i + 1)).searchDir) =
          -(αi⁻¹ * ((st m).res ⬝ᵥ (P *ᵥ (st (i + 1)).res))) := by
        have hsymP : ∀ x y : I → ℝ, (P *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (P *ᵥ y) := fun x y ↦ by
          rw [← Matrix.vecMul_transpose, hPsym.eq, Matrix.dotProduct_mulVec]
        rw [hAd_formula i hi, dotProduct_smul, smul_eq_mul, dotProduct_sub, hsymP, hsymP,
          horth_m i hi, zero_sub, mul_neg]
      change (P *ᵥ (st m).res) ⬝ᵥ _ + _ = 0; rw [hterm1]
      rcases Nat.lt_or_eq_of_le (show i + 1 ≤ m from hi) with hi1_lt | hi1_eq
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [horth_m (i + 1) hi1_lt, mul_zero, neg_zero, zero_add,
          ← hAsym.dotProduct_mulVec_comm, hconj_m i k (by omega) (Nat.lt_succ_self k), mul_zero]
      · rw [hi1_eq, show αi⁻¹ = ((st m).searchDir ⬝ᵥ (A *ᵥ (st m).searchDir)) / (st m).gamma by
          simp only [αi, hi1_eq, inv_div]]; dsimp only [st] at hγ_m_pos ⊢; rw [← hγ_succ_eq]
        field_simp [hγ_m_pos.ne']; ring
    have hDV_succ : pcgDirSpan A P f u₀ (m + 1) =
        Module.End.krylovSubspace (P * A).mulVecLin (P *ᵥ (f - A *ᵥ u₀)) (m + 1) := by
      refine le_antisymm ?_ ?_
      · rw [pcgDirSpan, Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩; dsimp only
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hjm | hlt
        · rw [hjm, hd_succ_eq, pcgRunIter_res_eq]
          exact Submodule.add_mem _ (preRes_mem_krylov_succ A P f u₀ _ (hDV_m ▸ hsol_m))
            (Submodule.smul_mem _ _ (Module.End.krylovSubspace_mono _ _ (Nat.le_succ m)
              (hDV_m ▸ searchDir_mem_pcgDirSpan A P f u₀ m)))
        · exact Module.End.krylovSubspace_mono _ _ (Nat.le_succ m)
            (hDV_m ▸ Submodule.subset_span ⟨j, hlt, rfl⟩)
      · refine krylovSubspace_succ_le
          (preRes_mem_pcgDirSpan A P f u₀ (Nat.succ_pos m) (hne 0 (Nat.succ_pos m))) ?_
        rw [← hDV_m, pcgDirSpan, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        change (P * A) *ᵥ (st (j + 1)).searchDir ∈ pcgDirSpan A P f u₀ (m + 1)
        rw [← Matrix.mulVec_mulVec, hAd_formula j hj, Matrix.mulVec_smul, Matrix.mulVec_sub]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (preRes_mem_pcgDirSpan A P f u₀ (Nat.lt_succ_of_lt hj) (hne_m j hj))
          (preRes_mem_pcgDirSpan A P f u₀ (Nat.succ_lt_succ hj)
            (hne (j + 1) (Nat.succ_lt_succ hj))))
    have hsol_succ : (st (m + 1)).sol - u₀ ∈ pcgDirSpan A P f u₀ (m + 1) := by
      have hs_diff : (st (m + 1)).sol - u₀ = ((st m).sol - u₀) +
          ((st (m + 1)).gamma / ((st (m + 1)).searchDir ⬝ᵥ (A *ᵥ (st (m + 1)).searchDir))) •
            (st (m + 1)).searchDir := by dsimp only [st]; rw [hsol_eq]; abel
      rw [hs_diff]; exact Submodule.add_mem _ (pcgDirSpan_mono A P f u₀ (Nat.le_succ m) hsol_m)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, Nat.lt_succ_self m, rfl⟩))
    have horth_d_succ : ∀ j < m + 1, (st (m + 1)).res ⬝ᵥ (st (j + 1)).searchDir = 0 := by
      intro j hj; dsimp only [st]
      rw [hres_eq, sub_dotProduct, smul_dotProduct, smul_eq_mul,
        dotProduct_comm (A *ᵥ (pcgRunIter A P f u₀ (m + 1)).searchDir)]
      change (st m).res ⬝ᵥ (st (j + 1)).searchDir - _ = 0
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hjm | hlt
      · rw [hjm, hrd_succ, div_mul_cancel₀ _ hd_succ_pos.ne', sub_self]
      · rw [horth_d_m j hlt, hconj_new j hlt, mul_zero, sub_zero]
    refine ⟨hDV_succ, hsol_succ, horth_d_succ,
      fun i j hij hj ↦ (eq_or_lt_of_le (Nat.le_of_lt_succ hj)).elim
        (fun hjm ↦ hjm ▸ hconj_new i (hjm ▸ hij)) (hconj_m i j hij),
      fun j hj ↦ (eq_or_lt_of_le (Nat.le_of_lt_succ hj)).elim (fun hjm ↦ hjm ▸ hd_succ_pos)
        (hpos_m j)⟩
private lemma pcgRunIter_krylov_orthog {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef)
    (f u₀ : I → ℝ) (m : ℕ) :
    let Vm := Module.End.krylovSubspace (P * A).mulVecLin (P *ᵥ (f - A *ᵥ u₀)) m
    (pcgRunIter A P f u₀ m).sol - u₀ ∈ Vm ∧ (pcgRunIter A P f u₀ m).searchDir ∈ Vm ∧
      ∀ v ∈ Vm, (pcgRunIter A P f u₀ m).res ⬝ᵥ v = 0 := by
  classical
  intro Vm; dsimp only [Vm]; by_cases h : ∀ k < m, (pcgRunIter A P f u₀ k).res ≠ 0
  · obtain ⟨hDV, hsol, horth, _, _⟩ := pcgRunIter_invariants_of_res_ne_zero hA hP f u₀ m h
    refine ⟨hDV ▸ hsol, hDV ▸ searchDir_mem_pcgDirSpan A P f u₀ m, fun v hv ↦ ?_⟩
    rw [← hDV, pcgDirSpan] at hv
    exact dotProduct_eq_zero_of_mem_span hv fun _ ⟨j, hj, hEq⟩ ↦ hEq ▸ horth j hj
  · push Not at h; have hex : ∃ k, (pcgRunIter A P f u₀ k).res = 0 := ⟨h.choose, h.choose_spec.2⟩
    let k₀ := Nat.find hex; have hk₀_res : (pcgRunIter A P f u₀ k₀).res = 0 := Nat.find_spec hex
    have hk₀_le : k₀ ≤ m := (Nat.find_min' hex h.choose_spec.2).trans h.choose_spec.1.le
    obtain ⟨hDV, hsol, _, _, _⟩ :=
      pcgRunIter_invariants_of_res_ne_zero hA hP f u₀ k₀ fun k hk ↦ Nat.find_min hex hk
    rw [pcgRunIter_eq_of_res_eq_zero A P f u₀ hk₀_res hk₀_le, hk₀_res]
    exact ⟨Module.End.krylovSubspace_mono _ _ hk₀_le (hDV ▸ hsol),
      Module.End.krylovSubspace_mono _ _ hk₀_le (hDV ▸ searchDir_mem_pcgDirSpan A P f u₀ k₀),
      fun v _ ↦ zero_dotProduct v⟩
/-- Residual `P`-orthogonality along `pcgRunIter` for `i < j`. -/
theorem pcgRunIter_res_orthog {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef)
    (f u₀ : I → ℝ) {i j : ℕ} (hij : i < j) :
    (pcgRunIter A P f u₀ j).res ⬝ᵥ (P *ᵥ (pcgRunIter A P f u₀ i).res) = 0 := by
  rw [pcgRunIter_res_eq A P f u₀ i]
  exact (pcgRunIter_krylov_orthog hA hP f u₀ j).2.2 _ (Module.End.krylovSubspace_mono _ _ hij
    (preRes_mem_krylov_succ A P f u₀ _ (pcgRunIter_krylov_orthog hA hP f u₀ i).1))
/-- Search-direction `A`-conjugacy along `pcgRunIter` prior to residual breakdown. -/
theorem pcgRunIter_searchDir_conjugate {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef)
    (f u₀ : I → ℝ) {i j m : ℕ} (hne : ∀ k < m, (pcgRunIter A P f u₀ k).res ≠ 0)
    (hij : i < j) (hjm : j < m) : (pcgRunIter A P f u₀ (i + 1)).searchDir ⬝ᵥ
      (A *ᵥ (pcgRunIter A P f u₀ (j + 1)).searchDir) = 0 :=
  (pcgRunIter_invariants_of_res_ne_zero hA hP f u₀ m hne).2.2.2.1 i j hij hjm
/-- Orthogonality `(pcgRunIter A P f u₀ m).res ⬝ᵥ (pcgRunIter A P f u₀ m).searchDir = 0`. -/
theorem pcgRunIter_res_dot_searchDir {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef)
    (f u₀ : I → ℝ) (m : ℕ) :
    (pcgRunIter A P f u₀ m).res ⬝ᵥ (pcgRunIter A P f u₀ m).searchDir = 0 :=
  (pcgRunIter_krylov_orthog hA hP f u₀ m).2.2 _ (pcgRunIter_krylov_orthog hA hP f u₀ m).2.1
private lemma pcgRunTol_res_le_or_eq_pcgRunIter (A P : Matrix I I ℝ) (f u₀ : I → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) :
    ‖(pcgRunTol A P f u₀ ε m).res‖ ≤ ε ∨ pcgRunTol A P f u₀ ε m = pcgRunIter A P f u₀ m := by
  induction m with
  | zero => exact Or.inr rfl
  | succ m ih =>
    rw [pcgRunTol_succ]; split_ifs with hle
    · exact Or.inl hle
    · refine ih.elim (fun hprev ↦ False.elim (hle hprev)) fun heq ↦ Or.inr ?_
      have hnz : ‖(pcgRunIter A P f u₀ m).res‖ ≠ 0 := fun h0 ↦ hle (by rw [heq, h0]; exact hε)
      rw [pcgRunIter_succ, ite_eq_right_iff.mpr fun h0 ↦ False.elim (hnz h0), heq]
end PCGOrthogonality

section PCGKrylovEquivalence
variable {I : Type*} [Fintype I] [DecidableEq I]
private lemma posDef_inv {M : Matrix I I ℝ} (hM : M.PosDef) : M⁻¹.PosDef := by
  have hdet := M.isUnit_iff_isUnit_det.mp hM.isUnit
  have h1 : M⁻¹ * M * (M⁻¹)ᴴ = M⁻¹ := by
    rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mul, hM.isHermitian.inv.eq]
  rw [← h1]; exact hM.mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_iff_isUnit.mpr (Matrix.isUnit_nonsing_inv_iff.mpr hM.isUnit))
private lemma isUnit_sqrt_posDef {P : Matrix I I ℝ} (hP : P.PosDef) : IsUnit (CFC.sqrt P) := by
  have hdet : (CFC.sqrt P).det ≠ 0 := by
    rw [hP.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hP.posSemidef.det_nonneg]
    exact RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hP.det_pos).ne'
  exact (CFC.sqrt P).isUnit_iff_isUnit_det.mpr hdet.isUnit
private lemma sqrt_mulVec_cancel {P : Matrix I I ℝ} (hP : P.PosDef) (v : I → ℝ) :
    CFC.sqrt P *ᵥ ((CFC.sqrt P)⁻¹ *ᵥ v) = v ∧ (CFC.sqrt P)⁻¹ *ᵥ (CFC.sqrt P *ᵥ v) = v := by
  have hdet := (CFC.sqrt P).isUnit_iff_isUnit_det.mp (isUnit_sqrt_posDef hP)
  exact ⟨by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec],
    by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]⟩
private lemma inv_pcgPrecondMatrix {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef) :
    (A.pcgPrecondMatrix P)⁻¹ = (CFC.sqrt P)⁻¹ * A⁻¹ * (CFC.sqrt P)⁻¹ := by
  rw [Matrix.pcgPrecondMatrix_def]; set S := CFC.sqrt P
  have hSdet := S.isUnit_iff_isUnit_det.mp (isUnit_sqrt_posDef hP)
  refine Matrix.inv_eq_right_inv ?_
  rw [show S * A * S * (S⁻¹ * A⁻¹ * S⁻¹) = S * (A * ((S * S⁻¹) * A⁻¹)) * S⁻¹ by
      simp only [Matrix.mul_assoc], Matrix.mul_nonsing_inv S hSdet, Matrix.one_mul,
    Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit), Matrix.mul_one,
    Matrix.mul_nonsing_inv S hSdet]
private lemma toLp_eq_pcgIterate_of_krylov {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef)
    {f u₀ u : I → ℝ} {m : ℕ}
    (hmem : u - u₀ ∈ Module.End.krylovSubspace (P * A).mulVecLin (P *ᵥ (f - A *ᵥ u₀)) m)
    (horth : ∀ v ∈ Module.End.krylovSubspace (P * A).mulVecLin (P *ᵥ (f - A *ᵥ u₀)) m,
      (f - A *ᵥ u) ⬝ᵥ v = 0) :
    WithLp.toLp 2 u = A.pcgIterate P (WithLp.toLp 2 f) (WithLp.toLp 2 u₀) m := by
  let S := CFC.sqrt P; let Ahat := A.pcgPrecondMatrix P
  have hS_symm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.isSymm
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hAhat : Ahat.PosDef := Matrix.posDef_pcgPrecondMatrix hA hP
  have hAhat_eq : Ahat = S * A * S := Matrix.pcgPrecondMatrix_def A P
  let b' := S.toEuclideanLin (WithLp.toLp 2 f); let y₀ := S⁻¹.toEuclideanLin (WithLp.toLp 2 u₀)
  let y := S⁻¹.toEuclideanLin (WithLp.toLp 2 u)
  let ψ : EuclideanSpace ℝ I →ₗ[ℝ] (I → ℝ) := S.mulVecLin ∘ₗ WithLp.linearEquiv 2 ℝ (I → ℝ)
  have hψ_inj : Function.Injective ψ := fun w₁ w₂ h12 ↦ WithLp.ofLp_injective 2 <| by
    rw [← (sqrt_mulVec_cancel hP w₁.ofLp).2, ← (sqrt_mulVec_cancel hP w₂.ofLp).2]
    exact congr_arg (S⁻¹ *ᵥ ·) h12
  have hpow : ∀ j : ℕ, ψ ((Ahat.toEuclideanLin ^ j) (b' - Ahat.toEuclideanLin y₀)) =
      ((P * A).mulVecLin ^ j) (P *ᵥ (f - A *ᵥ u₀)) := fun j ↦ by
    induction j with
    | zero =>
      change S *ᵥ (S *ᵥ f - Ahat *ᵥ (S⁻¹ *ᵥ u₀)) = P *ᵥ (f - A *ᵥ u₀)
      rw [hAhat_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hSS, ← Matrix.mulVec_mulVec,
        (sqrt_mulVec_cancel hP u₀).1, Matrix.mulVec_mulVec, ← Matrix.mul_assoc S S, hSS,
        Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    | succ j ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp, pow_succ', _root_.mul_apply_eq_comp, ← ih]
      change S *ᵥ (Ahat *ᵥ _) = (P * A) *ᵥ (S *ᵥ _)
      rw [hAhat_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc S (S * A) S,
        ← Matrix.mul_assoc S S A, hSS, Matrix.mul_assoc]; rfl
  have hVm_eq : (Module.End.krylovSubspace Ahat.toEuclideanLin
      (b' - Ahat.toEuclideanLin y₀) m).map ψ =
      Module.End.krylovSubspace (P * A).mulVecLin (P *ᵥ (f - A *ᵥ u₀)) m := by
    rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def, Submodule.map_span]
    congr 1; ext z; simp only [Set.mem_image, Set.mem_Iio]
    exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, hz⟩ ↦ ⟨j, hj, (hpow j).symm.trans hz⟩,
      fun ⟨j, hj, hz⟩ ↦ ⟨_, ⟨j, hj, rfl⟩, (hpow j).trans hz⟩⟩
  have hψ_diff : ψ (y - y₀) = u - u₀ := by
    change S *ᵥ (S⁻¹ *ᵥ u - S⁻¹ *ᵥ u₀) = u - u₀
    rw [Matrix.mulVec_sub, (sqrt_mulVec_cancel hP u).1, (sqrt_mulVec_cancel hP u₀).1]
  rw [← hVm_eq, ← hψ_diff, Submodule.mem_map] at hmem; rcases hmem with ⟨z, hz, hzy⟩
  have hres_y : (b' - Ahat.toEuclideanLin y).ofLp = S *ᵥ (f - A *ᵥ u) := by
    change S *ᵥ f - Ahat *ᵥ (S⁻¹ *ᵥ u) = S *ᵥ (f - A *ᵥ u)
    rw [hAhat_eq, ← Matrix.mulVec_mulVec, (sqrt_mulVec_cancel hP u).1,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
  have hy_eq : y = Ahat.cgIterate b' y₀ m :=
    ((Matrix.existsUnique_cgIterate_orthog hAhat b' y₀ m).2 y (hψ_inj hzy ▸ hz)).2.mp fun w hw ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hres_y, dotProduct_comm,
        ← Matrix.vecMul_transpose, hS_symm.eq, ← Matrix.dotProduct_mulVec]
      exact horth (ψ w) (hVm_eq ▸ Submodule.mem_map_of_mem hw)
  rw [Matrix.pcgIterate_def, ← hy_eq]
  exact WithLp.ofLp_injective 2 (sqrt_mulVec_cancel hP u).1.symm
/-- **Exact Hestenes–Stiefel ↔ Krylov Optimality Theorem** for `pcgRunIter` and `pcgIterate`. -/
theorem toLp_pcgRunIter_sol_eq_pcgIterate {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef)
    (f u₀ : I → ℝ) (m : ℕ) : WithLp.toLp 2 (pcgRunIter A P f u₀ m).sol =
      A.pcgIterate P (WithLp.toLp 2 f) (WithLp.toLp 2 u₀) m := by
  obtain ⟨hmem, _, horth⟩ := pcgRunIter_krylov_orthog hA hP f u₀ m
  exact toLp_eq_pcgIterate_of_krylov hA hP hmem (pcgRunIter_res_eq A P f u₀ m ▸ horth)
/-- Exact finite-step convergence of Hestenes–Stiefel PCG in at most `Fintype.card I` steps. -/
theorem pcgRunIter_sol_eq_of_card_le {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef)
    (f u₀ : I → ℝ) {m : ℕ} (hm : Fintype.card I ≤ m) :
    (pcgRunIter A P f u₀ m).sol = A⁻¹ *ᵥ f ∧ (pcgRunIter A P f u₀ m).res = 0 := by
  have hsol : (pcgRunIter A P f u₀ m).sol = A⁻¹ *ᵥ f := by
    have hLp := toLp_pcgRunIter_sol_eq_pcgIterate hA hP f u₀ m
    rw [Matrix.pcgIterate_def,
      Matrix.cgIterate_eq_of_card_le (Matrix.posDef_pcgPrecondMatrix hA hP) _ _ hm] at hLp
    have hval : (pcgRunIter A P f u₀ m).sol =
        CFC.sqrt P *ᵥ ((A.pcgPrecondMatrix P)⁻¹ *ᵥ (CFC.sqrt P *ᵥ f)) := congr_arg WithLp.ofLp hLp
    rwa [inv_pcgPrecondMatrix hA hP, ← Matrix.mulVec_mulVec, (sqrt_mulVec_cancel hP f).2,
      ← Matrix.mulVec_mulVec, (sqrt_mulVec_cancel hP _).1] at hval
  exact ⟨hsol, by rw [pcgRunIter_res_eq, hsol, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit), Matrix.one_mulVec, sub_self]⟩
/-- Unpreconditioned specialization (`P = 1`) of exact `Fintype.card I`-step convergence. -/
theorem cgRunIter_sol_eq_of_card_le {A : Matrix I I ℝ} (hA : A.PosDef) (f u₀ : I → ℝ) {m : ℕ}
    (hm : Fintype.card I ≤ m) :
    (pcgRunIter A 1 f u₀ m).sol = A⁻¹ *ᵥ f ∧ (pcgRunIter A 1 f u₀ m).res = 0 :=
  pcgRunIter_sol_eq_of_card_le hA Matrix.PosDef.one f u₀ hm
omit [DecidableEq I] in
/-- Finite-step stopping guarantee for `pcgRunTol` when `0 < ε` and `Fintype.card I ≤ m`. -/
theorem norm_pcgRunTol_res_le_of_card_le {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef)
    (f u₀ : I → ℝ) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : Fintype.card I ≤ m) :
    ‖(pcgRunTol A P f u₀ ε m).res‖ ≤ ε := by
  classical
  rcases pcgRunTol_res_le_or_eq_pcgRunIter A P f u₀ hε.le m with hle | heq
  · exact hle
  · rw [heq, (pcgRunIter_sol_eq_of_card_le hA hP f u₀ hm).2, norm_zero]; exact hε.le
end PCGKrylovEquivalence

/-! ### Section 3.2 & 6.1: CG Convergence Rate, Spectral Condition Number, and `cgItersEst` -/

section CGConvergenceAndItersEst
/-- Conjugate gradient Chebyshev convergence factor `C_CG(κ) = (√κ - 1) / (√κ + 1)`. -/
noncomputable def cgRate (κ : ℝ) : ℝ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
theorem cgRate_def (κ : ℝ) : cgRate κ = (Real.sqrt κ - 1) / (Real.sqrt κ + 1) := by rfl
@[simp, grind =] theorem cgRate_one : cgRate 1 = 0 := by simp [cgRate_def]
/-- Nonnegativity of `cgRate κ` for `1 ≤ κ`. -/
theorem cgRate_nonneg {κ : ℝ} (hκ : 1 ≤ κ) : 0 ≤ cgRate κ := by
  rw [cgRate_def]
  exact div_nonneg (sub_nonneg.mpr <| by
    rwa [Real.le_sqrt zero_le_one (zero_le_one.trans hκ), one_pow]) (by positivity)
/-- Strict positivity of `cgRate κ` for `1 < κ`. -/
theorem cgRate_pos {κ : ℝ} (hκ : 1 < κ) : 0 < cgRate κ :=
  div_pos (sub_pos.mpr <| by rwa [Real.lt_sqrt zero_le_one, one_pow]) (by positivity)
/-- Upper bound `cgRate κ < 1` for every real `κ`. -/
theorem cgRate_lt_one (κ : ℝ) : cgRate κ < 1 := by
  rw [cgRate_def, div_lt_one (by positivity)]; linarith [Real.sqrt_nonneg κ]
/-- Estimated maximum CG iteration count `⌈log(tol / 2) / log(cgRate κ)⌉` for tolerance `tol`. -/
noncomputable def cgItersEst (κ tol : ℝ) : ℕ := Nat.ceil (Real.log (tol / 2) / Real.log (cgRate κ))
theorem cgItersEst_def (κ tol : ℝ) :
    cgItersEst κ tol = Nat.ceil (Real.log (tol / 2) / Real.log (cgRate κ)) := by rfl
/-- Domain-guarded iteration count bound: for `1 < κ` and `0 < tol < 2`, `cgItersEst κ tol ≤ m`
implies `2 * (cgRate κ) ^ m ≤ tol` with strictly negative logarithms. -/
theorem two_mul_cgRate_pow_le_of_cgItersEst_le {κ tol : ℝ} (hκ : 1 < κ) (htol_pos : 0 < tol)
    (htol_lt : tol < 2) {m : ℕ} (hm : cgItersEst κ tol ≤ m) :
    Real.log (cgRate κ) < 0 ∧ Real.log (tol / 2) < 0 ∧ 2 * (cgRate κ) ^ m ≤ tol := by
  have hq_pos : 0 < cgRate κ := cgRate_pos hκ
  have hlog_q : Real.log (cgRate κ) < 0 := Real.log_neg hq_pos (cgRate_lt_one κ)
  have htol2_pos : 0 < tol / 2 := half_pos htol_pos
  refine ⟨hlog_q, Real.log_neg htol2_pos (by linarith), ?_⟩
  have hmul : (m : ℝ) * Real.log (cgRate κ) ≤ Real.log (tol / 2) := by
    simpa [div_mul_cancel₀ _ hlog_q.ne] using
      mul_le_mul_of_nonpos_right ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm)) hlog_q.le
  rw [← Real.log_pow] at hmul; have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_log (pow_pos hq_pos m), Real.exp_log htol2_pos] at hexp; linarith

variable {I : Type*} [Fintype I] [DecidableEq I]
/-- Coordinate formula `A.energyNorm (WithLp.toLp 2 e) = √(e ⬝ᵥ (A *ᵥ e))`. -/
theorem energyNorm_toLp_eq (A : Matrix I I ℝ) (e : I → ℝ) :
    A.energyNorm (WithLp.toLp 2 e) = Real.sqrt (e ⬝ᵥ (A *ᵥ e)) := by
  rw [Matrix.energyNorm_def, RCLike.re_to_real]; congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
/-- Spectral equivalence `spectrum ℝ (P * A) = spectrum ℝ (A.pcgPrecondMatrix P)` for `P > 0`. -/
theorem spectrum_mul_eq_spectrum_pcgPrecondMatrix (A : Matrix I I ℝ) {P : Matrix I I ℝ}
    (hP : P.PosDef) : spectrum ℝ (P * A) = spectrum ℝ (A.pcgPrecondMatrix P) := by
  let S := CFC.sqrt P; have hS_unit : IsUnit S := isUnit_sqrt_posDef hP
  have hSinv_inv : (S⁻¹)⁻¹ = S :=
    Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul S (S.isUnit_iff_isUnit_det.mp hS_unit))
  have hspec := Matrix.spectrum_leftPrecond_eq_rightPrecond
    (A := S * A) (Matrix.isUnit_nonsing_inv_iff.mpr hS_unit)
  rwa [hSinv_inv, ← Matrix.mul_assoc S S A, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg,
    ← Matrix.pcgPrecondMatrix_def] at hspec

section Nonempty
variable [Nonempty I]
omit [DecidableEq I] in
private lemma posDef_minEigenvalue_pos {M : Matrix I I ℝ} (hM : M.PosDef) :
    0 < hM.isHermitian.isSymm.minEigenvalue := by
  obtain ⟨v, hv1, heig⟩ := hM.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hpos : 0 < dotProduct v (M *ᵥ v) := by
    simpa [star_trivial] using hM.dotProduct_mulVec_pos hv_ne
  rwa [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hpos
omit [DecidableEq I] in
private lemma posDef_maxEigenvalue_pos {M : Matrix I I ℝ} (hM : M.PosDef) :
    0 < hM.isHermitian.isSymm.maxEigenvalue :=
  (posDef_minEigenvalue_pos hM).trans_le hM.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
private lemma l2_opNorm_eq_maxEigenvalue {M : Matrix I I ℝ} (hM : M.PosDef) :
    ‖M‖ = hM.isHermitian.isSymm.maxEigenvalue := by
  let hSymm := hM.isHermitian.isSymm
  refine le_antisymm ((hM.isHermitian.l2_opNorm_eq_norm_eigenvalues.trans_le <|
      (pi_norm_le_iff_of_nonneg (posDef_maxEigenvalue_pos hM).le).mpr fun i ↦ ?_)) ?_
  · rw [Real.norm_of_nonneg (hM.posSemidef.eigenvalues_nonneg i)]
    have hnorm : ‖hM.isHermitian.eigenvectorBasis i‖ = 1 :=
      hM.isHermitian.eigenvectorBasis.orthonormal.1 i
    have hne : (⇑(hM.isHermitian.eigenvectorBasis i) : I → ℝ) ≠ 0 := fun h0 ↦ by
      have hz : (hM.isHermitian.eigenvectorBasis i : EuclideanSpace ℝ I) = 0 :=
        WithLp.ofLp_injective 2 h0
      rw [hz, norm_zero] at hnorm; exact zero_ne_one hnorm
    exact (hSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hne
      (hM.isHermitian.mulVec_eigenvectorBasis i)).2
  · obtain ⟨v, hv1, heig⟩ := hSymm.exists_unit_eigenvector_maxEigenvalue
    have hv_norm : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ I)‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ I)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simpa [dotProduct, sq] using hv1
      nlinarith [norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℝ I)]
    have hle := M.l2_opNorm_mulVec (WithLp.toLp 2 v)
    rw [show (EuclideanSpace.equiv I ℝ).symm (M *ᵥ v) = hSymm.maxEigenvalue • WithLp.toLp 2 v from
        WithLp.ofLp_injective 2 heig, norm_smul, Real.norm_eq_abs,
      abs_of_pos (posDef_maxEigenvalue_pos hM), hv_norm] at hle; linarith
/-- For positive definite `A` on nonempty `I`, `hA.spectralCond = A.l2CondNumber`. -/
theorem spectralCond_eq_l2CondNumber {A : Matrix I I ℝ} (hA : A.PosDef) :
    hA.spectralCond = A.l2CondNumber ∧
      |hA.isHermitian.isSymm.maxEigenvalue| / |hA.isHermitian.isSymm.minEigenvalue| =
        hA.spectralCond := by
  refine ⟨?_, by rw [Matrix.PosDef.spectralCond_def, abs_of_pos (posDef_maxEigenvalue_pos hA),
    abs_of_pos (posDef_minEigenvalue_pos hA)]⟩
  have hAinv := posDef_inv hA; have hdet := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have heig_swap : ∀ {M N : Matrix I I ℝ} {u : I → ℝ} {c : ℝ}, N * M = 1 → c ≠ 0 →
      M *ᵥ u = c • u → N *ᵥ u = c⁻¹ • u := fun {M N u c} hNM hc he ↦ by
    rw [show N *ᵥ u = c⁻¹ • (N *ᵥ (c • u)) by rw [Matrix.mulVec_smul, smul_smul,
      inv_mul_cancel₀ hc, one_smul], ← he, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
  have hmax_inv : hAinv.isHermitian.isSymm.maxEigenvalue =
      (hA.isHermitian.isSymm.minEigenvalue)⁻¹ := le_antisymm
    (by obtain ⟨w, hw1, heig⟩ := hAinv.isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
        exact (le_inv_comm₀ (posDef_minEigenvalue_pos hA) (posDef_maxEigenvalue_pos hAinv)).mp
          (hA.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul (fun h0 ↦ by simp [h0] at hw1)
            (heig_swap (Matrix.mul_nonsing_inv A hdet)
              (posDef_maxEigenvalue_pos hAinv).ne' heig)).1)
    (by obtain ⟨v, hv1, heig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
        exact (hAinv.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
          (fun h0 ↦ by simp [h0] at hv1)
          (heig_swap (Matrix.nonsing_inv_mul A hdet)
            (posDef_minEigenvalue_pos hA).ne' heig)).2)
  rw [Matrix.PosDef.spectralCond_def, Matrix.l2CondNumber_def, l2_opNorm_eq_maxEigenvalue hA,
    l2_opNorm_eq_maxEigenvalue hAinv, hmax_inv, div_eq_mul_inv]
/-- Chebyshev energy-norm convergence bound for preconditioned Hestenes–Stiefel CG. -/
theorem energyNorm_pcgRunIter_sub_le {A P : Matrix I I ℝ} (hA : A.PosDef) (hP : P.PosDef)
    (f u₀ : I → ℝ) (m : ℕ) :
    let u_star := A⁻¹ *ᵥ f; let hPA := Matrix.posDef_pcgPrecondMatrix hA hP
    A.energyNorm (WithLp.toLp 2 ((pcgRunIter A P f u₀ m).sol - u_star)) ≤
      2 * (cgRate hPA.spectralCond) ^ m * A.energyNorm (WithLp.toLp 2 (u₀ - u_star)) := by
  intro u_star hPA; let S := CFC.sqrt P; let Ahat := A.pcgPrecondMatrix P
  let b : EuclideanSpace ℝ I := WithLp.toLp 2 f
  have hS_cancel : ∀ v : EuclideanSpace ℝ I, S.toEuclideanLin (S⁻¹.toEuclideanLin v) = v :=
    fun v ↦ WithLp.ofLp_injective 2 (sqrt_mulVec_cancel hP v.ofLp).1
  have hE : ∀ v : I → ℝ, A.energyNorm (WithLp.toLp 2 (v - u_star)) =
      Ahat.energyNorm (S⁻¹.toEuclideanLin (WithLp.toLp 2 v) -
        Ahat⁻¹.toEuclideanLin (S.toEuclideanLin b)) := fun v ↦ by
    have hy_star : Ahat⁻¹.toEuclideanLin (S.toEuclideanLin b) =
        S⁻¹.toEuclideanLin (WithLp.toLp 2 u_star) := WithLp.ofLp_injective 2 <| by
      change Ahat⁻¹ *ᵥ (S *ᵥ f) = S⁻¹ *ᵥ (A⁻¹ *ᵥ f)
      have hinv : Ahat⁻¹ = S⁻¹ * A⁻¹ * S⁻¹ := inv_pcgPrecondMatrix hA hP
      rw [hinv, ← Matrix.mulVec_mulVec, (sqrt_mulVec_cancel hP f).2, ← Matrix.mulVec_mulVec]
    rw [Matrix.energyNorm_pcgPrecondMatrix_eq, map_sub, hy_star, hS_cancel, hS_cancel]; rfl
  have hS_inv : ∀ v : EuclideanSpace ℝ I, S⁻¹.toEuclideanLin (S.toEuclideanLin v) = v :=
    fun v ↦ WithLp.ofLp_injective 2 (sqrt_mulVec_cancel hP v.ofLp).2
  rw [hE, hE, toLp_pcgRunIter_sol_eq_pcgIterate hA hP f u₀ m, Matrix.pcgIterate_def, hS_inv,
    cgRate_def, (spectralCond_eq_l2CondNumber hPA).1]
  exact Matrix.energyNorm_cgIterate_sub_le_l2CondNumber hPA
    (S.toEuclideanLin b) (S⁻¹.toEuclideanLin (WithLp.toLp 2 u₀)) m
/-- Chebyshev energy-norm convergence bound for unpreconditioned Hestenes–Stiefel CG (`P = 1`). -/
theorem energyNorm_cgRunIter_sub_le {A : Matrix I I ℝ} (hA : A.PosDef) (f u₀ : I → ℝ) (m : ℕ) :
    let u_star := A⁻¹ *ᵥ f
    A.energyNorm (WithLp.toLp 2 ((pcgRunIter A 1 f u₀ m).sol - u_star)) ≤
      2 * (cgRate hA.spectralCond) ^ m * A.energyNorm (WithLp.toLp 2 (u₀ - u_star)) := by
  have h := energyNorm_pcgRunIter_sub_le hA Matrix.PosDef.one f u₀ m
  have hcond : (Matrix.posDef_pcgPrecondMatrix hA Matrix.PosDef.one).spectralCond =
      hA.spectralCond := by
    rw [(spectralCond_eq_l2CondNumber _).1, (spectralCond_eq_l2CondNumber hA).1,
      Matrix.pcgPrecondMatrix_one]
  dsimp only at h ⊢; rwa [hcond] at h
end Nonempty
end CGConvergenceAndItersEst

/-! ### Section 3.2: Cholesky Split-Preconditioning Similarity and Transpose-Order Counterexample -/

section CholeskySplitPreconditioning
/-- Repaired Cholesky split-preconditioning theorem: when `A > 0`, `IsUnit L`, and `P = L * Lᵀ`,
both `P` and `Lᵀ * A * L` are positive definite and `Lᵀ * A * L` shares the spectrum of `P * A`. -/
theorem cholesky_splitPrecond_posDef_and_spectrum_eq {I : Type*} [Fintype I] [DecidableEq I]
    {A P L : Matrix I I ℝ} (hA : A.PosDef) (hL : IsUnit L) (hP : P = L * Lᵀ) :
    P.PosDef ∧ (Lᵀ * A * L).PosDef ∧ (Lᵀ * A * L).charpoly = (P * A).charpoly ∧
      spectrum ℝ (Lᵀ * A * L) = spectrum ℝ (P * A) := by
  have hPPD : P.PosDef := by
    rw [hP]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      Matrix.PosDef.one.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hL)
  have hLtAL : (Lᵀ * A * L).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hL)
  have hchar : (Lᵀ * A * L).charpoly = (P * A).charpoly := by
    rw [hP, Matrix.mul_assoc L Lᵀ A, Matrix.charpoly_mul_comm L (Lᵀ * A), Matrix.mul_assoc]
  have hLinv_inv : (L⁻¹)⁻¹ = L :=
    Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul L (L.isUnit_iff_isUnit_det.mp hL))
  have hspec := Matrix.spectrum_leftPrecond_eq_rightPrecond
    (A := Lᵀ * A) (Matrix.isUnit_nonsing_inv_iff.mpr hL)
  rw [hLinv_inv, ← Matrix.mul_assoc L Lᵀ A, ← hP] at hspec; exact ⟨hPPD, hLtAL, hchar, hspec.symm⟩
/-- `2 × 2` positive definite counterexample showing `L * A * Lᵀ` need not share the trace,
characteristic polynomial, or spectrum of `P * A` for `P = L * Lᵀ`. -/
theorem exists_cholesky_transpose_order_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]; let P := L * Lᵀ
    A.PosDef ∧ L 0 1 = 0 ∧ 0 < L 0 0 ∧ 0 < L 1 1 ∧ P.PosDef ∧ (L * A * Lᵀ).PosDef ∧
      (L * A * Lᵀ).trace = 5 ∧ (P * A).trace = 4 ∧ (L * A * Lᵀ).charpoly ≠ (P * A).charpoly ∧
      spectrum ℝ (L * A * Lᵀ) ≠ spectrum ℝ (P * A) := by
  intro A L P
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hL_unit : IsUnit L := L.isUnit_iff_isUnit_det.mpr
    ((show L.det = 1 by simp [L, Matrix.det_fin_two]) ▸ isUnit_one)
  have hP : P.PosDef := (cholesky_splitPrecond_posDef_and_spectrum_eq hA hL_unit rfl).1
  have hLALt_pd : (L * A * Lᵀ).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hL_unit)
  have hLALt : L * A * Lᵀ = Matrix.of ![![2, 2], ![2, 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, L, Matrix.vecMul, dotProduct]
  have hPA : P * A = Matrix.of ![![2, 1], ![2, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [P, A, L, Matrix.vecMul, dotProduct, -Matrix.transpose_of]
  have hchar_ne : (L * A * Lᵀ).charpoly ≠ (P * A).charpoly := fun hEq ↦ by
    have hev := congr_arg (Polynomial.eval (1 : ℝ)) hEq
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly, hLALt, hPA] at hev
    simp [Matrix.det_fin_two] at hev; norm_num at hev
  have hspec_ne : spectrum ℝ (L * A * Lᵀ) ≠ spectrum ℝ (P * A) := fun hEq ↦ by
    let μ : ℝ := (5 + Real.sqrt 17) / 2
    have hquad : μ ^ 2 - 5 * μ + 2 = 0 := by
      dsimp only [μ]; linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)
    have hdet1 : (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) μ - L * A * Lᵀ).det = 0 := by
      rw [show (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) μ - L * A * Lᵀ).det = μ ^ 2 - 5 * μ + 2 by
        rw [hLALt]; simp [Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two]; ring, hquad]
    have hmem1 : μ ∈ spectrum ℝ (L * A * Lᵀ) := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, hdet1]; exact not_isUnit_zero
    rw [hEq, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det] at hmem1
    have hdet2 : (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) μ - P * A).det = μ := by
      rw [show (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) μ - P * A).det = (μ ^ 2 - 5 * μ + 2) + μ by
        rw [hPA]; simp [Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two]; ring, hquad, zero_add]
    rw [hdet2] at hmem1; exact hmem1 (show 0 < μ by dsimp only [μ]; positivity).ne'.isUnit
  exact ⟨hA, by simp [L], by simp [L], by simp [L], hP, hLALt_pd,
    by rw [hLALt]; simp [Matrix.trace, Fin.sum_univ_two]; norm_num,
    by rw [hPA]; simp [Matrix.trace, Fin.sum_univ_two]; norm_num, hchar_ne, hspec_ne⟩
end CholeskySplitPreconditioning

/-! ### Section 3.3: Lippmann–Schwinger Equation, Moulinec–Suquet FFT Scheme, and Discrete FANS -/

section LippmannSchwinger
variable {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
section ExplicitOps
variable (Gr : F →ₗ[ℝ] U) (Lμ Lr : U →ₗ[ℝ] F)
/-- Lippmann–Schwinger perturbation operator `Ľ_μ = L_μ - L_r`. -/
def lippmannPerturbation : U →ₗ[ℝ] F := Lμ - Lr
theorem lippmannPerturbation_def : lippmannPerturbation Lμ Lr = Lμ - Lr := by rfl
@[simp, grind =] theorem lippmannPerturbation_apply (u : U) :
    lippmannPerturbation Lμ Lr u = Lμ u - Lr u := by rfl
/-- Lippmann–Schwinger operator decomposition `L_μ = L_r + lippmannPerturbation L_μ L_r`. -/
theorem lippmann_decomposition : Lμ = Lr + lippmannPerturbation Lμ Lr := (add_sub_cancel Lr Lμ).symm
/-- Equivalence `L_μ u = f ↔ L_r u = f - lippmannPerturbation L_μ L_r u` and sign-reversed form. -/
theorem lippmann_ansatz_iff (u : U) (f : F) :
    (Lμ u = f ↔ Lr u = f - lippmannPerturbation Lμ Lr u) ∧
      f - lippmannPerturbation Lμ Lr u = f + (Lr - Lμ) u :=
  ⟨⟨fun h ↦ by rw [lippmannPerturbation_apply, h]; abel, fun h ↦ by
      rw [lippmannPerturbation_apply] at h
      simpa only [sub_add_cancel, add_sub_cancel] using congr_arg (· + (Lμ u - Lr u)) h⟩,
    by rw [lippmannPerturbation_apply, LinearMap.sub_apply]; abel⟩
/-- Single step `u ↦ G_r (f - (L_μ - L_r) u)` of the Lippmann–Schwinger fixed-point iteration. -/
def lippmannIterStep (f : F) (u : U) : U := Gr (f - lippmannPerturbation Lμ Lr u)
theorem lippmannIterStep_def (f : F) (u : U) :
    lippmannIterStep Gr Lμ Lr f u = Gr (f - (Lμ - Lr) u) := by rfl
end ExplicitOps
/-- Residual-update form `lippmannIterStep G_r L_μ L_r f u = u - G_r (L_μ u - f)`. -/
theorem lippmannIterStep_eq_sub_residual {Gr : F →ₗ[ℝ] U} (Lμ : U →ₗ[ℝ] F) {Lr : U →ₗ[ℝ] F}
    (hGl : Gr ∘ₗ Lr = LinearMap.id) (f : F) (u : U) :
    lippmannIterStep Gr Lμ Lr f u = u - Gr (Lμ u - f) := by
  rw [lippmannIterStep_def, LinearMap.sub_apply, show f - (Lμ u - Lr u) = Lr u - (Lμ u - f) by abel,
    map_sub, show Gr (Lr u) = u from LinearMap.congr_fun hGl u]
/-- Fixed-point exactness `lippmannIterStep G_r L_μ L_r f u = u ↔ L_μ u = f`. -/
theorem lippmannIterStep_eq_self_iff {Gr : F →ₗ[ℝ] U} (Lμ : U →ₗ[ℝ] F) {Lr : U →ₗ[ℝ] F}
    (hGl : Gr ∘ₗ Lr = LinearMap.id) (hGr : Lr ∘ₗ Gr = LinearMap.id) (f : F) (u : U) :
    lippmannIterStep Gr Lμ Lr f u = u ↔ Lμ u = f := by
  rw [lippmannIterStep_eq_sub_residual Lμ hGl, sub_eq_self]
  refine ⟨fun h0 ↦ sub_eq_zero.mp ?_, fun h ↦ by rw [h, sub_self, map_zero]⟩
  simpa only [map_zero, ← LinearMap.comp_apply, hGr, LinearMap.id_apply] using congr_arg Lr h0
end LippmannSchwinger

section MoulinecSuquetAndFANS
/-- Single Moulinec–Suquet 2D FFT collocation step `u - F_{nr, nc}ᴴ (G_hat ⊙ (F_{nr, nc} res))`. -/
noncomputable def moulinecSuquetStep2D (nr nc : ℕ) (GHat u res : Fin nr × Fin nc → ℂ) :
    Fin nr × Fin nc → ℂ :=
  u - (Matrix.unitaryDFT2D nr nc)ᴴ *ᵥ fun ξ ↦ GHat ξ * (Matrix.unitaryDFT2D nr nc *ᵥ res) ξ
theorem moulinecSuquetStep2D_def (nr nc : ℕ) (GHat u res : Fin nr × Fin nc → ℂ) :
    moulinecSuquetStep2D nr nc GHat u res = u - (Matrix.unitaryDFT2D nr nc)ᴴ *ᵥ
      fun ξ ↦ GHat ξ * (Matrix.unitaryDFT2D nr nc *ᵥ res) ξ := by rfl
/-- Exact agreement between `moulinecSuquetStep2D` and `u - Matrix.circConv2D G_r res`. -/
theorem moulinecSuquetStep2D_eq_sub_circConv2D (nr nc : ℕ) [NeZero nr] [NeZero nc]
    (Gr u res : Fin nr × Fin nc → ℂ) : moulinecSuquetStep2D nr nc
      (fun ξ ↦ Real.sqrt (nr * nc) • (Matrix.unitaryDFT2D nr nc *ᵥ Gr) ξ) u res =
      u - Matrix.circConv2D Gr res := by
  rw [moulinecSuquetStep2D_def]; congr 1
  have hprod : (fun ξ ↦ (Real.sqrt (nr * nc) • (Matrix.unitaryDFT2D nr nc *ᵥ Gr) ξ) *
      (Matrix.unitaryDFT2D nr nc *ᵥ res) ξ) =
      Matrix.unitaryDFT2D nr nc *ᵥ Matrix.circConv2D Gr res := by
    rw [Matrix.unitaryDFT2D_mulVec_circConv2D]; ext ξ; rw [Nat.cast_mul, smul_mul_assoc]
  rw [hprod, Matrix.unitaryDFT2D_conjTranspose_mulVec_self]
/-- Discrete FANS Lippmann–Schwinger identity: `A_r *ᵥ u = f + (A_r - A) *ᵥ u ↔ A *ᵥ u = f`. -/
theorem fans_lippmann_mulVec_iff {I : Type*} [Fintype I] (A Ar : Matrix I I ℝ) (f u : I → ℝ) :
    Ar *ᵥ u = f + (Ar - A) *ᵥ u ↔ A *ᵥ u = f := by
  rw [Matrix.sub_mulVec]; exact ⟨fun h ↦ funext fun i ↦ by
      have hi := congr_fun h i; simp only [Pi.add_apply, Pi.sub_apply] at hi; linarith,
    fun h ↦ funext fun i ↦ by have hi := congr_fun h i; simp [hi]⟩
/-- Discrete FANS reference-stiffness preconditioning for positive definite `A_r`. -/
theorem fans_precond_mulVec_iff {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
    {Ar : Matrix I I ℝ} (hAr : Ar.PosDef) (f u : I → ℝ) :
    Ar⁻¹.PosDef ∧ ((Ar⁻¹ * A) *ᵥ u = Ar⁻¹ *ᵥ f ↔ A *ᵥ u = f) ∧
      ((Ar⁻¹ * A) *ᵥ u = Ar⁻¹ *ᵥ f ↔ Ar *ᵥ u = f + (Ar - A) *ᵥ u) := by
  have heq := Matrix.leftPrecond_mulVec_eq_iff (A := A) hAr.isUnit f u
  exact ⟨posDef_inv hAr, heq, heq.trans (fans_lippmann_mulVec_iff A Ar f u).symm⟩
section FANS2D
variable (nr nc c : ℕ) (ΦHat : Fin c → Fin c → Fin nr × Fin nc → ℂ)
/-- Multi-channel 2D Fourier FANS preconditioner action `s_i = Fᴴ (∑_j Φ_hat_{ij} ⊙ (F r_j))`. -/
noncomputable def fansPrecond2D (r : Fin c → Fin nr × Fin nc → ℂ) : Fin c → Fin nr × Fin nc → ℂ :=
  fun i ↦ (Matrix.unitaryDFT2D nr nc)ᴴ *ᵥ
    ∑ j : Fin c, fun ξ ↦ ΦHat i j ξ * (Matrix.unitaryDFT2D nr nc *ᵥ r j) ξ
theorem fansPrecond2D_def (r : Fin c → Fin nr × Fin nc → ℂ) : fansPrecond2D nr nc c ΦHat r =
    fun i ↦ (Matrix.unitaryDFT2D nr nc)ᴴ *ᵥ
      ∑ j : Fin c, fun ξ ↦ ΦHat i j ξ * (Matrix.unitaryDFT2D nr nc *ᵥ r j) ξ := by rfl
@[simp, grind =] theorem fansPrecond2D_apply (r : Fin c → Fin nr × Fin nc → ℂ) (i : Fin c) :
    fansPrecond2D nr nc c ΦHat r i = (Matrix.unitaryDFT2D nr nc)ᴴ *ᵥ
      ∑ j : Fin c, fun ξ ↦ ΦHat i j ξ * (Matrix.unitaryDFT2D nr nc *ᵥ r j) ξ := by rfl
/-- Bundled `ℂ`-linear operator form of `fansPrecond2D`. -/
noncomputable def fansPrecond2DLin :
    (Fin c → Fin nr × Fin nc → ℂ) →ₗ[ℂ] (Fin c → Fin nr × Fin nc → ℂ) where
  toFun := fansPrecond2D nr nc c ΦHat
  map_add' r₁ r₂ := by
    ext i p; simp [fansPrecond2D_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_add,
      Finset.sum_add_distrib]
  map_smul' α r := by
    ext i p
    have hs : (∑ j : Fin c, fun ξ ↦ ΦHat i j ξ * (Matrix.unitaryDFT2D nr nc *ᵥ (α • r) j) ξ) =
        α • (∑ j : Fin c, fun ξ ↦ ΦHat i j ξ * (Matrix.unitaryDFT2D nr nc *ᵥ r j) ξ) := by
      ext ξ; simp only [Finset.sum_apply, Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [RingHom.id_apply, Pi.smul_apply, fansPrecond2D_apply, fansPrecond2D_apply, hs,
      Matrix.mulVec_smul, Pi.smul_apply]
@[simp, grind =] theorem fansPrecond2DLin_apply (r : Fin c → Fin nr × Fin nc → ℂ) :
    fansPrecond2DLin nr nc c ΦHat r = fansPrecond2D nr nc c ΦHat r := by rfl
/-- Assembled block-BCCB matrix representation of the 2D FANS preconditioner. -/
noncomputable def fansPrecondMatrix2D :
    Matrix (Fin c × (Fin nr × Fin nc)) (Fin c × (Fin nr × Fin nc)) ℂ :=
  Matrix.of fun ip jq ↦ ((Matrix.unitaryDFT2D nr nc)ᴴ * Matrix.diagonal (ΦHat ip.1 jq.1) *
    Matrix.unitaryDFT2D nr nc) ip.2 jq.2
theorem fansPrecondMatrix2D_def : fansPrecondMatrix2D nr nc c ΦHat = Matrix.of fun ip jq ↦
    ((Matrix.unitaryDFT2D nr nc)ᴴ * Matrix.diagonal (ΦHat ip.1 jq.1) *
      Matrix.unitaryDFT2D nr nc) ip.2 jq.2 := by rfl
@[simp, grind =] theorem fansPrecondMatrix2D_apply (ip jq : Fin c × (Fin nr × Fin nc)) :
    fansPrecondMatrix2D nr nc c ΦHat ip jq = ((Matrix.unitaryDFT2D nr nc)ᴴ *
      Matrix.diagonal (ΦHat ip.1 jq.1) * Matrix.unitaryDFT2D nr nc) ip.2 jq.2 := by rfl
/-- Exact agreement between `fansPrecondMatrix2D *ᵥ Function.uncurry r` and `fansPrecond2D`. -/
theorem fansPrecondMatrix2D_mulVec_uncurry (r : Fin c → Fin nr × Fin nc → ℂ) :
    fansPrecondMatrix2D nr nc c ΦHat *ᵥ Function.uncurry r =
      Function.uncurry (fansPrecond2D nr nc c ΦHat r) := by
  ext ⟨i, p⟩; rw [Function.uncurry_apply_pair, fansPrecond2D_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type]
  have hblock : ∀ j : Fin c,
      ∑ x : Fin nr × Fin nc, fansPrecondMatrix2D nr nc c ΦHat (i, p) (j, x) *
        Function.uncurry r (j, x) = ((Matrix.unitaryDFT2D nr nc)ᴴ *ᵥ
        fun ξ ↦ ΦHat i j ξ * (Matrix.unitaryDFT2D nr nc *ᵥ r j) ξ) p := fun j ↦ by
    change (((Matrix.unitaryDFT2D nr nc)ᴴ * Matrix.diagonal (ΦHat i j) *
        Matrix.unitaryDFT2D nr nc) *ᵥ r j) p = _
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 2; ext ξ; simp [Matrix.mulVec_diagonal]
  rw [Finset.sum_congr rfl fun j _ ↦ hblock j]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm
end FANS2D
/-- Exact agreement between `fansPrecond2D` and channelwise 2D circular convolution. -/
theorem fansPrecond2D_eq_sum_circConv2D (nr nc c : ℕ) [NeZero nr] [NeZero nc]
    (Φ : Fin c → Fin c → Fin nr × Fin nc → ℂ) (r : Fin c → Fin nr × Fin nc → ℂ) (i : Fin c) :
    fansPrecond2D nr nc c
      (fun i j ξ ↦ Real.sqrt (nr * nc) • (Matrix.unitaryDFT2D nr nc *ᵥ Φ i j) ξ) r i =
      ∑ j : Fin c, Matrix.circConv2D (Φ i j) (r j) := by
  rw [fansPrecond2D_apply]
  have hterm : ∀ j : Fin c,
      (fun ξ ↦ (Real.sqrt (nr * nc) • (Matrix.unitaryDFT2D nr nc *ᵥ Φ i j) ξ) *
        (Matrix.unitaryDFT2D nr nc *ᵥ r j) ξ) =
      Matrix.unitaryDFT2D nr nc *ᵥ Matrix.circConv2D (Φ i j) (r j) := fun j ↦ by
    rw [Matrix.unitaryDFT2D_mulVec_circConv2D]; ext ξ; rw [Nat.cast_mul, smul_mul_assoc]
  simp_rw [hterm, ← Matrix.mulVecLin_apply, ← map_sum, Matrix.mulVecLin_apply,
    Matrix.unitaryDFT2D_conjTranspose_mulVec_self]
end MoulinecSuquetAndFANS

/-! ### Non-Degenerate Intended-Domain Witness for `PCGState`, `pcgRunIter`, and `jacobiPrecond` -/

section ConcreteWitness
/-- Non-degenerate `Fin 2` witness instantiating `PCGState`, `pcgInit`, `pcgStep`, `pcgRunIter`,
and `jacobiPrecond` on `A = diagonal ![4, 1]` with `f = ![4, 1]` and `u₀ = 0`. -/
theorem exists_pcgState_jacobi_cg_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]; let f : Fin 2 → ℝ := ![4, 1]
    A.PosDef ∧ (jacobiPrecond A).PosDef ∧ (pcgRunIter A 1 f 0 0).sol ≠ A⁻¹ *ᵥ f ∧
      (pcgRunIter A 1 f 0 2).sol = A⁻¹ *ᵥ f ∧ (pcgRunIter A 1 f 0 2).res = 0 ∧
      (pcgRunIter A (jacobiPrecond A) f 0 1).sol = A⁻¹ *ᵥ f ∧
      (pcgRunIter A (jacobiPrecond A) f 0 1).res = 0 := by
  intro A f
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hAinv : A⁻¹ = Matrix.diagonal ![4⁻¹, 1] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAinv_f : A⁻¹ *ᵥ f = ![1, 1] := by
    rw [hAinv]; ext i; fin_cases i <;> simp [f, Matrix.mulVec_diagonal]
  have hne0 : (pcgRunIter A 1 f 0 0).sol ≠ A⁻¹ *ᵥ f := by
    rw [pcgRunIter_zero, pcgInit_sol, hAinv_f]; intro h0; simpa using congr_fun h0 0
  obtain ⟨hsol2, hres2⟩ := cgRunIter_sol_eq_of_card_le hA f 0 (m := 2) (by simp)
  have hr0_ne : (pcgRunIter A (jacobiPrecond A) f 0 0).res ≠ 0 := by
    rw [pcgRunIter_zero, pcgInit_res, Matrix.mulVec_zero, sub_zero]
    intro h0; simpa [f] using congr_fun h0 0
  have hjac1 : (pcgRunIter A (jacobiPrecond A) f 0 1).sol = ![1, 1] := by
    rw [pcgRunIter_succ_of_res_ne_zero A (jacobiPrecond A) f 0 hr0_ne]
    ext i; fin_cases i <;> simp [pcgStep_def, pcgInit_def, jacobiPrecond_def, A, f,
      Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hjac1_res : (pcgRunIter A (jacobiPrecond A) f 0 1).res = 0 := by
    rw [pcgRunIter_res_eq, hjac1]; ext i; fin_cases i <;> simp [A, f, Matrix.mulVec_diagonal]
  exact ⟨hA, posDef_jacobiPrecond hA, hne0, hsol2, hres2, hjac1.trans hAinv_f.symm, hjac1_res⟩
end ConcreteWitness
end Papers.arxiv_2508_02681
