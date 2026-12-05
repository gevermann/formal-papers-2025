module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Bart P. G. Van Parys,
   Henry Lam, Michael I. Jordan, "Stochastic Optimization with Optimal Importance Sampling",
   arXiv:2504.03560, https://arxiv.org/abs/2504.03560. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Calculus.Gradient
import PaperLib.Analysis.SpecificLimits.StolzCesaro
import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

/-!
# Asymptotic Optimality in Constrained Stochastic Optimization

Polyhedral constrained stochastic optimization, active/inactive constraint partitions,
Moore–Penrose nullspace projectors, KKT optimality, RM-SA, PR-SA, and NDA iterations, and the
projected-gradient CLT (`arXiv:2504.03560`, Section 2) under standard Lean axioms.
-/

public section
open Bornology Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2504_03560
local notation "Euc" => EuclideanSpace ℝ
local notation:1024 "EucV" n:1024 => EuclideanSpace ℝ (Fin n)
local notation:1024 "Mat" m:1024 n:1024 => Matrix (Fin m) (Fin n) ℝ
local notation:1024 "stdB" n:1024 => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin n) ℝ)
local notation:1024 "toLin" M:1024 => Matrix.toEuclideanLin M
local notation "MP" => LinearMap.moorePenroseInverse
local notation "toCLM" => LinearMap.toContinuousLinearMap
local notation "covM" => TauCeti.covMatrix
local notation "mvG" => multivariateGaussian
variable {p s r : ℕ} {A : Mat p s} {b : Fin p → ℝ} {θ θStar θ₁ θ₂ v : EucV s} {f : EucV s → ℝ}

/-! ### 1. Polyhedral Feasible Set and Active/Inactive Constraint Partition -/
section ExplicitPolyhedron
variable (A : Mat p s) (b : Fin p → ℝ) (θ v : EucV s)
/-- Polyhedral feasible region `{θ ∈ ℝ^s | A θ ≤ b}` defined by row-wise linear inequalities. -/
def polyhedron : Set (EucV s) := {θ | ∀ j : Fin p, (A *ᵥ θ.ofLp) j ≤ b j}
theorem polyhedron_def : polyhedron A b = {θ | ∀ j : Fin p, (A *ᵥ θ.ofLp) j ≤ b j} := by rfl
theorem convex_polyhedron : Convex ℝ (polyhedron A b) := fun x hx y hy c₁ c₂ hc₁ hc₂ hsum j ↦ by
  rw [show (A *ᵥ (c₁ • x + c₂ • y).ofLp) j = c₁ * (A *ᵥ x.ofLp) j + c₂ * (A *ᵥ y.ofLp) j by
    simp [Matrix.mulVec_add, Matrix.mulVec_smul]]
  linarith [mul_nonneg hc₁ (sub_nonneg.mpr (hx j)), mul_nonneg hc₂ (sub_nonneg.mpr (hy j)),
    show c₁ * b j + c₂ * b j = b j by linear_combination b j * hsum]
theorem isClosed_polyhedron : IsClosed (polyhedron A b) := by
  rw [show polyhedron A b = ⋂ j, {θ | toLin A θ j ≤ b j} by
    ext; simp [polyhedron_def, Matrix.toLpLin_apply]]
  exact isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const
/-- Finite set of active constraint indices `{j | (A θ)_j = b_j}` at `θ`. -/
noncomputable def activeFinset : Finset (Fin p) :=
  @Finset.filter _ (fun j ↦ (A *ᵥ θ.ofLp) j = b j) (Classical.decPred _) .univ
theorem activeFinset_def : activeFinset A b θ =
    @Finset.filter _ (fun j ↦ (A *ᵥ θ.ofLp) j = b j) (Classical.decPred _) .univ := by rfl
/-- Finite set of strictly inactive constraint indices `{j | (A θ)_j < b_j}` at `θ`. -/
noncomputable def inactiveFinset : Finset (Fin p) :=
  @Finset.filter _ (fun j ↦ (A *ᵥ θ.ofLp) j < b j) (Classical.decPred _) .univ
theorem inactiveFinset_def : inactiveFinset A b θ =
    @Finset.filter _ (fun j ↦ (A *ᵥ θ.ofLp) j < b j) (Classical.decPred _) .univ := by rfl
/-- Submatrix `A_a^θ` of rows of `A` indexed by `activeFinset A b θ`. -/
noncomputable def activeMatrix : Matrix ↥(activeFinset A b θ) (Fin s) ℝ := A.submatrix (↑) id
theorem activeMatrix_def : activeMatrix A b θ = A.submatrix Subtype.val id := by rfl
@[local simp] theorem activeMatrix_apply (j k) : activeMatrix A b θ j k = A j.1 k := by rfl
@[local simp] theorem toEuclideanLin_activeMatrix_apply (j : ↥(activeFinset A b θ)) :
    toLin (activeMatrix A b θ) v j = (A *ᵥ v.ofLp) j.1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
/-- Subvector `b_a^θ` of right-hand side entries indexed by `activeFinset A b θ`. -/
noncomputable def activeRhs : Euc ↥(activeFinset A b θ) := toLp 2 fun j ↦ b j.1
theorem activeRhs_def : activeRhs A b θ = toLp 2 fun j ↦ b j.1 := by rfl
@[local simp] theorem activeRhs_apply (j) : activeRhs A b θ j = b j.1 := by rfl
/-- Submatrix `A_i^θ` of rows of `A` indexed by `inactiveFinset A b θ`. -/
noncomputable def inactiveMatrix : Matrix ↥(inactiveFinset A b θ) (Fin s) ℝ := A.submatrix (↑) id
theorem inactiveMatrix_def : inactiveMatrix A b θ = A.submatrix Subtype.val id := by rfl
@[local simp] theorem inactiveMatrix_apply (j k) : inactiveMatrix A b θ j k = A j.1 k := by rfl
/-- Subvector `b_i^θ` of right-hand side entries indexed by `inactiveFinset A b θ`. -/
noncomputable def inactiveRhs : Euc ↥(inactiveFinset A b θ) := toLp 2 fun j ↦ b j.1
theorem inactiveRhs_def : inactiveRhs A b θ = toLp 2 fun j ↦ b j.1 := by rfl
@[local simp] theorem inactiveRhs_apply (j) : inactiveRhs A b θ j = b j.1 := by rfl
/-- Nullspace `{v ∈ ℝ^s | A_a^θ v = 0}` of the active constraint submatrix at `θ`. -/
noncomputable def activeNullspace : Submodule ℝ (EucV s) := (toLin (activeMatrix A b θ)).ker
theorem activeNullspace_def : activeNullspace A b θ = (toLin (activeMatrix A b θ)).ker := by rfl
theorem disjoint_activeFinset_inactiveFinset :
    Disjoint (activeFinset A b θ) (inactiveFinset A b θ) := Finset.disjoint_left.mpr fun _ ha hi ↦
  (Finset.mem_filter.mp hi).2.ne (Finset.mem_filter.mp ha).2
end ExplicitPolyhedron
attribute [local simp] activeMatrix_apply toEuclideanLin_activeMatrix_apply activeRhs_apply
  inactiveMatrix_apply inactiveRhs_apply
@[local simp] theorem mem_polyhedron_iff :
    θ ∈ polyhedron A b ↔ ∀ j : Fin p, (A *ᵥ θ.ofLp) j ≤ b j := by rfl
theorem isCompact_polyhedron_of_isBounded (hbdd : IsBounded (polyhedron A b)) :
    IsCompact (polyhedron A b) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_polyhedron A b) hbdd
theorem polyhedron_zero_eq_univ (hb : ∀ j, 0 ≤ b j) : polyhedron (0 : Mat p s) b = Set.univ :=
  eq_univ_of_forall fun _ j ↦ by simp [hb j]
@[local simp] theorem mem_activeFinset_iff {j : Fin p} :
    j ∈ activeFinset A b θ ↔ (A *ᵥ θ.ofLp) j = b j := by simp [activeFinset_def]
@[local simp] theorem mem_inactiveFinset_iff {j : Fin p} :
    j ∈ inactiveFinset A b θ ↔ (A *ᵥ θ.ofLp) j < b j := by simp [inactiveFinset_def]
theorem activeFinset_union_inactiveFinset_eq_univ (hθ : θ ∈ polyhedron A b) :
    activeFinset A b θ ∪ inactiveFinset A b θ = Finset.univ := by
  classical ext j; simp [eq_or_lt_of_le (hθ j)]
theorem activeFinset_eq_of_active_inactive (hθStar : θStar ∈ polyhedron A b)
    (hact : ∀ j ∈ activeFinset A b θStar, (A *ᵥ θ.ofLp) j = b j)
    (hinact : ∀ j ∈ inactiveFinset A b θStar, (A *ᵥ θ.ofLp) j < b j) :
    activeFinset A b θ = activeFinset A b θStar ∧
      inactiveFinset A b θ = inactiveFinset A b θStar := by
  refine ⟨Finset.ext fun j ↦ ?_, Finset.ext fun j ↦ ?_⟩ <;>
    rcases eq_or_lt_of_le (hθStar j) with h | h
  exacts [by simp [h, hact j (mem_activeFinset_iff.mpr h)],
    by simp [h.ne, (hinact j (mem_inactiveFinset_iff.mpr h)).ne],
    by simp [h, hact j (mem_activeFinset_iff.mpr h)],
    by simp [h, hinact j (mem_inactiveFinset_iff.mpr h)]]
@[local simp] theorem mem_activeNullspace_iff :
    v ∈ activeNullspace A b θ ↔ ∀ j ∈ activeFinset A b θ, (A *ᵥ v.ofLp) j = 0 := by
  rw [activeNullspace_def, LinearMap.mem_ker]; exact ⟨fun hv j hj ↦ by
    simpa using congr_arg (fun w : Euc ↥(activeFinset A b θ) ↦ w ⟨j, hj⟩) hv,
    fun hv ↦ by ext ⟨j, hj⟩; simpa using hv j hj⟩

/-! ### 2. Orthogonal Projector onto the Active Nullspace via Moore–Penrose Inverse -/
section Projector
variable (A : Mat p s) (b : Fin p → ℝ) (θ v : EucV s)
/-- Orthogonal projector `P_{A_a^θ} = I - A_aᵀ (A_a A_aᵀ)† A_a` onto `activeNullspace A b θ`. -/
noncomputable def activeProjector : EucV s →ₗ[ℝ] EucV s :=
  let L := toLin (activeMatrix A b θ); LinearMap.id - L.adjoint ∘ₗ MP (L ∘ₗ L.adjoint) ∘ₗ L
theorem activeProjector_def : activeProjector A b θ = let L := toLin (activeMatrix A b θ)
    LinearMap.id - L.adjoint ∘ₗ MP (L ∘ₗ L.adjoint) ∘ₗ L := by rfl
/-- `activeProjector A b θ` coincides with `(activeNullspace A b θ).starProjection`. -/
theorem activeProjector_eq_starProjection :
    activeProjector A b θ = (activeNullspace A b θ).starProjection.toLinearMap := by
  let L := toLin (activeMatrix A b θ); let M := L ∘ₗ L.adjoint
  have hMP := M.isMoorePenroseInverse_moorePenroseInverse
  ext x : 1; change activeProjector A b θ x = (activeNullspace A b θ).starProjection x; symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [activeNullspace_def, LinearMap.mem_ker]; set z := L (activeProjector A b θ x)
    have hMMz : (M ∘ₗ MP M) z = 0 := by
      rw [LinearMap.comp_apply, show z = L x - M (MP M (L x)) by
        simp [z, activeProjector_def, L, M], map_sub, map_sub, hMP.apply_apply_apply' _, sub_self]
    have hMz : ⟪z, M z⟫ = 0 := (congr_arg (⟪z, ·⟫) (hMP.apply_apply_apply z)).symm.trans <|
      (hMP.isSymmetric_comp z (M z)).symm.trans (by rw [hMMz, inner_zero_left])
    have hLz := inner_self_eq_zero.mp ((LinearMap.adjoint_inner_left L _ z).trans hMz)
    exact inner_self_eq_zero.mp <| (LinearMap.adjoint_inner_left L _ z).symm.trans (by simp [hLz])
  · rw [show x - activeProjector A b θ x = L.adjoint (MP M (L x)) by
      simp [activeProjector_def, L, M], LinearMap.adjoint_inner_left, LinearMap.mem_ker.mp hw,
      inner_zero_right]
theorem isSymmetric_activeProjector : (activeProjector A b θ).IsSymmetric := fun x y ↦ by
  rw [activeProjector_eq_starProjection]; exact Submodule.inner_starProjection_left_eq_right _ x y
@[local simp] theorem activeProjector_comp_self :
    activeProjector A b θ ∘ₗ activeProjector A b θ = activeProjector A b θ := by
  ext x : 1; rw [LinearMap.comp_apply, activeProjector_eq_starProjection]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ x)
@[local simp] theorem activeProjector_apply_idem :
    activeProjector A b θ (activeProjector A b θ v) = activeProjector A b θ v :=
  congr_arg (· v) (activeProjector_comp_self A b θ)
theorem activeProjector_mem_activeNullspace :
    activeProjector A b θ v ∈ activeNullspace A b θ := by
  rw [activeProjector_eq_starProjection]; exact Submodule.starProjection_apply_mem _ v
theorem norm_activeProjector_apply_le : ‖activeProjector A b θ v‖ ≤ ‖v‖ := by
  rw [activeProjector_eq_starProjection]; exact Submodule.norm_starProjection_apply_le _ v
@[local simp] theorem activeProjector_comp_adjoint_activeMatrix :
    activeProjector A b θ ∘ₗ (toLin (activeMatrix A b θ)).adjoint = 0 := by
  ext y : 1; rw [LinearMap.comp_apply, LinearMap.zero_apply, activeProjector_eq_starProjection]
  change (activeNullspace A b θ).starProjection _ = 0
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]; intro u hu
  rw [LinearMap.adjoint_inner_right, LinearMap.mem_ker.mp hu, inner_zero_left]
/-- Matrix representation of `activeProjector A b θ` in the standard Euclidean basis. -/
noncomputable def activeProjectorMatrix : Mat s s :=
  LinearMap.toMatrix (stdB s) (stdB s) (activeProjector A b θ)
theorem activeProjectorMatrix_def : activeProjectorMatrix A b θ =
    LinearMap.toMatrix (stdB s) (stdB s) (activeProjector A b θ) := by rfl
@[local simp] theorem toEuclideanLin_activeProjectorMatrix :
    toLin (activeProjectorMatrix A b θ) = activeProjector A b θ := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]; exact Matrix.toLin_toMatrix _ _ _
theorem isSymm_activeProjectorMatrix : (activeProjectorMatrix A b θ).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.isSymmetric_toEuclideanLin_iff,
    toEuclideanLin_activeProjectorMatrix]; exact isSymmetric_activeProjector A b θ
end Projector
attribute [local simp] activeProjector_comp_self activeProjector_apply_idem
  activeProjector_comp_adjoint_activeMatrix toEuclideanLin_activeProjectorMatrix
theorem activeProjector_apply_eq_self_iff :
    activeProjector A b θ v = v ↔ v ∈ activeNullspace A b θ := by
  rw [activeProjector_eq_starProjection]; exact Submodule.starProjection_eq_self_iff
theorem activeProjector_apply_eq_zero_iff :
    activeProjector A b θ v = 0 ↔ v ∈ (activeNullspace A b θ)ᗮ := by
  rw [activeProjector_eq_starProjection]; exact Submodule.starProjection_apply_eq_zero_iff _
theorem activeProjector_congr_activeFinset (h : activeFinset A b θ₁ = activeFinset A b θ₂) :
    activeProjector A b θ₁ = activeProjector A b θ₂ := by
  simp [activeProjector_eq_starProjection, show activeNullspace A b θ₁ = activeNullspace A b θ₂ by
    ext; simp [mem_activeNullspace_iff, h]]
private lemma inner_transpose_toEuclideanLin (A : Mat p s) (lam : Fin p → ℝ) (v : EucV s) :
    ⟪toLin A.transpose (toLp 2 lam), v⟫ = ∑ j, lam j * (A *ᵥ v.ofLp) j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 3. Expected Objective, Euclidean Hessian, and `AssumptionSO` -/
section ObjDefs
variable (F : EucV s → EucV r → ℝ) (ℙ₀ : Measure (EucV r))
  (f : EucV s → ℝ) (θ v : EucV s) (x : EucV r)
/-- Population objective `f(θ) = ∫ F(θ, x) dℙ₀(x)` of a stochastic optimization problem. -/
noncomputable def expectedObj : ℝ := ∫ y, F θ y ∂ℙ₀
theorem expectedObj_def : expectedObj F ℙ₀ = fun θ ↦ ∫ y, F θ y ∂ℙ₀ := by rfl
@[local simp] theorem expectedObj_apply : expectedObj F ℙ₀ θ = ∫ y, F θ y ∂ℙ₀ := by rfl
/-- Sample gradient `G(θ, x) = ∇_θ F(θ, x)` with respect to the decision vector `θ`. -/
noncomputable def stochGrad : EucV s := gradient (F · x) θ
theorem stochGrad_def : stochGrad F = fun θ x ↦ gradient (F · x) θ := by rfl
@[local simp] theorem stochGrad_apply : stochGrad F θ x = gradient (F · x) θ := by rfl
/-- Euclidean Hessian linear endomorphism `∇² f(θ) = D(∇ f)(θ)` on `EuclideanSpace ℝ (Fin s)`. -/
noncomputable def hessianLin : EucV s →ₗ[ℝ] EucV s := (fderiv ℝ (gradient f) θ).toLinearMap
theorem hessianLin_def : hessianLin f θ = (fderiv ℝ (gradient f) θ).toLinearMap := by rfl
@[local simp] theorem hessianLin_apply : hessianLin f θ v = fderiv ℝ (gradient f) θ v := by rfl
/-- Standard-basis matrix representation of `hessianLin f θ`. -/
noncomputable def hessianMatrix : Mat s s := LinearMap.toMatrix (stdB s) (stdB s) (hessianLin f θ)
theorem hessianMatrix_def :
    hessianMatrix f θ = LinearMap.toMatrix (stdB s) (stdB s) (hessianLin f θ) := by rfl
@[local simp] theorem toEuclideanLin_hessianMatrix :
    toLin (hessianMatrix f θ) = hessianLin f θ := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]; exact Matrix.toLin_toMatrix _ _ _
end ObjDefs
attribute [local simp] expectedObj_apply stochGrad_apply hessianLin_apply
  toEuclideanLin_hessianMatrix
theorem convexOn_expectedObj_of_convex {F : EucV s → EucV r → ℝ} {ℙ₀ : Measure (EucV r)}
    (hconv : ∀ x, ConvexOn ℝ (polyhedron A b) (F · x))
    (hint : ∀ θ ∈ polyhedron A b, Integrable (F θ) ℙ₀) :
    ConvexOn ℝ (polyhedron A b) (expectedObj F ℙ₀) := by
  refine ⟨convex_polyhedron A b, fun θ₁ hθ₁ θ₂ hθ₂ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  simp only [expectedObj_apply, smul_eq_mul]; have h₁ := (hint θ₁ hθ₁).const_mul c₁
  have h₂ := (hint θ₂ hθ₂).const_mul c₂
  refine (integral_mono (hint _ ((convex_polyhedron A b) hθ₁ hθ₂ hc₁ hc₂ hsum)) (h₁.add h₂)
    fun x ↦ (hconv x).2 hθ₁ hθ₂ hc₁ hc₂ hsum).trans_eq ?_
  change ∫ x, c₁ * F θ₁ x + c₂ * F θ₂ x ∂ℙ₀ = _; rw [integral_add h₁ h₂, integral_const_mul,
    integral_const_mul]
theorem exists_isMinOn_polyhedron (hne : (polyhedron A b).Nonempty)
    (hbdd : IsBounded (polyhedron A b)) (hcont : ContinuousOn f (polyhedron A b)) :
    ∃ θStar ∈ polyhedron A b, IsMinOn f (polyhedron A b) θStar :=
  (isCompact_polyhedron_of_isBounded hbdd).exists_isMinOn hne hcont
private lemma hasFDerivAt_gradient_toDual (hf : ContDiffAt ℝ 2 f θ) : HasFDerivAt (gradient f)
    ((InnerProductSpace.toDual ℝ (EucV s)).symm.toContinuousLinearMap.comp
      (fderiv ℝ (fderiv ℝ f) θ)) θ := by
  have hfd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [show gradient f = (InnerProductSpace.toDual ℝ (EucV s)).symm ∘ fderiv ℝ f by ext; rfl]
  exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.hasFDerivAt.comp
    θ hfd.hasFDerivAt
theorem hasFDerivAt_gradient_of_contDiffAt_two (hf : ContDiffAt ℝ 2 f θ) :
    HasFDerivAt (gradient f) (fderiv ℝ (gradient f) θ) θ :=
  (hasFDerivAt_gradient_toDual hf).differentiableAt.hasFDerivAt
theorem isSymm_hessianMatrix_of_contDiffAt_two (hf : ContDiffAt ℝ 2 f θ) :
    (hessianMatrix f θ).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.isSymmetric_toEuclideanLin_iff,
    toEuclideanLin_hessianMatrix]; intro v w
  rw [hessianLin_apply, hessianLin_apply, (hasFDerivAt_gradient_toDual hf).fderiv]
  change ⟪(InnerProductSpace.toDual ℝ (EucV s)).symm (fderiv ℝ (fderiv ℝ f) θ v), w⟫ =
    ⟪v, (InnerProductSpace.toDual ℝ (EucV s)).symm (fderiv ℝ (fderiv ℝ f) θ w)⟫
  rw [InnerProductSpace.toDual_symm_apply, real_inner_comm _ v,
    InnerProductSpace.toDual_symm_apply]; exact (hf.isSymmSndFDerivAt (by simp)).eq v w
/-- Structural assumptions on the polyhedral optimization problem `min_{θ ∈ Θ} f(θ)`. -/
structure AssumptionSO (A : Mat p s) (b : Fin p → ℝ) (f : EucV s → ℝ)
    (θStar : EucV s) : Prop where
  /-- Convexity of the objective `f` on `polyhedron A b`. -/
  convexOn : ConvexOn ℝ (polyhedron A b) f
  /-- Continuous differentiability of `f` on an open neighborhood of `polyhedron A b`. -/
  contDiffOn_one : ∃ U : Set (EucV s), IsOpen U ∧ polyhedron A b ⊆ U ∧ ContDiffOn ℝ 1 f U
  /-- Twice continuous differentiability of `f` on an open neighborhood of `θStar`. -/
  contDiffOn_two : ∃ V : Set (EucV s), IsOpen V ∧ θStar ∈ V ∧ ContDiffOn ℝ 2 f V
  /-- Feasibility of the minimizer `θStar`. -/
  mem_polyhedron : θStar ∈ polyhedron A b
  /-- Strict global optimality of `θStar` on `polyhedron A b`. -/
  unique_minimizer : ∀ θ ∈ polyhedron A b, θ ≠ θStar → f θStar < f θ
  /-- Symmetric positive definiteness of the Euclidean Hessian at `θStar`. -/
  posDef_hessian : (hessianMatrix f θStar).PosDef
  /-- Boundedness of the polyhedral feasible set `polyhedron A b`. -/
  isBounded : IsBounded (polyhedron A b)
theorem assumptionSO_iff : AssumptionSO A b f θStar ↔
    ConvexOn ℝ (polyhedron A b) f ∧ (∃ U, IsOpen U ∧ polyhedron A b ⊆ U ∧ ContDiffOn ℝ 1 f U) ∧
      (∃ V, IsOpen V ∧ θStar ∈ V ∧ ContDiffOn ℝ 2 f V) ∧ θStar ∈ polyhedron A b ∧
      (∀ θ ∈ polyhedron A b, θ ≠ θStar → f θStar < f θ) ∧
      (hessianMatrix f θStar).PosDef ∧ IsBounded (polyhedron A b) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩
theorem AssumptionSO.differentiableAt_of_mem (h : AssumptionSO A b f θStar)
    (hθ : θ ∈ polyhedron A b) : DifferentiableAt ℝ f θ :=
  let ⟨_, hUo, hUs, hUc⟩ := h.contDiffOn_one
  (hUc.contDiffAt (hUo.mem_nhds (hUs hθ))).differentiableAt one_ne_zero
theorem AssumptionSO.continuousOn_gradient (h : AssumptionSO A b f θStar) :
    ContinuousOn (gradient f) (polyhedron A b) := by
  rcases h.contDiffOn_one with ⟨U, hUo, hUs, hUc⟩
  have hfd := (hUc.continuousOn_fderivWithin hUo.uniqueDiffOn (le_refl 1)).congr fun _ hy ↦
    (fderivWithin_of_isOpen hUo hy).symm
  rw [show gradient f = (InnerProductSpace.toDual ℝ (EucV s)).symm ∘ fderiv ℝ f by ext; rfl]
  exact ((InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn hfd).mono hUs
theorem AssumptionSO.isCompact_polyhedron (h : AssumptionSO A b f θStar) :
    IsCompact (polyhedron A b) := isCompact_polyhedron_of_isBounded h.isBounded
theorem AssumptionSO.isMinOn (h : AssumptionSO A b f θStar) : IsMinOn f (polyhedron A b) θStar :=
  fun θ hθ ↦ if hne : θ = θStar then hne ▸ le_rfl else (h.unique_minimizer θ hθ hne).le
theorem AssumptionSO.hasFDerivAt_gradient_θStar (h : AssumptionSO A b f θStar) :
    HasFDerivAt (gradient f) (fderiv ℝ (gradient f) θStar) θStar :=
  let ⟨_, hVo, hVm, hVc⟩ := h.contDiffOn_two
  hasFDerivAt_gradient_of_contDiffAt_two (hVc.contDiffAt (hVo.mem_nhds hVm))

/-! ### 4. Polyhedral KKT Optimality Conditions -/
private lemma hasDerivAt_ray_zero (hf : DifferentiableAt ℝ f θStar) (d : EucV s) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (f (θStar + t • d) - f θStar)) (𝓝[>] 0)
      (𝓝 ⟪gradient f θStar, d⟫) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ θStar + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add θStar
  rw [inner_gradient_left]; simpa [Function.comp_def, sub_zero] using
    ((show HasFDerivAt f _ (θStar + (0 : ℝ) • d) by simpa using hf.hasFDerivAt).comp_hasDerivAt 0
      h1).tendsto_slope_zero_right
private lemma inner_gradient_tangent_nonneg_of_isLocalMinOn (hθStar : θStar ∈ polyhedron A b)
    (hmin : IsLocalMinOn f (polyhedron A b) θStar) (hf : DifferentiableAt ℝ f θStar)
    {d : EucV s} (hd : ∀ j ∈ activeFinset A b θStar, (A *ᵥ d.ofLp) j ≤ 0) :
    0 ≤ ⟪gradient f θStar, d⟫ := by
  have hlim : Tendsto (fun t : ℝ ↦ θStar + t • d) (𝓝[>] 0) (𝓝 θStar) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ ↦ θStar + t • d).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hfeas : ∀ᶠ t : ℝ in 𝓝[>] 0, θStar + t • d ∈ polyhedron A b := eventually_all.mpr fun j ↦ by
    have hlin (t : ℝ) : (A *ᵥ (θStar + t • d).ofLp) j = (A *ᵥ θStar.ofLp) j +
        t * (A *ᵥ d.ofLp) j := by simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    by_cases hj : j ∈ activeFinset A b θStar
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [hlin t, mem_activeFinset_iff.mp hj]; nlinarith [hd j hj]
    · have hlt := lt_of_le_of_ne (hθStar j) (mt mem_activeFinset_iff.mpr hj)
      filter_upwards [nhdsWithin_le_nhds (((by fun_prop : Continuous fun t : ℝ ↦
        (A *ᵥ θStar.ofLp) j + t * (A *ᵥ d.ofLp) j).tendsto 0).eventually
          (gt_mem_nhds (by simpa using hlt)))] with t ht; exact (hlin t).trans_le ht.le
  refine ge_of_tendsto (hasDerivAt_ray_zero hf d) ?_
  filter_upwards [self_mem_nhdsWithin, hfeas,
    hlim.eventually (eventually_nhdsWithin_iff.mp hmin)] with t (ht : 0 < t) htf htm
  exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (htm htf))
theorem exists_kkt_of_isLocalMinOn_polyhedron (hθStar : θStar ∈ polyhedron A b)
    (hmin : IsLocalMinOn f (polyhedron A b) θStar) (hf : DifferentiableAt ℝ f θStar) :
    ∃ lam : Fin p → ℝ, (∀ j, 0 ≤ lam j) ∧ gradient f θStar + toLin A.transpose (toLp 2 lam) = 0 ∧
      ∀ j : Fin p, ((A *ᵥ θStar.ofLp) j - b j) * lam j = 0 := by
  classical let φ (k : ↥(activeFinset A b θStar)) : StrongDual ℝ (EucV s) :=
    -((EuclideanSpace.proj k.1).comp (toCLM (toLin A)))
  rcases Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg φ (innerSL ℝ (gradient f θStar))
    (fun d hd ↦ inner_gradient_tangent_nonneg_of_isLocalMinOn hθStar hmin hf fun j hj ↦ by
      have hk := hd ⟨j, hj⟩; simp [φ, Matrix.toLpLin_apply] at hk; linarith) with ⟨c, hc_nn, hc⟩
  let lam (j : Fin p) : ℝ := if hj : j ∈ activeFinset A b θStar then c ⟨j, hj⟩ else 0
  refine ⟨lam, fun j ↦ by dsimp only [lam]; split_ifs with hj; exacts [hc_nn ⟨j, hj⟩, le_rfl],
    ext_inner_right ℝ fun d ↦ ?_, fun j ↦ ?_⟩
  · rw [inner_add_left, inner_zero_left, inner_transpose_toEuclideanLin]
    have hgd : ⟪gradient f θStar, d⟫ =
        ∑ k : ↥(activeFinset A b θStar), c k * -(A *ᵥ d.ofLp) k.1 := by
      simpa [φ, sum_apply, Matrix.toLpLin_apply] using congr_arg (· d) hc.symm
    have hsum : ∑ j, lam j * (A *ᵥ d.ofLp) j =
        ∑ k : ↥(activeFinset A b θStar), c k * (A *ᵥ d.ofLp) k.1 := by
      rw [← Finset.sum_subset (Finset.subset_univ (activeFinset A b θStar))
          fun j _ hj ↦ by simp only [lam, hj, ↓reduceDIte, zero_mul],
        ← Finset.sum_attach (activeFinset A b θStar)]
      exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp only [lam, hj, ↓reduceDIte]
    rw [hgd, hsum, ← Finset.sum_add_distrib]; simp
  · by_cases hj : j ∈ activeFinset A b θStar
    exacts [by simp [mem_activeFinset_iff.mp hj], by simp only [lam, hj, ↓reduceDIte, mul_zero]]
theorem isMinOn_polyhedron_iff_inner_gradient_nonneg (hconv : ConvexOn ℝ (polyhedron A b) f)
    (hf : DifferentiableAt ℝ f θStar) (hθStar : θStar ∈ polyhedron A b) :
    IsMinOn f (polyhedron A b) θStar ↔
      ∀ θ ∈ polyhedron A b, 0 ≤ ⟪gradient f θStar, θ - θStar⟫ := by
  refine ⟨fun hmin θ hθ ↦ inner_gradient_tangent_nonneg_of_isLocalMinOn hθStar
    hmin.isLocalMinOn hf fun j hj ↦ ?_, fun hgrad θ hθ ↦ ?_⟩
  · rw [show (A *ᵥ (θ - θStar).ofLp) j = (A *ᵥ θ.ofLp) j - (A *ᵥ θStar.ofLp) j by
      simp [Matrix.mulVec_sub], mem_activeFinset_iff.mp hj]; linarith [hθ j]
  · set d := θ - θStar; have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
        t⁻¹ * (f (θStar + t • d) - f θStar) ≤ f θ - f θStar := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      have hle := hconv.2 hθStar hθ (sub_nonneg.mpr ht1.le) ht0.le (by ring)
      rw [show (1 - t) • θStar + t • θ = θStar + t • d by simp [d]; module] at hle
      simp only [smul_eq_mul] at hle; exact (mul_le_mul_of_nonneg_left
        (by linarith : f (θStar + t • d) - f θStar ≤ t * (f θ - f θStar))
        (inv_nonneg.mpr ht0.le)).trans_eq (inv_mul_cancel_left₀ ht0.ne' _)
    change f θStar ≤ f θ; linarith [le_of_tendsto (hasDerivAt_ray_zero hf d) hbound, hgrad θ hθ]
/-- Necessary and sufficient polyhedral KKT conditions for convex differentiable minimization. -/
theorem isMinOn_polyhedron_iff_exists_kkt (hconv : ConvexOn ℝ (polyhedron A b) f)
    (hf : DifferentiableAt ℝ f θStar) (hθStar : θStar ∈ polyhedron A b) :
    IsMinOn f (polyhedron A b) θStar ↔ ∃ lam : Fin p → ℝ, (∀ j, 0 ≤ lam j) ∧
      gradient f θStar + toLin A.transpose (toLp 2 lam) = 0 ∧
      ∑ j : Fin p, ((A *ᵥ θStar.ofLp) j - b j) * lam j = 0 := by
  refine ⟨fun hmin ↦ ?_, fun ⟨lam, hlam_nn, hstat, hcomp⟩ ↦
    (isMinOn_polyhedron_iff_inner_gradient_nonneg hconv hf hθStar).mpr fun θ hθ ↦ ?_⟩
  · obtain ⟨lam, h1, h2, h3⟩ := exists_kkt_of_isLocalMinOn_polyhedron hθStar hmin.isLocalMinOn hf
    exact ⟨lam, h1, h2, Finset.sum_eq_zero fun j _ ↦ h3 j⟩
  · rw [eq_neg_of_add_eq_zero_left hstat, inner_neg_left, inner_transpose_toEuclideanLin]
    have hlin : ∑ j, lam j * (A *ᵥ (θ - θStar).ofLp) j =
        ∑ j, lam j * ((A *ᵥ θ.ofLp) j - b j) - ∑ j, ((A *ᵥ θStar.ofLp) j - b j) * lam j := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (A *ᵥ (θ - θStar).ofLp) j = (A *ᵥ θ.ofLp) j - (A *ᵥ θStar.ofLp) j by
        simp [Matrix.mulVec_sub]]; ring
    linarith [Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam_nn j) (sub_nonpos.mpr (hθ j))]
/-- Active-set optimality conditions `A_a* θ* - b_a* = 0` and `P_{A_a*} ∇f(θ*) = 0`. -/
theorem fact_optimality_conditions (hθStar : θStar ∈ polyhedron A b)
    (hmin : IsLocalMinOn f (polyhedron A b) θStar) (hf : DifferentiableAt ℝ f θStar) :
    toLin (activeMatrix A b θStar) θStar - activeRhs A b θStar = 0 ∧
      activeProjector A b θStar (gradient f θStar) = 0 := by
  refine ⟨by ext ⟨j, hj⟩; simp [mem_activeFinset_iff.mp hj], ?_⟩
  rcases exists_kkt_of_isLocalMinOn_polyhedron hθStar hmin hf with ⟨lam, _, hstat, hcomp⟩
  rw [activeProjector_apply_eq_zero_iff, Submodule.mem_orthogonal]; intro u hu
  rw [eq_neg_of_add_eq_zero_left hstat, inner_neg_right, real_inner_comm,
    inner_transpose_toEuclideanLin, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_; by_cases hj : j ∈ activeFinset A b θStar
  · rw [mem_activeNullspace_iff.mp hu j hj, mul_zero]
  · rw [(mul_eq_zero.mp (hcomp j)).resolve_left
      (sub_ne_zero.mpr (mt mem_activeFinset_iff.mpr hj)), zero_mul]
theorem AssumptionSO.fact_optimality_conditions (h : AssumptionSO A b f θStar) :
    toLin (activeMatrix A b θStar) θStar - activeRhs A b θStar = 0 ∧
      activeProjector A b θStar (gradient f θStar) = 0 :=
  Papers.arxiv_2504_03560.fact_optimality_conditions h.mem_polyhedron h.isMinOn.isLocalMinOn
    (h.differentiableAt_of_mem h.mem_polyhedron)

/-! ### 5. Robbins–Monro, Polyak–Ruppert, and Nesterov Dual Averaging Iterations -/
section IterDefs
variable (G : EucV s → EucV r → EucV s) (K : Mat s s) (α : ℕ → ℝ) (X : ℕ → EucV r) (θ₀ : EucV s)
/-- Robbins–Monro stochastic approximation `θ_{n+1} = θ_n - α_{n+1} K G(θ_n, X_{n+1})`. -/
noncomputable def rmSAIter : ℕ → EucV s
  | 0 => θ₀ | n + 1 => let θn := rmSAIter n; θn - α (n + 1) • toLin K (G θn (X (n + 1)))
@[local simp] theorem rmSAIter_zero : rmSAIter G K α X θ₀ 0 = θ₀ := by rfl
@[local simp] theorem rmSAIter_succ (n : ℕ) : rmSAIter G K α X θ₀ (n + 1) =
    rmSAIter G K α X θ₀ n - α (n + 1) • toLin K (G (rmSAIter G K α X θ₀ n) (X (n + 1))) := by rfl
/-- Polyak–Ruppert base stochastic gradient iterates `θ_{n+1} = θ_n - α_{n+1} G(θ_n, X_{n+1})`. -/
noncomputable def prSAIter : ℕ → EucV s
  | 0 => θ₀ | n + 1 => prSAIter n - α (n + 1) • G (prSAIter n) (X (n + 1))
@[local simp] theorem prSAIter_zero : prSAIter G α X θ₀ 0 = θ₀ := by rfl
@[local simp] theorem prSAIter_succ (n : ℕ) : prSAIter G α X θ₀ (n + 1) =
    prSAIter G α X θ₀ n - α (n + 1) • G (prSAIter G α X θ₀ n) (X (n + 1)) := by rfl
end IterDefs
attribute [local simp] rmSAIter_zero rmSAIter_succ prSAIter_zero prSAIter_succ
section Avg
variable {E : Type*} [AddCommMonoid E] [Module ℝ E] (x : ℕ → E)
/-- Polyak–Ruppert / Nesterov Cesàro averaging operator `θ̄_n = n⁻¹ ∑_{i=0}^{n-1} θ_i`. -/
noncomputable def ndaAvg (n : ℕ) : E := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, x i
theorem ndaAvg_def : ndaAvg x = fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, x i := by rfl
@[local simp] theorem ndaAvg_apply (n : ℕ) :
    ndaAvg x n = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, x i := by rfl
theorem ndaAvg_zero : ndaAvg x 0 = 0 := by simp [ndaAvg_apply]
end Avg
attribute [local simp] ndaAvg_apply
theorem tendsto_ndaAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ℕ → E} {l : E}
    (hx : Tendsto x atTop (𝓝 l)) : Tendsto (ndaAvg x) atTop (𝓝 l) := by
  rw [show ndaAvg x = Filter.toeplitzTransform Filter.cesaroKernel x from funext fun n ↦
    (Filter.toeplitzTransform_cesaroKernel x n).symm]
  exact Filter.IsRegularMatrix.tendsto_toeplitzTransform hx
/-- Nesterov dual averaging proximal objective `⟪S, θ⟫ + (1/2) ‖θ - θ₀‖²`. -/
noncomputable def ndaProxObj (S θ₀ θ : EucV s) : ℝ := ⟪S, θ⟫ + (1 / 2 : ℝ) * ‖θ - θ₀‖ ^ 2
theorem ndaProxObj_def (S θ₀ : EucV s) :
    ndaProxObj S θ₀ = fun θ ↦ ⟪S, θ⟫ + (1 / 2 : ℝ) * ‖θ - θ₀‖ ^ 2 := by rfl
@[local simp] theorem ndaProxObj_apply (S θ₀ θ : EucV s) :
    ndaProxObj S θ₀ θ = ⟪S, θ⟫ + (1 / 2 : ℝ) * ‖θ - θ₀‖ ^ 2 := by rfl
private lemma ndaProxObj_sub_ndaProxObj (S θ₀ q θ : EucV s) : ndaProxObj S θ₀ θ -
    ndaProxObj S θ₀ q = ⟪S + (q - θ₀), θ - q⟫ + (1 / 2 : ℝ) * ‖θ - q‖ ^ 2 := by
  rw [ndaProxObj_apply, ndaProxObj_apply, show ‖θ - θ₀‖ ^ 2 = ‖(θ - q) + (q - θ₀)‖ ^ 2 by
    congr 2; abel, norm_add_sq_real, inner_add_left]
  linarith [inner_sub_right (𝕜 := ℝ) S θ q, real_inner_comm (θ - q) (q - θ₀)]
/-- Dual averaging proximal step `argmin_{θ ∈ Θ} (⟪S, θ⟫ + (1/2) ‖θ - θ₀‖²)`. -/
noncomputable def ndaStep (Θ : Set (EucV s)) (θ₀ S : EucV s) : EucV s :=
  @dite _ (Θ.Nonempty ∧ IsClosed Θ ∧ Convex ℝ Θ) (Classical.propDecidable _)
    (fun h ↦ (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1.isComplete h.2.2 (θ₀ - S)).choose)
    fun _ ↦ θ₀ - S
theorem ndaStep_def (Θ : Set (EucV s)) (θ₀ S : EucV s) : ndaStep Θ θ₀ S =
    @dite _ (Θ.Nonempty ∧ IsClosed Θ ∧ Convex ℝ Θ) (Classical.propDecidable _)
    (fun h ↦ (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1.isComplete h.2.2 (θ₀ - S)).choose)
    fun _ ↦ θ₀ - S := by rfl
section ClosedConvexStep
variable {Θ : Set (EucV s)} (hne : Θ.Nonempty) (hcl : IsClosed Θ) (hconv : Convex ℝ Θ)
include hne hcl hconv
private lemma ndaStep_spec (θ₀ S : EucV s) : ndaStep Θ θ₀ S ∈ Θ ∧
    ‖(θ₀ - S) - ndaStep Θ θ₀ S‖ = ⨅ w : ↥Θ, ‖(θ₀ - S) - w.1‖ := by
  have h : Θ.Nonempty ∧ IsClosed Θ ∧ Convex ℝ Θ := ⟨hne, hcl, hconv⟩
  rw [ndaStep_def, dite_eq_left_of_eq_true (eq_true h)]
  exact (exists_norm_eq_iInf_of_complete_convex h.1 h.2.1.isComplete h.2.2 (θ₀ - S)).choose_spec
theorem ndaStep_mem (θ₀ S : EucV s) : ndaStep Θ θ₀ S ∈ Θ := (ndaStep_spec hne hcl hconv θ₀ S).1
theorem inner_ndaStep_nonneg (θ₀ S : EucV s) {θ : EucV s} (hθ : θ ∈ Θ) :
    0 ≤ ⟪S + (ndaStep Θ θ₀ S - θ₀), θ - ndaStep Θ θ₀ S⟫ := by
  have hle := (norm_eq_iInf_iff_real_inner_le_zero hconv (ndaStep_mem hne hcl hconv θ₀ S)).mp
    (ndaStep_spec hne hcl hconv θ₀ S).2 θ hθ
  rw [show S + (ndaStep Θ θ₀ S - θ₀) = -((θ₀ - S) - ndaStep Θ θ₀ S) by abel, inner_neg_left]
  linarith
theorem isMinOn_ndaProxObj_ndaStep (θ₀ S : EucV s) :
    IsMinOn (ndaProxObj S θ₀) Θ (ndaStep Θ θ₀ S) := fun θ hθ ↦ by
  change ndaProxObj S θ₀ (ndaStep Θ θ₀ S) ≤ ndaProxObj S θ₀ θ
  linarith [ndaProxObj_sub_ndaProxObj S θ₀ (ndaStep Θ θ₀ S) θ,
    inner_ndaStep_nonneg hne hcl hconv θ₀ S hθ, sq_nonneg ‖θ - ndaStep Θ θ₀ S‖]
theorem ndaStep_unique {θ₀ S q : EucV s} (hq : q ∈ Θ) (hmin : IsMinOn (ndaProxObj S θ₀) Θ q) :
    q = ndaStep Θ θ₀ S := by
  have hle : ndaProxObj S θ₀ q ≤ ndaProxObj S θ₀ (ndaStep Θ θ₀ S) :=
    hmin (ndaStep_mem hne hcl hconv θ₀ S)
  have hsq : ‖q - ndaStep Θ θ₀ S‖ ^ 2 ≤ 0 := by
    linarith [hle, ndaProxObj_sub_ndaProxObj S θ₀ (ndaStep Θ θ₀ S) q,
      inner_ndaStep_nonneg hne hcl hconv θ₀ S hq]
  exact sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
theorem eq_ndaStep_iff_inner_nonneg {θ₀ S q : EucV s} :
    q = ndaStep Θ θ₀ S ↔ q ∈ Θ ∧ ∀ θ ∈ Θ, 0 ≤ ⟪S + (q - θ₀), θ - q⟫ :=
  ⟨fun hq ↦ hq ▸ ⟨ndaStep_mem hne hcl hconv θ₀ S, fun _ hθ ↦
    inner_ndaStep_nonneg hne hcl hconv θ₀ S hθ⟩, fun ⟨hq, hvi⟩ ↦ ndaStep_unique hne hcl hconv hq
    fun θ hθ ↦ by change ndaProxObj S θ₀ q ≤ ndaProxObj S θ₀ θ; linarith [
      ndaProxObj_sub_ndaProxObj S θ₀ q θ, hvi θ hθ, sq_nonneg ‖θ - q‖]⟩
end ClosedConvexStep
theorem norm_ndaStep_sub_le (Θ : Set (EucV s)) (θ₀ S₁ S₂ : EucV s) :
    ‖ndaStep Θ θ₀ S₁ - ndaStep Θ θ₀ S₂‖ ≤ ‖S₁ - S₂‖ := by
  by_cases h : Θ.Nonempty ∧ IsClosed Θ ∧ Convex ℝ Θ
  · rcases h with ⟨hne, hcl, hconv⟩; set q₁ := ndaStep Θ θ₀ S₁; set q₂ := ndaStep Θ θ₀ S₂
    by_cases h0 : q₁ = q₂; · simp [h0]
    have hpos : 0 < ‖q₁ - q₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
    have hv₁ := inner_ndaStep_nonneg hne hcl hconv θ₀ S₁ (ndaStep_mem hne hcl hconv θ₀ S₂)
    have hv₂ := inner_ndaStep_nonneg hne hcl hconv θ₀ S₂ (ndaStep_mem hne hcl hconv θ₀ S₁)
    rw [show q₁ - q₂ = -(q₂ - q₁) by abel, inner_neg_right] at hv₂
    have hsum : 0 ≤ ⟪(S₁ - S₂) + (q₁ - q₂), -(q₁ - q₂)⟫ := by
      rw [show -(q₁ - q₂) = q₂ - q₁ by abel, show (S₁ - S₂) + (q₁ - q₂) =
        (S₁ + (q₁ - θ₀)) - (S₂ + (q₂ - θ₀)) by abel, inner_sub_left]; linarith
    rw [inner_add_left, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq] at hsum
    have hcs := (real_inner_le_norm (-(S₁ - S₂)) (q₁ - q₂)).trans_eq
      (congr_arg (· * ‖q₁ - q₂‖) (norm_neg (S₁ - S₂))); rw [inner_neg_left] at hcs; nlinarith
  · rw [ndaStep_def, ndaStep_def, dite_eq_right_of_eq_false (eq_false h),
      dite_eq_right_of_eq_false (eq_false h), sub_sub_sub_cancel_left, norm_sub_rev]
theorem lipschitzWith_one_ndaStep (Θ : Set (EucV s)) (θ₀ : EucV s) :
    LipschitzWith 1 (ndaStep Θ θ₀) := lipschitzWith_iff_dist_le_mul.mpr fun S₁ S₂ ↦ by
  simpa [dist_eq_norm] using norm_ndaStep_sub_le Θ θ₀ S₁ S₂
theorem continuous_ndaStep (Θ : Set (EucV s)) (θ₀ : EucV s) : Continuous (ndaStep Θ θ₀) :=
  (lipschitzWith_one_ndaStep Θ θ₀).continuous
@[local simp] theorem ndaStep_univ (θ₀ S : EucV s) : ndaStep Set.univ θ₀ S = θ₀ - S := by
  symm; rw [eq_ndaStep_iff_inner_nonneg Set.univ_nonempty isClosed_univ convex_univ]
  exact ⟨Set.mem_univ _, fun _ _ ↦ by rw [show S + ((θ₀ - S) - θ₀) = 0 by abel, inner_zero_left]⟩
private lemma hasGradientAt_ndaProxObj (S θ₀ θ : EucV s) :
    HasGradientAt (ndaProxObj S θ₀) (S + (θ - θ₀)) θ := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, show (fun h ↦ ndaProxObj S θ₀ (θ + h) -
      ndaProxObj S θ₀ θ - ⟪S + (θ - θ₀), h⟫) = fun h ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2 by
    ext h; have hs := ndaProxObj_sub_ndaProxObj S θ₀ θ (θ + h)
    rw [add_sub_cancel_left] at hs; linarith]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : EucV s) (by positivity : 0 < 2 * c)] with h hh
  rw [mem_ball_zero_iff] at hh; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg h]
theorem exists_kkt_ndaStep_polyhedron (hne : (polyhedron A b).Nonempty) (θ₀ S : EucV s) :
    ∃ lam : Fin p → ℝ, (∀ j, 0 ≤ lam j) ∧
      S + (ndaStep (polyhedron A b) θ₀ S - θ₀) + toLin A.transpose (toLp 2 lam) = 0 ∧
      ∀ j : Fin p, ((A *ᵥ (ndaStep (polyhedron A b) θ₀ S).ofLp) j - b j) * lam j = 0 := by
  have hg := hasGradientAt_ndaProxObj S θ₀ (ndaStep (polyhedron A b) θ₀ S)
  obtain ⟨lam, h1, h2, h3⟩ := exists_kkt_of_isLocalMinOn_polyhedron
    (ndaStep_mem hne (isClosed_polyhedron A b) (convex_polyhedron A b) θ₀ S)
    (isMinOn_ndaProxObj_ndaStep hne (isClosed_polyhedron A b) (convex_polyhedron A b)
      θ₀ S).isLocalMinOn hg.differentiableAt
  exact ⟨lam, h1, hg.gradient ▸ h2, h3⟩
section NDAIter
variable (Θ : Set (EucV s)) (G : EucV s → EucV r → EucV s) (α : ℕ → ℝ) (X : ℕ → EucV r)
  (θ₀ : EucV s)
private noncomputable def ndaState : ℕ → EucV s × EucV s
  | 0 => (θ₀, 0)
  | n + 1 =>
    let st := ndaState n; let S' := st.2 + α (n + 1) • G st.1 (X (n + 1)); (ndaStep Θ θ₀ S', S')
/-- Nesterov dual averaging iterate sequence `θ_{n+1} = ndaStep Θ θ₀ (∑_{k=0}^n α_{k+1} G_k)`. -/
noncomputable def ndaIter (n : ℕ) : EucV s := (ndaState Θ G α X θ₀ n).1
private lemma ndaState_snd_eq_sum (n : ℕ) : (ndaState Θ G α X θ₀ n).2 =
    ∑ k ∈ Finset.range n, α (k + 1) • G (ndaIter Θ G α X θ₀ k) (X (k + 1)) := by
  induction n with | zero => rfl | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl
@[local simp] theorem ndaIter_zero : ndaIter Θ G α X θ₀ 0 = θ₀ := by rfl
@[local simp] theorem ndaIter_succ (n : ℕ) : ndaIter Θ G α X θ₀ (n + 1) = ndaStep Θ θ₀
    (∑ k ∈ Finset.range (n + 1), α (k + 1) • G (ndaIter Θ G α X θ₀ k) (X (k + 1))) := by
  change ndaStep Θ θ₀ ((ndaState Θ G α X θ₀ n).2 +
    α (n + 1) • G (ndaIter Θ G α X θ₀ n) (X (n + 1))) = _
  rw [ndaState_snd_eq_sum, Finset.sum_range_succ]
end NDAIter
attribute [local simp] ndaIter_zero ndaIter_succ
/-- When `Θ = Set.univ`, Nesterov dual averaging `ndaIter` reduces identically to `prSAIter`. -/
theorem ndaIter_univ_eq_prSAIter (G : EucV s → EucV r → EucV s) (α : ℕ → ℝ) (X : ℕ → EucV r)
    (θ₀ : EucV s) : ndaIter Set.univ G α X θ₀ = prSAIter G α X θ₀ := by
  have hpr (n : ℕ) : prSAIter G α X θ₀ n =
      θ₀ - ∑ k ∈ Finset.range n, α (k + 1) • G (prSAIter G α X θ₀ k) (X (k + 1)) := by
    induction n with
    | zero => simp | succ n ih => rw [prSAIter_succ, Finset.sum_range_succ, ← sub_sub, ih]
  funext n; induction n using Nat.strong_induction_on with | ind n ih => cases n with
  | zero => rfl | succ m =>
    rw [ndaIter_succ, ndaStep_univ, hpr (m + 1)]; congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]

/-! ### 6. Projected Hessian, Moore–Penrose Identity, and Projected-Gradient CLT -/
private lemma toEuclideanLin_mul {l m n : ℕ} (M : Mat l m) (N : Mat m n) :
    toLin (M * N) = toLin M ∘ₗ toLin N := by
  ext v i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
section ProjHessianDefs
variable (A : Mat p s) (b : Fin p → ℝ) (f : EucV s → ℝ) (θStar v : EucV s)
/-- Projected Hessian operator `Q = P_{A_a*} ∇²f(θ*) P_{A_a*}` on `EuclideanSpace ℝ (Fin s)`. -/
noncomputable def projHessian : EucV s →ₗ[ℝ] EucV s :=
  activeProjector A b θStar ∘ₗ hessianLin f θStar ∘ₗ activeProjector A b θStar
theorem projHessian_def : projHessian A b f θStar =
    activeProjector A b θStar ∘ₗ hessianLin f θStar ∘ₗ activeProjector A b θStar := by rfl
@[local simp] theorem projHessian_apply : projHessian A b f θStar v =
    activeProjector A b θStar (hessianLin f θStar (activeProjector A b θStar v)) := by rfl
/-- Standard-basis matrix of the Moore–Penrose pseudoinverse `Q†` of `projHessian A b f θStar`. -/
noncomputable def projHessianPseudoInvMatrix : Mat s s :=
  LinearMap.toMatrix (stdB s) (stdB s) (MP (projHessian A b f θStar))
theorem projHessianPseudoInvMatrix_def : projHessianPseudoInvMatrix A b f θStar =
    LinearMap.toMatrix (stdB s) (stdB s) (MP (projHessian A b f θStar)) := by rfl
@[local simp] theorem toEuclideanLin_projHessianPseudoInvMatrix :
    toLin (projHessianPseudoInvMatrix A b f θStar) = MP (projHessian A b f θStar) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]; exact Matrix.toLin_toMatrix _ _ _
end ProjHessianDefs
attribute [local simp] projHessian_apply toEuclideanLin_projHessianPseudoInvMatrix
theorem isSymmetric_moorePenroseInverse_projHessian (hsymm : (hessianMatrix f θStar).IsSymm) :
    (projHessian A b f θStar).IsSymmetric ∧ (MP (projHessian A b f θStar)).IsSymmetric := by
  have hH : (hessianLin f θStar).IsSymmetric := toEuclideanLin_hessianMatrix f θStar ▸
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hsymm)
  have hP := isSymmetric_activeProjector A b θStar
  have hQ : (projHessian A b f θStar).IsSymmetric := fun x y ↦ by
    rw [projHessian_apply, projHessian_apply, hP _ y, hH _ _, hP x _]
  exact ⟨hQ, fun x y ↦ by
    rw [← LinearMap.adjoint_inner_left, ← LinearMap.moorePenroseInverse_adjoint, hQ.adjoint_eq]⟩
theorem isSymm_projHessianPseudoInvMatrix (hsymm : (hessianMatrix f θStar).IsSymm) :
    (projHessianPseudoInvMatrix A b f θStar).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.isSymmetric_toEuclideanLin_iff,
    toEuclideanLin_projHessianPseudoInvMatrix]
  exact (isSymmetric_moorePenroseInverse_projHessian hsymm).2
theorem exists_pos_activeNullspace_inner_le_of_posDef (hpos : (hessianMatrix f θStar).PosDef) :
    ∃ ρ > 0, ∀ x ∈ activeNullspace A b θStar, ρ * ‖x‖ ^ 2 ≤ ⟪hessianLin f θStar x, x⟫ := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨1, zero_lt_one, fun x _ ↦ by simp [Subsingleton.elim x 0]⟩
  · have : NeZero s := ⟨hs.ne'⟩; let q (u : EucV s) : ℝ := ⟪hessianLin f θStar u, u⟫
    have hqc : Continuous q := by
      rw [show q = fun u ↦ ⟪toLin (hessianMatrix f θStar) u, u⟫ by ext; simp [q]]; fun_prop
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere (0 : EucV s) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hqc.continuousOn
    have hq_pos : 0 < q u₀ := by
      rw [show q u₀ = star u₀.ofLp ⬝ᵥ (hessianMatrix f θStar *ᵥ u₀.ofLp) by
        simp [q, ← toEuclideanLin_hessianMatrix, PiLp.inner_apply, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct]]
      exact hpos.dotProduct_mulVec_pos fun h0 ↦ by simp [WithLp.ofLp_injective 2 h0] at hu₀_mem
    refine ⟨q u₀, hq_pos, fun x _ ↦ ?_⟩; by_cases hx0 : x = 0; · simp [hx0]
    have hnp := norm_pos_iff.mpr hx0; have hsq := sq_pos_of_pos hnp
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EucV s) 1 :=
      mem_sphere_zero_iff_norm.mpr (by simp [norm_smul, inv_mul_cancel₀ hnp.ne'])
    have hle : q u₀ ≤ (‖x‖ ^ 2)⁻¹ * q x := (hu₀_min hu).trans_eq <| by
      simp only [q, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    exact (mul_le_mul_of_nonneg_right hle hsq.le).trans_eq (by field_simp [hsq.ne']; rfl)
/-- Moore–Penrose projector identities `P Q† = Q†`, `Q† P = Q†`, `Q Q† = P`, and `Q† Q = P`. -/
theorem projHessian_comp_moorePenroseInverse (hsymm : (hessianMatrix f θStar).IsSymm)
    (hcoerc : ∃ ρ > 0, ∀ x ∈ activeNullspace A b θStar, ρ * ‖x‖ ^ 2 ≤ ⟪hessianLin f θStar x, x⟫) :
    let P := activeProjector A b θStar; let Q := projHessian A b f θStar
    P ∘ₗ MP Q = MP Q ∧ MP Q ∘ₗ P = MP Q ∧ Q ∘ₗ MP Q = P ∧ MP Q ∘ₗ Q = P := by
  dsimp only; let P := activeProjector A b θStar; let Q := projHessian A b f θStar
  have hMP := Q.isMoorePenroseInverse_moorePenroseInverse
  rcases isSymmetric_moorePenroseInverse_projHessian (A := A) (b := b) hsymm with ⟨hQs, hQds⟩
  have hPa := (isSymmetric_activeProjector A b θStar).adjoint_eq
  have h1 : MP Q ∘ₗ Q = Q ∘ₗ MP Q := hMP.isSymmetric_comp'.adjoint_eq.symm.trans <| by
    rw [LinearMap.adjoint_comp, hQs.adjoint_eq, hQds.adjoint_eq]
  have hPQd : P ∘ₗ MP Q = MP Q := by
    have hPQ : P ∘ₗ Q = Q := by ext v : 1; simp [P, Q]
    have hc := congr_arg (· ∘ₗ MP Q) h1; calc P ∘ₗ MP Q
      _ = P ∘ₗ ((MP Q ∘ₗ Q) ∘ₗ MP Q) := by rw [LinearMap.comp_assoc, hMP.comp_comp_self']
      _ = (P ∘ₗ Q) ∘ₗ MP Q ∘ₗ MP Q := by rw [hc]; rfl
      _ = MP Q := by
        rw [hPQ, ← LinearMap.comp_assoc, ← hc, LinearMap.comp_assoc, hMP.comp_comp_self']
  have hQdP : MP Q ∘ₗ P = MP Q := (by rw [LinearMap.adjoint_comp, hQds.adjoint_eq, hPa] :
    (P ∘ₗ MP Q).adjoint = MP Q ∘ₗ P).symm.trans (by rw [hPQd, hQds.adjoint_eq])
  have hker : LinearMap.ker Q = LinearMap.ker P := by
    rcases hcoerc with ⟨ρ, hρ_pos, hρ⟩; ext v; simp only [LinearMap.mem_ker]
    refine ⟨fun hQv ↦ ?_, fun hPv ↦ by simp [Q, P, hPv]⟩
    have h0 := (isSymmetric_activeProjector A b θStar (hessianLin f θStar (P v)) v).symm.trans
      (by change ⟪Q v, v⟫ = 0; rw [hQv, inner_zero_left])
    have hle := hρ (P v) (activeProjector_mem_activeNullspace A b θStar v); rw [h0] at hle
    exact norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      le_antisymm (nonpos_of_mul_nonpos_right hle hρ_pos) (sq_nonneg _)
  have hrange : LinearMap.range Q = LinearMap.range P := by
    simpa only [Submodule.orthogonal_orthogonal] using congr_arg Submodule.orthogonal
      (by rw [LinearMap.orthogonal_range, LinearMap.orthogonal_range, hQs.adjoint_eq, hPa, hker] :
        (LinearMap.range Q)ᗮ = (LinearMap.range P)ᗮ)
  have hQQd : Q ∘ₗ MP Q = P := by
    ext v : 1; rcases (hrange ▸ ⟨v, rfl⟩ : P v ∈ LinearMap.range Q) with ⟨v', hv'⟩
    calc (Q ∘ₗ MP Q) v = Q ((MP Q ∘ₗ P) v) := by rw [hQdP]; rfl
      _ = Q (MP Q (Q v')) := by change Q (MP Q (P v)) = _; rw [hv']
      _ = P v := (hMP.apply_apply_apply v').trans hv'
  exact ⟨hPQd, hQdP, hQQd, h1.trans hQQd⟩
/-- Pushforward covariance identity `Var(P_{A_a} X) = P_{A_a} Var(X) P_{A_a}`. -/
theorem covMatrix_map_activeProjector {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ₀ : Measure Ω₀}
    [IsFiniteMeasure ℙ₀] (A : Mat p s) (b : Fin p → ℝ) (θ : EucV s) {X : Ω₀ → EucV s}
    (hX : MemLp X 2 ℙ₀) : covM (ℙ₀.map (fun x ↦ activeProjector A b θ (X x))) =
      activeProjectorMatrix A b θ * covM (ℙ₀.map X) * activeProjectorMatrix A b θ := by
  let L := toCLM (activeProjector A b θ); have hXm := hX.aestronglyMeasurable.aemeasurable
  have hμ : MemLp id 2 (ℙ₀.map X) := (memLp_map_measure_iff aestronglyMeasurable_id hXm).mpr hX
  have hmap : ℙ₀.map (fun x ↦ activeProjector A b θ (X x)) = (ℙ₀.map X).map L :=
    (AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hXm).symm
  have hμL : MemLp id 2 ((ℙ₀.map X).map L) := hmap ▸ (memLp_map_measure_iff
    aestronglyMeasurable_id (L.measurable.comp_aemeasurable hXm)).mpr (L.comp_memLp' hX)
  have hLa : L.adjoint = L := by
    ext u : 1; apply ext_inner_right ℝ; intro v; rw [ContinuousLinearMap.adjoint_inner_left]
    exact (isSymmetric_activeProjector A b θ u v).symm
  rw [hmap]; apply Matrix.toEuclideanLin.injective; ext u : 1; apply ext_inner_left ℝ; intro v
  rw [← TauCeti.covarianceBilin_eq_covMatrix _ hμL v u, covarianceBilin_map hμ L v u, hLa,
    TauCeti.covarianceBilin_eq_covMatrix _ hμ (L v) (L u), toEuclideanLin_mul, toEuclideanLin_mul,
    LinearMap.comp_apply, LinearMap.comp_apply, toEuclideanLin_activeProjectorMatrix]
  exact isSymmetric_activeProjector A b θ v _
section CLT
variable {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace Ω'']
  {P'' : Measure Ω''} [IsProbabilityMeasure P''] {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀]
  {G : EucV s → EucV r → EucV s} {θBar : ℕ → Ω → EucV s} {Z₁ : Ω' → EucV s} {Z₂ : Ω'' → EucV s}
/-- Projected-gradient central limit theorem: asymptotic normality of `√n (θ̄_n - θStar)` with
covariance `Q† Var(G(θStar, X)) Q†` implies `√n P_{A_a*} ∇f(θ̄_n) →ᵈ N(0, Var(P_{A_a*} G))`. -/
theorem projected_gradient_clt (hθStar : θStar ∈ polyhedron A b)
    (hmin : IsLocalMinOn f (polyhedron A b) θStar)
    (hc2 : ∃ V : Set (EucV s), IsOpen V ∧ θStar ∈ V ∧ ContDiffOn ℝ 2 f V)
    (hpos : (hessianMatrix f θStar).PosDef) (hG : MemLp (G θStar) 2 ℙ₀)
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θBar n ω - θStar))
      atTop Z₁ (fun _ ↦ P) P')
    (hZ₁ : HasLaw Z₁ (mvG 0 (projHessianPseudoInvMatrix A b f θStar * covM (ℙ₀.map (G θStar)) *
      projHessianPseudoInvMatrix A b f θStar)) P')
    (hZ₂ : HasLaw Z₂ (mvG 0 (covM (ℙ₀.map
      (fun x ↦ activeProjector A b θStar (G θStar x))))) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • activeProjector A b θStar
      (gradient f (θBar n ω))) atTop Z₂ (fun _ ↦ P) P'' := by
  rcases hc2 with ⟨V, hVo, hVm, hVc⟩; have hcd2 := hVc.contDiffAt (hVo.mem_nhds hVm)
  have hf_diff := (hcd2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hg_zero := (fact_optimality_conditions hθStar hmin hf_diff).2
  have hHs : (hessianMatrix f θStar).IsSymm := Matrix.isHermitian_iff_isSymm.mp hpos.isHermitian
  let Pm := activeProjectorMatrix A b θStar; let Qm := projHessianPseudoInvMatrix A b f θStar
  let D := Pm * hessianMatrix f θStar; let S₀ := covM (ℙ₀.map (G θStar)); let S := Qm * S₀ * Qmᵀ
  have hS_psd := posSemidef_mul_mul_transpose (posSemidef_covMatrix_map hG) Qm
  have hZ₁' : HasLaw Z₁ (mvG 0 S) P' := by
    dsimp only [S, Qm, S₀]; rwa [isSymm_projHessianPseudoInvMatrix hHs]
  let g (θ : EucV s) : EucV s := activeProjector A b θStar (gradient f θ)
  have hg_meas : Measurable g :=
    (toCLM (activeProjector A b θStar)).measurable.comp (TauCeti.measurable_gradient f)
  have hg_fderiv : HasFDerivAt g (toCLM (toLin D)) θStar := by
    have hcomp := ((toCLM (activeProjector A b θStar)).hasFDerivAt (x := gradient f θStar)).comp
      θStar (hasFDerivAt_gradient_of_contDiffAt_two hcd2)
    rwa [show (toCLM (activeProjector A b θStar)).comp (fderiv ℝ (gradient f) θStar) =
        toCLM (toLin D) by
      ext v : 1; change activeProjector A b θStar (fderiv ℝ (gradient f) θStar v) = toLin D v
      rw [toEuclideanLin_mul, LinearMap.comp_apply, toEuclideanLin_activeProjectorMatrix,
        toEuclideanLin_hessianMatrix, hessianLin_apply]] at hcomp
  let θBar' (n : ℕ) : Ω → EucV s := if n = 0 then fun _ ↦ θStar else θBar n
  have hθBar'_meas (n : ℕ) : AEMeasurable (θBar' n) P := by
    by_cases hn : n = 0; · simp [θBar', hn, aemeasurable_const]
    have hr : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    rw [show θBar' n = fun ω ↦ (√(n : ℝ))⁻¹ • (√(n : ℝ) • (θBar n ω - θStar)) + θStar by
      ext ω : 1; simp [θBar', hn, inv_smul_smul₀ hr]]
    exact ((measurable_const_smul _).comp_aemeasurable (hCLT.forall_aemeasurable n)).add_const _
  have hCLT' : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θBar' n ω - θStar))
      atTop Z₁ (fun _ ↦ P) P' := by
    rwa [show (fun (n : ℕ) ω ↦ √(n : ℝ) • (θBar' n ω - θStar)) =
      fun (n : ℕ) ω ↦ √(n : ℝ) • (θBar n ω - θStar) by
        ext n ω : 2; by_cases hn : n = 0 <;> simp [θBar', hn]]
  have hMP_ids := projHessian_comp_moorePenroseInverse (A := A) (b := b) hHs
    (exists_pos_activeNullspace_inner_le_of_posDef hpos)
  have hDQm : D * Qm = Pm := Matrix.toEuclideanLin.injective <| by
    rw [toEuclideanLin_mul, toEuclideanLin_mul, LinearMap.comp_assoc,
      toEuclideanLin_activeProjectorMatrix, toEuclideanLin_hessianMatrix,
      toEuclideanLin_projHessianPseudoInvMatrix]; conv_lhs => rw [← hMP_ids.1]
    exact hMP_ids.2.2.1
  have hZ₂' : HasLaw Z₂ (mvG 0 (D * S * Dᵀ)) P'' := by
    rwa [show D * S * Dᵀ = (D * Qm) * S₀ * (D * Qm)ᵀ by
      simp only [S, Matrix.transpose_mul, Matrix.mul_assoc], hDQm,
      isSymm_activeProjectorMatrix A b θStar, ← covMatrix_map_activeProjector A b θStar hG]
  have hr_top : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdelta := tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin hS_psd hr_top
    hCLT' hZ₁' (fun n ↦ hg_meas.comp_aemeasurable (hθBar'_meas n)) hg_fderiv hZ₂'
  rwa [show (fun (n : ℕ) ω ↦ √(n : ℝ) • (g (θBar' n ω) - g θStar)) =
      fun (n : ℕ) ω ↦ √(n : ℝ) • activeProjector A b θStar (gradient f (θBar n ω)) by
    ext n ω : 2; by_cases hn : n = 0 <;> simp [θBar', hn, g, hg_zero]] at hdelta
theorem AssumptionSO.projected_gradient_clt (h : AssumptionSO A b f θStar)
    (hG : MemLp (G θStar) 2 ℙ₀)
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θBar n ω - θStar))
      atTop Z₁ (fun _ ↦ P) P')
    (hZ₁ : HasLaw Z₁ (mvG 0 (projHessianPseudoInvMatrix A b f θStar * covM (ℙ₀.map (G θStar)) *
      projHessianPseudoInvMatrix A b f θStar)) P')
    (hZ₂ : HasLaw Z₂ (mvG 0 (covM (ℙ₀.map
      (fun x ↦ activeProjector A b θStar (G θStar x))))) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • activeProjector A b θStar
      (gradient f (θBar n ω))) atTop Z₂ (fun _ ↦ P) P'' :=
  Papers.arxiv_2504_03560.projected_gradient_clt h.mem_polyhedron h.isMinOn.isLocalMinOn
    h.contDiffOn_two h.posDef_hessian hG hCLT hZ₁ hZ₂
end CLT

end Papers.arxiv_2504_03560
