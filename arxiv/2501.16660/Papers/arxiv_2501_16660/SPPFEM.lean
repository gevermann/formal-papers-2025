module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Li, Wenjun Ying, Yulin Zhang, "A
   structure-preserving parametric finite element method with optimal energy stability condition
   for anisotropic surface diffusion", arXiv:2501.16660 (v1), https://arxiv.org/abs/2501.16660,
   DOI: https://doi.org/10.1007/s10915-025-02996-w. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16660.FiniteElementSpaces
public import Papers.arxiv_2501_16660.SurfaceEnergyMatrix

/-!
# Structure-Preserving Parametric Finite Element Discretization (`arXiv:2501.16660v1`)

This module formalizes the fully discrete structure-preserving parametric finite element method
(SP-PFEM) on the conforming periodic $\mathcal{P}^1$ spaces `PeriodicFem N` and `PeriodicFemVec N`
over $\mathbb{I} = [0, 1]$ (`arXiv:2501.16660v1`, Sections 3 and 4.3) and proves unconditional
enclosed-area conservation and discrete free-energy dissipation under the optimal stability
condition $3\gamma(\theta) - \gamma(\theta - \pi) \ge 0$ under standard Lean axioms.

Diagnostic indicators, the piecewise BGN anisotropy benchmark, and concrete $N > 2$ trajectory
and strict-dissipation step witnesses are formalized in
`Papers.arxiv_2501_16660.SPPFEMBenchmarks`.

## Main declarations

* `Papers.arxiv_2501_16660.PeriodicFemVec.toPeriodicH1Vec`,
  `Papers.arxiv_2501_16660.edgeVec`, `Papers.arxiv_2501_16660.sum_edgeVec`,
  `Papers.arxiv_2501_16660.IsNondegPolygon`, `Papers.arxiv_2501_16660.discreteAngle`,
  `Papers.arxiv_2501_16660.discreteTangent`, `Papers.arxiv_2501_16660.discreteNormal`.
* `Papers.arxiv_2501_16660.massLumpedInner`, `Papers.arxiv_2501_16660.massLumpedInnerVec`,
  `Papers.arxiv_2501_16660.cellConstInner`, `Papers.arxiv_2501_16660.cellConstInnerVec`,
  `Papers.arxiv_2501_16660.cellNormalNodalInner`,
  `Papers.arxiv_2501_16660.nodalScalarCellVecInner`,
  `Papers.arxiv_2501_16660.discreteDeriv`, `Papers.arxiv_2501_16660.discreteDerivVec`,
  `Papers.arxiv_2501_16660.midpointNormal`,
  `Papers.arxiv_2501_16660.midpointNormal_ae_eq_on_meshOpenCell`.
* `Papers.arxiv_2501_16660.discreteArea`, `Papers.arxiv_2501_16660.discreteEnergy`,
  `Papers.arxiv_2501_16660.IsSPPFEMStep`, `Papers.arxiv_2501_16660.IsSPPFEMTrajectory`,
  `Papers.arxiv_2501_16660.cellNormalNodalInner_midpointNormal_const_one`,
  `Papers.arxiv_2501_16660.sppfem_area_conservation_and_energy_stability`,
  `Papers.arxiv_2501_16660.exists_stabilizing_sppfem_structure_preserving`.

## Source correspondence (`arXiv:2501.16660v1`, `SymPFEM.tex`)

* `\label{sec:SP-PFEM}`: `Papers.arxiv_2501_16660.PeriodicFemVec.toPeriodicH1Vec`,
  `Papers.arxiv_2501_16660.edgeVec`, `Papers.arxiv_2501_16660.IsNondegPolygon`,
  `Papers.arxiv_2501_16660.discreteAngle`, `Papers.arxiv_2501_16660.discreteTangent`,
  `Papers.arxiv_2501_16660.discreteNormal`.
* `\eqref{eqn:mass-lumped inner product}`: `Papers.arxiv_2501_16660.massLumpedInner`,
  `Papers.arxiv_2501_16660.massLumpedInnerVec`, `Papers.arxiv_2501_16660.cellConstInner`,
  `Papers.arxiv_2501_16660.cellConstInnerVec`,
  `Papers.arxiv_2501_16660.cellNormalNodalInner`,
  `Papers.arxiv_2501_16660.nodalScalarCellVecInner`.
* `\eqref{eqn:discretized differential operator}`: `Papers.arxiv_2501_16660.discreteDeriv`,
  `Papers.arxiv_2501_16660.discreteDerivVec`, `Papers.arxiv_2501_16660.midpointNormal`,
  `Papers.arxiv_2501_16660.midpointNormal_ae_eq_on_meshOpenCell`.
* `\eqref{eqn:SP-PFEM}`: `Papers.arxiv_2501_16660.IsSPPFEMStep`,
  `Papers.arxiv_2501_16660.IsSPPFEMTrajectory`.
* `\label{subsec:SP-PFEM properties}`, `\label{thm:structure-preserving}`,
  `\eqref{eqn:structure-preserving}`: `Papers.arxiv_2501_16660.discreteArea`,
  `Papers.arxiv_2501_16660.discreteEnergy`,
  `Papers.arxiv_2501_16660.cellNormalNodalInner_midpointNormal_const_one`,
  `Papers.arxiv_2501_16660.sppfem_area_conservation_and_energy_stability`,
  `Papers.arxiv_2501_16660.exists_stabilizing_sppfem_structure_preserving`.
* `\eqref{eqn:energy difference 1}`, `\eqref{eqn:energy difference 2}`:
  `Papers.arxiv_2501_16660.cellConstInnerVec_surfaceEnergyLin_sub_eq`,
  `Papers.arxiv_2501_16660.discreteEnergy_sub_le_cellConstInnerVec`,
  `Papers.arxiv_2501_16660.discreteEnergy_sub_le_neg_tau_mul`.
-/

public section

namespace Papers.arxiv_2501_16660

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### 1. Polygonal Curve Geometry on `PeriodicFemVec N` -/

/-- Coercion of `X : PeriodicFemVec N` into the ambient periodic Sobolev space `PeriodicH1Vec`. -/
noncomputable def PeriodicFemVec.toPeriodicH1Vec {N : ℕ} (X : PeriodicFemVec N) : PeriodicH1Vec :=
  fun i ↦ (X i).1

/-- Definitional expansion of `PeriodicFemVec.toPeriodicH1Vec`. -/
theorem PeriodicFemVec.toPeriodicH1Vec_def {N : ℕ} (X : PeriodicFemVec N) :
    X.toPeriodicH1Vec = fun i ↦ (X i).1 := funext fun _ ↦ by rw [PeriodicFemVec.toPeriodicH1Vec]

@[simp, grind =] theorem PeriodicFemVec.toPeriodicH1Vec_apply {N : ℕ} (X : PeriodicFemVec N)
    (i : Fin 2) : X.toPeriodicH1Vec i = (X i).1 := by rw [PeriodicFemVec.toPeriodicH1Vec]

@[simp, grind =] theorem PeriodicFemVec.toPeriodicH1Vec_add {N : ℕ} (X Y : PeriodicFemVec N) :
    (X + Y).toPeriodicH1Vec = X.toPeriodicH1Vec + Y.toPeriodicH1Vec := by ext; simp

@[simp, grind =] theorem PeriodicFemVec.toPeriodicH1Vec_sub {N : ℕ} (X Y : PeriodicFemVec N) :
    (X - Y).toPeriodicH1Vec = X.toPeriodicH1Vec - Y.toPeriodicH1Vec := by ext; simp

@[simp, grind =] theorem PeriodicFemVec.toPeriodicH1Vec_smul {N : ℕ} (c : ℝ)
    (X : PeriodicFemVec N) : (c • X).toPeriodicH1Vec = c • X.toPeriodicH1Vec := by ext; simp

@[simp, grind =] theorem PeriodicFemVec.toPeriodicH1Vec_neg {N : ℕ} (X : PeriodicFemVec N) :
    (-X).toPeriodicH1Vec = -X.toPeriodicH1Vec := by ext; simp

@[simp, grind =] theorem PeriodicFemVec.toPeriodicH1Vec_zero {N : ℕ} :
    (0 : PeriodicFemVec N).toPeriodicH1Vec = 0 := by ext; simp

@[simp, grind =] theorem eval_toPeriodicH1Vec_periodicFemVecNodalEquiv_symm_castSucc {N : ℕ}
    (hN : 0 < N) (v : Fin N → EuclideanSpace ℝ (Fin 2)) (j : Fin N) :
    PeriodicH1Vec.eval ((periodicFemVecNodalEquiv hN).symm v).toPeriodicH1Vec
      (meshNode N j.castSucc) = v j := by
  rw [PeriodicFemVec.toPeriodicH1Vec_def, eval_periodicFemVecNodalEquiv_symm_castSucc]

@[simp, grind =] theorem eval_toPeriodicH1Vec_periodicFemVecNodalEquiv_symm_succ {N : ℕ}
    (hN : 0 < N) (v : Fin N → EuclideanSpace ℝ (Fin 2)) (j : Fin N) :
    PeriodicH1Vec.eval ((periodicFemVecNodalEquiv hN).symm v).toPeriodicH1Vec
      (meshNode N j.succ) = v ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ := by
  rw [PeriodicFemVec.toPeriodicH1Vec_def, eval_periodicFemVecNodalEquiv_symm_succ]

/-- The `j`-th directed edge vector `h_j = X(ρ_{j+1}) - X(ρ_j)` of `X : PeriodicFemVec N`. -/
noncomputable def edgeVec {N : ℕ} (X : PeriodicFemVec N) (j : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  PeriodicH1Vec.eval X.toPeriodicH1Vec (meshNode N j.succ) -
    PeriodicH1Vec.eval X.toPeriodicH1Vec (meshNode N j.castSucc)

/-- Definitional expansion of `edgeVec`. -/
theorem edgeVec_def {N : ℕ} (X : PeriodicFemVec N) (j : Fin N) :
    edgeVec X j = PeriodicH1Vec.eval X.toPeriodicH1Vec (meshNode N j.succ) -
      PeriodicH1Vec.eval X.toPeriodicH1Vec (meshNode N j.castSucc) := by rw [edgeVec]

@[simp, grind =] theorem edgeVec_apply {N : ℕ} (X : PeriodicFemVec N) (j : Fin N) (i : Fin 2) :
    edgeVec X j i =
      PeriodicH1.eval (X i).1 (meshNode N j.succ) -
        PeriodicH1.eval (X i).1 (meshNode N j.castSucc) := by simp [edgeVec_def]

@[simp, grind =] theorem edgeVec_add {N : ℕ} (X Y : PeriodicFemVec N) (j : Fin N) :
    edgeVec (X + Y) j = edgeVec X j + edgeVec Y j := by
  simp only [edgeVec_def, PeriodicFemVec.toPeriodicH1Vec_add, PeriodicH1Vec.eval_add]; abel

@[simp, grind =] theorem edgeVec_sub {N : ℕ} (X Y : PeriodicFemVec N) (j : Fin N) :
    edgeVec (X - Y) j = edgeVec X j - edgeVec Y j := by
  simp only [edgeVec_def, PeriodicFemVec.toPeriodicH1Vec_sub, PeriodicH1Vec.eval_sub]; abel

@[simp, grind =] theorem edgeVec_smul {N : ℕ} (c : ℝ) (X : PeriodicFemVec N) (j : Fin N) :
    edgeVec (c • X) j = c • edgeVec X j := by simp [edgeVec_def, smul_sub]

@[simp, grind =] theorem edgeVec_neg {N : ℕ} (X : PeriodicFemVec N) (j : Fin N) :
    edgeVec (-X) j = -edgeVec X j := by
  simp only [edgeVec_def, PeriodicFemVec.toPeriodicH1Vec_neg, PeriodicH1Vec.eval_neg]; abel

@[simp, grind =] theorem edgeVec_zero {N : ℕ} (j : Fin N) :
    edgeVec (0 : PeriodicFemVec N) j = 0 := by simp [edgeVec_def]

@[simp, grind =] theorem edgeVec_periodicFemVecNodalEquiv_symm {N : ℕ} (hN : 0 < N)
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (j : Fin N) :
    edgeVec ((periodicFemVecNodalEquiv hN).symm v) j =
      v ⟨(j.val + 1) % N, Nat.mod_lt _ hN⟩ - v j := by simp [edgeVec_def]

private lemma sum_fin_succ_sub_castSucc {N : ℕ} {G : Type*} [AddCommGroup G]
    (f : Fin (N + 1) → G) :
    ∑ j : Fin N, (f j.succ - f j.castSucc) = f (Fin.last N) - f 0 := by
  induction N with
  | zero => simp [Fin.last]
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun k : Fin (N + 1) ↦ f k.castSucc)
    simp only [Fin.castSucc_zero, ← Fin.succ_castSucc] at hprev
    rw [hprev, Fin.succ_last]; abel

/-- Closed-polygon telescoping identity: the directed edge vectors of any `X : PeriodicFemVec N`
sum to zero. -/
@[simp] theorem sum_edgeVec {N : ℕ} (X : PeriodicFemVec N) : ∑ j : Fin N, edgeVec X j = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · simp_rw [edgeVec_def]
    rw [sum_fin_succ_sub_castSucc (fun k ↦ PeriodicH1Vec.eval X.toPeriodicH1Vec (meshNode N k)),
      meshNode_last hN, meshNode_zero, PeriodicH1Vec.eval_zero_eq_eval_one, sub_self]

/-- Non-degeneracy predicate for `X : PeriodicFemVec N`, requiring all edge vectors to be
nonzero. -/
def IsNondegPolygon {N : ℕ} (X : PeriodicFemVec N) : Prop := ∀ j : Fin N, edgeVec X j ≠ 0

/-- Definitional expansion of `IsNondegPolygon`. -/
theorem isNondegPolygon_def {N : ℕ} (X : PeriodicFemVec N) :
    IsNondegPolygon X = ∀ j : Fin N, edgeVec X j ≠ 0 := by rw [IsNondegPolygon]

@[simp, grind =] theorem isNondegPolygon_iff {N : ℕ} {X : PeriodicFemVec N} :
    IsNondegPolygon X ↔ ∀ j : Fin N, edgeVec X j ≠ 0 := by rw [IsNondegPolygon]

/-- Every edge of a non-degenerate polygon has strictly positive Euclidean length. -/
theorem IsNondegPolygon.norm_edgeVec_pos {N : ℕ} {X : PeriodicFemVec N} (hX : IsNondegPolygon X)
    (j : Fin N) : 0 < ‖edgeVec X j‖ :=
  norm_pos_iff.mpr (isNondegPolygon_iff.mp hX j)

/-- Every edge length of a non-degenerate polygon is nonzero. -/
theorem IsNondegPolygon.norm_edgeVec_ne_zero {N : ℕ} {X : PeriodicFemVec N}
    (hX : IsNondegPolygon X) (j : Fin N) : ‖edgeVec X j‖ ≠ 0 :=
  (hX.norm_edgeVec_pos j).ne'

/-- The `j`-th discrete inclination angle `θ_j = vecAngle (edgeVec X j) ∈ (-π, π]`. -/
noncomputable def discreteAngle {N : ℕ} (X : PeriodicFemVec N) (j : Fin N) : ℝ :=
  vecAngle (edgeVec X j)

/-- Definitional expansion of `discreteAngle`. -/
theorem discreteAngle_def {N : ℕ} (X : PeriodicFemVec N) (j : Fin N) :
    discreteAngle X j = vecAngle (edgeVec X j) := by rw [discreteAngle]

/-- The `j`-th discrete unit tangent vector `τ_j = ‖h_j‖⁻¹ • h_j` of `X : PeriodicFemVec N`. -/
noncomputable def discreteTangent {N : ℕ} (X : PeriodicFemVec N) (j : Fin N) :
    EuclideanSpace ℝ (Fin 2) := ‖edgeVec X j‖⁻¹ • edgeVec X j

/-- Definitional expansion of `discreteTangent`. -/
theorem discreteTangent_def {N : ℕ} (X : PeriodicFemVec N) (j : Fin N) :
    discreteTangent X j = ‖edgeVec X j‖⁻¹ • edgeVec X j := by rw [discreteTangent]

/-- The `j`-th discrete outward unit normal vector `n_j = -(‖h_j‖⁻¹ • h_j^⊥)` of
`X : PeriodicFemVec N`. -/
noncomputable def discreteNormal {N : ℕ} (X : PeriodicFemVec N) (j : Fin N) :
    EuclideanSpace ℝ (Fin 2) := -(‖edgeVec X j‖⁻¹ • perpVec (edgeVec X j))

/-- Definitional expansion of `discreteNormal`. -/
theorem discreteNormal_def {N : ℕ} (X : PeriodicFemVec N) (j : Fin N) :
    discreteNormal X j = -(‖edgeVec X j‖⁻¹ • perpVec (edgeVec X j)) := by rw [discreteNormal]

/-- `discreteNormal` is the negative clockwise perpendicular of `discreteTangent`. -/
theorem discreteNormal_eq_neg_perpVec_discreteTangent {N : ℕ} (X : PeriodicFemVec N) (j : Fin N) :
    discreteNormal X j = -perpVec (discreteTangent X j) := by
  rw [discreteNormal_def, discreteTangent_def, perpVec_smul]

/-- For `edgeVec X j ≠ 0`, `discreteTangent X j = unitTangent (discreteAngle X j)`. -/
theorem discreteTangent_eq_unitTangent {N : ℕ} {X : PeriodicFemVec N} {j : Fin N}
    (hj : edgeVec X j ≠ 0) : discreteTangent X j = unitTangent (discreteAngle X j) := by
  rw [discreteTangent_def, discreteAngle_def, unitTangent_vecAngle hj]

/-- For `edgeVec X j ≠ 0`, `discreteNormal X j = unitNormal (discreteAngle X j)`. -/
theorem discreteNormal_eq_unitNormal {N : ℕ} {X : PeriodicFemVec N} {j : Fin N}
    (hj : edgeVec X j ≠ 0) : discreteNormal X j = unitNormal (discreteAngle X j) := by
  rw [discreteNormal_def, discreteAngle_def, unitNormal_vecAngle hj]

/-- Cosine characterization `cos θ_j = h_{j,x} / ‖h_j‖` for `edgeVec X j ≠ 0`. -/
theorem cos_discreteAngle {N : ℕ} {X : PeriodicFemVec N} {j : Fin N} (hj : edgeVec X j ≠ 0) :
    Real.cos (discreteAngle X j) = edgeVec X j 0 / ‖edgeVec X j‖ := by
  rw [discreteAngle_def, cos_vecAngle hj]

/-- Sine characterization `sin θ_j = h_{j,y} / ‖h_j‖` for `edgeVec X j ≠ 0`. -/
theorem sin_discreteAngle {N : ℕ} {X : PeriodicFemVec N} {j : Fin N} (hj : edgeVec X j ≠ 0) :
    Real.sin (discreteAngle X j) = edgeVec X j 1 / ‖edgeVec X j‖ := by
  rw [discreteAngle_def, sin_vecAngle hj]

/-- Unit-norm property `‖discreteTangent X j‖ = 1` for `edgeVec X j ≠ 0`. -/
theorem norm_discreteTangent {N : ℕ} {X : PeriodicFemVec N} {j : Fin N} (hj : edgeVec X j ≠ 0) :
    ‖discreteTangent X j‖ = 1 := by rw [discreteTangent_eq_unitTangent hj, norm_unitTangent]

/-- Unit-norm property `‖discreteNormal X j‖ = 1` for `edgeVec X j ≠ 0`. -/
theorem norm_discreteNormal {N : ℕ} {X : PeriodicFemVec N} {j : Fin N} (hj : edgeVec X j ≠ 0) :
    ‖discreteNormal X j‖ = 1 := by rw [discreteNormal_eq_unitNormal hj, norm_unitNormal]

/-! ### 2. Mass-Lumped Inner Products, Discretized Derivatives, and Midpoint Normal -/

/-- Scalar trapezoidal mass-lumped inner product `(f, g)^h_{Γ^m}` over `X : PeriodicFemVec N`. -/
noncomputable def massLumpedInner {N : ℕ} (X : PeriodicFemVec N) (f g : ℝ → ℝ) : ℝ :=
  ∑ j : Fin N, (‖edgeVec X j‖ / 2) *
    (f (meshNode N j.succ) * g (meshNode N j.succ) +
      f (meshNode N j.castSucc) * g (meshNode N j.castSucc))

/-- Definitional expansion of `massLumpedInner`. -/
theorem massLumpedInner_def {N : ℕ} (X : PeriodicFemVec N) (f g : ℝ → ℝ) :
    massLumpedInner X f g = ∑ j : Fin N, (‖edgeVec X j‖ / 2) *
      (f (meshNode N j.succ) * g (meshNode N j.succ) +
        f (meshNode N j.castSucc) * g (meshNode N j.castSucc)) := by rw [massLumpedInner]

/-- Symmetry of `massLumpedInner`. -/
theorem massLumpedInner_comm {N : ℕ} (X : PeriodicFemVec N) (f g : ℝ → ℝ) :
    massLumpedInner X f g = massLumpedInner X g f := by
  rw [massLumpedInner_def, massLumpedInner_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of `(f, f)^h_{Γ^m}`. -/
theorem massLumpedInner_self_nonneg {N : ℕ} (X : PeriodicFemVec N) (f : ℝ → ℝ) :
    0 ≤ massLumpedInner X f f := by
  rw [massLumpedInner_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (div_nonneg (norm_nonneg _) zero_le_two)
    (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

/-- Vector trapezoidal mass-lumped inner product `(U, V)^h_{Γ^m}` over `X : PeriodicFemVec N`. -/
noncomputable def massLumpedInnerVec {N : ℕ} (X : PeriodicFemVec N)
    (U V : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin N, (‖edgeVec X j‖ / 2) *
    (⟪U (meshNode N j.succ), V (meshNode N j.succ)⟫_ℝ +
      ⟪U (meshNode N j.castSucc), V (meshNode N j.castSucc)⟫_ℝ)

/-- Definitional expansion of `massLumpedInnerVec`. -/
theorem massLumpedInnerVec_def {N : ℕ} (X : PeriodicFemVec N)
    (U V : ℝ → EuclideanSpace ℝ (Fin 2)) :
    massLumpedInnerVec X U V = ∑ j : Fin N, (‖edgeVec X j‖ / 2) *
      (⟪U (meshNode N j.succ), V (meshNode N j.succ)⟫_ℝ +
        ⟪U (meshNode N j.castSucc), V (meshNode N j.castSucc)⟫_ℝ) := by rw [massLumpedInnerVec]

/-- Symmetry of `massLumpedInnerVec`. -/
theorem massLumpedInnerVec_comm {N : ℕ} (X : PeriodicFemVec N)
    (U V : ℝ → EuclideanSpace ℝ (Fin 2)) :
    massLumpedInnerVec X U V = massLumpedInnerVec X V U := by
  rw [massLumpedInnerVec_def, massLumpedInnerVec_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [real_inner_comm (U (meshNode N j.succ)), real_inner_comm (U (meshNode N j.castSucc))]

/-- Nonnegativity of `(U, U)^h_{Γ^m}`. -/
theorem massLumpedInnerVec_self_nonneg {N : ℕ} (X : PeriodicFemVec N)
    (U : ℝ → EuclideanSpace ℝ (Fin 2)) : 0 ≤ massLumpedInnerVec X U U := by
  rw [massLumpedInnerVec_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (div_nonneg (norm_nonneg _) zero_le_two)
    (add_nonneg real_inner_self_nonneg real_inner_self_nonneg)

/-- Cellwise-constant scalar trapezoidal mass-lumped inner product over `X : PeriodicFemVec N`. -/
noncomputable def cellConstInner {N : ℕ} (X : PeriodicFemVec N) (u v : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, (‖edgeVec X j‖ / 2) * (u j * v j + u j * v j)

/-- Definitional expansion of `cellConstInner`. -/
theorem cellConstInner_def {N : ℕ} (X : PeriodicFemVec N) (u v : Fin N → ℝ) :
    cellConstInner X u v = ∑ j : Fin N, (‖edgeVec X j‖ / 2) * (u j * v j + u j * v j) := by
  rw [cellConstInner]

@[simp, grind =] theorem cellConstInner_eq_sum {N : ℕ} (X : PeriodicFemVec N) (u v : Fin N → ℝ) :
    cellConstInner X u v = ∑ j : Fin N, ‖edgeVec X j‖ * (u j * v j) := by
  rw [cellConstInner_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry of `cellConstInner`. -/
theorem cellConstInner_comm {N : ℕ} (X : PeriodicFemVec N) (u v : Fin N → ℝ) :
    cellConstInner X u v = cellConstInner X v u := by
  simp only [cellConstInner_eq_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of `cellConstInner X u u`. -/
theorem cellConstInner_self_nonneg {N : ℕ} (X : PeriodicFemVec N) (u : Fin N → ℝ) :
    0 ≤ cellConstInner X u u := by
  rw [cellConstInner_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (mul_self_nonneg _)

/-- Cellwise-constant planar vector trapezoidal mass-lumped inner product over
`X : PeriodicFemVec N`. -/
noncomputable def cellConstInnerVec {N : ℕ} (X : PeriodicFemVec N)
    (U V : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin N, (‖edgeVec X j‖ / 2) * (⟪U j, V j⟫_ℝ + ⟪U j, V j⟫_ℝ)

/-- Definitional expansion of `cellConstInnerVec`. -/
theorem cellConstInnerVec_def {N : ℕ} (X : PeriodicFemVec N)
    (U V : Fin N → EuclideanSpace ℝ (Fin 2)) :
    cellConstInnerVec X U V = ∑ j : Fin N, (‖edgeVec X j‖ / 2) * (⟪U j, V j⟫_ℝ + ⟪U j, V j⟫_ℝ) := by
  rw [cellConstInnerVec]

@[simp, grind =] theorem cellConstInnerVec_eq_sum {N : ℕ} (X : PeriodicFemVec N)
    (U V : Fin N → EuclideanSpace ℝ (Fin 2)) :
    cellConstInnerVec X U V = ∑ j : Fin N, ‖edgeVec X j‖ * ⟪U j, V j⟫_ℝ := by
  rw [cellConstInnerVec_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry of `cellConstInnerVec`. -/
theorem cellConstInnerVec_comm {N : ℕ} (X : PeriodicFemVec N)
    (U V : Fin N → EuclideanSpace ℝ (Fin 2)) :
    cellConstInnerVec X U V = cellConstInnerVec X V U := by
  simp only [cellConstInnerVec_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm]

/-- Nonnegativity of `cellConstInnerVec X U U`. -/
theorem cellConstInnerVec_self_nonneg {N : ℕ} (X : PeriodicFemVec N)
    (U : Fin N → EuclideanSpace ℝ (Fin 2)) : 0 ≤ cellConstInnerVec X U U := by
  rw [cellConstInnerVec_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) real_inner_self_nonneg

/-- Mass-lumped inner product `(n · V, φ)^h_{Γ^m}` pairing a cellwise vector `n` against nodal
values of `V : PeriodicFemVec N` and `φ : PeriodicFem N`. -/
noncomputable def cellNormalNodalInner {N : ℕ} (X : PeriodicFemVec N)
    (n : Fin N → EuclideanSpace ℝ (Fin 2)) (V : PeriodicFemVec N) (φ : PeriodicFem N) : ℝ :=
  ∑ j : Fin N, (‖edgeVec X j‖ / 2) *
    (⟪n j, PeriodicH1Vec.eval V.toPeriodicH1Vec (meshNode N j.succ)⟫_ℝ *
        PeriodicH1.eval φ.1 (meshNode N j.succ) +
      ⟪n j, PeriodicH1Vec.eval V.toPeriodicH1Vec (meshNode N j.castSucc)⟫_ℝ *
        PeriodicH1.eval φ.1 (meshNode N j.castSucc))

/-- Definitional expansion of `cellNormalNodalInner`. -/
theorem cellNormalNodalInner_def {N : ℕ} (X : PeriodicFemVec N)
    (n : Fin N → EuclideanSpace ℝ (Fin 2)) (V : PeriodicFemVec N) (φ : PeriodicFem N) :
    cellNormalNodalInner X n V φ = ∑ j : Fin N, (‖edgeVec X j‖ / 2) *
      (⟪n j, PeriodicH1Vec.eval V.toPeriodicH1Vec (meshNode N j.succ)⟫_ℝ *
          PeriodicH1.eval φ.1 (meshNode N j.succ) +
        ⟪n j, PeriodicH1Vec.eval V.toPeriodicH1Vec (meshNode N j.castSucc)⟫_ℝ *
          PeriodicH1.eval φ.1 (meshNode N j.castSucc)) := by rw [cellNormalNodalInner]

@[simp, grind =] theorem cellNormalNodalInner_zero_vec {N : ℕ} (X : PeriodicFemVec N)
    (n : Fin N → EuclideanSpace ℝ (Fin 2)) (φ : PeriodicFem N) :
    cellNormalNodalInner X n 0 φ = 0 := by simp [cellNormalNodalInner_def]

@[simp, grind =] theorem cellNormalNodalInner_smul_vec {N : ℕ} (X : PeriodicFemVec N)
    (n : Fin N → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (V : PeriodicFemVec N) (φ : PeriodicFem N) :
    cellNormalNodalInner X n (c • V) φ = c * cellNormalNodalInner X n V φ := by
  rw [cellNormalNodalInner_def, cellNormalNodalInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PeriodicFemVec.toPeriodicH1Vec_smul, PeriodicH1Vec.eval_smul, real_inner_smul_right]
  ring

/-- Mass-lumped inner product `(μ n, W)^h_{Γ^m}` pairing nodal scalar values of `μ : PeriodicFem N`
times a cellwise vector `n` against nodal values of `W : PeriodicFemVec N`. -/
noncomputable def nodalScalarCellVecInner {N : ℕ} (X : PeriodicFemVec N)
    (μ : PeriodicFem N) (n : Fin N → EuclideanSpace ℝ (Fin 2)) (W : PeriodicFemVec N) : ℝ :=
  ∑ j : Fin N, (‖edgeVec X j‖ / 2) *
    (⟪PeriodicH1.eval μ.1 (meshNode N j.succ) • n j,
        PeriodicH1Vec.eval W.toPeriodicH1Vec (meshNode N j.succ)⟫_ℝ +
      ⟪PeriodicH1.eval μ.1 (meshNode N j.castSucc) • n j,
        PeriodicH1Vec.eval W.toPeriodicH1Vec (meshNode N j.castSucc)⟫_ℝ)

/-- Definitional expansion of `nodalScalarCellVecInner`. -/
theorem nodalScalarCellVecInner_def {N : ℕ} (X : PeriodicFemVec N)
    (μ : PeriodicFem N) (n : Fin N → EuclideanSpace ℝ (Fin 2)) (W : PeriodicFemVec N) :
    nodalScalarCellVecInner X μ n W = ∑ j : Fin N, (‖edgeVec X j‖ / 2) *
      (⟪PeriodicH1.eval μ.1 (meshNode N j.succ) • n j,
          PeriodicH1Vec.eval W.toPeriodicH1Vec (meshNode N j.succ)⟫_ℝ +
        ⟪PeriodicH1.eval μ.1 (meshNode N j.castSucc) • n j,
          PeriodicH1Vec.eval W.toPeriodicH1Vec (meshNode N j.castSucc)⟫_ℝ) := by
  rw [nodalScalarCellVecInner]

/-- Exact algebraic duality `(μ n, W)^h_{Γ^m} = (n · W, μ)^h_{Γ^m}` between the vector-test and
scalar-test mass-lumped normal pairings. -/
theorem nodalScalarCellVecInner_eq_cellNormalNodalInner {N : ℕ} (X : PeriodicFemVec N)
    (μ : PeriodicFem N) (n : Fin N → EuclideanSpace ℝ (Fin 2)) (W : PeriodicFemVec N) :
    nodalScalarCellVecInner X μ n W = cellNormalNodalInner X n W μ := by
  rw [nodalScalarCellVecInner_def, cellNormalNodalInner_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [real_inner_smul_left]; ring

/-- Cellwise constant discretized arc-length derivative
`∂_s f|_{I_j} = (f(ρ_{j+1}) - f(ρ_j)) / ‖h_j‖` of `f : PeriodicFem N` along `X`. -/
noncomputable def discreteDeriv {N : ℕ} (X : PeriodicFemVec N) (f : PeriodicFem N)
    (j : Fin N) : ℝ :=
  (PeriodicH1.eval f.1 (meshNode N j.succ) - PeriodicH1.eval f.1 (meshNode N j.castSucc)) /
    ‖edgeVec X j‖

/-- Definitional expansion of `discreteDeriv`. -/
theorem discreteDeriv_def {N : ℕ} (X : PeriodicFemVec N) (f : PeriodicFem N) (j : Fin N) :
    discreteDeriv X f j =
      (PeriodicH1.eval f.1 (meshNode N j.succ) - PeriodicH1.eval f.1 (meshNode N j.castSucc)) /
        ‖edgeVec X j‖ := by rw [discreteDeriv]

@[simp, grind =] theorem discreteDeriv_const {N : ℕ} (X : PeriodicFemVec N) (c : ℝ) (j : Fin N) :
    discreteDeriv X (PeriodicFem.const N c) j = 0 := by simp [discreteDeriv_def]

@[simp, grind =] theorem discreteDeriv_zero {N : ℕ} (X : PeriodicFemVec N) (j : Fin N) :
    discreteDeriv X 0 j = 0 := by simp [discreteDeriv_def]

@[simp, grind =] theorem discreteDeriv_add {N : ℕ} (X : PeriodicFemVec N) (f g : PeriodicFem N)
    (j : Fin N) : discreteDeriv X (f + g) j = discreteDeriv X f j + discreteDeriv X g j := by
  simp only [discreteDeriv_def, Submodule.coe_add, PeriodicH1.eval_add]; ring

@[simp, grind =] theorem discreteDeriv_sub {N : ℕ} (X : PeriodicFemVec N) (f g : PeriodicFem N)
    (j : Fin N) : discreteDeriv X (f - g) j = discreteDeriv X f j - discreteDeriv X g j := by
  simp only [discreteDeriv_def, Submodule.coe_sub, PeriodicH1.eval_sub]; ring

@[simp, grind =] theorem discreteDeriv_smul {N : ℕ} (X : PeriodicFemVec N) (c : ℝ)
    (f : PeriodicFem N) (j : Fin N) : discreteDeriv X (c • f) j = c * discreteDeriv X f j := by
  simp only [discreteDeriv_def, Submodule.coe_smul_of_tower, PeriodicH1.eval_smul]; ring

/-- Cellwise constant discretized arc-length derivative
`∂_s W|_{I_j} = ‖h_j‖⁻¹ • (W(ρ_{j+1}) - W(ρ_j))` of `W : PeriodicFemVec N` along `X`. -/
noncomputable def discreteDerivVec {N : ℕ} (X W : PeriodicFemVec N) (j : Fin N) :
    EuclideanSpace ℝ (Fin 2) := ‖edgeVec X j‖⁻¹ • edgeVec W j

/-- Definitional expansion of `discreteDerivVec`. -/
theorem discreteDerivVec_def {N : ℕ} (X W : PeriodicFemVec N) (j : Fin N) :
    discreteDerivVec X W j = ‖edgeVec X j‖⁻¹ • edgeVec W j := by rw [discreteDerivVec]

@[simp, grind =] theorem discreteDerivVec_self {N : ℕ} (X : PeriodicFemVec N) (j : Fin N) :
    discreteDerivVec X X j = discreteTangent X j := by
  rw [discreteDerivVec_def, discreteTangent_def]

@[simp, grind =] theorem discreteDerivVec_apply {N : ℕ} (X W : PeriodicFemVec N) (j : Fin N)
    (i : Fin 2) : discreteDerivVec X W j i = discreteDeriv X (W i) j := by
  simp [discreteDerivVec_def, discreteDeriv_def, div_eq_inv_mul]

@[simp, grind =] theorem discreteDerivVec_add {N : ℕ} (X W₁ W₂ : PeriodicFemVec N) (j : Fin N) :
    discreteDerivVec X (W₁ + W₂) j = discreteDerivVec X W₁ j + discreteDerivVec X W₂ j := by
  rw [discreteDerivVec_def, discreteDerivVec_def, discreteDerivVec_def, edgeVec_add, smul_add]

@[simp, grind =] theorem discreteDerivVec_sub {N : ℕ} (X W₁ W₂ : PeriodicFemVec N) (j : Fin N) :
    discreteDerivVec X (W₁ - W₂) j = discreteDerivVec X W₁ j - discreteDerivVec X W₂ j := by
  rw [discreteDerivVec_def, discreteDerivVec_def, discreteDerivVec_def, edgeVec_sub, smul_sub]

@[simp, grind =] theorem discreteDerivVec_smul {N : ℕ} (X : PeriodicFemVec N) (c : ℝ)
    (W : PeriodicFemVec N) (j : Fin N) :
    discreteDerivVec X (c • W) j = c • discreteDerivVec X W j := by
  rw [discreteDerivVec_def, discreteDerivVec_def, edgeVec_smul, smul_comm]

@[simp, grind =] theorem discreteDerivVec_neg {N : ℕ} (X W : PeriodicFemVec N) (j : Fin N) :
    discreteDerivVec X (-W) j = -discreteDerivVec X W j := by simp [discreteDerivVec_def]

@[simp, grind =] theorem discreteDerivVec_zero {N : ℕ} (X : PeriodicFemVec N) (j : Fin N) :
    discreteDerivVec X 0 j = 0 := by simp [discreteDerivVec_def]

/-- The midpoint normal vector `n^{m + 1/2}_j = -(1 / 2) (∂_s X^m + ∂_s X^{m+1})^⊥|_{I_j}` coupling
consecutive polygonal curves `Xm` and `Xm1`. -/
noncomputable def midpointNormal {N : ℕ} (Xm Xm1 : PeriodicFemVec N) (j : Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  -(1 / 2 : ℝ) • perpVec (discreteDerivVec Xm Xm j + discreteDerivVec Xm Xm1 j)

/-- Definitional expansion of `midpointNormal`. -/
theorem midpointNormal_def {N : ℕ} (Xm Xm1 : PeriodicFemVec N) (j : Fin N) :
    midpointNormal Xm Xm1 j =
      -(1 / 2 : ℝ) • perpVec (discreteDerivVec Xm Xm j + discreteDerivVec Xm Xm1 j) := by
  rw [midpointNormal]

/-- Edge-vector representation `n^{m + 1/2}_j = -(1 / (2 ‖h_j^m‖)) (h_j^m + h_j^{m+1})^⊥`. -/
theorem midpointNormal_eq_neg_div_perpVec {N : ℕ} (Xm Xm1 : PeriodicFemVec N) (j : Fin N) :
    midpointNormal Xm Xm1 j =
      -(1 / (2 * ‖edgeVec Xm j‖)) • perpVec (edgeVec Xm j + edgeVec Xm1 j) := by
  rw [midpointNormal_def, discreteDerivVec_def, discreteDerivVec_def, ← smul_add, perpVec_smul,
    smul_smul]
  congr 1; rw [neg_mul, one_div, ← mul_inv, one_div]

@[simp, grind =] theorem midpointNormal_self {N : ℕ} (Xm : PeriodicFemVec N) (j : Fin N) :
    midpointNormal Xm Xm j = discreteNormal Xm j := by
  rw [midpointNormal_def, discreteDerivVec_self, ← two_smul ℝ (discreteTangent Xm j), perpVec_smul,
    smul_smul, show -(1 / 2 : ℝ) * 2 = -1 by norm_num, neg_one_smul,
    discreteNormal_eq_neg_perpVec_discreteTangent]

/-- Almost-everywhere `∂_ρ` representation of `midpointNormal Xm Xm1 j` on `meshOpenCell N j`:
`n^{m + 1/2}_j = -(1 / (2 ‖∂_ρ X^m‖)) (∂_ρ X^m + ∂_ρ X^{m+1})^⊥` a.e. on `(ρ_j, ρ_{j+1})`. -/
theorem midpointNormal_ae_eq_on_meshOpenCell {N : ℕ} (Xm Xm1 : PeriodicFemVec N) (j : Fin N) :
    ∀ᵐ ρ ∂MeasureTheory.volume.restrict (meshOpenCell N j),
      midpointNormal Xm Xm1 j =
        -(1 / (2 * ‖PeriodicH1Vec.deriv Xm.toPeriodicH1Vec ρ‖)) •
          perpVec
            (PeriodicH1Vec.deriv Xm.toPeriodicH1Vec ρ +
              PeriodicH1Vec.deriv Xm1.toPeriodicH1Vec ρ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr j.pos
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  filter_upwards [deriv_periodicFemVec_ae_eq_on_meshOpenCell Xm j,
    deriv_periodicFemVec_ae_eq_on_meshOpenCell Xm1 j] with ρ hXm hXm1
  rw [← PeriodicFemVec.toPeriodicH1Vec_def, ← edgeVec_def] at hXm hXm1
  rw [hXm, hXm1, norm_smul, Real.norm_of_nonneg hN_pos.le, ← smul_add, perpVec_smul,
    midpointNormal_eq_neg_div_perpVec, neg_smul, neg_smul, smul_smul]
  congr 1
  rcases eq_or_ne ‖edgeVec Xm j‖ 0 with h0 | hne
  · simp [h0]
  · field_simp [hN_ne, hne]

/-! ### 3. SP-PFEM Scheme, Discrete Area and Energy, and Structure Preservation -/

/-- Discrete enclosed area `A_c^m = (1 / 2) ∑_j (x_j^m - x_{j-1}^m) (y_j^m + y_{j-1}^m)` of
`X : PeriodicFemVec N`. -/
noncomputable def discreteArea {N : ℕ} (X : PeriodicFemVec N) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin N,
    (PeriodicH1.eval (X 0).1 (meshNode N j.succ) -
        PeriodicH1.eval (X 0).1 (meshNode N j.castSucc)) *
      (PeriodicH1.eval (X 1).1 (meshNode N j.succ) +
        PeriodicH1.eval (X 1).1 (meshNode N j.castSucc))

/-- Definitional expansion of `discreteArea`. -/
theorem discreteArea_def {N : ℕ} (X : PeriodicFemVec N) :
    discreteArea X = (1 / 2 : ℝ) * ∑ j : Fin N,
      (PeriodicH1.eval (X 0).1 (meshNode N j.succ) -
          PeriodicH1.eval (X 0).1 (meshNode N j.castSucc)) *
        (PeriodicH1.eval (X 1).1 (meshNode N j.succ) +
          PeriodicH1.eval (X 1).1 (meshNode N j.castSucc)) := by rw [discreteArea]

@[simp, grind =] theorem discreteArea_zero {N : ℕ} :
    discreteArea (0 : PeriodicFemVec N) = 0 := by simp [discreteArea_def]

/-- Discrete anisotropic total free energy `W_c^m = ∑_j γ(θ_j^m) ‖h_j^m‖` of
`X : PeriodicFemVec N`. -/
noncomputable def discreteEnergy {N : ℕ} (γ : ℝ → ℝ) (X : PeriodicFemVec N) : ℝ :=
  ∑ j : Fin N, γ (discreteAngle X j) * ‖edgeVec X j‖

/-- Definitional expansion of `discreteEnergy`. -/
theorem discreteEnergy_def {N : ℕ} (γ : ℝ → ℝ) (X : PeriodicFemVec N) :
    discreteEnergy γ X = ∑ j : Fin N, γ (discreteAngle X j) * ‖edgeVec X j‖ := by
  rw [discreteEnergy]

@[simp, grind =] theorem discreteEnergy_zero {N : ℕ} (γ : ℝ → ℝ) :
    discreteEnergy γ (0 : PeriodicFemVec N) = 0 := by simp [discreteEnergy_def]

/-- Nonnegativity of `discreteEnergy γ X` when `γ ≥ 0`. -/
theorem discreteEnergy_nonneg {N : ℕ} {γ : ℝ → ℝ} (hγ : ∀ θ : ℝ, 0 ≤ γ θ)
    (X : PeriodicFemVec N) : 0 ≤ discreteEnergy γ X := by
  rw [discreteEnergy_def]; exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hγ _) (norm_nonneg _)

/-- Strict positivity of `discreteEnergy γ X` when `0 < N`, `γ > 0`, and `IsNondegPolygon X`. -/
theorem discreteEnergy_pos {N : ℕ} (hN : 0 < N) {γ : ℝ → ℝ} (hpos : ∀ θ : ℝ, 0 < γ θ)
    {X : PeriodicFemVec N} (hX : IsNondegPolygon X) : 0 < discreteEnergy γ X := by
  rw [discreteEnergy_def]
  exact Finset.sum_pos (fun j _ ↦ mul_pos (hpos _) (hX.norm_edgeVec_pos j))
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)

/-- Single time-step relation of the fully discrete SP-PFEM scheme with surface energy density
`γ`, stabilizing function `k`, time step `τ`, previous curve `Xm`, updated curve `Xm1`, and
updated discrete weighted curvature `μm1`. -/
def IsSPPFEMStep {N : ℕ} (γ k : ℝ → ℝ) (τ : ℝ) (Xm Xm1 : PeriodicFemVec N)
    (μm1 : PeriodicFem N) : Prop :=
  (∀ φ : PeriodicFem N,
      cellNormalNodalInner Xm (midpointNormal Xm Xm1) (τ⁻¹ • (Xm1 - Xm)) φ +
        cellConstInner Xm (discreteDeriv Xm μm1) (discreteDeriv Xm φ) = 0) ∧
    (∀ W : PeriodicFemVec N,
      nodalScalarCellVecInner Xm μm1 (midpointNormal Xm Xm1) W -
        cellConstInnerVec Xm
          (fun j ↦ surfaceEnergyLin γ k (discreteAngle Xm j) (discreteDerivVec Xm Xm1 j))
          (discreteDerivVec Xm W) = 0)

/-- Definitional expansion of `IsSPPFEMStep`. -/
theorem isSPPFEMStep_def {N : ℕ} (γ k : ℝ → ℝ) (τ : ℝ) (Xm Xm1 : PeriodicFemVec N)
    (μm1 : PeriodicFem N) :
    IsSPPFEMStep γ k τ Xm Xm1 μm1 =
      ((∀ φ : PeriodicFem N,
          cellNormalNodalInner Xm (midpointNormal Xm Xm1) (τ⁻¹ • (Xm1 - Xm)) φ +
            cellConstInner Xm (discreteDeriv Xm μm1) (discreteDeriv Xm φ) = 0) ∧
        (∀ W : PeriodicFemVec N,
          nodalScalarCellVecInner Xm μm1 (midpointNormal Xm Xm1) W -
            cellConstInnerVec Xm
              (fun j ↦ surfaceEnergyLin γ k (discreteAngle Xm j) (discreteDerivVec Xm Xm1 j))
              (discreteDerivVec Xm W) = 0)) := by rw [IsSPPFEMStep]

@[simp, grind =] theorem isSPPFEMStep_iff {N : ℕ} {γ k : ℝ → ℝ} {τ : ℝ}
    {Xm Xm1 : PeriodicFemVec N} {μm1 : PeriodicFem N} :
    IsSPPFEMStep γ k τ Xm Xm1 μm1 ↔
      (∀ φ : PeriodicFem N,
          cellNormalNodalInner Xm (midpointNormal Xm Xm1) (τ⁻¹ • (Xm1 - Xm)) φ +
            cellConstInner Xm (discreteDeriv Xm μm1) (discreteDeriv Xm φ) = 0) ∧
        (∀ W : PeriodicFemVec N,
          nodalScalarCellVecInner Xm μm1 (midpointNormal Xm Xm1) W -
            cellConstInnerVec Xm
              (fun j ↦ surfaceEnergyLin γ k (discreteAngle Xm j) (discreteDerivVec Xm Xm1 j))
              (discreteDerivVec Xm W) = 0) := by rw [IsSPPFEMStep]

/-- Trajectory predicate asserting that `(X (m + 1), μ (m + 1))` solves `IsSPPFEMStep` from `X m`
for every discrete time level `m : ℕ`. -/
def IsSPPFEMTrajectory {N : ℕ} (γ k : ℝ → ℝ) (τ : ℝ) (X : ℕ → PeriodicFemVec N)
    (μ : ℕ → PeriodicFem N) : Prop :=
  ∀ m : ℕ, IsSPPFEMStep γ k τ (X m) (X (m + 1)) (μ (m + 1))

/-- Definitional expansion of `IsSPPFEMTrajectory`. -/
theorem isSPPFEMTrajectory_def {N : ℕ} (γ k : ℝ → ℝ) (τ : ℝ) (X : ℕ → PeriodicFemVec N)
    (μ : ℕ → PeriodicFem N) :
    IsSPPFEMTrajectory γ k τ X μ = ∀ m : ℕ, IsSPPFEMStep γ k τ (X m) (X (m + 1)) (μ (m + 1)) := by
  rw [IsSPPFEMTrajectory]

@[simp, grind =] theorem isSPPFEMTrajectory_iff {N : ℕ} {γ k : ℝ → ℝ} {τ : ℝ}
    {X : ℕ → PeriodicFemVec N} {μ : ℕ → PeriodicFem N} :
    IsSPPFEMTrajectory γ k τ X μ ↔
      ∀ m : ℕ, IsSPPFEMStep γ k τ (X m) (X (m + 1)) (μ (m + 1)) := by rw [IsSPPFEMTrajectory]

/-- Exact Bao--Zhao algebraic area-difference identity: for any non-degenerate polygonal curve `Xm`
and any polygonal curve `Xm1`, pairing `midpointNormal Xm Xm1` with `Xm1 - Xm` against
`PeriodicFem.const N 1` yields `discreteArea Xm1 - discreteArea Xm`. -/
theorem cellNormalNodalInner_midpointNormal_const_one {N : ℕ} {Xm : PeriodicFemVec N}
    (hXm : IsNondegPolygon Xm) (Xm1 : PeriodicFemVec N) :
    cellNormalNodalInner Xm (midpointNormal Xm Xm1) (Xm1 - Xm) (PeriodicFem.const N 1) =
      discreteArea Xm1 - discreteArea Xm := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [cellNormalNodalInner_def, discreteArea_def]
  · let x : Fin (N + 1) → ℝ := fun k ↦ PeriodicH1.eval (Xm 0).1 (meshNode N k)
    let y : Fin (N + 1) → ℝ := fun k ↦ PeriodicH1.eval (Xm 1).1 (meshNode N k)
    let X : Fin (N + 1) → ℝ := fun k ↦ PeriodicH1.eval (Xm1 0).1 (meshNode N k)
    let Y : Fin (N + 1) → ℝ := fun k ↦ PeriodicH1.eval (Xm1 1).1 (meshNode N k)
    let Φ : Fin (N + 1) → ℝ := fun k ↦ -(1 / 2 : ℝ) * (X k - x k) * (Y k + y k)
    have hcell : ∀ j : Fin N,
        (‖edgeVec Xm j‖ / 2) *
          (⟪midpointNormal Xm Xm1 j,
              PeriodicH1Vec.eval (Xm1 - Xm).toPeriodicH1Vec (meshNode N j.succ)⟫_ℝ *
              PeriodicH1.eval (PeriodicFem.const N 1).1 (meshNode N j.succ) +
            ⟪midpointNormal Xm Xm1 j,
              PeriodicH1Vec.eval (Xm1 - Xm).toPeriodicH1Vec (meshNode N j.castSucc)⟫_ℝ *
              PeriodicH1.eval (PeriodicFem.const N 1).1 (meshNode N j.castSucc)) =
          (1 / 2 : ℝ) * ((X j.succ - X j.castSucc) * (Y j.succ + Y j.castSucc)) -
            (1 / 2 : ℝ) * ((x j.succ - x j.castSucc) * (y j.succ + y j.castSucc)) +
            (Φ j.succ - Φ j.castSucc) := fun j ↦ by
      have hL_ne : ‖edgeVec Xm j‖ ≠ 0 := hXm.norm_edgeVec_ne_zero j
      rw [PeriodicFem.eval_const, PeriodicFem.eval_const, mul_one, mul_one, ← inner_add_right,
        midpointNormal_eq_neg_div_perpVec, neg_smul, ← smul_neg, real_inner_smul_left,
        inner_neg_perpVec]
      have hcancel : ‖edgeVec Xm j‖ / 2 * (1 / (2 * ‖edgeVec Xm j‖)) = 1 / 4 := by
        field_simp [hL_ne]; ring
      rw [← mul_assoc, hcancel]
      simp only [PiLp.add_apply, edgeVec_apply, PeriodicFemVec.toPeriodicH1Vec_sub,
        PeriodicH1Vec.eval_sub, PiLp.sub_apply, PeriodicH1Vec.eval_apply,
        PeriodicFemVec.toPeriodicH1Vec_apply, Φ, x, y, X, Y]
      ring
    rw [cellNormalNodalInner_def, Finset.sum_congr rfl fun j _ ↦ hcell j, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_fin_succ_sub_castSucc Φ]
    have hΦ_per : Φ (Fin.last N) - Φ 0 = 0 := by
      dsimp only [Φ, x, y, X, Y]
      rw [meshNode_last hN, meshNode_zero, PeriodicH1.eval_zero_eq_eval_one (Xm 0).1,
        PeriodicH1.eval_zero_eq_eval_one (Xm 1).1, PeriodicH1.eval_zero_eq_eval_one (Xm1 0).1,
        PeriodicH1.eval_zero_eq_eval_one (Xm1 1).1, sub_self]
    rw [hΦ_per, add_zero, discreteArea_def, discreteArea_def]

/-- Exact discrete area conservation for a single SP-PFEM step when `τ ≠ 0` and
`IsNondegPolygon Xm`. -/
theorem discreteArea_eq_of_isSPPFEMStep {N : ℕ} {γ k : ℝ → ℝ} {τ : ℝ} {Xm Xm1 : PeriodicFemVec N}
    {μm1 : PeriodicFem N} (hτ : τ ≠ 0) (hXm : IsNondegPolygon Xm)
    (hstep : IsSPPFEMStep γ k τ Xm Xm1 μm1) : discreteArea Xm1 = discreteArea Xm := by
  have h1 := (isSPPFEMStep_iff.mp hstep).1 (PeriodicFem.const N 1)
  simp only [discreteDeriv_const, cellConstInner_eq_sum, mul_zero, Finset.sum_const_zero, add_zero,
    cellNormalNodalInner_smul_vec, mul_eq_zero, inv_eq_zero] at h1
  have hinn := h1.resolve_left hτ
  rw [cellNormalNodalInner_midpointNormal_const_one hXm Xm1] at hinn
  exact sub_eq_zero.mp hinn

/-- Exact discrete area conservation along an entire SP-PFEM trajectory for any `τ ≠ 0`. -/
theorem discreteArea_eq_initial_of_isSPPFEMTrajectory {N : ℕ} {γ k : ℝ → ℝ} {τ : ℝ}
    {X : ℕ → PeriodicFemVec N} {μ : ℕ → PeriodicFem N} (hτ : τ ≠ 0)
    (hnondeg : ∀ m : ℕ, IsNondegPolygon (X m)) (htraj : IsSPPFEMTrajectory γ k τ X μ) (m : ℕ) :
    discreteArea (X m) = discreteArea (X 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (discreteArea_eq_of_isSPPFEMStep hτ (hnondeg m) (isSPPFEMTrajectory_iff.mp htraj m)).trans
      ih

/-- Discrete surface-energy inner-product expansion:
`(Ẑ_k(θ^m) ∂_s X^{m+1}, ∂_s (X^{m+1} - X^m))^h_{Γ^m} =
∑_j (1 / ‖h_j^m‖) ⟪Ẑ_k(θ_j^m) h_j^{m+1}, h_j^{m+1} - h_j^m⟫`. -/
theorem cellConstInnerVec_surfaceEnergyLin_sub_eq {N : ℕ} (γ k : ℝ → ℝ)
    (Xm Xm1 : PeriodicFemVec N) :
    cellConstInnerVec Xm
      (fun j ↦ surfaceEnergyLin γ k (discreteAngle Xm j) (discreteDerivVec Xm Xm1 j))
      (discreteDerivVec Xm (Xm1 - Xm)) =
      ∑ j : Fin N,
        (1 / ‖edgeVec Xm j‖) *
          ⟪surfaceEnergyLin γ k (discreteAngle Xm j) (edgeVec Xm1 j),
            edgeVec Xm1 j - edgeVec Xm j⟫_ℝ := by
  rw [cellConstInnerVec_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [discreteDerivVec_def, discreteDerivVec_def, edgeVec_sub, map_smul, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc, ← mul_assoc]
  rcases eq_or_ne ‖edgeVec Xm j‖ 0 with h0 | hne
  · simp [h0]
  · congr 1; field_simp [hne]

/-- Discrete energy-difference upper bound via the optimal local energy estimate under
`3 γ(θ) - γ(θ - π) ≥ 0` and `minStabilizingFun γ ≤ k`. -/
theorem discreteEnergy_sub_le_cellConstInnerVec {N : ℕ} {γ k : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ θ : ℝ, 0 < γ θ)
    (hstab : ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi))
    (hk : ∀ θ : ℝ, minStabilizingFun γ θ ≤ k θ) {Xm : PeriodicFemVec N} (hXm : IsNondegPolygon Xm)
    (Xm1 : PeriodicFemVec N) :
    discreteEnergy γ Xm1 - discreteEnergy γ Xm ≤
      cellConstInnerVec Xm
        (fun j ↦ surfaceEnergyLin γ k (discreteAngle Xm j) (discreteDerivVec Xm Xm1 j))
        (discreteDerivVec Xm (Xm1 - Xm)) := by
  rw [discreteEnergy_def, discreteEnergy_def, ← Finset.sum_sub_distrib,
    cellConstInnerVec_surfaceEnergyLin_sub_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [discreteAngle_def, discreteAngle_def]
  exact local_energy_estimate_vecAngle hγ hper hpos hstab (edgeVec Xm1 j)
    (isNondegPolygon_iff.mp hXm j) (hk (vecAngle (edgeVec Xm j)))

/-- Exact variational dissipation identity for any single SP-PFEM step with `τ ≠ 0`:
`(Ẑ_k(θ^m) ∂_s X^{m+1}, ∂_s (X^{m+1} - X^m))^h_{Γ^m} = -τ (∂_s μ^{m+1}, ∂_s μ^{m+1})^h_{Γ^m}`. -/
theorem cellConstInnerVec_surfaceEnergyLin_eq_neg_tau_mul {N : ℕ} {γ k : ℝ → ℝ} {τ : ℝ}
    {Xm Xm1 : PeriodicFemVec N} {μm1 : PeriodicFem N} (hτ : τ ≠ 0)
    (hstep : IsSPPFEMStep γ k τ Xm Xm1 μm1) :
    cellConstInnerVec Xm
      (fun j ↦ surfaceEnergyLin γ k (discreteAngle Xm j) (discreteDerivVec Xm Xm1 j))
      (discreteDerivVec Xm (Xm1 - Xm)) =
      -τ * cellConstInner Xm (discreteDeriv Xm μm1) (discreteDeriv Xm μm1) := by
  obtain ⟨ha_all, hb_all⟩ := isSPPFEMStep_iff.mp hstep
  have hb := sub_eq_zero.mp (hb_all (Xm1 - Xm))
  rw [nodalScalarCellVecInner_eq_cellNormalNodalInner] at hb
  have ha := ha_all μm1
  rw [cellNormalNodalInner_smul_vec] at ha
  have hmul : cellNormalNodalInner Xm (midpointNormal Xm Xm1) (Xm1 - Xm) μm1 =
      -τ * cellConstInner Xm (discreteDeriv Xm μm1) (discreteDeriv Xm μm1) := by
    calc cellNormalNodalInner Xm (midpointNormal Xm Xm1) (Xm1 - Xm) μm1
        = τ * (τ⁻¹ * cellNormalNodalInner Xm (midpointNormal Xm Xm1) (Xm1 - Xm) μm1) := by
          rw [← mul_assoc, mul_inv_cancel₀ hτ, one_mul]
      _ = τ * (-cellConstInner Xm (discreteDeriv Xm μm1) (discreteDeriv Xm μm1)) := by
          congr 1; linarith
      _ = -τ * cellConstInner Xm (discreteDeriv Xm μm1) (discreteDeriv Xm μm1) := by ring
  exact hb.symm.trans hmul

/-- Single-step unconditional energy dissipation law: for `0 < τ` and `minStabilizingFun γ ≤ k`
under `3 γ(θ) - γ(θ - π) ≥ 0`, `W_c^{m+1} - W_c^m ≤ -τ (∂_s μ^{m+1}, ∂_s μ^{m+1})^h_{Γ^m}`. -/
theorem discreteEnergy_sub_le_neg_tau_mul {N : ℕ} {γ k : ℝ → ℝ} {τ : ℝ}
    {Xm Xm1 : PeriodicFemVec N} {μm1 : PeriodicFem N} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ θ : ℝ, 0 < γ θ)
    (hstab : ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi))
    (hk : ∀ θ : ℝ, minStabilizingFun γ θ ≤ k θ) (hτ : 0 < τ) (hXm : IsNondegPolygon Xm)
    (hstep : IsSPPFEMStep γ k τ Xm Xm1 μm1) :
    discreteEnergy γ Xm1 - discreteEnergy γ Xm ≤
      -τ * cellConstInner Xm (discreteDeriv Xm μm1) (discreteDeriv Xm μm1) :=
  (discreteEnergy_sub_le_cellConstInnerVec hγ hper hpos hstab hk hXm Xm1).trans_eq
    (cellConstInnerVec_surfaceEnergyLin_eq_neg_tau_mul hτ.ne' hstep)

/-- Single-step unconditional energy stability `discreteEnergy γ Xm1 ≤ discreteEnergy γ Xm` for
`0 < τ` when `minStabilizingFun γ ≤ k`. -/
theorem discreteEnergy_le_of_isSPPFEMStep {N : ℕ} {γ k : ℝ → ℝ} {τ : ℝ}
    {Xm Xm1 : PeriodicFemVec N} {μm1 : PeriodicFem N} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ θ : ℝ, 0 < γ θ)
    (hstab : ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi))
    (hk : ∀ θ : ℝ, minStabilizingFun γ θ ≤ k θ) (hτ : 0 < τ) (hXm : IsNondegPolygon Xm)
    (hstep : IsSPPFEMStep γ k τ Xm Xm1 μm1) :
    discreteEnergy γ Xm1 ≤ discreteEnergy γ Xm := by
  have hdiss := discreteEnergy_sub_le_neg_tau_mul hγ hper hpos hstab hk hτ hXm hstep
  have hnn := mul_nonneg hτ.le (cellConstInner_self_nonneg Xm (discreteDeriv Xm μm1))
  linarith

/-- Monotonicity (`Antitone`) of the discrete free energy along any non-degenerate SP-PFEM
trajectory under `3 γ(θ) - γ(θ - π) ≥ 0` and `minStabilizingFun γ ≤ k`. -/
theorem antitone_discreteEnergy_of_isSPPFEMTrajectory {N : ℕ} {γ k : ℝ → ℝ} {τ : ℝ}
    {X : ℕ → PeriodicFemVec N} {μ : ℕ → PeriodicFem N} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ θ : ℝ, 0 < γ θ)
    (hstab : ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi))
    (hk : ∀ θ : ℝ, minStabilizingFun γ θ ≤ k θ) (hτ : 0 < τ)
    (hnondeg : ∀ m : ℕ, IsNondegPolygon (X m)) (htraj : IsSPPFEMTrajectory γ k τ X μ) :
    Antitone (fun m : ℕ ↦ discreteEnergy γ (X m)) :=
  antitone_nat_of_succ_le fun m ↦ discreteEnergy_le_of_isSPPFEMStep hγ hper hpos hstab hk hτ
    (hnondeg m) (isSPPFEMTrajectory_iff.mp htraj m)

/-- Full structure-preserving property of SP-PFEM trajectories with explicit threshold
`minStabilizingFun γ ≤ k`: for any positive `2π`-periodic `C²` surface energy density `γ`
satisfying `3 γ(θ) - γ(θ - π) ≥ 0` and any `0 < τ`, every non-degenerate SP-PFEM trajectory
conserves `discreteArea` and dissipates `discreteEnergy` monotonically. -/
theorem sppfem_area_conservation_and_energy_stability {N : ℕ} {γ k : ℝ → ℝ} {τ : ℝ}
    {X : ℕ → PeriodicFemVec N} {μ : ℕ → PeriodicFem N} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ θ : ℝ, 0 < γ θ)
    (hstab : ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi))
    (hk : ∀ θ : ℝ, minStabilizingFun γ θ ≤ k θ) (hτ : 0 < τ)
    (hnondeg : ∀ m : ℕ, IsNondegPolygon (X m)) (htraj : IsSPPFEMTrajectory γ k τ X μ) :
    (∀ m : ℕ, discreteArea (X m) = discreteArea (X 0) ∧
        discreteEnergy γ (X (m + 1)) ≤ discreteEnergy γ (X m) ∧
        discreteEnergy γ (X m) ≤ discreteEnergy γ (X 0)) ∧
      Antitone (fun m : ℕ ↦ discreteEnergy γ (X m)) := by
  have hant := antitone_discreteEnergy_of_isSPPFEMTrajectory hγ hper hpos hstab hk hτ hnondeg htraj
  exact ⟨fun m ↦ ⟨discreteArea_eq_initial_of_isSPPFEMTrajectory hτ.ne' hnondeg htraj m,
    hant (Nat.le_succ m), hant (Nat.zero_le m)⟩, hant⟩

/-- Existential threshold formulation of the SP-PFEM structure-preserving theorem: for any positive
`2π`-periodic `C²` surface energy density `γ` satisfying `3 γ(θ) - γ(θ - π) ≥ 0`, there exists a
`2π`-periodic, nonnegative, globally bounded-above threshold `k₀` such that for every `k ≥ k₀` and
`0 < τ`, all non-degenerate SP-PFEM trajectories conserve area and dissipate energy. -/
theorem exists_stabilizing_sppfem_structure_preserving {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ θ : ℝ, 0 < γ θ)
    (hstab : ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi)) :
    ∃ k₀ : ℝ → ℝ, Function.Periodic k₀ (2 * Real.pi) ∧ (∀ θ : ℝ, 0 ≤ k₀ θ) ∧
      BddAbove (Set.range k₀) ∧
      ∀ k : ℝ → ℝ, (∀ θ : ℝ, k₀ θ ≤ k θ) →
        ∀ {N : ℕ} {τ : ℝ} {X : ℕ → PeriodicFemVec N} {μ : ℕ → PeriodicFem N},
          0 < τ → (∀ m : ℕ, IsNondegPolygon (X m)) → IsSPPFEMTrajectory γ k τ X μ →
          (∀ m : ℕ, discreteArea (X m) = discreteArea (X 0) ∧
              discreteEnergy γ (X (m + 1)) ≤ discreteEnergy γ (X m) ∧
              discreteEnergy γ (X m) ≤ discreteEnergy γ (X 0)) ∧
            Antitone (fun m : ℕ ↦ discreteEnergy γ (X m)) :=
  ⟨minStabilizingFun γ, periodic_minStabilizingFun hper,
    minStabilizingFun_nonneg hγ hper hpos hstab,
    bddAbove_range_minStabilizingFun hγ hper hpos hstab,
    fun _ hk _ _ _ _ hτ hnondeg htraj ↦
      sppfem_area_conservation_and_energy_stability hγ hper hpos hstab hk hτ hnondeg htraj⟩


end Papers.arxiv_2501_16660
