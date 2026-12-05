module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Orthogonal Group Brockett Optimization and Data-Driven Control Behavior Submanifold

Mathematical properties of the two Riemannian optimization application formulations in
`arXiv:2509.23357v2` inside `namespace Papers.«arxiv-2509.23357»`:
1. **Orthogonal group $\mathrm{O}(n)$ and Brockett's cost**: quadratic/transpose identities,
   Frobenius isometric equivalence `euclidToMat`, real-analytic ($C^\omega$, hence $C^\infty$)
   smoothness, Fréchet derivative and Euclidean gradient ($2 A X Q$ for symmetric $A, Q$), global
   gradient Lipschitz continuity, and nonemptiness, closedness, and compactness of
   `orthogonalGroupEuclid n`.
2. **Data-driven control behavior submanifold $\mathcal{M}_{\mathrm{IO}}$ and tracking cost**:
   rollout output map `ioOutputMap`, rollout uniqueness, graph characterization, closedness, $C^r$
   smoothness, $(N_{\mathrm{h}} n_u)$-dimensional $C^r$ embedded submanifold theorem via
   `ioAmbientEquiv`, unboundedness/non-compactness for $N_{\mathrm{h}}, n_u \ge 1$ (with
   zero-dimension compactness sharpness), and `PosSemidef`/`PosDef`, $C^\omega$ smoothness,
   gradient, and Lipschitz properties of `trackingObjective` / `trackingObjectiveEuclid`.

## Main declarations

- `brockettCost_zero`, `brockettCost_one`, `brockettCost_smul`, `brockettCost_transpose`,
  `brockettCost_transpose_weights`, `euclidToMat`, `brockettCostEuclid`,
  `contDiff_brockettCostEuclid`, `hasGradientAt_brockettCostEuclid`,
  `hasFDerivAt_brockettCostEuclid`, `gradient_brockettCostEuclid`,
  `euclidToMat_gradient_brockettCostEuclid_of_isSymm`, `lipschitzWith_gradient_brockettCostEuclid`,
  `orthogonalGroupEuclid`, `orthogonalGroupEuclid_nonempty`, `isClosed_orthogonalGroupEuclid`,
  `isCompact_orthogonalGroupEuclid`.
- `ioAmbientEquiv`, `ioOutputMap`, `eq_stateRollout_of_init_step`,
  `mem_ioBehaviorSet_iff_eq_ioOutputMap`, `contDiff_stateRollout`, `contDiff_ioOutputMap`,
  `isClosed_ioBehaviorSet`, `isEmbeddedSubmanifold_ioBehaviorSet`,
  `not_isBounded_preimage_ioBehaviorSet`, `not_isCompact_preimage_ioBehaviorSet`,
  `not_isCompact_ioBehaviorSet`, `isCompact_ioBehaviorSet_of_eq_zero`,
  `trackingObjective_eq_add_sum`, `trackingObjective_nonneg`, `trackingObjective_eq_zero_iff`,
  `trackingObjectiveEuclid`, `contDiff_trackingObjectiveEuclid`, `contDiff_trackingObjective`,
  `hasGradientAt_trackingObjectiveEuclid`, `gradient_trackingObjectiveEuclid`,
  `gradient_trackingObjectiveEuclid_of_isSymm`, `lipschitzWith_gradient_trackingObjectiveEuclid`.

## Source correspondence

- Section 6.1 (lines 646–658 of `iclr2026_conference_camera.tex` in `arXiv:2509.23357v2`).
- Section 6.2 (`sec:dataDriven`, eqs. `eq:systemDynamics`, `eq:referenceTrackingObjective`,
  `eq:trackingObjective`, lines 667–718 of `iclr2026_conference_camera.tex` in
  `arXiv:2509.23357v2`).
-/

public section

namespace Papers.arxiv_2509_23357

open Filter Function Manifold Metric Real Set
open scoped ContDiff ENNReal Gradient Manifold Matrix Matrix.Norms.Frobenius NNReal
open scoped RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Orthogonal Group Optimization and Brockett's Cost Function -/

section Brockett
variable {n : ℕ}

/-- Brockett's cost vanishes at the zero matrix. -/
@[simp] theorem brockettCost_zero (A Q : Matrix (Fin n) (Fin n) ℝ) : brockettCost A Q 0 = 0 := by
  simp [brockettCost_def]

/-- At the identity matrix, Brockett's cost reduces to $\mathrm{tr}(A Q)$. -/
@[simp] theorem brockettCost_one (A Q : Matrix (Fin n) (Fin n) ℝ) :
    brockettCost A Q 1 = (A * Q).trace := by simp [brockettCost_def]

/-- Brockett's cost scales quadratically under scalar multiplication. -/
theorem brockettCost_smul (A Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    brockettCost A Q (c • X) = c ^ 2 * brockettCost A Q X := by
  simp [brockettCost_def, sq, mul_assoc, smul_smul]

/-- Transposing the matrix argument swaps $A$ and $Q$:
$\mathrm{tr}(A X^\top Q X) = \mathrm{tr}(Q X A X^\top)$. -/
theorem brockettCost_transpose (A Q X : Matrix (Fin n) (Fin n) ℝ) :
    brockettCost A Q Xᵀ = brockettCost Q A X := by
  rw [brockettCost_def, brockettCost_def, Matrix.transpose_transpose]
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (A * Xᵀ) (Q * X)

/-- Transposing both weight matrices leaves Brockett's cost invariant:
$\mathrm{tr}(A^\top X Q^\top X^\top) = \mathrm{tr}(A X Q X^\top)$. -/
theorem brockettCost_transpose_weights (A Q X : Matrix (Fin n) (Fin n) ℝ) :
    brockettCost Aᵀ Qᵀ X = brockettCost A Q X := by
  rw [brockettCost_def, brockettCost_def, ← Matrix.trace_transpose (Aᵀ * X * Qᵀ * Xᵀ)]
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
    Matrix.trace_mul_comm (X * Q * Xᵀ) A

/-- Linear isometric equivalence between `EuclideanSpace ℝ (Fin n × Fin n)` and
`Matrix (Fin n) (Fin n) ℝ` equipped with the Frobenius inner product. -/
def euclidToMat : EuclideanSpace ℝ (Fin n × Fin n) ≃ₗᵢ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun x := Matrix.of fun i j ↦ x.ofLp (i, j)
  invFun M := WithLp.toLp 2 fun p ↦ M p.1 p.2
  left_inv x := by ext p; rfl
  right_inv M := by ext i j; rfl
  map_add' x y := by ext i j; rfl
  map_smul' c x := by ext i j; rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply, Fintype.sum_prod_type]; rfl

/-- Entrywise evaluation of `euclidToMat`. -/
@[simp] theorem euclidToMat_apply (x : EuclideanSpace ℝ (Fin n × Fin n)) (i j : Fin n) :
    euclidToMat x i j = x.ofLp (i, j) := by rfl

/-- Coordinatewise evaluation of `euclidToMat.symm`. -/
@[simp] theorem ofLp_euclidToMat_symm_apply (M : Matrix (Fin n) (Fin n) ℝ) (p : Fin n × Fin n) :
    (euclidToMat.symm M).ofLp p = M p.1 p.2 := by rfl

/-- `euclidToMat` intertwines the Euclidean inner product with $\mathrm{tr}(X^\top Y)$. -/
theorem inner_euclidToMat (x y : EuclideanSpace ℝ (Fin n × Fin n)) :
    ⟪x, y⟫ = ((euclidToMat x)ᵀ * euclidToMat y).trace := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    PiLp.inner_apply, Fintype.sum_prod_type]; simp [mul_comm]

/-- Brockett's cost $x \mapsto \mathrm{tr}(A X Q X^\top)$ on `EuclideanSpace ℝ (Fin n × Fin n)`. -/
def brockettCostEuclid (A Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) : ℝ := brockettCost A Q (euclidToMat x)

/-- Definitional unfolding of `brockettCostEuclid`. -/
theorem brockettCostEuclid_def (A Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    brockettCostEuclid A Q x = brockettCost A Q (euclidToMat x) := by rfl

/-- Evaluation of `brockettCostEuclid` on `euclidToMat.symm M`. -/
@[simp] theorem brockettCostEuclid_symm (A Q M : Matrix (Fin n) (Fin n) ℝ) :
    brockettCostEuclid A Q (euclidToMat.symm M) = brockettCost A Q M := by
  simp [brockettCostEuclid_def]

private def brockettBilinCLM (A Q : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun x := euclidToMat.symm (A * euclidToMat x * Q)
      map_add' x y := by simp [mul_add, add_mul]
      map_smul' c x := by simp }

private lemma brockettCostEuclid_eq_inner (A Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    brockettCostEuclid A Q x = ⟪x, brockettBilinCLM A Q x⟫ := by
  rw [brockettCostEuclid_def, brockettCost_def, inner_euclidToMat]
  simp only [brockettBilinCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, LinearIsometryEquiv.apply_symm_apply]
  exact Matrix.trace_mul_comm (A * euclidToMat x * Q) (euclidToMat x)ᵀ

private lemma inner_brockettBilinCLM_right (A Q : Matrix (Fin n) (Fin n) ℝ)
    (x h : EuclideanSpace ℝ (Fin n × Fin n)) :
    ⟪x, brockettBilinCLM A Q h⟫ = ⟪euclidToMat.symm (Aᵀ * euclidToMat x * Qᵀ), h⟫ := by
  rw [inner_euclidToMat, inner_euclidToMat]
  simp only [brockettBilinCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, LinearIsometryEquiv.apply_symm_apply, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  calc ((euclidToMat x)ᵀ * (A * euclidToMat h * Q)).trace
      = (((euclidToMat x)ᵀ * A * euclidToMat h) * Q).trace := by simp [Matrix.mul_assoc]
    _ = (Q * ((euclidToMat x)ᵀ * A * euclidToMat h)).trace := Matrix.trace_mul_comm _ Q
    _ = (Q * ((euclidToMat x)ᵀ * A) * euclidToMat h).trace := by simp [Matrix.mul_assoc]

/-- `brockettCostEuclid A Q` is real-analytic ($C^\omega$, hence $C^\infty$ smooth). -/
theorem contDiff_brockettCostEuclid (A Q : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ⊤ (brockettCostEuclid A Q) := by
  rw [funext (brockettCostEuclid_eq_inner A Q)]
  exact (isBoundedBilinearMap_inner (𝕜 := ℝ)).contDiff.comp
    (contDiff_id.prodMk (brockettBilinCLM A Q).contDiff)

/-- Exact Euclidean gradient of `brockettCostEuclid A Q` at $x$:
$\nabla f(x) = \mathrm{euclidToMat}^{-1}(A X Q + A^\top X Q^\top)$ with
$X = \mathrm{euclidToMat}(x)$. -/
theorem hasGradientAt_brockettCostEuclid (A Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    HasGradientAt (brockettCostEuclid A Q)
      (euclidToMat.symm (A * euclidToMat x * Q + Aᵀ * euclidToMat x * Qᵀ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, funext (brockettCostEuclid_eq_inner A Q)]
  refine (HasFDerivAt.inner ℝ (hasFDerivAt_id x)
    (brockettBilinCLM A Q).hasFDerivAt).congr_fderiv ?_
  ext h; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, map_add]
  rw [real_inner_comm (brockettBilinCLM A Q x) h, inner_brockettBilinCLM_right]
  simp [brockettBilinCLM, add_comm]

/-- Exact Fréchet derivative of `brockettCostEuclid A Q` at $x$. -/
theorem hasFDerivAt_brockettCostEuclid (A Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    HasFDerivAt (brockettCostEuclid A Q)
      (innerSL ℝ (euclidToMat.symm (A * euclidToMat x * Q + Aᵀ * euclidToMat x * Qᵀ))) x :=
  hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_brockettCostEuclid A Q x)

/-- Formula for `∇ (brockettCostEuclid A Q) x` on `EuclideanSpace ℝ (Fin n × Fin n)`. -/
theorem gradient_brockettCostEuclid (A Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    ∇ (brockettCostEuclid A Q) x =
      euclidToMat.symm (A * euclidToMat x * Q + Aᵀ * euclidToMat x * Qᵀ) :=
  (hasGradientAt_brockettCostEuclid A Q x).gradient

/-- For symmetric $A^\top = A$ and $Q^\top = Q$, `euclidToMat (∇ (brockettCostEuclid A Q) x)`
equals $2 A X Q$. -/
theorem euclidToMat_gradient_brockettCostEuclid_of_isSymm {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hQ : Q.IsSymm) (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    euclidToMat (∇ (brockettCostEuclid A Q) x) = (2 : ℝ) • (A * euclidToMat x * Q) := by
  rw [gradient_brockettCostEuclid, LinearIsometryEquiv.apply_symm_apply, hA.eq, hQ.eq, two_smul]

private lemma frobenius_norm_transpose (M : Matrix (Fin n) (Fin n) ℝ) : ‖Mᵀ‖ = ‖M‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
    simpa only [Matrix.transpose_apply] using Finset.sum_comm

/-- Global Lipschitz continuity of `∇ (brockettCostEuclid A Q)` with constant
$2 \|A\|_{\mathrm{F}} \|Q\|_{\mathrm{F}}$. -/
theorem lipschitzWith_gradient_brockettCostEuclid (A Q : Matrix (Fin n) (Fin n) ℝ) :
    LipschitzWith (2 * ‖A‖₊ * ‖Q‖₊) (∇ (brockettCostEuclid A Q)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, gradient_brockettCostEuclid, gradient_brockettCostEuclid,
    ← map_sub, LinearIsometryEquiv.norm_map]
  set D : Matrix (Fin n) (Fin n) ℝ := euclidToMat x - euclidToMat y
  have hD : ‖D‖ = ‖x - y‖ := by simp [D, ← map_sub]
  have hsub : (A * euclidToMat x * Q + Aᵀ * euclidToMat x * Qᵀ) -
      (A * euclidToMat y * Q + Aᵀ * euclidToMat y * Qᵀ) = A * D * Q + Aᵀ * D * Qᵀ := by
    simp only [D, mul_sub, sub_mul]; abel
  have hmul (B C : Matrix (Fin n) (Fin n) ℝ) : ‖B * D * C‖ ≤ ‖B‖ * ‖C‖ * ‖x - y‖ :=
    (norm_mul_le _ _).trans <| (mul_le_mul_of_nonneg_right (norm_mul_le B D)
      (norm_nonneg C)).trans_eq (by rw [hD]; ring)
  rw [hsub]
  calc ‖A * D * Q + Aᵀ * D * Qᵀ‖ ≤ ‖A * D * Q‖ + ‖Aᵀ * D * Qᵀ‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖Q‖ * ‖x - y‖ + ‖Aᵀ‖ * ‖Qᵀ‖ * ‖x - y‖ := add_le_add (hmul A Q) (hmul Aᵀ Qᵀ)
    _ = ↑(2 * ‖A‖₊ * ‖Q‖₊) * ‖x - y‖ := by
      rw [frobenius_norm_transpose, frobenius_norm_transpose]; push_cast; ring

/-- Orthogonal group $\mathrm{O}(n)$ embedded in `EuclideanSpace ℝ (Fin n × Fin n)`. -/
def orthogonalGroupEuclid (n : ℕ) : Set (EuclideanSpace ℝ (Fin n × Fin n)) :=
  {x | euclidToMat x ∈ Matrix.orthogonalGroup (Fin n) ℝ}

/-- Definitional unfolding of `orthogonalGroupEuclid`. -/
theorem orthogonalGroupEuclid_def (n : ℕ) :
    orthogonalGroupEuclid n = {x | euclidToMat x ∈ Matrix.orthogonalGroup (Fin n) ℝ} := by rfl

/-- Membership characterization for `orthogonalGroupEuclid`. -/
@[simp] theorem mem_orthogonalGroupEuclid_iff {x : EuclideanSpace ℝ (Fin n × Fin n)} :
    x ∈ orthogonalGroupEuclid n ↔ euclidToMat x ∈ Matrix.orthogonalGroup (Fin n) ℝ := Iff.rfl

/-- `orthogonalGroupEuclid n` is nonempty for every $n \in \mathbb{N}$ (witnessed by `1`). -/
theorem orthogonalGroupEuclid_nonempty (n : ℕ) : (orthogonalGroupEuclid n).Nonempty :=
  ⟨euclidToMat.symm (1 : Matrix (Fin n) (Fin n) ℝ), by simp [one_mem]⟩

/-- `orthogonalGroupEuclid n` is closed in `EuclideanSpace ℝ (Fin n × Fin n)`. -/
theorem isClosed_orthogonalGroupEuclid (n : ℕ) : IsClosed (orthogonalGroupEuclid n) :=
  isClosed_unitary.preimage euclidToMat.continuous

/-- `orthogonalGroupEuclid n` is compact in `EuclideanSpace ℝ (Fin n × Fin n)`. -/
theorem isCompact_orthogonalGroupEuclid (n : ℕ) : IsCompact (orthogonalGroupEuclid n) := by
  have heq : orthogonalGroupEuclid n =
      euclidToMat.symm '' (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
    Set.ext fun x ↦ ⟨fun hx ↦ ⟨euclidToMat x, hx, euclidToMat.symm_apply_apply x⟩,
      by rintro ⟨M, hM, rfl⟩; simpa using hM⟩
  exact heq ▸ TauCeti.Matrix.isCompact_unitaryGroup.image euclidToMat.symm.continuous

end Brockett

/-! ### 2. System Behavior Submanifold $\mathcal{M}_{\mathrm{IO}}$ for Data-Driven Control -/

/-- Canonical continuous linear equivalence between the flat finite-horizon Euclidean space and
`(Fin N_h → EuclideanSpace ℝ (Fin n_u)) × (Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y))`. -/
def ioAmbientEquiv {n_u n_y N_h : ℕ} :
    EuclideanSpace ℝ ((Fin N_h × Fin n_u) ⊕ (Fin (N_h + 1) × Fin n_y)) ≃L[ℝ]
      (Fin N_h → EuclideanSpace ℝ (Fin n_u)) × (Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun z := (fun k ↦ WithLp.toLp 2 fun i ↦ z.ofLp (Sum.inl (k, i)),
                  fun j ↦ WithLp.toLp 2 fun i ↦ z.ofLp (Sum.inr (j, i)))
      invFun uy := WithLp.toLp 2
        (Sum.elim (fun p ↦ (uy.1 p.1).ofLp p.2) (fun q ↦ (uy.2 q.1).ofLp q.2))
      left_inv z := by ext s; rcases s with ⟨k, i⟩ | ⟨j, i⟩ <;> rfl
      right_inv uy := by rcases uy with ⟨u, y⟩; ext <;> rfl
      map_add' z w := by ext <;> rfl
      map_smul' c z := by ext <;> rfl }

/-- Input-component coordinate evaluation of `ioAmbientEquiv`. -/
@[simp] theorem ofLp_ioAmbientEquiv_fst {n_u n_y N_h : ℕ}
    (z : EuclideanSpace ℝ ((Fin N_h × Fin n_u) ⊕ (Fin (N_h + 1) × Fin n_y)))
    (k : Fin N_h) (i : Fin n_u) : ((ioAmbientEquiv z).1 k).ofLp i = z.ofLp (Sum.inl (k, i)) := by
  rfl

/-- Output-component coordinate evaluation of `ioAmbientEquiv`. -/
@[simp] theorem ofLp_ioAmbientEquiv_snd {n_u n_y N_h : ℕ}
    (z : EuclideanSpace ℝ ((Fin N_h × Fin n_u) ⊕ (Fin (N_h + 1) × Fin n_y)))
    (j : Fin (N_h + 1)) (i : Fin n_y) :
    ((ioAmbientEquiv z).2 j).ofLp i = z.ofLp (Sum.inr (j, i)) := by rfl

/-- Left-summand coordinate evaluation of `ioAmbientEquiv.symm`. -/
@[simp] theorem ofLp_ioAmbientEquiv_symm_inl {n_u n_y N_h : ℕ}
    (uy : (Fin N_h → EuclideanSpace ℝ (Fin n_u)) × (Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y)))
    (p : Fin N_h × Fin n_u) : (ioAmbientEquiv.symm uy).ofLp (Sum.inl p) = (uy.1 p.1).ofLp p.2 := by
  rfl

/-- Right-summand coordinate evaluation of `ioAmbientEquiv.symm`. -/
@[simp] theorem ofLp_ioAmbientEquiv_symm_inr {n_u n_y N_h : ℕ}
    (uy : (Fin N_h → EuclideanSpace ℝ (Fin n_u)) × (Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y)))
    (q : Fin (N_h + 1) × Fin n_y) :
    (ioAmbientEquiv.symm uy).ofLp (Sum.inr q) = (uy.2 q.1).ofLp q.2 := by rfl

/-- Euclidean inner product decomposition across input and output trajectories. -/
theorem inner_ioAmbientEquiv {n_u n_y N_h : ℕ}
    (z w : EuclideanSpace ℝ ((Fin N_h × Fin n_u) ⊕ (Fin (N_h + 1) × Fin n_y))) :
    ⟪z, w⟫ = (∑ k : Fin N_h, ⟪(ioAmbientEquiv z).1 k, (ioAmbientEquiv w).1 k⟫) +
      ∑ j : Fin (N_h + 1), ⟪(ioAmbientEquiv z).2 j, (ioAmbientEquiv w).2 j⟫ := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun k _ ↦
      (PiLp.inner_apply ((ioAmbientEquiv z).1 k) ((ioAmbientEquiv w).1 k)).symm)
    (Finset.sum_congr rfl fun j _ ↦
      (PiLp.inner_apply ((ioAmbientEquiv z).2 j) ((ioAmbientEquiv w).2 j)).symm)

section BehaviorManifold
variable {n_x n_u n_y N_h : ℕ}
  (sysF : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
  (sysG : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
  (sysGTerm : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))

/-- Deterministic finite-horizon output rollout map $\Phi(\mathbf{u})$ generated from $x_0 = 0$,
$x_{k+1} = \mathbf{f}(x_k, u_k)$, $y_k = \mathbf{g}(x_k, u_k)$, and
$y_{N_{\mathrm{h}}} = \mathbf{g}_{\mathrm{term}}(x_{N_{\mathrm{h}}})$. -/
def ioOutputMap (u : Fin N_h → EuclideanSpace ℝ (Fin n_u)) :
    Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y) :=
  Fin.lastCases (sysGTerm (stateRollout sysF u (Fin.last N_h)))
    (fun k ↦ sysG (stateRollout sysF u k.castSucc, u k))

/-- Definitional unfolding of `ioOutputMap`. -/
theorem ioOutputMap_def (u : Fin N_h → EuclideanSpace ℝ (Fin n_u)) :
    ioOutputMap sysF sysG sysGTerm u = Fin.lastCases (sysGTerm (stateRollout sysF u (Fin.last N_h)))
      (fun k ↦ sysG (stateRollout sysF u k.castSucc, u k)) := by rfl

/-- Stage-output evaluation of `ioOutputMap` at `k.castSucc`. -/
@[simp] theorem ioOutputMap_castSucc (u : Fin N_h → EuclideanSpace ℝ (Fin n_u)) (k : Fin N_h) :
    ioOutputMap sysF sysG sysGTerm u k.castSucc = sysG (stateRollout sysF u k.castSucc, u k) := by
  simp [ioOutputMap_def]

/-- Terminal-output evaluation of `ioOutputMap` at `Fin.last N_h`. -/
@[simp] theorem ioOutputMap_last (u : Fin N_h → EuclideanSpace ℝ (Fin n_u)) :
    ioOutputMap sysF sysG sysGTerm u (Fin.last N_h) =
      sysGTerm (stateRollout sysF u (Fin.last N_h)) := by simp [ioOutputMap_def]

/-- Uniqueness of the state trajectory satisfying $x_0 = 0$ and $x_{k+1} = \mathbf{f}(x_k, u_k)$. -/
theorem eq_stateRollout_of_init_step (u : Fin N_h → EuclideanSpace ℝ (Fin n_u))
    {x : Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_x)} (hx0 : x 0 = 0)
    (hxstep : ∀ k : Fin N_h, x k.succ = sysF (x k.castSucc, u k)) : x = stateRollout sysF u := by
  funext j; induction j using Fin.induction with
  | zero => simp [hx0]
  | succ k ih => simp [hxstep k, ih]

/-- Graph characterization: $(\mathbf{u}, \mathbf{y}) \in \mathcal{M}_{\mathrm{IO}}$ iff
$\mathbf{y} = \mathrm{ioOutputMap}\, \mathbf{f}\, \mathbf{g}\, \mathbf{g}_{\mathrm{term}}\,
\mathbf{u}$. -/
theorem mem_ioBehaviorSet_iff_eq_ioOutputMap
    (uy : (Fin N_h → EuclideanSpace ℝ (Fin n_u)) × (Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y))) :
    uy ∈ ioBehaviorSet sysF sysG sysGTerm ↔ uy.2 = ioOutputMap sysF sysG sysGTerm uy.1 := by
  rw [mem_ioBehaviorSet_iff]
  refine ⟨fun ⟨x, hx0, hstep, hlast⟩ ↦ ?_, fun hy ↦ ⟨stateRollout sysF uy.1,
    stateRollout_zero sysF uy.1, fun k ↦ ⟨stateRollout_succ sysF uy.1 k, by simp [hy]⟩,
    by simp [hy]⟩⟩
  obtain rfl := eq_stateRollout_of_init_step sysF uy.1 hx0 fun k ↦ (hstep k).1
  exact funext fun j ↦ Fin.lastCases (by simpa using hlast) (fun k ↦ by simpa using (hstep k).2) j

/-- $C^r$ smoothness of `u ↦ stateRollout sysF u j` for $C^r$ state dynamics `sysF`. -/
theorem contDiff_stateRollout {r : ℕ∞ω} {sysF : EuclideanSpace ℝ (Fin n_x) ×
    EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)} (hF : ContDiff ℝ r sysF)
    (j : Fin (N_h + 1)) :
    ContDiff ℝ r (fun u : Fin N_h → EuclideanSpace ℝ (Fin n_u) ↦ stateRollout sysF u j) := by
  induction j using Fin.induction with
  | zero => rw [funext fun u ↦ stateRollout_zero sysF u]; exact contDiff_const
  | succ k ih =>
    rw [funext fun u ↦ stateRollout_succ sysF u k]; exact hF.comp (ih.prodMk (contDiff_apply ℝ _ k))

/-- $C^r$ smoothness of `ioOutputMap` when `sysF`, `sysG`, and `sysGTerm` are $C^r$. -/
theorem contDiff_ioOutputMap {r : ℕ∞ω} {sysF : EuclideanSpace ℝ (Fin n_x) ×
    EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)} {sysG : EuclideanSpace ℝ (Fin n_x) ×
    EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y)}
    {sysGTerm : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)}
    (hF : ContDiff ℝ r sysF) (hG : ContDiff ℝ r sysG) (hGTerm : ContDiff ℝ r sysGTerm) :
    ContDiff ℝ r (ioOutputMap (N_h := N_h) sysF sysG sysGTerm) := by
  refine contDiff_pi.mpr fun j ↦ Fin.lastCases ?_ ?_ j
  · rw [funext fun u ↦ ioOutputMap_last sysF sysG sysGTerm u]
    exact hGTerm.comp (contDiff_stateRollout hF (Fin.last N_h))
  · intro k; rw [funext fun u ↦ ioOutputMap_castSucc sysF sysG sysGTerm u k]
    exact hG.comp ((contDiff_stateRollout hF k.castSucc).prodMk (contDiff_apply ℝ _ k))

/-- Closedness of `ioBehaviorSet sysF sysG sysGTerm` under continuous dynamics. -/
theorem isClosed_ioBehaviorSet {sysF : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) →
    EuclideanSpace ℝ (Fin n_x)} {sysG : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) →
    EuclideanSpace ℝ (Fin n_y)} {sysGTerm : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)}
    (hF : Continuous sysF) (hG : Continuous sysG) (hGTerm : Continuous sysGTerm) :
    IsClosed (ioBehaviorSet (N_h := N_h) sysF sysG sysGTerm) := by
  have heq : ioBehaviorSet (N_h := N_h) sysF sysG sysGTerm =
      {uy | uy.2 = ioOutputMap sysF sysG sysGTerm uy.1} :=
    Set.ext (mem_ioBehaviorSet_iff_eq_ioOutputMap sysF sysG sysGTerm)
  have hcont : Continuous (ioOutputMap (N_h := N_h) sysF sysG sysGTerm) :=
    contDiff_zero.mp (contDiff_ioOutputMap (contDiff_zero.mpr hF) (contDiff_zero.mpr hG)
      (contDiff_zero.mpr hGTerm))
  exact heq ▸ isClosed_eq continuous_snd (hcont.comp continuous_fst)

/-- Under $C^r$ smoothness of `sysF`, `sysG`, and `sysGTerm`,
`ioAmbientEquiv ⁻¹' (ioBehaviorSet sysF sysG sysGTerm)` is an embedded $C^r$ submanifold of
dimension $N_{\mathrm{h}} n_u$. -/
theorem isEmbeddedSubmanifold_ioBehaviorSet {r : ℕ∞ω}
    {sysF : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
    {sysG : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y)}
    {sysGTerm : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)}
    (hF : ContDiff ℝ r sysF) (hG : ContDiff ℝ r sysG) (hGTerm : ContDiff ℝ r sysGTerm) :
    Manifold.IsEmbeddedSubmanifold
      𝓘(ℝ, EuclideanSpace ℝ ((Fin N_h × Fin n_u) ⊕ (Fin (N_h + 1) × Fin n_y))) r (N_h * n_u)
      (ioAmbientEquiv (N_h := N_h) ⁻¹' ioBehaviorSet sysF sysG sysGTerm) := by
  let E := EuclideanSpace ℝ ((Fin N_h × Fin n_u) ⊕ (Fin (N_h + 1) × Fin n_y))
  let F := Fin N_h → EuclideanSpace ℝ (Fin n_u); let G := Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y)
  let Φ : F → G := ioOutputMap sysF sysG sysGTerm
  have hΦ : ContDiff ℝ r Φ := contDiff_ioOutputMap hF hG hGTerm
  have hd : Module.finrank ℝ F = N_h * n_u := (Module.finrank_pi_fintype ℝ).trans (by simp)
  have hdim : Module.finrank ℝ F + Module.finrank ℝ G = Module.finrank ℝ E :=
    Module.finrank_prod.symm.trans ioAmbientEquiv.toLinearEquiv.finrank_eq.symm
  let shear : (F × G) ≃ₜ (F × G) :=
    { toFun uy := (uy.1, uy.2 - Φ uy.1), invFun uw := (uw.1, uw.2 + Φ uw.1)
      left_inv uy := by simp, right_inv uw := by simp
      continuous_toFun :=
        continuous_fst.prodMk (continuous_snd.sub (hΦ.continuous.comp continuous_fst))
      continuous_invFun :=
        continuous_fst.prodMk (continuous_snd.add (hΦ.continuous.comp continuous_fst)) }
  let chart : OpenPartialHomeomorph E (F × G) :=
    (ioAmbientEquiv.toHomeomorph.trans shear).toOpenPartialHomeomorph
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts hd hdim
    fun z _ ↦ ⟨chart, trivial, TauCeti.isSliceChart_iff.mpr fun w _ ↦ ?_, ?_, ?_⟩
  · change ioAmbientEquiv w ∈ ioBehaviorSet sysF sysG sysGTerm ↔
      ((ioAmbientEquiv w).1, (ioAmbientEquiv w).2 - Φ (ioAmbientEquiv w).1) ∈
        Set.univ ×ˢ ({0} : Set G)
    simp [mem_ioBehaviorSet_iff_eq_ioOutputMap, sub_eq_zero, Φ]
  · exact ((contDiff_fst.prodMk (contDiff_snd.sub (hΦ.comp contDiff_fst))).comp
      ioAmbientEquiv.contDiff).contMDiff.contMDiffOn
  · exact (ioAmbientEquiv.symm.contDiff.comp
      (contDiff_fst.prodMk (contDiff_snd.add (hΦ.comp contDiff_fst)))).contMDiff.contMDiffOn

/-- Whenever $1 \le N_{\mathrm{h}}$ and $1 \le n_u$,
`ioAmbientEquiv ⁻¹' (ioBehaviorSet sysF sysG sysGTerm)` is unbounded. -/
theorem not_isBounded_preimage_ioBehaviorSet (hNh : 1 ≤ N_h) (hnu : 1 ≤ n_u) :
    ¬ Bornology.IsBounded
      (ioAmbientEquiv (N_h := N_h) ⁻¹' ioBehaviorSet sysF sysG sysGTerm) := by
  intro hbdd; obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let R : ℝ := max M 0 + 1; have hR : 0 < R := by positivity
  let u : Fin N_h → EuclideanSpace ℝ (Fin n_u) := fun _ ↦ EuclideanSpace.single ⟨0, hnu⟩ R
  let z := ioAmbientEquiv.symm (u, ioOutputMap sysF sysG sysGTerm u)
  have hz_le : ‖z‖ ≤ M := hM z (by simp [z, mem_ioBehaviorSet_iff_eq_ioOutputMap])
  have hcoord : R ≤ ‖z‖ := by
    simpa [z, u, Real.norm_of_nonneg hR.le] using
      PiLp.norm_apply_le z (Sum.inl (⟨0, hNh⟩, ⟨0, hnu⟩))
  linarith [le_max_left M 0]

/-- Whenever $1 \le N_{\mathrm{h}}$ and $1 \le n_u$,
`ioAmbientEquiv ⁻¹' (ioBehaviorSet sysF sysG sysGTerm)` is non-compact. -/
theorem not_isCompact_preimage_ioBehaviorSet (hNh : 1 ≤ N_h) (hnu : 1 ≤ n_u) :
    ¬ IsCompact (ioAmbientEquiv (N_h := N_h) ⁻¹' ioBehaviorSet sysF sysG sysGTerm) :=
  fun hcomp ↦ not_isBounded_preimage_ioBehaviorSet sysF sysG sysGTerm hNh hnu hcomp.isBounded

/-- Whenever $1 \le N_{\mathrm{h}}$ and $1 \le n_u$, `ioBehaviorSet sysF sysG sysGTerm` is
non-compact. -/
theorem not_isCompact_ioBehaviorSet (hNh : 1 ≤ N_h) (hnu : 1 ≤ n_u) :
    ¬ IsCompact (ioBehaviorSet (N_h := N_h) sysF sysG sysGTerm) := fun hcomp ↦
  not_isCompact_preimage_ioBehaviorSet sysF sysG sysGTerm hNh hnu <| by
    have heq : ioAmbientEquiv (N_h := N_h) ⁻¹' ioBehaviorSet sysF sysG sysGTerm =
        (ioAmbientEquiv (N_h := N_h)).symm '' ioBehaviorSet sysF sysG sysGTerm :=
      Set.ext fun z ↦ ⟨fun hz ↦ ⟨ioAmbientEquiv z, hz, ioAmbientEquiv.symm_apply_apply z⟩,
        by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
    exact heq ▸ hcomp.image ioAmbientEquiv.symm.continuous

/-- Sharpness of $1 \le N_{\mathrm{h}}$ and $1 \le n_u$: when $N_{\mathrm{h}} = 0$ or $n_u = 0$,
`ioBehaviorSet sysF sysG sysGTerm` reduces to a singleton and is compact. -/
theorem isCompact_ioBehaviorSet_of_eq_zero (hzero : N_h = 0 ∨ n_u = 0) :
    IsCompact (ioBehaviorSet (N_h := N_h) sysF sysG sysGTerm) := by
  have : Subsingleton (Fin N_h → EuclideanSpace ℝ (Fin n_u)) := by
    rcases hzero with rfl | rfl <;> infer_instance
  have hsing : ioBehaviorSet (N_h := N_h) sysF sysG sysGTerm =
      {(0, ioOutputMap sysF sysG sysGTerm 0)} := by
    ext ⟨u, y⟩; rw [mem_ioBehaviorSet_iff_eq_ioOutputMap, mem_singleton_iff, Prod.mk.injEq]
    obtain rfl : u = 0 := Subsingleton.elim u 0; simp
  exact hsing ▸ isCompact_singleton

end BehaviorManifold

/-! ### 3. Quadratic Reference-Tracking Objective -/

section Tracking
variable {n_u n_y N_h : ℕ}

private lemma inner_toEuclideanLin_eq_dotProduct {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : ⟪v, M.toEuclideanLin v⟫ = star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM, star_trivial]

/-- Decomposition of `trackingObjective` into sums of control penalties and tracking errors. -/
theorem trackingObjective_eq_add_sum (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (r : Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y))
    (u : Fin N_h → EuclideanSpace ℝ (Fin n_u)) (y : Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y)) :
    trackingObjective R Q r u y = (∑ k : Fin N_h, ⟪u k, R.toEuclideanLin (u k)⟫) +
      ∑ j : Fin (N_h + 1), ⟪y j - r j, Q.toEuclideanLin (y j - r j)⟫ := by
  rw [trackingObjective_def, Finset.sum_add_distrib, add_assoc,
    Fin.sum_univ_castSucc (f := fun j ↦ ⟪y j - r j, Q.toEuclideanLin (y j - r j)⟫)]

/-- Nonnegativity of `trackingObjective` for positive-semidefinite $R \succeq 0$, $Q \succeq 0$. -/
theorem trackingObjective_nonneg {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {Q : Matrix (Fin n_y) (Fin n_y) ℝ} (hR : R.PosSemidef) (hQ : Q.PosSemidef)
    (r : Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y))
    (u : Fin N_h → EuclideanSpace ℝ (Fin n_u)) (y : Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y)) :
    0 ≤ trackingObjective R Q r u y := by
  rw [trackingObjective_eq_add_sum]
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) (Finset.sum_nonneg fun j _ ↦ ?_)
  · rw [inner_toEuclideanLin_eq_dotProduct]; exact hR.dotProduct_mulVec_nonneg _
  · rw [inner_toEuclideanLin_eq_dotProduct]; exact hQ.dotProduct_mulVec_nonneg _

/-- For positive-definite $R \succ 0$ and $Q \succ 0$, `trackingObjective R Q r u y = 0` iff
`u = 0 ∧ y = r`. -/
theorem trackingObjective_eq_zero_iff {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {Q : Matrix (Fin n_y) (Fin n_y) ℝ} (hR : R.PosDef) (hQ : Q.PosDef)
    (r : Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y))
    (u : Fin N_h → EuclideanSpace ℝ (Fin n_u)) (y : Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y)) :
    trackingObjective R Q r u y = 0 ↔ u = 0 ∧ y = r := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hu, hy⟩ ↦ by subst hu; subst hy; simp [trackingObjective_eq_add_sum]⟩
  rw [trackingObjective_eq_add_sum] at h0
  have hu0 (k : Fin N_h) : 0 ≤ ⟪u k, R.toEuclideanLin (u k)⟫ := by
    rw [inner_toEuclideanLin_eq_dotProduct]; exact hR.posSemidef.dotProduct_mulVec_nonneg _
  have hy0 (j : Fin (N_h + 1)) : 0 ≤ ⟪y j - r j, Q.toEuclideanLin (y j - r j)⟫ := by
    rw [inner_toEuclideanLin_eq_dotProduct]; exact hQ.posSemidef.dotProduct_mulVec_nonneg _
  have hu_nn : 0 ≤ ∑ k : Fin N_h, ⟪u k, R.toEuclideanLin (u k)⟫ := Finset.sum_nonneg fun k _ ↦ hu0 k
  have hy_nn : 0 ≤ ∑ j : Fin (N_h + 1), ⟪y j - r j, Q.toEuclideanLin (y j - r j)⟫ :=
    Finset.sum_nonneg fun j _ ↦ hy0 j
  have hu_each := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hu0 k).mp (by linarith)
  have hy_each := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hy0 j).mp (by linarith)
  refine ⟨funext fun k ↦ by_contra fun hk ↦ ?_, funext fun j ↦ by_contra fun hj ↦ ?_⟩
  · have hpos := hR.dotProduct_mulVec_pos (x := (u k).ofLp) fun h ↦ hk (WithLp.ofLp_injective 2 h)
    linarith [hu_each k (Finset.mem_univ k), inner_toEuclideanLin_eq_dotProduct R (u k)]
  · have hpos := hQ.dotProduct_mulVec_pos (x := (y j - r j).ofLp)
      fun h ↦ sub_ne_zero.mpr hj (WithLp.ofLp_injective 2 h)
    linarith [hy_each j (Finset.mem_univ j), inner_toEuclideanLin_eq_dotProduct Q (y j - r j)]

variable (R : Matrix (Fin n_u) (Fin n_u) ℝ) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
  (r : Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y))

/-- Euclideanized tracking objective via `ioAmbientEquiv`. -/
def trackingObjectiveEuclid
    (z : EuclideanSpace ℝ ((Fin N_h × Fin n_u) ⊕ (Fin (N_h + 1) × Fin n_y))) : ℝ :=
  trackingObjective R Q r (ioAmbientEquiv z).1 (ioAmbientEquiv z).2

/-- Definitional unfolding of `trackingObjectiveEuclid`. -/
theorem trackingObjectiveEuclid_def
    (z : EuclideanSpace ℝ ((Fin N_h × Fin n_u) ⊕ (Fin (N_h + 1) × Fin n_y))) :
    trackingObjectiveEuclid R Q r z =
      trackingObjective R Q r (ioAmbientEquiv z).1 (ioAmbientEquiv z).2 := by rfl

private def trackingLinCLM :
    EuclideanSpace ℝ ((Fin N_h × Fin n_u) ⊕ (Fin (N_h + 1) × Fin n_y)) →L[ℝ]
      EuclideanSpace ℝ ((Fin N_h × Fin n_u) ⊕ (Fin (N_h + 1) × Fin n_y)) :=
  LinearMap.toContinuousLinearMap
    { toFun z := ioAmbientEquiv.symm (fun k ↦ R.toEuclideanLin ((ioAmbientEquiv z).1 k),
        fun j ↦ Q.toEuclideanLin ((ioAmbientEquiv z).2 j))
      map_add' z w := ioAmbientEquiv.injective (by ext <;> simp [map_add])
      map_smul' c z := ioAmbientEquiv.injective (by ext <;> simp [map_smul]) }

private lemma trackingObjectiveEuclid_eq_inner
    (z : EuclideanSpace ℝ ((Fin N_h × Fin n_u) ⊕ (Fin (N_h + 1) × Fin n_y))) :
    trackingObjectiveEuclid R Q r z =
      ⟪z - ioAmbientEquiv.symm (0, r), trackingLinCLM R Q (z - ioAmbientEquiv.symm (0, r))⟫ := by
  rw [trackingObjectiveEuclid_def, trackingObjective_eq_add_sum, inner_ioAmbientEquiv]
  simp [trackingLinCLM]

private lemma inner_trackingLinCLM_right
    (w h : EuclideanSpace ℝ ((Fin N_h × Fin n_u) ⊕ (Fin (N_h + 1) × Fin n_y))) :
    ⟪w, trackingLinCLM R Q h⟫ = ⟪trackingLinCLM Rᵀ Qᵀ w, h⟫ := by
  rw [inner_ioAmbientEquiv, inner_ioAmbientEquiv]
  simp only [trackingLinCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearEquiv.apply_symm_apply]
  have hadj {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (a b : EuclideanSpace ℝ (Fin m)) :
      ⟪a, M.toEuclideanLin b⟫ = ⟪Mᵀ.toEuclideanLin a, b⟫ := by
    rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
      ← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ hadj _ _ _)
    (Finset.sum_congr rfl fun _ _ ↦ hadj _ _ _)

/-- `trackingObjectiveEuclid R Q r` is real-analytic ($C^\omega$, hence $C^\infty$ smooth). -/
theorem contDiff_trackingObjectiveEuclid : ContDiff ℝ ⊤ (trackingObjectiveEuclid R Q r) := by
  rw [funext (trackingObjectiveEuclid_eq_inner R Q r)]
  set z₀ : EuclideanSpace ℝ ((Fin N_h × Fin n_u) ⊕ (Fin (N_h + 1) × Fin n_y)) :=
    ioAmbientEquiv.symm (0, r)
  have hsub : ContDiff ℝ ⊤ (fun z ↦ z - z₀) := contDiff_id.sub contDiff_const
  exact (isBoundedBilinearMap_inner (𝕜 := ℝ)).contDiff.comp
    (hsub.prodMk ((trackingLinCLM R Q).contDiff.comp hsub))

/-- Uncurried `trackingObjective` is real-analytic ($C^\omega$, hence $C^\infty$ smooth) on
trajectory pairs. -/
theorem contDiff_trackingObjective : ContDiff ℝ ⊤
    (fun uy : (Fin N_h → EuclideanSpace ℝ (Fin n_u)) × (Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y))
      ↦ trackingObjective R Q r uy.1 uy.2) := by
  have heq : (fun uy : (Fin N_h → EuclideanSpace ℝ (Fin n_u)) ×
      (Fin (N_h + 1) → EuclideanSpace ℝ (Fin n_y)) ↦ trackingObjective R Q r uy.1 uy.2) =
      trackingObjectiveEuclid R Q r ∘ ioAmbientEquiv.symm := by
    ext uy; simp [trackingObjectiveEuclid_def]
  exact heq ▸ (contDiff_trackingObjectiveEuclid R Q r).comp ioAmbientEquiv.symm.contDiff

/-- Exact Euclidean gradient of `trackingObjectiveEuclid R Q r` at $z$. -/
theorem hasGradientAt_trackingObjectiveEuclid
    (z : EuclideanSpace ℝ ((Fin N_h × Fin n_u) ⊕ (Fin (N_h + 1) × Fin n_y))) :
    HasGradientAt (trackingObjectiveEuclid R Q r)
      (ioAmbientEquiv.symm (fun k ↦ (R + Rᵀ).toEuclideanLin ((ioAmbientEquiv z).1 k),
        fun j ↦ (Q + Qᵀ).toEuclideanLin ((ioAmbientEquiv z).2 j - r j))) z := by
  rw [hasGradientAt_iff_hasFDerivAt, funext (trackingObjectiveEuclid_eq_inner R Q r)]
  set z₀ : EuclideanSpace ℝ ((Fin N_h × Fin n_u) ⊕ (Fin (N_h + 1) × Fin n_y)) :=
    ioAmbientEquiv.symm (0, r)
  have hsub : HasFDerivAt (fun x ↦ x - z₀) (ContinuousLinearMap.id ℝ _) z :=
    (hasFDerivAt_id z).sub_const z₀
  have hL : HasFDerivAt (fun x ↦ trackingLinCLM R Q (x - z₀)) (trackingLinCLM R Q) z :=
    ((trackingLinCLM R Q).hasFDerivAt.comp z hsub).congr_fderiv (ContinuousLinearMap.comp_id _)
  refine (HasFDerivAt.inner ℝ hsub hL).congr_fderiv ?_
  ext h; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm (trackingLinCLM R Q (z - z₀)) h, inner_trackingLinCLM_right, ← inner_add_left]
  exact congrArg (⟪·, h⟫)
    (ioAmbientEquiv.injective (by ext <;> simp [trackingLinCLM, z₀, map_add] <;> ring))

/-- Closed-form expression for `∇ (trackingObjectiveEuclid R Q r) z`. -/
theorem gradient_trackingObjectiveEuclid
    (z : EuclideanSpace ℝ ((Fin N_h × Fin n_u) ⊕ (Fin (N_h + 1) × Fin n_y))) :
    ∇ (trackingObjectiveEuclid R Q r) z =
      ioAmbientEquiv.symm (fun k ↦ (R + Rᵀ).toEuclideanLin ((ioAmbientEquiv z).1 k),
        fun j ↦ (Q + Qᵀ).toEuclideanLin ((ioAmbientEquiv z).2 j - r j)) :=
  (hasGradientAt_trackingObjectiveEuclid R Q r z).gradient

/-- For symmetric weights $R^\top = R$ and $Q^\top = Q$, the trajectory components of
`∇ (trackingObjectiveEuclid R Q r) z` are $(2 R u_k)_k$ and $(2 Q (y_j - r_j))_j$. -/
theorem gradient_trackingObjectiveEuclid_of_isSymm {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {Q : Matrix (Fin n_y) (Fin n_y) ℝ} (hR : R.IsSymm) (hQ : Q.IsSymm)
    (z : EuclideanSpace ℝ ((Fin N_h × Fin n_u) ⊕ (Fin (N_h + 1) × Fin n_y))) :
    ioAmbientEquiv (∇ (trackingObjectiveEuclid R Q r) z) =
      (fun k ↦ (2 : ℝ) • R.toEuclideanLin ((ioAmbientEquiv z).1 k),
       fun j ↦ (2 : ℝ) • Q.toEuclideanLin ((ioAmbientEquiv z).2 j - r j)) := by
  rw [gradient_trackingObjectiveEuclid, ContinuousLinearEquiv.apply_symm_apply, hR.eq, hQ.eq]
  ext <;> simp [two_smul]

/-- Global Lipschitz continuity of `∇ (trackingObjectiveEuclid R Q r)` with explicit operator-norm
constant $\max(\|R + R^\top\|_{\mathrm{op}}, \|Q + Q^\top\|_{\mathrm{op}})$. -/
theorem lipschitzWith_gradient_trackingObjectiveEuclid :
    LipschitzWith (max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (R + Rᵀ)‖₊
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Q + Qᵀ)‖₊) (∇ (trackingObjectiveEuclid R Q r)) := by
  set LR := Matrix.toEuclideanCLM (𝕜 := ℝ) (R + Rᵀ)
  set LQ := Matrix.toEuclideanCLM (𝕜 := ℝ) (Q + Qᵀ); set K : ℝ≥0 := max ‖LR‖₊ ‖LQ‖₊
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : ∇ (trackingObjectiveEuclid R Q r) z - ∇ (trackingObjectiveEuclid R Q r) w =
      trackingLinCLM (R + Rᵀ) (Q + Qᵀ) (z - w) := by
    rw [gradient_trackingObjectiveEuclid, gradient_trackingObjectiveEuclid]
    exact ioAmbientEquiv.injective
      (by ext <;> simp [trackingLinCLM, map_sub, sub_sub_sub_cancel_right])
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hnsq (v : EuclideanSpace ℝ ((Fin N_h × Fin n_u) ⊕ (Fin (N_h + 1) × Fin n_y))) :
      ‖v‖ ^ 2 = (∑ k, ‖(ioAmbientEquiv v).1 k‖ ^ 2) + ∑ j, ‖(ioAmbientEquiv v).2 j‖ ^ 2 := by
    simp_rw [← real_inner_self_eq_norm_sq]; exact inner_ioAmbientEquiv v v
  rw [hdiff, hnsq, mul_pow, hnsq]
  simp only [trackingLinCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearEquiv.apply_symm_apply, ← Matrix.toEuclideanCLM_apply]
  have hKR : (‖LR‖ : ℝ) ≤ K := by exact_mod_cast le_max_left ‖LR‖₊ ‖LQ‖₊
  have hKQ : (‖LQ‖ : ℝ) ≤ K := by exact_mod_cast le_max_right ‖LR‖₊ ‖LQ‖₊
  have hsum {ι : Type} [Fintype ι] {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m)) (hL : (‖L‖ : ℝ) ≤ K) (f : ι → EuclideanSpace ℝ (Fin m)) :
      ∑ i, ‖L (f i)‖ ^ 2 ≤ (K : ℝ) ^ 2 * ∑ i, ‖f i‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle := (L.le_opNorm (f i)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    exact (sq_le_sq' (by linarith [norm_nonneg (L (f i))]) hle).trans_eq (mul_pow _ _ 2)
  linarith [hsum LR hKR (ioAmbientEquiv (z - w)).1, hsum LQ hKQ (ioAmbientEquiv (z - w)).2]

end Tracking
end
end Papers.arxiv_2509_23357
