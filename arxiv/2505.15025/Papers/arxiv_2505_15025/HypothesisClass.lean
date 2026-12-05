module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Ren, Peyman Mohajerin Esfahani, Angelos
   Georghiou, "Inverse Optimization via Learning Feasible Regions", arXiv:2505.15025 (v1,
   arXiv:2505.15025v1), https://arxiv.org/abs/2505.15025. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2505_15025.LossFunctions
import PaperLib.Optimization.Conic.FinitelyGenerated

/-!
# Conic Feasible-Region Hypothesis Class, Primitive Sets, and Two-Generator Example

Formalizes Section 3 (`\label{sec:hypothesis}`, `\eqref{hypothesis}`, `\label{rem:primitive}`,
`\label{example1}`) of *Inverse Optimization via Learning Feasible Regions* (`arXiv:2505.15025v1`):

1. **Conic primitive sets and distance constraints (`\eqref{hypothesis}`)**: continuous linear maps
   induced by matrices on `EuclideanSpace`, conic primitive sets `{z | H z - h ∈ K}` over proper
   convex cones, closedness of polyhedral affine images, `1`-Lipschitz distance constraints
   `g_θ(x, s) = inf_{z ∈ Z} ‖x - A_θ(s) z - b_θ(s)‖`, slack characterizations, and affine matrix
   and vector parameterizations `(A_θ(s), b_θ(s))`.
2. **Ellipsoidal / second-order-cone primitive sets (`\label{rem:primitive}`)**: isometric
   transport `finSecondOrderCone p` of `ProperCone.secondOrderCone` onto
   `EuclideanSpace ℝ (Fin (p + 1))`, representation of the Euclidean unit ball
   `{z ∈ ℝ^p | ‖z‖₂ ≤ 1}` as a compact Slater-regular conic primitive set, and ellipsoidal images
   under `(A_θ(s), b_θ(s))`.
3. **Discontinuous two-generator dispatch vs. quadratic objective learning (`\label{example1}`)**:
   piecewise optimal dispatch policy `twoGenPolicy`, exact zero-loss recovery by the conic
   hypothesis class bridged to `forwardArgmin`, `predLoss`, and `suboptLoss`, and global Lipschitz
   stability of strictly convex quadratic minimizers refuting exact policy recovery by any
   positive-definite quadratic objective on any convex constraint set.

## Main declarations

- `Papers.«arxiv-2505.15025».matMulCLM`, `Papers.«arxiv-2505.15025».conicPrimitiveSet`,
  `Papers.«arxiv-2505.15025».conicConstraint`, `Papers.«arxiv-2505.15025».affineMatrixParam`,
  `Papers.«arxiv-2505.15025».affineVecParam`.
- `Papers.«arxiv-2505.15025».socSplitEquiv`, `Papers.«arxiv-2505.15025».finSecondOrderCone`,
  `Papers.«arxiv-2505.15025».socUnitBallH`, `Papers.«arxiv-2505.15025».socUnitBallh`,
  `Papers.«arxiv-2505.15025».conicPrimitiveSet_socUnitBall_eq_closedBall`,
  `Papers.«arxiv-2505.15025».exists_slater_socUnitBall`,
  `Papers.«arxiv-2505.15025».conicConstraint_simplex_le_zero_iff_sum_cols`.
- `Papers.«arxiv-2505.15025».twoGenFeasible`, `Papers.«arxiv-2505.15025».twoGenCost`,
  `Papers.«arxiv-2505.15025».twoGenPolicy`, `Papers.«arxiv-2505.15025».twoGen_exact_recovery`,
  `Papers.«arxiv-2505.15025».forwardArgmin_twoGen_eq_twoGenPolicy`,
  `Papers.«arxiv-2505.15025».isMinOn_univ_quadCost_zero_iff`,
  `Papers.«arxiv-2505.15025».not_exists_quadCost_minimizer_matching_twoGenPolicy`.

## Source correspondence

Anchored to `ICML_2025_CameraReady.tex`:
- Section 3 (`\label{sec:hypothesis}`), equations `(7a)`–`(7b)` (`\label{hypothesis}`,
  `\label{g_hypothesis}`, `\label{primitive_set}`): `conicPrimitiveSet`, `conicConstraint`,
  `conicConstraint_le_zero_iff`, `conicConstraint_le_zero_iff_polyhedral`.
- Remark 3.1 (`\label{rem:primitive}`, lines 373–376): `finSecondOrderCone`,
  `conicPrimitiveSet_socUnitBall_eq_closedBall`, `exists_slater_socUnitBall`,
  `conicConstraint_simplex_le_zero_iff_sum_cols`.
- Example 3.2 (`\label{example1}`, `\eqref{example_toy}`, `\eqref{example_toy_policy}`,
  lines 382–404): `twoGenPolicy_eq_singleton_fst_of_lt`, `twoGenPolicy_eq_simplex_of_eq`,
  `twoGenPolicy_eq_singleton_snd_of_gt`, `twoGen_exact_recovery`,
  `forwardArgmin_twoGen_eq_twoGenPolicy`, `isMinOn_univ_quadCost_zero_iff`,
  `not_exists_quadCost_minimizer_matching_twoGenPolicy`.
- Section 3.1 (line 408): `affineMatrixParam`, `affineVecParam`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2505_15025

/-! ### 1. Matrix Continuous Linear Maps on Euclidean Space -/

section MatrixCLM

/-- Continuous linear map on Euclidean spaces induced by a real matrix `M : Matrix m n ℝ`. -/
noncomputable def matMulCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

lemma matMulCLM_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) :
    matMulCLM M = (Matrix.toEuclideanLin M).toContinuousLinearMap := rfl

@[simp, grind =] lemma matMulCLM_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (z : EuclideanSpace ℝ n) :
    matMulCLM M z = WithLp.toLp 2 (M *ᵥ z.ofLp) := rfl

lemma matMulCLM_ofLp_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (z : EuclideanSpace ℝ n) (i : m) :
    (matMulCLM M z).ofLp i = ∑ j : n, M i j * z.ofLp j := rfl

@[simp] lemma matMulCLM_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    matMulCLM (0 : Matrix m n ℝ) = 0 := by
  ext z i; simp

@[simp] lemma matMulCLM_one {n : Type*} [Fintype n] [DecidableEq n] :
    matMulCLM (1 : Matrix n n ℝ) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n) := by
  ext z i; simp

lemma matMulCLM_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M N : Matrix m n ℝ) : matMulCLM (M + N) = matMulCLM M + matMulCLM N := by
  ext z i; simp [Matrix.add_mulVec]

lemma matMulCLM_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (r : ℝ) (M : Matrix m n ℝ) : matMulCLM (r • M) = r • matMulCLM M := by
  ext z i; simp [Matrix.smul_mulVec]

lemma inner_eq_dotProduct {n : Type*} [Fintype n] (x y : EuclideanSpace ℝ n) :
    inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]

lemma inner_matMulCLM_right {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (z : EuclideanSpace ℝ n) :
    inner ℝ y (matMulCLM M z) = inner ℝ (matMulCLM Mᵀ y) z := by
  rw [inner_eq_dotProduct, inner_eq_dotProduct, matMulCLM_apply, matMulCLM_apply,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

@[simp] lemma adjoint_matMulCLM {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) :
    (matMulCLM M).adjoint = matMulCLM Mᵀ := by
  apply ContinuousLinearMap.ext; intro y; apply ext_inner_left ℝ; intro z
  have hc1 : inner ℝ (matMulCLM M z) y = inner ℝ y (matMulCLM M z) := real_inner_comm _ _
  have hc2 : inner ℝ (matMulCLM Mᵀ y) z = inner ℝ z (matMulCLM Mᵀ y) := real_inner_comm _ _
  rw [ContinuousLinearMap.adjoint_inner_right, hc1, inner_matMulCLM_right, hc2]

@[fun_prop] lemma continuous_matMulCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    Continuous (matMulCLM (m := m) (n := n)) :=
  LinearMap.continuous_of_finiteDimensional
    { toFun := matMulCLM, map_add' := matMulCLM_add, map_smul' := fun r M ↦ matMulCLM_smul r M }

end MatrixCLM

/-! ### 2. Conic Primitive Sets, Conic Constraints, and Affine Parameterizations -/

section PrimitiveAndConstraint

/-- Conic primitive set `{z : EuclideanSpace ℝ (Fin p) | H z - h ∈ K}`. -/
def conicPrimitiveSet {l p : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (K : ProperCone ℝ (EuclideanSpace ℝ (Fin l))) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {z | matMulCLM H z - h ∈ (K : Set (EuclideanSpace ℝ (Fin l)))}

lemma conicPrimitiveSet_def {l p : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (K : ProperCone ℝ (EuclideanSpace ℝ (Fin l))) :
    conicPrimitiveSet H h K = {z | matMulCLM H z - h ∈ (K : Set (EuclideanSpace ℝ (Fin l)))} :=
  rfl

@[simp, grind =] lemma mem_conicPrimitiveSet_iff {l p : ℕ} {H : Matrix (Fin l) (Fin p) ℝ}
    {h : EuclideanSpace ℝ (Fin l)} {K : ProperCone ℝ (EuclideanSpace ℝ (Fin l))}
    {z : EuclideanSpace ℝ (Fin p)} : z ∈ conicPrimitiveSet H h K ↔ matMulCLM H z - h ∈ K := .rfl

/-- Every conic primitive set is convex. -/
theorem convex_conicPrimitiveSet {l p : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (K : ProperCone ℝ (EuclideanSpace ℝ (Fin l))) :
    Convex ℝ (conicPrimitiveSet H h K) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_conicPrimitiveSet_iff] at hz₁ hz₂ ⊢
  have hcomb : matMulCLM H (a • z₁ + b • z₂) - h =
      a • (matMulCLM H z₁ - h) + b • (matMulCLM H z₂ - h) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
    calc a • matMulCLM H z₁ + b • matMulCLM H z₂ - h
        = a • matMulCLM H z₁ + b • matMulCLM H z₂ - (a + b) • h := by rw [hab, one_smul]
      _ = a • matMulCLM H z₁ - a • h + (b • matMulCLM H z₂ - b • h) := by rw [add_smul]; abel
  rw [hcomb]; exact K.convex hz₁ hz₂ ha hb hab

/-- Every conic primitive set is closed. -/
theorem isClosed_conicPrimitiveSet {l p : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (K : ProperCone ℝ (EuclideanSpace ℝ (Fin l))) :
    IsClosed (conicPrimitiveSet H h K) :=
  K.isClosed.preimage ((matMulCLM H).continuous.sub continuous_const)

private def unsplitArr {p l : ℕ} (u : (Fin p ⊕ Fin p ⊕ Fin l) → ℝ) : Fin p → ℝ :=
  fun j ↦ u (.inl j) - u (.inr (.inl j))

/-- For a polyhedral primitive set (`K = ProperCone.nonnegOrthant (Fin l)`), every affine image
`(fun z ↦ matMulCLM A z + b) '' conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l))` is
closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_image_affine_polyhedral {n l p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) :
    IsClosed ((fun z ↦ matMulCLM A z + b) ''
      conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l))) := by
  let L : ((Fin p ⊕ Fin p ⊕ Fin l) → ℝ) →ₗ[ℝ] (Fin n → ℝ) × (Fin l → ℝ) :=
    { toFun := fun u ↦ (A *ᵥ unsplitArr u, H *ᵥ unsplitArr u - fun i ↦ u (.inr (.inr i)))
      map_add' := fun u v ↦ by
        have hs : unsplitArr (u + v) = unsplitArr u + unsplitArr v := by
          ext j; simp only [unsplitArr, Pi.add_apply]; ring
        refine Prod.ext (by dsimp only; rw [hs, Matrix.mulVec_add]; rfl) ?_
        dsimp only; rw [hs, Matrix.mulVec_add]; ext i; simp only [Prod.snd_add, Pi.add_apply,
          Pi.sub_apply]; ring
      map_smul' := fun r u ↦ by
        have hs : unsplitArr (r • u) = r • unsplitArr u := by
          ext j; simp only [unsplitArr, Pi.smul_apply, smul_eq_mul]; ring
        refine Prod.ext (by dsimp only; rw [hs, Matrix.mulVec_smul]; rfl) ?_
        dsimp only; rw [hs, Matrix.mulVec_smul]; ext i; simp only [RingHom.id_apply, Prod.smul_snd,
          Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring }
  have hpre :
      (fun z ↦ matMulCLM A z + b) ''
          conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l)) =
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ((y - b).ofLp, h.ofLp)) ⁻¹'
          (L '' {u : (Fin p ⊕ Fin p ⊕ Fin l) → ℝ | ∀ k, 0 ≤ u k}) := by
    ext y; simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, mem_conicPrimitiveSet_iff,
      ProperCone.mem_nonnegOrthant_iff, WithLp.ofLp_sub, Pi.sub_apply, matMulCLM_ofLp_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩
      let u : (Fin p ⊕ Fin p ⊕ Fin l) → ℝ := Sum.elim (fun j ↦ max (z.ofLp j) 0)
        (Sum.elim (fun j ↦ max (-z.ofLp j) 0)
          (fun i ↦ (∑ j : Fin p, H i j * z.ofLp j) - h.ofLp i))
      have hu_eq : unsplitArr u = z.ofLp := by
        ext j; simp only [unsplitArr, u, Sum.elim_inl, Sum.elim_inr]
        rcases le_total 0 (z.ofLp j) with hj | hj
        · rw [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj), sub_zero]
        · rw [max_eq_right hj, max_eq_left (neg_nonneg.mpr hj), zero_sub, neg_neg]
      refine ⟨u, ?_, Prod.ext ?_ ?_⟩
      · rintro (j | j | i); exacts [le_max_right _ _, le_max_right _ _, hz i]
      · ext i; simp [L, hu_eq, Matrix.mulVec, dotProduct]
      · ext i; simp [L, hu_eq, Matrix.mulVec, dotProduct, u]
    · rintro ⟨u, hu, heq⟩; refine ⟨WithLp.toLp 2 (unsplitArr u), fun i ↦ ?_, ?_⟩
      · have hi := congrFun (congrArg Prod.snd heq) i; have hnn := hu (.inr (.inr i))
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Matrix.mulVec, dotProduct]
          at hi; change 0 ≤ ∑ j : Fin p, H i j * unsplitArr u j - h.ofLp i; linarith
      · ext i; have hi := congrFun (congrArg Prod.fst heq) i
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Pi.sub_apply]
          at hi; change (∑ j : Fin p, A i j * unsplitArr u j) + b.ofLp i = y.ofLp i; linarith
  rw [hpre]
  exact L.isClosed_image_nonneg.preimage
    (((continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i).comp
      (continuous_id.sub continuous_const)).prodMk continuous_const)

/-- Conic hypothesis-class constraint `g_θ(x) = inf_{z ∈ Z} ‖x - (A z + b)‖`. -/
noncomputable def conicConstraint {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (Z : Set (EuclideanSpace ℝ (Fin p)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Metric.infDist x ((fun z ↦ matMulCLM A z + b) '' Z)

lemma conicConstraint_def {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (Z : Set (EuclideanSpace ℝ (Fin p)))
    (x : EuclideanSpace ℝ (Fin n)) :
    conicConstraint A b Z x = Metric.infDist x ((fun z ↦ matMulCLM A z + b) '' Z) := rfl

lemma conicConstraint_nonneg {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (Z : Set (EuclideanSpace ℝ (Fin p)))
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ conicConstraint A b Z x := Metric.infDist_nonneg

/-- `conicConstraint A b Z` is `1`-Lipschitz in `x`. -/
theorem lipschitzWith_one_conicConstraint {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (Z : Set (EuclideanSpace ℝ (Fin p))) :
    LipschitzWith 1 (conicConstraint A b Z) :=
  Metric.lipschitz_infDist_pt ((fun z ↦ matMulCLM A z + b) '' Z)

/-- `conicConstraint A b Z` is continuous in `x`. -/
@[fun_prop] theorem continuous_conicConstraint {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (Z : Set (EuclideanSpace ℝ (Fin p))) :
    Continuous (conicConstraint A b Z) := (lipschitzWith_one_conicConstraint A b Z).continuous

/-- Slack-vector characterization of `conicConstraint A b Z x ≤ γf` when `Z` is nonempty and
`(fun z ↦ matMulCLM A z + b) '' Z` is closed. -/
theorem conicConstraint_le_iff_of_isClosed {n p : ℕ} {A : Matrix (Fin n) (Fin p) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {Z : Set (EuclideanSpace ℝ (Fin p))}
    {x : EuclideanSpace ℝ (Fin n)} {γf : ℝ}
    (hZ : Z.Nonempty) (hclosed : IsClosed ((fun z ↦ matMulCLM A z + b) '' Z)) :
    conicConstraint A b Z x ≤ γf ↔
      ∃ z ∈ Z, ∃ γ : EuclideanSpace ℝ (Fin n), x + γ = matMulCLM A z + b ∧ ‖γ‖ ≤ γf := by
  constructor
  · intro hle
    obtain ⟨y, ⟨z, hz, rfl⟩, hdist⟩ := hclosed.exists_infDist_eq_dist (hZ.image _) x
    refine ⟨z, hz, matMulCLM A z + b - x, by abel, ?_⟩
    rw [← dist_eq_norm', ← hdist]; exact hle
  · rintro ⟨z, hz, γ, hxy, hγ⟩
    have hmem : matMulCLM A z + b ∈ (fun z ↦ matMulCLM A z + b) '' Z := ⟨z, hz, rfl⟩
    have hnorm : dist x (matMulCLM A z + b) = ‖γ‖ := by
      rw [dist_eq_norm, ← hxy, sub_add_cancel_left, norm_neg]
    exact (Metric.infDist_le_dist_of_mem (x := x) hmem).trans (hnorm ▸ hγ)

/-- Slack-vector characterization of `conicConstraint A b Z x ≤ γf` for nonempty compact `Z`. -/
theorem conicConstraint_le_iff {n p : ℕ} {A : Matrix (Fin n) (Fin p) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {Z : Set (EuclideanSpace ℝ (Fin p))}
    {x : EuclideanSpace ℝ (Fin n)} {γf : ℝ} (hZ : Z.Nonempty) (hcomp : IsCompact Z) :
    conicConstraint A b Z x ≤ γf ↔
      ∃ z ∈ Z, ∃ γ : EuclideanSpace ℝ (Fin n), x + γ = matMulCLM A z + b ∧ ‖γ‖ ≤ γf :=
  conicConstraint_le_iff_of_isClosed hZ
    (hcomp.image ((matMulCLM A).continuous.add continuous_const)).isClosed

/-- Slack-vector characterization for a nonempty polyhedral primitive set `Z`. -/
theorem conicConstraint_le_iff_polyhedral {n l p : ℕ} {A : Matrix (Fin n) (Fin p) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin l) (Fin p) ℝ}
    {h : EuclideanSpace ℝ (Fin l)} {x : EuclideanSpace ℝ (Fin n)} {γf : ℝ}
    (hZ : (conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l))).Nonempty) :
    conicConstraint A b (conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l))) x ≤ γf ↔
      ∃ z ∈ conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l)),
        ∃ γ : EuclideanSpace ℝ (Fin n), x + γ = matMulCLM A z + b ∧ ‖γ‖ ≤ γf :=
  conicConstraint_le_iff_of_isClosed hZ (isClosed_image_affine_polyhedral A b H h)

/-- Zero-sublevel feasibility characterization when `Z` is nonempty and its image is closed. -/
theorem conicConstraint_le_zero_iff_of_isClosed {n p : ℕ} {A : Matrix (Fin n) (Fin p) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {Z : Set (EuclideanSpace ℝ (Fin p))}
    {x : EuclideanSpace ℝ (Fin n)}
    (hZ : Z.Nonempty) (hclosed : IsClosed ((fun z ↦ matMulCLM A z + b) '' Z)) :
    conicConstraint A b Z x ≤ 0 ↔ ∃ z ∈ Z, x = matMulCLM A z + b := by
  rw [conicConstraint_le_iff_of_isClosed hZ hclosed]
  exact ⟨fun ⟨z, hz, γ, hxy, hγ⟩ ↦ ⟨z, hz, by rwa [norm_le_zero_iff.mp hγ, add_zero] at hxy⟩,
    fun ⟨z, hz, hxy⟩ ↦ ⟨z, hz, 0, by simpa using hxy, by simp⟩⟩

/-- Zero-sublevel feasibility characterization for nonempty compact `Z`. -/
@[simp, grind =] theorem conicConstraint_le_zero_iff {n p : ℕ} {A : Matrix (Fin n) (Fin p) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {Z : Set (EuclideanSpace ℝ (Fin p))}
    {x : EuclideanSpace ℝ (Fin n)} (hZ : Z.Nonempty) (hcomp : IsCompact Z) :
    conicConstraint A b Z x ≤ 0 ↔ ∃ z ∈ Z, x = matMulCLM A z + b :=
  conicConstraint_le_zero_iff_of_isClosed hZ
    (hcomp.image ((matMulCLM A).continuous.add continuous_const)).isClosed

/-- Zero-sublevel feasibility characterization for nonempty polyhedral primitive sets. -/
theorem conicConstraint_le_zero_iff_polyhedral {n l p : ℕ} {A : Matrix (Fin n) (Fin p) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin l) (Fin p) ℝ}
    {h : EuclideanSpace ℝ (Fin l)} {x : EuclideanSpace ℝ (Fin n)}
    (hZ : (conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l))).Nonempty) :
    conicConstraint A b (conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l))) x ≤ 0 ↔
      ∃ z ∈ conicPrimitiveSet H h (ProperCone.nonnegOrthant (Fin l)), x = matMulCLM A z + b :=
  conicConstraint_le_zero_iff_of_isClosed hZ (isClosed_image_affine_polyhedral A b H h)

/-- Affine matrix parameterization `A_θ(s) = A_0 + ∑ k, s_k • A_{1,k}`. -/
def affineMatrixParam {n p K : ℕ} (A0 : Matrix (Fin n) (Fin p) ℝ)
    (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ) (s : EuclideanSpace ℝ (Fin K)) :
    Matrix (Fin n) (Fin p) ℝ := A0 + ∑ k : Fin K, s.ofLp k • A1 k

lemma affineMatrixParam_def {n p K : ℕ} (A0 : Matrix (Fin n) (Fin p) ℝ)
    (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ) (s : EuclideanSpace ℝ (Fin K)) :
    affineMatrixParam A0 A1 s = A0 + ∑ k : Fin K, s.ofLp k • A1 k := rfl

@[simp, grind =] lemma affineMatrixParam_apply {n p K : ℕ} (A0 : Matrix (Fin n) (Fin p) ℝ)
    (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ) (s : EuclideanSpace ℝ (Fin K))
    (i : Fin n) (j : Fin p) :
    affineMatrixParam A0 A1 s i j = A0 i j + ∑ k : Fin K, s.ofLp k * A1 k i j := by
  simp [affineMatrixParam_def, Matrix.sum_apply]

@[fun_prop] lemma continuous_affineMatrixParam {n p K : ℕ} (A0 : Matrix (Fin n) (Fin p) ℝ)
    (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ) : Continuous (affineMatrixParam A0 A1) := by
  unfold affineMatrixParam; fun_prop

/-- Affine vector parameterization `b_θ(s) = b_0 + ∑ k, s_k • b_{1,k}`. -/
def affineVecParam {n K : ℕ} (b0 : EuclideanSpace ℝ (Fin n))
    (b1 : Fin K → EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin n) := b0 + ∑ k : Fin K, s.ofLp k • b1 k

lemma affineVecParam_def {n K : ℕ} (b0 : EuclideanSpace ℝ (Fin n))
    (b1 : Fin K → EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin K)) :
    affineVecParam b0 b1 s = b0 + ∑ k : Fin K, s.ofLp k • b1 k := rfl

@[simp, grind =] lemma affineVecParam_ofLp_apply {n K : ℕ} (b0 : EuclideanSpace ℝ (Fin n))
    (b1 : Fin K → EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin K)) (i : Fin n) :
    (affineVecParam b0 b1 s).ofLp i = b0.ofLp i + ∑ k : Fin K, s.ofLp k * (b1 k).ofLp i := by
  simp [affineVecParam_def, Finset.sum_apply]

@[fun_prop] lemma continuous_affineVecParam {n K : ℕ} (b0 : EuclideanSpace ℝ (Fin n))
    (b1 : Fin K → EuclideanSpace ℝ (Fin n)) : Continuous (affineVecParam b0 b1) := by
  unfold affineVecParam; fun_prop

end PrimitiveAndConstraint

/-! ### 3. Second-Order-Cone Unit-Ball Primitive Sets -/

section SecondOrderConeBall

private lemma prodLp_ext {α β : Type*} {u v : WithLp 2 (α × β)}
    (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v :=
  (WithLp.equiv 2 _).injective (Prod.ext h1 h2)

/-- Linear isometric equivalence splitting `EuclideanSpace ℝ (Fin (p + 1))` into its head scalar
coordinate and `p`-dimensional Euclidean tail. -/
noncomputable def socSplitEquiv (p : ℕ) :
    EuclideanSpace ℝ (Fin (p + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin p)) where
  toFun v := WithLp.toLp 2 (v.ofLp 0, WithLp.toLp 2 fun i : Fin p ↦ v.ofLp i.succ)
  invFun w := WithLp.toLp 2 (Fin.cases w.fst (fun i ↦ w.snd.ofLp i))
  map_add' u v := by
    refine prodLp_ext rfl ?_
    ext i; simp
  map_smul' r v := by
    refine prodLp_ext rfl ?_
    ext i; simp
  left_inv v := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  right_inv w := by
    refine prodLp_ext ?_ ?_
    · simp
    · ext i; simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp

@[simp] lemma socSplitEquiv_fst {p : ℕ} (v : EuclideanSpace ℝ (Fin (p + 1))) :
    (socSplitEquiv p v).fst = v.ofLp 0 := rfl

@[simp] lemma socSplitEquiv_snd_ofLp {p : ℕ} (v : EuclideanSpace ℝ (Fin (p + 1))) (i : Fin p) :
    (socSplitEquiv p v).snd.ofLp i = v.ofLp i.succ := rfl

/-- Second-order (Lorentz) proper cone `{v | √(∑ i, v_{i+1}²) ≤ v_0}` on
`EuclideanSpace ℝ (Fin (p + 1))`, transported from `ProperCone.secondOrderCone`. -/
noncomputable def finSecondOrderCone (p : ℕ) : ProperCone ℝ (EuclideanSpace ℝ (Fin (p + 1))) :=
  (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin p))).comap
    (socSplitEquiv p).toContinuousLinearEquiv.toContinuousLinearMap

lemma mem_finSecondOrderCone_iff {p : ℕ} {v : EuclideanSpace ℝ (Fin (p + 1))} :
    v ∈ finSecondOrderCone p ↔ ‖(socSplitEquiv p v).snd‖ ≤ v.ofLp 0 :=
  ProperCone.mem_secondOrderCone_iff (E := EuclideanSpace ℝ (Fin p))

/-- Interior characterization of `finSecondOrderCone p`: `‖v_tail‖ < v_0`. -/
theorem mem_interior_finSecondOrderCone_iff {p : ℕ} {v : EuclideanSpace ℝ (Fin (p + 1))} :
    v ∈ interior (finSecondOrderCone p : Set (EuclideanSpace ℝ (Fin (p + 1)))) ↔
      ‖(socSplitEquiv p v).snd‖ < v.ofLp 0 := by
  have hpre : (finSecondOrderCone p : Set (EuclideanSpace ℝ (Fin (p + 1)))) =
      (socSplitEquiv p).toHomeomorph ⁻¹'
        (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin p)) : Set _) := rfl
  rw [hpre, ← (socSplitEquiv p).toHomeomorph.preimage_interior]
  exact ProperCone.mem_interior_secondOrderCone_iff (E := EuclideanSpace ℝ (Fin p))

/-- `finSecondOrderCone p` is self-dual with respect to the Euclidean inner product. -/
theorem innerDual_finSecondOrderCone (p : ℕ) :
    ProperCone.innerDual (finSecondOrderCone p : Set (EuclideanSpace ℝ (Fin (p + 1)))) =
      finSecondOrderCone p := by
  ext y
  rw [ProperCone.mem_innerDual]
  have hiff : (∀ ⦃x : EuclideanSpace ℝ (Fin (p + 1))⦄,
      x ∈ (finSecondOrderCone p : Set _) → 0 ≤ inner ℝ x y) ↔
      (∀ ⦃w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin p))⦄,
        w ∈ (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin p)) : Set _) →
          0 ≤ inner ℝ w (socSplitEquiv p y)) := by
    constructor
    · intro h w hw
      have hx : (socSplitEquiv p).symm w ∈ (finSecondOrderCone p : Set _) := by
        change socSplitEquiv p ((socSplitEquiv p).symm w) ∈ ProperCone.secondOrderCone _
        simpa using hw
      simpa [LinearIsometryEquiv.inner_map_eq_flip] using h hx
    · intro h x hx
      have hw : socSplitEquiv p x ∈ (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin p)) :
          Set _) := hx
      simpa [(socSplitEquiv p).inner_map_map] using h hw
  rw [hiff, ← ProperCone.mem_innerDual, ProperCone.innerDual_secondOrderCone]
  rfl

/-- Matrix `H = [0; I_p]` embedding `z ∈ ℝ^p` into the tail coordinates of `ℝ^{p+1}`. -/
def socUnitBallH (p : ℕ) : Matrix (Fin (p + 1)) (Fin p) ℝ :=
  Matrix.of (Fin.cases (fun _ ↦ 0) (fun i j ↦ if i = j then 1 else 0))

/-- Offset vector `h = (-1, 0, ..., 0)` so that `H z - h = (1, z)` in `ℝ^{p+1}`. -/
def socUnitBallh (p : ℕ) : EuclideanSpace ℝ (Fin (p + 1)) :=
  WithLp.toLp 2 (Fin.cases (-1) (fun _ ↦ 0))

private lemma socSplitEquiv_socUnitBall {p : ℕ} (z : EuclideanSpace ℝ (Fin p)) :
    socSplitEquiv p (matMulCLM (socUnitBallH p) z - socUnitBallh p) = WithLp.toLp 2 (1, z) := by
  refine prodLp_ext ?_ ?_
  · simp [socUnitBallH, socUnitBallh, Matrix.mulVec, dotProduct]
  · ext i
    simp [socUnitBallH, socUnitBallh, Matrix.mulVec, dotProduct]

/-- The conic primitive set `conicPrimitiveSet (socUnitBallH p) (socUnitBallh p)
(finSecondOrderCone p)` coincides with the closed Euclidean unit ball `{z | ‖z‖ ≤ 1}`. -/
theorem conicPrimitiveSet_socUnitBall_eq_closedBall (p : ℕ) :
    conicPrimitiveSet (socUnitBallH p) (socUnitBallh p) (finSecondOrderCone p) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) 1 := by
  ext z
  rw [mem_conicPrimitiveSet_iff, mem_finSecondOrderCone_iff, mem_closedBall_zero_iff]
  have heq := socSplitEquiv_socUnitBall z
  have hfst : (matMulCLM (socUnitBallH p) z - socUnitBallh p).ofLp 0 = 1 := by
    simpa using congrArg WithLp.fst heq
  have hsnd : (socSplitEquiv p (matMulCLM (socUnitBallH p) z - socUnitBallh p)).snd = z := by
    simpa using congrArg WithLp.snd heq
  rw [hfst, hsnd]

/-- Compactness of the second-order-cone Euclidean unit-ball primitive set. -/
theorem isCompact_conicPrimitiveSet_socUnitBall (p : ℕ) :
    IsCompact (conicPrimitiveSet (socUnitBallH p) (socUnitBallh p) (finSecondOrderCone p)) := by
  rw [conicPrimitiveSet_socUnitBall_eq_closedBall]
  exact isCompact_closedBall 0 1

/-- Strict primal Slater regularity of the second-order-cone Euclidean unit-ball primitive set:
`z₀ = 0` satisfies `H z₀ - h = (1, 0) ∈ interior (finSecondOrderCone p)`. -/
theorem exists_slater_socUnitBall (p : ℕ) :
    ∃ z₀ : EuclideanSpace ℝ (Fin p),
      matMulCLM (socUnitBallH p) z₀ - socUnitBallh p ∈
        interior (finSecondOrderCone p : Set (EuclideanSpace ℝ (Fin (p + 1)))) := by
  refine ⟨0, ?_⟩
  rw [mem_interior_finSecondOrderCone_iff]
  have heq := socSplitEquiv_socUnitBall (0 : EuclideanSpace ℝ (Fin p))
  have hfst : (matMulCLM (socUnitBallH p) 0 - socUnitBallh p).ofLp 0 = 1 := by
    simpa using congrArg WithLp.fst heq
  have hsnd : (socSplitEquiv p (matMulCLM (socUnitBallH p) 0 - socUnitBallh p)).snd = 0 := by
    simpa using congrArg WithLp.snd heq
  rw [hfst, hsnd, norm_zero]
  exact zero_lt_one

/-- With the unit-ball primitive set, `conicConstraint A b Z x ≤ 0` describes the ellipsoid
`(fun z ↦ matMulCLM A z + b) '' Metric.closedBall 0 1`. -/
theorem conicConstraint_socUnitBall_le_zero_iff {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    conicConstraint A b
        (conicPrimitiveSet (socUnitBallH p) (socUnitBallh p) (finSecondOrderCone p)) x ≤ 0 ↔
      ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) 1, x = matMulCLM A z + b := by
  rw [conicPrimitiveSet_socUnitBall_eq_closedBall]
  exact conicConstraint_le_zero_iff ⟨0, by simp⟩ (isCompact_closedBall 0 1)

/-- Switched-column characterization for the standard simplex `Optimization.stdSimplex (Fin p)`:
`conicConstraint A b (Optimization.stdSimplex (Fin p)) x ≤ 0` (`0 < p`) holds iff `x` is a convex
combination of the `p` column policies `matMulCLM A (EuclideanSpace.single j 1)` translated by
`b`. -/
theorem conicConstraint_simplex_le_zero_iff_sum_cols {n p : ℕ} (hp : 0 < p)
    (A : Matrix (Fin n) (Fin p) ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    conicConstraint A b (Optimization.stdSimplex (Fin p)) x ≤ 0 ↔
      ∃ w : Fin p → ℝ, (∀ j : Fin p, 0 ≤ w j) ∧ (∑ j : Fin p, w j = 1) ∧
        x = (∑ j : Fin p, w j • matMulCLM A (EuclideanSpace.single j 1)) + b := by
  have hne : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  rw [conicConstraint_le_zero_iff (@Optimization.stdSimplex_nonempty (Fin p) _ hne)
    Optimization.isCompact_stdSimplex]
  have hexp (z : EuclideanSpace ℝ (Fin p)) :
      matMulCLM A z = ∑ j : Fin p, z.ofLp j • matMulCLM A (EuclideanSpace.single j 1) := by
    have hz : z = ∑ j : Fin p, z.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz, map_sum]
    simp_rw [map_smul]
  constructor
  · rintro ⟨z, hz, hxz⟩
    rw [Optimization.mem_stdSimplex_iff] at hz
    exact ⟨z.ofLp, hz.1, hz.2, by rwa [hexp] at hxz⟩
  · rintro ⟨w, hnn, hsum, hxw⟩
    refine ⟨WithLp.toLp 2 w, Optimization.mem_stdSimplex_iff.mpr ⟨hnn, hsum⟩, ?_⟩
    rwa [hexp]

end SecondOrderConeBall

/-! ### 4. Two-Generator Dispatch Example and Quadratic Objective Impossibility -/

section TwoGeneratorExample

/-- Feasible generation region `{x ∈ [0, 2]² | x₀ + x₁ = 1}` for the two-generator problem. -/
def twoGenFeasible : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (∀ i, x.ofLp i ∈ Set.Icc (0 : ℝ) 2) ∧ x.ofLp 0 + x.ofLp 1 = 1}

lemma twoGenFeasible_def :
    twoGenFeasible = {x | (∀ i, x.ofLp i ∈ Set.Icc (0 : ℝ) 2) ∧ x.ofLp 0 + x.ofLp 1 = 1} := rfl

@[simp, grind =] lemma mem_twoGenFeasible_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ twoGenFeasible ↔ (∀ i, x.ofLp i ∈ Set.Icc (0 : ℝ) 2) ∧ x.ofLp 0 + x.ofLp 1 = 1 := .rfl

/-- `twoGenFeasible` coincides with the standard `1`-simplex in `ℝ²`. -/
theorem twoGenFeasible_eq_simplex :
    twoGenFeasible =
      {x : EuclideanSpace ℝ (Fin 2) | (∀ i, 0 ≤ x.ofLp i) ∧ x.ofLp 0 + x.ofLp 1 = 1} := by
  ext x; simp only [mem_twoGenFeasible_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨fun ⟨h, hs⟩ ↦ ⟨fun i ↦ (h i).1, hs⟩, fun ⟨h, hs⟩ ↦ ⟨fun i ↦ ⟨h i, ?_⟩, hs⟩⟩
  have h0 := h 0; have h1 := h 1; fin_cases i <;> dsimp <;> linarith

lemma convex_twoGenFeasible : Convex ℝ twoGenFeasible := by
  rw [twoGenFeasible_eq_simplex]; intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  calc a * x.ofLp 0 + b * y.ofLp 0 + (a * x.ofLp 1 + b * y.ofLp 1)
      = a * (x.ofLp 0 + x.ofLp 1) + b * (y.ofLp 0 + y.ofLp 1) := by ring
    _ = 1 := by rw [hx.2, hy.2]; linarith

lemma isClosed_twoGenFeasible : IsClosed twoGenFeasible := by
  rw [twoGenFeasible_eq_simplex]
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ x.ofLp i} := by
    rw [show {x : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ x.ofLp i} =
      ⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp i) ⁻¹' Set.Ici 0 by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 _ i)
  exact h1.inter (isClosed_eq
    ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)) continuous_const)

lemma isCompact_twoGenFeasible : IsCompact twoGenFeasible := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_twoGenFeasible
    (isBounded_iff_forall_norm_le.mpr ⟨2, fun x hx ↦ ?_⟩)
  rw [twoGenFeasible_eq_simplex] at hx
  have h0 : x.ofLp 0 ≤ 1 := by linarith [hx.1 1, hx.2]
  have h1 : x.ofLp 1 ≤ 1 := by linarith [hx.1 0, hx.2]
  have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_of_nonneg (hx.1 0),
      Real.norm_of_nonneg (hx.1 1)]
    nlinarith [hx.1 0, hx.1 1]
  nlinarith [norm_nonneg x]

/-- Linear dispatch cost `s * x₀ + (1 - s) * x₁` for the two-generator problem. -/
def twoGenCost (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := s * x.ofLp 0 + (1 - s) * x.ofLp 1

@[simp, grind =] lemma twoGenCost_apply (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    twoGenCost s x = s * x.ofLp 0 + (1 - s) * x.ofLp 1 := rfl

lemma twoGenCost_eq_of_mem {s : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ twoGenFeasible) :
    twoGenCost s x = (2 * s - 1) * x.ofLp 0 + (1 - s) := by
  have hs : x.ofLp 1 = 1 - x.ofLp 0 := by linarith [hx.2]
  simp only [twoGenCost_apply, hs]; ring

/-- Optimal policy set `{x ∈ twoGenFeasible | IsMinOn (twoGenCost s) twoGenFeasible x}`. -/
def twoGenPolicy (s : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ twoGenFeasible | IsMinOn (twoGenCost s) twoGenFeasible x}

@[simp, grind =] lemma mem_twoGenPolicy_iff {s : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ twoGenPolicy s ↔ x ∈ twoGenFeasible ∧ IsMinOn (twoGenCost s) twoGenFeasible x := .rfl

private lemma e1_mem_twoGenFeasible : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ twoGenFeasible := by
  rw [twoGenFeasible_eq_simplex]; exact ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩

private lemma e2_mem_twoGenFeasible : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ twoGenFeasible := by
  rw [twoGenFeasible_eq_simplex]; exact ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩

/-- When `s < 1 / 2`, the unique optimal dispatch decision is `(1, 0)`. -/
theorem twoGenPolicy_eq_singleton_fst_of_lt {s : ℝ} (hs : s < 1 / 2) :
    twoGenPolicy s = {(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))} := by
  ext x; rw [mem_twoGenPolicy_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨hx, hmin⟩
    have hle : twoGenCost s x ≤ twoGenCost s !₂[1, 0] := hmin e1_mem_twoGenFeasible
    rw [twoGenCost_eq_of_mem hx, twoGenCost_eq_of_mem e1_mem_twoGenFeasible] at hle
    simp only [Matrix.cons_val_zero] at hle
    have hx0_ge : 1 ≤ x.ofLp 0 := by nlinarith
    rw [twoGenFeasible_eq_simplex] at hx
    have hx0 : x.ofLp 0 = 1 := le_antisymm (by linarith [hx.1 1, hx.2]) hx0_ge
    have hx1 : x.ofLp 1 = 0 := by linarith [hx.2]
    ext i; fin_cases i <;> simp [hx0, hx1]
  · rintro rfl; refine ⟨e1_mem_twoGenFeasible, fun y hy ↦ ?_⟩
    change twoGenCost s !₂[1, 0] ≤ twoGenCost s y
    rw [twoGenCost_eq_of_mem e1_mem_twoGenFeasible, twoGenCost_eq_of_mem hy]
    simp only [Matrix.cons_val_zero]; rw [twoGenFeasible_eq_simplex] at hy
    nlinarith [show y.ofLp 0 ≤ 1 by linarith [hy.1 1, hy.2]]

/-- When `s = 1 / 2`, the optimal dispatch set is the entire simplex `{(t, 1 - t) | t ∈ [0, 1]}`. -/
theorem twoGenPolicy_eq_simplex_of_eq :
    twoGenPolicy (1 / 2) = twoGenFeasible ∧
      twoGenPolicy (1 / 2) = {x | ∃ t ∈ Set.Icc (0 : ℝ) 1, x = !₂[t, 1 - t]} := by
  have h1 : twoGenPolicy (1 / 2) = twoGenFeasible := by
    ext x; rw [mem_twoGenPolicy_iff]; refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
    change twoGenCost (1 / 2) x ≤ twoGenCost (1 / 2) y
    rw [twoGenCost_eq_of_mem hx, twoGenCost_eq_of_mem hy]; linarith
  refine ⟨h1, ?_⟩
  rw [h1, twoGenFeasible_eq_simplex]; ext x; simp only [Set.mem_ofPred_eq, Set.mem_Icc]; constructor
  · rintro ⟨hnn, hsum⟩; refine ⟨x.ofLp 0, ⟨hnn 0, by linarith [hnn 1, hsum]⟩, ?_⟩
    ext i; fin_cases i <;> [rfl; (simp; linarith)]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact ⟨fun i ↦ by fin_cases i <;> simp <;> linarith, by simp⟩

/-- When `1 / 2 < s`, the unique optimal dispatch decision is `(0, 1)`. -/
theorem twoGenPolicy_eq_singleton_snd_of_gt {s : ℝ} (hs : 1 / 2 < s) :
    twoGenPolicy s = {(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))} := by
  ext x; rw [mem_twoGenPolicy_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨hx, hmin⟩
    have hle : twoGenCost s x ≤ twoGenCost s !₂[0, 1] := hmin e2_mem_twoGenFeasible
    rw [twoGenCost_eq_of_mem hx, twoGenCost_eq_of_mem e2_mem_twoGenFeasible] at hle
    simp only [Matrix.cons_val_zero] at hle; rw [twoGenFeasible_eq_simplex] at hx
    have hx0 : x.ofLp 0 = 0 := le_antisymm (by nlinarith) (hx.1 0)
    have hx1 : x.ofLp 1 = 1 := by linarith [hx.2]
    ext i; fin_cases i <;> simp [hx0, hx1]
  · rintro rfl; refine ⟨e2_mem_twoGenFeasible, fun y hy ↦ ?_⟩
    change twoGenCost s !₂[0, 1] ≤ twoGenCost s y
    rw [twoGenCost_eq_of_mem e2_mem_twoGenFeasible, twoGenCost_eq_of_mem hy]
    simp only [Matrix.cons_val_zero]; rw [twoGenFeasible_eq_simplex] at hy; nlinarith [hy.1 0]

/-- Constraint matrix representing the `1`-simplex `Δ₁` in `ℝ²` via `H z - h ∈ ℝ₊⁴`. -/
def twoGenH : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 1], ![1, 1], ![-1, -1]]

/-- Offset vector representing the `1`-simplex `Δ₁` in `ℝ²` via `H z - h ∈ ℝ₊⁴`. -/
def twoGenh : EuclideanSpace ℝ (Fin 4) := !₂[0, 0, 1, -1]

/-- Primitive set representation of the `1`-simplex `Δ₁` in `ℝ²`. -/
def twoGenPrimitiveSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  conicPrimitiveSet twoGenH twoGenh (ProperCone.nonnegOrthant (Fin 4))

/-- The conic primitive set `twoGenPrimitiveSet` coincides with `twoGenFeasible`. -/
theorem twoGenPrimitiveSet_eq_twoGenFeasible : twoGenPrimitiveSet = twoGenFeasible := by
  rw [twoGenPrimitiveSet, twoGenFeasible_eq_simplex]; ext z
  simp only [mem_conicPrimitiveSet_iff, ProperCone.mem_nonnegOrthant_iff, WithLp.ofLp_sub,
    Pi.sub_apply, matMulCLM_ofLp_apply, Fin.sum_univ_two, Set.mem_ofPred_eq]
  constructor
  · intro hz
    have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3
    simp [twoGenH, twoGenh] at h0 h1 h2 h3
    exact ⟨fun i ↦ by fin_cases i <;> dsimp <;> linarith, by linarith⟩
  · rintro ⟨hnn, hsum⟩ i
    have h0 := hnn 0; have h1 := hnn 1
    fin_cases i <;> simp [twoGenH, twoGenh] <;> linarith

/-- Under `A = I` and `b = 0`, `conicConstraint 1 0 twoGenPrimitiveSet x ≤ 0` holds iff
`x ∈ twoGenFeasible`. -/
theorem conicConstraint_twoGen_le_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    conicConstraint (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 twoGenPrimitiveSet x ≤ 0 ↔
      x ∈ twoGenFeasible := by
  have hne : twoGenPrimitiveSet.Nonempty := by
    rw [twoGenPrimitiveSet_eq_twoGenFeasible]; exact ⟨!₂[1, 0], e1_mem_twoGenFeasible⟩
  have hcomp : IsCompact twoGenPrimitiveSet := by
    rw [twoGenPrimitiveSet_eq_twoGenFeasible]; exact isCompact_twoGenFeasible
  rw [conicConstraint_le_zero_iff hne hcomp, twoGenPrimitiveSet_eq_twoGenFeasible]
  simp only [matMulCLM_one, ContinuousLinearMap.coe_id', id_eq, add_zero]
  exact ⟨fun ⟨z, hz, hxz⟩ ↦ hxz ▸ hz, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Exact recovery of `twoGenPolicy s` by the conic hypothesis class with `Z = twoGenPrimitiveSet`,
`A_θ(s) = I`, and `b_θ(s) = 0`. -/
theorem twoGen_exact_recovery (s : ℝ) :
    {x : EuclideanSpace ℝ (Fin 2) |
      conicConstraint (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 twoGenPrimitiveSet x ≤ 0 ∧
        IsMinOn (twoGenCost s)
          {y | conicConstraint (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 twoGenPrimitiveSet y ≤ 0} x} =
      twoGenPolicy s := by
  have hset : {y | conicConstraint (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 twoGenPrimitiveSet y ≤ 0} =
      twoGenFeasible := by ext y; exact conicConstraint_twoGen_le_zero_iff y
  ext x; simp only [Set.mem_ofPred_eq, mem_twoGenPolicy_iff]
  rw [conicConstraint_twoGen_le_zero_iff, hset]

/-- Exact bridge to `forwardArgmin`: the optimal set of `(x, s) ↦ twoGenCost s x` under
`conicConstraint 1 0 twoGenPrimitiveSet` equals `twoGenPolicy s`, and both `predLoss` and
`suboptLoss p` vanish precisely on `twoGenPolicy s`. -/
theorem forwardArgmin_twoGen_eq_twoGenPolicy (s : ℝ) :
    forwardArgmin (fun x s' ↦ twoGenCost s' x)
        (fun x (_ : ℝ) ↦ conicConstraint (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 twoGenPrimitiveSet x) s =
      twoGenPolicy s ∧
    (∀ x : EuclideanSpace ℝ (Fin 2),
      predLoss (fun y s' ↦ twoGenCost s' y)
        (fun y (_ : ℝ) ↦ conicConstraint (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 twoGenPrimitiveSet y)
        x s = 0 ↔ x ∈ twoGenPolicy s) ∧
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : EuclideanSpace ℝ (Fin 2)),
      suboptLoss p (fun y s' ↦ twoGenCost s' y)
        (fun y (_ : ℝ) ↦ conicConstraint (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 twoGenPrimitiveSet y)
        x s = 0 ↔ x ∈ twoGenPolicy s) := by
  have harg : forwardArgmin (fun x s' ↦ twoGenCost s' x)
      (fun x (_ : ℝ) ↦ conicConstraint (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 twoGenPrimitiveSet x) s =
      twoGenPolicy s := by
    rw [← twoGen_exact_recovery s]
    ext x
    simp [mem_forwardArgmin, isMinOn_iff]
  have hf_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ twoGenCost s y) :=
    (continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
      (continuous_const.mul (PiLp.continuous_apply 2 _ 1))
  have hg_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
      conicConstraint (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 twoGenPrimitiveSet y) :=
    continuous_conicConstraint _ _ _
  refine ⟨harg, fun x ↦ ?_, fun p _ x ↦ ?_⟩
  · have hcl : IsClosed (forwardArgmin (fun y s' ↦ twoGenCost s' y)
        (fun y (_ : ℝ) ↦ conicConstraint (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 twoGenPrimitiveSet y)
        s) :=
      isClosed_forwardArgmin_of_continuous hf_cont hg_cont
    rw [predLoss_eq_zero_iff hcl, harg]
  · rw [suboptLoss_eq_zero_iff, harg]

/-- Strictly convex quadratic parametric objective `x ↦ ⟪x, Q x⟫ + ⟪s • a + d, x⟫`. -/
noncomputable def quadCost {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (a d : EuclideanSpace ℝ (Fin n)) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ x (matMulCLM Q x) + inner ℝ (s • a + d) x

lemma quadCost_apply_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadCost Q a 0 s x = inner ℝ x (matMulCLM Q x) + s * inner ℝ a x := by
  simp [quadCost, inner_smul_left]

/-- Positive definiteness of a real matrix `Q` yields a uniform coercivity constant `μ > 0`. -/
theorem exists_pos_mul_norm_sq_le_inner_posDef {n : ℕ} (hn : 0 < n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ∃ μ > 0, ∀ v : EuclideanSpace ℝ (Fin n), μ * ‖v‖ ^ 2 ≤ inner ℝ v (matMulCLM Q v) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by simp [S]⟩
  have hcont : ContinuousOn (fun v : EuclideanSpace ℝ (Fin n) ↦ inner ℝ v (matMulCLM Q v)) S :=
    ((continuous_id : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ v)).inner
      (matMulCLM Q).continuous).continuousOn
  obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
    hS_ne hcont
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have hm : ‖v₀‖ = 1 := by simpa [S] using hv₀
    rw [h0, norm_zero] at hm; exact zero_ne_one hm
  have hpos : 0 < inner ℝ v₀ (matMulCLM Q v₀) := by
    rw [inner_eq_dotProduct, matMulCLM_apply, WithLp.ofLp_toLp]
    simpa using hQ.dotProduct_mulVec_pos (fun h0 ↦ hv₀_ne ((WithLp.equiv 2 _).injective h0))
  refine ⟨inner ℝ v₀ (matMulCLM Q v₀), hpos, fun v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv_ne
  · simp
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hunit : (‖v‖⁻¹ • v) ∈ S := by
      simp [S, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne']
    have hle : inner ℝ v₀ (matMulCLM Q v₀) ≤ inner ℝ (‖v‖⁻¹ • v) (matMulCLM Q (‖v‖⁻¹ • v)) :=
      hmin hunit
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hle
    have hsq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnv
    have hmul : inner ℝ v₀ (matMulCLM Q v₀) * ‖v‖ ^ 2 ≤
        ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * inner ℝ v (matMulCLM Q v))) := by nlinarith
    have hcancel : ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * inner ℝ v (matMulCLM Q v))) =
        inner ℝ v (matMulCLM Q v) := by have := hnv.ne'; field_simp
    linarith

/-- For `Q.PosDef` with coercivity constant `μ`, `-quadCost Q a d s` is `2 * μ`-strongly concave
on `Set.univ`. -/
theorem strongConcaveOn_neg_quadCost {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (a d : EuclideanSpace ℝ (Fin n)) (s : ℝ)
    {μ : ℝ} (hμ_le : ∀ v : EuclideanSpace ℝ (Fin n), μ * ‖v‖ ^ 2 ≤ inner ℝ v (matMulCLM Q v)) :
    StrongConcaveOn univ (2 * μ) (fun x ↦ -quadCost Q a d s x) := by
  refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
  have hsymm : inner ℝ u (matMulCLM Q v) = inner ℝ v (matMulCLM Q u) := by
    rw [inner_matMulCLM_right, show Qᵀ = Q from hQ.isHermitian.eq, real_inner_comm]
  have hlin : inner ℝ (s • a + d) (α • u + β • v) =
      α * inner ℝ (s • a + d) u + β * inner ℝ (s • a + d) v := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  have hquad : inner ℝ (α • u + β • v) (matMulCLM Q (α • u + β • v)) =
      α ^ 2 * inner ℝ u (matMulCLM Q u) + 2 * α * β * inner ℝ u (matMulCLM Q v) +
        β ^ 2 * inner ℝ v (matMulCLM Q v) := by
    rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
    simp_rw [RCLike.conj_to_real, hsymm]; ring
  have hdiff : inner ℝ (u - v) (matMulCLM Q (u - v)) =
      inner ℝ u (matMulCLM Q u) - 2 * inner ℝ u (matMulCLM Q v) +
        inner ℝ v (matMulCLM Q v) := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm]; ring
  have hidentity : α * inner ℝ u (matMulCLM Q u) + β * inner ℝ v (matMulCLM Q v) -
      inner ℝ (α • u + β • v) (matMulCLM Q (α • u + β • v)) =
      α * β * inner ℝ (u - v) (matMulCLM Q (u - v)) := by
    have halg : α * (α + β) * inner ℝ u (matMulCLM Q u) +
          β * (α + β) * inner ℝ v (matMulCLM Q v) -
          (α ^ 2 * inner ℝ u (matMulCLM Q u) + 2 * α * β * inner ℝ u (matMulCLM Q v) +
            β ^ 2 * inner ℝ v (matMulCLM Q v)) =
        α * β * (inner ℝ u (matMulCLM Q u) - 2 * inner ℝ u (matMulCLM Q v) +
          inner ℝ v (matMulCLM Q v)) := by ring
    rwa [hαβ, mul_one, mul_one, ← hquad, ← hdiff] at halg
  have hbound : α * β * (μ * ‖u - v‖ ^ 2) ≤ α * β * inner ℝ (u - v) (matMulCLM Q (u - v)) :=
    mul_le_mul_of_nonneg_left (hμ_le (u - v)) (mul_nonneg hα hβ)
  change α • (-quadCost Q a d s u) + β • (-quadCost Q a d s v) +
      α * β * (2 * μ / 2 * ‖u - v‖ ^ 2) ≤ -(quadCost Q a d s (α • u + β • v))
  simp only [smul_eq_mul, quadCost]; rw [hlin]; linarith

/-- For any `Q.PosDef`, `a`, `d`, and nonempty closed convex `C`, `quadCost Q a d s` admits a
unique minimizer on `C`. -/
theorem existsUnique_isMinOn_quadCost {n : ℕ} (hn : 0 < n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (a d : EuclideanSpace ℝ (Fin n))
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) (s : ℝ) :
    ∃! x, x ∈ C ∧ IsMinOn (quadCost Q a d s) C x := by
  obtain ⟨μ, _, hμ_le⟩ := exists_pos_mul_norm_sq_le_inner_posDef hn hQ
  have hconc : StrongConcaveOn C (2 * μ) (fun x ↦ -quadCost Q a d s x) :=
    ⟨hCconv, fun _ _ _ _ _ _ hα hβ hαβ ↦
      (strongConcaveOn_neg_quadCost hQ a d s hμ_le).2 trivial trivial hα hβ hαβ⟩
  have hcont : ContinuousOn (fun x ↦ -quadCost Q a d s x) C :=
    ((continuous_id.inner (matMulCLM Q).continuous).add
      (continuous_const.inner continuous_id)).neg.continuousOn
  simpa only [isMinOn_iff, isMaxOn_iff, neg_le_neg_iff] using
    Optimization.existsUnique_isMaxOn_of_strongConcaveOn hCne hCclosed hcont hconc (by positivity)

/-- Global Lipschitz stability of the minimizer of `quadCost Q a d s` on any convex set `C`. -/
theorem norm_sub_le_of_isMinOn_quadCost {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (a d : EuclideanSpace ℝ (Fin n))
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCconv : Convex ℝ C) {μ : ℝ} (hμ : 0 < μ)
    (hμ_le : ∀ v : EuclideanSpace ℝ (Fin n), μ * ‖v‖ ^ 2 ≤ inner ℝ v (matMulCLM Q v))
    {s₁ s₂ : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin n)} (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C)
    (hmin₁ : IsMinOn (quadCost Q a d s₁) C u₁) (hmin₂ : IsMinOn (quadCost Q a d s₂) C u₂) :
    ‖u₁ - u₂‖ ≤ (‖a‖ / (2 * μ)) * |s₁ - s₂| := by
  have hc₁ : StrongConcaveOn C (2 * μ) (fun x ↦ -quadCost Q a d s₁ x) :=
    ⟨hCconv, fun _ _ _ _ _ _ hα hβ hαβ ↦
      (strongConcaveOn_neg_quadCost hQ a d s₁ hμ_le).2 trivial trivial hα hβ hαβ⟩
  have hc₂ : StrongConcaveOn C (2 * μ) (fun x ↦ -quadCost Q a d s₂ x) :=
    ⟨hCconv, fun _ _ _ _ _ _ hα hβ hαβ ↦
      (strongConcaveOn_neg_quadCost hQ a d s₂ hμ_le).2 trivial trivial hα hβ hαβ⟩
  have hg₁ := Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
    hc₁ (fun _ hy ↦ neg_le_neg (hmin₁ hy)) hu₁ hu₂
  have hg₂ := Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
    hc₂ (fun _ hy ↦ neg_le_neg (hmin₂ hy)) hu₂ hu₁
  rw [norm_sub_rev u₁ u₂] at hg₂
  have hexp : (-quadCost Q a d s₁ u₁ - -quadCost Q a d s₁ u₂) +
      (-quadCost Q a d s₂ u₂ - -quadCost Q a d s₂ u₁) = (s₁ - s₂) * inner ℝ a (u₂ - u₁) := by
    simp only [quadCost, inner_add_left, inner_smul_left, inner_sub_right]
    simp_rw [RCLike.conj_to_real]; ring
  have hcs : (s₁ - s₂) * inner ℝ a (u₂ - u₁) ≤ |s₁ - s₂| * ‖a‖ * ‖u₂ - u₁‖ := by
    calc (s₁ - s₂) * inner ℝ a (u₂ - u₁) ≤ |(s₁ - s₂) * inner ℝ a (u₂ - u₁)| := le_abs_self _
      _ = |s₁ - s₂| * |inner ℝ a (u₂ - u₁)| := abs_mul _ _
      _ ≤ |s₁ - s₂| * (‖a‖ * ‖u₂ - u₁‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ = |s₁ - s₂| * ‖a‖ * ‖u₂ - u₁‖ := by ring
  by_cases heq : u₁ = u₂
  · simp only [heq, sub_self, norm_zero]
    exact mul_nonneg (div_nonneg (norm_nonneg a) (by positivity)) (abs_nonneg _)
  · have hpos : 0 < ‖u₂ - u₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm heq))
    have hmul : (2 * μ * ‖u₂ - u₁‖) * ‖u₂ - u₁‖ ≤ (|s₁ - s₂| * ‖a‖) * ‖u₂ - u₁‖ := by
      nlinarith [show (2 * μ * ‖u₂ - u₁‖) * ‖u₂ - u₁‖ = 2 * μ * ‖u₂ - u₁‖ ^ 2 by ring]
    have hle := le_of_mul_le_mul_right hmul hpos
    rw [norm_sub_rev u₁ u₂, div_mul_eq_mul_div, le_div_iff₀' (by positivity : 0 < 2 * μ)]
    linarith [show ‖a‖ * |s₁ - s₂| = |s₁ - s₂| * ‖a‖ by ring]

/-- Impossibility of strictly convex quadratic objective learning: for any positive-definite
`Q : Matrix (Fin 2) (Fin 2) ℝ`, any `a d`, and any convex set `C`, no minimizer selector `u`
of `quadCost Q a d s` on `C` can match `twoGenPolicy s` on `[0, 1] \ {1 / 2}`. -/
theorem not_exists_quadCost_minimizer_matching_twoGenPolicy
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef)
    (a d : EuclideanSpace ℝ (Fin 2)) {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hCconv : Convex ℝ C) (u : ℝ → EuclideanSpace ℝ (Fin 2))
    (hu_min : ∀ s ∈ Set.Icc (0 : ℝ) 1, u s ∈ C ∧ IsMinOn (quadCost Q a d s) C (u s))
    (hu_pol : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ≠ 1 / 2 → u s ∈ twoGenPolicy s) : False := by
  obtain ⟨μ, hμ, hμ_le⟩ := exists_pos_mul_norm_sq_le_inner_posDef (n := 2) (by decide) hQ
  let L : ℝ := ‖a‖ / (2 * μ)
  let eps : ℝ := min (1 / 4 : ℝ) (1 / (4 * (L + 1)))
  have hL_nn : 0 ≤ L := div_nonneg (norm_nonneg a) (by positivity)
  have heps_pos : 0 < eps := lt_min (by norm_num) (by positivity)
  have heps_q : eps ≤ 1 / 4 := min_le_left _ _
  have heps_l : eps ≤ 1 / (4 * (L + 1)) := min_le_right _ _
  let s₁ : ℝ := 1 / 2 - eps; let s₂ : ℝ := 1 / 2 + eps
  have hs₁_mem : s₁ ∈ Set.Icc (0 : ℝ) 1 := by dsimp [s₁]; constructor <;> linarith
  have hs₂_mem : s₂ ∈ Set.Icc (0 : ℝ) 1 := by dsimp [s₂]; constructor <;> linarith
  have hs₁_lt : s₁ < 1 / 2 := by dsimp [s₁]; linarith
  have hs₂_gt : 1 / 2 < s₂ := by dsimp [s₂]; linarith
  have hu₁_eq : u s₁ = !₂[1, 0] := by
    have hm := hu_pol s₁ hs₁_mem hs₁_lt.ne
    rwa [twoGenPolicy_eq_singleton_fst_of_lt hs₁_lt, Set.mem_singleton_iff] at hm
  have hu₂_eq : u s₂ = !₂[0, 1] := by
    have hm := hu_pol s₂ hs₂_mem hs₂_gt.ne'
    rwa [twoGenPolicy_eq_singleton_snd_of_gt hs₂_gt, Set.mem_singleton_iff] at hm
  have hdist_lip := norm_sub_le_of_isMinOn_quadCost hQ a d hCconv hμ hμ_le
    (hu_min s₁ hs₁_mem).1 (hu_min s₂ hs₂_mem).1
    (hu_min s₁ hs₁_mem).2 (hu_min s₂ hs₂_mem).2
  have hs_diff : |s₁ - s₂| = 2 * eps := by
    rw [show s₁ - s₂ = -(2 * eps) by dsimp [s₁, s₂]; ring, abs_neg, abs_of_pos (by positivity)]
  have hlip_bd : L * |s₁ - s₂| ≤ 1 / 2 := by
    rw [hs_diff]
    have h1 : L * (2 * eps) ≤ (L + 1) * (2 * eps) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (L + 1) * (2 * eps) ≤ (L + 1) * (2 * (1 / (4 * (L + 1)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heps_l zero_le_two) (by linarith)
    have h3 : (L + 1) * (2 * (1 / (4 * (L + 1)))) = 1 / 2 := by
      have hne : L + 1 ≠ 0 := by linarith
      field_simp; norm_num
    linarith
  have hnorm_sq : ‖u s₁ - u s₂‖ ^ 2 = 2 := by
    rw [hu₁_eq, hu₂_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
  have hle_half : ‖u s₁ - u s₂‖ ≤ 1 / 2 := hdist_lip.trans hlip_bd
  nlinarith [norm_nonneg (u s₁ - u s₂)]

/-- Specialization of `not_exists_quadCost_minimizer_matching_twoGenPolicy` to `d = 0`. -/
theorem not_exists_quadCost_zero_minimizer_matching_twoGenPolicy
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef)
    (a : EuclideanSpace ℝ (Fin 2)) {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hCconv : Convex ℝ C) (u : ℝ → EuclideanSpace ℝ (Fin 2))
    (hu_min : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      u s ∈ C ∧ IsMinOn (fun x ↦ inner ℝ x (matMulCLM Q x) + s * inner ℝ a x) C (u s))
    (hu_pol : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ≠ 1 / 2 → u s ∈ twoGenPolicy s) : False :=
  not_exists_quadCost_minimizer_matching_twoGenPolicy hQ a 0 hCconv u
    (fun s hs ↦ by simpa only [← quadCost_apply_zero] using hu_min s hs) hu_pol

/-- Unconstrained minimizer of `x ↦ ⟪x, Q x⟫ + s * ⟪a, x⟫` for positive-definite `Q`: `x` minimizes
`quadCost Q a 0 s` on `Set.univ` iff `x = -(s / 2) • matMulCLM Q⁻¹ a` (linear in `s`). -/
theorem isMinOn_univ_quadCost_zero_iff {n : ℕ} (hn : 0 < n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (a : EuclideanSpace ℝ (Fin n)) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (quadCost Q a 0 s) Set.univ x ↔ x = -(s / 2) • matMulCLM Q⁻¹ a := by
  obtain ⟨μ, hμ, hμ_le⟩ := exists_pos_mul_norm_sq_le_inner_posDef hn hQ
  let xStar : EuclideanSpace ℝ (Fin n) := -(s / 2) • matMulCLM Q⁻¹ a
  have hQx : matMulCLM Q xStar = -(s / 2) • a := by
    change matMulCLM Q (-(s / 2) • matMulCLM Q⁻¹ a) = -(s / 2) • a
    rw [map_smul, matMulCLM_apply, matMulCLM_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ.det_pos.ne'), Matrix.one_mulVec,
      WithLp.toLp_ofLp]
  have hdiff (y : EuclideanSpace ℝ (Fin n)) :
      quadCost Q a 0 s y - quadCost Q a 0 s xStar =
        inner ℝ (y - xStar) (matMulCLM Q (y - xStar)) := by
    have hsymm : inner ℝ y (matMulCLM Q xStar) = inner ℝ xStar (matMulCLM Q y) := by
      rw [inner_matMulCLM_right, show Qᵀ = Q from hQ.isHermitian.eq, real_inner_comm]
    rw [quadCost_apply_zero, quadCost_apply_zero, map_sub, inner_sub_left, inner_sub_right,
      inner_sub_right, ← hsymm, hQx, show xStar = -(s / 2) • matMulCLM Q⁻¹ a from rfl]
    simp only [inner_smul_right, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm y a, real_inner_comm (matMulCLM Q⁻¹ a) a]
    ring
  constructor
  · intro hmin
    have hle : quadCost Q a 0 s x ≤ quadCost Q a 0 s xStar := hmin trivial
    have hsq : μ * ‖x - xStar‖ ^ 2 ≤ 0 := by linarith [hμ_le (x - xStar), hdiff x]
    have hn0 : ‖x - xStar‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg ‖x - xStar‖]) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn0))
  · rintro rfl y _
    change quadCost Q a 0 s xStar ≤ quadCost Q a 0 s y
    linarith [hdiff y, hμ_le (y - xStar), mul_nonneg hμ.le (sq_nonneg ‖y - xStar‖)]

end TwoGeneratorExample

end Papers.arxiv_2505_15025
