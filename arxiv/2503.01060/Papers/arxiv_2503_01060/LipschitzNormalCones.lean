module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen El Bourkhissi, Ion Necoara,
   "Convergence rates for an inexact linearized ADMM for nonsmooth nonconvex optimization with
   nonlinear equality constraints", arXiv:2503.01060v1, https://arxiv.org/abs/2503.01060v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2503_01060.Defs

import PaperLib.Optimization.VariationalAnalysis.PreimageNormalCone
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Lipschitz Continuity of Bounded Normal-Cone Mappings and Transversality (`arXiv:2503.01060v1`)

Verification that smooth regular zero-level manifolds, the full space `ℝ^p`, affine subspaces,
and unit spheres admit Lipschitz continuous bounded normal-cone mappings in Hausdorff distance
(under both ball truncation and parametric multiplier truncation), together with criteria for
uniform normal-cone transversality (`HasUniformTransversality`).

## Main declarations

- `Papers.arxiv_2503_01060.innerLimitingNormalCone_zeroSet_eq_range_adjoint`:
  limiting normal cone to a regular `C¹` zero-level set equals `range (∇H(y)ᵀ)`.
- `Papers.arxiv_2503_01060.hasLipschitzNormalCone_manifold`,
  `Papers.arxiv_2503_01060.hasLipschitzNormalCone_univ_ball`,
  `Papers.arxiv_2503_01060.innerLimitingNormalCone_affineSubspace_eq_range_transpose`,
  `Papers.arxiv_2503_01060.hasLipschitzNormalCone_affineSubspace_ball`,
  `Papers.arxiv_2503_01060.hasLipschitzNormalCone_affineSubspace_manifold`,
  `Papers.arxiv_2503_01060.hasLipschitzNormalCone_sphere_manifold`,
  `Papers.arxiv_2503_01060.hasLipschitzNormalCone_sphere_ball`:
  Lipschitz continuity of bounded normal-cone mappings for smooth equality manifolds,
  full space, affine subspaces, and spheres.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.hasUniformTransversality_of_Y_eq_univ`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.hasUniformTransversality_of_affineSubspace`:
  uniform normal-cone transversality on `ℝ^p` and affine subspaces.

## Source correspondence

Formalizes Section 2 (`claim1`) and uniform transversality verification for `arXiv:2503.01060v1`
(`revision1.tex`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_01060

open Filter Set
open scoped Topology RealInnerProductSpace
open ConstrainedOptProblem

public section

/-! ### Private Helpers for Manifolds, Affine Subspaces, and Spheres -/

private lemma boundedNormalConeManifold_mem_dist_le {p q : ℕ}
    {H : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)} {LH r : ℝ}
    (hLH : 0 < LH)
    (hLip : ∀ y y', ‖fderiv ℝ H y - fderiv ℝ H y'‖ ≤ LH * ‖y - y'‖)
    {y y' : EuclideanSpace ℝ (Fin p)} {w : EuclideanSpace ℝ (Fin p)}
    (hw : w ∈ boundedNormalConeManifold H r y) :
    ∃ w' ∈ boundedNormalConeManifold H r y', dist w w' ≤ LH * r * ‖y - y'‖ := by
  rw [mem_boundedNormalConeManifold_iff] at hw
  rcases hw with ⟨lam, hlam, rfl⟩
  refine ⟨ContinuousLinearMap.adjoint (fderiv ℝ H y') lam,
    mem_boundedNormalConeManifold_iff.2 ⟨lam, hlam, rfl⟩, ?_⟩
  rw [dist_eq_norm, ← sub_apply, ← map_sub]
  calc ‖ContinuousLinearMap.adjoint (fderiv ℝ H y - fderiv ℝ H y') lam‖
      ≤ ‖ContinuousLinearMap.adjoint (fderiv ℝ H y - fderiv ℝ H y')‖ * ‖lam‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ H y - fderiv ℝ H y'‖ * ‖lam‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ (LH * ‖y - y'‖) * r :=
        mul_le_mul (hLip y y') hlam (norm_nonneg _) (mul_nonneg hLH.le (norm_nonneg _))
    _ = LH * r * ‖y - y'‖ := by ring

private lemma affineSubspace_contDiff {p q : ℕ}
    (A : Matrix (Fin q) (Fin p) ℝ) (b : EuclideanSpace ℝ (Fin q)) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin p) ↦ matrixCLM A z - b) :=
  (matrixCLM A).contDiff.sub contDiff_const

private lemma affineSubspace_fderiv {p q : ℕ}
    (A : Matrix (Fin q) (Fin p) ℝ) (b : EuclideanSpace ℝ (Fin q))
    (z : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin p) ↦ matrixCLM A w - b) z = matrixCLM A := by
  have hraw := (matrixCLM A).hasFDerivAt.fun_sub (hasFDerivAt_const b z)
  have hd : HasFDerivAt (fun w ↦ matrixCLM A w - b) (matrixCLM A) z := by
    simpa only [sub_zero] using hraw
  exact hd.fderiv

private noncomputable def sphereMap (p : ℕ) (y : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(‖y‖ ^ 2 - 1) / 2]

private noncomputable def sphereDerivCLM {p : ℕ} (y : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight (innerSL ℝ y) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma hasFDerivAt_sphereMap {p : ℕ} (y : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (sphereMap p) (sphereDerivCLM y) y := by
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin p) ↦ (‖z‖ ^ 2 - 1) / 2)
      (innerSL ℝ y) y := by
    have hnorm := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    have hfun : (fun z : EuclideanSpace ℝ (Fin p) ↦ (‖z‖ ^ 2 - 1) / 2) =
        fun z ↦ (1 / 2 : ℝ) * (‖z‖ ^ 2 - 1) := by
      ext z; ring
    rw [hfun]
    have hraw := (hnorm.sub_const (1 : ℝ)).const_mul (1 / 2 : ℝ)
    refine hraw.congr_fderiv ?_
    ext v
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, smul_eq_mul]
    ring
  have heq : sphereMap p = fun z ↦ ((‖z‖ ^ 2 - 1) / 2) • EuclideanSpace.single (0 : Fin 1) 1 := by
    ext z i
    fin_cases i
    simp [sphereMap]
  rw [heq]
  exact hsq.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma adjoint_sphereDerivCLM {p : ℕ} (y : EuclideanSpace ℝ (Fin p))
    (lam : EuclideanSpace ℝ (Fin 1)) :
    ContinuousLinearMap.adjoint (sphereDerivCLM y) lam = (lam 0) • y := by
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, inner_smul_left, conj_trivial]
  change ⟪lam, ⟪y, v⟫ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫ = lam 0 * ⟪y, v⟫
  rw [inner_smul_right, EuclideanSpace.inner_single_right]
  simp [mul_comm]

private lemma contDiff_sphereMap (p : ℕ) : ContDiff ℝ 1 (sphereMap p) := by
  have heq : sphereMap p = fun z ↦ ((1 / 2 : ℝ) * (⟪z, z⟫ - 1)) •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext z i
    fin_cases i
    simp [sphereMap]
    ring
  rw [heq]
  exact (contDiff_const.mul ((contDiff_id.inner ℝ contDiff_id).sub contDiff_const)).smul
    contDiff_const

private lemma norm_fderiv_sphereMap_sub_le {p : ℕ} (y y' : EuclideanSpace ℝ (Fin p)) :
    ‖fderiv ℝ (sphereMap p) y - fderiv ℝ (sphereMap p) y'‖ ≤ 1 * ‖y - y'‖ := by
  rw [(hasFDerivAt_sphereMap y).fderiv, (hasFDerivAt_sphereMap y').fderiv, one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  change ‖⟪y, v⟫ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) -
      ⟪y', v⟫ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ≤ ‖y - y'‖ * ‖v‖
  rw [← sub_smul, ← inner_sub_left, norm_smul, Real.norm_eq_abs,
    PiLp.norm_single, Real.norm_of_nonneg zero_le_one, mul_one]
  exact abs_real_inner_le_norm (y - y') v

private lemma sphereSet_eq_zeroSet (p : ℕ) :
    {y : EuclideanSpace ℝ (Fin p) | ‖y‖ ^ 2 - 1 = 0} = {y | sphereMap p y = 0} := by
  ext y
  constructor
  · intro hy
    rw [Set.mem_ofPred_eq] at hy
    ext i
    fin_cases i
    simp [sphereMap, hy]
  · intro hy
    rw [Set.mem_ofPred_eq] at hy
    have h0 : sphereMap p y 0 = 0 := by rw [hy]; rfl
    simp only [sphereMap, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
    rw [Set.mem_ofPred_eq]
    linarith

private lemma surjective_fderiv_sphereMap {p : ℕ} {y : EuclideanSpace ℝ (Fin p)}
    (hy : ‖y‖ ^ 2 - 1 = 0) : Function.Surjective (fderiv ℝ (sphereMap p) y) := by
  have hnorm : ‖y‖ ^ 2 = 1 := sub_eq_zero.1 hy
  rw [(hasFDerivAt_sphereMap y).fderiv]
  intro z
  refine ⟨(z 0) • y, ?_⟩
  ext i
  fin_cases i
  change (⟪y, (z 0) • y⟫ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = z 0
  rw [inner_smul_right, real_inner_self_eq_norm_sq, hnorm, mul_one]
  simp

private lemma norm_eucl1_eq_abs (lam : EuclideanSpace ℝ (Fin 1)) : ‖lam‖ = |lam 0| := by
  have hsq : ‖lam‖ ^ 2 = |lam 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  nlinarith [norm_nonneg lam, abs_nonneg (lam 0)]

/-! ### Sets with Lipschitz Continuous Normal Cones -/

/-- For a regular zero-level set `Y = {y | H y = 0}` of a `C¹` map `H : ℝ^p → ℝ^q` with
surjective Jacobian at `y ∈ Y`, the limiting normal cone equals `range (∇H(y)ᵀ)`. -/
theorem innerLimitingNormalCone_zeroSet_eq_range_adjoint {p q : ℕ}
    {H : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    {y : EuclideanSpace ℝ (Fin p)}
    (hH : ContDiffAt ℝ 1 H y) (hy : H y = 0)
    (hsurj : Function.Surjective (fderiv ℝ H y)) :
    VariationalAnalysis.innerLimitingNormalCone {z | H z = 0} y =
      Set.range (ContinuousLinearMap.adjoint (fderiv ℝ H y)) := by
  have hpre := VariationalAnalysis.innerLimitingNormalCone_preimage_eq_of_contDiffAt_surjective
    (S := ({0} : Set (EuclideanSpace ℝ (Fin q)))) hH hy
    ⟨Set.univ, Filter.univ_mem, by simp⟩ hsurj
  simpa [Set.preimage, hy, VariationalAnalysis.innerLimitingNormalCone_singleton_self,
    Set.image_univ] using hpre

/-- For `Y = {y | H y = 0}` where `H : ℝ^p → ℝ^q` is `C¹` with `L_H`-Lipschitz Jacobian and
surjective Jacobian on `Y`, the parametric bounded normal-cone mapping
`boundedNormalConeManifold H r` is `(L_H * r)`-Lipschitz in Hausdorff distance for any `r > 0`. -/
theorem hasLipschitzNormalCone_manifold {p q : ℕ}
    {H : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)} {LH r : ℝ}
    (hH : ContDiff ℝ 1 H) (hLH : 0 < LH)
    (hLip : ∀ y y', ‖fderiv ℝ H y - fderiv ℝ H y'‖ ≤ LH * ‖y - y'‖)
    (hsurj : ∀ y ∈ {z | H z = 0}, Function.Surjective (fderiv ℝ H y))
    (hr : 0 < r) :
    HasLipschitzNormalCone {z | H z = 0} (boundedNormalConeManifold H r) (LH * r) := by
  rw [hasLipschitzNormalCone_iff]
  refine ⟨mul_pos hLH hr, ?_, ?_⟩
  · intro y hy
    have hN := innerLimitingNormalCone_zeroSet_eq_range_adjoint hH.contDiffAt hy (hsurj y hy)
    refine ⟨⟨0, mem_boundedNormalConeManifold_iff.2 ⟨0, norm_zero.le.trans hr.le, map_zero _⟩⟩,
      ?_, ?_⟩
    · rw [boundedNormalConeManifold_def]
      exact ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin q)) r).image
        (ContinuousLinearMap.adjoint (fderiv ℝ H y)).continuous).isBounded
    · intro w hw
      rw [mem_boundedNormalConeManifold_iff] at hw
      rcases hw with ⟨lam, _, rfl⟩
      rw [hN]
      exact ⟨lam, rfl⟩
  · intro y _ y' _
    have hC_nn : 0 ≤ LH * r * ‖y - y'‖ := by positivity
    refine Metric.hausdorffDist_le_of_mem_dist hC_nn ?_ ?_
    · intro w hw
      exact boundedNormalConeManifold_mem_dist_le hLH hLip hw
    · intro w hw
      obtain ⟨w', hw', hdist⟩ := boundedNormalConeManifold_mem_dist_le hLH hLip hw
      exact ⟨w', hw', by rwa [norm_sub_rev] at hdist⟩

/-- The full space `ℝ^p` (`Set.univ`) satisfies `HasLipschitzNormalCone` for
`boundedNormalConeBall Set.univ r` with any `r ≥ 0` and `κ > 0`. -/
theorem hasLipschitzNormalCone_univ_ball {p : ℕ} {r κ : ℝ} (hr : 0 ≤ r) (hκ : 0 < κ) :
    HasLipschitzNormalCone (Set.univ : Set (EuclideanSpace ℝ (Fin p)))
      (boundedNormalConeBall Set.univ r) κ := by
  have hconst : ∀ y : EuclideanSpace ℝ (Fin p),
      boundedNormalConeBall (Set.univ : Set (EuclideanSpace ℝ (Fin p))) r y = {0} := fun y ↦ by
    ext w
    simp only [mem_boundedNormalConeBall_iff, VariationalAnalysis.innerLimitingNormalCone_univ,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨hw, _⟩ ↦ hw, fun hw ↦ ⟨hw, by simpa [hw] using hr⟩⟩
  rw [hasLipschitzNormalCone_iff]
  refine ⟨hκ, fun y _ ↦ ?_, fun y _ y' _ ↦ ?_⟩
  · rw [hconst y]
    exact ⟨Set.singleton_nonempty 0, Bornology.isBounded_singleton, fun w hw ↦ by
      rw [VariationalAnalysis.innerLimitingNormalCone_univ]; exact hw⟩
  · rw [hconst y, hconst y', Metric.hausdorffDist_self_zero]
    positivity

/-- The limiting normal cone to any affine subspace `{y | A y = b}` at any point equals
`range (Aᵀ)`. -/
theorem innerLimitingNormalCone_affineSubspace_eq_range_transpose {p q : ℕ}
    (A : Matrix (Fin q) (Fin p) ℝ) (b : EuclideanSpace ℝ (Fin q))
    {y : EuclideanSpace ℝ (Fin p)} (hy : matrixCLM A y = b) :
    VariationalAnalysis.innerLimitingNormalCone {z | matrixCLM A z = b} y =
      Set.range (matrixCLM A.transpose) := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin p)) := LinearMap.ker (matrixCLM A).toLinearMap
  have hfre_eq : ∀ {u w : EuclideanSpace ℝ (Fin p)}, matrixCLM A u = b →
      (w ∈ VariationalAnalysis.innerFrechetNormalCone {z | matrixCLM A z = b} u ↔ w ∈ Wᗮ) := by
    intro u w hu
    have hsub_zero :
        w ∈ VariationalAnalysis.innerFrechetNormalCone (W : Set (EuclideanSpace ℝ (Fin p))) 0 ↔
          w ∈ Wᗮ := by
      rw [VariationalAnalysis.mem_innerFrechetNormalCone_submodule_iff]
      exact and_iff_right W.zero_mem
    rw [← hsub_zero, VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos,
      VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
    constructor
    · rintro ⟨_, h⟩
      refine ⟨W.zero_mem, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hball⟩ := h ε hε
      refine ⟨δ, hδ, fun d hd hdn ↦ ?_⟩
      have hud : matrixCLM A (u + d) = b := by
        have hAd : matrixCLM A d = 0 := hd
        rw [map_add, hu, hAd, add_zero]
      have h1 := hball (u + d) hud (by simpa [sub_zero, add_sub_cancel_left] using hdn)
      simpa [sub_zero, add_sub_cancel_left] using h1
    · rintro ⟨_, h⟩
      refine ⟨hu, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hball⟩ := h ε hε
      refine ⟨δ, hδ, fun z hz hzn ↦ ?_⟩
      have hzu : z - u ∈ W := by
        change matrixCLM A (z - u) = 0
        rw [map_sub, hz, hu, sub_self]
      have h1 := hball (z - u) hzu (by simpa [sub_zero] using hzn)
      simpa [sub_zero] using h1
  have hN_orth : VariationalAnalysis.innerLimitingNormalCone {z | matrixCLM A z = b} y =
      (Wᗮ : Set (EuclideanSpace ℝ (Fin p))) := by
    ext v
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq]
    constructor
    · rintro ⟨u, w, hu_mem, _, hw_lim, hw_fre⟩
      have hW_orth_eq : (Wᗮ : Set (EuclideanSpace ℝ (Fin p))) =
          VariationalAnalysis.innerFrechetNormalCone (W : Set (EuclideanSpace ℝ (Fin p))) 0 := by
        ext z
        rw [SetLike.mem_coe, VariationalAnalysis.mem_innerFrechetNormalCone_submodule_iff]
        exact (and_iff_right W.zero_mem).symm
      rw [hW_orth_eq]
      exact (VariationalAnalysis.isClosed_innerFrechetNormalCone (W : Set _) 0).mem_of_tendsto
        hw_lim (Eventually.of_forall fun k ↦ by
          rw [← hW_orth_eq]
          exact (hfre_eq (hu_mem k)).1 (hw_fre k))
    · intro hv
      exact ⟨fun _ ↦ y, fun _ ↦ v, fun _ ↦ hy, tendsto_const_nhds, tendsto_const_nhds,
        fun _ ↦ (hfre_eq hy).2 hv⟩
  have hadj_lin : ∀ lam : EuclideanSpace ℝ (Fin q),
      (matrixCLM A).toLinearMap.adjoint lam = matrixCLM A.transpose lam := fun lam ↦ by
    apply ext_inner_left ℝ
    intro z
    rw [LinearMap.adjoint_inner_right, ← adjoint_matrixCLM,
      ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [hN_orth, LinearMap.orthogonal_ker]
  ext v
  simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_range, hadj_lin]

/-- Any affine subspace `{y | A y = b}` satisfies `HasLipschitzNormalCone` for
`boundedNormalConeBall` for any `r ≥ 0` and `κ > 0`. -/
theorem hasLipschitzNormalCone_affineSubspace_ball {p q : ℕ}
    (A : Matrix (Fin q) (Fin p) ℝ) (b : EuclideanSpace ℝ (Fin q))
    {r κ : ℝ} (hr : 0 ≤ r) (hκ : 0 < κ) :
    HasLipschitzNormalCone {z | matrixCLM A z = b}
      (boundedNormalConeBall {z | matrixCLM A z = b} r) κ := by
  let Y : Set (EuclideanSpace ℝ (Fin p)) := {z | matrixCLM A z = b}
  have hconst : ∀ y ∈ Y, boundedNormalConeBall Y r y =
      Set.range (matrixCLM A.transpose) ∩ Metric.closedBall 0 r := fun y hy ↦ by
    rw [boundedNormalConeBall_def, innerLimitingNormalCone_affineSubspace_eq_range_transpose A b hy]
  rw [hasLipschitzNormalCone_iff]
  refine ⟨hκ, fun y hy ↦ ?_, fun y hy y' hy' ↦ ?_⟩
  · refine ⟨⟨0, ?_⟩, ?_, fun w hw ↦ by
      rw [boundedNormalConeBall_def] at hw; exact hw.1⟩
    · rw [hconst y hy]
      exact ⟨⟨0, map_zero _⟩, by simp [Metric.mem_closedBall, hr]⟩
    · rw [hconst y hy]
      exact Metric.isBounded_closedBall.subset Set.inter_subset_right
  · rw [hconst y hy, hconst y' hy', Metric.hausdorffDist_self_zero]
    positivity

/-- Any affine subspace `{y | A y = b}` satisfies `HasLipschitzNormalCone` for
`boundedNormalConeManifold` with `H(y) = A y - b` for any `r > 0` and `κ > 0`. -/
theorem hasLipschitzNormalCone_affineSubspace_manifold {p q : ℕ}
    (A : Matrix (Fin q) (Fin p) ℝ) (b : EuclideanSpace ℝ (Fin q))
    {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) :
    HasLipschitzNormalCone {z | matrixCLM A z = b}
      (boundedNormalConeManifold (fun z ↦ matrixCLM A z - b) r) κ := by
  let Y : Set (EuclideanSpace ℝ (Fin p)) := {z | matrixCLM A z = b}
  have hconst : ∀ y : EuclideanSpace ℝ (Fin p),
      boundedNormalConeManifold (fun z ↦ matrixCLM A z - b) r y =
        matrixCLM A.transpose '' Metric.closedBall 0 r := fun y ↦ by
    rw [boundedNormalConeManifold_def, affineSubspace_fderiv A b y, adjoint_matrixCLM]
  rw [hasLipschitzNormalCone_iff]
  refine ⟨hκ, fun y hy ↦ ?_, fun y _ y' _ ↦ ?_⟩
  · rw [hconst y]
    refine ⟨⟨0, 0, by simp [Metric.mem_closedBall, hr.le], map_zero _⟩, ?_, ?_⟩
    · exact ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin q)) r).image
        (matrixCLM A.transpose).continuous).isBounded
    · rw [innerLimitingNormalCone_affineSubspace_eq_range_transpose A b hy]
      exact Set.image_subset_range _ _
  · rw [hconst y, hconst y', Metric.hausdorffDist_self_zero]
    positivity

/-- The unit sphere `{y | ‖y‖² - 1 = 0}` satisfies `HasLipschitzNormalCone` for
`boundedNormalConeManifold` with `H(y) = (‖y‖² - 1)/2` and constant `r`, for any `r > 0`. -/
theorem hasLipschitzNormalCone_sphere_manifold {p : ℕ} {r : ℝ} (hr : 0 < r) :
    HasLipschitzNormalCone {y : EuclideanSpace ℝ (Fin p) | ‖y‖ ^ 2 - 1 = 0}
      (boundedNormalConeManifold (fun y ↦ WithLp.toLp 2 ![(‖y‖ ^ 2 - 1) / 2]) r) r := by
  have hset := sphereSet_eq_zeroSet p
  have hsurj : ∀ y ∈ {z | sphereMap p z = 0}, Function.Surjective (fderiv ℝ (sphereMap p) y) := by
    intro y hy
    have hy' : y ∈ {z : EuclideanSpace ℝ (Fin p) | ‖z‖ ^ 2 - 1 = 0} := hset.symm ▸ hy
    rw [Set.mem_ofPred_eq] at hy'
    exact surjective_fderiv_sphereMap hy'
  have hman := hasLipschitzNormalCone_manifold (H := sphereMap p) (LH := 1) (r := r)
    (contDiff_sphereMap p) zero_lt_one norm_fderiv_sphereMap_sub_le hsurj hr
  rw [one_mul, ← hset] at hman
  exact hman

/-- The unit sphere `{y | ‖y‖² - 1 = 0}` satisfies `HasLipschitzNormalCone` for
`boundedNormalConeBall` with constant `r`, for any `r > 0`. -/
theorem hasLipschitzNormalCone_sphere_ball {p : ℕ} {r : ℝ} (hr : 0 < r) :
    HasLipschitzNormalCone {y : EuclideanSpace ℝ (Fin p) | ‖y‖ ^ 2 - 1 = 0}
      (boundedNormalConeBall {y : EuclideanSpace ℝ (Fin p) | ‖y‖ ^ 2 - 1 = 0} r) r := by
  let Y : Set (EuclideanSpace ℝ (Fin p)) := {y | ‖y‖ ^ 2 - 1 = 0}
  have hset : Y = {y | sphereMap p y = 0} := sphereSet_eq_zeroSet p
  have heq_on : ∀ y ∈ Y,
      boundedNormalConeBall Y r y = boundedNormalConeManifold (sphereMap p) r y := by
    intro y hy
    have hnorm : ‖y‖ = 1 := by
      have hsq : ‖y‖ ^ 2 = 1 := sub_eq_zero.1 hy
      nlinarith [norm_nonneg y]
    have hsurj_y : Function.Surjective (fderiv ℝ (sphereMap p) y) :=
      surjective_fderiv_sphereMap hy
    have hN : VariationalAnalysis.innerLimitingNormalCone Y y =
        Set.range (ContinuousLinearMap.adjoint (fderiv ℝ (sphereMap p) y)) := by
      have hy0 : y ∈ {z | sphereMap p z = 0} := hset ▸ hy
      rw [Set.mem_ofPred_eq] at hy0
      rw [hset]
      exact innerLimitingNormalCone_zeroSet_eq_range_adjoint (contDiff_sphereMap p).contDiffAt
        hy0 hsurj_y
    ext w
    rw [mem_boundedNormalConeBall_iff, mem_boundedNormalConeManifold_iff, hN]
    constructor
    · rintro ⟨⟨lam, rfl⟩, hw_le⟩
      refine ⟨lam, ?_, rfl⟩
      rw [(hasFDerivAt_sphereMap y).fderiv, adjoint_sphereDerivCLM, norm_smul,
        Real.norm_eq_abs, hnorm, mul_one] at hw_le
      rwa [norm_eucl1_eq_abs]
    · rintro ⟨lam, hlam_le, rfl⟩
      refine ⟨⟨lam, rfl⟩, ?_⟩
      rw [(hasFDerivAt_sphereMap y).fderiv, adjoint_sphereDerivCLM, norm_smul,
        Real.norm_eq_abs, hnorm, mul_one]
      rwa [← norm_eucl1_eq_abs]
  have hman := hasLipschitzNormalCone_sphere_manifold (p := p) hr
  rw [hasLipschitzNormalCone_iff] at hman ⊢
  refine ⟨hman.1, fun y hy ↦ ?_, fun y hy y' hy' ↦ ?_⟩
  · rw [heq_on y hy]; exact hman.2.1 y hy
  · rw [heq_on y hy, heq_on y' hy']; exact hman.2.2 y hy y' hy'

/-! ### Uniform Normal-Cone Transversality Criteria -/

namespace ConstrainedOptProblem

variable {n p m : ℕ} (P : ConstrainedOptProblem n p m)

/-- When `Y = ℝ^p` (`Set.univ`), uniform normal-cone transversality holds automatically with any
`0 < σ ≤ σ_min(G)`. -/
theorem hasUniformTransversality_of_Y_eq_univ
    {Sy : Set (EuclideanSpace ℝ (Fin p))} {σ : ℝ}
    (hY : P.Y = Set.univ) (hσ : 0 < σ) (hσ_le : σ ≤ P.G.transpose.minSingularValue) :
    P.HasUniformTransversality Sy σ := by
  rw [hasUniformTransversality_iff]
  refine ⟨hσ, fun y _ lam v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  rw [hY, VariationalAnalysis.innerLimitingNormalCone_univ, Set.mem_singleton_iff] at hv₁ hv₂
  rw [hv₁, hv₂, sub_self, add_zero, matrixCLM_apply]
  exact (mul_le_mul_of_nonneg_right hσ_le (norm_nonneg lam)).trans
    (Matrix.minSingularValue_mul_norm_le P.G.transpose lam)

/-- When `Y = {y | A y = b}` is an affine subspace, uniform normal-cone transversality holds
whenever `σ ‖λ‖ ≤ ‖Gᵀ λ + Aᵀ μ‖` for all `λ, μ`. -/
theorem hasUniformTransversality_of_affineSubspace {q : ℕ}
    {Sy : Set (EuclideanSpace ℝ (Fin p))} {σ : ℝ}
    (A : Matrix (Fin q) (Fin p) ℝ) (b : EuclideanSpace ℝ (Fin q))
    (hY : P.Y = {z | matrixCLM A z = b}) (hσ : 0 < σ)
    (hbd : ∀ (lam : EuclideanSpace ℝ (Fin m)) (μ : EuclideanSpace ℝ (Fin q)),
      σ * ‖lam‖ ≤ ‖matrixCLM P.G.transpose lam + matrixCLM A.transpose μ‖) :
    P.HasUniformTransversality Sy σ := by
  rw [hasUniformTransversality_iff]
  refine ⟨hσ, fun y _ lam v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  have hY_closed : IsClosed P.Y := by
    rw [hY]
    exact isClosed_eq (matrixCLM A).continuous continuous_const
  have hyY : y ∈ P.Y :=
    VariationalAnalysis.mem_of_isClosed_of_nonempty_limitingNormalCone hY_closed
      ⟨innerSL ℝ v₁, hv₁⟩
  rw [hY] at hyY hv₁ hv₂
  rw [innerLimitingNormalCone_affineSubspace_eq_range_transpose A b hyY] at hv₁ hv₂
  obtain ⟨μ₁, rfl⟩ := hv₁
  obtain ⟨μ₂, rfl⟩ := hv₂
  rw [← map_sub]
  exact hbd lam (μ₁ - μ₂)

end ConstrainedOptProblem

end

end Papers.arxiv_2503_01060
