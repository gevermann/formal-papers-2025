module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Haddad, C. Hugo Jiménez, Rafael
   Villa, "Centroids of sections of convex bodies and Lusternik-Schnirelmann category",
   arXiv:2511.22393 (v1), https://arxiv.org/abs/2511.22393v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2511_22393.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Regularity and Gradients of Halfspace and Capped Volumes for `arXiv:2511.22393v1`

This module establishes the differentiability, `C^1` regularity, and Euclidean and spherical
gradient formulas for the halfspace slice volume `V(t, x) = vol_n({y ∈ K : ⟪y, x⟫ ≥ t})` and the
capped volume functional `V_{K, h}(v) = V(h(v), v)` under standard Lean axioms for Julian Haddad,
C. Hugo Jiménez, and Rafael Villa, *"Centroids of sections of convex bodies and
Lusternik-Schnirelmann category"* (`arXiv:2511.22393v1`).

## Main declarations

* `halfspaceVolume`, `cappedVolume`: upper halfspace slice volume `V(t, x)` and capped halfspace
  volume `V_{K, h}(v)` on `S^{n-1}`, with homogeneity and antipodal-symmetry identities.
* `inter_interior_hyperplane_nonempty_iff_of_isConvexBody`,
  `inter_interior_hyperplane_supportFun_nonempty`,
  `halfspaceVolume_supportFun_pos_and_lt`,
  `cappedVolume_supportFun_pos_and_lt`,
  `sectionVolume_inter_hyperplane_supportFun_pos`: equivalence between non-degenerate halfspace
  volume `0 < V(t, x) < vol_n(K)` and interior hyperplane intersection, specialized to supporting
  hyperplanes of a convex body `L ⊆ interior K`.
* `halfspaceInteriorDomain`, `isOpen_halfspaceInteriorDomain_of_isConvexBody`,
  `hasFDerivAt_halfspaceVolume_of_isConvexBody`, `contDiffOn_halfspaceVolume_of_isConvexBody`,
  `hasDerivAt_halfspaceVolume_left_of_isConvexBody`,
  `hasGradientAt_halfspaceVolume_right_of_isConvexBody`,
  `gradient_halfspaceVolume_right_of_isConvexBody`,
  `sphereGradient_halfspaceVolume_right_of_isConvexBody`: openness of the non-degenerate slice
  domain, `C^1` regularity of `V(t, x)`, partial `t`-derivative `-vol_{n-1}(K ∩ H_{t, x})`, and
  directional gradient `∫_{K ∩ H_{t, x}} z dμHE[n - 1]`.
* `isSphereC1_cappedVolume_of_isConvexBody`, `sphereGradient_cappedVolume_of_isConvexBody`: `C^1`
  regularity and Riemannian gradient formula on `S^{n-1}` for `V_{K, h}(v)`.

## Source correspondence

* Section 1 (`main_2.tex`, lines 177–260): `C^1` regularity and
  partial derivatives of `V(t, x)` on `{(t, x) : 0 < V(t, x) < vol_n(K)}`.
* Section 1 (`main_2.tex`, lines 263–270): `C^1` regularity and
  spherical gradient of `V_{K, h}(v) = vol_n({x ∈ K : ⟪x, v⟫ ≥ h(v)})`.

## Formalization notes

* In `\label{lem_differentiability}` (`main_2.tex`, line 186), the displayed partial derivative
  with respect to `t` of `V(t, x) = vol_n({y ∈ K : ⟪y, x⟫ ≥ t})` omits a minus sign and should
  read `∂V/∂t (t, x) = -vol_{n-1}(K ∩ H_{t, x})`, matching the first-order expansion in the proof
  (`main_2.tex`, line 252) and the chain-rule sign in `\label{cor_derivative}` (`main_2.tex`,
  line 269). This is formalized with the minus sign in
  `hasDerivAt_halfspaceVolume_left_of_isConvexBody` and witnessed by
  `not_hasDerivAt_halfspaceVolume_left_pos_of_isConvexBody`.
* In `\label{cor_derivative}` (`main_2.tex`, lines 264–270), `C^1` regularity of `V_{K, h}` on
  `S^{n-1}` requires the interior-slice condition `∀ v ∈ S^{n-1}, 0 < V_{K, h}(v) < vol_n(K)` from
  `\label{lem_differentiability}` (and does not require positivity `h > 0`), formalized in
  `isSphereC1_cappedVolume_of_isConvexBody` and `sphereGradient_cappedVolume_of_isConvexBody`.
-/

public section

open Convex MeasureTheory Metric Set Filter
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2511_22393

/-! ### Halfspace volume and capped volume -/

section HalfspaceDefs

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

/-- The upper halfspace slice volume `V(t, x) = vol_n({y ∈ K : ⟪y, x⟫ ≥ t})` of `K ⊆ ℝⁿ`. -/
noncomputable def halfspaceVolume {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  volume.real {y ∈ K | t ≤ ⟪y, x⟫}

/-- Definitional unfolding of `halfspaceVolume`. -/
theorem halfspaceVolume_def (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    halfspaceVolume K t x = volume.real {y ∈ K | t ≤ ⟪y, x⟫} := by rfl

/-- Expression for `halfspaceVolume K t x` with `x` in the first inner-product slot. -/
theorem halfspaceVolume_inner_comm (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    halfspaceVolume K t x = volume.real {y ∈ K | t ≤ ⟪x, y⟫} := by
  simp_rw [halfspaceVolume_def, real_inner_comm]

/-- Simultaneous negation of the set `K` and direction `x` preserves `halfspaceVolume`. -/
@[simp]
theorem halfspaceVolume_neg (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    halfspaceVolume (-K) t (-x) = halfspaceVolume K t x := by
  have hmp : MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      volume volume := Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (Neg.neg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    (Homeomorph.neg (EuclideanSpace ℝ (Fin n))).measurableEmbedding
  have hpre : {y ∈ -K | t ≤ ⟪y, -x⟫} =
      (Neg.neg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹'
        {y ∈ K | t ≤ ⟪y, x⟫} := by
    ext y
    simp [Set.mem_neg, inner_neg_left, inner_neg_right]
  simp only [halfspaceVolume_def, measureReal_def, hpre]
  congr 1
  exact hmp.measure_preimage_emb hemb _

/-- Simultaneous positive scaling of `t` and `x` leaves `halfspaceVolume` invariant. -/
theorem halfspaceVolume_smul_pos (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    halfspaceVolume K (r * t) (r • x) = halfspaceVolume K t x := by
  simp only [halfspaceVolume_def]
  congr 1
  ext y
  simp [inner_smul_right, mul_le_mul_iff_right₀ hr]

/-- `halfspaceVolume` is always nonnegative. -/
theorem halfspaceVolume_nonneg (K : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ halfspaceVolume K t x :=
  measureReal_nonneg

/-- For a convex body `K`, `halfspaceVolume K t x` is bounded above by `vol_n(K)`. -/
theorem halfspaceVolume_le_volume_of_isConvexBody (hK : IsConvexBody K) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : halfspaceVolume K t x ≤ volume.real K :=
  measureReal_mono (sep_subset K _) hK.volume_ne_top

/-- The capped halfspace volume `V_{K, h}(v) = V(h(v), v)` along `h : S^{n-1} → ℝ`. -/
noncomputable def cappedVolume {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  halfspaceVolume K (h v) v

/-- Definitional unfolding of `cappedVolume`. -/
theorem cappedVolume_def (K : Set (EuclideanSpace ℝ (Fin n)))
    (h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    cappedVolume K h v = halfspaceVolume K (h v) v := by rfl

/-- When `-K = K` and `h : S^{n-1} → ℝ` is even, `cappedVolume K h` is an even function on
`S^{n-1}`. -/
theorem cappedVolume_neg_of_even (hK : -K = K)
    {h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hh : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h (-v) = h v)
    (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    cappedVolume K h (-v) = cappedVolume K h v := by
  rw [cappedVolume_def, cappedVolume_def, hh v]
  change halfspaceVolume K (h v) (-(v : EuclideanSpace ℝ (Fin n))) = halfspaceVolume K (h v) v
  nth_rw 1 [← hK]
  exact halfspaceVolume_neg K (h v) v

end HalfspaceDefs

/-! ### Interior-slice characterizations -/

section InteriorSlice

variable {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}

private theorem measurableSet_halfspaceSlice (hK : IsConvexBody K) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : MeasurableSet {y ∈ K | t ≤ ⟪y, x⟫} := by
  change MeasurableSet (K ∩ {y | t ≤ ⟪y, x⟫})
  exact hK.measurableSet.inter
    (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet

private theorem volume_hyperplane_eq_zero (t : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    volume (hyperplane t x) = 0 := by
  obtain ⟨A, hA_eq, -, hcoatom⟩ :=
    (isAffineHyperplane_def (hyperplane t x)).mp (isAffineHyperplane_hyperplane t hx)
  have hA_ne : A ≠ ⊤ := fun htop ↦ hcoatom.1 (by simp [htop])
  rw [← hA_eq]
  exact Measure.addHaar_affineSubspace volume A hA_ne

/-- For a convex body `K ⊆ ℝⁿ` and a unit vector `x`, `hyperplane t x` intersects `interior K` if
and only if `0 < halfspaceVolume K t x < vol_n(K)`. -/
theorem inter_interior_hyperplane_nonempty_iff_of_isConvexBody (hK : IsConvexBody K) {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    (interior K ∩ hyperplane t x).Nonempty ↔
      0 < halfspaceVolume K t x ∧ halfspaceVolume K t x < volume.real K := by
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have hslice_lt : volume {y ∈ K | t ≤ ⟪y, x⟫} < ∞ :=
    lt_of_le_of_lt (measure_mono (sep_subset K _)) hK.volume_ne_top.lt_top
  constructor
  · rintro ⟨z, hz_int, hz_hyp⟩
    rw [mem_hyperplane_iff] at hz_hyp
    obtain ⟨ε, hε, hball_K⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
    have hball : ball z ε ⊆ interior K := isOpen_ball.subset_interior_iff.mpr hball_K
    constructor
    · let zp : EuclideanSpace ℝ (Fin n) := z + (ε / 2) • x
      have hzp_int : zp ∈ interior K := hball <| by
        rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity), hx,
          mul_one]
        exact half_lt_self hε
      have hzp_gt : t < ⟪x, zp⟫ := by
        simp only [zp, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hx, hz_hyp]
        linarith
      have hU_open : IsOpen (interior K ∩ {y : EuclideanSpace ℝ (Fin n) | t < ⟪x, y⟫}) :=
        isOpen_interior.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id))
      have hpos : 0 < volume {y ∈ K | t ≤ ⟪y, x⟫} :=
        (hU_open.measure_pos volume ⟨zp, hzp_int, hzp_gt⟩).trans_le <|
          measure_mono fun y ⟨hy_int, hy_gt⟩ ↦
            ⟨interior_subset hy_int, by
              rw [mem_ofPred_eq] at hy_gt
              rw [real_inner_comm]
              exact hy_gt.le⟩
      exact ENNReal.toReal_pos hpos.ne' hslice_lt.ne
    · let zm : EuclideanSpace ℝ (Fin n) := z - (ε / 2) • x
      have hzm_int : zm ∈ interior K := hball <| by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (by positivity), hx, mul_one]
        exact half_lt_self hε
      have hzm_lt : ⟪x, zm⟫ < t := by
        simp only [zm, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx, hz_hyp]
        linarith
      have hV_open : IsOpen (interior K ∩ {y : EuclideanSpace ℝ (Fin n) | ⟪x, y⟫ < t}) :=
        isOpen_interior.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
      have hcomp_pos : 0 < volume (K \ {y ∈ K | t ≤ ⟪y, x⟫}) :=
        (hV_open.measure_pos volume ⟨zm, hzm_int, hzm_lt⟩).trans_le <|
          measure_mono fun y ⟨hy_int, hy_lt⟩ ↦
            ⟨interior_subset hy_int, fun ⟨_, hge⟩ ↦ by
              rw [mem_ofPred_eq] at hy_lt
              rw [real_inner_comm] at hge
              linarith⟩
      have hmeas := measurableSet_halfspaceSlice hK t x
      have hlt_vol : volume {y ∈ K | t ≤ ⟪y, x⟫} < volume K :=
        tsub_pos_iff_lt.mp
          (measure_sdiff (sep_subset K _) hmeas.nullMeasurableSet hslice_lt.ne ▸ hcomp_pos)
      exact (ENNReal.toReal_lt_toReal hslice_lt.ne hK.volume_ne_top).mpr hlt_vol
  · rintro ⟨hpos, hlt⟩
    have hexp : ∃ yp ∈ interior K, t < ⟪x, yp⟫ := by
      by_contra! hle
      have hK_le : ∀ y ∈ K, ⟪x, y⟫ ≤ t := by
        rw [← closure_interior_eq_of_isConvexBody hK]
        exact isClosed_le (continuous_const.inner continuous_id) continuous_const
          |>.closure_subset_iff.mpr hle
      have hsub : {y ∈ K | t ≤ ⟪y, x⟫} ⊆ hyperplane t x := fun y ⟨hyK, hge⟩ ↦ by
        rw [mem_hyperplane_iff]
        rw [real_inner_comm] at hge
        exact le_antisymm (hK_le y hyK) hge
      have hzero : volume {y ∈ K | t ≤ ⟪y, x⟫} = 0 :=
        measure_mono_null hsub (volume_hyperplane_eq_zero t hx_ne)
      simp [halfspaceVolume_def, measureReal_def, hzero] at hpos
    have hexm : ∃ ym ∈ interior K, ⟪x, ym⟫ < t := by
      by_contra! hge
      have hK_ge : ∀ y ∈ K, t ≤ ⟪x, y⟫ := by
        rw [← closure_interior_eq_of_isConvexBody hK]
        exact isClosed_le continuous_const (continuous_const.inner continuous_id)
          |>.closure_subset_iff.mpr hge
      have heq : {y ∈ K | t ≤ ⟪y, x⟫} = K := by
        ext y
        exact ⟨fun hy ↦ hy.1, fun hyK ↦ ⟨hyK, by rw [real_inner_comm]; exact hK_ge y hyK⟩⟩
      rw [halfspaceVolume_def, heq] at hlt
      exact hlt.false
    obtain ⟨yp, hyp_int, hyp_gt⟩ := hexp
    obtain ⟨ym, hym_int, hym_lt⟩ := hexm
    let θ : ℝ := (t - ⟪x, ym⟫) / (⟪x, yp⟫ - ⟪x, ym⟫)
    have hden_pos : 0 < ⟪x, yp⟫ - ⟪x, ym⟫ := by linarith
    have hθ_pos : 0 < θ := div_pos (by linarith) hden_pos
    have hθ_lt : θ < 1 := (div_lt_one hden_pos).mpr (by linarith)
    refine ⟨(1 - θ) • ym + θ • yp,
      hK.convex.interior hym_int hyp_int (by linarith) hθ_pos.le (sub_add_cancel 1 θ), ?_⟩
    rw [mem_hyperplane_iff, inner_add_right, inner_smul_right, inner_smul_right]
    have hθ_mul : θ * (⟪x, yp⟫ - ⟪x, ym⟫) = t - ⟪x, ym⟫ := div_mul_cancel₀ _ hden_pos.ne'
    linarith

/-- If `L` is a convex body contained in `interior K`, every supporting-level hyperplane
`hyperplane (supportFun L u) u` meets `interior K`. -/
theorem inter_interior_hyperplane_supportFun_nonempty (hL : IsConvexBody L)
    (hLK : L ⊆ interior K) (u : EuclideanSpace ℝ (Fin n)) :
    (interior K ∩ hyperplane (supportFun L u) u).Nonempty := by
  obtain ⟨p, hpL, hp_eq⟩ := exists_mem_inner_eq_supportFun hL.isCompact hL.nonempty u
  exact ⟨p, hLK hpL, mem_hyperplane_iff_inner_right.mpr hp_eq⟩

/-- If `K` and `L` are convex bodies with `L ⊆ interior K`, then for every `x ∈ S^{n-1}`,
`0 < halfspaceVolume K (supportFun L x) x < vol_n(K)`. -/
theorem halfspaceVolume_supportFun_pos_and_lt (hK : IsConvexBody K)
    (hL : IsConvexBody L) (hLK : L ⊆ interior K)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < halfspaceVolume K (supportFun L x) x ∧
      halfspaceVolume K (supportFun L x) x < volume.real K :=
  (inter_interior_hyperplane_nonempty_iff_of_isConvexBody hK
    (mem_sphere_zero_iff_norm.mp x.2)).mp (inter_interior_hyperplane_supportFun_nonempty hL hLK x)

/-- If `K` and `L` are convex bodies with `L ⊆ interior K`, then for every `x ∈ S^{n-1}`,
`0 < cappedVolume K (fun v ↦ supportFun L v) x < vol_n(K)`. -/
theorem cappedVolume_supportFun_pos_and_lt (hK : IsConvexBody K)
    (hL : IsConvexBody L) (hLK : L ⊆ interior K)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < cappedVolume K (fun v ↦ supportFun L v) x ∧
      cappedVolume K (fun v ↦ supportFun L v) x < volume.real K :=
  halfspaceVolume_supportFun_pos_and_lt hK hL hLK x

/-- If `K` and `L` are convex bodies with `L ⊆ interior K`, then for every `x ∈ S^{n-1}`, the
section `K ∩ hyperplane (supportFun L x) x` has strictly positive `(n - 1)`-dimensional volume. -/
theorem sectionVolume_inter_hyperplane_supportFun_pos (hK : IsConvexBody K)
    (hL : IsConvexBody L) (hLK : L ⊆ interior K)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < sectionVolume (K ∩ hyperplane (supportFun L x) x) :=
  sectionVolume_pos_of_inter_interior_nonempty hK (mem_sphere_zero_iff_norm.mp x.2)
    (inter_interior_hyperplane_supportFun_nonempty hL hLK x)

end InteriorSlice

/-! ### Openness, differentiability, and `C^1` regularity of `halfspaceVolume` -/

section HalfspaceRegularity

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

/-- Ambient open domain `{(t, x) ∈ ℝ × (ℝⁿ \ {0}) : 0 < V(t, x) < vol_n(K)}` of non-degenerate
halfspace slices. -/
def halfspaceInteriorDomain {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
  {p | p.2 ≠ 0 ∧ 0 < halfspaceVolume K p.1 p.2 ∧ halfspaceVolume K p.1 p.2 < volume.real K}

/-- Definitional unfolding of `halfspaceInteriorDomain`. -/
theorem halfspaceInteriorDomain_def (K : Set (EuclideanSpace ℝ (Fin n))) :
    halfspaceInteriorDomain K =
      {p | p.2 ≠ 0 ∧ 0 < halfspaceVolume K p.1 p.2 ∧
        halfspaceVolume K p.1 p.2 < volume.real K} := by rfl

/-- Characterization of membership in `halfspaceInteriorDomain K`. -/
@[simp, grind =]
theorem mem_halfspaceInteriorDomain_iff {p : ℝ × EuclideanSpace ℝ (Fin n)} :
    p ∈ halfspaceInteriorDomain K ↔
      p.2 ≠ 0 ∧ 0 < halfspaceVolume K p.1 p.2 ∧ halfspaceVolume K p.1 p.2 < volume.real K := by
  rfl

private theorem continuousAt_halfspaceVolume (hK : IsConvexBody K) (t₀ : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ≠ 0) :
    ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ halfspaceVolume K p.1 p.2) (t₀, x₀) := by
  let S : ℝ × EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun p ↦ {y ∈ K | p.1 ≤ ⟪y, p.2⟫}
  have hvol_eq : ∀ p : ℝ × EuclideanSpace ℝ (Fin n),
      halfspaceVolume K p.1 p.2 = ∫ y, (S p).indicator (fun _ ↦ (1 : ℝ)) y := fun p ↦ by
    rw [integral_indicator (measurableSet_halfspaceSlice hK p.1 p.2), setIntegral_const,
      smul_eq_mul, mul_one, halfspaceVolume_def]
  rw [ContinuousAt, hvol_eq (t₀, x₀)]
  simp_rw [hvol_eq]
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := K.indicator (fun _ ↦ (1 : ℝ))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun p ↦
      stronglyMeasurable_const.indicator (measurableSet_halfspaceSlice hK p.1 p.2)
        |>.aestronglyMeasurable
  · refine Eventually.of_forall fun p ↦ Eventually.of_forall fun y ↦ ?_
    by_cases hyS : y ∈ S p
    · simp [hyS, hyS.1]
    · by_cases hyK : y ∈ K <;> simp [hyS, hyK]
  · exact (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.volume_ne_top)
  · have hae : ∀ᵐ y ∂volume, y ∉ hyperplane t₀ x₀ :=
      compl_mem_ae_iff.mpr (volume_hyperplane_eq_zero t₀ hx₀)
    filter_upwards [hae] with y hy
    rw [mem_hyperplane_iff_inner_right] at hy
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · have hev : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in 𝓝 (t₀, x₀), ⟪y, p.2⟫ < p.1 :=
        (continuous_const.inner continuous_snd).continuousAt.eventually_lt
          continuous_fst.continuousAt hlt
      have h0 : y ∉ S (t₀, x₀) := fun ⟨_, hge⟩ ↦ hlt.not_ge hge
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with p hp
      have hp0 : y ∉ S p := fun ⟨_, hge⟩ ↦ hp.not_ge hge
      simp [h0, hp0]
    · have hev : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in 𝓝 (t₀, x₀), p.1 < ⟪y, p.2⟫ :=
        continuous_fst.continuousAt.eventually_lt
          (continuous_const.inner continuous_snd).continuousAt hgt
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with p hp
      by_cases hyK : y ∈ K
      · have h1 : y ∈ S (t₀, x₀) := ⟨hyK, hgt.le⟩
        have hp1 : y ∈ S p := ⟨hyK, hp.le⟩
        simp [h1, hp1]
      · have h1 : y ∉ S (t₀, x₀) := fun h ↦ hyK h.1
        have hp1 : y ∉ S p := fun h ↦ hyK h.1
        simp [h1, hp1]

/-- For a convex body `K ⊆ ℝⁿ`, `halfspaceInteriorDomain K` is open in `ℝ × ℝⁿ`. -/
theorem isOpen_halfspaceInteriorDomain_of_isConvexBody (hK : IsConvexBody K) :
    IsOpen (halfspaceInteriorDomain K) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨t₀, x₀⟩ ⟨hx₀, hpos, hlt⟩
  have hc := continuousAt_halfspaceVolume hK t₀ hx₀
  have h1 : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in 𝓝 (t₀, x₀), p.2 ≠ 0 :=
    continuous_snd.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hx₀)
  have h2 : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in 𝓝 (t₀, x₀),
      0 < halfspaceVolume K p.1 p.2 := hc.eventually (isOpen_Ioi.mem_nhds hpos)
  have h3 : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in 𝓝 (t₀, x₀),
      halfspaceVolume K p.1 p.2 < volume.real K := hc.eventually (isOpen_Iio.mem_nhds hlt)
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3 using ⟨hp1, hp2, hp3⟩

private theorem volume_orthogonalSlice_sdiff_interior_eq_zero (hK : IsConvexBody K) {t₀ : ℝ}
    {e₀ : EuclideanSpace ℝ (Fin n)} (he₀ : ‖e₀‖ = 1)
    (hne : (interior K ∩ hyperplane t₀ e₀).Nonempty) :
    volume ({w : (ℝ ∙ e₀)ᗮ | (w : EuclideanSpace ℝ (Fin n)) + t₀ • e₀ ∈ K} \
      {w : (ℝ ∙ e₀)ᗮ | (w : EuclideanSpace ℝ (Fin n)) + t₀ • e₀ ∈ interior K}) = 0 := by
  let W := (ℝ ∙ e₀)ᗮ
  let S : Set W := {w : W | (w : EuclideanSpace ℝ (Fin n)) + t₀ • e₀ ∈ K}
  let S₀ : Set W := {w : W | (w : EuclideanSpace ℝ (Fin n)) + t₀ • e₀ ∈ interior K}
  obtain ⟨z₀, hz₀_int, hz₀_hyp⟩ := hne
  rw [mem_hyperplane_iff] at hz₀_hyp
  have hS₀_conv : Convex ℝ S₀ := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
    have hcomb : ((a • w₁ + b • w₂ : W) : EuclideanSpace ℝ (Fin n)) + t₀ • e₀ =
        a • ((w₁ : EuclideanSpace ℝ (Fin n)) + t₀ • e₀) +
          b • ((w₂ : EuclideanSpace ℝ (Fin n)) + t₀ • e₀) := by
      calc ((a • w₁ + b • w₂ : W) : EuclideanSpace ℝ (Fin n)) + t₀ • e₀
          = a • (w₁ : EuclideanSpace ℝ (Fin n)) + b • (w₂ : EuclideanSpace ℝ (Fin n)) +
              (1 : ℝ) • (t₀ • e₀) := by simp
        _ = a • (w₁ : EuclideanSpace ℝ (Fin n)) + b • (w₂ : EuclideanSpace ℝ (Fin n)) +
              (a • (t₀ • e₀) + b • (t₀ • e₀)) := by rw [← hab, add_smul]
        _ = a • ((w₁ : EuclideanSpace ℝ (Fin n)) + t₀ • e₀) +
              b • ((w₂ : EuclideanSpace ℝ (Fin n)) + t₀ • e₀) := by rw [smul_add, smul_add]; abel
    change ((a • w₁ + b • w₂ : W) : EuclideanSpace ℝ (Fin n)) + t₀ • e₀ ∈ interior K
    rw [hcomb]
    exact hK.convex.interior hw₁ hw₂ ha hb hab
  let w₀ : W := ⟨z₀ - t₀ • e₀, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hz₀_hyp,
      inner_smul_right, real_inner_self_eq_norm_sq, he₀]
    ring⟩
  have hw₀_mem : w₀ ∈ S₀ := by
    change (z₀ - t₀ • e₀) + t₀ • e₀ ∈ interior K
    simpa using hz₀_int
  have hS_sub_cl : S ⊆ closure S₀ := fun w hw ↦ by
    refine mem_closure_iff_seq_limit.mpr ⟨fun k : ℕ ↦
      (1 - (k + 2 : ℝ)⁻¹) • w + (k + 2 : ℝ)⁻¹ • w₀, fun k ↦ ?_, ?_⟩
    · set r : ℝ := (k + 2 : ℝ)⁻¹
      have hr_pos : 0 < r := by positivity
      have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hcomb : (((1 - r) • w + r • w₀ : W) : EuclideanSpace ℝ (Fin n)) + t₀ • e₀ =
          (1 - r) • ((w : EuclideanSpace ℝ (Fin n)) + t₀ • e₀) +
            r • ((w₀ : EuclideanSpace ℝ (Fin n)) + t₀ • e₀) := by
        calc (((1 - r) • w + r • w₀ : W) : EuclideanSpace ℝ (Fin n)) + t₀ • e₀
            = (1 - r) • (w : EuclideanSpace ℝ (Fin n)) + r • (w₀ : EuclideanSpace ℝ (Fin n)) +
                ((1 - r) + r) • (t₀ • e₀) := by simp [sub_add_cancel]
          _ = (1 - r) • ((w : EuclideanSpace ℝ (Fin n)) + t₀ • e₀) +
                r • ((w₀ : EuclideanSpace ℝ (Fin n)) + t₀ • e₀) := by
                rw [add_smul, smul_add, smul_add]; abel
      change (((1 - r) • w + r • w₀ : W) : EuclideanSpace ℝ (Fin n)) + t₀ • e₀ ∈ interior K
      rw [hcomb]
      exact hK.convex.combo_self_interior_mem_interior hw hw₀_mem (by linarith) hr_pos
        (sub_add_cancel 1 r)
    · have htend : Tendsto (fun k : ℕ ↦ (k + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hw_lim :=
        (((tendsto_const_nhds (x := (1 : ℝ))).sub htend).smul_const w).add (htend.smul_const w₀)
      simpa using hw_lim
  have hsub_front : S \ S₀ ⊆ frontier S₀ := fun w ⟨hwS, hw_not⟩ ↦
    ⟨hS_sub_cl hwS, fun hw_int ↦ hw_not (interior_subset hw_int)⟩
  exact measure_mono_null hsub_front (hS₀_conv.addHaar_frontier volume)

private theorem abs_cap_length_sub_le (b a u v : ℝ) :
    |max (b - max a u) 0 - max (b - max a v) 0| ≤ |u - v| := by
  simp only [max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]

/-- Fréchet derivative of `(t, x) ↦ halfspaceVolume K t x` at `(t₀, x₀)` when `‖x₀‖ = 1` and
`0 < halfspaceVolume K t₀ x₀ < vol_n(K)`. -/
theorem hasFDerivAt_halfspaceVolume_of_isConvexBody (hK : IsConvexBody K) {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ = 1)
    (hpos : 0 < halfspaceVolume K t₀ x₀) (hlt : halfspaceVolume K t₀ x₀ < volume.real K) :
    HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ halfspaceVolume K p.1 p.2)
      (-(sectionVolume (K ∩ hyperplane t₀ x₀)) •
          ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n)) +
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (∫ z in K ∩ hyperplane t₀ x₀, z ∂μHE[n - 1])).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))))
      (t₀, x₀) := by
  let E := EuclideanSpace ℝ (Fin n)
  let W := (ℝ ∙ x₀)ᗮ
  have hne : (interior K ∩ hyperplane t₀ x₀).Nonempty :=
    (inter_interior_hyperplane_nonempty_iff_of_isConvexBody hK hx₀).mpr ⟨hpos, hlt⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let R : ℝ := max M 0
  have hR_nonneg : 0 ≤ R := le_max_right M 0
  have hK_norm : ∀ y ∈ K, ‖y‖ ≤ R := fun y hy ↦ (hM y hy).trans (le_max_left M 0)
  let I : W → Set ℝ := fun w ↦ {s : ℝ | (w : E) + s • x₀ ∈ K}
  have hI_orth_bound : ∀ (w : W) (s : ℝ), s ∈ I w → ‖w‖ ≤ R ∧ |s| ≤ R := fun w s hs ↦ by
    have horth : ⟪(w : E), s • x₀⟫ = 0 := by
      rw [inner_smul_right, real_inner_comm,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2, mul_zero]
    have hpyth : ‖(w : E) + s • x₀‖ ^ 2 = ‖w‖ ^ 2 + |s| ^ 2 := by
      rw [norm_add_sq_real, horth, mul_zero, add_zero, Submodule.norm_coe, norm_smul,
        Real.norm_eq_abs, mul_pow, hx₀, one_pow, mul_one]
    have htot : ‖(w : E) + s • x₀‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hK_norm _ hs) 2
    have hw_sq : ‖w‖ ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg |s|]
    have hs_sq : |s| ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg ‖w‖]
    exact ⟨(abs_le_of_sq_le_sq' hw_sq hR_nonneg).2, (abs_le_of_sq_le_sq' hs_sq hR_nonneg).2⟩
  have hI_compact : ∀ w : W, IsCompact (I w) := fun w ↦ by
    refine Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hK.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)), ?_⟩
    refine isBounded_Icc (-R) R |>.subset fun s hs ↦ ?_
    exact abs_le.mp (hI_orth_bound w s hs).2
  have hI_conv : ∀ w : W, Convex ℝ (I w) := fun w s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ by
    have hcomb : (w : E) + (a * s₁ + b * s₂) • x₀ =
        a • ((w : E) + s₁ • x₀) + b • ((w : E) + s₂ • x₀) := by
      calc (w : E) + (a * s₁ + b * s₂) • x₀
          = (a + b) • (w : E) + (a * s₁ + b * s₂) • x₀ := by rw [hab, one_smul]
        _ = a • ((w : E) + s₁ • x₀) + b • ((w : E) + s₂ • x₀) := by
              rw [add_smul, add_smul, mul_smul, mul_smul, smul_add, smul_add]; abel
    change (w : E) + (a * s₁ + b * s₂) • x₀ ∈ K
    rw [hcomb]
    exact hK.convex hs₁ hs₂ ha hb hab
  have hI_eq_Icc : ∀ {w : W}, (I w).Nonempty → I w = Icc (sInf (I w)) (sSup (I w)) :=
    fun {w} hw ↦ by
      have hcmp := hI_compact w
      refine Subset.antisymm (fun s hs ↦ ⟨csInf_le hcmp.bddBelow hs, le_csSup hcmp.bddAbove hs⟩) ?_
      exact (hI_conv w).ordConnected.out (hcmp.sInf_mem hw) (hcmp.sSup_mem hw)
  let ψ : (ℝ × E) → W → ℝ := fun p w ↦ (p.1 - ⟪(w : E), p.2⟫) / ⟪x₀, p.2⟫
  let Φ : (ℝ × E) → W → ℝ := fun p w ↦
    @ite ℝ (I w).Nonempty (Classical.dec _)
      (max (sSup (I w) - max (sInf (I w)) (ψ p w)) 0) 0
  have hΦ_eq_line : ∀ (p : ℝ × E), 1 / 2 < ⟪x₀, p.2⟫ → ∀ w : W,
      Φ p w = volume.real {s : ℝ | (w : E) + s • x₀ ∈ {y ∈ K | p.1 ≤ ⟪y, p.2⟫}} := by
    intro p hp w
    have hx_pos : 0 < ⟪x₀, p.2⟫ := by linarith
    have hset : {s : ℝ | (w : E) + s • x₀ ∈ {y ∈ K | p.1 ≤ ⟪y, p.2⟫}} =
        I w ∩ Ici (ψ p w) := by
      ext s
      simp only [mem_sep_iff, mem_inter_iff, mem_Ici, I, ψ]
      refine and_congr_right fun _ ↦ ?_
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, div_le_iff₀ hx_pos]
      constructor <;> intro h <;> linarith
    rw [hset]
    dsimp only [Φ]
    split_ifs with hw
    · have hIcc : ∀ a b c : ℝ, Icc a b ∩ Ici c = Icc (max a c) b := fun a b c ↦ by
        ext s
        simp only [mem_inter_iff, Set.mem_Icc, mem_Ici, max_le_iff]
        tauto
      have hcap : I w ∩ Ici (ψ p w) = Icc (max (sInf (I w)) (ψ p w)) (sSup (I w)) :=
        (congrArg (· ∩ Ici (ψ p w)) (hI_eq_Icc hw)).trans (hIcc _ _ _)
      rw [hcap, measureReal_def, Real.volume_Icc]
      rcases le_total 0 (sSup (I w) - max (sInf (I w)) (ψ p w)) with hle | hle
      · rw [ENNReal.toReal_ofReal hle, max_eq_left hle]
      · rw [ENNReal.ofReal_of_nonpos hle, ENNReal.toReal_zero, max_eq_right hle]
    · have hemp : I w = ∅ := not_nonempty_iff_eq_empty.mp hw
      rw [hemp, empty_inter, measureReal_empty]
  have hvol_eq_int : ∀ (p : ℝ × E), 1 / 2 < ⟪x₀, p.2⟫ →
      AEStronglyMeasurable (Φ p) volume ∧ halfspaceVolume K p.1 p.2 = ∫ w : W, Φ p w := by
    intro p hp
    let A : Set E := {y ∈ K | p.1 ≤ ⟪y, p.2⟫}
    have hA_meas : MeasurableSet A := measurableSet_halfspaceSlice hK p.1 p.2
    have hA_fin : volume A ≠ ∞ :=
      (lt_of_le_of_lt (measure_mono (sep_subset K _)) hK.volume_ne_top.lt_top).ne
    have hae_meas := TauCeti.aemeasurable_volume_lineSection x₀ hx₀ hA_meas.nullMeasurableSet
    have hae_fin := TauCeti.ae_volume_lineSection_lt_top x₀ hx₀ hA_meas.nullMeasurableSet hA_fin
    have hfun : Φ p = fun w : W ↦ volume.real {s : ℝ | (w : E) + s • x₀ ∈ A} := by
      ext w; exact hΦ_eq_line p hp w
    refine ⟨hfun ▸ hae_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hfun, halfspaceVolume_def, measureReal_def,
      TauCeti.volume_eq_lintegral_volume_lineSection x₀ hx₀ hA_meas.nullMeasurableSet,
      ← integral_toReal hae_meas hae_fin]
    rfl
  have hp₀_inner : 1 / 2 < ⟪x₀, (t₀, x₀).2⟫ := by
    simp only [real_inner_self_eq_norm_sq, hx₀]; norm_num
  have hball_inner : ∀ p ∈ ball (t₀, x₀) (1 / 4 : ℝ), 1 / 2 < ⟪x₀, p.2⟫ := fun p hp ↦ by
    have hdist : ‖p.2 - x₀‖ < 1 / 4 :=
      (norm_snd_le (p - (t₀, x₀))).trans_lt (by simpa [dist_eq_norm] using hp)
    have hcs : |⟪x₀, p.2 - x₀⟫| ≤ ‖p.2 - x₀‖ := by
      simpa [hx₀] using abs_real_inner_le_norm x₀ (p.2 - x₀)
    have hdecomp : ⟪x₀, p.2⟫ = 1 + ⟪x₀, p.2 - x₀⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hx₀]; ring
    linarith [(abs_le.mp hcs).1]
  have hΦ_int₀ : Integrable (Φ (t₀, x₀)) volume := by
    let A₀ : Set E := {y ∈ K | t₀ ≤ ⟪y, x₀⟫}
    have hA₀_meas : MeasurableSet A₀ := measurableSet_halfspaceSlice hK t₀ x₀
    have hA₀_fin : volume A₀ ≠ ∞ :=
      (lt_of_le_of_lt (measure_mono (sep_subset K _)) hK.volume_ne_top.lt_top).ne
    have hfun : Φ (t₀, x₀) = fun w : W ↦ (volume {s : ℝ | (w : E) + s • x₀ ∈ A₀}).toReal := by
      ext w; exact hΦ_eq_line (t₀, x₀) hp₀_inner w
    rw [hfun]
    refine integrable_toReal_of_lintegral_ne_top
      (TauCeti.aemeasurable_volume_lineSection x₀ hx₀ hA₀_meas.nullMeasurableSet) ?_
    rwa [← TauCeti.volume_eq_lintegral_volume_lineSection x₀ hx₀ hA₀_meas.nullMeasurableSet]
  let BW : Set W := closedBall (0 : W) R
  let C_lip : ℝ := 2 * (1 + R + |t₀|)
  let bound : W → ℝ := BW.indicator (fun _ ↦ C_lip)
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      (integrableOn_const isBounded_closedBall.measure_lt_top.ne)
  have hψ_p₀ : ∀ w : W, ψ (t₀, x₀) w = t₀ := fun w ↦ by
    have hw0 : ⟪(w : E), x₀⟫ = 0 := by
      rw [real_inner_comm, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2]
    simp [ψ, hw0, hx₀]
  have h_lipsch : ∀ w : W, ∀ p ∈ ball (t₀, x₀) (1 / 4 : ℝ),
      ‖Φ p w - Φ (t₀, x₀) w‖ ≤ bound w * ‖p - (t₀, x₀)‖ := by
    intro w p hp
    have hp_in : 1 / 2 < ⟪x₀, p.2⟫ := hball_inner p hp
    dsimp only [Φ]
    split_ifs with hw
    · obtain ⟨s₀, hs₀⟩ := hw
      have hw_norm : ‖w‖ ≤ R := (hI_orth_bound w s₀ hs₀).1
      have hw_BW : w ∈ BW := mem_closedBall_zero_iff.mpr hw_norm
      dsimp only [bound]
      rw [indicator_of_mem hw_BW, Real.norm_eq_abs, hψ_p₀ w]
      refine (abs_cap_length_sub_le _ _ _ _).trans ?_
      have hw0 : ⟪(w : E), x₀⟫ = 0 := by
        rw [real_inner_comm, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2]
      have hψ_diff : ψ p w - t₀ =
          ((p.1 - t₀) - ⟪(w : E), p.2 - x₀⟫ - t₀ * ⟪x₀, p.2 - x₀⟫) / ⟪x₀, p.2⟫ := by
        have hx_ne : ⟪x₀, p.2⟫ ≠ 0 := by linarith
        dsimp only [ψ]
        field_simp
        rw [inner_sub_right, hw0, inner_sub_right, real_inner_self_eq_norm_sq, hx₀]
        ring
      have hnum : |(p.1 - t₀) - ⟪(w : E), p.2 - x₀⟫ - t₀ * ⟪x₀, p.2 - x₀⟫| ≤
          (1 + R + |t₀|) * ‖p - (t₀, x₀)‖ := by
        have h1 : |p.1 - t₀| ≤ ‖p - (t₀, x₀)‖ := norm_fst_le (p - (t₀, x₀))
        have h2 : ‖p.2 - x₀‖ ≤ ‖p - (t₀, x₀)‖ := norm_snd_le (p - (t₀, x₀))
        have h3 : |⟪(w : E), p.2 - x₀⟫| ≤ R * ‖p - (t₀, x₀)‖ :=
          (abs_real_inner_le_norm (w : E) (p.2 - x₀)).trans <| by
            rw [Submodule.norm_coe]
            exact mul_le_mul hw_norm h2 (norm_nonneg _) hR_nonneg
        have h4 : |t₀ * ⟪x₀, p.2 - x₀⟫| ≤ |t₀| * ‖p - (t₀, x₀)‖ := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t₀)
          exact (abs_real_inner_le_norm x₀ (p.2 - x₀)).trans (by simpa [hx₀] using h2)
        have htri : |(p.1 - t₀) - ⟪(w : E), p.2 - x₀⟫ - t₀ * ⟪x₀, p.2 - x₀⟫| ≤
            |p.1 - t₀| + |⟪(w : E), p.2 - x₀⟫| + |t₀ * ⟪x₀, p.2 - x₀⟫| :=
          (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        nlinarith
      rw [hψ_diff, abs_div, abs_of_pos (by linarith : 0 < ⟪x₀, p.2⟫),
        div_le_iff₀ (by linarith : 0 < ⟪x₀, p.2⟫)]
      calc |(p.1 - t₀) - ⟪(w : E), p.2 - x₀⟫ - t₀ * ⟪x₀, p.2 - x₀⟫|
          ≤ (1 + R + |t₀|) * ‖p - (t₀, x₀)‖ := hnum
        _ = (2 * (1 + R + |t₀|) * ‖p - (t₀, x₀)‖) * (1 / 2) := by ring
        _ ≤ (C_lip * ‖p - (t₀, x₀)‖) * ⟪x₀, p.2⟫ :=
            mul_le_mul_of_nonneg_left hp_in.le (by positivity)
    · rw [sub_self, norm_zero]
      have hb_nonneg : 0 ≤ bound w := by
        by_cases hwB : w ∈ BW
        · simp only [bound, indicator_of_mem hwB, C_lip]; positivity
        · simp [bound, hwB]
      exact mul_nonneg hb_nonneg (norm_nonneg _)
  let S : Set W := {w : W | (w : E) + t₀ • x₀ ∈ K}
  let S₀ : Set W := {w : W | (w : E) + t₀ • x₀ ∈ interior K}
  have hS_closed : IsClosed S :=
    hK.isClosed.preimage (continuous_subtype_val.add continuous_const)
  let L_lin : W → (ℝ × E) →L[ℝ] ℝ := fun w ↦
    -ContinuousLinearMap.fst ℝ ℝ E +
      (InnerProductSpace.toDual ℝ E ((w : E) + t₀ • x₀)).comp (ContinuousLinearMap.snd ℝ ℝ E)
  let F' : W → (ℝ × E) →L[ℝ] ℝ := S.indicator L_lin
  have hL_cont : Continuous L_lin := by
    have hc : Continuous (fun w : W ↦
        (InnerProductSpace.toDual ℝ E ((w : E) + t₀ • x₀)).comp
          (ContinuousLinearMap.snd ℝ ℝ E)) :=
      ((ContinuousLinearMap.compL ℝ (ℝ × E) E ℝ).flip
        (ContinuousLinearMap.snd ℝ ℝ E)).continuous.comp
        ((InnerProductSpace.toDual ℝ E).continuous.comp
          (continuous_subtype_val.add continuous_const))
    exact continuous_const.add hc
  have hF'_meas : AEStronglyMeasurable F' volume :=
    hL_cont.aestronglyMeasurable.indicator hS_closed.measurableSet
  have h_diff : ∀ᵐ w : W ∂volume, HasFDerivAt (Φ · w) (F' w) (t₀, x₀) := by
    have hae : ∀ᵐ w : W ∂volume, w ∉ S \ S₀ :=
      compl_mem_ae_iff.mpr (volume_orthogonalSlice_sdiff_interior_eq_zero hK hx₀ hne)
    filter_upwards [hae] with w hw
    by_cases hwS : w ∈ S
    · have hwS₀ : w ∈ S₀ := by
        by_contra hnot
        exact hw ⟨hwS, hnot⟩
      have h_open_line : IsOpen {s : ℝ | (w : E) + s • x₀ ∈ interior K} :=
        isOpen_interior.preimage (continuous_const.add (continuous_id.smul continuous_const))
      obtain ⟨ε, hε, hball_s⟩ :=
        Metric.mem_nhds_iff.mp (h_open_line.mem_nhds hwS₀)
      have hm_int : (w : E) + (t₀ - ε / 2) • x₀ ∈ interior K :=
        hball_s <| by
          rw [mem_ball, Real.dist_eq, show t₀ - ε / 2 - t₀ = -(ε / 2) by ring, abs_neg,
            abs_of_pos (half_pos hε)]
          exact half_lt_self hε
      have hp_int : (w : E) + (t₀ + ε / 2) • x₀ ∈ interior K :=
        hball_s <| by
          rw [mem_ball, Real.dist_eq, show t₀ + ε / 2 - t₀ = ε / 2 by ring,
            abs_of_pos (half_pos hε)]
          exact half_lt_self hε
      have hm_mem : t₀ - ε / 2 ∈ I w := interior_subset (s := K) hm_int
      have hp_mem : t₀ + ε / 2 ∈ I w := interior_subset (s := K) hp_int
      have hw_ne : (I w).Nonempty := ⟨t₀, hwS⟩
      have ha_lt : sInf (I w) < t₀ :=
        (csInf_le (hI_compact w).bddBelow hm_mem).trans_lt (by linarith)
      have hb_gt : t₀ < sSup (I w) :=
        (by linarith : t₀ < t₀ + ε / 2).trans_le (le_csSup (hI_compact w).bddAbove hp_mem)
      have hdu : HasFDerivAt (fun p : ℝ × E ↦ p.1 - ⟪(w : E), p.2⟫)
          (ContinuousLinearMap.fst ℝ ℝ E -
            (InnerProductSpace.toDual ℝ E (w : E)).comp (ContinuousLinearMap.snd ℝ ℝ E))
          (t₀, x₀) :=
        (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.sub
          (((InnerProductSpace.toDual ℝ E (w : E)).comp
            (ContinuousLinearMap.snd ℝ ℝ E)).hasFDerivAt)
      have hdv : HasFDerivAt (fun p : ℝ × E ↦ ⟪x₀, p.2⟫)
          ((InnerProductSpace.toDual ℝ E x₀).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t₀, x₀) :=
        ((InnerProductSpace.toDual ℝ E x₀).comp (ContinuousLinearMap.snd ℝ ℝ E)).hasFDerivAt
      have hdv_inv : HasFDerivAt (fun p : ℝ × E ↦ (⟪x₀, p.2⟫)⁻¹)
          (-((InnerProductSpace.toDual ℝ E x₀).comp (ContinuousLinearMap.snd ℝ ℝ E))) (t₀, x₀) := by
        have hcomp := (hasFDerivAt_inv (𝕜 := ℝ) (x := ⟪x₀, (t₀, x₀).2⟫) (by simp [hx₀])).comp
          (t₀, x₀) hdv
        have hclm_inv : (ContinuousLinearMap.toSpanSingleton ℝ (-(⟪x₀, (t₀, x₀).2⟫ ^ 2)⁻¹)).comp
            ((InnerProductSpace.toDual ℝ E x₀).comp (ContinuousLinearMap.snd ℝ ℝ E)) =
          -((InnerProductSpace.toDual ℝ E x₀).comp (ContinuousLinearMap.snd ℝ ℝ E)) := by
          refine ContinuousLinearMap.ext fun ⟨dt, dx⟩ ↦ ?_
          simp [hx₀]
        rw [hclm_inv] at hcomp
        exact hcomp
      have hdψ := hdu.mul hdv_inv
      have hfun_ψ : ((fun p : ℝ × E ↦ p.1 - ⟪(w : E), p.2⟫) *
            fun p : ℝ × E ↦ (⟪x₀, p.2⟫)⁻¹) = fun p : ℝ × E ↦ ψ p w := by
        ext p; simp [ψ, div_eq_mul_inv]
      rw [hfun_ψ] at hdψ
      have hψ_cont : ContinuousAt (fun p : ℝ × E ↦ ψ p w) (t₀, x₀) := hdψ.continuousAt
      have ha_mem : (fun p : ℝ × E ↦ ψ p w) (t₀, x₀) ∈ Ioi (sInf (I w)) := by
        simpa [hψ_p₀ w] using ha_lt
      have hb_mem : (fun p : ℝ × E ↦ ψ p w) (t₀, x₀) ∈ Iio (sSup (I w)) := by
        simpa [hψ_p₀ w] using hb_gt
      have hev_a : ∀ᶠ p : ℝ × E in 𝓝 (t₀, x₀), sInf (I w) < ψ p w :=
        hψ_cont.eventually (isOpen_Ioi.mem_nhds ha_mem)
      have hev_b : ∀ᶠ p : ℝ × E in 𝓝 (t₀, x₀), ψ p w < sSup (I w) :=
        hψ_cont.eventually (isOpen_Iio.mem_nhds hb_mem)
      have hev_Φ : (Φ · w) =ᶠ[𝓝 (t₀, x₀)] fun p : ℝ × E ↦ sSup (I w) - ψ p w := by
        filter_upwards [hev_a, hev_b] with p hpa hpb
        have hpa' : sInf (I w) < ψ p w := hpa
        have hpb' : ψ p w < sSup (I w) := hpb
        simp only [Φ, hw_ne, ↓reduceIte, max_eq_right hpa'.le,
          max_eq_left (sub_nonneg.mpr hpb'.le)]
      have hd_sub := (hasFDerivAt_const (sSup (I w)) (t₀, x₀)).sub hdψ
      have hw0 : ⟪(w : E), x₀⟫ = 0 := by
        rw [real_inner_comm, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2]
      have hclm : (0 : (ℝ × E) →L[ℝ] ℝ) -
            ((t₀ - ⟪(w : E), x₀⟫) •
                (-((InnerProductSpace.toDual ℝ E x₀).comp (ContinuousLinearMap.snd ℝ ℝ E))) +
              (⟪x₀, x₀⟫)⁻¹ •
                (ContinuousLinearMap.fst ℝ ℝ E -
                  (InnerProductSpace.toDual ℝ E (w : E)).comp (ContinuousLinearMap.snd ℝ ℝ E))) =
            F' w := by
        dsimp only [F', L_lin]
        rw [indicator_of_mem hwS, hw0, sub_zero]
        refine ContinuousLinearMap.ext fun ⟨dt, dx⟩ ↦ ?_
        simp [hx₀]
        ring
      exact (hclm ▸ hd_sub).congr_of_eventuallyEq hev_Φ
    · dsimp only [F']
      rw [indicator_of_notMem hwS]
      by_cases hw_ne : (I w).Nonempty
      · have ht₀_not : t₀ ∉ Icc (sInf (I w)) (sSup (I w)) := hI_eq_Icc hw_ne ▸ hwS
        have hψ_cont : ContinuousAt (fun p : ℝ × E ↦ ψ p w) (t₀, x₀) := by
          refine ContinuousAt.div ?_ ?_ (by simp [hx₀])
          · exact continuous_fst.continuousAt.sub
              (continuous_const.inner continuous_snd).continuousAt
          · exact (continuous_const.inner continuous_snd).continuousAt
        rcases not_and_or.mp ht₀_not with hlt_inf | hgt_sup
        · push Not at hlt_inf
          have h_mem : (fun p : ℝ × E ↦ ψ p w) (t₀, x₀) ∈ Iio (sInf (I w)) := by
            simpa [hψ_p₀ w] using hlt_inf
          have hev : (Φ · w) =ᶠ[𝓝 (t₀, x₀)]
              fun _ : ℝ × E ↦ max (sSup (I w) - sInf (I w)) 0 := by
            filter_upwards [hψ_cont.eventually (isOpen_Iio.mem_nhds h_mem)] with p hp
            have hp' : ψ p w < sInf (I w) := hp
            simp only [Φ, hw_ne, ↓reduceIte, max_eq_left hp'.le]
          exact (hasFDerivAt_const _ (t₀, x₀)).congr_of_eventuallyEq hev
        · push Not at hgt_sup
          have h_mem : (fun p : ℝ × E ↦ ψ p w) (t₀, x₀) ∈ Ioi (sSup (I w)) := by
            simpa [hψ_p₀ w] using hgt_sup
          have hev : (Φ · w) =ᶠ[𝓝 (t₀, x₀)] fun _ : ℝ × E ↦ (0 : ℝ) := by
            filter_upwards [hψ_cont.eventually (isOpen_Ioi.mem_nhds h_mem)] with p hp
            have hp' : sSup (I w) < ψ p w := hp
            have hle : sSup (I w) - max (sInf (I w)) (ψ p w) ≤ 0 := by
              linarith [le_max_right (sInf (I w)) (ψ p w)]
            simp only [Φ, hw_ne, ↓reduceIte, max_eq_right hle]
          exact (hasFDerivAt_const (0 : ℝ) (t₀, x₀)).congr_of_eventuallyEq hev
      · have hev : (Φ · w) = fun _ : ℝ × E ↦ (0 : ℝ) := by
          ext p; simp [Φ, hw_ne]
        rw [hev]
        exact hasFDerivAt_const (0 : ℝ) (t₀, x₀)
  obtain ⟨hF'_int, h_int_deriv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (ball_mem_nhds (t₀, x₀) (by positivity : (0 : ℝ) < 1 / 4))
    (fun p hp ↦ (hvol_eq_int p (hball_inner p hp)).1)
    hΦ_int₀ hF'_meas (Eventually.of_forall h_lipsch) hbound_int h_diff
  have hev_vol : (fun p : ℝ × E ↦ halfspaceVolume K p.1 p.2) =ᶠ[𝓝 (t₀, x₀)]
      fun p : ℝ × E ↦ ∫ w : W, Φ p w := by
    filter_upwards [ball_mem_nhds (t₀, x₀) (by positivity : (0 : ℝ) < 1 / 4)] with p hp
    exact (hvol_eq_int p (hball_inner p hp)).2
  have hS_compact : IsCompact S := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, ?_⟩
    refine isBounded_closedBall (x := (0 : W)) (r := R) |>.subset fun w hw ↦ ?_
    exact mem_closedBall_zero_iff.mpr (hI_orth_bound w t₀ hw).1
  have hS_fin : volume S ≠ ∞ := hS_compact.isBounded.measure_lt_top.ne
  have h_id_int : IntegrableOn (fun w : W ↦ (w : E) + t₀ • x₀) S volume :=
    (continuous_subtype_val.add continuous_const).continuousOn.integrableOn_compact hS_compact
  have hclm_eq : ∫ w : W, F' w =
      -(sectionVolume (K ∩ hyperplane t₀ x₀)) • ContinuousLinearMap.fst ℝ ℝ E +
        (InnerProductSpace.toDual ℝ E
          (∫ z in K ∩ hyperplane t₀ x₀, z ∂μHE[n - 1])).comp
          (ContinuousLinearMap.snd ℝ ℝ E) := by
    refine ContinuousLinearMap.ext fun ⟨dt, dx⟩ ↦ ?_
    rw [ContinuousLinearMap.integral_apply hF'_int]
    have hfun : (fun w : W ↦ F' w (dt, dx)) =
        S.indicator (fun w : W ↦ -dt + (innerSL ℝ dx) ((w : E) + t₀ • x₀)) := by
      ext w
      by_cases hw : w ∈ S
      · simp [F', L_lin, hw, inner_add_right, inner_smul_right, real_inner_comm]
      · simp [F', hw]
    rw [hfun, integral_indicator hS_closed.measurableSet,
      integral_add (integrableOn_const hS_fin) ((innerSL ℝ dx).integrable_comp h_id_int),
      setIntegral_const, ContinuousLinearMap.integral_comp_comm (innerSL ℝ dx) h_id_int,
      ← sectionVolume_inter_hyperplane_eq K t₀ hx₀,
      ← setIntegral_inter_hyperplane_eq K t₀ hx₀ (fun z ↦ z)]
    simp [smul_eq_mul, real_inner_comm]
  exact (hclm_eq ▸ h_int_deriv).congr_of_eventuallyEq hev_vol

/-! ### Continuity of hyperplane-section integrals via orthogonal reflections -/

private noncomputable def reflLinear (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.id - (2 / ‖u‖ ^ 2) • (innerSL ℝ u).toLinearMap.smulRight u

private theorem reflLinear_apply (u v : EuclideanSpace ℝ (Fin n)) :
    reflLinear u v = v - ((2 / ‖u‖ ^ 2) * ⟪u, v⟫) • u := by
  simp [reflLinear, mul_smul]

private theorem reflLinear_involutive {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (v : EuclideanSpace ℝ (Fin n)) : reflLinear u (reflLinear u v) = v := by
  have hu_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [reflLinear_apply, reflLinear_apply, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hcoef : (2 / ‖u‖ ^ 2) * (⟪u, v⟫ - (2 / ‖u‖ ^ 2) * ⟪u, v⟫ * ‖u‖ ^ 2) =
      -((2 / ‖u‖ ^ 2) * ⟪u, v⟫) := by
    field_simp
    ring
  rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]

private theorem norm_reflLinear {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (v : EuclideanSpace ℝ (Fin n)) : ‖reflLinear u v‖ = ‖v‖ := by
  have hu_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hsq : ‖reflLinear u v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [reflLinear_apply, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_comm u v]
    field_simp
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def reflIsometryEquiv {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearMap := reflLinear u
  invFun := reflLinear u
  left_inv := reflLinear_involutive hu
  right_inv := reflLinear_involutive hu
  norm_map' := norm_reflLinear hu

private theorem norm_add_unit_sq {e₀ e : EuclideanSpace ℝ (Fin n)} (he₀ : ‖e₀‖ = 1)
    (he : ‖e‖ = 1) : ‖e + e₀‖ ^ 2 = 2 * (1 + ⟪e₀, e⟫) := by
  rw [norm_add_sq_real, he, he₀, real_inner_comm e₀ e]
  ring

private theorem add_unit_ne_zero {e₀ e : EuclideanSpace ℝ (Fin n)} (he₀ : ‖e₀‖ = 1)
    (he : ‖e‖ = 1) (hpos : 0 < ⟪e₀, e⟫) : e + e₀ ≠ 0 := by
  intro h0
  have hsq := norm_add_unit_sq he₀ he
  rw [h0, norm_zero] at hsq
  linarith

private noncomputable def rotUnitEquiv {e₀ e : EuclideanSpace ℝ (Fin n)} (he₀ : ‖e₀‖ = 1)
    (he : ‖e‖ = 1) (hpos : 0 < ⟪e₀, e⟫) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (reflIsometryEquiv (fun h0 ↦ by simp [h0] at he₀ : e₀ ≠ 0)).trans
    (reflIsometryEquiv (add_unit_ne_zero he₀ he hpos))

private theorem rotUnitEquiv_apply {e₀ e : EuclideanSpace ℝ (Fin n)} (he₀ : ‖e₀‖ = 1)
    (he : ‖e‖ = 1) (hpos : 0 < ⟪e₀, e⟫) (v : EuclideanSpace ℝ (Fin n)) :
    rotUnitEquiv he₀ he hpos v = reflLinear (e + e₀) (reflLinear e₀ v) := by
  rfl

private theorem rotUnitEquiv_self {e₀ e : EuclideanSpace ℝ (Fin n)} (he₀ : ‖e₀‖ = 1)
    (he : ‖e‖ = 1) (hpos : 0 < ⟪e₀, e⟫) : rotUnitEquiv he₀ he hpos e₀ = e := by
  rw [rotUnitEquiv_apply, reflLinear_apply e₀ e₀]
  have hr₀ : e₀ - (2 / ‖e₀‖ ^ 2 * ⟪e₀, e₀⟫) • e₀ = -e₀ := by
    rw [real_inner_self_eq_norm_sq, he₀]
    norm_num
    rw [two_smul, sub_add_eq_sub_sub, sub_self, zero_sub]
  rw [hr₀, reflLinear_apply, norm_add_unit_sq he₀ he, inner_neg_right, inner_add_left,
    real_inner_self_eq_norm_sq, he₀, one_pow, real_inner_comm e₀ e]
  have hden : 1 + ⟪e₀, e⟫ ≠ 0 := by linarith
  have hcoef : 2 / (2 * (1 + ⟪e₀, e⟫)) * -(⟪e₀, e⟫ + 1) = -1 := by
    field_simp
    ring
  rw [hcoef, neg_one_smul]
  abel

private theorem rotUnitEquiv_same {e₀ : EuclideanSpace ℝ (Fin n)} (he₀ : ‖e₀‖ = 1)
    (hpos : 0 < ⟪e₀, e₀⟫) (v : EuclideanSpace ℝ (Fin n)) :
    rotUnitEquiv he₀ he₀ hpos v = v := by
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simp [h0] at he₀
  have h2 : reflLinear (e₀ + e₀) = reflLinear e₀ := by
    refine LinearMap.ext fun u ↦ ?_
    rw [reflLinear_apply, reflLinear_apply, ← two_smul ℝ e₀, norm_smul, Real.norm_eq_abs,
      he₀, inner_smul_left, RCLike.conj_to_real, smul_smul]
    congr 2
    norm_num
    ring
  rw [rotUnitEquiv_apply, h2, reflLinear_involutive he₀_ne]

private theorem rotUnitEquiv_toLinearIsometry_self {e₀ e : EuclideanSpace ℝ (Fin n)}
    (he₀ : ‖e₀‖ = 1) (he : ‖e‖ = 1) (hpos : 0 < ⟪e₀, e⟫) :
    (rotUnitEquiv he₀ he hpos).toLinearIsometry e₀ = e :=
  rotUnitEquiv_self he₀ he hpos

private theorem rotUnitEquiv_symm_toLinearIsometry_self {e₀ e : EuclideanSpace ℝ (Fin n)}
    (he₀ : ‖e₀‖ = 1) (he : ‖e‖ = 1) (hpos : 0 < ⟪e₀, e⟫) :
    (rotUnitEquiv he₀ he hpos).symm.toLinearIsometry e = e₀ :=
  (rotUnitEquiv he₀ he hpos).symm_apply_eq.mpr (rotUnitEquiv_self he₀ he hpos).symm

private noncomputable def orthRotEquiv {e₀ e : EuclideanSpace ℝ (Fin n)} (he₀ : ‖e₀‖ = 1)
    (he : ‖e‖ = 1) (hpos : 0 < ⟪e₀, e⟫) : (ℝ ∙ e₀)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ e)ᗮ where
  toLinearMap :=
    ((rotUnitEquiv he₀ he hpos).toLinearIsometry.orthogonalComplementSingletonMap
      (rotUnitEquiv_toLinearIsometry_self he₀ he hpos)).toLinearMap
  invFun :=
    (rotUnitEquiv he₀ he hpos).symm.toLinearIsometry.orthogonalComplementSingletonMap
      (rotUnitEquiv_symm_toLinearIsometry_self he₀ he hpos)
  left_inv w := Subtype.ext <|
    let φ := (rotUnitEquiv he₀ he hpos).toLinearIsometry.orthogonalComplementSingletonMap
      (rotUnitEquiv_toLinearIsometry_self he₀ he hpos)
    (LinearIsometry.coe_orthogonalComplementSingletonMap_apply _ _ (φ w)).trans <|
      (congrArg (rotUnitEquiv he₀ he hpos).symm
        (LinearIsometry.coe_orthogonalComplementSingletonMap_apply _ _ w)).trans
        ((rotUnitEquiv he₀ he hpos).symm_apply_apply w)
  right_inv z := Subtype.ext <|
    let ψ := (rotUnitEquiv he₀ he hpos).symm.toLinearIsometry.orthogonalComplementSingletonMap
      (rotUnitEquiv_symm_toLinearIsometry_self he₀ he hpos)
    (LinearIsometry.coe_orthogonalComplementSingletonMap_apply _ _ (ψ z)).trans <|
      (congrArg (rotUnitEquiv he₀ he hpos)
        (LinearIsometry.coe_orthogonalComplementSingletonMap_apply _ _ z)).trans
        ((rotUnitEquiv he₀ he hpos).apply_symm_apply z)
  norm_map' w :=
    ((rotUnitEquiv he₀ he hpos).toLinearIsometry.orthogonalComplementSingletonMap
      (rotUnitEquiv_toLinearIsometry_self he₀ he hpos)).norm_map w

private theorem coe_orthRotEquiv_apply {e₀ e : EuclideanSpace ℝ (Fin n)} (he₀ : ‖e₀‖ = 1)
    (he : ‖e‖ = 1) (hpos : 0 < ⟪e₀, e⟫) (w : (ℝ ∙ e₀)ᗮ) :
    ((orthRotEquiv he₀ he hpos w : (ℝ ∙ e)ᗮ) : EuclideanSpace ℝ (Fin n)) =
      rotUnitEquiv he₀ he hpos w :=
  LinearIsometry.coe_orthogonalComplementSingletonMap_apply _ _ w

private noncomputable def orthSliceParam (e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (s₀ : ℝ) (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (w : (ℝ ∙ (e₀ : EuclideanSpace ℝ (Fin n)))ᗮ) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (0 < ⟪(e₀ : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫)
    (Classical.dec _)
    (fun hp ↦
      rotUnitEquiv (mem_sphere_zero_iff_norm.mp e₀.2) (mem_sphere_zero_iff_norm.mp p.2.2) hp w +
        p.1 • (p.2 : EuclideanSpace ℝ (Fin n)))
    (fun _ ↦ (w : EuclideanSpace ℝ (Fin n)) + s₀ • (e₀ : EuclideanSpace ℝ (Fin n)))

private theorem orthSliceParam_self (e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (s₀ : ℝ)
    (w : (ℝ ∙ (e₀ : EuclideanSpace ℝ (Fin n)))ᗮ) :
    orthSliceParam e₀ s₀ (s₀, e₀) w =
      (w : EuclideanSpace ℝ (Fin n)) + s₀ • (e₀ : EuclideanSpace ℝ (Fin n)) := by
  have he₀ : ‖(e₀ : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp e₀.2
  have hp₀ : 0 < ⟪(e₀ : EuclideanSpace ℝ (Fin n)), (e₀ : EuclideanSpace ℝ (Fin n))⟫ := by
    rw [real_inner_self_eq_norm_sq, he₀]; norm_num
  simp only [orthSliceParam, hp₀, ↓reduceDIte, rotUnitEquiv_same he₀ hp₀]

private theorem continuousAt_orthSliceParam (e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (s₀ : ℝ) (w : (ℝ ∙ (e₀ : EuclideanSpace ℝ (Fin n)))ᗮ) :
    ContinuousAt (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ orthSliceParam e₀ s₀ p w)
      (s₀, e₀) := by
  let E := EuclideanSpace ℝ (Fin n)
  have he₀ : ‖(e₀ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp e₀.2
  have hp₀ : 0 < ⟪(e₀ : E), (e₀ : E)⟫ := by
    rw [real_inner_self_eq_norm_sq, he₀]; norm_num
  have hev_pos : ∀ᶠ p : ℝ × sphere (0 : E) 1 in 𝓝 (s₀, e₀), 0 < ⟪(e₀ : E), (p.2 : E)⟫ :=
    ((innerSL ℝ (e₀ : E)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)).continuousAt.eventually
      (isOpen_Ioi.mem_nhds hp₀)
  let v₀ : E := reflLinear e₀ w
  let ξ_raw : ℝ × E → E := fun q ↦
    (v₀ - ((2 / (‖q.2 + (e₀ : E)‖ * ‖q.2 + (e₀ : E)‖)) * (innerSL ℝ v₀ (q.2 + (e₀ : E)))) •
      (q.2 + (e₀ : E))) + q.1 • q.2
  have hev_raw : (fun p : ℝ × sphere (0 : E) 1 ↦ orthSliceParam e₀ s₀ p w) =ᶠ[𝓝 (s₀, e₀)]
      fun p : ℝ × sphere (0 : E) 1 ↦ ξ_raw (p.1, (p.2 : E)) := by
    filter_upwards [hev_pos] with p hp
    simp only [orthSliceParam, hp, ↓reduceDIte, ξ_raw, rotUnitEquiv_apply, innerSL_apply_apply]
    change reflLinear ((p.2 : E) + (e₀ : E)) v₀ + p.1 • (p.2 : E) = _
    rw [reflLinear_apply, sq, real_inner_comm v₀ ((p.2 : E) + (e₀ : E))]
  let q₀ : ℝ × E := (s₀, (e₀ : E))
  have hden_ne : (fun q : ℝ × E ↦ ‖q.2 + (e₀ : E)‖ * ‖q.2 + (e₀ : E)‖) q₀ ≠ 0 := by
    dsimp only [q₀]
    rw [← sq, norm_add_unit_sq he₀ he₀]; positivity
  have hc_add : Continuous (fun q : ℝ × E ↦ q.2 + (e₀ : E)) :=
    continuous_snd.add continuous_const
  have hc_norm : Continuous (fun q : ℝ × E ↦ ‖q.2 + (e₀ : E)‖ * ‖q.2 + (e₀ : E)‖) :=
    hc_add.norm.mul hc_add.norm
  have hc_in : Continuous (fun q : ℝ × E ↦ innerSL ℝ v₀ (q.2 + (e₀ : E))) :=
    (innerSL ℝ v₀).continuous.comp hc_add
  have hc_raw_q : ContinuousAt ξ_raw q₀ := by
    rw [ContinuousAt]
    have ht_div := Filter.Tendsto.div (tendsto_const_nhds (x := (2 : ℝ)))
      (hc_norm.continuousAt (x := q₀)) hden_ne
    have ht_coef := Filter.Tendsto.mul ht_div (hc_in.continuousAt (x := q₀))
    have ht_sub := Filter.Tendsto.sub (tendsto_const_nhds (x := v₀))
      (Filter.Tendsto.smul ht_coef (hc_add.continuousAt (x := q₀)))
    exact Filter.Tendsto.add ht_sub
      (Filter.Tendsto.smul (continuous_fst.continuousAt (x := q₀))
        (continuous_snd.continuousAt (x := q₀)))
  have hc_emb : Continuous (fun p : ℝ × sphere (0 : E) 1 ↦ (p.1, (p.2 : E))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hc_comp : ContinuousAt (ξ_raw ∘ fun p : ℝ × sphere (0 : E) 1 ↦ (p.1, (p.2 : E))) (s₀, e₀) :=
    ContinuousAt.comp (g := ξ_raw) (f := fun p : ℝ × sphere (0 : E) 1 ↦ (p.1, (p.2 : E)))
      hc_raw_q (hc_emb.continuousAt (x := (s₀, e₀)))
  exact hc_comp.congr hev_raw.symm

private theorem setIntegral_inter_hyperplane_eq_orthSliceParam
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hK : IsConvexBody K) (g : EuclideanSpace ℝ (Fin n) → F) (s₀ : ℝ)
    {e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hp : 0 < ⟪(e₀ : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫) :
    ∫ z in K ∩ hyperplane p.1 p.2, g z ∂μHE[n - 1] =
      ∫ w : (ℝ ∙ (e₀ : EuclideanSpace ℝ (Fin n)))ᗮ,
        {w' | orthSliceParam e₀ s₀ p w' ∈ K}.indicator (fun w' ↦ g (orthSliceParam e₀ s₀ p w'))
          w := by
  let E := EuclideanSpace ℝ (Fin n)
  have he₀ : ‖(e₀ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp e₀.2
  have he : ‖(p.2 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.2
  let Φe := orthRotEquiv he₀ he hp
  have hmp := Φe.measurePreserving
  have hemb := Φe.toHomeomorph.measurableEmbedding
  let Sp : Set (ℝ ∙ (p.2 : E))ᗮ :=
    {w : (ℝ ∙ (p.2 : E))ᗮ | (w : E) + p.1 • (p.2 : E) ∈ K}
  have hSp_meas : MeasurableSet Sp := by
    change MeasurableSet ((fun w : (ℝ ∙ (p.2 : E))ᗮ ↦ (w : E) + p.1 • (p.2 : E)) ⁻¹' K)
    exact hK.measurableSet.preimage (continuous_subtype_val.add continuous_const).measurable
  rw [setIntegral_inter_hyperplane_eq K p.1 he g]
  change ∫ w in Sp, g ((w : E) + p.1 • (p.2 : E)) = _
  rw [← integral_indicator hSp_meas, ← hmp.integral_comp hemb]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  have hξw : orthSliceParam e₀ s₀ p w = ((Φe w : (ℝ ∙ (p.2 : E))ᗮ) : E) + p.1 • (p.2 : E) := by
    simp only [orthSliceParam, hp, ↓reduceDIte, Φe, coe_orthRotEquiv_apply]
  by_cases hwK : Φe w ∈ Sp
  · have hwK' : w ∈ {w' | orthSliceParam e₀ s₀ p w' ∈ K} := by
      change orthSliceParam e₀ s₀ p w ∈ K; rw [hξw]; exact hwK
    dsimp only [Function.comp_apply]
    rw [indicator_of_mem hwK, indicator_of_mem hwK', hξw]
  · have hwK' : w ∉ {w' | orthSliceParam e₀ s₀ p w' ∈ K} := by
      change orthSliceParam e₀ s₀ p w ∉ K; rw [hξw]; exact hwK
    dsimp only [Function.comp_apply]
    rw [indicator_of_notMem hwK, indicator_of_notMem hwK']

private theorem continuousAt_setIntegral_inter_hyperplane
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hK : IsConvexBody K) {g : EuclideanSpace ℝ (Fin n) → F} (hg : Continuous g)
    {s₀ : ℝ} {e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hne : (interior K ∩ hyperplane s₀ e₀).Nonempty) :
    ContinuousAt
      (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ∫ z in K ∩ hyperplane p.1 p.2, g z ∂μHE[n - 1])
      (s₀, e₀) := by
  let E := EuclideanSpace ℝ (Fin n)
  let W := (ℝ ∙ (e₀ : E))ᗮ
  have he₀ : ‖(e₀ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp e₀.2
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let R : ℝ := max M 0
  have hR_nonneg : 0 ≤ R := le_max_right M 0
  have hK_norm : ∀ y ∈ K, ‖y‖ ≤ R := fun y hy ↦ (hM y hy).trans (le_max_left M 0)
  obtain ⟨Cg, hCg⟩ := hK.isCompact.exists_bound_of_continuousOn hg.continuousOn
  let B : ℝ := max Cg 0
  let BW : Set W := closedBall (0 : W) R
  let G : (ℝ × sphere (0 : E) 1) → W → F := fun p w ↦
    {w' : W | orthSliceParam e₀ s₀ p w' ∈ K}.indicator (fun w' ↦ g (orthSliceParam e₀ s₀ p w')) w
  have hp₀_pos : 0 < ⟪(e₀ : E), (e₀ : E)⟫ := by
    rw [real_inner_self_eq_norm_sq, he₀]; norm_num
  have hev_pos : ∀ᶠ p : ℝ × sphere (0 : E) 1 in 𝓝 (s₀, e₀), 0 < ⟪(e₀ : E), (p.2 : E)⟫ :=
    ((innerSL ℝ (e₀ : E)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)).continuousAt.eventually
      (isOpen_Ioi.mem_nhds hp₀_pos)
  rw [ContinuousAt, setIntegral_inter_hyperplane_eq_orthSliceParam hK g s₀ hp₀_pos]
  refine (tendsto_integral_filter_of_dominated_convergence (F := G)
      (bound := BW.indicator (fun _ ↦ B)) ?_ ?_ ?_ ?_).congr' ?_
  · filter_upwards [hev_pos] with p hp
    have hξ_cont : Continuous (orthSliceParam e₀ s₀ p) := by
      have hfun : orthSliceParam e₀ s₀ p = fun w : W ↦
          rotUnitEquiv he₀ (mem_sphere_zero_iff_norm.mp p.2.2) hp w + p.1 • (p.2 : E) := by
        ext w; simp only [orthSliceParam, hp, ↓reduceDIte]
      rw [hfun]
      exact ((rotUnitEquiv he₀ (mem_sphere_zero_iff_norm.mp p.2.2) hp).continuous.comp
        continuous_subtype_val).add continuous_const
    exact (hg.comp hξ_cont).aestronglyMeasurable.indicator
      (hK.isClosed.preimage hξ_cont).measurableSet
  · filter_upwards [hev_pos] with p hp
    refine Eventually.of_forall fun w ↦ ?_
    by_cases hwK : w ∈ {w' : W | orthSliceParam e₀ s₀ p w' ∈ K}
    · have hwK_mem : orthSliceParam e₀ s₀ p w ∈ K := hwK
      have he : ‖(p.2 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.2
      let u : (ℝ ∙ (p.2 : E))ᗮ := orthRotEquiv he₀ he hp w
      have hξ_eq : orthSliceParam e₀ s₀ p w = (u : E) + p.1 • (p.2 : E) := by
        simp only [orthSliceParam, hp, ↓reduceDIte, u, coe_orthRotEquiv_apply]
      have horth : ⟪(u : E), p.1 • (p.2 : E)⟫ = 0 := by
        rw [inner_smul_right, real_inner_comm,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2, mul_zero]
      have hpyth : ‖orthSliceParam e₀ s₀ p w‖ ^ 2 = ‖w‖ ^ 2 + ‖p.1 • (p.2 : E)‖ ^ 2 := by
        rw [hξ_eq, norm_add_sq_real, horth, mul_zero, add_zero, Submodule.norm_coe,
          LinearIsometryEquiv.norm_map]
      have hw_sq : ‖w‖ ^ 2 ≤ R ^ 2 := by
        have htot : ‖orthSliceParam e₀ s₀ p w‖ ^ 2 ≤ R ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hK_norm _ hwK_mem) 2
        nlinarith [sq_nonneg ‖p.1 • (p.2 : E)‖]
      have hw_BW : w ∈ BW :=
        mem_closedBall_zero_iff.mpr (abs_le_of_sq_le_sq' hw_sq hR_nonneg).2
      have hgw : ‖g (orthSliceParam e₀ s₀ p w)‖ ≤ B := (hCg _ hwK_mem).trans (le_max_left Cg 0)
      dsimp only [G]
      rw [indicator_of_mem hwK, indicator_of_mem hw_BW]
      exact hgw
    · dsimp only [G]
      rw [indicator_of_notMem hwK, norm_zero]
      by_cases hw_BW : w ∈ BW <;> simp [hw_BW, B]
  · exact (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      (integrableOn_const isBounded_closedBall.measure_lt_top.ne)
  · let S : Set W := {w : W | (w : E) + s₀ • (e₀ : E) ∈ K}
    let S₀ : Set W := {w : W | (w : E) + s₀ • (e₀ : E) ∈ interior K}
    have hae : ∀ᵐ w : W ∂volume, w ∉ S \ S₀ :=
      compl_mem_ae_iff.mpr (volume_orthogonalSlice_sdiff_interior_eq_zero hK he₀ hne)
    filter_upwards [hae] with w hw
    have hξ_contAt := continuousAt_orthSliceParam e₀ s₀ w
    change Tendsto (fun p ↦ G p w) (𝓝 (s₀, e₀)) (𝓝 (G (s₀, e₀) w))
    by_cases hwS : w ∈ S
    · have hwS₀ : w ∈ S₀ := by
        by_contra hnot
        exact hw ⟨hwS, hnot⟩
      have h_in_mem : (fun p : ℝ × sphere (0 : E) 1 ↦ orthSliceParam e₀ s₀ p w) (s₀, e₀) ∈
          interior K := by
        simpa [S₀, orthSliceParam_self e₀ s₀ w] using hwS₀
      have hev_in : ∀ᶠ p : ℝ × sphere (0 : E) 1 in 𝓝 (s₀, e₀),
          w ∈ {w' : W | orthSliceParam e₀ s₀ p w' ∈ K} := by
        filter_upwards [hξ_contAt.eventually
          (isOpen_interior.mem_nhds h_in_mem)] with p hp using interior_subset hp
      have hG_p₀ : G (s₀, e₀) w = g ((w : E) + s₀ • (e₀ : E)) := by
        have hw_in : w ∈ {w' : W | orthSliceParam e₀ s₀ (s₀, e₀) w' ∈ K} := by
          simpa [S, orthSliceParam_self e₀ s₀ w] using hwS
        dsimp only [G]; rw [indicator_of_mem hw_in, orthSliceParam_self e₀ s₀ w]
      rw [hG_p₀, ← orthSliceParam_self e₀ s₀ w]
      refine (hg.continuousAt.comp hξ_contAt).congr' ?_
      filter_upwards [hev_in] with p hp
      have hp' : w ∈ {w' : W | orthSliceParam e₀ s₀ p w' ∈ K} := hp
      dsimp only [G, Function.comp_apply]
      rw [indicator_of_mem hp']
    · have h_out_mem :
          (fun p : ℝ × sphere (0 : E) 1 ↦ orthSliceParam e₀ s₀ p w) (s₀, e₀) ∈ Kᶜ := by
        simpa [S, orthSliceParam_self e₀ s₀ w] using hwS
      have hev_out : ∀ᶠ p : ℝ × sphere (0 : E) 1 in 𝓝 (s₀, e₀),
          w ∉ {w' : W | orthSliceParam e₀ s₀ p w' ∈ K} :=
        hξ_contAt.eventually (hK.isClosed.isOpen_compl.mem_nhds h_out_mem)
      have hG_p₀ : G (s₀, e₀) w = 0 := by
        have hw_out : w ∉ {w' : W | orthSliceParam e₀ s₀ (s₀, e₀) w' ∈ K} := by
          simpa [S, orthSliceParam_self e₀ s₀ w] using hwS
        dsimp only [G]; rw [indicator_of_notMem hw_out]
      rw [hG_p₀]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_out] with p hp
      have hp' : w ∉ {w' : W | orthSliceParam e₀ s₀ p w' ∈ K} := hp
      dsimp only [G]
      rw [indicator_of_notMem hp']
  · filter_upwards [hev_pos] with p hp using
      (setIntegral_inter_hyperplane_eq_orthSliceParam hK g s₀ hp).symm

/-- For a convex body `K ⊆ ℝⁿ`, `(t, x) ↦ halfspaceVolume K t x` is `C^1` on
`halfspaceInteriorDomain K`. -/
theorem contDiffOn_halfspaceVolume_of_isConvexBody (hK : IsConvexBody K) :
    ContDiffOn ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ halfspaceVolume K p.1 p.2)
      (halfspaceInteriorDomain K) := by
  let E := EuclideanSpace ℝ (Fin n)
  let U_nz : Set (ℝ × E) := univ ×ˢ ({0}ᶜ)
  have hU_open : IsOpen U_nz := isOpen_univ.prod isOpen_compl_singleton
  let Ψ : ℝ × E → ℝ × E := fun p ↦ (‖p.2‖⁻¹ * p.1, ‖p.2‖⁻¹ • p.2)
  have hΨ_c1 : ContDiffOn ℝ 1 Ψ U_nz := by
    have hnorm_inv : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ ‖p.2‖⁻¹) U_nz :=
      ((contDiffOn_snd (s := U_nz)).norm ℝ fun _ hp ↦ hp.2).inv
        fun _ hp ↦ norm_ne_zero_iff.mpr hp.2
    exact (hnorm_inv.mul contDiffOn_fst).prodMk (hnorm_inv.smul contDiffOn_snd)
  have hΨ_fderiv_cont : ContinuousOn (fderiv ℝ Ψ) U_nz :=
    hΨ_c1.continuousOn_fderiv_of_isOpen hU_open le_rfl
  let L_raw : ℝ → E → (ℝ × E) →L[ℝ] ℝ := fun s x ↦
    -(sectionVolume (K ∩ hyperplane s x)) • ContinuousLinearMap.fst ℝ ℝ E +
      (InnerProductSpace.toDual ℝ E
        (∫ z in K ∩ hyperplane s x, z ∂μHE[n - 1])).comp (ContinuousLinearMap.snd ℝ ℝ E)
  let D_map : ℝ × E → (ℝ × E) →L[ℝ] ℝ := fun p ↦
    (L_raw (Ψ p).1 (Ψ p).2).comp (fderiv ℝ Ψ p)
  rw [(isOpen_halfspaceInteriorDomain_of_isConvexBody hK).contDiffOn_iff]
  intro p₀ hp₀
  rw [contDiffAt_one_iff]
  refine ⟨D_map, halfspaceInteriorDomain K,
    (isOpen_halfspaceInteriorDomain_of_isConvexBody hK).mem_nhds hp₀, ?_, ?_⟩
  · intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    have hp_dom : p.2 ≠ 0 ∧ 0 < halfspaceVolume K p.1 p.2 ∧
        halfspaceVolume K p.1 p.2 < volume.real K := hp
    rcases hp_dom with ⟨hp_nz, hp_pos, hp_lt⟩
    let e_p : sphere (0 : E) 1 := ⟨‖p.2‖⁻¹ • p.2, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp_nz)]⟩
    let q₀ : ℝ × sphere (0 : E) 1 := (‖p.2‖⁻¹ * p.1, e_p)
    have hq₀_vol : halfspaceVolume K q₀.1 q₀.2 = halfspaceVolume K p.1 p.2 :=
      halfspaceVolume_smul_pos K p.1 p.2 (inv_pos.mpr (norm_pos_iff.mpr hp_nz))
    have hq₀_ne : (interior K ∩ hyperplane q₀.1 q₀.2).Nonempty :=
      (inter_interior_hyperplane_nonempty_iff_of_isConvexBody hK
        (mem_sphere_zero_iff_norm.mp q₀.2.2)).mpr ⟨hq₀_vol ▸ hp_pos, hq₀_vol ▸ hp_lt⟩
    have hc_vol : ContinuousAt
        (fun r : ℝ × sphere (0 : E) 1 ↦ sectionVolume (K ∩ hyperplane r.1 r.2)) q₀ := by
      have hc1 := continuousAt_setIntegral_inter_hyperplane hK
        (continuous_const (y := (1 : ℝ))) hq₀_ne
      refine hc1.congr (Eventually.of_forall fun r ↦ ?_)
      change ∫ _ in K ∩ hyperplane r.1 r.2, (1 : ℝ) ∂μHE[n - 1] =
        sectionVolume (K ∩ hyperplane r.1 r.2)
      rw [setIntegral_const, smul_eq_mul, mul_one, sectionVolume_def]
    have hc_mom : ContinuousAt
        (fun r : ℝ × sphere (0 : E) 1 ↦ ∫ z in K ∩ hyperplane r.1 r.2, z ∂μHE[n - 1]) q₀ :=
      continuousAt_setIntegral_inter_hyperplane hK continuous_id hq₀_ne
    have hc_L : ContinuousAt (fun r : ℝ × sphere (0 : E) 1 ↦ L_raw r.1 r.2) q₀ := by
      refine (hc_vol.neg.smul continuousAt_const).add ?_
      exact (((ContinuousLinearMap.compL ℝ (ℝ × E) E ℝ).flip
        (ContinuousLinearMap.snd ℝ ℝ E)).continuous.comp
        (InnerProductSpace.toDual ℝ E).continuous).continuousAt.comp hc_mom
    let g_sph : ℝ × E → E := fun q ↦
      @ite E (q.2 = 0) (Classical.dec _) (e_p : E) (‖q.2‖⁻¹ • q.2)
    have hg_sph_mem : ∀ q : ℝ × E, g_sph q ∈ sphere (0 : E) 1 := fun q ↦ by
      dsimp only [g_sph]
      split_ifs with hq
      · exact e_p.2
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]
    let ψ_loc : ℝ × E → ℝ × sphere (0 : E) 1 :=
      fun q ↦ (‖q.2‖⁻¹ * q.1, ⟨g_sph q, hg_sph_mem q⟩)
    have hψ_p : ψ_loc p = q₀ :=
      Prod.ext rfl (Subtype.ext (by change g_sph p = ‖p.2‖⁻¹ • p.2; simp [g_sph, hp_nz]))
    have hev_nz : ∀ᶠ q : ℝ × E in 𝓝 p, q.2 ≠ 0 :=
      continuous_snd.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hp_nz)
    have hΨ_contAt : ContinuousAt Ψ p :=
      (hΨ_c1.continuousOn p ⟨trivial, hp_nz⟩).continuousAt (hU_open.mem_nhds ⟨trivial, hp_nz⟩)
    have hc_gsph : ContinuousAt g_sph p := by
      refine (continuous_snd.continuousAt.comp hΨ_contAt).congr ?_
      filter_upwards [hev_nz] with q hq
      simp [g_sph, Ψ, hq]
    have hc_gsph_sub : ContinuousAt
        (fun q : ℝ × E ↦ (⟨g_sph q, hg_sph_mem q⟩ : sphere (0 : E) 1)) p := by
      rw [ContinuousAt, nhds_subtype_eq_comap, tendsto_comap_iff]
      exact hc_gsph
    have hc_ψ : ContinuousAt ψ_loc p :=
      (continuous_fst.continuousAt.comp hΨ_contAt).prodMk hc_gsph_sub
    have hc_L_comp : ContinuousAt (fun q : ℝ × E ↦ L_raw (Ψ q).1 (Ψ q).2) p := by
      have hc' : ContinuousAt (fun q : ℝ × E ↦ L_raw (ψ_loc q).1 (ψ_loc q).2) p :=
        (hψ_p.symm ▸ hc_L).comp hc_ψ
      refine hc'.congr ?_
      filter_upwards [hev_nz] with q hq
      simp [ψ_loc, g_sph, Ψ, hq]
    have hc_fderiv : ContinuousAt (fderiv ℝ Ψ) p :=
      (hΨ_fderiv_cont p ⟨trivial, hp_nz⟩).continuousAt (hU_open.mem_nhds ⟨trivial, hp_nz⟩)
    exact hc_L_comp.clm_comp hc_fderiv
  · intro p hp
    have hp_dom : p.2 ≠ 0 ∧ 0 < halfspaceVolume K p.1 p.2 ∧
        halfspaceVolume K p.1 p.2 < volume.real K := hp
    rcases hp_dom with ⟨hp_nz, hp_pos, hp_lt⟩
    have hΨ_norm : ‖(Ψ p).2‖ = 1 := by
      dsimp only [Ψ]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp_nz)]
    have hΨ_vol : halfspaceVolume K (Ψ p).1 (Ψ p).2 = halfspaceVolume K p.1 p.2 :=
      halfspaceVolume_smul_pos K p.1 p.2 (inv_pos.mpr (norm_pos_iff.mpr hp_nz))
    have hfd_Ψ : HasFDerivAt Ψ (fderiv ℝ Ψ p) p :=
      ((hΨ_c1.differentiableOn one_ne_zero p ⟨trivial, hp_nz⟩).differentiableAt
        (hU_open.mem_nhds ⟨trivial, hp_nz⟩)).hasFDerivAt
    have hfd_unit : HasFDerivAt (fun q : ℝ × E ↦ halfspaceVolume K q.1 q.2)
        (L_raw (Ψ p).1 (Ψ p).2) (Ψ p) :=
      hasFDerivAt_halfspaceVolume_of_isConvexBody hK hΨ_norm (hΨ_vol ▸ hp_pos) (hΨ_vol ▸ hp_lt)
    have hev_eq : (fun q : ℝ × E ↦ halfspaceVolume K q.1 q.2) =ᶠ[𝓝 p]
        ((fun q : ℝ × E ↦ halfspaceVolume K q.1 q.2) ∘ Ψ) := by
      filter_upwards [continuous_snd.continuousAt.eventually
        (isOpen_compl_singleton.mem_nhds hp_nz)] with q hq
      exact (halfspaceVolume_smul_pos K q.1 q.2 (inv_pos.mpr (norm_pos_iff.mpr hq))).symm
    exact (hfd_unit.comp p hfd_Ψ).congr_of_eventuallyEq hev_eq

/-! ### Partial derivatives and directional gradients of `halfspaceVolume` -/

/-- For a convex body `K ⊆ ℝⁿ`, unit vector `x ∈ ℝⁿ` (`‖x‖ = 1`), and `t ∈ ℝ` with
`0 < halfspaceVolume K t x < vol_n(K)`, the partial derivative of `s ↦ halfspaceVolume K s x` at
`t` equals `-sectionVolume (K ∩ hyperplane t x)`. -/
theorem hasDerivAt_halfspaceVolume_left_of_isConvexBody (hK : IsConvexBody K) {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (hpos : 0 < halfspaceVolume K t x) (hlt : halfspaceVolume K t x < volume.real K) :
    HasDerivAt (fun s : ℝ ↦ halfspaceVolume K s x)
      (-sectionVolume (K ∩ hyperplane t x)) t := by
  have hcomp := ((hasFDerivAt_halfspaceVolume_of_isConvexBody hK hx hpos hlt).comp t
    ((hasFDerivAt_id t).prodMk (hasFDerivAt_const x t))).hasDerivAt
  simpa [Function.comp_def] using hcomp

/-- When `‖x‖ = 1` and `0 < halfspaceVolume K t x < vol_n(K)`, the unsigned quantity
`sectionVolume (K ∩ hyperplane t x)` is strictly positive and therefore is not the derivative of
`s ↦ halfspaceVolume K s x` at `t`. -/
theorem not_hasDerivAt_halfspaceVolume_left_pos_of_isConvexBody (hK : IsConvexBody K) {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (hpos : 0 < halfspaceVolume K t x) (hlt : halfspaceVolume K t x < volume.real K) :
    ¬ HasDerivAt (fun s : ℝ ↦ halfspaceVolume K s x)
      (sectionVolume (K ∩ hyperplane t x)) t := by
  intro hbad
  have hsec_pos : 0 < sectionVolume (K ∩ hyperplane t x) :=
    sectionVolume_pos_of_inter_interior_nonempty hK hx
      ((inter_interior_hyperplane_nonempty_iff_of_isConvexBody hK hx).mpr ⟨hpos, hlt⟩)
  have heq := hbad.unique (hasDerivAt_halfspaceVolume_left_of_isConvexBody hK hx hpos hlt)
  linarith

/-- For a convex body `K ⊆ ℝⁿ`, unit vector `x ∈ ℝⁿ` (`‖x‖ = 1`), and `t ∈ ℝ` with
`0 < halfspaceVolume K t x < vol_n(K)`, `y ↦ halfspaceVolume K t y` has Euclidean gradient
`∫_{K ∩ hyperplane t x} z dμHE[n - 1]` at `x`. -/
theorem hasGradientAt_halfspaceVolume_right_of_isConvexBody (hK : IsConvexBody K) {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (hpos : 0 < halfspaceVolume K t x) (hlt : halfspaceVolume K t x < volume.real K) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ halfspaceVolume K t y)
      (∫ z in K ∩ hyperplane t x, z ∂μHE[n - 1]) x := by
  let E := EuclideanSpace ℝ (Fin n)
  have hcomp := (hasFDerivAt_halfspaceVolume_of_isConvexBody hK hx hpos hlt).comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have hclm : (-(sectionVolume (K ∩ hyperplane t x)) • ContinuousLinearMap.fst ℝ ℝ E +
        (InnerProductSpace.toDual ℝ E
          (∫ z in K ∩ hyperplane t x, z ∂μHE[n - 1])).comp
          (ContinuousLinearMap.snd ℝ ℝ E)).comp
        ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) =
      InnerProductSpace.toDual ℝ E (∫ z in K ∩ hyperplane t x, z ∂μHE[n - 1]) := by
    ext v
    simp
  rw [hclm] at hcomp
  have hg_at := hcomp.hasGradientAt
  rwa [(InnerProductSpace.toDual ℝ E).symm_apply_apply] at hg_at

/-- Ambient Euclidean gradient of `y ↦ halfspaceVolume K t y` at `x ∈ ℝⁿ` (`‖x‖ = 1`) when
`0 < halfspaceVolume K t x < vol_n(K)`. -/
theorem gradient_halfspaceVolume_right_of_isConvexBody (hK : IsConvexBody K) {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (hpos : 0 < halfspaceVolume K t x) (hlt : halfspaceVolume K t x < volume.real K) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ halfspaceVolume K t y) x =
      ∫ z in K ∩ hyperplane t x, z ∂μHE[n - 1] :=
  (hasGradientAt_halfspaceVolume_right_of_isConvexBody hK hx hpos hlt).gradient

/-- Spherical gradient of `z ↦ halfspaceVolume K t z` on `S^{n-1}` at `x` when
`0 < halfspaceVolume K t x < vol_n(K)`. -/
theorem sphereGradient_halfspaceVolume_right_of_isConvexBody (hK : IsConvexBody K) {t : ℝ}
    {x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hpos : 0 < halfspaceVolume K t x) (hlt : halfspaceVolume K t x < volume.real K) :
    sphereGradient
        (fun z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ halfspaceVolume K t z) x =
      orthProj x (∫ z in K ∩ hyperplane t x, z ∂μHE[n - 1]) := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  rw [sphereGradient_eq_orthProj_gradient
    (hasGradientAt_halfspaceVolume_right_of_isConvexBody hK hx hpos hlt).differentiableAt
      (fun _ ↦ rfl),
    gradient_halfspaceVolume_right_of_isConvexBody hK hx hpos hlt]

end HalfspaceRegularity

/-! ### `C^1` regularity and Riemannian gradient of `cappedVolume` on `S^{n-1}` -/

section CappedVolumeRegularity

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

/-- For a convex body `K ⊆ ℝⁿ` and a `C^1` function `h : S^{n-1} → ℝ` satisfying
`0 < cappedVolume K h v < vol_n(K)` for all `v ∈ S^{n-1}`, `cappedVolume K h` is `C^1` on
`S^{n-1}`. -/
theorem isSphereC1_cappedVolume_of_isConvexBody (hK : IsConvexBody K)
    {h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hh : IsSphereC1 h)
    (hslice : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 < cappedVolume K h v ∧ cappedVolume K h v < volume.real K) :
    IsSphereC1 (cappedVolume K h) := by
  let E := EuclideanSpace ℝ (Fin n)
  let g : E → ℝ := radialSphereExtend h
  let φ : E → ℝ × E := fun y ↦ (g y, y)
  have hφ_c1 : ContDiffOn ℝ 1 φ ({0}ᶜ) := hh.contDiffOn_radialSphereExtend.prodMk contDiffOn_id
  let Ω : Set E := ({0}ᶜ : Set E) ∩ φ ⁻¹' halfspaceInteriorDomain K
  have hΩ_open : IsOpen Ω :=
    hφ_c1.continuousOn.isOpen_inter_preimage isOpen_compl_singleton
      (isOpen_halfspaceInteriorDomain_of_isConvexBody hK)
  have hS_sub : sphere (0 : E) 1 ⊆ Ω := fun y hy ↦ by
    let v : sphere (0 : E) 1 := ⟨y, hy⟩
    have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy_norm
    have hgy : g y = h v := radialSphereExtend_coe h v
    have hs1 : 0 < halfspaceVolume K (g y) y := by
      rw [hgy]; exact (hslice v).1
    have hs2 : halfspaceVolume K (g y) y < volume.real K := by
      rw [hgy]; exact (hslice v).2
    exact ⟨hy_ne, mem_halfspaceInteriorDomain_iff.mpr ⟨hy_ne, hs1, hs2⟩⟩
  rw [isSphereC1_def]
  refine ⟨Ω, fun y ↦ halfspaceVolume K (g y) y, hΩ_open, hS_sub, ?_, fun x ↦ ?_⟩
  · exact (contDiffOn_halfspaceVolume_of_isConvexBody hK).comp
      (hφ_c1.mono inter_subset_left) inter_subset_right
  · dsimp only [g]
    rw [radialSphereExtend_coe, cappedVolume_def]

/-- Riemannian gradient formula on `S^{n-1}` for `cappedVolume K h`: when `h : S^{n-1} → ℝ` is
`C^1` and `0 < cappedVolume K h v < vol_n(K)` for all `v ∈ S^{n-1}`,
`sphereGradient (cappedVolume K h) x` equals
`-sectionVolume (K ∩ hyperplane (h x) x) • sphereGradient h x +
  orthProj x (∫_{K ∩ hyperplane (h x) x} y)`. -/
theorem sphereGradient_cappedVolume_of_isConvexBody (hK : IsConvexBody K)
    {h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hh : IsSphereC1 h)
    (hslice : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 < cappedVolume K h v ∧ cappedVolume K h v < volume.real K)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereGradient (cappedVolume K h) x =
      -(sectionVolume (K ∩ hyperplane (h x) x)) • sphereGradient h x +
        orthProj x (∫ y in K ∩ hyperplane (h x) x, y ∂μHE[n - 1]) := by
  let E := EuclideanSpace ℝ (Fin n)
  let g : E → ℝ := radialSphereExtend h
  let φ : E → ℝ × E := fun y ↦ (g y, y)
  let G : E → ℝ := fun y ↦ halfspaceVolume K (g y) y
  have hx_norm : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hx_ne : (x : E) ≠ 0 := fun h0 ↦ by simp [h0] at hx_norm
  have hg_diff : DifferentiableAt ℝ g x :=
    (hh.contDiffOn_radialSphereExtend.differentiableOn one_ne_zero x hx_ne).differentiableAt
      (isOpen_compl_singleton.mem_nhds hx_ne)
  have hgx : g x = h x := radialSphereExtend_coe h x
  have hs1 : 0 < halfspaceVolume K (g x) x := by
    rw [hgx]; exact (hslice x).1
  have hs2 : halfspaceVolume K (g x) x < volume.real K := by
    rw [hgx]; exact (hslice x).2
  have hfd_V := hasFDerivAt_halfspaceVolume_of_isConvexBody hK hx_norm hs1 hs2
  change HasFDerivAt (fun p : ℝ × E ↦ halfspaceVolume K p.1 p.2) _ (φ x) at hfd_V
  have hfd_φ : HasFDerivAt φ
      ((InnerProductSpace.toDual ℝ E (gradient g x)).prod (ContinuousLinearMap.id ℝ E)) x :=
    hg_diff.hasGradientAt.hasFDerivAt.prodMk (hasFDerivAt_id (x : E))
  have hfd_G : HasFDerivAt G _ x := hfd_V.comp (x : E) hfd_φ
  have hclm : (-(sectionVolume (K ∩ hyperplane (g x) x)) • ContinuousLinearMap.fst ℝ ℝ E +
        (InnerProductSpace.toDual ℝ E
          (∫ y in K ∩ hyperplane (g x) x, y ∂μHE[n - 1])).comp
          (ContinuousLinearMap.snd ℝ ℝ E)).comp
        ((InnerProductSpace.toDual ℝ E (gradient g x)).prod (ContinuousLinearMap.id ℝ E)) =
      InnerProductSpace.toDual ℝ E
        (-(sectionVolume (K ∩ hyperplane (h x) x)) • gradient g x +
          ∫ y in K ∩ hyperplane (h x) x, y ∂μHE[n - 1]) := by
    rw [hgx]
    ext v
    simp
  rw [hclm] at hfd_G
  have hgrad_G_at := hfd_G.hasGradientAt
  rw [(InnerProductSpace.toDual ℝ E).symm_apply_apply] at hgrad_G_at
  have hG_ext : ∀ z : sphere (0 : E) 1, G z = cappedVolume K h z := fun z ↦ by
    dsimp only [G, g]
    rw [radialSphereExtend_coe, cappedVolume_def]
  rw [sphereGradient_eq_orthProj_gradient hgrad_G_at.differentiableAt hG_ext,
    hgrad_G_at.gradient, orthProj_add, neg_smul, orthProj_neg_right, orthProj_smul,
    ← neg_smul, ← sphereGradient_def]

end CappedVolumeRegularity

end Papers.arxiv_2511_22393
