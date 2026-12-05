module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lael Edwards-Costa, "Outer length billiards
   on polygons", arXiv:2510.11869, https://arxiv.org/abs/2510.11869. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.PlanarSupport
public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.StarBody
public import PaperLib.Geometry.Euclidean.Ellipse
public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Topology.Frontier
/-!
# Symplectic Polar Duals, Directional Width, and Focal Ellipse Geometry

Symplectic polar duality, Minkowski symmetrization, directional width, focal ellipses, tangent
support lines, and nested convex-boundary Hausdorff bounds from Lael Edwards-Costa, *Outer length
billiards on polygons* (`arXiv:2510.11869v1`), formalized under standard Lean axioms.
- **Main declarations**: `symplecticPolarDual`, `radialFun_symplecticPolarDual`,
  `symmetrizedBody`, `planarWidth`, `radialFun_symplecticPolarDual_symmetrizedBody`,
  `focalEllipse`, `focalEllipseTangentLine`, `focalEllipse_max_norm_sub_min_norm_le`,
  `hausdorffDist_confocal_focalEllipse_le`, `hausdorffDist_focalEllipse_le_of_focalRegion_subset`.
- **Source correspondence**: `fourth_polygons.tex` (`arXiv:2510.11869v1`), `defn:dual`,
  `lem:eccentricity`, `lem:foci`, `lem:confocal`.
- **Formalization notes**: None.
-/
public section
open Set Filter EuclideanGeometry ConvexBody
open scoped Pointwise RealInnerProductSpace Topology
namespace Papers.arxiv_2510_11869
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
private lemma inner_finTwo (x y : ℝ²) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring
private lemma norm_sq_finTwo (x : ℝ²) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_finTwo]; ring
private lemma planarUnitVec_ne_zero (θ : ℝ) : planarUnitVec θ ≠ 0 := fun h0 ↦ by
  have hn := norm_planarUnitVec θ; rw [h0, norm_zero] at hn; norm_num at hn
/-! ### Symplectic Polar Dual, Minkowski Symmetrization & Directional Width -/
/-- Clockwise $-\pi/2$ symplectic rotation $(v_0, v_1) \mapsto (v_1, -v_0)$ on $\mathbb{R}^2$. -/
noncomputable def symplecticRot : ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toFun v := WithLp.toLp 2 ![v 1, -v 0]
  invFun y := WithLp.toLp 2 ![-y 1, y 0]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp; ring
  map_smul' r v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_finTwo, norm_sq_finTwo]; simp; ring
theorem symplecticRot_def (v : ℝ²) : symplecticRot v = WithLp.toLp 2 ![v 1, -v 0] := by rfl
@[simp] theorem symplecticRot_apply_zero (v : ℝ²) : symplecticRot v 0 = v 1 := by rfl
@[simp] theorem symplecticRot_apply_one (v : ℝ²) : symplecticRot v 1 = -v 0 := by rfl
@[simp] theorem symplecticRot_symm_apply_zero (y : ℝ²) : symplecticRot.symm y 0 = -y 1 := by rfl
@[simp] theorem symplecticRot_symm_apply_one (y : ℝ²) : symplecticRot.symm y 1 = y 0 := by rfl
/-- Symplectic pairing identity $\langle z, J(y) \rangle = \omega(y, z)$. -/
theorem inner_symplecticRot_symm (z y : ℝ²) :
    inner ℝ z (symplecticRot.symm y) = stdPlaneOrientation.areaForm y z := by
  rw [inner_finTwo, stdPlaneOrientation_areaForm_apply]
  simp only [symplecticRot_symm_apply_zero, symplecticRot_symm_apply_one]; ring
@[simp] theorem symplecticRot_symm_planarUnitVec (θ : ℝ) :
    symplecticRot.symm (planarUnitVec θ) = planarUnitVec (θ + Real.pi / 2) := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
/-- Symplectic polar dual $K^*$ of a convex body $K$ with $0 \in \mathrm{int}(K)$. -/
noncomputable def symplecticPolarDual (K : ConvexBody ℝ²)
    (hK : (0 : ℝ²) ∈ interior (K : Set ℝ²)) : ConvexBody ℝ² :=
  (K.polarBody hK).map symplecticRot.toContinuousLinearEquiv.toContinuousLinearMap
theorem symplecticPolarDual_def (K : ConvexBody ℝ²) (hK : (0 : ℝ²) ∈ interior (K : Set ℝ²)) :
    symplecticPolarDual K hK =
      (K.polarBody hK).map symplecticRot.toContinuousLinearEquiv.toContinuousLinearMap := by rfl
@[simp] theorem coe_symplecticPolarDual (K : ConvexBody ℝ²)
    (hK : (0 : ℝ²) ∈ interior (K : Set ℝ²)) :
    (symplecticPolarDual K hK : Set ℝ²) = symplecticRot '' (K.polarBody hK : Set ℝ²) := by
  rw [symplecticPolarDual_def, ConvexBody.coe_map]; rfl
@[simp] theorem mem_symplecticPolarDual_iff {K : ConvexBody ℝ²}
    {hK : (0 : ℝ²) ∈ interior (K : Set ℝ²)} {y : ℝ²} :
    y ∈ symplecticPolarDual K hK ↔ ∀ z ∈ K, stdPlaneOrientation.areaForm y z ≤ 1 := by
  change y ∈ (symplecticPolarDual K hK : Set ℝ²) ↔ _; rw [coe_symplecticPolarDual]
  refine ⟨fun ⟨w, hw, hw_eq⟩ z hz ↦ ?_, fun hy ↦ ⟨symplecticRot.symm y,
    mem_polarBody.mpr fun z hz ↦ (inner_symplecticRot_symm z y).trans_le (hy z hz),
    symplecticRot.apply_symm_apply y⟩⟩
  subst hw_eq; have h := mem_polarBody.mp hw z hz
  rwa [← symplecticRot.symm_apply_apply w, inner_symplecticRot_symm] at h
/-- Radial formula for $K^*$: $\Gamma_{K^*}(\theta) = h_K(e(\theta+\pi/2))^{-1}$. -/
theorem radialFun_symplecticPolarDual (K : ConvexBody ℝ²)
    (hK : (0 : ℝ²) ∈ interior (K : Set ℝ²)) (θ : ℝ) :
    Convex.radialFun (symplecticPolarDual K hK : Set ℝ²) (planarUnitVec θ) =
      (K.innerSupportFun (planarUnitVec (θ + Real.pi / 2)))⁻¹ := by
  set u := planarUnitVec (θ + Real.pi / 2); have hpos : 0 < K.innerSupportFun u :=
    (K.gauge_polarBody_eq_innerSupportFun hK u) ▸
      (gauge_pos_iff (K.zero_mem_interior_polarBody hK)).mpr (planarUnitVec_ne_zero _)
  rw [coe_symplecticPolarDual, Convex.radialFun_image_linearIsometryEquiv,
    symplecticRot_symm_planarUnitVec, Convex.radialFun_def]
  have hset : {c : ℝ | 0 ≤ c ∧ c • u ∈ (K.polarBody hK : Set ℝ²)} =
      Icc 0 (K.innerSupportFun u)⁻¹ := by
    ext c; rw [mem_ofPred_eq, mem_Icc]; refine and_congr_right fun hc ↦ ?_
    change (c • u ∈ K.polarBody hK) ↔ _; rw [mem_polarBody]; rcases hc.eq_or_lt with rfl | hc_pos
    · exact ⟨fun _ ↦ inv_nonneg.mpr hpos.le, fun _ _ _ ↦ by simp⟩
    · have hstep (z : ℝ²) : inner ℝ z (c • u) ≤ 1 ↔ inner ℝ z u ≤ c⁻¹ := by
        rw [real_inner_smul_right]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · simpa [inv_mul_cancel_left₀ hc_pos.ne'] using
            mul_le_mul_of_nonneg_left h (inv_pos.mpr hc_pos).le
        · simpa [mul_inv_cancel₀ hc_pos.ne'] using mul_le_mul_of_nonneg_left h hc_pos.le
      simp_rw [hstep]; rw [← K.innerSupportFun_le_iff, le_inv_comm₀ hpos hc_pos]
  rw [hset, csSup_Icc (inv_nonneg.mpr hpos.le)]
/-- Minkowski symmetrization $K_s = \frac{1}{2}(K - K)$. -/
noncomputable def symmetrizedBody (K : ConvexBody ℝ²) : ConvexBody ℝ² where
  carrier := (2⁻¹ : ℝ) • ((K : Set ℝ²) - (K : Set ℝ²))
  convex' := (K.convex.sub K.convex).smul (2⁻¹ : ℝ)
  isCompact' := by rw [sub_eq_add_neg]; exact (K.isCompact.add K.isCompact.neg).smul (2⁻¹ : ℝ)
  nonempty' := (K.nonempty.sub K.nonempty).smul_set
@[simp] theorem coe_symmetrizedBody (K : ConvexBody ℝ²) :
    (symmetrizedBody K : Set ℝ²) = (2⁻¹ : ℝ) • ((K : Set ℝ²) - (K : Set ℝ²)) := by rfl
@[simp] theorem mem_symmetrizedBody_iff {K : ConvexBody ℝ²} {z : ℝ²} :
    z ∈ symmetrizedBody K ↔ z ∈ (2⁻¹ : ℝ) • ((K : Set ℝ²) - (K : Set ℝ²)) := by rfl
/-- Full-dimensional convex-body closure for `symmetrizedBody K`. -/
theorem isConvexBody_symmetrizedBody {K : ConvexBody ℝ²}
    (hne : (interior (K : Set ℝ²)).Nonempty) : Convex.IsConvexBody (symmetrizedBody K : Set ℝ²) :=
  (Convex.IsConvexBody.differenceBody ⟨K.convex, K.isCompact, hne⟩).smul (by norm_num)
/-- Whenever `K` has nonempty interior, $0 \in \mathrm{int}(K_s)$. -/
theorem zero_mem_interior_symmetrizedBody {K : ConvexBody ℝ²}
    (hne : (interior (K : Set ℝ²)).Nonempty) :
    (0 : ℝ²) ∈ interior (symmetrizedBody K : Set ℝ²) := by
  obtain ⟨p₀, hp₀⟩ := hne; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
  refine mem_interior.mpr ⟨Metric.ball 0 ε, fun v hv ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hε⟩; rw [Metric.mem_ball, dist_zero_right] at hv
  exact ⟨(p₀ + v) - (p₀ - v), ⟨p₀ + v, interior_subset
      (hball (by rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left])), p₀ - v,
    interior_subset
      (hball (by rwa [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg])), rfl⟩,
    by ext i; fin_cases i <;> simp <;> ring⟩
/-- Support function of `symmetrizedBody K`: $H_{K_s}(u) = \frac{1}{2}(H_K(u) + H_K(-u))$. -/
theorem innerSupportFun_symmetrizedBody (K : ConvexBody ℝ²) (u : ℝ²) :
    (symmetrizedBody K).innerSupportFun u =
      2⁻¹ * (K.innerSupportFun u + K.innerSupportFun (-u)) := by
  refine le_antisymm ((symmetrizedBody K).innerSupportFun_le_iff.mpr ?_) ?_
  · rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    have hy_le := K.inner_le_innerSupportFun (-u) hy; rw [inner_neg_right] at hy_le
    rw [real_inner_smul_left, inner_sub_left]; linarith [K.inner_le_innerSupportFun u hx]
  · obtain ⟨x, hx, hxu⟩ := K.exists_mem_inner_eq_innerSupportFun u
    obtain ⟨y, hy, hyu⟩ := K.exists_mem_inner_eq_innerSupportFun (-u); rw [inner_neg_right] at hyu
    have hle := (symmetrizedBody K).inner_le_innerSupportFun u
      (mem_symmetrizedBody_iff.mpr ⟨x - y, ⟨x, hx, y, hy, rfl⟩, rfl⟩)
    rw [real_inner_smul_left, inner_sub_left] at hle; linarith
/-- Planar directional width viewed from angle $\theta$. -/
noncomputable def planarWidth (K : ConvexBody ℝ²) (θ : ℝ) : ℝ :=
  K.innerSupportFun (planarUnitVec (θ + Real.pi / 2)) +
    K.innerSupportFun (planarUnitVec (θ - Real.pi / 2))
theorem planarWidth_def (K : ConvexBody ℝ²) (θ : ℝ) : planarWidth K θ =
    K.innerSupportFun (planarUnitVec (θ + Real.pi / 2)) +
      K.innerSupportFun (planarUnitVec (θ - Real.pi / 2)) := by rfl
private lemma planarUnitVec_sub_pi_div_two_eq_neg (θ : ℝ) :
    planarUnitVec (θ - Real.pi / 2) = -planarUnitVec (θ + Real.pi / 2) := by
  ext i; fin_cases i <;> simp [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
/-- Every convex body with nonempty interior has strictly positive planar width everywhere. -/
theorem planarWidth_pos_of_nonempty_interior {K : ConvexBody ℝ²}
    (hne : (interior (K : Set ℝ²)).Nonempty) (θ : ℝ) : 0 < planarWidth K θ := by
  have hKs := zero_mem_interior_symmetrizedBody hne
  have hpos : 0 < (symmetrizedBody K).innerSupportFun (planarUnitVec (θ + Real.pi / 2)) :=
    ((symmetrizedBody K).gauge_polarBody_eq_innerSupportFun hKs _) ▸ (gauge_pos_iff
      ((symmetrizedBody K).zero_mem_interior_polarBody hKs)).mpr (planarUnitVec_ne_zero _)
  rw [innerSupportFun_symmetrizedBody, ← planarUnitVec_sub_pi_div_two_eq_neg,
    ← planarWidth_def] at hpos; linarith
@[simp] theorem planarWidth_symmetrizedBody (K : ConvexBody ℝ²) (θ : ℝ) :
    planarWidth (symmetrizedBody K) θ = planarWidth K θ := by
  rw [planarWidth_def, planarWidth_def, innerSupportFun_symmetrizedBody,
    innerSupportFun_symmetrizedBody, planarUnitVec_sub_pi_div_two_eq_neg, neg_neg]; ring
/-- Radial formula for $(K_s)^*$: $\Gamma_{(K_s)^*}(\theta) = 2 / w_K(\theta)$. -/
theorem radialFun_symplecticPolarDual_symmetrizedBody (K : ConvexBody ℝ²)
    (hKs : (0 : ℝ²) ∈ interior (symmetrizedBody K : Set ℝ²)) (θ : ℝ) :
    Convex.radialFun (symplecticPolarDual (symmetrizedBody K) hKs : Set ℝ²) (planarUnitVec θ) =
      2 / planarWidth K θ := by
  rw [radialFun_symplecticPolarDual, innerSupportFun_symmetrizedBody,
    ← planarUnitVec_sub_pi_div_two_eq_neg, ← planarWidth_def,
    show 2⁻¹ * planarWidth K θ = planarWidth K θ / 2 by ring, inv_div]
/-! ### Focal Ellipses, Parameterization, and Tangent Support Lines -/
/-- The focal ellipse $\{ P \in \mathbb{R}^2 \mid |F_1 P| + |F_2 P| = 2 a \}$. -/
def focalEllipse (F₁ F₂ : ℝ²) (a : ℝ) : Set ℝ² := {P | dist F₁ P + dist F₂ P = 2 * a}
theorem focalEllipse_def (F₁ F₂ : ℝ²) (a : ℝ) :
    focalEllipse F₁ F₂ a = {P | dist F₁ P + dist F₂ P = 2 * a} := by rfl
@[simp] theorem mem_focalEllipse_iff {F₁ F₂ P : ℝ²} {a : ℝ} :
    P ∈ focalEllipse F₁ F₂ a ↔ dist F₁ P + dist F₂ P = 2 * a := by rfl
/-- The closed focal region $\{ P \in \mathbb{R}^2 \mid |F_1 P| + |F_2 P| \le 2 a \}$. -/
def focalRegion (F₁ F₂ : ℝ²) (a : ℝ) : Set ℝ² := {P | dist F₁ P + dist F₂ P ≤ 2 * a}
theorem focalRegion_def (F₁ F₂ : ℝ²) (a : ℝ) :
    focalRegion F₁ F₂ a = {P | dist F₁ P + dist F₂ P ≤ 2 * a} := by rfl
@[simp] theorem mem_focalRegion_iff {F₁ F₂ P : ℝ²} {a : ℝ} :
    P ∈ focalRegion F₁ F₂ a ↔ dist F₁ P + dist F₂ P ≤ 2 * a := by rfl
/-- The focal ellipse with foci $F_1, F_2$ passing through $D$. -/
noncomputable def focalEllipseThrough (F₁ F₂ D : ℝ²) : Set ℝ² :=
  focalEllipse F₁ F₂ ((dist F₁ D + dist F₂ D) / 2)
theorem focalEllipseThrough_def (F₁ F₂ D : ℝ²) :
    focalEllipseThrough F₁ F₂ D = focalEllipse F₁ F₂ ((dist F₁ D + dist F₂ D) / 2) := by rfl
@[simp] theorem mem_focalEllipseThrough_iff {F₁ F₂ D P : ℝ²} :
    P ∈ focalEllipseThrough F₁ F₂ D ↔ dist F₁ P + dist F₂ P = dist F₁ D + dist F₂ D := by
  rw [focalEllipseThrough_def, mem_focalEllipse_iff]; ring_nf
theorem self_mem_focalEllipseThrough (F₁ F₂ D : ℝ²) : D ∈ focalEllipseThrough F₁ F₂ D := by simp
/-- Eccentricity $|F_1 F_2| / (2 a)$ of `focalEllipse F₁ F₂ a`. -/
noncomputable def focalEccentricity (F₁ F₂ : ℝ²) (a : ℝ) : ℝ := dist F₁ F₂ / (2 * a)
theorem focalEccentricity_def (F₁ F₂ : ℝ²) (a : ℝ) :
    focalEccentricity F₁ F₂ a = dist F₁ F₂ / (2 * a) := by rfl
/-- Every focal ellipse is contained in its closed focal region. -/
theorem focalEllipse_subset_focalRegion (F₁ F₂ : ℝ²) (a : ℝ) :
    focalEllipse F₁ F₂ a ⊆ focalRegion F₁ F₂ a := fun _ hP ↦
  mem_focalRegion_iff.mpr (mem_focalEllipse_iff.mp hP).le
/-- Every closed focal region `focalRegion F₁ F₂ a` is convex. -/
theorem convex_focalRegion (F₁ F₂ : ℝ²) (a : ℝ) : Convex ℝ (focalRegion F₁ F₂ a) := by
  intro P hP Q hQ t₁ t₂ ht₁ ht₂ ht; rw [mem_focalRegion_iff] at hP hQ ⊢
  have hd (F : ℝ²) : dist F (t₁ • P + t₂ • Q) ≤ t₁ * dist F P + t₂ * dist F Q := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show F - (t₁ • P + t₂ • Q) = t₁ • (F - P) + t₂ • (F - Q) by
        nth_rw 1 [← one_smul ℝ F, ← ht]; rw [add_smul, smul_sub, smul_sub]; abel]
    exact (norm_add_le _ _).trans
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₁, Real.norm_of_nonneg ht₂])
  linarith [hd F₁, hd F₂, mul_le_mul_of_nonneg_left hP ht₁, mul_le_mul_of_nonneg_left hQ ht₂,
    show t₁ * (2 * a) + t₂ * (2 * a) = 2 * a by linear_combination 2 * a * ht]
private lemma continuous_focalDistSum (F₁ F₂ : ℝ²) :
    Continuous fun P : ℝ² ↦ dist F₁ P + dist F₂ P :=
  (continuous_const.dist continuous_id).add (continuous_const.dist continuous_id)
/-- Every closed focal region `focalRegion F₁ F₂ a` is compact. -/
theorem isCompact_focalRegion (F₁ F₂ : ℝ²) (a : ℝ) : IsCompact (focalRegion F₁ F₂ a) :=
  (isCompact_closedBall F₁ (2 * a)).of_isClosed_subset
    (by rw [focalRegion_def]; exact isClosed_le (continuous_focalDistSum F₁ F₂) continuous_const)
    (fun P hP ↦ Metric.mem_closedBall'.mpr
      (by linarith [mem_focalRegion_iff.mp hP, dist_nonneg (x := F₂) (y := P)]))
/-- Every focal ellipse `focalEllipse F₁ F₂ a` is compact. -/
theorem isCompact_focalEllipse (F₁ F₂ : ℝ²) (a : ℝ) : IsCompact (focalEllipse F₁ F₂ a) :=
  (isCompact_focalRegion F₁ F₂ a).of_isClosed_subset
    (by rw [focalEllipse_def]; exact isClosed_eq (continuous_focalDistSum F₁ F₂) continuous_const)
    (focalEllipse_subset_focalRegion F₁ F₂ a)
/-- Identification of `focalEllipse` with `axisEllipseBoundary` for foci $c \pm (f, 0)$. -/
theorem focalEllipse_axis_eq_axisEllipseBoundary (c : ℝ²) {f a : ℝ} (hf : 0 ≤ f) (hfa : f < a) :
    focalEllipse (c - WithLp.toLp 2 ![f, 0]) (c + WithLp.toLp 2 ![f, 0]) a =
      axisEllipseBoundary c a (Real.sqrt (a ^ 2 - f ^ 2)) := by
  ext P; rw [mem_focalEllipse_iff, mem_axisEllipseBoundary_iff]
  set x := P 0 - c 0; set y := P 1 - c 1; set b := Real.sqrt (a ^ 2 - f ^ 2)
  have hd (s : ℝ) : dist (c + WithLp.toLp 2 ![s, 0]) P = Real.sqrt ((x - s) ^ 2 + y ^ 2) := by
    rw [dist_comm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_finTwo]; congr 1
    simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, x, y]
    ring
  rw [show c - WithLp.toLp 2 ![f, 0] = c + WithLp.toLp 2 ![-f, 0] by
    ext i; fin_cases i <;> simp [sub_eq_add_neg], hd (-f), hd f, sub_neg_eq_add]
  set r₁ := Real.sqrt ((x + f) ^ 2 + y ^ 2); set r₂ := Real.sqrt ((x - f) ^ 2 + y ^ 2)
  have ha : 0 < a := lt_of_le_of_lt hf hfa; have hbsq : 0 < a ^ 2 - f ^ 2 := (by nlinarith)
  rw [show b ^ 2 = a ^ 2 - f ^ 2 from Real.sq_sqrt hbsq.le]
  have hr₁_sq : r₁ ^ 2 = (x + f) ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hr₂_sq : r₂ ^ 2 = (x - f) ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  set rhs := 2 * a ^ 2 - x ^ 2 - f ^ 2 - y ^ 2
  have hid₁ : (r₁ + r₂) ^ 2 - (2 * a) ^ 2 = 2 * (r₁ * r₂ - rhs) :=
    (by dsimp [rhs]; linear_combination hr₁_sq + hr₂_sq)
  have hid₂ : rhs ^ 2 - (r₁ * r₂) ^ 2 = 4 * ((a ^ 2 - f ^ 2) * (a ^ 2 - x ^ 2) - a ^ 2 * y ^ 2) :=
    (by rw [mul_pow, hr₁_sq, hr₂_sq]; dsimp [rhs]; ring)
  refine ⟨fun hsum ↦ ?_, fun heq ↦ ?_⟩
  · field_simp [ha.ne', hbsq.ne']
    rw [show r₁ * r₂ = rhs by rw [hsum] at hid₁; linarith] at hid₂; linarith
  · have hclr : (a ^ 2 - f ^ 2) * x ^ 2 + a ^ 2 * y ^ 2 = a ^ 2 * (a ^ 2 - f ^ 2) :=
      (by field_simp [ha.ne', hbsq.ne'] at heq; linarith)
    have hx := le_of_mul_le_mul_left (by linarith [mul_nonneg (sq_nonneg a) (sq_nonneg y)] :
      (a ^ 2 - f ^ 2) * x ^ 2 ≤ (a ^ 2 - f ^ 2) * a ^ 2) hbsq
    have hrhs_nn : 0 ≤ rhs := nonneg_of_mul_nonneg_right
      (by dsimp [rhs]; nlinarith [sq_nonneg f] : 0 ≤ a ^ 2 * rhs) (sq_pos_of_pos ha)
    have hr₁_nn : 0 ≤ r₁ := Real.sqrt_nonneg _; have hr₂_nn : 0 ≤ r₂ := Real.sqrt_nonneg _
    have hp := (sq_eq_sq₀ (mul_nonneg hr₁_nn hr₂_nn) hrhs_nn).mp (by linarith [hid₂])
    exact (sq_eq_sq₀ (add_nonneg hr₁_nn hr₂_nn) (by positivity)).mp (by linarith [hid₁])
/-- Unit major-axis direction from $F_1$ to $F_2$ (defaulting to $(1, 0)$ when $F_1 = F_2$). -/
noncomputable def focalMajorDir (F₁ F₂ : ℝ²) : ℝ² :=
  if F₁ = F₂ then planarUnitVec 0 else (dist F₁ F₂)⁻¹ • (F₂ - F₁)
theorem focalMajorDir_def (F₁ F₂ : ℝ²) : focalMajorDir F₁ F₂ =
    if F₁ = F₂ then planarUnitVec 0 else (dist F₁ F₂)⁻¹ • (F₂ - F₁) := by rfl
@[simp] theorem norm_focalMajorDir (F₁ F₂ : ℝ²) : ‖focalMajorDir F₁ F₂‖ = 1 := by
  rw [focalMajorDir_def]; split_ifs with h
  · exact norm_planarUnitVec 0
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (dist_pos.mpr h).le), ← dist_eq_norm',
      inv_mul_cancel₀ (dist_pos.mpr h).ne']
private lemma norm_sq_focalFrame (F₁ F₂ : ℝ²) (x y : ℝ) :
    ‖x • focalMajorDir F₁ F₂ + y • symplecticRot.symm (focalMajorDir F₁ F₂)‖ ^ 2 =
      x ^ 2 + y ^ 2 := by
  have hsq : focalMajorDir F₁ F₂ 0 ^ 2 + focalMajorDir F₁ F₂ 1 ^ 2 = 1 :=
    (by rw [← norm_sq_finTwo, norm_focalMajorDir, one_pow])
  rw [norm_sq_finTwo]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    symplecticRot_symm_apply_zero, symplecticRot_symm_apply_one]
  linear_combination (x ^ 2 + y ^ 2) * hsq
/-- Trigonometric parameterization $\theta \mapsto C + (a \cos\theta)e_1 + (b \sin\theta)e_2$. -/
noncomputable def focalEllipseParam (F₁ F₂ : ℝ²) (a θ : ℝ) : ℝ² :=
  midpoint ℝ F₁ F₂ + (a * Real.cos θ) • focalMajorDir F₁ F₂ +
    (Real.sqrt (a ^ 2 - (dist F₁ F₂ / 2) ^ 2) * Real.sin θ) •
      symplecticRot.symm (focalMajorDir F₁ F₂)
theorem focalEllipseParam_def (F₁ F₂ : ℝ²) (a θ : ℝ) :
    focalEllipseParam F₁ F₂ a θ = midpoint ℝ F₁ F₂ + (a * Real.cos θ) • focalMajorDir F₁ F₂ +
      (Real.sqrt (a ^ 2 - (dist F₁ F₂ / 2) ^ 2) * Real.sin θ) •
        symplecticRot.symm (focalMajorDir F₁ F₂) := by rfl
/-- For $|F_1 F_2| < 2 a$, `Set.range (focalEllipseParam F₁ F₂ a) = focalEllipse F₁ F₂ a`. -/
theorem range_focalEllipseParam {F₁ F₂ : ℝ²} {a : ℝ} (ha : dist F₁ F₂ < 2 * a) :
    Set.range (focalEllipseParam F₁ F₂ a) = focalEllipse F₁ F₂ a := by
  set C := midpoint ℝ F₁ F₂; set f := dist F₁ F₂ / 2; set b := Real.sqrt (a ^ 2 - f ^ 2)
  set e₁ := focalMajorDir F₁ F₂; set e₂ := symplecticRot.symm e₁
  have ha_pos : 0 < a := (by linarith [dist_nonneg (x := F₁) (y := F₂)])
  have hb_pos : 0 < b :=
    Real.sqrt_pos.mpr (by dsimp [f]; nlinarith [dist_nonneg (x := F₁) (y := F₂)])
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := (by rw [← norm_sq_finTwo, norm_focalMajorDir, one_pow])
  let Φ (u : ℝ²) : ℝ² := C + u 0 • e₁ + u 1 • e₂
  let Ψ (P : ℝ²) : ℝ² := WithLp.toLp 2 ![inner ℝ (P - C) e₁, inner ℝ (P - C) e₂]
  have hΦΨ (P : ℝ²) : Φ (Ψ P) = P := by
    ext i; fin_cases i <;> simp only [Φ, Ψ, e₂, Fin.zero_eta, Fin.mk_one, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_finTwo, symplecticRot_symm_apply_zero, symplecticRot_symm_apply_one]
    · linear_combination (P 0 - C 0) * he₁_sq
    · linear_combination (P 1 - C 1) * he₁_sq
  have hdist (u v : ℝ²) : dist (Φ u) (Φ v) = dist u v := (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    (by rw [dist_eq_norm, dist_eq_norm, show Φ u - Φ v = (u 0 - v 0) • e₁ + (u 1 - v 1) • e₂ by
          dsimp [Φ]; rw [sub_smul, sub_smul]; abel, norm_sq_focalFrame, norm_sq_finTwo]; simp)
  set w : ℝ² := WithLp.toLp 2 ![f, 0]; have hfw : f • e₁ = (2⁻¹ : ℝ) • (F₂ - F₁) := by
    dsimp [f, e₁]; rw [focalMajorDir_def]; split_ifs with h
    · subst h; simp [dist_self]
    · rw [smul_smul, show dist F₁ F₂ / 2 * (dist F₁ F₂)⁻¹ = (2⁻¹ : ℝ) by
        field_simp [(dist_pos.mpr h).ne']]
  have hfoci : Φ (-w) = F₁ ∧ Φ w = F₂ := by
    dsimp [Φ, C]; rw [midpoint_eq_smul_add, invOf_eq_inv]
    change (2⁻¹ : ℝ) • (F₁ + F₂) + (-f) • e₁ + (-0 : ℝ) • e₂ = F₁ ∧
      (2⁻¹ : ℝ) • (F₁ + F₂) + f • e₁ + (0 : ℝ) • e₂ = F₂
    rw [neg_smul, hfw]; refine ⟨?_, ?_⟩ <;> (ext i; fin_cases i <;> simp <;> ring)
  have hstd : Set.range (fun θ : ℝ ↦ (WithLp.toLp 2 ![a * Real.cos θ, b * Real.sin θ] : ℝ²)) =
      focalEllipse (-w) w a := by
    have hax := focalEllipse_axis_eq_axisEllipseBoundary 0
      (by dsimp [f]; positivity : 0 ≤ f) (by dsimp [f]; linarith : f < a)
    rw [zero_sub, zero_add] at hax; rw [hax]; ext u; rw [mem_range, mem_axisEllipseBoundary_iff]
    simp only [PiLp.zero_apply, sub_zero]; refine ⟨fun ⟨θ, hθ⟩ ↦ ?_, fun hu ↦ ?_⟩
    · subst hθ; change (a * Real.cos θ) ^ 2 / a ^ 2 + (b * Real.sin θ) ^ 2 / b ^ 2 = 1
      field_simp [ha_pos.ne', hb_pos.ne']; exact Real.cos_sq_add_sin_sq θ
    · set z : ℂ := ⟨u 0 / a, u 1 / b⟩
      have hzn : ‖z‖ = 1 := (Complex.norm_eq_sqrt_sq_add_sq z).trans ((congrArg Real.sqrt
        (by dsimp [z, b]; rw [div_pow, div_pow]; exact hu)).trans Real.sqrt_one)
      have hzne : z ≠ 0 := fun h0 ↦ (by rw [h0, norm_zero] at hzn; norm_num at hzn)
      refine ⟨z.arg, ?_⟩; ext i; fin_cases i
      · change a * Real.cos z.arg = u 0; rw [Complex.cos_arg hzne, hzn, div_one]
        exact mul_div_cancel₀ _ ha_pos.ne'
      · change b * Real.sin z.arg = u 1; rw [Complex.sin_arg, hzn, div_one]
        exact mul_div_cancel₀ _ hb_pos.ne'
  rw [show focalEllipseParam F₁ F₂ a = Φ ∘ fun θ ↦ WithLp.toLp 2 ![a * Real.cos θ, b * Real.sin θ]
    from funext fun θ ↦ (by ext i; rw [focalEllipseParam_def]; rfl), Set.range_comp, hstd]
  refine Set.ext fun P ↦ ⟨fun ⟨u, hu, h⟩ ↦ ?_, fun hP ↦ ⟨Ψ P, ?_, hΦΨ P⟩⟩
  · subst h; rw [mem_focalEllipse_iff] at hu ⊢; rwa [← hfoci.1, ← hfoci.2, hdist, hdist]
  · rw [mem_focalEllipse_iff] at hP ⊢; rwa [← hdist (-w), ← hdist w, hfoci.1, hfoci.2, hΦΨ]
/-- Every nondegenerate focal ellipse ($|F_1 F_2| < 2 a$) is nonempty. -/
theorem nonempty_focalEllipse {F₁ F₂ : ℝ²} {a : ℝ} (ha : dist F₁ F₂ < 2 * a) :
    (focalEllipse F₁ F₂ a).Nonempty :=
  ⟨focalEllipseParam F₁ F₂ a 0, by rw [← range_focalEllipseParam ha]; exact ⟨0, rfl⟩⟩
/-- Outward focal bisector normal $N = |F_1 D|^{-1}(D - F_1) + |F_2 D|^{-1}(D - F_2)$. -/
noncomputable def focalOutwardNormal (F₁ F₂ D : ℝ²) : ℝ² :=
  (dist F₁ D)⁻¹ • (D - F₁) + (dist F₂ D)⁻¹ • (D - F₂)
theorem focalOutwardNormal_def (F₁ F₂ D : ℝ²) :
    focalOutwardNormal F₁ F₂ D = (dist F₁ D)⁻¹ • (D - F₁) + (dist F₂ D)⁻¹ • (D - F₂) := by rfl
private lemma dist_foci_pos_of_mem_focalEllipse {F₁ F₂ D : ℝ²} {a : ℝ}
    (ha : dist F₁ F₂ < 2 * a) (hD : D ∈ focalEllipse F₁ F₂ a) :
    0 < dist F₁ D ∧ 0 < dist F₂ D := by
  rw [mem_focalEllipse_iff] at hD
  exact ⟨dist_pos.mpr fun h ↦
      (by subst h; rw [dist_self, zero_add] at hD; linarith [dist_comm F₁ F₂]),
    dist_pos.mpr fun h ↦ (by subst h; rw [dist_self, add_zero] at hD; linarith)⟩
private lemma focal_unit_ray_bound {F D P : ℝ²} (hFD : 0 < dist F D) :
    let u := (dist F D)⁻¹ • (D - F)
    ‖u‖ = 1 ∧ D - F = dist F D • u ∧ inner ℝ (P - D) u = inner ℝ (P - F) u - dist F D ∧
      inner ℝ (P - F) u ≤ dist F P := by
  intro u; have hu : ‖u‖ = 1 := (by dsimp [u]; rw [norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hFD.le), ← dist_eq_norm', inv_mul_cancel₀ hFD.ne'])
  have hDF : inner ℝ (D - F) u = dist F D := (by dsimp [u]; rw [real_inner_smul_right,
    real_inner_self_eq_norm_sq, ← dist_eq_norm']; field_simp [hFD.ne'])
  exact ⟨hu, by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hFD.ne', one_smul],
    by rw [show P - D = (P - F) - (D - F) by abel, inner_sub_left, hDF],
    (real_inner_le_norm _ _).trans_eq (by rw [hu, mul_one, dist_eq_norm'])⟩
/-- On a nondegenerate focal ellipse ($|F_1 F_2| < 2 a$), `focalOutwardNormal F₁ F₂ D ≠ 0`. -/
theorem focalOutwardNormal_ne_zero {F₁ F₂ D : ℝ²} {a : ℝ}
    (ha : dist F₁ F₂ < 2 * a) (hD : D ∈ focalEllipse F₁ F₂ a) :
    focalOutwardNormal F₁ F₂ D ≠ 0 := by
  obtain ⟨hF₁D, hF₂D⟩ := dist_foci_pos_of_mem_focalEllipse ha hD
  set u₁ := (dist F₁ D)⁻¹ • (D - F₁); set u₂ := (dist F₂ D)⁻¹ • (D - F₂)
  obtain ⟨hu₁, hd₁, -, -⟩ := focal_unit_ray_bound (P := D) hF₁D
  obtain ⟨-, hd₂, -, -⟩ := focal_unit_ray_bound (P := D) hF₂D
  intro hzero; have hzero' : u₁ + u₂ = 0 := hzero
  have hF₁F₂ : F₂ - F₁ = (dist F₁ D + dist F₂ D) • u₁ := by
    rw [show F₂ - F₁ = (D - F₁) - (D - F₂) by abel, hd₁, hd₂]
    change dist F₁ D • u₁ - dist F₂ D • u₂ = _
    rw [eq_neg_of_add_eq_zero_right hzero', smul_neg, sub_neg_eq_add, ← add_smul]
  have hdist : dist F₁ F₂ = 2 * a := by
    rw [dist_eq_norm', hF₁F₂, norm_smul, mem_focalEllipse_iff.mp hD,
      Real.norm_of_nonneg (by linarith [dist_nonneg (x := F₁) (y := F₂)]), hu₁, mul_one]
  linarith
/-- Tangent line $\{ P \in \mathbb{R}^2 \mid \langle P - D, N(F_1, F_2, D) \rangle = 0 \}$. -/
noncomputable def focalEllipseTangentLine (F₁ F₂ D : ℝ²) : AffineSubspace ℝ ℝ² where
  carrier := {P | inner ℝ (P - D) (focalOutwardNormal F₁ F₂ D) = 0}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [mem_ofPred_eq, vsub_eq_sub, vadd_eq_add] at hp₁ hp₂ hp₃ ⊢
    rw [show c • (p₁ - p₂) + p₃ - D = c • ((p₁ - D) - (p₂ - D)) + (p₃ - D) by
      ext i; fin_cases i <;> simp <;> ring,
      inner_add_left, real_inner_smul_left, inner_sub_left, hp₁, hp₂, hp₃]; ring
theorem focalEllipseTangentLine_def (F₁ F₂ D : ℝ²) : (focalEllipseTangentLine F₁ F₂ D : Set ℝ²) =
    {P | inner ℝ (P - D) (focalOutwardNormal F₁ F₂ D) = 0} := by rfl
@[simp] theorem mem_focalEllipseTangentLine_iff {F₁ F₂ D P : ℝ²} :
    P ∈ focalEllipseTangentLine F₁ F₂ D ↔
      inner ℝ (P - D) (focalOutwardNormal F₁ F₂ D) = 0 := by rfl
theorem self_mem_focalEllipseTangentLine (F₁ F₂ D : ℝ²) :
    D ∈ focalEllipseTangentLine F₁ F₂ D := by simp
/-- Supporting half-plane inequality for `focalRegion F₁ F₂ a` at $D$. -/
theorem inner_focalOutwardNormal_nonpos {F₁ F₂ D P : ℝ²} {a : ℝ}
    (ha : dist F₁ F₂ < 2 * a) (hD : D ∈ focalEllipse F₁ F₂ a) (hP : P ∈ focalRegion F₁ F₂ a) :
    inner ℝ (P - D) (focalOutwardNormal F₁ F₂ D) ≤ 0 := by
  obtain ⟨hF₁D, hF₂D⟩ := dist_foci_pos_of_mem_focalEllipse ha hD
  obtain ⟨-, -, h₁_eq, h₁_le⟩ := focal_unit_ray_bound (P := P) hF₁D
  obtain ⟨-, -, h₂_eq, h₂_le⟩ := focal_unit_ray_bound (P := P) hF₂D
  rw [focalOutwardNormal_def, inner_add_right, h₁_eq, h₂_eq]
  linarith [mem_focalEllipse_iff.mp hD, mem_focalRegion_iff.mp hP]
/-- For $|F_1 F_2| < 2 a$, `frontier (focalRegion F₁ F₂ a) = focalEllipse F₁ F₂ a`. -/
theorem frontier_focalRegion {F₁ F₂ : ℝ²} {a : ℝ} (ha : dist F₁ F₂ < 2 * a) :
    frontier (focalRegion F₁ F₂ a) = focalEllipse F₁ F₂ a := by
  ext P; simp only [frontier, Set.mem_sdiff, (isCompact_focalRegion F₁ F₂ a).isClosed.closure_eq,
    mem_focalRegion_iff, mem_focalEllipse_iff]
  refine ⟨fun ⟨hle, hnotint⟩ ↦ le_antisymm hle (not_lt.mp fun hlt ↦ hnotint (mem_interior.mpr
    ⟨{Q | dist F₁ Q + dist F₂ Q < 2 * a}, fun _ hQ ↦ mem_focalRegion_iff.mpr hQ.le,
      isOpen_lt (continuous_focalDistSum F₁ F₂) continuous_const, hlt⟩)),
    fun heq ↦ ⟨heq.le, fun hint ↦ ?_⟩⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior P hint
  set N := focalOutwardNormal F₁ F₂ P; have hN : 0 < ‖N‖ :=
    norm_pos_iff.mpr (focalOutwardNormal_ne_zero ha (mem_focalEllipse_iff.mpr heq))
  set t := ε / (2 * ‖N‖); have ht : 0 < t := div_pos hε (by positivity)
  have hmem := inner_focalOutwardNormal_nonpos (P := P + t • N) ha (mem_focalEllipse_iff.mpr heq)
    (interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.le, show t * ‖N‖ = ε / 2 by dsimp [t]; field_simp [hN.ne']]
      exact half_lt_self hε)))
  rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hmem
  linarith [mul_pos ht (sq_pos_of_pos hN)]
private lemma sub_eq_dist_smul_of_inner_eq {F P u : ℝ²} (hu : ‖u‖ = 1)
    (h : inner ℝ (P - F) u = dist F P) : P - F = dist F P • u := by
  rw [dist_eq_norm'] at h ⊢; exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      hu, mul_one, h]; ring)))
/-- Strict supporting-line intersection: `focalRegion ∩ focalEllipseTangentLine = {D}`. -/
theorem focalRegion_inter_focalEllipseTangentLine {F₁ F₂ D : ℝ²} {a : ℝ}
    (ha : dist F₁ F₂ < 2 * a) (hD : D ∈ focalEllipse F₁ F₂ a) :
    focalRegion F₁ F₂ a ∩ (focalEllipseTangentLine F₁ F₂ D : Set ℝ²) = {D} := by
  refine Subset.antisymm (fun P ⟨hP_reg, hP_tan⟩ ↦ ?_) (singleton_subset_iff.mpr
    ⟨focalEllipse_subset_focalRegion F₁ F₂ a hD, self_mem_focalEllipseTangentLine F₁ F₂ D⟩)
  rw [mem_singleton_iff]; have hN_ne := focalOutwardNormal_ne_zero ha hD
  obtain ⟨hF₁D, hF₂D⟩ := dist_foci_pos_of_mem_focalEllipse ha hD
  rw [mem_focalEllipse_iff] at hD; rw [mem_focalRegion_iff] at hP_reg
  change inner ℝ (P - D) (focalOutwardNormal F₁ F₂ D) = 0 at hP_tan
  obtain ⟨hu₁, hDF₁, h₁_eq, h₁_le⟩ := focal_unit_ray_bound (P := P) hF₁D
  obtain ⟨hu₂, hDF₂, h₂_eq, h₂_le⟩ := focal_unit_ray_bound (P := P) hF₂D
  rw [focalOutwardNormal_def, inner_add_right, h₁_eq, h₂_eq] at hP_tan
  set u₁ := (dist F₁ D)⁻¹ • (D - F₁); set u₂ := (dist F₂ D)⁻¹ • (D - F₂)
  have hc₁ : P - F₁ = dist F₁ P • u₁ := sub_eq_dist_smul_of_inner_eq hu₁ (by linarith)
  have hc₂ : P - F₂ = dist F₂ P • u₂ := sub_eq_dist_smul_of_inner_eq hu₂ (by linarith)
  have hPD : P - D = (dist F₁ P - dist F₁ D) • u₁ :=
    (by rw [show P - D = (P - F₁) - (D - F₁) by abel, hc₁, hDF₁, ← sub_smul])
  have hsmul : (dist F₁ P - dist F₁ D) • focalOutwardNormal F₁ F₂ D = 0 := by
    change (dist F₁ P - dist F₁ D) • (u₁ + u₂) = 0
    rw [smul_add, ← hPD, show dist F₁ P - dist F₁ D = -(dist F₂ P - dist F₂ D) by linarith,
      neg_smul, sub_smul, ← hc₂, ← hDF₂]; abel
  rw [(smul_eq_zero.mp hsmul).resolve_right hN_ne, zero_smul] at hPD; exact sub_eq_zero.mp hPD
/-- `focalEllipse F₁ F₂ a` meets `focalEllipseTangentLine F₁ F₂ D` solely at $\{D\}$. -/
theorem focalEllipse_inter_focalEllipseTangentLine {F₁ F₂ D : ℝ²} {a : ℝ}
    (ha : dist F₁ F₂ < 2 * a) (hD : D ∈ focalEllipse F₁ F₂ a) :
    focalEllipse F₁ F₂ a ∩ (focalEllipseTangentLine F₁ F₂ D : Set ℝ²) = {D} :=
  Subset.antisymm ((inter_subset_inter_left _ (focalEllipse_subset_focalRegion F₁ F₂ a)).trans_eq
    (focalRegion_inter_focalEllipseTangentLine ha hD))
    (singleton_subset_iff.mpr ⟨hD, self_mem_focalEllipseTangentLine F₁ F₂ D⟩)
/-! ### Radial Variation, Shifted-Focus Tangency, and Confocal Hausdorff Bounds -/
/-- Attainment of $\min_{x \in E} \|x\|$ on a nondegenerate focal ellipse $E$. -/
theorem isLeast_norm_focalEllipse {F₁ F₂ : ℝ²} {a : ℝ} (ha : dist F₁ F₂ < 2 * a) :
    IsLeast ((‖·‖) '' focalEllipse F₁ F₂ a) (sInf ((‖·‖) '' focalEllipse F₁ F₂ a)) :=
  let hcpt := (isCompact_focalEllipse F₁ F₂ a).image continuous_norm
  hcpt.isClosed.isLeast_csInf ((nonempty_focalEllipse ha).image _) hcpt.bddBelow
/-- Attainment of $\max_{x \in E} \|x\|$ on a nondegenerate focal ellipse $E$. -/
theorem isGreatest_norm_focalEllipse {F₁ F₂ : ℝ²} {a : ℝ} (ha : dist F₁ F₂ < 2 * a) :
    IsGreatest ((‖·‖) '' focalEllipse F₁ F₂ a) (sSup ((‖·‖) '' focalEllipse F₁ F₂ a)) :=
  let hcpt := (isCompact_focalEllipse F₁ F₂ a).image continuous_norm
  hcpt.isClosed.isGreatest_csSup ((nonempty_focalEllipse ha).image _) hcpt.bddAbove
/-- Radial variation bound: if $|F_1 F_2| \le 2 d$ and $\|C\| \le 2 d$, then $M - m \le 5 d$. -/
theorem focalEllipse_max_norm_sub_min_norm_le {F₁ F₂ : ℝ²} {a d : ℝ}
    (ha : dist F₁ F₂ < 2 * a) (hF : dist F₁ F₂ ≤ 2 * d) (hC : ‖midpoint ℝ F₁ F₂‖ ≤ 2 * d) :
    sSup ((‖·‖) '' focalEllipse F₁ F₂ a) - sInf ((‖·‖) '' focalEllipse F₁ F₂ a) ≤ 5 * d := by
  set C := midpoint ℝ F₁ F₂; set f := dist F₁ F₂ / 2; set b := Real.sqrt (a ^ 2 - f ^ 2)
  set e₁ := focalMajorDir F₁ F₂; have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have hf_nn : 0 ≤ f := (by dsimp [f]; positivity); have hf_lt : f < a := (by dsimp [f]; linarith)
  have hb_sq : b ^ 2 = a ^ 2 - f ^ 2 := Real.sq_sqrt (by nlinarith)
  have hab_le_f : a - b ≤ f := (by nlinarith [show a ^ 2 ≤ (b + f) ^ 2 by nlinarith])
  have hPC (P : ℝ²) (hP : P ∈ focalEllipse F₁ F₂ a) : b ≤ ‖P - C‖ ∧ ‖P - C‖ ≤ a := by
    rw [← range_focalEllipseParam ha] at hP; obtain ⟨θ, rfl⟩ := hP
    have hnorm_sq : ‖focalEllipseParam F₁ F₂ a θ - C‖ ^ 2 =
        (a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2 := by
      rw [focalEllipseParam_def, show C + (a * Real.cos θ) • e₁ +
        (b * Real.sin θ) • symplecticRot.symm e₁ - C = (a * Real.cos θ) • e₁ +
          (b * Real.sin θ) • symplecticRot.symm e₁ by abel, norm_sq_focalFrame]
    exact ⟨(sq_le_sq₀ hb_nn (norm_nonneg _)).mp (by
        rw [hnorm_sq, mul_pow, mul_pow]
        nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ), sq_nonneg f]),
      (sq_le_sq₀ (norm_nonneg _) (lt_of_le_of_lt hf_nn hf_lt).le).mp (by
        rw [hnorm_sq, mul_pow, mul_pow]
        nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.sin θ), sq_nonneg f])⟩
  have hM : sSup ((‖·‖) '' focalEllipse F₁ F₂ a) ≤ 2 * d + a :=
    csSup_le ((nonempty_focalEllipse ha).image _) <| by
      rintro _ ⟨P, hP, rfl⟩; linarith [(hPC P hP).2,
        show ‖P‖ ≤ ‖C‖ + ‖P - C‖ by simpa [add_sub_cancel] using norm_add_le C (P - C)]
  have hm : b - 2 * d ≤ sInf ((‖·‖) '' focalEllipse F₁ F₂ a) :=
    le_csInf ((nonempty_focalEllipse ha).image _) <| by
      rintro _ ⟨P, hP, rfl⟩; linarith [norm_sub_le P C, (hPC P hP).1]
  linarith [show f ≤ d by dsimp [f]; linarith]
/-- Collinearity `Wbtw ℝ B C D` with $C \ne D$ yields equal tangent lines at $D$. -/
theorem focalEllipseTangentLine_eq_of_wbtw (A : ℝ²) {B C D : ℝ²} (hBCD : Wbtw ℝ B C D)
    (hCD : C ≠ D) : focalEllipseTangentLine A B D = focalEllipseTangentLine A C D := by
  have hnorm : focalOutwardNormal A B D = focalOutwardNormal A C D := by
    rw [Wbtw, affineSegment_eq_segment, segment_eq_image] at hBCD
    obtain ⟨t, ⟨_, ht1⟩, ht_eq⟩ := hBCD; subst ht_eq
    have hBD : B ≠ D := fun h ↦ hCD (by dsimp only; rw [h, ← add_smul, sub_add_cancel, one_smul])
    have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 fun h ↦ hCD (by rw [h]; simp))
    have hsub : D - ((1 - t) • B + t • D) = (1 - t) • (D - B) :=
      (by ext i; fin_cases i <;> simp <;> ring)
    rw [focalOutwardNormal_def, focalOutwardNormal_def,
      show dist ((1 - t) • B + t • D) D = (1 - t) * dist B D by
        rw [dist_eq_norm', dist_eq_norm', hsub, norm_smul, Real.norm_of_nonneg h1t_pos.le],
      hsub, smul_smul, show ((1 - t) * dist B D)⁻¹ * (1 - t) = (dist B D)⁻¹ by
        field_simp [h1t_pos.ne', (dist_pos.mpr hBD).ne']]
  ext P; simp [hnorm]
/-- Collinearity `Wbtw ℝ B C D` implies containment of closed focal regions through $D$. -/
theorem focalRegion_subset_of_wbtw (A : ℝ²) {B C D : ℝ²} (hBCD : Wbtw ℝ B C D) :
    focalRegion A C ((dist A D + dist C D) / 2) ⊆
      focalRegion A B ((dist A D + dist B D) / 2) := fun P hP ↦ by
  rw [mem_focalRegion_iff] at hP ⊢; linarith [hBCD.dist_add_dist, dist_triangle B C P]
/-- `focalEllipseThrough A C D` lies in the closed focal region of $A, B$ through $D$. -/
theorem focalEllipseThrough_subset_focalRegion_of_wbtw (A : ℝ²) {B C D : ℝ²}
    (hBCD : Wbtw ℝ B C D) :
    focalEllipseThrough A C D ⊆ focalRegion A B ((dist A D + dist B D) / 2) :=
  (focalEllipse_subset_focalRegion A C _).trans (focalRegion_subset_of_wbtw A hBCD)
/-- Nondegeneracy of both focal ellipses from non-collinearity of $\{A, B, D\}$ and $C \ne D$. -/
theorem dist_lt_dist_add_dist_of_not_collinear_of_wbtw {A B C D : ℝ²}
    (hnc : ¬ Collinear ℝ ({A, B, D} : Set ℝ²)) (hBCD : Wbtw ℝ B C D) (hCD : C ≠ D) :
    dist A B < dist A D + dist B D ∧ dist A C < dist A D + dist C D := by
  have hAC : dist A C < dist A D + dist C D := by
    rw [dist_comm C D, dist_lt_dist_add_dist_iff]; intro hADC
    have hcol : Collinear ℝ ({A, B, C, D} : Set ℝ²) :=
      collinear_insert_insert_of_mem_affineSpan_pair
        (hADC.collinear.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hCD)
        (hBCD.collinear.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hCD)
    exact hnc (hcol.subset (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp))
  exact ⟨by linarith [dist_triangle A C B, dist_comm C B, hBCD.dist_add_dist], hAC⟩
/-- Combined tangency at $D$ and region containment for shifted-focus ellipses under `Wbtw`. -/
theorem focalEllipseThrough_tangent_and_subset_of_wbtw {A B C D : ℝ²} (hBCD : Wbtw ℝ B C D)
    (hAC : dist A C < dist A D + dist C D) :
    dist A B < dist A D + dist B D ∧
      focalEllipseTangentLine A B D = focalEllipseTangentLine A C D ∧
      focalEllipseThrough A B D ∩ (focalEllipseTangentLine A B D : Set ℝ²) = {D} ∧
      focalEllipseThrough A C D ∩ (focalEllipseTangentLine A C D : Set ℝ²) = {D} ∧
      focalEllipseThrough A C D ⊆ focalRegion A B ((dist A D + dist B D) / 2) := by
  have hCD : C ≠ D := fun h ↦ (by subst h; simp at hAC)
  have hAB : dist A B < dist A D + dist B D :=
    (by linarith [dist_triangle A C B, dist_comm C B, hBCD.dist_add_dist])
  exact ⟨hAB, focalEllipseTangentLine_eq_of_wbtw A hBCD hCD,
    focalEllipse_inter_focalEllipseTangentLine (by linarith) (self_mem_focalEllipseThrough A B D),
    focalEllipse_inter_focalEllipseTangentLine (by linarith) (self_mem_focalEllipseThrough A C D),
    focalEllipseThrough_subset_focalRegion_of_wbtw A hBCD⟩
/-- Confocal focal ellipses of eccentricity $\le 1/2$ satisfy $d_H(E_1, E_2) \le 2|a_2 - a_1|$. -/
theorem hausdorffDist_confocal_focalEllipse_le {F₁ F₂ : ℝ²} {a₁ a₂ : ℝ}
    (ha₁ : dist F₁ F₂ < 2 * a₁) (ha₂ : dist F₁ F₂ < 2 * a₂)
    (he₁ : focalEccentricity F₁ F₂ a₁ ≤ 1 / 2) (he₂ : focalEccentricity F₁ F₂ a₂ ≤ 1 / 2) :
    Metric.hausdorffDist (focalEllipse F₁ F₂ a₁) (focalEllipse F₁ F₂ a₂) ≤ 2 * |a₂ - a₁| := by
  have hd_nn := dist_nonneg (x := F₁) (y := F₂); have ha₁_pos : 0 < a₁ := by linarith
  have ha₂_pos : 0 < a₂ := (by linarith); set f := dist F₁ F₂ / 2; set e₁ := focalMajorDir F₁ F₂
  set b₁ := Real.sqrt (a₁ ^ 2 - f ^ 2); set b₂ := Real.sqrt (a₂ ^ 2 - f ^ 2)
  have hecc {a : ℝ} (ha : 0 < a) (he : focalEccentricity F₁ F₂ a ≤ 1 / 2) :
      Real.sqrt (a ^ 2 - f ^ 2) ^ 2 = a ^ 2 - f ^ 2 ∧ a / 2 ≤ Real.sqrt (a ^ 2 - f ^ 2) := by
    rw [focalEccentricity_def, div_le_iff₀ (by positivity)] at he
    have hsq := Real.sq_sqrt (by dsimp [f]; nlinarith : 0 ≤ a ^ 2 - f ^ 2)
    exact ⟨hsq, (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      (by rw [hsq]; dsimp [f]; nlinarith)⟩
  obtain ⟨hb₁_sq, hb₁_lo⟩ : b₁ ^ 2 = a₁ ^ 2 - f ^ 2 ∧ a₁ / 2 ≤ b₁ := hecc ha₁_pos he₁
  obtain ⟨hb₂_sq, hb₂_lo⟩ : b₂ ^ 2 = a₂ ^ 2 - f ^ 2 ∧ a₂ / 2 ≤ b₂ := hecc ha₂_pos he₂
  have hb_diff : |b₂ - b₁| ≤ 2 * |a₂ - a₁| := by
    have h := congrArg abs (show (b₂ - b₁) * (b₁ + b₂) = (a₂ - a₁) * (a₁ + a₂) by
      linear_combination hb₂_sq - hb₁_sq)
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < b₁ + b₂),
      abs_of_pos (by linarith : 0 < a₁ + a₂)] at h
    exact le_of_mul_le_mul_right (h.trans_le (by nlinarith [abs_nonneg (a₂ - a₁)] :
      |a₂ - a₁| * (a₁ + a₂) ≤ 2 * |a₂ - a₁| * (b₁ + b₂))) (by linarith : 0 < b₁ + b₂)
  have hparam_dist (θ : ℝ) :
      dist (focalEllipseParam F₁ F₂ a₁ θ) (focalEllipseParam F₁ F₂ a₂ θ) ≤ 2 * |a₂ - a₁| :=
    (sq_le_sq₀ dist_nonneg (by positivity)).mp (by
      have hb_sq_le : (b₁ - b₂) ^ 2 ≤ (2 * |a₂ - a₁|) ^ 2 := sq_le_sq.mpr
        (by rw [abs_sub_comm, abs_of_nonneg (by positivity : 0 ≤ 2 * |a₂ - a₁|)]; exact hb_diff)
      rw [dist_eq_norm, show focalEllipseParam F₁ F₂ a₁ θ - focalEllipseParam F₁ F₂ a₂ θ =
        ((a₁ - a₂) * Real.cos θ) • e₁ + ((b₁ - b₂) * Real.sin θ) • symplecticRot.symm e₁ by
          rw [focalEllipseParam_def, focalEllipseParam_def, sub_mul, sub_mul, sub_smul, sub_smul]
          abel, norm_sq_focalFrame, mul_pow, mul_pow]
      nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ),
        sq_abs (a₂ - a₁)])
  rw [← range_focalEllipseParam ha₁, ← range_focalEllipseParam ha₂]
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · rintro _ ⟨θ, rfl⟩; exact ⟨_, ⟨θ, rfl⟩, hparam_dist θ⟩
  · rintro _ ⟨θ, rfl⟩; exact ⟨_, ⟨θ, rfl⟩, (dist_comm _ _).trans_le (hparam_dist θ)⟩
/-! ### Nested Convex-Boundary & Focal-Ellipse Hausdorff Comparison -/
private lemma exists_ray_exit_frontier {K : Set ℝ²} (hK : IsCompact K) {p n : ℝ²}
    (hp : p ∈ K) (hn : ‖n‖ = 1) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ p + t₀ • n ∈ frontier K ∧ ∀ s : ℝ, 0 ≤ s → p + s • n ∈ K → s ≤ t₀ := by
  set S : Set ℝ := Ici 0 ∩ (fun t : ℝ ↦ p + t • n) ⁻¹' K
  have hS_cl : IsClosed S := isClosed_Ici.inter
    (hK.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall p
  have hS_bdd : BddAbove S := ⟨R, fun t ht ↦ by
    have hmem := Metric.mem_closedBall.mp (hR ht.2)
    rwa [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, hn, mul_one]
      at hmem⟩
  set t₀ := sSup S; obtain ⟨ht₀_nn, hp_t₀⟩ : 0 ≤ t₀ ∧ p + t₀ • n ∈ K :=
    hS_cl.csSup_mem ⟨0, le_rfl, by simpa using hp⟩ hS_bdd
  refine ⟨t₀, ht₀_nn, ?_, fun s hs hps ↦ le_csSup hS_bdd ⟨hs, hps⟩⟩
  rw [frontier, Set.mem_sdiff, hK.isClosed.closure_eq]; refine ⟨hp_t₀, fun hint ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (p + t₀ • n) hint
  have hstep : p + (t₀ + ε / 2) • n ∈ K := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, show p + (t₀ + ε / 2) • n - (p + t₀ • n) = (ε / 2) • n by
      rw [add_smul]; abel, norm_smul, Real.norm_of_nonneg (half_pos hε).le, hn, mul_one]
    linarith))
  linarith [le_csSup hS_bdd ⟨mem_Ici.mpr (by linarith), hstep⟩]
private lemma exists_unit_supporting_normal {K : Set ℝ²} (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) {p : ℝ²} (hp_mem : p ∈ K) (hp_not_int : p ∉ interior K) :
    ∃ n : ℝ², ‖n‖ = 1 ∧ ∀ z ∈ K, inner ℝ (z - p) n ≤ 0 := by
  have hseq (k : ℕ) : ∃ n : ℝ², n ∈ Metric.sphere (0 : ℝ²) 1 ∧
      ∀ z ∈ K, inner ℝ (z - p) n ≤ 1 / ((k : ℝ) + 1) := by
    obtain ⟨x, hx_ball, hx_not⟩ := Set.not_subset.mp fun hsub ↦ hp_not_int (mem_interior.mpr
      ⟨_, hsub, Metric.isOpen_ball, Metric.mem_ball_self (by positivity : 0 < 1 / ((k : ℝ) + 1))⟩)
    obtain ⟨f, u, hfK, hfx⟩ := geometric_hahn_banach_closed_point hK_conv hK_cpt.isClosed hx_not
    set v := (InnerProductSpace.toDual ℝ ℝ²).symm f
    have hfv (w : ℝ²) : f w = inner ℝ v w := (InnerProductSpace.toDual_symm_apply).symm
    have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ (by
      have h1 := hfK p hp_mem; rw [hfv, hv0, inner_zero_left] at h1
      rw [hfv, hv0, inner_zero_left] at hfx; linarith)
    set n := ‖v‖⁻¹ • v; have hn_norm : ‖n‖ = 1 := (by dsimp [n]; rw [norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hvn_pos.le), inv_mul_cancel₀ hvn_pos.ne'])
    refine ⟨n, mem_sphere_zero_iff_norm.mpr hn_norm, fun z hz ↦ ?_⟩
    have hzx : inner ℝ (z - x) n ≤ 0 := by
      dsimp [n]; rw [real_inner_smul_right, real_inner_comm]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hvn_pos.le)
        (by rw [inner_sub_right, ← hfv, ← hfv]; linarith [hfK z hz])
    have hxp : inner ℝ (x - p) n ≤ 1 / ((k : ℝ) + 1) := (real_inner_le_norm _ _).trans
      (by rw [hn_norm, mul_one, ← dist_eq_norm]; exact (Metric.mem_ball.mp hx_ball).le)
    rw [show z - p = (z - x) + (x - p) by abel, inner_add_left]; linarith
  choose nSeq hn_sph hn_le using hseq
  obtain ⟨n, hn_mem, φ, hφ_mono, htend⟩ := (isCompact_sphere (0 : ℝ²) 1).tendsto_subseq hn_sph
  exact ⟨n, mem_sphere_zero_iff_norm.mp hn_mem, fun z hz ↦ le_of_tendsto_of_tendsto
    ((continuous_const.inner continuous_id).continuousAt.tendsto.comp htend)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    (Filter.Eventually.of_forall fun k ↦ hn_le (φ k) z hz)⟩
/-- Nested convex-boundary Hausdorff sandwich for nonempty compact convex sets:
$d_H(\partial K_2, \partial K_2') \le d_H(\partial K_1, \partial K_3)$. -/
theorem hausdorffDist_frontier_le_of_subset {K₁ K₂ K₂' K₃ : Set ℝ²}
    (h₁_cpt : IsCompact K₁) (h₁_ne : K₁.Nonempty) (h₂_cpt : IsCompact K₂) (h₂_conv : Convex ℝ K₂)
    (h₂'_cpt : IsCompact K₂') (h₂'_conv : Convex ℝ K₂') (h₃_cpt : IsCompact K₃)
    (h₁₂ : K₁ ⊆ K₂) (h₂₃ : K₂ ⊆ K₃) (h₁₂' : K₁ ⊆ K₂') (h₂'₃ : K₂' ⊆ K₃) :
    Metric.hausdorffDist (frontier K₂) (frontier K₂') ≤
      Metric.hausdorffDist (frontier K₁) (frontier K₃) := by
  have hfront_ne {K : Set ℝ²} (hK : IsCompact K) : K.Nonempty → (frontier K).Nonempty :=
    fun ⟨x, hx⟩ ↦ ⟨_, (exists_ray_exit_frontier hK hx (norm_planarUnitVec 0)).choose_spec.2.1⟩
  have hFcpt {K : Set ℝ²} (hK : IsCompact K) : IsCompact (frontier K) :=
    hK.of_isClosed_subset isClosed_frontier (frontier_subset_iff_isClosed.mpr hK.isClosed)
  have hF₁_ne := hfront_ne h₁_cpt h₁_ne
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (hfront_ne h₃_cpt (h₁_ne.mono (h₁₂.trans h₂₃))) hF₁_ne (hFcpt h₃_cpt).isBounded
    (hFcpt h₁_cpt).isBounded
  have hside {A B : Set ℝ²} (hA_cpt : IsCompact A) (hA_conv : Convex ℝ A) (hB_cpt : IsCompact B)
      (h₁A : K₁ ⊆ A) (hA₃ : A ⊆ K₃) (h₁B : K₁ ⊆ B) (hB₃ : B ⊆ K₃) (p : ℝ²) (hp : p ∈ frontier A) :
      ∃ p' ∈ frontier B, dist p p' ≤ Metric.hausdorffDist (frontier K₁) (frontier K₃) := by
    rw [frontier, Set.mem_sdiff, hA_cpt.isClosed.closure_eq] at hp
    obtain ⟨n, hn_norm, hn_supp⟩ := exists_unit_supporting_normal hA_cpt hA_conv hp.1 hp.2
    obtain ⟨t₀, ht₀_nn, hr_front, hr_max⟩ := exists_ray_exit_frontier h₃_cpt (hA₃ hp.1) hn_norm
    set r := p + t₀ • n
    obtain ⟨q, hq_front, hdist_rq⟩ := (hFcpt h₁_cpt).exists_infDist_eq_dist hF₁_ne r
    have hrq_le : dist r q ≤ Metric.hausdorffDist (frontier K₁) (frontier K₃) := by
      rw [← hdist_rq, Metric.hausdorffDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem hr_front hfin
    have hq_K₁ : q ∈ K₁ := (frontier_subset_iff_isClosed.mpr h₁_cpt.isClosed) hq_front
    have hin_nonpos : inner ℝ (r - p) (q - p) ≤ 0 := by
      rw [show r - p = t₀ • n by dsimp [r]; abel, real_inner_smul_left, real_inner_comm (q - p) n]
      exact mul_nonpos_of_nonneg_of_nonpos ht₀_nn (hn_supp q (h₁A hq_K₁))
    have hpyth : dist p r ^ 2 + dist p q ^ 2 ≤ dist r q ^ 2 := by
      rw [dist_comm p r, dist_comm p q, dist_eq_norm, dist_eq_norm, dist_eq_norm,
        show r - q = (r - p) - (q - p) by abel, norm_sub_sq_real (r - p) (q - p)]; linarith
    by_cases hpB : p ∈ B
    · obtain ⟨s₀, hs₀_nn, hp'_front, -⟩ := exists_ray_exit_frontier hB_cpt hpB hn_norm
      refine ⟨p + s₀ • n, hp'_front, ?_⟩
      rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg hs₀_nn, hn_norm, mul_one]
      have hd₂ : dist p r = t₀ := by
        dsimp [r]
        rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg ht₀_nn, hn_norm, mul_one]
      linarith [hr_max s₀ hs₀_nn (hB₃ ((frontier_subset_iff_isClosed.mpr hB_cpt.isClosed)
        hp'_front)), (sq_le_sq₀ dist_nonneg dist_nonneg).mp
        (by linarith [sq_nonneg (dist p q)] : dist p r ^ 2 ≤ dist r q ^ 2)]
    · obtain ⟨p', hp'_seg, hp'_front⟩ :=
        (convex_segment q p).isPreconnected.inter_frontier_nonempty
          ⟨q, left_mem_segment ℝ q p, h₁B hq_K₁⟩ ⟨p, right_mem_segment ℝ q p, hpB⟩
      refine ⟨p', hp'_front, ?_⟩; linarith [(mem_segment_iff_wbtw.mp hp'_seg).dist_add_dist,
        (dist_nonneg : 0 ≤ dist q p'), dist_comm q p, dist_comm p' p,
        (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by linarith [sq_nonneg (dist p r)] :
          dist p q ^ 2 ≤ dist r q ^ 2)]
  exact Metric.hausdorffDist_le_of_mem_dist Metric.hausdorffDist_nonneg
    (hside h₂_cpt h₂_conv h₂'_cpt h₁₂ h₂₃ h₁₂' h₂'₃)
    (hside h₂'_cpt h₂'_conv h₂_cpt h₁₂' h₂'₃ h₁₂ h₂₃)
/-- Left bound: $d_H(\partial K_1, \partial K_2) \le d_H(\partial K_1, \partial K_3)$. -/
theorem hausdorffDist_frontier_left_le_of_subset {K₁ K₂ K₃ : Set ℝ²}
    (h₁_cpt : IsCompact K₁) (h₁_conv : Convex ℝ K₁) (h₁_ne : K₁.Nonempty) (h₂_cpt : IsCompact K₂)
    (h₂_conv : Convex ℝ K₂) (h₃_cpt : IsCompact K₃) (h₁₂ : K₁ ⊆ K₂) (h₂₃ : K₂ ⊆ K₃) :
    Metric.hausdorffDist (frontier K₁) (frontier K₂) ≤
      Metric.hausdorffDist (frontier K₁) (frontier K₃) :=
  hausdorffDist_frontier_le_of_subset h₁_cpt h₁_ne h₁_cpt h₁_conv h₂_cpt h₂_conv h₃_cpt
    Subset.rfl (h₁₂.trans h₂₃) h₁₂ h₂₃
/-- Right bound: $d_H(\partial K_2, \partial K_3) \le d_H(\partial K_1, \partial K_3)$. -/
theorem hausdorffDist_frontier_right_le_of_subset {K₁ K₂ K₃ : Set ℝ²}
    (h₁_cpt : IsCompact K₁) (h₁_ne : K₁.Nonempty) (h₂_cpt : IsCompact K₂) (h₂_conv : Convex ℝ K₂)
    (h₃_cpt : IsCompact K₃) (h₃_conv : Convex ℝ K₃) (h₁₂ : K₁ ⊆ K₂) (h₂₃ : K₂ ⊆ K₃) :
    Metric.hausdorffDist (frontier K₂) (frontier K₃) ≤
      Metric.hausdorffDist (frontier K₁) (frontier K₃) :=
  hausdorffDist_frontier_le_of_subset h₁_cpt h₁_ne h₂_cpt h₂_conv h₃_cpt h₃_conv h₃_cpt
    h₁₂ h₂₃ (h₁₂.trans h₂₃) Subset.rfl
/-- Focal-ellipse Hausdorff sandwich for nested nondegenerate focal regions. -/
theorem hausdorffDist_focalEllipse_le_of_focalRegion_subset {F₁ F₂ G₁ G₂ : ℝ²} {a₁ a₂ a_mid : ℝ}
    (ha₁ : dist F₁ F₂ < 2 * a₁) (ha₂ : dist F₁ F₂ < 2 * a₂) (hmid : dist G₁ G₂ < 2 * a_mid)
    (hsub₁ : focalRegion F₁ F₂ a₁ ⊆ focalRegion G₁ G₂ a_mid)
    (hsub₂ : focalRegion G₁ G₂ a_mid ⊆ focalRegion F₁ F₂ a₂) :
    Metric.hausdorffDist (focalEllipse F₁ F₂ a₂) (focalEllipse G₁ G₂ a_mid) ≤
      Metric.hausdorffDist (focalEllipse F₁ F₂ a₂) (focalEllipse F₁ F₂ a₁) := by
  rw [← frontier_focalRegion ha₁, ← frontier_focalRegion ha₂, ← frontier_focalRegion hmid,
    Metric.hausdorffDist_comm (s := frontier (focalRegion F₁ F₂ a₂)),
    Metric.hausdorffDist_comm (s := frontier (focalRegion F₁ F₂ a₂))]
  exact hausdorffDist_frontier_right_le_of_subset (isCompact_focalRegion F₁ F₂ a₁)
    ((nonempty_focalEllipse ha₁).mono (focalEllipse_subset_focalRegion F₁ F₂ a₁))
    (isCompact_focalRegion G₁ G₂ a_mid) (convex_focalRegion G₁ G₂ a_mid)
    (isCompact_focalRegion F₁ F₂ a₂) (convex_focalRegion F₁ F₂ a₂) hsub₁ hsub₂
end Papers.arxiv_2510_11869
