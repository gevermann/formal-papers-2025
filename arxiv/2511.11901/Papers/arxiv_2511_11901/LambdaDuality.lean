module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Kateryna Tatarko, "A
   solution to Bezdek’s conjecture", arXiv:2511.11901v2, https://arxiv.org/abs/2511.11901v2, DOI:
   https://doi.org/10.1090/proc/17860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11901.LensSupport

/-!
# $\lambda$-Convex Duality: Involution, Support Functions, and Metric/$V_1$ Identities

$\lambda$-convex duality $K^\lambda = \bigcap_{x \in K} \overline{B}(x, 1 / \lambda)$ on
`ConvexBody (EuclideanSpace ℝ (Fin n))` for K. Drach and K. Tatarko, *A solution to Bezdek's
conjecture* (`BezdekConjecture.tex`, Section 2.2 and Section 4):
order-reversing involution, support-function and Minkowski-sum identities, $\lambda$-convexity of
$K^\lambda$, and inradius–circumradius and mean-width/$V_1$ duality.

## Main declarations

- `lambdaDualSet`, `lambdaDual`, `lambdaDual_antitone`, `lambdaDual_lambdaDual`.
- `innerSupportFun_add_lambdaDual_neg`, `add_neg_lambdaDual_eq_smul_unitBall`,
  `isLambdaConvexBody_lambdaDual_of_circumradius_lt`,
  `eq_singleton_circumcenter_lambdaDual_of_circumradius_eq`.
- `inradius_lambdaDual_add_circumradius`, `inradius_add_circumradius_lambdaDual`,
  `meanWidth_add_lambdaDual`, `intrinsicVolume_one_add_lambdaDual`,
  `lambdaDual_unitBall_finTwo_witness`.

## Source correspondence

Source paper: `BezdekConjecture.tex` (`\label{background}`,
`\label{Eq:Support}`, `\label{Eq:Inrad}`, `\label{Eq:MW}`).

-/
public section
noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_11901

section WithDim

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-! ### Private Helpers -/

private lemma norm_single_zero (hn : 1 ≤ n) :
    ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = 1 := by
  rw [PiLp.norm_single, norm_one]

private lemma bddAbove_inradius_set (hn : 1 ≤ n) (K : ConvexBody E) :
    BddAbove {r : ℝ | 0 ≤ r ∧ ∃ x : E, Metric.closedBall x r ⊆ (K : Set E)} := by
  obtain ⟨R, _, hKR⟩ := K.isCompact.isBounded.exists_pos_norm_le
  refine SpaceForm.bddAbove_inradius_set_of_ne_univ K.isCompact.isBounded
    (z₀ := (R + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) fun hmem ↦ ?_
  have h1 := hKR _ hmem
  rw [norm_smul, Real.norm_of_nonneg (by linarith [norm_nonneg (0 : E), hKR]),
    norm_single_zero hn, mul_one] at h1
  linarith

private lemma toSphere_volume_real_univ_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ := by
  rw [ConvexBody.toSphere_volume_real_univ n]
  exact mul_pos (Nat.cast_pos.mpr (by omega)) (ConvexBody.unitBallVol_pos n)

private lemma norm_affine_comb_sq (a b : E) (t : ℝ) :
    ‖(1 - t) • a + t • b‖ ^ 2 =
      (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - t * (1 - t) * ‖a - b‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right]
  ring

private lemma continuous_innerSupportFun_sphere (K : ConvexBody E) :
    Continuous fun u : S₁ ↦ K.innerSupportFun u.1 :=
  (K.continuous_supportFun_closedBall.comp (Continuous.subtype_mk
    ((InnerProductSpace.toDual ℝ _).continuous.comp continuous_subtype_val)
    fun u ↦ by simp [norm_eq_of_mem_sphere u])).congr
    fun u ↦ (K.innerSupportFun_eq_supportFun_toDual u.1).symm

private lemma integrable_sphere_of_continuous {f : S₁ → ℝ} (hf : Continuous f) :
    Integrable f (volume : Measure E).toSphere :=
  let _ : CompactSpace S₁ := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private lemma integral_toSphere_neg {f : S₁ → ℝ} (hf : Continuous f) :
    ∫ u : S₁, f (-u) ∂(volume : Measure E).toSphere =
      ∫ u : S₁, f u ∂(volume : Measure E).toSphere := by
  let U : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let g : S₁ → S₁ := Subtype.map U fun _ hx ↦ by simpa using hx
  have hmap : (volume : Measure E).toSphere.map g = (volume : Measure E).toSphere := by
    rw [LinearIsometryEquiv.map_toSphere U volume, U.measurePreserving.map_eq]
  conv_rhs => rw [← hmap]
  rw [integral_map (U.continuous.measurable.subtype_map _).aemeasurable hf.aestronglyMeasurable]
  rfl

/-! ### Section 1: $\lambda$-Dual Set, Convex Body, Antitonicity, and Involution -/

/-- The $\lambda$-convex dual set $K^\lambda = \bigcap_{x \in K} \overline{B}(x, 1 / \lambda)$
of a subset $K \subseteq \mathbb{R}^n$. -/
def lambdaDualSet (lam : ℝ) (K : Set E) : Set E :=
  ⋂₀ {B : Set E | ∃ x ∈ K, B = Metric.closedBall x (1 / lam)}
/-- Definitional unfolding of `lambdaDualSet`. -/
theorem lambdaDualSet_def (lam : ℝ) (K : Set E) :
    lambdaDualSet lam K =
      ⋂₀ {B : Set E | ∃ x ∈ K, B = Metric.closedBall x (1 / lam)} := by rfl
/-- Indexed-intersection expression for `lambdaDualSet`. -/
theorem lambdaDualSet_eq_iInter (lam : ℝ) (K : Set E) :
    lambdaDualSet lam K = ⋂ x ∈ K, Metric.closedBall x (1 / lam) := by
  ext y; simp only [lambdaDualSet_def, mem_sInter, mem_ofPred_eq, mem_iInter]
  exact ⟨fun hy x hx ↦ hy _ ⟨x, hx, rfl⟩, fun hy _ ⟨x, hx, hB⟩ ↦ hB ▸ hy x hx⟩
/-- Membership criterion for `lambdaDualSet`. -/
@[simp, grind =] theorem mem_lambdaDualSet_iff {lam : ℝ} {K : Set E} {y : E} :
    y ∈ lambdaDualSet lam K ↔ ∀ x ∈ K, dist x y ≤ 1 / lam := by
  rw [lambdaDualSet_eq_iInter, mem_iInter₂]; simp_rw [Metric.mem_closedBall, dist_comm]
/-- Ball-containment characterization of membership in `lambdaDualSet`. -/
theorem mem_lambdaDualSet_iff_subset_closedBall {lam : ℝ} {K : Set E} {y : E} :
    y ∈ lambdaDualSet lam K ↔ K ⊆ Metric.closedBall y (1 / lam) := by
  rw [mem_lambdaDualSet_iff]; rfl
/-- `lambdaDualSet lam K` is always convex. -/
theorem convex_lambdaDualSet (lam : ℝ) (K : Set E) : Convex ℝ (lambdaDualSet lam K) :=
  convex_sInter fun _ ⟨_, _, hB⟩ ↦ hB ▸ convex_closedBall _ _
/-- `lambdaDualSet lam K` is always closed. -/
theorem isClosed_lambdaDualSet (lam : ℝ) (K : Set E) : IsClosed (lambdaDualSet lam K) :=
  isClosed_sInter fun _ ⟨_, _, hB⟩ ↦ hB ▸ Metric.isClosed_closedBall
/-- When `K` is nonempty, `lambdaDualSet lam K` is compact. -/
theorem isCompact_lambdaDualSet (lam : ℝ) {K : Set E} (hK : K.Nonempty) :
    IsCompact (lambdaDualSet lam K) := by
  obtain ⟨x₀, hx₀⟩ := hK
  exact (isCompact_closedBall x₀ (1 / lam)).of_isClosed_subset (isClosed_lambdaDualSet lam K)
    fun y hy ↦ Metric.mem_closedBall.mpr
      (by rw [dist_comm]; exact mem_lambdaDualSet_iff.mp hy x₀ hx₀)
/-- `lambdaDualSet lam K` is nonempty iff `K` is contained in some closed `(1 / lam)`-ball. -/
theorem nonempty_lambdaDualSet_iff {lam : ℝ} {K : Set E} :
    (lambdaDualSet lam K).Nonempty ↔ ∃ z : E, K ⊆ Metric.closedBall z (1 / lam) :=
  exists_congr fun _ ↦ mem_lambdaDualSet_iff_subset_closedBall
/-- `lambdaDualSet` is order-reversing with respect to set inclusion. -/
theorem lambdaDualSet_antitone {lam : ℝ} {M K : Set E} (hMK : M ⊆ K) :
    lambdaDualSet lam K ⊆ lambdaDualSet lam M := fun _ hy ↦
  mem_lambdaDualSet_iff.mpr fun x hx ↦ mem_lambdaDualSet_iff.mp hy x (hMK hx)
/-- Every set is contained in its double $\lambda$-dual: $K \subseteq (K^\lambda)^\lambda$. -/
theorem subset_lambdaDualSet_lambdaDualSet (lam : ℝ) (K : Set E) :
    K ⊆ lambdaDualSet lam (lambdaDualSet lam K) := fun x hx ↦
  mem_lambdaDualSet_iff.mpr fun _ hy ↦ by rw [dist_comm]; exact mem_lambdaDualSet_iff.mp hy x hx
/-- The double $\lambda$-dual of `K` equals the intersection of all `(1 / lam)`-balls
containing `K`. -/
theorem lambdaDualSet_lambdaDualSet_eq_sInter (lam : ℝ) (K : Set E) :
    lambdaDualSet lam (lambdaDualSet lam K) =
      ⋂₀ {B : Set E | ∃ z : E, B = Metric.closedBall z (1 / lam) ∧ K ⊆ B} := by
  ext x; simp only [mem_lambdaDualSet_iff, mem_sInter, mem_ofPred_eq]
  refine ⟨fun hx _ ⟨z, hB, hKz⟩ ↦ ?_, fun hx z hKz ↦ ?_⟩
  · subst hB; exact Metric.mem_closedBall.mpr
      (by rw [dist_comm]; exact hx z fun y hy ↦ Metric.mem_closedBall.mp (hKz hy))
  · rw [dist_comm]; exact Metric.mem_closedBall.mp
      (hx _ ⟨z, rfl, fun y hy ↦ Metric.mem_closedBall.mpr (hKz y hy)⟩)

/-- A convex body `K` is contained in some closed ball of radius `R` iff `circumradius K ≤ R`. -/
theorem exists_subset_closedBall_iff_circumradius_le {K : ConvexBody E} {R : ℝ} :
    (∃ z : E, (K : Set E) ⊆ Metric.closedBall z R) ↔ circumradius K ≤ R :=
  ⟨fun ⟨_, hKz⟩ ↦ circumradius_le_of_subset_closedBall hKz, fun hR ↦
    ⟨Metric.circumcenter K.nonempty K.isCompact.isBounded,
      (subset_closedBall_circumcenter K).trans (Metric.closedBall_subset_closedBall hR)⟩⟩
/-- For `2 ≤ n` and `0 < lam`, every $\lambda$-convex body lies in some `(1 / lam)`-ball. -/
theorem IsLambdaConvexBody.exists_subset_closedBall (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : IsLambdaConvexBody lam K) :
    ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam) :=
  exists_subset_closedBall_iff_circumradius_le.mpr (circumradius_le_one_div hn hlam hK)

/-- The $\lambda$-convex dual $K^\lambda$ of a convex body `K` contained in some closed ball of
radius `1 / lam` (`0 < lam`), bundled as a `ConvexBody`. -/
def lambdaDual (lam : ℝ) (K : ConvexBody E) (_hlam : 0 < lam)
    (hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam)) : ConvexBody E where
  carrier := lambdaDualSet lam (K : Set E)
  convex' := convex_lambdaDualSet lam (K : Set E)
  isCompact' := isCompact_lambdaDualSet lam K.nonempty
  nonempty' := nonempty_lambdaDualSet_iff.mpr hK
/-- Definitional unfolding of `lambdaDual`. -/
theorem lambdaDual_def (lam : ℝ) (K : ConvexBody E) (hlam : 0 < lam)
    (hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam)) :
    (lambdaDual lam K hlam hK : Set E) = lambdaDualSet lam (K : Set E) := by rfl
/-- Underlying set of `lambdaDual`. -/
@[simp, grind =] theorem coe_lambdaDual (lam : ℝ) (K : ConvexBody E) (hlam : 0 < lam)
    (hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam)) :
    (lambdaDual lam K hlam hK : Set E) = lambdaDualSet lam (K : Set E) := by rfl
/-- Membership criterion for `lambdaDual`. -/
@[simp, grind =] theorem mem_lambdaDual_iff {lam : ℝ} {K : ConvexBody E} {hlam : 0 < lam}
    {hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam)} {y : E} :
    y ∈ lambdaDual lam K hlam hK ↔ ∀ x ∈ K, dist x y ≤ 1 / lam := mem_lambdaDualSet_iff
/-- Ball-containment characterization of membership in `lambdaDual`. -/
theorem mem_lambdaDual_iff_subset_closedBall {lam : ℝ} {K : ConvexBody E} {hlam : 0 < lam}
    {hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam)} {y : E} :
    y ∈ lambdaDual lam K hlam hK ↔ (K : Set E) ⊆ Metric.closedBall y (1 / lam) :=
  mem_lambdaDualSet_iff_subset_closedBall
/-- Any $\lambda$-dual convex body lies in the `(1 / lam)`-ball centered at any point of `K`. -/
theorem exists_subset_closedBall_lambdaDual {lam : ℝ} {K : ConvexBody E} (hlam : 0 < lam)
    (hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam)) :
    ∃ z : E, (lambdaDual lam K hlam hK : Set E) ⊆ Metric.closedBall z (1 / lam) := by
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  exact ⟨x₀, fun y hy ↦ Metric.mem_closedBall.mpr
    (by rw [dist_comm]; exact mem_lambdaDual_iff.mp hy x₀ hx₀)⟩
/-- $\lambda$-duality is order-reversing: `M ≤ K → K^\lambda ≤ M^\lambda`. -/
theorem lambdaDual_antitone {lam : ℝ} {M K : ConvexBody E} (hlam : 0 < lam)
    (hM : ∃ z : E, (M : Set E) ⊆ Metric.closedBall z (1 / lam))
    (hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam)) (hMK : M ≤ K) :
    lambdaDual lam K hlam hK ≤ lambdaDual lam M hlam hM := lambdaDualSet_antitone hMK
/-- Every convex body is contained in its double $\lambda$-dual: `K ≤ (K^\lambda)^\lambda`. -/
theorem le_lambdaDual_lambdaDual {lam : ℝ} {K : ConvexBody E} (hlam : 0 < lam)
    (hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam)) :
    K ≤ lambdaDual lam (lambdaDual lam K hlam hK) hlam
      (exists_subset_closedBall_lambdaDual hlam hK) :=
  subset_lambdaDualSet_lambdaDualSet lam (K : Set E)
/-- Double $\lambda$-duality holds whenever `K` equals the intersection of all `(1 / lam)`-balls
containing `K`. -/
theorem lambdaDual_lambdaDual_of_eq_sInter {lam : ℝ} {K : ConvexBody E} (hlam : 0 < lam)
    (hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam))
    (heq : (K : Set E) =
      ⋂₀ {B : Set E | ∃ z : E, B = Metric.closedBall z (1 / lam) ∧ (K : Set E) ⊆ B}) :
    lambdaDual lam (lambdaDual lam K hlam hK) hlam
        (exists_subset_closedBall_lambdaDual hlam hK) = K :=
  SetLike.coe_injective ((lambdaDualSet_lambdaDualSet_eq_sInter lam (K : Set E)).trans heq.symm)
/-- **$\lambda$-duality is an involution**: for `2 ≤ n`, `0 < lam`, and any $\lambda$-convex body
`K`, `(K^\lambda)^\lambda = K`. -/
theorem lambdaDual_lambdaDual (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam) {K : ConvexBody E}
    (hK : IsLambdaConvexBody lam K) :
    lambdaDual lam (lambdaDual lam K hlam (hK.exists_subset_closedBall hn hlam)) hlam
        (exists_subset_closedBall_lambdaDual hlam (hK.exists_subset_closedBall hn hlam)) = K :=
  lambdaDual_lambdaDual_of_eq_sInter hlam (hK.exists_subset_closedBall hn hlam)
    (hK.eq_sInter_closedBalls hn hlam)
/-- Translation equivariance of $\lambda$-duality: `(x +ᵥ K)^\lambda = x +ᵥ K^\lambda`. -/
theorem lambdaDual_vadd {lam : ℝ} (hlam : 0 < lam) (x : E) {K : ConvexBody E}
    (hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam))
    (hxK : ∃ z : E, ((x +ᵥ K : ConvexBody E) : Set E) ⊆ Metric.closedBall z (1 / lam)) :
    lambdaDual lam (x +ᵥ K) hlam hxK = x +ᵥ lambdaDual lam K hlam hK := by
  apply SetLike.coe_injective; ext y
  change y ∈ lambdaDual lam (x +ᵥ K) hlam hxK ↔ y ∈ x +ᵥ lambdaDual lam K hlam hK
  rw [mem_lambdaDual_iff, ConvexBody.mem_vadd, mem_lambdaDual_iff]
  refine ⟨fun hy a ha ↦ ?_, fun hy a ha ↦ ?_⟩
  · have h := hy (x + a) (ConvexBody.mem_vadd.mpr (by simpa using ha))
    rw [dist_eq_norm] at h ⊢; rwa [show a - (-x + y) = x + a - y by abel]
  · have h := hy (-x + a) (ConvexBody.mem_vadd.mp ha)
    rw [dist_eq_norm] at h ⊢; rwa [show a - y = -x + a - (-x + y) by abel]
/-- Linear-isometry equivariance of $\lambda$-duality: `(U K)^\lambda = U (K^\lambda)`. -/
theorem lambdaDual_map_linearIsometryEquiv {lam : ℝ} (hlam : 0 < lam) (U : E ≃ₗᵢ[ℝ] E)
    {K : ConvexBody E} (hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam))
    (hUK : ∃ z : E,
      ((K.map U.toLinearIsometry.toContinuousLinearMap : ConvexBody E) : Set E) ⊆
        Metric.closedBall z (1 / lam)) :
    lambdaDual lam (K.map U.toLinearIsometry.toContinuousLinearMap) hlam hUK =
      (lambdaDual lam K hlam hK).map U.toLinearIsometry.toContinuousLinearMap := by
  apply SetLike.coe_injective; ext y
  change y ∈ lambdaDual lam _ hlam hUK ↔
    y ∈ (lambdaDual lam K hlam hK).map U.toLinearIsometry.toContinuousLinearMap
  rw [mem_lambdaDual_iff, ConvexBody.mem_map]
  refine ⟨fun hy ↦ ⟨U.symm y, mem_lambdaDual_iff.mpr fun x hx ↦ ?_, U.apply_symm_apply y⟩,
    fun ⟨z, hz, hzy⟩ a ha ↦ ?_⟩
  · have h := hy (U x) (ConvexBody.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [dist_eq_norm] at h ⊢
    rwa [← U.symm.norm_map, map_sub, U.symm_apply_apply] at h
  · obtain ⟨x, hx, rfl⟩ := ConvexBody.mem_map.mp ha
    have h := mem_lambdaDual_iff.mp hz x hx
    change U z = y at hzy
    rw [← hzy, dist_eq_norm]
    change ‖U x - U z‖ ≤ 1 / lam
    rw [← map_sub, U.norm_map]; rwa [dist_eq_norm] at h
/-- Positive-scaling equivariance of $\lambda$-duality:
`(c • K)^{\lambda / c} = c • K^\lambda` for `0 < c`. -/
theorem lambdaDual_smul {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) {K : ConvexBody E}
    (hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam))
    (hcK : ∃ z : E, ((c • K : ConvexBody E) : Set E) ⊆ Metric.closedBall z (1 / (lam / c))) :
    lambdaDual (lam / c) (c • K) (div_pos hlam hc) hcK =
      c • lambdaDual lam K hlam hK := by
  have hR : 1 / (lam / c) = c * (1 / lam) := by field_simp [hc.ne', hlam.ne']
  apply SetLike.coe_injective; ext y
  simp only [SetLike.mem_coe, mem_lambdaDual_iff, ConvexBody.coe_smul, Set.mem_smul_set]
  refine ⟨fun hy ↦ ⟨c⁻¹ • y, fun x hx ↦ ?_, smul_inv_smul₀ hc.ne' y⟩,
    fun ⟨z, hz, hzy⟩ a ha ↦ ?_⟩
  · have h := hy (c • x) ⟨x, hx, rfl⟩
    rw [hR, dist_eq_norm, show c • x - y = c • (x - c⁻¹ • y) by
      rw [smul_sub, smul_inv_smul₀ hc.ne'], norm_smul, Real.norm_of_nonneg hc.le,
      ← dist_eq_norm] at h
    exact le_of_mul_le_mul_left h hc
  · obtain ⟨x, hx, rfl⟩ := ha
    rw [← hzy, hR, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hz x hx) hc.le

/-! ### Section 2: Support-Function and Minkowski-Sum Identities -/

/-- For any convex body `K` contained in a `(1 / lam)`-ball,
$h_K(u) + h_{K^\lambda}(-u) \le \frac{1}{\lambda} \|u\|$. -/
theorem innerSupportFun_add_lambdaDual_neg_le {lam : ℝ} (hlam : 0 < lam) {K : ConvexBody E}
    (hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam)) (u : E) :
    K.innerSupportFun u + (lambdaDual lam K hlam hK).innerSupportFun (-u) ≤ (1 / lam) * ‖u‖ := by
  obtain ⟨p, hpK, hpu⟩ := K.exists_mem_inner_eq_innerSupportFun u
  obtain ⟨q, hqD, hqu⟩ := (lambdaDual lam K hlam hK).exists_mem_inner_eq_innerSupportFun (-u)
  have hpq : ‖p - q‖ ≤ 1 / lam := by
    rw [← dist_eq_norm]; exact mem_lambdaDual_iff.mp hqD p hpK
  have hcalc : K.innerSupportFun u + (lambdaDual lam K hlam hK).innerSupportFun (-u) =
      ⟪p - q, u⟫ := by
    rw [← hpu, ← hqu, inner_neg_right, inner_sub_left]; ring
  rw [hcalc]
  exact (real_inner_le_norm (p - q) u).trans (mul_le_mul_of_nonneg_right hpq (norm_nonneg u))

private lemma unit_innerSupportFun_add_lambdaDual_neg_of_eq_sInter {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam))
    (heq : (K : Set E) =
      ⋂₀ {B : Set E | ∃ z : E, B = Metric.closedBall z (1 / lam) ∧ (K : Set E) ⊆ B})
    {u : E} (hu : ‖u‖ = 1) :
    K.innerSupportFun u + (lambdaDual lam K hlam hK).innerSupportFun (-u) = 1 / lam := by
  let R : ℝ := 1 / lam; have hR : 0 < R := one_div_pos.mpr hlam
  refine le_antisymm (by simpa [hu] using innerSupportFun_add_lambdaDual_neg_le hlam hK u) ?_
  obtain ⟨p, hpK, hpu⟩ := K.exists_mem_inner_eq_innerSupportFun u
  let z : E := p - R • u
  have hzD : z ∈ lambdaDual lam K hlam hK := by
    rw [mem_lambdaDual_iff]; by_contra hnot; push Not at hnot
    obtain ⟨x, hxK, hxz⟩ := hnot
    set d : ℝ := dist x p
    have hd_pos : 0 < d := by
      refine dist_pos.mpr fun hxp ↦ ?_
      rw [hxp, dist_eq_norm, show p - z = R • u by simp only [z]; abel, norm_smul,
        Real.norm_of_nonneg hR.le, hu, mul_one] at hxz
      exact lt_irrefl R hxz
    have hxz_sq : R ^ 2 < ‖x - z‖ ^ 2 := by
      rw [← dist_eq_norm]
      exact (sq_lt_sq₀ hR.le (le_trans hR.le hxz.le)).mpr hxz
    have hxp_sq : ‖x - z‖ ^ 2 = d ^ 2 + 2 * R * ⟪x - p, u⟫ + R ^ 2 := by
      rw [show x - z = (x - p) + R • u by simp only [z]; abel, norm_add_sq_real,
        real_inner_smul_right, norm_smul, Real.norm_of_nonneg hR.le, hu, mul_one, ← dist_eq_norm]
      ring
    set δ : ℝ := d ^ 2 + 2 * R * ⟪x - p, u⟫
    have hδ : 0 < δ := by linarith
    set t : ℝ := min (1 / 2) (min (R ^ 2 / (2 * d ^ 2)) (δ / (2 * d ^ 2)))
    have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have htd_lt_R : t * (1 - t) * d ^ 2 < R ^ 2 := by
      have h1 : t * (1 - t) * d ^ 2 ≤ t * d ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht_pos.le (by linarith)) (sq_nonneg d)
      have h2 : t * d ^ 2 ≤ R ^ 2 / 2 :=
        (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
          (sq_nonneg d)).trans_eq (by field_simp [hd_pos.ne'])
      linarith [sq_pos_of_pos hR]
    have htd_lt_δ : t * d ^ 2 < δ := by
      have h1 : t * d ^ 2 ≤ δ / 2 :=
        (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
          (sq_nonneg d)).trans_eq (by field_simp [hd_pos.ne'])
      linarith
    have hrad_pos : 0 < R ^ 2 - t * (1 - t) * d ^ 2 := sub_pos.mpr htd_lt_R
    set ρ : ℝ := R - Real.sqrt (R ^ 2 - t * (1 - t) * d ^ 2)
    have hρ_pos : 0 < ρ := by
      have hprod : 0 < t * (1 - t) * d ^ 2 :=
        mul_pos (mul_pos ht_pos (sub_pos.mpr ht_lt1)) (sq_pos_of_pos hd_pos)
      have hlt : Real.sqrt (R ^ 2 - t * (1 - t) * d ^ 2) < R := by
        conv_rhs => rw [← Real.sqrt_sq hR.le]
        exact Real.sqrt_lt_sqrt hrad_pos.le (by linarith)
      linarith
    have hRρ_sq : (R - ρ) ^ 2 = R ^ 2 - t * (1 - t) * d ^ 2 := by
      dsimp only [ρ]; rw [sub_sub_cancel, Real.sq_sqrt hrad_pos.le]
    let m : E := (1 - t) • p + t • x
    let y : E := m + ρ • u
    have hyK : y ∈ K := by
      change y ∈ (K : Set E); rw [heq]; intro B ⟨w, hB, hKw⟩; subst hB
      have hpw : ‖p - w‖ ≤ R := by simpa [R, Metric.mem_closedBall, dist_eq_norm] using hKw hpK
      have hxw : ‖x - w‖ ≤ R := by simpa [R, Metric.mem_closedBall, dist_eq_norm] using hKw hxK
      have hmw_sq : ‖m - w‖ ^ 2 ≤ (R - ρ) ^ 2 := by
        have hm_eq : m - w = (1 - t) • (p - w) + t • (x - w) := by simp only [m]; module
        have hcomb := norm_affine_comb_sq (p - w) (x - w) t
        have hdp : ‖(p - w) - (x - w)‖ = d := by
          rw [show (p - w) - (x - w) = -(x - p) by abel, norm_neg, ← dist_eq_norm]
        rw [← hm_eq, hdp] at hcomb
        have hp_sq : ‖p - w‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (p - w)]
        have hx_sq : ‖x - w‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (x - w)]
        have hlin : (1 - t) * ‖p - w‖ ^ 2 + t * ‖x - w‖ ^ 2 ≤ R ^ 2 := by
          nlinarith [sub_nonneg.mpr ht_lt1.le, ht_pos.le]
        linarith [hRρ_sq]
      have hRρ_nn : 0 ≤ R - ρ := by
        dsimp only [ρ]; rw [sub_sub_cancel]; exact Real.sqrt_nonneg _
      have hmw_le : ‖m - w‖ ≤ R - ρ := (sq_le_sq₀ (norm_nonneg _) hRρ_nn).mp hmw_sq
      rw [Metric.mem_closedBall, dist_eq_norm, show y - w = (m - w) + ρ • u by simp only [y]; abel]
      have htri := norm_add_le (m - w) (ρ • u)
      rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, hu, mul_one] at htri
      linarith
    have hyu : ⟪y - p, u⟫ ≤ 0 := by
      rw [inner_sub_left, sub_nonpos, hpu]; exact K.inner_le_innerSupportFun u hyK
    have hyu_eq : ⟪y - p, u⟫ = t * ⟪x - p, u⟫ + ρ := by
      rw [show y - p = t • (x - p) + ρ • u by simp only [y, m]; module, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow,
        mul_one]
    have h2Rρ : 2 * R * ρ > t * (1 - t) * d ^ 2 := by nlinarith [hRρ_sq, sq_pos_of_pos hρ_pos]
    have hmul : 2 * R * ⟪y - p, u⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hyu
    nlinarith [ht_pos, htd_lt_δ]
  have hz_inner : ⟪z, -u⟫ = R - K.innerSupportFun u := by
    rw [inner_neg_right, show z = p - R • u from rfl, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, hpu]; ring
  linarith [(lambdaDual lam K hlam hK).inner_le_innerSupportFun (-u) hzD]

/-- Support-function duality (Eq. `Eq:Support` in full generality) for any body equal to the
intersection of all `(1 / lam)`-balls containing it. -/
theorem innerSupportFun_add_lambdaDual_neg_of_eq_sInter {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam))
    (heq : (K : Set E) =
      ⋂₀ {B : Set E | ∃ z : E, B = Metric.closedBall z (1 / lam) ∧ (K : Set E) ⊆ B})
    (u : E) :
    K.innerSupportFun u + (lambdaDual lam K hlam hK).innerSupportFun (-u) = (1 / lam) * ‖u‖ := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let v : E := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have h1 := unit_innerSupportFun_add_lambdaDual_neg_of_eq_sInter hlam hK heq hv
  have hmul := congrArg (‖u‖ * ·) h1
  rw [mul_add, ← K.innerSupportFun_smul_of_nonneg v hu_pos.le,
    ← (lambdaDual lam K hlam hK).innerSupportFun_smul_of_nonneg (-v) hu_pos.le,
    show ‖u‖ • v = u by simp [v, smul_smul, mul_inv_cancel₀ hu_pos.ne'],
    show ‖u‖ • (-v) = -u by simp [v, smul_neg, smul_smul, mul_inv_cancel₀ hu_pos.ne'],
    mul_comm ‖u‖ (1 / lam)] at hmul
  exact hmul
/-- **Support-function duality** (`\label{Eq:Support}`): for `2 ≤ n`, `0 < lam`, and any
$\lambda$-convex body `K`, $h_K(u) + h_{K^\lambda}(-u) = \frac{1}{\lambda} \|u\|$. -/
theorem innerSupportFun_add_lambdaDual_neg (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : IsLambdaConvexBody lam K) (u : E) :
    K.innerSupportFun u +
      (lambdaDual lam K hlam (hK.exists_subset_closedBall hn hlam)).innerSupportFun (-u) =
      (1 / lam) * ‖u‖ :=
  innerSupportFun_add_lambdaDual_neg_of_eq_sInter hlam (hK.exists_subset_closedBall hn hlam)
    (hK.eq_sInter_closedBalls hn hlam) u
/-- Sphere form of support-function duality (`\label{Eq:Support}`): for `u ∈ S₁`,
$h_K(u) + h_{K^\lambda}(-u) = \frac{1}{\lambda}$. -/
theorem innerSupportFun_add_lambdaDual_neg_sphere (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : IsLambdaConvexBody lam K) (u : S₁) :
    K.innerSupportFun u.1 +
      (lambdaDual lam K hlam (hK.exists_subset_closedBall hn hlam)).innerSupportFun (-u.1) =
      1 / lam := by
  rw [innerSupportFun_add_lambdaDual_neg hn hlam hK u.1, norm_eq_of_mem_sphere u, mul_one]
/-- Minkowski-sum duality for any convex body equal to an intersection of `(1 / lam)`-balls. -/
theorem add_neg_lambdaDual_eq_smul_unitBall_of_eq_sInter {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam))
    (heq : (K : Set E) =
      ⋂₀ {B : Set E | ∃ z : E, B = Metric.closedBall z (1 / lam) ∧ (K : Set E) ⊆ B}) :
    K + (-lambdaDual lam K hlam hK) = (1 / lam) • ConvexBody.unitBall n := by
  rw [ConvexBody.eq_iff_innerSupportFun_eq]; ext u
  rw [ConvexBody.innerSupportFun_add, ConvexBody.innerSupportFun_neg,
    ConvexBody.innerSupportFun_smul (one_div_pos.mpr hlam).le, ConvexBody.innerSupportFun_unitBall]
  exact innerSupportFun_add_lambdaDual_neg_of_eq_sInter hlam hK heq u
/-- **Minkowski-sum duality**: for `2 ≤ n`, `0 < lam`, and any $\lambda$-convex body `K`,
$K + (-K^\lambda) = \frac{1}{\lambda} \mathbb{B}$. -/
theorem add_neg_lambdaDual_eq_smul_unitBall (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : IsLambdaConvexBody lam K) :
    K + (-lambdaDual lam K hlam (hK.exists_subset_closedBall hn hlam)) =
      (1 / lam) • ConvexBody.unitBall n :=
  add_neg_lambdaDual_eq_smul_unitBall_of_eq_sInter hlam (hK.exists_subset_closedBall hn hlam)
    (hK.eq_sInter_closedBalls hn hlam)

/-! ### Section 3: Interior Nonemptiness, $\lambda$-Convexity, and Boundary Degeneracy -/

/-- The closed ball around `circumcenter K` of radius `1 / lam - circumradius K` lies inside
`K^\lambda`. -/
theorem closedBall_circumcenter_sub_subset_lambdaDual {lam : ℝ} (hlam : 0 < lam) {K : ConvexBody E}
    (hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam)) :
    Metric.closedBall (Metric.circumcenter K.nonempty K.isCompact.isBounded)
      (1 / lam - circumradius K) ⊆ (lambdaDual lam K hlam hK : Set E) := by
  intro y hy; change y ∈ lambdaDual lam K hlam hK; rw [mem_lambdaDual_iff]
  intro x hx
  have hxc : dist x (Metric.circumcenter K.nonempty K.isCompact.isBounded) ≤ circumradius K :=
    Metric.mem_closedBall.mp (subset_closedBall_circumcenter K hx)
  have hcy : dist (Metric.circumcenter K.nonempty K.isCompact.isBounded) y ≤
      1 / lam - circumradius K := by
    rw [dist_comm]; exact Metric.mem_closedBall.mp hy
  linarith [dist_triangle x (Metric.circumcenter K.nonempty K.isCompact.isBounded) y]
/-- Whenever `circumradius K < 1 / lam`, the $\lambda$-dual `K^\lambda` has nonempty interior. -/
theorem interior_lambdaDual_nonempty_of_circumradius_lt {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam))
    (hcirc : circumradius K < 1 / lam) :
    (interior (lambdaDual lam K hlam hK : Set E)).Nonempty :=
  ⟨Metric.circumcenter K.nonempty K.isCompact.isBounded,
    interior_mono (closedBall_circumcenter_sub_subset_lambdaDual hlam hK)
      (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ (sub_pos.mpr hcirc)))⟩
/-- Whenever `circumradius K < 1 / lam` (`0 < lam`), `K^\lambda` is a $\lambda$-convex body. -/
theorem isLambdaConvexBody_lambdaDual_of_circumradius_lt {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam))
    (hcirc : circumradius K < 1 / lam) :
    IsLambdaConvexBody lam (lambdaDual lam K hlam hK) :=
  isLambdaConvexBody_of_eq_sInter_closedBalls hlam
    (interior_lambdaDual_nonempty_of_circumradius_lt hlam hK hcirc)
    (ℱ := {B : Set E | ∃ x ∈ (K : Set E), B = Metric.closedBall x (1 / lam)})
    (fun _ ⟨x, _, hB⟩ ↦ ⟨x, hB⟩)
    ((coe_lambdaDual lam K hlam hK).trans (lambdaDualSet_def lam (K : Set E)))
/-- Boundary degeneracy (`circumradius K = 1 / lam`): `K^\lambda` is the singleton
`{circumcenter K}`. -/
theorem eq_singleton_circumcenter_lambdaDual_of_circumradius_eq (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {K : ConvexBody E} (hK : IsLambdaConvexBody lam K)
    (hcirc : circumradius K = 1 / lam) :
    (lambdaDual lam K hlam (hK.exists_subset_closedBall hn hlam) : Set E) =
      {Metric.circumcenter K.nonempty K.isCompact.isBounded} := by
  let c : E := Metric.circumcenter K.nonempty K.isCompact.isBounded
  let R : ℝ := 1 / lam; have hR : 0 < R := one_div_pos.mpr hlam
  have hKc := (eq_closedBall_of_circumradius_eq_one_div hn hlam hK hcirc).1
  ext y; change y ∈ lambdaDual lam K hlam _ ↔ y = c
  rw [mem_lambdaDual_iff]
  refine ⟨fun hy ↦ ?_, fun hy x hx ↦ ?_⟩
  · by_contra hne
    have hpos : 0 < ‖y - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let w : E := c - (R / ‖y - c‖) • (y - c)
    have hwK : w ∈ K := by
      change w ∈ (K : Set E); rw [hKc, Metric.mem_closedBall, dist_eq_norm]
      rw [show w - c = -((R / ‖y - c‖) • (y - c)) by simp only [w]; abel, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
    have hwy : dist w y ≤ R := hy w hwK
    rw [dist_eq_norm, show w - y = -((1 + R / ‖y - c‖) • (y - c)) by simp only [w]; module,
      norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ hpos.ne'] at hwy
    linarith
  · subst hy; exact Metric.mem_closedBall.mp (hKc ▸ SetLike.mem_coe.mpr hx)
/-- Sharpness of `circumradius K < 1 / lam`: when `2 ≤ n`, `0 < lam`, `IsLambdaConvexBody lam K`,
and `circumradius K = 1 / lam`, `K^\lambda` has empty interior and is not a $\lambda$-convex body.
-/
theorem not_isLambdaConvexBody_lambdaDual_of_circumradius_eq (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {K : ConvexBody E} (hK : IsLambdaConvexBody lam K)
    (hcirc : circumradius K = 1 / lam) :
    ¬ IsLambdaConvexBody lam (lambdaDual lam K hlam (hK.exists_subset_closedBall hn hlam)) := by
  intro hD; obtain ⟨x, hx⟩ := hD.1
  have hsing := eq_singleton_circumcenter_lambdaDual_of_circumradius_eq hn hlam hK hcirc
  have hxc : x = Metric.circumcenter K.nonempty K.isCompact.isBounded :=
    mem_singleton_iff.mp (hsing ▸ interior_subset hx)
  subst hxc; rw [hsing] at hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let c : E := Metric.circumcenter K.nonempty K.isCompact.isBounded
  let e : E := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := norm_single_zero (by omega)
  let p : E := c + (ε / 2) • e
  have hp_eq : p = c := mem_singleton_iff.mp (hball (by
    rw [Metric.mem_ball, dist_eq_norm, show p - c = (ε / 2) • e by simp only [p]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one]; linarith))
  have h0 : (ε / 2) • e = 0 := by have := congrArg (· - c) hp_eq; simpa [p] using this
  have h1 : ε / 2 = 0 := by
    have := congrArg norm h0
    rwa [norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one, norm_zero] at this
  linarith

/-! ### Section 4: Inradius–Circumradius and Mean-Width / $V_1$ Duality -/

/-- A closed ball `Metric.closedBall o r` (`0 ≤ r`, `1 ≤ n`) is contained in `K^\lambda` iff
`K` is contained in `Metric.closedBall o (1 / lam - r)`. -/
theorem closedBall_subset_lambdaDual_iff (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam))
    {o : E} {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall o r ⊆ (lambdaDual lam K hlam hK : Set E) ↔
      (K : Set E) ⊆ Metric.closedBall o (1 / lam - r) := by
  refine ⟨fun hsub x hxK ↦ Metric.mem_closedBall.mpr ?_, fun hsub y hy ↦
    SetLike.mem_coe.mpr (mem_lambdaDual_iff.mpr fun x hxK ↦ ?_)⟩
  · by_cases hxo : x = o
    · let e : E := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ); have he : ‖e‖ = 1 := norm_single_zero hn
      have hdist := mem_lambdaDual_iff.mp (hsub (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr, he, mul_one] : o + r • e ∈ _)) x hxK
      rw [hxo, dist_eq_norm, show o - (o + r • e) = -(r • e) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hr, he, mul_one] at hdist
      rw [hxo, dist_self]; linarith
    · have hpos : 0 < ‖x - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxo)
      let u : E := ‖x - o‖⁻¹ • (x - o)
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      let y : E := o - r • u
      have hdist := mem_lambdaDual_iff.mp (hsub (by
        rw [Metric.mem_closedBall, dist_eq_norm, show y - o = -(r • u) by simp only [y]; abel,
          norm_neg, norm_smul, Real.norm_of_nonneg hr, hu, mul_one] : y ∈ _)) x hxK
      have hxy : x - y = (‖x - o‖ + r) • u := by
        have h1 : (‖x - o‖ + r) * ‖x - o‖⁻¹ = 1 + r * ‖x - o‖⁻¹ := by field_simp [hpos.ne']
        dsimp only [y, u]; rw [smul_smul, smul_smul, h1, add_smul, one_smul]; abel
      rw [dist_eq_norm, hxy, norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one,
        ← dist_eq_norm] at hdist
      linarith
  · have h1 : dist x o ≤ 1 / lam - r := Metric.mem_closedBall.mp (hsub hxK)
    have h2 : dist o y ≤ r := by rw [dist_comm]; exact Metric.mem_closedBall.mp hy
    linarith [dist_triangle x o y]
/-- **Inradius–circumradius duality (I)**: for `1 ≤ n`, `0 < lam`, and any convex body `K`
contained in a `(1 / lam)`-ball, $r(K^\lambda) + R(K) = \frac{1}{\lambda}$. -/
theorem inradius_lambdaDual_add_circumradius (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : ∃ z : E, (K : Set E) ⊆ Metric.closedBall z (1 / lam)) :
    inradius (lambdaDual lam K hlam hK) + circumradius K = 1 / lam := by
  set M := lambdaDual lam K hlam hK
  have hcirc_le : circumradius K ≤ 1 / lam := exists_subset_closedBall_iff_circumradius_le.mp hK
  have hlo : 1 / lam - circumradius K ≤ inradius M := by
    rw [inradius_def]
    exact SpaceForm.le_inradius_of_closedBall_subset (sub_nonneg.mpr hcirc_le)
      (closedBall_circumcenter_sub_subset_lambdaDual hlam hK) (bddAbove_inradius_set hn M)
  have hhi : inradius M ≤ 1 / lam - circumradius K := by
    rw [inradius_def, SpaceForm.inradius_def]
    refine csSup_le ⟨0, le_rfl, (M : ConvexBody E).nonempty.some, by
      simpa using (M : ConvexBody E).nonempty.some_mem⟩ fun r ⟨hr0, o, ho⟩ ↦ ?_
    have hsub := (closedBall_subset_lambdaDual_iff hn hlam hK hr0).mp ho
    linarith [circumradius_le_of_subset_closedBall hsub]
  linarith
/-- **Inradius–circumradius duality (II)** (`\label{Eq:Inrad}`): for `2 ≤ n`, `0 < lam`, and any
$\lambda$-convex body `K`, $r(K) + R(K^\lambda) = \frac{1}{\lambda}$. -/
theorem inradius_add_circumradius_lambdaDual (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : IsLambdaConvexBody lam K) :
    inradius K +
      circumradius (lambdaDual lam K hlam (hK.exists_subset_closedBall hn hlam)) = 1 / lam := by
  have h1 := inradius_lambdaDual_add_circumradius (by omega : 1 ≤ n) hlam
    (exists_subset_closedBall_lambdaDual hlam (hK.exists_subset_closedBall hn hlam))
  rwa [lambdaDual_lambdaDual hn hlam hK] at h1
/-- For `2 ≤ n`, `0 < lam`, and any $\lambda$-convex body `K`, `circumradius K < 1 / lam` holds
if and only if `inradius K < 1 / lam`. -/
theorem circumradius_lt_one_div_iff_inradius_lt_one_div (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : IsLambdaConvexBody lam K) :
    circumradius K < 1 / lam ↔ inradius K < 1 / lam := by
  refine ⟨fun hcirc ↦ (inradius_le_circumradius K).trans_lt hcirc, fun hinr ↦
    lt_of_le_of_ne (circumradius_le_one_div hn hlam hK) fun hEq ↦ ?_⟩
  have hball : Metric.closedBall (Metric.circumcenter K.nonempty K.isCompact.isBounded)
      (1 / lam) ⊆ (K : Set E) :=
    (eq_closedBall_of_circumradius_eq_one_div hn hlam hK hEq).1.symm.subset
  have hle := SpaceForm.le_inradius_of_closedBall_subset (one_div_pos.mpr hlam).le hball
    (bddAbove_inradius_set (by omega) K)
  rw [← inradius_def] at hle; linarith
/-- Mean width of the Euclidean unit ball `ConvexBody.unitBall n` (`1 ≤ n`) equals `2`. -/
theorem meanWidth_unitBall (hn : 1 ≤ n) : meanWidth (ConvexBody.unitBall n) = 2 := by
  rw [meanWidth_def]
  have hfun : (fun u : S₁ ↦ (ConvexBody.unitBall n).innerSupportFun u.1) = fun _ ↦ (1 : ℝ) :=
    funext fun u ↦ by rw [ConvexBody.innerSupportFun_unitBall, norm_eq_of_mem_sphere u]
  rw [hfun, integral_const, smul_eq_mul, mul_one]
  have hvol := toSphere_volume_real_univ_pos n hn; field_simp [hvol.ne']
/-- Mean-width duality: for `2 ≤ n`, `0 < lam`, and any $\lambda$-convex body `K`,
$w(K) + w(K^\lambda) = \frac{2}{\lambda}$. -/
theorem meanWidth_add_lambdaDual (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam) {K : ConvexBody E}
    (hK : IsLambdaConvexBody lam K) :
    meanWidth K +
      meanWidth (lambdaDual lam K hlam (hK.exists_subset_closedBall hn hlam)) = 2 / lam := by
  set M := lambdaDual lam K hlam (hK.exists_subset_closedBall hn hlam)
  rw [meanWidth_def, meanWidth_def, ← mul_add]
  have hneg_int :
      ∫ u : S₁, M.innerSupportFun u.1 ∂(volume : Measure E).toSphere =
        ∫ u : S₁, M.innerSupportFun (-u.1) ∂(volume : Measure E).toSphere :=
    (integral_toSphere_neg (continuous_innerSupportFun_sphere M)).symm
  have hintK := integrable_sphere_of_continuous (continuous_innerSupportFun_sphere K)
  have hintM_neg :
      Integrable (fun u : S₁ ↦ M.innerSupportFun (-u.1)) (volume : Measure E).toSphere :=
    integrable_sphere_of_continuous ((continuous_innerSupportFun_sphere M).comp
      (Continuous.subtype_mk continuous_subtype_val.neg fun _ ↦ by simp))
  rw [hneg_int, ← integral_add hintK hintM_neg]
  have hfun : (fun u : S₁ ↦ K.innerSupportFun u.1 + M.innerSupportFun (-u.1)) =
      fun _ ↦ 1 / lam := funext fun u ↦ innerSupportFun_add_lambdaDual_neg_sphere hn hlam hK u
  rw [hfun, integral_const, smul_eq_mul]
  have hvol := toSphere_volume_real_univ_pos n (by omega); field_simp [hvol.ne', hlam.ne']
/-- **First intrinsic volume duality** (`\label{Eq:MW}`): for `2 ≤ n`, `0 < lam`, and any
$\lambda$-convex body `K`, $V_1(K) + V_1(K^\lambda) = \frac{1}{\lambda} V_1(\mathbb{B})$. -/
theorem intrinsicVolume_one_add_lambdaDual (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : IsLambdaConvexBody lam K) :
    K.intrinsicVolume 1 +
      (lambdaDual lam K hlam (hK.exists_subset_closedBall hn hlam)).intrinsicVolume 1 =
      (1 / lam) * (ConvexBody.unitBall n).intrinsicVolume 1 := by
  have hn1 : 1 ≤ n := by omega
  rw [intrinsicVolume_one_eq_meanWidth hn1 K,
    intrinsicVolume_one_eq_meanWidth hn1
      (lambdaDual lam K hlam (hK.exists_subset_closedBall hn hlam)),
    intrinsicVolume_one_eq_meanWidth hn1 (ConvexBody.unitBall n),
    meanWidth_unitBall hn1, ← mul_add, meanWidth_add_lambdaDual hn hlam hK]
  ring


end WithDim

/-! ### Section 5: Boundary Sharpness Witness in $\mathbb{R}^2$ -/

section Witnesses

/-- Boundary sharpness witness in `ℝ²`: `ConvexBody.unitBall 2` is a $1$-convex body with
circumradius `1`, whose $1$-dual is `{0}` (not a $1$-convex body), yet metric and $V_1$ duality
identities still hold. -/
theorem lambdaDual_unitBall_finTwo_witness :
    let B := ConvexBody.unitBall 2
    IsLambdaConvexBody 1 B ∧
      circumradius B = 1 ∧
      (∀ hB : ∃ z : EuclideanSpace ℝ (Fin 2), (B : Set _) ⊆ Metric.closedBall z (1 / 1),
        lambdaDual 1 B zero_lt_one hB = 0 ∧ ¬ IsLambdaConvexBody 1 (lambdaDual 1 B zero_lt_one hB) ∧
        inradius (lambdaDual 1 B zero_lt_one hB) + circumradius B = 1 ∧
        B.intrinsicVolume 1 + (lambdaDual 1 B zero_lt_one hB).intrinsicVolume 1 = Real.pi) := by
  intro B
  have hB : IsLambdaConvexBody 1 B := by
    refine ⟨ConvexBody.interior_unitBall_nonempty 2, ?_⟩
    dsimp only [B]; rw [ConvexBody.coe_unitBall 2]
    simpa using Convex.isLocallyLambdaConvex_closedBall (E := EuclideanSpace ℝ (Fin 2)) 0
      zero_lt_one
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have h2_le (y : EuclideanSpace ℝ (Fin 2)) : 1 ≤ Metric.circumradius (B : Set _) y := by
    have hbdd : BddAbove (dist y '' (B : Set _)) := by
      obtain ⟨R, _, hR⟩ := B.isCompact.isBounded.exists_pos_norm_le
      refine ⟨‖y‖ + R, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (dist_triangle y 0 x).trans
        (by rw [dist_zero_right, dist_zero_left]; linarith [hR x hx])
    have h1 := le_csSup hbdd ⟨e, ConvexBody.mem_unitBall.mpr (by simp [e]), rfl⟩
    have h2 := le_csSup hbdd ⟨-e, ConvexBody.mem_unitBall.mpr (by simp [e]), rfl⟩
    have htri := dist_triangle e y (-e)
    rw [dist_comm e y, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ e, norm_smul,
      Real.norm_of_nonneg two_pos.le, show ‖e‖ = 1 by simp [e], mul_one] at htri
    rw [Metric.circumradius_def]; linarith
  have hcirc : circumradius B = 1 := le_antisymm
    (circumradius_le_of_subset_closedBall (z := 0)
      (by dsimp only [B]; rw [ConvexBody.coe_unitBall 2]))
    (by rw [circumradius_def]; exact h2_le _)
  refine ⟨hB, hcirc, fun hB_ball ↦ ?_⟩
  have hEq0 : lambdaDual 1 B zero_lt_one hB_ball = 0 := by
    apply SetLike.coe_injective
    have hc : Metric.circumcenter B.nonempty B.isCompact.isBounded = 0 := by
      refine (Metric.eq_circumcenter_of_isCircumcenter B.nonempty B.isCompact.isBounded
        (Metric.isCircumcenter_iff.mpr fun y ↦ ?_)).symm
      exact (Metric.circumradius_le B.nonempty fun x hx ↦
        by simpa [dist_zero_left] using ConvexBody.mem_unitBall.mp hx).trans (h2_le y)
    have hsing := eq_singleton_circumcenter_lambdaDual_of_circumradius_eq (by decide) zero_lt_one hB
      (by simpa using hcirc)
    ext x; have hx := congrArg (x ∈ ·) hsing; simpa [hc, ConvexBody.coe_zero] using hx
  have hnot := not_isLambdaConvexBody_lambdaDual_of_circumradius_eq (by decide) zero_lt_one hB
    (by simpa using hcirc)
  have hinr := inradius_lambdaDual_add_circumradius (by decide : 1 ≤ 2) zero_lt_one hB_ball
  rw [div_one] at hinr
  have hV1 := intrinsicVolume_one_add_lambdaDual (by decide : 2 ≤ 2) zero_lt_one hB
  rw [div_one, one_mul] at hV1
  conv_rhs at hV1 => rw [ConvexBody.intrinsicVolume_one_unitBall_fin_two]
  exact ⟨hEq0, hnot, hinr, hV1⟩

end Witnesses
end Papers.arxiv_2511_11901
end
