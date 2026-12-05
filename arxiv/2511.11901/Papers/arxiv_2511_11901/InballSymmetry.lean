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

public import PaperLib.Geometry.Convex.StarBody
public import Mathlib.LinearAlgebra.Determinant
public import Papers.arxiv_2511_11901.LensSupport

import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Inball Symmetries, Polytope Rotational Invariance, and Reverse Volume Inequality

Unique inscribed-ball center, inball touching set $i(K)$, orientation-preserving inball rotation
group $\mathscr{O}(K)$, inball symmetries (`\label{Def:Sym}`), rotational invariance of lenses and
tangent-ball polytopes (`\label{Eq:Symmetry}`), and the unconditional reverse inradius inequality
for volume $V_n$ (`BezdekConjecture.tex`, Section 1 line 216,
Main Theorem C $j = n$, and Section 5 lines 521–555).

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

/-! ### Section 1: Unique Inball Center and Touching Set $i(K)$ -/

/-- Center of an inscribed ball of radius `inradius K` in `K`. -/
def inballCenter (K : ConvexBody E) : E :=
  @dite E (∃ o : E, Metric.closedBall o (inradius K) ⊆ (K : Set E)) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)
/-- Definitional unfolding of `inballCenter`. -/
theorem inballCenter_def (K : ConvexBody E) : inballCenter K =
    @dite E (∃ o : E, Metric.closedBall o (inradius K) ⊆ (K : Set E)) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl
/-- Inscribed-ball containment `closedBall (inballCenter K) (inradius K) ⊆ K` (`1 ≤ n`). -/
theorem closedBall_inballCenter_subset (hn : 1 ≤ n) {K : ConvexBody E}
    (hK_int : (interior (K : Set E)).Nonempty) :
    Metric.closedBall (inballCenter K) (inradius K) ⊆ (K : Set E) := by
  classical
  obtain ⟨_, o, _, ho⟩ := exists_inscribed_ball hn hK_int
  rw [inballCenter_def]; split_ifs with hex; · exact hex.choose_spec
  · exact absurd ⟨o, ho⟩ hex
/-- Characterization of `inballCenter K` for a $\lambda$-convex body (`2 ≤ n`, `0 < lam`). -/
theorem inballCenter_eq_iff (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam) {K : ConvexBody E}
    (hK : IsLambdaConvexBody lam K) {o : E} :
    inballCenter K = o ↔ Metric.closedBall o (inradius K) ⊆ (K : Set E) := by
  refine ⟨fun h ↦ h ▸ closedBall_inballCenter_subset (by omega) hK.1, fun ho ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_inscribed_ball_of_isLambdaConvexBody hn hlam hK
  exact (huniq _ (closedBall_inballCenter_subset (by omega) hK.1)).trans (huniq o ho).symm
/-- Uniqueness of `inballCenter K` from containment of an inscribed closed ball. -/
theorem eq_inballCenter_of_closedBall_subset (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : IsLambdaConvexBody lam K) {o : E}
    (ho : Metric.closedBall o (inradius K) ⊆ (K : Set E)) : o = inballCenter K :=
  ((inballCenter_eq_iff hn hlam hK).mpr ho).symm
/-- Translation equivariance of `inballCenter` (`2 ≤ n`, `0 < lam`). -/
theorem inballCenter_vadd (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam) {K : ConvexBody E}
    (hK : IsLambdaConvexBody lam K) (x : E) : inballCenter (x +ᵥ K) = x + inballCenter K := by
  refine (inballCenter_eq_iff hn hlam ((isLambdaConvexBody_vadd_iff x K).mpr hK)).mpr fun y hy ↦ ?_
  rw [inradius_vadd] at hy; rw [ConvexBody.coe_vadd, Set.mem_vadd_set]
  refine ⟨y - x, closedBall_inballCenter_subset (by omega) hK.1 ?_, by simp [vadd_eq_add]⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
  rwa [show y - x - inballCenter K = y - (x + inballCenter K) by abel]
/-- Positive-scaling equivariance of `inballCenter` (`2 ≤ n`, `0 < lam`, `0 < c`). -/
theorem inballCenter_smul (hn : 2 ≤ n) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    {K : ConvexBody E} (hK : IsLambdaConvexBody lam K) :
    inballCenter (c • K) = c • inballCenter K := by
  refine (inballCenter_eq_iff hn (div_pos hlam hc) ((isLambdaConvexBody_smul_iff hc K).mpr hK)).mpr
    fun y hy ↦ ?_
  rw [inradius_smul hc K] at hy; rw [ConvexBody.coe_smul, Set.mem_smul_set]
  refine ⟨c⁻¹ • y, closedBall_inballCenter_subset (by omega) hK.1 ?_, smul_inv_smul₀ hc.ne' y⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢; refine le_of_mul_le_mul_left ?_ hc
  have hmul : ‖c • (c⁻¹ • y - inballCenter K)‖ = c * ‖c⁻¹ • y - inballCenter K‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
  rw [smul_sub, smul_inv_smul₀ hc.ne'] at hmul; linarith
/-- The inball center of `lensBody lam o e r` equals `o` (`2 ≤ n`). -/
@[simp] theorem inballCenter_lensBody (hn : 2 ≤ n) {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 < r)
    (hr : r ≤ 1 / lam) (o : E) (e : S₁) : inballCenter (lensBody lam o e r hlam hr0 hr) = o :=
  (inballCenter_eq_iff hn hlam (isLambdaLens_lensBody hlam hr0 hr o e).1).mpr
    ((inradius_lensBody (by omega) hlam hr0 hr o e).symm ▸
      closedBall_subset_lensBody hlam hr0 hr o e)
/-- The *inball touching set* $i(K) = \partial K \cap \partial B(o, r(K))$. -/
def inballTouchSet (K : ConvexBody E) : Set E :=
  frontier (K : Set E) ∩ Metric.sphere (inballCenter K) (inradius K)
/-- Definitional unfolding of `inballTouchSet`. -/
theorem inballTouchSet_def (K : ConvexBody E) :
    inballTouchSet K = frontier (K : Set E) ∩ Metric.sphere (inballCenter K) (inradius K) := by rfl
/-- Membership characterization for `inballTouchSet`. -/
@[simp, grind =] theorem mem_inballTouchSet {K : ConvexBody E} {x : E} :
    x ∈ inballTouchSet K ↔ x ∈ frontier (K : Set E) ∧ dist x (inballCenter K) = inradius K := by rfl

/-- Every $\lambda$-convex body (`2 ≤ n`, `0 < lam`) has a nonempty inball touching set. -/
theorem inballTouchSet_nonempty (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam) {K : ConvexBody E}
    (hK : IsLambdaConvexBody lam K) : (inballTouchSet K).Nonempty := by
  have hr0 := (inradius_pos_and_le_one_div hn hlam hK).1
  obtain ⟨Q, hQ_fr, ⟨q, hq⟩, _, _⟩ := SpaceForm.exists_finset_touching_euclidean (by omega)
    K.isCompact hr0 (closedBall_inballCenter_subset (by omega) hK.1) (inradius_def K)
  refine ⟨inballCenter K + inradius K • q.1, mem_inballTouchSet.mpr ⟨hQ_fr q hq, ?_⟩⟩
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le,
    norm_eq_of_mem_sphere q, mul_one]

/-- For a non-degenerate lens (`r < 1 / lam`), `inballTouchSet` equals `{o + r • e, o - r • e}`. -/
theorem inballTouchSet_lensBody_of_lt (hn : 2 ≤ n) {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 < r)
    (hr : r ≤ 1 / lam) (hlt : r < 1 / lam) (o : E) (e : S₁) :
    inballTouchSet (lensBody lam o e r hlam hr0 hr) = {o + r • e.1, o - r • e.1} := by
  set L := lensBody lam o e r hlam hr0 hr; set R : ℝ := 1 / lam; set d : ℝ := R - r
  have hR : 0 < R := one_div_pos.mpr hlam; have hd : 0 < d := sub_pos.mpr hlt
  have hint_eq : interior (L : Set E) =
      Metric.ball (o + d • e.1) R ∩ Metric.ball (o - d • e.1) R := by
    rw [coe_lensBody, interior_inter, interior_closedBall _ hR.ne', interior_closedBall _ hR.ne']
  have hcap (s : S₁) {x : E} (hy : ‖x - o‖ = r) (hge : R ≤ ‖x - (o - d • s.1)‖) :
      x = o + r • s.1 := by
    have hsq : R ^ 2 - ‖x - (o - d • s.1)‖ ^ 2 = 2 * d * (r - ⟪x - o, s.1⟫) := by
      rw [show x - (o - d • s.1) = (x - o) + d • s.1 by abel, norm_add_sq_real, hy, norm_smul,
        Real.norm_of_nonneg hd.le, norm_eq_of_mem_sphere s, mul_one, real_inner_smul_right]
      dsimp only [d]; ring
    have hcs := real_inner_le_norm (x - o) s.1; rw [hy, norm_eq_of_mem_sphere s, mul_one] at hcs
    have hzero : ‖(x - o) - r • s.1‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hy, norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere s,
        mul_one, real_inner_smul_right]
      nlinarith [hsq, hd, show R ^ 2 ≤ ‖x - (o - d • s.1)‖ ^ 2 by nlinarith [hR]]
    rw [show x = o + ((x - o) - r • s.1) + r • s.1 by abel,
      norm_eq_zero.mp (sq_eq_zero_iff.mp hzero), add_zero]
  have hpole (u : E) (hu : ‖u‖ = 1)
      (hnot : o + r • u ∉ Metric.ball (o + d • e.1) R ∩ Metric.ball (o - d • e.1) R) :
      (o + r • u ∈ (L : Set E) ∧ o + r • u ∉ interior (L : Set E)) ∧ dist (o + r • u) o = r := by
    have hd0 : dist (o + r • u) o = r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one]
    exact ⟨⟨closedBall_subset_lensBody hlam hr0 hr o e (Metric.mem_closedBall.mpr hd0.le),
      hint_eq.symm ▸ hnot⟩, hd0⟩
  ext x; rw [mem_inballTouchSet, inballCenter_lensBody hn hlam hr0 hr o e,
    inradius_lensBody (by omega) hlam hr0 hr o e, frontier, L.isCompact.isClosed.closure_eq,
    Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨_, hxnot⟩, hxo⟩ ↦ ?_, ?_⟩
  · rw [dist_eq_norm] at hxo; rw [hint_eq, Set.mem_inter_iff, not_and_or, Metric.mem_ball,
      Metric.mem_ball, not_lt, not_lt, dist_eq_norm, dist_eq_norm] at hxnot
    exact hxnot.elim (fun hge1 ↦ Or.inr (by
        simpa [coe_neg_sphere, smul_neg, ← sub_eq_add_neg] using
          hcap (-e) hxo (by simpa [coe_neg_sphere, smul_neg, sub_neg_eq_add] using hge1)))
      fun hge2 ↦ Or.inl (hcap e hxo hge2)
  · rintro (rfl | rfl)
    · refine hpole e.1 (norm_eq_of_mem_sphere e) fun hm ↦ lt_irrefl R ?_
      have h2 := hm.2; rwa [Metric.mem_ball, dist_eq_norm,
        show o + r • e.1 - (o - d • e.1) = R • e.1 by dsimp only [d]; module, norm_smul,
        Real.norm_of_nonneg hR.le, norm_eq_of_mem_sphere e, mul_one] at h2
    · rw [show o - r • e.1 = o + r • (-e.1) by rw [smul_neg, ← sub_eq_add_neg]]
      refine hpole (-e.1) (by rw [norm_neg, norm_eq_of_mem_sphere e]) fun hm ↦ lt_irrefl R ?_
      have h1 := hm.1; rwa [smul_neg, ← sub_eq_add_neg, Metric.mem_ball, dist_eq_norm,
        show o - r • e.1 - (o + d • e.1) = -(R • e.1) by dsimp only [d]; module, norm_neg,
        norm_smul, Real.norm_of_nonneg hR.le, norm_eq_of_mem_sphere e, mul_one] at h1

/-- For `r = 1 / lam`, `inballTouchSet` equals `Metric.sphere o (1 / lam)`. -/
theorem inballTouchSet_lensBody_of_eq (hn : 2 ≤ n) {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 < r)
    (hr : r ≤ 1 / lam) (heq : r = 1 / lam) (o : E) (e : S₁) :
    inballTouchSet (lensBody lam o e r hlam hr0 hr) = Metric.sphere o (1 / lam) := by
  have : Nontrivial E := ⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), fun h ↦ by
    have := congrArg norm h; simp at this⟩
  have hL_ball : (lensBody lam o e r hlam hr0 hr : Set E) = Metric.closedBall o (1 / lam) := by
    rw [coe_lensBody, heq, sub_self, zero_smul, add_zero, sub_zero, inter_self]
  rw [inballTouchSet_def, inballCenter_lensBody hn hlam hr0 hr o e,
    inradius_lensBody (by omega) hlam hr0 hr o e, hL_ball, heq,
    frontier_closedBall o (one_div_pos.mpr hlam).ne', inter_self]

/-! ### Section 2: Inball Rotation Group $\mathscr{O}(K)$, Inball Symmetries, and Centrality -/

/-- Orientation-preserving rotations about `inballCenter K` preserving `inballTouchSet K`. -/
def inballRotationSubgroup (K : ConvexBody E) : Subgroup (E ≃ₗᵢ[ℝ] E) where
  carrier := {U : E ≃ₗᵢ[ℝ] E | LinearMap.det U.toLinearMap = 1 ∧
    (fun x : E ↦ inballCenter K + U (x - inballCenter K)) '' inballTouchSet K = inballTouchSet K}
  one_mem' := ⟨by rw [LinearIsometryEquiv.one_def]; exact LinearMap.det_id, by
    ext x; simp [LinearIsometryEquiv.coe_one]⟩
  mul_mem' := by
    rintro U V ⟨hUdet, hUimg⟩ ⟨hVdet, hVimg⟩
    refine ⟨by change LinearMap.det (U.toLinearMap ∘ₗ V.toLinearMap) = 1
               rw [LinearMap.det_comp, hUdet, hVdet, mul_one], ?_⟩
    rw [show (fun x : E ↦ inballCenter K + (U * V) (x - inballCenter K)) =
      (fun x : E ↦ inballCenter K + U (x - inballCenter K)) ∘
        (fun x : E ↦ inballCenter K + V (x - inballCenter K)) by
      ext x; simp [LinearIsometryEquiv.coe_mul], Set.image_comp, hVimg, hUimg]
  inv_mem' := by
    rintro U ⟨hUdet, hUimg⟩; refine ⟨?_, ?_⟩
    · have hmul : LinearMap.det ((U⁻¹ * U : E ≃ₗᵢ[ℝ] E).toLinearMap) = 1 := by
        rw [inv_mul_cancel, LinearIsometryEquiv.one_def]; exact LinearMap.det_id
      change LinearMap.det (U⁻¹.toLinearMap ∘ₗ U.toLinearMap) = 1 at hmul
      rwa [LinearMap.det_comp, hUdet, mul_one] at hmul
    · conv_lhs => rw [← hUimg]
      rw [← Set.image_comp, show ((fun x : E ↦ inballCenter K + U⁻¹ (x - inballCenter K)) ∘
        (fun x : E ↦ inballCenter K + U (x - inballCenter K))) = id by ext x; simp, Set.image_id]
/-- Definitional unfolding of the carrier of `inballRotationSubgroup`. -/
theorem inballRotationSubgroup_def (K : ConvexBody E) :
    (inballRotationSubgroup K : Set (E ≃ₗᵢ[ℝ] E)) = {U : E ≃ₗᵢ[ℝ] E |
      LinearMap.det U.toLinearMap = 1 ∧ (fun x : E ↦ inballCenter K + U (x - inballCenter K)) ''
        inballTouchSet K = inballTouchSet K} := by rfl
/-- Membership characterization for `inballRotationSubgroup`. -/
@[simp, grind =] theorem mem_inballRotationSubgroup {K : ConvexBody E} {U : E ≃ₗᵢ[ℝ] E} :
    U ∈ inballRotationSubgroup K ↔ LinearMap.det U.toLinearMap = 1 ∧
      (fun x : E ↦ inballCenter K + U (x - inballCenter K)) '' inballTouchSet K =
        inballTouchSet K := by rfl

/-- **Inball symmetries** (`\label{Def:Sym}`): `inballRotationSubgroup K` is nontrivial and acts
transitively on `inballTouchSet K`. -/
def HasInballSymmetries (K : ConvexBody E) : Prop :=
  inballRotationSubgroup K ≠ ⊥ ∧ ∀ x ∈ inballTouchSet K, ∀ y ∈ inballTouchSet K,
    ∃ U ∈ inballRotationSubgroup K, inballCenter K + U (x - inballCenter K) = y
/-- Definitional unfolding of `HasInballSymmetries`. -/
theorem hasInballSymmetries_def (K : ConvexBody E) :
    HasInballSymmetries K = (inballRotationSubgroup K ≠ ⊥ ∧
      ∀ x ∈ inballTouchSet K, ∀ y ∈ inballTouchSet K,
        ∃ U ∈ inballRotationSubgroup K, inballCenter K + U (x - inballCenter K) = y) := by rfl
/-- Characterization of `HasInballSymmetries`. -/
@[simp, grind =] theorem hasInballSymmetries_iff {K : ConvexBody E} :
    HasInballSymmetries K ↔ inballRotationSubgroup K ≠ ⊥ ∧
      ∀ x ∈ inballTouchSet K, ∀ y ∈ inballTouchSet K,
        ∃ U ∈ inballRotationSubgroup K, inballCenter K + U (x - inballCenter K) = y := by rfl

/-- Central (antipodal) symmetry of `inballTouchSet K` across `inballCenter K`. -/
def IsInballTouchCentral (K : ConvexBody E) : Prop :=
  ∀ x ∈ inballTouchSet K, 2 • inballCenter K - x ∈ inballTouchSet K
/-- Definitional unfolding of `IsInballTouchCentral`. -/
theorem isInballTouchCentral_def (K : ConvexBody E) :
    IsInballTouchCentral K =
      (∀ x ∈ inballTouchSet K, 2 • inballCenter K - x ∈ inballTouchSet K) := by rfl
/-- Characterization of `IsInballTouchCentral`. -/
@[simp, grind =] theorem isInballTouchCentral_iff {K : ConvexBody E} :
    IsInballTouchCentral K ↔
      ∀ x ∈ inballTouchSet K, 2 • inballCenter K - x ∈ inballTouchSet K := by rfl

private lemma inball_affine_similitude {x₀ : E} {c : ℝ} (hc : 0 < c) {K₁ K₂ : ConvexBody E}
    (hf_set : (K₂ : Set E) = (fun z ↦ x₀ + c • z) '' (K₁ : Set E))
    (hf_cent : inballCenter K₂ = x₀ + c • inballCenter K₁)
    (hf_inr : inradius K₂ = c * inradius K₁) :
    inballTouchSet K₂ = (fun z ↦ x₀ + c • z) '' inballTouchSet K₁ ∧
      inballRotationSubgroup K₂ = inballRotationSubgroup K₁ ∧
      (HasInballSymmetries K₂ ↔ HasInballSymmetries K₁) ∧
      (IsInballTouchCentral K₂ ↔ IsInballTouchCentral K₁) := by
  let g : E ≃ₜ E := (Homeomorph.smulOfNeZero c hc.ne').trans (IsometryEquiv.addLeft x₀).toHomeomorph
  have hg_inj : Function.Injective (fun z : E ↦ x₀ + c • z) := g.injective
  have hfr : frontier (K₂ : Set E) = (fun z ↦ x₀ + c • z) '' frontier (K₁ : Set E) :=
    hf_set ▸ (g.image_frontier _).symm
  have htouch : inballTouchSet K₂ = (fun z ↦ x₀ + c • z) '' inballTouchSet K₁ := by
    ext y; simp only [mem_inballTouchSet, hfr, hf_cent, hf_inr, Set.mem_image]; constructor
    · rintro ⟨⟨z, hz, rfl⟩, hd⟩; refine ⟨z, ⟨hz, mul_left_cancel₀ hc.ne' ?_⟩, rfl⟩
      rwa [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hc.le, ← dist_eq_norm] at hd
    · rintro ⟨z, ⟨hz, hd⟩, rfl⟩; refine ⟨⟨z, hz, rfl⟩, ?_⟩
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hc.le, ← dist_eq_norm, hd]
  have hsub : inballRotationSubgroup K₂ = inballRotationSubgroup K₁ := by
    ext U; simp only [mem_inballRotationSubgroup, hf_cent, htouch]
    refine and_congr_right fun _ ↦ ?_; rw [← Set.image_comp]
    rw [show ((fun y : E ↦ x₀ + c • inballCenter K₁ + U (y - (x₀ + c • inballCenter K₁))) ∘
        (fun z ↦ x₀ + c • z)) = (fun z ↦ x₀ + c • z) ∘
          (fun z : E ↦ inballCenter K₁ + U (z - inballCenter K₁)) by
      ext z; simp only [Function.comp_apply, add_sub_add_left_eq_sub, ← smul_sub, map_smul,
        smul_add, add_assoc], Set.image_comp, Set.image_eq_image hg_inj]
  refine ⟨htouch, hsub, ?_, ?_⟩
  · simp only [hasInballSymmetries_iff, hsub, hf_cent, htouch, Set.forall_mem_image]
    refine and_congr_right fun _ ↦ forall₂_congr fun a _ ↦ forall₂_congr fun b _ ↦
      exists_congr fun U ↦ and_congr_right fun _ ↦ ?_
    rw [add_sub_add_left_eq_sub, ← smul_sub, map_smul, add_assoc, ← smul_add]; exact hg_inj.eq_iff
  · simp only [isInballTouchCentral_iff, hf_cent, htouch, Set.forall_mem_image]
    exact forall₂_congr fun a _ ↦ by
      rw [show 2 • (x₀ + c • inballCenter K₁) - (x₀ + c • a) =
        x₀ + c • (2 • inballCenter K₁ - a) by rw [two_smul, two_smul]; module]
      exact hg_inj.mem_set_image

/-- Translation invariance of `inballTouchSet`, `inballRotationSubgroup`, `HasInballSymmetries`,
and `IsInballTouchCentral` (`2 ≤ n`, `0 < lam`). -/
theorem inballSymmetry_vadd (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam) {K : ConvexBody E}
    (hK : IsLambdaConvexBody lam K) (x : E) :
    inballTouchSet (x +ᵥ K) = (x + ·) '' inballTouchSet K ∧
      inballRotationSubgroup (x +ᵥ K) = inballRotationSubgroup K ∧
      (HasInballSymmetries (x +ᵥ K) ↔ HasInballSymmetries K) ∧
      (IsInballTouchCentral (x +ᵥ K) ↔ IsInballTouchCentral K) := by
  have hset : ((x +ᵥ K : ConvexBody E) : Set E) = (fun z ↦ x + (1 : ℝ) • z) '' (K : Set E) := by
    rw [ConvexBody.coe_vadd]; ext y; simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add,
      one_smul]
  simpa only [one_smul] using inball_affine_similitude zero_lt_one hset
    (by rw [one_smul]; exact inballCenter_vadd hn hlam hK x) (by rw [one_mul, inradius_vadd])

/-- Positive-scaling invariance of `inballTouchSet`, `inballRotationSubgroup`,
`HasInballSymmetries`, and `IsInballTouchCentral` (`2 ≤ n`, `0 < lam`, `0 < c`). -/
theorem inballSymmetry_smul (hn : 2 ≤ n) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    {K : ConvexBody E} (hK : IsLambdaConvexBody lam K) :
    inballTouchSet (c • K) = c • inballTouchSet K ∧
      inballRotationSubgroup (c • K) = inballRotationSubgroup K ∧
      (HasInballSymmetries (c • K) ↔ HasInballSymmetries K) ∧
      (IsInballTouchCentral (c • K) ↔ IsInballTouchCentral K) := by
  have hset : ((c • K : ConvexBody E) : Set E) = (fun z ↦ (0 : E) + c • z) '' (K : Set E) := by
    rw [ConvexBody.coe_smul]; ext y; simp [Set.mem_smul_set]
  have hsmul_eq (S : Set E) : (fun z ↦ c • z) '' S = c • S := rfl
  simpa only [zero_add, hsmul_eq] using inball_affine_similitude hc hset
    (by rw [zero_add]; exact inballCenter_smul hn hlam hc hK) (inradius_smul hc K)

/-- Every $\lambda$-convex lens (`2 ≤ n`, `0 < lam`) has a centrally symmetric `inballTouchSet`. -/
theorem isInballTouchCentral_of_isLambdaLens (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {L : ConvexBody E} (hL : IsLambdaLens lam L) : IsInballTouchCentral L := by
  obtain ⟨o, e, r, hr0, hr, rfl⟩ := (isLambdaLens_iff_exists_lensBody (by omega) hlam).mp hL
  rw [isInballTouchCentral_iff, inballCenter_lensBody hn hlam hr0 hr o e]
  rcases hr.lt_or_eq with hlt | heq
  · rw [inballTouchSet_lensBody_of_lt hn hlam hr0 hr hlt o e]
    rintro x (rfl | rfl) <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    · right; rw [two_smul]; abel
    · left; rw [two_smul]; abel
  · rw [inballTouchSet_lensBody_of_eq hn hlam hr0 hr heq o e]; intro x hx
    rw [Metric.mem_sphere, dist_eq_norm] at hx ⊢
    rwa [show 2 • o - x - o = -(x - o) by rw [two_smul]; abel, norm_neg]

/-! ### Section 3: Lens Inball Symmetries and Polytope Rotational Invariance -/

private lemma exists_det_one_apply_eq_of_norm_eq (hn : 2 ≤ n) {u v : E} (hnorm : ‖u‖ = ‖v‖) :
    ∃ U : E ≃ₗᵢ[ℝ] E, LinearMap.det U.toLinearMap = 1 ∧ U u = v := by
  by_cases huv : u = v
  · exact ⟨1, by rw [LinearIsometryEquiv.one_def]; exact LinearMap.det_id,
      by rw [LinearIsometryEquiv.coe_one, id_eq, huv]⟩
  have hdet {z : E} (hz : z ≠ 0) : LinearMap.det ((ℝ ∙ z)ᗮ.reflection.toLinearMap) = -1 := by
    have h := TauCeti.linearEquiv_det_reflection_orthogonal_singleton hz
    rwa [LinearEquiv.coe_det] at h
  have hv_ne : v ≠ 0 := fun hv0 ↦ huv (by
    rw [hv0, norm_zero, norm_eq_zero] at hnorm; exact hnorm.trans hv0.symm)
  obtain ⟨w, hw, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (ℝ ∙ v)ᗮ) fun hbot ↦ by
    have hfr := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [hbot, finrank_bot, finrank_span_singleton hv_ne, finrank_euclideanSpace_fin] at hfr; omega
  let R₁ : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (u - v))ᗮ.reflection; let R₂ : E ≃ₗᵢ[ℝ] E := (ℝ ∙ w)ᗮ.reflection
  refine ⟨R₂ * R₁, ?_, ?_⟩
  · change LinearMap.det (R₂.toLinearMap ∘ₗ R₁.toLinearMap) = 1
    rw [LinearMap.det_comp, hdet hw_ne, hdet (sub_ne_zero.mpr huv)]; norm_num
  · change R₂ (R₁ u) = v; rw [Submodule.reflection_sub hnorm]
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm] at hw
    exact TauCeti.reflection_orthogonal_singleton_eq_self_of_inner_eq_zero hw

/-- Every $\lambda$-convex lens (`2 ≤ n`, `0 < lam`) has inball symmetries. -/
theorem hasInballSymmetries_of_isLambdaLens (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {L : ConvexBody E} (hL : IsLambdaLens lam L) : HasInballSymmetries L := by
  obtain ⟨o, e, r, hr0, hr, rfl⟩ := (isLambdaLens_iff_exists_lensBody (by omega) hlam).mp hL
  set L := lensBody lam o e r hlam hr0 hr
  have hcent : inballCenter L = o := inballCenter_lensBody hn hlam hr0 hr o e
  obtain ⟨U₀, hU₀_det, hU₀_e⟩ := exists_det_one_apply_eq_of_norm_eq hn
    (u := e.1) (v := -e.1) (by rw [norm_neg])
  have hU₀_ne : U₀ ≠ 1 := fun h1 ↦ by
    have he_eq : e.1 = -e.1 := by rwa [h1, LinearIsometryEquiv.coe_one, id_eq] at hU₀_e
    have h0 : (2 : ℝ) • e.1 = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr he_eq
    have hnorm := norm_eq_of_mem_sphere e
    rw [(smul_eq_zero.mp h0).resolve_left two_ne_zero, norm_zero] at hnorm; norm_num at hnorm
  rcases hr.lt_or_eq with hlt | heq
  · have htouch := inballTouchSet_lensBody_of_lt hn hlam hr0 hr hlt o e
    have hswap1 : o + U₀ (o + r • e.1 - o) = o - r • e.1 := by
      rw [add_sub_cancel_left, map_smul, hU₀_e, smul_neg, ← sub_eq_add_neg]
    have hswap2 : o + U₀ (o - r • e.1 - o) = o + r • e.1 := by
      rw [sub_sub_cancel_left, map_neg, map_smul, hU₀_e, smul_neg, neg_neg]
    have hU₀_mem : U₀ ∈ inballRotationSubgroup L := by
      rw [mem_inballRotationSubgroup, hcent, htouch]; refine ⟨hU₀_det, ?_⟩
      ext z; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hw, hzw⟩ ↦ hw.elim (fun h ↦ Or.inr (hzw.symm.trans (h ▸ hswap1)))
          (fun h ↦ Or.inl (hzw.symm.trans (h ▸ hswap2))),
        fun hz ↦ hz.elim (fun h ↦ ⟨o - r • e.1, Or.inr rfl, h ▸ hswap2⟩)
          (fun h ↦ ⟨o + r • e.1, Or.inl rfl, h ▸ hswap1⟩)⟩
    rw [hasInballSymmetries_iff, hcent, htouch]
    refine ⟨fun hbot ↦ hU₀_ne (Subgroup.mem_bot.mp (hbot ▸ hU₀_mem)), ?_⟩
    rintro x (rfl | rfl) y (rfl | rfl)
    · exact ⟨1, Subgroup.one_mem _, by simp [LinearIsometryEquiv.coe_one]⟩
    · exact ⟨U₀, hU₀_mem, hswap1⟩
    · exact ⟨U₀, hU₀_mem, hswap2⟩
    · exact ⟨1, Subgroup.one_mem _, by simp [LinearIsometryEquiv.coe_one]; abel⟩
  · have htouch := inballTouchSet_lensBody_of_eq hn hlam hr0 hr heq o e
    have hrot_mem {U : E ≃ₗᵢ[ℝ] E} (hdet : LinearMap.det U.toLinearMap = 1) :
        U ∈ inballRotationSubgroup L := by
      rw [mem_inballRotationSubgroup, hcent, htouch]; refine ⟨hdet, ?_⟩
      ext z; simp only [Set.mem_image, Metric.mem_sphere, dist_eq_norm]
      exact ⟨fun ⟨_, hw, hwz⟩ ↦ hwz ▸ by rwa [add_sub_cancel_left, U.norm_map],
        fun hz ↦ ⟨o + U.symm (z - o), by rwa [add_sub_cancel_left, U.symm.norm_map],
          by rw [add_sub_cancel_left, U.apply_symm_apply, add_sub_cancel]⟩⟩
    rw [hasInballSymmetries_iff, hcent, htouch]
    refine ⟨fun hbot ↦ hU₀_ne (Subgroup.mem_bot.mp (hbot ▸ hrot_mem hU₀_det)), fun x hx y hy ↦ ?_⟩
    rw [Metric.mem_sphere, dist_eq_norm] at hx hy
    obtain ⟨U, hU_det, hU_xy⟩ := exists_det_one_apply_eq_of_norm_eq hn (hx.trans hy.symm)
    exact ⟨U, hrot_mem hU_det, by rw [hU_xy, add_sub_cancel]⟩

/-- Every $\lambda$-convex lens `L` (`2 ≤ n`, `0 < lam`) is invariant under every rotation in
`inballRotationSubgroup L` about `inballCenter L`. -/
theorem image_eq_self_of_isLambdaLens_of_mem_inballRotationSubgroup (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {L : ConvexBody E} (hL : IsLambdaLens lam L) {U : E ≃ₗᵢ[ℝ] E}
    (hU : U ∈ inballRotationSubgroup L) :
    (fun x : E ↦ inballCenter L + U (x - inballCenter L)) '' (L : Set E) = (L : Set E) := by
  obtain ⟨o, e, r, hr0, hr, rfl⟩ := (isLambdaLens_iff_exists_lensBody (by omega) hlam).mp hL
  set L := lensBody lam o e r hlam hr0 hr
  have hcent : inballCenter L = o := inballCenter_lensBody hn hlam hr0 hr o e
  let φ : E ≃ᵢ E :=
    (IsometryEquiv.addRight (-o)).trans (U.toIsometryEquiv.trans (IsometryEquiv.addLeft o))
  have hφ : (fun x : E ↦ o + U (x - o)) = ⇑φ := by ext x; simp [φ, sub_eq_add_neg]
  have hφ_ball (v : E) (R : ℝ) :
      (⇑φ) '' Metric.closedBall (o + v) R = Metric.closedBall (o + U v) R := by
    rw [φ.image_closedBall]; simp [φ]
  rw [hcent, hφ]
  rcases hr.lt_or_eq with hlt | heq
  · have hUimg := (mem_inballRotationSubgroup.mp hU).2
    rw [hcent, inballTouchSet_lensBody_of_lt hn hlam hr0 hr hlt o e] at hUimg
    have hmem : o + U (o + r • e.1 - o) ∈ ({o + r • e.1, o - r • e.1} : Set E) :=
      hUimg ▸ ⟨o + r • e.1, Or.inl rfl, rfl⟩
    have hUe : U e.1 = e.1 ∨ U e.1 = -e.1 := by
      simp only [add_sub_cancel_left, map_smul, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      exact hmem.elim (fun h1 ↦ Or.inl (smul_right_injective E hr0.ne' (add_left_cancel h1)))
        fun h2 ↦ Or.inr (smul_right_injective E hr0.ne' (add_left_cancel (a := o)
          (by dsimp only; rw [smul_neg, ← sub_eq_add_neg]; exact h2)))
    set d : ℝ := 1 / lam - r
    rw [coe_lensBody, show o - d • e.1 = o + -(d • e.1) from sub_eq_add_neg _ _,
      Set.image_inter φ.injective, hφ_ball, hφ_ball, map_neg, map_smul]
    rcases hUe with hpos | hneg; · rw [hpos]
    · rw [hneg, smul_neg, neg_neg, inter_comm]
  · have hL_ball : (L : Set E) = Metric.closedBall (o + 0) (1 / lam) := by
      rw [coe_lensBody, heq, sub_self, zero_smul, add_zero, sub_zero, inter_self]
    rw [hL_ball, hφ_ball, map_zero]

/-- **Rotational invariance of an origin-centered $1$-convex polytope determined by $i(K)$**
(`\label{Eq:Symmetry}`). -/
theorem polytope_invariant_of_mem_inballRotationSubgroup {r : ℝ} {K : ConvexBody E}
    (hcent : inballCenter K = 0)
    (hK_eq : (K : Set E) =
      ⋂ u ∈ {u : S₁ | r • u.1 ∈ inballTouchSet K}, Metric.closedBall (-(1 - r) • u.1) 1)
    {U : E ≃ₗᵢ[ℝ] E} (hU : U ∈ inballRotationSubgroup K) :
    K.map U.toLinearIsometry.toContinuousLinearMap = K ∧ U '' (K : Set E) = (K : Set E) := by
  have hsub {V : E ≃ₗᵢ[ℝ] E} (hV : V ∈ inballRotationSubgroup K) :
      (V : E → E) '' (K : Set E) ⊆ (K : Set E) := by
    have hVt : (V : E → E) '' inballTouchSet K = inballTouchSet K := by
      simpa [hcent] using (mem_inballRotationSubgroup.mp hV).2
    rintro _ ⟨x, hx, rfl⟩; rw [hK_eq, Set.mem_iInter₂] at hx ⊢; intro w hw
    let v : S₁ := ⟨V.symm w.1, by simp⟩
    have hv : r • v.1 ∈ inballTouchSet K := by
      change r • V.symm w.1 ∈ inballTouchSet K; rw [← map_smul]
      rcases hVt.symm ▸ hw with ⟨z, hz, hVz⟩; rwa [← hVz, V.symm_apply_apply]
    have hxv := hx v hv; rw [Metric.mem_closedBall, dist_eq_norm] at hxv ⊢
    rwa [show V x - -(1 - r) • w.1 = V (x - -(1 - r) • v.1) by simp [v, map_sub, map_smul],
      V.norm_map]
  have himg : (U : E → E) '' (K : Set E) = (K : Set E) := Subset.antisymm (hsub hU) fun y hy ↦
    ⟨U.symm y, hsub (inv_mem hU) ⟨y, hy, rfl⟩, U.apply_symm_apply y⟩
  exact ⟨SetLike.coe_injective (by rw [ConvexBody.coe_map]; exact himg), himg⟩

/-- For `Q : Finset S₁` and `0 < r < 1`, an origin-centered body `K` of inradius `r` equal to
`⋂ q ∈ Q, closedBall (-(1 - r) • q.1) 1` has `inballTouchSet K = (r • ·) '' Q`. -/
theorem inballTouchSet_iInter_tangentBalls {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {Q : Finset S₁}
    {K : ConvexBody E} (hcent : inballCenter K = 0) (hinr : inradius K = r)
    (hK_eq : (K : Set E) = ⋂ q ∈ Q, Metric.closedBall (-(1 - r) • q.1) 1) :
    inballTouchSet K = (fun q : S₁ ↦ r • q.1) '' (Q : Set S₁) ∧ (K : Set E) =
      ⋂ u ∈ {u : S₁ | r • u.1 ∈ inballTouchSet K}, Metric.closedBall (-(1 - r) • u.1) 1 := by
  have hball_sub : Metric.closedBall (0 : E) r ⊆ (K : Set E) := by
    rw [hK_eq]; intro x hx; simp only [Set.mem_iInter, Metric.mem_closedBall, dist_eq_norm,
      neg_smul, sub_neg_eq_add, sub_zero] at hx ⊢; intro q _
    have hq : ‖(1 - r) • q.1‖ = 1 - r := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr1.le), norm_eq_of_mem_sphere q, mul_one]
    exact (norm_add_le _ _).trans (by linarith)
  have hint_eq : interior (K : Set E) = ⋂ q ∈ Q, Metric.ball (-(1 - r) • q.1) 1 := by
    rw [hK_eq]; change interior (⋂ q ∈ (Q : Set S₁), _) = _
    rw [Q.finite_toSet.interior_biInter]; simp_rw [interior_closedBall _ one_ne_zero]; rfl
  have htouch_dir (u : S₁) : r • u.1 ∈ inballTouchSet K ↔ u ∈ Q := by
    have hru : dist (r • u.1) 0 = r := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere u, mul_one]
    rw [mem_inballTouchSet, hcent, hinr, and_iff_left hru, frontier,
      K.isCompact.isClosed.closure_eq, Set.mem_sdiff,
      and_iff_right (hball_sub (Metric.mem_closedBall.mpr hru.le)), hint_eq, Set.mem_iInter₂]
    push Not; refine ⟨fun ⟨q, hq, hnot⟩ ↦ ?_, fun huQ ↦ ⟨u, huQ, ?_⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm, neg_smul, sub_neg_eq_add, not_lt] at hnot
      have hsq : 1 ≤ ‖r • u.1 + (1 - r) • q.1‖ ^ 2 := by nlinarith
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hr0.le,
        Real.norm_of_nonneg (sub_nonneg.mpr hr1.le), norm_eq_of_mem_sphere u,
        norm_eq_of_mem_sphere q, mul_one, mul_one, real_inner_smul_left,
        real_inner_smul_right] at hsq
      have heq1 : ⟪u.1, q.1⟫ = 1 := le_antisymm
        (by simpa [norm_eq_of_mem_sphere] using real_inner_le_norm u.1 q.1)
        (by nlinarith [show 0 < 2 * r * (1 - r) by positivity])
      exact Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
        (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere q)).mp heq1) ▸ hq
    · rw [Metric.mem_ball, dist_eq_norm, neg_smul, sub_neg_eq_add, ← add_smul, add_sub_cancel,
        one_smul, norm_eq_of_mem_sphere u]; exact lt_irrefl 1
  refine ⟨?_, by rw [hK_eq]; ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, htouch_dir]⟩
  ext x; simp only [Set.mem_image, Finset.mem_coe]
  refine ⟨fun hx ↦ ?_, fun ⟨q, hq, hqx⟩ ↦ hqx ▸ (htouch_dir q).mpr hq⟩
  have hnorm : ‖x‖ = r := by
    have h := (mem_inballTouchSet.mp hx).2; rwa [hcent, hinr, dist_zero_right] at h
  let u : S₁ := ⟨r⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), hnorm,
      inv_mul_cancel₀ hr0.ne']⟩
  exact ⟨u, (htouch_dir u).mp (by rwa [smul_inv_smul₀ hr0.ne']), smul_inv_smul₀ hr0.ne' x⟩

/-! ### Section 4: Radial Lens Profile and Unconditional Reverse Volume Inequality -/

/-- Radial boundary profile of the origin-centered $1$-convex lens of inradius $r \in (0, 1]$. -/
def radialLensProfile (r t : ℝ) : ℝ :=
  -(1 - r) * Real.cos t + Real.sqrt ((1 - r) ^ 2 * Real.cos t ^ 2 + (2 * r - r ^ 2))
/-- Definitional unfolding of `radialLensProfile`. -/
theorem radialLensProfile_def (r t : ℝ) : radialLensProfile r t =
    -(1 - r) * Real.cos t + Real.sqrt ((1 - r) ^ 2 * Real.cos t ^ 2 + (2 * r - r ^ 2)) := by rfl

/-- Positivity bound `r ≤ radialLensProfile r t` for `0 < r ≤ 1`. -/
theorem le_radialLensProfile {r t : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) :
    r ≤ radialLensProfile r t := by
  rw [radialLensProfile_def]; set d : ℝ := 1 - r; set s : ℝ := Real.cos t
  have hsq : (r + d * s) ^ 2 ≤ d ^ 2 * s ^ 2 + (2 * r - r ^ 2) := by
    have hid : (d ^ 2 * s ^ 2 + (2 * r - r ^ 2)) - (r + d * s) ^ 2 = 2 * r * d * (1 - s) := by
      dsimp only [d]; ring
    linarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * r) (sub_nonneg.mpr hr))
      (sub_nonneg.mpr (Real.cos_le_one t))]
  have hle : r + d * s ≤ Real.sqrt (d ^ 2 * s ^ 2 + (2 * r - r ^ 2)) :=
    (le_or_gt (r + d * s) 0).elim (fun h ↦ h.trans (Real.sqrt_nonneg _))
      fun h ↦ (Real.le_sqrt h.le (by nlinarith)).mpr hsq
  linarith
/-- Continuity of `radialLensProfile r`. -/
theorem continuous_radialLensProfile (r : ℝ) : Continuous (radialLensProfile r) := by
  rw [funext (radialLensProfile_def r)]; fun_prop
/-- Strict monotonicity of `radialLensProfile r` on `[0, π]` for `0 < r < 1`. -/
theorem strictMonoOn_radialLensProfile {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    StrictMonoOn (radialLensProfile r) (Icc 0 Real.pi) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hcos : Real.cos t₂ < Real.cos t₁ := Real.strictAntiOn_cos ht₁ ht₂ hlt
  set d : ℝ := 1 - r; set b : ℝ := 2 * r - r ^ 2
  set s₁ : ℝ := Real.cos t₁; set s₂ : ℝ := Real.cos t₂
  have hd : 0 < d := sub_pos.mpr hr1; have hb : 0 < b := by dsimp only [b]; nlinarith
  set S₁_val : ℝ := Real.sqrt (d ^ 2 * s₁ ^ 2 + b); set S₂_val : ℝ := Real.sqrt (d ^ 2 * s₂ ^ 2 + b)
  have hS_gt (s : ℝ) : d * s < Real.sqrt (d ^ 2 * s ^ 2 + b) :=
    (le_or_gt (d * s) 0).elim (fun h ↦ h.trans_lt (Real.sqrt_pos.mpr (by positivity)))
      fun h ↦ (Real.lt_sqrt h.le).mpr (by nlinarith)
  have hid : (S₁_val - S₂_val) * (S₁_val + S₂_val) = d * (s₁ - s₂) * (d * s₁ + d * s₂) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ d ^ 2 * s₁ ^ 2 + b by positivity),
      Real.sq_sqrt (show 0 ≤ d ^ 2 * s₂ ^ 2 + b by positivity)]
  have hdiff : S₁_val - S₂_val < d * (s₁ - s₂) := lt_of_mul_lt_mul_right
    (hid ▸ mul_lt_mul_of_pos_left (by linarith [hS_gt s₁, hS_gt s₂])
      (mul_pos hd (sub_pos.mpr hcos))) (by positivity : 0 ≤ S₁_val + S₂_val)
  rw [radialLensProfile_def, radialLensProfile_def]
  dsimp only [d, b, s₁, s₂, S₁_val, S₂_val] at hdiff ⊢; linarith
/-- Ray characterization of each tangent unit ball (`0 < r ≤ 1`, `0 ≤ c`). -/
theorem smul_mem_tangentBall_iff_le_radialLensProfile {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    (u q : S₁) {c : ℝ} (hc : 0 ≤ c) :
    c • u.1 ∈ Metric.closedBall (-(1 - r) • q.1) 1 ↔
      c ≤ radialLensProfile r (Metric.sphericalDist u q) := by
  set d : ℝ := 1 - r; have hd : 0 ≤ d := sub_nonneg.mpr hr
  set a : ℝ := d * ⟪u.1, q.1⟫; set b : ℝ := 2 * r - r ^ 2
  have hb : 0 < b := by dsimp only [b]; nlinarith
  set S : ℝ := Real.sqrt (a ^ 2 + b); have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = a ^ 2 + b := Real.sq_sqrt (by positivity)
  have hprof : radialLensProfile r (Metric.sphericalDist u q) = -a + S := by
    rw [radialLensProfile_def, Metric.cos_sphericalDist,
      show (1 - r) ^ 2 * ⟪u.1, q.1⟫ ^ 2 + (2 * r - r ^ 2) = a ^ 2 + b by dsimp only [a, b, d]; ring]
    dsimp only [a, d, S]; ring
  rw [hprof, Metric.mem_closedBall, dist_eq_norm, neg_smul, sub_neg_eq_add]
  have hnorm_sq : ‖c • u.1 + d • q.1‖ ^ 2 = (c + a) ^ 2 + (1 - S ^ 2) := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hc, Real.norm_of_nonneg hd,
      norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere q, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right, hS_sq]; dsimp only [a, b, d]; ring
  have ha_le : -S ≤ a := neg_le_iff_add_nonneg.mpr
    (by nlinarith [hS_pos, show a ^ 2 ≤ S ^ 2 from by linarith])
  refine ⟨fun hle ↦ ?_, fun hle ↦ (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by nlinarith)⟩
  nlinarith [norm_nonneg (c • u.1 + d • q.1)]
private lemma smul_mem_iInter_tangentBalls_iff {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) {T : Finset S₁}
    (hT : T.Nonempty) (u : S₁) {c : ℝ} (hc : 0 ≤ c) :
    c • u.1 ∈ (⋂ q ∈ T, Metric.closedBall (-(1 - r) • q.1) 1) ↔
      c ≤ radialLensProfile r (Metric.sphereSetDist T u) := by
  have hmono : MonotoneOn (radialLensProfile r) (Icc 0 Real.pi) := by
    rcases hr.eq_or_lt with rfl | hr1
    · intro a _ b _ _; simp [radialLensProfile_def]
    · exact (strictMonoOn_radialLensProfile hr0 hr1).monotoneOn
  simp only [Set.mem_iInter, smul_mem_tangentBall_iff_le_radialLensProfile hr0 hr u _ hc]
  refine ⟨fun hall ↦ ?_, fun hle q hq ↦ hle.trans (hmono
    ⟨Metric.sphereSetDist_nonneg T u, Metric.sphereSetDist_le_pi T u⟩
    ⟨Metric.sphericalDist_nonneg u q, Metric.sphericalDist_le_pi u q⟩
    (Metric.sphereSetDist_le hq u))⟩
  obtain ⟨q₁, hq₁, hdist₁⟩ := Metric.exists_mem_sphereSetDist_eq hT u
  rw [← hdist₁]; exact hall q₁ hq₁
/-- Exact radial function of an intersection of tangent unit balls over `T : Finset S₁`. -/
theorem radialFun_iInter_tangentBalls {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) {T : Finset S₁}
    (hT : T.Nonempty) (u : S₁) :
    Convex.radialFun (⋂ q ∈ T, Metric.closedBall (-(1 - r) • q.1) 1) u.1 =
      radialLensProfile r (Metric.sphereSetDist T u) := by
  set Lset : Set E := ⋂ q ∈ T, Metric.closedBall (-(1 - r) • q.1) 1; have ⟨q₀, hq₀⟩ := hT
  have hL_cpt : IsCompact Lset := (isCompact_closedBall _ 1).of_isClosed_subset
    (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ Metric.isClosed_closedBall)
    (Set.iInter₂_subset q₀ hq₀)
  have h0_mem : (0 : E) ∈ Lset := by
    simp only [Lset, Set.mem_iInter, Metric.mem_closedBall, dist_zero_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hr)]
    intro q _; rw [norm_eq_of_mem_sphere q, mul_one]; linarith
  have hu_ne : u.1 ≠ 0 := fun h0 ↦ by
    have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this
  have hprof_nn : 0 ≤ radialLensProfile r (Metric.sphereSetDist T u) :=
    hr0.le.trans (le_radialLensProfile hr0 hr)
  refine le_antisymm ((smul_mem_iInter_tangentBalls_iff hr0 hr hT u
      (Convex.radialFun_nonneg Lset u.1)).mp (Convex.radialFun_smul_mem hL_cpt h0_mem hu_ne)) ?_
  rw [← Convex.smul_mem_iff_le_radialFun hL_cpt
    ((convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_closedBall _ _).starConvex h0_mem)
    h0_mem hu_ne hprof_nn]
  exact (smul_mem_iInter_tangentBalls_iff hr0 hr hT u hprof_nn).mpr le_rfl
private lemma intrinsicVolume_self_of_eq_iInter_tangentBalls (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ 1) {T : Finset S₁} (hT : T.Nonempty) {M : ConvexBody E}
    (hM : (M : Set E) = ⋂ q ∈ T, Metric.closedBall (-(1 - r) • q.1) 1) :
    M.intrinsicVolume n = (1 / (n : ℝ)) *
      ∫ u : S₁, (radialLensProfile r (Metric.sphereSetDist T u)) ^ n
        ∂(volume : Measure E).toSphere := by
  have : Nontrivial E := ⟨0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), fun h ↦ by
    have := congrArg norm h; simp at this⟩
  let R : S₁ → ℝ := fun u ↦ radialLensProfile r (Metric.sphereSetDist T u)
  have hm : MeasurableSet (M : Set E) := M.isCompact.isClosed.measurableSet
  let f : E → ℝ := (M : Set E).indicator 1
  have hf_int : Integrable f volume :=
    (integrable_indicator_iff hm).mpr (integrableOn_const M.isCompact.measure_lt_top.ne)
  rw [ConvexBody.intrinsicVolume_self hn, ← MeasureTheory.integral_indicator_one hm,
    TauCeti.integral_eq_integral_toSphere_integral_Ioi f hf_int, finrank_euclideanSpace_fin]
  have hinner (u : S₁) :
      (∫ ρ in Ioi (0 : ℝ), ρ ^ (n - 1) • f (ρ • u.1)) = (1 / (n : ℝ)) * (R u) ^ n := by
    have hcongr : EqOn (fun ρ : ℝ ↦ ρ ^ (n - 1) • f (ρ • u.1))
        ((Ioc (0 : ℝ) (R u)).indicator fun ρ ↦ ρ ^ (n - 1)) (Ioi 0) := fun ρ hρ ↦ by
      have hray : ρ • u.1 ∈ (M : Set E) ↔ ρ ≤ R u := by
        rw [hM]; exact smul_mem_iInter_tangentBalls_iff hr0 hr hT u hρ.le
      dsimp only [f]; by_cases hle : ρ ≤ R u
      · rw [indicator_of_mem (hray.mpr hle), indicator_of_mem (⟨hρ, hle⟩ : ρ ∈ Ioc 0 (R u)),
          Pi.one_apply, smul_eq_mul, mul_one]
      · rw [indicator_of_notMem (mt hray.mp hle),
          indicator_of_notMem (fun h : ρ ∈ Ioc 0 (R u) ↦ hle h.2), smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le (hr0.le.trans (le_radialLensProfile hr0 hr)),
      integral_pow, Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel,
      zero_pow (by omega : n ≠ 0), sub_zero, div_eq_inv_mul, one_div]
  simp_rw [hinner]; rw [integral_const_mul]

private lemma coe_lensBody_zero_eq_iInter_antipodalPair {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 1)
    (e : S₁) : (lensBody 1 0 e r zero_lt_one hr0 hr : Set E) =
      ⋂ q ∈ Metric.antipodalPair e, Metric.closedBall (-(1 - r) • q.1) 1 := by
  ext x; simp only [coe_lensBody, Set.mem_inter_iff, Set.mem_iInter, Metric.mem_antipodalPair,
    forall_eq_or_imp, forall_eq, coe_neg_sphere, smul_neg, neg_neg, neg_smul, zero_add,
    zero_sub, div_one, and_comm]

private lemma reverse_inradius_volume_one (hn : 2 ≤ n) {K L : ConvexBody E}
    (hK : IsLambdaConvexBody 1 K) (hL : IsLambdaLens 1 L) (hinr : inradius K = inradius L) :
    K.intrinsicVolume n ≤ L.intrinsicVolume n ∧
      (K.intrinsicVolume n = L.intrinsicVolume n ↔ IsLambdaLens 1 K) := by
  have hd : 2 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; exact hn
  obtain ⟨hr0, hr_div1⟩ := inradius_pos_and_le_one_div hn zero_lt_one hK
  have hr : inradius K ≤ 1 := by simpa using hr_div1
  obtain ⟨_, _, oL, eL, hL_eq⟩ := exists_lensBody_of_isLambdaLens (by omega) zero_lt_one hL
  set r := inradius K
  have hvadd_lens (o : E) (e : S₁) : lensBody 1 o e r zero_lt_one hr0 hr_div1 =
      o +ᵥ lensBody 1 0 e r zero_lt_one hr0 hr_div1 := by
    apply SetLike.coe_injective
    have himg : o +ᵥ (lensBody 1 0 e r zero_lt_one hr0 hr_div1 : Set E) =
        (IsometryEquiv.addLeft o) '' (lensBody 1 0 e r zero_lt_one hr0 hr_div1 : Set E) := by
      ext x; simp only [Set.mem_vadd_set, Set.mem_image, IsometryEquiv.addLeft_apply, vadd_eq_add]
    rw [ConvexBody.coe_vadd, himg, coe_lensBody, coe_lensBody,
      Set.image_inter (IsometryEquiv.addLeft o).injective,
      (IsometryEquiv.addLeft o).image_closedBall, (IsometryEquiv.addLeft o).image_closedBall]
    simp [sub_eq_add_neg, add_comm]
  let L₀ := lensBody 1 0 eL r zero_lt_one hr0 hr_div1
  have hL_vn : L.intrinsicVolume n = L₀.intrinsicVolume n := by
    have hL_eq' : L = lensBody 1 oL eL r zero_lt_one hr0 hr_div1 := by
      rw [hL_eq]; apply SetLike.coe_injective; simp [coe_lensBody, ← hinr]
    rw [hL_eq', hvadd_lens oL eL, ConvexBody.intrinsicVolume_vadd]
  rcases hr.eq_or_lt with hr_eq1 | hr_lt1
  · obtain ⟨⟨oK, hK_ball⟩, hK_lens⟩ :=
      eq_closedBall_of_inradius_eq_one_div hn zero_lt_one hK (by simpa using hr_eq1)
    have hK_eq : K = oK +ᵥ L₀ := SetLike.coe_injective (by
      rw [hK_ball, ConvexBody.coe_vadd, coe_lensBody]
      ext x; simp [r, hr_eq1, Metric.mem_closedBall, dist_eq_norm])
    have heq : K.intrinsicVolume n = L.intrinsicVolume n := by
      rw [hL_vn, hK_eq, ConvexBody.intrinsicVolume_vadd]
    exact ⟨heq.le, ⟨fun _ ↦ hK_lens, fun _ ↦ heq⟩⟩
  · let hpow : ℝ → ℝ := fun t ↦ (radialLensProfile r t) ^ n
    have hhpow_strict : StrictMonoOn hpow (Icc 0 (Real.pi / 2)) := fun a ha b hb hab ↦
      pow_lt_pow_left₀ (strictMonoOn_radialLensProfile hr0 hr_lt1
        ⟨ha.1, ha.2.trans (by linarith [Real.pi_pos])⟩
        ⟨hb.1, hb.2.trans (by linarith [Real.pi_pos])⟩ hab)
        (hr0.le.trans (le_radialLensProfile hr0 hr)) (by omega)
    have hL₀_vn := intrinsicVolume_self_of_eq_iInter_tangentBalls (by omega) hr0 hr
      (Metric.antipodalPair_nonempty eL) (coe_lensBody_zero_eq_iInter_antipodalPair hr0 hr_div1 eL)
    simp_rw [← Metric.antipodalDist_def] at hL₀_vn
    obtain ⟨_, oK, _, hball⟩ := exists_inscribed_ball (by omega) hK.1
    let K₀ : ConvexBody E := (-oK) +ᵥ K
    have hK₀ : IsLambdaConvexBody 1 K₀ := (isLambdaConvexBody_vadd_iff (-oK) K).mpr hK
    have hball₀ : Metric.closedBall (0 : E) r ⊆ (K₀ : Set E) := fun x hx ↦
      (ConvexBody.coe_vadd (-oK) K).symm ▸ Set.mem_vadd_set.mpr
        ⟨x + oK, hball (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx),
          by simp [vadd_eq_add]⟩
    have hK₀_vn := ConvexBody.intrinsicVolume_vadd n (-oK) K
    obtain ⟨T, hT_fr, hT_ne, _, hT_hemi⟩ := SpaceForm.exists_finset_touching_euclidean (by omega)
      K₀.isCompact hr0 hball₀ ((inradius_vadd (-oK) K).symm.trans (inradius_def K₀))
    have hK₀_sub : (K₀ : Set E) ⊆ ⋂ q ∈ T, Metric.closedBall (-(1 - r) • q.1) 1 := fun x hx ↦
      Set.mem_iInter₂.mpr fun q hq ↦ subset_tangentBall_of_mem_frontier hn hr0 hr hK₀ hball₀
        (by simpa only [zero_add] using hT_fr q hq) hx
    let Ktilde : ConvexBody E :=
      { carrier := ⋂ q ∈ T, Metric.closedBall (-(1 - r) • q.1) 1
        convex' := convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_closedBall _ _
        isCompact' := let ⟨q₀, hq₀⟩ := hT_ne; (isCompact_closedBall _ 1).of_isClosed_subset
          (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ Metric.isClosed_closedBall)
          (Set.iInter₂_subset q₀ hq₀)
        nonempty' := let ⟨x₀, hx₀⟩ := K₀.nonempty; ⟨x₀, hK₀_sub hx₀⟩ }
    have hK₀_le : K₀ ≤ Ktilde := SetLike.coe_subset_coe.mp hK₀_sub
    have hKtilde_vn :=
      intrinsicVolume_self_of_eq_iInter_tangentBalls (by omega) hr0 hr hT_ne (M := Ktilde) rfl
    have hc_pos : 0 < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
    have htilde_le : Ktilde.intrinsicVolume n ≤ L₀.intrinsicVolume n := by
      rw [hKtilde_vn, hL₀_vn]
      exact mul_le_mul_of_nonneg_left (Metric.integral_sphereSetDist_le_antipodalDist hd hT_ne
        hT_hemi eL hhpow_strict.monotoneOn) hc_pos.le
    refine ⟨by rw [← hK₀_vn, hL_vn]
               exact (ConvexBody.intrinsicVolume_mono n hK₀_le).trans htilde_le,
      ⟨fun heq ↦ ?_, fun hKl ↦ ?_⟩⟩
    · have hheq : K₀.intrinsicVolume n = L₀.intrinsicVolume n := by rwa [← hK₀_vn, hL_vn] at heq
      have hK₀_eq : K₀ = Ktilde := by
        by_contra hne
        exact absurd hheq (ne_of_lt ((intrinsicVolume_strictMono_of_ssubset hn (by omega) le_rfl
          (hK₀.1.mono (interior_mono hK₀_sub)) hK₀_le hne).trans_le htilde_le))
      have hv_eq : Ktilde.intrinsicVolume n = L₀.intrinsicVolume n := hK₀_eq ▸ hheq
      rw [hKtilde_vn, hL₀_vn] at hv_eq
      obtain ⟨e', hTe'⟩ := Metric.eq_antipodal_pair_of_integral_sphereSetDist_eq hd hT_ne hT_hemi
        eL hhpow_strict (mul_left_cancel₀ hc_pos.ne' hv_eq)
      have hKtilde_lens : Ktilde = lensBody 1 0 e' r zero_lt_one hr0 hr_div1 :=
        SetLike.coe_injective (by
          change (⋂ q ∈ T, Metric.closedBall (-(1 - r) • q.1) 1) = _
          rw [hTe', ← coe_lensBody_zero_eq_iInter_antipodalPair hr0 hr_div1 e'])
      exact (isLambdaLens_vadd_iff (-oK) K).mp (show IsLambdaLens 1 K₀ by
        rw [hK₀_eq, hKtilde_lens]; exact isLambdaLens_lensBody zero_lt_one hr0 hr_div1 0 e')
    · obtain ⟨_, _, oK', eK, hK_eq⟩ := exists_lensBody_of_isLambdaLens (by omega) zero_lt_one hKl
      have hK0_vn := intrinsicVolume_self_of_eq_iInter_tangentBalls (by omega) hr0 hr
        (Metric.antipodalPair_nonempty eK)
        (coe_lensBody_zero_eq_iInter_antipodalPair hr0 hr_div1 eK)
      simp_rw [← Metric.antipodalDist_def] at hK0_vn
      rw [hL_vn, hK_eq, hvadd_lens oK' eK, ConvexBody.intrinsicVolume_vadd, hK0_vn, hL₀_vn,
        Metric.integral_antipodalDist_eq hd eK hhpow_strict.monotoneOn,
        Metric.integral_antipodalDist_eq hd eL hhpow_strict.monotoneOn]

/-- **Unconditional reverse inradius inequality for volume** ($j = n$ of Theorem C without any
symmetry hypothesis, supplementing Bezdek's volumetric bound). -/
theorem reverse_inradius_volume (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam) {K L : ConvexBody E}
    (hK : IsLambdaConvexBody lam K) (hL : IsLambdaLens lam L) (hinr : inradius K = inradius L) :
    K.intrinsicVolume n ≤ L.intrinsicVolume n ∧
      (K.intrinsicVolume n = L.intrinsicVolume n ↔ IsLambdaLens lam K) := by
  have hK' : IsLambdaConvexBody 1 (lam • K) := (isLambdaConvexBody_smul_self_iff hlam K).mpr hK
  have hL' : IsLambdaLens 1 (lam • L) := by
    simpa only [div_self hlam.ne'] using (isLambdaLens_smul_iff hlam L).mpr hL
  obtain ⟨hle, heq⟩ := reverse_inradius_volume_one hn hK' hL'
    (by rw [inradius_smul hlam K, inradius_smul hlam L, hinr])
  have hpow_pos : 0 < lam ^ n := pow_pos hlam n
  have hK_lens_iff : IsLambdaLens 1 (lam • K) ↔ IsLambdaLens lam K := by
    simpa only [div_self hlam.ne'] using isLambdaLens_smul_iff (lam := lam) hlam K
  rw [ConvexBody.intrinsicVolume_smul (le_rfl : n ≤ n) hlam.le K,
    ConvexBody.intrinsicVolume_smul (le_rfl : n ≤ n) hlam.le L] at hle heq
  exact ⟨(mul_le_mul_iff_right₀ hpow_pos).mp hle,
    (mul_right_inj' hpow_pos.ne').symm.trans (heq.trans hK_lens_iff)⟩
end WithDim

/-! ### Section 5: Non-Vacuity Witness in $\mathbb{R}^2$ -/
section Witnesses

/-- Non-vacuity witness in `ℝ²` instantiating `HasInballSymmetries`, `IsInballTouchCentral`, and
`reverse_inradius_volume` on `lensBody 1 0 e (1 / 2)`. -/
theorem inballSymmetry_finTwo_witness :
    let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
    let L := lensBody 1 0 e (1 / 2) zero_lt_one (by norm_num) (by norm_num)
    let L' := (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) +ᵥ L
    HasInballSymmetries L ∧ IsInballTouchCentral L ∧ inballCenter L = 0 ∧
      inballTouchSet L = {(1 / 2 : ℝ) • e.1, -(1 / 2 : ℝ) • e.1} ∧
      L'.intrinsicVolume 2 ≤ L.intrinsicVolume 2 ∧
      L'.intrinsicVolume 2 = L.intrinsicVolume 2 := by
  intro e L L'
  have hL : IsLambdaLens 1 L := isLambdaLens_lensBody zero_lt_one (by norm_num) (by norm_num) 0 e
  have hL' : IsLambdaLens 1 L' := (isLambdaLens_vadd_iff _ L).mpr hL
  have htouch := inballTouchSet_lensBody_of_lt (by decide) zero_lt_one (by norm_num) (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1 / 1) 0 e
  simp only [zero_add, zero_sub, ← neg_smul] at htouch
  obtain ⟨hle, hiff⟩ := reverse_inradius_volume (by decide) zero_lt_one hL'.1 hL (inradius_vadd _ L)
  exact ⟨hasInballSymmetries_of_isLambdaLens (by decide) zero_lt_one hL,
    isInballTouchCentral_of_isLambdaLens (by decide) zero_lt_one hL,
    inballCenter_lensBody (by decide) zero_lt_one (by norm_num) (by norm_num) 0 e,
    htouch, hle, hiff.mpr hL'⟩

end Witnesses

end Papers.arxiv_2511_11901
end
