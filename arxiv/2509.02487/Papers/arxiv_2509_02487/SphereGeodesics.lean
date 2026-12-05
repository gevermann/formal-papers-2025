module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayur Sawant, Abdelhamid Tayebi,
   "Constrained Stabilization on the n-Sphere with Conic and Star-shaped Constraints",
   arXiv:2509.02487v1, https://arxiv.org/abs/2509.02487v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02487.SphereGeometry

import PaperLib.Geometry.Sphere.Cap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical Geodesics, Star-Shaped Sets, and Radial Projections

This module formalizes spherical geodesics, star-shaped and geodesically strongly convex subsets
of `Metric.sphere (0 : E) 1`, Lemma 1 (`reverse_geodesic_disjoint_interior`), Lemma 7
(`qSet_eq_geodesicSet`), and Section 7.1 Euclidean-to-spherical radial projections for
`arXiv:2509.02487`.

## Main declarations

* `Papers.«arxiv-2509.02487».radialProj`, `Papers.«arxiv-2509.02487».radialProjSphere`,
  `Papers.«arxiv-2509.02487».qSet`, `Papers.«arxiv-2509.02487».geodesicParam`,
  `Papers.«arxiv-2509.02487».geodesicSet`,
  `Papers.«arxiv-2509.02487».secondDeriv_geodesicParam_proj_eq_zero`,
  `Papers.«arxiv-2509.02487».qSet_eq_geodesicSet`: radial projection, geodesics, vanishing
  tangent-projected acceleration, and Lemma 7.
* `Papers.«arxiv-2509.02487».starCenterSet`, `Papers.«arxiv-2509.02487».IsSphereStarShaped`,
  `Papers.«arxiv-2509.02487».IsGeodesicallyStronglyConvex`,
  `Papers.«arxiv-2509.02487».reverse_geodesic_disjoint_interior`,
  `Papers.«arxiv-2509.02487».euclideanStarCenterSet`,
  `Papers.«arxiv-2509.02487».radialProj_euclideanStarCenterSet_subset_starCenterSet`,
  `Papers.«arxiv-2509.02487».exists_mem_starCenterSet_notMem_radialProj_euclideanStarCenterSet`:
  Remark 1, Lemma 1, and Section 7.1.

## Source correspondence

`main.tex` (`arXiv:2509.02487`), Sections 2, 7.1, A.1, A.7:
`\label{geodesic_expression}`, `\label{geodesic_parameterization}` (`geodesicSet`, `geodesicParam`,
`secondDeriv_geodesicParam_proj_eq_zero`), `\label{sigma_set}`, `\label{remark:gs-convex-is-g-star}`
(`starCenterSet`, `IsSphereStarShaped`, `IsGeodesicallyStronglyConvex`),
`\label{lemma:reverse_geodesic_always_stay_outside}` (`reverse_geodesic_disjoint_interior`),
`\label{Q_set_definition}`, `\label{psi_function_definition}`, `\label{lemma:Q_set_is_geodesic}`
(`qSet`, `radialProj`, `radialProjSphere`, `qSet_eq_geodesicSet`), Section 7.1
(`euclideanStarCenterSet`, `radialProj_euclideanStarCenterSet_subset_starCenterSet`).
-/

@[expose] public section

open Metric
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2509_02487

/-! ### Radial Projection, Projected Segments, and Spherical Geodesics -/

section RadialProjectionAndGeodesics
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Ambient radial normalization `ψ(p) = ‖p‖⁻¹ • p`. -/
noncomputable def radialProj (p : E) : E := ‖p‖⁻¹ • p
theorem radialProj_def (p : E) : radialProj p = ‖p‖⁻¹ • p := (rfl)
@[simp, grind =] theorem radialProj_apply (p : E) : radialProj p = ‖p‖⁻¹ • p := (rfl)
theorem norm_radialProj {p : E} (hp : p ≠ 0) : ‖radialProj p‖ = 1 := by
  rw [radialProj_apply, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)]
theorem radialProj_smul_of_pos {p : E} {c : ℝ} (hc : 0 < c) :
    radialProj (c • p) = radialProj p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [radialProj_apply, radialProj_apply, norm_smul, Real.norm_of_nonneg hc.le, mul_inv_rev,
      smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
theorem radialProj_eq_self_of_mem_sphere {x : E} (hx : x ∈ sphere (0 : E) 1) :
    radialProj x = x := by rw [radialProj_apply, mem_sphere_zero_iff_norm.1 hx, inv_one, one_smul]
/-- Radial normalization from nonzero vectors into `sphere (0 : E) 1`. -/
noncomputable def radialProjSphere (p : E) (hp : p ≠ 0) : sphere (0 : E) 1 :=
  ⟨radialProj p, mem_sphere_zero_iff_norm.2 (norm_radialProj hp)⟩
theorem radialProjSphere_def (p : E) (hp : p ≠ 0) :
    radialProjSphere p hp = ⟨radialProj p, mem_sphere_zero_iff_norm.2 (norm_radialProj hp)⟩ := (rfl)
@[simp, grind =] theorem coe_radialProjSphere (p : E) (hp : p ≠ 0) :
    (radialProjSphere p hp : E) = radialProj p := (rfl)
/-- The radial projection `Q(a, b)` of `lineSegment a b`. -/
noncomputable def qSet (a b : E) : Set (sphere (0 : E) 1) :=
  {x : sphere (0 : E) 1 | ∃ p ∈ lineSegment a b, (x : E) = radialProj p}
theorem qSet_def (a b : E) :
    qSet a b = {x : sphere (0 : E) 1 | ∃ p ∈ lineSegment a b, (x : E) = radialProj p} := (rfl)
@[simp, grind =] theorem mem_qSet {a b : E} {x : sphere (0 : E) 1} :
    x ∈ qSet a b ↔ ∃ p ∈ lineSegment a b, (x : E) = radialProj p := Iff.rfl
private lemma inner_Ioo_of_ne {a b : sphere (0 : E) 1} (hab : a ≠ b) (hanb : a ≠ -b) :
    -1 < ⟪(a : E), (b : E)⟫ ∧ ⟪(a : E), (b : E)⟫ < 1 := by
  have ha1 := norm_eq_of_mem_sphere a; have hb1 := norm_eq_of_mem_sphere b
  exact ⟨lt_of_le_of_ne (neg_one_le_real_inner_of_norm_eq_one ha1 hb1) fun h ↦ hanb
    (Subtype.ext ((inner_eq_neg_one_iff_of_norm_eq_one ha1 hb1).1 h.symm)),
    (inner_lt_one_iff_real_of_norm_eq_one ha1 hb1).2 (Subtype.coe_ne_coe.2 hab)⟩
private lemma sin_arccos_inner_pos {a b : sphere (0 : E) 1} (hab : a ≠ b) (hanb : a ≠ -b) :
    0 < Real.sin (Real.arccos ⟪(a : E), (b : E)⟫) :=
  let ⟨h1, h2⟩ := inner_Ioo_of_ne hab hanb
  Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.2 h2) (Real.arccos_lt_pi.2 h1)
/-- Norm identity showing the trigonometric geodesic combination lies on `sphere (0 : E) 1`. -/
theorem norm_geodesicExpr_eq_one {a b : sphere (0 : E) 1} (hab : a ≠ b) (hanb : a ≠ -b) (t : ℝ) :
    let θ := Real.arccos ⟪(a : E), (b : E)⟫
    ‖(Real.sin ((1 - t) * θ) / Real.sin θ) • (a : E) +
        (Real.sin (t * θ) / Real.sin θ) • (b : E)‖ = 1 := by
  obtain ⟨hgt1, hlt1⟩ := inner_Ioo_of_ne hab hanb
  set θ := Real.arccos ⟪(a : E), (b : E)⟫
  have hsin_pos : 0 < Real.sin θ := sin_arccos_inner_pos hab hanb
  have hcos : Real.cos θ = ⟪(a : E), (b : E)⟫ := Real.cos_arccos hgt1.le hlt1.le
  set α := (1 - t) * θ; set β := t * θ
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    norm_eq_of_mem_sphere a, norm_eq_of_mem_sphere b, ← hcos]
  have hnum : Real.sin α ^ 2 + Real.sin β ^ 2 +
      2 * Real.sin α * Real.sin β * Real.cos θ = Real.sin θ ^ 2 := by
    rw [show θ = α + β by simp [α, β]; ring, Real.sin_add, Real.cos_add]
    linear_combination -(Real.sin α ^ 2 * Real.cos_sq_add_sin_sq β) -
      Real.sin β ^ 2 * Real.cos_sq_add_sin_sq α
  dsimp only [α, β] at hnum; field_simp [hsin_pos.ne']; linarith [hnum]

/-- Geodesic parametrization `g(t; a, b)` on `sphere (0 : E) 1`. -/
noncomputable def geodesicParam (a b : sphere (0 : E) 1) (t : ℝ) : sphere (0 : E) 1 := by
  classical exact if h : a ≠ b ∧ a ≠ -b then let θ := Real.arccos ⟪(a : E), (b : E)⟫
    ⟨(Real.sin ((1 - t) * θ) / Real.sin θ) • (a : E) + (Real.sin (t * θ) / Real.sin θ) • (b : E),
      mem_sphere_zero_iff_norm.2 (norm_geodesicExpr_eq_one h.1 h.2 t)⟩
  else if t = 1 then b else a
theorem geodesicParam_def (a b : sphere (0 : E) 1) (t : ℝ) :
    geodesicParam a b t = by
      classical exact if h : a ≠ b ∧ a ≠ -b then let θ := Real.arccos ⟪(a : E), (b : E)⟫
        ⟨(Real.sin ((1 - t) * θ) / Real.sin θ) • (a : E) +
          (Real.sin (t * θ) / Real.sin θ) • (b : E),
          mem_sphere_zero_iff_norm.2 (norm_geodesicExpr_eq_one h.1 h.2 t)⟩
      else if t = 1 then b else a := (rfl)
@[simp] theorem geodesicParam_self (a : sphere (0 : E) 1) (t : ℝ) : geodesicParam a a t = a := by
  classical simp [geodesicParam_def]
theorem coe_geodesicParam_of_ne {a b : sphere (0 : E) 1} (hab : a ≠ b) (hanb : a ≠ -b) (t : ℝ) :
    (geodesicParam a b t : E) =
      (Real.sin ((1 - t) * Real.arccos ⟪(a : E), (b : E)⟫) /
          Real.sin (Real.arccos ⟪(a : E), (b : E)⟫)) • (a : E) +
        (Real.sin (t * Real.arccos ⟪(a : E), (b : E)⟫) /
          Real.sin (Real.arccos ⟪(a : E), (b : E)⟫)) • (b : E) := by
  classical simp [geodesicParam_def, hab, hanb]
@[simp, grind =] theorem geodesicParam_zero (a b : sphere (0 : E) 1) : geodesicParam a b 0 = a := by
  classical by_cases hab : a = b
  · subst hab; simp
  · by_cases hanb : a = -b <;> [simp [geodesicParam_def, hanb]; exact Subtype.ext (by
      simp [coe_geodesicParam_of_ne hab hanb, div_self (sin_arccos_inner_pos hab hanb).ne'])]
@[simp, grind =] theorem geodesicParam_one (a b : sphere (0 : E) 1) : geodesicParam a b 1 = b := by
  classical by_cases hab : a = b
  · subst hab; simp
  · by_cases hanb : a = -b <;> [simp [geodesicParam_def, hanb]; exact Subtype.ext (by
      simp [coe_geodesicParam_of_ne hab hanb, div_self (sin_arccos_inner_pos hab hanb).ne'])]
theorem geodesicParam_one_sub {a b : sphere (0 : E) 1} (hanb : a ≠ -b) (t : ℝ) :
    geodesicParam a b (1 - t) = geodesicParam b a t := by
  by_cases hab : a = b
  · subst hab; simp
  · exact Subtype.ext (by rw [coe_geodesicParam_of_ne hab hanb,
      coe_geodesicParam_of_ne (fun h ↦ hab h.symm) (fun h ↦ hanb (by rw [h, neg_neg])),
      real_inner_comm (b : E), sub_sub_cancel, add_comm])
private lemma hasDerivAt_one_sub_mul (θ t : ℝ) : HasDerivAt (fun s ↦ (1 - s) * θ) (-θ) t := by
  simpa using (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const θ)
private lemma hasDerivAt_mul_const (θ t : ℝ) : HasDerivAt (fun s ↦ s * θ) θ t := by
  simpa using (hasDerivAt_id t).mul_const θ
/-- First derivative of `t ↦ (geodesicParam a b t : E)` when `a ≠ b` and `a ≠ -b`. -/
theorem hasDerivAt_geodesicParam {a b : sphere (0 : E) 1} (hab : a ≠ b) (hanb : a ≠ -b) (t : ℝ) :
    let θ := Real.arccos ⟪(a : E), (b : E)⟫
    HasDerivAt (fun s ↦ (geodesicParam a b s : E))
      ((-θ * Real.cos ((1 - t) * θ) / Real.sin θ) • (a : E) +
        (θ * Real.cos (t * θ) / Real.sin θ) • (b : E)) t := by
  set θ := Real.arccos ⟪(a : E), (b : E)⟫
  rw [show (fun s ↦ (geodesicParam a b s : E)) = fun s ↦
      (Real.sin ((1 - s) * θ) / Real.sin θ) • (a : E) +
        (Real.sin (s * θ) / Real.sin θ) • (b : E) from funext (coe_geodesicParam_of_ne hab hanb)]
  exact ((by convert (hasDerivAt_one_sub_mul θ t).sin.div_const (Real.sin θ) using 1; ring :
      HasDerivAt (fun s ↦ Real.sin ((1 - s) * θ) / Real.sin θ) _ t).smul_const (a : E)).add
    ((by convert (hasDerivAt_mul_const θ t).sin.div_const (Real.sin θ) using 1; ring :
      HasDerivAt (fun s ↦ Real.sin (s * θ) / Real.sin θ) _ t).smul_const (b : E))
/-- For `a ≠ -b`, the ambient geodesic curve satisfies `P(g(t)) g''(t) = 0`. -/
theorem secondDeriv_geodesicParam_proj_eq_zero {a b : sphere (0 : E) 1} (hanb : a ≠ -b) (t : ℝ) :
    sphereProj (geodesicParam a b t : E) (deriv (deriv fun s ↦ (geodesicParam a b s : E)) t) =
      0 := by
  by_cases hab : a = b
  · subst hab; rw [show (fun s : ℝ ↦ (geodesicParam a a s : E)) = fun _ ↦ (a : E) from
      funext fun _ ↦ by simp]; simp [deriv_const]
  · set θ := Real.arccos ⟪(a : E), (b : E)⟫
    have hd1 : HasDerivAt (fun s ↦ -θ * Real.cos ((1 - s) * θ) / Real.sin θ)
        (-(θ ^ 2) * (Real.sin ((1 - t) * θ) / Real.sin θ)) t := by
      convert ((hasDerivAt_one_sub_mul θ t).cos.const_mul (-θ)).div_const (Real.sin θ) using 1; ring
    have hd2 : HasDerivAt (fun s ↦ θ * Real.cos (s * θ) / Real.sin θ)
        (-(θ ^ 2) * (Real.sin (t * θ) / Real.sin θ)) t := by
      convert ((hasDerivAt_mul_const θ t).cos.const_mul θ).div_const (Real.sin θ) using 1; ring
    have hdd : HasDerivAt (deriv fun s ↦ (geodesicParam a b s : E))
        (-(θ ^ 2) • (geodesicParam a b t : E)) t := by
      rw [show (deriv fun s ↦ (geodesicParam a b s : E)) = fun s ↦
          (-θ * Real.cos ((1 - s) * θ) / Real.sin θ) • (a : E) +
            (θ * Real.cos (s * θ) / Real.sin θ) • (b : E) from
          funext fun s ↦ (hasDerivAt_geodesicParam hab hanb s).deriv]
      convert (hd1.smul_const (a : E)).add (hd2.smul_const (b : E)) using 1
      rw [coe_geodesicParam_of_ne hab hanb t, smul_add, smul_smul, smul_smul]
    rw [hdd.deriv, map_smul, sphereProj_self_of_mem (geodesicParam a b t).2, smul_zero]

/-- The geodesic arc `G(a, b) = {g(t; a, b) | t ∈ [0, 1]}`. -/
noncomputable def geodesicSet (a b : sphere (0 : E) 1) : Set (sphere (0 : E) 1) :=
  geodesicParam a b '' Set.Icc 0 1
theorem geodesicSet_def (a b : sphere (0 : E) 1) :
    geodesicSet a b = geodesicParam a b '' Set.Icc 0 1 := (rfl)
@[simp, grind =] theorem mem_geodesicSet {a b x : sphere (0 : E) 1} :
    x ∈ geodesicSet a b ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ geodesicParam a b t = x := by
  simp only [geodesicSet_def, Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨t, ⟨h0, h1⟩, ht⟩ ↦ ⟨t, h0, h1, ht⟩, fun ⟨t, h0, h1, ht⟩ ↦ ⟨t, ⟨h0, h1⟩, ht⟩⟩
theorem left_mem_geodesicSet (a b : sphere (0 : E) 1) : a ∈ geodesicSet a b :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, geodesicParam_zero a b⟩
theorem right_mem_geodesicSet (a b : sphere (0 : E) 1) : b ∈ geodesicSet a b :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, geodesicParam_one a b⟩
@[simp] theorem geodesicSet_self (a : sphere (0 : E) 1) : geodesicSet a a = {a} := by
  ext x; simp only [mem_geodesicSet, geodesicParam_self, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, le_rfl, zero_le_one, h.symm⟩⟩
private lemma geodesicSet_neg_eq (b : sphere (0 : E) 1) : geodesicSet (-b) b = {-b, b} := by
  classical
  have hne : -b ≠ b := fun h ↦ by
    have hs : (2 : ℝ) • (b : E) = 0 := by
      rw [two_smul]; nth_rw 1 [← (coe_neg_sphere b).symm.trans (congrArg Subtype.val h)]
      exact neg_add_cancel _
    have h1 := norm_eq_of_mem_sphere b
    rw [(smul_eq_zero.1 hs).resolve_left two_ne_zero, norm_zero] at h1; exact zero_ne_one h1
  ext x; simp only [mem_geodesicSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, _, _, ht⟩ ↦ ?_, fun h ↦ ?_⟩
  · simp only [geodesicParam_def, hne, ne_eq, not_true_eq_false, and_false, ↓reduceDIte] at ht
    split_ifs at ht <;> simp [← ht]
  · rcases h with rfl | rfl <;> [exact ⟨0, le_rfl, zero_le_one, geodesicParam_zero _ _⟩;
      exact ⟨1, zero_le_one, le_rfl, geodesicParam_one _ _⟩]
theorem geodesicSet_comm (a b : sphere (0 : E) 1) : geodesicSet a b = geodesicSet b a := by
  by_cases hanb : a = -b
  · subst hanb; rw [geodesicSet_neg_eq b, show geodesicSet b (-b) = {b, -b} by
      simpa only [neg_neg] using geodesicSet_neg_eq (-b), Set.pair_comm]
  · ext x; simp only [mem_geodesicSet]
    refine ⟨fun ⟨t, ht0, ht1, ht⟩ ↦ ⟨1 - t, sub_nonneg.2 ht1, sub_le_self _ ht0, ?_⟩,
      fun ⟨t, ht0, ht1, ht⟩ ↦ ⟨1 - t, sub_nonneg.2 ht1, sub_le_self _ ht0, ?_⟩⟩
    · rw [← geodesicParam_one_sub hanb, sub_sub_cancel, ht]
    · rw [← geodesicParam_one_sub (fun h ↦ hanb (by rw [h, neg_neg])), sub_sub_cancel, ht]
/-- For non-antipodal unit vectors `a ≠ -b`, `x ∈ geodesicSet a b` iff `(x : E) ∈ convexCone a b`.
-/
theorem mem_geodesicSet_iff_mem_convexCone {a b : sphere (0 : E) 1} (hanb : a ≠ -b)
    {x : sphere (0 : E) 1} : x ∈ geodesicSet a b ↔ (x : E) ∈ convexCone (a : E) (b : E) := by
  by_cases hab : a = b
  · subst hab; simp only [geodesicSet_self, Set.mem_singleton_iff, mem_convexCone]
    refine ⟨fun h ↦ ⟨1, 0, zero_le_one, le_rfl, by simp [h]⟩, fun ⟨c₁, c₂, h1, h2, hx⟩ ↦ ?_⟩
    have hn : ‖(c₁ + c₂) • (a : E)‖ = 1 := by rw [add_smul, ← hx, norm_eq_of_mem_sphere x]
    rw [norm_smul, norm_eq_of_mem_sphere a, mul_one, Real.norm_of_nonneg (add_nonneg h1 h2)] at hn
    exact Subtype.ext (by rw [hx, ← add_smul, hn, one_smul])
  · obtain ⟨hgt1, hlt1⟩ := inner_Ioo_of_ne hab hanb
    set θ := Real.arccos ⟪(a : E), (b : E)⟫
    have hθ0 : 0 < θ := Real.arccos_pos.2 hlt1
    have hsin_pos : 0 < Real.sin θ := sin_arccos_inner_pos hab hanb
    have hcosθ : Real.cos θ = ⟪(a : E), (b : E)⟫ := Real.cos_arccos hgt1.le hlt1.le
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨t, ht0, ht1, rfl⟩ := mem_geodesicSet.1 hx
      have hle := Real.arccos_le_pi ⟪(a : E), (b : E)⟫
      exact ⟨_, _, div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (sub_nonneg.2 ht1)
        hθ0.le) (by nlinarith)) hsin_pos.le, div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg ht0 hθ0.le) (by nlinarith)) hsin_pos.le, coe_geodesicParam_of_ne hab hanb t⟩
    · obtain ⟨c₁, c₂, h1, h2, hxc⟩ := mem_convexCone.1 hx
      let q : E := (Real.sin θ)⁻¹ • ((b : E) - Real.cos θ • (a : E))
      have haq : ⟪(a : E), q⟫ = 0 := by simp [q, real_inner_smul_right, inner_sub_right, ← hcosθ]
      have hq1 : ‖q‖ = 1 := by
        have hba : ⟪(b : E), (a : E)⟫ = Real.cos θ := by rw [real_inner_comm, ← hcosθ]
        have hsq : ‖(b : E) - Real.cos θ • (a : E)‖ ^ 2 = Real.sin θ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
            sq_abs, norm_eq_of_mem_sphere a, norm_eq_of_mem_sphere b, hba]
          linear_combination -Real.cos_sq_add_sin_sq θ
        rw [norm_smul, (sq_eq_sq₀ (norm_nonneg _) hsin_pos.le).1 hsq,
          Real.norm_of_nonneg (inv_nonneg.2 hsin_pos.le), inv_mul_cancel₀ hsin_pos.ne']
      have hxq : (x : E) = (c₁ + c₂ * Real.cos θ) • (a : E) + (c₂ * Real.sin θ) • q := by
        rw [hxc, show (b : E) = Real.cos θ • (a : E) + Real.sin θ • q by
          simp only [q, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul]; abel]; module
      have hpyth : (c₁ + c₂ * Real.cos θ) ^ 2 + (c₂ * Real.sin θ) ^ 2 = 1 := by
        have h1x : ‖(x : E)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x, one_pow]
        rw [hxq, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, haq, norm_smul,
          norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
          norm_eq_of_mem_sphere a, hq1] at h1x; linarith
      set φ := Real.arccos (c₁ + c₂ * Real.cos θ)
      have hcosφ : Real.cos φ = c₁ + c₂ * Real.cos θ := Real.cos_arccos
        (by nlinarith [sq_nonneg (c₂ * Real.sin θ)]) (by nlinarith [sq_nonneg (c₂ * Real.sin θ)])
      have hsinφ : Real.sin φ = c₂ * Real.sin θ := by
        rw [Real.sin_arccos, show 1 - (c₁ + c₂ * Real.cos θ) ^ 2 = (c₂ * Real.sin θ) ^ 2 by
          linarith, Real.sqrt_sq (mul_nonneg h2 hsin_pos.le)]
      have hφ_le_θ : φ ≤ θ := by
        by_contra! hlt
        have hsn : 0 ≤ Real.sin (θ - φ) := by
          rw [Real.sin_sub, hcosφ, hsinφ, show Real.sin θ * (c₁ + c₂ * Real.cos θ) -
            Real.cos θ * (c₂ * Real.sin θ) = c₁ * Real.sin θ by ring]
          exact mul_nonneg h1 hsin_pos.le
        linarith [Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.2 hlt)
          (by linarith [Real.arccos_le_pi (c₁ + c₂ * Real.cos θ)])]
      refine mem_geodesicSet.2 ⟨φ / θ, div_nonneg (Real.arccos_nonneg _) hθ0.le,
        (div_le_one hθ0).2 hφ_le_θ, Subtype.ext ?_⟩
      rw [coe_geodesicParam_of_ne hab hanb, div_mul_cancel₀ _ hθ0.ne',
        show (1 - φ / θ) * θ = θ - φ by field_simp [hθ0.ne'], Real.sin_sub, hcosφ, hsinφ,
        show (Real.sin θ * (c₁ + c₂ * Real.cos θ) - Real.cos θ * (c₂ * Real.sin θ)) /
          Real.sin θ = c₁ by field_simp [hsin_pos.ne']; ring,
        show c₂ * Real.sin θ / Real.sin θ = c₂ by field_simp [hsin_pos.ne'], ← hxc]
private lemma eq_zero_of_nonneg_comb {a b : sphere (0 : E) 1} (hanb : a ≠ -b)
    {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂) (h0 : r₁ • (a : E) + r₂ • (b : E) = 0) :
    r₁ = 0 ∧ r₂ = 0 := by
  by_contra! hne
  by_cases h20 : r₂ = 0
  · rw [h20, zero_smul, add_zero] at h0; have hn := norm_eq_of_mem_sphere a
    rw [(smul_eq_zero.1 h0).resolve_left (fun h ↦ hne h h20), norm_zero] at hn
    exact absurd hn zero_ne_one
  · have hba : (b : E) = -((r₁ / r₂) • (a : E)) := by
      have h' : r₂ • (b : E) = -(r₁ • (a : E)) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
      simpa [smul_smul, h20, div_eq_inv_mul, neg_smul] using congrArg (r₂⁻¹ • ·) h'
    have hn := norm_eq_of_mem_sphere b
    rw [hba, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg h1 h2),
      norm_eq_of_mem_sphere a, mul_one] at hn
    rw [hn, one_smul] at hba; exact hanb (Subtype.ext (by rw [coe_neg_sphere, hba, neg_neg]))
theorem geodesicSet_subset_of_mem_of_mem {a b x y : sphere (0 : E) 1}
    (hx : x ∈ geodesicSet a b) (hy : y ∈ geodesicSet a b) : geodesicSet x y ⊆ geodesicSet a b := by
  by_cases hanb : a = -b
  · subst hanb; rw [geodesicSet_neg_eq] at hx hy ⊢
    rcases hx with hxb | hxb <;> rcases hy with hyb | hyb <;> rw [hxb, hyb]
    · simp
    · exact (geodesicSet_neg_eq b).subset
    · rw [geodesicSet_comm]; exact (geodesicSet_neg_eq b).subset
    · simp
  · obtain ⟨c₁, c₂, hc1, hc2, hxc⟩ :=
      mem_convexCone.1 ((mem_geodesicSet_iff_mem_convexCone hanb).1 hx)
    obtain ⟨d₁, d₂, hd1, hd2, hyd⟩ :=
      mem_convexCone.1 ((mem_geodesicSet_iff_mem_convexCone hanb).1 hy)
    have hxny : x ≠ -y := fun hxy ↦ by
      have h0 : (c₁ + d₁) • (a : E) + (c₂ + d₂) • (b : E) = 0 := by
        have hsum : (x : E) + (y : E) = 0 := by rw [hxy]; simp
        rw [hxc, hyd] at hsum; simpa [add_smul, add_assoc, add_left_comm, add_comm] using hsum
      obtain ⟨h10, _⟩ := eq_zero_of_nonneg_comb hanb (add_nonneg hc1 hd1) (add_nonneg hc2 hd2) h0
      have hn := norm_eq_of_mem_sphere x
      rw [show (x : E) = 0 by rw [hxc, show c₁ = 0 by linarith, show c₂ = 0 by linarith,
        zero_smul, zero_smul, add_zero], norm_zero] at hn; exact zero_ne_one hn
    intro z hz; obtain ⟨e₁, e₂, he1, he2, hzc⟩ :=
      mem_convexCone.1 ((mem_geodesicSet_iff_mem_convexCone hxny).1 hz)
    refine (mem_geodesicSet_iff_mem_convexCone hanb).2 ⟨e₁ * c₁ + e₂ * d₁, e₁ * c₂ + e₂ * d₂,
      by positivity, by positivity, by rw [hzc, hxc, hyd]; module⟩
theorem geodesicSet_sub_of_mem {a b x : sphere (0 : E) 1} (hx : x ∈ geodesicSet a b) :
    geodesicSet a x ⊆ geodesicSet a b :=
  geodesicSet_subset_of_mem_of_mem (left_mem_geodesicSet a b) hx
private lemma zero_mem_lineSegment_of_radialProj_neg {a b : E} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : radialProj a = -radialProj b) : (0 : E) ∈ lineSegment a b := by
  have hna := norm_pos_iff.2 ha; have hnb := norm_pos_iff.2 hb
  have hvec : ‖b‖ • a + ‖a‖ • b = 0 := by
    have h1 := congrArg (fun v : E ↦ (‖a‖ * ‖b‖) • v) h
    simp only [radialProj_apply, smul_neg, smul_smul] at h1
    rw [show ‖a‖ * ‖b‖ * ‖a‖⁻¹ = ‖b‖ by field_simp [hna.ne'],
      show ‖a‖ * ‖b‖ * ‖b‖⁻¹ = ‖a‖ by field_simp [hnb.ne'], eq_neg_iff_add_eq_zero] at h1
    exact h1
  refine mem_lineSegment.2 ⟨‖a‖ / (‖a‖ + ‖b‖), by positivity,
    (div_le_one (by positivity)).2 (by linarith), ?_⟩
  rw [show 1 - ‖a‖ / (‖a‖ + ‖b‖) = ‖b‖ / (‖a‖ + ‖b‖) by
    field_simp [(by positivity : ‖a‖ + ‖b‖ ≠ 0)]; ring,
    div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, hvec, smul_zero]
/-- **Lemma 7** (`\label{lemma:Q_set_is_geodesic}`): when `0 ∉ lineSegment a b`, `qSet a b` equals
`geodesicSet (radialProjSphere a ha) (radialProjSphere b hb)`. -/
theorem qSet_eq_geodesicSet {a b : E} (h0 : (0 : E) ∉ lineSegment a b)
    (ha : a ≠ 0 := fun h ↦ h0 (h ▸ left_mem_lineSegment a b))
    (hb : b ≠ 0 := fun h ↦ h0 (h ▸ right_mem_lineSegment a b)) :
    geodesicSet (radialProjSphere a ha) (radialProjSphere b hb) = qSet a b := by
  have hna := norm_pos_iff.2 ha; have hnb := norm_pos_iff.2 hb
  have hne_neg : radialProjSphere a ha ≠ -radialProjSphere b hb := fun heq ↦
    h0 (zero_mem_lineSegment_of_radialProj_neg ha hb (by simpa using congrArg Subtype.val heq))
  ext x; rw [mem_geodesicSet_iff_mem_convexCone hne_neg, mem_qSet]; constructor
  · intro hx; obtain ⟨c₁, c₂, hc1, hc2, hxc⟩ := mem_convexCone.1 hx
    simp only [coe_radialProjSphere, radialProj_apply, smul_smul] at hxc
    set d₁ := c₁ * ‖a‖⁻¹; set d₂ := c₂ * ‖b‖⁻¹
    obtain ⟨hd1, hd2⟩ : 0 ≤ d₁ ∧ 0 ≤ d₂ := ⟨by positivity, by positivity⟩
    have hs_pos : 0 < d₁ + d₂ := by
      by_contra! hs0; have hn := norm_eq_of_mem_sphere x
      rw [show (x : E) = 0 by rw [hxc, show d₁ = 0 by linarith, show d₂ = 0 by linarith,
        zero_smul, zero_smul, add_zero], norm_zero] at hn; exact zero_ne_one hn
    set s := d₁ + d₂
    refine ⟨(1 - d₂ / s) • a + (d₂ / s) • b, mem_lineSegment.2 ⟨d₂ / s, div_nonneg hd2 hs_pos.le,
      (div_le_one hs_pos).2 (by linarith), rfl⟩, ?_⟩
    rw [show (1 - d₂ / s) • a + (d₂ / s) • b = s⁻¹ • (x : E) by
      rw [show 1 - d₂ / s = d₁ / s by field_simp [hs_pos.ne']; simp [s], hxc, smul_add,
        smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul],
      radialProj_smul_of_pos (inv_pos.2 hs_pos), radialProj_eq_self_of_mem_sphere x.2]
  · rintro ⟨p, hp, hxp⟩; have hnp := norm_pos_iff.2 (fun h ↦ h0 (h ▸ hp))
    obtain ⟨t, ht0, ht1, rfl⟩ := mem_lineSegment.1 hp
    refine mem_convexCone.2 ⟨(1 - t) * ‖a‖ / ‖(1 - t) • a + t • b‖,
      t * ‖b‖ / ‖(1 - t) • a + t • b‖, by positivity, by positivity, ?_⟩
    rw [hxp, radialProj_apply]; simp only [coe_radialProjSphere, radialProj_apply, smul_smul]
    rw [show (1 - t) * ‖a‖ / ‖(1 - t) • a + t • b‖ * ‖a‖⁻¹ =
        ‖(1 - t) • a + t • b‖⁻¹ * (1 - t) by field_simp [hna.ne', hnp.ne'],
      show t * ‖b‖ / ‖(1 - t) • a + t • b‖ * ‖b‖⁻¹ =
        ‖(1 - t) • a + t • b‖⁻¹ * t by field_simp [hnb.ne', hnp.ne'],
      smul_add, smul_smul, smul_smul]
end RadialProjectionAndGeodesics

/-! ### Star-Shaped Sets, Geodesically Strongly Convex Sets, and Lemma 1 -/

section StarShapedAndLemma1
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private lemma inner_self_eq_one_of_mem {x : E} (hx : x ∈ sphere (0 : E) 1) : ⟪x, x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 hx, one_pow]
/-- The set of star centers `σ(A)` of `A : Set (sphere (0 : E) 1)`. -/
noncomputable def starCenterSet (A : Set (sphere (0 : E) 1)) : Set (sphere (0 : E) 1) :=
  {g ∈ A | -g ∉ A ∧ ∀ x ∈ A, geodesicSet g x ⊆ A}
theorem starCenterSet_def (A : Set (sphere (0 : E) 1)) :
    starCenterSet A = {g ∈ A | -g ∉ A ∧ ∀ x ∈ A, geodesicSet g x ⊆ A} := (rfl)
@[simp, grind =] theorem mem_starCenterSet {A : Set (sphere (0 : E) 1)} {g : sphere (0 : E) 1} :
    g ∈ starCenterSet A ↔ g ∈ A ∧ -g ∉ A ∧ ∀ x ∈ A, geodesicSet g x ⊆ A := Iff.rfl
theorem starCenterSet_subset (A : Set (sphere (0 : E) 1)) : starCenterSet A ⊆ A := fun _ hg ↦ hg.1
/-- Predicate stating that `A : Set (sphere (0 : E) 1)` is star-shaped on `sphere (0 : E) 1`. -/
def IsSphereStarShaped (A : Set (sphere (0 : E) 1)) : Prop := (starCenterSet A).Nonempty
theorem isSphereStarShaped_def (A : Set (sphere (0 : E) 1)) :
    IsSphereStarShaped A ↔ (starCenterSet A).Nonempty := Iff.rfl
@[simp, grind =] theorem isSphereStarShaped_iff {A : Set (sphere (0 : E) 1)} :
    IsSphereStarShaped A ↔ ∃ g ∈ A, -g ∉ A ∧ ∀ x ∈ A, geodesicSet g x ⊆ A := Iff.rfl
/-- Predicate stating that `A : Set (sphere (0 : E) 1)` is geodesically strongly convex. -/
noncomputable def IsGeodesicallyStronglyConvex (A : Set (sphere (0 : E) 1)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ -b ∧ geodesicSet a b ⊆ A
theorem isGeodesicallyStronglyConvex_def (A : Set (sphere (0 : E) 1)) :
    IsGeodesicallyStronglyConvex A ↔ ∀ a ∈ A, ∀ b ∈ A, a ≠ -b ∧ geodesicSet a b ⊆ A := Iff.rfl
@[simp, grind =] theorem isGeodesicallyStronglyConvex_iff {A : Set (sphere (0 : E) 1)} :
    IsGeodesicallyStronglyConvex A ↔ ∀ a ∈ A, ∀ b ∈ A, a ≠ -b ∧ geodesicSet a b ⊆ A := Iff.rfl
/-- **Remark 1 (center identity)**: if `A` is geodesically strongly convex, then `σ(A) = A`. -/
theorem IsGeodesicallyStronglyConvex.starCenterSet_eq {A : Set (sphere (0 : E) 1)}
    (hA : IsGeodesicallyStronglyConvex A) : starCenterSet A = A :=
  Set.Subset.antisymm (starCenterSet_subset A) fun g hg ↦
    ⟨hg, fun hng ↦ (hA g hg (-g) hng).1 (neg_neg g).symm, fun x hx ↦ (hA g hg x hx).2⟩
/-- **Remark 1 (star-shapedness)**: every nonempty geodesically strongly convex set is
star-shaped on `sphere (0 : E) 1`. -/
theorem IsGeodesicallyStronglyConvex.isSphereStarShaped {A : Set (sphere (0 : E) 1)}
    (hA : IsGeodesicallyStronglyConvex A) (hAne : A.Nonempty) : IsSphereStarShaped A := by
  rw [isSphereStarShaped_def, hA.starCenterSet_eq]; exact hAne
private lemma polar_decomp_of_ne {g y : sphere (0 : E) 1} (hyg : y ≠ g) (hyng : y ≠ -g) :
    let θ := Real.arccos ⟪(y : E), (g : E)⟫
    0 < θ ∧ θ < Real.pi ∧ sphereProj (g : E) (y : E) ≠ 0 ∧
      ‖sphereProj (g : E) (y : E)‖ = Real.sin θ ∧
      (y : E) = Real.cos θ • (g : E) + Real.sin θ • radialProj (sphereProj (g : E) (y : E)) := by
  obtain ⟨hgt1, hlt1⟩ := inner_Ioo_of_ne hyg hyng
  set θ := Real.arccos ⟪(y : E), (g : E)⟫
  have hθ0 : 0 < θ := Real.arccos_pos.2 hlt1
  have hθpi : θ < Real.pi := Real.arccos_lt_pi.2 hgt1
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hgy : ⟪(g : E), (y : E)⟫ = Real.cos θ := by
    rw [real_inner_comm, Real.cos_arccos hgt1.le hlt1.le]
  have hnorm : ‖sphereProj (g : E) (y : E)‖ = Real.sin θ := (sq_eq_sq₀ (norm_nonneg _)
    hsin_pos.le).1 (by
      rw [norm_sphereProj_sq g.2, norm_eq_of_mem_sphere y, one_pow, hgy]
      linear_combination -Real.cos_sq_add_sin_sq θ)
  refine ⟨hθ0, hθpi, norm_ne_zero_iff.1 (hnorm ▸ hsin_pos.ne'), hnorm, ?_⟩
  rw [radialProj_apply, hnorm, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, sphereProj_apply,
    hgy]; abel
private lemma reverse_geodesic_coeffs {g x p : sphere (0 : E) 1} (hxg : x ≠ g) (hpx : p ≠ x)
    (hpng : p ≠ -g) (hp_geo : p ∈ geodesicSet x (-g)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ (p : E) = c₁ • (x : E) + c₂ • (-(g : E)) ∧ p ≠ g := by
  obtain ⟨c₁, c₂, hc1, hc2, hpc⟩ := mem_convexCone.1
    ((mem_geodesicSet_iff_mem_convexCone (by simpa only [neg_neg] using hxg)).1 hp_geo)
  have hc1_pos : 0 < c₁ := lt_of_le_of_ne hc1 fun h0 ↦ hpng <| Subtype.ext <| by
    have hn := norm_eq_of_mem_sphere p
    rw [hpc, ← h0, zero_smul, zero_add, norm_smul, Real.norm_of_nonneg hc2,
      norm_eq_of_mem_sphere (-g), mul_one] at hn; rw [hpc, ← h0, zero_smul, zero_add, hn, one_smul]
  have hc2_pos : 0 < c₂ := lt_of_le_of_ne hc2 fun h0 ↦ hpx <| Subtype.ext <| by
    have hn := norm_eq_of_mem_sphere p
    rw [hpc, ← h0, zero_smul, add_zero, norm_smul, Real.norm_of_nonneg hc1,
      norm_eq_of_mem_sphere x, mul_one] at hn; rw [hpc, ← h0, zero_smul, add_zero, hn, one_smul]
  refine ⟨c₁, c₂, hc1_pos, hc2_pos, by simpa [coe_neg_sphere] using hpc, fun hpg ↦ hxg <| ?_⟩
  have hgx : (1 + c₂) • (g : E) = c₁ • (x : E) := by
    have hp' := hpc; rw [hpg, coe_neg_sphere, smul_neg] at hp'
    rw [add_smul, one_smul]; nth_rw 1 [hp']; module
  have hn := congrArg norm hgx
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hc1,
    norm_eq_of_mem_sphere g, norm_eq_of_mem_sphere x, mul_one, mul_one] at hn
  have h1c2 : (1 + c₂) ≠ 0 := by positivity
  exact Subtype.ext <| by
    simpa [smul_smul, inv_mul_cancel₀ hc1_pos.ne', ← hn, inv_mul_cancel₀ h1c2] using
      (congrArg (c₁⁻¹ • ·) hgx).symm
/-- **Lemma 1** (`\label{lemma:reverse_geodesic_always_stay_outside}`): for any `g ∈ σ(A) ∩ A°`
and any boundary point `x ∈ frontier A`, `geodesicSet x (-g)` is disjoint from `interior A`. -/
theorem reverse_geodesic_disjoint_interior {A : Set (sphere (0 : E) 1)}
    {g : sphere (0 : E) 1} (hg : g ∈ starCenterSet A ∩ interior A)
    {x : sphere (0 : E) 1} (hx : x ∈ frontier A) :
    Disjoint (geodesicSet x (-g)) (interior A) := by
  rw [Set.disjoint_left]; intro p hp_geo hp_int
  obtain ⟨⟨_, hng_notMem, hg_star⟩, hg_int⟩ := hg
  have hx_not_int : x ∉ interior A := hx.2
  by_cases hxg_neg : x = -g
  · subst hxg_neg; exact hng_notMem ((by simpa using hp_geo) ▸ interior_subset hp_int)
  have hxg : x ≠ g := fun h ↦ hx_not_int (h ▸ hg_int)
  have hp_ne_ng : p ≠ -g := fun h ↦ hng_notMem (h ▸ interior_subset hp_int)
  obtain ⟨c₁, c₂, hc1_pos, hc2_pos, hpc, hp_ne_g⟩ :=
    reverse_geodesic_coeffs hxg (fun h ↦ hx_not_int (h ▸ hp_int)) hp_ne_ng hp_geo
  obtain ⟨hx0, hxpi, hPx_ne, hPx_norm, _⟩ := polar_decomp_of_ne hxg hxg_neg
  obtain ⟨hp0, hppi, _, hPp_norm, hp_decomp⟩ := polar_decomp_of_ne hp_ne_g hp_ne_ng
  set θx := Real.arccos ⟪(x : E), (g : E)⟫; set θp := Real.arccos ⟪(p : E), (g : E)⟫
  have hPp_eq : sphereProj (g : E) (p : E) = c₁ • sphereProj (g : E) (x : E) := by
    rw [hpc, map_add, map_smul, map_smul, map_neg, sphereProj_self_of_mem g.2]; simp
  have he_eq : radialProj (sphereProj (g : E) (p : E)) =
      radialProj (sphereProj (g : E) (x : E)) := by rw [hPp_eq, radialProj_smul_of_pos hc1_pos]
  have hsin_rel : Real.sin θp = c₁ * Real.sin θx := by
    rw [← hPp_norm, ← hPx_norm, hPp_eq, norm_smul, Real.norm_of_nonneg hc1_pos.le]
  have hcos_rel : Real.cos θp = c₁ * Real.cos θx - c₂ := by
    have h1 := congrArg (⟪·, (g : E)⟫) hpc
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_neg_left,
      inner_self_eq_one_of_mem g.2, ← Real.cos_arccos (inner_Ioo_of_ne hp_ne_g hp_ne_ng).1.le
        (inner_Ioo_of_ne hp_ne_g hp_ne_ng).2.le, ← Real.cos_arccos
        (inner_Ioo_of_ne hxg hxg_neg).1.le (inner_Ioo_of_ne hxg hxg_neg).2.le] at h1; linarith
  have hθx_lt_θp : θx < θp := by
    have hsd : 0 < Real.sin (θp - θx) := by
      rw [Real.sin_sub, hsin_rel, hcos_rel, show c₁ * Real.sin θx * Real.cos θx -
        (c₁ * Real.cos θx - c₂) * Real.sin θx = c₂ * Real.sin θx by ring]
      exact mul_pos hc2_pos (Real.sin_pos_of_pos_of_lt_pi hx0 hxpi)
    by_contra! hle
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.2 hle) (by linarith)]
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.1 (isOpen_interior : IsOpen (interior A))
  let qVec : sphere (0 : E) 1 → E := fun y ↦
    Real.cos θp • (g : E) + Real.sin θp • radialProj (sphereProj (g : E) (y : E))
  have hsp : Continuous fun y : sphere (0 : E) 1 ↦ sphereProj (g : E) (y : E) :=
    (sphereProj (g : E)).continuous.comp continuous_subtype_val
  have hpU : qVec x ∈ U := by
    rw [show qVec x = (p : E) from by simp only [qVec, ← he_eq]; exact hp_decomp.symm]
    rw [← hU_eq] at hp_int; exact hp_int
  refine hx_not_int (mem_interior_iff_mem_nhds.2 ?_)
  filter_upwards [(continuousAt_const.add (continuousAt_const.smul
    (((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hPx_ne)).smul continuousAt_id).comp
      (f := fun y : sphere (0 : E) 1 ↦ sphereProj (g : E) (y : E)) hsp.continuousAt))).eventually
      (hU_open.mem_nhds hpU), (isOpen_compl_singleton.preimage hsp).mem_nhds hPx_ne,
    (Real.continuous_arccos.comp (continuous_subtype_val.inner
      continuous_const)).continuousAt.eventually (gt_mem_nhds hθx_lt_θp)] with y hyU hyPy hy_lt
  have hyPy' : sphereProj (g : E) (y : E) ≠ 0 := by simpa using hyPy
  have hyg : y ≠ g := fun h ↦ hyPy' (by rw [h, sphereProj_self_of_mem g.2])
  have hyng : y ≠ -g := fun h ↦
    hyPy' (by rw [h, coe_neg_sphere, map_neg, sphereProj_self_of_mem g.2, neg_zero])
  obtain ⟨hy0, _, _, _, hy_decomp⟩ := polar_decomp_of_ne hyg hyng
  have hge : ⟪(g : E), radialProj (sphereProj (g : E) (y : E))⟫ = 0 := by
    rw [radialProj_apply, real_inner_smul_right, real_inner_comm,
      inner_sphereProj_self_of_mem g.2, mul_zero]
  let q : sphere (0 : E) 1 := ⟨qVec y, mem_sphere_zero_iff_norm.2 <|
    TauCeti.norm_cos_smul_add_sin_smul g ⟨_, mem_sphere_zero_iff_norm.2 (norm_radialProj hyPy')⟩
      hge θp⟩
  have hgnq : g ≠ -q := fun h ↦ by
    have hdot : ⟪(g : E), (q : E)⟫ = Real.cos θp := by
      change ⟪(g : E), Real.cos θp • (g : E) +
          Real.sin θp • radialProj (sphereProj (g : E) (y : E))⟫ = Real.cos θp
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_self_eq_one_of_mem g.2, hge]; ring
    have hneg1 : 1 = -⟪(g : E), (q : E)⟫ := by
      simpa [inner_self_eq_one_of_mem g.2] using congrArg (⟪(g : E), ·⟫) (congrArg Subtype.val h)
    linarith [Real.cos_arccos (inner_Ioo_of_ne hp_ne_g hp_ne_ng).1.le
      (inner_Ioo_of_ne hp_ne_g hp_ne_ng).2.le ▸ (inner_Ioo_of_ne hp_ne_g hp_ne_ng).1]
  set θy := Real.arccos ⟪(y : E), (g : E)⟫; have hsinθp := Real.sin_pos_of_pos_of_lt_pi hp0 hppi
  dsimp only [Function.comp_apply] at hy_lt
  refine hg_star q (interior_subset (hU_eq ▸ hyU)) ((mem_geodesicSet_iff_mem_convexCone hgnq).2
    ⟨Real.sin (θp - θy) / Real.sin θp, Real.sin θy / Real.sin θp,
      div_nonneg (Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hy_lt) (by
        linarith [Real.arccos_nonneg ⟪(y : E), (g : E)⟫])).le hsinθp.le,
      div_nonneg (Real.sin_pos_of_pos_of_lt_pi hy0 (hy_lt.trans hppi)).le hsinθp.le, ?_⟩)
  have heq_y : Real.sin θp • (y : E) = Real.sin (θp - θy) • (g : E) + Real.sin θy • qVec y := by
    rw [hy_decomp, Real.sin_sub]; simp only [qVec]; module
  change (y : E) = (Real.sin (θp - θy) / Real.sin θp) • (g : E) +
    (Real.sin θy / Real.sin θp) • qVec y
  simpa [smul_add, smul_smul, inv_mul_cancel₀ hsinθp.ne', div_eq_mul_inv, mul_comm] using
    congrArg ((Real.sin θp)⁻¹ • ·) heq_y
end StarShapedAndLemma1

/-! ### Euclidean Star Centers and Section 7.1 Radial Projection -/

section EuclideanProjectionSection71
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Euclidean star-center set `τ(O) = {a ∈ O | ∀ x ∈ O, lineSegment a x ⊆ O}`. -/
def euclideanStarCenterSet (O : Set E) : Set E := {a ∈ O | ∀ x ∈ O, lineSegment a x ⊆ O}
theorem euclideanStarCenterSet_def (O : Set E) :
    euclideanStarCenterSet O = {a ∈ O | ∀ x ∈ O, lineSegment a x ⊆ O} := (rfl)
@[simp, grind =] theorem mem_euclideanStarCenterSet {O : Set E} {a : E} :
    a ∈ euclideanStarCenterSet O ↔ a ∈ O ∧ ∀ x ∈ O, lineSegment a x ⊆ O := Iff.rfl
/-- **Section 7.1**: for any `O : Set E` with `0 ∉ O`, radial projection maps `τ(O)` into
`σ(ψ(O))`. -/
theorem radialProj_euclideanStarCenterSet_subset_starCenterSet {O : Set E} (h0 : (0 : E) ∉ O) :
    Subtype.val ⁻¹' (radialProj '' euclideanStarCenterSet O) ⊆
      starCenterSet (Subtype.val ⁻¹' (radialProj '' O)) := by
  intro g ⟨a, ha, hga⟩; obtain ⟨haO, ha_star⟩ := mem_euclideanStarCenterSet.1 ha
  have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ haO)
  refine mem_starCenterSet.2 ⟨⟨a, haO, hga⟩, ?_, ?_⟩
  · rintro ⟨x, hxO, hxg⟩
    exact h0 (ha_star x hxO (lineSegment_comm x a ▸ zero_mem_lineSegment_of_radialProj_neg
      (fun h ↦ h0 (h ▸ hxO)) ha0 (hxg.trans ((coe_neg_sphere g).trans
        (congrArg Neg.neg hga.symm)))))
  · intro y ⟨x, hxO, hyx⟩
    have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hxO); have hseg := ha_star x hxO
    rw [show g = radialProjSphere a ha0 from Subtype.ext hga.symm,
      show y = radialProjSphere x hx0 from Subtype.ext hyx.symm,
      qSet_eq_geodesicSet (fun h ↦ h0 (hseg h)) ha0 hx0]
    rintro z hz; obtain ⟨p, hp, hzp⟩ := mem_qSet.1 hz; exact ⟨p, hseg hp, hzp.symm⟩
/-- **Erratum witness (Section 7.1, line 739)**: there exists a closed `2`-dimensional star-shaped
set `O ⊆ EuclideanSpace ℝ (Fin 3)` avoiding `0` with `σ(ψ(O))` strictly larger than `ψ(τ(O))`.
-/
theorem exists_mem_starCenterSet_notMem_radialProj_euclideanStarCenterSet :
    ∃ O : Set (EuclideanSpace ℝ (Fin 3)),
      (0 : EuclideanSpace ℝ (Fin 3)) ∉ O ∧ (euclideanStarCenterSet O).Nonempty ∧
        ∃ g ∈ starCenterSet (Subtype.val ⁻¹' (radialProj '' O)),
          g ∉ Subtype.val ⁻¹' (radialProj '' euclideanStarCenterSet O) := by
  let T : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 0 = 1 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 1 + p 2 ≤ 1}
  let R : Set (EuclideanSpace ℝ (Fin 3)) := {p | 1 ≤ p 0 ∧ p 0 ≤ 2 ∧ p 1 = 0 ∧ p 2 = 0}
  let O : Set (EuclideanSpace ℝ (Fin 3)) := T ∪ R
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  have h0O : (0 : EuclideanSpace ℝ (Fin 3)) ∉ O := by
    rintro (h | h) <;> { simp only [T, R, Set.mem_ofPred_eq, PiLp.zero_apply] at h; linarith [h.1] }
  have he1_star : e1 ∈ euclideanStarCenterSet O := by
    refine ⟨Or.inl (by simp [e1, T]), fun x hx z hz ↦ ?_⟩
    obtain ⟨t, ht0, ht1, rfl⟩ := mem_lineSegment.1 hz
    rcases hx with ⟨hx0, _⟩ | ⟨_, _, hx1, hx2⟩
    · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [e1, hx0] <;> nlinarith
    · right; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [e1, hx1, hx2] <;> nlinarith
  have he2_ne : e2 ≠ 0 := fun h ↦ h0O (h ▸ Or.inl (by simp [e2, T]))
  let g2 := radialProjSphere e2 he2_ne
  have hO_eq : (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) ⁻¹' (radialProj '' O) =
      Subtype.val ⁻¹' (radialProj '' T) := by
    refine Set.Subset.antisymm ?_ (Set.preimage_mono (Set.image_mono Set.subset_union_left))
    rintro y ⟨p, hpO, hyp⟩; rcases hpO with hpT | ⟨_, _, hp1, hp2⟩
    · exact ⟨p, hpT, hyp⟩
    · exact ⟨e1, by simp [e1, T], by rw [← hyp, show p = p 0 • e1 from by
        ext i; fin_cases i <;> simp [e1, hp1, hp2], radialProj_smul_of_pos (by linarith)]⟩
  have hT_cvx : IsGeodesicallyStronglyConvex (Subtype.val ⁻¹' (radialProj '' T)) := by
    rintro x ⟨a, haT, hxa⟩ y ⟨b, hbT, hyb⟩
    have ha0 : a ≠ 0 := fun h ↦ h0O (h ▸ Or.inl haT)
    have hb0 : b ≠ 0 := fun h ↦ h0O (h ▸ Or.inl hbT)
    have hseg : lineSegment a b ⊆ T := by
      rintro z hz; obtain ⟨t, ht0, ht1, rfl⟩ := mem_lineSegment.1 hz
      refine ⟨by simp [haT.1, hbT.1], ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] <;> nlinarith [haT.2.1, hbT.2.1, haT.2.2.1, hbT.2.2.1, haT.2.2.2, hbT.2.2.2]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have h0eq := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (congrArg Subtype.val h)
      rw [coe_neg_sphere, PiLp.neg_apply, ← hxa, ← hyb] at h0eq
      have hna := inv_pos.2 (norm_pos_iff.2 ha0); have hnb := inv_pos.2 (norm_pos_iff.2 hb0)
      simp only [radialProj_apply, PiLp.smul_apply, smul_eq_mul, haT.1, hbT.1, mul_one] at h0eq
      linarith
    · rw [show x = radialProjSphere a ha0 from Subtype.ext hxa.symm, show y = radialProjSphere b hb0
        from Subtype.ext hyb.symm, qSet_eq_geodesicSet (fun h ↦ h0O (Or.inl (hseg h))) ha0 hb0]
      rintro z hz; obtain ⟨p, hp, hzp⟩ := mem_qSet.1 hz; exact ⟨p, hseg hp, hzp.symm⟩
  have hg2_star : g2 ∈ starCenterSet (Subtype.val ⁻¹' (radialProj '' O)) := by
    rw [hO_eq, hT_cvx.starCenterSet_eq]; exact ⟨e2, by simp [e2, T], rfl⟩
  have hg2_not : g2 ∉ Subtype.val ⁻¹' (radialProj '' euclideanStarCenterSet O) := by
    rintro ⟨a, ⟨haO, ha_star⟩, hga⟩; have hna := norm_pos_iff.2 (fun h ↦ h0O (h ▸ haO))
    have h1 : ‖a‖⁻¹ * a 1 = ‖e2‖⁻¹ := by
      simpa [g2, e2] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hga
    have haT : a ∈ T := haO.resolve_right fun h ↦ by
      have hp : 0 < ‖a‖⁻¹ * a 1 := h1.symm ▸ inv_pos.2 (norm_pos_iff.2 he2_ne); simp [h.2.2.1] at hp
    have ha0 : ‖a‖⁻¹ = ‖e2‖⁻¹ := by
      simpa [g2, haT.1, e2] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hga
    have ha1 : a 1 = 1 := mul_left_cancel₀ (inv_ne_zero hna.ne') (by rw [h1, ha0, mul_one])
    have ha2 : a 2 = 0 := (mul_eq_zero.1 (show ‖a‖⁻¹ * a 2 = 0 by
      simpa [g2, e2] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hga)).resolve_left
      (inv_ne_zero hna.ne')
    have hm := ha_star ((2 : ℝ) • e1) (Or.inr (by simp [e1, R]))
      (mem_lineSegment.2 ⟨1 / 2, by norm_num, by norm_num, rfl⟩)
    rw [show a = e2 from by ext i; fin_cases i <;> simp [e2, haT.1, ha1, ha2]] at hm
    rcases hm with ⟨h0m, _⟩ | ⟨_, _, h1m, _⟩ <;> { simp [e1, e2] at *; norm_num at * }
  exact ⟨O, h0O, ⟨e1, he1_star⟩, g2, hg2_star, hg2_not⟩
end EuclideanProjectionSection71

end Papers.arxiv_2509_02487
