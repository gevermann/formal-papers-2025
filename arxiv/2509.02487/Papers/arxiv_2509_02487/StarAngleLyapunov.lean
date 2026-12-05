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

public import Papers.arxiv_2509_02487.StarControlAndInvariance

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall

/-!
# Angular Lyapunov-Like Function `Vᵢ(x)` and Boundary Exit Properties

Angular Lyapunov-like function `Vᵢ(x)` (`\label{the_only_positive_semidefinite_function}`),
geodesic loci `Zᵢ` and `Vᵢ` (`\label{set_definition_Vi_Zi}`), Fact 2
(`\label{fact:angle_condition_help}`), Lemma 6 (`\label{lemma:angle_keeps_changing}`), and
Remarks 4–5 (`\label{remark:possibilities}`) on `Metric.sphere (0 : E) 1` for `arXiv:2509.02487`.

## Main declarations

* `Papers.«arxiv-2509.02487».starZSet`, `Papers.«arxiv-2509.02487».starVSet`,
  `Papers.«arxiv-2509.02487».starDomainF`, `Papers.«arxiv-2509.02487».starAngleFunc`,
  `Papers.«arxiv-2509.02487».starAngleWeight`,
  `Papers.«arxiv-2509.02487».starAngleWeight_inner_proj_xd_pos`,
  `Papers.«arxiv-2509.02487».starAngleWeight_inner_proj_g_eq_zero`,
  `Papers.«arxiv-2509.02487».starAngleFunc_wellDefined`,
  `Papers.«arxiv-2509.02487».starAngleFunc_deriv_pos`,
  `Papers.«arxiv-2509.02487».starAngleFunc_deriv_eq_zero`,
  `Papers.«arxiv-2509.02487».star_exit_frontier_finite_time`,
  `Papers.«arxiv-2509.02487».star_enter_starDomainF_from_neg_g`: Fact 2, Lemma 6, and Remarks 4–5.

## Source correspondence

`main.tex` (`arXiv:2509.02487`), Section 5.2 and Appendix A.6:
`\label{set_definition_Vi_Zi}` (`starZSet`, `starVSet`),
`\label{the_only_positive_semidefinite_function}` (`starAngleFunc`),
`\label{fact:angle_condition_help}` (`starAngleWeight_inner_proj_xd_pos`,
`starAngleWeight_inner_proj_g_eq_zero`), `\label{lemma:angle_keeps_changing}`
(`starAngleFunc_wellDefined`, `starAngleFunc_deriv_pos`, `starAngleFunc_deriv_eq_zero`),
`\label{remark:possibilities}` and Remark 5 (`starAngleFunc_mem_Icc`,
`starAngleFunc_eq_neg_one_iff`, `starAngleFunc_eq_one_iff`, `star_exit_frontier_finite_time`,
`star_enter_starDomainF_from_neg_g`).
-/

public section

open Filter Metric Set
open scoped NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2509_02487

/-! ### Angular Lyapunov Function, Fact 2, Lemma 6, and Remarks 4–5 (Appendix A.6) -/

section AngularLyapunov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- Geodesic union `Z_i = G(g_i, -x_d) ∪ G(-g_i, -x_d)` (Eq. (25) / `\label{set_definition_Vi_Zi}`).
-/
@[expose] noncomputable def starZSet (P : StarControlParams E ι) (i : ι) :
    Set (sphere (0 : E) 1) :=
  geodesicSet (P.g i) (-P.xd) ∪ geodesicSet (-P.g i) (-P.xd)

theorem starZSet_def (P : StarControlParams E ι) (i : ι) :
    starZSet P i = geodesicSet (P.g i) (-P.xd) ∪ geodesicSet (-P.g i) (-P.xd) := (rfl)

@[simp, grind =]
theorem mem_starZSet {P : StarControlParams E ι} {i : ι} {x : sphere (0 : E) 1} :
    x ∈ starZSet P i ↔ x ∈ geodesicSet (P.g i) (-P.xd) ∨ x ∈ geodesicSet (-P.g i) (-P.xd) :=
  Iff.rfl

/-- Geodesic union `V_i = G(g_i, x_d) ∪ G(-g_i, x_d)` (Eq. (25) / `\label{set_definition_Vi_Zi}`).
-/
@[expose] noncomputable def starVSet (P : StarControlParams E ι) (i : ι) :
    Set (sphere (0 : E) 1) :=
  geodesicSet (P.g i) P.xd ∪ geodesicSet (-P.g i) P.xd

theorem starVSet_def (P : StarControlParams E ι) (i : ι) :
    starVSet P i = geodesicSet (P.g i) P.xd ∪ geodesicSet (-P.g i) P.xd := (rfl)

@[simp, grind =]
theorem mem_starVSet {P : StarControlParams E ι} {i : ι} {x : sphere (0 : E) 1} :
    x ∈ starVSet P i ↔ x ∈ geodesicSet (P.g i) P.xd ∨ x ∈ geodesicSet (-P.g i) P.xd :=
  Iff.rfl

/-- Domain `F_i = (N_ε(U_i) ∪ M_ε) \ {-g_i}` of the angular Lyapunov-like function `V_i(x)`
(Lemma 6). -/
@[expose] noncomputable def starDomainF (P : StarControlParams E ι) (i : ι) :
    Set (sphere (0 : E) 1) :=
  (pNeighborhood P.ε (P.U i) ∪ erodedFreeSpace P.ε (combinedUnsafeSet P.U)) \ {-P.g i}

theorem starDomainF_def (P : StarControlParams E ι) (i : ι) :
    starDomainF P i =
      (pNeighborhood P.ε (P.U i) ∪ erodedFreeSpace P.ε (combinedUnsafeSet P.U)) \ {-P.g i} := (rfl)

@[simp, grind =]
theorem mem_starDomainF {P : StarControlParams E ι} {i : ι} {x : sphere (0 : E) 1} :
    x ∈ starDomainF P i ↔
      (x ∈ pNeighborhood P.ε (P.U i) ∨ x ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U)) ∧
        x ≠ -P.g i :=
  Iff.rfl

/-- Ambient extension of the angular Lyapunov-like function `V_i(x)` (Eq. (26)) to `E`. -/
@[expose] noncomputable def starAngleFuncAmbient (P : StarControlParams E ι) (i : ι) (x : E) : ℝ :=
  ⟪‖sphereProj (P.g i : E) ((P.xd : E) - (P.g i : E))‖⁻¹ •
      sphereProj (P.g i : E) ((P.xd : E) - (P.g i : E)),
    ‖sphereProj (P.g i : E) (x - (P.g i : E))‖⁻¹ •
      sphereProj (P.g i : E) (x - (P.g i : E))⟫

theorem starAngleFuncAmbient_def (P : StarControlParams E ι) (i : ι) (x : E) :
    starAngleFuncAmbient P i x =
      ⟪‖sphereProj (P.g i : E) ((P.xd : E) - (P.g i : E))‖⁻¹ •
          sphereProj (P.g i : E) ((P.xd : E) - (P.g i : E)),
        ‖sphereProj (P.g i : E) (x - (P.g i : E))‖⁻¹ •
          sphereProj (P.g i : E) (x - (P.g i : E))⟫ := (rfl)

/-- Angular Lyapunov-like function `V_i(x)` on `sphere (0 : E) 1` (Eq. (26)). -/
@[expose] noncomputable def starAngleFunc (P : StarControlParams E ι) (i : ι)
    (x : sphere (0 : E) 1) : ℝ :=
  starAngleFuncAmbient P i (x : E)

theorem starAngleFunc_def (P : StarControlParams E ι) (i : ι) (x : sphere (0 : E) 1) :
    starAngleFunc P i x =
      ⟪‖sphereProj (P.g i : E) ((P.xd : E) - (P.g i : E))‖⁻¹ •
          sphereProj (P.g i : E) ((P.xd : E) - (P.g i : E)),
        ‖sphereProj (P.g i : E) ((x : E) - (P.g i : E))‖⁻¹ •
          sphereProj (P.g i : E) ((x : E) - (P.g i : E))⟫ := (rfl)

@[simp]
theorem starAngleFuncAmbient_coe (P : StarControlParams E ι) (i : ι) (x : sphere (0 : E) 1) :
    starAngleFuncAmbient P i (x : E) = starAngleFunc P i x := (rfl)

private lemma inner_sphereProj_right (x u v : E) :
    ⟪u, sphereProj x v⟫ = ⟪sphereProj x u, v⟫ := (isSymmetric_sphereProj x u v).symm

private lemma inner_proj_g_xd_proj_g (P : StarControlParams E ι) (i : ι) (y : E) :
    ⟪sphereProj (P.g i : E) (P.xd : E), sphereProj (P.g i : E) y⟫ =
      ⟪(P.xd : E), sphereProj (P.g i : E) y⟫ := by
  rw [← inner_sphereProj_right, sphereProj_sphereProj (P.g i).2]

private lemma sphereProj_sub_g_eq (P : StarControlParams E ι) (i : ι) (v : E) :
    sphereProj (P.g i : E) (v - (P.g i : E)) = sphereProj (P.g i : E) v := by
  rw [map_sub, sphereProj_self_of_mem (P.g i).2, sub_zero]

/-- Equivalent inner-product representation `V_i(x) = x_dᵀ P(g_i) x / (‖P(g_i) x_d‖ ‖P(g_i) x‖)`
(Eq. (91)). -/
theorem starAngleFuncAmbient_eq_inner_div (P : StarControlParams E ι) (i : ι) (x : E) :
    starAngleFuncAmbient P i x =
      ⟪(P.xd : E), sphereProj (P.g i : E) x⟫ /
        (‖sphereProj (P.g i : E) (P.xd : E)‖ * ‖sphereProj (P.g i : E) x‖) := by
  simp only [starAngleFuncAmbient, sphereProj_sub_g_eq, real_inner_smul_left, real_inner_smul_right]
  rw [inner_proj_g_xd_proj_g, div_eq_inv_mul, mul_inv]; ring

/-- Equivalent inner-product representation of `starAngleFunc P i x` on `sphere (0 : E) 1`. -/
theorem starAngleFunc_eq_inner_div (P : StarControlParams E ι) (i : ι) (x : sphere (0 : E) 1) :
    starAngleFunc P i x =
      ⟪(P.xd : E), sphereProj (P.g i : E) (x : E)⟫ /
        (‖sphereProj (P.g i : E) (P.xd : E)‖ * ‖sphereProj (P.g i : E) (x : E)‖) :=
  starAngleFuncAmbient_eq_inner_div P i (x : E)

/-- Auxiliary weight vector `w_i(x) = ‖P(g_i)x‖² P(g_i)x_d - (x_dᵀ P(g_i)x) P(g_i)x` from Eq. (94).
-/
@[expose] noncomputable def starAngleWeight (P : StarControlParams E ι) (i : ι)
    (x : sphere (0 : E) 1) : E :=
  ‖sphereProj (P.g i : E) (x : E)‖ ^ 2 • sphereProj (P.g i : E) (P.xd : E) -
    ⟪(P.xd : E), sphereProj (P.g i : E) (x : E)⟫ • sphereProj (P.g i : E) (x : E)

theorem starAngleWeight_def (P : StarControlParams E ι) (i : ι) (x : sphere (0 : E) 1) :
    starAngleWeight P i x =
      ‖sphereProj (P.g i : E) (x : E)‖ ^ 2 • sphereProj (P.g i : E) (P.xd : E) -
        ⟪(P.xd : E), sphereProj (P.g i : E) (x : E)⟫ • sphereProj (P.g i : E) (x : E) := (rfl)

private lemma starAngleWeight_self_proj_g (P : StarControlParams E ι) (i : ι)
    (x : sphere (0 : E) 1) :
    sphereProj (P.g i : E) (starAngleWeight P i x) = starAngleWeight P i x := by
  simp only [starAngleWeight_def, map_sub, map_smul]
  rw [sphereProj_sphereProj (P.g i).2, sphereProj_sphereProj (P.g i).2]

private lemma sphereProj_unit_eq_zero_iff {g y : sphere (0 : E) 1} :
    sphereProj (g : E) (y : E) = 0 ↔ y = g ∨ y = -g := by
  rw [sphereProj_apply_eq_zero_iff g.2]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, ?_⟩
  · have hn : |c| = 1 := by
      have h1 := norm_eq_of_mem_sphere y
      rwa [hc, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere g, mul_one] at h1
    rcases (abs_eq zero_le_one).1 hn with rfl | rfl
    · exact Or.inl (Subtype.ext (by simpa using hc))
    · exact Or.inr (Subtype.ext (by simpa [coe_neg_sphere] using hc))
  · rintro (rfl | rfl) <;> [exact ⟨1, by simp⟩; exact ⟨-1, by simp [coe_neg_sphere]⟩]

/-- **Lemma 6, Claim 1** (`\label{lemma:angle_keeps_changing}`): `P(g_i) x_d ≠ 0` and
`P(g_i) x ≠ 0` for all `x ∈ F_i`, so `V_i(x)` is well-defined on `F_i`. -/
theorem starAngleFunc_wellDefined (P : StarControlParams E ι) (i : ι) :
    sphereProj (P.g i : E) (P.xd : E) ≠ 0 ∧
      ∀ x ∈ starDomainF P i, sphereProj (P.g i : E) (x : E) ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun x hx h ↦ ?_⟩
  · rcases sphereProj_unit_eq_zero_iff.1 h with h1 | h2
    · exact P.g_ne_xd i h1.symm
    · exact P.hg_ne_neg_xd i (neg_eq_iff_eq_neg.1 h2.symm)
  · rcases sphereProj_unit_eq_zero_iff.1 h with h1 | h2
    · subst h1; rcases hx.1 with hN | hM
      · exact hN.2 (P.hg_star i).2
      · have hle := hM.2 (P.g i) (mem_combinedUnsafeSet.2 ⟨i, (P.hg_star i).1.1⟩)
        rw [sphericalSep_self (P.g i).2] at hle; linarith [P.hε_pos]
    · exact hx.2 h2

private lemma inner_starAngleWeight_proj_eq (P : StarControlParams E ι) (i : ι)
    (x : sphere (0 : E) 1) (v : E) :
    ⟪starAngleWeight P i x, sphereProj (x : E) v⟫ =
      ⟪starAngleWeight P i x, sphereProj (P.g i : E) v⟫ := by
  have hw_px : ⟪starAngleWeight P i x, sphereProj (P.g i : E) (x : E)⟫ = 0 := by
    simp only [starAngleWeight_def, inner_sub_left, real_inner_smul_left]
    rw [real_inner_self_eq_norm_sq, ← inner_proj_g_xd_proj_g]; ring
  have h1 : ⟪starAngleWeight P i x, sphereProj (x : E) v⟫ =
      ⟪starAngleWeight P i x, sphereProj (P.g i : E) (sphereProj (x : E) v)⟫ := by
    conv_lhs => rw [← starAngleWeight_self_proj_g P i x, ← inner_sphereProj_right]
  rw [h1, sphereProj_apply (x : E) v, map_sub, map_smul, inner_sub_right, real_inner_smul_right,
    hw_px, mul_zero, sub_zero]

/-- **Fact 2, Claim 2** (`\label{fact:angle_condition_help}`): `w_i(x)ᵀ P(x) g_i = 0` for all
`x ∈ F_i`. -/
theorem starAngleWeight_inner_proj_g_eq_zero (P : StarControlParams E ι) (i : ι)
    {x : sphere (0 : E) 1} (_hx : x ∈ starDomainF P i) :
    ⟪starAngleWeight P i x, sphereProj (x : E) (P.g i : E)⟫ = 0 := by
  rw [inner_starAngleWeight_proj_eq, sphereProj_self_of_mem (P.g i).2, inner_zero_right]

private lemma mem_starZSet_or_starVSet_of_proj_dependent (P : StarControlParams E ι) (i : ι)
    {x : sphere (0 : E) 1} {q : ℝ}
    (hq : sphereProj (P.g i : E) (x : E) = q • sphereProj (P.g i : E) (P.xd : E)) :
    x ∈ starZSet P i ∨ x ∈ starVSet P i := by
  set g := (P.g i : E); set xd := (P.xd : E)
  have hx_eq : (x : E) = (⟪g, (x : E)⟫ - q * ⟪g, xd⟫) • g + q • xd := by
    calc (x : E) = ⟪g, (x : E)⟫ • g + q • (xd - ⟪g, xd⟫ • g) := sub_eq_iff_eq_add'.1 hq
      _ = (⟪g, (x : E)⟫ - q * ⟪g, xd⟫) • g + q • xd := by module
  set a := ⟪g, (x : E)⟫ - q * ⟪g, xd⟫
  rcases le_total 0 q with hq0 | hq0
  · right; rcases le_total 0 a with ha0 | ha0
    · exact Or.inl ((mem_geodesicSet_iff_mem_convexCone (P.hg_ne_neg_xd i)).2
        ⟨a, q, ha0, hq0, hx_eq⟩)
    · exact Or.inr ((mem_geodesicSet_iff_mem_convexCone
        (fun h ↦ P.g_ne_xd i (neg_injective h))).2
        ⟨-a, q, neg_nonneg.2 ha0, hq0, by rw [hx_eq, coe_neg_sphere]; module⟩)
  · left; rcases le_total 0 a with ha0 | ha0
    · exact Or.inl ((mem_geodesicSet_iff_mem_convexCone (by simpa using P.g_ne_xd i)).2
        ⟨a, -q, ha0, neg_nonneg.2 hq0, by rw [hx_eq, coe_neg_sphere]; module⟩)
    · exact Or.inr ((mem_geodesicSet_iff_mem_convexCone
        (fun h ↦ P.hg_ne_neg_xd i (neg_injective h))).2
        ⟨-a, -q, neg_nonneg.2 ha0, neg_nonneg.2 hq0, by
          rw [hx_eq, coe_neg_sphere, coe_neg_sphere]; module⟩)

private lemma eq_smul_of_norm_sq_mul_eq_inner_sq {u v : E} (hu : u ≠ 0)
    (heq : ‖v‖ ^ 2 * ‖u‖ ^ 2 - ⟪u, v⟫ ^ 2 = 0) :
    v = (⟪u, v⟫ / ‖u‖ ^ 2) • u := by
  have hnorm0 : ‖‖u‖ ^ 2 • v - ⟪u, v⟫ • u‖ ^ 2 = 0 := by
    have hcomm : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm u v
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hcomm]
    linear_combination ‖u‖ ^ 2 * heq
  have hv0 : ‖u‖ ^ 2 • v - ⟪u, v⟫ • u = 0 :=
    norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hnorm0)
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  have h1 : v = (‖u‖ ^ 2)⁻¹ • (⟪u, v⟫ • u) := by
    rw [← sub_eq_zero.1 hv0, smul_smul, inv_mul_cancel₀ hu2, one_smul]
  conv_lhs => rw [h1]
  rw [smul_smul, div_eq_inv_mul, mul_comm]

private lemma inner_xd_proj_xd (P : StarControlParams E ι) (i : ι) :
    ⟪(P.xd : E), sphereProj (P.g i : E) (P.xd : E)⟫ =
      ‖sphereProj (P.g i : E) (P.xd : E)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_proj_g_xd_proj_g]

private lemma proj_eq_neg_smul_of_mem_starZSet (P : StarControlParams E ι) (i : ι)
    {x : sphere (0 : E) 1} (hx : x ∈ starDomainF P i) (hz : x ∈ starZSet P i) :
    ∃ c : ℝ, 0 < c ∧
      sphereProj (P.g i : E) (x : E) = (-c) • sphereProj (P.g i : E) (P.xd : E) := by
  have hpx_ne := (starAngleFunc_wellDefined P i).2 x hx
  rcases hz with hg1 | hg2
  · obtain ⟨_, c₂, _, hc2, hxc⟩ := mem_convexCone.1
      ((mem_geodesicSet_iff_mem_convexCone (by simpa using P.g_ne_xd i)).1 hg1)
    rw [coe_neg_sphere] at hxc
    have h := congrArg (sphereProj (P.g i : E)) hxc
    simp only [map_add, map_smul, map_neg, sphereProj_self_of_mem (P.g i).2, smul_zero,
      zero_add] at h
    rw [smul_neg, ← neg_smul] at h
    exact ⟨c₂, lt_of_le_of_ne hc2 fun h0 ↦ hpx_ne (by rw [h, ← h0, neg_zero, zero_smul]), h⟩
  · obtain ⟨_, c₂, _, hc2, hxc⟩ := mem_convexCone.1
      ((mem_geodesicSet_iff_mem_convexCone (fun h ↦ P.hg_ne_neg_xd i (neg_injective h))).1 hg2)
    rw [coe_neg_sphere, coe_neg_sphere] at hxc
    have h := congrArg (sphereProj (P.g i : E)) hxc
    simp only [map_add, map_smul, map_neg, sphereProj_self_of_mem (P.g i).2, neg_zero, smul_zero,
      zero_add] at h
    rw [smul_neg, ← neg_smul] at h
    exact ⟨c₂, lt_of_le_of_ne hc2 fun h0 ↦ hpx_ne (by rw [h, ← h0, neg_zero, zero_smul]), h⟩

private lemma proj_eq_pos_smul_of_mem_starVSet (P : StarControlParams E ι) (i : ι)
    {x : sphere (0 : E) 1} (hx : x ∈ starDomainF P i) (hv : x ∈ starVSet P i) :
    ∃ c : ℝ, 0 < c ∧
      sphereProj (P.g i : E) (x : E) = c • sphereProj (P.g i : E) (P.xd : E) := by
  have hpx_ne := (starAngleFunc_wellDefined P i).2 x hx
  rcases hv with hg1 | hg2
  · obtain ⟨_, c₂, _, hc2, hxc⟩ := mem_convexCone.1
      ((mem_geodesicSet_iff_mem_convexCone (P.hg_ne_neg_xd i)).1 hg1)
    have h := congrArg (sphereProj (P.g i : E)) hxc
    simp only [map_add, map_smul, sphereProj_self_of_mem (P.g i).2, smul_zero, zero_add] at h
    exact ⟨c₂, lt_of_le_of_ne hc2 fun h0 ↦ hpx_ne (by rw [h, ← h0, zero_smul]), h⟩
  · obtain ⟨_, c₂, _, hc2, hxc⟩ := mem_convexCone.1
      ((mem_geodesicSet_iff_mem_convexCone fun h ↦ P.g_ne_xd i (neg_injective h)).1 hg2)
    rw [coe_neg_sphere] at hxc
    have h := congrArg (sphereProj (P.g i : E)) hxc
    simp only [map_add, map_smul, map_neg, sphereProj_self_of_mem (P.g i).2, neg_zero, smul_zero,
      zero_add] at h
    exact ⟨c₂, lt_of_le_of_ne hc2 fun h0 ↦ hpx_ne (by rw [h, ← h0, zero_smul]), h⟩

/-- **Fact 2, Claim 1** (`\label{fact:angle_condition_help}`): `w_i(x)ᵀ P(x) x_d > 0` for all
`x ∈ F_i \ (Z_i ∪ V_i)`. -/
theorem starAngleWeight_inner_proj_xd_pos (P : StarControlParams E ι) (i : ι)
    {x : sphere (0 : E) 1} (hx : x ∈ starDomainF P i \ (starZSet P i ∪ starVSet P i)) :
    0 < ⟪starAngleWeight P i x, sphereProj (x : E) (P.xd : E)⟫ := by
  set px := sphereProj (P.g i : E) (x : E); set pxd := sphereProj (P.g i : E) (P.xd : E)
  have hformula : ⟪starAngleWeight P i x, sphereProj (x : E) (P.xd : E)⟫ =
      ‖px‖ ^ 2 * ‖pxd‖ ^ 2 - ⟪pxd, px⟫ ^ 2 := by
    rw [inner_starAngleWeight_proj_eq, starAngleWeight_def]
    change ⟪‖px‖ ^ 2 • pxd - ⟪(P.xd : E), px⟫ • px, pxd⟫ = _
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      ← inner_proj_g_xd_proj_g, real_inner_comm px pxd]; ring
  rw [hformula]
  have hnonneg : 0 ≤ ‖px‖ ^ 2 * ‖pxd‖ ^ 2 - ⟪pxd, px⟫ ^ 2 := by
    have hsq : ⟪pxd, px⟫ ^ 2 ≤ (‖pxd‖ * ‖px‖) ^ 2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (abs_real_inner_le_norm pxd px)
    nlinarith
  refine lt_of_le_of_ne hnonneg fun heq0 ↦ hx.2 ?_
  exact mem_starZSet_or_starVSet_of_proj_dependent P i
    (eq_smul_of_norm_sq_mul_eq_inner_sq (starAngleFunc_wellDefined P i).1 heq0.symm)

private lemma hasDerivAt_starAngleFuncAmbient_traj (P : StarControlParams E ι) (i : ι)
    {x : ℝ → E} {t : ℝ} (hxt_deriv : HasDerivAt x (starVectorFieldAmbient P (x t)) t)
    {xs : sphere (0 : E) 1} (hxs_eq : x t = (xs : E)) (hxsF : xs ∈ starDomainF P i)
    (hxs_free : xs ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    HasDerivAt (fun s ↦ starAngleFuncAmbient P i (x s))
      (⟪starAngleWeight P i xs, sphereProj (xs : E) (starControl P xs)⟫ /
        (‖sphereProj (P.g i : E) (P.xd : E)‖ * ‖sphereProj (P.g i : E) (xs : E)‖ ^ 3)) t := by
  set g := (P.g i : E); set pxd := sphereProj g (P.xd : E); set px := sphereProj g (xs : E)
  have hpxd_ne := (starAngleFunc_wellDefined P i).1
  have hpx_ne := (starAngleFunc_wellDefined P i).2 xs hxsF
  have hpx_pos : 0 < ‖px‖ := norm_pos_iff.2 hpx_ne
  let v := sphereProj (xs : E) (starControl P xs)
  have hxt_v : HasDerivAt x v t := by
    convert hxt_deriv using 1; rw [hxs_eq, starVectorFieldAmbient_coe P hxs_free]
  let p : ℝ → E := fun s ↦ sphereProj g (x s)
  have hp_t : p t = px := by simp [p, px, hxs_eq]
  have hp_deriv : HasDerivAt p (sphereProj g v) t :=
    (sphereProj g).hasFDerivAt.comp_hasDerivAt t hxt_v
  have hinner_deriv : HasDerivAt (fun s ↦ ⟪p s, p s⟫) (2 * ⟪px, sphereProj g v⟫) t := by
    refine (hp_deriv.inner ℝ hp_deriv).congr_deriv ?_
    rw [hp_t, real_inner_comm (sphereProj g v) px]; ring
  have hnorm_deriv : HasDerivAt (fun s ↦ ‖p s‖) (⟪px, sphereProj g v⟫ / ‖px‖) t := by
    rw [show (fun s ↦ ‖p s‖) = fun s ↦ Real.sqrt ⟪p s, p s⟫ from funext fun s ↦ by
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]]
    convert hinner_deriv.sqrt (by rw [hp_t]; exact inner_self_ne_zero.2 hpx_ne) using 1
    rw [hp_t, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    field_simp [hpx_pos.ne']
  have hinv_deriv : HasDerivAt (fun s ↦ ‖p s‖⁻¹)
      (-(⟪px, sphereProj g v⟫ / ‖px‖) / ‖px‖ ^ 2) t := by
    refine ((hasDerivAt_inv (hp_t ▸ hpx_pos.ne')).comp t hnorm_deriv).congr_deriv ?_
    rw [hp_t]; ring
  have hunit_deriv : HasDerivAt (fun s ↦ ‖p s‖⁻¹ • p s)
      ((-(⟪px, sphereProj g v⟫ / ‖px‖) / ‖px‖ ^ 2) • px + ‖px‖⁻¹ • sphereProj g v) t := by
    convert HasDerivAt.smul hinv_deriv hp_deriv using 1; rw [hp_t, add_comm]
  have hcomp_deriv := (innerSL ℝ (‖pxd‖⁻¹ • pxd)).hasFDerivAt.comp_hasDerivAt t hunit_deriv
  have hfn_eq : (fun s ↦ starAngleFuncAmbient P i (x s)) =
      (innerSL ℝ (‖pxd‖⁻¹ • pxd)) ∘ (fun s ↦ ‖p s‖⁻¹ • p s) :=
    funext fun s ↦ by simp only [Function.comp_apply, starAngleFuncAmbient, sphereProj_sub_g_eq,
      p, g, pxd, innerSL_apply_apply]
  rw [hfn_eq]
  convert hcomp_deriv using 1
  simp only [innerSL_apply_apply]
  have hw_v : ⟪starAngleWeight P i xs, sphereProj g v⟫ = ⟪starAngleWeight P i xs, v⟫ := by
    calc ⟪starAngleWeight P i xs, sphereProj g v⟫
        = ⟪sphereProj (P.g i : E) (starAngleWeight P i xs), v⟫ :=
          (isSymmetric_sphereProj (P.g i : E) (starAngleWeight P i xs) v).symm
      _ = ⟪starAngleWeight P i xs, v⟫ := by rw [starAngleWeight_self_proj_g P i xs]
  rw [← hw_v]
  simp only [starAngleWeight_def, inner_add_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, div_eq_inv_mul, mul_inv, ← inner_proj_g_xd_proj_g]
  field_simp [norm_ne_zero_iff.2 hpxd_ne, hpx_pos.ne']; ring

private lemma inner_starAngleWeight_control (P : StarControlParams E ι) (i : ι)
    {xs : sphere (0 : E) 1} (hxs : xs ∈ starDomainF P i) :
    (xs ∈ pNeighborhood P.ε (P.U i) ∧
      ⟪starAngleWeight P i xs, sphereProj (xs : E) (starControl P xs)⟫ =
        (P.k₁ * (sphericalSetSep xs (P.U i) / P.ε)) *
          ⟪starAngleWeight P i xs, sphereProj (xs : E) (P.xd : E)⟫) ∨
    (xs ∉ pNeighborhood P.ε (P.U i) ∧
      ⟪starAngleWeight P i xs, sphereProj (xs : E) (starControl P xs)⟫ =
        P.k₁ * ⟪starAngleWeight P i xs, sphereProj (xs : E) (P.xd : E)⟫) := by
  by_cases hN : xs ∈ pNeighborhood P.ε (P.U i)
  · left; refine ⟨hN, ?_⟩
    simp only [starControl_eq_of_mem_pNeighborhood P hN, starIndividualControl_def, smul_sub,
      map_sub, map_smul, inner_sub_right, real_inner_smul_right,
      starAngleWeight_inner_proj_g_eq_zero P i hxs, mul_zero, sub_zero, mul_assoc]
  · right; refine ⟨hN, ?_⟩
    have hM := hxs.1.resolve_left hN
    have hctrl : starControl P xs = P.k₁ • (P.xd : E) := by
      classical simp only [starControl_def]; split_ifs with hex
      · set j := Classical.choose hex
        have hsep_eq : sphericalSetSep xs (P.U j) = P.ε :=
          le_antisymm (Classical.choose_spec hex).1.2
            (le_csInf ((P.unsafe_nonempty j).image _) fun _ ⟨a, ha, heq_a⟩ ↦
              heq_a ▸ hM.2 a (mem_combinedUnsafeSet.2 ⟨j, ha⟩))
        simp [starIndividualControl_def, hsep_eq, div_self P.hε_pos.ne']
      · rfl
    rw [hctrl, map_smul, real_inner_smul_right]

private lemma sphericalSetSep_pos_of_notMem (P : StarControlParams E ι) (i : ι)
    {y : sphere (0 : E) 1} (hy : y ∉ P.U i) : 0 < sphericalSetSep y (P.U i) := by
  obtain ⟨r, hr0, hr_ball⟩ := Metric.isOpen_iff.1 (P.hU_closed i).isOpen_compl y hy
  refine lt_of_lt_of_le (by positivity : 0 < r ^ 2 / 2)
    (le_csInf ((P.unsafe_nonempty i).image _) (Set.forall_mem_image.2 fun a ha ↦ ?_))
  rw [sphericalSep_eq_dist_sq_div_two]
  exact div_le_div_of_nonneg_right ((sq_le_sq₀ hr0.le dist_nonneg).2
    (not_lt.1 fun hlt ↦ hr_ball (Metric.mem_ball.2 (dist_comm y a ▸ hlt)) ha)) zero_le_two

private lemma exists_unique_active_near_closure (P : StarControlParams E ι)
    {x : sphere (0 : E) 1} (hx : x ∈ closure (combinedUnsafeSet P.U)) :
    ∃ i : ι, x ∈ P.U i ∧
      ∀ y ∈ openSphericalCap (x : E) (1 - P.ε),
        (y ∈ combinedUnsafeSet P.U ↔ y ∈ P.U i) := by
  have hneU : (combinedUnsafeSet P.U).Nonempty := by
    obtain ⟨y, hy⟩ := (Metric.mem_closure_iff.1 hx) 1 zero_lt_one; exact ⟨y, hy.1⟩
  have hsep0 : sphericalSetSep x (combinedUnsafeSet P.U) = 0 := by
    refine le_antisymm ?_ (sphericalSetSep_nonneg x hneU)
    rw [Metric.mem_closure_iff] at hx
    refine le_of_forall_pos_le_add fun r hr ↦ ?_
    obtain ⟨y, hyU, hxy⟩ := hx (Real.sqrt (2 * r)) (Real.sqrt_pos.2 (mul_pos zero_lt_two hr))
    have hsq : dist x y ^ 2 ≤ 2 * r := by
      rw [← Real.sq_sqrt (mul_nonneg zero_le_two hr.le)]
      exact (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).2 hxy.le
    rw [dist_sq_unitSphere_eq] at hsq
    exact (sphericalSetSep_le_of_mem hyU).trans (by rw [sphericalSep_apply]; linarith)
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hxy₀⟩ := (csInf_lt_iff
    ⟨0, by rintro _ ⟨a, _, rfl⟩; exact sphericalSep_nonneg x.2 a.2⟩
    (hneU.image _)).1 (show sphericalSetSep x (combinedUnsafeSet P.U) < P.ε by
      rw [hsep0]; exact P.hε_pos)
  obtain ⟨i, hi⟩ := mem_combinedUnsafeSet.1 hy₀
  have hxi_dil : x ∈ dilation P.ε (P.U i) :=
    ⟨P.unsafe_nonempty i, (sphericalSetSep_le_of_mem hi).trans hxy₀.le⟩
  have hdisj : ∀ j ≠ i, ∀ b ∈ P.U j, ⟪(x : E), (b : E)⟫ < 1 - P.ε := by
    intro j hji b hb; by_contra! hle
    exact Set.disjoint_left.1
      (disjoint_dilation_of_nonOverlapping P.hnonOverlap P.hε_pos P.hε_delta hji.symm)
      hxi_dil ⟨P.unsafe_nonempty j, (sphericalSetSep_le_of_mem hb).trans
        (by rw [sphericalSep_apply]; linarith)⟩
  have hcap : ∀ y ∈ openSphericalCap (x : E) (1 - P.ε),
      (y ∈ combinedUnsafeSet P.U ↔ y ∈ P.U i) := by
    intro y hy; refine ⟨fun hyU ↦ ?_, fun hyi ↦ mem_combinedUnsafeSet.2 ⟨i, hyi⟩⟩
    obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 hyU
    by_cases hji : j = i
    · rwa [← hji]
    · have h1 := hdisj j hji y hj
      have h2 : 1 - P.ε < ⟪(y : E), (x : E)⟫ := mem_openSphericalCap.1 hy
      rw [real_inner_comm] at h2; linarith
  refine ⟨i, ?_, hcap⟩
  rw [← (P.hU_closed i).closure_eq, Metric.mem_closure_iff]; intro r hr
  obtain ⟨δ', hδ', hsub⟩ := Metric.isOpen_iff.1 (isOpen_openSphericalCap (x : E) (1 - P.ε)) x
    (by simp [mem_openSphericalCap, norm_eq_of_mem_sphere x, P.hε_pos])
  obtain ⟨y, hyU, hxy⟩ := (Metric.mem_closure_iff.1 hx) (min r δ') (lt_min hr hδ')
  exact ⟨y, (hcap y (hsub (Metric.mem_ball.2
    (dist_comm y x ▸ lt_of_lt_of_le hxy (min_le_right _ _))))).1 hyU,
    lt_of_lt_of_le hxy (min_le_left _ _)⟩

private lemma interior_combinedUnsafe_eq_iUnion (P : StarControlParams E ι) :
    interior (combinedUnsafeSet P.U) = ⋃ i, interior (P.U i) := by
  ext x; constructor
  · intro hx
    obtain ⟨i, _, hcap⟩ :=
      exists_unique_active_near_closure P (subset_closure (interior_subset hx))
    refine Set.mem_iUnion.2 ⟨i, mem_interior_iff_mem_nhds.2 ?_⟩
    filter_upwards [isOpen_interior.mem_nhds hx,
      (isOpen_openSphericalCap (x : E) (1 - P.ε)).mem_nhds
        (by simp [mem_openSphericalCap, norm_eq_of_mem_sphere x, P.hε_pos])] with y hy1 hy2
    exact (hcap y hy2).1 (interior_subset hy1)
  · intro hx; obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    exact interior_mono (fun y hy ↦ mem_combinedUnsafeSet.2 ⟨i, hy⟩) hi

private lemma mem_erodedFreeSpace_zero_of_mem_starDomainF (P : StarControlParams E ι) (i : ι)
    {xs : sphere (0 : E) 1} (hxs : xs ∈ starDomainF P i) :
    xs ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) := by
  rcases hxs.1 with hN | hM
  · rw [erodedFreeSpace_zero_eq]; intro hxi
    rw [interior_combinedUnsafe_eq_iUnion P] at hxi
    obtain ⟨j, hUi⟩ := Set.mem_iUnion.1 hxi
    by_cases hji : j = i
    · exact hN.2 (hji ▸ hUi)
    · exact Set.disjoint_left.1
        (disjoint_dilation_of_nonOverlapping P.hnonOverlap P.hε_pos P.hε_delta hji)
        ⟨P.unsafe_nonempty j, (sphericalSetSep_le_of_mem (interior_subset hUi)).trans
          (by rw [sphericalSep_self xs.2]; exact P.hε_pos.le)⟩ hN.1
  · rw [erodedFreeSpace_zero_eq]; exact hM.1

/-- **Lemma 6, Claim 2** (`\label{lemma:angle_keeps_changing}`): along any closed-loop trajectory,
`d/dt V_i(x(t)) > 0` whenever `x(t) ∈ F_i \ (∂U_i ∪ Z_i ∪ V_i)`. -/
theorem starAngleFunc_deriv_pos (P : StarControlParams E ι) (i : ι) {x : ℝ → E}
    (hode : ∀ s ≥ 0, HasDerivAt x (starVectorFieldAmbient P (x s)) s)
    {t : ℝ} (ht : 0 ≤ t)
    (hxt : x t ∈ Subtype.val ''
      (starDomainF P i \ (frontier (P.U i) ∪ starZSet P i ∪ starVSet P i))) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun s ↦ starAngleFuncAmbient P i (x s)) d t := by
  obtain ⟨xs, ⟨hxsF, hxs_not⟩, hxs_eq⟩ := hxt
  have hnot_fr : xs ∉ frontier (P.U i) := fun h ↦ hxs_not (Or.inl (Or.inl h))
  have hnot_ZV : xs ∉ starZSet P i ∪ starVSet P i := fun h ↦
    h.elim (fun hz ↦ hxs_not (Or.inl (Or.inr hz))) (fun hv ↦ hxs_not (Or.inr hv))
  have hw_pos := starAngleWeight_inner_proj_xd_pos P i ⟨hxsF, hnot_ZV⟩
  have hden_pos : 0 < ‖sphereProj (P.g i : E) (P.xd : E)‖ * ‖sphereProj (P.g i : E) (xs : E)‖ ^ 3 :=
    mul_pos (norm_pos_iff.2 (starAngleFunc_wellDefined P i).1)
      (pow_pos (norm_pos_iff.2 ((starAngleFunc_wellDefined P i).2 xs hxsF)) 3)
  refine ⟨_, div_pos ?_ hden_pos,
    hasDerivAt_starAngleFuncAmbient_traj P i (hode t ht) hxs_eq.symm hxsF
      (mem_erodedFreeSpace_zero_of_mem_starDomainF P i hxsF)⟩
  rcases inner_starAngleWeight_control P i hxsF with ⟨hN, heq⟩ | ⟨_, heq⟩
  · rw [heq]
    have hsep_pos := sphericalSetSep_pos_of_notMem P i fun hU ↦ hnot_fr ⟨subset_closure hU, hN.2⟩
    exact mul_pos (mul_pos P.hk₁ (div_pos hsep_pos P.hε_pos)) hw_pos
  · rw [heq]; exact mul_pos P.hk₁ hw_pos

/-- **Lemma 6, Claim 3** (`\label{lemma:angle_keeps_changing}`): along any closed-loop trajectory,
`d/dt V_i(x(t)) = 0` whenever `x(t) ∈ F_i ∩ (∂U_i ∪ Z_i ∪ V_i)`. -/
theorem starAngleFunc_deriv_eq_zero (P : StarControlParams E ι) (i : ι) {x : ℝ → E}
    (hode : ∀ s ≥ 0, HasDerivAt x (starVectorFieldAmbient P (x s)) s)
    {t : ℝ} (ht : 0 ≤ t)
    (hxt : x t ∈ Subtype.val ''
      (starDomainF P i ∩ (frontier (P.U i) ∪ starZSet P i ∪ starVSet P i))) :
    HasDerivAt (fun s ↦ starAngleFuncAmbient P i (x s)) 0 t := by
  obtain ⟨xs, ⟨hxsF, hxs_mem⟩, hxs_eq⟩ := hxt
  have hcol : ∀ {q : ℝ},
      sphereProj (P.g i : E) (xs : E) = q • sphereProj (P.g i : E) (P.xd : E) →
        starAngleWeight P i xs = 0 := fun {q} hq ↦ by
    simp only [starAngleWeight_def, hq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, inner_xd_proj_xd, smul_smul]; module
  have hnum0 : ⟪starAngleWeight P i xs, sphereProj (xs : E) (starControl P xs)⟫ = 0 := by
    rcases hxs_mem with (hfr | hz) | hv
    · rw [starControl_eq_of_mem_frontier P hfr, map_smul, real_inner_smul_right,
        starAngleWeight_inner_proj_g_eq_zero P i hxsF, mul_zero]
    · obtain ⟨c, _, hq⟩ := proj_eq_neg_smul_of_mem_starZSet P i hxsF hz
      rw [hcol hq, inner_zero_left]
    · obtain ⟨c, _, hq⟩ := proj_eq_pos_smul_of_mem_starVSet P i hxsF hv
      rw [hcol hq, inner_zero_left]
  convert hasDerivAt_starAngleFuncAmbient_traj P i (hode t ht) hxs_eq.symm hxsF
    (mem_erodedFreeSpace_zero_of_mem_starDomainF P i hxsF) using 1
  rw [hnum0, zero_div]

/-- **Remark 4 (range bounds)**: for every `x ∈ F_i`, `-1 ≤ V_i(x) ≤ 1`. -/
theorem starAngleFunc_mem_Icc (P : StarControlParams E ι) (i : ι)
    {x : sphere (0 : E) 1} (hx : x ∈ starDomainF P i) :
    starAngleFunc P i x ∈ Icc (-1 : ℝ) 1 := by
  have hpxd_ne := (starAngleFunc_wellDefined P i).1
  have hpx_ne := (starAngleFunc_wellDefined P i).2 x hx
  rw [starAngleFunc_def, sphereProj_sub_g_eq, sphereProj_sub_g_eq, Set.mem_Icc, ← abs_le]
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv, abs_norm,
    abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hpxd_ne),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hpx_ne), mul_one]

/-- **Remark 4 (minimum locus)**: for `x ∈ F_i`, `V_i(x) = -1 ↔ x ∈ Z_i ∩ F_i`. -/
theorem starAngleFunc_eq_neg_one_iff (P : StarControlParams E ι) (i : ι)
    {x : sphere (0 : E) 1} (hx : x ∈ starDomainF P i) :
    starAngleFunc P i x = -1 ↔ x ∈ starZSet P i ∩ starDomainF P i := by
  set px := sphereProj (P.g i : E) (x : E); set pxd := sphereProj (P.g i : E) (P.xd : E)
  have hpxd_ne := (starAngleFunc_wellDefined P i).1
  have hden_pos : 0 < ‖pxd‖ * ‖px‖ :=
    mul_pos (norm_pos_iff.2 hpxd_ne) (norm_pos_iff.2 ((starAngleFunc_wellDefined P i).2 x hx))
  rw [starAngleFunc_eq_inner_div]
  refine ⟨fun h1 ↦ ⟨?_, hx⟩, fun ⟨hz, _⟩ ↦ ?_⟩
  · have hinner : ⟪pxd, px⟫ = -(‖pxd‖ * ‖px‖) := by
      have := (div_eq_iff hden_pos.ne').1 h1; rw [← inner_proj_g_xd_proj_g] at this; linarith
    have hq := eq_smul_of_norm_sq_mul_eq_inner_sq hpxd_ne (by rw [hinner]; ring)
    rw [hinner] at hq
    rcases mem_starZSet_or_starVSet_of_proj_dependent P i hq with hz | hv
    · exact hz
    · exfalso; obtain ⟨c, hc, hpc⟩ := proj_eq_pos_smul_of_mem_starVSet P i hx hv
      have hsc := congrArg (⟪pxd, ·⟫) (hq.symm.trans hpc)
      simp only [real_inner_smul_right] at hsc
      rw [inner_proj_g_xd_proj_g, inner_xd_proj_xd,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hpxd_ne))] at hsc
      nlinarith [pow_pos (norm_pos_iff.2 hpxd_ne) 2]
  · obtain ⟨c, hc_pos, hpc⟩ := proj_eq_neg_smul_of_mem_starZSet P i hx hz
    simp only [hpc, real_inner_smul_right, inner_xd_proj_xd, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos hc_pos]
    field_simp [hc_pos.ne', norm_ne_zero_iff.2 hpxd_ne]

/-- **Remark 4 (maximum locus)**: for `x ∈ F_i`, `V_i(x) = 1 ↔ x ∈ V_i ∩ F_i`. -/
theorem starAngleFunc_eq_one_iff (P : StarControlParams E ι) (i : ι)
    {x : sphere (0 : E) 1} (hx : x ∈ starDomainF P i) :
    starAngleFunc P i x = 1 ↔ x ∈ starVSet P i ∩ starDomainF P i := by
  set px := sphereProj (P.g i : E) (x : E); set pxd := sphereProj (P.g i : E) (P.xd : E)
  have hpxd_ne := (starAngleFunc_wellDefined P i).1
  have hden_pos : 0 < ‖pxd‖ * ‖px‖ :=
    mul_pos (norm_pos_iff.2 hpxd_ne) (norm_pos_iff.2 ((starAngleFunc_wellDefined P i).2 x hx))
  rw [starAngleFunc_eq_inner_div]
  refine ⟨fun h1 ↦ ⟨?_, hx⟩, fun ⟨hv, _⟩ ↦ ?_⟩
  · have hinner : ⟪pxd, px⟫ = ‖pxd‖ * ‖px‖ := by
      have := ((div_eq_iff hden_pos.ne').1 h1).trans (one_mul _)
      rwa [← inner_proj_g_xd_proj_g] at this
    have hq := eq_smul_of_norm_sq_mul_eq_inner_sq hpxd_ne (by rw [hinner]; ring)
    rw [hinner] at hq
    rcases mem_starZSet_or_starVSet_of_proj_dependent P i hq with hz | hv
    · exfalso; obtain ⟨c, hc_pos, hpc⟩ := proj_eq_neg_smul_of_mem_starZSet P i hx hz
      have hsc := congrArg (⟪pxd, ·⟫) (hq.symm.trans hpc)
      simp only [real_inner_smul_right] at hsc
      rw [inner_proj_g_xd_proj_g, inner_xd_proj_xd,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hpxd_ne))] at hsc
      nlinarith [pow_pos (norm_pos_iff.2 hpxd_ne) 2]
    · exact hv
  · obtain ⟨c, hc_pos, hpc⟩ := proj_eq_pos_smul_of_mem_starVSet P i hx hv
    simp only [hpc, real_inner_smul_right, inner_xd_proj_xd, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc_pos]
    field_simp [hc_pos.ne', norm_ne_zero_iff.2 hpxd_ne]

private structure SphereTrajLyap (x : ℝ → E) where
  fn : ℝ → sphere (0 : E) 1
  coe_eq : ∀ {t : ℝ}, 0 ≤ t → (fn t : E) = x t
  cont : ContinuousOn fn (Ici 0)

private noncomputable def mkSphereTrajLyap (P : StarControlParams E ι) {x : ℝ → E}
    (hx0 : x 0 ∈ Subtype.val '' erodedFreeSpace 0 (combinedUnsafeSet P.U))
    (hode : ∀ t ≥ 0, HasDerivAt x (starVectorFieldAmbient P (x t)) t) : SphereTrajLyap x where
  fn t := ⟨x (max t 0), by
    obtain ⟨y, hyF, hy⟩ := star_forwardInvariant_erodedFreeSpace P hx0 hode (max t 0)
      (le_max_right t 0)
    exact hy ▸ y.2⟩
  coe_eq ht := by simp [max_eq_left ht]
  cont := by
    have hcontOn : ContinuousOn x (Ici 0) :=
      fun t (ht : 0 ≤ t) ↦ (hode t ht).continuousAt.continuousWithinAt
    have hcont : Continuous fun t : ℝ ↦ x (max t 0) :=
      (continuousOn_iff_continuous_domRestrict.1 hcontOn).comp
        (Continuous.subtype_mk (continuous_id.max continuous_const) fun t ↦ le_max_right t 0)
    exact (Continuous.subtype_mk hcont _).continuousOn

private noncomputable def lyapMargin (P : StarControlParams E ι) : ℝ :=
  (1 - Real.cos P.δ - P.ε) / 3

private lemma lyapMargin_pos (P : StarControlParams E ι) : 0 < lyapMargin P := by
  unfold lyapMargin; linarith [P.hε_delta]

private lemma eps_add_two_lyapMargin_lt (P : StarControlParams E ι) :
    P.ε + 2 * lyapMargin P < 1 - Real.cos P.δ := by unfold lyapMargin; linarith [P.hε_delta]

private noncomputable def lyapAmbientSep (P : StarControlParams E ι) (i : ι) (x : E) : ℝ :=
  sInf ((fun a : sphere (0 : E) 1 ↦ 1 - ⟪x, (a : E)⟫) '' P.U i)

private lemma starVF_eq_of_mem_unsafe_free (P : StarControlParams E ι) {i : ι}
    {y : sphere (0 : E) 1} (hy : y ∈ P.U i)
    (hy_free : y ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) :
    starVectorFieldAmbient P (y : E) = -(P.k₁ / P.κ) • sphereProj (y : E) (P.g i : E) := by
  have hfr : y ∈ frontier (P.U i) := ⟨subset_closure hy, fun hTi ↦
    (erodedFreeSpace_zero_eq (combinedUnsafeSet P.U) ▸ hy_free)
      (interior_combinedUnsafe_eq_iUnion P ▸ Set.mem_iUnion.2 ⟨i, hTi⟩)⟩
  rw [starVectorFieldAmbient_coe P hy_free, starControl_eq_of_mem_frontier P hfr, map_smul]

/-- **Erratum witness (Section 5.2, Remark 4, line 525)**: if a continuous curve `x` on
`sphere (0 : E) 1` satisfies `x t ∈ frontier (P.U i)` for all `t ∈ Set.Ico t₁ t₂` with `t₁ < t₂`,
then by closure `x t₂ ∈ frontier (P.U i)`; whenever `P.U i` is regular closed
(`P.U i ⊆ closure (interior (P.U i))`, e.g. any conic obstacle), `x t₂` cannot simultaneously lie
in `interior (erodedFreeSpace 0 (combinedUnsafeSet P.U))`. -/
theorem not_mem_interior_erodedFreeSpace_of_Ico_frontier (P : StarControlParams E ι) (i : ι)
    (hreg : P.U i ⊆ closure (interior (P.U i))) {x : ℝ → sphere (0 : E) 1} (hx : Continuous x)
    {t₁ t₂ : ℝ} (ht : t₁ < t₂) (hfr : ∀ t ∈ Ico t₁ t₂, x t ∈ frontier (P.U i)) :
    x t₂ ∈ frontier (P.U i) ∧
      x t₂ ∉ interior (erodedFreeSpace 0 (combinedUnsafeSet P.U)) := by
  have hmem_cl : t₂ ∈ closure (Ico t₁ t₂) := by
    rw [closure_Ico ht.ne]
    exact right_mem_Icc.2 ht.le
  have hxt₂_fr : x t₂ ∈ frontier (P.U i) :=
    isClosed_frontier.closure_subset_iff.2 (Set.image_subset_iff.2 hfr)
      (image_closure_subset_closure_image hx ⟨t₂, hmem_cl, rfl⟩)
  refine ⟨hxt₂_fr, fun hint ↦ ?_⟩
  rw [erodedFreeSpace_zero_eq, interior_compl] at hint
  exact hint (closure_mono (interior_mono (fun w hw ↦ mem_combinedUnsafeSet.2 ⟨i, hw⟩))
    (hreg ((P.hU_closed i).closure_eq ▸ hxt₂_fr.1)))

/-- **Remark 4 (finite-time exit from `∂U_i`)**: any closed-loop trajectory reaching
`frontier (P.U i)` at time `t₁ ≥ 0` cannot remain on `frontier (P.U i)` indefinitely and enters
`interior (erodedFreeSpace 0 (combinedUnsafeSet P.U))` at a strictly later time `t₂ > t₁`. -/
theorem star_exit_frontier_finite_time (P : StarControlParams E ι) (i : ι) {x : ℝ → E}
    (hx0 : x 0 ∈ Subtype.val '' erodedFreeSpace 0 (combinedUnsafeSet P.U))
    (hode : ∀ s ≥ 0, HasDerivAt x (starVectorFieldAmbient P (x s)) s)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hxt₁ : x t₁ ∈ Subtype.val '' frontier (P.U i)) :
    ∃ t₂ : ℝ, t₁ < t₂ ∧
      x t₂ ∈ Subtype.val '' interior (erodedFreeSpace 0 (combinedUnsafeSet P.U)) := by
  have hinv := star_forwardInvariant_erodedFreeSpace P hx0 hode
  let tr := mkSphereTrajLyap P hx0 hode
  have hxs_free : ∀ {t : ℝ}, 0 ≤ t → tr.fn t ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) :=
    fun {t} ht ↦ by
      obtain ⟨y, hyF, hy⟩ := hinv t ht
      rwa [show tr.fn t = y from Subtype.ext ((tr.coe_eq ht).trans hy.symm)]
  by_contra! hno_exit
  have hlocal_stay : ∀ {s : ℝ}, t₁ ≤ s → tr.fn s ∈ frontier (P.U i) →
      ∃ δ > 0, ∀ t ∈ Icc s (s + δ), tr.fn t ∈ P.U i := by
    intro s hs_ge hxs_fr; have hs0 : 0 ≤ s := ht₁.trans hs_ge
    obtain ⟨j, hxs_Uj, hcap⟩ := exists_unique_active_near_closure P
      (subset_closure (mem_combinedUnsafeSet.2 ⟨i, (P.hU_closed i).frontier_subset hxs_fr⟩))
    have hji : j = i := by
      by_contra hne
      exact Set.disjoint_left.1
        (disjoint_dilation_of_nonOverlapping P.hnonOverlap P.hε_pos P.hε_delta hne)
        ⟨P.unsafe_nonempty j, (sphericalSetSep_le_of_mem hxs_Uj).trans
          (by rw [sphericalSep_self (tr.fn s).2]; exact P.hε_pos.le)⟩
        ⟨P.unsafe_nonempty i, (sphericalSetSep_le_of_mem
          ((P.hU_closed i).frontier_subset hxs_fr)).trans
          (by rw [sphericalSep_self (tr.fn s).2]; exact P.hε_pos.le)⟩
    subst hji
    obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.isOpen_iff.1
      ((isOpen_openSphericalCap (tr.fn s : E) (1 - P.ε)).preimage
        (continuousOn_iff_continuous_domRestrict.1 (tr.cont.mono (Ici_subset_Ici.2 hs0))))
      ⟨s, le_rfl⟩ (by simp [mem_openSphericalCap, norm_eq_of_mem_sphere (tr.fn s), P.hε_pos])
    refine ⟨δ / 2, half_pos hδ0, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · exact hxs_Uj
    · by_contra hnotU; have ht0 : 0 ≤ t := hs0.trans ht.1
      have ht_cap : tr.fn t ∈ openSphericalCap (tr.fn s : E) (1 - P.ε) :=
        hδ_sub (show dist (⟨t, ht.1⟩ : Ici s) ⟨s, le_rfl⟩ < δ by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 hgt)]; linarith [ht.2])
      have ht_int : tr.fn t ∈ interior (erodedFreeSpace 0 (combinedUnsafeSet P.U)) := by
        rw [mem_interior_iff_mem_nhds]
        filter_upwards [(isOpen_openSphericalCap (tr.fn s : E) (1 - P.ε)).mem_nhds ht_cap,
          (P.hU_closed j).isOpen_compl.mem_nhds hnotU] with z hz_cap hz_nU
        rw [erodedFreeSpace_zero_eq]; intro hzi
        exact hz_nU ((hcap z hz_cap).1 (interior_subset hzi))
      exact hno_exit t (lt_of_le_of_lt hs_ge hgt) ⟨tr.fn t, ht_int, tr.coe_eq ht0⟩
  have hxs_t₁_fr : tr.fn t₁ ∈ frontier (P.U i) := by
    obtain ⟨y, _, hy⟩ := hxt₁
    rwa [show tr.fn t₁ = y from Subtype.ext ((tr.coe_eq ht₁).trans hy.symm)]
  let B : Set ℝ := {T : ℝ | t₁ ≤ T ∧ ∀ t ∈ Icc t₁ T, tr.fn t ∈ P.U i}
  have hB_ne : B.Nonempty := by
    obtain ⟨δ, _, hδ⟩ := hlocal_stay le_rfl hxs_t₁_fr; exact ⟨t₁ + δ, by linarith, hδ⟩
  have hall_U : ∀ t ≥ t₁, tr.fn t ∈ P.U i := by
    by_cases hbdd : BddAbove B
    · exfalso; set T := sSup B
      have hT_ge : t₁ ≤ T := hB_ne.some_mem.1.trans (le_csSup hbdd hB_ne.some_mem)
      have hT_U : ∀ t ∈ Icc t₁ T, tr.fn t ∈ P.U i := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · rw [← (P.hU_closed i).closure_eq, Metric.mem_closure_iff]; intro r hr
          obtain ⟨δ', hδ', hcont_r⟩ := Metric.continuousWithinAt_iff.1
            (tr.cont T (ht₁.trans hT_ge)) r hr
          obtain ⟨S, hSB, hST⟩ := exists_lt_of_lt_csSup hB_ne (sub_lt_self T hδ')
          refine ⟨tr.fn S, hSB.2 S ⟨hSB.1, le_rfl⟩, ?_⟩
          rw [dist_comm]; exact hcont_r (ht₁.trans hSB.1)
            (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (le_csSup hbdd hSB))]; linarith)
        · obtain ⟨S, hSB, htS⟩ := exists_lt_of_lt_csSup hB_ne hlt; exact hSB.2 t ⟨ht.1, htS.le⟩
      have hT_fr : tr.fn T ∈ frontier (P.U i) := ⟨subset_closure (hT_U T ⟨hT_ge, le_rfl⟩),
        fun hTi ↦ (erodedFreeSpace_zero_eq (combinedUnsafeSet P.U) ▸ hxs_free (ht₁.trans hT_ge))
          (interior_combinedUnsafe_eq_iUnion P ▸ Set.mem_iUnion.2 ⟨i, hTi⟩)⟩
      obtain ⟨δ, _, hδ⟩ := hlocal_stay hT_ge hT_fr
      have hmemB : T + δ ∈ B := ⟨by linarith, fun t ht ↦ by
        rcases le_total t T with hle | hge
        · exact hT_U t ⟨ht.1, hle⟩
        · exact hδ t ⟨hge, ht.2⟩⟩
      linarith [le_csSup hbdd hmemB]
    · intro t ht; rw [not_bddAbove_iff] at hbdd
      obtain ⟨T, hTB, htT⟩ := hbdd t; exact hTB.2 t ⟨ht, htT.le⟩
  set g := (P.g i : E); set α := P.k₁ / P.κ; have hα_pos : 0 < α := div_pos P.hk₁ P.hκ
  have h1g_pos : 0 < 1 - ⟪(tr.fn t₁ : E), g⟫ := by
    have hne : tr.fn t₁ ≠ P.g i := fun h ↦ hxs_t₁_fr.2 (h ▸ (P.hg_star i).2)
    linarith [(inner_lt_one_iff_real_of_norm_eq_one (norm_eq_of_mem_sphere (tr.fn t₁))
      (norm_eq_of_mem_sphere (P.g i))).2 (Subtype.coe_ne_coe.2 hne)]
  set c := α * (1 - ⟪(tr.fn t₁ : E), g⟫); have hc_pos : 0 < c := mul_pos hα_pos h1g_pos
  let h : ℝ → ℝ := fun t ↦ 1 + ⟪x t, g⟫
  have hh_deriv : ∀ t ≥ t₁, HasDerivAt h (-α * (1 - ⟪x t, g⟫ ^ 2)) t := by
    intro t ht; have ht0 : 0 ≤ t := ht₁.trans ht
    have hd := (((innerSL ℝ g).hasFDerivAt.comp_hasDerivAt t (hode t ht0)).const_add 1)
    change HasDerivAt (fun s ↦ 1 + ⟪g, x s⟫) ⟪g, starVectorFieldAmbient P (x t)⟫ t at hd
    rw [real_inner_comm, ← tr.coe_eq ht0,
      starVF_eq_of_mem_unsafe_free P (hall_U t ht) (hxs_free ht0), real_inner_smul_left] at hd
    have hproj_g : ⟪sphereProj (tr.fn t : E) (P.g i : E), g⟫ = 1 - ⟪x t, g⟫ ^ 2 := by
      change ⟪sphereProj (tr.fn t : E) g, g⟫ = 1 - ⟪x t, g⟫ ^ 2
      rw [sphereProj_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere (P.g i), one_pow, tr.coe_eq ht0, real_inner_comm g (x t)]
      ring
    rw [hproj_g] at hd
    convert hd using 1
    ext s; simp [h, real_inner_comm]
  have hh_le : ∀ s ≥ t₁, h s ≤ h t₁ := fun s hs ↦ by
    have hb := le_gronwallBound_of_liminf_deriv_right_le
      (fun u hu ↦ (hh_deriv u hu.1).continuousAt.continuousWithinAt)
      (fun u hu _ hr ↦ (hh_deriv u hu.1).hasDerivWithinAt.liminf_right_slope_le hr)
      (le_rfl : h t₁ ≤ h t₁) (K := 0) (fun u hu ↦ by
        have habs : |⟪x u, g⟫| ≤ 1 := (abs_real_inner_le_norm (x u) g).trans (by
          rw [← tr.coe_eq (ht₁.trans hu.1), norm_eq_of_mem_sphere (tr.fn u),
            norm_eq_of_mem_sphere (P.g i), mul_one])
        have hsq : ⟪x u, g⟫ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ⟪x u, g⟫]
        rw [zero_mul, add_zero]; nlinarith) s ⟨hs, le_rfl⟩
    simp only [gronwallBound, zero_mul, Real.exp_zero, mul_one, zero_div, add_zero] at hb; exact hb
  have hgron : ∀ t ≥ t₁, h t ≤ h t₁ * Real.exp (-c * (t - t₁)) := fun t ht ↦ by
    have hb := le_gronwallBound_of_liminf_deriv_right_le
      (fun s hs ↦ (hh_deriv s hs.1).continuousAt.continuousWithinAt)
      (fun s hs _ hr ↦ (hh_deriv s hs.1).hasDerivWithinAt.liminf_right_slope_le hr)
      (le_rfl : h t₁ ≤ h t₁) (K := -c) (fun s hs ↦ by
        have h1s : 1 - ⟪(tr.fn t₁ : E), g⟫ ≤ 1 - ⟪x s, g⟫ := by
          have := hh_le s hs.1; simp only [h, ← tr.coe_eq ht₁] at this; linarith
        have hhs0 : 0 ≤ h s := by
          have := neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere (tr.fn s))
            (norm_eq_of_mem_sphere (P.g i))
          simp only [h, ← tr.coe_eq (ht₁.trans hs.1)]; linarith
        have hfac : 1 - ⟪x s, g⟫ ^ 2 = (1 - ⟪x s, g⟫) * h s := by simp [h]; ring
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1s hα_pos.le) hhs0
        rw [hfac, add_zero]; linarith) t ⟨ht, le_rfl⟩
    simp only [gronwallBound, neg_ne_zero.2 hc_pos.ne', ↓reduceIte, zero_div, add_zero,
      zero_mul] at hb
    exact hb
  have htends_neg_g : Tendsto tr.fn atTop (𝓝 (-P.g i)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun t ↦ -c * (t - t₁)) atTop atBot := Filter.tendsto_atTop_atBot.2 fun b ↦
      ⟨t₁ - b / c, fun t ht ↦ by
        have hdiv : -(b / c) ≤ t - t₁ := by linarith
        rw [← neg_div, div_le_iff₀ hc_pos, mul_comm] at hdiv; linarith⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (((Real.tendsto_exp_atBot.comp h1).const_mul (h t₁) |>.const_mul 2).sqrt.trans_eq
        (by simp))
      (Eventually.of_forall fun _ ↦ dist_nonneg) ((eventually_ge_atTop t₁).mono fun t ht ↦ ?_)
    have hht₁0 : 0 ≤ h t₁ := by
      have := neg_one_le_real_inner_of_norm_eq_one (norm_eq_of_mem_sphere (tr.fn t₁))
        (norm_eq_of_mem_sphere (P.g i))
      simp only [h, ← tr.coe_eq ht₁]; linarith
    have hdsq : dist (tr.fn t) (-P.g i) ^ 2 ≤ 2 * (h t₁ * Real.exp (-c * (t - t₁))) := by
      rw [dist_sq_unitSphere_eq, coe_neg_sphere, inner_neg_right, tr.coe_eq (ht₁.trans ht)]
      have := mul_le_mul_of_nonneg_left (hgron t ht) zero_le_two
      dsimp only [h] at this ⊢; linarith
    rw [← Real.sq_sqrt (mul_nonneg zero_le_two (mul_nonneg hht₁0 (Real.exp_nonneg _)))] at hdsq
    exact (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 hdsq
  exact (P.hg_star i).1.2.1 ((P.hU_closed i).mem_of_tendsto htends_neg_g
    ((eventually_ge_atTop t₁).mono fun t ht ↦ hall_U t ht))

/-- **Remark 5 (immediate entry into `F_i` from `-g_i`)**: if a closed-loop trajectory passes
through `-g_i ∈ N_ε(U_i) ∪ M_ε°` at time `t₁ ≥ 0`, then `x(t) ∈ F_i` for all `t ∈ (t₁, t₁ + γ]`
for some `γ > 0`. -/
theorem star_enter_starDomainF_from_neg_g (P : StarControlParams E ι) (i : ι) {x : ℝ → E}
    (hx0 : x 0 ∈ Subtype.val '' erodedFreeSpace 0 (combinedUnsafeSet P.U))
    (hode : ∀ s ≥ 0, HasDerivAt x (starVectorFieldAmbient P (x s)) s)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hxt₁ : x t₁ = -(P.g i : E))
    (hneg_g : -P.g i ∈ pNeighborhood P.ε (P.U i) ∪
      interior (erodedFreeSpace P.ε (combinedUnsafeSet P.U))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ t ∈ Ioc t₁ (t₁ + γ), x t ∈ Subtype.val '' starDomainF P i := by
  have hinv := star_forwardInvariant_erodedFreeSpace P hx0 hode
  let tr := mkSphereTrajLyap P hx0 hode
  have hxs_free : ∀ {t : ℝ}, 0 ≤ t → tr.fn t ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) :=
    fun {t} ht ↦ by
      obtain ⟨y, hyF, hy⟩ := hinv t ht
      rwa [show tr.fn t = y from Subtype.ext ((tr.coe_eq ht).trans hy.symm)]
  have hxs_t₁ : tr.fn t₁ = -P.g i := Subtype.ext ((tr.coe_eq ht₁).trans hxt₁)
  have hsep_pos := sphericalSetSep_pos_of_notMem P i (P.hg_star i).1.2.1
  have hvf_ne : starVectorFieldAmbient P (x t₁) ≠ 0 := by
    rw [← tr.coe_eq ht₁, hxs_t₁, starVectorFieldAmbient_coe P (hxs_t₁ ▸ hxs_free ht₁)]
    have hb_pos : 0 < min (sphericalSetSep (-P.g i) (P.U i) / P.ε) 1 :=
      lt_min (div_pos hsep_pos P.hε_pos) zero_lt_one
    have hctrl : starControl P (-P.g i) =
        (P.k₁ * min (sphericalSetSep (-P.g i) (P.U i) / P.ε) 1) • (P.xd : E) -
          (P.k₁ * (1 / P.κ) * (1 - min (sphericalSetSep (-P.g i) (P.U i) / P.ε) 1)) •
            (P.g i : E) := by
      by_cases hN : -P.g i ∈ pNeighborhood P.ε (P.U i)
      · simp only [starControl_eq_of_mem_pNeighborhood P hN, starIndividualControl_def,
          min_eq_left ((div_le_one P.hε_pos).2 hN.1.2), smul_sub, smul_smul, mul_assoc]
      · have hgt : P.ε < sphericalSetSep (-P.g i) (P.U i) := lt_of_not_ge fun hle ↦
          hN ⟨⟨P.unsafe_nonempty i, hle⟩, fun hi ↦ (P.hg_star i).1.2.1 (interior_subset hi)⟩
        rw [min_eq_right ((one_le_div P.hε_pos).2 hgt.le), mul_one, sub_self, mul_zero,
          zero_smul, sub_zero]
        classical simp only [starControl_def]; split_ifs with hex
        · set j := Classical.choose hex
          have hj_mem : -P.g i ∈ pNeighborhood P.ε (P.U j) := Classical.choose_spec hex
          have hji : j ≠ i := fun hji ↦ hN (hji ▸ hj_mem)
          rcases hneg_g with hNi | hMi
          · exact False.elim (Set.disjoint_left.1
              (disjoint_dilation_of_nonOverlapping P.hnonOverlap P.hε_pos P.hε_delta hji)
              hj_mem.1 hNi.1)
          · have hsep_eq : sphericalSetSep (-P.g i) (P.U j) = P.ε :=
              le_antisymm hj_mem.1.2
                (le_csInf ((P.unsafe_nonempty j).image _) fun _ ⟨a, ha, heq_a⟩ ↦
                  heq_a ▸ (interior_subset hMi).2 a (mem_combinedUnsafeSet.2 ⟨j, ha⟩))
            simp [starIndividualControl_def, hsep_eq, div_self P.hε_pos.ne']
        · rfl
    have hproj_neg : sphereProj (-(P.g i : E)) = sphereProj (P.g i : E) := by
      ext v; simp [sphereProj_apply]
    rw [hctrl, coe_neg_sphere, hproj_neg, map_sub, map_smul, map_smul,
      sphereProj_self_of_mem (P.g i).2, smul_zero, sub_zero]
    refine smul_ne_zero (mul_pos P.hk₁ hb_pos).ne' fun h0 ↦ ?_
    rcases sphereProj_unit_eq_zero_iff.1 h0 with h1 | h2
    · exact P.g_ne_xd i h1.symm
    · exact P.hg_ne_neg_xd i (neg_eq_iff_eq_neg.1 h2.symm)
  have hev_ne : ∀ᶠ t in 𝓝[>] t₁, x t ≠ -(P.g i : E) := by
    have hslope := ((hasDerivAt_iff_tendsto_slope).1 (hode t₁ ht₁)).mono_left
      (nhdsWithin_mono t₁ fun (z : ℝ) (h : z ∈ Ioi t₁) ↦ ne_of_gt h)
    filter_upwards [self_mem_nhdsWithin,
      hslope.eventually (isClosed_singleton.isOpen_compl.mem_nhds hvf_ne)] with t _ hsl h_eq
    simp only [slope_def_module, h_eq, hxt₁, sub_self, smul_zero] at hsl
    exact absurd rfl hsl
  have hev_loc : ∀ᶠ t in 𝓝[>] t₁,
      tr.fn t ∈ pNeighborhood P.ε (P.U i) ∪ erodedFreeSpace P.ε (combinedUnsafeSet P.U) := by
    have hcont_gt := (tr.cont t₁ ht₁).mono_left (nhdsWithin_mono t₁ (Set.Ioi_subset_Ici ht₁))
    rcases hneg_g with hNi | hMi
    · have hball : ∀ᶠ y in 𝓝 (tr.fn t₁), dist y (-P.g i) < lyapMargin P := by
        rw [hxs_t₁]; exact Metric.ball_mem_nhds (-P.g i) (lyapMargin_pos P)
      filter_upwards [hcont_gt.eventually hball,
        eventually_nhdsWithin_of_forall fun (z : ℝ) (h : z ∈ Ioi t₁) ↦
          ht₁.trans (le_of_lt h)] with t hdist ht0
      by_cases hM : tr.fn t ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U)
      · exact Or.inr hM
      · left; rw [mem_erodedFreeSpace, not_and_or] at hM
        rcases hM with hgi | hall
        · exact False.elim ((erodedFreeSpace_zero_eq (combinedUnsafeSet P.U) ▸ hxs_free ht0)
            (not_not.1 hgi))
        · push Not at hall; obtain ⟨a, haU, hlt⟩ := hall
          obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 haU
          have hxj_dil : tr.fn t ∈ dilation (P.ε + lyapMargin P) (P.U j) :=
            ⟨P.unsafe_nonempty j,
              (sphericalSetSep_le_of_mem hj).trans (by linarith [lyapMargin_pos P])⟩
          have hxi_dil : tr.fn t ∈ dilation (P.ε + lyapMargin P) (P.U i) := by
            have hlip := (lipschitzWith_sInf_sphericalSep (P.unsafe_nonempty i)).dist_le_mul
              (tr.fn t : E) (-(P.g i : E))
            simp only [NNReal.coe_one, one_mul] at hlip
            refine ⟨P.unsafe_nonempty i, ?_⟩
            change lyapAmbientSep P i (tr.fn t : E) ≤ P.ε + lyapMargin P
            have hsep_ng : lyapAmbientSep P i (-(P.g i : E)) ≤ P.ε := hNi.1.2
            have hdist' : dist (tr.fn t : E) (-(P.g i : E)) < lyapMargin P := hdist
            have hlyap_t : lyapAmbientSep P i (tr.fn t : E) =
                sInf ((fun a : sphere (0 : E) 1 ↦ 1 - ⟪(tr.fn t : E), (a : E)⟫) '' P.U i) := rfl
            have hlyap_ng : lyapAmbientSep P i (-(P.g i : E)) =
                sInf ((fun a : sphere (0 : E) 1 ↦ 1 - ⟪-(P.g i : E), (a : E)⟫) '' P.U i) := rfl
            linarith [abs_le.1 (Real.dist_eq _ _ ▸ hlip)]
          have hji : j = i := by
            by_contra hne_ji
            exact Set.disjoint_left.1
              (disjoint_dilation_of_nonOverlapping P.hnonOverlap
                (by linarith [P.hε_pos, lyapMargin_pos P])
                (by linarith [lyapMargin_pos P, eps_add_two_lyapMargin_lt P]) hne_ji)
              hxj_dil hxi_dil
          subst hji
          exact ⟨⟨P.unsafe_nonempty j, (sphericalSetSep_le_of_mem hj).trans hlt.le⟩,
            fun hti ↦ (erodedFreeSpace_zero_eq (combinedUnsafeSet P.U) ▸ hxs_free ht0)
              (interior_combinedUnsafe_eq_iUnion P ▸ Set.mem_iUnion.2 ⟨j, hti⟩)⟩
    · have hopen : ∀ᶠ y in 𝓝 (tr.fn t₁),
          y ∈ interior (erodedFreeSpace P.ε (combinedUnsafeSet P.U)) := by
        rw [hxs_t₁]; exact isOpen_interior.mem_nhds hMi
      exact (hcont_gt.eventually hopen).mono fun _ h ↦ Or.inr (interior_subset h)
  obtain ⟨γ, hγ0, hγ⟩ :=
    (nhdsWithin_hasBasis Metric.nhds_basis_ball (Ioi t₁)).eventually_iff.1 (hev_ne.and hev_loc)
  refine ⟨γ / 2, half_pos hγ0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := ht₁.trans ht.1.le
  obtain ⟨hne, hloc⟩ := hγ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]
    linarith [ht.2, half_lt_self hγ0], ht.1⟩
  exact ⟨tr.fn t, ⟨hloc, fun heq ↦ hne ((tr.coe_eq ht0).symm.trans (congrArg Subtype.val heq))⟩,
    tr.coe_eq ht0⟩

end AngularLyapunov

end Papers.arxiv_2509_02487
