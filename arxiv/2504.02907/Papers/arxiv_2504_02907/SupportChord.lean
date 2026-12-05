module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Thomas, "Circular Isoptics in
   Flatland", arXiv:2504.02907, https://arxiv.org/abs/2504.02907. Original paper copyright (c)
   2025 Alexander Thomas, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2504_02907.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Support-Function Chord Angles, Orthoptic Circles, and Converse Isoptic Reconstruction

Support-function characterization of circular isoptics and Monge's orthoptic circle theorem for
Alexander Thomas, *Circular isoptics in Flatland* (`arXiv:2504.02907v1`), Sections 1 and 2:

- **Forward chord-angle functional equation**: for any compact convex body `S ⊆ Metric.ball 0 r`
  (`0 < r`) with `IsCircularIsoptic S 0 r α` (`0 < α < π`), the chord-radius angle
  `chordAngle S r ψ = Real.arcsin (h_S(e(ψ)) / r) ∈ (-π / 2, π / 2)` satisfies
  `chordAngle S r ψ + chordAngle S r (ψ + Real.pi - α) = α` for every `ψ : ℝ`.
- **Converse support-function reconstruction**: given any `2π`-periodic $C^2$ function
  `β : ℝ → (0, π / 2)` satisfying `|β'(ψ)| < 1`, the convex support-curvature inequality
  `β''(ψ) cos β(ψ) + (1 - β'(ψ)^2) sin β(ψ) > 0`, and `β(ψ) + β(ψ + π - α) = α`, the
  reconstructed body `ConvexBody.planarSupportBody (fun ψ ↦ r * Real.sin (β ψ)) hu` has
  circular isoptic `Metric.sphere 0 r` of angle `α`.
- **Orthoptic circle of an ellipse**: for any `O : Plane` and semi-axes `a, b > 0`, the solid
  ellipse `ellipseBody O a b` has circular `π / 2`-isoptic (orthoptic circle)
  `Metric.sphere O (Real.sqrt (a ^ 2 + b ^ 2))`, and is a non-disk whenever `a ≠ b`.

## Main declarations

- `Papers.arxiv_2504_02907.chordAngle`: support-line chord angle
  `Real.arcsin (S.innerSupportFun (ConvexBody.planarUnitVec ψ) / r)`.
- `Papers.arxiv_2504_02907.chordAngle_mem_Ioo`,
  `Papers.arxiv_2504_02907.innerSupportFun_eq_mul_sin_chordAngle`: open-interval bounds and
  support-function recovery `h_S(e(ψ)) = r * Real.sin (chordAngle S r ψ)`.
- `Papers.arxiv_2504_02907.chordAngle_add_chordAngle_sub_eq`: the functional equation
  `chordAngle S r ψ + chordAngle S r (ψ + Real.pi - α) = α`.
- `Papers.arxiv_2504_02907.isPlanarSupportFun_mul_sin_of_chordAngle`,
  `Papers.arxiv_2504_02907.isCircularIsoptic_planarSupportBody_of_chordAngle`: converse
  reconstruction of a constant-angle convex body from a $C^2$ chord-angle profile `β`.
- `Papers.arxiv_2504_02907.ellipseBody`,
  `Papers.arxiv_2504_02907.isCircularIsoptic_ellipseBody`,
  `Papers.arxiv_2504_02907.not_isDisk_ellipseBody`: Monge's orthoptic circle of an ellipse.

## Source correspondence

Source: `Circular-isoptics-final.tex` (`arXiv:2504.02907v1`).

- Section 1 (`\section{Flatland}`, lines 183–207, Figure 1.3): `ellipseBody`,
  `isCircularIsoptic_ellipseBody`, `not_isDisk_ellipseBody`.
- Section 2 (`\section{Dynamical viewpoint}`, lines 279–295 and 471–476): `chordAngle`,
  `chordAngle_add_chordAngle_sub_eq`, and `isCircularIsoptic_planarSupportBody_of_chordAngle`.
-/

public section

open Set Real
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2504_02907

/-- The support-line chord angle $\beta_S(\psi) = \arcsin(h_S(e(\psi)) / r)$ associated to a
compact convex body `S` inside a circle of radius `r > 0` centered at the origin. -/
noncomputable def chordAngle (S : ConvexBody Plane) (r ψ : ℝ) : ℝ :=
  Real.arcsin (S.innerSupportFun (ConvexBody.planarUnitVec ψ) / r)

/-- Definitional unfolding of `chordAngle`. -/
theorem chordAngle_def (S : ConvexBody Plane) (r ψ : ℝ) :
    chordAngle S r ψ = Real.arcsin (S.innerSupportFun (ConvexBody.planarUnitVec ψ) / r) := (rfl)

/-- Continuity of `chordAngle S r`. -/
theorem continuous_chordAngle (S : ConvexBody Plane) (r : ℝ) :
    Continuous (chordAngle S r) := by
  refine Real.continuous_arcsin.comp (Continuous.div_const ?_ r)
  have hunit : Continuous (fun ψ : ℝ ↦ ConvexBody.planarUnitVec ψ) :=
    continuous_iff_continuousAt.mpr fun ψ ↦ (ConvexBody.hasDerivAt_planarUnitVec ψ).continuousAt
  have hdual : Continuous (fun v : Plane ↦ InnerProductSpace.toDual ℝ Plane v) :=
    (InnerProductSpace.toDual ℝ Plane).continuous
  have hsupp : Continuous S.supportFun := by
    rw [Metric.continuous_iff]
    intro f ε hε
    set M := sSup ((fun x : Plane ↦ ‖x‖) '' (S : Set Plane))
    have hM_nonneg : 0 ≤ M := S.sSup_norm_image_nonneg
    refine ⟨ε / (M + 1), by positivity, fun g hg ↦ ?_⟩
    rw [dist_eq_norm] at hg
    rw [Real.dist_eq]
    calc |S.supportFun g - S.supportFun f|
        ≤ M * ‖g - f‖ := S.abs_supportFun_sub_le g f
      _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hg.le hM_nonneg
      _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
        nlinarith
  have heq : (fun ψ : ℝ ↦ S.innerSupportFun (ConvexBody.planarUnitVec ψ)) =
      fun ψ ↦ S.supportFun (InnerProductSpace.toDual ℝ Plane (ConvexBody.planarUnitVec ψ)) :=
    funext fun ψ ↦ S.innerSupportFun_eq_supportFun_toDual _
  rw [heq]
  exact hsupp.comp (hdual.comp hunit)

/-- `2π`-periodicity of `chordAngle S r`. -/
theorem chordAngle_periodic (S : ConvexBody Plane) (r : ℝ) :
    Function.Periodic (chordAngle S r) (2 * Real.pi) := fun ψ ↦ by
  simp only [chordAngle_def, ConvexBody.planarUnitVec_add_two_pi]

/-- Strict bound `|h_S(e(ψ))| < r` when `S ⊆ Metric.ball 0 r` (`r > 0`). -/
theorem abs_innerSupportFun_lt_of_subset_ball {S : ConvexBody Plane} {r : ℝ}
    (hsub : (S : Set Plane) ⊆ Metric.ball 0 r) (ψ : ℝ) :
    |S.innerSupportFun (ConvexBody.planarUnitVec ψ)| < r := by
  obtain ⟨x, hxS, hxeq⟩ := S.exists_mem_inner_eq_innerSupportFun (ConvexBody.planarUnitVec ψ)
  have hxb : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hsub hxS
  rw [← hxeq]
  calc |inner ℝ x (ConvexBody.planarUnitVec ψ)|
      ≤ ‖x‖ * ‖ConvexBody.planarUnitVec ψ‖ := abs_real_inner_le_norm _ _
    _ = ‖x‖ := by rw [ConvexBody.norm_planarUnitVec, mul_one]
    _ < r := hxb

/-- The chord angle `chordAngle S r ψ` lies strictly in `(-π / 2, π / 2)` whenever
`S ⊆ Metric.ball 0 r` and `0 < r`. -/
theorem chordAngle_mem_Ioo {S : ConvexBody Plane} {r : ℝ} (hr : 0 < r)
    (hsub : (S : Set Plane) ⊆ Metric.ball 0 r) (ψ : ℝ) :
    chordAngle S r ψ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have habs := abs_lt.mp (abs_innerSupportFun_lt_of_subset_ball hsub ψ)
  rw [chordAngle_def]
  exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr ((lt_div_iff₀ hr).mpr (by linarith [habs.1])),
    Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hr).mpr habs.2)⟩

/-- Support function recovery from `chordAngle`: `h_S(e(ψ)) = r * Real.sin (chordAngle S r ψ)`. -/
theorem innerSupportFun_eq_mul_sin_chordAngle {S : ConvexBody Plane} {r : ℝ} (hr : 0 < r)
    (hsub : (S : Set Plane) ⊆ Metric.ball 0 r) (ψ : ℝ) :
    S.innerSupportFun (ConvexBody.planarUnitVec ψ) = r * Real.sin (chordAngle S r ψ) := by
  have habs := abs_lt.mp (abs_innerSupportFun_lt_of_subset_ball hsub ψ)
  rw [chordAngle_def,
    Real.sin_arcsin ((le_div_iff₀ hr).mpr (by linarith [habs.1]))
      ((div_le_one hr).mpr habs.2.le),
    mul_div_cancel₀ _ hr.ne']

/-! ### Forward supporting-line step and functional equation -/

private lemma supporting_angle_step {S : ConvexBody Plane} {r α : ℝ}
    (hiso : IsCircularIsoptic S 0 r α) (hα0 : 0 < α) (hαpi : α < Real.pi) (ψ : ℝ) :
    let γ := Real.arccos (S.innerSupportFun (ConvexBody.planarUnitVec ψ) / r)
    0 < γ ∧ γ < Real.pi ∧ 0 < Real.sin (γ + α) ∧
      S.innerSupportFun (ConvexBody.planarUnitVec (ψ - Real.pi - α)) = -r * Real.cos (γ + α) := by
  rw [isCircularIsoptic_def] at hiso
  rcases hiso with ⟨hr, hsub, hang⟩
  set h := S.innerSupportFun (ConvexBody.planarUnitVec ψ)
  have habs : |h| < r := abs_innerSupportFun_lt_of_subset_ball hsub ψ
  have hdiv_gt : -1 < h / r := (lt_div_iff₀ hr).mpr (by linarith [(abs_lt.mp habs).1])
  have hdiv_lt : h / r < 1 := (div_lt_iff₀ hr).mpr (by linarith [(abs_lt.mp habs).2])
  set γ := Real.arccos (h / r)
  have hγ0 : 0 < γ := Real.arccos_pos.mpr hdiv_lt
  have hγpi : γ < Real.pi := Real.arccos_lt_pi.mpr hdiv_gt
  have hsinγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγpi
  have hcosγ : h = r * Real.cos γ :=
    ((div_eq_iff hr.ne').mp (Real.cos_arccos hdiv_gt.le hdiv_lt.le).symm).trans (mul_comm _ _)
  set P : Plane := r • ConvexBody.planarUnitVec (ψ + γ)
  have hPsphere : P ∈ Metric.sphere (0 : Plane) r := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le,
      ConvexBody.norm_planarUnitVec, mul_one]
  have hP_not_mem : P ∉ (S : Set Plane) := by
    intro hPS
    have hPb : ‖P‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hsub hPS
    have hPn : ‖P‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hPsphere
    linarith
  have hP_dot_ψ : inner ℝ P (ConvexBody.planarUnitVec ψ) = h := by
    rw [real_inner_smul_left, ConvexBody.inner_planarUnitVec_planarUnitVec,
      show ψ + γ - ψ = γ by ring, hcosγ]
  have hP_dot_tan : inner ℝ P (ConvexBody.planarTangentVec ψ) = r * Real.sin γ := by
    rw [real_inner_smul_left, real_inner_comm, ConvexBody.inner_planarTangentVec_planarUnitVec,
      show ψ + γ - ψ = γ by ring]
  obtain ⟨Q₀, hQ₀S, hQ₀eq⟩ := S.exists_mem_inner_eq_innerSupportFun (ConvexBody.planarUnitVec ψ)
  set s₀ := inner ℝ Q₀ (ConvexBody.planarTangentVec ψ)
  have hQ₀_norm : ‖Q₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hsub hQ₀S
  have hs₀_lt : s₀ < r * Real.sin γ := by
    have hdecomp := plane_decomp_unitVec ψ Q₀
    have hsq : ‖Q₀‖ ^ 2 = h ^ 2 + s₀ ^ 2 := by
      rw [hdecomp, norm_sq_plane_eq]
      simp only [hQ₀eq, s₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        ConvexBody.planarUnitVec_zero_coord, ConvexBody.planarUnitVec_one_coord,
        ConvexBody.planarTangentVec_zero_coord, ConvexBody.planarTangentVec_one_coord]
      have hsc := Real.sin_sq_add_cos_sq ψ
      nlinarith [sq (Real.sin ψ), sq (Real.cos ψ)]
    have hrsq : r ^ 2 = h ^ 2 + (r * Real.sin γ) ^ 2 := by
      rw [hcosγ]
      have hsc := Real.sin_sq_add_cos_sq γ
      nlinarith [sq (Real.sin γ), sq (Real.cos γ)]
    nlinarith [norm_nonneg Q₀, mul_pos hr hsinγ]
  set c₀ := r * Real.sin γ - s₀
  have hc₀_pos : 0 < c₀ := by linarith
  have hQ₀_sub : Q₀ - P = c₀ • ConvexBody.planarUnitVec (ψ - Real.pi / 2) := by
    rw [plane_decomp_unitVec ψ Q₀, plane_decomp_unitVec ψ P, hQ₀eq, hP_dot_ψ, hP_dot_tan,
      ← neg_planarTangentVec_eq_planarUnitVec]
    dsimp [s₀, c₀]
    module
  have hinnerP_neg : ∀ Q ∈ (S : Set Plane), inner ℝ P (Q - P) < 0 := by
    intro Q hQ
    have hQn : ‖Q‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hsub hQ
    have hQP_ne : Q - P ≠ 0 := sub_ne_zero.mpr fun h ↦ hP_not_mem (h ▸ hQ)
    have hsq : ‖Q‖ ^ 2 = r ^ 2 + 2 * inner ℝ P (Q - P) + ‖Q - P‖ ^ 2 := by
      have hid : Q = P + (Q - P) := (add_sub_cancel P Q).symm
      calc ‖Q‖ ^ 2 = ‖P + (Q - P)‖ ^ 2 := by rw [← hid]
        _ = ‖P‖ ^ 2 + 2 * inner ℝ P (Q - P) + ‖Q - P‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (Q - P) P]
          ring
        _ = r ^ 2 + 2 * inner ℝ P (Q - P) + ‖Q - P‖ ^ 2 := by
          have : ‖P‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hPsphere
          rw [this]
    nlinarith [norm_nonneg Q, norm_pos_iff.mpr hQP_ne]
  have hray_sector : ∀ Q ∈ (S : Set Plane),
      ∃ θ ∈ Icc (ψ - 3 * Real.pi / 2) (ψ - Real.pi / 2),
        Q - P = ‖Q - P‖ • ConvexBody.planarUnitVec θ := by
    intro Q hQ
    have hQP_ne : Q - P ≠ 0 := sub_ne_zero.mpr fun h ↦ hP_not_mem (h ▸ hQ)
    have hQP_pos : 0 < ‖Q - P‖ := norm_pos_iff.mpr hQP_ne
    obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_polar_coords_in_Icc (Q - P) (ψ - 3 * Real.pi / 2)
    rw [show ψ - 3 * Real.pi / 2 + 2 * Real.pi = ψ + Real.pi / 2 by ring] at hθ_mem
    have hle_half : inner ℝ (Q - P) (ConvexBody.planarUnitVec ψ) ≤ 0 := by
      rw [inner_sub_left, hP_dot_ψ]
      exact sub_nonpos.mpr (S.inner_le_innerSupportFun _ hQ)
    rw [hθ_eq, real_inner_smul_left, ConvexBody.inner_planarUnitVec_planarUnitVec] at hle_half
    have hcos_le : Real.cos (θ - ψ) ≤ 0 := nonpos_of_mul_nonpos_right hle_half hQP_pos
    have hθ_le : θ ≤ ψ - Real.pi / 2 := by
      by_contra hgt
      push Not at hgt
      rcases lt_or_eq_of_le hθ_mem.2 with hlt | heq
      · have hpos : 0 < Real.cos (θ - ψ) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        linarith
      · have hn := hinnerP_neg Q hQ
        rw [hθ_eq, heq, real_inner_smul_right, real_inner_smul_left,
          ConvexBody.inner_planarUnitVec_planarUnitVec,
          show (ψ + γ) - (ψ + Real.pi / 2) = γ - Real.pi / 2 by ring,
          Real.cos_sub_pi_div_two] at hn
        have hpos : 0 < r * (‖Q - P‖ * Real.sin γ) := by positivity
        linarith
    exact ⟨θ, ⟨hθ_mem.1, hθ_le⟩, hθ_eq⟩
  obtain ⟨A, hAS, B, hBS, hAB⟩ := exists_mem_angleOfSight_eq S hP_not_mem
  rw [hang P hPsphere] at hAB
  obtain ⟨θA, hθA_mem, hθA_eq⟩ := hray_sector A hAS
  obtain ⟨θB, hθB_mem, hθB_eq⟩ := hray_sector B hBS
  have hA_pos : 0 < ‖A - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hP_not_mem (h ▸ hAS))
  have hB_pos : 0 < ‖B - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hP_not_mem (h ▸ hBS))
  have hAB_abs : |θA - θB| = α := by
    have h1 := hAB
    rw [hθA_eq, hθB_eq, InnerProductGeometry.angle_smul_left_of_pos _ _ hA_pos,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hB_pos,
      angle_planarUnitVec_eq_abs_sub] at h1
    · exact h1
    · rw [abs_le]
      constructor <;> linarith [hθA_mem.1, hθA_mem.2, hθB_mem.1, hθB_mem.2, Real.pi_pos]
  have hQ₀_ang_le : ∀ Q ∈ (S : Set Plane),
      InnerProductGeometry.angle (Q - P) (Q₀ - P) ≤ α := fun Q hQ ↦
    hang P hPsphere ▸ angle_sub_le_angleOfSight hQ hQ₀S
  have hθA_le_Q₀ : InnerProductGeometry.angle (A - P) (Q₀ - P) ≤ α := hQ₀_ang_le A hAS
  have hθB_le_Q₀ : InnerProductGeometry.angle (B - P) (Q₀ - P) ≤ α := hQ₀_ang_le B hBS
  rw [hθA_eq, hQ₀_sub, InnerProductGeometry.angle_smul_left_of_pos _ _ hA_pos,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hc₀_pos,
    angle_planarUnitVec_eq_abs_sub
      (by rw [abs_le]; constructor <;> linarith [hθA_mem.1, hθA_mem.2, Real.pi_pos])] at hθA_le_Q₀
  rw [hθB_eq, hQ₀_sub, InnerProductGeometry.angle_smul_left_of_pos _ _ hB_pos,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hc₀_pos,
    angle_planarUnitVec_eq_abs_sub
      (by rw [abs_le]; constructor <;> linarith [hθB_mem.1, hθB_mem.2, Real.pi_pos])] at hθB_le_Q₀
  have h_angles : (θA = ψ - Real.pi / 2 ∧ θB = ψ - Real.pi / 2 - α) ∨
      (θB = ψ - Real.pi / 2 ∧ θA = ψ - Real.pi / 2 - α) := by
    rcases le_total θB θA with hBA | hAB_le
    · rw [abs_of_nonneg (sub_nonneg.mpr hBA)] at hAB_abs
      rw [abs_of_nonpos (sub_nonpos.mpr hθA_mem.2)] at hθA_le_Q₀
      rw [abs_of_nonpos (sub_nonpos.mpr hθB_mem.2)] at hθB_le_Q₀
      left; exact ⟨by linarith [hθA_mem.2], by linarith [hθA_mem.2]⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hAB_le)] at hAB_abs
      rw [abs_of_nonpos (sub_nonpos.mpr hθA_mem.2)] at hθA_le_Q₀
      rw [abs_of_nonpos (sub_nonpos.mpr hθB_mem.2)] at hθB_le_Q₀
      right; exact ⟨by linarith [hθB_mem.2], by linarith [hθB_mem.2]⟩
  have hex_ray : ∃ Q₂ ∈ (S : Set Plane),
      Q₂ - P = ‖Q₂ - P‖ • ConvexBody.planarUnitVec (ψ - Real.pi / 2 - α) := by
    rcases h_angles with ⟨_, hB⟩ | ⟨_, hA⟩
    · exact ⟨B, hBS, hB ▸ hθB_eq⟩
    · exact ⟨A, hAS, hA ▸ hθA_eq⟩
  obtain ⟨Q₂, hQ₂S, hQ₂_eq⟩ := hex_ray
  have hQ₂_pos : 0 < ‖Q₂ - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hP_not_mem (h ▸ hQ₂S))
  have hsin_γα_pos : 0 < Real.sin (γ + α) := by
    have hn := hinnerP_neg Q₂ hQ₂S
    rw [hQ₂_eq, real_inner_smul_right, real_inner_smul_left,
      ConvexBody.inner_planarUnitVec_planarUnitVec,
      show (ψ + γ) - (ψ - Real.pi / 2 - α) = (γ + α) + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two] at hn
    have hprod : r * (‖Q₂ - P‖ * -Real.sin (γ + α)) < 0 := by linarith
    have hneg : -Real.sin (γ + α) < 0 := by
      by_contra hge; push Not at hge
      have : 0 ≤ r * (‖Q₂ - P‖ * -Real.sin (γ + α)) := by positivity
      linarith
    linarith
  have hsupp_other : S.innerSupportFun (ConvexBody.planarUnitVec (ψ - Real.pi - α)) =
      -r * Real.cos (γ + α) := by
    have hP_other : inner ℝ P (ConvexBody.planarUnitVec (ψ - Real.pi - α)) =
        -r * Real.cos (γ + α) := by
      rw [real_inner_smul_left, ConvexBody.inner_planarUnitVec_planarUnitVec,
        show (ψ + γ) - (ψ - Real.pi - α) = (γ + α) + Real.pi by ring,
        Real.cos_add_pi]
      ring
    rw [← hP_other]
    refine le_antisymm (S.innerSupportFun_le_iff.mpr fun Q hQ ↦ ?_) ?_
    · obtain ⟨θ, hθ_mem, hθ_eq⟩ := hray_sector Q hQ
      have hQ_pos : 0 < ‖Q - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hP_not_mem (h ▸ hQ))
      have hQ_le_Q₀ := hQ₀_ang_le Q hQ
      rw [hθ_eq, hQ₀_sub, InnerProductGeometry.angle_smul_left_of_pos _ _ hQ_pos,
        InnerProductGeometry.angle_smul_right_of_pos _ _ hc₀_pos,
        angle_planarUnitVec_eq_abs_sub
          (by rw [abs_le]; constructor <;> linarith [hθ_mem.1, hθ_mem.2, Real.pi_pos]),
        abs_of_nonpos (sub_nonpos.mpr hθ_mem.2)] at hQ_le_Q₀
      have hθ_ge : ψ - Real.pi / 2 - α ≤ θ := by linarith
      have hθ_le : θ ≤ ψ - Real.pi / 2 := hθ_mem.2
      have hle0 : inner ℝ (Q - P) (ConvexBody.planarUnitVec (ψ - Real.pi - α)) ≤ 0 := by
        rw [hθ_eq, real_inner_smul_left, ConvexBody.inner_planarUnitVec_planarUnitVec]
        have hcos_np : Real.cos (θ - (ψ - Real.pi - α)) ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
        exact mul_nonpos_of_nonneg_of_nonpos hQ_pos.le hcos_np
      have : inner ℝ Q (ConvexBody.planarUnitVec (ψ - Real.pi - α)) -
          inner ℝ P (ConvexBody.planarUnitVec (ψ - Real.pi - α)) ≤ 0 := by
        rwa [← inner_sub_left]
      linarith
    · have hQ₂_orth : inner ℝ (Q₂ - P) (ConvexBody.planarUnitVec (ψ - Real.pi - α)) = 0 := by
        rw [hQ₂_eq, real_inner_smul_left, ConvexBody.inner_planarUnitVec_planarUnitVec,
          show (ψ - Real.pi / 2 - α) - (ψ - Real.pi - α) = Real.pi / 2 by ring,
          Real.cos_pi_div_two, mul_zero]
      have hQ₂_dot : inner ℝ Q₂ (ConvexBody.planarUnitVec (ψ - Real.pi - α)) =
          inner ℝ P (ConvexBody.planarUnitVec (ψ - Real.pi - α)) := by
        rw [← sub_eq_zero, ← inner_sub_left, hQ₂_orth]
      rw [← hQ₂_dot]
      exact S.inner_le_innerSupportFun _ hQ₂S
  exact ⟨hγ0, hγpi, hsin_γα_pos, hsupp_other⟩

/-- Fundamental chord-angle functional equation: for any compact convex body `S` having circular
isoptic `Metric.sphere 0 r` of angle `α ∈ (0, π)`,
`chordAngle S r ψ + chordAngle S r (ψ + Real.pi - α) = α` for all `ψ : ℝ`. -/
theorem chordAngle_add_chordAngle_sub_eq {S : ConvexBody Plane} {r α : ℝ}
    (hiso : IsCircularIsoptic S 0 r α) (hα0 : 0 < α) (hαpi : α < Real.pi) (ψ : ℝ) :
    chordAngle S r ψ + chordAngle S r (ψ + Real.pi - α) = α := by
  have hiso' := hiso
  rw [isCircularIsoptic_def] at hiso'
  rcases hiso' with ⟨hr, hsub, _⟩
  obtain ⟨_, _, hsin_pos, hsupp⟩ := supporting_angle_step hiso hα0 hαpi ψ
  set h := S.innerSupportFun (ConvexBody.planarUnitVec ψ)
  have habs : |h| < r := abs_innerSupportFun_lt_of_subset_ball hsub ψ
  have hγ_eq : Real.arccos (h / r) = Real.pi / 2 - chordAngle S r ψ := by
    rw [chordAngle_def]
    refine Real.arccos_eq_of_eq_cos
      (by linarith [Real.arcsin_le_pi_div_two (h / r)])
      (by linarith [Real.neg_pi_div_two_le_arcsin (h / r), Real.pi_pos]) ?_
    rw [Real.cos_pi_div_two_sub,
      Real.sin_arcsin ((le_div_iff₀ hr).mpr (by linarith [(abs_lt.mp habs).1]))
        ((div_le_one hr).mpr (abs_lt.mp habs).2.le)]
  have hper : ConvexBody.planarUnitVec (ψ + Real.pi - α) =
      ConvexBody.planarUnitVec (ψ - Real.pi - α) := by
    rw [show ψ + Real.pi - α = (ψ - Real.pi - α) + 2 * Real.pi by ring,
      ConvexBody.planarUnitVec_add_two_pi]
  have hnext : S.innerSupportFun (ConvexBody.planarUnitVec (ψ + Real.pi - α)) =
      r * Real.sin (α - chordAngle S r ψ) := by
    rw [hper, hsupp, hγ_eq,
      show Real.pi / 2 - chordAngle S r ψ + α = Real.pi / 2 + (α - chordAngle S r ψ) by ring,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hβ_mem := chordAngle_mem_Ioo hr hsub ψ
  have hdiff_gt : -(Real.pi / 2) ≤ α - chordAngle S r ψ := by linarith [hβ_mem.2]
  have hdiff_le : α - chordAngle S r ψ ≤ Real.pi / 2 := by
    by_contra hgt
    push Not at hgt
    have hlt_pi : α - chordAngle S r ψ < Real.pi + Real.pi / 2 := by
      linarith [hβ_mem.1, Real.pi_pos]
    have hcos_neg : Real.cos (α - chordAngle S r ψ) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hgt hlt_pi
    have hsin_eq : Real.sin (Real.arccos (h / r) + α) = Real.cos (α - chordAngle S r ψ) := by
      rw [hγ_eq,
        show Real.pi / 2 - chordAngle S r ψ + α = Real.pi / 2 + (α - chordAngle S r ψ) by ring,
        Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
      ring
    linarith
  rw [chordAngle_def (ψ := ψ + Real.pi - α), hnext, mul_div_cancel_left₀ _ hr.ne',
    Real.arcsin_sin hdiff_gt hdiff_le]
  ring

/-! ### Converse support-function reconstruction of circular isoptics -/

/-- Any $2\pi$-periodic $C^2$ chord-angle function `β : ℝ → (0, π / 2)` satisfying the positive
support-curvature inequality `β''(ψ) cos β(ψ) + (1 - β'(ψ)^2) sin β(ψ) > 0` produces a $C^2$
strictly positive planar support function `u(ψ) = r * Real.sin (β ψ)`. -/
theorem isPlanarSupportFun_mul_sin_of_chordAngle {r : ℝ} (hr : 0 < r) {β : ℝ → ℝ}
    (hβ_mem : ∀ ψ, β ψ ∈ Ioo 0 (Real.pi / 2))
    (hβ_per : Function.Periodic β (2 * Real.pi))
    (hβ_c2 : ContDiff ℝ 2 β)
    (hβ_curv : ∀ ψ,
      0 < deriv (deriv β) ψ * Real.cos (β ψ) + (1 - deriv β ψ ^ 2) * Real.sin (β ψ)) :
    ConvexBody.IsPlanarSupportFun (fun ψ ↦ r * Real.sin (β ψ)) := by
  have hpos : ∀ ψ, 0 < r * Real.sin (β ψ) := fun ψ ↦
    mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (hβ_mem ψ).1
      (by linarith [(hβ_mem ψ).2, Real.pi_pos]))
  have hper : Function.Periodic (fun ψ ↦ r * Real.sin (β ψ)) (2 * Real.pi) := fun ψ ↦ by
    dsimp only; rw [hβ_per ψ]
  have hc2 : ContDiff ℝ 2 (fun ψ ↦ r * Real.sin (β ψ)) :=
    contDiff_const.mul (Real.contDiff_sin.comp hβ_c2)
  have hcurv : ∀ ψ,
      0 < deriv (deriv (fun t ↦ r * Real.sin (β t))) ψ + r * Real.sin (β ψ) := by
    intro ψ
    have hd1 : deriv (fun t ↦ r * Real.sin (β t)) =
        fun t ↦ r * Real.cos (β t) * deriv β t := by
      ext t
      have hβ1 : HasDerivAt β (deriv β t) t := (hβ_c2.differentiable (by norm_num) t).hasDerivAt
      have h1 : HasDerivAt (fun s ↦ r * Real.sin (β s)) (r * (Real.cos (β t) * deriv β t)) t :=
        ((Real.hasDerivAt_sin (β t)).comp t hβ1).const_mul r
      rw [h1.deriv]
      ring
    have hd2 : deriv (deriv (fun t ↦ r * Real.sin (β t))) ψ =
        r * (deriv (deriv β) ψ * Real.cos (β ψ) - deriv β ψ ^ 2 * Real.sin (β ψ)) := by
      rw [hd1]
      have hβ1 : HasDerivAt β (deriv β ψ) ψ := (hβ_c2.differentiable (by norm_num) ψ).hasDerivAt
      have hβ2 : HasDerivAt (deriv β) (deriv (deriv β) ψ) ψ :=
        (hβ_c2.differentiable_deriv_two ψ).hasDerivAt
      have hcos : HasDerivAt (fun t ↦ r * Real.cos (β t))
          (r * (-Real.sin (β ψ) * deriv β ψ)) ψ :=
        ((Real.hasDerivAt_cos (β ψ)).comp ψ hβ1).const_mul r
      have hprod : HasDerivAt (fun t ↦ r * Real.cos (β t) * deriv β t)
          (r * (-Real.sin (β ψ) * deriv β ψ) * deriv β ψ +
            r * Real.cos (β ψ) * deriv (deriv β) ψ) ψ :=
        hcos.mul hβ2
      rw [hprod.deriv]
      ring
    rw [hd2]
    have hfactor :
        r * (deriv (deriv β) ψ * Real.cos (β ψ) - deriv β ψ ^ 2 * Real.sin (β ψ)) +
          r * Real.sin (β ψ) =
        r * (deriv (deriv β) ψ * Real.cos (β ψ) + (1 - deriv β ψ ^ 2) * Real.sin (β ψ)) := by
      ring
    rw [hfactor]
    exact mul_pos hr (hβ_curv ψ)
  rw [ConvexBody.isPlanarSupportFun_def]
  exact ⟨hpos, hper, hc2, hcurv⟩

private lemma isCircularIsoptic_origin_of_contact {S : ConvexBody Plane} {r α : ℝ} (hr : 0 < r)
    (hα0 : 0 < α) (hαpi : α < Real.pi) {β : ℝ → ℝ}
    (hβ_cont : Continuous β) (hβ_mem : ∀ ψ, β ψ ∈ Ioo 0 (Real.pi / 2))
    (hβ_eq : ∀ ψ, β ψ + β (ψ + Real.pi - α) = α)
    (hsupp : ∀ ψ, S.innerSupportFun (ConvexBody.planarUnitVec ψ) = r * Real.sin (β ψ))
    {q : ℝ → Plane} (hq_mem : ∀ ψ, q ψ ∈ (S : Set Plane))
    (hq_norm : ∀ ψ, inner ℝ (q ψ) (ConvexBody.planarUnitVec ψ) = r * Real.sin (β ψ))
    (hq_tan : ∀ ψ, |inner ℝ (q ψ) (ConvexBody.planarTangentVec ψ)| < r * Real.cos (β ψ)) :
    IsCircularIsoptic S 0 r α := by
  set f₁ : ℝ → ℝ := fun ψ ↦ ψ + (Real.pi / 2 - β ψ)
  have hf₁_surj : Function.Surjective f₁ := fun φ ↦ by
    have hcont : Continuous f₁ := continuous_id.add (continuous_const.sub hβ_cont)
    have h1 : f₁ (φ - Real.pi) ≤ φ := by
      dsimp [f₁]; linarith [(hβ_mem (φ - Real.pi)).1, Real.pi_pos]
    have h2 : φ ≤ f₁ (φ + Real.pi) := by
      dsimp [f₁]; linarith [(hβ_mem (φ + Real.pi)).2, Real.pi_pos]
    obtain ⟨ψ, -, hψ⟩ := intermediate_value_Icc
      (show φ - Real.pi ≤ φ + Real.pi by linarith [Real.pi_pos]) hcont.continuousOn ⟨h1, h2⟩
    exact ⟨ψ, hψ⟩
  have hsub_ball : (S : Set Plane) ⊆ Metric.ball 0 r := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    by_cases hx0 : x = 0
    · simpa [hx0] using hr
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hun : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
      obtain ⟨ψ, hψ⟩ := exists_angle_unitVec hun
      have hle : inner ℝ x (ConvexBody.planarUnitVec ψ) ≤ r * Real.sin (β ψ) :=
        hsupp ψ ▸ S.inner_le_innerSupportFun _ hx
      rw [hψ, real_inner_smul_right, real_inner_self_eq_norm_sq,
        show ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ by field_simp [hxn.ne']] at hle
      have hsin_lt : Real.sin (β ψ) < 1 := by
        rw [← Real.sin_pi_div_two]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (by linarith [(hβ_mem ψ).1, Real.pi_pos]) le_rfl (hβ_mem ψ).2
      exact hle.trans_lt (mul_lt_of_lt_one_right hr hsin_lt)
  rw [isCircularIsoptic_def]
  refine ⟨hr, hsub_ball, fun P hP ↦ ?_⟩
  have hP_norm : ‖P‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hP
  obtain ⟨φ, hφ⟩ := exists_polar_coords P
  rw [hP_norm] at hφ
  obtain ⟨ψ₁, hψ₁⟩ := hf₁_surj φ
  set ψ₂ := ψ₁ + Real.pi - α
  have hβsum : β ψ₁ + β ψ₂ = α := hβ_eq ψ₁
  have hψ₁_phi : φ = ψ₁ + (Real.pi / 2 - β ψ₁) := hψ₁.symm
  have hψ₂_phi : φ = ψ₂ - (Real.pi / 2 - β ψ₂) := by dsimp [ψ₂]; linarith
  have hP_not_mem : P ∉ (S : Set Plane) := fun hPS ↦ by
    have hb := hsub_ball hPS
    rw [Metric.mem_ball, dist_zero_right] at hb; linarith
  set Q₁ := q ψ₁
  set Q₂ := q ψ₂
  have hQ₁S : Q₁ ∈ (S : Set Plane) := hq_mem ψ₁
  have hQ₂S : Q₂ ∈ (S : Set Plane) := hq_mem ψ₂
  have hP_decomp₁ : P = (r * Real.sin (β ψ₁)) • ConvexBody.planarUnitVec ψ₁ +
      (r * Real.cos (β ψ₁)) • ConvexBody.planarTangentVec ψ₁ := by
    rw [plane_decomp_unitVec ψ₁ P, hφ, real_inner_smul_left, real_inner_smul_left,
      ConvexBody.inner_planarUnitVec_planarUnitVec, real_inner_comm,
      ConvexBody.inner_planarTangentVec_planarUnitVec, hψ₁_phi,
      show ψ₁ + (Real.pi / 2 - β ψ₁) - ψ₁ = Real.pi / 2 - β ψ₁ by ring,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have hP_decomp₂ : P = (r * Real.sin (β ψ₂)) • ConvexBody.planarUnitVec ψ₂ +
      (-(r * Real.cos (β ψ₂))) • ConvexBody.planarTangentVec ψ₂ := by
    rw [plane_decomp_unitVec ψ₂ P, hφ, real_inner_smul_left, real_inner_smul_left,
      ConvexBody.inner_planarUnitVec_planarUnitVec, real_inner_comm,
      ConvexBody.inner_planarTangentVec_planarUnitVec, hψ₂_phi,
      show ψ₂ - (Real.pi / 2 - β ψ₂) - ψ₂ = -(Real.pi / 2 - β ψ₂) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    ring_nf
  set c₁ := r * Real.cos (β ψ₁) - inner ℝ Q₁ (ConvexBody.planarTangentVec ψ₁)
  set c₂ := r * Real.cos (β ψ₂) + inner ℝ Q₂ (ConvexBody.planarTangentVec ψ₂)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁, Q₁]; linarith [(abs_lt.mp (hq_tan ψ₁)).2]
  have hc₂_pos : 0 < c₂ := by dsimp [c₂, Q₂]; linarith [(abs_lt.mp (hq_tan ψ₂)).1]
  have hQ₁_sub : Q₁ - P = c₁ • ConvexBody.planarUnitVec (ψ₁ - Real.pi / 2) := by
    rw [plane_decomp_unitVec ψ₁ Q₁, hq_norm ψ₁, hP_decomp₁,
      ← neg_planarTangentVec_eq_planarUnitVec]
    dsimp [c₁]; module
  have hQ₂_sub : Q₂ - P = c₂ • ConvexBody.planarUnitVec (ψ₂ + Real.pi / 2) := by
    rw [plane_decomp_unitVec ψ₂ Q₂, hq_norm ψ₂, hP_decomp₂,
      ← planarTangentVec_eq_planarUnitVec]
    dsimp [c₂]; module
  have hQ₁_sub' : Q₁ - P = c₁ • ConvexBody.planarUnitVec (ψ₁ + 3 * Real.pi / 2) := by
    rw [hQ₁_sub]; congr 1
    rw [show ψ₁ + 3 * Real.pi / 2 = (ψ₁ - Real.pi / 2) + 2 * Real.pi by ring,
      ConvexBody.planarUnitVec_add_two_pi]
  have hang_Q₁Q₂ : InnerProductGeometry.angle (Q₁ - P) (Q₂ - P) = α := by
    rw [hQ₁_sub', hQ₂_sub, InnerProductGeometry.angle_smul_left_of_pos _ _ hc₁_pos,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hc₂_pos,
      angle_planarUnitVec_eq_abs_sub]
    · rw [show (ψ₁ + 3 * Real.pi / 2) - (ψ₂ + Real.pi / 2) = α by dsimp [ψ₂]; ring, abs_of_pos hα0]
    · rw [show (ψ₁ + 3 * Real.pi / 2) - (ψ₂ + Real.pi / 2) = α by dsimp [ψ₂]; ring, abs_of_pos hα0]
      exact hαpi.le
  have hP_dot₁ : inner ℝ P (ConvexBody.planarUnitVec ψ₁) = r * Real.sin (β ψ₁) := by
    rw [hP_decomp₁, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      ConvexBody.inner_planarUnitVec_planarUnitVec, ConvexBody.inner_planarTangentVec_planarUnitVec]
    simp
  have hP_dot₂ : inner ℝ P (ConvexBody.planarUnitVec ψ₂) = r * Real.sin (β ψ₂) := by
    rw [hP_decomp₂, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      ConvexBody.inner_planarUnitVec_planarUnitVec, ConvexBody.inner_planarTangentVec_planarUnitVec]
    simp
  have hcone : ∀ Q ∈ (S : Set Plane),
      ∃ θ ∈ Icc (ψ₁ + 3 * Real.pi / 2 - α) (ψ₁ + 3 * Real.pi / 2),
        Q - P = ‖Q - P‖ • ConvexBody.planarUnitVec θ := by
    intro Q hQ
    have hQP_ne : Q - P ≠ 0 := sub_ne_zero.mpr fun h ↦ hP_not_mem (h ▸ hQ)
    have hQP_pos : 0 < ‖Q - P‖ := norm_pos_iff.mpr hQP_ne
    obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := exists_polar_coords_in_Icc (Q - P) (ψ₁ + Real.pi / 2)
    rw [show ψ₁ + Real.pi / 2 + 2 * Real.pi = ψ₁ + 5 * Real.pi / 2 by ring] at hθ₀_mem
    have hex_ico : ∃ θ ∈ Ico (ψ₁ + Real.pi / 2) (ψ₁ + 5 * Real.pi / 2),
        Q - P = ‖Q - P‖ • ConvexBody.planarUnitVec θ := by
      rcases lt_or_eq_of_le hθ₀_mem.2 with hlt | heq
      · exact ⟨θ₀, ⟨hθ₀_mem.1, hlt⟩, hθ₀_eq⟩
      · refine ⟨ψ₁ + Real.pi / 2, ⟨le_rfl, by linarith [Real.pi_pos]⟩, ?_⟩
        conv_lhs => rw [hθ₀_eq, heq]
        rw [show ψ₁ + 5 * Real.pi / 2 = (ψ₁ + Real.pi / 2) + 2 * Real.pi by ring,
          ConvexBody.planarUnitVec_add_two_pi]
    obtain ⟨θ, hθ_mem, hθ_eq⟩ := hex_ico
    have hle₁ : inner ℝ (Q - P) (ConvexBody.planarUnitVec ψ₁) ≤ 0 := by
      rw [inner_sub_left, hP_dot₁]
      exact sub_nonpos.mpr (hsupp ψ₁ ▸ S.inner_le_innerSupportFun _ hQ)
    rw [hθ_eq, real_inner_smul_left, ConvexBody.inner_planarUnitVec_planarUnitVec] at hle₁
    have hcos₁_np : Real.cos (θ - ψ₁) ≤ 0 := nonpos_of_mul_nonpos_right hle₁ hQP_pos
    have hθ_hi : θ ≤ ψ₁ + 3 * Real.pi / 2 := by
      by_contra hgt; push Not at hgt
      have hpos : 0 < Real.cos (θ - ψ₁) := by
        rw [show θ - ψ₁ = 2 * Real.pi - (ψ₁ + 2 * Real.pi - θ) by ring, Real.cos_two_pi_sub]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_mem.2], by linarith⟩
      linarith
    have hle₂ : inner ℝ (Q - P) (ConvexBody.planarUnitVec ψ₂) ≤ 0 := by
      rw [inner_sub_left, hP_dot₂]
      exact sub_nonpos.mpr (hsupp ψ₂ ▸ S.inner_le_innerSupportFun _ hQ)
    rw [hθ_eq, real_inner_smul_left, ConvexBody.inner_planarUnitVec_planarUnitVec] at hle₂
    have hcos₂_np : Real.cos (θ - ψ₂) ≤ 0 := nonpos_of_mul_nonpos_right hle₂ hQP_pos
    have hθ_lo : ψ₁ + 3 * Real.pi / 2 - α ≤ θ := by
      by_contra hlt; push Not at hlt
      have hpos : 0 < Real.cos (θ - ψ₂) :=
        Real.cos_pos_of_mem_Ioo ⟨by dsimp [ψ₂]; linarith [hθ_mem.1], by dsimp [ψ₂]; linarith⟩
      linarith
    exact ⟨θ, ⟨hθ_lo, hθ_hi⟩, hθ_eq⟩
  refine le_antisymm (angleOfSight_le_iff.mpr fun A hA B hB ↦ ?_)
    (hang_Q₁Q₂ ▸ angle_sub_le_angleOfSight hQ₁S hQ₂S)
  obtain ⟨θA, hθA_mem, hθA_eq⟩ := hcone A hA
  obtain ⟨θB, hθB_mem, hθB_eq⟩ := hcone B hB
  have hA_pos : 0 < ‖A - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hP_not_mem (h ▸ hA))
  have hB_pos : 0 < ‖B - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hP_not_mem (h ▸ hB))
  have hdiff : |θA - θB| ≤ α := by
    rw [abs_le]; constructor <;> linarith [hθA_mem.1, hθA_mem.2, hθB_mem.1, hθB_mem.2]
  rw [hθA_eq, hθB_eq, InnerProductGeometry.angle_smul_left_of_pos _ _ hA_pos,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hB_pos,
    angle_planarUnitVec_eq_abs_sub (hdiff.trans hαpi.le)]
  exact hdiff

/-- Converse circular-isoptic theorem: if `β : ℝ → (0, π / 2)` is a $2\pi$-periodic $C^2$
chord-angle profile with `|β'(ψ)| < 1`, positive support curvature, and
`β(ψ) + β(ψ + π - α) = α`, then the reconstructed convex body
`ConvexBody.planarSupportBody (fun ψ ↦ r * Real.sin (β ψ)) hu` has circular isoptic
`Metric.sphere 0 r` of angle `α`. -/
theorem isCircularIsoptic_planarSupportBody_of_chordAngle {r α : ℝ} (hr : 0 < r)
    (hα0 : 0 < α) (hαpi : α < Real.pi) {β : ℝ → ℝ}
    (hβ_mem : ∀ ψ, β ψ ∈ Ioo 0 (Real.pi / 2))
    (hβ_per : Function.Periodic β (2 * Real.pi))
    (hβ_c2 : ContDiff ℝ 2 β)
    (hβ_deriv : ∀ ψ, |deriv β ψ| < 1)
    (hβ_curv : ∀ ψ,
      0 < deriv (deriv β) ψ * Real.cos (β ψ) + (1 - deriv β ψ ^ 2) * Real.sin (β ψ))
    (hβ_eq : ∀ ψ, β ψ + β (ψ + Real.pi - α) = α) :
    IsCircularIsoptic
      (ConvexBody.planarSupportBody (fun ψ ↦ r * Real.sin (β ψ))
        (isPlanarSupportFun_mul_sin_of_chordAngle hr hβ_mem hβ_per hβ_c2 hβ_curv))
      0 r α := by
  set hu := isPlanarSupportFun_mul_sin_of_chordAngle hr hβ_mem hβ_per hβ_c2 hβ_curv
  have hderiv_u : ∀ ψ, deriv (fun t ↦ r * Real.sin (β t)) ψ =
      r * Real.cos (β ψ) * deriv β ψ := fun ψ ↦ by
    have hd : HasDerivAt β (deriv β ψ) ψ := (hβ_c2.differentiable (by norm_num) ψ).hasDerivAt
    have h1 : HasDerivAt (fun s ↦ r * Real.sin (β s)) (r * (Real.cos (β ψ) * deriv β ψ)) ψ :=
      ((Real.hasDerivAt_sin (β ψ)).comp ψ hd).const_mul r
    rw [h1.deriv]; ring
  refine isCircularIsoptic_origin_of_contact hr hα0 hαpi hβ_c2.continuous hβ_mem hβ_eq
    (ConvexBody.innerSupportFun_planarSupportBody _ hu)
    (ConvexBody.planarSupportCurve_mem_planarSupportBody hu)
    (ConvexBody.inner_planarSupportCurve_planarUnitVec _) fun ψ ↦ ?_
  have htan : inner ℝ (ConvexBody.planarSupportCurve (fun t ↦ r * Real.sin (β t)) ψ)
      (ConvexBody.planarTangentVec ψ) = r * Real.cos (β ψ) * deriv β ψ := by
    rw [ConvexBody.planarSupportCurve_def, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, ConvexBody.inner_planarUnitVec_planarTangentVec,
      real_inner_self_eq_norm_sq, ConvexBody.norm_planarTangentVec, hderiv_u ψ]
    ring
  have hcos : 0 < r * Real.cos (β ψ) :=
    mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith [(hβ_mem ψ).1], (hβ_mem ψ).2⟩)
  rw [htan, abs_mul, abs_of_pos hcos]
  exact mul_lt_of_lt_one_right hcos (hβ_deriv ψ)

/-! ### Monge's orthoptic circle of an ellipse -/

private noncomputable def ellipseScaleCLM (a b : ℝ) : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[a * x 0, b * x 1]
      map_add' := fun x y ↦ by apply plane_eq_of_coords <;> · simp; ring
      map_smul' := fun c x ↦ by apply plane_eq_of_coords <;> · simp; ring }

private lemma ellipseScaleCLM_zero (a b : ℝ) (x : Plane) :
    ellipseScaleCLM a b x 0 = a * x 0 := rfl

private lemma ellipseScaleCLM_one (a b : ℝ) (x : Plane) :
    ellipseScaleCLM a b x 1 = b * x 1 := rfl

/-- The compact solid axis-aligned ellipse centered at `O` with semi-axes `a` and `b`:
`O +ᵥ {(a x₀, b x₁) | x₀² + x₁² ≤ 1}`. -/
noncomputable def ellipseBody (O : Plane) (a b : ℝ) : ConvexBody Plane :=
  O +ᵥ (ConvexBody.closedBall (0 : Plane) 1 zero_le_one).map (ellipseScaleCLM a b)

/-- Inner support function of `ellipseBody O a b` (`0 < a`, `0 < b`) along `planarUnitVec ψ`. -/
theorem innerSupportFun_ellipseBody (O : Plane) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    (ellipseBody O a b).innerSupportFun (ConvexBody.planarUnitVec ψ) =
      inner ℝ O (ConvexBody.planarUnitVec ψ) +
        Real.sqrt ((a * Real.cos ψ) ^ 2 + (b * Real.sin ψ) ^ 2) := by
  set u : ℝ := Real.sqrt ((a * Real.cos ψ) ^ 2 + (b * Real.sin ψ) ^ 2)
  have hu_sq : u ^ 2 = (a * Real.cos ψ) ^ 2 + (b * Real.sin ψ) ^ 2 := Real.sq_sqrt (by positivity)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr <| by
    have hsc := Real.sin_sq_add_cos_sq ψ
    by_cases hc : Real.cos ψ = 0
    · have hs : Real.sin ψ ^ 2 = 1 := by rw [hc] at hsc; linarith
      nlinarith [sq_pos_of_pos hb]
    · nlinarith [sq_pos_of_ne_zero (mul_ne_zero ha.ne' hc), sq_nonneg (b * Real.sin ψ)]
  rw [ellipseBody, ConvexBody.innerSupportFun_vadd]
  congr 1
  set E₀ := (ConvexBody.closedBall (0 : Plane) 1 zero_le_one).map (ellipseScaleCLM a b)
  refine le_antisymm (E₀.innerSupportFun_le_iff.mpr fun y hy ↦ ?_) ?_
  · obtain ⟨z, hz, rfl⟩ := ConvexBody.mem_map.mp hy
    rw [ConvexBody.mem_closedBall, dist_zero_right] at hz
    have hz_sq : z 0 ^ 2 + z 1 ^ 2 ≤ 1 := by rw [← norm_sq_plane_eq]; nlinarith [norm_nonneg z]
    rw [inner_plane_eq, ellipseScaleCLM_zero, ellipseScaleCLM_one,
      ConvexBody.planarUnitVec_zero_coord, ConvexBody.planarUnitVec_one_coord]
    have hdiff : u ^ 2 - (a * z 0 * Real.cos ψ + b * z 1 * Real.sin ψ) ^ 2 =
        (1 - z 0 ^ 2 - z 1 ^ 2) * ((a * Real.cos ψ) ^ 2 + (b * Real.sin ψ) ^ 2) +
          (z 0 * (b * Real.sin ψ) - z 1 * (a * Real.cos ψ)) ^ 2 := by rw [hu_sq]; ring
    nlinarith [sq_nonneg (z 0 * (b * Real.sin ψ) - z 1 * (a * Real.cos ψ)),
      sq_nonneg (a * Real.cos ψ), sq_nonneg (b * Real.sin ψ)]
  · set w : Plane := !₂[a * Real.cos ψ / u, b * Real.sin ψ / u]
    have hw0 : w 0 = a * Real.cos ψ / u := rfl
    have hw1 : w 1 = b * Real.sin ψ / u := rfl
    have hw_mem : ellipseScaleCLM a b w ∈ (E₀ : Set Plane) := by
      refine ConvexBody.mem_map.mpr ⟨w, ?_, rfl⟩
      rw [ConvexBody.mem_closedBall, dist_zero_right]
      have hsq : ‖w‖ ^ 2 = 1 := by
        rw [norm_sq_plane_eq, hw0, hw1, div_pow, div_pow, ← add_div, ← hu_sq,
          div_self (sq_pos_of_pos hu_pos).ne']
      nlinarith [norm_nonneg w]
    have hval : inner ℝ (ellipseScaleCLM a b w) (ConvexBody.planarUnitVec ψ) = u := by
      rw [inner_plane_eq, ellipseScaleCLM_zero, ellipseScaleCLM_one, hw0, hw1,
        ConvexBody.planarUnitVec_zero_coord, ConvexBody.planarUnitVec_one_coord]
      have hne : u ≠ 0 := hu_pos.ne'
      calc a * (a * Real.cos ψ / u) * Real.cos ψ + b * (b * Real.sin ψ / u) * Real.sin ψ
          = ((a * Real.cos ψ) ^ 2 + (b * Real.sin ψ) ^ 2) / u := by field_simp [hne]
        _ = u ^ 2 / u := by rw [hu_sq]
        _ = u := by rw [sq, mul_div_cancel_right₀ _ hne]
    exact hval ▸ E₀.inner_le_innerSupportFun _ hw_mem

/-- Monge's orthoptic circle theorem: for any center `O : Plane` and positive semi-axes
`0 < a`, `0 < b`, the solid ellipse `ellipseBody O a b` has circular `π / 2`-isoptic
`Metric.sphere O (Real.sqrt (a ^ 2 + b ^ 2))`. -/
theorem isCircularIsoptic_ellipseBody (O : Plane) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsCircularIsoptic (ellipseBody O a b) O (Real.sqrt (a ^ 2 + b ^ 2)) (Real.pi / 2) := by
  set r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  set u : ℝ → ℝ := fun ψ ↦ Real.sqrt ((a * Real.cos ψ) ^ 2 + (b * Real.sin ψ) ^ 2)
  have hu_sq : ∀ ψ, u ψ ^ 2 = (a * Real.cos ψ) ^ 2 + (b * Real.sin ψ) ^ 2 := fun ψ ↦
    Real.sq_sqrt (by positivity)
  have hu_pos : ∀ ψ, 0 < u ψ := fun ψ ↦ Real.sqrt_pos.mpr <| by
    have hsc := Real.sin_sq_add_cos_sq ψ
    by_cases hc : Real.cos ψ = 0
    · have hs : Real.sin ψ ^ 2 = 1 := by rw [hc] at hsc; linarith
      nlinarith [sq_pos_of_pos hb]
    · nlinarith [sq_pos_of_ne_zero (mul_ne_zero ha.ne' hc), sq_nonneg (b * Real.sin ψ)]
  have hu_compl : ∀ ψ, u ψ ^ 2 + u (ψ + Real.pi / 2) ^ 2 = r ^ 2 := fun ψ ↦ by
    rw [hu_sq, hu_sq, hr_sq, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    linear_combination (a ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq ψ
  have hu_lt_r : ∀ ψ, u ψ < r := fun ψ ↦ by
    nlinarith [hu_compl ψ, sq_pos_of_pos (hu_pos (ψ + Real.pi / 2)), (hu_pos ψ).le, hr.le]
  set β : ℝ → ℝ := fun ψ ↦ Real.arcsin (u ψ / r)
  have hβ_cont : Continuous β := by
    refine Real.continuous_arcsin.comp (Continuous.div_const (Real.continuous_sqrt.comp ?_) r)
    exact ((continuous_const.mul Real.continuous_cos).pow 2).add
      ((continuous_const.mul Real.continuous_sin).pow 2)
  have hβ_mem : ∀ ψ, β ψ ∈ Ioo 0 (Real.pi / 2) := fun ψ ↦
    ⟨Real.arcsin_pos.mpr (div_pos (hu_pos ψ) hr),
      Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hr).mpr (hu_lt_r ψ))⟩
  have hsin_β : ∀ ψ, r * Real.sin (β ψ) = u ψ := fun ψ ↦ by
    rw [Real.sin_arcsin (by linarith [div_pos (hu_pos ψ) hr])
      ((div_le_one hr).mpr (hu_lt_r ψ).le), mul_div_cancel₀ _ hr.ne']
  have hcos_β : ∀ ψ, r * Real.cos (β ψ) = u (ψ + Real.pi / 2) := fun ψ ↦ by
    have hcos_pos : 0 < r * Real.cos (β ψ) :=
      mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith [(hβ_mem ψ).1, Real.pi_pos], (hβ_mem ψ).2⟩)
    have hsq_eq : (r * Real.cos (β ψ)) ^ 2 = u (ψ + Real.pi / 2) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (β ψ)
      have hs : (r * Real.sin (β ψ)) ^ 2 = u ψ ^ 2 := by rw [hsin_β]
      nlinarith [hu_compl ψ]
    nlinarith [hu_pos (ψ + Real.pi / 2)]
  have hβ_eq : ∀ ψ, β ψ + β (ψ + Real.pi - Real.pi / 2) = Real.pi / 2 := fun ψ ↦ by
    rw [show ψ + Real.pi - Real.pi / 2 = ψ + Real.pi / 2 by ring]
    have hsin_eq : Real.sin (β (ψ + Real.pi / 2)) = Real.sin (Real.pi / 2 - β ψ) := by
      rw [Real.sin_pi_div_two_sub]
      exact mul_left_cancel₀ hr.ne' ((hsin_β (ψ + Real.pi / 2)).trans (hcos_β ψ).symm)
    have harc := congr_arg Real.arcsin hsin_eq
    rw [Real.arcsin_sin (by linarith [(hβ_mem (ψ + Real.pi / 2)).1, Real.pi_pos])
        (hβ_mem (ψ + Real.pi / 2)).2.le,
      Real.arcsin_sin (by linarith [(hβ_mem ψ).2, Real.pi_pos])
        (by linarith [(hβ_mem ψ).1])] at harc
    linarith
  set E₀ := (ConvexBody.closedBall (0 : Plane) 1 zero_le_one).map (ellipseScaleCLM a b)
  let w : ℝ → Plane := fun ψ ↦ !₂[a * Real.cos ψ / u ψ, b * Real.sin ψ / u ψ]
  have hw0 : ∀ ψ, w ψ 0 = a * Real.cos ψ / u ψ := fun _ ↦ rfl
  have hw1 : ∀ ψ, w ψ 1 = b * Real.sin ψ / u ψ := fun _ ↦ rfl
  let q : ℝ → Plane := fun ψ ↦ ellipseScaleCLM a b (w ψ)
  have hq_mem : ∀ ψ, q ψ ∈ (E₀ : Set Plane) := fun ψ ↦ by
    refine ConvexBody.mem_map.mpr ⟨w ψ, ?_, rfl⟩
    rw [ConvexBody.mem_closedBall, dist_zero_right]
    have hsq : ‖w ψ‖ ^ 2 = 1 := by
      rw [norm_sq_plane_eq, hw0, hw1, div_pow, div_pow, ← add_div, ← hu_sq ψ,
        div_self (sq_pos_of_pos (hu_pos ψ)).ne']
    nlinarith [norm_nonneg (w ψ)]
  have hq_norm : ∀ ψ, inner ℝ (q ψ) (ConvexBody.planarUnitVec ψ) = r * Real.sin (β ψ) := fun ψ ↦ by
    rw [hsin_β ψ, inner_plane_eq, ellipseScaleCLM_zero, ellipseScaleCLM_one, hw0, hw1,
      ConvexBody.planarUnitVec_zero_coord, ConvexBody.planarUnitVec_one_coord]
    have hne : u ψ ≠ 0 := (hu_pos ψ).ne'
    calc a * (a * Real.cos ψ / u ψ) * Real.cos ψ + b * (b * Real.sin ψ / u ψ) * Real.sin ψ
        = ((a * Real.cos ψ) ^ 2 + (b * Real.sin ψ) ^ 2) / u ψ := by field_simp [hne]
      _ = u ψ ^ 2 / u ψ := by rw [hu_sq ψ]
      _ = u ψ := by rw [sq, mul_div_cancel_right₀ _ hne]
  have hsupp₀ : ∀ ψ, E₀.innerSupportFun (ConvexBody.planarUnitVec ψ) = r * Real.sin (β ψ) :=
    fun ψ ↦ by
      have h := innerSupportFun_ellipseBody 0 ha hb ψ
      simpa [ellipseBody, zero_vadd, hsin_β ψ] using h
  have hq_tan : ∀ ψ, |inner ℝ (q ψ) (ConvexBody.planarTangentVec ψ)| < r * Real.cos (β ψ) :=
    fun ψ ↦ by
      rw [hcos_β ψ, inner_plane_eq, ellipseScaleCLM_zero, ellipseScaleCLM_one, hw0, hw1,
        ConvexBody.planarTangentVec_zero_coord, ConvexBody.planarTangentVec_one_coord]
      have hne : u ψ ≠ 0 := (hu_pos ψ).ne'
      have htan_eq : a * (a * Real.cos ψ / u ψ) * -Real.sin ψ +
          b * (b * Real.sin ψ / u ψ) * Real.cos ψ =
          ((b ^ 2 - a ^ 2) * Real.sin ψ * Real.cos ψ) / u ψ := by field_simp [hne]; ring
      rw [htan_eq, abs_div, abs_of_pos (hu_pos ψ), div_lt_iff₀ (hu_pos ψ)]
      have hid : (u (ψ + Real.pi / 2) * u ψ) ^ 2 -
          ((b ^ 2 - a ^ 2) * Real.sin ψ * Real.cos ψ) ^ 2 = (a * b) ^ 2 := by
        rw [mul_pow, hu_sq (ψ + Real.pi / 2), hu_sq ψ, Real.cos_add_pi_div_two,
          Real.sin_add_pi_div_two]
        linear_combination
          (a ^ 2 * b ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2 + 1)) * Real.sin_sq_add_cos_sq ψ
      have hprod_pos : 0 < u (ψ + Real.pi / 2) * u ψ := mul_pos (hu_pos _) (hu_pos _)
      have hab_pos : 0 < (a * b) ^ 2 := sq_pos_of_pos (mul_pos ha hb)
      have hsq_lt : |((b ^ 2 - a ^ 2) * Real.sin ψ * Real.cos ψ)| ^ 2 <
          (u (ψ + Real.pi / 2) * u ψ) ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg ((b ^ 2 - a ^ 2) * Real.sin ψ * Real.cos ψ)]
  have hiso₀ : IsCircularIsoptic E₀ 0 r (Real.pi / 2) :=
    isCircularIsoptic_origin_of_contact hr (by positivity) (by linarith [Real.pi_pos])
      hβ_cont hβ_mem hβ_eq hsupp₀ hq_mem hq_norm hq_tan
  rw [isCircularIsoptic_def] at hiso₀ ⊢
  rcases hiso₀ with ⟨_, hsub₀, hang₀⟩
  refine ⟨hr, fun x hx ↦ ?_, fun P hP ↦ ?_⟩
  · have hx₀ : -O + x ∈ E₀ := ConvexBody.mem_vadd.mp hx
    have hb := hsub₀ hx₀
    rw [Metric.mem_ball, dist_zero_right] at hb
    rwa [Metric.mem_ball, dist_eq_norm, show x - O = -O + x by abel]
  · have hPO : P - O ∈ Metric.sphere (0 : Plane) r := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hP
    have hshift := angleOfSight_vadd E₀ O (P - O)
    rw [add_sub_cancel] at hshift
    exact hshift.trans (hang₀ (P - O) hPO)

/-- A non-circular ellipse (`a ≠ b`, `0 < a`, `0 < b`) is not a disk. -/
theorem not_isDisk_ellipseBody (O : Plane) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ¬ IsDisk (ellipseBody O a b) := by
  intro hdisk
  have hiso := isCircularIsoptic_ellipseBody O ha hb
  have hset := eq_closedBall_of_isCircularIsoptic_of_isDisk hiso
    (by positivity) (by linarith [Real.pi_pos]) hdisk
  set ρ := Real.sqrt (a ^ 2 + b ^ 2) * Real.sin ((Real.pi / 2) / 2)
  have hρ_nn : 0 ≤ ρ := mul_nonneg (Real.sqrt_nonneg _)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))
  have hbody : ellipseBody O a b = ConvexBody.closedBall O ρ hρ_nn :=
    SetLike.ext' (hset.trans (ConvexBody.coe_closedBall O ρ hρ_nn).symm)
  have hs0 := congr_arg (fun K : ConvexBody Plane ↦ K.innerSupportFun (ConvexBody.planarUnitVec 0))
    hbody
  have hs1 := congr_arg (fun K : ConvexBody Plane ↦
    K.innerSupportFun (ConvexBody.planarUnitVec (Real.pi / 2))) hbody
  rw [innerSupportFun_ellipseBody O ha hb 0,
    innerSupportFun_closedBall O hρ_nn (ConvexBody.norm_planarUnitVec 0), Real.cos_zero,
    Real.sin_zero, mul_one, mul_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq ha.le] at hs0
  rw [innerSupportFun_ellipseBody O ha hb (Real.pi / 2),
    innerSupportFun_closedBall O hρ_nn (ConvexBody.norm_planarUnitVec (Real.pi / 2)),
    Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq hb.le] at hs1
  exact hab (by linarith)

end Papers.arxiv_2504_02907
