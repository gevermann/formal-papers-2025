module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Albers, Lael Edwards-Costa, Serge
   Tabachnikov, "Outer length billiards on a large scale", arXiv:2510.08370,
   https://arxiv.org/abs/2510.08370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08370.GeneratingFunction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Invariant Area Form and Asymptotic Limit at Infinity

This module formalizes the invariant area form and its radial limit at infinity from Section 2
of `arXiv:2510.08370` (`Fourth_v3.tex`, lines 235–311):

- `Papers.arxiv_2510_08370.SupportOval.planarDet_tangentIntersect_derivs`: Jacobian determinant
  $\omega_0(\partial_\alpha \Phi, \partial_{\alpha'} \Phi) = -s_1 s_2 / \sin\varphi$ of the
  normal-angle parameterization.
- `Papers.arxiv_2510_08370.SupportOval.billiardAreaFormFactor` and
  `Papers.arxiv_2510_08370.SupportOval.invariantForm_eq_factor_mul_areaForm`: proportionality
  $\omega_A = \cot(\varphi/2)(|Ax|^{-1} + |Ax'|^{-1})\,\omega_0$ between the invariant 2-form
  $\omega = -\partial^2_{\alpha\alpha'} H\, d\alpha \wedge d\alpha'$ and the standard planar area
  form $\omega_0$ (Remark and Lemma `lm:form`).
- `Papers.arxiv_2510_08370.SupportOval.tendsto_billiardAreaFormFactor_atTop`: radial asymptotic
  limit $\lim_{r \to \infty} C_{(r,\psi)} = 4 / w_\gamma(\psi)$ (Lemma `lm:fforminfty`).

## Main declarations

- `Papers.arxiv_2510_08370.SupportOval.planarDet_tangentIntersect_derivs`: Jacobian determinant
  of `SupportOval.tangentIntersect`.
- `Papers.arxiv_2510_08370.SupportOval.billiardAreaFormFactor` and
  `Papers.arxiv_2510_08370.SupportOval.invariantForm_eq_factor_mul_areaForm`: invariant area
  form factor $C_A$ (`lm:form`).
- `Papers.arxiv_2510_08370.SupportOval.tendsto_billiardAreaFormFactor_atTop`: radial limit of
  $C_A$ at infinity (`lm:fforminfty`).

## Source correspondence

- `Fourth_v3.tex` (`arXiv:2510.08370`, Section 2 lines 235–311:
  Remark, Lemma `lm:form`, and Lemma `lm:fforminfty`). Note that in the Remark (lines 235–244),
  $\omega = -\frac{|Ax| + |Ax'|}{2\cos^2((\alpha'-\alpha)/2)}\, d\alpha \wedge d\alpha'$ carries a
  minus sign because $(\alpha, \alpha') \mapsto A$ has negative Jacobian determinant
  $\det(\partial_\alpha A, \partial_{\alpha'} A) = -|Ax||Ax'| / \sin\varphi < 0$, yielding
  $\omega_A = +C_A \omega_0$ with $C_A > 0$.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology ConvexBody

namespace Papers.arxiv_2510_08370

namespace SupportOval

variable (γ : SupportOval)

/-! ### Jacobian Determinant and Invariant Area Form (Lemma `lm:form`) -/

/-- Oriented determinant of the partial derivatives of $\Phi(\alpha, \alpha') =
\gamma.\mathrm{tangentIntersect}\ \alpha\ \alpha'$ (Remark and Lemma `lm:form`):
$\omega_0(\partial_\alpha \Phi, \partial_{\alpha'} \Phi) =
-\frac{s_1(\alpha, \alpha') s_2(\alpha, \alpha')}{\sin\varphi}$
with $\varphi = \pi - (\alpha' - \alpha)$. -/
theorem planarDet_tangentIntersect_derivs {α α' : ℝ} (hsin : Real.sin (α' - α) ≠ 0) :
    planarDet (deriv (fun t ↦ γ.tangentIntersect t α') α)
      (deriv (fun t ↦ γ.tangentIntersect α t) α') =
      -(γ.tangentLen₁ α α' * γ.tangentLen₂ α α') / Real.sin (Real.pi - (α' - α)) := by
  rw [(γ.hasDerivAt_tangentIntersect_left hsin).deriv,
    (γ.hasDerivAt_tangentIntersect_right hsin).deriv]
  simp only [planarDet_def, PiLp.smul_apply, smul_eq_mul, planarTangentVec_zero_coord,
    planarTangentVec_one_coord, Real.sin_pi_sub]
  have hid : (-Real.sin α') * Real.cos α - Real.cos α' * (-Real.sin α) = -Real.sin (α' - α) := by
    rw [Real.sin_sub]
    ring
  calc (γ.tangentLen₁ α α' / Real.sin (α' - α) * -Real.sin α') *
          (γ.tangentLen₂ α α' / Real.sin (α' - α) * Real.cos α) -
        (γ.tangentLen₁ α α' / Real.sin (α' - α) * Real.cos α') *
          (γ.tangentLen₂ α α' / Real.sin (α' - α) * -Real.sin α)
      = (γ.tangentLen₁ α α' / Real.sin (α' - α)) * (γ.tangentLen₂ α α' / Real.sin (α' - α)) *
          ((-Real.sin α') * Real.cos α - Real.cos α' * (-Real.sin α)) := by ring
    _ = (γ.tangentLen₁ α α' / Real.sin (α' - α)) * (γ.tangentLen₂ α α' / Real.sin (α' - α)) *
          (-Real.sin (α' - α)) := by rw [hid]
    _ = -(γ.tangentLen₁ α α' * γ.tangentLen₂ α α') / Real.sin (α' - α) := by
          field_simp [hsin]

/-- Area-form proportionality factor
$C_A = \cot(\varphi / 2) \left(\frac{1}{|Ax|} + \frac{1}{|Ax'|}\right)$
relating the invariant 2-form $\omega_A$ to the standard planar area form $\omega_0$
(Lemma `lm:form`). -/
noncomputable def billiardAreaFormFactor (A : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.tan (γ.tangentAngle A / 2))⁻¹ *
    ((dist A (γ.negTangentPt A))⁻¹ + (dist A (γ.posTangentPt A))⁻¹)

/-- Definitional unfolding of `SupportOval.billiardAreaFormFactor`. -/
theorem billiardAreaFormFactor_def (A : EuclideanSpace ℝ (Fin 2)) :
    γ.billiardAreaFormFactor A =
      (Real.tan (γ.tangentAngle A / 2))⁻¹ *
        ((dist A (γ.negTangentPt A))⁻¹ + (dist A (γ.posTangentPt A))⁻¹) := (rfl)

/-- Proportionality of the invariant area form $\omega_A = -\partial^2_{\alpha\alpha'} H\,
d\alpha \wedge d\alpha'$ to the standard planar area form $\omega_0$ (Lemma `lm:form`):
$\omega_A = \cot(\varphi / 2) \left(\frac{1}{|Ax|} + \frac{1}{|Ax'|}\right) \omega_0$. -/
theorem invariantForm_eq_factor_mul_areaForm {A : EuclideanSpace ℝ (Fin 2)}
    (hA : A ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    let α := γ.negTangentAngle A
    let α' := γ.posTangentAngle A
    let φ := γ.tangentAngle A
    (γ.tangentLen₁ α α' + γ.tangentLen₂ α α') / (2 * Real.sin (φ / 2) ^ 2) =
      γ.billiardAreaFormFactor A *
        |planarDet (deriv (fun t ↦ γ.tangentIntersect t α') α)
          (deriv (fun t ↦ γ.tangentIntersect α t) α')| := by
  intro α α' φ
  obtain ⟨⟨hgt, hlt⟩, _, _⟩ := γ.posTangentAngle_spec hA
  obtain ⟨hφ0, hφpi⟩ := γ.tangentAngle_mem_Ioo hA
  have hsin_diff : 0 < Real.sin (α' - α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_φ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφpi
  have hsin_half : Real.sin (φ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcos_half : Real.cos (φ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hd1 : 0 < dist A (γ.negTangentPt A) := (γ.sub_negTangentPt_eq hA).2
  have hd2 : 0 < dist A (γ.posTangentPt A) := (γ.posTangentPt_sub_eq hA).2
  rw [γ.planarDet_tangentIntersect_derivs hsin_diff.ne', ← tangentAngle_def]
  change (γ.tangentLen₁ α α' + γ.tangentLen₂ α α') / (2 * Real.sin (φ / 2) ^ 2) =
    γ.billiardAreaFormFactor A * |-(γ.tangentLen₁ α α' * γ.tangentLen₂ α α') / Real.sin φ|
  rw [γ.tangentLen₁_negTangentPt hA, γ.tangentLen₂_negTangentPt hA]
  have habs : |-(dist A (γ.negTangentPt A) * dist A (γ.posTangentPt A)) / Real.sin φ| =
      (dist A (γ.negTangentPt A) * dist A (γ.posTangentPt A)) / Real.sin φ := by
    rw [neg_div, abs_neg, abs_of_pos (div_pos (mul_pos hd1 hd2) hsin_φ)]
  rw [habs, billiardAreaFormFactor_def, Real.tan_eq_sin_div_cos]
  change (dist A (γ.negTangentPt A) + dist A (γ.posTangentPt A)) / (2 * Real.sin (φ / 2) ^ 2) =
    (Real.sin (φ / 2) / Real.cos (φ / 2))⁻¹ *
      ((dist A (γ.negTangentPt A))⁻¹ + (dist A (γ.posTangentPt A))⁻¹) *
      (dist A (γ.negTangentPt A) * dist A (γ.posTangentPt A) / Real.sin φ)
  have hsin_dbl : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    have : φ = 2 * (φ / 2) := by ring
    conv_lhs => rw [this]
    rw [Real.sin_two_mul]
  rw [hsin_dbl]
  field_simp [hsin_half, hcos_half, hd1.ne', hd2.ne']
  ring

/-! ### Radial Asymptotic Limit of the Invariant Area Form at Infinity (Lemma `lm:fforminfty`) -/

private lemma exists_shift_mem_Ico_neg_pi (t : ℝ) :
    ∃ k : ℤ, t - k * (2 * Real.pi) ∈ Ico (-Real.pi) Real.pi := by
  refine ⟨⌊(t + Real.pi) / (2 * Real.pi)⌋, ?_, ?_⟩
  · have h1 := Int.floor_le ((t + Real.pi) / (2 * Real.pi))
    have h2 : 0 < 2 * Real.pi := by positivity
    have h3 := (mul_le_mul_iff_of_pos_right h2).mpr h1
    rw [div_mul_cancel₀ _ h2.ne'] at h3
    linarith
  · have h1 := Int.lt_floor_add_one ((t + Real.pi) / (2 * Real.pi))
    have h2 : 0 < 2 * Real.pi := by positivity
    have h3 := (mul_lt_mul_iff_of_pos_right h2).mpr h1
    rw [div_mul_cancel₀ _ h2.ne'] at h3
    linarith

private lemma exists_bound_support_and_deriv :
    ∃ M₀ M₁ : ℝ, 0 < M₀ ∧ 0 < M₁ ∧
      (∀ θ : ℝ, γ.support θ ≤ M₀) ∧
      (∀ θ : ℝ, |deriv γ.support θ| ≤ M₁) ∧
      (∀ θ : ℝ, ‖planarSupportCurve γ.support θ‖ ≤ M₀ + M₁) := by
  have hp0 : ContDiff ℝ 0 γ.support := γ.contDiff_support.of_le zero_le_three
  have hp1 : ContDiff ℝ 1 γ.support := γ.contDiff_support.of_le (by norm_num)
  have hd1 : ContDiff ℝ 0 (deriv γ.support) := (contDiff_succ_iff_deriv.mp hp1).2.2
  have hIcc_ne : (Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, Real.two_pi_pos.le⟩
  obtain ⟨θ₀, _, hmax₀⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hp0.continuous.continuousOn
  obtain ⟨θ₁, _, hmax₁⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hd1.continuous.abs.continuousOn
  refine ⟨max (γ.support θ₀) 1, max |deriv γ.support θ₁| 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_, ?_, ?_⟩
  · intro θ
    obtain ⟨k, hk⟩ := exists_shift_mem_Ico_neg_pi (θ - Real.pi)
    have hmem : (θ - Real.pi) - k * (2 * Real.pi) + Real.pi ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have hper : γ.support ((θ - Real.pi) - k * (2 * Real.pi) + Real.pi) = γ.support θ := by
      have harg : (θ - Real.pi) - k * (2 * Real.pi) + Real.pi = θ + (-k : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg]
      exact γ.periodic_support.int_mul (-k) θ
    rw [← hper]
    exact (hmax₀ hmem).trans (le_max_left _ _)
  · intro θ
    obtain ⟨k, hk⟩ := exists_shift_mem_Ico_neg_pi (θ - Real.pi)
    have hmem : (θ - Real.pi) - k * (2 * Real.pi) + Real.pi ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have hper : deriv γ.support ((θ - Real.pi) - k * (2 * Real.pi) + Real.pi) =
        deriv γ.support θ := by
      have harg : (θ - Real.pi) - k * (2 * Real.pi) + Real.pi = θ + (-k : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg]
      exact γ.periodic_deriv_support.int_mul (-k) θ
    rw [← hper]
    exact (hmax₁ hmem).trans (le_max_left _ _)
  · intro θ
    obtain ⟨k, hk⟩ := exists_shift_mem_Ico_neg_pi (θ - Real.pi)
    have hmem : (θ - Real.pi) - k * (2 * Real.pi) + Real.pi ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have hper₀ : γ.support ((θ - Real.pi) - k * (2 * Real.pi) + Real.pi) = γ.support θ := by
      have harg : (θ - Real.pi) - k * (2 * Real.pi) + Real.pi = θ + (-k : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg]
      exact γ.periodic_support.int_mul (-k) θ
    have hper₁ : deriv γ.support ((θ - Real.pi) - k * (2 * Real.pi) + Real.pi) =
        deriv γ.support θ := by
      have harg : (θ - Real.pi) - k * (2 * Real.pi) + Real.pi = θ + (-k : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg]
      exact γ.periodic_deriv_support.int_mul (-k) θ
    have hb0 : γ.support θ ≤ max (γ.support θ₀) 1 := by
      rw [← hper₀]; exact (hmax₀ hmem).trans (le_max_left _ _)
    have hb1 : |deriv γ.support θ| ≤ max |deriv γ.support θ₁| 1 := by
      rw [← hper₁]; exact (hmax₁ hmem).trans (le_max_left _ _)
    rw [planarSupportCurve_def]
    calc ‖γ.support θ • planarUnitVec θ + deriv γ.support θ • planarTangentVec θ‖
        ≤ ‖γ.support θ • planarUnitVec θ‖ + ‖deriv γ.support θ • planarTangentVec θ‖ :=
          norm_add_le _ _
      _ = |γ.support θ| * ‖planarUnitVec θ‖ + |deriv γ.support θ| * ‖planarTangentVec θ‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = γ.support θ + |deriv γ.support θ| := by
          rw [norm_planarUnitVec, norm_planarTangentVec, mul_one, mul_one,
            abs_of_pos (γ.support_pos θ)]
      _ ≤ max (γ.support θ₀) 1 + max |deriv γ.support θ₁| 1 := add_le_add hb0 hb1

private lemma tendsto_periodic_of_cos_sin {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) {θ : ℝ → ℝ}
    (hcos : Tendsto (fun r ↦ Real.cos (θ r)) atTop (nhds 1))
    (hsin : Tendsto (fun r ↦ Real.sin (θ r)) atTop (nhds 0)) :
    Tendsto (fun r ↦ f (θ r)) atTop (nhds (f 0)) := by
  let k : ℝ → ℤ := fun r ↦ ⌊(θ r + Real.pi) / (2 * Real.pi)⌋
  let θ0 : ℝ → ℝ := fun r ↦ θ r - k r * (2 * Real.pi)
  have hθ0_mem : ∀ r, θ0 r ∈ Ico (-Real.pi) Real.pi := by
    intro r
    refine ⟨?_, ?_⟩
    · have h1 := Int.floor_le ((θ r + Real.pi) / (2 * Real.pi))
      have h2 : 0 < 2 * Real.pi := by positivity
      have h3 := (mul_le_mul_iff_of_pos_right h2).mpr h1
      rw [div_mul_cancel₀ _ h2.ne'] at h3
      dsimp only [θ0, k]; linarith
    · have h1 := Int.lt_floor_add_one ((θ r + Real.pi) / (2 * Real.pi))
      have h2 : 0 < 2 * Real.pi := by positivity
      have h3 := (mul_lt_mul_iff_of_pos_right h2).mpr h1
      rw [div_mul_cancel₀ _ h2.ne'] at h3
      dsimp only [θ0, k]; linarith
  have hcos_eq : ∀ r, Real.cos (θ0 r) = Real.cos (θ r) := by
    intro r
    have harg : θ0 r = θ r + (-k r : ℤ) * (2 * Real.pi) := by dsimp only [θ0]; push_cast; ring
    rw [harg]
    exact Real.cos_periodic.int_mul (-k r) (θ r)
  have hsin_eq : ∀ r, Real.sin (θ0 r) = Real.sin (θ r) := by
    intro r
    have harg : θ0 r = θ r + (-k r : ℤ) * (2 * Real.pi) := by dsimp only [θ0]; push_cast; ring
    rw [harg]
    exact Real.sin_periodic.int_mul (-k r) (θ r)
  have hf_eq : ∀ r, f (θ r) = f (θ0 r) := by
    intro r
    have harg : θ0 r = θ r + (-k r : ℤ) * (2 * Real.pi) := by dsimp only [θ0]; push_cast; ring
    rw [harg]
    exact (hf_per.int_mul (-k r) (θ r)).symm
  have hev_cos : ∀ᶠ r in atTop, 0 < Real.cos (θ r) := hcos.eventually (Ioi_mem_nhds zero_lt_one)
  have hev_eq : (fun r ↦ Real.arcsin (Real.sin (θ r))) =ᶠ[atTop] θ0 := by
    filter_upwards [hev_cos] with r hr
    rw [← hsin_eq r]
    have hcos_pos : 0 < Real.cos (θ0 r) := by rwa [hcos_eq r]
    have hlo : -(Real.pi / 2) ≤ θ0 r := by
      by_contra hlt
      push Not at hlt
      have hnonpos : Real.cos (θ0 r) ≤ 0 := by
        rw [← Real.cos_neg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [(hθ0_mem r).1])
      linarith
    have hhi : θ0 r ≤ Real.pi / 2 := by
      by_contra hgt
      push Not at hgt
      have hnonpos : Real.cos (θ0 r) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [(hθ0_mem r).2])
      linarith
    exact Real.arcsin_sin hlo hhi
  have hlim_arcsin : Tendsto (fun r ↦ Real.arcsin (Real.sin (θ r))) atTop (nhds 0) := by
    have h1 := (Real.continuous_arcsin.tendsto 0).comp hsin
    rw [Real.arcsin_zero] at h1
    exact h1
  have hlim_θ0 : Tendsto θ0 atTop (nhds 0) := hlim_arcsin.congr' hev_eq
  have hlim_f : Tendsto (fun r ↦ f (θ0 r)) atTop (nhds (f 0)) :=
    (hf_cont.tendsto 0).comp hlim_θ0
  exact hlim_f.congr fun r ↦ (hf_eq r).symm

private lemma tendsto_dist_div_id {A : ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {R₀ M : ℝ} (hR₀ : 0 < R₀)
    (hnorm : ∀ r, R₀ < r → ‖A r‖ = r) (hb : ∀ r, ‖x r‖ ≤ M) :
    Tendsto (fun r ↦ dist (A r) (x r) / r) atTop (nhds 1) := by
  have hdiv : Tendsto (fun r : ℝ ↦ M / r) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlo : Tendsto (fun r ↦ 1 - M / r) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hdiv
  have hhi : Tendsto (fun r ↦ 1 + M / r) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop R₀] with r hr
    have hr_pos : 0 < r := lt_trans hR₀ hr
    have htri : ‖A r‖ - ‖x r‖ ≤ dist (A r) (x r) := by
      rw [dist_eq_norm]; exact norm_sub_norm_le _ _
    rw [le_div_iff₀ hr_pos, sub_mul, one_mul, div_mul_cancel₀ _ hr_pos.ne']
    linarith [hnorm r hr, hb r]
  · filter_upwards [eventually_gt_atTop R₀] with r hr
    have hr_pos : 0 < r := lt_trans hR₀ hr
    have htri : dist (A r) (x r) ≤ ‖A r‖ + ‖x r‖ := by
      rw [dist_eq_norm]; exact norm_sub_le _ _
    rw [div_le_iff₀ hr_pos, add_mul, one_mul, div_mul_cancel₀ _ hr_pos.ne']
    linarith [hnorm r hr, hb r]

/-- Radial asymptotic limit of the area-form factor $C_A$ at infinity (Lemma `lm:fforminfty`):
for any direction $\psi \in \mathbb{R}$,
$\lim_{r \to \infty} C_{r e(\psi)} = \frac{4}{w_\gamma(\psi)}$. -/
theorem tendsto_billiardAreaFormFactor_atTop (ψ : ℝ) :
    Tendsto (fun r : ℝ ↦ γ.billiardAreaFormFactor (r • planarUnitVec ψ))
      atTop (nhds (4 / γ.stripWidth ψ)) := by
  obtain ⟨M₀, M₁, hM₀, hM₁, hb0, hb1, hbcurve⟩ := γ.exists_bound_support_and_deriv
  let A : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ r • planarUnitVec ψ
  let α : ℝ → ℝ := fun r ↦ γ.negTangentAngle (A r)
  let α' : ℝ → ℝ := fun r ↦ γ.posTangentAngle (A r)
  let φ : ℝ → ℝ := fun r ↦ γ.tangentAngle (A r)
  let R₀ : ℝ := max (2 * M₀) (2 * M₁) + 1
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  have hM₀_lt : ∀ r, R₀ < r → 2 * M₀ < r := by
    intro r hr; have := le_max_left (2 * M₀) (2 * M₁); dsimp only [R₀] at hr; linarith
  have hM₁_lt : ∀ r, R₀ < r → 2 * M₁ < r := by
    intro r hr; have := le_max_right (2 * M₀) (2 * M₁); dsimp only [R₀] at hr; linarith
  have hA_out : ∀ r, R₀ < r → A r ∉ planarSupportBody γ.support γ.isPlanarSupportFun := by
    intro r hr
    rw [γ.not_mem_body_iff_exists_supportGap_pos]
    refine ⟨ψ, ?_⟩
    rw [supportGap_def, real_inner_smul_left, inner_planarUnitVec_self, mul_one]
    have := hM₀_lt r hr
    linarith [hb0 ψ]
  have hcos_α : ∀ r, R₀ < r → Real.cos (α r - ψ) = γ.support (α r) / r := by
    intro r hr
    have hr_pos : 0 < r := lt_trans hR₀ hr
    obtain ⟨_, hsupp, _⟩ := γ.negTangentAngle_spec (hA_out r hr)
    rw [real_inner_smul_left, inner_planarUnitVec_planarUnitVec] at hsupp
    have hcos_comm : Real.cos (α r - ψ) = Real.cos (ψ - α r) := by
      rw [show α r - ψ = -(ψ - α r) by ring, Real.cos_neg]
    rw [hcos_comm, eq_div_iff hr_pos.ne', mul_comm]
    exact hsupp
  have hcos_α' : ∀ r, R₀ < r → Real.cos (α' r - ψ) = γ.support (α' r) / r := by
    intro r hr
    have hr_pos : 0 < r := lt_trans hR₀ hr
    obtain ⟨_, hsupp, _⟩ := γ.posTangentAngle_spec (hA_out r hr)
    rw [real_inner_smul_left, inner_planarUnitVec_planarUnitVec] at hsupp
    have hcos_comm : Real.cos (α' r - ψ) = Real.cos (ψ - α' r) := by
      rw [show α' r - ψ = -(ψ - α' r) by ring, Real.cos_neg]
    rw [hcos_comm, eq_div_iff hr_pos.ne', mul_comm]
    exact hsupp
  have hsin_α_neg : ∀ r, R₀ < r → Real.sin (α r - ψ) < -(1 / 2) := by
    intro r hr
    have hr_pos : 0 < r := lt_trans hR₀ hr
    obtain ⟨_, _, hperp⟩ := γ.negTangentAngle_spec (hA_out r hr)
    rw [negTangentPt_def, inner_sub_left, real_inner_smul_left,
      real_inner_comm (planarTangentVec (γ.negTangentAngle (A r))) (planarUnitVec ψ),
      inner_planarTangentVec_planarUnitVec, γ.inner_planarSupportCurve_planarTangentVec] at hperp
    have hsin_comm : Real.sin (ψ - α r) = -Real.sin (α r - ψ) := by
      rw [show ψ - α r = -(α r - ψ) by ring, Real.sin_neg]
    rw [hsin_comm] at hperp
    have hb_deriv : -deriv γ.support (α r) ≤ M₁ := neg_le.mp (abs_le.mp (hb1 (α r))).1
    have hsin_lt : Real.sin (α r - ψ) < 1 / 2 := by
      have : r * Real.sin (α r - ψ) < r * (1 / 2) := by linarith [hM₁_lt r hr]
      exact (mul_lt_mul_iff_of_pos_left hr_pos).mp this
    have hcos_lt : Real.cos (α r - ψ) < 1 / 2 := by
      rw [hcos_α r hr, div_lt_iff₀ hr_pos]
      linarith [hb0 (α r), hM₀_lt r hr]
    have hcos_pos : 0 < Real.cos (α r - ψ) := by
      rw [hcos_α r hr]
      exact div_pos (γ.support_pos (α r)) hr_pos
    have hpyth := Real.cos_sq_add_sin_sq (α r - ψ)
    nlinarith
  have hsin_α'_pos : ∀ r, R₀ < r → 1 / 2 < Real.sin (α' r - ψ) := by
    intro r hr
    have hr_pos : 0 < r := lt_trans hR₀ hr
    obtain ⟨_, _, hperp⟩ := γ.posTangentAngle_spec (hA_out r hr)
    rw [posTangentPt_def, inner_sub_left, real_inner_smul_left,
      real_inner_comm (planarTangentVec (γ.posTangentAngle (A r))) (planarUnitVec ψ),
      inner_planarTangentVec_planarUnitVec, γ.inner_planarSupportCurve_planarTangentVec] at hperp
    have hsin_comm : Real.sin (ψ - α' r) = -Real.sin (α' r - ψ) := by
      rw [show ψ - α' r = -(α' r - ψ) by ring, Real.sin_neg]
    rw [hsin_comm] at hperp
    have hb_deriv : deriv γ.support (α' r) ≤ M₁ := (abs_le.mp (hb1 (α' r))).2
    have hsin_gt : -(1 / 2) < Real.sin (α' r - ψ) := by
      have : r * (-(1 / 2)) < r * Real.sin (α' r - ψ) := by linarith [hM₁_lt r hr]
      exact (mul_lt_mul_iff_of_pos_left hr_pos).mp this
    have hcos_lt : Real.cos (α' r - ψ) < 1 / 2 := by
      rw [hcos_α' r hr, div_lt_iff₀ hr_pos]
      linarith [hb0 (α' r), hM₀_lt r hr]
    have hcos_pos : 0 < Real.cos (α' r - ψ) := by
      rw [hcos_α' r hr]
      exact div_pos (γ.support_pos (α' r)) hr_pos
    have hpyth := Real.cos_sq_add_sin_sq (α' r - ψ)
    nlinarith
  have hlim_zero : Tendsto (fun r : ℝ ↦ M₀ / r) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim_cos_α : Tendsto (fun r ↦ Real.cos (α r - ψ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero ?_ ?_
    · filter_upwards [eventually_gt_atTop R₀] with r hr
      rw [hcos_α r hr]
      exact div_nonneg (γ.support_pos (α r)).le (lt_trans hR₀ hr).le
    · filter_upwards [eventually_gt_atTop R₀] with r hr
      rw [hcos_α r hr]
      exact div_le_div_of_nonneg_right (hb0 (α r)) (lt_trans hR₀ hr).le
  have hlim_cos_α' : Tendsto (fun r ↦ Real.cos (α' r - ψ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero ?_ ?_
    · filter_upwards [eventually_gt_atTop R₀] with r hr
      rw [hcos_α' r hr]
      exact div_nonneg (γ.support_pos (α' r)).le (lt_trans hR₀ hr).le
    · filter_upwards [eventually_gt_atTop R₀] with r hr
      rw [hcos_α' r hr]
      exact div_le_div_of_nonneg_right (hb0 (α' r)) (lt_trans hR₀ hr).le
  have hlim_sin_α : Tendsto (fun r ↦ Real.sin (α r - ψ)) atTop (nhds (-1)) := by
    have hev : (fun r ↦ -Real.sqrt (1 - Real.cos (α r - ψ) ^ 2)) =ᶠ[atTop]
        (fun r ↦ Real.sin (α r - ψ)) := by
      filter_upwards [eventually_gt_atTop R₀] with r hr
      have hsq : Real.sin (α r - ψ) ^ 2 = 1 - Real.cos (α r - ψ) ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq (α r - ψ)]
      have hneg := hsin_α_neg r hr
      rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_neg (by linarith), neg_neg]
    have hlim_sq : Tendsto (fun r ↦ -Real.sqrt (1 - Real.cos (α r - ψ) ^ 2)) atTop (nhds (-1)) := by
      have h1 : Tendsto (fun r ↦ 1 - Real.cos (α r - ψ) ^ 2) atTop (nhds (1 - 0 ^ 2)) :=
        tendsto_const_nhds.sub (hlim_cos_α.pow 2)
      simpa using ((Real.continuous_sqrt.tendsto (1 - 0 ^ 2)).comp h1).neg
    exact hlim_sq.congr' hev
  have hlim_sin_α' : Tendsto (fun r ↦ Real.sin (α' r - ψ)) atTop (nhds 1) := by
    have hev : (fun r ↦ Real.sqrt (1 - Real.cos (α' r - ψ) ^ 2)) =ᶠ[atTop]
        (fun r ↦ Real.sin (α' r - ψ)) := by
      filter_upwards [eventually_gt_atTop R₀] with r hr
      have hsq : Real.sin (α' r - ψ) ^ 2 = 1 - Real.cos (α' r - ψ) ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq (α' r - ψ)]
      have hpos := hsin_α'_pos r hr
      rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_pos (by linarith)]
    have hlim_sq : Tendsto (fun r ↦ Real.sqrt (1 - Real.cos (α' r - ψ) ^ 2)) atTop (nhds 1) := by
      have h1 : Tendsto (fun r ↦ 1 - Real.cos (α' r - ψ) ^ 2) atTop (nhds (1 - 0 ^ 2)) :=
        tendsto_const_nhds.sub (hlim_cos_α'.pow 2)
      have h2 := (Real.continuous_sqrt.tendsto (1 - 0 ^ 2)).comp h1
      have hval : Real.sqrt (1 - 0 ^ 2) = 1 := by norm_num
      rw [hval] at h2
      exact h2
    exact hlim_sq.congr' hev
  have hp0 : ContDiff ℝ 0 γ.support := γ.contDiff_support.of_le zero_le_three
  have hlim_p_α : Tendsto (fun r ↦ γ.support (α r)) atTop (nhds (γ.support (ψ - Real.pi / 2))) := by
    let δ : ℝ → ℝ := fun r ↦ α r - (ψ - Real.pi / 2)
    have hcos_δ : Tendsto (fun r ↦ Real.cos (δ r)) atTop (nhds 1) := by
      have heq : (fun r ↦ -Real.sin (α r - ψ)) = (fun r ↦ Real.cos (δ r)) := by
        ext r; dsimp only [δ]; rw [show α r - (ψ - Real.pi / 2) = (α r - ψ) + Real.pi / 2 by ring,
          Real.cos_add_pi_div_two]
      simpa [heq] using hlim_sin_α.neg
    have hsin_δ : Tendsto (fun r ↦ Real.sin (δ r)) atTop (nhds 0) := by
      have heq : (fun r ↦ Real.cos (α r - ψ)) = (fun r ↦ Real.sin (δ r)) := by
        ext r; dsimp only [δ]; rw [show α r - (ψ - Real.pi / 2) = (α r - ψ) + Real.pi / 2 by ring,
          Real.sin_add_pi_div_two]
      rwa [← heq]
    have hlim := tendsto_periodic_of_cos_sin (f := fun t ↦ γ.support ((ψ - Real.pi / 2) + t))
      (hp0.continuous.comp (continuous_const.add continuous_id))
      (fun t ↦ by dsimp only; rw [show ψ - Real.pi / 2 + (t + 2 * Real.pi) =
        (ψ - Real.pi / 2 + t) + 2 * Real.pi by ring, γ.periodic_support])
      hcos_δ hsin_δ
    simpa [δ, add_sub_cancel] using hlim
  have hlim_p_α' :
      Tendsto (fun r ↦ γ.support (α' r)) atTop (nhds (γ.support (ψ + Real.pi / 2))) := by
    let δ' : ℝ → ℝ := fun r ↦ α' r - (ψ + Real.pi / 2)
    have hcos_δ' : Tendsto (fun r ↦ Real.cos (δ' r)) atTop (nhds 1) := by
      have heq : (fun r ↦ Real.sin (α' r - ψ)) = (fun r ↦ Real.cos (δ' r)) := by
        ext r; dsimp only [δ']
        rw [show α' r - (ψ + Real.pi / 2) = (α' r - ψ) - Real.pi / 2 by ring,
          Real.cos_sub_pi_div_two]
      rwa [← heq]
    have hsin_δ' : Tendsto (fun r ↦ Real.sin (δ' r)) atTop (nhds 0) := by
      have heq : (fun r ↦ -Real.cos (α' r - ψ)) = (fun r ↦ Real.sin (δ' r)) := by
        ext r; dsimp only [δ']
        rw [show α' r - (ψ + Real.pi / 2) = (α' r - ψ) - Real.pi / 2 by ring,
          Real.sin_sub_pi_div_two]
      simpa [heq] using hlim_cos_α'.neg
    have hlim := tendsto_periodic_of_cos_sin (f := fun t ↦ γ.support ((ψ + Real.pi / 2) + t))
      (hp0.continuous.comp (continuous_const.add continuous_id))
      (fun t ↦ by dsimp only; rw [show ψ + Real.pi / 2 + (t + 2 * Real.pi) =
        (ψ + Real.pi / 2 + t) + 2 * Real.pi by ring, γ.periodic_support])
      hcos_δ' hsin_δ'
    simpa [δ', add_sub_cancel] using hlim
  have hlim_cos_φ : Tendsto (fun r ↦ Real.cos (φ r)) atTop (nhds 1) := by
    have heq : (fun r ↦ -(Real.cos (α' r - ψ) * Real.cos (α r - ψ) +
        Real.sin (α' r - ψ) * Real.sin (α r - ψ))) = (fun r ↦ Real.cos (φ r)) := by
      ext r
      have hsub : Real.cos ((α' r - ψ) - (α r - ψ)) =
          Real.cos (α' r - ψ) * Real.cos (α r - ψ) +
          Real.sin (α' r - ψ) * Real.sin (α r - ψ) :=
        Real.cos_sub (α' r - ψ) (α r - ψ)
      dsimp only [φ]
      rw [tangentAngle_def, Real.cos_pi_sub,
        show γ.posTangentAngle (A r) - γ.negTangentAngle (A r) =
          (α' r - ψ) - (α r - ψ) by dsimp only [α', α]; ring,
        hsub]
    have h1 : Tendsto (fun r ↦ -(Real.cos (α' r - ψ) * Real.cos (α r - ψ) +
        Real.sin (α' r - ψ) * Real.sin (α r - ψ))) atTop
        (nhds (-(0 * 0 + 1 * (-1)))) :=
      ((hlim_cos_α'.mul hlim_cos_α).add (hlim_sin_α'.mul hlim_sin_α)).neg
    have hval : -(0 * 0 + 1 * (-1 : ℝ)) = 1 := by norm_num
    rw [hval] at h1
    exact heq ▸ h1
  have hlim_cos_half : Tendsto (fun r ↦ Real.cos (φ r / 2)) atTop (nhds 1) := by
    have hev : (fun r ↦ Real.sqrt ((1 + Real.cos (φ r)) / 2)) =ᶠ[atTop]
        (fun r ↦ Real.cos (φ r / 2)) := by
      filter_upwards [eventually_gt_atTop R₀] with r hr
      obtain ⟨hφ0, hφpi⟩ := γ.tangentAngle_mem_Ioo (hA_out r hr)
      have hcos_pos : 0 < Real.cos (φ r / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hsq : Real.cos (φ r / 2) ^ 2 = (1 + Real.cos (φ r)) / 2 := by
        have : φ r = 2 * (φ r / 2) := by ring
        conv_rhs => rw [this, Real.cos_two_mul]
        ring
      rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_pos hcos_pos]
    have h1 : Tendsto (fun r ↦ Real.sqrt ((1 + Real.cos (φ r)) / 2)) atTop
        (nhds (Real.sqrt ((1 + 1) / 2))) :=
      (Real.continuous_sqrt.tendsto ((1 + 1) / 2)).comp
        ((tendsto_const_nhds.add hlim_cos_φ).div_const 2)
    simpa using h1.congr' hev
  have hlim_r_sin_φ : Tendsto (fun r ↦ r * Real.sin (φ r)) atTop (nhds (γ.stripWidth ψ)) := by
    have hev : (fun r ↦ γ.support (α r) * Real.sin (α' r - ψ) -
        γ.support (α' r) * Real.sin (α r - ψ)) =ᶠ[atTop] (fun r ↦ r * Real.sin (φ r)) := by
      filter_upwards [eventually_gt_atTop R₀] with r hr
      have hr_pos : 0 < r := lt_trans hR₀ hr
      have h1 : r * Real.cos (α r - ψ) = γ.support (α r) := by
        rw [hcos_α r hr, mul_div_cancel₀ _ hr_pos.ne']
      have h2 : r * Real.cos (α' r - ψ) = γ.support (α' r) := by
        rw [hcos_α' r hr, mul_div_cancel₀ _ hr_pos.ne']
      have hsin_eq : Real.sin (φ r) = Real.sin (α' r - ψ) * Real.cos (α r - ψ) -
          Real.cos (α' r - ψ) * Real.sin (α r - ψ) := by
        dsimp only [φ]
        rw [tangentAngle_def, Real.sin_pi_sub,
          show γ.posTangentAngle (A r) - γ.negTangentAngle (A r) =
            (α' r - ψ) - (α r - ψ) by dsimp only [α', α]; ring,
          Real.sin_sub]
      rw [hsin_eq, ← h1, ← h2]
      ring
    have h1 : Tendsto (fun r ↦ γ.support (α r) * Real.sin (α' r - ψ) -
        γ.support (α' r) * Real.sin (α r - ψ)) atTop
        (nhds (γ.support (ψ - Real.pi / 2) * 1 - γ.support (ψ + Real.pi / 2) * (-1))) :=
      (hlim_p_α.mul hlim_sin_α').sub (hlim_p_α'.mul hlim_sin_α)
    have hval : γ.support (ψ - Real.pi / 2) * 1 - γ.support (ψ + Real.pi / 2) * (-1) =
        γ.stripWidth ψ := by
      rw [γ.stripWidth_eq]; ring
    rw [hval] at h1
    exact h1.congr' hev
  have hlim_r_sin_half :
      Tendsto (fun r ↦ r * Real.sin (φ r / 2)) atTop (nhds (γ.stripWidth ψ / 2)) := by
    have hev : (fun r ↦ (r * Real.sin (φ r)) / (2 * Real.cos (φ r / 2))) =ᶠ[atTop]
        (fun r ↦ r * Real.sin (φ r / 2)) := by
      filter_upwards [eventually_gt_atTop R₀] with r hr
      obtain ⟨hφ0, hφpi⟩ := γ.tangentAngle_mem_Ioo (hA_out r hr)
      have hcos_ne : Real.cos (φ r / 2) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
      have hdbl : Real.sin (φ r) = 2 * Real.sin (φ r / 2) * Real.cos (φ r / 2) := by
        have : φ r = 2 * (φ r / 2) := by ring
        conv_lhs => rw [this]
        rw [Real.sin_two_mul]
      rw [hdbl]
      field_simp [hcos_ne]
    have h1 : Tendsto (fun r ↦ (r * Real.sin (φ r)) / (2 * Real.cos (φ r / 2))) atTop
        (nhds (γ.stripWidth ψ / (2 * 1))) :=
      hlim_r_sin_φ.div (tendsto_const_nhds.mul hlim_cos_half) (by norm_num)
    simpa using h1.congr' hev
  have hnormA : ∀ r, R₀ < r → ‖A r‖ = r := by
    intro r hr
    dsimp only [A]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_trans hR₀ hr), norm_planarUnitVec, mul_one]
  have hlim_dist₁ : Tendsto (fun r ↦ dist (A r) (γ.negTangentPt (A r)) / r) atTop (nhds 1) :=
    tendsto_dist_div_id hR₀ hnormA fun r ↦ by rw [negTangentPt_def]; exact hbcurve _
  have hlim_dist₂ : Tendsto (fun r ↦ dist (A r) (γ.posTangentPt (A r)) / r) atTop (nhds 1) :=
    tendsto_dist_div_id hR₀ hnormA fun r ↦ by rw [posTangentPt_def]; exact hbcurve _
  have hev_factor : (fun r ↦ (Real.cos (φ r / 2) / (r * Real.sin (φ r / 2))) *
      ((dist (A r) (γ.negTangentPt (A r)) / r)⁻¹ +
        (dist (A r) (γ.posTangentPt (A r)) / r)⁻¹)) =ᶠ[atTop]
      (fun r ↦ γ.billiardAreaFormFactor (A r)) := by
    filter_upwards [eventually_gt_atTop R₀] with r hr
    have hr_pos : 0 < r := lt_trans hR₀ hr
    obtain ⟨hφ0, hφpi⟩ := γ.tangentAngle_mem_Ioo (hA_out r hr)
    have hsin_half : Real.sin (φ r / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    have hcos_half : Real.cos (φ r / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    have hd1 : dist (A r) (γ.negTangentPt (A r)) ≠ 0 :=
      (γ.sub_negTangentPt_eq (hA_out r hr)).2.ne'
    have hd2 : dist (A r) (γ.posTangentPt (A r)) ≠ 0 :=
      (γ.posTangentPt_sub_eq (hA_out r hr)).2.ne'
    rw [billiardAreaFormFactor_def, Real.tan_eq_sin_div_cos]
    change (Real.cos (φ r / 2) / (r * Real.sin (φ r / 2))) *
        ((dist (A r) (γ.negTangentPt (A r)) / r)⁻¹ +
          (dist (A r) (γ.posTangentPt (A r)) / r)⁻¹) =
      (Real.sin (φ r / 2) / Real.cos (φ r / 2))⁻¹ *
        ((dist (A r) (γ.negTangentPt (A r)))⁻¹ + (dist (A r) (γ.posTangentPt (A r)))⁻¹)
    field_simp [hr_pos.ne', hsin_half, hcos_half, hd1, hd2]
  have hw_ne : γ.stripWidth ψ / 2 ≠ 0 := by linarith [γ.stripWidth_pos ψ]
  have hlim_all : Tendsto (fun r ↦ (Real.cos (φ r / 2) / (r * Real.sin (φ r / 2))) *
      ((dist (A r) (γ.negTangentPt (A r)) / r)⁻¹ +
        (dist (A r) (γ.posTangentPt (A r)) / r)⁻¹)) atTop
      (nhds ((1 / (γ.stripWidth ψ / 2)) * (1⁻¹ + 1⁻¹))) :=
    (hlim_cos_half.div hlim_r_sin_half hw_ne).mul
      ((hlim_dist₁.inv₀ one_ne_zero).add (hlim_dist₂.inv₀ one_ne_zero))
  have hval : (1 / (γ.stripWidth ψ / 2)) * (1⁻¹ + 1⁻¹) = 4 / γ.stripWidth ψ := by
    have hw : γ.stripWidth ψ ≠ 0 := (γ.stripWidth_pos ψ).ne'
    field_simp [hw]
    ring
  rw [hval] at hlim_all
  exact hlim_all.congr' hev_factor

end SupportOval

end Papers.arxiv_2510_08370
