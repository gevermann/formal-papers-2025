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

public import Papers.arxiv_2510_08370.TangentGeometry
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Compactness.Compact

/-!
# Large-Scale Geometric Estimates for Outer Length Billiards

This module formalizes Section 4 of Albers, Edwards-Costa, and Tabachnikov (`arXiv:2510.08370`),
establishing the asymptotic Hamiltonian vector field $X_\gamma$, origin independence, exterior
tangent angle and strip-width estimates, curvature-controlled proximity near obtuse tangent angles,
tangential distance stability, two-step displacement bounds, and the two-step focal-segment
approximation:

- `Papers.arxiv_2510_08370.SupportOval.asympField` and
  `Papers.arxiv_2510_08370.SupportOval.exists_const_asympField_origin_shift` (Lemma `lm:orig`):
  the $0$-homogeneous Hamiltonian vector field $X_\gamma(x) = -2 w_\gamma(\alpha) e'(\alpha)$ and
  its $O(1/\|x\|)$ stability under origin shifts inside $\gamma$.
- `Papers.arxiv_2510_08370.SupportOval.tangentAngle_le_four_diam_div_norm` (Lemma `lm:ang1`):
  upper bound $\varphi(X) \le 4 D / \|X\|$ on the exterior tangent angle for $\|X\| > D$.
- `Papers.arxiv_2510_08370.SupportOval.exists_const_stripWidth_sub_tangency_proj_le` and
  `Papers.arxiv_2510_08370.SupportOval.not_exists_const_stripWidth_sub_dist_tangentPt_le`
  (Lemma `lm:width`): disproof of the unprojected chord-length version on the ellipse
  $x^2 / 4 + y^2 = 1$ along $\alpha = \pi / 4$ and proof of the sharp tangential-projection repair
  $|w_\gamma(\alpha) - |\langle x' - x, e'(\alpha) \rangle|| \le C_2 / r$.
- `SupportOval.dist_negTangentPt_le_maxRadiusOfCurvature_mul_pi_sub_angle` (Lemma `lm:ang2`):
  curvature-controlled bound $|Ax| \le C_3 (\pi - \varphi)$ for $\varphi > \pi/2$.

## Main declarations

- `Papers.arxiv_2510_08370.SupportOval.asympField`: asymptotic Hamiltonian vector field
  $X_\gamma$.
- `Papers.arxiv_2510_08370.SupportOval.exists_const_asympField_origin_shift`: Lemma `lm:orig`.
- `Papers.arxiv_2510_08370.SupportOval.tangentAngle_le_four_diam_div_norm`: Lemma `lm:ang1`.
- `Papers.arxiv_2510_08370.SupportOval.exists_const_stripWidth_sub_tangency_proj_le`: repaired
  Lemma `lm:width`.
- `Papers.arxiv_2510_08370.SupportOval.not_exists_const_stripWidth_sub_dist_tangentPt_le`:
  counterexample to unprojected chord-length Lemma `lm:width`.
- `SupportOval.dist_negTangentPt_le_maxRadiusOfCurvature_mul_pi_sub_angle`: Lemma `lm:ang2`.

## Source correspondence

- `Fourth_v3.tex` (`arXiv:2510.08370`, Section 4 lines 406–556).

## Formalization Notes

- Lemma `lm:width` (`Fourth_v3.tex` lines 521–526) claims $|w(\alpha) - |AB|| \le C_2 / |x|$, which
  fails on non-circular ovals such as `SupportOval.ellipse 2 1` along $\alpha = \pi / 4$
  ($w(\pi/4) = \sqrt{10}$ while $|AB| \to 2\sqrt{17/5}$). Replacing $|AB|$ by the tangential
  projection $|\langle B - A, e'(\alpha) \rangle|$ restores the $O(1/\|x\|)$ bound.
-/

public section

open Filter Metric Set Topology ConvexBody

namespace Papers.arxiv_2510_08370

namespace SupportOval

variable (γ : SupportOval)

/-! ### Private Helpers for Frame Rotations, Angle Shifts, and Bounds -/

private noncomputable def rot90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-v 1, v 0]

private lemma rot90_zero (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 0 = -v 1 := rfl
private lemma rot90_one (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 1 = v 0 := rfl

private lemma norm_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90 v‖ = ‖v‖ := by
  have hsq : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, rot90_zero, rot90_one]; ring
  nlinarith [norm_nonneg (rot90 v), norm_nonneg v]

private lemma rot90_sub (u v : EuclideanSpace ℝ (Fin 2)) : rot90 (u - v) = rot90 u - rot90 v := by
  ext i; fin_cases i
  · change -(u 1 - v 1) = -u 1 - -v 1; ring
  · rfl

private lemma rot90_planarUnitVec (θ : ℝ) : rot90 (planarUnitVec θ) = planarTangentVec θ := by
  ext i; fin_cases i <;> simp [rot90_zero, rot90_one, planarUnitVec_zero_coord,
    planarUnitVec_one_coord, planarTangentVec_zero_coord, planarTangentVec_one_coord]

private lemma norm_inv_smul {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 < ‖v‖) :
    ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']

private lemma norm_smul_unit {u : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hu : ‖u‖ = 1) (ht : 0 ≤ t) :
    ‖t • u‖ = t := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hu, mul_one]

private lemma norm_sq_coords {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    u 0 ^ 2 + u 1 ^ 2 = 1 := by
  have := real_inner_self_eq_norm_sq u
  rw [hu, one_pow, PiLp.inner_apply, Fin.sum_univ_two] at this
  simp only [RCLike.inner_apply, conj_trivial] at this; linarith

private lemma norm_sq_decom (α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = inner ℝ v (planarUnitVec α) ^ 2 + inner ℝ v (planarTangentVec α) ^ 2 := by
  have hb := decom_basis α v; conv_lhs => rw [hb]
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    inner_planarUnitVec_self, inner_planarTangentVec_self, inner_planarUnitVec_planarTangentVec,
    inner_planarTangentVec_planarUnitVec, sub_self, Real.sin_zero]; ring

private lemma ray_eq_dist_smul {P Q u : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hu : ‖u‖ = 1) (ht : 0 < t) (h : Q - P = t • u) :
    Q - P = dist P Q • u ∧ dist P Q = t := by
  have hd : dist P Q = t := by
    rw [dist_comm, dist_eq_norm, h]; exact norm_smul_unit hu ht.le
  exact ⟨hd ▸ h, hd⟩

private lemma exists_shift_mem_Ico_two_pi (a θ : ℝ) :
    ∃ k : ℤ, θ - k * (2 * Real.pi) ∈ Ico a (a + 2 * Real.pi) := by
  have hpi := Real.two_pi_pos
  refine ⟨⌊(θ - a) / (2 * Real.pi)⌋, ?_, ?_⟩
  · have h1 := Int.floor_le ((θ - a) / (2 * Real.pi)); rw [le_div_iff₀ hpi] at h1; linarith
  · have h2 := Int.lt_floor_add_one ((θ - a) / (2 * Real.pi)); rw [div_lt_iff₀ hpi] at h2; linarith

private lemma exists_shift_mem_Icc_two_pi (a θ : ℝ) :
    ∃ k : ℤ, θ - k * (2 * Real.pi) ∈ Icc a (a + 2 * Real.pi) := by
  obtain ⟨k, hk1, hk2⟩ := exists_shift_mem_Ico_two_pi a θ; exact ⟨k, hk1, hk2.le⟩

private lemma periodic_stripWidth : Function.Periodic γ.stripWidth (2 * Real.pi) := fun t ↦ by
  rw [show t + 2 * Real.pi = (t + Real.pi) + Real.pi by ring,
    γ.stripWidth_add_pi, γ.stripWidth_add_pi]

private lemma planarUnitVec_complex_arg {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    planarUnitVec (Complex.arg ⟨u 0, u 1⟩) = u := by
  have hsq := norm_sq_coords hu
  set z : ℂ := ⟨u 0, u 1⟩
  have hznorm : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; change √(u 0 ^ 2 + u 1 ^ 2) = 1; rw [hsq, Real.sqrt_one]
  have hzne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hznorm; norm_num at hznorm
  ext i; fin_cases i
  · change planarUnitVec z.arg 0 = u 0
    rw [planarUnitVec_zero_coord, Complex.cos_arg hzne, hznorm, div_one]
  · change planarUnitVec z.arg 1 = u 1
    rw [planarUnitVec_one_coord, Complex.sin_arg, hznorm, div_one]

private lemma stripWidth_eq_of_planarUnitVec_eq {α β : ℝ}
    (h : planarUnitVec α = planarUnitVec β) : γ.stripWidth α = γ.stripWidth β := by
  have hcos : Real.cos α = Real.cos β := by
    simpa [planarUnitVec_zero_coord] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have hsin : Real.sin α = Real.sin β := by
    simpa [planarUnitVec_one_coord] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  have hcos_sub : Real.cos (α - β) = 1 := by
    rw [Real.cos_sub, hcos, hsin]; linear_combination Real.cos_sq_add_sin_sq β
  obtain ⟨k, hk1, hk2⟩ := exists_shift_mem_Ico_two_pi 0 (α - β)
  set δ := (α - β) - k * (2 * Real.pi)
  have hcosδ : Real.cos δ = 1 := by
    rw [show δ = (α - β) + ↑(-k) * (2 * Real.pi) by dsimp only [δ]; push_cast; ring,
      Function.Periodic.int_mul Real.cos_add_two_pi (-k) (α - β), hcos_sub]
  have hδ0 : δ = 0 := by
    by_contra hne
    have hpos : 0 < δ := lt_of_le_of_ne hk1 (Ne.symm hne)
    rcases le_total δ Real.pi with hle | hgt
    · linarith [Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hle⟩ hpos, Real.cos_zero]
    · have h2pi : 0 < 2 * Real.pi - δ := by linarith
      have hc2 : Real.cos (2 * Real.pi - δ) = 1 := by
        rw [show 2 * Real.pi - δ = -δ + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg,
          hcosδ]
      linarith [Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h2pi.le, by linarith⟩ h2pi,
        Real.cos_zero]
  rw [show α = β + ↑k * (2 * Real.pi) by dsimp only [δ] at hδ0; linarith]
  exact γ.periodic_stripWidth.int_mul k β

private lemma abs_le_two_mul_abs_sin {x : ℝ} (hlo : -(Real.pi / 2) ≤ x) (hhi : x ≤ Real.pi / 2) :
    |x| ≤ 2 * |Real.sin x| := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → y ≤ Real.pi / 2 → y ≤ 2 * Real.sin y := by
    intro y hy0 hypi
    rcases le_total y (Real.pi / 3) with h1 | h2
    · have hf_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ 2 * Real.sin s - s) (2 * Real.cos t - 1) t :=
        fun t ↦ by
          convert ((Real.hasDerivAt_sin t).const_mul (2 : ℝ)).sub (hasDerivAt_id t) using 1
          ext s; simp
      have hf_mono : MonotoneOn (fun s ↦ 2 * Real.sin s - s) (Icc 0 (Real.pi / 3)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 3))
          (Differentiable.continuous fun t ↦ (hf_deriv t).differentiableAt).continuousOn
          (Differentiable.differentiableOn fun t ↦ (hf_deriv t).differentiableAt) ?_
        intro t ht; rw [interior_Icc] at ht; rw [(hf_deriv t).deriv]
        have hcos : 1 / 2 ≤ Real.cos t := by
          rw [← Real.cos_pi_div_three]
          exact Real.cos_le_cos_of_nonneg_of_le_pi ht.1.le (by linarith [Real.pi_pos]) ht.2.le
        linarith
      have hle := hf_mono ⟨le_rfl, by positivity⟩ ⟨hy0, h1⟩ hy0
      simp only [Real.sin_zero, mul_zero, sub_zero] at hle; linarith
    · have hsin_ge : Real.sqrt 3 / 2 ≤ Real.sin y := by
        rw [← Real.sin_pi_div_three]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hypi h2
      have hsqrt3 : (17 / 10 : ℝ) ≤ Real.sqrt 3 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith [Real.pi_lt_d2]
  rcases le_total 0 x with hp | hn
  · rw [abs_of_nonneg hp,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp (by linarith [Real.pi_pos]))]
    exact hnonneg x hp hhi
  · rw [abs_of_nonpos hn, ← abs_neg, ← Real.sin_neg]
    have hp' : 0 ≤ -x := by linarith
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp' (by linarith [Real.pi_pos]))]
    exact hnonneg (-x) hp' (by linarith)

private lemma abs_sub_le_two_mul_norm_planarUnitVec_sub {α β : ℝ}
    (hlo : -Real.pi ≤ α - β) (hhi : α - β ≤ Real.pi) :
    |α - β| ≤ 2 * ‖planarUnitVec α - planarUnitVec β‖ := by
  set δ := α - β
  have hnorm_sq : ‖planarUnitVec α - planarUnitVec β‖ ^ 2 = (2 * Real.sin (δ / 2)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_planarUnitVec_self, inner_planarUnitVec_self, inner_planarUnitVec_planarUnitVec,
      inner_planarUnitVec_planarUnitVec, show β - α = -δ by dsimp [δ]; ring, Real.cos_neg]
    have hc := Real.cos_two_mul (δ / 2); have hs := Real.sin_sq_add_cos_sq (δ / 2)
    rw [show 2 * (δ / 2) = δ by ring] at hc; linarith
  have hnorm_eq : ‖planarUnitVec α - planarUnitVec β‖ = 2 * |Real.sin (δ / 2)| := by
    have h1 : 0 ≤ 2 * |Real.sin (δ / 2)| := by positivity
    nlinarith [norm_nonneg (planarUnitVec α - planarUnitVec β), sq_abs (Real.sin (δ / 2))]
  have habs : |δ| = 2 * |δ / 2| := by
    calc |δ| = |2 * (δ / 2)| := by ring_nf
      _ = 2 * |δ / 2| := by rw [abs_mul, abs_of_pos (by norm_num)]
  rw [hnorm_eq, habs]; linarith [abs_le_two_mul_abs_sin (x := δ / 2) (by linarith) (by linarith)]

private lemma planarSupportCurve_mem_body (θ : ℝ) :
    planarSupportCurve γ.support θ ∈
      (planarSupportBody γ.support γ.isPlanarSupportFun : Set (EuclideanSpace ℝ (Fin 2))) :=
  planarSupportCurve_mem_planarSupportBody γ.isPlanarSupportFun θ

private lemma mem_body_norm_le_diam {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ planarSupportBody γ.support γ.isPlanarSupportFun) : ‖x‖ ≤ γ.diam := by
  have h0 := interior_subset (zero_mem_interior_planarSupportBody γ.support γ.isPlanarSupportFun)
  rw [γ.diam_def]
  simpa [dist_zero_right] using Metric.dist_le_diam_of_mem
    (planarSupportBody γ.support γ.isPlanarSupportFun).isCompact.isBounded hx h0

private lemma dist_planarSupportCurve_le_diam (θ₁ θ₂ : ℝ) :
    dist (planarSupportCurve γ.support θ₁) (planarSupportCurve γ.support θ₂) ≤ γ.diam := by
  rw [γ.diam_def]
  exact Metric.dist_le_diam_of_mem
    (planarSupportBody γ.support γ.isPlanarSupportFun).isCompact.isBounded
    (γ.planarSupportCurve_mem_body θ₁) (γ.planarSupportCurve_mem_body θ₂)

private lemma support_le_diam (θ : ℝ) : γ.support θ ≤ γ.diam := by
  have hn := γ.mem_body_norm_le_diam (γ.planarSupportCurve_mem_body θ)
  have hsq := norm_sq_planarSupportCurve γ.support θ
  have hsq2 : ‖planarSupportCurve γ.support θ‖ ^ 2 ≤ γ.diam ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [sq_nonneg (deriv γ.support θ), γ.support_pos θ, γ.diam_pos]

private lemma abs_deriv_support_le_diam (θ : ℝ) : |deriv γ.support θ| ≤ γ.diam := by
  have hn := γ.mem_body_norm_le_diam (γ.planarSupportCurve_mem_body θ)
  have hsq := norm_sq_planarSupportCurve γ.support θ
  have hsq2 : ‖planarSupportCurve γ.support θ‖ ^ 2 ≤ γ.diam ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [sq_abs (deriv γ.support θ), abs_nonneg (deriv γ.support θ), γ.diam_pos]

private lemma abs_support_sub_le_diam_mul (α β : ℝ) :
    |γ.support α - γ.support β| ≤ γ.diam * |α - β| := by
  have hd : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt γ.support (deriv γ.support t) univ t :=
    fun t _ ↦ ((γ.contDiff_support.of_le (by norm_num)).differentiable one_ne_zero t).hasDerivAt
      |>.hasDerivWithinAt
  have hb : ∀ t ∈ (univ : Set ℝ), ‖deriv γ.support t‖ ≤ γ.diam := fun t _ ↦ by
    rw [Real.norm_eq_abs]; exact γ.abs_deriv_support_le_diam t
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb convex_univ (mem_univ β) (mem_univ α)

private lemma norm_planarUnitVec_sub_le (α β : ℝ) :
    ‖planarUnitVec α - planarUnitVec β‖ ≤ |α - β| := by
  have hd : ∀ t ∈ (univ : Set ℝ),
      HasDerivWithinAt planarUnitVec (planarTangentVec t) univ t :=
    fun t _ ↦ (hasDerivAt_planarUnitVec t).hasDerivWithinAt
  have hb : ∀ t ∈ (univ : Set ℝ), ‖planarTangentVec t‖ ≤ 1 := fun t _ ↦ by
    rw [norm_planarTangentVec]
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb convex_univ (mem_univ β) (mem_univ α)

private lemma dist_planarSupportCurve_le_maxRadiusOfCurvature (θ η : ℝ) :
    dist (planarSupportCurve γ.support θ) (planarSupportCurve γ.support η) ≤
      γ.maxRadiusOfCurvature * |θ - η| := by
  rw [dist_eq_norm]
  have hd : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt (planarSupportCurve γ.support)
      (γ.radiusOfCurvature t • planarTangentVec t) univ t :=
    fun t _ ↦ (γ.hasDerivAt_planarSupportCurve t).hasDerivWithinAt
  have hb : ∀ t ∈ (univ : Set ℝ),
      ‖γ.radiusOfCurvature t • planarTangentVec t‖ ≤ γ.maxRadiusOfCurvature := fun t _ ↦ by
    rw [norm_smul_unit (norm_planarTangentVec t) (γ.radiusOfCurvature_pos t).le]
    exact γ.radiusOfCurvature_le_max t
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb convex_univ (mem_univ η) (mem_univ θ)

/-! ### Asymptotic Hamiltonian Vector Field and Origin Independence (Lemma `lm:orig`) -/

/-- The asymptotic Hamiltonian vector field $X_\gamma(x) = -2 w_\gamma(\alpha) e'(\alpha)$
for $x = r e(\alpha) \neq 0$, homogeneous of degree zero with trajectories along circles
centered at the origin. -/
noncomputable def asympField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x = 0 then 0
  else
    let u := ‖x‖⁻¹ • x
    (-2 * γ.stripWidth (Complex.arg ⟨u 0, u 1⟩)) •
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![-u 1, u 0])

/-- Definitional unfolding of `SupportOval.asympField`. -/
theorem asympField_def (x : EuclideanSpace ℝ (Fin 2)) :
    γ.asympField x =
      if x = 0 then 0
      else
        let u := ‖x‖⁻¹ • x
        (-2 * γ.stripWidth (Complex.arg ⟨u 0, u 1⟩)) •
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![-u 1, u 0]) := (rfl)

private lemma asympField_eq_rot90 {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    γ.asympField x =
      let u := ‖x‖⁻¹ • x
      (-2 * γ.stripWidth (Complex.arg ⟨u 0, u 1⟩)) • rot90 u := by
  rw [asympField_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx]; rfl

/-- Value of `asympField` at the origin. -/
@[simp]
theorem asympField_zero : γ.asympField 0 = 0 := by
  rw [asympField_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Polar-coordinate evaluation `asympField (r • planarUnitVec α) = (-2 * stripWidth α) • e'(α)`
for $r > 0$. -/
theorem asympField_smul_planarUnitVec {r : ℝ} (hr : 0 < r) (α : ℝ) :
    γ.asympField (r • planarUnitVec α) = (-2 * γ.stripWidth α) • planarTangentVec α := by
  have hnorm : ‖r • planarUnitVec α‖ = r := norm_smul_unit (norm_planarUnitVec α) hr.le
  have hne : r • planarUnitVec α ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith
  have hu : ‖r • planarUnitVec α‖⁻¹ • (r • planarUnitVec α) = planarUnitVec α := by
    rw [hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [γ.asympField_eq_rot90 hne]; dsimp only
  rw [hu, rot90_planarUnitVec,
    γ.stripWidth_eq_of_planarUnitVec_eq (planarUnitVec_complex_arg (norm_planarUnitVec α))]

/-- Zero-homogeneity of `asympField` under positive radial rescaling. -/
theorem asympField_homog_zero {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin 2)) :
    γ.asympField (c • x) = γ.asympField x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
    have hnorm : ‖c • x‖ = c * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have hu : ‖c • x‖⁻¹ • (c • x) = ‖x‖⁻¹ • x := by
      rw [hnorm, mul_inv_rev, smul_smul]
      have : ‖x‖⁻¹ * c⁻¹ * c = ‖x‖⁻¹ := by field_simp [hc.ne', (norm_pos_iff.mpr hx).ne']
      rw [this]
    rw [γ.asympField_eq_rot90 hcx, γ.asympField_eq_rot90 hx]; dsimp only; rw [hu]

/-- Upper bound `stripWidth α ≤ diam` on the parallel-strip width. -/
theorem stripWidth_le_diam (α : ℝ) : γ.stripWidth α ≤ γ.diam := by
  set p1 := planarSupportCurve γ.support (α + Real.pi / 2)
  set p2 := planarSupportCurve γ.support (α - Real.pi / 2)
  have hopp : planarUnitVec (α - Real.pi / 2) = -planarUnitVec (α + Real.pi / 2) := by
    rw [planarUnitVec_sub_pi_div_two, planarUnitVec_add_pi_div_two]
  have hid : γ.stripWidth α = inner ℝ (p1 - p2) (planarUnitVec (α + Real.pi / 2)) := by
    rw [γ.stripWidth_eq, inner_sub_left, inner_planarSupportCurve_planarUnitVec,
      show inner ℝ p2 (planarUnitVec (α + Real.pi / 2)) =
        -inner ℝ p2 (planarUnitVec (α - Real.pi / 2)) by rw [hopp, inner_neg_right, neg_neg],
      inner_planarSupportCurve_planarUnitVec]; ring
  calc γ.stripWidth α = inner ℝ (p1 - p2) (planarUnitVec (α + Real.pi / 2)) := hid
    _ ≤ ‖p1 - p2‖ * ‖planarUnitVec (α + Real.pi / 2)‖ := real_inner_le_norm _ _
    _ = dist p1 p2 := by rw [norm_planarUnitVec, mul_one, dist_eq_norm]
    _ ≤ γ.diam := γ.dist_planarSupportCurve_le_diam _ _

/-- Uniform positive lower and upper bounds on `‖γ.asympField x‖` away from the origin. -/
theorem exists_asympField_norm_bounds :
    ∃ w_min : ℝ, 0 < w_min ∧ ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ≠ 0 →
      2 * w_min ≤ ‖γ.asympField x‖ ∧ ‖γ.asympField x‖ ≤ 2 * γ.diam := by
  have hcont : Continuous γ.stripWidth := by
    have hp0 : Continuous γ.support := (γ.contDiff_support.of_le zero_le_three).continuous
    rw [show γ.stripWidth = fun α ↦ γ.support (α + Real.pi / 2) + γ.support (α - Real.pi / 2) from
      funext γ.stripWidth_eq]
    exact (hp0.comp (continuous_id.add continuous_const)).add
      (hp0.comp (continuous_id.sub continuous_const))
  obtain ⟨α₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, le_rfl, Real.two_pi_pos.le⟩ : (Icc (0 : ℝ) (2 * Real.pi)).Nonempty) hcont.continuousOn
  refine ⟨γ.stripWidth α₀, γ.stripWidth_pos α₀, fun {x} hx ↦ ?_⟩
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set u := ‖x‖⁻¹ • x; set θ := Complex.arg ⟨u 0, u 1⟩
  have hnorm : ‖γ.asympField x‖ = 2 * γ.stripWidth θ := by
    rw [γ.asympField_eq_rot90 hx]; dsimp only [u, θ]
    rw [norm_smul, norm_rot90, norm_inv_smul hxn, mul_one, Real.norm_eq_abs,
      abs_of_neg (by linarith [γ.stripWidth_pos θ])]; ring
  obtain ⟨k, hk⟩ := exists_shift_mem_Icc_two_pi 0 θ
  have hper : γ.stripWidth (θ - k * (2 * Real.pi)) = γ.stripWidth θ := by
    rw [show θ - k * (2 * Real.pi) = θ + ↑(-k) * (2 * Real.pi) by push_cast; ring]
    exact γ.periodic_stripWidth.int_mul (-k) θ
  have hle_min : γ.stripWidth α₀ ≤ γ.stripWidth θ := by
    rw [← hper]; exact hmin ⟨hk.1, by linarith [hk.2]⟩
  rw [hnorm]; exact ⟨by linarith, by linarith [γ.stripWidth_le_diam θ]⟩

/-- $C^2$ regularity of `γ.asympField` on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem contDiffOn_asympField : ContDiffOn ℝ 2 γ.asympField {0}ᶜ := by
  intro x₀ hx₀
  rw [mem_compl_singleton_iff] at hx₀
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  set u₀ := ‖x₀‖⁻¹ • x₀
  set θ₀ := Complex.arg ⟨u₀ 0, u₀ 1⟩
  have hθ₀_vec : planarUnitVec θ₀ = u₀ := planarUnitVec_complex_arg (norm_inv_smul hx₀_pos)
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < inner ℝ x (planarUnitVec θ₀)}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hx₀_U : x₀ ∈ U := by
    change 0 < inner ℝ x₀ (planarUnitVec θ₀)
    rw [hθ₀_vec, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖x₀‖⁻¹ * ‖x₀‖ ^ 2 = ‖x₀‖ by field_simp [hx₀_pos.ne']]; exact hx₀_pos
  have hU_sub : U ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx h0; rw [mem_singleton_iff] at h0; subst h0; simp [U] at hx
  let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ inner ℝ x (planarUnitVec θ₀)
  let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ inner ℝ x (planarTangentVec θ₀)
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ θ₀ + Real.arctan (s x / c x)
  let rotLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := rot90
      map_add' := fun a b ↦ by
        ext i; fin_cases i
        · simp [rot90_zero]; ring
        · simp [rot90_one]
      map_smul' := fun r a ↦ by ext i; fin_cases i <;> simp [rot90_zero, rot90_one] }
  let rotMap : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    rotLin.toContinuousLinearMap
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ (-2 * γ.stripWidth (φ x)) • rotMap (‖x‖⁻¹ • x)
  have hU_eq : EqOn γ.asympField g U := by
    intro x hx
    have hx_ne : x ≠ 0 := hU_sub hx; have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    have hcx : 0 < c x := hx
    have hnorm_cs : c x ^ 2 + s x ^ 2 = ‖x‖ ^ 2 := by
      have := norm_sq_decom θ₀ x; dsimp only [c, s]; linarith
    have hsqrt_q : Real.sqrt (1 + (s x / c x) ^ 2) = ‖x‖ / c x := by
      rw [show 1 + (s x / c x) ^ 2 = (c x ^ 2 + s x ^ 2) / c x ^ 2 by
        field_simp [hcx.ne'], hnorm_cs, Real.sqrt_div (sq_nonneg ‖x‖),
        Real.sqrt_sq hxn.le, Real.sqrt_sq hcx.le]
    have hcos_at : Real.cos (Real.arctan (s x / c x)) = c x / ‖x‖ := by
      rw [Real.cos_arctan, hsqrt_q, one_div_div]
    have hsin_at : Real.sin (Real.arctan (s x / c x)) = s x / ‖x‖ := by
      rw [Real.sin_arctan, hsqrt_q, div_div_div_cancel_right₀ hcx.ne']
    have hvec_φ : planarUnitVec (φ x) = ‖x‖⁻¹ • x := by
      ext i; fin_cases i
      · change planarUnitVec (θ₀ + Real.arctan (s x / c x)) 0 = ‖x‖⁻¹ * x 0
        rw [planarUnitVec_zero_coord, Real.cos_add, hcos_at, hsin_at]
        have hx0 := congrArg (fun v ↦ v 0) (decom_basis θ₀ x)
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarUnitVec_zero_coord,
          planarTangentVec_zero_coord] at hx0
        dsimp only [c, s] at hx0 ⊢; field_simp [hxn.ne']; linarith
      · change planarUnitVec (θ₀ + Real.arctan (s x / c x)) 1 = ‖x‖⁻¹ * x 1
        rw [planarUnitVec_one_coord, Real.sin_add, hcos_at, hsin_at]
        have hx1 := congrArg (fun v ↦ v 1) (decom_basis θ₀ x)
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarUnitVec_one_coord,
          planarTangentVec_one_coord] at hx1
        dsimp only [c, s] at hx1 ⊢; field_simp [hxn.ne']; linarith
    set u := ‖x‖⁻¹ • x
    rw [γ.asympField_eq_rot90 hx_ne]; dsimp only [g, u]
    rw [γ.stripWidth_eq_of_planarUnitVec_eq
      ((planarUnitVec_complex_arg (norm_inv_smul hxn)).trans hvec_φ.symm)]; rfl
  have hc_cd : ContDiff ℝ 2 c := by
    have h1 : c =
        ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (planarUnitVec θ₀)) := by
      ext x; simp [c, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [h1]
    exact
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (planarUnitVec θ₀)).contDiff).of_le
        le_top
  have hs_cd : ContDiff ℝ 2 s := by
    have h1 : s =
        ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (planarTangentVec θ₀)) := by
      ext x; simp [s, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [h1]
    exact
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (planarTangentVec θ₀)).contDiff).of_le
        le_top
  have hφ_cd : ContDiffOn ℝ 2 φ U :=
    contDiffOn_const.add ((Real.contDiff_arctan.of_le le_top).comp_contDiffOn
      (hs_cd.contDiffOn.div hc_cd.contDiffOn fun x hx ↦ (hx : 0 < c x).ne'))
  have hsw_cd : ContDiff ℝ 2 γ.stripWidth := by
    rw [show γ.stripWidth = fun α ↦ γ.support (α + Real.pi / 2) + γ.support (α - Real.pi / 2) from
      funext γ.stripWidth_eq]
    have hp2 : ContDiff ℝ 2 γ.support := γ.contDiff_support.of_le (by decide)
    exact (hp2.comp (contDiff_id.add contDiff_const)).add
      (hp2.comp (contDiff_id.sub contDiff_const))
  have hnorm_cd : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) U :=
    fun x hx ↦ (contDiffAt_norm ℝ (hU_sub hx)).contDiffWithinAt
  have hg_cd : ContDiffOn ℝ 2 g U :=
    (contDiffOn_const.mul (hsw_cd.comp_contDiffOn hφ_cd)).smul
      ((rotMap.contDiff.of_le le_top).comp_contDiffOn
        ((hnorm_cd.inv fun x hx ↦ (norm_pos_iff.mpr (hU_sub hx)).ne').smul contDiffOn_id))
  exact ((hg_cd x₀ hx₀_U).contDiffAt (hU_open.mem_nhds hx₀_U)
    |>.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hx₀_U) hU_eq))
    |>.contDiffWithinAt

/-- Lemma `lm:orig`: shifting the origin to any point $O' \in \gamma$ perturbs the asymptotic
Hamiltonian vector field $X_\gamma$ by at most $C_1 / \|x\|$. -/
theorem exists_const_asympField_origin_shift {O' : EuclideanSpace ℝ (Fin 2)}
    (hO' : O' ∈ planarSupportBody γ.support γ.isPlanarSupportFun) :
    ∃ C₁ > 0, ∀ {x : EuclideanSpace ℝ (Fin 2)}, 2 * γ.diam ≤ ‖x‖ →
      ‖γ.asympField x - γ.asympField (x - O')‖ ≤ C₁ / ‖x‖ := by
  have hO'_norm : ‖O'‖ ≤ γ.diam := γ.mem_body_norm_le_diam hO'
  refine ⟨20 * γ.diam ^ 2 + 1, by positivity, fun {x} hx ↦ ?_⟩
  have hD := γ.diam_pos; have hxn : 0 < ‖x‖ := by linarith
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hxn
  have hxo_ge : ‖x‖ / 2 ≤ ‖x - O'‖ := by linarith [norm_sub_norm_le x O']
  have hxo_pos : 0 < ‖x - O'‖ := by linarith
  have hxo_ne : x - O' ≠ 0 := norm_pos_iff.mp hxo_pos
  set u1 := ‖x‖⁻¹ • x; set u2 := ‖x - O'‖⁻¹ • (x - O')
  have hu1_norm : ‖u1‖ = 1 := norm_inv_smul hxn
  have hu2_norm : ‖u2‖ = 1 := norm_inv_smul hxo_pos
  have hu_diff : ‖u1 - u2‖ ≤ 2 * γ.diam / ‖x‖ := by
    have hsplit : u1 - u2 = ‖x‖⁻¹ • O' + (‖x‖⁻¹ - ‖x - O'‖⁻¹) • (x - O') := by
      ext i; fin_cases i <;> simp [u1, u2] <;> ring
    have hterm1 : ‖‖x‖⁻¹ • O'‖ ≤ γ.diam / ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxn), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hO'_norm hxn.le
    have hterm2 : ‖(‖x‖⁻¹ - ‖x - O'‖⁻¹) • (x - O')‖ ≤ γ.diam / ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs,
        show ‖x‖⁻¹ - ‖x - O'‖⁻¹ = (‖x - O'‖ - ‖x‖) / (‖x‖ * ‖x - O'‖) by
          field_simp [hxn.ne', hxo_pos.ne'], abs_div, abs_of_pos (mul_pos hxn hxo_pos),
        div_mul_eq_mul_div, mul_div_mul_right _ _ hxo_pos.ne']
      have habs_sub : |‖x - O'‖ - ‖x‖| ≤ γ.diam := by
        have h1 := norm_sub_norm_le (x - O') x; have h2 := norm_sub_norm_le x (x - O')
        rw [show (x - O') - x = -O' by abel, norm_neg] at h1
        rw [show x - (x - O') = O' by abel] at h2
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      exact div_le_div_of_nonneg_right habs_sub hxn.le
    calc ‖u1 - u2‖ ≤ ‖‖x‖⁻¹ • O'‖ + ‖(‖x‖⁻¹ - ‖x - O'‖⁻¹) • (x - O')‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ 2 * γ.diam / ‖x‖ := by
          linarith [hterm1, hterm2, show γ.diam / ‖x‖ + γ.diam / ‖x‖ = 2 * γ.diam / ‖x‖ by ring]
  set α := Complex.arg ⟨u1 0, u1 1⟩; set β := Complex.arg ⟨u2 0, u2 1⟩
  obtain ⟨k, hk⟩ := exists_shift_mem_Icc_two_pi (-Real.pi) (α - β)
  set δ := (α - β) - k * (2 * Real.pi)
  have hper_w : γ.stripWidth α = γ.stripWidth (β + δ) := by
    have hshift := γ.periodic_stripWidth.int_mul k (β + δ)
    rwa [show β + δ + ↑k * (2 * Real.pi) = α by dsimp only [δ]; ring] at hshift
  have hper_vec : planarUnitVec α = planarUnitVec (β + δ) := by
    have hshift := planarUnitVec_periodic.int_mul k (β + δ)
    rwa [show β + δ + ↑k * (2 * Real.pi) = α by dsimp only [δ]; ring] at hshift
  have hδ_bound : |δ| ≤ 4 * γ.diam / ‖x‖ := by
    have h1 := abs_sub_le_two_mul_norm_planarUnitVec_sub (α := β + δ) (β := β)
      (by linarith [hk.1]) (by linarith [hk.2])
    rw [add_sub_cancel_left, ← hper_vec, planarUnitVec_complex_arg hu1_norm,
      planarUnitVec_complex_arg hu2_norm] at h1
    linarith [show 2 * (2 * γ.diam / ‖x‖) = 4 * γ.diam / ‖x‖ by ring]
  have hw_diff : |γ.stripWidth α - γ.stripWidth β| ≤ 2 * γ.diam * |δ| := by
    rw [hper_w, γ.stripWidth_eq, γ.stripWidth_eq]
    have h1 := γ.abs_support_sub_le_diam_mul (β + δ + Real.pi / 2) (β + Real.pi / 2)
    have h2 := γ.abs_support_sub_le_diam_mul (β + δ - Real.pi / 2) (β - Real.pi / 2)
    rw [show β + δ + Real.pi / 2 - (β + Real.pi / 2) = δ by ring] at h1
    rw [show β + δ - Real.pi / 2 - (β - Real.pi / 2) = δ by ring] at h2
    calc |γ.support (β + δ + Real.pi / 2) + γ.support (β + δ - Real.pi / 2) -
            (γ.support (β + Real.pi / 2) + γ.support (β - Real.pi / 2))|
        = |(γ.support (β + δ + Real.pi / 2) - γ.support (β + Real.pi / 2)) +
            (γ.support (β + δ - Real.pi / 2) - γ.support (β - Real.pi / 2))| := by ring_nf
      _ ≤ |γ.support (β + δ + Real.pi / 2) - γ.support (β + Real.pi / 2)| +
            |γ.support (β + δ - Real.pi / 2) - γ.support (β - Real.pi / 2)| := abs_add_le _ _
      _ ≤ 2 * γ.diam * |δ| := by linarith
  rw [γ.asympField_eq_rot90 hx_ne, γ.asympField_eq_rot90 hxo_ne]; dsimp only [u1, u2, α, β]
  rw [show (-2 * γ.stripWidth α) • rot90 u1 - (-2 * γ.stripWidth β) • rot90 u2 =
    (-2 * (γ.stripWidth α - γ.stripWidth β)) • rot90 u1 +
    (-2 * γ.stripWidth β) • rot90 (u1 - u2) by rw [rot90_sub]; module]
  have ht1 : ‖(-2 * (γ.stripWidth α - γ.stripWidth β)) • rot90 u1‖ ≤ 16 * γ.diam ^ 2 / ‖x‖ := by
    rw [norm_smul, norm_rot90, hu1_norm, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_neg (by norm_num : (-2 : ℝ) < 0)]
    have hmul := mul_le_mul_of_nonneg_left hδ_bound (by positivity : (0 : ℝ) ≤ 4 * γ.diam)
    linarith [show 4 * γ.diam * (4 * γ.diam / ‖x‖) = 16 * γ.diam ^ 2 / ‖x‖ by ring]
  have ht2 : ‖(-2 * γ.stripWidth β) • rot90 (u1 - u2)‖ ≤ 4 * γ.diam ^ 2 / ‖x‖ := by
    calc ‖(-2 * γ.stripWidth β) • rot90 (u1 - u2)‖ = 2 * γ.stripWidth β * ‖u1 - u2‖ := by
          rw [norm_smul, norm_rot90, Real.norm_eq_abs, abs_mul,
            abs_of_neg (by norm_num : (-2 : ℝ) < 0), abs_of_pos (γ.stripWidth_pos β)]; ring
      _ ≤ (2 * γ.diam) * (2 * γ.diam / ‖x‖) :=
          mul_le_mul (by linarith [γ.stripWidth_le_diam β]) hu_diff (norm_nonneg _) (by positivity)
      _ = 4 * γ.diam ^ 2 / ‖x‖ := by ring
  calc ‖(-2 * (γ.stripWidth α - γ.stripWidth β)) • rot90 u1 +
          (-2 * γ.stripWidth β) • rot90 (u1 - u2)‖
      ≤ ‖(-2 * (γ.stripWidth α - γ.stripWidth β)) • rot90 u1‖ +
          ‖(-2 * γ.stripWidth β) • rot90 (u1 - u2)‖ := norm_add_le _ _
    _ ≤ 20 * γ.diam ^ 2 / ‖x‖ := by
          linarith [ht1, ht2, show 16 * γ.diam ^ 2 / ‖x‖ + 4 * γ.diam ^ 2 / ‖x‖ =
            20 * γ.diam ^ 2 / ‖x‖ by ring]
    _ ≤ (20 * γ.diam ^ 2 + 1) / ‖x‖ := div_le_div_of_nonneg_right (by linarith) hxn.le

/-! ### Exterior Tangent Angle Estimate (Lemma `lm:ang1`) -/

/-- Any point $X$ with $\|X\| > \mathrm{diam}(\gamma)$ lies outside the convex body of $\gamma$. -/
theorem not_mem_body_of_diam_lt_norm {X : EuclideanSpace ℝ (Fin 2)} (hX : γ.diam < ‖X‖) :
    X ∉ planarSupportBody γ.support γ.isPlanarSupportFun :=
  fun hmem ↦ not_lt.mpr (γ.mem_body_norm_le_diam hmem) hX

/-- The interior angle $\varphi(X) = \pi - (\alpha' - \alpha)$ coincides with the unoriented
Euclidean angle $\angle x X x'$ between the tangent rays to $\gamma$ from $X$. -/
theorem tangentAngle_eq_angle {X : EuclideanSpace ℝ (Fin 2)}
    (hX : X ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    γ.tangentAngle X =
      InnerProductGeometry.angle (γ.negTangentPt X - X) (γ.posTangentPt X - X) := by
  set A := γ.negTangentPt X; set B := γ.posTangentPt X
  set α := γ.negTangentAngle X; set α' := γ.posTangentAngle X
  have hA_eq : A - X = (-dist X A) • planarTangentVec α := by
    calc A - X = -(X - A) := by abel
      _ = -(dist X A • planarTangentVec α) := by rw [(γ.sub_negTangentPt_eq hX).1]
      _ = (-dist X A) • planarTangentVec α := by module
  have hdA := (γ.sub_negTangentPt_eq hX).2; have hdB := (γ.posTangentPt_sub_eq hX).2
  have hcos_eq : Real.cos (InnerProductGeometry.angle (A - X) (B - X)) =
      Real.cos (γ.tangentAngle X) := by
    rw [InnerProductGeometry.cos_angle, hA_eq, (γ.posTangentPt_sub_eq hX).1]
    simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hdB,
      norm_planarTangentVec, mul_one, real_inner_smul_left, real_inner_smul_right,
      inner_planarTangentVec_planarTangentVec]
    dsimp only [A, B, α, α']
    rw [abs_of_pos hdA, show dist X (γ.posTangentPt X) *
          (-dist X (γ.negTangentPt X) * Real.cos (γ.negTangentAngle X - γ.posTangentAngle X)) =
        (dist X (γ.negTangentPt X) * dist X (γ.posTangentPt X)) *
          (-Real.cos (γ.posTangentAngle X - γ.negTangentAngle X)) by
      rw [show γ.negTangentAngle X - γ.posTangentAngle X =
        -(γ.posTangentAngle X - γ.negTangentAngle X) by ring, Real.cos_neg]; ring,
      mul_div_cancel_left₀ _ (mul_pos hdA hdB).ne', ← Real.cos_pi_sub, tangentAngle_def]
  obtain ⟨hφ0, hφpi⟩ := γ.tangentAngle_mem_Ioo hX
  exact (Real.strictAntiOn_cos.injOn
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    ⟨hφ0.le, hφpi.le⟩ hcos_eq).symm

private lemma tangentAngle_le_of_mul_sin {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ {ψ : ℝ}, 0 ≤ ψ → ψ ≤ Real.pi / 2 → ψ ≤ K * Real.sin ψ)
    {X : EuclideanSpace ℝ (Fin 2)} (hX : γ.diam < ‖X‖) :
    γ.tangentAngle X ≤ (2 * K) * γ.diam / ‖X‖ := by
  have hX_out := γ.not_mem_body_of_diam_lt_norm hX
  have hD := γ.diam_pos; have hXn : 0 < ‖X‖ := lt_trans hD hX
  set A := γ.negTangentPt X; set B := γ.posTangentPt X
  set α := γ.negTangentAngle X; set α' := γ.posTangentAngle X
  have hA_norm : ‖A‖ ≤ γ.diam := by
    dsimp only [A]; rw [negTangentPt_def]
    exact γ.mem_body_norm_le_diam (γ.planarSupportCurve_mem_body _)
  have hB_norm : ‖B‖ ≤ γ.diam := by
    dsimp only [B]; rw [posTangentPt_def]
    exact γ.mem_body_norm_le_diam (γ.planarSupportCurve_mem_body _)
  set w := -(‖X‖⁻¹ • X)
  have hw_norm : ‖w‖ = 1 := by dsimp only [w]; rw [norm_neg]; exact norm_inv_smul hXn
  have hw_sq := norm_sq_coords hw_norm
  have hunit_leg : ∀ {u : EuclideanSpace ℝ (Fin 2)},
      ‖u‖ = 1 → 0 < inner ℝ u w → |planarDet u w| ≤ γ.diam / ‖X‖ →
      InnerProductGeometry.angle u w ≤ K * γ.diam / ‖X‖ ∧
      (Real.sin (InnerProductGeometry.angle u w) = planarDet u w ∨
       Real.sin (InnerProductGeometry.angle u w) = -planarDet u w) := by
    intro u hu hpos hdet
    set ψ := InnerProductGeometry.angle u w
    have hcos_eq : Real.cos ψ = inner ℝ u w := by
      rw [InnerProductGeometry.cos_angle, hu, hw_norm, mul_one, div_one]
    have hψ_lt : ψ < Real.pi / 2 := by
      by_contra hge; push Not at hge
      linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge
        (by linarith [InnerProductGeometry.angle_le_pi u w, Real.pi_pos])]
    have hu_sq := norm_sq_coords hu
    have hdet_sq : inner ℝ u w ^ 2 + planarDet u w ^ 2 = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two, planarDet_def]
      simp only [RCLike.inner_apply, conj_trivial]
      linear_combination (w 0 ^ 2 + w 1 ^ 2) * hu_sq + hw_sq
    have hsin_sq : Real.sin ψ ^ 2 = planarDet u w ^ 2 := by
      have := Real.sin_sq_add_cos_sq ψ; rw [hcos_eq] at this; linarith
    have hsin_nonneg : 0 ≤ Real.sin ψ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
        (by linarith [Real.pi_pos])
    have habs_sin : Real.sin ψ = |planarDet u w| := by
      nlinarith [sq_abs (planarDet u w), abs_nonneg (planarDet u w)]
    have h1 : ψ ≤ K * |planarDet u w| :=
      habs_sin ▸ hbound (InnerProductGeometry.angle_nonneg u w) hψ_lt.le
    refine ⟨by calc ψ ≤ K * |planarDet u w| := h1
      _ ≤ K * (γ.diam / ‖X‖) := mul_le_mul_of_nonneg_left hdet hK
      _ = K * γ.diam / ‖X‖ := by ring, ?_⟩
    rcases le_total 0 (planarDet u w) with hp | hn
    · left; rwa [abs_of_nonneg hp] at habs_sin
    · right; rwa [abs_of_nonpos hn] at habs_sin
  set uA := -planarTangentVec α; set uB := planarTangentVec α'
  have huA_norm : ‖uA‖ = 1 := by rw [norm_neg, norm_planarTangentVec]
  have huB_norm : ‖uB‖ = 1 := norm_planarTangentVec α'
  have hdetA : planarDet uA w = -(γ.support α / ‖X‖) := by
    dsimp only [uA, w, α]
    have hs := (γ.negTangentAngle_spec hX_out).2.1
    rw [planarDet_def]
    simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      planarTangentVec_zero_coord, planarTangentVec_one_coord]
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hs
    simp only [RCLike.inner_apply, conj_trivial, planarUnitVec_zero_coord,
      planarUnitVec_one_coord] at hs
    rw [div_eq_mul_inv]; linear_combination (-‖X‖⁻¹) * hs
  have hdetB : planarDet uB w = γ.support α' / ‖X‖ := by
    dsimp only [uB, w, α']
    have hs := (γ.posTangentAngle_spec hX_out).2.1
    rw [planarDet_def]
    simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      planarTangentVec_zero_coord, planarTangentVec_one_coord]
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hs
    simp only [RCLike.inner_apply, conj_trivial, planarUnitVec_zero_coord,
      planarUnitVec_one_coord] at hs
    rw [div_eq_mul_inv]; linear_combination ‖X‖⁻¹ * hs
  have hinA_pos : 0 < inner ℝ uA w := by
    have hX_sq := norm_sq_decom α X; dsimp only [α] at hX_sq
    rw [(γ.negTangentAngle_spec hX_out).2.1] at hX_sq
    have hA_exp : A = γ.support α • planarUnitVec α +
        (inner ℝ X (planarTangentVec α) - dist X A) • planarTangentVec α := by
      have h1 : A = X - dist X A • planarTangentVec α := by
        calc A = X - (X - A) := by abel
          _ = _ := by dsimp only [A, α]; rw [(γ.sub_negTangentPt_eq hX_out).1]
      conv_lhs => rw [h1]; arg 1; rw [decom_basis α X]
      dsimp only [α]; rw [(γ.negTangentAngle_spec hX_out).2.1]; module
    have hA_sq : ‖A‖ ^ 2 = γ.support α ^ 2 +
        (inner ℝ X (planarTangentVec α) - dist X A) ^ 2 := by
      have := norm_sq_decom α A
      rw [hA_exp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_planarUnitVec_self, inner_planarTangentVec_planarUnitVec, sub_self, Real.sin_zero,
        inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm (planarTangentVec α) (planarUnitVec α),
        inner_planarTangentVec_planarUnitVec, sub_self, Real.sin_zero,
        inner_planarTangentVec_self, ← hA_exp] at this
      linear_combination this
    have hdA : 0 < dist X A := (γ.sub_negTangentPt_eq hX_out).2
    have hcoord_pos : 0 < inner ℝ X (planarTangentVec α) := by
      have h1 : ‖A‖ ^ 2 ≤ γ.diam ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hA_norm 2
      have h2 : γ.diam ^ 2 < ‖X‖ ^ 2 := pow_lt_pow_left₀ hX hD.le (by norm_num)
      nlinarith
    dsimp only [uA, w]
    rw [inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_right, real_inner_comm]
    exact mul_pos (inv_pos.mpr hXn) hcoord_pos
  have hinB_pos : 0 < inner ℝ uB w := by
    have hX_sq := norm_sq_decom α' X; dsimp only [α'] at hX_sq
    rw [(γ.posTangentAngle_spec hX_out).2.1] at hX_sq
    have hB_exp : B = γ.support α' • planarUnitVec α' +
        (inner ℝ X (planarTangentVec α') + dist X B) • planarTangentVec α' := by
      have h1 : B = X + dist X B • planarTangentVec α' := by
        calc B = X + (B - X) := by abel
          _ = _ := by dsimp only [B, α']; rw [(γ.posTangentPt_sub_eq hX_out).1]
      conv_lhs => rw [h1]; arg 1; rw [decom_basis α' X]
      dsimp only [α']; rw [(γ.posTangentAngle_spec hX_out).2.1]; module
    have hB_sq : ‖B‖ ^ 2 = γ.support α' ^ 2 +
        (inner ℝ X (planarTangentVec α') + dist X B) ^ 2 := by
      have := norm_sq_decom α' B
      rw [hB_exp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_planarUnitVec_self, inner_planarTangentVec_planarUnitVec, sub_self, Real.sin_zero,
        inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm (planarTangentVec α') (planarUnitVec α'),
        inner_planarTangentVec_planarUnitVec, sub_self, Real.sin_zero,
        inner_planarTangentVec_self, ← hB_exp] at this
      linear_combination this
    have hdB : 0 < dist X B := (γ.posTangentPt_sub_eq hX_out).2
    have hcoord_neg : inner ℝ X (planarTangentVec α') < 0 := by
      have h1 : ‖B‖ ^ 2 ≤ γ.diam ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB_norm 2
      have h2 : γ.diam ^ 2 < ‖X‖ ^ 2 := pow_lt_pow_left₀ hX hD.le (by norm_num)
      nlinarith
    dsimp only [uB, w]; rw [inner_neg_right, real_inner_smul_right, real_inner_comm]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr hXn) hcoord_neg)
  have hlegA := hunit_leg huA_norm hinA_pos (by
    rw [hdetA, abs_neg, abs_of_pos (div_pos (γ.support_pos α) hXn)]
    exact div_le_div_of_nonneg_right (γ.support_le_diam α) hXn.le)
  have hlegB := hunit_leg huB_norm hinB_pos (by
    rw [hdetB, abs_of_pos (div_pos (γ.support_pos α') hXn)]
    exact div_le_div_of_nonneg_right (γ.support_le_diam α') hXn.le)
  have hsinA : Real.sin (InnerProductGeometry.angle uA w) = -planarDet uA w := by
    rcases hlegA.2 with h1 | h2
    · linarith [show planarDet uA w < 0 by rw [hdetA]; linarith [div_pos (γ.support_pos α) hXn],
        InnerProductGeometry.sin_angle_nonneg uA w]
    · exact h2
  have hsinB : Real.sin (InnerProductGeometry.angle uB w) = planarDet uB w := by
    rcases hlegB.2 with h1 | h2
    · exact h1
    · linarith [show 0 < planarDet uB w by rw [hdetB]; exact div_pos (γ.support_pos α') hXn,
        InnerProductGeometry.sin_angle_nonneg uB w]
  have hsum_eq : InnerProductGeometry.angle uA uB =
      InnerProductGeometry.angle uA w + InnerProductGeometry.angle uB w := by
    have hcos_sum : Real.cos (InnerProductGeometry.angle uA w + InnerProductGeometry.angle uB w) =
        Real.cos (InnerProductGeometry.angle uA uB) := by
      rw [Real.cos_add, InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
        InnerProductGeometry.cos_angle, huA_norm, huB_norm, hw_norm,
        mul_one, div_one, div_one, div_one, hsinA, hsinB, real_inner_comm w uB,
        PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two, planarDet_def, planarDet_def]
      simp only [RCLike.inner_apply, conj_trivial]
      linear_combination (uA 0 * uB 0 + uA 1 * uB 1) * hw_sq
    have ha1 : InnerProductGeometry.angle uA w < Real.pi / 2 := by
      by_contra hge; push Not at hge
      have hc := Real.cos_nonpos_of_pi_div_two_le_of_le hge
        (by linarith [InnerProductGeometry.angle_le_pi uA w, Real.pi_pos])
      rw [InnerProductGeometry.cos_angle, huA_norm, hw_norm, mul_one, div_one] at hc; linarith
    have ha2 : InnerProductGeometry.angle uB w < Real.pi / 2 := by
      by_contra hge; push Not at hge
      have hc := Real.cos_nonpos_of_pi_div_two_le_of_le hge
        (by linarith [InnerProductGeometry.angle_le_pi uB w, Real.pi_pos])
      rw [InnerProductGeometry.cos_angle, huB_norm, hw_norm, mul_one, div_one] at hc; linarith
    exact Real.strictAntiOn_cos.injOn
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨add_nonneg (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_nonneg _ _),
        by linarith⟩ hcos_sum.symm
  have hang_uA_uB : γ.tangentAngle X = InnerProductGeometry.angle uA uB := by
    rw [γ.tangentAngle_eq_angle hX_out]
    have hA_eq : A - X = dist X A • uA := by
      dsimp only [uA]; rw [smul_neg, ← (γ.sub_negTangentPt_eq hX_out).1]; abel
    rw [hA_eq, (γ.posTangentPt_sub_eq hX_out).1,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (γ.sub_negTangentPt_eq hX_out).2,
      InnerProductGeometry.angle_smul_right_of_pos _ _ (γ.posTangentPt_sub_eq hX_out).2]
  rw [hang_uA_uB, hsum_eq]
  linarith [hlegA.1, hlegB.1,
    show K * γ.diam / ‖X‖ + K * γ.diam / ‖X‖ = (2 * K) * γ.diam / ‖X‖ by ring]

/-- Lemma `lm:ang1`: for any point $X$ with $\|X\| > \mathrm{diam}(\gamma)$, the exterior tangent
angle satisfies $\varphi(X) \le 4 D / \|X\|$. -/
theorem tangentAngle_le_four_diam_div_norm {X : EuclideanSpace ℝ (Fin 2)} (hX : γ.diam < ‖X‖) :
    γ.tangentAngle X ≤ 4 * γ.diam / ‖X‖ := by
  have h := γ.tangentAngle_le_of_mul_sin (K := 2) (by norm_num) (fun {ψ} h0 hpi ↦ by
    have h1 := abs_le_two_mul_abs_sin (by linarith [Real.pi_pos]) hpi
    rwa [abs_of_nonneg h0,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))] at h1) hX
  linarith

/-- Sharp Jordan-inequality refinement of Lemma `lm:ang1`: for any point $X$ with
$\|X\| > \mathrm{diam}(\gamma)$, the exterior tangent angle satisfies
$\varphi(X) \le \pi D / \|X\|$. -/
theorem tangentAngle_le_pi_diam_div_norm {X : EuclideanSpace ℝ (Fin 2)} (hX : γ.diam < ‖X‖) :
    γ.tangentAngle X ≤ Real.pi * γ.diam / ‖X‖ := by
  have h := γ.tangentAngle_le_of_mul_sin (K := Real.pi / 2) (by positivity)
    (fun {ψ} h0 hpi ↦ by
      have hsin := Real.mul_le_sin h0 hpi
      have hmul := mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ Real.pi / 2)
      have hid : Real.pi / 2 * (2 / Real.pi * ψ) = ψ := by
        field_simp [Real.pi_ne_zero]
      linarith) hX
  have h2 : 2 * (Real.pi / 2) * γ.diam / ‖X‖ = Real.pi * γ.diam / ‖X‖ := by ring
  linarith

/-! ### Sharp Tangential-Projection Strip-Width Estimate and Counterexample (Lemma `lm:width`) -/

private lemma exists_tangency_angles_near_perp {r : ℝ} (hr : 2 * γ.diam < r) (α : ℝ) :
    ∃ θ₁ θ₂ : ℝ,
      planarSupportCurve γ.support θ₁ = γ.negTangentPt (r • planarUnitVec α) ∧
      planarSupportCurve γ.support θ₂ = γ.posTangentPt (r • planarUnitVec α) ∧
      |θ₁ - (α - Real.pi / 2)| ≤ 2 * γ.diam / r ∧
      |θ₂ - (α + Real.pi / 2)| ≤ 2 * γ.diam / r := by
  have hD := γ.diam_pos; have hr_pos : 0 < r := by linarith
  set X := r • planarUnitVec α
  have hX_norm : ‖X‖ = r := norm_smul_unit (norm_planarUnitVec α) hr_pos.le
  have hX_out := γ.not_mem_body_of_diam_lt_norm (by rw [hX_norm]; linarith)
  have hangle_bound : ∀ {θ : ℝ}, inner ℝ X (planarUnitVec θ) = γ.support θ →
      ∃ k : ℤ, |(θ - α) - k * (2 * Real.pi)| ≤ Real.pi ∧
        |Real.cos (θ - α)| ≤ γ.diam / r := by
    intro θ hsupp
    have hcos : r * Real.cos (θ - α) = γ.support θ := by
      have h1 : inner ℝ X (planarUnitVec θ) = r * Real.cos (θ - α) := by
        dsimp only [X]; rw [real_inner_smul_left, inner_planarUnitVec_planarUnitVec,
          show α - θ = -(θ - α) by ring, Real.cos_neg]
      linarith
    have hcpos : 0 < Real.cos (θ - α) := by nlinarith [γ.support_pos θ]
    obtain ⟨k, hk⟩ := exists_shift_mem_Icc_two_pi (-Real.pi) (θ - α)
    exact ⟨k, abs_le.mpr ⟨hk.1, by linarith [hk.2]⟩,
      by rw [abs_of_pos hcpos, le_div_iff₀ hr_pos]; linarith [γ.support_le_diam θ]⟩
  obtain ⟨k1, hk1_pi, hcos1⟩ := hangle_bound (γ.negTangentAngle_spec hX_out).2.1
  obtain ⟨k2, hk2_pi, hcos2⟩ := hangle_bound (γ.posTangentAngle_spec hX_out).2.1
  set θ1 := γ.negTangentAngle X - k1 * (2 * Real.pi)
  set θ2 := γ.posTangentAngle X - k2 * (2 * Real.pi)
  have hθ1_curve : planarSupportCurve γ.support θ1 = γ.negTangentPt X := by
    rw [negTangentPt_def, show θ1 = γ.negTangentAngle X + ↑(-k1) * (2 * Real.pi) by
      dsimp only [θ1]; push_cast; ring]
    exact γ.periodic_planarSupportCurve.int_mul (-k1) (γ.negTangentAngle X)
  have hθ2_curve : planarSupportCurve γ.support θ2 = γ.posTangentPt X := by
    rw [posTangentPt_def, show θ2 = γ.posTangentAngle X + ↑(-k2) * (2 * Real.pi) by
      dsimp only [θ2]; push_cast; ring]
    exact γ.periodic_planarSupportCurve.int_mul (-k2) (γ.posTangentAngle X)
  have hθ1_α : θ1 - α = (γ.negTangentAngle X - α) - k1 * (2 * Real.pi) := by dsimp only [θ1]; ring
  have hθ2_α : θ2 - α = (γ.posTangentAngle X - α) - k2 * (2 * Real.pi) := by dsimp only [θ2]; ring
  have hsin1_pos : 0 < Real.sin (α - θ1) := by
    have hpos := (γ.negTangentAngle_spec hX_out).2.2
    rw [← hθ1_curve] at hpos
    have hdir : planarTangentVec θ1 = planarTangentVec (γ.negTangentAngle X) := by
      rw [show θ1 = γ.negTangentAngle X + ↑(-k1) * (2 * Real.pi) by
        dsimp only [θ1]; push_cast; ring]
      exact planarTangentVec_periodic.int_mul (-k1) (γ.negTangentAngle X)
    rw [← hdir, inner_sub_left, γ.inner_planarSupportCurve_planarTangentVec] at hpos
    have hx_in : inner ℝ X (planarTangentVec θ1) = r * Real.sin (α - θ1) := by
      dsimp only [X]
      rw [real_inner_smul_left, real_inner_comm, inner_planarTangentVec_planarUnitVec]
    have hd_le := (abs_le.mp (γ.abs_deriv_support_le_diam θ1)).1
    have hsin_gt : -γ.diam / r < Real.sin (α - θ1) := (div_lt_iff₀ hr_pos).mpr (by nlinarith)
    have hcos_lt_half : |Real.cos (θ1 - α)| < 1 / 2 := by
      have hper : Real.cos (θ1 - α) = Real.cos (γ.negTangentAngle X - α) := by
        rw [show θ1 - α = (γ.negTangentAngle X - α) + ↑(-k1) * (2 * Real.pi) by
          dsimp only [θ1]; push_cast; ring]
        exact Function.Periodic.int_mul Real.cos_add_two_pi (-k1) _
      rw [hper]; exact hcos1.trans_lt ((div_lt_div_iff₀ hr_pos (by norm_num)).mpr (by linarith))
    have hsq := Real.sin_sq_add_cos_sq (α - θ1)
    have hcos_sq : Real.cos (α - θ1) ^ 2 < 1 / 4 := by
      rw [show α - θ1 = -(θ1 - α) by ring, Real.cos_neg]
      nlinarith [sq_abs (Real.cos (θ1 - α)), abs_nonneg (Real.cos (θ1 - α))]
    have hneg_half : -1 / 2 < -γ.diam / r :=
      (div_lt_div_iff₀ (by norm_num) hr_pos).mpr (by linarith)
    nlinarith [sq_nonneg (Real.sin (α - θ1) - 1 / 2), hsin_gt]
  have hsin2_neg : Real.sin (α - θ2) < 0 := by
    have hneg := (γ.posTangentAngle_spec hX_out).2.2
    rw [← hθ2_curve] at hneg
    have hdir : planarTangentVec θ2 = planarTangentVec (γ.posTangentAngle X) := by
      rw [show θ2 = γ.posTangentAngle X + ↑(-k2) * (2 * Real.pi) by
        dsimp only [θ2]; push_cast; ring]
      exact planarTangentVec_periodic.int_mul (-k2) (γ.posTangentAngle X)
    rw [← hdir, inner_sub_left, γ.inner_planarSupportCurve_planarTangentVec] at hneg
    have hx_in : inner ℝ X (planarTangentVec θ2) = r * Real.sin (α - θ2) := by
      dsimp only [X]
      rw [real_inner_smul_left, real_inner_comm, inner_planarTangentVec_planarUnitVec]
    have hd_le := (abs_le.mp (γ.abs_deriv_support_le_diam θ2)).2
    have hsin_lt : Real.sin (α - θ2) < γ.diam / r := (lt_div_iff₀ hr_pos).mpr (by nlinarith)
    have hcos_lt_half : |Real.cos (θ2 - α)| < 1 / 2 := by
      have hper : Real.cos (θ2 - α) = Real.cos (γ.posTangentAngle X - α) := by
        rw [show θ2 - α = (γ.posTangentAngle X - α) + ↑(-k2) * (2 * Real.pi) by
          dsimp only [θ2]; push_cast; ring]
        exact Function.Periodic.int_mul Real.cos_add_two_pi (-k2) _
      rw [hper]; exact hcos2.trans_lt ((div_lt_div_iff₀ hr_pos (by norm_num)).mpr (by linarith))
    have hsq := Real.sin_sq_add_cos_sq (α - θ2)
    have hcos_sq : Real.cos (α - θ2) ^ 2 < 1 / 4 := by
      rw [show α - θ2 = -(θ2 - α) by ring, Real.cos_neg]
      nlinarith [sq_abs (Real.cos (θ2 - α)), abs_nonneg (Real.cos (θ2 - α))]
    have hpos_half : γ.diam / r < 1 / 2 := (div_lt_div_iff₀ hr_pos (by norm_num)).mpr (by linarith)
    nlinarith [sq_nonneg (Real.sin (α - θ2) + 1 / 2), hsin_lt]
  have hθ1_close : |θ1 - (α - Real.pi / 2)| ≤ Real.pi / 2 := by
    have hmem : θ1 - α ∈ Icc (-Real.pi) Real.pi := by rw [hθ1_α]; exact abs_le.mp hk1_pi
    have hsin_neg' : Real.sin (θ1 - α) < 0 := by
      rw [show θ1 - α = -(α - θ1) by ring, Real.sin_neg]; linarith
    have hlt_pi : θ1 - α < Real.pi := lt_of_le_of_ne hmem.2 fun h ↦ by
      rw [h, Real.sin_pi] at hsin_neg'; exact lt_irrefl 0 hsin_neg'
    have hle_zero : θ1 - α ≤ 0 := by
      by_contra hgt; push Not at hgt; linarith [Real.sin_pos_of_pos_of_lt_pi hgt hlt_pi]
    exact abs_le.mpr ⟨by linarith [hmem.1], by linarith⟩
  have hθ2_close : |θ2 - (α + Real.pi / 2)| ≤ Real.pi / 2 := by
    have hmem : θ2 - α ∈ Icc (-Real.pi) Real.pi := by rw [hθ2_α]; exact abs_le.mp hk2_pi
    have hsin_pos' : 0 < Real.sin (θ2 - α) := by
      rw [show θ2 - α = -(α - θ2) by ring, Real.sin_neg]; linarith
    have hgt_mpi : -(θ2 - α) < Real.pi := lt_of_le_of_ne (by linarith [hmem.1]) fun h ↦ by
      have h1 : θ2 - α = -Real.pi := by linarith
      rw [h1, Real.sin_neg, Real.sin_pi, neg_zero] at hsin_pos'; exact lt_irrefl 0 hsin_pos'
    have hge_zero : 0 ≤ θ2 - α := by
      by_contra hlt; push Not at hlt
      have hsn := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -(θ2 - α)) hgt_mpi
      rw [Real.sin_neg] at hsn; linarith
    exact abs_le.mpr ⟨by linarith, by linarith [hmem.2]⟩
  refine ⟨θ1, θ2, hθ1_curve, hθ2_curve, ?_, ?_⟩
  · have h1 := abs_le_two_mul_abs_sin (abs_le.mp hθ1_close).1 (abs_le.mp hθ1_close).2
    rw [show θ1 - (α - Real.pi / 2) = (θ1 - α) + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two] at h1
    have hper : Real.cos (θ1 - α) = Real.cos (γ.negTangentAngle X - α) := by
      rw [show θ1 - α = (γ.negTangentAngle X - α) + ↑(-k1) * (2 * Real.pi) by
        dsimp only [θ1]; push_cast; ring]
      exact Function.Periodic.int_mul Real.cos_add_two_pi (-k1) _
    rw [hper] at h1
    calc |θ1 - (α - Real.pi / 2)|
        ≤ 2 * |Real.cos (γ.negTangentAngle X - α)| := by
          rw [show θ1 - (α - Real.pi / 2) = θ1 - α + Real.pi / 2 by ring]; exact h1
      _ ≤ 2 * (γ.diam / r) := mul_le_mul_of_nonneg_left hcos1 (by norm_num)
      _ = 2 * γ.diam / r := by ring
  · have h1 := abs_le_two_mul_abs_sin (abs_le.mp hθ2_close).1 (abs_le.mp hθ2_close).2
    rw [show θ2 - (α + Real.pi / 2) = (θ2 - α) - Real.pi / 2 by ring,
      Real.sin_sub_pi_div_two, abs_neg] at h1
    have hper : Real.cos (θ2 - α) = Real.cos (γ.posTangentAngle X - α) := by
      rw [show θ2 - α = (γ.posTangentAngle X - α) + ↑(-k2) * (2 * Real.pi) by
        dsimp only [θ2]; push_cast; ring]
      exact Function.Periodic.int_mul Real.cos_add_two_pi (-k2) _
    rw [hper] at h1
    calc |θ2 - (α + Real.pi / 2)|
        ≤ 2 * |Real.cos (γ.posTangentAngle X - α)| := by
          rw [show θ2 - (α + Real.pi / 2) = θ2 - α - Real.pi / 2 by ring]; exact h1
      _ ≤ 2 * (γ.diam / r) := mul_le_mul_of_nonneg_left hcos2 (by norm_num)
      _ = 2 * γ.diam / r := by ring

/-- Sharp repaired Lemma `lm:width`: for $X = r e(\alpha)$ with $r > \mathrm{diam}(\gamma)$, the
strip width $w_\gamma(\alpha)$ differs from the tangential projection
$|\langle x'(X) - x(X), e'(\alpha) \rangle|$ between the two support lines through the tangency
points by at most $C_2 / r$. -/
theorem exists_const_stripWidth_sub_tangency_proj_le :
    ∃ C₂ > 0, ∀ {r : ℝ}, γ.diam < r → ∀ α : ℝ,
      |γ.stripWidth α -
        (|inner ℝ (γ.posTangentPt (r • planarUnitVec α) - γ.negTangentPt (r • planarUnitVec α))
          (planarTangentVec α)|)| ≤ C₂ / r := by
  refine ⟨8 * γ.diam ^ 2, by positivity [γ.diam_pos], fun {r} hr α ↦ ?_⟩
  have hD := γ.diam_pos; have hr_pos : 0 < r := lt_trans hD hr
  set X := r • planarUnitVec α
  set A := γ.negTangentPt X; set B := γ.posTangentPt X
  have hproj_le : inner ℝ (B - A) (planarTangentVec α) ≤ γ.stripWidth α := by
    rw [inner_sub_left]
    have hB_in : inner ℝ B (planarTangentVec α) = inner ℝ B (planarUnitVec (α + Real.pi / 2)) := by
      rw [planarUnitVec_add_pi_div_two]
    have hA_in : inner ℝ A (planarTangentVec α) = -inner ℝ A (planarUnitVec (α - Real.pi / 2)) := by
      rw [planarUnitVec_sub_pi_div_two, inner_neg_right, neg_neg]
    rw [hB_in, hA_in, γ.stripWidth_eq]
    have h1 := inner_planarSupportCurve_le γ.isPlanarSupportFun
      (γ.posTangentAngle X) (α + Real.pi / 2)
    have h2 := inner_planarSupportCurve_le γ.isPlanarSupportFun
      (γ.negTangentAngle X) (α - Real.pi / 2)
    rw [← posTangentPt_def] at h1; rw [← negTangentPt_def] at h2; linarith
  by_cases hr2 : r ≤ 2 * γ.diam
  · have hAB_norm : ‖B - A‖ ≤ γ.diam := by
      dsimp only [A, B]; rw [← dist_eq_norm, posTangentPt_def, negTangentPt_def]
      exact γ.dist_planarSupportCurve_le_diam _ _
    have habs_in : |inner ℝ (B - A) (planarTangentVec α)| ≤ γ.diam := by
      calc |inner ℝ (B - A) (planarTangentVec α)| ≤ ‖B - A‖ * ‖planarTangentVec α‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖B - A‖ := by rw [norm_planarTangentVec, mul_one]
        _ ≤ γ.diam := hAB_norm
    have hdiff : |γ.stripWidth α - (|inner ℝ (B - A) (planarTangentVec α)|)| ≤ 2 * γ.diam := by
      rw [abs_le]
      exact ⟨by linarith [γ.stripWidth_pos α, abs_nonneg (inner ℝ (B - A) (planarTangentVec α))],
        by linarith [γ.stripWidth_le_diam α, abs_nonneg (inner ℝ (B - A) (planarTangentVec α))]⟩
    exact hdiff.trans ((le_div_iff₀ hr_pos).mpr (by nlinarith))
  · push Not at hr2
    obtain ⟨θ1, θ2, hθ1_curve, hθ2_curve, hθ1_le, hθ2_le⟩ :=
      γ.exists_tangency_angles_near_perp hr2 α
    have hgap_bound : ∀ {θ η : ℝ}, |θ - η| ≤ 2 * γ.diam / r →
        γ.support η - inner ℝ (planarSupportCurve γ.support θ) (planarUnitVec η) ≤
          4 * γ.diam ^ 2 / r := by
      intro θ η hangle_le
      have hcurve_norm := γ.mem_body_norm_le_diam (γ.planarSupportCurve_mem_body θ)
      have hsplit : γ.support η - inner ℝ (planarSupportCurve γ.support θ) (planarUnitVec η) =
          (γ.support η - γ.support θ) +
            inner ℝ (planarSupportCurve γ.support θ) (planarUnitVec θ - planarUnitVec η) := by
        rw [inner_sub_right, inner_planarSupportCurve_planarUnitVec]; ring
      have ht1 : |γ.support η - γ.support θ| ≤ 2 * γ.diam ^ 2 / r := by
        calc |γ.support η - γ.support θ| ≤ γ.diam * |η - θ| := γ.abs_support_sub_le_diam_mul η θ
          _ = γ.diam * |θ - η| := by rw [abs_sub_comm]
          _ ≤ γ.diam * (2 * γ.diam / r) := mul_le_mul_of_nonneg_left hangle_le hD.le
          _ = 2 * γ.diam ^ 2 / r := by ring
      have ht2 : |inner ℝ (planarSupportCurve γ.support θ) (planarUnitVec θ - planarUnitVec η)| ≤
          2 * γ.diam ^ 2 / r := by
        calc |inner ℝ (planarSupportCurve γ.support θ) (planarUnitVec θ - planarUnitVec η)|
            ≤ ‖planarSupportCurve γ.support θ‖ * ‖planarUnitVec θ - planarUnitVec η‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ γ.diam * |θ - η| :=
              mul_le_mul hcurve_norm (norm_planarUnitVec_sub_le θ η) (norm_nonneg _) hD.le
          _ ≤ γ.diam * (2 * γ.diam / r) := mul_le_mul_of_nonneg_left hangle_le hD.le
          _ = 2 * γ.diam ^ 2 / r := by ring
      calc γ.support η - inner ℝ (planarSupportCurve γ.support θ) (planarUnitVec η)
          ≤ |γ.support η - inner ℝ (planarSupportCurve γ.support θ) (planarUnitVec η)| :=
            le_abs_self _
        _ ≤ |γ.support η - γ.support θ| +
              |inner ℝ (planarSupportCurve γ.support θ) (planarUnitVec θ - planarUnitVec η)| := by
            rw [hsplit]; exact abs_add_le _ _
        _ ≤ 4 * γ.diam ^ 2 / r := by
            linarith [ht1, ht2,
              show 2 * γ.diam ^ 2 / r + 2 * γ.diam ^ 2 / r = 4 * γ.diam ^ 2 / r by ring]
    have hb1 : γ.support (α - Real.pi / 2) - inner ℝ A (planarUnitVec (α - Real.pi / 2)) ≤
        4 * γ.diam ^ 2 / r := by
      dsimp only [A]; rw [← hθ1_curve]; exact hgap_bound hθ1_le
    have hb2 : γ.support (α + Real.pi / 2) - inner ℝ B (planarUnitVec (α + Real.pi / 2)) ≤
        4 * γ.diam ^ 2 / r := by
      dsimp only [B]; rw [← hθ2_curve]; exact hgap_bound hθ2_le
    have hlow : γ.stripWidth α - 8 * γ.diam ^ 2 / r ≤ inner ℝ (B - A) (planarTangentVec α) := by
      rw [inner_sub_left,
        show inner ℝ B (planarTangentVec α) = inner ℝ B (planarUnitVec (α + Real.pi / 2)) by
          rw [planarUnitVec_add_pi_div_two],
        show inner ℝ A (planarTangentVec α) = -inner ℝ A (planarUnitVec (α - Real.pi / 2)) by
          rw [planarUnitVec_sub_pi_div_two, inner_neg_right, neg_neg],
        γ.stripWidth_eq]
      linarith [hb1, hb2, show (γ.support (α + Real.pi / 2) + γ.support (α - Real.pi / 2)) -
        8 * γ.diam ^ 2 / r = (γ.support (α + Real.pi / 2) - 4 * γ.diam ^ 2 / r) +
        (γ.support (α - Real.pi / 2) - 4 * γ.diam ^ 2 / r) by ring]
    rcases le_total 0 (inner ℝ (B - A) (planarTangentVec α)) with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg, abs_le]; exact ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos hneg, abs_le]; exact ⟨by linarith [γ.stripWidth_pos α], by linarith⟩

/-- Width of the standard $2 \times 1$ ellipse `SupportOval.ellipse 2 1` in direction $\pi / 4$
equals $\sqrt{10}$. -/
theorem ellipse_two_one_stripWidth_pi_div_four :
    (ellipse 2 1 (by norm_num) (by norm_num)).stripWidth (Real.pi / 4) = Real.sqrt 10 := by
  rw [ellipse_stripWidth, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have h1 : (2 : ℝ) ^ 2 * (√2 / 2) ^ 2 + 1 ^ 2 * (√2 / 2) ^ 2 = 5 / 2 := by
    have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); ring_nf; linarith
  rw [h1]
  have hsq : (2 * Real.sqrt (5 / 2)) ^ 2 = Real.sqrt 10 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg (5 / 2), Real.sqrt_nonneg 10]

private lemma not_exists_const_stripWidth_sub_dist_tangentPt_le_aux
    (hsupp : ∀ θ, γ.support θ = Real.sqrt (2 ^ 2 * Real.cos θ ^ 2 + 1 ^ 2 * Real.sin θ ^ 2))
    (hw : γ.stripWidth (Real.pi / 4) = Real.sqrt 10) :
    ¬ ∃ C₂ : ℝ, ∀ {r : ℝ}, γ.diam < r →
      |γ.stripWidth (Real.pi / 4) -
        dist (γ.negTangentPt (r • planarUnitVec (Real.pi / 4)))
          (γ.posTangentPt (r • planarUnitVec (Real.pi / 4)))| ≤ C₂ / r := by
  intro ⟨C₂, hC₂⟩
  have hD := γ.diam_pos
  have hcurve_coord : ∀ θ : ℝ,
      planarSupportCurve γ.support θ 0 = 4 * Real.cos θ / γ.support θ ∧
      planarSupportCurve γ.support θ 1 = Real.sin θ / γ.support θ := by
    intro θ
    set q : ℝ → ℝ := fun t ↦ 2 ^ 2 * Real.cos t ^ 2 + 1 ^ 2 * Real.sin t ^ 2
    have hq_pos : ∀ t, 0 < q t := fun t ↦ by
      dsimp only [q]
      nlinarith only [sq_nonneg (Real.cos t), sq_nonneg (Real.sin t), Real.cos_sq_add_sin_sq t]
    have hq_deriv : ∀ t, HasDerivAt q (-6 * Real.sin t * Real.cos t) t := fun t ↦ by
      convert (((Real.hasDerivAt_cos t).pow 2).const_mul ((2 : ℝ) ^ 2)).add
        (((Real.hasDerivAt_sin t).pow 2).const_mul ((1 : ℝ) ^ 2)) using 1; ring
    have hp_deriv : HasDerivAt γ.support (-3 * Real.sin θ * Real.cos θ / γ.support θ) θ := by
      convert (hq_deriv θ).sqrt (hq_pos θ).ne' using 1
      · ext t; exact hsupp t
      · rw [hsupp θ]; dsimp only [q]; field_simp [(Real.sqrt_pos.mpr (hq_pos θ)).ne']; ring
    rw [planarSupportCurve_def, hp_deriv.deriv]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarUnitVec_zero_coord,
      planarUnitVec_one_coord, planarTangentVec_zero_coord, planarTangentVec_one_coord]
    have hp_ne : γ.support θ ≠ 0 := (γ.support_pos θ).ne'
    have hp_sq : γ.support θ ^ 2 = 4 * Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
      rw [hsupp θ, Real.sq_sqrt (by
        have hqp := hq_pos θ; dsimp only [q] at hqp; linarith only [hqp])]; ring
    exact ⟨by field_simp [hp_ne]; linear_combination Real.cos θ * hp_sq +
      4 * Real.cos θ * Real.cos_sq_add_sin_sq θ,
      by field_simp [hp_ne]; linear_combination Real.sin θ * hp_sq +
        Real.sin θ * Real.cos_sq_add_sin_sq θ⟩
  set P1 := planarSupportCurve γ.support (-(Real.pi / 4))
  set P2 := planarSupportCurve γ.support (3 * Real.pi / 4)
  have hcos_1 : Real.cos (-(Real.pi / 4)) = √2 / 2 := by rw [Real.cos_neg, Real.cos_pi_div_four]
  have hsin_1 : Real.sin (-(Real.pi / 4)) = -(√2 / 2) := by rw [Real.sin_neg, Real.sin_pi_div_four]
  have hcos_2 : Real.cos (3 * Real.pi / 4) = -(√2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin_2 : Real.sin (3 * Real.pi / 4) = √2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hsupp_1 : γ.support (-(Real.pi / 4)) = Real.sqrt (5 / 2) := by
    rw [hsupp, hcos_1, hsin_1]; congr 1
    have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); ring_nf; linarith only [hs]
  have hsupp_2 : γ.support (3 * Real.pi / 4) = Real.sqrt (5 / 2) := by
    rw [hsupp, hcos_2, hsin_2]; congr 1
    have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); ring_nf; linarith only [hs]
  have hdist_lim : dist P1 P2 = Real.sqrt (68 / 5) := by
    have hsq : dist P1 P2 ^ 2 = 68 / 5 := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      rw [(hcurve_coord _).1, (hcurve_coord _).2, (hcurve_coord _).1, (hcurve_coord _).2,
        hcos_1, hsin_1, hcos_2, hsin_2, hsupp_1, hsupp_2]
      have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs5 : Real.sqrt (5 / 2) ^ 2 = 5 / 2 := Real.sq_sqrt (by norm_num)
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5 / 2)).ne']
      ring_nf; linarith only [hs2, hs5]
    nlinarith only [hsq, dist_nonneg (x := P1) (y := P2), Real.sqrt_nonneg (68 / 5),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 68 / 5)]
  set C3 := γ.maxRadiusOfCurvature; have hC3 := γ.maxRadiusOfCurvature_pos
  set r := max (2 * γ.diam + 10) (max (100 * |C₂| + 1) (80 * C3 * γ.diam + 1))
  have hr1 : 2 * γ.diam + 10 ≤ r := le_max_left _ _
  have hr2 : 100 * |C₂| + 1 ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
  have hr3 : 80 * C3 * γ.diam + 1 ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
  have hr_gt_D : γ.diam < r := by linarith only [hD, hr1]
  have hr_pos : 0 < r := lt_trans hD hr_gt_D
  have hr_gt_2D : 2 * γ.diam < r := by linarith only [hr1]
  obtain ⟨θ1, θ2, hθ1_curve, hθ2_curve, hd_θ1, hd_θ2⟩ :=
    γ.exists_tangency_angles_near_perp hr_gt_2D (Real.pi / 4)
  set X := r • planarUnitVec (Real.pi / 4)
  have hdistA : dist (γ.negTangentPt X) P1 ≤ 1 / 40 := by
    rw [← hθ1_curve]
    dsimp only [P1]
    calc dist (planarSupportCurve γ.support θ1) (planarSupportCurve γ.support (-(Real.pi / 4)))
        ≤ C3 * |θ1 - -(Real.pi / 4)| :=
          γ.dist_planarSupportCurve_le_maxRadiusOfCurvature θ1 (-(Real.pi / 4))
      _ ≤ C3 * (2 * γ.diam / r) := by
          rw [show Real.pi / 4 - Real.pi / 2 = -(Real.pi / 4) by ring] at hd_θ1
          exact mul_le_mul_of_nonneg_left hd_θ1 hC3.le
      _ ≤ 1 / 40 := by
          rw [show C3 * (2 * γ.diam / r) = (2 * C3 * γ.diam) / r by ring,
            div_le_div_iff₀ hr_pos (by norm_num)]; linarith only [hr3]
  have hdistB : dist (γ.posTangentPt X) P2 ≤ 1 / 40 := by
    rw [← hθ2_curve]
    dsimp only [P2]
    calc dist (planarSupportCurve γ.support θ2) (planarSupportCurve γ.support (3 * Real.pi / 4))
        ≤ C3 * |θ2 - 3 * Real.pi / 4| :=
          γ.dist_planarSupportCurve_le_maxRadiusOfCurvature θ2 (3 * Real.pi / 4)
      _ ≤ C3 * (2 * γ.diam / r) := by
          rw [show Real.pi / 4 + Real.pi / 2 = 3 * Real.pi / 4 by ring] at hd_θ2
          exact mul_le_mul_of_nonneg_left hd_θ2 hC3.le
      _ ≤ 1 / 40 := by
          rw [show C3 * (2 * γ.diam / r) = (2 * C3 * γ.diam) / r by ring,
            div_le_div_iff₀ hr_pos (by norm_num)]; linarith only [hr3]
  have hdistAB_ge : Real.sqrt (68 / 5) - 1 / 20 ≤ dist (γ.negTangentPt X) (γ.posTangentPt X) := by
    have htri : dist P1 P2 ≤ dist P1 (γ.negTangentPt X) +
        dist (γ.negTangentPt X) (γ.posTangentPt X) + dist (γ.posTangentPt X) P2 :=
      (dist_triangle_left _ _ _).trans (by
        rw [dist_comm P1 (γ.negTangentPt X)]
        linarith only [dist_triangle (γ.negTangentPt X) (γ.posTangentPt X) P2])
    rw [dist_comm P1 (γ.negTangentPt X)] at htri; linarith only [htri, hdist_lim, hdistA, hdistB]
  have hsqrt_gap : 1 / 2 + 1 / 100 ≤ Real.sqrt (68 / 5) - Real.sqrt 10 := by
    have hlo : (3687 / 1000 : ℝ) ≤ Real.sqrt (68 / 5) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hhi : Real.sqrt 10 ≤ (3163 / 1000 : ℝ) := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hC2_lt : C₂ / r < 1 / 100 := by
    calc C₂ / r ≤ |C₂| / r := div_le_div_of_nonneg_right (le_abs_self C₂) hr_pos.le
      _ < 1 / 100 := by
          rw [div_lt_div_iff₀ hr_pos (by norm_num)]; linarith only [hr2, abs_nonneg C₂]
  have hmeas := hC₂ hr_gt_D
  change |γ.stripWidth (Real.pi / 4) - dist (γ.negTangentPt X) (γ.posTangentPt X)| ≤ C₂ / r at hmeas
  rw [hw] at hmeas
  linarith only [(abs_le.mp hmeas).1, hdistAB_ge, hsqrt_gap, hC2_lt]

/-- Counterexample to the unprojected chord-length version of Lemma `lm:width` (`Fourth_v3.tex`
lines 521–526): on `SupportOval.ellipse 2 1` along direction $\alpha = \pi / 4$, the discrepancy
$|w_\gamma(\pi/4) - \mathrm{dist}(x(X), x'(X))|$ remains bounded below by $1 / 2$ for all
sufficiently large $r = \|X\|$, so no $C_2 / r$ upper bound can hold. -/
theorem not_exists_const_stripWidth_sub_dist_tangentPt_le :
    ¬ ∃ C₂ : ℝ, ∀ {r : ℝ}, (ellipse 2 1 (by norm_num) (by norm_num)).diam < r →
      |(ellipse 2 1 (by norm_num) (by norm_num)).stripWidth (Real.pi / 4) -
        dist ((ellipse 2 1 (by norm_num) (by norm_num)).negTangentPt
            (r • planarUnitVec (Real.pi / 4)))
          ((ellipse 2 1 (by norm_num) (by norm_num)).posTangentPt
            (r • planarUnitVec (Real.pi / 4)))| ≤ C₂ / r :=
  not_exists_const_stripWidth_sub_dist_tangentPt_le_aux
    (ellipse 2 1 (by norm_num) (by norm_num))
    (fun θ ↦ ellipse_support 2 1 (by norm_num) (by norm_num) θ)
    ellipse_two_one_stripWidth_pi_div_four

/-! ### Obtuse Tangent Angle Curvature Estimate (Lemma `lm:ang2`) -/

private lemma dist_tangentPt_le_of_obtuse {X : EuclideanSpace ℝ (Fin 2)}
    (hX : X ∉ planarSupportBody γ.support γ.isPlanarSupportFun)
    (hang : Real.pi / 2 < γ.tangentAngle X) :
    dist (γ.negTangentPt X) X ≤ γ.maxRadiusOfCurvature * (Real.pi - γ.tangentAngle X) ∧
    dist (γ.posTangentPt X) X ≤ γ.maxRadiusOfCurvature * (Real.pi - γ.tangentAngle X) := by
  set A := γ.negTangentPt X; set B := γ.posTangentPt X; set φ := γ.tangentAngle X
  obtain ⟨_, hφpi⟩ := γ.tangentAngle_mem_Ioo hX
  have hcos_neg := Real.cos_neg_of_pi_div_two_lt_of_lt hang (by linarith [hφpi, Real.pi_pos])
  have hdA : 0 < dist A X := by rw [dist_comm]; exact (γ.sub_negTangentPt_eq hX).2
  have hdB : 0 < dist B X := by rw [dist_comm]; exact (γ.posTangentPt_sub_eq hX).2
  have hinner_neg : inner ℝ (A - X) (B - X) < 0 := by
    have hcos := InnerProductGeometry.cos_angle (A - X) (B - X)
    rw [← γ.tangentAngle_eq_angle hX, ← dist_eq_norm, ← dist_eq_norm] at hcos
    have heq : inner ℝ (A - X) (B - X) = dist A X * dist B X * Real.cos φ := by
      rw [hcos, mul_div_cancel₀ _ (mul_pos hdA hdB).ne']
    rw [heq]; exact mul_neg_of_pos_of_neg (mul_pos hdA hdB) hcos_neg
  have hsq : dist A B ^ 2 = dist A X ^ 2 + dist B X ^ 2 - 2 * inner ℝ (A - X) (B - X) := by
    rw [dist_eq_norm, show A - B = (A - X) - (B - X) by abel, norm_sub_sq_real,
      ← dist_eq_norm, ← dist_eq_norm]; ring
  have hA_le : dist A X ≤ dist A B := by
    nlinarith only [hsq, hinner_neg, dist_nonneg (x := A) (y := X),
      dist_nonneg (x := A) (y := B), sq_nonneg (dist B X)]
  have hB_le : dist B X ≤ dist A B := by
    nlinarith only [hsq, hinner_neg, dist_nonneg (x := B) (y := X),
      dist_nonneg (x := A) (y := B), sq_nonneg (dist A X)]
  have hchord_le : dist A B ≤ γ.maxRadiusOfCurvature * (Real.pi - φ) := by
    dsimp only [A, B, φ]; rw [dist_comm, posTangentPt_def, negTangentPt_def, tangentAngle_def]
    have hmvt := γ.dist_planarSupportCurve_le_maxRadiusOfCurvature
      (γ.posTangentAngle X) (γ.negTangentAngle X)
    rw [abs_of_pos (by linarith [(γ.posTangentAngle_spec hX).1.1])] at hmvt
    convert hmvt using 2; ring
  exact ⟨hA_le.trans hchord_le, hB_le.trans hchord_le⟩

/-- Lemma `lm:ang2`: if $\varphi(X) > \pi / 2$, then the tangent segments from $X$ to $\gamma$
satisfy $\mathrm{dist}(x(X), X) \le C_3 (\pi - \varphi(X))$ where $C_3 = \max \rho$. -/
theorem dist_negTangentPt_le_maxRadiusOfCurvature_mul_pi_sub_angle {X : EuclideanSpace ℝ (Fin 2)}
    (hX : X ∉ planarSupportBody γ.support γ.isPlanarSupportFun)
    (hang : Real.pi / 2 < γ.tangentAngle X) :
    dist (γ.negTangentPt X) X ≤ γ.maxRadiusOfCurvature * (Real.pi - γ.tangentAngle X) :=
  (γ.dist_tangentPt_le_of_obtuse hX hang).1

/-- Symmetric endpoint bound of Lemma `lm:ang2`:
$\mathrm{dist}(x'(X), X) \le C_3 (\pi - \varphi(X))$ whenever $\varphi(X) > \pi / 2$. -/
theorem dist_posTangentPt_le_maxRadiusOfCurvature_mul_pi_sub_angle {X : EuclideanSpace ℝ (Fin 2)}
    (hX : X ∉ planarSupportBody γ.support γ.isPlanarSupportFun)
    (hang : Real.pi / 2 < γ.tangentAngle X) :
    dist (γ.posTangentPt X) X ≤ γ.maxRadiusOfCurvature * (Real.pi - γ.tangentAngle X) :=
  (γ.dist_tangentPt_le_of_obtuse hX hang).2

end SupportOval

end Papers.arxiv_2510_08370
