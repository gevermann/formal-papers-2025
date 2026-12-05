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

public import Papers.arxiv_2510_08370.FocalApproximation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polar Coordinates at Infinity and Lazutkin Normal Form (`lm:app1`, `lm:change`)

This module formalizes Section 4.2 (*Invariant curves at infinity*, `Fourth_v3.tex` lines
967–1040) of Albers, Edwards-Costa, and Tabachnikov (`arXiv:2510.08370`):

- `SupportOval.outerLengthBilliard_polar_invRadius_asymptotics` (Lemma `lm:app1`): in polar
  coordinates $(\alpha, \rho)$ with $\rho = 1/r$, the single outer length billiard map $F$ satisfies
  $\alpha' = \alpha + \pi + f(\alpha) \rho + O(\rho^2)$ with $f(\alpha) = -2 p(\alpha + \pi/2) < 0$
  and $\rho' = \rho + O(\rho^2)$.
- `not_exists_periodic_normalForm_of_nonzero_integral` and
  `not_exists_cylinder_normalForm_of_nonzero_integral`: ODE and direct cylinder-map disproofs of
  the unamended Lemma `lm:change` on $S^1 \times \mathbb{R}_+$ when
  $\int_0^{2\pi} g(u)/f(u)\,du \neq 0$.
- `exists_cylinder_lazutkin_normalForm`: sharp repaired Lemma `lm:change` under the exactness
  condition $\int_0^{2\pi} g(u)/f(u)\,du = 0$, constructing a $2\pi$-periodic change of
  coordinates $x = a(u) + c v$, $y = b(u) v + c v^2$ with $b(u) > 0$ and
  $a(u + 2\pi) - a(u) = a(2\pi) - a(0) = \pm 2\pi$
  conjugating $(u, v) \mapsto (u + f(u) v + O(v^2), v + g(u) v^2 + O(v^3))$ to
  $x' = x + y + O(y^2)$, $y' = y + O(y^3)$.

## Main declarations

- `SupportOval.outerLengthBilliard_polar_invRadius_asymptotics`: Lemma `lm:app1`.
- `not_exists_periodic_normalForm_of_nonzero_integral`: ODE obstruction to unamended
  Lemma `lm:change`.
- `not_exists_cylinder_normalForm_of_nonzero_integral`: cylinder-map counterexample to
  unamended Lemma `lm:change`.
- `exists_cylinder_lazutkin_normalForm`: exactness-repaired Lemma `lm:change`.

## Source correspondence

- `Fourth_v3.tex` (`arXiv:2510.08370`, Section 4.2 lines
  967–1040, Lemmas `lm:app1`, `lm:change`, and equation `eq:Laz`).

## Formalization Notes

- Lemma `lm:change` (`Fourth_v3.tex` lines 1006–1019) asserts a smooth $2\pi$-periodic normal-form
  coordinate change without requiring $\int_0^{2\pi} (g(u)/f(u))\,du = 0$, which fails for
  $(u, v) \mapsto (u + v, v + v^2)$ (`not_exists_cylinder_normalForm_of_nonzero_integral`) and is
  repaired under $\int_0^{2\pi} (g(u)/f(u))\,du = 0$ (`exists_cylinder_lazutkin_normalForm`).
-/

noncomputable section

public section

open Filter MeasureTheory Set Topology ConvexBody

namespace Papers.arxiv_2510_08370

namespace SupportOval

variable (γ : SupportOval)

/-! ### Polar Coordinates at Infinity (`lm:app1`) -/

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

private lemma mem_body_norm_le_diam {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ planarSupportBody γ.support γ.isPlanarSupportFun) : ‖x‖ ≤ γ.diam := by
  have h0 := interior_subset (zero_mem_interior_planarSupportBody γ.support γ.isPlanarSupportFun)
  rw [γ.diam_def]
  simpa [dist_zero_right] using Metric.dist_le_diam_of_mem
    (planarSupportBody γ.support γ.isPlanarSupportFun).isCompact.isBounded hx h0

private lemma support_le_diam (θ : ℝ) : γ.support θ ≤ γ.diam := by
  have hn := γ.mem_body_norm_le_diam
    (planarSupportCurve_mem_planarSupportBody γ.isPlanarSupportFun θ)
  have hsq := norm_sq_planarSupportCurve γ.support θ
  have hsq2 : ‖planarSupportCurve γ.support θ‖ ^ 2 ≤ γ.diam ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [sq_nonneg (deriv γ.support θ), γ.support_pos θ, γ.diam_pos]

private lemma abs_deriv_support_le_diam (θ : ℝ) : |deriv γ.support θ| ≤ γ.diam := by
  have hn := γ.mem_body_norm_le_diam
    (planarSupportCurve_mem_planarSupportBody γ.isPlanarSupportFun θ)
  have hsq := norm_sq_planarSupportCurve γ.support θ
  have hsq2 : ‖planarSupportCurve γ.support θ‖ ^ 2 ≤ γ.diam ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [sq_abs (deriv γ.support θ), abs_nonneg (deriv γ.support θ), γ.diam_pos]

private lemma exists_shift_mem_Icc_two_pi (a θ : ℝ) :
    ∃ k : ℤ, θ - k * (2 * Real.pi) ∈ Icc a (a + 2 * Real.pi) := by
  have hpi := Real.two_pi_pos
  refine ⟨⌊(θ - a) / (2 * Real.pi)⌋, ?_, ?_⟩
  · have h1 := Int.floor_le ((θ - a) / (2 * Real.pi)); rw [le_div_iff₀ hpi] at h1; linarith
  · have h2 := Int.lt_floor_add_one ((θ - a) / (2 * Real.pi)); rw [div_lt_iff₀ hpi] at h2; linarith

private lemma dist_planarSupportCurve_le_maxRadiusOfCurvature (θ η : ℝ) :
    dist (planarSupportCurve γ.support θ) (planarSupportCurve γ.support η) ≤
      γ.maxRadiusOfCurvature * |θ - η| := by
  rw [dist_eq_norm]
  have hd : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt (planarSupportCurve γ.support)
      (γ.radiusOfCurvature t • planarTangentVec t) univ t :=
    fun t _ ↦ (γ.hasDerivAt_planarSupportCurve t).hasDerivWithinAt
  have hb : ∀ t ∈ (univ : Set ℝ),
      ‖γ.radiusOfCurvature t • planarTangentVec t‖ ≤ γ.maxRadiusOfCurvature := fun t _ ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (γ.radiusOfCurvature_pos t),
      norm_planarTangentVec, mul_one]
    exact γ.radiusOfCurvature_le_max t
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb convex_univ (mem_univ η) (mem_univ θ)

/-- Selects a representative $\theta_2$ of `γ.posTangentAngle (r • planarUnitVec α)` within
$2 D / r$ of $\alpha + \pi / 2$ when $r > 2 D$. -/
private lemma exists_pos_tangency_angle_near_perp {r : ℝ} (hr : 2 * γ.diam < r) (α : ℝ) :
    ∃ θ₂ : ℝ,
      planarSupportCurve γ.support θ₂ = γ.posTangentPt (r • planarUnitVec α) ∧
      |θ₂ - (α + Real.pi / 2)| ≤ 2 * γ.diam / r := by
  have hD := γ.diam_pos
  have hr_pos : 0 < r := by linarith
  set X := r • planarUnitVec α
  have hX_norm : ‖X‖ = r := by
    dsimp only [X]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, norm_planarUnitVec, mul_one]
  have hX_out := γ.not_mem_body_of_diam_lt_norm (by rw [hX_norm]; linarith)
  have hsupp := (γ.posTangentAngle_spec hX_out).2.1
  have hcos : r * Real.cos (γ.posTangentAngle X - α) = γ.support (γ.posTangentAngle X) := by
    have h1 : inner ℝ X (planarUnitVec (γ.posTangentAngle X)) =
        r * Real.cos (γ.posTangentAngle X - α) := by
      dsimp only [X]
      rw [real_inner_smul_left, inner_planarUnitVec_planarUnitVec,
        show α - γ.posTangentAngle X = -(γ.posTangentAngle X - α) by ring, Real.cos_neg]
    linarith
  have hcpos : 0 < Real.cos (γ.posTangentAngle X - α) := by
    nlinarith [γ.support_pos (γ.posTangentAngle X)]
  obtain ⟨k2, hk2⟩ := exists_shift_mem_Icc_two_pi (-Real.pi) (γ.posTangentAngle X - α)
  have hk2_pi : |(γ.posTangentAngle X - α) - k2 * (2 * Real.pi)| ≤ Real.pi :=
    abs_le.mpr ⟨hk2.1, by linarith [hk2.2]⟩
  have hcos2 : |Real.cos (γ.posTangentAngle X - α)| ≤ γ.diam / r := by
    rw [abs_of_pos hcpos, le_div_iff₀ hr_pos]
    linarith [γ.support_le_diam (γ.posTangentAngle X)]
  set θ2 := γ.posTangentAngle X - k2 * (2 * Real.pi)
  have hθ2_curve : planarSupportCurve γ.support θ2 = γ.posTangentPt X := by
    rw [posTangentPt_def, show θ2 = γ.posTangentAngle X + ↑(-k2) * (2 * Real.pi) by
      dsimp only [θ2]; push_cast; ring]
    exact γ.periodic_planarSupportCurve.int_mul (-k2) (γ.posTangentAngle X)
  have hθ2_α : θ2 - α = (γ.posTangentAngle X - α) - k2 * (2 * Real.pi) := by
    dsimp only [θ2]; ring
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
  refine ⟨θ2, hθ2_curve, ?_⟩
  have h1 := abs_le_two_mul_abs_sin (abs_le.mp hθ2_close).1 (abs_le.mp hθ2_close).2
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

/-- Bounds $|\langle x'(x), e'(\alpha) \rangle - p(\alpha + \pi/2)| \le 2 C_3 D / r$ for
$x = r e(\alpha)$ with $r > 2 D$. -/
private lemma abs_inner_posTangentPt_sub_support_le {r : ℝ} (hr : 2 * γ.diam < r) (α : ℝ) :
    |inner ℝ (γ.posTangentPt (r • planarUnitVec α)) (planarTangentVec α) -
      γ.support (α + Real.pi / 2)| ≤ 2 * γ.maxRadiusOfCurvature * γ.diam / r := by
  have hD := γ.diam_pos
  have hr_pos : 0 < r := by linarith
  obtain ⟨θ₂, hθ₂_curve, hd_θ₂⟩ := γ.exists_pos_tangency_angle_near_perp hr α
  set q := γ.posTangentPt (r • planarUnitVec α)
  set qp := planarSupportCurve γ.support (α + Real.pi / 2)
  have hqp_in : inner ℝ qp (planarTangentVec α) = γ.support (α + Real.pi / 2) := by
    rw [← planarUnitVec_add_pi_div_two]
    exact inner_planarSupportCurve_planarUnitVec γ.support (α + Real.pi / 2)
  have hdiff_in : inner ℝ q (planarTangentVec α) - γ.support (α + Real.pi / 2) =
      inner ℝ (q - qp) (planarTangentVec α) := by
    rw [inner_sub_left, hqp_in]
  have hnorm_diff : ‖q - qp‖ ≤ 2 * γ.maxRadiusOfCurvature * γ.diam / r := by
    rw [← dist_eq_norm, ← hθ₂_curve]
    dsimp only [qp]
    calc dist (planarSupportCurve γ.support θ₂) (planarSupportCurve γ.support (α + Real.pi / 2))
        ≤ γ.maxRadiusOfCurvature * |θ₂ - (α + Real.pi / 2)| :=
          γ.dist_planarSupportCurve_le_maxRadiusOfCurvature θ₂ (α + Real.pi / 2)
      _ ≤ γ.maxRadiusOfCurvature * (2 * γ.diam / r) :=
          mul_le_mul_of_nonneg_left hd_θ₂ γ.maxRadiusOfCurvature_pos.le
      _ = 2 * γ.maxRadiusOfCurvature * γ.diam / r := by ring
  rw [hdiff_in]
  calc |inner ℝ (q - qp) (planarTangentVec α)|
      ≤ ‖q - qp‖ * ‖planarTangentVec α‖ := abs_real_inner_le_norm _ _
    _ = ‖q - qp‖ := by rw [norm_planarTangentVec, mul_one]
    _ ≤ 2 * γ.maxRadiusOfCurvature * γ.diam / r := hnorm_diff

/-- Second-order remainder bound $|z - \arctan z| \le z^2$ for all $z \in \mathbb{R}$. -/
private lemma abs_sub_arctan_le_sq (z : ℝ) : |z - Real.arctan z| ≤ z ^ 2 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → Real.arctan x ≤ x ∧ x - x ^ 2 ≤ Real.arctan x := by
    intro x hx0
    have hpow_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := fun t ↦ by
      convert (hasDerivAt_id t).mul (hasDerivAt_id t) using 1
      · ext s; simp [sq]
      · simp [two_mul]
    constructor
    · have hmono1 : MonotoneOn (fun s ↦ s - Real.arctan s) (Icc 0 x) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
          (continuous_id.sub Real.continuous_arctan).continuousOn
          (fun t ht ↦ ((hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)).hasDerivWithinAt)
          (fun t ht ↦ ?_)
        rw [interior_Icc] at ht
        have hden : 0 < 1 + t ^ 2 := by positivity
        rw [sub_nonneg, div_le_one hden]
        have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
        linarith
      have hval := hmono1 (left_mem_Icc.mpr hx0) (right_mem_Icc.mpr hx0) hx0
      simp only [Real.arctan_zero, sub_self] at hval
      linarith
    · have hmono2 : MonotoneOn (fun s ↦ Real.arctan s - (s - s ^ 2)) (Icc 0 x) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
          (Real.continuous_arctan.sub (continuous_id.sub (continuous_pow 2))).continuousOn
          (fun t ht ↦ ((Real.hasDerivAt_arctan t).sub
            ((hasDerivAt_id t).sub (hpow_d t))).hasDerivWithinAt)
          (fun t ht ↦ ?_)
        rw [interior_Icc] at ht
        have ht0 : 0 ≤ t := ht.1.le
        have hden : 0 < 1 + t ^ 2 := by positivity
        rw [sub_nonneg, le_div_iff₀ hden]
        have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
        nlinarith only [ht0, ht2]
      have hval := hmono2 (left_mem_Icc.mpr hx0) (right_mem_Icc.mpr hx0) hx0
      simp only [Real.arctan_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at hval
      linarith
  rcases le_total 0 z with hz0 | hz0
  · obtain ⟨h1, h2⟩ := hnonneg z hz0
    rw [abs_le]
    have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
    exact ⟨by linarith, by linarith⟩
  · set w := -z
    obtain ⟨h1, h2⟩ := hnonneg w (neg_nonneg.mpr hz0)
    have hw_eq : z = -w := (neg_neg z).symm
    rw [hw_eq, Real.arctan_neg, neg_sq, abs_le]
    have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
    exact ⟨by linarith, by linarith⟩

/-- Lemma `lm:app1` (`Fourth_v3.tex` lines 973–1002): in coordinates $(\alpha, \rho)$ at infinity
with $\rho = 1/r$ and $x = r e(\alpha)$ ($r > 7 D$), $y = F(x) = r' e(\alpha')$ satisfies
$\rho' = \rho + O(\rho^2)$ and $\alpha' = \alpha + \pi + f(\alpha)\rho + O(\rho^2)$ where
$f(\alpha) = -2 p(\alpha + \pi/2) < 0$. -/
theorem outerLengthBilliard_polar_invRadius_asymptotics :
    ∃ C_α > 0, ∀ {r : ℝ}, 7 * γ.diam < r → ∀ α : ℝ,
      let x := r • planarUnitVec α
      let y := γ.outerLengthBilliard x
      let r' := ‖y‖
      let ρ := r⁻¹
      let ρ' := r'⁻¹
      ∃ α' : ℝ,
        0 < r' ∧
        y = r' • planarUnitVec α' ∧
        |ρ' - ρ| ≤ 7 * γ.diam * ρ ^ 2 ∧
        |α' - (α + Real.pi) - (-2 * γ.support (α + Real.pi / 2)) * ρ| ≤ C_α * ρ ^ 2 := by
  have hD := γ.diam_pos
  have hC₃ := γ.maxRadiusOfCurvature_pos
  set C_α := 64 * γ.maxRadiusOfCurvature ^ 2 + 144 * γ.maxRadiusOfCurvature * γ.diam +
    64 * γ.diam ^ 2 + 4
  refine ⟨C_α, by positivity, fun {r} hr α ↦ ?_⟩
  intro x y r' ρ ρ'
  have hr_pos : 0 < r := by linarith
  have h2D_lt_r : 2 * γ.diam < r := by linarith
  have hx_norm : ‖x‖ = r := by
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, norm_planarUnitVec, mul_one]
  have hx_out : x ∉ planarSupportBody γ.support γ.isPlanarSupportFun :=
    γ.not_mem_body_of_diam_lt_norm (by linarith)
  set q := γ.posTangentPt x
  set θ₂ := γ.posTangentAngle x
  obtain ⟨t₂, ht₂_pos, hy_eq, _, _, _, _, _⟩ := γ.outerLengthBilliard_ray_param hx_out
  set t₁ := dist x q
  have hx_eq : x = q - t₁ • planarTangentVec θ₂ := by
    have hsub := (γ.posTangentPt_sub_eq hx_out).1
    dsimp only [t₁, q, θ₂]
    calc x = γ.posTangentPt x - (γ.posTangentPt x - x) := by abel
      _ = γ.posTangentPt x - dist x (γ.posTangentPt x) •
            planarTangentVec (γ.posTangentAngle x) := by rw [hsub]
  have hy_vec : y = -x + (2 : ℝ) • q + (t₂ - t₁) • planarTangentVec θ₂ := by
    calc y = q + t₂ • planarTangentVec θ₂ := hy_eq
      _ = -(q - t₁ • planarTangentVec θ₂) + (2 : ℝ) • q +
            (t₂ - t₁) • planarTangentVec θ₂ := by module
      _ = -x + (2 : ℝ) • q + (t₂ - t₁) • planarTangentVec θ₂ := by rw [← hx_eq]
  have ht_diff : |t₂ - t₁| ≤ (3 / 2 : ℝ) * γ.diam := by
    have h1 := γ.abs_dist_posTangentPt_sub_dist_billiard_le hx_out
    have hyq : dist (γ.outerLengthBilliard x) (γ.posTangentPt x) = t₂ := by
      rw [hy_eq, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht₂_pos,
        norm_planarTangentVec, mul_one]
    rw [hyq] at h1
    change |t₁ - t₂| ≤ (3 / 2 : ℝ) * γ.diam at h1
    rwa [abs_sub_comm] at h1
  have hq_norm : ‖q‖ ≤ γ.diam := by
    dsimp only [q]
    rw [posTangentPt_def]
    exact γ.mem_body_norm_le_diam (planarSupportCurve_mem_planarSupportBody γ.isPlanarSupportFun _)
  -- Step 1: Radial estimate |r - r'| ≤ (7/2) D and |ρ' - ρ| ≤ 7 D ρ²
  have hyx_norm : ‖y + x‖ ≤ (7 / 2 : ℝ) * γ.diam := by
    have hsum : y + x = (2 : ℝ) • q + (t₂ - t₁) • planarTangentVec θ₂ := by
      rw [hy_vec]; module
    rw [hsum]
    calc ‖(2 : ℝ) • q + (t₂ - t₁) • planarTangentVec θ₂‖
        ≤ ‖(2 : ℝ) • q‖ + ‖(t₂ - t₁) • planarTangentVec θ₂‖ := norm_add_le _ _
      _ = 2 * ‖q‖ + |t₂ - t₁| := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), norm_planarTangentVec, mul_one]
      _ ≤ 2 * γ.diam + (3 / 2 : ℝ) * γ.diam := by linarith
      _ = (7 / 2 : ℝ) * γ.diam := by ring
  have hr_diff : |r - r'| ≤ (7 / 2 : ℝ) * γ.diam := by
    rw [abs_le]
    have h1 : ‖x‖ - ‖y‖ ≤ ‖y + x‖ := by
      calc ‖x‖ - ‖y‖ = ‖x‖ - ‖-y‖ := by rw [norm_neg]
        _ ≤ ‖x - (-y)‖ := norm_sub_norm_le x (-y)
        _ = ‖y + x‖ := by congr 1; abel
    have h2 : ‖y‖ - ‖x‖ ≤ ‖y + x‖ := by
      calc ‖y‖ - ‖x‖ = ‖y‖ - ‖-x‖ := by rw [norm_neg]
        _ ≤ ‖y - (-x)‖ := norm_sub_norm_le y (-x)
        _ = ‖y + x‖ := by congr 1; abel
    rw [hx_norm] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hr'_lo : r / 2 < r' := by linarith [(abs_le.mp hr_diff).2]
  have hr'_pos : 0 < r' := by linarith
  have hρ_diff : |ρ' - ρ| ≤ 7 * γ.diam * ρ ^ 2 := by
    dsimp only [ρ', ρ]
    rw [show r'⁻¹ - r⁻¹ = (r - r') / (r * r') by field_simp [hr_pos.ne', hr'_pos.ne'],
      abs_div, abs_of_pos (mul_pos hr_pos hr'_pos)]
    calc |r - r'| / (r * r')
        ≤ ((7 / 2 : ℝ) * γ.diam) / (r * (r / 2)) :=
          div_le_div₀ (by positivity) hr_diff (by positivity)
            (mul_le_mul_of_nonneg_left hr'_lo.le hr_pos.le)
      _ = 7 * γ.diam * (r⁻¹) ^ 2 := by field_simp [hr_pos.ne']
  -- Step 2: Tangential and radial components of y in (planarUnitVec α, planarTangentVec α)
  set u_rad := -inner ℝ y (planarUnitVec α)
  set v_tan := inner ℝ y (planarTangentVec α)
  have hu_rad_diff : |u_rad - r| ≤ (7 / 2 : ℝ) * γ.diam := by
    have hid : u_rad - r = -inner ℝ (y + x) (planarUnitVec α) := by
      dsimp only [u_rad, x]
      rw [inner_add_left, real_inner_smul_left, inner_planarUnitVec_planarUnitVec,
        sub_self, Real.cos_zero, mul_one]
      ring
    rw [hid, abs_neg]
    calc |inner ℝ (y + x) (planarUnitVec α)|
        ≤ ‖y + x‖ * ‖planarUnitVec α‖ := abs_real_inner_le_norm _ _
      _ = ‖y + x‖ := by rw [norm_planarUnitVec, mul_one]
      _ ≤ (7 / 2 : ℝ) * γ.diam := hyx_norm
  have hu_rad_lo : r / 2 < u_rad := by linarith [(abs_le.mp hu_rad_diff).1]
  have hu_rad_pos : 0 < u_rad := by linarith
  have hcos_θ₂ : |Real.cos (θ₂ - α)| ≤ γ.diam / r := by
    have h1 : r * Real.cos (θ₂ - α) = γ.support θ₂ := by
      have h2 : inner ℝ x (planarUnitVec θ₂) = r * Real.cos (θ₂ - α) := by
        dsimp only [x]
        rw [real_inner_smul_left, inner_planarUnitVec_planarUnitVec,
          show α - θ₂ = -(θ₂ - α) by ring, Real.cos_neg]
      linarith [(γ.posTangentAngle_spec hx_out).2.1]
    have hcos_eq : Real.cos (θ₂ - α) = γ.support θ₂ / r := by
      rw [eq_div_iff hr_pos.ne']; linarith
    rw [hcos_eq, abs_div, abs_of_pos (γ.support_pos θ₂), abs_of_pos hr_pos]
    exact div_le_div_of_nonneg_right (γ.support_le_diam θ₂) hr_pos.le
  set p_perp := γ.support (α + Real.pi / 2)
  have hp_perp_pos : 0 < p_perp := γ.support_pos (α + Real.pi / 2)
  have hp_perp_le : p_perp ≤ γ.diam := γ.support_le_diam (α + Real.pi / 2)
  have hv_tan_diff : |v_tan - 2 * p_perp| ≤
      (4 * γ.maxRadiusOfCurvature * γ.diam + (3 / 2 : ℝ) * γ.diam ^ 2) / r := by
    have hv_id : v_tan = 2 * inner ℝ q (planarTangentVec α) +
        (t₂ - t₁) * Real.cos (θ₂ - α) := by
      dsimp only [v_tan]
      rw [hy_vec, inner_add_left, inner_add_left, inner_neg_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, inner_planarTangentVec_planarTangentVec,
        inner_planarUnitVec_planarTangentVec]
      ring
    have hsplit : v_tan - 2 * p_perp =
        2 * (inner ℝ q (planarTangentVec α) - p_perp) + (t₂ - t₁) * Real.cos (θ₂ - α) := by
      rw [hv_id]; ring
    rw [hsplit]
    have h1 := γ.abs_inner_posTangentPt_sub_support_le h2D_lt_r α
    have h2 : |(t₂ - t₁) * Real.cos (θ₂ - α)| ≤ (3 / 2 : ℝ) * γ.diam ^ 2 / r := by
      rw [abs_mul]
      calc |t₂ - t₁| * |Real.cos (θ₂ - α)|
          ≤ ((3 / 2 : ℝ) * γ.diam) * (γ.diam / r) :=
            mul_le_mul ht_diff hcos_θ₂ (abs_nonneg _) (by positivity)
        _ = (3 / 2 : ℝ) * γ.diam ^ 2 / r := by ring
    calc |2 * (inner ℝ q (planarTangentVec α) - p_perp) + (t₂ - t₁) * Real.cos (θ₂ - α)|
        ≤ |2 * (inner ℝ q (planarTangentVec α) - p_perp)| +
            |(t₂ - t₁) * Real.cos (θ₂ - α)| := abs_add_le _ _
      _ = 2 * |inner ℝ q (planarTangentVec α) - p_perp| +
            |(t₂ - t₁) * Real.cos (θ₂ - α)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * (2 * γ.maxRadiusOfCurvature * γ.diam / r) + (3 / 2 : ℝ) * γ.diam ^ 2 / r :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
      _ = (4 * γ.maxRadiusOfCurvature * γ.diam + (3 / 2 : ℝ) * γ.diam ^ 2) / r := by ring
  -- Step 3: Polar angle α' = α + π - arctan(v_tan / u_rad) and O(ρ²) expansion
  set δ := -Real.arctan (v_tan / u_rad)
  refine ⟨α + Real.pi + δ, hr'_pos, ?_, hρ_diff, ?_⟩
  · -- Exact representation y = r' • planarUnitVec (α + π + δ)
    have hdecomp : y = (-u_rad) • planarUnitVec α + v_tan • planarTangentVec α := by
      ext i; fin_cases i
      · change y 0 = (-u_rad) * (planarUnitVec α) 0 + v_tan * (planarTangentVec α) 0
        dsimp only [u_rad, v_tan]
        rw [PiLp.inner_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial, planarUnitVec_zero_coord,
          planarUnitVec_one_coord, planarTangentVec_zero_coord, planarTangentVec_one_coord]
        linear_combination -(y 0) * Real.cos_sq_add_sin_sq α
      · change y 1 = (-u_rad) * (planarUnitVec α) 1 + v_tan * (planarTangentVec α) 1
        dsimp only [u_rad, v_tan]
        rw [PiLp.inner_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial, planarUnitVec_zero_coord,
          planarUnitVec_one_coord, planarTangentVec_zero_coord, planarTangentVec_one_coord]
        linear_combination -(y 1) * Real.cos_sq_add_sin_sq α
    have hr'_sq : r' ^ 2 = u_rad ^ 2 + v_tan ^ 2 := by
      dsimp only [r']
      rw [← real_inner_self_eq_norm_sq, hdecomp, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        inner_planarUnitVec_planarUnitVec, inner_planarUnitVec_planarTangentVec,
        inner_planarTangentVec_planarUnitVec, inner_planarTangentVec_planarTangentVec,
        sub_self, Real.cos_zero, Real.sin_zero]
      ring
    have htan_eq : Real.tan (-δ) = v_tan / u_rad := by
      dsimp only [δ]; rw [neg_neg, Real.tan_arctan]
    have hcos_pos : 0 < Real.cos δ := by
      rw [← Real.cos_neg]; dsimp only [δ]; rw [neg_neg]; exact Real.cos_arctan_pos _
    have hcos_sq : Real.cos δ ^ 2 * r' ^ 2 = u_rad ^ 2 := by
      have htan_sin_cos : Real.tan (-δ) = -Real.sin δ / Real.cos δ := by
        rw [Real.tan_eq_sin_div_cos, Real.sin_neg, Real.cos_neg]
      have hvc : v_tan * Real.cos δ = -Real.sin δ * u_rad := by
        have h1 : -Real.sin δ / Real.cos δ = v_tan / u_rad := htan_sin_cos.symm.trans htan_eq
        rw [div_eq_div_iff hcos_pos.ne' hu_rad_pos.ne'] at h1
        linarith
      calc Real.cos δ ^ 2 * r' ^ 2
          = Real.cos δ ^ 2 * (u_rad ^ 2 + v_tan ^ 2) := by rw [hr'_sq]
        _ = (v_tan * Real.cos δ) ^ 2 + Real.cos δ ^ 2 * u_rad ^ 2 := by ring
        _ = (-Real.sin δ * u_rad) ^ 2 + Real.cos δ ^ 2 * u_rad ^ 2 := by rw [hvc]
        _ = (Real.sin δ ^ 2 + Real.cos δ ^ 2) * u_rad ^ 2 := by ring
        _ = u_rad ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]
    have hr'_cos : r' * Real.cos δ = u_rad := by
      have hprod : (r' * Real.cos δ - u_rad) * (r' * Real.cos δ + u_rad) = 0 := by
        linear_combination hcos_sq
      have hpos_sum : 0 < r' * Real.cos δ + u_rad := by
        nlinarith only [hr'_pos, hcos_pos, hu_rad_pos]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hpos_sum.ne')
    have hr'_sin : r' * Real.sin δ = -v_tan := by
      have hsin_neg : Real.sin (-δ) = Real.tan (-δ) * Real.cos (-δ) := by
        rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ (by rw [Real.cos_neg]; exact hcos_pos.ne')]
      rw [Real.sin_neg, Real.cos_neg, htan_eq] at hsin_neg
      have h1 : -Real.sin δ * u_rad = v_tan * Real.cos δ := by
        rw [hsin_neg]; field_simp [hu_rad_pos.ne']
      have h2 : (r' * Real.sin δ + v_tan) * u_rad = 0 := by
        calc (r' * Real.sin δ + v_tan) * u_rad
            = r' * (Real.sin δ * u_rad) + v_tan * u_rad := by ring
          _ = r' * (-v_tan * Real.cos δ) + v_tan * (r' * Real.cos δ) := by
              rw [show Real.sin δ * u_rad = -v_tan * Real.cos δ by linarith [h1], ← hr'_cos]
          _ = 0 := by ring
      exact eq_neg_of_add_eq_zero_left (mul_eq_zero.mp h2 |>.resolve_right hu_rad_pos.ne')
    rw [hdecomp]
    ext i; fin_cases i
    · change (-u_rad) * (planarUnitVec α) 0 + v_tan * (planarTangentVec α) 0 =
        r' * (planarUnitVec (α + Real.pi + δ)) 0
      rw [planarUnitVec_zero_coord, planarUnitVec_zero_coord, planarTangentVec_zero_coord]
      have hcos_shift : Real.cos (α + Real.pi + δ) =
          -(Real.cos δ * Real.cos α - Real.sin δ * Real.sin α) := by
        rw [show α + Real.pi + δ = (α + δ) + Real.pi by ring, Real.cos_add_pi, Real.cos_add]
        ring
      rw [hcos_shift]
      calc (-u_rad) * Real.cos α + v_tan * -Real.sin α
          = -(u_rad * Real.cos α + v_tan * Real.sin α) := by ring
        _ = -((r' * Real.cos δ) * Real.cos α + (-(r' * Real.sin δ)) * Real.sin α) := by
            rw [hr'_cos, hr'_sin]; ring
        _ = r' * -(Real.cos δ * Real.cos α - Real.sin δ * Real.sin α) := by ring
    · change (-u_rad) * (planarUnitVec α) 1 + v_tan * (planarTangentVec α) 1 =
        r' * (planarUnitVec (α + Real.pi + δ)) 1
      rw [planarUnitVec_one_coord, planarUnitVec_one_coord, planarTangentVec_one_coord]
      have hsin_shift : Real.sin (α + Real.pi + δ) =
          -(Real.sin δ * Real.cos α + Real.cos δ * Real.sin α) := by
        rw [show α + Real.pi + δ = (α + δ) + Real.pi by ring, Real.sin_add_pi, Real.sin_add]
        ring
      rw [hsin_shift]
      calc (-u_rad) * Real.sin α + v_tan * Real.cos α
          = -(-v_tan * Real.cos α + u_rad * Real.sin α) := by ring
        _ = -((r' * Real.sin δ) * Real.cos α + (r' * Real.cos δ) * Real.sin α) := by
            rw [hr'_cos, hr'_sin]
        _ = r' * -(Real.sin δ * Real.cos α + Real.cos δ * Real.sin α) := by ring
  · -- Asymptotic bound |δ - (-2 p(α + π/2)) ρ| ≤ C_α ρ²
    have hgoal_eq : α + Real.pi + δ - (α + Real.pi) - (-2 * p_perp) * ρ =
        (2 * p_perp / r - v_tan / u_rad) + (v_tan / u_rad - Real.arctan (v_tan / u_rad)) := by
      dsimp only [δ, ρ]
      ring
    rw [hgoal_eq]
    set B := 4 * γ.maxRadiusOfCurvature * γ.diam + (3 / 2 : ℝ) * γ.diam ^ 2
    have hB_pos : 0 < B := by positivity
    have hv_abs : |v_tan| ≤ 3 * γ.diam + 4 * γ.maxRadiusOfCurvature := by
      have h1 := (abs_le.mp hv_tan_diff).2
      have h2 := (abs_le.mp hv_tan_diff).1
      have hB_le : B / r ≤ γ.diam + 4 * γ.maxRadiusOfCurvature := by
        rw [div_le_iff₀ hr_pos]
        dsimp only [B]
        nlinarith [sq_pos_of_pos hD]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hq_sub : |2 * p_perp / r - v_tan / u_rad| ≤
        (B + 21 * γ.diam ^ 2 + 28 * γ.maxRadiusOfCurvature * γ.diam) * ρ ^ 2 := by
      have hsplit : 2 * p_perp / r - v_tan / u_rad =
          (2 * p_perp - v_tan) / r + v_tan * (u_rad - r) / (r * u_rad) := by
        field_simp [hr_pos.ne', hu_rad_pos.ne']
        ring
      rw [hsplit]
      have ht1 : |(2 * p_perp - v_tan) / r| ≤ B * ρ ^ 2 := by
        rw [abs_div, abs_of_pos hr_pos, abs_sub_comm]
        calc |v_tan - 2 * p_perp| / r
            ≤ (B / r) / r := div_le_div_of_nonneg_right hv_tan_diff hr_pos.le
          _ = B * (r⁻¹) ^ 2 := by ring
      have ht2 : |v_tan * (u_rad - r) / (r * u_rad)| ≤
          (21 * γ.diam ^ 2 + 28 * γ.maxRadiusOfCurvature * γ.diam) * ρ ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (mul_pos hr_pos hu_rad_pos)]
        calc |v_tan| * |u_rad - r| / (r * u_rad)
            ≤ ((3 * γ.diam + 4 * γ.maxRadiusOfCurvature) * ((7 / 2 : ℝ) * γ.diam)) /
                (r * (r / 2)) :=
              div_le_div₀ (by positivity)
                (mul_le_mul hv_abs hu_rad_diff (abs_nonneg _) (by positivity))
                (by positivity) (mul_le_mul_of_nonneg_left hu_rad_lo.le hr_pos.le)
          _ = (21 * γ.diam ^ 2 + 28 * γ.maxRadiusOfCurvature * γ.diam) * (r⁻¹) ^ 2 := by
              field_simp [hr_pos.ne']; ring
      calc |(2 * p_perp - v_tan) / r + v_tan * (u_rad - r) / (r * u_rad)|
          ≤ |(2 * p_perp - v_tan) / r| + |v_tan * (u_rad - r) / (r * u_rad)| := abs_add_le _ _
        _ ≤ B * ρ ^ 2 + (21 * γ.diam ^ 2 + 28 * γ.maxRadiusOfCurvature * γ.diam) * ρ ^ 2 :=
            add_le_add ht1 ht2
        _ = (B + 21 * γ.diam ^ 2 + 28 * γ.maxRadiusOfCurvature * γ.diam) * ρ ^ 2 := by ring
    have harctan_sub : |v_tan / u_rad - Real.arctan (v_tan / u_rad)| ≤
        (6 * γ.diam + 8 * γ.maxRadiusOfCurvature) ^ 2 * ρ ^ 2 := by
      set z := v_tan / u_rad
      have hz_abs : |z| ≤ (6 * γ.diam + 8 * γ.maxRadiusOfCurvature) * ρ := by
        dsimp only [z, ρ]
        rw [abs_div, abs_of_pos hu_rad_pos]
        calc |v_tan| / u_rad
            ≤ (3 * γ.diam + 4 * γ.maxRadiusOfCurvature) / (r / 2) :=
              div_le_div₀ (by positivity) hv_abs (by positivity) hu_rad_lo.le
          _ = (6 * γ.diam + 8 * γ.maxRadiusOfCurvature) * r⁻¹ := by field_simp [hr_pos.ne']; ring
      calc |z - Real.arctan z|
          ≤ z ^ 2 := abs_sub_arctan_le_sq z
        _ = |z| ^ 2 := (sq_abs z).symm
        _ ≤ ((6 * γ.diam + 8 * γ.maxRadiusOfCurvature) * ρ) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg z) hz_abs 2
        _ = (6 * γ.diam + 8 * γ.maxRadiusOfCurvature) ^ 2 * ρ ^ 2 := by ring
    have hcoeff : (B + 21 * γ.diam ^ 2 + 28 * γ.maxRadiusOfCurvature * γ.diam) +
        (6 * γ.diam + 8 * γ.maxRadiusOfCurvature) ^ 2 ≤ C_α := by
      have hdiff : C_α - ((B + 21 * γ.diam ^ 2 + 28 * γ.maxRadiusOfCurvature * γ.diam) +
          (6 * γ.diam + 8 * γ.maxRadiusOfCurvature) ^ 2) =
          16 * γ.maxRadiusOfCurvature * γ.diam + (11 / 2 : ℝ) * γ.diam ^ 2 + 4 := by
        dsimp only [B, C_α]; ring
      have hpos_diff : 0 ≤ 16 * γ.maxRadiusOfCurvature * γ.diam +
          (11 / 2 : ℝ) * γ.diam ^ 2 + 4 := by positivity
      linarith only [hdiff, hpos_diff]
    calc |(2 * p_perp / r - v_tan / u_rad) + (v_tan / u_rad - Real.arctan (v_tan / u_rad))|
        ≤ |2 * p_perp / r - v_tan / u_rad| + |v_tan / u_rad - Real.arctan (v_tan / u_rad)| :=
          abs_add_le _ _
      _ ≤ (B + 21 * γ.diam ^ 2 + 28 * γ.maxRadiusOfCurvature * γ.diam) * ρ ^ 2 +
            (6 * γ.diam + 8 * γ.maxRadiusOfCurvature) ^ 2 * ρ ^ 2 :=
          add_le_add hq_sub harctan_sub
      _ = ((B + 21 * γ.diam ^ 2 + 28 * γ.maxRadiusOfCurvature * γ.diam) +
            (6 * γ.diam + 8 * γ.maxRadiusOfCurvature) ^ 2) * ρ ^ 2 := by ring
      _ ≤ C_α * ρ ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ρ)

end SupportOval

/-! ### Lazutkin Coordinate Change on the Cylinder (`lm:change`) -/

/-- Counterexample to the unamended Lemma `lm:change` (`Fourth_v3.tex` lines 1006–1019): on the
cylinder $S^1 \times \mathbb{R}_+$ with $f(u) = 1 \neq 0$ and $g(u) = 1$ (so
$\int_0^{2\pi} g(u)/f(u)\,du = 2\pi \neq 0$), there is no non-trivial $2\pi$-periodic $C^1$
solution $b : \mathbb{R} \to \mathbb{R}$ to $b(u) g(u) + b'(u) f(u) = 0$. -/
theorem not_exists_periodic_normalForm_of_nonzero_integral :
    ¬ ∃ b : ℝ → ℝ,
      ContDiff ℝ 1 b ∧
      Function.Periodic b (2 * Real.pi) ∧
      b 0 ≠ 0 ∧
      ∀ u : ℝ, b u * 1 + deriv b u * 1 = 0 := by
  rintro ⟨b, hb_c1, hb_per, hb0, hode⟩
  have hderiv : ∀ u : ℝ, HasDerivAt (fun t ↦ b t * Real.exp t) 0 u := by
    intro u
    have hb_d : HasDerivAt b (deriv b u) u := (hb_c1.differentiable one_ne_zero u).hasDerivAt
    convert hb_d.mul (Real.hasDerivAt_exp u) using 1
    calc (0 : ℝ) = (b u * 1 + deriv b u * 1) * Real.exp u := by rw [hode u, zero_mul]
      _ = deriv b u * Real.exp u + b u * Real.exp u := by ring
  have hconst : b (2 * Real.pi) * Real.exp (2 * Real.pi) = b 0 * Real.exp 0 := by
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ b t * Real.exp t) (f' := fun _ ↦ 0) (s := Set.univ) (C := 0)
      (fun s _ ↦ (hderiv s).hasDerivWithinAt)
      (fun _ _ ↦ by simp)
      convex_univ (mem_univ (2 * Real.pi)) (mem_univ 0)
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hlip
    exact hlip.symm
  have hper0 : b (2 * Real.pi) = b 0 := by
    simpa only [zero_add] using hb_per 0
  rw [hper0, Real.exp_zero, mul_one] at hconst
  have hexp_ne : Real.exp (2 * Real.pi) ≠ 1 := by
    have h1 : (1 : ℝ) < Real.exp (2 * Real.pi) :=
      Real.one_lt_exp_iff.mpr (by positivity)
    linarith
  exact hb0 (mul_right_cancel₀ (sub_ne_zero.mpr hexp_ne)
    (by linear_combination hconst))

/-- Direct cylinder-map counterexample to the unamended Lemma `lm:change` (`Fourth_v3.tex` lines
1006–1019): on $S^1 \times \mathbb{R}_+$, the smooth $2\pi$-periodic map
$(u, v) \mapsto (u + v, v + v^2)$ ($f(u) = 1$, $g(u) = 1$) admits no nondegenerate $2\pi$-periodic
vertical coordinate $y(u, v) = b(u) v + d(u) v^2 + r(u, v)$ ($b \in C^1$ $2\pi$-periodic,
$b(0) \neq 0$, $d$ continuous, $|r(u, v)| \le M v^3$) satisfying
$|y(u + v, v + v^2) - y(u, v)| \le K |y(u, v)|^3$ on $(0, v_1]$ (regardless of $x(u, v)$). -/
theorem not_exists_cylinder_normalForm_of_nonzero_integral :
    ¬ ∃ (b d : ℝ → ℝ) (r : ℝ → ℝ → ℝ) (v₀ v₁ M K : ℝ),
      ContDiff ℝ 1 b ∧
      Function.Periodic b (2 * Real.pi) ∧
      b 0 ≠ 0 ∧
      Continuous d ∧
      0 < v₀ ∧ 0 ≤ M ∧ 0 < v₁ ∧ v₁ ≤ v₀ ∧ 0 ≤ K ∧
      (∀ u v : ℝ, 0 < v → v ≤ v₀ → |r u v| ≤ M * v ^ 3) ∧
      ∀ u v : ℝ, 0 < v → v ≤ v₁ →
        let y : ℝ → ℝ → ℝ := fun u₁ v₁' ↦ b u₁ * v₁' + d u₁ * v₁' ^ 2 + r u₁ v₁'
        |y (u + v) (v + v ^ 2) - y u v| ≤ K * |y u v| ^ 3 := by
  rintro ⟨b, d, r, v₀, v₁, M, K, hb_c1, hb_per, hb0, hd_cont, hv₀, hM, hv₁, hv₁_le, hK,
    hr_bd, hy_conj⟩
  refine not_exists_periodic_normalForm_of_nonzero_integral
    ⟨b, hb_c1, hb_per, hb0, fun u ↦ ?_⟩
  let y : ℝ → ℝ → ℝ := fun u₁ v₁' ↦ b u₁ * v₁' + d u₁ * v₁' ^ 2 + r u₁ v₁'
  have hb_diff : DifferentiableAt ℝ b u := (hb_c1.differentiable one_ne_zero) u
  have hderiv_lim : Tendsto (fun v : ℝ ↦ (b (u + v) - b u) / v) (𝓝[>] 0) (𝓝 (deriv b u)) := by
    have h1 : Tendsto (fun v : ℝ ↦ v⁻¹ • (b (u + v) - b u)) (𝓝[≠] 0) (𝓝 (deriv b u)) :=
      hb_diff.hasDerivAt.tendsto_slope_zero
    have h2 : Tendsto (fun v : ℝ ↦ v⁻¹ • (b (u + v) - b u)) (𝓝[>] 0) (𝓝 (deriv b u)) :=
      h1.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
    refine h2.congr' (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [smul_eq_mul, div_eq_inv_mul]
  have hb_lim : Tendsto (fun v : ℝ ↦ b (u + v)) (𝓝[>] 0) (𝓝 (b u)) := by
    have hc : ContinuousAt (fun v : ℝ ↦ b (u + v)) 0 :=
      (hb_c1.continuous.comp (continuous_const.add continuous_id)).continuousAt
    simpa only [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hd_lim : Tendsto (fun v : ℝ ↦ d (u + v) * (1 + v) ^ 2 - d u) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun v : ℝ ↦ d (u + v) * (1 + v) ^ 2 - d u) :=
      ((hd_cont.comp (continuous_const.add continuous_id)).mul
        ((continuous_const.add continuous_id).pow 2)).sub continuous_const
    have hc : ContinuousAt (fun v : ℝ ↦ d (u + v) * (1 + v) ^ 2 - d u) 0 := hcont.continuousAt
    simpa only [add_zero, one_pow, mul_one, sub_self] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  set δ : ℝ := min v₁ (min (v₀ / 2) 1)
  have hδ : 0 < δ := lt_min hv₁ (lt_min (by positivity) one_pos)
  have hr_lim :
      Tendsto (fun v : ℝ ↦ (r (u + v) (v + v ^ 2) - r u v) / v ^ 2) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ' : 0 < min δ (ε / (9 * M + 1)) := lt_min hδ (div_pos hε (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hδ'] with v hv
    have hv_pos : 0 < v := hv.1
    have hv_δ : v < δ := lt_of_lt_of_le hv.2 (min_le_left _ _)
    have hv_eps : v < ε / (9 * M + 1) := lt_of_lt_of_le hv.2 (min_le_right _ _)
    have hv_v1 : v ≤ v₁ := (hv_δ.le).trans (min_le_left _ _)
    have hv_v0 : v ≤ v₀ := hv_v1.trans hv₁_le
    have hv_one : v ≤ 1 := (hv_δ.le).trans (le_trans (min_le_right _ _) (min_le_right _ _))
    have hv_v0_half : v ≤ v₀ / 2 := (hv_δ.le).trans (le_trans (min_le_right _ _) (min_le_left _ _))
    have hv2_pos : 0 < v + v ^ 2 := add_pos hv_pos (sq_pos_of_pos hv_pos)
    have hv2_v0 : v + v ^ 2 ≤ v₀ := by
      have hv_sq : v ^ 2 ≤ v := by nlinarith
      linarith
    have hr1 : |r (u + v) (v + v ^ 2)| ≤ 8 * M * v ^ 3 := by
      have h1 := hr_bd (u + v) (v + v ^ 2) hv2_pos hv2_v0
      have hv2_2v : v + v ^ 2 ≤ 2 * v := by nlinarith
      have hpow : (v + v ^ 2) ^ 3 ≤ (2 * v) ^ 3 :=
        pow_le_pow_left₀ hv2_pos.le hv2_2v 3
      calc |r (u + v) (v + v ^ 2)| ≤ M * (v + v ^ 2) ^ 3 := h1
        _ ≤ M * (2 * v) ^ 3 := mul_le_mul_of_nonneg_left hpow hM
        _ = 8 * M * v ^ 3 := by ring
    have hr0 : |r u v| ≤ M * v ^ 3 := hr_bd u v hv_pos hv_v0
    have hnum : |r (u + v) (v + v ^ 2) - r u v| ≤ 9 * M * v ^ 3 := by
      calc |r (u + v) (v + v ^ 2) - r u v|
          ≤ |r (u + v) (v + v ^ 2)| + |r u v| := abs_sub _ _
        _ ≤ 8 * M * v ^ 3 + M * v ^ 3 := add_le_add hr1 hr0
        _ = 9 * M * v ^ 3 := by ring
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (sq_pos_of_pos hv_pos)]
    calc |r (u + v) (v + v ^ 2) - r u v| / v ^ 2
        ≤ (9 * M * v ^ 3) / v ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg v)
      _ = 9 * M * v := by field_simp [hv_pos.ne']
      _ ≤ (9 * M + 1) * v := by nlinarith
      _ < (9 * M + 1) * (ε / (9 * M + 1)) :=
          mul_lt_mul_of_pos_left hv_eps (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hlhs_lim :
      Tendsto (fun v : ℝ ↦ (y (u + v) (v + v ^ 2) - y u v) / v ^ 2)
        (𝓝[>] 0) (𝓝 (deriv b u + b u)) := by
    have hsum := ((hderiv_lim.add hb_lim).add hd_lim).add hr_lim
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv_ne : v ≠ 0 := ne_of_gt hv
    dsimp only [y]
    field_simp [hv_ne]
    ring
  have hrhs_lim :
      Tendsto (fun v : ℝ ↦ (y (u + v) (v + v ^ 2) - y u v) / v ^ 2) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set B : ℝ := |b u| + |d u| + M
    have hB : 0 ≤ B := by positivity
    have hδ' : 0 < min δ (ε / (K * B ^ 3 + 1)) := lt_min hδ (div_pos hε (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hδ'] with v hv
    have hv_pos : 0 < v := hv.1
    have hv_δ : v < δ := lt_of_lt_of_le hv.2 (min_le_left _ _)
    have hv_eps : v < ε / (K * B ^ 3 + 1) := lt_of_lt_of_le hv.2 (min_le_right _ _)
    have hv_v1 : v ≤ v₁ := (hv_δ.le).trans (min_le_left _ _)
    have hv_v0 : v ≤ v₀ := hv_v1.trans hv₁_le
    have hv_one : v ≤ 1 := (hv_δ.le).trans (le_trans (min_le_right _ _) (min_le_right _ _))
    have hy_bd : |y u v| ≤ B * v := by
      dsimp only [y]
      have h1 : |b u * v + d u * v ^ 2 + r u v| ≤ |b u * v| + |d u * v ^ 2| + |r u v| := by
        linarith only [abs_add_le (b u * v + d u * v ^ 2) (r u v),
          abs_add_le (b u * v) (d u * v ^ 2)]
      have hv2_v : v ^ 2 ≤ v := by nlinarith
      have hv3_v : v ^ 3 ≤ v := by nlinarith [sq_nonneg v]
      calc |b u * v + d u * v ^ 2 + r u v|
          ≤ |b u| * v + |d u| * v ^ 2 + M * v ^ 3 := by
            rw [abs_mul, abs_mul, abs_of_pos hv_pos, abs_of_pos (sq_pos_of_pos hv_pos)] at h1
            linarith [hr_bd u v hv_pos hv_v0]
        _ ≤ |b u| * v + |d u| * v + M * v := by
            have hd_v : |d u| * v ^ 2 ≤ |d u| * v :=
              mul_le_mul_of_nonneg_left hv2_v (abs_nonneg _)
            have hr_v : M * v ^ 3 ≤ M * v := mul_le_mul_of_nonneg_left hv3_v hM
            linarith
        _ = B * v := by dsimp only [B]; ring
    have hconj := hy_conj u v hv_pos hv_v1
    change |y (u + v) (v + v ^ 2) - y u v| ≤ K * |y u v| ^ 3 at hconj
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (sq_pos_of_pos hv_pos)]
    calc |y (u + v) (v + v ^ 2) - y u v| / v ^ 2
        ≤ (K * |y u v| ^ 3) / v ^ 2 := div_le_div_of_nonneg_right hconj (sq_nonneg v)
      _ ≤ (K * (B * v) ^ 3) / v ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg v)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy_bd 3) hK
      _ = K * B ^ 3 * v := by field_simp [hv_pos.ne']
      _ ≤ (K * B ^ 3 + 1) * v := by nlinarith
      _ < (K * B ^ 3 + 1) * (ε / (K * B ^ 3 + 1)) :=
          mul_lt_mul_of_pos_left hv_eps (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hsum0 := tendsto_nhds_unique hlhs_lim hrhs_lim
  linarith

/-- Helper: a continuous function on $[0, 2\pi]$ that never vanishes has nonzero integral over
$[0, 2\pi]$. -/
private lemma integral_two_pi_ne_zero_of_ne_zero {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_ne : ∀ u : ℝ, h u ≠ 0) :
    (∫ u in (0 : ℝ)..(2 * Real.pi), h u) ≠ 0 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rcases lt_or_gt_of_ne (hh_ne 0) with hneg0 | hpos0
  · have hall_neg : ∀ u ∈ Icc (0 : ℝ) (2 * Real.pi), h u < 0 := by
      intro u hu
      by_contra hge
      push Not at hge
      obtain ⟨c, _, hc⟩ := intermediate_value_Icc hu.1 hh_cont.continuousOn ⟨hneg0.le, hge⟩
      exact hh_ne c hc
    have hint_neg : (∫ u in (0 : ℝ)..(2 * Real.pi), h u) < 0 := by
      have hpos := intervalIntegral.integral_pos h2pi hh_cont.neg.continuousOn
        (fun u hu ↦ (neg_pos.mpr (hall_neg u (Ioc_subset_Icc_self hu))).le)
        ⟨0, left_mem_Icc.mpr h2pi.le, neg_pos.mpr hneg0⟩
      change 0 < ∫ u in (0 : ℝ)..(2 * Real.pi), -h u at hpos
      rw [intervalIntegral.integral_neg] at hpos
      linarith
    exact hint_neg.ne
  · have hall_pos : ∀ u ∈ Icc (0 : ℝ) (2 * Real.pi), 0 < h u := by
      intro u hu
      by_contra hle
      push Not at hle
      obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hu.1 hh_cont.continuousOn ⟨hle, hpos0.le⟩
      exact hh_ne c hc
    have hint_pos : 0 < ∫ u in (0 : ℝ)..(2 * Real.pi), h u :=
      intervalIntegral.integral_pos h2pi hh_cont.continuousOn
        (fun u hu ↦ (hall_pos u (Ioc_subset_Icc_self hu)).le)
        ⟨0, left_mem_Icc.mpr h2pi.le, hpos0⟩
    exact hint_pos.ne'

/-- Helper: boundedness of a continuous $2\pi$-periodic function on $\mathbb{R}$. -/
private lemma periodic_continuous_bound {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_per : Function.Periodic ψ (2 * Real.pi)) :
    ∃ M > 0, ∀ u : ℝ, |ψ u| ≤ M := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont.continuousOn
  refine ⟨max B 1, by positivity, fun u ↦ ?_⟩
  set k : ℤ := ⌊u / (2 * Real.pi)⌋
  set u₀ : ℝ := u - k * (2 * Real.pi)
  have hu₀_mem : u₀ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    dsimp only [u₀, k]
    constructor
    · have h1 := Int.floor_le (u / (2 * Real.pi)); rw [le_div_iff₀ h2pi] at h1; linarith
    · have h1 := Int.lt_floor_add_one (u / (2 * Real.pi)); rw [div_lt_iff₀ h2pi] at h1; linarith
  have hψ_eq : ψ u = ψ u₀ := by
    have h1 : u = u₀ + k * (2 * Real.pi) := by dsimp only [u₀]; ring
    rw [h1]
    exact hψ_per.int_mul k u₀
  rw [hψ_eq, ← Real.norm_eq_abs]
  exact (hB u₀ hu₀_mem).trans (le_max_left B 1)

/-- Helper: second-order Taylor remainder bound for a $C^2$ function whose first derivative is
$2\pi$-periodic. -/
private lemma periodic_deriv_c2_taylor_remainder {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hper1 : Function.Periodic (deriv φ) (2 * Real.pi)) :
    ∃ M₁ M₂ : ℝ, 0 < M₁ ∧ 0 < M₂ ∧
      (∀ u : ℝ, |deriv φ u| ≤ M₁) ∧
      (∀ u Δu : ℝ, |φ (u + Δu) - φ u - deriv φ u * Δu| ≤ M₂ * Δu ^ 2) := by
  have hd1 : ContDiff ℝ 1 (deriv φ) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv] at hφ
    exact hφ.2.2
  have hcont1 : Continuous (deriv φ) := hd1.continuous
  have hcont2 : Continuous (deriv (deriv φ)) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv] at hd1
    exact hd1.2.2.continuous
  have hper2 : Function.Periodic (deriv (deriv φ)) (2 * Real.pi) := fun u ↦ by
    have hd : HasDerivAt (fun t ↦ deriv φ (t + 2 * Real.pi))
        (deriv (deriv φ) (u + 2 * Real.pi)) u := by
      have hc := (hd1.differentiable one_ne_zero (u + 2 * Real.pi)).hasDerivAt.comp u
        ((hasDerivAt_id u).add_const (2 * Real.pi))
      simpa only [Function.comp_def, id_eq, mul_one] using hc
    have heq : (fun t ↦ deriv φ (t + 2 * Real.pi)) = deriv φ := funext hper1
    rw [heq] at hd
    exact hd.unique (hd1.differentiable one_ne_zero u).hasDerivAt
  obtain ⟨M₁, hM₁, hbound1⟩ := periodic_continuous_bound hcont1 hper1
  obtain ⟨M₂, hM₂, hbound2⟩ := periodic_continuous_bound hcont2 hper2
  refine ⟨M₁, M₂, hM₁, hM₂, hbound1, fun u Δu ↦ ?_⟩
  set rem : ℝ → ℝ := fun t ↦ φ (u + t) - φ u - deriv φ u * t
  have hrem_deriv : ∀ t : ℝ, HasDerivAt rem (deriv φ (u + t) - deriv φ u) t := by
    intro t
    have hd_φ : HasDerivAt (fun s ↦ φ (u + s)) (deriv φ (u + t)) t := by
      have hc := (hφ.differentiable (by decide) (u + t)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_add u)
      simpa only [Function.comp_def, id_eq, mul_one] using hc
    have hsub1 : HasDerivAt (fun s ↦ φ (u + s) - φ u) (deriv φ (u + t)) t :=
      hd_φ.sub_const (φ u)
    have hsub2 : HasDerivAt (fun s ↦ deriv φ u * s) (deriv φ u) t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (deriv φ u)
    exact hsub1.sub hsub2
  have hrem_lip : ∀ t : ℝ, ‖deriv φ (u + t) - deriv φ u‖ ≤ M₂ * |t| := by
    intro t
    rw [Real.norm_eq_abs]
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv φ) (f' := deriv (deriv φ)) (s := Set.univ) (C := M₂)
      (fun s _ ↦ (hd1.differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt)
      (fun s _ ↦ by rw [Real.norm_eq_abs]; exact hbound2 s)
      convex_univ (mem_univ u) (mem_univ (u + t))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
    simpa [add_sub_cancel_left] using hlip
  have hrem_bound : ‖rem Δu - rem 0‖ ≤ (M₂ * |Δu|) * ‖Δu - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := rem) (f' := fun t ↦ deriv φ (u + t) - deriv φ u)
      (s := segment ℝ 0 Δu) (C := M₂ * |Δu|)
      (fun t _ ↦ (hrem_deriv t).hasDerivWithinAt)
      (fun t ht ↦ ?_)
      (convex_segment 0 Δu) (left_mem_segment ℝ 0 Δu) (right_mem_segment ℝ 0 Δu)
    rw [segment_eq_image] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    simp only [smul_eq_mul, mul_zero, zero_add]
    calc ‖deriv φ (u + s * Δu) - deriv φ u‖
        ≤ M₂ * |s * Δu| := hrem_lip (s * Δu)
      _ = M₂ * (|s| * |Δu|) := by rw [abs_mul]
      _ ≤ M₂ * (1 * |Δu|) := by
          gcongr
          rw [abs_of_nonneg hs.1]
          exact hs.2
      _ = M₂ * |Δu| := by ring
  have hrem0 : rem 0 = 0 := by dsimp only [rem]; simp
  rw [hrem0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hrem_bound
  calc |φ (u + Δu) - φ u - deriv φ u * Δu|
      = |rem Δu| := rfl
    _ ≤ (M₂ * |Δu|) * |Δu| := hrem_bound
    _ = M₂ * Δu ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Sharp repaired Lemma `lm:change` (`Fourth_v3.tex` lines 1006–1019): given $2\pi$-periodic $C^2$
functions $f, g : \mathbb{R} \to \mathbb{R}$ with $f(u) \neq 0$ for all $u$ and exactness
$\int_0^{2\pi} g(u)/f(u)\,du = 0$, there exist $2\pi$-periodic $C^2$ functions $a', b$ with
$b(u) > 0$, $b(u) g(u) + b'(u) f(u) = 0$, $|a(2\pi) - a(0)| = 2\pi$,
$a(u + 2\pi) - a(u) = a(2\pi) - a(0)$, and $a'(u) = b(u)/f(u) \neq 0$,
such that for any $c \in \mathbb{R}$ and any cylinder map
$(u, v) \mapsto (u'(u, v), v'(u, v))$ with $u' = u + f(u) v + O(v^2)$ and
$v' = v + g(u) v^2 + O(v^3)$, the coordinate change $x(u, v) = a(u) + c v$,
$y(u, v) = b(u) v + c v^2$ conjugates $(u, v) \mapsto (u', v')$ to
$$x' = x + y + O(y^2), \qquad y' = y + O(y^3)$$
for all sufficiently small $v > 0$. -/
theorem exists_cylinder_lazutkin_normalForm {f g : ℝ → ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hg_c2 : ContDiff ℝ 2 g)
    (hf_per : Function.Periodic f (2 * Real.pi)) (hg_per : Function.Periodic g (2 * Real.pi))
    (hf_ne : ∀ u : ℝ, f u ≠ 0)
    (hexact : (∫ u in (0 : ℝ)..(2 * Real.pi), g u / f u) = 0) :
    ∃ (a b : ℝ → ℝ),
      ContDiff ℝ 2 a ∧ ContDiff ℝ 2 b ∧
      Function.Periodic b (2 * Real.pi) ∧
      (∀ u : ℝ, 0 < b u) ∧
      |a (2 * Real.pi) - a 0| = 2 * Real.pi ∧
      (∀ u : ℝ, a (u + 2 * Real.pi) - a u = a (2 * Real.pi) - a 0) ∧
      (∀ u : ℝ, deriv a u = b u / f u) ∧
      (∀ u : ℝ, b u * g u + deriv b u * f u = 0) ∧
      ∀ (c : ℝ) {u' v' : ℝ → ℝ → ℝ} {v₀ M₁ M₂ : ℝ},
        0 < v₀ → 0 ≤ M₁ → 0 ≤ M₂ →
        (∀ u v : ℝ, 0 < v → v ≤ v₀ → |u' u v - (u + f u * v)| ≤ M₁ * v ^ 2) →
        (∀ u v : ℝ, 0 < v → v ≤ v₀ → |v' u v - (v + g u * v ^ 2)| ≤ M₂ * v ^ 3) →
        ∃ v₁ K_x K_y : ℝ, 0 < v₁ ∧ v₁ ≤ v₀ ∧ 0 < K_x ∧ 0 < K_y ∧
          ∀ u v : ℝ, 0 < v → v ≤ v₁ →
            let x : ℝ → ℝ → ℝ := fun u₁ v₁' ↦ a u₁ + c * v₁'
            let y : ℝ → ℝ → ℝ := fun u₁ v₁' ↦ b u₁ * v₁' + c * v₁' ^ 2
            0 < y u v ∧
            |x (u' u v) (v' u v) - x u v - y u v| ≤ K_x * y u v ^ 2 ∧
            |y (u' u v) (v' u v) - y u v| ≤ K_y * y u v ^ 3 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set q : ℝ → ℝ := fun u ↦ g u / f u
  have hq_c2 : ContDiff ℝ 2 q := hg_c2.div hf_c2 hf_ne
  have hq_per : Function.Periodic q (2 * Real.pi) := fun u ↦ by
    dsimp only [q]; rw [hg_per u, hf_per u]
  set I : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, q s
  have hI_deriv : ∀ u : ℝ, HasDerivAt I (q u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right
      (hq_c2.continuous.intervalIntegrable 0 u)
      (hq_c2.continuous.stronglyMeasurableAtFilter volume (𝓝 u))
      hq_c2.continuous.continuousAt
  have hI_c2 : ContDiff ℝ 2 I := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun u ↦ (hI_deriv u).differentiableAt, fun htop ↦ absurd htop (by decide), ?_⟩
    have heq : deriv I = q := funext fun u ↦ (hI_deriv u).deriv
    rw [heq]
    exact hq_c2.of_le (by decide)
  have hI_per : Function.Periodic I (2 * Real.pi) := by
    intro u
    dsimp only [I]
    have hsplit : (∫ s in (0 : ℝ)..(u + 2 * Real.pi), q s) =
        (∫ s in (0 : ℝ)..(2 * Real.pi), q s) +
        (∫ s in (2 * Real.pi)..(u + 2 * Real.pi), q s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hq_c2.continuous.intervalIntegrable 0 (2 * Real.pi))
        (hq_c2.continuous.intervalIntegrable (2 * Real.pi) (u + 2 * Real.pi))).symm
    have hshift : (∫ s in (2 * Real.pi)..(u + 2 * Real.pi), q s) =
        ∫ s in (0 : ℝ)..u, q s := by
      have h := intervalIntegral.integral_comp_add_right q (2 * Real.pi)
        (a := 0) (b := u)
      simp only [zero_add] at h
      rw [← h]
      exact intervalIntegral.integral_congr fun s _ ↦ hq_per s
    rw [hsplit, hexact, zero_add, hshift]
  set h : ℝ → ℝ := fun u ↦ Real.exp (-I u) / f u
  have hh_c2 : ContDiff ℝ 2 h := (Real.contDiff_exp.comp hI_c2.neg).div hf_c2 hf_ne
  have hh_per : Function.Periodic h (2 * Real.pi) := fun u ↦ by
    dsimp only [h]; rw [hI_per u, hf_per u]
  have hh_ne : ∀ u : ℝ, h u ≠ 0 := fun u ↦
    div_ne_zero (Real.exp_ne_zero _) (hf_ne u)
  set c₀ : ℝ := ∫ u in (0 : ℝ)..(2 * Real.pi), h u
  have hc₀_ne : c₀ ≠ 0 := integral_two_pi_ne_zero_of_ne_zero hh_c2.continuous hh_ne
  set b : ℝ → ℝ := fun u ↦ (2 * Real.pi / |c₀|) * Real.exp (-I u)
  have hb_c2 : ContDiff ℝ 2 b := contDiff_const.mul (Real.contDiff_exp.comp hI_c2.neg)
  have hb_per : Function.Periodic b (2 * Real.pi) := fun u ↦ by
    dsimp only [b]; rw [hI_per u]
  have hb_deriv : ∀ u : ℝ, HasDerivAt b (-b u * q u) u := by
    intro u
    have h1 : HasDerivAt (fun t ↦ (2 * Real.pi / |c₀|) * Real.exp (-I t))
        ((2 * Real.pi / |c₀|) * (Real.exp (-I u) * -q u)) u :=
      ((Real.hasDerivAt_exp (-I u)).comp u (hI_deriv u).neg).const_mul (2 * Real.pi / |c₀|)
    convert h1 using 1
    dsimp only [b]
    ring
  have hb_ode : ∀ u : ℝ, b u * g u + deriv b u * f u = 0 := by
    intro u
    rw [(hb_deriv u).deriv]
    dsimp only [q]
    field_simp [hf_ne u]
    ring
  have hb_pos : ∀ u : ℝ, 0 < b u := fun u ↦
    mul_pos (div_pos h2pi (abs_pos.mpr hc₀_ne)) (Real.exp_pos (-I u))
  set r_a : ℝ → ℝ := fun u ↦ b u / f u
  have hra_c2 : ContDiff ℝ 2 r_a := hb_c2.div hf_c2 hf_ne
  have hra_per : Function.Periodic r_a (2 * Real.pi) := fun u ↦ by
    dsimp only [r_a]; rw [hb_per u, hf_per u]
  set a : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, r_a s
  have ha_deriv : ∀ u : ℝ, HasDerivAt a (r_a u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right
      (hra_c2.continuous.intervalIntegrable 0 u)
      (hra_c2.continuous.stronglyMeasurableAtFilter volume (𝓝 u))
      hra_c2.continuous.continuousAt
  have ha_c2 : ContDiff ℝ 2 a := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun u ↦ (ha_deriv u).differentiableAt, fun htop ↦ absurd htop (by decide), ?_⟩
    have heq : deriv a = r_a := funext fun u ↦ (ha_deriv u).deriv
    rw [heq]
    exact hra_c2.of_le (by decide)
  have ha_per_shift : ∀ u : ℝ, a (u + 2 * Real.pi) - a u = (2 * Real.pi / |c₀|) * c₀ := by
    intro u
    dsimp only [a]
    have hsplit : (∫ s in (0 : ℝ)..(u + 2 * Real.pi), r_a s) =
        (∫ s in (0 : ℝ)..(2 * Real.pi), r_a s) +
        (∫ s in (2 * Real.pi)..(u + 2 * Real.pi), r_a s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hra_c2.continuous.intervalIntegrable 0 (2 * Real.pi))
        (hra_c2.continuous.intervalIntegrable (2 * Real.pi) (u + 2 * Real.pi))).symm
    have hshift : (∫ s in (2 * Real.pi)..(u + 2 * Real.pi), r_a s) =
        ∫ s in (0 : ℝ)..u, r_a s := by
      have h := intervalIntegral.integral_comp_add_right r_a (2 * Real.pi)
        (a := 0) (b := u)
      simp only [zero_add] at h
      rw [← h]
      exact intervalIntegral.integral_congr fun s _ ↦ hra_per s
    have hint_2pi : (∫ s in (0 : ℝ)..(2 * Real.pi), r_a s) = (2 * Real.pi / |c₀|) * c₀ := by
      have heq_fn : r_a = fun s ↦ (2 * Real.pi / |c₀|) * h s := by
        ext s; dsimp only [r_a, b, h]; ring
      rw [heq_fn, intervalIntegral.integral_const_mul]
    rw [hsplit, hint_2pi, hshift]
    ring
  have ha_zero : a 0 = 0 := intervalIntegral.integral_same
  have ha_2pi : a (2 * Real.pi) - a 0 = (2 * Real.pi / |c₀|) * c₀ := by
    simpa only [zero_add] using ha_per_shift 0
  have ha_abs_2pi : |a (2 * Real.pi) - a 0| = 2 * Real.pi := by
    rw [ha_2pi, abs_mul, abs_div, abs_abs, abs_of_pos h2pi,
      div_mul_cancel₀ _ (abs_ne_zero.mpr hc₀_ne)]
  refine ⟨a, b, ha_c2, hb_c2, hb_per, hb_pos, ha_abs_2pi,
    fun u ↦ (ha_per_shift u).trans ha_2pi.symm,
    fun u ↦ (ha_deriv u).deriv, hb_ode, ?_⟩
  -- Quantitative O(y²) and O(y³) normal form bounds
  intro c u' v' v₀ M₁ M₂ hv₀ hM₁ hM₂ hu' hv'
  obtain ⟨F₀, hF₀, hF₀_bd⟩ := periodic_continuous_bound hf_c2.continuous hf_per
  obtain ⟨G₀, hG₀, hG₀_bd⟩ := periodic_continuous_bound hg_c2.continuous hg_per
  obtain ⟨B₀, hB₀, hB₀_bd⟩ := periodic_continuous_bound hb_c2.continuous hb_per
  have ha_per1 : Function.Periodic (deriv a) (2 * Real.pi) := fun u ↦ by
    rw [(ha_deriv (u + 2 * Real.pi)).deriv, (ha_deriv u).deriv]; exact hra_per u
  have hb_per1 : Function.Periodic (deriv b) (2 * Real.pi) := fun u ↦ by
    rw [(hb_deriv (u + 2 * Real.pi)).deriv, (hb_deriv u).deriv, hb_per u, hq_per u]
  obtain ⟨A₁, A₂, hA₁, hA₂, hA₁_bd, hA_tay⟩ := periodic_deriv_c2_taylor_remainder ha_c2 ha_per1
  obtain ⟨B₁, B₂, hB₁, hB₂, hB₁_bd, hB_tay⟩ := periodic_deriv_c2_taylor_remainder hb_c2 hb_per1
  -- Positive lower bound b_min ≤ b(u) by compactness of [0, 2π] and periodicity
  obtain ⟨u_min, _, hu_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr h2pi.le) hb_c2.continuous.continuousOn
  set b_min := b u_min
  have hb_min_pos : 0 < b_min := hb_pos u_min
  have hb_min_le : ∀ u : ℝ, b_min ≤ b u := by
    intro u
    set k : ℤ := ⌊u / (2 * Real.pi)⌋
    set u₀ : ℝ := u - k * (2 * Real.pi)
    have hu₀_mem : u₀ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      dsimp only [u₀, k]
      constructor
      · have h1 := Int.floor_le (u / (2 * Real.pi)); rw [le_div_iff₀ h2pi] at h1; linarith
      · have h1 := Int.lt_floor_add_one (u / (2 * Real.pi)); rw [div_lt_iff₀ h2pi] at h1; linarith
    have heq : b u = b u₀ := by
      have h1 : u = u₀ + k * (2 * Real.pi) := by dsimp only [u₀]; ring
      rw [h1]; exact hb_per.int_mul k u₀
    rw [heq]
    exact hu_min hu₀_mem
  set v₁ := min v₀ (min 1 (b_min / (2 * (|c| + 1))))
  have hv₁_pos : 0 < v₁ := lt_min hv₀ (lt_min zero_lt_one (by positivity))
  have hv₁_le_v₀ : v₁ ≤ v₀ := min_le_left _ _
  have hv₁_le_one : v₁ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hv₁_le_b : v₁ ≤ b_min / (2 * (|c| + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
  set C_x := (A₂ * (F₀ + M₁) ^ 2 + A₁ * M₁ + |c| * (G₀ + M₂) + |c| + 1) * (2 / b_min) ^ 2
  set C_y := (B₂ * (F₀ + M₁) ^ 2 * (1 + G₀ + M₂) + B₁ * F₀ * (G₀ + M₂) +
    B₁ * M₁ * (1 + G₀ + M₂) + B₀ * M₂ + |c| * (G₀ + M₂) * (2 + G₀ + M₂) + 1) *
    (2 / b_min) ^ 3
  refine ⟨v₁, C_x, C_y, hv₁_pos, hv₁_le_v₀, by positivity, by positivity, ?_⟩
  intro u v hv_pos hv_le x y
  have hv_le_v₀ : v ≤ v₀ := hv_le.trans hv₁_le_v₀
  have hv_le_one : v ≤ 1 := hv_le.trans hv₁_le_one
  have hv_le_b : v ≤ b_min / (2 * (|c| + 1)) := hv_le.trans hv₁_le_b
  have hcv : |c| * v ≤ b_min / 2 := by
    have h1 : |c| * v ≤ (|c| + 1) * v := by nlinarith
    have h2 : (|c| + 1) * v ≤ b_min / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hv_le_b (by positivity : 0 ≤ |c| + 1)
      have h_id : (|c| + 1) * (b_min / (2 * (|c| + 1))) = b_min / 2 := by
        field_simp [(by positivity : |c| + 1 ≠ 0)]
      linarith
    linarith
  have hy_lo : (b_min / 2) * v ≤ y u v := by
    dsimp only [y]
    have h1 : b_min * v ≤ b u * v := mul_le_mul_of_nonneg_right (hb_min_le u) hv_pos.le
    have h2 : -(|c| * v) * v ≤ c * v ^ 2 := by
      have hc_abs : |c * v| = |c| * v := by rw [abs_mul, abs_of_pos hv_pos]
      have hc_lo : -(|c| * v) ≤ c * v := by
        have h := (abs_le.mp (hc_abs.le)).1
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hc_lo hv_pos.le]
    nlinarith
  have hy_pos : 0 < y u v := lt_of_lt_of_le (by positivity) hy_lo
  have hv_le_y : v ≤ (2 / b_min) * y u v := by
    calc v = (2 / b_min) * ((b_min / 2) * v) := by field_simp [hb_min_pos.ne']
      _ ≤ (2 / b_min) * y u v := mul_le_mul_of_nonneg_left hy_lo (by positivity)
  set r₁ := u' u v - (u + f u * v)
  set r₂ := v' u v - (v + g u * v ^ 2)
  set Δu := u' u v - u
  set Δv := v' u v - v
  have hr₁_bd : |r₁| ≤ M₁ * v ^ 2 := hu' u v hv_pos hv_le_v₀
  have hr₂_bd : |r₂| ≤ M₂ * v ^ 3 := hv' u v hv_pos hv_le_v₀
  have hv_sq_le_v : v ^ 2 ≤ v := by nlinarith
  have hr₁_v : |r₁| ≤ M₁ * v :=
    hr₁_bd.trans (mul_le_mul_of_nonneg_left hv_sq_le_v hM₁)
  have hr₂_v2 : |r₂| ≤ M₂ * v ^ 2 := by
    have hv3 : v ^ 3 ≤ v ^ 2 := by nlinarith [sq_nonneg v]
    exact hr₂_bd.trans (mul_le_mul_of_nonneg_left hv3 hM₂)
  have hΔu_eq : Δu = f u * v + r₁ := by dsimp only [Δu, r₁]; ring
  have hΔv_eq : Δv = g u * v ^ 2 + r₂ := by dsimp only [Δv, r₂]; ring
  have hΔu_bd : |Δu| ≤ (F₀ + M₁) * v := by
    rw [hΔu_eq]
    calc |f u * v + r₁| ≤ |f u * v| + |r₁| := abs_add_le _ _
      _ = |f u| * v + |r₁| := by rw [abs_mul, abs_of_pos hv_pos]
      _ ≤ F₀ * v + M₁ * v := add_le_add (mul_le_mul_of_nonneg_right (hF₀_bd u) hv_pos.le) hr₁_v
      _ = (F₀ + M₁) * v := by ring
  have hΔv_bd : |Δv| ≤ (G₀ + M₂) * v ^ 2 := by
    rw [hΔv_eq]
    calc |g u * v ^ 2 + r₂| ≤ |g u * v ^ 2| + |r₂| := abs_add_le _ _
      _ = |g u| * v ^ 2 + |r₂| := by rw [abs_mul, abs_of_pos (sq_pos_of_pos hv_pos)]
      _ ≤ G₀ * v ^ 2 + M₂ * v ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right (hG₀_bd u) (sq_nonneg v)) hr₂_v2
      _ = (G₀ + M₂) * v ^ 2 := by ring
  have hv'_abs : |v' u v| ≤ (1 + G₀ + M₂) * v := by
    have hv'_eq : v' u v = v + Δv := by dsimp only [Δv]; ring
    rw [hv'_eq]
    have hΔv_v : |Δv| ≤ (G₀ + M₂) * v :=
      hΔv_bd.trans (mul_le_mul_of_nonneg_left hv_sq_le_v (by positivity))
    calc |v + Δv| ≤ |v| + |Δv| := abs_add_le _ _
      _ = v + |Δv| := by rw [abs_of_pos hv_pos]
      _ ≤ v + (G₀ + M₂) * v := by linarith
      _ = (1 + G₀ + M₂) * v := by ring
  refine ⟨hy_pos, ?_, ?_⟩
  · -- Estimate |x(u', v') - x(u, v) - y(u, v)| ≤ C_x * y(u, v)^2
    have ha_f : deriv a u * f u = b u := by
      rw [(ha_deriv u).deriv]; dsimp only [r_a]; exact div_mul_cancel₀ _ (hf_ne u)
    have hx_split : x (u' u v) (v' u v) - x u v - y u v =
        (a (u + Δu) - a u - deriv a u * Δu) + deriv a u * r₁ + (c * Δv - c * v ^ 2) := by
      have hu'_eq : u + Δu = u' u v := by dsimp only [Δu]; ring
      rw [hu'_eq]
      dsimp only [x, y, Δu, Δv, r₁, r₂]
      calc a (u' u v) + c * v' u v - (a u + c * v) - (b u * v + c * v ^ 2)
          = (a (u' u v) - a u - deriv a u * (u' u v - u)) +
              deriv a u * (u' u v - (u + f u * v)) + (c * (v' u v - v) - c * v ^ 2) +
              (deriv a u * f u - b u) * v := by ring
        _ = (a (u' u v) - a u - deriv a u * (u' u v - u)) +
              deriv a u * (u' u v - (u + f u * v)) + (c * (v' u v - v) - c * v ^ 2) := by
            rw [ha_f]; ring
    rw [hx_split]
    have ht1 : |a (u + Δu) - a u - deriv a u * Δu| ≤ A₂ * (F₀ + M₁) ^ 2 * v ^ 2 := by
      calc |a (u + Δu) - a u - deriv a u * Δu|
          ≤ A₂ * Δu ^ 2 := hA_tay u Δu
        _ = A₂ * |Δu| ^ 2 := by rw [sq_abs]
        _ ≤ A₂ * ((F₀ + M₁) * v) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hΔu_bd 2) hA₂.le
        _ = A₂ * (F₀ + M₁) ^ 2 * v ^ 2 := by ring
    have ht2 : |deriv a u * r₁| ≤ A₁ * M₁ * v ^ 2 := by
      rw [abs_mul]
      calc |deriv a u| * |r₁| ≤ A₁ * (M₁ * v ^ 2) :=
            mul_le_mul (hA₁_bd u) hr₁_bd (abs_nonneg _) hA₁.le
        _ = A₁ * M₁ * v ^ 2 := by ring
    have ht3 : |c * Δv - c * v ^ 2| ≤ (|c| * (G₀ + M₂) + |c|) * v ^ 2 := by
      calc |c * Δv - c * v ^ 2|
          ≤ |c * Δv| + |c * v ^ 2| := abs_sub _ _
        _ = |c| * |Δv| + |c| * v ^ 2 := by rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg v)]
        _ ≤ |c| * ((G₀ + M₂) * v ^ 2) + |c| * v ^ 2 := by
            linarith [mul_le_mul_of_nonneg_left hΔv_bd (abs_nonneg c)]
        _ = (|c| * (G₀ + M₂) + |c|) * v ^ 2 := by ring
    have hsum_x : |(a (u + Δu) - a u - deriv a u * Δu) + deriv a u * r₁ +
        (c * Δv - c * v ^ 2)| ≤
        (A₂ * (F₀ + M₁) ^ 2 + A₁ * M₁ + |c| * (G₀ + M₂) + |c| + 1) * v ^ 2 := by
      have htri : |a (u + Δu) - a u - deriv a u * Δu + deriv a u * r₁ + (c * Δv - c * v ^ 2)| ≤
          |a (u + Δu) - a u - deriv a u * Δu| + |deriv a u * r₁| + |c * Δv - c * v ^ 2| := by
        linarith only [abs_add_le (a (u + Δu) - a u - deriv a u * Δu + deriv a u * r₁)
          (c * Δv - c * v ^ 2),
          abs_add_le (a (u + Δu) - a u - deriv a u * Δu) (deriv a u * r₁)]
      have hv2_nn : 0 ≤ v ^ 2 := sq_nonneg v
      linarith
    calc |(a (u + Δu) - a u - deriv a u * Δu) + deriv a u * r₁ + (c * Δv - c * v ^ 2)|
        ≤ (A₂ * (F₀ + M₁) ^ 2 + A₁ * M₁ + |c| * (G₀ + M₂) + |c| + 1) * v ^ 2 := hsum_x
      _ ≤ (A₂ * (F₀ + M₁) ^ 2 + A₁ * M₁ + |c| * (G₀ + M₂) + |c| + 1) *
            ((2 / b_min) * y u v) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv_pos.le hv_le_y 2) (by positivity)
      _ = C_x * y u v ^ 2 := by dsimp only [C_x]; ring
  · -- Estimate |y(u', v') - y(u, v)| ≤ C_y * y(u, v)^3
    have hy_split : y (u' u v) (v' u v) - y u v =
        (b (u + Δu) - b u - deriv b u * Δu) * v' u v +
        deriv b u * f u * v * Δv +
        deriv b u * r₁ * v' u v +
        b u * r₂ +
        c * (Δv * (v' u v + v)) := by
      dsimp only [y, Δu, Δv, r₁, r₂]
      have hu'_eq : u + (u' u v - u) = u' u v := by ring
      rw [hu'_eq]
      have hode_u := hb_ode u
      calc b (u' u v) * v' u v + c * (v' u v) ^ 2 - (b u * v + c * v ^ 2)
          = (b (u' u v) - b u - deriv b u * (u' u v - u)) * v' u v +
              deriv b u * f u * v * (v' u v - v) +
              deriv b u * (u' u v - (u + f u * v)) * v' u v +
              b u * (v' u v - (v + g u * v ^ 2)) +
              c * ((v' u v - v) * (v' u v + v)) +
              (b u * g u + deriv b u * f u) * v ^ 2 := by ring
        _ = (b (u' u v) - b u - deriv b u * (u' u v - u)) * v' u v +
              deriv b u * f u * v * (v' u v - v) +
              deriv b u * (u' u v - (u + f u * v)) * v' u v +
              b u * (v' u v - (v + g u * v ^ 2)) +
              c * ((v' u v - v) * (v' u v + v)) := by rw [hode_u]; ring
    rw [hy_split]
    have ht1 : |(b (u + Δu) - b u - deriv b u * Δu) * v' u v| ≤
        B₂ * (F₀ + M₁) ^ 2 * (1 + G₀ + M₂) * v ^ 3 := by
      rw [abs_mul]
      have hrem_b : |b (u + Δu) - b u - deriv b u * Δu| ≤ B₂ * (F₀ + M₁) ^ 2 * v ^ 2 := by
        calc |b (u + Δu) - b u - deriv b u * Δu|
            ≤ B₂ * Δu ^ 2 := hB_tay u Δu
          _ = B₂ * |Δu| ^ 2 := by rw [sq_abs]
          _ ≤ B₂ * ((F₀ + M₁) * v) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hΔu_bd 2) hB₂.le
          _ = B₂ * (F₀ + M₁) ^ 2 * v ^ 2 := by ring
      calc |b (u + Δu) - b u - deriv b u * Δu| * |v' u v|
          ≤ (B₂ * (F₀ + M₁) ^ 2 * v ^ 2) * ((1 + G₀ + M₂) * v) :=
            mul_le_mul hrem_b hv'_abs (abs_nonneg _) (by positivity)
        _ = B₂ * (F₀ + M₁) ^ 2 * (1 + G₀ + M₂) * v ^ 3 := by ring
    have ht2 : |deriv b u * f u * v * Δv| ≤ B₁ * F₀ * (G₀ + M₂) * v ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hv_pos]
      calc |deriv b u| * |f u| * v * |Δv|
          ≤ B₁ * F₀ * v * ((G₀ + M₂) * v ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul (hB₁_bd u) (hF₀_bd u) (abs_nonneg _) hB₁.le) hv_pos.le)
              hΔv_bd (abs_nonneg _) (by positivity)
        _ = B₁ * F₀ * (G₀ + M₂) * v ^ 3 := by ring
    have ht3 : |deriv b u * r₁ * v' u v| ≤ B₁ * M₁ * (1 + G₀ + M₂) * v ^ 3 := by
      rw [abs_mul, abs_mul]
      calc |deriv b u| * |r₁| * |v' u v|
          ≤ (B₁ * (M₁ * v ^ 2)) * ((1 + G₀ + M₂) * v) :=
            mul_le_mul (mul_le_mul (hB₁_bd u) hr₁_bd (abs_nonneg _) hB₁.le)
              hv'_abs (abs_nonneg _) (by positivity)
        _ = B₁ * M₁ * (1 + G₀ + M₂) * v ^ 3 := by ring
    have ht4 : |b u * r₂| ≤ B₀ * M₂ * v ^ 3 := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hB₀_bd u) hr₂_bd (abs_nonneg _) hB₀.le
    have ht5 : |c * (Δv * (v' u v + v))| ≤ |c| * (G₀ + M₂) * (2 + G₀ + M₂) * v ^ 3 := by
      rw [abs_mul, abs_mul]
      have hv'_add : |v' u v + v| ≤ (2 + G₀ + M₂) * v := by
        calc |v' u v + v| ≤ |v' u v| + |v| := abs_add_le _ _
          _ = |v' u v| + v := by rw [abs_of_pos hv_pos]
          _ ≤ (1 + G₀ + M₂) * v + v := by linarith
          _ = (2 + G₀ + M₂) * v := by ring
      calc |c| * (|Δv| * |v' u v + v|)
          ≤ |c| * (((G₀ + M₂) * v ^ 2) * ((2 + G₀ + M₂) * v)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hΔv_bd hv'_add (abs_nonneg _) (by positivity)) (abs_nonneg c)
        _ = |c| * (G₀ + M₂) * (2 + G₀ + M₂) * v ^ 3 := by ring
    have hsum_y : |(b (u + Δu) - b u - deriv b u * Δu) * v' u v +
        deriv b u * f u * v * Δv + deriv b u * r₁ * v' u v +
        b u * r₂ + c * (Δv * (v' u v + v))| ≤
        (B₂ * (F₀ + M₁) ^ 2 * (1 + G₀ + M₂) + B₁ * F₀ * (G₀ + M₂) +
          B₁ * M₁ * (1 + G₀ + M₂) + B₀ * M₂ + |c| * (G₀ + M₂) * (2 + G₀ + M₂) + 1) * v ^ 3 := by
      have htri : ∀ z₁ z₂ z₃ z₄ z₅ : ℝ,
          |z₁ + z₂ + z₃ + z₄ + z₅| ≤ |z₁| + |z₂| + |z₃| + |z₄| + |z₅| := fun z₁ z₂ z₃ z₄ z₅ ↦ by
        linarith only [abs_add_le (z₁ + z₂ + z₃ + z₄) z₅, abs_add_le (z₁ + z₂ + z₃) z₄,
          abs_add_le (z₁ + z₂) z₃, abs_add_le z₁ z₂]
      refine (htri _ _ _ _ _).trans ?_
      have hv3_nn : 0 ≤ v ^ 3 := pow_nonneg hv_pos.le 3
      linarith [ht1, ht2, ht3, ht4, ht5]
    calc |(b (u + Δu) - b u - deriv b u * Δu) * v' u v +
          deriv b u * f u * v * Δv + deriv b u * r₁ * v' u v +
          b u * r₂ + c * (Δv * (v' u v + v))|
        ≤ (B₂ * (F₀ + M₁) ^ 2 * (1 + G₀ + M₂) + B₁ * F₀ * (G₀ + M₂) +
            B₁ * M₁ * (1 + G₀ + M₂) + B₀ * M₂ + |c| * (G₀ + M₂) * (2 + G₀ + M₂) + 1) *
            v ^ 3 := hsum_y
      _ ≤ (B₂ * (F₀ + M₁) ^ 2 * (1 + G₀ + M₂) + B₁ * F₀ * (G₀ + M₂) +
            B₁ * M₁ * (1 + G₀ + M₂) + B₀ * M₂ + |c| * (G₀ + M₂) * (2 + G₀ + M₂) + 1) *
            ((2 / b_min) * y u v) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv_pos.le hv_le_y 3) (by positivity)
      _ = C_y * y u v ^ 3 := by dsimp only [C_y]; ring

end Papers.arxiv_2510_08370
