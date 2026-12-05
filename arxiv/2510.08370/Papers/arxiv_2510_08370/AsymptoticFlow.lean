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
public import Papers.arxiv_2510_08370.PonceletFlow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Asymptotic Hamiltonian Flow and Segment Billiard Identities

This module defines the forward flow $\Phi_t$ of the $0$-homogeneous asymptotic Hamiltonian
vector field $X_\gamma(x) = -2 w_\gamma(\alpha) e'(\alpha)$ (`arXiv:2510.08370` Section 4,
lines 414–419 and 850–865) and establishes exact algebraic step identities for segment outer
length billiards alongside tangential chord projections:

- `segmentOuterLengthBilliard_sub_self` and `segmentOuterLengthBilliard_two_sub_self`: exact
  one-step and two-step displacement formulas for the outer length billiard map $G_{PQ}$ on a
  segment $PQ$.
- `SupportOval.asympFlow`: forward circle-invariant flow $\Phi_t$ ($t \ge 0$) of $X_\gamma$,
  together with `SupportOval.norm_asympFlow`, `SupportOval.hasDerivAt_asympFlow`,
  `SupportOval.asympFlow_homog`, and `SupportOval.norm_asympFlow_one_sub_sub_asympField_le`
  ($\|\Phi_1(x) - x - X_\gamma(x)\| \le C_X / \|x\|$).
- `SupportOval.inner_posTangentPt_sub_negTangentPt_ge`: lower bound
  $w_\gamma(\alpha) - 4 D^2 / \|x\| \le \langle x'(x) - x(x), e'(\alpha) \rangle$ on the signed
  tangential chord projection.

## Main declarations

- `segmentOuterLengthBilliard_sub_self`: exact one-step segment billiard displacement.
- `segmentOuterLengthBilliard_two_sub_self`: exact two-step segment billiard displacement.
- `SupportOval.asympFlow`: forward flow $\Phi_t$ of $X_\gamma$.
- `SupportOval.norm_asympFlow_one_sub_sub_asympField_le`: time-$1$ Euler step error bound.
- `SupportOval.inner_posTangentPt_sub_negTangentPt_ge`: lower bound on the signed tangential chord
  projection.

## Source correspondence

- `Fourth_v3.tex` (`arXiv:2510.08370`, Section 4 lines 414–419
  and 850–900).
-/

public section

open Filter Metric Set Topology ConvexBody

namespace Papers.arxiv_2510_08370

/-! ### Exact Algebraic Identities for Segment Outer Length Billiards -/

/-- Exact single-step displacement of the segment outer length billiard map:
$$G_{PQ}(C) - C = \frac{2 s}{s + \langle Q - P, u \rangle} (Q - C),$$
where $s = \mathrm{dist}(C, P) + \mathrm{dist}(C, Q)$ and $u = \mathrm{dist}(C, Q)^{-1}(Q - C)$.
-/
theorem segmentOuterLengthBilliard_sub_self {P Q C : EuclideanSpace ℝ (Fin 2)}
    (hQC : Q ≠ C) (hstrict : dist Q P < dist C P + dist C Q) :
    let s := dist C P + dist C Q
    let u := (dist C Q)⁻¹ • (Q - C)
    0 < s + inner ℝ (Q - P) u ∧
    segmentOuterLengthBilliard P Q C - C = ((2 * s) / (s + inner ℝ (Q - P) u)) • (Q - C) := by
  intro s u
  have hdQ : 0 < dist C Q := dist_pos.mpr (Ne.symm hQC)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hdQ, ← dist_eq_norm,
      dist_comm Q C, inv_mul_cancel₀ hdQ.ne']
  have hQC_eq : Q - C = dist C Q • u := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hdQ.ne', one_smul]
  have hinner_ge : -dist Q P ≤ inner ℝ (Q - P) u := by
    have hcs := abs_real_inner_le_norm (Q - P) u
    rw [hu_norm, mul_one, ← dist_eq_norm] at hcs; linarith [(abs_le.mp hcs).1]
  have hden_pos : 0 < s + inner ℝ (Q - P) u := by linarith
  have hdP_sq : dist C P ^ 2 = dist Q P ^ 2 - 2 * dist C Q * inner ℝ (Q - P) u + dist C Q ^ 2 := by
    rw [dist_eq_norm, show C - P = (Q - P) - (Q - C) by abel, hQC_eq, norm_sub_sq_real,
      inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hdQ, hu_norm, mul_one,
      ← dist_eq_norm]; ring
  have hnum_eq : s ^ 2 - dist Q P ^ 2 = 2 * dist C Q * (s - inner ℝ (Q - P) u) := by
    dsimp only [s]; linear_combination hdP_sq
  have ht_eq : (s ^ 2 - dist Q P ^ 2) / (2 * (s + inner ℝ (Q - P) u)) =
      dist C Q * ((s - inner ℝ (Q - P) u) / (s + inner ℝ (Q - P) u)) := by
    rw [hnum_eq]; field_simp [hden_pos.ne']
  have hcoeff : dist C Q + dist C Q * ((s - inner ℝ (Q - P) u) / (s + inner ℝ (Q - P) u)) =
      dist C Q * ((2 * s) / (s + inner ℝ (Q - P) u)) := by
    field_simp [hden_pos.ne']; ring
  refine ⟨hden_pos, ?_⟩
  rw [segmentOuterLengthBilliard_def, dist_comm Q C, add_sub_right_comm]
  dsimp only [s, u] at ht_eq hcoeff ⊢
  calc Q - C +
        (((dist C P + dist C Q) ^ 2 - dist Q P ^ 2) /
            (2 * (dist C P + dist C Q + inner ℝ (Q - P) ((dist C Q)⁻¹ • (Q - C))))) •
          ((dist C Q)⁻¹ • (Q - C))
      = (1 : ℝ) • (Q - C) +
          (dist C Q * ((s - inner ℝ (Q - P) u) / (s + inner ℝ (Q - P) u))) •
            ((dist C Q)⁻¹ • (Q - C)) := by rw [one_smul, ht_eq]
    _ = (1 + dist C Q * ((s - inner ℝ (Q - P) u) / (s + inner ℝ (Q - P) u)) *
          (dist C Q)⁻¹) • (Q - C) := by rw [smul_smul, ← add_smul]
    _ = ((2 * s) / (s + inner ℝ (Q - P) u)) • (Q - C) := by
          congr 1
          have hden_ne : dist C P + dist C Q + inner ℝ (Q - P) ((dist C Q)⁻¹ • (Q - C)) ≠ 0 :=
            hden_pos.ne'
          dsimp only [s, u]; field_simp [hdQ.ne', hden_ne]; ring

/-- Exact two-step displacement of the segment outer length billiard map on $(b, d)$:
for $y = G_{bd}(x)$ and $w = G_{db}(y)$, writing $\kappa_i = 2 - \delta_i$,
$$w - x = (2 - \delta_2)(b - d) + (\delta_1 + \delta_2 - \delta_1 \delta_2)(d - x).$$ -/
theorem segmentOuterLengthBilliard_two_sub_self {b d x : EuclideanSpace ℝ (Fin 2)}
    (hdx : d ≠ x) (hstrict₁ : dist d b < dist x b + dist x d)
    (hby : b ≠ segmentOuterLengthBilliard b d x)
    (hstrict₂ : dist b d < dist (segmentOuterLengthBilliard b d x) d +
      dist (segmentOuterLengthBilliard b d x) b) :
    let y := segmentOuterLengthBilliard b d x
    let s₁ := dist x b + dist x d
    let u₁ := (dist x d)⁻¹ • (d - x)
    let δ₁ := (2 * inner ℝ (d - b) u₁) / (s₁ + inner ℝ (d - b) u₁)
    let s₂ := dist y d + dist y b
    let u₂ := (dist y b)⁻¹ • (b - y)
    let δ₂ := (2 * inner ℝ (b - d) u₂) / (s₂ + inner ℝ (b - d) u₂)
    segmentOuterLengthBilliard d b y - x =
      (2 - δ₂) • (b - d) + (δ₁ + δ₂ - δ₁ * δ₂) • (d - x) := by
  intro y s₁ u₁ δ₁ s₂ u₂ δ₂
  obtain ⟨hd₁, hy_sub⟩ := segmentOuterLengthBilliard_sub_self hdx hstrict₁
  obtain ⟨hd₂, hw_sub⟩ := segmentOuterLengthBilliard_sub_self hby hstrict₂
  set κ₁ := (2 * s₁) / (s₁ + inner ℝ (d - b) u₁)
  set κ₂ := (2 * s₂) / (s₂ + inner ℝ (b - d) u₂)
  have hκ₁ : κ₁ = 2 - δ₁ := by
    have hd₁_ne : s₁ + inner ℝ (d - b) u₁ ≠ 0 := hd₁.ne'
    dsimp only [κ₁, δ₁]; field_simp [hd₁_ne]; ring
  have hκ₂ : κ₂ = 2 - δ₂ := by
    have hd₂_ne : s₂ + inner ℝ (b - d) u₂ ≠ 0 := hd₂.ne'
    dsimp only [κ₂, δ₂]; field_simp [hd₂_ne]; ring
  have hby_exp : b - y = (b - d) - (y - x) + (d - x) := by abel
  calc segmentOuterLengthBilliard d b y - x
      = (segmentOuterLengthBilliard d b y - y) + (y - x) := by abel
    _ = κ₂ • (b - y) + κ₁ • (d - x) := by rw [hw_sub, hy_sub]
    _ = κ₂ • ((b - d) - κ₁ • (d - x) + (d - x)) + κ₁ • (d - x) := by
          rw [hby_exp, hy_sub]
    _ = κ₂ • (b - d) + (κ₁ + κ₂ - κ₁ * κ₂) • (d - x) := by module
    _ = (2 - δ₂) • (b - d) + (δ₁ + δ₂ - δ₁ * δ₂) • (d - x) := by
          rw [hκ₁, hκ₂]; congr 1; ring_nf

namespace SupportOval

variable (γ : SupportOval)

private lemma mem_body_norm_le_diam {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ planarSupportBody γ.support γ.isPlanarSupportFun) : ‖x‖ ≤ γ.diam := by
  have h0 := interior_subset (zero_mem_interior_planarSupportBody γ.support γ.isPlanarSupportFun)
  rw [γ.diam_def]
  simpa [dist_zero_right] using Metric.dist_le_diam_of_mem
    (planarSupportBody γ.support γ.isPlanarSupportFun).isCompact.isBounded hx h0

private lemma planarUnitVec_complex_arg_unit {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    planarUnitVec (Complex.arg ⟨u 0, u 1⟩) = u := by
  set z : ℂ := ⟨u 0, u 1⟩
  have hznorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have h1 : u 0 * u 0 + u 1 * u 1 = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two] at hsq
      simpa [RCLike.inner_apply, sq] using hsq
    rw [h1, Real.sqrt_one]
  have hzne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hznorm; norm_num at hznorm
  ext i; fin_cases i
  · change planarUnitVec z.arg 0 = u 0
    rw [planarUnitVec_zero_coord, Complex.cos_arg hzne, hznorm, div_one]
  · change planarUnitVec z.arg 1 = u 1
    rw [planarUnitVec_one_coord, Complex.sin_arg, hznorm, div_one]

private lemma exists_polar_unit {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ∃ (α r : ℝ), 0 < r ∧ x = r • planarUnitVec α := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      inv_mul_cancel₀ hr.ne']
  refine ⟨Complex.arg ⟨u 0, u 1⟩, ‖x‖, hr, ?_⟩
  rw [planarUnitVec_complex_arg_unit hu]
  dsimp only [u]
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

private lemma asympField_norm_le_two_diam (x : EuclideanSpace ℝ (Fin 2)) :
    ‖γ.asympField x‖ ≤ 2 * γ.diam := by
  have hD := γ.diam_pos
  by_cases hx : x = 0
  · rw [hx, asympField_zero, norm_zero]; positivity
  · obtain ⟨_, _, hbounds⟩ := γ.exists_asympField_norm_bounds
    exact (hbounds hx).2

/-! ### Asymptotic ODE Flow $\Phi_t$ and Euler Comparison -/

private lemma inner_self_asympField (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x (γ.asympField x) = 0 := by
  by_cases hx : x = 0
  · rw [hx, inner_zero_left]
  · obtain ⟨α, r, hr, rfl⟩ := exists_polar_unit hx
    rw [γ.asympField_smul_planarUnitVec hr α, real_inner_smul_left, real_inner_smul_right,
      inner_planarUnitVec_planarTangentVec, mul_zero, mul_zero]

lemma asympField_lipschitz_unit {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    ‖γ.asympField u₁ - γ.asympField u₂‖ ≤ (12 * γ.diam) * ‖u₁ - u₂‖ := by
  have hD := γ.diam_pos
  by_cases hfar : 1 ≤ ‖u₁ - u₂‖
  · calc ‖γ.asympField u₁ - γ.asympField u₂‖
        ≤ ‖γ.asympField u₁‖ + ‖γ.asympField u₂‖ := norm_sub_le _ _
      _ ≤ 2 * γ.diam + 2 * γ.diam :=
          add_le_add (γ.asympField_norm_le_two_diam u₁) (γ.asympField_norm_le_two_diam u₂)
      _ ≤ (12 * γ.diam) * ‖u₁ - u₂‖ := by nlinarith
  · push Not at hfar
    set α₁ := Complex.arg ⟨u₁ 0, u₁ 1⟩
    set α₂_raw := Complex.arg ⟨u₂ 0, u₂ 1⟩
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    set k : ℤ := ⌊(α₂_raw - α₁ + Real.pi) / (2 * Real.pi)⌋
    set δ := (α₂_raw - α₁) - k * (2 * Real.pi)
    have hk_lo : -Real.pi ≤ δ := by
      dsimp only [δ, k]
      have h1 := Int.floor_le ((α₂_raw - α₁ + Real.pi) / (2 * Real.pi))
      rw [le_div_iff₀ h2pi] at h1
      linarith
    have hk_hi : δ ≤ Real.pi := by
      dsimp only [δ, k]
      have h1 := Int.lt_floor_add_one ((α₂_raw - α₁ + Real.pi) / (2 * Real.pi))
      rw [div_lt_iff₀ h2pi] at h1
      linarith
    set α₂ := α₁ + δ
    have hu₁_eq : planarUnitVec α₁ = u₁ := planarUnitVec_complex_arg_unit hu₁
    have hu₂_eq : planarUnitVec α₂ = u₂ := by
      have hshift := planarUnitVec_periodic.int_mul k α₂
      have hα₂ : α₂ + ↑k * (2 * Real.pi) = α₂_raw := by dsimp only [α₂, δ]; ring
      rw [hα₂, planarUnitVec_complex_arg_unit hu₂] at hshift; exact hshift.symm
    have hX₁ : γ.asympField u₁ = (-2 * γ.stripWidth α₁) • planarTangentVec α₁ := by
      rw [← hu₁_eq, ← one_smul ℝ (planarUnitVec α₁), γ.asympField_smul_planarUnitVec zero_lt_one α₁]
    have hX₂ : γ.asympField u₂ = (-2 * γ.stripWidth α₂) • planarTangentVec α₂ := by
      rw [← hu₂_eq, ← one_smul ℝ (planarUnitVec α₂), γ.asympField_smul_planarUnitVec zero_lt_one α₂]
    have hsin_half : ‖u₁ - u₂‖ = 2 * |Real.sin (δ / 2)| := by
      have hsq : ‖u₁ - u₂‖ ^ 2 = (2 * Real.sin (δ / 2)) ^ 2 := by
        rw [← hu₁_eq, ← hu₂_eq, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
          inner_sub_right, inner_planarUnitVec_planarUnitVec, inner_planarUnitVec_planarUnitVec,
          inner_planarUnitVec_planarUnitVec, inner_planarUnitVec_planarUnitVec,
          sub_self, Real.cos_zero,
          show α₁ - α₂ = -δ by dsimp only [α₂]; ring,
          show α₂ - α₁ = δ by dsimp only [α₂]; ring,
          show α₂ - α₂ = 0 by ring, Real.cos_zero, Real.cos_neg]
        have hc := Real.cos_two_mul (δ / 2); have hs := Real.sin_sq_add_cos_sq (δ / 2)
        rw [show 2 * (δ / 2) = δ by ring] at hc; linarith
      have h1 : 0 ≤ 2 * |Real.sin (δ / 2)| := by positivity
      nlinarith [norm_nonneg (u₁ - u₂), sq_abs (Real.sin (δ / 2))]
    have hδ_le : |δ| ≤ 2 * ‖u₁ - u₂‖ := by
      have hhalf_lo : -(Real.pi / 2) ≤ δ / 2 := by linarith
      have hhalf_hi : δ / 2 ≤ Real.pi / 2 := by linarith
      have hsin_lt : |Real.sin (δ / 2)| < 1 / 2 := by linarith
      have h1 : |δ / 2| ≤ 2 * |Real.sin (δ / 2)| := by
        have hnonneg : ∀ y : ℝ, 0 ≤ y → y ≤ Real.pi / 2 → Real.sin y < 1 / 2 →
            y ≤ 2 * Real.sin y := by
          intro y hy0 hypi hsy
          have hy_lt : y < Real.pi / 3 := by
            by_contra hge; push Not at hge
            have hsin_ge : Real.sqrt 3 / 2 ≤ Real.sin y := by
              rw [← Real.sin_pi_div_three]
              exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hypi hge
            have hsqrt3 : 1 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
            linarith
          have hf_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ 2 * Real.sin s - s) (2 * Real.cos t - 1) t :=
            fun t ↦ by
              convert ((Real.hasDerivAt_sin t).const_mul (2 : ℝ)).sub (hasDerivAt_id t) using 1
              ext s; simp
          have hf_mono : MonotoneOn (fun s ↦ 2 * Real.sin s - s) (Icc 0 (Real.pi / 3)) := by
            refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (Real.pi / 3))
              (Differentiable.continuous fun t ↦ (hf_deriv t).differentiableAt).continuousOn
              (fun t _ ↦ (hf_deriv t).hasDerivWithinAt) ?_
            intro t ht; rw [interior_Icc] at ht
            have hcos : 1 / 2 ≤ Real.cos t := by
              rw [← Real.cos_pi_div_three]
              exact Real.cos_le_cos_of_nonneg_of_le_pi ht.1.le (by linarith [Real.pi_pos]) ht.2.le
            linarith
          have hle := hf_mono ⟨le_rfl, by positivity⟩ ⟨hy0, hy_lt.le⟩ hy0
          simp only [Real.sin_zero, mul_zero, sub_zero] at hle; linarith
        rcases le_total 0 (δ / 2) with hp | hn
        · rw [abs_of_nonneg hp,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp (by linarith [Real.pi_pos]))]
          exact hnonneg (δ / 2) hp hhalf_hi (by
            rwa [abs_of_nonneg
              (Real.sin_nonneg_of_nonneg_of_le_pi hp (by linarith [Real.pi_pos]))] at hsin_lt)
        · rw [abs_of_nonpos hn, ← abs_neg, ← Real.sin_neg]
          have hp' : 0 ≤ -(δ / 2) := by linarith
          rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp' (by linarith [Real.pi_pos]))]
          exact hnonneg (-(δ / 2)) hp' (by linarith) (by
            rw [← abs_neg, ← Real.sin_neg, abs_of_nonneg
              (Real.sin_nonneg_of_nonneg_of_le_pi hp' (by linarith [Real.pi_pos]))] at hsin_lt
            exact hsin_lt)
      calc |δ| = 2 * |δ / 2| := by
            calc |δ| = |2 * (δ / 2)| := by ring_nf
              _ = 2 * |δ / 2| := by rw [abs_mul, abs_of_pos (by norm_num)]
        _ ≤ 2 * ‖u₁ - u₂‖ := by linarith
    have hw_diff : |γ.stripWidth α₁ - γ.stripWidth α₂| ≤ 2 * γ.diam * |δ| := by
      rw [γ.stripWidth_eq, γ.stripWidth_eq]
      have hlip : ∀ θ η : ℝ, |γ.support θ - γ.support η| ≤ γ.diam * |θ - η| := by
        intro θ η
        have hd : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt γ.support (deriv γ.support t) univ t :=
          fun t _ ↦
            ((γ.contDiff_support.of_le (by norm_num)).differentiable one_ne_zero t).hasDerivAt
              |>.hasDerivWithinAt
        have hb : ∀ t ∈ (univ : Set ℝ), ‖deriv γ.support t‖ ≤ γ.diam := fun t _ ↦ by
          rw [Real.norm_eq_abs]
          have hn := γ.mem_body_norm_le_diam
            (planarSupportCurve_mem_planarSupportBody γ.isPlanarSupportFun t)
          have hsq := norm_sq_planarSupportCurve γ.support t
          have hsq2 : ‖planarSupportCurve γ.support t‖ ^ 2 ≤ γ.diam ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hn 2
          nlinarith [sq_abs (deriv γ.support t), abs_nonneg (deriv γ.support t), γ.diam_pos]
        simpa [Real.norm_eq_abs] using
          Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb convex_univ
            (mem_univ η) (mem_univ θ)
      have h1 := hlip (α₁ + Real.pi / 2) (α₂ + Real.pi / 2)
      have h2 := hlip (α₁ - Real.pi / 2) (α₂ - Real.pi / 2)
      rw [show α₁ + Real.pi / 2 - (α₂ + Real.pi / 2) = -δ by dsimp only [α₂]; ring,
        abs_neg] at h1
      rw [show α₁ - Real.pi / 2 - (α₂ - Real.pi / 2) = -δ by dsimp only [α₂]; ring,
        abs_neg] at h2
      calc |γ.support (α₁ + Real.pi / 2) + γ.support (α₁ - Real.pi / 2) -
              (γ.support (α₂ + Real.pi / 2) + γ.support (α₂ - Real.pi / 2))|
          = |(γ.support (α₁ + Real.pi / 2) - γ.support (α₂ + Real.pi / 2)) +
              (γ.support (α₁ - Real.pi / 2) - γ.support (α₂ - Real.pi / 2))| := by ring_nf
        _ ≤ |γ.support (α₁ + Real.pi / 2) - γ.support (α₂ + Real.pi / 2)| +
              |γ.support (α₁ - Real.pi / 2) - γ.support (α₂ - Real.pi / 2)| := abs_add_le _ _
        _ ≤ 2 * γ.diam * |δ| := by linarith
    have htan_diff : ‖planarTangentVec α₁ - planarTangentVec α₂‖ = ‖u₁ - u₂‖ := by
      have hrot : ∀ θ : ℝ, planarTangentVec θ = rot90 (planarUnitVec θ) := by
        intro θ
        ext i; fin_cases i
        · change (planarTangentVec θ) 0 = (rot90 (planarUnitVec θ)) 0
          rw [rot90_zero_coord, planarTangentVec_zero_coord, planarUnitVec_one_coord]
        · change (planarTangentVec θ) 1 = (rot90 (planarUnitVec θ)) 1
          rw [rot90_one_coord, planarTangentVec_one_coord, planarUnitVec_zero_coord]
      rw [hrot α₁, hrot α₂, hu₁_eq, hu₂_eq, ← rot90_sub, norm_rot90]
    have hw₂_le : γ.stripWidth α₂ ≤ γ.diam := γ.stripWidth_le_diam α₂
    rw [hX₁, hX₂]
    have hsplit : (-2 * γ.stripWidth α₁) • planarTangentVec α₁ -
        (-2 * γ.stripWidth α₂) • planarTangentVec α₂ =
        (-2 * (γ.stripWidth α₁ - γ.stripWidth α₂)) • planarTangentVec α₁ +
        (-2 * γ.stripWidth α₂) • (planarTangentVec α₁ - planarTangentVec α₂) := by module
    rw [hsplit]
    calc ‖(-2 * (γ.stripWidth α₁ - γ.stripWidth α₂)) • planarTangentVec α₁ +
            (-2 * γ.stripWidth α₂) • (planarTangentVec α₁ - planarTangentVec α₂)‖
        ≤ ‖(-2 * (γ.stripWidth α₁ - γ.stripWidth α₂)) • planarTangentVec α₁‖ +
            ‖(-2 * γ.stripWidth α₂) • (planarTangentVec α₁ - planarTangentVec α₂)‖ :=
          norm_add_le _ _
      _ = 2 * |γ.stripWidth α₁ - γ.stripWidth α₂| +
            2 * γ.stripWidth α₂ * ‖u₁ - u₂‖ := by
          rw [norm_smul, norm_smul, norm_planarTangentVec, mul_one, htan_diff,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_neg (by norm_num : (-2 : ℝ) < 0),
            abs_of_pos (γ.stripWidth_pos α₂)]
          ring
      _ ≤ 2 * (2 * γ.diam * (2 * ‖u₁ - u₂‖)) + 2 * γ.diam * ‖u₁ - u₂‖ := by
          have h1 : |γ.stripWidth α₁ - γ.stripWidth α₂| ≤ 2 * γ.diam * (2 * ‖u₁ - u₂‖) :=
            hw_diff.trans (mul_le_mul_of_nonneg_left hδ_le (by positivity))
          have h2 : 2 * γ.stripWidth α₂ * ‖u₁ - u₂‖ ≤ 2 * γ.diam * ‖u₁ - u₂‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          linarith
      _ = (10 * γ.diam) * ‖u₁ - u₂‖ := by ring
      _ ≤ (12 * γ.diam) * ‖u₁ - u₂‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- Forward flow $\Phi_t$ ($t \ge 0$) of the homogeneous degree-zero asymptotic vector field
$X_\gamma(x) = -2 w_\gamma(\alpha) e'(\alpha)$ (`Fourth_v3.tex` Section 4). -/
noncomputable def asympFlow (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  sphereFlow γ.asympField t x

/-- Definitional unfolding of `asympFlow`. -/
theorem asympFlow_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    γ.asympFlow t x = sphereFlow γ.asympField t x := (rfl)

/-- Value of `asympFlow` at the origin. -/
@[simp]
theorem asympFlow_zero (t : ℝ) : γ.asympFlow t 0 = 0 :=
  sphereFlow_zero_pt γ.asympField t

/-- Initial condition `asympFlow 0 x = x`. -/
@[simp]
theorem asympFlow_zero_time (x : EuclideanSpace ℝ (Fin 2)) : γ.asympFlow 0 x = x :=
  sphereFlow_zero_time (γ.contDiffOn_asympField.of_le one_le_two)
    (fun x _ ↦ γ.inner_self_asympField x) x

/-- Circle invariance `‖asympFlow t x‖ = ‖x‖` for $t \ge 0$. -/
theorem norm_asympFlow {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖γ.asympFlow t x‖ = ‖x‖ :=
  norm_sphereFlow (γ.contDiffOn_asympField.of_le one_le_two)
    (fun x _ ↦ γ.inner_self_asympField x) ht x

/-- ODE derivative $\frac{d}{dt}\Phi_t(x) = X_\gamma(\Phi_t(x))$ for $t \ge 0$ and $x \neq 0$. -/
theorem hasDerivAt_asympFlow {t : ℝ} (ht : 0 ≤ t) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasDerivAt (fun s ↦ γ.asympFlow s x) (γ.asympField (γ.asympFlow t x)) t :=
  hasDerivAt_sphereFlow (γ.contDiffOn_asympField.of_le one_le_two)
    (fun x _ ↦ γ.inner_self_asympField x) ht hx

/-- Homothety scaling $\Phi_t(c x) = c \, \Phi_{t/c}(x)$ for $c > 0$ and $t \ge 0$. -/
theorem asympFlow_homog {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 2)) :
    γ.asympFlow t (c • x) = c • γ.asympFlow (t / c) x :=
  sphereFlow_homog (γ.contDiffOn_asympField.of_le one_le_two)
    (fun x _ ↦ γ.inner_self_asympField x) (fun hc' y ↦ γ.asympField_homog_zero hc' y) hc ht x

/-- Time-$1$ Euler approximation $\|\Phi_1(x) - x - X_\gamma(x)\| \le C_X / \|x\|$ for all
$x \neq 0$ (`Fourth_v3.tex` line 861). -/
theorem norm_asympFlow_one_sub_sub_asympField_le :
    ∃ C_X > 0, ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ≠ 0 →
      ‖γ.asympFlow 1 x - x - γ.asympField x‖ ≤ C_X / ‖x‖ := by
  have hD := γ.diam_pos
  refine ⟨24 * γ.diam ^ 2, by positivity, fun {x} hx ↦ ?_⟩
  have hmain := norm_sphereFlow_one_sub_sub_field_le (γ.contDiffOn_asympField.of_le one_le_two)
    (fun y _ ↦ γ.inner_self_asympField y) (fun hc y ↦ γ.asympField_homog_zero hc y)
    (by positivity : 0 ≤ 2 * γ.diam) (by positivity : 0 ≤ 12 * γ.diam)
    (fun y _ ↦ γ.asympField_norm_le_two_diam y)
    (fun u₁ u₂ hu₁ hu₂ ↦ γ.asympField_lipschitz_unit hu₁ hu₂) hx
  rw [asympFlow_def]
  calc ‖sphereFlow γ.asympField 1 x - x - γ.asympField x‖
      ≤ (12 * γ.diam * (2 * γ.diam)) / ‖x‖ := hmain
    _ = (24 * γ.diam ^ 2) / ‖x‖ := by ring

/-- Lower bound $w_\gamma(\alpha) - 4 D^2 / \|x\| \le \langle x'(x) - x(x), e'(\alpha) \rangle$ on
the signed tangential chord projection for $\|x\| \ge 40 D$. -/
theorem inner_posTangentPt_sub_negTangentPt_ge {x : EuclideanSpace ℝ (Fin 2)}
    (hr : 40 * γ.diam ≤ ‖x‖) :
    let α : ℝ := ({ re := x.ofLp 0, im := x.ofLp 1 : ℂ }).arg
    γ.stripWidth α - 4 * γ.diam ^ 2 / ‖x‖ ≤
      inner ℝ (γ.posTangentPt x - γ.negTangentPt x) (planarTangentVec α) := by
  intro α
  have hD := γ.diam_pos
  have hxn : 0 < ‖x‖ := by linarith
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hxn
  have hx_out : x ∉ planarSupportBody γ.support γ.isPlanarSupportFun :=
    γ.not_mem_body_of_diam_lt_norm (by linarith)
  have hx_polar : ‖x‖ • planarUnitVec α = x := by
    set u := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxn),
        inv_mul_cancel₀ hxn.ne']
    have harg : α = Complex.arg ⟨u 0, u 1⟩ := by
      dsimp only [α, u]
      have hpos : 0 < ‖x‖⁻¹ := inv_pos.mpr hxn
      have hz_eq : (⟨(‖x‖⁻¹ • x) 0, (‖x‖⁻¹ • x) 1⟩ : ℂ) =
          (‖x‖⁻¹ : ℝ) * (⟨x.ofLp 0, x.ofLp 1⟩ : ℂ) := by
        apply Complex.ext <;> simp [PiLp.smul_apply, smul_eq_mul]
      rw [hz_eq, Complex.arg_real_mul _ hpos]
    rw [harg, planarUnitVec_complex_arg_unit hu]
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
  have hsupp_le : ∀ θ : ℝ, γ.support θ ≤ γ.diam := by
    intro θ
    have h1 := abs_real_inner_le_norm (planarSupportCurve γ.support θ) (planarUnitVec θ)
    rw [inner_planarSupportCurve_planarUnitVec, norm_planarUnitVec, mul_one] at h1
    have h2 : ‖planarSupportCurve γ.support θ‖ ≤ γ.diam :=
      γ.mem_body_norm_le_diam (planarSupportCurve_mem_planarSupportBody γ.isPlanarSupportFun θ)
    linarith [(abs_le.mp h1).2, h2]
  have hderiv_le : ∀ θ : ℝ, |deriv γ.support θ| ≤ γ.diam := by
    intro θ
    have h1 := abs_real_inner_le_norm (planarSupportCurve γ.support θ) (planarTangentVec θ)
    rw [γ.inner_planarSupportCurve_planarTangentVec, norm_planarTangentVec, mul_one] at h1
    have h2 : ‖planarSupportCurve γ.support θ‖ ≤ γ.diam :=
      γ.mem_body_norm_le_diam (planarSupportCurve_mem_planarSupportBody γ.isPlanarSupportFun θ)
    exact h1.trans h2
  have hvec_decom : ∀ θ : ℝ, planarUnitVec θ =
      Real.cos (θ - α) • planarUnitVec α + Real.sin (θ - α) • planarTangentVec α := by
    intro θ
    ext i; fin_cases i
    · change (planarUnitVec θ) 0 =
        Real.cos (θ - α) * (planarUnitVec α) 0 + Real.sin (θ - α) * (planarTangentVec α) 0
      rw [planarUnitVec_zero_coord, planarUnitVec_zero_coord, planarTangentVec_zero_coord,
        Real.cos_sub, Real.sin_sub]
      linear_combination -Real.cos θ * Real.cos_sq_add_sin_sq α
    · change (planarUnitVec θ) 1 =
        Real.cos (θ - α) * (planarUnitVec α) 1 + Real.sin (θ - α) * (planarTangentVec α) 1
      rw [planarUnitVec_one_coord, planarUnitVec_one_coord, planarTangentVec_one_coord,
        Real.cos_sub, Real.sin_sub]
      linear_combination -Real.sin θ * Real.cos_sq_add_sin_sq α
  have hd_lb : γ.support (α + Real.pi / 2) - 2 * γ.diam ^ 2 / ‖x‖ ≤
      inner ℝ (γ.posTangentPt x) (planarTangentVec α) := by
    set d := γ.posTangentPt x
    set θ₂ := γ.posTangentAngle x
    set qp := planarSupportCurve γ.support (α + Real.pi / 2)
    have hcos2 : ‖x‖ * Real.cos (θ₂ - α) = γ.support θ₂ := by
      have h5 : inner ℝ x (planarUnitVec θ₂) = ‖x‖ * Real.cos (θ₂ - α) := by
        nth_rw 1 [← hx_polar]
        rw [real_inner_smul_left, inner_planarUnitVec_planarUnitVec,
          show α - θ₂ = -(θ₂ - α) by ring, Real.cos_neg]
      linarith [(γ.posTangentAngle_spec hx_out).2.1]
    have hsin2 : ‖x‖ * Real.sin (α - θ₂) = inner ℝ x (planarTangentVec θ₂) := by
      nth_rw 2 [← hx_polar]
      rw [real_inner_smul_left, real_inner_comm, inner_planarTangentVec_planarUnitVec]
    have hcos2_le : Real.cos (θ₂ - α) ≤ γ.diam / ‖x‖ := by
      rw [le_div_iff₀ hxn, mul_comm]; linarith [hsupp_le θ₂]
    have hcos2_pos : 0 < Real.cos (θ₂ - α) := by
      nlinarith only [hcos2, hxn, γ.support_pos θ₂]
    have hsq := Real.sin_sq_add_cos_sq (α - θ₂)
    have hcos_sq : Real.cos (α - θ₂) ^ 2 < 1 / 16 := by
      rw [show α - θ₂ = -(θ₂ - α) by ring, Real.cos_neg]
      have h1 : Real.cos (θ₂ - α) < 1 / 4 := by
        linarith [show γ.diam / ‖x‖ < 1 / 4 by rw [div_lt_iff₀ hxn]; linarith]
      nlinarith only [h1, hcos2_pos]
    have hsin2_neg : Real.sin (α - θ₂) < 0 := by
      have hspec := (γ.posTangentAngle_spec hx_out).2.2
      rw [inner_sub_left, posTangentPt_def, γ.inner_planarSupportCurve_planarTangentVec] at hspec
      dsimp only [θ₂] at hsin2 ⊢
      have hd_hi := (abs_le.mp (hderiv_le (γ.posTangentAngle x))).2
      have hsin_lt_q : Real.sin (α - γ.posTangentAngle x) < 1 / 4 := by
        have hlt1 : ‖x‖ * Real.sin (α - γ.posTangentAngle x) < (1 / 4 : ℝ) * ‖x‖ := by
          linarith
        nlinarith only [hlt1, hxn]
      dsimp only [θ₂] at hsq hcos_sq
      nlinarith only [hsq, hcos_sq, hsin_lt_q]
    have hsin_gt : 1 / 2 < Real.sin (θ₂ - α) := by
      have hlt : Real.sin (α - θ₂) < -(1 / 2) := by nlinarith only [hsq, hcos_sq, hsin2_neg]
      rw [show θ₂ - α = -(α - θ₂) by ring, Real.sin_neg]; linarith
    have hsupp_ineq : 0 ≤ inner ℝ (d - qp) (planarUnitVec θ₂) := by
      rw [inner_sub_left]
      have hd_in : inner ℝ d (planarUnitVec θ₂) = γ.support θ₂ := by
        dsimp only [d, θ₂]; rw [posTangentPt_def]; exact inner_planarSupportCurve_planarUnitVec _ _
      have hqp_le : inner ℝ qp (planarUnitVec θ₂) ≤ γ.support θ₂ :=
        inner_planarSupportCurve_le γ.isPlanarSupportFun (α + Real.pi / 2) θ₂
      linarith
    rw [hvec_decom θ₂, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      at hsupp_ineq
    have hd_qp_diam : ‖d - qp‖ ≤ γ.diam := by
      rw [← dist_eq_norm, γ.diam_def]
      exact Metric.dist_le_diam_of_mem
        (planarSupportBody γ.support γ.isPlanarSupportFun).isCompact.isBounded
        (by dsimp only [d]; rw [posTangentPt_def]
            exact planarSupportCurve_mem_planarSupportBody γ.isPlanarSupportFun _)
        (planarSupportCurve_mem_planarSupportBody γ.isPlanarSupportFun _)
    have h1 : inner ℝ (d - qp) (planarUnitVec α) ≤ γ.diam := by
      calc inner ℝ (d - qp) (planarUnitVec α) ≤ |inner ℝ (d - qp) (planarUnitVec α)| :=
            le_abs_self _
        _ ≤ ‖d - qp‖ * ‖planarUnitVec α‖ := abs_real_inner_le_norm _ _
        _ ≤ γ.diam := by rw [norm_planarUnitVec, mul_one]; exact hd_qp_diam
    have hprod1 : Real.cos (θ₂ - α) * inner ℝ (d - qp) (planarUnitVec α) ≤
        γ.diam ^ 2 / ‖x‖ := by
      calc Real.cos (θ₂ - α) * inner ℝ (d - qp) (planarUnitVec α)
          ≤ Real.cos (θ₂ - α) * γ.diam := mul_le_mul_of_nonneg_left h1 hcos2_pos.le
        _ ≤ (γ.diam / ‖x‖) * γ.diam := mul_le_mul_of_nonneg_right hcos2_le hD.le
        _ = γ.diam ^ 2 / ‖x‖ := by ring
    have h2 : -(2 * γ.diam ^ 2 / ‖x‖) ≤ inner ℝ (d - qp) (planarTangentVec α) := by
      by_cases hsign : 0 ≤ inner ℝ (d - qp) (planarTangentVec α)
      · have hnonneg : 0 ≤ 2 * γ.diam ^ 2 / ‖x‖ := by positivity
        linarith
      · push Not at hsign
        have hpos_neg : 0 < -inner ℝ (d - qp) (planarTangentVec α) := by linarith
        have hsin_prod : (1 / 2 : ℝ) * (-inner ℝ (d - qp) (planarTangentVec α)) ≤
            -(Real.sin (θ₂ - α) * inner ℝ (d - qp) (planarTangentVec α)) := by
          nlinarith only [hsin_gt, hpos_neg]
        have hbound_half : (1 / 2 : ℝ) * (-inner ℝ (d - qp) (planarTangentVec α)) ≤
            γ.diam ^ 2 / ‖x‖ := by
          calc (1 / 2 : ℝ) * (-inner ℝ (d - qp) (planarTangentVec α))
              ≤ -(Real.sin (θ₂ - α) * inner ℝ (d - qp) (planarTangentVec α)) := hsin_prod
            _ ≤ Real.cos (θ₂ - α) * inner ℝ (d - qp) (planarUnitVec α) := by linarith [hsupp_ineq]
            _ ≤ γ.diam ^ 2 / ‖x‖ := hprod1
        have h2eq : 2 * γ.diam ^ 2 / ‖x‖ = 2 * (γ.diam ^ 2 / ‖x‖) := by ring
        linarith only [hbound_half, h2eq]
    have hqp_tan : inner ℝ qp (planarTangentVec α) = γ.support (α + Real.pi / 2) := by
      rw [← planarUnitVec_add_pi_div_two]
      exact inner_planarSupportCurve_planarUnitVec _ _
    rw [inner_sub_left, hqp_tan] at h2; linarith
  have hp_ub : inner ℝ (γ.negTangentPt x) (planarTangentVec α) ≤
      -γ.support (α - Real.pi / 2) + 2 * γ.diam ^ 2 / ‖x‖ := by
    set p := γ.negTangentPt x
    set θ₁ := γ.negTangentAngle x
    set qm := planarSupportCurve γ.support (α - Real.pi / 2)
    have hcos1 : ‖x‖ * Real.cos (θ₁ - α) = γ.support θ₁ := by
      have h5 : inner ℝ x (planarUnitVec θ₁) = ‖x‖ * Real.cos (θ₁ - α) := by
        nth_rw 1 [← hx_polar]
        rw [real_inner_smul_left, inner_planarUnitVec_planarUnitVec,
          show α - θ₁ = -(θ₁ - α) by ring, Real.cos_neg]
      linarith [(γ.negTangentAngle_spec hx_out).2.1]
    have hsin1 : ‖x‖ * Real.sin (α - θ₁) = inner ℝ x (planarTangentVec θ₁) := by
      nth_rw 2 [← hx_polar]
      rw [real_inner_smul_left, real_inner_comm, inner_planarTangentVec_planarUnitVec]
    have hsin1_gt_neg : -(1 / 4 : ℝ) < Real.sin (α - θ₁) := by
      have hspec := (γ.negTangentAngle_spec hx_out).2.2
      rw [inner_sub_left, negTangentPt_def, γ.inner_planarSupportCurve_planarTangentVec] at hspec
      dsimp only [θ₁] at hsin1 ⊢
      have hd_lo := (abs_le.mp (hderiv_le (γ.negTangentAngle x))).1
      have h1 : -γ.diam < ‖x‖ * Real.sin (α - γ.negTangentAngle x) := by
        nlinarith [hsin1, hspec, hd_lo]
      have h2 : γ.diam / ‖x‖ < 1 / 4 := by rw [div_lt_iff₀ hxn]; linarith
      have h3 : -(1 / 4 : ℝ) * ‖x‖ < -γ.diam := by
        have hmul := (div_lt_iff₀ hxn).mp h2
        linarith
      nlinarith only [h1, h3, hxn]
    have hcos1_le : Real.cos (θ₁ - α) ≤ γ.diam / ‖x‖ := by
      rw [le_div_iff₀ hxn, mul_comm]; linarith [hsupp_le θ₁]
    have hcos1_pos : 0 < Real.cos (θ₁ - α) := by
      nlinarith only [hcos1, hxn, γ.support_pos θ₁]
    have hsq := Real.sin_sq_add_cos_sq (α - θ₁)
    have hcos_sq : Real.cos (α - θ₁) ^ 2 < 1 / 16 := by
      rw [show α - θ₁ = -(θ₁ - α) by ring, Real.cos_neg]
      have h1 : Real.cos (θ₁ - α) < 1 / 4 := by
        linarith [show γ.diam / ‖x‖ < 1 / 4 by rw [div_lt_iff₀ hxn]; linarith]
      nlinarith only [h1, hcos1_pos]
    have hsin_lt : Real.sin (θ₁ - α) < -(1 / 2) := by
      have hgt : 1 / 2 < Real.sin (α - θ₁) := by nlinarith only [hsq, hcos_sq, hsin1_gt_neg]
      rw [show θ₁ - α = -(α - θ₁) by ring, Real.sin_neg]; linarith
    have hsupp_ineq : 0 ≤ inner ℝ (p - qm) (planarUnitVec θ₁) := by
      rw [inner_sub_left]
      have hp_in : inner ℝ p (planarUnitVec θ₁) = γ.support θ₁ := by
        dsimp only [p, θ₁]; rw [negTangentPt_def]; exact inner_planarSupportCurve_planarUnitVec _ _
      have hqm_le : inner ℝ qm (planarUnitVec θ₁) ≤ γ.support θ₁ :=
        inner_planarSupportCurve_le γ.isPlanarSupportFun (α - Real.pi / 2) θ₁
      linarith
    rw [hvec_decom θ₁, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      at hsupp_ineq
    have hp_qm_diam : ‖p - qm‖ ≤ γ.diam := by
      rw [← dist_eq_norm, γ.diam_def]
      exact Metric.dist_le_diam_of_mem
        (planarSupportBody γ.support γ.isPlanarSupportFun).isCompact.isBounded
        (by dsimp only [p]; rw [negTangentPt_def]
            exact planarSupportCurve_mem_planarSupportBody γ.isPlanarSupportFun _)
        (planarSupportCurve_mem_planarSupportBody γ.isPlanarSupportFun _)
    have h1 : inner ℝ (p - qm) (planarUnitVec α) ≤ γ.diam := by
      calc inner ℝ (p - qm) (planarUnitVec α)
          ≤ |inner ℝ (p - qm) (planarUnitVec α)| := le_abs_self _
        _ ≤ ‖p - qm‖ * ‖planarUnitVec α‖ := abs_real_inner_le_norm _ _
        _ ≤ γ.diam := by rw [norm_planarUnitVec, mul_one]; exact hp_qm_diam
    have hprod1 : Real.cos (θ₁ - α) * inner ℝ (p - qm) (planarUnitVec α) ≤
        γ.diam ^ 2 / ‖x‖ := by
      calc Real.cos (θ₁ - α) * inner ℝ (p - qm) (planarUnitVec α)
          ≤ Real.cos (θ₁ - α) * γ.diam := mul_le_mul_of_nonneg_left h1 hcos1_pos.le
        _ ≤ (γ.diam / ‖x‖) * γ.diam := mul_le_mul_of_nonneg_right hcos1_le hD.le
        _ = γ.diam ^ 2 / ‖x‖ := by ring
    have h2 : inner ℝ (p - qm) (planarTangentVec α) ≤ 2 * γ.diam ^ 2 / ‖x‖ := by
      by_cases hsign : inner ℝ (p - qm) (planarTangentVec α) ≤ 0
      · have hnonneg : 0 ≤ 2 * γ.diam ^ 2 / ‖x‖ := by positivity
        linarith
      · push Not at hsign
        have hsin_prod : (1 / 2 : ℝ) * inner ℝ (p - qm) (planarTangentVec α) ≤
            -(Real.sin (θ₁ - α) * inner ℝ (p - qm) (planarTangentVec α)) := by
          nlinarith only [hsin_lt, hsign]
        have hbound_half : (1 / 2 : ℝ) * inner ℝ (p - qm) (planarTangentVec α) ≤
            γ.diam ^ 2 / ‖x‖ := by
          calc (1 / 2 : ℝ) * inner ℝ (p - qm) (planarTangentVec α)
              ≤ -(Real.sin (θ₁ - α) * inner ℝ (p - qm) (planarTangentVec α)) := hsin_prod
            _ ≤ Real.cos (θ₁ - α) * inner ℝ (p - qm) (planarUnitVec α) := by linarith [hsupp_ineq]
            _ ≤ γ.diam ^ 2 / ‖x‖ := hprod1
        have h2eq : 2 * γ.diam ^ 2 / ‖x‖ = 2 * (γ.diam ^ 2 / ‖x‖) := by ring
        linarith only [hbound_half, h2eq]
    have htan_eq : planarTangentVec α = -planarUnitVec (α - Real.pi / 2) := by
      ext i; fin_cases i
      · change (planarTangentVec α) 0 = -(planarUnitVec (α - Real.pi / 2)) 0
        rw [planarTangentVec_zero_coord, planarUnitVec_zero_coord, Real.cos_sub_pi_div_two]
      · change (planarTangentVec α) 1 = -(planarUnitVec (α - Real.pi / 2)) 1
        rw [planarTangentVec_one_coord, planarUnitVec_one_coord, Real.sin_sub_pi_div_two, neg_neg]
    have hqm_tan : inner ℝ qm (planarTangentVec α) = -γ.support (α - Real.pi / 2) := by
      rw [htan_eq, inner_neg_right, inner_planarSupportCurve_planarUnitVec]
    rw [inner_sub_left, hqm_tan] at h2; linarith
  have h4eq : 4 * γ.diam ^ 2 / ‖x‖ = 2 * (2 * γ.diam ^ 2 / ‖x‖) := by ring
  rw [inner_sub_left, γ.stripWidth_eq]
  linarith [hd_lb, hp_ub, h4eq]

end SupportOval

end Papers.arxiv_2510_08370
