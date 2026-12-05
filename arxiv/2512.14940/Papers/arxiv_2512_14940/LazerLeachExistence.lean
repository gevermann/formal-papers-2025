module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Korman, Yi Li, "Nonlinear
   oscillators at resonance with periodic forcing", arXiv:2512.14940,
   https://arxiv.org/abs/2512.14940v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ResonantOscillator.PeriodicGreen
public import PaperLib.Analysis.ODE.ResonantOscillator.ResonantComplement
public import Papers.arxiv_2512_14940.NecessityAndUnboundedness

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# The Lazer–Leach Existence and Necessity Theorem (Theorem 1.1)

This module formalizes Theorem 1.1 (Sec. 1, originally proved by A. C. Lazer and D. E. Leach,
*Ann. Mat. Pura Appl.* **82** (1969), 49–68) from Philip Korman and Yi Li,
*"Nonlinear oscillators at resonance with periodic forcing"* (`arXiv:2512.14940v1`,
*Quarterly of Applied Mathematics* 2025, Vol. 83, No. 3, 573–579): for `n ≥ 1`, continuous
`2π`-periodic `e`, and continuous `g` satisfying `g(-∞) < g(x) < g(+∞)` (`\lbl{2.1}`), the
condition `√(A_n^2 + B_n^2) < 2(g(+∞) - g(-∞))` is both necessary and sufficient for the
existence of a `2π`-periodic classical solution of the undamped forced oscillator
`x'' + g(x) + n^2 x = e(t)` (`\lbl{1a}`).

Necessity follows from Proposition 4 (`\lbl{prop:2}`) at `f = 0`, while sufficiency is proved
unconditionally under standard Lean axioms via Leray–Schauder continuation
(`TauCeti.leraySchauderFixedPoint_closedBall`) on `C(AddCircle (2 * Real.pi), ℝ)` using the
shifted periodic Green inverse `ODE.periodicShiftedHarmonicInv`, uniform resonant-complement
bounds (`ODE.abs_resonantCompl_le_of_shifted_ode`), and the large-amplitude trigonometric
asymptotic lower bound (`ODE.exists_large_amp_integral_mul_cos_ge`).

## Main declarations

- `Papers.arxiv_2512_14940.uniformContinuous_of_tendsto_atBot_atTop`: uniform continuity on `ℝ`
  of any continuous function possessing finite limits at `-∞` and `+∞`.
- `Papers.arxiv_2512_14940.integral_resonantCompl_mul_cos_sub_eq_zero`,
  `Papers.arxiv_2512_14940.integral_cos_sub_sq_two_pi`: orthogonality of `ODE.resonantCompl` to
  shifted harmonics `cos(nt - φ)` and `L²(0, 2π)` normalization of `cos(nt - φ)`.
- `Papers.arxiv_2512_14940.thm_lazer_leach`: necessary and sufficient condition
  `√(A_n^2 + B_n^2) < 2(g(+∞) - g(-∞))` for `2π`-periodic solvability of
  `x'' + g(x) + n^2 x = e(t)` (Theorem 1.1).

## Source correspondence

- Source file: `harmonic-new9.tex` (`arXiv:2512.14940v1`).
- Section 1, equation `(1.4)` (`\lbl{1a}`) and Theorem 1.1: `thm_lazer_leach`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory PaperLib Set Topology

namespace Papers.arxiv_2512_14940

private instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Uniform Continuity and Shifted-Harmonic Orthogonality Helpers -/

/-- Any continuous function `h : ℝ → ℝ` with finite limits at `-∞` and `+∞` is uniformly
continuous on `ℝ`. -/
theorem uniformContinuous_of_tendsto_atBot_atTop {h : ℝ → ℝ} {L_neg L_pos : ℝ}
    (hh : Continuous h) (hbot : Tendsto h atBot (𝓝 L_neg)) (htop : Tendsto h atTop (𝓝 L_pos)) :
    UniformContinuous h := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨A, hA⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hbot (ε / 4) (by positivity))
  obtain ⟨B, hB⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htop (ε / 4) (by positivity))
  let M : ℝ := max (|A| + 1) (|B| + 1)
  have hM_ge_A : |A| + 1 ≤ M := le_max_left _ _
  have hM_ge_B : |B| + 1 ≤ M := le_max_right _ _
  have huc := isCompact_Icc (a := -M - 1) (b := M + 1) |>.uniformContinuousOn_of_continuous
    hh.continuousOn
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun x y hxy ↦ ?_⟩
  have hxy_lt1 : dist x y < 1 := lt_of_lt_of_le hxy (min_le_right _ _)
  have hxy_ltδ : dist x y < δ₀ := lt_of_lt_of_le hxy (min_le_left _ _)
  rw [Real.dist_eq, abs_lt] at hxy_lt1
  by_cases hx_hi : M ≤ x
  · have hxB : B ≤ x := by linarith [le_abs_self B]
    have hyB : B ≤ y := by linarith [le_abs_self B]
    calc dist (h x) (h y)
      _ ≤ dist (h x) L_pos + dist (h y) L_pos := dist_triangle_right _ _ _
      _ < ε / 4 + ε / 4 := add_lt_add (hB x hxB) (hB y hyB)
      _ < ε := by linarith
  · by_cases hx_lo : x ≤ -M
    · have hxA : x ≤ A := by linarith [neg_abs_le A]
      have hyA : y ≤ A := by linarith [neg_abs_le A]
      calc dist (h x) (h y)
        _ ≤ dist (h x) L_neg + dist (h y) L_neg := dist_triangle_right _ _ _
        _ < ε / 4 + ε / 4 := add_lt_add (hA x hxA) (hA y hyA)
        _ < ε := by linarith
    · push Not at hx_hi hx_lo
      have hx_mem : x ∈ Icc (-M - 1) (M + 1) := ⟨by linarith, by linarith⟩
      have hy_mem : y ∈ Icc (-M - 1) (M + 1) := ⟨by linarith, by linarith⟩
      exact (hδ₀ x hx_mem y hy_mem hxy_ltδ).trans (by linarith)

/-- For `1 ≤ n` and continuous `x`, `ODE.resonantCompl n x` is `L²(0, 2π)`-orthogonal to
`cos(nt - φ)` for every phase `φ : ℝ`. -/
theorem integral_resonantCompl_mul_cos_sub_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ → ℝ} (hx : Continuous x) (φ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      ODE.resonantCompl n x t * Real.cos ((n : ℝ) * t - φ) = 0 := by
  have hw_cont : Continuous (ODE.resonantCompl n x) := ODE.continuous_resonantCompl n hx
  have hexp : ∀ t : ℝ, ODE.resonantCompl n x t * Real.cos ((n : ℝ) * t - φ) =
      Real.cos φ * (ODE.resonantCompl n x t * Real.cos ((n : ℝ) * t)) +
        Real.sin φ * (ODE.resonantCompl n x t * Real.sin ((n : ℝ) * t)) := fun t ↦ by
    rw [Real.cos_sub]; ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul (r := Real.cos φ)
      (f := fun t ↦ ODE.resonantCompl n x t * Real.cos ((n : ℝ) * t)),
    intervalIntegral.integral_const_mul (r := Real.sin φ)
      (f := fun t ↦ ODE.resonantCompl n x t * Real.sin ((n : ℝ) * t)),
    ODE.integral_resonantCompl_mul_cos_eq_zero hn hx,
    ODE.integral_resonantCompl_mul_sin_eq_zero hn hx]
  · ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- For `1 ≤ n` and any phase `φ : ℝ`, `∫_0^{2π} cos(nt - φ)^2 dt = π`. -/
theorem integral_cos_sub_sq_two_pi {n : ℕ} (hn : 1 ≤ n) (φ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * t - φ) ^ 2 = Real.pi := by
  have hsq : ∀ t : ℝ, Real.cos ((n : ℝ) * t - φ) ^ 2 =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * ((n : ℝ) * t - φ)) := fun t ↦ by
    have := Real.cos_sq ((n : ℝ) * t - φ)
    linarith
  simp_rw [hsq]
  have hcos2 : Continuous (fun t : ℝ ↦ Real.cos (2 * ((n : ℝ) * t - φ))) :=
    Real.continuous_cos.comp (continuous_const.mul
      ((continuous_const.mul continuous_id).sub continuous_const))
  rw [intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul (r := (1 / 2 : ℝ))
      (f := fun t ↦ Real.cos (2 * ((n : ℝ) * t - φ)))]
  · have hn2_ne : (2 * (n : ℝ)) ≠ 0 := by positivity
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ Real.sin (2 * ((n : ℝ) * t - φ)) / (2 * (n : ℝ)))
      (f' := fun t ↦ Real.cos (2 * ((n : ℝ) * t - φ)))
      (fun t _ ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ 2 * ((n : ℝ) * s - φ)) (2 * (n : ℝ)) t := by
          simpa using (((hasDerivAt_id t).const_mul (n : ℝ)).sub_const φ).const_mul 2
        exact (hd.sin.div_const (2 * (n : ℝ))).congr_deriv (by field_simp))
      (hcos2.intervalIntegrable 0 (2 * Real.pi))
    have hsin_per : Real.sin (2 * ((n : ℝ) * (2 * Real.pi) - φ)) =
        Real.sin (2 * ((n : ℝ) * 0 - φ)) := by
      have harg : 2 * ((n : ℝ) * (2 * Real.pi) - φ) =
          2 * ((n : ℝ) * 0 - φ) + ((2 * n : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [harg, Real.sin_add_nat_mul_two_pi]
    rw [hftc, hsin_per, sub_self, mul_zero, add_zero, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma resonantProj_eq_amp_mul_cos {n : ℕ} (u : ℝ → ℝ) :
    ∃ R₀ φ : ℝ, 0 ≤ R₀ ∧ ∀ t : ℝ,
      ODE.resonantProj n u t = R₀ * Real.cos ((n : ℝ) * t - φ) := by
  set a : ℝ := (1 / Real.pi) * ∫ s in (0 : ℝ)..(2 * Real.pi), u s * Real.cos ((n : ℝ) * s)
  set b : ℝ := (1 / Real.pi) * ∫ s in (0 : ℝ)..(2 * Real.pi), u s * Real.sin ((n : ℝ) * s)
  obtain ⟨φ, -, hφ⟩ := ODE.exists_phase_cos_eq a b
  refine ⟨Real.sqrt (a ^ 2 + b ^ 2), φ, Real.sqrt_nonneg _, fun t ↦ ?_⟩
  rw [ODE.resonantProj_apply]
  exact hφ ((n : ℝ) * t)

private lemma integral_shifted_ode_mul_cos_sub {u u' u'' rhs : ℝ → ℝ} {n : ℕ} {μ : ℝ} (φ : ℝ)
    (hu_per : Function.Periodic u (2 * Real.pi)) (hu'_per : Function.Periodic u' (2 * Real.pi))
    (hu''_cont : Continuous u'')
    (hu_deriv : ∀ t, HasDerivAt u (u' t) t) (hu'_deriv : ∀ t, HasDerivAt u' (u'' t) t)
    (hode : ∀ t, u'' t + ((n : ℝ) ^ 2 + μ) * u t = rhs t) :
    μ * (∫ t in (0 : ℝ)..(2 * Real.pi), u t * Real.cos ((n : ℝ) * t - φ)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), rhs t * Real.cos ((n : ℝ) * t - φ) := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hu_deriv t).continuousAt
  have hu'_cont : Continuous u' :=
    continuous_iff_continuousAt.mpr fun t ↦ (hu'_deriv t).continuousAt
  let Φ : ℝ → ℝ := fun t ↦
    u' t * Real.cos ((n : ℝ) * t - φ) + (n : ℝ) * u t * Real.sin ((n : ℝ) * t - φ)
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ
      ((u'' t + (n : ℝ) ^ 2 * u t) * Real.cos ((n : ℝ) * t - φ)) t := by
    intro t
    have harg : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * s - φ) (n : ℝ) t := by
      simpa using ((hasDerivAt_id t).const_mul (n : ℝ)).sub_const φ
    have h1 := (hu'_deriv t).mul harg.cos
    have h2 := ((hu_deriv t).const_mul (n : ℝ)).mul harg.sin
    refine (h1.add h2).congr_deriv ?_
    ring
  have hΦ_per : Φ (2 * Real.pi) = Φ 0 := by
    have hu0 : u (2 * Real.pi) = u 0 := by simpa using hu_per 0
    have hu'0 : u' (2 * Real.pi) = u' 0 := by simpa using hu'_per 0
    have hcos_p : Real.cos ((n : ℝ) * (2 * Real.pi) - φ) = Real.cos ((n : ℝ) * 0 - φ) := by
      have : (n : ℝ) * (2 * Real.pi) - φ = ((n : ℝ) * 0 - φ) + (n : ℕ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_nat_mul_two_pi]
    have hsin_p : Real.sin ((n : ℝ) * (2 * Real.pi) - φ) = Real.sin ((n : ℝ) * 0 - φ) := by
      have : (n : ℝ) * (2 * Real.pi) - φ = ((n : ℝ) * 0 - φ) + (n : ℕ) * (2 * Real.pi) := by ring
      rw [this, Real.sin_add_nat_mul_two_pi]
    dsimp only [Φ]
    rw [hu0, hu'0, hcos_p, hsin_p]
  have hcos_c : Continuous (fun t : ℝ ↦ Real.cos ((n : ℝ) * t - φ)) :=
    Real.continuous_cos.comp ((continuous_const.mul continuous_id).sub continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hΦ_deriv t)
    (((hu''_cont.add (continuous_const.mul hu_cont)).mul hcos_c).intervalIntegrable 0 (2 * Real.pi))
  rw [hΦ_per, sub_self] at hftc
  have hid : ∀ t : ℝ, rhs t * Real.cos ((n : ℝ) * t - φ) =
      (u'' t + (n : ℝ) ^ 2 * u t) * Real.cos ((n : ℝ) * t - φ) +
        μ * (u t * Real.cos ((n : ℝ) * t - φ)) := fun t ↦ by
    rw [← hode t]; ring
  simp_rw [hid]
  rw [intervalIntegral.integral_add,
    hftc, zero_add,
    intervalIntegral.integral_const_mul (r := μ) (f := fun t ↦ u t * Real.cos ((n : ℝ) * t - φ))]
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-! ### 2. The Lazer–Leach Existence and Necessity Theorem (Theorem 1.1) -/

private noncomputable def lazerLeachOp (g e : ℝ → ℝ) (n : ℕ)
    (hg : Continuous g) (he : Continuous e) (he_per : Function.Periodic e (2 * Real.pi))
    (u : C(AddCircle (2 * Real.pi), ℝ)) : C(AddCircle (2 * Real.pi), ℝ) :=
  let u_lift : ℝ → ℝ := fun t ↦ u (t : AddCircle (2 * Real.pi))
  have hu_cont : Continuous u_lift := u.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))
  have hu_per : Function.Periodic u_lift (2 * Real.pi) := fun t ↦ by
    dsimp only [u_lift]
    have : ((t + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (t : AddCircle (2 * Real.pi)) := by
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    rw [this]
  let rhs : ℝ → ℝ := fun s ↦ e s - g (u_lift s) + (1 / 2 : ℝ) * u_lift s
  have hrhs_cont : Continuous rhs :=
    (he.sub (hg.comp hu_cont)).add (continuous_const.mul hu_cont)
  have hrhs_per : Function.Periodic rhs (2 * Real.pi) := fun s ↦ by
    dsimp only [rhs]; rw [he_per s, hu_per s]
  ODE.periodicContinuousMap (ODE.periodicShiftedHarmonicInv n rhs)
    (continuous_iff_continuousAt.mpr fun t ↦
      (ODE.hasDerivAt_periodicShiftedHarmonicInv n hrhs_cont hrhs_per t).continuousAt)
    (ODE.periodic_periodicShiftedHarmonicInv n hrhs_per)

private lemma continuous_lazerLeachOp {g e : ℝ → ℝ} {n : ℕ} {g_neg g_pos : ℝ}
    (hg : Continuous g) (he : Continuous e) (he_per : Function.Periodic e (2 * Real.pi))
    (hg_lim : HasFiniteLimitsBetween g g_neg g_pos) :
    Continuous (lazerLeachOp g e n hg he he_per) := by
  have hg_uc := uniformContinuous_of_tendsto_atBot_atTop hg hg_lim.1 hg_lim.2.1
  rw [Metric.continuous_iff]
  intro u ε hε
  let C_inv : ℝ := Real.pi / (ODE.shiftedFreq n * |Real.sin (ODE.shiftedFreq n * Real.pi)|)
  have hC_pos : 0 < C_inv := by
    have hω := ODE.shiftedFreq_pos n
    have hsin := abs_pos.mpr (ODE.sin_shiftedFreq_mul_pi_ne_zero n)
    have hpi := Real.pi_pos
    positivity
  obtain ⟨δ_g, hδg_pos, hδg⟩ := Metric.uniformContinuous_iff.mp hg_uc (ε / (4 * C_inv))
    (by positivity)
  refine ⟨min δ_g (ε / (2 * C_inv)), lt_min hδg_pos (by positivity), fun v huv ↦ ?_⟩
  have hdist_g : dist v u < δ_g := lt_of_lt_of_le huv (min_le_left _ _)
  have hdist_e : dist v u < ε / (2 * C_inv) := lt_of_lt_of_le huv (min_le_right _ _)
  rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
  intro x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  dsimp only [lazerLeachOp, ContinuousMap.coe_sub, Pi.sub_apply]
  rw [ODE.periodicContinuousMap_coe, ODE.periodicContinuousMap_coe]
  let u_lift : ℝ → ℝ := fun s ↦ u (s : AddCircle (2 * Real.pi))
  let v_lift : ℝ → ℝ := fun s ↦ v (s : AddCircle (2 * Real.pi))
  have hu_cont : Continuous u_lift := u.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))
  have hv_cont : Continuous v_lift := v.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))
  let rhs_v : ℝ → ℝ := fun s ↦ e s - g (v_lift s) + (1 / 2 : ℝ) * v_lift s
  let rhs_u : ℝ → ℝ := fun s ↦ e s - g (u_lift s) + (1 / 2 : ℝ) * u_lift s
  have hbound : ∀ s : ℝ, |rhs_v s - rhs_u s| ≤ ε / (2 * C_inv) := by
    intro s
    have hdiff : rhs_v s - rhs_u s =
        -(g (v_lift s) - g (u_lift s)) + (1 / 2 : ℝ) * (v_lift s - u_lift s) := by
      dsimp only [rhs_v, rhs_u]; ring
    have hvu : dist (v_lift s) (u_lift s) ≤ dist v u := by
      rw [Real.dist_eq, dist_eq_norm, ← Real.norm_eq_abs]
      exact ContinuousMap.norm_coe_le_norm (v - u) (s : AddCircle (2 * Real.pi))
    have hg_le : |g (v_lift s) - g (u_lift s)| ≤ ε / (4 * C_inv) :=
      le_of_lt (by simpa [Real.dist_eq] using hδg (lt_of_le_of_lt hvu hdist_g))
    have hlin_le : |(1 / 2 : ℝ) * (v_lift s - u_lift s)| ≤ ε / (4 * C_inv) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hvu_abs : |v_lift s - u_lift s| ≤ ε / (2 * C_inv) :=
        le_of_lt (lt_of_le_of_lt (by simpa [Real.dist_eq] using hvu) hdist_e)
      calc (1 / 2 : ℝ) * |v_lift s - u_lift s|
        _ ≤ (1 / 2 : ℝ) * (ε / (2 * C_inv)) := by linarith
        _ = ε / (4 * C_inv) := by ring
    calc |rhs_v s - rhs_u s|
      _ ≤ |-(g (v_lift s) - g (u_lift s))| + |(1 / 2 : ℝ) * (v_lift s - u_lift s)| := by
          rw [hdiff]; exact abs_add_le _ _
      _ = |g (v_lift s) - g (u_lift s)| + |(1 / 2 : ℝ) * (v_lift s - u_lift s)| := by rw [abs_neg]
      _ ≤ ε / (4 * C_inv) + ε / (4 * C_inv) := add_le_add hg_le hlin_le
      _ = ε / (2 * C_inv) := by ring
  have hsub := ODE.abs_periodicShiftedHarmonicInv_sub_le n
    ((he.sub (hg.comp hv_cont)).add (continuous_const.mul hv_cont))
    ((he.sub (hg.comp hu_cont)).add (continuous_const.mul hu_cont))
    (M := ε / (2 * C_inv)) hbound t
  change |ODE.periodicShiftedHarmonicInv n rhs_v t - ODE.periodicShiftedHarmonicInv n rhs_u t| ≤
    C_inv * (ε / (2 * C_inv)) at hsub
  calc |ODE.periodicShiftedHarmonicInv n rhs_v t - ODE.periodicShiftedHarmonicInv n rhs_u t|
    _ ≤ C_inv * (ε / (2 * C_inv)) := hsub
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- **Theorem 1.1 (Lazer–Leach)**: For an integer `n ≥ 1`, continuous `2π`-periodic `e`, and
continuous `g` satisfying `g(-∞) < g(x) < g(+∞)` (`\lbl{2.1}`), the condition
`√(A_n^2 + B_n^2) < 2(g(+∞) - g(-∞))` is necessary and sufficient for the existence of a
`2π`-periodic classical solution of `x'' + g(x) + n^2 x = e(t)` (`\lbl{1a}`). -/
theorem thm_lazer_leach {g e : ℝ → ℝ} {n : ℕ} {g_neg g_pos : ℝ}
    (hn : 1 ≤ n) (hg : Continuous g) (he : Continuous e)
    (he_per : Function.Periodic e (2 * Real.pi))
    (hg_lim : HasFiniteLimitsBetween g g_neg g_pos) :
    (∃ x : ℝ → ℝ, ODE.IsPeriodicResonantSol 0 g n e x) ↔
      ODE.fourierAmp e n < 2 * (g_pos - g_neg) := by
  constructor
  · rintro ⟨x, hx⟩
    have hF_zero : ODE.lienardPrimitive 0 = 0 := funext fun z ↦ ODE.lienardPrimitive_const_zero z
    have hrange0 : Set.range (ODE.lienardPrimitive (0 : ℝ → ℝ)) = {0} := by
      rw [hF_zero]; exact Set.range_const
    have hgl : BddBelow (Set.range g) :=
      ⟨g_neg, by rintro _ ⟨z, rfl⟩; exact le_of_lt (hg_lim.2.2 z).1⟩
    have hgu : BddAbove (Set.range g) :=
      ⟨g_pos, by rintro _ ⟨z, rfl⟩; exact le_of_lt (hg_lim.2.2 z).2⟩
    have hle_sup : sSup (Set.range g) ≤ g_pos :=
      csSup_le ⟨g 0, ⟨0, rfl⟩⟩ (by rintro _ ⟨z, rfl⟩; exact le_of_lt (hg_lim.2.2 z).2)
    have hge_inf : g_neg ≤ sInf (Set.range g) :=
      le_csInf ⟨g 0, ⟨0, rfl⟩⟩ (by rintro _ ⟨z, rfl⟩; exact le_of_lt (hg_lim.2.2 z).1)
    obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp (hg_lim.2.1.eventually_const_lt (hg_lim.2.2 0).2)
    have hg_nonconst : sInf (Set.range g) < sSup (Set.range g) :=
      lt_of_le_of_lt (csInf_le hgl ⟨0, rfl⟩)
        (lt_of_lt_of_le (hx₁ x₁ le_rfl) (le_csSup hgu ⟨x₁, rfl⟩))
    have hnec := prop_necessary_condition_bdd (f := 0) hn continuous_zero hg he
      (hrange0 ▸ bddBelow_singleton) (hrange0 ▸ bddAbove_singleton)
      hgl hgu (Or.inr hg_nonconst) hx
    rw [hrange0, csSup_singleton, csInf_singleton, sub_self, mul_zero, zero_add] at hnec
    linarith
  · intro hamp
    obtain ⟨M_g, hMg⟩ := hg_lim.exists_abs_le
    obtain ⟨M_e, hMe⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (he.continuousOn (s := Icc (0 : ℝ) (2 * Real.pi)))
    let M_e' : ℝ := max M_e 0
    have hMe' : ∀ t : ℝ, |e t| ≤ M_e' := by
      intro t
      let k : ℤ := ⌊t / (2 * Real.pi)⌋
      have hk_le : (k : ℝ) * (2 * Real.pi) ≤ t :=
        (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (t / (2 * Real.pi)))
      have hk_gt : t < ((k : ℝ) + 1) * (2 * Real.pi) :=
        (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
      have hmem : t + (-k : ℤ) • (2 * Real.pi) ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        rw [zsmul_eq_mul, Int.cast_neg]
        exact ⟨by linarith, by linarith⟩
      have hper : e t = e (t + (-k : ℤ) • (2 * Real.pi)) := by
        rw [zsmul_eq_mul]
        exact (he_per.int_mul (-k) t).symm
      rw [hper]
      exact le_trans (by simpa using hMe _ hmem) (le_max_left _ _)
    let M_w : ℝ := (1 + 2 * Real.pi) * (M_e' + M_g)
    let δ₀ : ℝ := (2 * (g_pos - g_neg) - ODE.fourierAmp e n) / 2
    have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; linarith
    obtain ⟨R_crit, hR_crit_pos, hR_crit⟩ := ODE.exists_large_amp_integral_mul_cos_ge hn hg
      hg_lim.1 hg_lim.2.1 (M_w := max M_w 0) hδ₀
    let R_ball : ℝ := R_crit + max M_w 0 + 1
    have hR_ball_pos : 0 < R_ball := by positivity
    let T := lazerLeachOp g e n hg he he_per
    have hT_cont : Continuous T := continuous_lazerLeachOp hg he he_per hg_lim
    have hT_comp : IsCompact (closure (T '' Metric.closedBall 0 R_ball)) := by
      let M_rhs : ℝ := M_e' + M_g + (1 / 2 : ℝ) * R_ball
      let C₀ : ℝ := Real.pi / (ODE.shiftedFreq n * |Real.sin (ODE.shiftedFreq n * Real.pi)|)
      let C₁ : ℝ := Real.pi / |Real.sin (ODE.shiftedFreq n * Real.pi)|
      refine ODE.isCompact_closure_of_uniform_bound_and_hasDerivAt
        (M₀ := C₀ * M_rhs) (M₁ := C₁ * M_rhs) ?_ ?_
      · rintro _ ⟨u, hu, rfl⟩ t
        dsimp only [T, lazerLeachOp]
        rw [ODE.periodicContinuousMap_coe]
        let u_lift : ℝ → ℝ := fun s ↦ u (s : AddCircle (2 * Real.pi))
        have hu_cont : Continuous u_lift :=
          u.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))
        let rhs : ℝ → ℝ := fun s ↦ e s - g (u_lift s) + (1 / 2 : ℝ) * u_lift s
        have hu_le : ∀ s : ℝ, |u_lift s| ≤ R_ball := fun s ↦ by
          have : ‖u‖ ≤ R_ball := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
          exact (ContinuousMap.norm_coe_le_norm u (s : AddCircle (2 * Real.pi))).trans this
        refine ODE.abs_periodicShiftedHarmonicInv_le n (M := M_rhs) (fun s ↦ ?_) t
        calc |rhs s|
          _ ≤ |e s - g (u_lift s)| + |(1 / 2 : ℝ) * u_lift s| := abs_add_le _ _
          _ ≤ (|e s| + |g (u_lift s)|) + (1 / 2 : ℝ) * |u_lift s| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              gcongr
              exact abs_sub _ _
          _ ≤ M_e' + M_g + (1 / 2 : ℝ) * R_ball := by
              have := hMe' s; have := hMg (u_lift s); have := hu_le s; linarith
      · rintro _ ⟨u, hu, rfl⟩
        let u_lift : ℝ → ℝ := fun s ↦ u (s : AddCircle (2 * Real.pi))
        have hu_cont : Continuous u_lift :=
          u.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))
        have hu_per : Function.Periodic u_lift (2 * Real.pi) := fun s ↦ by
          dsimp only [u_lift]
          have : ((s + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
              (s : AddCircle (2 * Real.pi)) := by
            rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
          rw [this]
        let rhs : ℝ → ℝ := fun s ↦ e s - g (u_lift s) + (1 / 2 : ℝ) * u_lift s
        have hrhs_cont : Continuous rhs :=
          (he.sub (hg.comp hu_cont)).add (continuous_const.mul hu_cont)
        have hrhs_per : Function.Periodic rhs (2 * Real.pi) := fun s ↦ by
          dsimp only [rhs]; rw [he_per s, hu_per s]
        refine ⟨ODE.periodicShiftedHarmonicInvDeriv n rhs, fun t ↦ ?_, fun t ↦ ?_⟩
        · have heq : (fun s : ℝ ↦ T u (s : AddCircle (2 * Real.pi))) =
              ODE.periodicShiftedHarmonicInv n rhs := by
            ext s; dsimp only [T, lazerLeachOp]; rw [ODE.periodicContinuousMap_coe]
          rw [heq]
          exact ODE.hasDerivAt_periodicShiftedHarmonicInv n hrhs_cont hrhs_per t
        · have hu_le : ∀ s : ℝ, |u_lift s| ≤ R_ball := fun s ↦ by
            have : ‖u‖ ≤ R_ball := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
            exact (ContinuousMap.norm_coe_le_norm u (s : AddCircle (2 * Real.pi))).trans this
          refine ODE.abs_periodicShiftedHarmonicInvDeriv_le n (M := M_rhs) (fun s ↦ ?_) t
          calc |rhs s|
            _ ≤ |e s - g (u_lift s)| + |(1 / 2 : ℝ) * u_lift s| := abs_add_le _ _
            _ ≤ (|e s| + |g (u_lift s)|) + (1 / 2 : ℝ) * |u_lift s| := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
                gcongr
                exact abs_sub _ _
            _ ≤ M_e' + M_g + (1 / 2 : ℝ) * R_ball := by
                have := hMe' s; have := hMg (u_lift s); have := hu_le s; linarith
    have hbd : ∀ u : C(AddCircle (2 * Real.pi), ℝ), ‖u‖ = R_ball →
        ∀ θ ∈ Ioo (0 : ℝ) 1, u ≠ θ • T u := by
      intro u hu_norm θ hθ hu_eq
      let u_lift : ℝ → ℝ := fun s ↦ u (s : AddCircle (2 * Real.pi))
      have hu_cont : Continuous u_lift :=
        u.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))
      have hu_per : Function.Periodic u_lift (2 * Real.pi) := fun s ↦ by
        dsimp only [u_lift]
        have : ((s + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
            (s : AddCircle (2 * Real.pi)) := by
          rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
        rw [this]
      let rhs : ℝ → ℝ := fun s ↦ e s - g (u_lift s) + (1 / 2 : ℝ) * u_lift s
      have hrhs_cont : Continuous rhs :=
        (he.sub (hg.comp hu_cont)).add (continuous_const.mul hu_cont)
      have hrhs_per : Function.Periodic rhs (2 * Real.pi) := fun s ↦ by
        dsimp only [rhs]; rw [he_per s, hu_per s]
      have hu_val : ∀ s : ℝ, u_lift s = θ * ODE.periodicShiftedHarmonicInv n rhs s := by
        intro s
        have hpt := congrArg
          (fun f : C(AddCircle (2 * Real.pi), ℝ) ↦ f (s : AddCircle (2 * Real.pi))) hu_eq
        dsimp only [T, lazerLeachOp, ContinuousMap.smul_apply, smul_eq_mul] at hpt
        rw [ODE.periodicContinuousMap_coe] at hpt
        exact hpt
      let u' : ℝ → ℝ := fun s ↦ θ * ODE.periodicShiftedHarmonicInvDeriv n rhs s
      let u'' : ℝ → ℝ := fun s ↦
        θ * (rhs s - ((n : ℝ) ^ 2 + 1 / 2) * ODE.periodicShiftedHarmonicInv n rhs s)
      have hu_deriv : ∀ s : ℝ, HasDerivAt u_lift (u' s) s := by
        intro s
        have heq : u_lift = fun r ↦ θ * ODE.periodicShiftedHarmonicInv n rhs r := funext hu_val
        rw [heq]
        exact (ODE.hasDerivAt_periodicShiftedHarmonicInv n hrhs_cont hrhs_per s).const_mul θ
      have hu'_deriv : ∀ s : ℝ, HasDerivAt u' (u'' s) s := fun s ↦
        (ODE.hasDerivAt_periodicShiftedHarmonicInvDeriv n hrhs_cont hrhs_per s).const_mul θ
      have hu'_per : Function.Periodic u' (2 * Real.pi) := fun s ↦ by
        dsimp only [u']
        rw [ODE.periodic_periodicShiftedHarmonicInvDeriv n hrhs_per s]
      have hu''_cont : Continuous u'' := continuous_const.mul (hrhs_cont.sub (continuous_const.mul
        (continuous_iff_continuousAt.mpr fun s ↦
          (ODE.hasDerivAt_periodicShiftedHarmonicInv n hrhs_cont hrhs_per s).continuousAt)))
      let μ : ℝ := (1 - θ) / 2
      have hμ_pos : 0 < μ := by dsimp only [μ]; linarith [hθ.2]
      have hμ_le : μ ≤ 1 / 2 := by dsimp only [μ]; linarith [hθ.1]
      have hode : ∀ s : ℝ, u'' s + ((n : ℝ) ^ 2 + μ) * u_lift s = θ * (e s - g (u_lift s)) := by
        intro s
        dsimp only [u'', rhs, μ]
        rw [hu_val s]
        dsimp only [rhs]
        ring
      have hforcing_cont : Continuous (fun s ↦ θ * (e s - g (u_lift s))) :=
        continuous_const.mul (he.sub (hg.comp hu_cont))
      have hforcing_bnd : ∀ s : ℝ, |θ * (e s - g (u_lift s))| ≤ M_e' + M_g := by
        intro s
        rw [abs_mul, abs_of_pos hθ.1]
        have h1 : |e s - g (u_lift s)| ≤ M_e' + M_g := by
          calc |e s - g (u_lift s)| ≤ |e s| + |g (u_lift s)| := abs_sub _ _
            _ ≤ M_e' + M_g := add_le_add (hMe' s) (hMg _)
        nlinarith [hθ.2, abs_nonneg (e s - g (u_lift s))]
      have hw_bnd : ∀ s : ℝ, |ODE.resonantCompl n u_lift s| ≤ max M_w 0 := fun s ↦
        (ODE.abs_resonantCompl_le_of_shifted_ode hn (le_of_lt hμ_pos) hμ_le hu_per hu'_per
          hu''_cont hforcing_cont hu_deriv hu'_deriv hode hforcing_bnd s).trans (le_max_left _ _)
      obtain ⟨R₀, φ, hR₀_nonneg, hv_eq⟩ := resonantProj_eq_amp_mul_cos u_lift
      have hu_decomp : ∀ s : ℝ,
          u_lift s = R₀ * Real.cos ((n : ℝ) * s - φ) + ODE.resonantCompl n u_lift s := fun s ↦ by
        rw [← hv_eq s, ODE.resonantCompl_apply]; ring
      have hR₀_lt : R₀ < R_crit := by
        by_contra! hR₀_ge
        have hcos_c : Continuous (fun s : ℝ ↦ Real.cos ((n : ℝ) * s - φ)) :=
          Real.continuous_cos.comp ((continuous_const.mul continuous_id).sub continuous_const)
        have hw_c : Continuous (ODE.resonantCompl n u_lift) :=
          ODE.continuous_resonantCompl n hu_cont
        have hproj_int : ∫ s in (0 : ℝ)..(2 * Real.pi),
            u_lift s * Real.cos ((n : ℝ) * s - φ) = R₀ * Real.pi := by
          have hsplit : ∀ s : ℝ, u_lift s * Real.cos ((n : ℝ) * s - φ) =
              R₀ * Real.cos ((n : ℝ) * s - φ) ^ 2 +
                ODE.resonantCompl n u_lift s * Real.cos ((n : ℝ) * s - φ) := fun s ↦ by
            rw [hu_decomp s]; ring
          simp_rw [hsplit]
          rw [intervalIntegral.integral_add,
            intervalIntegral.integral_const_mul (r := R₀)
              (f := fun s ↦ Real.cos ((n : ℝ) * s - φ) ^ 2),
            integral_cos_sub_sq_two_pi hn φ,
            integral_resonantCompl_mul_cos_sub_eq_zero hn hu_cont φ, add_zero]
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
        have hibp := integral_shifted_ode_mul_cos_sub φ hu_per hu'_per hu''_cont
          hu_deriv hu'_deriv hode
        rw [hproj_int] at hibp
        have he_int : ∫ s in (0 : ℝ)..(2 * Real.pi), e s * Real.cos ((n : ℝ) * s - φ) ≤
            ODE.fourierAmp e n := by
          obtain ⟨δ_e, -, hδ_e⟩ :=
            ODE.exists_phase_cos_eq (ODE.fourierCosCoeff e n) (ODE.fourierSinCoeff e n)
          have hδ_e' : ∀ θ' : ℝ,
              ODE.fourierCosCoeff e n * Real.cos θ' + ODE.fourierSinCoeff e n * Real.sin θ' =
                ODE.fourierAmp e n * Real.cos (θ' - δ_e) := fun θ' ↦ by
            rw [ODE.fourierAmp_apply]; exact hδ_e θ'
          have he_sub : ∫ s in (0 : ℝ)..(2 * Real.pi), e s * Real.cos ((n : ℝ) * s - δ_e) =
              ODE.fourierAmp e n := ODE.integral_mul_cos_sub_eq_fourierAmp he hδ_e'
          have hexp_e : ∀ s : ℝ, e s * Real.cos ((n : ℝ) * s - φ) =
              Real.cos φ * (e s * Real.cos ((n : ℝ) * s)) +
                Real.sin φ * (e s * Real.sin ((n : ℝ) * s)) := fun s ↦ by
            rw [Real.cos_sub]; ring
          simp_rw [hexp_e]
          rw [intervalIntegral.integral_add,
            intervalIntegral.integral_const_mul (r := Real.cos φ)
              (f := fun s ↦ e s * Real.cos ((n : ℝ) * s)),
            intervalIntegral.integral_const_mul (r := Real.sin φ)
              (f := fun s ↦ e s * Real.sin ((n : ℝ) * s)),
            ← ODE.fourierCosCoeff_apply, ← ODE.fourierSinCoeff_apply]
          · have hcomb := hδ_e' φ
            have hcos_le : Real.cos (φ - δ_e) ≤ 1 := Real.cos_le_one _
            nlinarith [ODE.fourierAmp_nonneg e n]
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
        have hg_int := hR_crit R₀ hR₀_ge φ (ODE.resonantCompl n u_lift)
          (ODE.continuous_resonantCompl n hu_cont) hw_bnd
        have h_rw : (fun s : ℝ ↦ g (u_lift s) * Real.cos ((n : ℝ) * s - φ)) =
            fun s ↦ g (R₀ * Real.cos ((n : ℝ) * s - φ) + ODE.resonantCompl n u_lift s) *
              Real.cos ((n : ℝ) * s - φ) := by
          ext s; rw [hu_decomp s]
        have hrhs_split : ∫ s in (0 : ℝ)..(2 * Real.pi),
            θ * (e s - g (u_lift s)) * Real.cos ((n : ℝ) * s - φ) =
            θ * ((∫ s in (0 : ℝ)..(2 * Real.pi), e s * Real.cos ((n : ℝ) * s - φ)) -
              ∫ s in (0 : ℝ)..(2 * Real.pi), g (u_lift s) * Real.cos ((n : ℝ) * s - φ)) := by
          have : (fun s : ℝ ↦ θ * (e s - g (u_lift s)) * Real.cos ((n : ℝ) * s - φ)) =
              fun s ↦ θ * (e s * Real.cos ((n : ℝ) * s - φ) -
                g (u_lift s) * Real.cos ((n : ℝ) * s - φ)) := by
            ext s; ring
          simp_rw [this]
          rw [intervalIntegral.integral_const_mul (r := θ)
              (f := fun s ↦ e s * Real.cos ((n : ℝ) * s - φ) -
                g (u_lift s) * Real.cos ((n : ℝ) * s - φ)),
            intervalIntegral.integral_sub]
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
        rw [hrhs_split, h_rw] at hibp
        have hpos_lhs : 0 ≤ μ * (R₀ * Real.pi) :=
          mul_nonneg (le_of_lt hμ_pos) (mul_nonneg hR₀_nonneg (le_of_lt Real.pi_pos))
        have hneg_rhs : θ * ((∫ s in (0 : ℝ)..(2 * Real.pi), e s * Real.cos ((n : ℝ) * s - φ)) -
            ∫ s in (0 : ℝ)..(2 * Real.pi),
              g (R₀ * Real.cos ((n : ℝ) * s - φ) + ODE.resonantCompl n u_lift s) *
                Real.cos ((n : ℝ) * s - φ)) < 0 := by
          have : (∫ s in (0 : ℝ)..(2 * Real.pi), e s * Real.cos ((n : ℝ) * s - φ)) -
              ∫ s in (0 : ℝ)..(2 * Real.pi),
                g (R₀ * Real.cos ((n : ℝ) * s - φ) + ODE.resonantCompl n u_lift s) *
                  Real.cos ((n : ℝ) * s - φ) < 0 := by
            dsimp only [δ₀] at hg_int; linarith
          exact mul_neg_of_pos_of_neg hθ.1 this
        linarith
      have hu_strict : ‖u‖ < R_ball := by
        rw [ContinuousMap.norm_lt_iff _ hR_ball_pos]
        intro x
        obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
        change |u_lift s| < R_ball
        calc |u_lift s|
          _ = |R₀ * Real.cos ((n : ℝ) * s - φ) + ODE.resonantCompl n u_lift s| := by
              rw [hu_decomp s]
          _ ≤ |R₀ * Real.cos ((n : ℝ) * s - φ)| + |ODE.resonantCompl n u_lift s| := abs_add_le _ _
          _ ≤ R₀ * 1 + max M_w 0 := by
              rw [abs_mul, abs_of_nonneg hR₀_nonneg]
              exact add_le_add
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hR₀_nonneg) (hw_bnd s)
          _ < R_ball := by dsimp only [R_ball]; linarith
      linarith
    obtain ⟨u, -, hfix⟩ := TauCeti.leraySchauderFixedPoint_closedBall hR_ball_pos
      hT_cont.continuousOn hT_comp hbd
    let x : ℝ → ℝ := fun t ↦ u (t : AddCircle (2 * Real.pi))
    have hx_cont : Continuous x := u.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))
    have hx_per : Function.Periodic x (2 * Real.pi) := fun t ↦ by
      dsimp only [x]
      have : ((t + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (t : AddCircle (2 * Real.pi)) := by
        rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
      rw [this]
    let rhs : ℝ → ℝ := fun s ↦ e s - g (x s) + (1 / 2 : ℝ) * x s
    have hrhs_cont : Continuous rhs := (he.sub (hg.comp hx_cont)).add (continuous_const.mul hx_cont)
    have hrhs_per : Function.Periodic rhs (2 * Real.pi) := fun s ↦ by
      dsimp only [rhs]; rw [he_per s, hx_per s]
    have hx_eq : ∀ t : ℝ, x t = ODE.periodicShiftedHarmonicInv n rhs t := fun t ↦ by
      have hpt := congrArg
        (fun f : C(AddCircle (2 * Real.pi), ℝ) ↦ f (t : AddCircle (2 * Real.pi))) hfix.eq
      dsimp only [T, lazerLeachOp] at hpt
      rw [ODE.periodicContinuousMap_coe] at hpt
      exact hpt.symm
    have hx_deriv : ∀ t : ℝ, HasDerivAt x (ODE.periodicShiftedHarmonicInvDeriv n rhs t) t := by
      intro t
      have heq : x = ODE.periodicShiftedHarmonicInv n rhs := funext hx_eq
      rw [heq]
      exact ODE.hasDerivAt_periodicShiftedHarmonicInv n hrhs_cont hrhs_per t
    have hderiv_eq : deriv x = ODE.periodicShiftedHarmonicInvDeriv n rhs :=
      funext fun t ↦ (hx_deriv t).deriv
    refine ⟨x, (ODE.isPeriodicResonantSol_iff 0 g n e x).mpr ⟨⟨?_, ?_⟩, hx_per⟩⟩
    · intro t
      rw [hderiv_eq]
      exact hx_deriv t
    · intro t
      rw [hderiv_eq]
      refine (ODE.hasDerivAt_periodicShiftedHarmonicInvDeriv n hrhs_cont hrhs_per t).congr_deriv ?_
      rw [← hx_eq t]
      dsimp only [rhs, Pi.zero_apply]
      ring

end Papers.arxiv_2512_14940
