module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward M. Terrell, Boyce E. Griffith, "An
   efficient and accurate semi-implicit time integration scheme for dynamics in nearly- and
   fully-incompressible hyperelastic solids", arXiv:2502.14284 (v1),
   https://arxiv.org/abs/2502.14284v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Taylor
public import Papers.arxiv_2502_14284.TimeStepping

/-!
# Banach-Space Taylor Expansions for BDF2, AB2, and Forward Euler (Section 4.1, Appendices A & B)

Establishes the Banach-space Taylor remainder expansions centered at `t + Δt` for the second-order
backward differentiation formula (`bdf2Rate_sub_deriv_next_isLittleO`), second-order Adams-Bashforth
extrapolation (`ab2Extrapolate_sub_next_isLittleO`), and Forward Euler predictor compositions
(`forwardEulerPredictor_sub_next_isLittleO`, `forwardEuler_comp_sub_next_isLittleO`), providing the
analytic foundation for the local truncation error theorems in `TruncationError.lean`.
-/

public section

namespace Papers.arxiv_2502_14284

open Asymptotics Filter Topology

section BanachTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### 1. Fundamental BDF2, AB2, and Forward Euler Taylor Expansions -/

lemma tendsto_add_zero_nhds (t : ℝ) :
    Tendsto (fun h : ℝ => t + h) (𝓝 0) (𝓝 t) := by
  have hcont : Continuous (fun h : ℝ => t + h) := by fun_prop
  simpa using hcont.tendsto (0 : ℝ)

lemma tendsto_sub_zero_nhds (t : ℝ) :
    Tendsto (fun h : ℝ => t - h) (𝓝 0) (𝓝 t) := by
  have hcont : Continuous (fun h : ℝ => t - h) := by fun_prop
  simpa using hcont.tendsto (0 : ℝ)

private lemma tendsto_neg_zero_nhds :
    Tendsto (fun h : ℝ => -h) (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hcont : Continuous (fun h : ℝ => -h) := by fun_prop
  simpa using hcont.tendsto (0 : ℝ)

lemma isLittleO_one_of_tendsto_zero {α : Type*} [NormedAddCommGroup α]
    {g : ℝ → α} (hg : Tendsto g (𝓝 0) (𝓝 0)) :
    g =o[𝓝 0] (fun _ : ℝ => (1 : ℝ)) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [hg.eventually (Metric.ball_mem_nhds 0 hc)] with s hs
  rw [dist_zero_right] at hs
  rw [norm_one, mul_one]
  exact hs.le

/-- Taylor expansion of `taylorWithinEval f 3 Set.univ t (t + h)` into explicit derivative terms. -/
lemma taylorWithinEval_three_eq (f : ℝ → E) (t h : ℝ) :
    taylorWithinEval f 3 Set.univ t (t + h) =
      f t + h • iteratedDeriv 1 f t + ((1 / 2 : ℝ) * h ^ 2) • iteratedDeriv 2 f t +
        ((1 / 6 : ℝ) * h ^ 3) • iteratedDeriv 3 f t := by
  rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_sub_cancel_left,
    iteratedDerivWithin_univ]
  norm_num [Nat.factorial]

/-- Taylor expansion of `taylorWithinEval f 2 Set.univ t (t + h)` into explicit derivative terms. -/
lemma taylorWithinEval_two_eq (f : ℝ → E) (t h : ℝ) :
    taylorWithinEval f 2 Set.univ t (t + h) =
      f t + h • iteratedDeriv 1 f t + ((1 / 2 : ℝ) * h ^ 2) • iteratedDeriv 2 f t := by
  rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_sub_cancel_left,
    iteratedDerivWithin_univ]
  norm_num [Nat.factorial]

/-- Taylor remainder `f (t + h) - (f t + h • f' t + (1/2) h² • f'' t + (1/6) h³ • f''' t) = o(h³)`
for `ContDiff ℝ 3 f`. -/
lemma taylor_three_isLittleO {f : ℝ → E} (hf : ContDiff ℝ 3 f) (t : ℝ) :
    (fun h : ℝ =>
      f (t + h) -
        (f t + h • iteratedDeriv 1 f t + ((1 / 2 : ℝ) * h ^ 2) • iteratedDeriv 2 f t +
          ((1 / 6 : ℝ) * h ^ 3) • iteratedDeriv 3 f t)) =o[𝓝 0]
      fun h : ℝ => h ^ 3 := by
  have ho := taylor_isLittleO_univ (x₀ := t) (n := 3) hf
  have ho' := ho.comp_tendsto (tendsto_add_zero_nhds t)
  refine ho'.congr' ?_ ?_
  · filter_upwards with h
    simp only [Function.comp_apply, taylorWithinEval_three_eq]
  · filter_upwards with h
    simp

/-- Taylor remainder `f (t + h) - (f t + h • f' t + (1/2) h² • f'' t) = o(h²)`
for `ContDiff ℝ 2 f`. -/
lemma taylor_two_isLittleO {f : ℝ → E} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    (fun h : ℝ =>
      f (t + h) - (f t + h • iteratedDeriv 1 f t + ((1 / 2 : ℝ) * h ^ 2) • iteratedDeriv 2 f t))
      =o[𝓝 0] fun h : ℝ => h ^ 2 := by
  have ho := taylor_isLittleO_univ (x₀ := t) (n := 2) hf
  have ho' := ho.comp_tendsto (tendsto_add_zero_nhds t)
  refine ho'.congr' ?_ ?_
  · filter_upwards with h
    simp only [Function.comp_apply, taylorWithinEval_two_eq]
  · filter_upwards with h
    simp

/-- BDF2 rate expansion centered at `t + Δt`:
`(3 V(t + Δt) - 4 V(t) + V(t - Δt)) / (2 Δt) - (V'(t + Δt) - (1/3) Δt² V'''(t)) = o(Δt²)`. -/
theorem bdf2Rate_sub_deriv_next_isLittleO {V : ℝ → E} (hV : ContDiff ℝ 3 V) (t : ℝ) :
    (fun Δt : ℝ =>
      bdf2Rate Δt (V (t + Δt)) (V t) (V (t - Δt)) -
        (deriv V (t + Δt) - ((1 / 3 : ℝ) * Δt ^ 2) • iteratedDeriv 3 V t)) =o[𝓝[≠] 0]
      fun Δt : ℝ => Δt ^ 2 := by
  have hplus := taylor_three_isLittleO hV t
  have hminus := (taylor_three_isLittleO hV t).comp_tendsto tendsto_neg_zero_nhds
  have hderivV : ContDiff ℝ 2 (deriv V) := by
    rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num] at hV
    exact (contDiff_succ_iff_deriv.mp hV).2.2
  have hderiv_exp := taylor_two_isLittleO hderivV t
  have hnum :
      (fun Δt : ℝ =>
        ((3 : ℝ) • V (t + Δt) - (4 : ℝ) • V t + V (t - Δt)) -
          ((2 * Δt) • iteratedDeriv 1 V t + (2 * Δt ^ 2) • iteratedDeriv 2 V t +
            ((1 / 3 : ℝ) * Δt ^ 3) • iteratedDeriv 3 V t)) =o[𝓝 0]
        fun Δt : ℝ => Δt ^ 3 := by
    have h1 := hplus.const_smul_left (3 : ℝ)
    have hneg_bigO : (fun Δt : ℝ => (-Δt) ^ 3) =O[𝓝 0] (fun Δt : ℝ => Δt ^ 3) := by
      rw [isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards with Δt
      have hcube : (-Δt) ^ 3 = -(Δt ^ 3) := by ring
      rw [hcube, norm_neg, one_mul]
    have h2 :
        (fun Δt : ℝ =>
          V (t - Δt) -
            (V t - Δt • iteratedDeriv 1 V t +
              ((1 / 2 : ℝ) * Δt ^ 2) • iteratedDeriv 2 V t -
              ((1 / 6 : ℝ) * Δt ^ 3) • iteratedDeriv 3 V t)) =o[𝓝 0]
          fun Δt : ℝ => Δt ^ 3 := by
      refine (hminus.trans_isBigO hneg_bigO).congr_left ?_
      intro Δt
      simp only [Function.comp_apply]
      have ht_sub : t + -Δt = t - Δt := (sub_eq_add_neg t Δt).symm
      have hsq : (1 / 2 : ℝ) * (-Δt) ^ 2 = (1 / 2 : ℝ) * Δt ^ 2 := by ring
      have hcu : (1 / 6 : ℝ) * (-Δt) ^ 3 = -((1 / 6 : ℝ) * Δt ^ 3) := by ring
      rw [ht_sub, hsq, hcu, neg_smul, neg_smul]
      abel
    have hsum := h1.add h2
    refine hsum.congr_left ?_
    intro Δt
    dsimp only [Pi.smul_apply]
    have hc1 : (2 * Δt) • iteratedDeriv 1 V t =
        (3 : ℝ) • (Δt • iteratedDeriv 1 V t) - Δt • iteratedDeriv 1 V t := by
      rw [smul_smul, ← sub_smul]; congr 1; ring
    have hc2 : (2 * Δt ^ 2) • iteratedDeriv 2 V t =
        (3 : ℝ) • (((1 / 2 : ℝ) * Δt ^ 2) • iteratedDeriv 2 V t) +
          ((1 / 2 : ℝ) * Δt ^ 2) • iteratedDeriv 2 V t := by
      rw [smul_smul, ← add_smul]; congr 1; ring
    have hc3 : ((1 / 3 : ℝ) * Δt ^ 3) • iteratedDeriv 3 V t =
        (3 : ℝ) • (((1 / 6 : ℝ) * Δt ^ 3) • iteratedDeriv 3 V t) -
          ((1 / 6 : ℝ) * Δt ^ 3) • iteratedDeriv 3 V t := by
      rw [smul_smul, ← sub_smul]; congr 1; ring
    rw [hc1, hc2, hc3, smul_sub, smul_add, smul_add]
    module
  have hquot :
      (fun Δt : ℝ =>
        bdf2Rate Δt (V (t + Δt)) (V t) (V (t - Δt)) -
          (iteratedDeriv 1 V t + Δt • iteratedDeriv 2 V t +
            ((1 / 6 : ℝ) * Δt ^ 2) • iteratedDeriv 3 V t)) =o[𝓝[≠] 0]
        fun Δt : ℝ => Δt ^ 2 := by
    have hnum' := hnum.mono (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [isLittleO_iff] at hnum' ⊢
    intro c hc
    filter_upwards [hnum' (mul_pos (by norm_num : (0 : ℝ) < 2) hc),
      self_mem_nhdsWithin] with Δt hΔt hne
    change Δt ≠ 0 at hne
    have h2ne : 2 * Δt ≠ 0 := mul_ne_zero two_ne_zero hne
    have hident :
        bdf2Rate Δt (V (t + Δt)) (V t) (V (t - Δt)) -
          (iteratedDeriv 1 V t + Δt • iteratedDeriv 2 V t +
            ((1 / 6 : ℝ) * Δt ^ 2) • iteratedDeriv 3 V t) =
        (2 * Δt)⁻¹ •
          (((3 : ℝ) • V (t + Δt) - (4 : ℝ) • V t + V (t - Δt)) -
            ((2 * Δt) • iteratedDeriv 1 V t + (2 * Δt ^ 2) • iteratedDeriv 2 V t +
              ((1 / 3 : ℝ) * Δt ^ 3) • iteratedDeriv 3 V t)) := by
      rw [bdf2Rate_apply, smul_sub]
      congr 1
      have hq1 : (2 * Δt)⁻¹ * (2 * Δt) = 1 := inv_mul_cancel₀ h2ne
      have hq2 : (2 * Δt)⁻¹ * (2 * Δt ^ 2) = Δt := by field_simp [hne]
      have hq3 : (2 * Δt)⁻¹ * ((1 / 3 : ℝ) * Δt ^ 3) = (1 / 6 : ℝ) * Δt ^ 2 := by
        field_simp [hne]; ring
      simp only [smul_add, smul_smul, hq1, hq2, hq3, one_smul]
    rw [hident, norm_smul, Real.norm_eq_abs, abs_inv, abs_mul, abs_two]
    have hpow : ‖Δt ^ 3‖ = |Δt| * ‖Δt ^ 2‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, pow_succ', abs_mul]
    rw [hpow] at hΔt
    have hpos : 0 < 2 * |Δt| := mul_pos (by norm_num) (abs_pos.mpr hne)
    rw [inv_mul_le_iff₀ hpos]
    calc
      ‖((3 : ℝ) • V (t + Δt) - (4 : ℝ) • V t + V (t - Δt)) -
          ((2 * Δt) • iteratedDeriv 1 V t + (2 * Δt ^ 2) • iteratedDeriv 2 V t +
            ((1 / 3 : ℝ) * Δt ^ 3) • iteratedDeriv 3 V t)‖
          ≤ 2 * c * (|Δt| * ‖Δt ^ 2‖) := hΔt
      _ = 2 * |Δt| * (c * ‖Δt ^ 2‖) := by ring
  have hsub := hquot.sub (hderiv_exp.mono nhdsWithin_le_nhds)
  refine hsub.congr_left ?_
  intro Δt
  have hd1 : iteratedDeriv 1 (deriv V) t = iteratedDeriv 2 V t := by
    rw [← iteratedDeriv_succ']
  have hd2 : iteratedDeriv 2 (deriv V) t = iteratedDeriv 3 V t := by
    rw [← iteratedDeriv_succ']
  rw [hd1, hd2, iteratedDeriv_one]
  have hc3 : ((1 / 6 : ℝ) * Δt ^ 2) • iteratedDeriv 3 V t =
      ((1 / 2 : ℝ) * Δt ^ 2) • iteratedDeriv 3 V t -
        ((1 / 3 : ℝ) * Δt ^ 2) • iteratedDeriv 3 V t := by
    rw [← sub_smul]; congr 1; ring
  rw [hc3]
  abel

/-- AB2 extrapolation error centered at `t + Δt`:
`(2 f(t) - f(t - Δt)) - (f(t + Δt) - Δt² f''(t)) = o(Δt²)` for `ContDiff ℝ 2 f`. -/
theorem ab2Extrapolate_sub_next_isLittleO {f : ℝ → E} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    (fun Δt : ℝ =>
      ab2Extrapolate (f t) (f (t - Δt)) -
        (f (t + Δt) - (Δt ^ 2) • iteratedDeriv 2 f t)) =o[𝓝 0]
      fun Δt : ℝ => Δt ^ 2 := by
  have hplus := taylor_two_isLittleO hf t
  have hminus :
      (fun Δt : ℝ =>
        f (t - Δt) - (f t - Δt • iteratedDeriv 1 f t +
          ((1 / 2 : ℝ) * Δt ^ 2) • iteratedDeriv 2 f t)) =o[𝓝 0]
        fun Δt : ℝ => Δt ^ 2 := by
    refine ((taylor_two_isLittleO hf t).comp_tendsto tendsto_neg_zero_nhds).congr' ?_ ?_
    · filter_upwards with Δt
      simp only [Function.comp_apply]
      have ht_sub : t + -Δt = t - Δt := (sub_eq_add_neg t Δt).symm
      have hsq : (-Δt) ^ 2 = Δt ^ 2 := by ring
      rw [ht_sub, hsq, neg_smul]
      abel
    · filter_upwards with Δt
      simp
  have hcomb := hminus.neg_left.sub hplus
  refine hcomb.congr_left ?_
  intro Δt
  rw [ab2Extrapolate_apply]
  have hc2 : (Δt ^ 2) • iteratedDeriv 2 f t =
      ((1 / 2 : ℝ) * Δt ^ 2) • iteratedDeriv 2 f t +
        ((1 / 2 : ℝ) * Δt ^ 2) • iteratedDeriv 2 f t := by
    rw [← add_smul]; congr 1; ring
  rw [hc2]
  module

/-- Forward Euler predictor error centered at `t + Δt`:
`(U(t) + Δt U'(t)) - (U(t + Δt) - (1/2) Δt² U''(t)) = o(Δt²)` for `ContDiff ℝ 2 U`. -/
theorem forwardEulerPredictor_sub_next_isLittleO {U : ℝ → E} (hU : ContDiff ℝ 2 U) (t : ℝ) :
    (fun Δt : ℝ =>
      forwardEulerPredictor Δt (U t) (deriv U t) -
        (U (t + Δt) - ((1 / 2 : ℝ) * Δt ^ 2) • iteratedDeriv 2 U t)) =o[𝓝 0]
      fun Δt : ℝ => Δt ^ 2 := by
  have hplus := (taylor_two_isLittleO hU t).neg_left
  refine hplus.congr_left ?_
  intro Δt
  rw [forwardEulerPredictor_apply, iteratedDeriv_one]
  abel

/-- Composition of a `C²` map `Φ : E → F` with the Forward Euler predictor satisfies
`Φ(U(t) + Δt V(t)) - (Φ(U(t + Δt)) - (1/2) Δt² (fderiv ℝ Φ (U t)) (V'(t))) = o(Δt²)`. -/
theorem forwardEuler_comp_sub_next_isLittleO {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → F} (hΦ : ContDiff ℝ 2 Φ) {U : ℝ → E} (hU : ContDiff ℝ 2 U) (t : ℝ) :
    (fun Δt : ℝ =>
      Φ (forwardEulerPredictor Δt (U t) (deriv U t)) -
        (Φ (U (t + Δt)) -
          ((1 / 2 : ℝ) * Δt ^ 2) • fderiv ℝ Φ (U t) (iteratedDeriv 2 U t))) =o[𝓝 0]
      fun Δt : ℝ => Δt ^ 2 := by
  let line : ℝ → E := fun s => U t + s • deriv U t
  let g₁ : ℝ → F := fun s => Φ (line s)
  let g₂ : ℝ → F := fun s => Φ (U (t + s))
  have hline_cd : ContDiff ℝ 2 line := by
    unfold line
    fun_prop
  have hshift_cd : ContDiff ℝ 2 (fun s : ℝ => t + s) := by fun_prop
  have hg₁_cd : ContDiff ℝ 2 g₁ := hΦ.comp hline_cd
  have hg₂_cd : ContDiff ℝ 2 g₂ := hΦ.comp (hU.comp hshift_cd)
  have hg₁_o := taylor_two_isLittleO hg₁_cd 0
  have hg₂_o := taylor_two_isLittleO hg₂_cd 0
  have hU_diff : Differentiable ℝ U := hU.differentiable (by decide)
  have hΦ_diff : Differentiable ℝ Φ := hΦ.differentiable (by decide)
  have hΦ'_cont : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv (by decide)
  have hΦ'_diff : Differentiable ℝ (fderiv ℝ Φ) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) Φ from hΦ)).2.2.differentiable
      (by decide)
  have hU'_diff : Differentiable ℝ (deriv U) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) U from hU)).2.2.differentiable
      (by decide)
  have hderiv_g₁ : ∀ s : ℝ, deriv g₁ s = fderiv ℝ Φ (line s) (deriv U t) := by
    intro s
    have h1 : HasDerivAt line (deriv U t) s := by
      unfold line
      simpa using ((hasDerivAt_id s).smul_const (deriv U t)).const_add (U t)
    have h2 : HasFDerivAt Φ (fderiv ℝ Φ (line s)) (line s) :=
      (hΦ_diff (line s)).hasFDerivAt
    exact (h2.comp_hasDerivAt s h1).deriv
  have hderiv_g₂ : ∀ s : ℝ, deriv g₂ s = fderiv ℝ Φ (U (t + s)) (deriv U (t + s)) := by
    intro s
    have h0 : HasDerivAt (fun r : ℝ => t + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add t
    have h1 : HasDerivAt (fun r : ℝ => U (t + r)) (deriv U (t + s)) s := by
      have hc := HasDerivAt.scomp s (hU_diff (t + s)).hasDerivAt h0
      simpa only [Function.comp_def, one_smul] using hc
    have h2 : HasFDerivAt Φ (fderiv ℝ Φ (U (t + s))) (U (t + s)) :=
      (hΦ_diff (U (t + s))).hasFDerivAt
    exact (h2.comp_hasDerivAt s h1).deriv
  have hg₁_1 : iteratedDeriv 1 g₁ 0 = fderiv ℝ Φ (U t) (deriv U t) := by
    rw [iteratedDeriv_one, hderiv_g₁ 0]
    simp [line]
  have hg₂_1 : iteratedDeriv 1 g₂ 0 = fderiv ℝ Φ (U t) (deriv U t) := by
    rw [iteratedDeriv_one, hderiv_g₂ 0]
    simp
  have hg_diff_deriv :
      HasDerivAt (fun s : ℝ => deriv g₂ s - deriv g₁ s)
        (fderiv ℝ Φ (U t) (iteratedDeriv 2 U t)) 0 := by
    have hfun_eq :
        (fun s : ℝ => deriv g₂ s - deriv g₁ s) =
          fun s : ℝ =>
            (fderiv ℝ Φ (U (t + s)) (deriv U t) - fderiv ℝ Φ (line s) (deriv U t)) +
              (fderiv ℝ Φ (U (t + s)) - fderiv ℝ Φ (U t)) (deriv U (t + s) - deriv U t) +
              fderiv ℝ Φ (U t) (deriv U (t + s) - deriv U t) := by
      ext s
      rw [hderiv_g₁ s, hderiv_g₂ s]
      simp only [FunLike.coe_sub, Pi.sub_apply, map_sub]
      abel
    rw [hfun_eq]
    have h0 : HasDerivAt (fun r : ℝ => t + r) 1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add t
    have hU0 : HasDerivAt (fun r : ℝ => U (t + r)) (deriv U t) 0 := by
      have hc := HasDerivAt.scomp (0 : ℝ) (hU_diff (t + 0)).hasDerivAt h0
      simpa only [Function.comp_def, add_zero, one_smul] using hc
    have hline0 : HasDerivAt line (deriv U t) 0 := by
      unfold line
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (deriv U t)).const_add (U t)
    have hA :
        HasDerivAt
          (fun s : ℝ => fderiv ℝ Φ (U (t + s)) (deriv U t) - fderiv ℝ Φ (line s) (deriv U t))
          0 0 := by
      let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (deriv U t)
      have hΦ'0_u : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (U (t + 0))) (U (t + 0)) :=
        (hΦ'_diff (U (t + 0))).hasFDerivAt
      have hd1_raw := (ev.hasFDerivAt.comp (U (t + 0)) hΦ'0_u).comp_hasDerivAt (0 : ℝ) hU0
      have hd1 :
          HasDerivAt (fun s : ℝ => fderiv ℝ Φ (U (t + s)) (deriv U t))
            (ev (fderiv ℝ (fderiv ℝ Φ) (U t) (deriv U t))) 0 := by
        simpa only [Function.comp_def, ev, ContinuousLinearMap.apply_apply,
          ContinuousLinearMap.comp_apply, add_zero] using hd1_raw
      have hline_at0 : line 0 = U t := by simp [line]
      have hΦ'0_l : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (line 0)) (line 0) :=
        (hΦ'_diff (line 0)).hasFDerivAt
      have hd2_raw := (ev.hasFDerivAt.comp (line 0) hΦ'0_l).comp_hasDerivAt (0 : ℝ) hline0
      have hd2 :
          HasDerivAt (fun s : ℝ => fderiv ℝ Φ (line s) (deriv U t))
            (ev (fderiv ℝ (fderiv ℝ Φ) (U t) (deriv U t))) 0 := by
        simpa only [Function.comp_def, ev, ContinuousLinearMap.apply_apply,
          ContinuousLinearMap.comp_apply, hline_at0] using hd2_raw
      have hsub := hd1.sub hd2
      rw [sub_self] at hsub
      exact hsub
    have hB :
        HasDerivAt
          (fun s : ℝ =>
            (fderiv ℝ Φ (U (t + s)) - fderiv ℝ Φ (U t)) (deriv U (t + s) - deriv U t))
          0 0 := by
      rw [hasDerivAt_iff_isLittleO]
      have hL_o1 :
          (fun s : ℝ => fderiv ℝ Φ (U (t + s)) - fderiv ℝ Φ (U t)) =o[𝓝 0]
            fun _ : ℝ => (1 : ℝ) := by
        have hcontL : Continuous (fun s : ℝ => fderiv ℝ Φ (U (t + s))) :=
          hΦ'_cont.comp (hU_diff.continuous.comp (by fun_prop))
        have htend :
            Tendsto (fun s : ℝ => fderiv ℝ Φ (U (t + s)) - fderiv ℝ Φ (U t)) (𝓝 0) (𝓝 0) := by
          simpa using (hcontL.tendsto 0).sub_const (fderiv ℝ Φ (U t))
        exact isLittleO_one_of_tendsto_zero htend
      have hR_O :
          (fun s : ℝ => deriv U (t + s) - deriv U t) =O[𝓝 0] (fun s : ℝ => s) := by
        have hdU' : HasDerivAt (fun s : ℝ => deriv U (t + s)) (deriv (deriv U) t) 0 := by
          have hc := HasDerivAt.scomp (0 : ℝ) (hU'_diff (t + 0)).hasDerivAt h0
          simpa only [Function.comp_def, add_zero, one_smul] using hc
        simpa using hdU'.isBigO_sub
      rw [isLittleO_iff] at hL_o1 ⊢
      obtain ⟨C, hC⟩ := isBigO_iff.mp hR_O
      intro c hc
      have hCp : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
      filter_upwards [hL_o1 (div_pos hc hCp), hC] with s hsL hsR
      have h0val :
          (fderiv ℝ Φ (U (t + 0)) - fderiv ℝ Φ (U t)) (deriv U (t + 0) - deriv U t) = 0 := by
        simp
      rw [h0val, sub_zero, smul_zero, sub_zero]
      calc
        ‖(fderiv ℝ Φ (U (t + s)) - fderiv ℝ Φ (U t)) (deriv U (t + s) - deriv U t)‖
            ≤ ‖fderiv ℝ Φ (U (t + s)) - fderiv ℝ Φ (U t)‖ * ‖deriv U (t + s) - deriv U t‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ (c / max C 1 * ‖(1 : ℝ)‖) * (max C 1 * ‖s - 0‖) := by
              apply mul_le_mul hsL
              · rw [sub_zero]
                exact hsR.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg s))
              · exact norm_nonneg _
              · positivity
        _ = c * ‖s - 0‖ := by
              rw [norm_one, mul_one]
              field_simp [hCp.ne']
    have hC :
        HasDerivAt
          (fun s : ℝ => fderiv ℝ Φ (U t) (deriv U (t + s) - deriv U t))
          (fderiv ℝ Φ (U t) (iteratedDeriv 2 U t)) 0 := by
      have hdU' : HasDerivAt (fun s : ℝ => deriv U (t + s)) (deriv (deriv U) t) 0 := by
        have hc := HasDerivAt.scomp (0 : ℝ) (hU'_diff (t + 0)).hasDerivAt h0
        simpa only [Function.comp_def, add_zero, one_smul] using hc
      have hd_sub :
          HasDerivAt (fun s : ℝ => deriv U (t + s) - deriv U t) (iteratedDeriv 2 U t) 0 := by
        have h2eq : deriv (deriv U) t = iteratedDeriv 2 U t := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [← h2eq]
        simpa using hdU'.sub_const (deriv U t)
      have hc := (fderiv ℝ Φ (U t)).hasFDerivAt.comp_hasDerivAt 0 hd_sub
      simpa only [Function.comp_def] using hc
    have hABC := (hA.add hB).add hC
    rw [zero_add, zero_add] at hABC
    exact hABC
  have hg_2_diff :
      iteratedDeriv 2 g₂ 0 - iteratedDeriv 2 g₁ 0 =
        fderiv ℝ Φ (U t) (iteratedDeriv 2 U t) := by
    have hg₁_diff1 : DifferentiableAt ℝ (deriv g₁) 0 := by
      have hcd1 : ContDiff ℝ 1 (deriv g₁) :=
        (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) g₁ from hg₁_cd)).2.2
      exact (hcd1.differentiable (by decide)).differentiableAt
    have hg₂_diff1 : DifferentiableAt ℝ (deriv g₂) 0 := by
      have hcd2 : ContDiff ℝ 1 (deriv g₂) :=
        (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) g₂ from hg₂_cd)).2.2
      exact (hcd2.differentiable (by decide)).differentiableAt
    have hd_sub_eq :
        deriv (fun s : ℝ => deriv g₂ s - deriv g₁ s) 0 =
          deriv (deriv g₂) 0 - deriv (deriv g₁) 0 :=
      (hg₂_diff1.hasDerivAt.sub hg₁_diff1.hasDerivAt).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      ← hd_sub_eq, hg_diff_deriv.deriv]
  have hdiff_o := hg₁_o.sub hg₂_o
  refine hdiff_o.congr_left ?_
  intro Δt
  have hg₁_0 : g₁ 0 = Φ (U t) := by simp [g₁, line]
  have hg₂_0 : g₂ 0 = Φ (U t) := by simp [g₂]
  have hg₁_step : g₁ (0 + Δt) = Φ (forwardEulerPredictor Δt (U t) (deriv U t)) := by
    simp [g₁, line, forwardEulerPredictor_apply]
  have hg₂_step : g₂ (0 + Δt) = Φ (U (t + Δt)) := by simp [g₂]
  rw [hg₁_step, hg₂_step, hg₁_0, hg₂_0, hg₁_1, hg₂_1, ← hg_2_diff, smul_sub]
  abel

/-! ### 2. `t^n`-Centered Expansions for Appendices A and B (Lines 762–767, 783–789) -/

/-- Multiplying an `o(Δtⁿ)` remainder by `Δt` yields an `o(Δtⁿ⁺¹)` remainder. -/
lemma smul_id_isLittleO_pow {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {l : Filter ℝ} {g : ℝ → α} {n : ℕ} (hg : g =o[l] fun Δt : ℝ => Δt ^ n) :
    (fun Δt : ℝ => Δt • g Δt) =o[l] fun Δt : ℝ => Δt ^ (n + 1) := by
  rw [isLittleO_iff] at hg ⊢
  intro c hc
  filter_upwards [hg hc] with Δt hΔt
  rw [norm_smul, pow_succ', norm_mul]
  calc
    ‖Δt‖ * ‖g Δt‖ ≤ ‖Δt‖ * (c * ‖Δt ^ n‖) := mul_le_mul_of_nonneg_left hΔt (norm_nonneg Δt)
    _ = c * (‖Δt‖ * ‖Δt ^ n‖) := by ring

/-- `t^n`-centered one-step BDF2 Taylor expansion (Appendices A & B, lines 762–763, 783–784):
`Δt • D_{BDF2}(V(t + Δt), V(t), V(t - Δt)) - (Δt • V'(t) + Δt² • V''(t) + (1/6) Δt³ • V'''(t))`
`= o(Δt³)`, showing that the `t^n`-centered cubic BDF2 coefficient is `1/6` (not `1/12`). -/
theorem bdf2_oneStep_sub_taylor_curr_isLittleO {V : ℝ → E} (hV : ContDiff ℝ 3 V) (t : ℝ) :
    (fun Δt : ℝ =>
      Δt • bdf2Rate Δt (V (t + Δt)) (V t) (V (t - Δt)) -
        (Δt • deriv V t + (Δt ^ 2) • iteratedDeriv 2 V t +
          ((1 / 6 : ℝ) * Δt ^ 3) • iteratedDeriv 3 V t)) =o[𝓝[≠] 0]
      fun Δt : ℝ => Δt ^ 3 := by
  have hderivV : ContDiff ℝ 2 (deriv V) := by
    rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num] at hV
    exact (contDiff_succ_iff_deriv.mp hV).2.2
  have hrate :=
    (bdf2Rate_sub_deriv_next_isLittleO hV t).add
      ((taylor_two_isLittleO hderivV t).mono nhdsWithin_le_nhds)
  refine (smul_id_isLittleO_pow hrate).congr_left ?_
  intro Δt
  have hd1 : iteratedDeriv 1 (deriv V) t = iteratedDeriv 2 V t := by
    rw [← iteratedDeriv_succ']
  have hd2 : iteratedDeriv 2 (deriv V) t = iteratedDeriv 3 V t := by
    rw [← iteratedDeriv_succ']
  rw [hd1, hd2]
  module

/-- `t^n`-centered AB2 Taylor expansion (Appendix A, line 764):
`(2 f(t) - f(t - Δt)) - (f(t) + Δt • f'(t) - (1/2) Δt² • f''(t)) = o(Δt²)`. -/
theorem ab2Extrapolate_sub_taylor_curr_isLittleO {f : ℝ → E} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    (fun Δt : ℝ =>
      ab2Extrapolate (f t) (f (t - Δt)) -
        (f t + Δt • deriv f t - ((1 / 2 : ℝ) * Δt ^ 2) • iteratedDeriv 2 f t)) =o[𝓝 0]
      fun Δt : ℝ => Δt ^ 2 := by
  have hminus := ((taylor_two_isLittleO hf t).comp_tendsto tendsto_neg_zero_nhds).neg_left
  refine hminus.congr' ?_ ?_
  · filter_upwards with Δt
    simp only [Function.comp_apply, ab2Extrapolate_apply, iteratedDeriv_one]
    have ht_sub : t + -Δt = t - Δt := (sub_eq_add_neg t Δt).symm
    rw [ht_sub]
    module
  · filter_upwards with Δt
    simp

/-- Product Taylor expansion of `p(t + Δt) • ψ(Δt)` around `Δt = 0` (Appendices A & B,
lines 765–767 and 786–789). -/
theorem smul_taylor_two_isLittleO {p : ℝ → ℝ} (hp : ContDiff ℝ 2 p) (t : ℝ)
    {ψ : ℝ → E} {ψ₀ ψ₁ ψ₂ : E}
    (hψ : (fun Δt : ℝ => ψ Δt - (ψ₀ + Δt • ψ₁ + (Δt ^ 2) • ψ₂)) =o[𝓝 0]
      fun Δt : ℝ => Δt ^ 2) :
    (fun Δt : ℝ =>
      p (t + Δt) • ψ Δt -
        (p t • ψ₀ + Δt • (deriv p t • ψ₀ + p t • ψ₁) +
          (Δt ^ 2) •
            (((1 / 2 : ℝ) * iteratedDeriv 2 p t) • ψ₀ + deriv p t • ψ₁ + p t • ψ₂))) =o[𝓝 0]
      fun Δt : ℝ => Δt ^ 2 := by
  let P₂ : ℝ → ℝ := fun Δt => p t + Δt * deriv p t + (1 / 2 : ℝ) * Δt ^ 2 * iteratedDeriv 2 p t
  let Ψ₂ : ℝ → E := fun Δt => ψ₀ + Δt • ψ₁ + (Δt ^ 2) • ψ₂
  let tail : ℝ → E := fun Δt =>
    Δt • (deriv p t • ψ₂ + ((1 / 2 : ℝ) * iteratedDeriv 2 p t) • ψ₁ +
      Δt • (((1 / 2 : ℝ) * iteratedDeriv 2 p t) • ψ₂))
  have hp_bigO : (fun Δt : ℝ => p (t + Δt)) =O[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
    (hp.continuous.continuousAt.tendsto.comp (tendsto_add_zero_nhds t)).isBigO_one ℝ
  have hterm1 :
      (fun Δt : ℝ => p (t + Δt) • (ψ Δt - Ψ₂ Δt)) =o[𝓝 0] fun Δt : ℝ => Δt ^ 2 :=
    (hp_bigO.smul_isLittleO hψ).congr_right fun Δt => by simp
  have hp_o : (fun Δt : ℝ => p (t + Δt) - P₂ Δt) =o[𝓝 0] fun Δt : ℝ => Δt ^ 2 := by
    refine (taylor_two_isLittleO hp t).congr_left ?_
    intro Δt
    simp only [P₂, iteratedDeriv_one, smul_eq_mul]
  have hΨ_cont : Continuous Ψ₂ := by unfold Ψ₂; fun_prop
  have hΨ_bigO : Ψ₂ =O[𝓝 0] (fun _ : ℝ => (1 : ℝ)) := (hΨ_cont.tendsto 0).isBigO_one ℝ
  have hterm2 :
      (fun Δt : ℝ => (p (t + Δt) - P₂ Δt) • Ψ₂ Δt) =o[𝓝 0] fun Δt : ℝ => Δt ^ 2 :=
    (hp_o.smul_isBigO hΨ_bigO).congr_right fun Δt => by simp
  have htail_cont : Continuous tail := by unfold tail; fun_prop
  have htail_tendsto : Tendsto tail (𝓝 0) (𝓝 0) := by
    have h0 : tail 0 = 0 := by simp [tail]
    simpa [h0] using htail_cont.tendsto 0
  have hterm3 :
      (fun Δt : ℝ => (Δt ^ 2) • tail Δt) =o[𝓝 0] fun Δt : ℝ => Δt ^ 2 := by
    have hsq_O : (fun Δt : ℝ => Δt ^ 2) =O[𝓝 0] fun Δt : ℝ => Δt ^ 2 :=
      Asymptotics.isBigO_refl _ _
    exact (hsq_O.smul_isLittleO (isLittleO_one_of_tendsto_zero htail_tendsto)).congr_right
      fun Δt => by simp
  refine ((hterm1.add hterm2).add hterm3).congr_left ?_
  intro Δt
  dsimp only [P₂, Ψ₂, tail]
  module

/-- `t^n`-centered Forward Euler composition Taylor expansion (Appendix B, line 785):
`Φ(U₀ + Δt • V₀) - (Φ(U₀) + Δt • DΦ(U₀)(V₀) + (1/2) Δt² • D²Φ(U₀)(V₀, V₀)) = o(Δt²)`. -/
theorem forwardEuler_comp_sub_taylor_curr_isLittleO
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → F} (hΦ : ContDiff ℝ 2 Φ) (U₀ V₀ : E) :
    (fun Δt : ℝ =>
      Φ (forwardEulerPredictor Δt U₀ V₀) -
        (Φ U₀ + Δt • fderiv ℝ Φ U₀ V₀ +
          ((1 / 2 : ℝ) * Δt ^ 2) • fderiv ℝ (fderiv ℝ Φ) U₀ V₀ V₀)) =o[𝓝 0]
      fun Δt : ℝ => Δt ^ 2 := by
  let line : ℝ → E := fun s => U₀ + s • V₀
  let g : ℝ → F := fun s => Φ (line s)
  have hline_cd : ContDiff ℝ 2 line := by unfold line; fun_prop
  have hg_cd : ContDiff ℝ 2 g := hΦ.comp hline_cd
  have hΦ_diff : Differentiable ℝ Φ := hΦ.differentiable (by decide)
  have hΦ'_diff : Differentiable ℝ (fderiv ℝ Φ) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) Φ from hΦ)).2.2.differentiable
      (by decide)
  have hderiv_g : ∀ s : ℝ, deriv g s = fderiv ℝ Φ (line s) V₀ := by
    intro s
    have h1 : HasDerivAt line V₀ s := by
      unfold line
      simpa using ((hasDerivAt_id s).smul_const V₀).const_add U₀
    exact ((hΦ_diff (line s)).hasFDerivAt.comp_hasDerivAt s h1).deriv
  have hg_1 : iteratedDeriv 1 g 0 = fderiv ℝ Φ U₀ V₀ := by
    rw [iteratedDeriv_one, hderiv_g 0]
    simp [line]
  have hg_2 : iteratedDeriv 2 g 0 = fderiv ℝ (fderiv ℝ Φ) U₀ V₀ V₀ := by
    let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F V₀
    have hline0 : HasDerivAt line V₀ 0 := by
      unfold line
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V₀).const_add U₀
    have hline_at0 : line 0 = U₀ := by simp [line]
    have hd_raw :=
      (ev.hasFDerivAt.comp (line 0) (hΦ'_diff (line 0)).hasFDerivAt).comp_hasDerivAt 0 hline0
    have hd :
        HasDerivAt (fun s : ℝ => fderiv ℝ Φ (line s) V₀)
          (fderiv ℝ (fderiv ℝ Φ) U₀ V₀ V₀) 0 := by
      simpa only [Function.comp_def, ev, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.comp_apply, hline_at0] using hd_raw
    have hfun : deriv g = fun s : ℝ => fderiv ℝ Φ (line s) V₀ := funext hderiv_g
    rw [iteratedDeriv_succ, iteratedDeriv_one, hfun, hd.deriv]
  refine (taylor_two_isLittleO hg_cd 0).congr_left ?_
  intro Δt
  have hg_0 : g 0 = Φ U₀ := by simp [g, line]
  have hg_step : g (0 + Δt) = Φ (forwardEulerPredictor Δt U₀ V₀) := by
    simp [g, line, forwardEulerPredictor_apply]
  rw [hg_step, hg_0, hg_1, hg_2]

end BanachTaylor

end Papers.arxiv_2502_14284
