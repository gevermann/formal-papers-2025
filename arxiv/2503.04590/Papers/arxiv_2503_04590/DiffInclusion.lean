module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, Le Thi Thanh Hai, "Global
   Finite-time and Global Fixed-time stable Dynamical Systems for solving Inverse Quasi-variational
   inequality problems", arXiv:2503.04590v1, https://arxiv.org/abs/2503.04590.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Papers.arxiv_2503_04590.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import PaperLib.Analysis.ODE.CaratheodoryMarchaud

/-!
# Fixed-Time Stability for Differential Inclusions (`arXiv:2503.04590`, Section 5.1)

Formalization of Theorem 5.1 (Eq. (5.1), lines 697–714 of `main.tex`, citing Garg et al. 2021)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `IsClarkeRegular`: Clarke regularity of a real-valued function on a normed space (finite Clarke
  generalized directional derivative coinciding with the right-hand directional derivative).
- `diffInclusionLieDerivSet`: generalized Lie derivative set `\dot{V}(u)` along a set-valued
  vector field `Υ` using Clarke's generalized gradient `VariationalAnalysis.clarkeGradSubdiff`.
- `IsDiffInclusionFixedTimeStable`: global fixed-time stability for `\dot{u} ∈ Υ(u)` with uniform
  settling-time horizon and global forward solution existence.
- `garg_diffInclusion_lyapunov_trig_bound` and `garg_diffInclusion_isFixedTimeStable`
  (**Theorem 5.1**): under
  `sup \dot{V}(u) ≤ -(s₁ V(u)^{1 - 1/ν} + s₂ V(u)^{1 + 1/ν})` (`s₁, s₂ > 0`, `ν > 1`), every
  trajectory satisfies `V(u(t)) ≤ (√(s₁/s₂) tan(π/2 - (√(s₁ s₂)/ν) t))^ν` for
  `0 < t < ν π / (2 √(s₁ s₂))` and `u(t) = ū` for all `t ≥ ν π / (2 √(s₁ s₂))`, establishing
  global fixed-time stability (with global existence via Carathéodory–Marchaud retraction).
-/

public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace NNReal Pointwise Topology

namespace Papers.arxiv_2503_04590

/-! ### 1. Clarke Regularity and Generalized Lie Derivatives (Section 5.1) -/

section ClarkeAndLieDeriv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A real-valued function `V : H → ℝ` is *Clarke regular* if for every `u, v : H`, its Clarke
generalized directional derivative is finite and equals the right-hand directional derivative at
`u` in direction `v`. -/
@[expose] def IsClarkeRegular (V : H → ℝ) : Prop :=
  ∀ u v : H, ∃ d : ℝ, (d : EReal) = VariationalAnalysis.clarkeDirDeriv V u v ∧
    Tendsto (fun t : ℝ ↦ (V (u + t • v) - V u) / t) (𝓝[>] (0 : ℝ)) (𝓝 d)

/-- Characterization of `IsClarkeRegular`. -/
@[simp, grind =]
theorem isClarkeRegular_iff {V : H → ℝ} :
    IsClarkeRegular V ↔
      ∀ u v : H, ∃ d : ℝ, (d : EReal) = VariationalAnalysis.clarkeDirDeriv V u v ∧
        Tendsto (fun t : ℝ ↦ (V (u + t • v) - V u) / t) (𝓝[>] (0 : ℝ)) (𝓝 d) :=
  Iff.rfl

/-- Every continuously Fréchet differentiable function `V : H → ℝ` with gradient `g : H → H`
is Clarke regular. -/
theorem HasFDerivAt.isClarkeRegular_of_continuous {V : H → ℝ} {g : H → H}
    (hV : ∀ u : H, HasFDerivAt V (innerSL ℝ (g u)) u) (hg : Continuous g) :
    IsClarkeRegular V := by
  intro u v
  have hstrict : HasStrictFDerivAt V (innerSL ℝ (g u)) u :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (Filter.Eventually.of_forall hV)
      ((innerSL ℝ).continuous.continuousAt.comp hg.continuousAt)
  refine ⟨⟪g u, v⟫_ℝ, ?_, ?_⟩
  · rw [hstrict.clarkeDirDeriv_eq v, innerSL_apply_apply]
  have hline : HasDerivAt (fun t : ℝ ↦ V (u + t • v)) ⟪g u, v⟫_ℝ 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    have hV0 : HasFDerivAt V (innerSL ℝ (g u)) (u + (0 : ℝ) • v) := by simpa using hV u
    exact hV0.comp_hasDerivAt 0 h1
  have hslope := hasDerivAt_iff_tendsto_slope.mp hline
  have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
      eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ ne_of_gt ht⟩
  exact (hslope.comp h0).congr fun t ↦ by
    simp [slope, vsub_eq_sub, div_eq_inv_mul]

/-- Generalized Lie derivative set `\dot{V}(u)` (line 707 of `main.tex`) of `V` along a
set-valued map `Υ : H → Set H`: the set of `w : ℝ` realized as `⟪z, v⟫_ℝ = w` for all
`z ∈ clarkeGradSubdiff V u` by some velocity `v ∈ Υ u`. -/
@[expose] def diffInclusionLieDerivSet (Υ : H → Set H) (V : H → ℝ) (u : H) : Set ℝ :=
  {w : ℝ | ∃ v ∈ Υ u, ∀ z ∈ VariationalAnalysis.clarkeGradSubdiff V u, ⟪z, v⟫_ℝ = w}

/-- Characterization of membership in `diffInclusionLieDerivSet`. -/
@[simp, grind =]
theorem mem_diffInclusionLieDerivSet_iff {Υ : H → Set H} {V : H → ℝ} {u : H} {w : ℝ} :
    w ∈ diffInclusionLieDerivSet Υ V u ↔
      ∃ v ∈ Υ u, ∀ z ∈ VariationalAnalysis.clarkeGradSubdiff V u, ⟪z, v⟫_ℝ = w :=
  Iff.rfl

/-- Chain rule for a locally Lipschitz, Clarke regular function `V` along a curve `γ` at a point
`t` where both `γ` and `V ∘ γ` are differentiable: the scalar derivative `(V ∘ γ)'(t)` belongs
to `diffInclusionLieDerivSet Υ V (γ t)` whenever `γ'(t) ∈ Υ (γ t)`. -/
private lemma hasDerivAt_comp_mem_diffInclusionLieDerivSet {Υ : H → Set H} {V : H → ℝ}
    (hV_lip : LocallyLipschitz V) (hV_reg : IsClarkeRegular V)
    {γ : ℝ → H} {v : H} {d t : ℝ} (hv_mem : v ∈ Υ (γ t))
    (hγ_deriv : HasDerivAt γ v t) (hV_deriv : HasDerivAt (fun s ↦ V (γ s)) d t) :
    d ∈ diffInclusionLieDerivSet Υ V (γ t) := by
  refine ⟨v, hv_mem, fun z hz ↦ ?_⟩
  obtain ⟨K, U, hU_nhds, hlip_U⟩ := hV_lip (γ t)
  have hγ_cont : ContinuousAt γ t := hγ_deriv.continuousAt
  have ht_add : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
    have h := (tendsto_const_nhds (x := t)).add
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun h : ℝ ↦ h) (𝓝[>] (0 : ℝ)) (𝓝 0))
    rwa [add_zero] at h
  have ht_sub : Tendsto (fun h : ℝ ↦ t - h) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
    have h := (tendsto_const_nhds (x := t)).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun h : ℝ ↦ h) (𝓝[>] (0 : ℝ)) (𝓝 0))
    rwa [sub_zero] at h
  have h0_add : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] (0 : ℝ)) (𝓝[≠] t) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨ht_add,
      eventually_of_mem self_mem_nhdsWithin fun _ hh ↦ ne_of_gt (lt_add_of_pos_right t hh)⟩
  have h0_sub : Tendsto (fun h : ℝ ↦ t - h) (𝓝[>] (0 : ℝ)) (𝓝[≠] t) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨ht_sub, eventually_of_mem self_mem_nhdsWithin fun _ hh ↦ ne_of_lt (sub_lt_self t hh)⟩
  have h1 : Tendsto (fun h : ℝ ↦ (V (γ (t + h)) - V (γ t)) / h) (𝓝[>] (0 : ℝ)) (𝓝 d) :=
    ((hasDerivAt_iff_tendsto_slope.mp hV_deriv).comp h0_add).congr fun h ↦ by
      simp [slope, vsub_eq_sub, div_eq_inv_mul]
  have hdiff_zero : Tendsto (fun h : ℝ ↦
      (V (γ (t + h)) - V (γ t)) / h - (V (γ t + h • v) - V (γ t)) / h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hquot : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (γ (t + h) - γ t) - v‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [← tendsto_zero_iff_norm_tendsto_zero]
      have hsub :=
        ((hasDerivAt_iff_tendsto_slope.mp hγ_deriv).comp h0_add).sub (tendsto_const_nhds (x := v))
      rw [sub_self] at hsub
      exact hsub.congr fun h ↦ by simp [slope, vsub_eq_sub, add_sub_cancel_left]
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hquot.const_mul (K : ℝ))
    have hev1 : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), γ (t + h) ∈ U := (hγ_cont.tendsto.comp ht_add) hU_nhds
    have hev2 : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), γ t + h • v ∈ U := by
      have hline_cont : ContinuousAt (fun h : ℝ ↦ γ t + h • v) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hU0 : U ∈ 𝓝 (γ t + (0 : ℝ) • v) := by simpa only [zero_smul, add_zero] using hU_nhds
      exact (hline_cont.tendsto.mono_left nhdsWithin_le_nhds) hU0
    filter_upwards [self_mem_nhdsWithin, hev1, hev2] with h (hh : 0 < h) hU1 hU2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, ← sub_div, abs_div, abs_of_pos hh]
    have hlip_h :
        |V (γ (t + h)) - V (γ t + h • v)| ≤ (K : ℝ) * ‖γ (t + h) - (γ t + h • v)‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using
        hlip_U.dist_le_mul (γ (t + h)) hU1 (γ t + h • v) hU2
    have hsub_num : V (γ (t + h)) - V (γ t) - (V (γ t + h • v) - V (γ t)) =
        V (γ (t + h)) - V (γ t + h • v) := by ring
    rw [hsub_num]
    calc |V (γ (t + h)) - V (γ t + h • v)| / h
        ≤ ((K : ℝ) * ‖γ (t + h) - (γ t + h • v)‖) / h :=
          div_le_div_of_nonneg_right hlip_h hh.le
      _ = (K : ℝ) * ‖h⁻¹ • (γ (t + h) - γ t) - v‖ := by
          have heq : h⁻¹ • (γ (t + h) - γ t) - v = h⁻¹ • (γ (t + h) - (γ t + h • v)) := by
            rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ hh.ne']; abel
          rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
          ring
  have hd_right : (d : EReal) = VariationalAnalysis.clarkeDirDeriv V (γ t) v := by
    obtain ⟨dR, hdR_eq, hdR_tendsto⟩ := hV_reg (γ t) v
    have h2 : Tendsto (fun h : ℝ ↦ (V (γ (t + h)) - V (γ t)) / h) (𝓝[>] (0 : ℝ)) (𝓝 dR) := by
      simpa using hdiff_zero.add hdR_tendsto
    rw [tendsto_nhds_unique h1 h2, hdR_eq]
  have h1_neg :
      Tendsto (fun h : ℝ ↦ (V (γ (t - h)) - V (γ t)) / (-h)) (𝓝[>] (0 : ℝ)) (𝓝 d) :=
    ((hasDerivAt_iff_tendsto_slope.mp hV_deriv).comp h0_sub).congr fun h ↦ by
      simp [slope, vsub_eq_sub, div_eq_inv_mul]
  have hdiff_neg : Tendsto (fun h : ℝ ↦
      (V (γ (t - h)) - V (γ t)) / (-h) + (V (γ t + h • (-v)) - V (γ t)) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hquot : Tendsto (fun h : ℝ ↦ ‖(-h)⁻¹ • (γ (t - h) - γ t) - v‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [← tendsto_zero_iff_norm_tendsto_zero]
      have hsub :=
        ((hasDerivAt_iff_tendsto_slope.mp hγ_deriv).comp h0_sub).sub (tendsto_const_nhds (x := v))
      rw [sub_self] at hsub
      exact hsub.congr fun h ↦ by simp [slope, vsub_eq_sub, sub_sub_cancel_left]
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hquot.const_mul (K : ℝ))
    have hev1 : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), γ (t - h) ∈ U := (hγ_cont.tendsto.comp ht_sub) hU_nhds
    have hev2 : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), γ t + h • (-v) ∈ U := by
      have hline_cont : ContinuousAt (fun h : ℝ ↦ γ t + h • (-v)) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hU0 : U ∈ 𝓝 (γ t + (0 : ℝ) • (-v)) := by simpa only [zero_smul, add_zero] using hU_nhds
      exact (hline_cont.tendsto.mono_left nhdsWithin_le_nhds) hU0
    filter_upwards [self_mem_nhdsWithin, hev1, hev2] with h (hh : 0 < h) hU1 hU2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    have hsub_num :
        (V (γ (t - h)) - V (γ t)) / (-h) + (V (γ t + h • (-v)) - V (γ t)) / h =
          (V (γ t + h • (-v)) - V (γ (t - h))) / h := by ring
    rw [hsub_num, abs_div, abs_of_pos hh, abs_sub_comm]
    have hlip_h :
        |V (γ (t - h)) - V (γ t + h • (-v))| ≤ (K : ℝ) * ‖γ (t - h) - (γ t + h • (-v))‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using
        hlip_U.dist_le_mul (γ (t - h)) hU1 (γ t + h • (-v)) hU2
    calc |V (γ (t - h)) - V (γ t + h • (-v))| / h
        ≤ ((K : ℝ) * ‖γ (t - h) - (γ t + h • (-v))‖) / h :=
          div_le_div_of_nonneg_right hlip_h hh.le
      _ = (K : ℝ) * ‖(-h)⁻¹ • (γ (t - h) - γ t) - v‖ := by
          have heq : (-h)⁻¹ • (γ (t - h) - γ t) - v =
              -(h⁻¹ • (γ (t - h) - (γ t + h • (-v)))) := by
            simp only [inv_neg, neg_smul, smul_sub, smul_add, smul_neg, inv_smul_smul₀ hh.ne']
            abel
          rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
          ring
  have hd_left : ((-d : ℝ) : EReal) = VariationalAnalysis.clarkeDirDeriv V (γ t) (-v) := by
    obtain ⟨dL, hdL_eq, hdL_tendsto⟩ := hV_reg (γ t) (-v)
    have h2 : Tendsto (fun h : ℝ ↦ (V (γ (t - h)) - V (γ t)) / (-h)) (𝓝[>] (0 : ℝ))
        (𝓝 (-dL)) := by
      have hsub := hdiff_neg.sub hdL_tendsto
      simpa using hsub
    have heq : d = -dL := tendsto_nhds_unique h1_neg h2
    have hneg : -d = dL := by linarith
    rw [hneg, hdL_eq]
  have hle1 : ⟪z, v⟫_ℝ ≤ d := by
    rw [← EReal.coe_le_coe_iff, hd_right]
    exact VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.mp hz v
  have hle2 : ⟪z, -v⟫_ℝ ≤ -d := by
    rw [← EReal.coe_le_coe_iff, hd_left]
    exact VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.mp hz (-v)
  rw [inner_neg_right] at hle2
  linarith

end ClarkeAndLieDeriv

/-! ### 2. Fixed-Time Stability for Differential Inclusions (Theorem 5.1) -/

section Theorem51

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Global fixed-time stability of an equilibrium `uBar` for the differential inclusion
`\dot{u} ∈ Υ(u)` (`ODE.IsDiffInclusionSol (fun x ↦ -Υ x) u`) with uniform settling horizon
`Tmax ≥ 0` (Theorem 5.1, lines 709–713 of `main.tex`).
-/
@[expose] def IsDiffInclusionFixedTimeStable (Υ : H → Set H) (uBar : H) (Tmax : ℝ) : Prop :=
  (0 : H) ∈ Υ uBar ∧ 0 ≤ Tmax ∧
    (∀ u₀ : H, ∃ u : ℝ → H, ODE.IsDiffInclusionSol (fun x ↦ -Υ x) u ∧ u 0 = u₀) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ u₀ : H, dist u₀ uBar < δ → ∀ u : ℝ → H,
      ODE.IsDiffInclusionSol (fun x ↦ -Υ x) u → u 0 = u₀ → ∀ t ≥ 0, dist (u t) uBar < ε) ∧
    (∀ u₀ : H, ∀ u : ℝ → H, ODE.IsDiffInclusionSol (fun x ↦ -Υ x) u → u 0 = u₀ →
      ∀ t ≥ Tmax, u t = uBar)

/-- Every locally Lipschitz real-valued function on `ℝ` is Lipschitz on any compact interval
`Set.Icc a b`. -/
private lemma locallyLipschitz_lipschitzOnWith_Icc {g : ℝ → ℝ} (hg : LocallyLipschitz g)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ K : ℝ≥0, LipschitzOnWith K g (Set.Icc a b) := by
  have hball : ∀ t ∈ Set.Icc a b, ∃ K : ℝ≥0, ∃ r > (0 : ℝ),
      LipschitzOnWith K g (Metric.ball t r) := by
    intro t _
    obtain ⟨K, U, hU, hlip⟩ := hg t
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨K, r, hr, hlip.mono hsub⟩
  choose K r hr hlip using hball
  let ι := {t : ℝ // t ∈ Set.Icc a b}
  obtain ⟨S, hScov⟩ := isCompact_Icc.elim_finite_subcover
    (fun i : ι ↦ Metric.ball i.1 (r i.1 i.2 / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (half_pos (hr t ht))⟩)
  have hS_ne : S.Nonempty := by
    have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hScov ha)
    exact ⟨i, hi⟩
  let δ : ℝ := min 1 (S.inf' hS_ne fun i ↦ r i.1 i.2 / 2)
  have hδ_pos : 0 < δ :=
    lt_min zero_lt_one ((Finset.lt_inf'_iff hS_ne).mpr fun i _ ↦ half_pos (hr i.1 i.2))
  let Kmax : ℝ≥0 := S.sup' hS_ne fun i ↦ K i.1 i.2
  have hsmall : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |y - x| < δ →
      |g y - g x| ≤ (Kmax : ℝ) * |y - x| := by
    intro x hx y hy hxy
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hScov hx)
    rw [Metric.mem_ball, Real.dist_eq] at hxi
    have hri : δ ≤ r i.1 i.2 / 2 := (min_le_right _ _).trans (Finset.inf'_le _ hi)
    have hxi_ball : x ∈ Metric.ball i.1 (r i.1 i.2) := by
      rw [Metric.mem_ball, Real.dist_eq]; linarith [half_pos (hr i.1 i.2)]
    have hyi_ball : y ∈ Metric.ball i.1 (r i.1 i.2) := by
      rw [Metric.mem_ball, Real.dist_eq]
      calc |y - i.1| = |(y - x) + (x - i.1)| := by ring_nf
        _ ≤ |y - x| + |x - i.1| := abs_add_le _ _
        _ < δ + r i.1 i.2 / 2 := add_lt_add hxy hxi
        _ ≤ r i.1 i.2 := by linarith
    have hd := (hlip i.1 i.2).dist_le_mul y hyi_ball x hxi_ball
    rw [Real.dist_eq, Real.dist_eq] at hd
    have hKi : (K i.1 i.2 : ℝ) ≤ (Kmax : ℝ) :=
      NNReal.coe_le_coe.mpr (Finset.le_sup' (fun j : ι ↦ K j.1 j.2) hi)
    exact hd.trans (mul_le_mul_of_nonneg_right hKi (abs_nonneg _))
  refine ⟨Kmax, LipschitzOnWith.of_dist_le_mul fun y hy x hx ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  suffices hle : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      |g v - g u| ≤ (Kmax : ℝ) * (v - u) by
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hle x y hx hy hxy
    · rw [abs_sub_comm (g y) (g x), abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hle y x hy hx hyx
  intro u v hu hv huv
  obtain ⟨N, hN⟩ := exists_nat_gt ((v - u) / δ)
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let h : ℝ := (v - u) / ((N : ℝ) + 1)
  have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr huv) hN1.le
  have hh_lt : h < δ := by
    rw [div_lt_iff₀ hN1]
    have h1 : v - u < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  let z : ℕ → ℝ := fun k ↦ u + (k : ℝ) * h
  have hz_mem : ∀ k ≤ N + 1, z k ∈ Set.Icc a b := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hk
    have hkh_le : (k : ℝ) * h ≤ v - u := by
      calc (k : ℝ) * h ≤ ((N : ℝ) + 1) * h := mul_le_mul_of_nonneg_right hk_le hh_nn
        _ = v - u := mul_div_cancel₀ _ hN1.ne'
    have hz_ge : a ≤ z k := hu.1.trans (by dsimp [z]; nlinarith)
    have hz_le : z k ≤ b := by dsimp [z]; linarith [hv.2]
    exact ⟨hz_ge, hz_le⟩
  have hz_end : z (N + 1) = v := by
    dsimp [z, h]; push_cast; rw [mul_div_cancel₀ _ hN1.ne']; ring
  have hstep : ∀ k ≤ N, |g (z (k + 1)) - g u| ≤ (Kmax : ℝ) * (((k + 1 : ℕ) : ℝ) * h) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hz1 : z 1 - z 0 = h := by dsimp [z]; ring
      have h1 := hsmall (z 0) (hz_mem 0 (Nat.zero_le _)) (z 1) (hz_mem 1 (by omega))
        (by rw [hz1, abs_of_nonneg hh_nn]; exact hh_lt)
      simpa [z, hz1, abs_of_nonneg hh_nn] using h1
    | succ k ih =>
      intro hk
      have ih' := ih (Nat.le_of_succ_le hk)
      have hzk : z (k + 2) - z (k + 1) = h := by dsimp [z]; push_cast; ring
      have h1 := hsmall (z (k + 1)) (hz_mem (k + 1) (by omega))
        (z (k + 2)) (hz_mem (k + 2) (by omega))
        (by rw [hzk, abs_of_nonneg hh_nn]; exact hh_lt)
      rw [hzk, abs_of_nonneg hh_nn] at h1
      calc |g (z (k + 2)) - g u|
          = |(g (z (k + 2)) - g (z (k + 1))) + (g (z (k + 1)) - g u)| := by ring_nf
        _ ≤ |g (z (k + 2)) - g (z (k + 1))| + |g (z (k + 1)) - g u| := abs_add_le _ _
        _ ≤ (Kmax : ℝ) * h + (Kmax : ℝ) * (((k + 1 : ℕ) : ℝ) * h) := add_le_add h1 ih'
        _ = (Kmax : ℝ) * (((k + 2 : ℕ) : ℝ) * h) := by push_cast; ring
  have hfinal := hstep N le_rfl
  rw [hz_end] at hfinal
  have hprod : (((N + 1 : ℕ) : ℝ) * h) = v - u := by
    dsimp [h]; push_cast; exact mul_div_cancel₀ _ hN1.ne'
  rwa [hprod] at hfinal

/-- Scalar Lyapunov-composition properties along any finite-horizon differential inclusion
solution `u` on `[0, T]` (`T > 0`): `v(t) := V(u(t))` is Lipschitz on `[0, T]`, antitone on
`[0, T]`, and satisfies `deriv v s ≤ -(s₁ * v(s)^{1 - 1/ν} + s₂ * v(s)^{1 + 1/ν})` a.e. on
`{s ∈ [0, T] | u(s) ≠ uBar}`. -/
private lemma lyapunov_comp_properties_on [CompleteSpace H] {Υ : H → Set H} {uBar : H}
    {V : H → ℝ} {s₁ s₂ ν T : ℝ}
    (hΥ : ODE.IsMarchaudMap Υ) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hT : 0 < T)
    (hV_zero : V uBar = 0) (hV_pos : ∀ u, u ≠ uBar → 0 < V u)
    (hV_lip : LocallyLipschitz V) (hV_reg : IsClarkeRegular V)
    (hV_diss : ∀ u, u ≠ uBar → ∀ w ∈ diffInclusionLieDerivSet Υ V u,
      w ≤ -(s₁ * V u ^ (1 - 1 / ν) + s₂ * V u ^ (1 + 1 / ν)))
    {u : ℝ → H} (hu : ODE.IsDiffInclusionSolOn (fun x ↦ -Υ x) T u) :
    (∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ V (u t)) (Set.Icc 0 T)) ∧
      AntitoneOn (fun t ↦ V (u t)) (Set.Icc 0 T) ∧
      ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
        u s ≠ uBar →
          HasDerivAt (fun t ↦ V (u t)) (deriv (fun t ↦ V (u t)) s) s ∧
          deriv (fun t ↦ V (u t)) s ≤
            -(s₁ * V (u s) ^ (1 - 1 / ν) + s₂ * V (u s) ^ (1 + 1 / ν)) := by
  have hΥ_neg_loc : ODE.IsLocallyBoundedSetValued (fun x ↦ -Υ x) := by
    intro x
    obtain ⟨U, hU, M, hM⟩ := hΥ.2.2.2 x
    refine ⟨U, hU, M, fun y hy w hw ↦ ?_⟩
    rw [Set.mem_neg] at hw
    simpa using hM y hy (-w) hw
  obtain ⟨Ku, hu_lip⟩ :=
    ODE.IsDiffInclusionSolOn.lipschitzOnWith_of_isLocallyBounded hΥ_neg_loc hT.le hu
  let v : ℝ → ℝ := fun t ↦ V (u t)
  have hv_nn : ∀ t : ℝ, 0 ≤ v t := fun t ↦ by
    rcases eq_or_ne (u t) uBar with heq | hne
    · simp [v, heq, hV_zero]
    · exact (hV_pos (u t) hne).le
  have hv_loc_lip : LocallyLipschitz (fun t ↦ V (u (max 0 (min t T)))) := by
    let u_ext : ℝ → H := fun t ↦ u (max 0 (min t T))
    have hu_ext_lip : LipschitzWith Ku u_ext := by
      refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
      have hm₁ : max 0 (min t₁ T) ∈ Set.Icc 0 T :=
        ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
      have hm₂ : max 0 (min t₂ T) ∈ Set.Icc 0 T :=
        ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
      have hclamp : dist (max 0 (min t₁ T)) (max 0 (min t₂ T)) ≤ dist t₁ t₂ := by
        rw [Real.dist_eq, Real.dist_eq]
        have hmin_le : ∀ x y : ℝ, min x T ≤ min y T + |x - y| := fun x y ↦ by
          rcases min_cases y T with ⟨hy, _⟩ | ⟨hT', _⟩
          · rw [hy]; linarith [min_le_left x T, le_abs_self (x - y)]
          · rw [hT']; linarith [min_le_right x T, abs_nonneg (x - y)]
        have hmax_le : ∀ x y : ℝ, max 0 (min x T) - max 0 (min y T) ≤ |x - y| := fun x y ↦ by
          have h1 : min x T ≤ max 0 (min y T) + |x - y| :=
            (hmin_le x y).trans (add_le_add_left (le_max_right 0 (min y T)) _)
          have h2 : (0 : ℝ) ≤ max 0 (min y T) + |x - y| :=
            add_nonneg (le_max_left 0 _) (abs_nonneg _)
          linarith [max_le h2 h1]
        exact abs_sub_le_iff.mpr ⟨hmax_le t₁ t₂, by rw [abs_sub_comm]; exact hmax_le t₂ t₁⟩
      calc dist (u_ext t₁) (u_ext t₂)
          ≤ (Ku : ℝ) * dist (max 0 (min t₁ T)) (max 0 (min t₂ T)) :=
            hu_lip.dist_le_mul _ hm₁ _ hm₂
        _ ≤ (Ku : ℝ) * dist t₁ t₂ := mul_le_mul_of_nonneg_left hclamp (Ku.2)
    exact hV_lip.comp hu_ext_lip.locallyLipschitz
  obtain ⟨Kv, hv_ext_lip⟩ := locallyLipschitz_lipschitzOnWith_Icc hv_loc_lip hT.le
  have hv_lip : LipschitzOnWith Kv v (Set.Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    have hm₁ : max 0 (min t₁ T) = t₁ := by rw [min_eq_left ht₁.2, max_eq_right ht₁.1]
    have hm₂ : max 0 (min t₂ T) = t₂ := by rw [min_eq_left ht₂.2, max_eq_right ht₂.1]
    have hd := hv_ext_lip.dist_le_mul t₁ ht₁ t₂ ht₂
    simpa [v, hm₁, hm₂] using hd
  have hv_ac : _root_.AbsolutelyContinuousOnInterval v 0 T := by
    have h_uIcc : LipschitzOnWith Kv v (uIcc 0 T) := by rwa [uIcc_of_le hT.le]
    exact h_uIcc.absolutelyContinuousOnInterval
  obtain ⟨vel, hvel_int, hvel_rep, hvel_mem⟩ := hu
  have hae_vel : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), HasDerivAt u (vel s) s :=
    ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hvel_int hvel_rep
  have hae_v : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), HasDerivAt v (deriv v s) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hae_u := hv_ac.ae_differentiableAt
    rw [uIcc_of_le hT.le] at hae_u
    filter_upwards [hae_u] with s hs hs_mem
    exact (hs hs_mem).hasDerivAt
  have hae_ne0 : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), s ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ 0 by simp [ae_iff, measure_singleton]] with s hs _
    exact hs
  have hae_neT : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), s ≠ T := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ T by simp [ae_iff, measure_singleton]] with s hs _
    exact hs
  have hae_bound : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      u s ≠ uBar →
        HasDerivAt v (deriv v s) s ∧
        deriv v s ≤ -(s₁ * v s ^ (1 - 1 / ν) + s₂ * v s ^ (1 + 1 / ν)) := by
    filter_upwards [hae_vel, hae_v, hvel_mem] with s hdu hdv hmem hne
    refine ⟨hdv, ?_⟩
    have hvel_pos_mem : vel s ∈ Υ (u s) := by
      rw [Set.mem_neg] at hmem
      simpa using hmem
    have hlie : deriv v s ∈ diffInclusionLieDerivSet Υ V (u s) :=
      hasDerivAt_comp_mem_diffInclusionLieDerivSet hV_lip hV_reg hvel_pos_mem hdu hdv
    exact hV_diss (u s) hne (deriv v s) hlie
  have hae_nonpos : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), deriv v s ≤ 0 := by
    filter_upwards [hae_bound, hae_v, ae_restrict_mem measurableSet_Icc, hae_ne0, hae_neT]
      with s hb hdv hs_mem hs0 hsT
    rcases eq_or_ne (u s) uBar with heq | hne
    · have hmin : IsLocalMin v s := by
        filter_upwards [Ioo_mem_nhds (hs_mem.1.lt_of_ne' hs0) (hs_mem.2.lt_of_ne hsT)] with r _
        have hvs : v s = 0 := by simp [v, heq, hV_zero]
        rw [hvs]
        exact hv_nn r
      exact (hmin.hasDerivAt_eq_zero hdv).le
    · obtain ⟨_, hle⟩ := hb hne
      have hvs_pos : 0 < v s := hV_pos (u s) hne
      have h1 : 0 ≤ s₁ * v s ^ (1 - 1 / ν) :=
        mul_nonneg hs₁.le (Real.rpow_nonneg hvs_pos.le _)
      have h2 : 0 ≤ s₂ * v s ^ (1 + 1 / ν) :=
        mul_nonneg hs₂.le (Real.rpow_nonneg hvs_pos.le _)
      linarith
  have hv_anti : AntitoneOn v (Set.Icc 0 T) := by
    intro a ha b hb hab
    have hsub_uIcc : uIcc a b ⊆ uIcc 0 T := by
      rw [uIcc_of_le hab, uIcc_of_le hT.le]
      exact Set.Icc_subset_Icc ha.1 hb.2
    have hint : v b - v a = ∫ s in a..b, deriv v s :=
      (_root_.AbsolutelyContinuousOnInterval.integral_deriv_eq_sub (hv_ac.mono hsub_uIcc)).symm
    have hnonpos_int : ∫ s in a..b, deriv v s ≤ 0 := by
      have h0 : ∫ _ in a..b, (0 : ℝ) = 0 := by simp
      rw [← h0]
      refine intervalIntegral.integral_mono_ae_restrict hab
        (_root_.AbsolutelyContinuousOnInterval.intervalIntegrable_deriv (hv_ac.mono hsub_uIcc))
        intervalIntegrable_const ?_
      rw [ae_restrict_iff' measurableSet_Icc] at hae_nonpos
      filter_upwards [ae_restrict_of_ae hae_nonpos, ae_restrict_mem measurableSet_Icc]
        with s hs hs_icc
      exact hs ⟨ha.1.trans hs_icc.1, hs_icc.2.trans hb.2⟩
    linarith
  exact ⟨⟨Kv, hv_lip⟩, hv_anti, hae_bound⟩

/-- Scalar arctan-tan comparison on `[0, b]` (`b > 0`) for a strictly positive Lipschitz function
`v : ℝ → ℝ` satisfying `deriv v s ≤ -(s₁ * (v s)^{1 - 1/ν} + s₂ * (v s)^{1 + 1/ν})` a.e. on
`[0, b]`: necessarily `b < π ν / (2 √(s₁ s₂))` and
`v b ≤ (√(s₁/s₂) tan(π/2 - (√(s₁ s₂)/ν) b))^ν`. -/
private lemma scalar_arctan_bound_on {s₁ s₂ ν b : ℝ} {v : ℝ → ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hν : 1 < ν) (hb : 0 < b)
    (hv_lip : ∃ K : ℝ≥0, LipschitzOnWith K v (Set.Icc 0 b))
    (hv_pos : ∀ s ∈ Set.Icc 0 b, 0 < v s)
    (hv_d : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 b)),
      HasDerivAt v (deriv v s) s ∧
      deriv v s ≤ -(s₁ * v s ^ (1 - 1 / ν) + s₂ * v s ^ (1 + 1 / ν))) :
    b < Real.pi * ν / (2 * Real.sqrt (s₁ * s₂)) ∧
      v b ≤ (Real.sqrt (s₁ / s₂) *
        Real.tan (Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * b)) ^ ν := by
  obtain ⟨Kv, hv_lipK⟩ := hv_lip
  have hν_pos : 0 < ν := zero_lt_one.trans hν
  let c : ℝ := Real.sqrt (s₁ / s₂)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hs₁ hs₂)
  let ω : ℝ := Real.sqrt (s₁ * s₂) / ν
  have hsq_pos : 0 < Real.sqrt (s₁ * s₂) := Real.sqrt_pos.mpr (mul_pos hs₁ hs₂)
  have hω_pos : 0 < ω := div_pos hsq_pos hν_pos
  let φ : ℝ → ℝ := fun s ↦ Real.arctan (c⁻¹ * (v s) ^ (1 / ν))
  have hv_cont : ContinuousOn v (Set.Icc 0 b) := hv_lipK.continuousOn
  obtain ⟨smin, hsmin_mem, hsmin_le⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, hb.le⟩ hv_cont
  let m : ℝ := v smin
  have hm_pos : 0 < m := hv_pos smin hsmin_mem
  have hm_le : ∀ s ∈ Set.Icc 0 b, m ≤ v s := fun s hs ↦ hsmin_le hs
  let ψ : ℝ → ℝ := fun z ↦ Real.arctan (c⁻¹ * z ^ (1 / ν))
  let Lψ : ℝ := c⁻¹ * (1 / ν) * m ^ (1 / ν - 1)
  have hLψ_nn : 0 ≤ Lψ := by positivity
  have hψ_lip : ∀ x y : ℝ, m ≤ x → m ≤ y → |ψ y - ψ x| ≤ Lψ * |y - x| := by
    suffices hle : ∀ x y : ℝ, m ≤ x → x ≤ y → |ψ y - ψ x| ≤ Lψ * (y - x) by
      intro x y hx hy
      rcases le_total x y with hxy | hyx
      · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hle x y hx hxy
      · rw [abs_sub_comm (ψ y) (ψ x), abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hyx)]
        exact hle y x hy hyx
    intro x y hx hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hdiff_on : DifferentiableOn ℝ ψ (Set.Icc x y) := by
        intro z hz
        have hz_pos : 0 < z := hm_pos.trans_le (hx.trans hz.1)
        have h1 : HasDerivAt (fun w : ℝ ↦ c⁻¹ * w ^ (1 / ν))
            (c⁻¹ * ((1 / ν) * z ^ (1 / ν - 1))) z :=
          ((Real.hasDerivAt_rpow_const (Or.inl hz_pos.ne')).const_mul c⁻¹)
        exact ((Real.hasDerivAt_arctan _).comp z h1).differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ψ (deriv ψ) hlt
        hdiff_on.continuousOn (fun z hz ↦ ((hdiff_on z ⟨hz.1.le, hz.2.le⟩).differentiableAt
          (Icc_mem_nhds hz.1 hz.2)).hasDerivAt)
      have hξ_pos : 0 < ξ := hm_pos.trans_le (hx.trans hξ.1.le)
      have hderiv_ξ : HasDerivAt ψ
          (1 / (1 + (c⁻¹ * ξ ^ (1 / ν)) ^ 2) * (c⁻¹ * ((1 / ν) * ξ ^ (1 / ν - 1)))) ξ := by
        have h1 : HasDerivAt (fun w : ℝ ↦ c⁻¹ * w ^ (1 / ν))
            (c⁻¹ * ((1 / ν) * ξ ^ (1 / ν - 1))) ξ :=
          ((Real.hasDerivAt_rpow_const (Or.inl hξ_pos.ne')).const_mul c⁻¹)
        exact (Real.hasDerivAt_arctan _).comp ξ h1
      rw [hderiv_ξ.deriv] at hslope
      have hsub_eq : ψ y - ψ x =
          (1 / (1 + (c⁻¹ * ξ ^ (1 / ν)) ^ 2)) * (c⁻¹ * ((1 / ν) * ξ ^ (1 / ν - 1))) * (y - x) := by
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
        exact hslope.symm
      rw [hsub_eq, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy)]
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hxy)
      have hdenom_ge : 1 ≤ 1 + (c⁻¹ * ξ ^ (1 / ν)) ^ 2 := by
        nlinarith [sq_nonneg (c⁻¹ * ξ ^ (1 / ν))]
      have hinv_le : 1 / (1 + (c⁻¹ * ξ ^ (1 / ν)) ^ 2) ≤ 1 :=
        div_le_one_of_le₀ hdenom_ge (by linarith)
      have hexp_nonpos : 1 / ν - 1 ≤ 0 := by
        have : 1 / ν < 1 := (div_lt_one hν_pos).mpr hν
        linarith
      have hrpow_le : ξ ^ (1 / ν - 1) ≤ m ^ (1 / ν - 1) :=
        Real.rpow_le_rpow_of_nonpos hm_pos (hx.trans hξ.1.le) hexp_nonpos
      have hpos1 : 0 ≤ c⁻¹ * ((1 / ν) * ξ ^ (1 / ν - 1)) := by positivity
      rw [abs_of_nonneg (mul_nonneg (div_nonneg zero_le_one (by linarith)) hpos1)]
      calc 1 / (1 + (c⁻¹ * ξ ^ (1 / ν)) ^ 2) * (c⁻¹ * ((1 / ν) * ξ ^ (1 / ν - 1)))
          ≤ 1 * (c⁻¹ * ((1 / ν) * ξ ^ (1 / ν - 1))) :=
            mul_le_mul_of_nonneg_right hinv_le hpos1
        _ = c⁻¹ * (1 / ν) * ξ ^ (1 / ν - 1) := by ring
        _ ≤ Lψ := mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  let Kφ : ℝ≥0 := ⟨Lψ, hLψ_nn⟩ * Kv
  have hφ_lip : LipschitzOnWith Kφ φ (Set.Icc 0 b) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy x hx ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have h1 := hψ_lip (v x) (v y) (hm_le x hx) (hm_le y hy)
    have h2 := hv_lipK.dist_le_mul y hy x hx
    rw [Real.dist_eq, Real.dist_eq] at h2
    have hcoe : (Kφ : ℝ) = Lψ * (Kv : ℝ) := rfl
    calc |φ y - φ x| ≤ Lψ * |v y - v x| := h1
      _ ≤ Lψ * ((Kv : ℝ) * |y - x|) := mul_le_mul_of_nonneg_left h2 hLψ_nn
      _ = (Kφ : ℝ) * |y - x| := by rw [hcoe]; ring
  have hφ_ac : _root_.AbsolutelyContinuousOnInterval φ 0 b := by
    have h_uIcc : LipschitzOnWith Kφ φ (uIcc 0 b) := by rwa [uIcc_of_le hb.le]
    exact h_uIcc.absolutelyContinuousOnInterval
  have hae_φ : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 b)), HasDerivAt φ (deriv φ s) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hae_u := hφ_ac.ae_differentiableAt
    rw [uIcc_of_le hb.le] at hae_u
    filter_upwards [hae_u] with s hs hs_mem
    exact (hs hs_mem).hasDerivAt
  have hae_φ_le : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 b)), deriv φ s ≤ -ω := by
    filter_upwards [hv_d, hae_φ, ae_restrict_mem measurableSet_Icc] with s ⟨hdv, hle_v⟩ hdφ hs_mem
    have hvs_pos : 0 < v s := hv_pos s hs_mem
    have h1 : HasDerivAt (fun z ↦ c⁻¹ * (v z) ^ (1 / ν))
        (c⁻¹ * ((1 / ν) * (v s) ^ (1 / ν - 1) * deriv v s)) s :=
      ((hdv.rpow_const (p := 1 / ν) (Or.inl hvs_pos.ne')).congr_deriv (by ring)).const_mul c⁻¹
    have h2 : HasDerivAt φ
        (1 / (1 + (c⁻¹ * (v s) ^ (1 / ν)) ^ 2) *
          (c⁻¹ * ((1 / ν) * (v s) ^ (1 / ν - 1) * deriv v s))) s :=
      (Real.hasDerivAt_arctan _).comp s h1
    have hd_eq : deriv φ s =
        1 / (1 + (c⁻¹ * (v s) ^ (1 / ν)) ^ 2) *
          (c⁻¹ * ((1 / ν) * (v s) ^ (1 / ν - 1) * deriv v s)) :=
      hdφ.deriv.symm.trans h2.deriv
    rw [hd_eq]
    have hfac_nn :
        0 ≤ 1 / (1 + (c⁻¹ * (v s) ^ (1 / ν)) ^ 2) * (c⁻¹ * ((1 / ν) * (v s) ^ (1 / ν - 1))) := by
      positivity
    have hmul :
        1 / (1 + (c⁻¹ * (v s) ^ (1 / ν)) ^ 2) *
            (c⁻¹ * ((1 / ν) * (v s) ^ (1 / ν - 1) * deriv v s)) ≤
          (1 / (1 + (c⁻¹ * (v s) ^ (1 / ν)) ^ 2) * (c⁻¹ * ((1 / ν) * (v s) ^ (1 / ν - 1)))) *
            (-(s₁ * v s ^ (1 - 1 / ν) + s₂ * v s ^ (1 + 1 / ν))) := by
      have hassoc :
          1 / (1 + (c⁻¹ * (v s) ^ (1 / ν)) ^ 2) *
              (c⁻¹ * ((1 / ν) * (v s) ^ (1 / ν - 1) * deriv v s)) =
            (1 / (1 + (c⁻¹ * (v s) ^ (1 / ν)) ^ 2) * (c⁻¹ * ((1 / ν) * (v s) ^ (1 / ν - 1)))) *
              deriv v s := by ring
      rw [hassoc]
      exact mul_le_mul_of_nonneg_left hle_v hfac_nn
    refine hmul.trans_eq ?_
    set x : ℝ := (v s) ^ (1 / ν)
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hvs_pos _
    have hrpow_one : (v s) ^ (1 / ν - 1) * (v s) ^ (1 - 1 / ν) = 1 := by
      rw [← Real.rpow_add hvs_pos]
      have : 1 / ν - 1 + (1 - 1 / ν) = 0 := by ring
      rw [this, Real.rpow_zero]
    have hrpow_sq : (v s) ^ (1 / ν - 1) * (v s) ^ (1 + 1 / ν) = x ^ 2 := by
      rw [← Real.rpow_add hvs_pos]
      have hexp : 1 / ν - 1 + (1 + 1 / ν) = (1 / ν) * 2 := by ring
      rw [hexp, Real.rpow_mul hvs_pos.le, Real.rpow_two]
    have hc_sq : c ^ 2 = s₁ / s₂ := Real.sq_sqrt (div_nonneg hs₁.le hs₂.le)
    have hc_prod : c * Real.sqrt (s₁ * s₂) = s₁ := by
      dsimp [c]
      rw [← Real.sqrt_mul (div_nonneg hs₁.le hs₂.le)]
      have hdiv_mul : s₁ / s₂ * (s₁ * s₂) = s₁ ^ 2 := by field_simp [hs₂.ne']
      rw [hdiv_mul, Real.sqrt_sq hs₁.le]
    have hdenom_pos : 0 < 1 + (c⁻¹ * x) ^ 2 := by positivity
    have hnum_eq : (v s) ^ (1 / ν - 1) * (s₁ * v s ^ (1 - 1 / ν) + s₂ * v s ^ (1 + 1 / ν)) =
        s₁ * (1 + (c⁻¹ * x) ^ 2) := by
      calc (v s) ^ (1 / ν - 1) * (s₁ * v s ^ (1 - 1 / ν) + s₂ * v s ^ (1 + 1 / ν))
          = s₁ * ((v s) ^ (1 / ν - 1) * (v s) ^ (1 - 1 / ν)) +
              s₂ * ((v s) ^ (1 / ν - 1) * (v s) ^ (1 + 1 / ν)) := by ring
        _ = s₁ + s₂ * x ^ 2 := by rw [hrpow_one, hrpow_sq]; ring
        _ = s₁ * (1 + (c⁻¹ * x) ^ 2) := by
            rw [mul_pow, inv_pow, hc_sq]
            field_simp [hs₁.ne', hs₂.ne']
    have hstep1 :
        (1 / (1 + (c⁻¹ * x) ^ 2) * (c⁻¹ * ((1 / ν) * (v s) ^ (1 / ν - 1)))) *
            (-(s₁ * v s ^ (1 - 1 / ν) + s₂ * v s ^ (1 + 1 / ν))) =
          -(s₁ / (c * ν)) := by
      calc (1 / (1 + (c⁻¹ * x) ^ 2) * (c⁻¹ * ((1 / ν) * (v s) ^ (1 / ν - 1)))) *
              (-(s₁ * v s ^ (1 - 1 / ν) + s₂ * v s ^ (1 + 1 / ν)))
          = -(1 / (1 + (c⁻¹ * x) ^ 2) * c⁻¹ * (1 / ν) *
              ((v s) ^ (1 / ν - 1) * (s₁ * v s ^ (1 - 1 / ν) + s₂ * v s ^ (1 + 1 / ν)))) := by ring
        _ = -(1 / (1 + (c⁻¹ * x) ^ 2) * c⁻¹ * (1 / ν) * (s₁ * (1 + (c⁻¹ * x) ^ 2))) := by
              rw [hnum_eq]
        _ = -(s₁ / (c * ν)) := by
              clear hc_prod
              field_simp [hdenom_pos.ne', hc_pos.ne', hν_pos.ne']
    refine hstep1.trans ?_
    dsimp [ω]
    clear hc_sq
    calc -(s₁ / (c * ν))
        = -((c * Real.sqrt (s₁ * s₂)) / (c * ν)) := by rw [hc_prod]
      _ = -(Real.sqrt (s₁ * s₂) / ν) := by
          clear hc_prod
          field_simp [hc_pos.ne', hν_pos.ne']
  have hφ_int_eq : φ b - φ 0 = ∫ s in (0 : ℝ)..b, deriv φ s :=
    (_root_.AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hφ_ac).symm
  have hφ_int_le : ∫ s in (0 : ℝ)..b, deriv φ s ≤ -ω * b := by
    have hconst_le : ∫ s in (0 : ℝ)..b, deriv φ s ≤ ∫ _ in (0 : ℝ)..b, (-ω) :=
      intervalIntegral.integral_mono_ae_restrict hb.le
        (_root_.AbsolutelyContinuousOnInterval.intervalIntegrable_deriv hφ_ac)
        intervalIntegrable_const hae_φ_le
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hconst_le
  have hφb_pos : 0 < φ b := by
    dsimp [φ]
    rw [Real.arctan_pos]
    exact mul_pos (inv_pos.mpr hc_pos) (Real.rpow_pos_of_pos (hv_pos b ⟨hb.le, le_rfl⟩) _)
  have hφ0_lt : φ 0 < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hφb_le : φ b ≤ Real.pi / 2 - ω * b := by linarith
  have hb_lt : b < Real.pi * ν / (2 * Real.sqrt (s₁ * s₂)) := by
    have hωb_lt : ω * b < Real.pi / 2 := by linarith
    dsimp [ω] at hωb_lt
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hν_pos zero_lt_two] at hωb_lt
    rw [lt_div_iff₀ (mul_pos zero_lt_two hsq_pos)]
    linarith
  refine ⟨hb_lt, ?_⟩
  have harg_gt : 0 < Real.pi / 2 - ω * b := by linarith
  have harg_lt : Real.pi / 2 - ω * b < Real.pi / 2 := by linarith [mul_pos hω_pos hb]
  have htan_le : Real.tan (φ b) ≤ Real.tan (Real.pi / 2 - ω * b) := by
    rcases eq_or_lt_of_le hφb_le with heq | hlt
    · rw [heq]
    · exact (Real.tan_lt_tan_of_lt_of_lt_pi_div_two
        (by linarith : -(Real.pi / 2) < φ b) harg_lt hlt).le
  have htan_φb : Real.tan (φ b) = c⁻¹ * (v b) ^ (1 / ν) := Real.tan_arctan _
  rw [htan_φb] at htan_le
  have hrpow_le : (v b) ^ (1 / ν) ≤ c * Real.tan (Real.pi / 2 - ω * b) := by
    have hmul := mul_le_mul_of_nonneg_left htan_le hc_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul
  have hv_b_nn : 0 ≤ v b := (hv_pos b ⟨hb.le, le_rfl⟩).le
  calc v b = ((v b) ^ (1 / ν)) ^ ν := by
        rw [← Real.rpow_mul hv_b_nn, one_div_mul_cancel hν_pos.ne', Real.rpow_one]
    _ ≤ (c * Real.tan (Real.pi / 2 - ω * b)) ^ ν :=
        Real.rpow_le_rpow (Real.rpow_nonneg hv_b_nn _) hrpow_le hν_pos.le

/-- Finite-horizon version of Theorem 5.1 (lines 697–714 of `main.tex`): along any solution `u` on
`[0, T]` (`T > 0`) of `\dot{u} ∈ Υ(u)` (`ODE.IsDiffInclusionSolOn (fun x ↦ -Υ x) T u`), `V(u(t))`
obeys the trigonometric upper bound for `0 < t < min T (ν π / (2 √(s₁ s₂)))` and vanishes for all
`t ∈ [ν π / (2 √(s₁ s₂)), T]`. -/
theorem garg_diffInclusion_lyapunov_trig_bound_on [CompleteSpace H] {Υ : H → Set H} {uBar : H}
    {V : H → ℝ} {s₁ s₂ ν T : ℝ}
    (hΥ : ODE.IsMarchaudMap Υ) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hν : 1 < ν) (hT : 0 < T)
    (hV_zero : V uBar = 0) (hV_pos : ∀ u, u ≠ uBar → 0 < V u)
    (hV_lip : LocallyLipschitz V) (hV_reg : IsClarkeRegular V)
    (hV_diss : ∀ u, u ≠ uBar → ∀ w ∈ diffInclusionLieDerivSet Υ V u,
      w ≤ -(s₁ * V u ^ (1 - 1 / ν) + s₂ * V u ^ (1 + 1 / ν)))
    {u : ℝ → H} (hu : ODE.IsDiffInclusionSolOn (fun x ↦ -Υ x) T u) :
    (∀ t : ℝ, 0 < t → t ≤ T → t < Real.pi * ν / (2 * Real.sqrt (s₁ * s₂)) →
      V (u t) ≤ (Real.sqrt (s₁ / s₂) *
        Real.tan (Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * t)) ^ ν) ∧
      (∀ t : ℝ, Real.pi * ν / (2 * Real.sqrt (s₁ * s₂)) ≤ t → t ≤ T → u t = uBar) := by
  obtain ⟨⟨Kv, hv_lip⟩, hv_anti, hae_bound⟩ :=
    lyapunov_comp_properties_on hΥ hs₁ hs₂ hT hV_zero hV_pos hV_lip hV_reg hV_diss hu
  have hν_pos : 0 < ν := zero_lt_one.trans hν
  have hsq_pos : 0 < Real.sqrt (s₁ * s₂) := Real.sqrt_pos.mpr (mul_pos hs₁ hs₂)
  let Tmax : ℝ := Real.pi * ν / (2 * Real.sqrt (s₁ * s₂))
  have hTmax_pos : 0 < Tmax := div_pos (mul_pos Real.pi_pos hν_pos) (mul_pos zero_lt_two hsq_pos)
  have hv_nn : ∀ t : ℝ, 0 ≤ V (u t) := fun t ↦ by
    rcases eq_or_ne (u t) uBar with heq | hne
    · simp [heq, hV_zero]
    · exact (hV_pos (u t) hne).le
  have hpos_imp : ∀ b : ℝ, 0 < b → b ≤ T → 0 < V (u b) →
      b < Tmax ∧
        V (u b) ≤ (Real.sqrt (s₁ / s₂) *
          Real.tan (Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * b)) ^ ν := by
    intro b hb hbT hvb_pos
    have hsub_Icc : Set.Icc (0 : ℝ) b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hbT
    have hv_pos_b : ∀ s ∈ Set.Icc (0 : ℝ) b, 0 < V (u s) := fun s hs ↦
      hvb_pos.trans_le (hv_anti (hsub_Icc hs) ⟨hb.le, hbT⟩ hs.2)
    have hae_b : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) b)),
        HasDerivAt (fun t ↦ V (u t)) (deriv (fun t ↦ V (u t)) s) s ∧
        deriv (fun t ↦ V (u t)) s ≤
          -(s₁ * V (u s) ^ (1 - 1 / ν) + s₂ * V (u s) ^ (1 + 1 / ν)) := by
      rw [ae_restrict_iff' measurableSet_Icc] at hae_bound ⊢
      filter_upwards [hae_bound] with s hs hs_b
      have hne_s : u s ≠ uBar := fun heq ↦ by
        have := hv_pos_b s hs_b
        simp [heq, hV_zero] at this
      exact hs (hsub_Icc hs_b) hne_s
    exact scalar_arctan_bound_on hs₁ hs₂ hν hb ⟨Kv, hv_lip.mono hsub_Icc⟩ hv_pos_b hae_b
  refine ⟨fun t ht0 htT _ ↦ ?_, fun t ht_ge htT ↦ ?_⟩
  · rcases eq_or_lt_of_le (hv_nn t) with hzero | hpos
    · rw [← hzero]
      have ht_lt : t < Tmax := by assumption
      have harg_pos : 0 < Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * t := by
        dsimp [Tmax] at ht_lt
        rw [lt_div_iff₀ (mul_pos zero_lt_two hsq_pos)] at ht_lt
        have h1 : (Real.sqrt (s₁ * s₂) / ν) * t < Real.pi / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ hν_pos zero_lt_two]
          linarith
        linarith
      have harg_le : Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * t ≤ Real.pi / 2 := by
        nlinarith [div_pos hsq_pos hν_pos]
      have htan_nn : 0 ≤ Real.tan (Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * t) :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two harg_pos.le harg_le
      exact Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) htan_nn) _
    · exact (hpos_imp t ht0 htT hpos).2
  · by_contra hne
    have hpos : 0 < V (u t) := hV_pos (u t) hne
    have ht_lt := (hpos_imp t (hTmax_pos.trans_le ht_ge) htT hpos).1
    linarith

/-- Global trigonometric Lyapunov bound along any trajectory `u` of `\dot{u} ∈ Υ(u)`
(Theorem 5.1, lines 703–713 of `main.tex`). -/
theorem garg_diffInclusion_lyapunov_trig_bound [CompleteSpace H] {Υ : H → Set H} {uBar : H}
    {V : H → ℝ} {s₁ s₂ ν : ℝ}
    (hΥ : ODE.IsMarchaudMap Υ) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hν : 1 < ν)
    (hV_zero : V uBar = 0) (hV_pos : ∀ u, u ≠ uBar → 0 < V u)
    (hV_lip : LocallyLipschitz V) (hV_reg : IsClarkeRegular V)
    (hV_diss : ∀ u, u ≠ uBar → ∀ w ∈ diffInclusionLieDerivSet Υ V u,
      w ≤ -(s₁ * V u ^ (1 - 1 / ν) + s₂ * V u ^ (1 + 1 / ν)))
    {u : ℝ → H} (hu : ODE.IsDiffInclusionSol (fun x ↦ -Υ x) u) :
    (∀ t : ℝ, 0 < t → t < Real.pi * ν / (2 * Real.sqrt (s₁ * s₂)) →
      V (u t) ≤ (Real.sqrt (s₁ / s₂) *
        Real.tan (Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * t)) ^ ν) ∧
      (∀ t : ℝ, Real.pi * ν / (2 * Real.sqrt (s₁ * s₂)) ≤ t → u t = uBar) := by
  refine ⟨fun t ht0 ht_lt ↦ ?_, fun t ht_ge ↦ ?_⟩
  · have hT : 0 < t + 1 := by linarith
    exact (garg_diffInclusion_lyapunov_trig_bound_on hΥ hs₁ hs₂ hν hT hV_zero hV_pos
      hV_lip hV_reg hV_diss (hu.2 (t + 1) hT)).1 t ht0 (by linarith) ht_lt
  · have hν_pos : 0 < ν := zero_lt_one.trans hν
    have hsq_pos : 0 < Real.sqrt (s₁ * s₂) := Real.sqrt_pos.mpr (mul_pos hs₁ hs₂)
    have hTmax_pos : 0 < Real.pi * ν / (2 * Real.sqrt (s₁ * s₂)) :=
      div_pos (mul_pos Real.pi_pos hν_pos) (mul_pos zero_lt_two hsq_pos)
    have hT : 0 < t + 1 := by linarith
    exact (garg_diffInclusion_lyapunov_trig_bound_on hΥ hs₁ hs₂ hν hT hV_zero hV_pos
      hV_lip hV_reg hV_diss (hu.2 (t + 1) hT)).2 t ht_ge (by linarith)

private lemma exists_isDiffInclusionSol_of_lyapunov [ProperSpace H]
    {Υ : H → Set H} {uBar : H} {V : H → ℝ} {s₁ s₂ ν : ℝ}
    (hΥ : ODE.IsMarchaudMap Υ) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hV_zero : V uBar = 0) (hV_pos : ∀ u, u ≠ uBar → 0 < V u)
    (hV_rad : IsRadiallyUnbounded (fun x ↦ V (uBar + x)))
    (hV_lip : LocallyLipschitz V) (hV_reg : IsClarkeRegular V)
    (hV_diss : ∀ u, u ≠ uBar → ∀ w ∈ diffInclusionLieDerivSet Υ V u,
      w ≤ -(s₁ * V u ^ (1 - 1 / ν) + s₂ * V u ^ (1 + 1 / ν)))
    (u₀ : H) :
    ∃ u : ℝ → H, ODE.IsDiffInclusionSol (fun x ↦ -Υ x) u ∧ u 0 = u₀ := by
  have : FiniteDimensional ℝ H :=
    FiniteDimensional.of_isCompact_closedBall ℝ zero_lt_one (isCompact_closedBall (0 : H) 1)
  let M : ℝ := V u₀ + 1
  obtain ⟨R, hR_pos, hR⟩ := hV_rad (M + 1)
  let π : H → H := fun x ↦ uBar + ODE.radialRetract R (x - uBar)
  have hπ_cont : Continuous π :=
    continuous_const.add
      ((ODE.continuous_radialRetract hR_pos.le).comp (continuous_id.sub continuous_const))
  have hπ_mem : ∀ x : H, π x ∈ closedBall uBar R := fun x ↦ by
    simpa [π, mem_closedBall, dist_eq_norm] using ODE.norm_radialRetract_le hR_pos.le (x - uBar)
  have hπ_id : ∀ x : H, V x ≤ M → π x = x := fun x hx ↦ by
    have hlt : ‖x - uBar‖ < R := by
      by_contra hnot
      have := hR (x - uBar) (not_lt.mp hnot)
      dsimp only at this
      rw [add_sub_cancel] at this
      linarith
    simp [π, ODE.radialRetract_eq_self_of_le hlt.le]
  let K : H → Set H := fun x ↦ Υ (π x)
  have hK : ODE.IsMarchaudMap K := by
    refine ⟨fun x ↦ hΥ.1 (π x), fun x ↦ hΥ.2.1 (π x), ?_, ?_⟩
    · exact hΥ.2.2.1.preimage (hπ_cont.prodMap continuous_id)
    · intro x
      obtain ⟨U, hU, M_loc, hM_loc⟩ := hΥ.2.2.2 (π x)
      exact ⟨π ⁻¹' U, hπ_cont.continuousAt.preimage_mem_nhds hU, M_loc, fun y hy w hw ↦
        hM_loc (π y) hy w hw⟩
  obtain ⟨MK, hMK_nn, hMK⟩ := hΥ.2.2.2.exists_bound_on_isCompact (isCompact_closedBall uBar R)
  have hK_bdd : ∀ x : H, ∀ w ∈ K x, ‖w‖ ≤ MK := fun x w hw ↦ hMK (π x) (hπ_mem x) w hw
  obtain ⟨γ, hγ0, hγ_sol⟩ := ODE.exists_isNonautDiffInclusionSolFrom_caratheodory_marchaud
    (f := fun (_ : ℝ) (_ : H) ↦ (0 : H)) hK hMK_nn hK_bdd (t₀ := 0)
    (fun _ _ _ ↦ aestronglyMeasurable_const) (fun _ ↦ continuous_const)
    (fun _ _ ↦ ⟨0, le_rfl, ae_of_all _ fun _ _ ↦ by simp⟩) u₀
  have hγ_K : ODE.IsNonautDiffInclusionSolFrom (fun _ x ↦ K x) 0 γ := by
    refine hγ_sol.mono_field fun _ _ x y hy ↦ ?_
    simpa using hy
  have hV_cont : Continuous V := hV_lip.continuous
  have hγ_V_cont : ContinuousOn (fun t ↦ V (γ t)) (Set.Ici 0) :=
    hV_cont.comp_continuousOn hγ_K.1
  have hγ_bound : ∀ t ≥ (0 : ℝ), V (γ t) ≤ M := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁_nn, ht₁_gt⟩ := hnot
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ M ≤ V (γ t)}
    have hS_ne : S.Nonempty := ⟨t₁, ht₁_nn, ht₁_gt.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
    let tStar : ℝ := sInf S
    have htStar_nn : 0 ≤ tStar := le_csInf hS_ne fun _ ht ↦ ht.1
    have hM_le_tStar : M ≤ V (γ tStar) := by
      by_contra hlt
      push Not at hlt
      have hnhds : (fun t ↦ V (γ t)) ⁻¹' Set.Iio M ∈ 𝓝[Set.Ici 0] tStar :=
        (hγ_V_cont tStar htStar_nn).preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds hlt)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
      obtain ⟨s, hs_mem, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : tStar < tStar + δ)
      have htStar_le_s : tStar ≤ s := csInf_le hS_bdd hs_mem
      have hs_ball : s ∈ Metric.ball tStar δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hV_s_lt : V (γ s) < M := hδ ⟨hs_ball, hs_mem.1⟩
      exact not_le_of_gt hV_s_lt hs_mem.2
    have htStar_pos : 0 < tStar := by
      refine lt_of_le_of_ne htStar_nn fun h0 ↦ ?_
      rw [← h0, hγ0] at hM_le_tStar
      linarith
    have h_lt_on : ∀ t : ℝ, 0 ≤ t → t < tStar → V (γ t) < M := by
      intro t ht0 ht_lt
      by_contra hge
      exact not_le_of_gt ht_lt (csInf_le hS_bdd ⟨ht0, not_lt.mp hge⟩)
    have htStar_le_M : V (γ tStar) ≤ M := by
      let seq : ℕ → ℝ := fun n ↦ tStar - min (tStar / 2) (1 / ((n : ℝ) + 1))
      have hseq_tendsto : Tendsto seq atTop (𝓝 tStar) := by
        have hmin_tendsto : Tendsto (fun n : ℕ ↦ min (tStar / 2) (1 / ((n : ℝ) + 1)))
            atTop (𝓝 0) := by
          refine squeeze_zero (fun n ↦ (lt_min (half_pos htStar_pos) (by positivity)).le)
            (fun n ↦ min_le_right _ _) ?_
          exact tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [seq] using tendsto_const_nhds.sub hmin_tendsto
      have hseq_within : Tendsto seq atTop (𝓝[Set.Ici 0] tStar) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hseq_tendsto, Eventually.of_forall fun n ↦ ?_⟩
        change 0 ≤ seq n
        dsimp [seq]
        linarith [min_le_left (tStar / 2) (1 / ((n : ℝ) + 1))]
      refine le_of_tendsto ((hγ_V_cont tStar htStar_nn).tendsto.comp hseq_within)
        (Eventually.of_forall fun n ↦ ?_)
      have hmin_pos : 0 < min (tStar / 2) (1 / ((n : ℝ) + 1)) :=
        lt_min (half_pos htStar_pos) (by positivity)
      exact (h_lt_on (seq n)
        (by dsimp [seq]; linarith [min_le_left (tStar / 2) (1 / ((n : ℝ) + 1))])
        (by dsimp [seq]; linarith)).le
    have h_le_Icc : ∀ t ∈ Set.Icc 0 tStar, V (γ t) ≤ M := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · exact htStar_le_M
      · exact (h_lt_on t ht.1 ht_lt).le
    obtain ⟨v, hv_int, hv_rep, hv_mem⟩ := hγ_K.2 tStar htStar_pos
    have hsol_tStar : ODE.IsDiffInclusionSolOn (fun x ↦ -Υ x) tStar γ := by
      refine ⟨v, hv_int, hv_rep, ?_⟩
      filter_upwards [hv_mem, ae_restrict_mem measurableSet_Icc] with t ht_mem ht_icc
      rw [Set.mem_neg, neg_neg]
      have hpi : π (γ t) = γ t := hπ_id (γ t) (h_le_Icc t ht_icc)
      simpa [K, hpi] using ht_mem
    obtain ⟨_, hv_anti, _⟩ := lyapunov_comp_properties_on hΥ hs₁ hs₂ htStar_pos hV_zero hV_pos
      hV_lip hV_reg hV_diss hsol_tStar
    have hle0 := hv_anti ⟨le_rfl, htStar_pos.le⟩ ⟨htStar_pos.le, le_rfl⟩ htStar_pos.le
    dsimp only at hle0
    rw [hγ0] at hle0
    linarith
  refine ⟨γ, ?_, hγ0⟩
  rw [ODE.isDiffInclusionSol_iff_isNonautDiffInclusionSolFrom]
  refine ⟨hγ_K.1, fun T hT ↦ ?_⟩
  obtain ⟨v, hv_int, hv_rep, hv_mem⟩ := hγ_K.2 T hT
  refine ⟨v, hv_int, hv_rep, ?_⟩
  filter_upwards [hv_mem, ae_restrict_mem measurableSet_Icc] with t ht_mem ht_icc
  have hpi : π (γ t) = γ t := hπ_id (γ t) (hγ_bound t ht_icc.1)
  have hmemΥ : v t ∈ Υ (γ t) := by simpa [K, hpi] using ht_mem
  simpa [Set.mem_neg] using hmemΥ

/-- **Theorem 5.1** (lines 697–714 of `main.tex`, citing Garg et al. 2021):
if `Υ` is a Marchaud set-valued map on a proper real Hilbert space `H` with `0 ∈ Υ uBar` and `V`
is a positive definite, radially unbounded, locally Lipschitz, Clarke regular Lyapunov function
vanishing at `uBar` with `sup \dot{V}(u) ≤ -(s₁ V(u)^{1 - 1/ν} + s₂ V(u)^{1 + 1/ν})`
(`s₁, s₂ > 0`, `ν > 1`), then `uBar` is globally fixed-time stable for `\dot{u} ∈ Υ(u)` with
uniform settling-time bound `Tmax = ν π / (2 √(s₁ s₂))`. -/
theorem garg_diffInclusion_isFixedTimeStable [ProperSpace H] {Υ : H → Set H} {uBar : H}
    {V : H → ℝ} {s₁ s₂ ν : ℝ}
    (hΥ : ODE.IsMarchaudMap Υ) (huBar : (0 : H) ∈ Υ uBar)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hν : 1 < ν)
    (hV_zero : V uBar = 0) (hV_pos : ∀ u, u ≠ uBar → 0 < V u)
    (hV_rad : IsRadiallyUnbounded (fun x ↦ V (uBar + x)))
    (hV_lip : LocallyLipschitz V) (hV_reg : IsClarkeRegular V)
    (hV_diss : ∀ u, u ≠ uBar → ∀ w ∈ diffInclusionLieDerivSet Υ V u,
      w ≤ -(s₁ * V u ^ (1 - 1 / ν) + s₂ * V u ^ (1 + 1 / ν))) :
    IsDiffInclusionFixedTimeStable Υ uBar (Real.pi * ν / (2 * Real.sqrt (s₁ * s₂))) := by
  have hν_pos : 0 < ν := zero_lt_one.trans hν
  have hsq_pos : 0 < Real.sqrt (s₁ * s₂) := Real.sqrt_pos.mpr (mul_pos hs₁ hs₂)
  let Tmax : ℝ := Real.pi * ν / (2 * Real.sqrt (s₁ * s₂))
  have hTmax_pos : 0 < Tmax := div_pos (mul_pos Real.pi_pos hν_pos) (mul_pos zero_lt_two hsq_pos)
  have hV_cont : Continuous V := hV_lip.continuous
  refine ⟨huBar, hTmax_pos.le,
    fun u₀ ↦ exists_isDiffInclusionSol_of_lyapunov hΥ hs₁ hs₂ hV_zero hV_pos hV_rad hV_lip
      hV_reg hV_diss u₀,
    ?_, fun u₀ u hu _ t ht ↦
      (garg_diffInclusion_lyapunov_trig_bound hΥ hs₁ hs₂ hν hV_zero hV_pos
        hV_lip hV_reg hV_diss hu).2 t ht⟩
  intro ε hε
  rcases subsingleton_or_nontrivial H with _ | _
  · exact ⟨1, zero_lt_one, fun _ _ u _ _ t _ ↦ by simpa [Subsingleton.elim (u t) uBar] using hε⟩
  · obtain ⟨e, he⟩ := (NormedSpace.sphere_nonempty (x := (0 : H)) (r := ε)).mpr hε.le
    have he_norm : ‖e‖ = ε := by simpa [mem_sphere_zero_iff_norm] using he
    let zε : H := uBar + e
    have hzε_norm : ‖zε - uBar‖ = ε := by simp [zε, he_norm]
    obtain ⟨r, _, hr⟩ := hV_rad (V zε)
    let K : Set H := closedBall uBar (max ε r) \ ball uBar ε
    have hzε_mem : zε ∈ K := by simp [K, dist_eq_norm, hzε_norm]
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      ((isCompact_closedBall uBar (max ε r)).diff isOpen_ball).exists_isMinOn
        ⟨zε, hzε_mem⟩ hV_cont.continuousOn
    have hm_pos : 0 < V z₀ := hV_pos z₀ fun h0 ↦ by simp [h0, hε] at hz₀_mem
    have hcoercive : ∀ z : H, ε ≤ ‖z - uBar‖ → V z₀ ≤ V z := fun z hz ↦
      (le_or_gt ‖z - uBar‖ (max ε r)).elim
        (fun hle ↦ hz₀_min ⟨by simpa [mem_closedBall, dist_eq_norm] using hle,
          by simpa [mem_ball, dist_eq_norm] using hz⟩)
        fun hgt ↦ (hz₀_min hzε_mem).trans <| by
          have := hr (z - uBar) ((le_max_right ε r).trans hgt.le)
          simpa [add_sub_cancel] using this
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
      (hV_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by rwa [hV_zero])))
    refine ⟨δ, hδ_pos, fun u₀ hu₀ u hu hu0 t ht ↦ ?_⟩
    have hVt_le : V (u t) ≤ V u₀ := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · rw [hu0]
      · obtain ⟨_, hv_anti, _⟩ := lyapunov_comp_properties_on hΥ hs₁ hs₂ ht_pos hV_zero hV_pos
          hV_lip hV_reg hV_diss (hu.2 t ht_pos)
        have h := hv_anti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
        simpa only [hu0] using h
    have hVt_lt : V (u t) < V z₀ := hVt_le.trans_lt (hball hu₀)
    rw [dist_eq_norm]
    by_contra hnot
    exact not_le_of_gt hVt_lt (hcoercive (u t) (not_lt.mp hnot))

end Theorem51

end Papers.arxiv_2503_04590
