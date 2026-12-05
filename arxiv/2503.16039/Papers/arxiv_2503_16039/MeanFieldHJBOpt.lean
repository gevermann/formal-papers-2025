module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16039.MeanFieldHJB

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Papers.arxiv_2503_16039.MultiAgentPeerLevy

/-!
# Mean-Field HJB Partial Derivatives, Strict Concavity, and Continuous Best Responses

Section 3.2 of arXiv:2503.16039v4 (Bank & Sedrakjan), part 3:

* Exact partial derivatives (`hasDerivAt_mfValueFn_*`) and mean-field HJB PDE satisfaction
  (`mfHJB_eq_zero`, `\eqref{eq:HJB_MF}`, `main.tex` L978–985).
* Strict concavity of zero-signal and active nonzero-signal HJB targets (`strictConcaveOn_*`)
  using positive unsignaled jump mass `(T₅)` rather than positive Brownian diffusion.
* Environment-parameterized and `π`-specialized best-response maps (`mfEnvBestResponseZero`,
  `mfEnvBestResponseNonzero`, `mfEnvBestResponse`, `mfBestResponseZero`, `mfBestResponseNonzero`,
  `mfBestResponse`), Berge argmax characterizations, optimality, and joint parameter continuity
  (`continuousOn_mfEnvBestResponseZero`, `continuousOn_mfEnvBestResponseNonzero`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

/-! ### 1. Private Bridge Helpers -/

private lemma mf_meanJump_env_props {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {lam : ℝ≥0} (hlam : 0 < lam)
    {νc : Measure Ec} [IsProbabilityMeasure νc] {νi : Measure Ei} [IsProbabilityMeasure νi]
    {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {aFin bFin : T → ℝ}
    {aInf bInf : ℝ} (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π) :
    ∃ (c_lo : ℝ) (f_c : Ec → ℝ), 0 < c_lo ∧ Measurable f_c ∧ (∀ ec, 1 ≤ f_c ec) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun ec ↦ (f_c ec) ^ p) νc) ∧
      AEMeasurable (mfMeanJump 𝕋 νi τ π) νc ∧
      ∀ᵐ ec ∂νc, c_lo ≤ mfMeanJump 𝕋 νi τ π ec ∧ mfMeanJump 𝕋 νi τ π ec ≤ f_c ec := by
  obtain ⟨c_lo, hc_lo, hlow⟩ := mf_tools_meanJump_lower hlam hadm haFin hbFin haInf hbInf
  obtain ⟨f_c, hf_m, hf_ge1, hf_int, hmaj⟩ :=
    mf_tools_meanJump_majorant hlam hadm haFin hbFin haInf hbInf
  exact ⟨c_lo, f_c, hc_lo, hf_m, hf_ge1, hf_int,
    (measurable_mfMeanJump 𝕋 νi τ hη hζ ((isSignalDrivenMFStrategy_iff _ π).mp hπ).1).aemeasurable,
    (hlow π hπ).2.and (hmaj π hπ)⟩

private lemma mfBarPhi_Icc_and_nonempty {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (𝕋 : Measure T) {ν : Measure E} [IsFiniteMeasure ν]
    {τ : T → InvestorType E} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))} {M c₀ : ℝ} (hc₀ : 0 < c₀) {t : T}
    (ht : IsGoodMFType ν τ hη hζ M c₀ t) {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) (z : ℝ) :
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    ∃ l u : ℝ, l ≤ u ∧ barPhi t z = Set.Icc l u ∧ (barPhi t z).Nonempty := by
  have ht' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht
  have h0 : (0 : ℝ) ∈ mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t z :=
    zero_mem_mfBarPhi_of_c0 haFin hbFin haInf hbInf hc₀
      (ht'.2.2.2.2.2.1 z).1 (ht'.2.2.2.2.2.1 z).2
  have hne : (mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t z).Nonempty := ⟨0, h0⟩
  exact ⟨mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf t z, mfBarPhiRight 𝕋 ν τ hη hζ bFin bInf t z,
    mfBarPhi_Icc_of_nonempty hne, mfBarPhi_eq_Icc 𝕋 ν τ hη hζ aFin bFin aInf bInf t z, hne⟩

/-! ### 2. Partial Derivatives and Mean-Field HJB PDE (`\eqref{eq:HJB_MF}`) -/

section HJBPDE

private lemma hasDerivAt_const_mul_rpow_eval {C p x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ C * y ^ p) (p * (C * x ^ p) / x) x := by
  convert ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul C) using 1
  rw [show x ^ p = x ^ (p - 1) * x from by rw [← Real.rpow_add_one hx.ne', sub_add_cancel]]
  field_simp [hx.ne']

section ValueFnDerivs

variable {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec] [StandardBorelSpace Ec]
  [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
  (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν] (νi : Measure Ei)
  (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
  (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (barPhi : T → ℝ → Set ℝ)
  (π : T → ℝ → ℝ) (t : T)

theorem hasDerivAt_mfValueFn_T (x xbar : ℝ) (T_hor : ℝ≥0) :
    HasDerivAt (fun s : ℝ ↦ relUtilityReal (τ t).α (τ t).θ x xbar *
        Real.exp (s * (1 - (τ t).α) * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t)))
      ((1 - (τ t).α) * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t) *
        mfValueFn 𝕋 ν νi τ hη hζ barPhi π t x xbar T_hor) (T_hor : ℝ) := by
  have hd := ((hasDerivAt_id' (T_hor : ℝ)).mul_const
    ((1 - (τ t).α) * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t))).exp.const_mul
    (relUtilityReal (τ t).α (τ t).θ x xbar)
  convert hd using 1
  · ext s; simp only [mul_assoc]
  · rw [mfValueFn_apply, mul_assoc (T_hor : ℝ)]; ring

private lemma mfValueFn_eq_mul_rpow_x {y xbar : ℝ} (hy : 0 < y) (hxbar : 0 < xbar) (T_hor : ℝ≥0) :
    mfValueFn 𝕋 ν νi τ hη hζ barPhi π t y xbar T_hor =
      (xbar ^ (-(τ t).θ * (1 - (τ t).α)) *
        Real.exp ((T_hor : ℝ) * (1 - (τ t).α) *
          ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t)) /
        (1 - (τ t).α)) * y ^ (1 - (τ t).α) := by
  rw [mfValueFn_apply, relUtilityReal_apply,
    Real.mul_rpow hy.le (Real.rpow_pos_of_pos hxbar _).le, ← Real.rpow_mul hxbar.le]; ring

theorem hasDerivAt_mfValueFn_x {x xbar : ℝ} (hx : 0 < x) (hxbar : 0 < xbar) (T_hor : ℝ≥0) :
    HasDerivAt (fun y ↦ mfValueFn 𝕋 ν νi τ hη hζ barPhi π t y xbar T_hor)
      ((1 - (τ t).α) * mfValueFn 𝕋 ν νi τ hη hζ barPhi π t x xbar T_hor / x) x := by
  let B := xbar ^ (-(τ t).θ * (1 - (τ t).α)) *
    Real.exp ((T_hor : ℝ) * (1 - (τ t).α) *
      ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t)) / (1 - (τ t).α)
  have hev : (fun y ↦ mfValueFn 𝕋 ν νi τ hη hζ barPhi π t y xbar T_hor) =ᶠ[𝓝 x]
      fun y ↦ B * y ^ (1 - (τ t).α) :=
    (eventually_gt_nhds hx).mono fun y hy ↦
      mfValueFn_eq_mul_rpow_x 𝕋 ν νi τ hη hζ barPhi π t hy hxbar T_hor
  rw [mfValueFn_eq_mul_rpow_x 𝕋 ν νi τ hη hζ barPhi π t hx hxbar T_hor]
  exact (hasDerivAt_const_mul_rpow_eval hx).congr_of_eventuallyEq hev

theorem hasDerivAt_mfValueFn_xx {x xbar : ℝ} (hx : 0 < x) (hxbar : 0 < xbar) (T_hor : ℝ≥0) :
    HasDerivAt (fun y ↦ deriv (fun u ↦ mfValueFn 𝕋 ν νi τ hη hζ barPhi π t u xbar T_hor) y)
      (-(τ t).α * (1 - (τ t).α) * mfValueFn 𝕋 ν νi τ hη hζ barPhi π t x xbar T_hor / x ^ 2)
      x := by
  let C := xbar ^ (-(τ t).θ * (1 - (τ t).α)) *
    Real.exp ((T_hor : ℝ) * (1 - (τ t).α) *
      ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t))
  have h1α : 1 - (τ t).α ≠ 0 := sub_ne_zero.mpr (τ t).α_ne_one.symm
  have heq_y {y : ℝ} (hy : 0 < y) :
      deriv (fun u ↦ mfValueFn 𝕋 ν νi τ hη hζ barPhi π t u xbar T_hor) y = C * y ^ (-(τ t).α) := by
    rw [(hasDerivAt_mfValueFn_x 𝕋 ν νi τ hη hζ barPhi π t hy hxbar T_hor).deriv,
      mfValueFn_eq_mul_rpow_x 𝕋 ν νi τ hη hζ barPhi π t hy hxbar T_hor,
      show (1 - (τ t).α) * (C / (1 - (τ t).α) * y ^ (1 - (τ t).α)) / y =
        C * (y ^ (1 - (τ t).α) / y) by field_simp [h1α],
      ← Real.rpow_sub_one hy.ne', show (1 - (τ t).α) - 1 = -(τ t).α by ring]
  have hev : (fun y ↦ deriv (fun u ↦ mfValueFn 𝕋 ν νi τ hη hζ barPhi π t u xbar T_hor) y) =ᶠ[𝓝 x]
      fun y ↦ C * y ^ (-(τ t).α) := (eventually_gt_nhds hx).mono fun _ hy ↦ heq_y hy
  have heqx : C * x ^ (-(τ t).α) =
      (1 - (τ t).α) * mfValueFn 𝕋 ν νi τ hη hζ barPhi π t x xbar T_hor / x := by
    rw [← heq_y hx, (hasDerivAt_mfValueFn_x 𝕋 ν νi τ hη hζ barPhi π t hx hxbar T_hor).deriv]
  convert (hasDerivAt_const_mul_rpow_eval (C := C) (p := -(τ t).α) hx).congr_of_eventuallyEq
    hev using 1
  rw [heqx]; ring

private lemma mfValueFn_eq_mul_rpow_xbar {x yb : ℝ} (hx : 0 < x) (hyb : 0 < yb) (T_hor : ℝ≥0) :
    mfValueFn 𝕋 ν νi τ hη hζ barPhi π t x yb T_hor =
      (x ^ (1 - (τ t).α) *
        Real.exp ((T_hor : ℝ) * (1 - (τ t).α) *
          ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t)) /
        (1 - (τ t).α)) * yb ^ (-(τ t).θ * (1 - (τ t).α)) := by
  rw [mfValueFn_apply, relUtilityReal_apply,
    Real.mul_rpow hx.le (Real.rpow_pos_of_pos hyb _).le, ← Real.rpow_mul hyb.le]; ring

theorem hasDerivAt_mfValueFn_xbar {x xbar : ℝ} (hx : 0 < x) (hxbar : 0 < xbar) (T_hor : ℝ≥0) :
    HasDerivAt (fun yb ↦ mfValueFn 𝕋 ν νi τ hη hζ barPhi π t x yb T_hor)
      (-(τ t).θ * (1 - (τ t).α) * mfValueFn 𝕋 ν νi τ hη hζ barPhi π t x xbar T_hor / xbar)
      xbar := by
  let D := x ^ (1 - (τ t).α) *
    Real.exp ((T_hor : ℝ) * (1 - (τ t).α) *
      ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t)) / (1 - (τ t).α)
  have hev : (fun yb ↦ mfValueFn 𝕋 ν νi τ hη hζ barPhi π t x yb T_hor) =ᶠ[𝓝 xbar]
      fun yb ↦ D * yb ^ (-(τ t).θ * (1 - (τ t).α)) :=
    (eventually_gt_nhds hxbar).mono fun yb hyb ↦
      mfValueFn_eq_mul_rpow_xbar 𝕋 ν νi τ hη hζ barPhi π t hx hyb T_hor
  rw [mfValueFn_eq_mul_rpow_xbar 𝕋 ν νi τ hη hζ barPhi π t hx hxbar T_hor]
  exact (hasDerivAt_const_mul_rpow_eval hxbar).congr_of_eventuallyEq hev

theorem hasDerivAt_mfValueFn_xbarxbar {x xbar : ℝ} (hx : 0 < x) (hxbar : 0 < xbar) (T_hor : ℝ≥0) :
    HasDerivAt (fun yb ↦ deriv (fun ub ↦ mfValueFn 𝕋 ν νi τ hη hζ barPhi π t x ub T_hor) yb)
      ((-(τ t).θ * (1 - (τ t).α)) * (-(τ t).θ * (1 - (τ t).α) - 1) *
        mfValueFn 𝕋 ν νi τ hη hζ barPhi π t x xbar T_hor / xbar ^ 2) xbar := by
  let c := -(τ t).θ * (x ^ (1 - (τ t).α) *
    Real.exp ((T_hor : ℝ) * (1 - (τ t).α) *
      ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t)))
  have h1α : 1 - (τ t).α ≠ 0 := sub_ne_zero.mpr (τ t).α_ne_one.symm
  have heq_yb {yb : ℝ} (hyb : 0 < yb) :
      deriv (fun ub ↦ mfValueFn 𝕋 ν νi τ hη hζ barPhi π t x ub T_hor) yb =
        c * yb ^ (-(τ t).θ * (1 - (τ t).α) - 1) := by
    rw [(hasDerivAt_mfValueFn_xbar 𝕋 ν νi τ hη hζ barPhi π t hx hyb T_hor).deriv,
      mfValueFn_eq_mul_rpow_xbar 𝕋 ν νi τ hη hζ barPhi π t hx hyb T_hor,
      show -(τ t).θ * (1 - (τ t).α) * (x ^ (1 - (τ t).α) *
          Real.exp ((T_hor : ℝ) * (1 - (τ t).α) *
            ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t)) /
          (1 - (τ t).α) * yb ^ (-(τ t).θ * (1 - (τ t).α))) / yb =
        c * (yb ^ (-(τ t).θ * (1 - (τ t).α)) / yb) by dsimp only [c]; field_simp [h1α],
      ← Real.rpow_sub_one hyb.ne']
  have hev :
      (fun yb ↦ deriv (fun ub ↦ mfValueFn 𝕋 ν νi τ hη hζ barPhi π t x ub T_hor) yb) =ᶠ[𝓝 xbar]
        fun yb ↦ c * yb ^ (-(τ t).θ * (1 - (τ t).α) - 1) :=
    (eventually_gt_nhds hxbar).mono fun _ hyb ↦ heq_yb hyb
  have heqx : c * xbar ^ (-(τ t).θ * (1 - (τ t).α) - 1) =
      -(τ t).θ * (1 - (τ t).α) * mfValueFn 𝕋 ν νi τ hη hζ barPhi π t x xbar T_hor / xbar := by
    rw [← heq_yb hxbar,
      (hasDerivAt_mfValueFn_xbar 𝕋 ν νi τ hη hζ barPhi π t hx hxbar T_hor).deriv]
  convert (hasDerivAt_const_mul_rpow_eval (C := c) (p := -(τ t).θ * (1 - (τ t).α) - 1)
    hxbar).congr_of_eventuallyEq hev using 1
  rw [heqx]; ring

theorem hasDerivAt_mfValueFn_xxbar {x xbar : ℝ} (hx : 0 < x) (hxbar : 0 < xbar) (T_hor : ℝ≥0) :
    HasDerivAt (fun yb ↦ deriv (fun y ↦ mfValueFn 𝕋 ν νi τ hη hζ barPhi π t y yb T_hor) x)
      (-(τ t).θ * (1 - (τ t).α) ^ 2 * mfValueFn 𝕋 ν νi τ hη hζ barPhi π t x xbar T_hor /
        (x * xbar)) xbar := by
  let F₀ := x ^ (-(τ t).α) *
    Real.exp ((T_hor : ℝ) * (1 - (τ t).α) *
      ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t))
  have h1α : 1 - (τ t).α ≠ 0 := sub_ne_zero.mpr (τ t).α_ne_one.symm
  have heq_yb {yb : ℝ} (hyb : 0 < yb) :
      deriv (fun y ↦ mfValueFn 𝕋 ν νi τ hη hζ barPhi π t y yb T_hor) x =
        F₀ * yb ^ (-(τ t).θ * (1 - (τ t).α)) := by
    rw [(hasDerivAt_mfValueFn_x 𝕋 ν νi τ hη hζ barPhi π t hx hyb T_hor).deriv,
      mfValueFn_eq_mul_rpow_xbar 𝕋 ν νi τ hη hζ barPhi π t hx hyb T_hor,
      show 1 - (τ t).α = -(τ t).α + 1 by ring, Real.rpow_add_one hx.ne']
    dsimp only [F₀]
    rw [show -(τ t).α + 1 = 1 - (τ t).α by ring]
    field_simp [hx.ne', h1α]
  have hev : (fun yb ↦ deriv (fun y ↦ mfValueFn 𝕋 ν νi τ hη hζ barPhi π t y yb T_hor) x) =ᶠ[𝓝 xbar]
      fun yb ↦ F₀ * yb ^ (-(τ t).θ * (1 - (τ t).α)) :=
    (eventually_gt_nhds hxbar).mono fun _ hyb ↦ heq_yb hyb
  have heqx : F₀ * xbar ^ (-(τ t).θ * (1 - (τ t).α)) =
      (1 - (τ t).α) * mfValueFn 𝕋 ν νi τ hη hζ barPhi π t x xbar T_hor / x := by
    rw [← heq_yb hxbar, (hasDerivAt_mfValueFn_x 𝕋 ν νi τ hη hζ barPhi π t hx hxbar T_hor).deriv]
  convert (hasDerivAt_const_mul_rpow_eval (C := F₀) (p := -(τ t).θ * (1 - (τ t).α))
    hxbar).congr_of_eventuallyEq hev using 1
  rw [heqx]; ring

end ValueFnDerivs

/-- Exact mean-field HJB PDE `\eqref{eq:HJB_MF}` satisfied by `mfValueFn` for every `0 < x`,
`0 < xbar`, `T_hor ≥ 0` (`main.tex` L978–985). -/
theorem mfHJB_eq_zero {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {lam : ℝ≥0} (hlam : 0 < lam)
    {νc : Measure Ec} [IsProbabilityMeasure νc] {νi : Measure Ei} [IsProbabilityMeasure νi]
    {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {M c₀ : ℝ} (hc₀ : 0 < c₀)
    {t : T} (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ}
    {aInf bInf : ℝ} (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π)
    {x xbar : ℝ} (hx : 0 < x) (hxbar : 0 < xbar) (T_hor : ℝ≥0) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    let v := mfValueFn 𝕋 ν νi τ hη hζ barPhi π t
    let vT := deriv (fun s : ℝ ↦ relUtilityReal (τ t).α (τ t).θ x xbar *
      Real.exp (s * (1 - (τ t).α) * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t)))
      (T_hor : ℝ)
    let vx := deriv (fun y ↦ v y xbar T_hor) x
    let vxx := deriv (fun y ↦ deriv (fun u ↦ v u xbar T_hor) y) x
    let vxbar := deriv (fun yb ↦ v x yb T_hor) xbar
    let vxbarxbar := deriv (fun yb ↦ deriv (fun ub ↦ v x ub T_hor) yb) xbar
    let vxxbar := deriv (fun yb ↦ deriv (fun y ↦ v y yb T_hor) x) xbar
    (-vT) + vx * x * (τ t).r +
      vxbar * xbar * (mfMeanDrift 𝕋 τ π + (1 / 2 : ℝ) * (mfMeanCommonVol 𝕋 τ π) ^ 2) +
      (1 / 2 : ℝ) * vxbarxbar * xbar ^ 2 * (mfMeanCommonVol 𝕋 τ π) ^ 2 +
      sSup ((fun φ ↦ vx * x * φ * ((τ t).κ - (τ t).r) +
          vxxbar * x * xbar * (τ t).σ₀ * φ * mfMeanCommonVol 𝕋 τ π +
          (1 / 2 : ℝ) * vxx * x ^ 2 * ((τ t).σ ^ 2 + (τ t).σ₀ ^ 2) * φ ^ 2 +
          ∫ e in {e | (τ t).ζ e = 0}, (v (x * (1 + φ * (τ t).η e))
            (xbar * mfMeanJump 𝕋 νi τ π e.1) T_hor - v x xbar T_hor) ∂ν) '' barPhi t 0) +
      ∫ z in ({0}ᶜ : Set ℝ), sSup ((fun φ ↦ ∫ e in {e | (τ t).ζ e = z},
          (v (x * (1 + φ * (τ t).η e)) (xbar * mfMeanJump 𝕋 νi τ π e.1) T_hor - v x xbar T_hor)
            ∂(mfTypeKernel ν τ hη hζ (t, z))) '' barPhi t z)
        ∂(signalMeasure ν (τ t).ζ) = 0 := by
  dsimp only
  let ν := lam • νc.prod νi
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  have ht' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht
  obtain ⟨c_lo, f_c, hc_lo, hf_m, hf_ge1, hf_int, hmc_m, hmc_bdd⟩ :=
    mf_meanJump_env_props hlam hadm haFin hbFin haInf hbInf hπ
  let α := (τ t).α; let θ := (τ t).θ
  let v := mfValueFn 𝕋 ν νi τ hη hζ barPhi π t
  let C : ℝ := (1 - α) * v x xbar T_hor
  have hC_pos : 0 < C := by
    dsimp only [C, v]; rw [mfValueFn_apply, ← mul_assoc,
      one_sub_mul_relUtilityReal _ _ _ _ (τ t).α_ne_one]
    exact mul_pos (Real.rpow_pos_of_pos (mul_pos hx (Real.rpow_pos_of_pos hxbar _)) _)
      (Real.exp_pos _)
  have hjump_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      v (x * a) (xbar * b) T_hor - v x xbar T_hor =
        C * (relUtilityReal α θ a b - relUtilityReal α θ 1 1) := by
    dsimp only [C, v]; simp only [mfValueFn_apply]
    rw [mul_comm x a, mul_comm xbar b, relUtilityReal_mul_of_pos ha hb hx hxbar,
      relUtilityReal_eq_rpow_mul_one_sub]
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (τ t).α_ne_one.symm
    field_simp [h1α]; ring
  have h0_sSup : sSup ((fun φ ↦
      deriv (fun y ↦ v y xbar T_hor) x * x * φ * ((τ t).κ - (τ t).r) +
      deriv (fun yb ↦ deriv (fun y ↦ v y yb T_hor) x) xbar * x * xbar * (τ t).σ₀ * φ *
        mfMeanCommonVol 𝕋 τ π +
      (1 / 2 : ℝ) * deriv (fun y ↦ deriv (fun u ↦ v u xbar T_hor) y) x * x ^ 2 *
        ((τ t).σ ^ 2 + (τ t).σ₀ ^ 2) * φ ^ 2 +
      ∫ e in {e | (τ t).ζ e = 0}, (v (x * (1 + φ * (τ t).η e))
        (xbar * mfMeanJump 𝕋 νi τ π e.1) T_hor - v x xbar T_hor) ∂ν) '' barPhi t 0) =
      C * sSup (mfHJBZeroTarget 𝕋 ν νi τ π t '' barPhi t 0) := by
    obtain ⟨_, _, _, _, hne0⟩ :=
      mfBarPhi_Icc_and_nonempty 𝕋 hc₀ ht haFin hbFin haInf hbInf 0
    have heq : Set.EqOn (fun φ ↦
        deriv (fun y ↦ v y xbar T_hor) x * x * φ * ((τ t).κ - (τ t).r) +
        deriv (fun yb ↦ deriv (fun y ↦ v y yb T_hor) x) xbar * x * xbar * (τ t).σ₀ * φ *
          mfMeanCommonVol 𝕋 τ π +
        (1 / 2 : ℝ) * deriv (fun y ↦ deriv (fun u ↦ v u xbar T_hor) y) x * x ^ 2 *
          ((τ t).σ ^ 2 + (τ t).σ₀ ^ 2) * φ ^ 2 +
        ∫ e in {e | (τ t).ζ e = 0}, (v (x * (1 + φ * (τ t).η e))
          (xbar * mfMeanJump 𝕋 νi τ π e.1) T_hor - v x xbar T_hor) ∂ν)
        (fun φ ↦ C * mfHJBZeroTarget 𝕋 ν νi τ π t φ) (barPhi t 0) := by
      intro φ hφ; dsimp only
      obtain ⟨_, hae⟩ := integrable_mfEnvUtility_sub_zero hc₀ ht haFin hbFin haInf hbInf
        hc_lo hf_m hf_ge1 hf_int hmc_m hmc_bdd hφ
      have hint_eq : ∫ e in {e | (τ t).ζ e = 0}, (v (x * (1 + φ * (τ t).η e))
            (xbar * mfMeanJump 𝕋 νi τ π e.1) T_hor - v x xbar T_hor) ∂ν =
          C * ∫ e in {e | (τ t).ζ e = 0}, (relUtilityReal α θ (1 + φ * (τ t).η e)
            (mfMeanJump 𝕋 νi τ π e.1) - relUtilityReal α θ 1 1) ∂ν := by
        rw [← integral_const_mul]
        exact integral_congr_ae (hae.mono fun e ⟨ha, hb⟩ ↦ hjump_eq ha hb)
      rw [hint_eq, (hasDerivAt_mfValueFn_x 𝕋 ν νi τ hη hζ barPhi π t hx hxbar T_hor).deriv,
        (hasDerivAt_mfValueFn_xxbar 𝕋 ν νi τ hη hζ barPhi π t hx hxbar T_hor).deriv,
        (hasDerivAt_mfValueFn_xx 𝕋 ν νi τ hη hζ barPhi π t hx hxbar T_hor).deriv,
        mfHJBZeroTarget_apply, mfEnvHJBZeroTarget_apply]
      dsimp only [C, α, θ]; field_simp [hx.ne', hxbar.ne']; ring
    rw [Set.image_congr heq]
    exact csSup_image_const_mul_of_pos hC_pos hne0
      (bddAbove_mfHJBZeroTarget hlam hadm hc₀ ht haFin hbFin haInf hbInf hπ)
  have hz_sSup : ∫ z in ({0}ᶜ : Set ℝ), sSup ((fun φ ↦ ∫ e in {e | (τ t).ζ e = z},
        (v (x * (1 + φ * (τ t).η e)) (xbar * mfMeanJump 𝕋 νi τ π e.1) T_hor - v x xbar T_hor)
          ∂(mfTypeKernel ν τ hη hζ (t, z))) '' barPhi t z) ∂(signalMeasure ν (τ t).ζ) =
      C * ∫ z in ({0}ᶜ : Set ℝ), sSup (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z '' barPhi t z)
        ∂(signalMeasure ν (τ t).ζ) := by
    rw [setIntegral_compl_zero_signalMeasure_eq_sum ν (τ t).ζ_meas ht'.2.2.2.1,
      setIntegral_compl_zero_signalMeasure_eq_sum ν (τ t).ζ_meas ht'.2.2.2.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    obtain ⟨_, hz0, hzpos⟩ := mem_activeAtomsFinset.mp hz
    obtain ⟨_, _, _, _, hnez⟩ :=
      mfBarPhi_Icc_and_nonempty 𝕋 hc₀ ht haFin hbFin haInf hbInf z
    have hfib : MeasurableSet {e : Ec × Ei | (τ t).ζ e = z} :=
      (τ t).ζ_meas (measurableSet_singleton z)
    have hc : mfTypeKernel ν τ hη hζ (t, z) {e | (τ t).ζ e = z}ᶜ = 0 := by
      have hu : mfTypeKernel ν τ hη hζ (t, z) Set.univ = 1 := measure_univ
      rw [← Set.union_compl_self {e | (τ t).ζ e = z},
        measure_union disjoint_compl_right hfib.compl,
        mfTypeKernel_fiber_eq_one_of_pos ν τ hη hζ hz0 hzpos] at hu
      exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
        (by simpa using hu.le))
    have hae_set : ({e | (τ t).ζ e = z} : Set (Ec × Ei)) =ᵐ[mfTypeKernel ν τ hη hζ (t, z)]
        Set.univ := (ae_iff.mpr hc).mono fun e he ↦ by simp [he]
    have heq : Set.EqOn (fun φ ↦ ∫ e in {e | (τ t).ζ e = z},
        (v (x * (1 + φ * (τ t).η e)) (xbar * mfMeanJump 𝕋 νi τ π e.1) T_hor - v x xbar T_hor)
          ∂(mfTypeKernel ν τ hη hζ (t, z)))
        (fun φ ↦ C * mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z φ) (barPhi t z) := by
      intro φ hφ; dsimp only
      obtain ⟨_, hae⟩ := integrable_mfEnvUtility_sub_jump hc₀ ht haFin hbFin haInf hbInf
        hc_lo hf_m hf_ge1 hf_int hz0 hzpos hmc_m hmc_bdd hφ
      rw [setIntegral_congr_set hae_set, setIntegral_univ, mfHJBJumpTarget_apply,
        mfEnvHJBJumpTarget_apply, ← integral_const_mul]
      exact integral_congr_ae (hae.mono fun e ⟨ha, hb⟩ ↦ hjump_eq ha hb)
    rw [Set.image_congr heq, csSup_image_const_mul_of_pos hC_pos hnez
      (bddAbove_mfHJBJumpTarget hlam hadm hc₀ ht haFin hbFin haInf hbInf hz0 hzpos hπ)]
    ring
  rw [h0_sSup, hz_sSup, (hasDerivAt_mfValueFn_T 𝕋 ν νi τ hη hζ barPhi π t x xbar T_hor).deriv,
    (hasDerivAt_mfValueFn_x 𝕋 ν νi τ hη hζ barPhi π t hx hxbar T_hor).deriv,
    (hasDerivAt_mfValueFn_xbar 𝕋 ν νi τ hη hζ barPhi π t hx hxbar T_hor).deriv,
    (hasDerivAt_mfValueFn_xbarxbar 𝕋 ν νi τ hη hζ barPhi π t hx hxbar T_hor).deriv, mfMConst_def]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (τ t).α_ne_one.symm
  dsimp only [C, α, θ]; field_simp [hx.ne', hxbar.ne', h1α]; ring

end HJBPDE

/-! ### 3. Strict Concavity of Zero- and Nonzero-Signal HJB Targets -/

section StrictConcavity

private lemma strict_concave_jump_integral {Ec Ei : Type*} [MeasurableSpace Ec]
    [MeasurableSpace Ei] {μ : Measure (Ec × Ei)} {α θ : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    {η : Ec × Ei → ℝ} {mc : Ec → ℝ} (hμ_nz : 0 < μ {e | η e ≠ 0})
    {x y a b : ℝ} (hxy : x ≠ y) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx_int : Integrable (fun e ↦ relUtilityReal α θ (1 + x * η e) (mc e.1) -
      relUtilityReal α θ 1 1) μ)
    (hx_pos : ∀ᵐ e ∂μ, 0 < 1 + x * η e ∧ 0 < mc e.1)
    (hy_int : Integrable (fun e ↦ relUtilityReal α θ (1 + y * η e) (mc e.1) -
      relUtilityReal α θ 1 1) μ)
    (hy_pos : ∀ᵐ e ∂μ, 0 < 1 + y * η e ∧ 0 < mc e.1)
    (hm_int : Integrable (fun e ↦ relUtilityReal α θ (1 + (a • x + b • y) * η e) (mc e.1) -
      relUtilityReal α θ 1 1) μ) :
    a * (∫ e, (relUtilityReal α θ (1 + x * η e) (mc e.1) - relUtilityReal α θ 1 1) ∂μ) +
      b * (∫ e, (relUtilityReal α θ (1 + y * η e) (mc e.1) - relUtilityReal α θ 1 1) ∂μ) <
      ∫ e, (relUtilityReal α θ (1 + (a • x + b • y) * η e) (mc e.1) -
        relUtilityReal α θ 1 1) ∂μ := by
  let g_u (φ : ℝ) (e : Ec × Ei) : ℝ :=
    relUtilityReal α θ (1 + φ * η e) (mc e.1) - relUtilityReal α θ 1 1
  let diff (e : Ec × Ei) : ℝ := g_u (a • x + b • y) e - (a * g_u x e + b * g_u y e)
  have hdiff_int : Integrable diff μ :=
    hm_int.sub ((hx_int.const_mul a).add (hy_int.const_mul b))
  have hcc : a * relUtilityReal α θ 1 1 + b * relUtilityReal α θ 1 1 =
      relUtilityReal α θ 1 1 := by rw [← add_mul, hab, one_mul]
  have hdiff_nn : ∀ᵐ e ∂μ, 0 ≤ diff e := by
    filter_upwards [hx_pos, hy_pos] with e ⟨hax, hbx⟩ ⟨hay, _⟩
    have hconc := (concaveOn_relUtilityReal (θ := θ) hα0 hα1 hbx).2 hax hay ha.le hb.le hab
    simp only [smul_eq_mul] at hconc ⊢
    rw [show a * (1 + x * η e) + b * (1 + y * η e) = 1 + (a * x + b * y) * η e by
      rw [show b = 1 - a by linarith]; ring] at hconc
    dsimp only [diff, g_u]; simp only [smul_eq_mul]; linarith
  have hae_pos : ∀ᵐ e ∂μ, η e ≠ 0 → 0 < diff e := by
    filter_upwards [hx_pos, hy_pos] with e ⟨hax, hbx⟩ ⟨hay, _⟩ hη0
    have hne : 1 + x * η e ≠ 1 + y * η e := fun heq ↦
      hxy (mul_right_cancel₀ hη0 (by linarith))
    have hsc := (strictConcaveOn_relUtilityReal (θ := θ) hα0 hα1 hbx).2 hax hay hne ha hb hab
    simp only [smul_eq_mul] at hsc ⊢
    rw [show a * (1 + x * η e) + b * (1 + y * η e) = 1 + (a * x + b * y) * η e by
      rw [show b = 1 - a by linarith]; ring] at hsc
    dsimp only [diff, g_u]; simp only [smul_eq_mul]; linarith
  have hsupp_pos : 0 < μ (Function.support diff) := by
    rw [pos_iff_ne_zero]; intro h0
    have hae0 : ∀ᵐ e ∂μ, diff e = 0 := ae_iff.mpr h0
    exact hμ_nz.ne' (measure_mono_null (t := {e | ¬(diff e = 0 ∧ (η e ≠ 0 → 0 < diff e))})
      (fun e he ⟨h1, h2⟩ ↦ (h2 he).ne' h1) (ae_iff.mp (hae0.and hae_pos)))
  have hint_pos := (integral_pos_iff_support_of_nonneg_ae hdiff_nn hdiff_int).mpr hsupp_pos
  have hdiff_eq : ∫ e, diff e ∂μ =
      (∫ e, g_u (a • x + b • y) e ∂μ) - (a * (∫ e, g_u x e ∂μ) + b * (∫ e, g_u y e ∂μ)) := by
    change ∫ e, (g_u (a • x + b • y) e - ((fun e ↦ a * g_u x e) + fun e ↦ b * g_u y e) e) ∂μ = _
    rw [integral_sub hm_int ((hx_int.const_mul a).add (hy_int.const_mul b))]
    simp only [Pi.add_apply]
    rw [integral_add (hx_int.const_mul a) (hy_int.const_mul b), integral_const_mul,
      integral_const_mul]
  dsimp only [g_u] at hdiff_eq
  linarith

section ConcavityLemmas

variable {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec] [StandardBorelSpace Ec]
  [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]

theorem strictConcaveOn_mfEnvHJBZeroTarget {𝕋 : Measure T} {lam : ℝ≥0} {νc : Measure Ec}
    [IsFiniteMeasure νc] {νi : Measure Ei} [IsProbabilityMeasure νi]
    {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))} {M c₀ : ℝ} (hc₀ : 0 < c₀) {t : T}
    (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {c_lo : ℝ} (hc_lo : 0 < c_lo) {f_c : Ec → ℝ} (hf_m : Measurable f_c)
    (hf_ge1 : ∀ ec, 1 ≤ f_c ec) (hf_int : ∀ p : ℝ, 0 < p → Integrable (fun ec ↦ (f_c ec) ^ p) νc)
    (m0 : ℝ) {mc : Ec → ℝ} (hmc_m : AEMeasurable mc νc)
    (hmc_bdd : ∀ᵐ ec ∂νc, c_lo ≤ mc ec ∧ mc ec ≤ f_c ec) :
    StrictConcaveOn ℝ (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t 0)
      (mfEnvHJBZeroTarget (lam • νc.prod νi) τ m0 mc t) := by
  let ν := lam • νc.prod νi
  have ht' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht
  obtain ⟨l, u, _, hbar, _⟩ := mfBarPhi_Icc_and_nonempty 𝕋 hc₀ ht haFin hbFin haInf hbInf 0
  let μ₀ := ν.restrict {e | (τ t).ζ e = 0}
  have hμ₀_nz : 0 < μ₀ {e | (τ t).η e ≠ 0} := by
    rw [pos_iff_ne_zero]; intro h0
    have hη_m : MeasurableSet {e : Ec × Ei | (τ t).η e ≠ 0} :=
      (τ t).η_meas (measurableSet_singleton 0).compl
    have hsub : ν {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0} = 0 := by
      have hres := Measure.restrict_apply (μ := ν) (s := {e | (τ t).ζ e = 0}) hη_m
      rw [Set.inter_comm] at hres; exact hres.symm.trans h0
    have hres0 : ν.restrict {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0} = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ]; exact hsub
    have hbot : mfEtaOver ν τ hη hζ t 0 = ⊥ := by
      rw [mfEtaOver_zero, jumpEssSup_def, hres0, essSup_measure_zero]
    exact absurd (hbot ▸ (ht'.2.2.2.2.2.1 0).1) (EReal.bot_lt_coe c₀).not_ge
  refine ⟨hbar ▸ convex_Icc l u, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hφ_mem : a • x + b • y ∈ mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t 0 :=
    (hbar ▸ convex_Icc l u) hx hy ha.le hb.le hab
  let c₂ := (1 / 2 : ℝ) * (τ t).α * ((τ t).σ ^ 2 + (τ t).σ₀ ^ 2)
  have hc₂ : 0 ≤ c₂ := mul_nonneg (mul_nonneg (by norm_num) (τ t).α_pos.le)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hquad : a * (((τ t).κ - (τ t).r) * x - c₂ * x ^ 2 -
        (τ t).θ * (1 - (τ t).α) * (τ t).σ₀ * x * m0) +
      b * (((τ t).κ - (τ t).r) * y - c₂ * y ^ 2 -
        (τ t).θ * (1 - (τ t).α) * (τ t).σ₀ * y * m0) ≤
      ((τ t).κ - (τ t).r) * (a • x + b • y) - c₂ * (a • x + b • y) ^ 2 -
        (τ t).θ * (1 - (τ t).α) * (τ t).σ₀ * (a • x + b • y) * m0 := by
    rw [← sub_nonneg]
    have hid : ((τ t).κ - (τ t).r) * (a • x + b • y) - c₂ * (a • x + b • y) ^ 2 -
        (τ t).θ * (1 - (τ t).α) * (τ t).σ₀ * (a • x + b • y) * m0 -
        (a * (((τ t).κ - (τ t).r) * x - c₂ * x ^ 2 -
          (τ t).θ * (1 - (τ t).α) * (τ t).σ₀ * x * m0) +
        b * (((τ t).κ - (τ t).r) * y - c₂ * y ^ 2 -
          (τ t).θ * (1 - (τ t).α) * (τ t).σ₀ * y * m0)) =
        c₂ * a * b * (x - y) ^ 2 := by
      simp only [smul_eq_mul]; rw [show b = 1 - a by linarith]; ring
    rw [hid]
    exact mul_nonneg (mul_nonneg (mul_nonneg hc₂ ha.le) hb.le) (sq_nonneg _)
  have hint_fn {φ} (hφ : φ ∈ mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t 0) :=
    integrable_mfEnvUtility_sub_zero (𝕋 := 𝕋) hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1
      hf_int hmc_m hmc_bdd hφ
  obtain ⟨hx_int, hx_pos⟩ := hint_fn hx
  obtain ⟨hy_int, hy_pos⟩ := hint_fn hy
  obtain ⟨hm_int, _⟩ := hint_fn hφ_mem
  have hjump := strict_concave_jump_integral (τ t).α_pos (τ t).α_ne_one hμ₀_nz hxy ha hb hab
    hx_int hx_pos hy_int hy_pos hm_int
  simp only [mfEnvHJBZeroTarget_apply, smul_eq_mul] at hquad hjump ⊢
  dsimp only [c₂] at hquad
  linarith

theorem strictConcaveOn_mfHJBZeroTarget {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {lam : ℝ≥0}
    (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc] {νi : Measure Ei}
    [IsProbabilityMeasure νi] {τ : T → InvestorType (Ec × Ei)}
    {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {M c₀ : ℝ} (hc₀ : 0 < c₀)
    {t : T} (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ}
    {aInf bInf : ℝ} (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π) :
    StrictConcaveOn ℝ (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t 0)
      (mfHJBZeroTarget 𝕋 (lam • νc.prod νi) νi τ π t) := by
  obtain ⟨c_lo, f_c, hc_lo, hf_m, hf_ge1, hf_int, hmc_m, hmc_bdd⟩ :=
    mf_meanJump_env_props hlam hadm haFin hbFin haInf hbInf hπ
  rw [mfHJBZeroTarget_def]
  exact strictConcaveOn_mfEnvHJBZeroTarget (𝕋 := 𝕋) hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m
    hf_ge1 hf_int _ hmc_m hmc_bdd

theorem strictConcaveOn_mfEnvHJBJumpTarget {𝕋 : Measure T} {lam : ℝ≥0} {νc : Measure Ec}
    [IsFiniteMeasure νc] {νi : Measure Ei} [IsProbabilityMeasure νi]
    {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))} {M c₀ : ℝ} (hc₀ : 0 < c₀) {t : T}
    (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {c_lo : ℝ} (hc_lo : 0 < c_lo) {f_c : Ec → ℝ} (hf_m : Measurable f_c)
    (hf_ge1 : ∀ ec, 1 ≤ f_c ec) (hf_int : ∀ p : ℝ, 0 < p → Integrable (fun ec ↦ (f_c ec) ^ p) νc)
    {z : ℝ} (hz : z ≠ 0) (hzpos : 0 < (lam • νc.prod νi) {e | (τ t).ζ e = z})
    {mc : Ec → ℝ} (hmc_m : AEMeasurable mc νc)
    (hmc_bdd : ∀ᵐ ec ∂νc, c_lo ≤ mc ec ∧ mc ec ≤ f_c ec) :
    StrictConcaveOn ℝ (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z)
      (mfEnvHJBJumpTarget (lam • νc.prod νi) τ hη hζ mc t z) := by
  let ν := lam • νc.prod νi
  have ht' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht
  obtain ⟨l, u, _, hbar, _⟩ := mfBarPhi_Icc_and_nonempty 𝕋 hc₀ ht haFin hbFin haInf hbInf z
  have hK_nz : 0 < mfTypeKernel ν τ hη hζ (t, z) {e | (τ t).η e ≠ 0} := by
    rw [pos_iff_ne_zero]; intro h0
    have hae_not : ∀ᵐ e ∂(mfTypeKernel ν τ hη hζ (t, z)), e ∉ {e | (τ t).η e ≠ 0} :=
      ae_iff.mpr (by simpa using h0)
    have hae0 : ∀ᵐ e ∂(mfTypeKernel ν τ hη hζ (t, z)), ((τ t).η e : EReal) ≤ (0 : EReal) :=
      hae_not.mono fun e he ↦ by simp [not_not.mp he]
    have hle0 : mfEtaOver ν τ hη hζ t z ≤ 0 := by
      rw [mfEtaOver_of_ne_zero ν τ hη hζ t hz, jumpEssSup_def]
      exact essSup_le_of_ae_le (0 : EReal) hae0
    exact absurd ((EReal.coe_pos.mpr hc₀).trans_le (ht'.2.2.2.2.2.1 z).1) hle0.not_gt
  refine ⟨hbar ▸ convex_Icc l u, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hφ_mem : a • x + b • y ∈ mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t z :=
    (hbar ▸ convex_Icc l u) hx hy ha.le hb.le hab
  have hint_fn {φ} (hφ : φ ∈ mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t z) :=
    integrable_mfEnvUtility_sub_jump (𝕋 := 𝕋) hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1
      hf_int hz hzpos hmc_m hmc_bdd hφ
  obtain ⟨hx_int, hx_pos⟩ := hint_fn hx
  obtain ⟨hy_int, hy_pos⟩ := hint_fn hy
  obtain ⟨hm_int, _⟩ := hint_fn hφ_mem
  have hjump := strict_concave_jump_integral (τ t).α_pos (τ t).α_ne_one hK_nz hxy ha hb hab
    hx_int hx_pos hy_int hy_pos hm_int
  simpa only [mfEnvHJBJumpTarget_apply, smul_eq_mul] using hjump

theorem strictConcaveOn_mfHJBJumpTarget {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {lam : ℝ≥0}
    (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc] {νi : Measure Ei}
    [IsProbabilityMeasure νi] {τ : T → InvestorType (Ec × Ei)}
    {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {M c₀ : ℝ} (hc₀ : 0 < c₀)
    {t : T} (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ}
    {aInf bInf : ℝ} (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) {z : ℝ} (hz : z ≠ 0)
    (hzpos : 0 < (lam • νc.prod νi) {e | (τ t).ζ e = z}) {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π) :
    StrictConcaveOn ℝ (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z)
      (mfHJBJumpTarget 𝕋 (lam • νc.prod νi) νi τ hη hζ π t z) := by
  obtain ⟨c_lo, f_c, hc_lo, hf_m, hf_ge1, hf_int, hmc_m, hmc_bdd⟩ :=
    mf_meanJump_env_props hlam hadm haFin hbFin haInf hbInf hπ
  rw [mfHJBJumpTarget_def]
  exact strictConcaveOn_mfEnvHJBJumpTarget (𝕋 := 𝕋) hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m
    hf_ge1 hf_int hz hzpos hmc_m hmc_bdd

end ConcavityLemmas

end StrictConcavity

/-! ### 4. Best-Response Maps and Berge Continuity (`\eqref{eq:mf_optimal_zero}`,
`\eqref{eq:mf_optimal_nonzero}`, `\eqref{eq:selfmap_pi}`) -/

section BestResponses

section BestResponseDefs

variable {T Ec Ei : Type*} [MeasurableSpace Ec] [MeasurableSpace Ei]

/-- Environment-parameterized zero-signal mean-field best response (`\eqref{eq:mf_optimal_zero}`,
`main.tex` L1005–1010). -/
def mfEnvBestResponseZero (ν : Measure (Ec × Ei)) (τ : T → InvestorType (Ec × Ei)) (m0 : ℝ)
    (mc : Ec → ℝ) (barPhi : T → ℝ → Set ℝ) (t : T) : ℝ :=
  sSup (argmaxCorrespondence (fun _ : Unit ↦ barPhi t 0)
    (fun _ ↦ mfEnvHJBZeroTarget ν τ m0 mc t) ())

theorem mfEnvBestResponseZero_def (ν : Measure (Ec × Ei)) (τ : T → InvestorType (Ec × Ei))
    (m0 : ℝ) (mc : Ec → ℝ) (barPhi : T → ℝ → Set ℝ) (t : T) :
    mfEnvBestResponseZero ν τ m0 mc barPhi t =
      sSup (argmaxCorrespondence (fun _ : Unit ↦ barPhi t 0)
        (fun _ ↦ mfEnvHJBZeroTarget ν τ m0 mc t) ()) := by rfl

/-- `π`-specialized zero-signal mean-field best response `\phi^{\mathtt{t},\star}_\pi(0)`
(`\eqref{eq:mf_optimal_zero}`, `main.tex` L1005–1010). -/
def mfBestResponseZero [MeasurableSpace T] (𝕋 : Measure T) (ν : Measure (Ec × Ei)) (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei)) (barPhi : T → ℝ → Set ℝ) (π : T → ℝ → ℝ) (t : T) : ℝ :=
  mfEnvBestResponseZero ν τ (mfMeanCommonVol 𝕋 τ π) (mfMeanJump 𝕋 νi τ π) barPhi t

theorem mfBestResponseZero_def [MeasurableSpace T] (𝕋 : Measure T) (ν : Measure (Ec × Ei))
    (νi : Measure Ei) (τ : T → InvestorType (Ec × Ei)) (barPhi : T → ℝ → Set ℝ)
    (π : T → ℝ → ℝ) (t : T) :
    mfBestResponseZero 𝕋 ν νi τ barPhi π t =
      mfEnvBestResponseZero ν τ (mfMeanCommonVol 𝕋 τ π) (mfMeanJump 𝕋 νi τ π) barPhi t := by rfl

variable [MeasurableSpace T] [StandardBorelSpace Ec] [Nonempty Ec] [StandardBorelSpace Ei]
  [Nonempty Ei]

/-- Environment-parameterized nonzero-signal mean-field best response
(`\eqref{eq:mf_optimal_nonzero}`, `main.tex` L1012–1014), defaulting to `sInf (barPhi t z)` away
from active signal atoms so parameter continuity holds. -/
def mfEnvBestResponseNonzero (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (mc : Ec → ℝ)
    (barPhi : T → ℝ → Set ℝ) (t : T) (z : ℝ) : ℝ := by
  classical
  exact if z ≠ 0 ∧ 0 < ν {e | (τ t).ζ e = z} then
    sSup (argmaxCorrespondence (fun _ : Unit ↦ barPhi t z)
      (fun _ ↦ mfEnvHJBJumpTarget ν τ hη hζ mc t z) ())
  else sInf (barPhi t z)

theorem mfEnvBestResponseNonzero_def (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (mc : Ec → ℝ)
    (barPhi : T → ℝ → Set ℝ) (t : T) (z : ℝ) :
    mfEnvBestResponseNonzero ν τ hη hζ mc barPhi t z = by
      classical
      exact if z ≠ 0 ∧ 0 < ν {e | (τ t).ζ e = z} then
        sSup (argmaxCorrespondence (fun _ : Unit ↦ barPhi t z)
          (fun _ ↦ mfEnvHJBJumpTarget ν τ hη hζ mc t z) ())
      else sInf (barPhi t z) := by rfl

/-- `π`-specialized nonzero-signal mean-field best response `\phi^{\mathtt{t},\star}_\pi(z)`
(`\eqref{eq:mf_optimal_nonzero}`, `main.tex` L1012–1014). -/
def mfBestResponseNonzero (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (νi : Measure Ei) (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (barPhi : T → ℝ → Set ℝ)
    (π : T → ℝ → ℝ) (t : T) (z : ℝ) : ℝ :=
  mfEnvBestResponseNonzero ν τ hη hζ (mfMeanJump 𝕋 νi τ π) barPhi t z

theorem mfBestResponseNonzero_def (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (νi : Measure Ei) (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (barPhi : T → ℝ → Set ℝ)
    (π : T → ℝ → ℝ) (t : T) (z : ℝ) :
    mfBestResponseNonzero 𝕋 ν νi τ hη hζ barPhi π t z =
      mfEnvBestResponseNonzero ν τ hη hζ (mfMeanJump 𝕋 νi τ π) barPhi t z := by rfl

/-- Full environment-parameterized mean-field best response map, dispatching `z = 0`,
`z ∈ Set.range (τ t).ζ`, and off-range fallback `f_off t z`. -/
def mfEnvBestResponse (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν] (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (m0 : ℝ) (mc : Ec → ℝ)
    (barPhi : T → ℝ → Set ℝ) (f_off : T → ℝ → ℝ) (t : T) (z : ℝ) : ℝ := by
  classical
  exact if z = 0 then mfEnvBestResponseZero ν τ m0 mc barPhi t
  else if z ∈ Set.range (τ t).ζ then mfEnvBestResponseNonzero ν τ hη hζ mc barPhi t z
  else f_off t z

theorem mfEnvBestResponse_def (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (m0 : ℝ) (mc : Ec → ℝ)
    (barPhi : T → ℝ → Set ℝ) (f_off : T → ℝ → ℝ) (t : T) :
    mfEnvBestResponse ν τ hη hζ m0 mc barPhi f_off t = by
      classical
      exact fun z ↦
        if z = 0 then mfEnvBestResponseZero ν τ m0 mc barPhi t
        else if z ∈ Set.range (τ t).ζ then mfEnvBestResponseNonzero ν τ hη hζ mc barPhi t z
        else f_off t z := by rfl

@[simp]
theorem mfEnvBestResponse_apply (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (m0 : ℝ) (mc : Ec → ℝ)
    (barPhi : T → ℝ → Set ℝ) (f_off : T → ℝ → ℝ) (t : T) (z : ℝ) :
    mfEnvBestResponse ν τ hη hζ m0 mc barPhi f_off t z = by
      classical
      exact if z = 0 then mfEnvBestResponseZero ν τ m0 mc barPhi t
      else if z ∈ Set.range (τ t).ζ then mfEnvBestResponseNonzero ν τ hη hζ mc barPhi t z
      else f_off t z := by rfl

/-- Full `π`-specialized mean-field best-response operator (`\eqref{eq:selfmap_pi}`,
`main.tex` L1079–1088). -/
def mfBestResponse (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν] (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (barPhi : T → ℝ → Set ℝ)
    (f_off : T → ℝ → ℝ) (π : T → ℝ → ℝ) (t : T) (z : ℝ) : ℝ :=
  mfEnvBestResponse ν τ hη hζ (mfMeanCommonVol 𝕋 τ π) (mfMeanJump 𝕋 νi τ π) barPhi f_off t z

theorem mfBestResponse_def (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (νi : Measure Ei) (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (barPhi : T → ℝ → Set ℝ)
    (f_off : T → ℝ → ℝ) (π : T → ℝ → ℝ) (t : T) :
    mfBestResponse 𝕋 ν νi τ hη hζ barPhi f_off π t =
      mfEnvBestResponse ν τ hη hζ (mfMeanCommonVol 𝕋 τ π) (mfMeanJump 𝕋 νi τ π)
        barPhi f_off t := by rfl

@[simp]
theorem mfBestResponse_apply (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (νi : Measure Ei) (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (barPhi : T → ℝ → Set ℝ)
    (f_off : T → ℝ → ℝ) (π : T → ℝ → ℝ) (t : T) (z : ℝ) :
    mfBestResponse 𝕋 ν νi τ hη hζ barPhi f_off π t z =
      mfEnvBestResponse ν τ hη hζ (mfMeanCommonVol 𝕋 τ π) (mfMeanJump 𝕋 νi τ π)
        barPhi f_off t z := by rfl

theorem mfBestResponse_zero_eq (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (νi : Measure Ei) (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (barPhi : T → ℝ → Set ℝ)
    (f_off : T → ℝ → ℝ) (π : T → ℝ → ℝ) (t : T) :
    mfBestResponse 𝕋 ν νi τ hη hζ barPhi f_off π t 0 =
      mfBestResponseZero 𝕋 ν νi τ barPhi π t := by
  classical simp [mfBestResponseZero_def]

theorem mfBestResponse_nonzero_eq (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν]
    (νi : Measure Ei) (τ : T → InvestorType (Ec × Ei))
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (barPhi : T → ℝ → Set ℝ)
    (f_off : T → ℝ → ℝ) (π : T → ℝ → ℝ) (t : T) {z : ℝ} (hz0 : z ≠ 0)
    (hz : z ∈ Set.range (τ t).ζ) :
    mfBestResponse 𝕋 ν νi τ hη hζ barPhi f_off π t z =
      mfBestResponseNonzero 𝕋 ν νi τ hη hζ barPhi π t z := by
  classical simp [hz0, hz, mfBestResponseNonzero_def]

end BestResponseDefs

private lemma argmax_eq_singleton_of_compact_strictConcave {S : Set ℝ} {f : ℝ → ℝ}
    (hne : S.Nonempty) (hcomp : IsCompact S) (hcont : ContinuousOn f S)
    (hsc : StrictConcaveOn ℝ S f) :
    argmaxCorrespondence (fun _ : Unit ↦ S) (fun _ ↦ f) () =
      {sSup (argmaxCorrespondence (fun _ : Unit ↦ S) (fun _ ↦ f) ())} := by
  obtain ⟨φ₀, hφ₀S, hφ₀max⟩ := hcomp.exists_isMaxOn hne hcont
  have hsub := StrictConcaveOn.subsingleton_isMaxOn hsc
  have heq : argmaxCorrespondence (fun _ : Unit ↦ S) (fun _ ↦ f) () = {φ₀} := by
    ext φ; simp only [mem_argmaxCorrespondence_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ hsub h ⟨hφ₀S, hφ₀max⟩, fun h ↦ h ▸ ⟨hφ₀S, hφ₀max⟩⟩
  rw [heq, csSup_singleton]

private lemma isContinuousCorrespondence_const {X A : Type*} [TopologicalSpace X]
    [TopologicalSpace A] {S : Set A} (hne : S.Nonempty) (hcomp : IsCompact S) :
    IsContinuousCorrespondence (fun _ : X ↦ S) :=
  ⟨fun _ ↦ hne, fun _ ↦ hcomp,
    UpperHemicontinuous.of_forall_isOpen fun _ _ _ hsub ↦ Filter.Eventually.of_forall fun _ ↦ hsub,
    lowerHemicontinuous_iff.mpr fun _ ↦
      lowerHemicontinuousAt_iff.mpr fun _ _ hne_i ↦ Filter.Eventually.of_forall fun _ ↦ hne_i⟩

section EnvBestResponseLemmas

variable {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec] [StandardBorelSpace Ec]
  [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
  {𝕋 : Measure T} {lam : ℝ≥0} {νc : Measure Ec} [IsFiniteMeasure νc]
  {νi : Measure Ei} [IsProbabilityMeasure νi] {τ : T → InvestorType (Ec × Ei)}
  {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
  {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))} {M c₀ : ℝ} (hc₀ : 0 < c₀) {t : T}
  (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ} {aInf bInf : ℝ}
  (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
  (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
  {c_lo : ℝ} (hc_lo : 0 < c_lo) {f_c : Ec → ℝ} (hf_m : Measurable f_c)
  (hf_ge1 : ∀ ec, 1 ≤ f_c ec) (hf_int : ∀ p : ℝ, 0 < p → Integrable (fun ec ↦ (f_c ec) ^ p) νc)

include hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int

theorem mfEnvHJBZero_argmax_eq_singleton {X : Type*} {m0_fn : X → ℝ} {mc_fn : X → Ec → ℝ} (x : X)
    (hmc_m : AEMeasurable (mc_fn x) νc)
    (hmc_bdd : ∀ᵐ ec ∂νc, c_lo ≤ mc_fn x ec ∧ mc_fn x ec ≤ f_c ec) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    argmaxCorrespondence (fun _ : X ↦ barPhi t 0)
      (fun x' ↦ mfEnvHJBZeroTarget ν τ (m0_fn x') (mc_fn x') t) x =
      {mfEnvBestResponseZero ν τ (m0_fn x) (mc_fn x) barPhi t} := by
  obtain ⟨l, u, _, hbar, hne⟩ :=
    mfBarPhi_Icc_and_nonempty 𝕋 hc₀ ht haFin hbFin haInf hbInf 0
  exact argmax_eq_singleton_of_compact_strictConcave hne (hbar ▸ isCompact_Icc)
    (continuousOn_mfEnvHJBZeroTarget_slice hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
      (m0_fn x) hmc_m hmc_bdd)
    (strictConcaveOn_mfEnvHJBZeroTarget hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
      (m0_fn x) hmc_m hmc_bdd)

theorem mfEnvHJBZero_argmax_eq_singleton_at (m0 : ℝ) {mc : Ec → ℝ} (hmc_m : AEMeasurable mc νc)
    (hmc_bdd : ∀ᵐ ec ∂νc, c_lo ≤ mc ec ∧ mc ec ≤ f_c ec) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    argmaxCorrespondence (fun _ : Unit ↦ barPhi t 0) (fun _ ↦ mfEnvHJBZeroTarget ν τ m0 mc t) () =
      {mfEnvBestResponseZero ν τ m0 mc barPhi t} :=
  mfEnvHJBZero_argmax_eq_singleton hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
    (m0_fn := fun _ : Unit ↦ m0) (mc_fn := fun _ : Unit ↦ mc) () hmc_m hmc_bdd

theorem mfEnvHJBJump_argmax_eq_singleton {X : Type*} {z : ℝ} (hz : z ≠ 0)
    (hzpos : 0 < (lam • νc.prod νi) {e | (τ t).ζ e = z}) {mc_fn : X → Ec → ℝ} (x : X)
    (hmc_m : AEMeasurable (mc_fn x) νc)
    (hmc_bdd : ∀ᵐ ec ∂νc, c_lo ≤ mc_fn x ec ∧ mc_fn x ec ≤ f_c ec) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    argmaxCorrespondence (fun _ : X ↦ barPhi t z)
      (fun x' ↦ mfEnvHJBJumpTarget ν τ hη hζ (mc_fn x') t z) x =
      {mfEnvBestResponseNonzero ν τ hη hζ (mc_fn x) barPhi t z} := by
  classical
  dsimp only
  obtain ⟨l, u, _, hbar, hne⟩ :=
    mfBarPhi_Icc_and_nonempty 𝕋 hc₀ ht haFin hbFin haInf hbInf z
  rw [mfEnvBestResponseNonzero_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz, hzpos⟩ h]
  exact argmax_eq_singleton_of_compact_strictConcave hne (hbar ▸ isCompact_Icc)
    (continuousOn_mfEnvHJBJumpTarget_slice hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
      hz hzpos hmc_m hmc_bdd)
    (strictConcaveOn_mfEnvHJBJumpTarget hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
      hz hzpos hmc_m hmc_bdd)

theorem mfEnvHJBJump_argmax_eq_singleton_at {z : ℝ} (hz : z ≠ 0)
    (hzpos : 0 < (lam • νc.prod νi) {e | (τ t).ζ e = z}) {mc : Ec → ℝ}
    (hmc_m : AEMeasurable mc νc) (hmc_bdd : ∀ᵐ ec ∂νc, c_lo ≤ mc ec ∧ mc ec ≤ f_c ec) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    argmaxCorrespondence (fun _ : Unit ↦ barPhi t z)
      (fun _ ↦ mfEnvHJBJumpTarget ν τ hη hζ mc t z) () =
      {mfEnvBestResponseNonzero ν τ hη hζ mc barPhi t z} :=
  mfEnvHJBJump_argmax_eq_singleton hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
    hz hzpos (mc_fn := fun _ : Unit ↦ mc) () hmc_m hmc_bdd

theorem mfEnvBestResponseZero_mem (m0 : ℝ) {mc : Ec → ℝ} (hmc_m : AEMeasurable mc νc)
    (hmc_bdd : ∀ᵐ ec ∂νc, c_lo ≤ mc ec ∧ mc ec ≤ f_c ec) :
    mfEnvBestResponseZero (lam • νc.prod νi) τ m0 mc
        (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) t ∈
      mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t 0 :=
  ((mfEnvHJBZero_argmax_eq_singleton_at hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
    m0 hmc_m hmc_bdd).symm ▸ rfl :
    mfEnvBestResponseZero (lam • νc.prod νi) τ m0 mc
        (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) t ∈
      argmaxCorrespondence (fun _ : Unit ↦
        mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t 0)
        (fun _ ↦ mfEnvHJBZeroTarget (lam • νc.prod νi) τ m0 mc t) ()).1

theorem isMaxOn_mfEnvBestResponseZero (m0 : ℝ) {mc : Ec → ℝ} (hmc_m : AEMeasurable mc νc)
    (hmc_bdd : ∀ᵐ ec ∂νc, c_lo ≤ mc ec ∧ mc ec ≤ f_c ec) :
    IsMaxOn (mfEnvHJBZeroTarget (lam • νc.prod νi) τ m0 mc t)
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t 0)
      (mfEnvBestResponseZero (lam • νc.prod νi) τ m0 mc
        (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) t) :=
  ((mfEnvHJBZero_argmax_eq_singleton_at hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
    m0 hmc_m hmc_bdd).symm ▸ rfl :
    mfEnvBestResponseZero (lam • νc.prod νi) τ m0 mc
        (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) t ∈
      argmaxCorrespondence (fun _ : Unit ↦
        mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t 0)
        (fun _ ↦ mfEnvHJBZeroTarget (lam • νc.prod νi) τ m0 mc t) ()).2

theorem mfEnvBestResponseNonzero_mem (z : ℝ) {mc : Ec → ℝ} (hmc_m : AEMeasurable mc νc)
    (hmc_bdd : ∀ᵐ ec ∂νc, c_lo ≤ mc ec ∧ mc ec ≤ f_c ec) :
    mfEnvBestResponseNonzero (lam • νc.prod νi) τ hη hζ mc
        (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) t z ∈
      mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z := by
  classical
  by_cases hact : z ≠ 0 ∧ 0 < (lam • νc.prod νi) {e | (τ t).ζ e = z}
  · exact ((mfEnvHJBJump_argmax_eq_singleton_at hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1
      hf_int hact.1 hact.2 hmc_m hmc_bdd).symm ▸ rfl :
      mfEnvBestResponseNonzero (lam • νc.prod νi) τ hη hζ mc
          (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) t z ∈
        argmaxCorrespondence (fun _ : Unit ↦
          mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z)
          (fun _ ↦ mfEnvHJBJumpTarget (lam • νc.prod νi) τ hη hζ mc t z) ()).1
  · obtain ⟨l, u, hlu, hbar, _⟩ :=
      mfBarPhi_Icc_and_nonempty 𝕋 hc₀ ht haFin hbFin haInf hbInf z
    rw [mfEnvBestResponseNonzero_def, ite_eq_right_iff.mpr fun h ↦ absurd h hact,
      hbar, csInf_Icc hlu]
    exact ⟨le_rfl, hlu⟩

theorem isMaxOn_mfEnvBestResponseNonzero {z : ℝ} (hz : z ≠ 0)
    (hzpos : 0 < (lam • νc.prod νi) {e | (τ t).ζ e = z}) {mc : Ec → ℝ}
    (hmc_m : AEMeasurable mc νc) (hmc_bdd : ∀ᵐ ec ∂νc, c_lo ≤ mc ec ∧ mc ec ≤ f_c ec) :
    IsMaxOn (mfEnvHJBJumpTarget (lam • νc.prod νi) τ hη hζ mc t z)
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z)
      (mfEnvBestResponseNonzero (lam • νc.prod νi) τ hη hζ mc
        (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) t z) :=
  ((mfEnvHJBJump_argmax_eq_singleton_at hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
    hz hzpos hmc_m hmc_bdd).symm ▸ rfl :
    mfEnvBestResponseNonzero (lam • νc.prod νi) τ hη hζ mc
        (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) t z ∈
      argmaxCorrespondence (fun _ : Unit ↦
        mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z)
        (fun _ ↦ mfEnvHJBJumpTarget (lam • νc.prod νi) τ hη hζ mc t z) ()).2

/-- Parameter continuity of `mfEnvBestResponseZero` on `S_X` via Berge's maximum theorem. -/
theorem continuousOn_mfEnvBestResponseZero {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {S_X : Set X} {m0_fn : X → ℝ} (hm0_cont : ContinuousOn m0_fn S_X)
    {mc_fn : X → Ec → ℝ} (hmc_meas : ∀ x ∈ S_X, AEMeasurable (mc_fn x) νc)
    (hmc_cont : ∀ᵐ ec ∂νc, ContinuousOn (fun x ↦ mc_fn x ec) S_X)
    (hmc_bdd : ∀ᵐ ec ∂νc, ∀ x ∈ S_X, c_lo ≤ mc_fn x ec ∧ mc_fn x ec ≤ f_c ec) :
    let barPhi := mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf
    ContinuousOn (fun x ↦ mfEnvBestResponseZero (lam • νc.prod νi) τ (m0_fn x) (mc_fn x)
      barPhi t) S_X := by
  let ν := lam • νc.prod νi
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  obtain ⟨_, _, _, hbar, hne⟩ :=
    mfBarPhi_Icc_and_nonempty 𝕋 hc₀ ht haFin hbFin haInf hbInf 0
  have hcomp : IsCompact (barPhi t 0) := by dsimp only [barPhi, ν]; rw [hbar]; exact isCompact_Icc
  have hΓ : IsContinuousCorrespondence (fun _ : ↥S_X ↦ barPhi t 0) :=
    isContinuousCorrespondence_const hne hcomp
  have h_joint := continuousOn_mfEnvHJBZeroTarget (𝕋 := 𝕋) hc₀ ht haFin hbFin haInf hbInf hc_lo
    hf_m hf_ge1 hf_int hm0_cont hmc_meas hmc_cont hmc_bdd
  have hF : ContinuousOn (Function.uncurry fun (x : ↥S_X) (φ : ℝ) ↦
      mfEnvHJBZeroTarget ν τ (m0_fn x.1) (mc_fn x.1) t φ)
      (SetValuedMap.graph (fun _ : ↥S_X ↦ barPhi t 0)) :=
    h_joint.comp (continuous_subtype_val.prodMap continuous_id).continuousOn fun p hp ↦
      ⟨p.1.2, SetValuedMap.mem_graph_iff.mp hp⟩
  have hσ : ∀ x : ↥S_X, argmaxCorrespondence (fun _ : ↥S_X ↦ barPhi t 0)
      (fun x' ↦ mfEnvHJBZeroTarget ν τ (m0_fn x'.1) (mc_fn x'.1) t) x =
      {mfEnvBestResponseZero ν τ (m0_fn x.1) (mc_fn x.1) barPhi t} := fun x ↦
    mfEnvHJBZero_argmax_eq_singleton hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
      (m0_fn := fun y : ↥S_X ↦ m0_fn y.1) (mc_fn := fun y : ↥S_X ↦ mc_fn y.1) x
      (hmc_meas x.1 x.2) (hmc_bdd.mono fun ec hec ↦ hec x.1 x.2)
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_of_argmaxCorrespondence_eq_singleton_of_continuousOn_graph hΓ hF hσ)

/-- Parameter continuity of `mfEnvBestResponseNonzero` on `S_X` for any `z ≠ 0` via Berge's
maximum theorem on active atoms and constancy away from active atoms. -/
theorem continuousOn_mfEnvBestResponseNonzero {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {z : ℝ} (hz : z ≠ 0) {S_X : Set X} {mc_fn : X → Ec → ℝ}
    (hmc_meas : ∀ x ∈ S_X, AEMeasurable (mc_fn x) νc)
    (hmc_cont : ∀ᵐ ec ∂νc, ContinuousOn (fun x ↦ mc_fn x ec) S_X)
    (hmc_bdd : ∀ᵐ ec ∂νc, ∀ x ∈ S_X, c_lo ≤ mc_fn x ec ∧ mc_fn x ec ≤ f_c ec) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    ContinuousOn (fun x ↦ mfEnvBestResponseNonzero ν τ hη hζ (mc_fn x) barPhi t z) S_X := by
  classical
  let ν := lam • νc.prod νi
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  by_cases hzpos : 0 < ν {e | (τ t).ζ e = z}
  · obtain ⟨_, _, _, hbar, hne⟩ :=
      mfBarPhi_Icc_and_nonempty 𝕋 hc₀ ht haFin hbFin haInf hbInf z
    have hcomp : IsCompact (barPhi t z) := by
      dsimp only [barPhi, ν]; rw [hbar]; exact isCompact_Icc
    have hΓ : IsContinuousCorrespondence (fun _ : ↥S_X ↦ barPhi t z) :=
      isContinuousCorrespondence_const hne hcomp
    have h_joint := continuousOn_mfEnvHJBJumpTarget (𝕋 := 𝕋) hc₀ ht haFin hbFin haInf hbInf hc_lo
      hf_m hf_ge1 hf_int hz hzpos hmc_meas hmc_cont hmc_bdd
    have hF : ContinuousOn (Function.uncurry fun (x : ↥S_X) (φ : ℝ) ↦
        mfEnvHJBJumpTarget ν τ hη hζ (mc_fn x.1) t z φ)
        (SetValuedMap.graph (fun _ : ↥S_X ↦ barPhi t z)) :=
      h_joint.comp (continuous_subtype_val.prodMap continuous_id).continuousOn fun p hp ↦
        ⟨p.1.2, SetValuedMap.mem_graph_iff.mp hp⟩
    have hσ : ∀ x : ↥S_X, argmaxCorrespondence (fun _ : ↥S_X ↦ barPhi t z)
        (fun x' ↦ mfEnvHJBJumpTarget ν τ hη hζ (mc_fn x'.1) t z) x =
        {mfEnvBestResponseNonzero ν τ hη hζ (mc_fn x.1) barPhi t z} := fun x ↦
      mfEnvHJBJump_argmax_eq_singleton hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
        hz hzpos (mc_fn := fun y : ↥S_X ↦ mc_fn y.1) x (hmc_meas x.1 x.2)
        (hmc_bdd.mono fun ec hec ↦ hec x.1 x.2)
    exact continuousOn_iff_continuous_domRestrict.mpr
      (continuous_of_argmaxCorrespondence_eq_singleton_of_continuousOn_graph hΓ hF hσ)
  · refine (continuousOn_const (c := sInf (barPhi t z))).congr fun x _ ↦ ?_
    rw [mfEnvBestResponseNonzero_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hzpos]

end EnvBestResponseLemmas

section MFBestResponseLemmas

variable {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec] [StandardBorelSpace Ec]
  [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
  {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {lam : ℝ≥0} (hlam : 0 < lam)
  {νc : Measure Ec} [IsProbabilityMeasure νc] {νi : Measure Ei} [IsProbabilityMeasure νi]
  {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
  {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
  (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {M c₀ : ℝ} (hc₀ : 0 < c₀)
  {t : T} (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ}
  {aInf bInf : ℝ} (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
  (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)

include hlam hadm hc₀ ht haFin hbFin haInf hbInf

theorem mfHJBZero_argmax_eq_singleton {X : Type*} {π_fn : X → T → ℝ → ℝ} (x : X)
    (hx : IsSignalDrivenMFStrategy
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) (π_fn x)) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    argmaxCorrespondence (fun _ : X ↦ barPhi t 0)
      (fun x' ↦ mfHJBZeroTarget 𝕋 ν νi τ (π_fn x') t) x =
      {mfBestResponseZero 𝕋 ν νi τ barPhi (π_fn x) t} := by
  obtain ⟨c_lo, f_c, hc_lo, hf_m, hf_ge1, hf_int, hmc_m, hmc_bdd⟩ :=
    mf_meanJump_env_props hlam hadm haFin hbFin haInf hbInf hx
  dsimp only
  rw [show (fun x' ↦ mfHJBZeroTarget 𝕋 (lam • νc.prod νi) νi τ (π_fn x') t) =
      fun x' ↦ mfEnvHJBZeroTarget (lam • νc.prod νi) τ (mfMeanCommonVol 𝕋 τ (π_fn x'))
        (mfMeanJump 𝕋 νi τ (π_fn x')) t from funext fun _ ↦ mfHJBZeroTarget_def _ _ _ _ _ _,
    mfBestResponseZero_def]
  exact mfEnvHJBZero_argmax_eq_singleton (𝕋 := 𝕋) hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m
    hf_ge1 hf_int (m0_fn := fun x' ↦ mfMeanCommonVol 𝕋 τ (π_fn x'))
    (mc_fn := fun x' ↦ mfMeanJump 𝕋 νi τ (π_fn x')) x hmc_m hmc_bdd

theorem mfHJBZero_argmax_eq_singleton_at {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    argmaxCorrespondence (fun _ : Unit ↦ barPhi t 0) (fun _ ↦ mfHJBZeroTarget 𝕋 ν νi τ π t) () =
      {mfBestResponseZero 𝕋 ν νi τ barPhi π t} :=
  mfHJBZero_argmax_eq_singleton hlam hadm hc₀ ht haFin hbFin haInf hbInf (π_fn := fun _ ↦ π) () hπ

theorem mfHJBJump_argmax_eq_singleton {X : Type*} {z : ℝ} (hz : z ≠ 0)
    (hzpos : 0 < (lam • νc.prod νi) {e | (τ t).ζ e = z}) {π_fn : X → T → ℝ → ℝ} (x : X)
    (hx : IsSignalDrivenMFStrategy
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) (π_fn x)) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    argmaxCorrespondence (fun _ : X ↦ barPhi t z)
      (fun x' ↦ mfHJBJumpTarget 𝕋 ν νi τ hη hζ (π_fn x') t z) x =
      {mfBestResponseNonzero 𝕋 ν νi τ hη hζ barPhi (π_fn x) t z} := by
  obtain ⟨c_lo, f_c, hc_lo, hf_m, hf_ge1, hf_int, hmc_m, hmc_bdd⟩ :=
    mf_meanJump_env_props hlam hadm haFin hbFin haInf hbInf hx
  dsimp only
  rw [show (fun x' ↦ mfHJBJumpTarget 𝕋 (lam • νc.prod νi) νi τ hη hζ (π_fn x') t z) =
      fun x' ↦ mfEnvHJBJumpTarget (lam • νc.prod νi) τ hη hζ (mfMeanJump 𝕋 νi τ (π_fn x')) t z
      from funext fun _ ↦ mfHJBJumpTarget_def _ _ _ _ _ _ _ _ _,
    mfBestResponseNonzero_def]
  exact mfEnvHJBJump_argmax_eq_singleton (𝕋 := 𝕋) hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m
    hf_ge1 hf_int hz hzpos (mc_fn := fun x' ↦ mfMeanJump 𝕋 νi τ (π_fn x')) x hmc_m hmc_bdd

theorem mfHJBJump_argmax_eq_singleton_at {z : ℝ} (hz : z ≠ 0)
    (hzpos : 0 < (lam • νc.prod νi) {e | (τ t).ζ e = z}) {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    argmaxCorrespondence (fun _ : Unit ↦ barPhi t z)
      (fun _ ↦ mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z) () =
      {mfBestResponseNonzero 𝕋 ν νi τ hη hζ barPhi π t z} :=
  mfHJBJump_argmax_eq_singleton hlam hadm hc₀ ht haFin hbFin haInf hbInf hz hzpos
    (π_fn := fun _ ↦ π) () hπ

theorem mfBestResponseZero_mem {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π) :
    mfBestResponseZero 𝕋 (lam • νc.prod νi) νi τ
        (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π t ∈
      mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t 0 :=
  ((mfHJBZero_argmax_eq_singleton_at hlam hadm hc₀ ht haFin hbFin haInf hbInf hπ).symm ▸ rfl :
    mfBestResponseZero 𝕋 (lam • νc.prod νi) νi τ
        (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π t ∈
      argmaxCorrespondence (fun _ : Unit ↦
        mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t 0)
        (fun _ ↦ mfHJBZeroTarget 𝕋 (lam • νc.prod νi) νi τ π t) ()).1

theorem isMaxOn_mfBestResponseZero {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π) :
    IsMaxOn (mfHJBZeroTarget 𝕋 (lam • νc.prod νi) νi τ π t)
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t 0)
      (mfBestResponseZero 𝕋 (lam • νc.prod νi) νi τ
        (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π t) :=
  ((mfHJBZero_argmax_eq_singleton_at hlam hadm hc₀ ht haFin hbFin haInf hbInf hπ).symm ▸ rfl :
    mfBestResponseZero 𝕋 (lam • νc.prod νi) νi τ
        (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π t ∈
      argmaxCorrespondence (fun _ : Unit ↦
        mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t 0)
        (fun _ ↦ mfHJBZeroTarget 𝕋 (lam • νc.prod νi) νi τ π t) ()).2

theorem mfBestResponseNonzero_mem (z : ℝ) {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π) :
    mfBestResponseNonzero 𝕋 (lam • νc.prod νi) νi τ hη hζ
        (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π t z ∈
      mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z := by
  obtain ⟨c_lo, f_c, hc_lo, hf_m, hf_ge1, hf_int, hmc_m, hmc_bdd⟩ :=
    mf_meanJump_env_props hlam hadm haFin hbFin haInf hbInf hπ
  exact mfEnvBestResponseNonzero_mem hc₀ ht haFin hbFin haInf hbInf hc_lo hf_m hf_ge1 hf_int
    z hmc_m hmc_bdd

theorem isMaxOn_mfBestResponseNonzero {z : ℝ} (hz : z ≠ 0)
    (hzpos : 0 < (lam • νc.prod νi) {e | (τ t).ζ e = z}) {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π) :
    IsMaxOn (mfHJBJumpTarget 𝕋 (lam • νc.prod νi) νi τ hη hζ π t z)
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z)
      (mfBestResponseNonzero 𝕋 (lam • νc.prod νi) νi τ hη hζ
        (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π t z) :=
  ((mfHJBJump_argmax_eq_singleton_at hlam hadm hc₀ ht haFin hbFin haInf hbInf hz hzpos
    hπ).symm ▸ rfl :
    mfBestResponseNonzero 𝕋 (lam • νc.prod νi) νi τ hη hζ
        (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π t z ∈
      argmaxCorrespondence (fun _ : Unit ↦
        mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z)
        (fun _ ↦ mfHJBJumpTarget 𝕋 (lam • νc.prod νi) νi τ hη hζ π t z) ()).2

theorem mfBestResponse_mem {f_off : T → ℝ → ℝ}
    (hf_off : ∀ z ∉ insert 0 (Set.range (τ t).ζ),
      f_off t z ∈ mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z)
    {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π)
    (z : ℝ) :
    mfBestResponse 𝕋 (lam • νc.prod νi) νi τ hη hζ
        (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) f_off π t z ∈
      mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z := by
  classical
  rw [mfBestResponse_apply, mfEnvBestResponse_apply]
  split_ifs with hz0 _
  · exact hz0 ▸ mfBestResponseZero_mem hlam hadm hc₀ ht haFin hbFin haInf hbInf hπ
  · exact mfBestResponseNonzero_mem hlam hadm hc₀ ht haFin hbFin haInf hbInf z hπ
  · exact hf_off z (by simp_all)

end MFBestResponseLemmas

theorem measurable_mfBestResponse {T Ec Ei : Type*} [MeasurableSpace T] [MeasurableSpace Ec]
    [StandardBorelSpace Ec] [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei]
    [Nonempty Ei] (𝕋 : Measure T) (ν : Measure (Ec × Ei)) [IsFiniteMeasure ν] (νi : Measure Ei)
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (barPhi : T → ℝ → Set ℝ)
    {f_off : T → ℝ → ℝ} (t : T) (ht_fin : (Set.range (τ t).ζ).Finite)
    (hf_off : Measurable (f_off t)) (π : T → ℝ → ℝ) :
    Measurable (mfBestResponse 𝕋 ν νi τ hη hζ barPhi f_off π t) := by
  classical
  rw [mfBestResponse_def, mfEnvBestResponse_def]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_override_finite ht_fin hf_off)

end BestResponses

end Papers.arxiv_2503_16039

end
