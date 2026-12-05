module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosto V. Mitov, Nikolay M. Yanev, "On a
   class of critical Markov branching processes with non-homogeneous Poisson immigration",
   arXiv:2501.02277, https://arxiv.org/abs/2501.02277v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.KaramataInverse
public import Papers.arxiv_2501_02277.BranchingCore

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Regular Variation of Scale Functions and Survival Tail Asymptotics

This module formalizes the Karamata regular-variation properties of the scale functions $V(x)$,
$W(y)$, $\Psi(x)$, and $\overleftarrow{\Psi}(y)$, together with the survival tail functions
$q(t; s) = 1 - g(F(t; s))$, $q(t) = q(t; 0)$, and $Q(t) = \int_0^t q(u)\,\mathrm{d}u$ from
Section 3 of Kosto V. Mitov and Nikolay M. Yanev, *On a class of critical Markov branching
processes with non-homogeneous Poisson immigration* (`arXiv:2501.02277`):

- Regular variation of $V(x)$ with index $\gamma$, of its inverse $W(y)$ with index $1 / \gamma$,
  and of the non-extinction probability $1 - F(t; 0) = 1 / W(\mu t)$ with index $-1 / \gamma$,
  implying $F(t; 0) \to 1$ as $t \to \infty$.
- The immigrant scale function $\Psi(x) = (1 - g(1 - 1/x))^{-1} = x^\alpha / l(x)$ for $x \ge
  1$, its positivity, monotonicity, regular variation of index $\alpha$, and its
  generalized inverse $\overleftarrow{\Psi}(y)$ with regular variation of index $1 / \alpha$.
- The survival tail functions $q(t; s) = 1 - g(F(t; s))$, $q(t) = q(t; 0)$, and cumulative
  tail $Q(t) = \int_0^t q(u)\,\mathrm{d}u$, the scale representation
  $q(t; s) = 1 / \Psi(W(\mu t + V((1 - s)^{-1})))$, regular variation of $q(t)$
  with index $-\alpha / \gamma$, monotonicity in $t$ and $s$, convergence $q(t) \to 0$, continuity
  in $t \ge 0$, and interval integrability.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02277.isRegularlyVarying_scaleV`,
  `Papers.arxiv_2501_02277.isRegularlyVarying_invScaleW`,
  `Papers.arxiv_2501_02277.isRegularlyVarying_one_sub_branchingPgf_zero`,
  `Papers.arxiv_2501_02277.tendsto_branchingPgf_zero_atTop`: regular variation of $V$, $W$, and
  $1 - F(t; 0)$, and extinction convergence.
- `Papers.arxiv_2501_02277.immigScalePsi`, `Papers.arxiv_2501_02277.immigScalePsi_eq_rpow_div`,
  `Papers.arxiv_2501_02277.isRegularlyVarying_immigScalePsi`,
  `Papers.arxiv_2501_02277.invImmigScalePsi`,
  `Papers.arxiv_2501_02277.isAsymptoticInverseAtTop_invImmigScalePsi`,
  `Papers.arxiv_2501_02277.isRegularlyVarying_invImmigScalePsi`: immigrant scale function
  $\Psi$ and its asymptotic inverse $\overleftarrow{\Psi}$.
- `Papers.arxiv_2501_02277.survivalTailQ`, `Papers.arxiv_2501_02277.zeroSurvivalTailQ`,
  `Papers.arxiv_2501_02277.cumSurvivalTailQ`,
  `Papers.arxiv_2501_02277.survivalTailQ_eq_inv_immigScalePsi`,
  `Papers.arxiv_2501_02277.zeroSurvivalTailQ_eq_inv_immigScalePsi`,
  `Papers.arxiv_2501_02277.isRegularlyVarying_zeroSurvivalTailQ`: survival tail functions
  $q(t; s)$, $q(t)$, and $Q(t)$ and their asymptotic properties.

## Source correspondence

Corresponds to `arXiv:2501.02277`, Section 3:
- `\label{q-asymp-2}`: `isRegularlyVarying_scaleV`, `isRegularlyVarying_invScaleW`,
  `isRegularlyVarying_one_sub_branchingPgf_zero`, `tendsto_branchingPgf_zero_atTop`.
- `\label{im-fin}`: `immigScalePsi`, `immigScalePsi_eq_rpow_div`, `invImmigScalePsi`,
  `isRegularlyVarying_immigScalePsi`, `isRegularlyVarying_invImmigScalePsi`.
- `\label{qts}`: `survivalTailQ`, `zeroSurvivalTailQ`, `cumSurvivalTailQ`,
  `survivalTailQ_eq_inv_immigScalePsi`, `zeroSurvivalTailQ_eq_inv_immigScalePsi`,
  `isRegularlyVarying_zeroSurvivalTailQ`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2501_02277

/-! ### 1. Regular Variation of $V$, $W$, and $1 - F(t; 0)$ -/

/-- Regular variation of the branching scale function $V(x)$ at $+\infty$ with index $\gamma$. -/
theorem isRegularlyVarying_scaleV {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    Asymptotics.IsRegularlyVarying (scaleV ν_ξ) γ := by
  have ⟨_, hγ, hLsv, hLcont, hLpos, _⟩ := hoff
  let L₁ : ℝ → ℝ := fun u ↦ 1 / L (max 1 u)
  have hL₁_eq : ∀ u ≥ (1 : ℝ), L₁ u = 1 / L u := fun u hu ↦ by
    dsimp only [L₁]; rw [max_eq_right hu]
  have hL₁_sv : Asymptotics.IsSlowlyVarying L₁ :=
    hLsv.inv.congr ((eventually_ge_atTop (1 : ℝ)).mono fun u hu ↦ by
      dsimp only [Pi.inv_apply]; rw [← one_div, hL₁_eq u hu])
  have hL₁_cont : Continuous L₁ := by
    refine Continuous.div continuous_const ?_ fun u ↦ (hLpos _ (le_max_left 1 u)).ne'
    exact hLcont.comp_continuous (continuous_const.max continuous_id) fun u ↦ le_max_left 1 u
  have hloc : LocallyIntegrableOn (fun u ↦ u ^ (γ - 1) * L₁ u) (Ici 1) volume := by
    refine ContinuousOn.locallyIntegrableOn ?_ isClosed_Ici.measurableSet
    refine ContinuousOn.mul ?_ hL₁_cont.continuousOn
    intro u hu
    exact (Real.continuousAt_rpow_const u (γ - 1)
      (Or.inl (zero_lt_one.trans_le hu).ne')).continuousWithinAt
  have heq := hL₁_sv.isEquivalent_integral_rpow_mul hL₁_cont.measurable
    (by linarith [hγ.1] : -1 < γ - 1) zero_lt_one hloc
  rw [sub_add_cancel] at heq
  have heq' : (scaleV ν_ξ) ~[atTop] (fun x ↦ x ^ γ * L₁ x / γ) := by
    refine Asymptotics.IsEquivalent.trans ?_ heq
    refine Filter.EventuallyEq.isEquivalent ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [scaleV_eq_integral hoff hx]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hx] at hu
    rw [hL₁_eq u hu.1, mul_one_div]
  have hrv : Asymptotics.IsRegularlyVarying (fun x ↦ γ⁻¹ * (x ^ γ * L₁ x)) (0 + γ) :=
    (Asymptotics.isSlowlyVarying_const (inv_pos.mpr hγ.1)).isRegularlyVarying.mul
      (hL₁_sv.rpow_mul γ)
  rw [zero_add] at hrv
  refine hrv.of_isEquivalent
    (heq'.trans (Filter.EventuallyEq.isEquivalent (Eventually.of_forall ?_)))
  intro x; dsimp only; ring

/-- Regular variation of the inverse scale function $W(y)$ at $+\infty$ with index $1 / \gamma$. -/
theorem isRegularlyVarying_invScaleW {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    Asymptotics.IsRegularlyVarying (invScaleW ν_ξ) (1 / γ) := by
  let V₁ : ℝ → ℝ := fun x ↦ if 1 ≤ x then scaleV ν_ξ x else 0
  have hV₁_eq : V₁ =ᶠ[atTop] scaleV ν_ξ :=
    (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
      dsimp only [V₁]; split_ifs with h
      · rfl
      · exact absurd hx h
  have hV₁_rv : Asymptotics.IsRegularlyVarying V₁ γ :=
    (isRegularlyVarying_scaleV hoff).congr hV₁_eq.symm
  have hV₁_meas : Measurable V₁ := by
    have hcont : Continuous (fun x ↦ scaleV ν_ξ (max 1 x)) :=
      (continuousOn_scaleV hoff).comp_continuous (continuous_const.max continuous_id)
        fun x ↦ le_max_left 1 x
    have h_eq : V₁ = fun x ↦ if 1 ≤ x then scaleV ν_ξ (max 1 x) else 0 := by
      ext x; dsimp only [V₁]; split_ifs with hx
      · rw [max_eq_right hx]
      · rfl
    rw [h_eq]
    exact Measurable.ite measurableSet_Ici hcont.measurable measurable_const
  have hinv : Asymptotics.IsAsymptoticInverseAtTop V₁ (invScaleW ν_ξ) := by
    refine ⟨tendsto_invScaleW_atTop hoff, Filter.EventuallyEq.isEquivalent ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    dsimp only [V₁, id_eq]
    have hW := one_le_invScaleW hoff hy
    split_ifs
    exact scaleV_invScaleW hoff hy
  exact hV₁_rv.isRegularlyVarying_of_comp_isEquivalent_id hV₁_meas hoff.2.1.1 hinv

/-- Asymptotic regular variation: for $\mu > 0$, the non-extinction
probability $1 - F(t; 0)$ is regularly varying at $+\infty$ with index $-1 / \gamma$. -/
theorem isRegularlyVarying_one_sub_branchingPgf_zero {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    Asymptotics.IsRegularlyVarying (fun t ↦ 1 - branchingPgf μ ν_ξ t 0) (-(1 / γ)) := by
  have hW := isRegularlyVarying_invScaleW hoff
  have hWμ : Asymptotics.IsRegularlyVarying (fun t ↦ invScaleW ν_ξ (μ * t)) (1 / γ) := by
    refine ⟨(tendsto_id.const_mul_atTop hμ).eventually hW.1, fun c hc ↦ ?_⟩
    have hlim := (hW.tendsto_div hc).comp (tendsto_id.const_mul_atTop hμ)
    refine hlim.congr fun t ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [← mul_assoc, mul_comm c μ, mul_assoc]
  refine hWμ.inv.congr ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h := one_div_one_sub_branchingPgf_zero hμ hoff ht
  rw [one_div] at h
  exact (inv_eq_iff_eq_inv.mp h).symm

/-- Almost sure eventual extinction of the critical branching process without immigration:
$F(t; 0) \to 1$ as $t \to +\infty$. -/
theorem tendsto_branchingPgf_zero_atTop {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) :
    Tendsto (fun t ↦ branchingPgf μ ν_ξ t 0) atTop (𝓝 1) := by
  have hW : Tendsto (fun t ↦ invScaleW ν_ξ (μ * t)) atTop atTop :=
    (tendsto_invScaleW_atTop hoff).comp (tendsto_id.const_mul_atTop hμ)
  have hlim : Tendsto (fun t ↦ 1 - 1 / invScaleW ν_ξ (μ * t)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hW)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
  have h := branchingPgf_of_lt_one μ ν_ξ t zero_lt_one
  simpa only [sub_zero, div_one, scaleV_one, add_zero] using h.symm

/-! ### 2. Immigrant Scale Function $\Psi$ and Generalized Inverse $\overleftarrow{\Psi}$ -/

/-- The immigrant scale function $\Psi(x) = \frac{1}{1 - g(1 - 1/x)}$ for $x \ge 1$. -/
noncomputable def immigScalePsi (ν_I : Measure ℕ) (x : ℝ) : ℝ :=
  1 / (1 - immigrantPgf ν_I (1 - 1 / x))

/-- Definitional unfolding of `immigScalePsi`. -/
lemma immigScalePsi_def (ν_I : Measure ℕ) (x : ℝ) :
    immigScalePsi ν_I x = 1 / (1 - immigrantPgf ν_I (1 - 1 / x)) := rfl

/-- Evaluation lemma for `immigScalePsi`. -/
@[simp, grind =]
lemma immigScalePsi_apply (ν_I : Measure ℕ) (x : ℝ) :
    immigScalePsi ν_I x = 1 / (1 - immigrantPgf ν_I (1 - 1 / x)) := rfl

/-- Explicit power-slowly-varying representation:
$\Psi(x) = x^\alpha / l(x)$ for all $x \ge 1$. -/
theorem immigScalePsi_eq_rpow_div {ν_I : Measure ℕ} {α : ℝ} {l : ℝ → ℝ}
    (himm : IsInfiniteMeanImmigrant ν_I α l) {x : ℝ} (hx : 1 ≤ x) :
    immigScalePsi ν_I x = x ^ α / l x := by
  have ⟨_, _, _, _, hlpos, hg⟩ := himm
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hs : 1 - 1 / x ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hx0).mpr hx), by linarith [div_pos zero_lt_one hx0]⟩
  rw [immigScalePsi_def, hg _ hs, sub_sub_cancel]
  have hsub : 1 - (1 - 1 / x) = x⁻¹ := by ring
  have hinv_inv : 1 / x⁻¹ = x := by rw [one_div, inv_inv]
  rw [hsub, hinv_inv, Real.inv_rpow hx0.le]
  have hlx : l x ≠ 0 := (hlpos x hx).ne'
  have hxα : x ^ α ≠ 0 := (Real.rpow_pos_of_pos hx0 α).ne'
  field_simp [hlx, hxα]

lemma immigScalePsi_pos {ν_I : Measure ℕ} {α : ℝ} {l : ℝ → ℝ}
    (himm : IsInfiniteMeanImmigrant ν_I α l) {x : ℝ} (hx : 1 ≤ x) :
    0 < immigScalePsi ν_I x := by
  rw [immigScalePsi_eq_rpow_div himm hx]
  exact div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) α) (himm.2.2.2.2.1 x hx)

lemma monotoneOn_immigScalePsi {ν_I : Measure ℕ} {α : ℝ} {l : ℝ → ℝ}
    (himm : IsInfiniteMeanImmigrant ν_I α l) :
    MonotoneOn (immigScalePsi ν_I) (Ici 1) := by
  have : IsProbabilityMeasure ν_I := himm.1
  intro x₁ hx₁ x₂ hx₂ hx12
  have hx₁0 : 0 < x₁ := zero_lt_one.trans_le hx₁
  have hx₂0 : 0 < x₂ := zero_lt_one.trans_le hx₂
  have hs₁ : 1 - 1 / x₁ ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hx₁0).mpr hx₁), by linarith [div_pos zero_lt_one hx₁0]⟩
  have hs₂ : 1 - 1 / x₂ ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hx₂0).mpr hx₂), by linarith [div_pos zero_lt_one hx₂0]⟩
  have hs12 : 1 - 1 / x₁ ≤ 1 - 1 / x₂ := by
    linarith [one_div_le_one_div_of_le hx₁0 hx12]
  have hg12 : immigrantPgf ν_I (1 - 1 / x₁) ≤ immigrantPgf ν_I (1 - 1 / x₂) :=
    monotoneOn_immigrantPgf ν_I hs₁ hs₂ hs12
  have hden₂ : 0 < 1 - immigrantPgf ν_I (1 - 1 / x₂) := by
    have hpos := immigScalePsi_pos himm hx₂
    rw [immigScalePsi_def, one_div_pos] at hpos
    exact hpos
  rw [immigScalePsi_def, immigScalePsi_def]
  exact one_div_le_one_div_of_le hden₂ (by linarith)

/-- Regular variation of the immigrant scale function $\Psi(x)$ at $+\infty$ with index $\alpha$. -/
theorem isRegularlyVarying_immigScalePsi {ν_I : Measure ℕ} {α : ℝ} {l : ℝ → ℝ}
    (himm : IsInfiniteMeanImmigrant ν_I α l) :
    Asymptotics.IsRegularlyVarying (immigScalePsi ν_I) α := by
  refine (himm.2.2.1.inv.rpow_mul α).congr ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [immigScalePsi_eq_rpow_div himm hx, div_eq_mul_inv]

private lemma continuousOn_immigScalePsi {ν_I : Measure ℕ} {α : ℝ} {l : ℝ → ℝ}
    (himm : IsInfiniteMeanImmigrant ν_I α l) :
    ContinuousOn (immigScalePsi ν_I) (Ici 1) := by
  have ⟨_, _, _, hlcont, hlpos, _⟩ := himm
  have hcont : ContinuousOn (fun x ↦ x ^ α / l x) (Ici 1) := by
    refine ContinuousOn.div ?_ hlcont (fun x hx ↦ (hlpos x hx).ne')
    intro x hx
    exact (Real.continuousAt_rpow_const x α
      (Or.inl (zero_lt_one.trans_le hx).ne')).continuousWithinAt
  exact hcont.congr fun x hx ↦ immigScalePsi_eq_rpow_div himm hx

/-- The left-continuous generalized inverse $\overleftarrow{\Psi}(y)$ of the immigrant scale
function $\Psi$ on $[1, \infty)$. -/
noncomputable def invImmigScalePsi (ν_I : Measure ℕ) (y : ℝ) : ℝ :=
  Asymptotics.generalizedInverse (fun x ↦ if 1 ≤ x then immigScalePsi ν_I x else 0) y

/-- Definitional unfolding of `invImmigScalePsi`. -/
lemma invImmigScalePsi_def (ν_I : Measure ℕ) (y : ℝ) :
    invImmigScalePsi ν_I y =
      Asymptotics.generalizedInverse (fun x ↦ if 1 ≤ x then immigScalePsi ν_I x else 0) y := rfl

/-- Evaluation lemma for `invImmigScalePsi`. -/
@[simp, grind =]
lemma invImmigScalePsi_apply (ν_I : Measure ℕ) (y : ℝ) :
    invImmigScalePsi ν_I y =
      Asymptotics.generalizedInverse (fun x ↦ if 1 ≤ x then immigScalePsi ν_I x else 0) y := rfl

private lemma monotoneOn_truncImmigScalePsi {ν_I : Measure ℕ} {α : ℝ} {l : ℝ → ℝ}
    (himm : IsInfiniteMeanImmigrant ν_I α l) :
    MonotoneOn (fun x ↦ if 1 ≤ x then immigScalePsi ν_I x else 0) (Ioi 0) := by
  intro x₁ _ x₂ _ hx12
  dsimp only
  split_ifs with h₁ h₂ h₂
  · exact monotoneOn_immigScalePsi himm h₁ h₂ hx12
  · exact absurd (h₁.trans hx12) h₂
  · exact (immigScalePsi_pos himm h₂).le
  · exact le_rfl

private lemma measurable_truncImmigScalePsi {ν_I : Measure ℕ} {α : ℝ} {l : ℝ → ℝ}
    (himm : IsInfiniteMeanImmigrant ν_I α l) :
    Measurable (fun x ↦ if 1 ≤ x then immigScalePsi ν_I x else 0) := by
  have hcont : Continuous (fun x ↦ immigScalePsi ν_I (max 1 x)) :=
    (continuousOn_immigScalePsi himm).comp_continuous (continuous_const.max continuous_id)
      fun x ↦ le_max_left 1 x
  have h_eq : (fun x ↦ if 1 ≤ x then immigScalePsi ν_I x else 0) =
      fun x ↦ if 1 ≤ x then immigScalePsi ν_I (max 1 x) else 0 := by
    ext x; split_ifs with hx
    · rw [max_eq_right hx]
    · rfl
  rw [h_eq]
  exact Measurable.ite measurableSet_Ici hcont.measurable measurable_const

private lemma isRegularlyVarying_truncImmigScalePsi {ν_I : Measure ℕ} {α : ℝ} {l : ℝ → ℝ}
    (himm : IsInfiniteMeanImmigrant ν_I α l) :
    Asymptotics.IsRegularlyVarying (fun x ↦ if 1 ≤ x then immigScalePsi ν_I x else 0) α :=
  (isRegularlyVarying_immigScalePsi himm).congr
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hx ↦ by
      dsimp only; split_ifs with h
      · rfl
      · exact absurd hx h)

/-- $\overleftarrow{\Psi}$ is an asymptotic inverse of $\Psi$ at $+\infty$. -/
theorem isAsymptoticInverseAtTop_invImmigScalePsi {ν_I : Measure ℕ} {α : ℝ} {l : ℝ → ℝ}
    (himm : IsInfiniteMeanImmigrant ν_I α l) :
    Asymptotics.IsAsymptoticInverseAtTop (immigScalePsi ν_I) (invImmigScalePsi ν_I) := by
  have hinv :=
    (isRegularlyVarying_truncImmigScalePsi himm).isAsymptoticInverseAtTop_generalizedInverse
      himm.2.1.1 (monotoneOn_truncImmigScalePsi himm)
  have heq : (fun y ↦ immigScalePsi ν_I (invImmigScalePsi ν_I y)) =ᶠ[atTop]
      (fun y ↦ (fun x ↦ if 1 ≤ x then immigScalePsi ν_I x else 0)
        (invImmigScalePsi ν_I y)) := by
    filter_upwards [hinv.1.eventually (eventually_ge_atTop (1 : ℝ))] with y hy
    rw [invImmigScalePsi_def]
    split_ifs with h
    · rfl
    · exact absurd hy h
  exact ⟨hinv.1, (Filter.EventuallyEq.isEquivalent heq).trans hinv.2⟩

lemma tendsto_invImmigScalePsi_atTop {ν_I : Measure ℕ} {α : ℝ} {l : ℝ → ℝ}
    (himm : IsInfiniteMeanImmigrant ν_I α l) :
    Tendsto (invImmigScalePsi ν_I) atTop atTop :=
  (isAsymptoticInverseAtTop_invImmigScalePsi himm).1

/-- Regular variation of $\overleftarrow{\Psi}(y)$ at $+\infty$ with index $1 / \alpha$. -/
theorem isRegularlyVarying_invImmigScalePsi {ν_I : Measure ℕ} {α : ℝ} {l : ℝ → ℝ}
    (himm : IsInfiniteMeanImmigrant ν_I α l) :
    Asymptotics.IsRegularlyVarying (invImmigScalePsi ν_I) (1 / α) := by
  have hΨ₁_rv := isRegularlyVarying_truncImmigScalePsi himm
  have hinv := hΨ₁_rv.isAsymptoticInverseAtTop_generalizedInverse himm.2.1.1
    (monotoneOn_truncImmigScalePsi himm)
  exact hΨ₁_rv.isRegularlyVarying_of_comp_isEquivalent_id (measurable_truncImmigScalePsi himm)
    himm.2.1.1 hinv

private lemma exists_truncImmigScalePsi_ge {ν_I : Measure ℕ} {α : ℝ} {l : ℝ → ℝ}
    (himm : IsInfiniteMeanImmigrant ν_I α l) (y : ℝ) :
    ∃ x > (0 : ℝ), y ≤ if 1 ≤ x then immigScalePsi ν_I x else 0 := by
  have ⟨_, hα, hlsv, hlcont, hlpos, _⟩ := himm
  let l₁ : ℝ → ℝ := fun x ↦ (l (max 1 x))⁻¹
  have hl₁_cont : Continuous l₁ := by
    refine Continuous.inv₀ ?_ fun x ↦ (hlpos _ (le_max_left 1 x)).ne'
    exact hlcont.comp_continuous (continuous_const.max continuous_id) fun x ↦ le_max_left 1 x
  have hl₁_sv : Asymptotics.IsSlowlyVarying l₁ :=
    hlsv.inv.congr ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
      dsimp only [l₁, Pi.inv_apply]; rw [max_eq_right hx])
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((hl₁_sv.tendsto_rpow_mul_atTop hl₁_cont.measurable hα.1).eventually_ge_atTop y)
  let x := max (1 : ℝ) X
  refine ⟨x, zero_lt_one.trans_le (le_max_left 1 X), ?_⟩
  have hx1 : 1 ≤ x := le_max_left 1 X
  split_ifs
  rw [immigScalePsi_eq_rpow_div himm hx1, div_eq_mul_inv]
  have h1 := hX x (le_max_right 1 X)
  dsimp only [l₁] at h1
  rwa [max_eq_right hx1] at h1

lemma monotone_invImmigScalePsi {ν_I : Measure ℕ} {α : ℝ} {l : ℝ → ℝ}
    (himm : IsInfiniteMeanImmigrant ν_I α l) :
    Monotone (invImmigScalePsi ν_I) := by
  intro y₁ y₂ hy12
  rw [invImmigScalePsi_def, Asymptotics.generalizedInverse_def,
    invImmigScalePsi_def, Asymptotics.generalizedInverse_def]
  exact csInf_le_csInf ⟨0, fun _ hx ↦ hx.1.le⟩ (exists_truncImmigScalePsi_ge himm y₂)
    fun _ hx ↦ ⟨hx.1, hy12.trans hx.2⟩

lemma one_le_invImmigScalePsi {ν_I : Measure ℕ} {α : ℝ} {l : ℝ → ℝ}
    (himm : IsInfiniteMeanImmigrant ν_I α l) {y : ℝ} (hy : 0 < y) :
    1 ≤ invImmigScalePsi ν_I y := by
  rw [invImmigScalePsi_def, Asymptotics.generalizedInverse_def]
  refine le_csInf (exists_truncImmigScalePsi_ge himm y) fun x hx ↦ ?_
  by_contra hlt
  have h0 : (if 1 ≤ x then immigScalePsi ν_I x else 0) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hlt
  linarith [hx.2]

/-! ### 3. Survival Tail Functions $q(t; s)$, $q(t)$, and $Q(t)$ -/

/-- The survival tail function $q(t; s) = 1 - g(F(t; s))$ for $t \ge 0$ and $s \in [0, 1]$. -/
noncomputable def survivalTailQ (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (t s : ℝ) : ℝ :=
  1 - immigrantPgf ν_I (branchingPgf μ ν_ξ t s)

/-- Definitional unfolding of `survivalTailQ`. -/
lemma survivalTailQ_def (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (t s : ℝ) :
    survivalTailQ μ ν_ξ ν_I t s = 1 - immigrantPgf ν_I (branchingPgf μ ν_ξ t s) := rfl

/-- Evaluation lemma for `survivalTailQ`. -/
@[simp, grind =]
lemma survivalTailQ_apply (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (t s : ℝ) :
    survivalTailQ μ ν_ξ ν_I t s = 1 - immigrantPgf ν_I (branchingPgf μ ν_ξ t s) := rfl

/-- The zero-argument survival tail function $q(t) = q(t; 0) = 1 - g(F(t; 0))$ for $t \ge 0$. -/
noncomputable def zeroSurvivalTailQ (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (t : ℝ) : ℝ :=
  survivalTailQ μ ν_ξ ν_I t 0

/-- Definitional unfolding of `zeroSurvivalTailQ`. -/
lemma zeroSurvivalTailQ_def (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (t : ℝ) :
    zeroSurvivalTailQ μ ν_ξ ν_I t = survivalTailQ μ ν_ξ ν_I t 0 := rfl

/-- Evaluation lemma for `zeroSurvivalTailQ`. -/
@[simp, grind =]
lemma zeroSurvivalTailQ_apply (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (t : ℝ) :
    zeroSurvivalTailQ μ ν_ξ ν_I t = survivalTailQ μ ν_ξ ν_I t 0 := rfl

/-- The cumulative survival tail integral $Q(t) = \int_0^t q(u)\,\mathrm{d}u$ for $t \ge 0$. -/
noncomputable def cumSurvivalTailQ (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, zeroSurvivalTailQ μ ν_ξ ν_I u

/-- Definitional unfolding of `cumSurvivalTailQ`. -/
lemma cumSurvivalTailQ_def (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (t : ℝ) :
    cumSurvivalTailQ μ ν_ξ ν_I t = ∫ u in (0 : ℝ)..t, zeroSurvivalTailQ μ ν_ξ ν_I u := rfl

/-- Evaluation lemma for `cumSurvivalTailQ`. -/
@[simp, grind =]
lemma cumSurvivalTailQ_apply (μ : ℝ) (ν_ξ ν_I : Measure ℕ) (t : ℝ) :
    cumSurvivalTailQ μ ν_ξ ν_I t = ∫ u in (0 : ℝ)..t, zeroSurvivalTailQ μ ν_ξ ν_I u := rfl

/-- Scale representation: for $t \ge 0$ and $s \in [0, 1)$,
$q(t; s) = 1 / \Psi(W(\mu t + V((1 - s)^{-1})))$. -/
theorem survivalTailQ_eq_inv_immigScalePsi {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ ν_I : Measure ℕ} {γ α : ℝ} {L l : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l)
    {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Ico (0 : ℝ) 1) :
    survivalTailQ μ ν_ξ ν_I t s =
      1 / immigScalePsi ν_I (invScaleW ν_ξ (μ * t + scaleV ν_ξ (1 / (1 - s)))) := by
  have hx : 1 ≤ 1 / (1 - s) := (one_le_div (sub_pos.mpr hs.2)).mpr (by linarith [hs.1])
  have hy : 0 ≤ μ * t + scaleV ν_ξ (1 / (1 - s)) :=
    add_nonneg (mul_nonneg hμ.le ht) (scaleV_nonneg hoff hx)
  have hW : 1 ≤ invScaleW ν_ξ (μ * t + scaleV ν_ξ (1 / (1 - s))) := one_le_invScaleW hoff hy
  have hF : branchingPgf μ ν_ξ t s =
      1 - 1 / invScaleW ν_ξ (μ * t + scaleV ν_ξ (1 / (1 - s))) :=
    branchingPgf_of_lt_one μ ν_ξ t hs.2
  have hPsi_pos :
      0 < immigScalePsi ν_I (invScaleW ν_ξ (μ * t + scaleV ν_ξ (1 / (1 - s)))) :=
    immigScalePsi_pos himm hW
  rw [immigScalePsi_def, ← hF, ← survivalTailQ_def] at hPsi_pos ⊢
  have hq_ne : survivalTailQ μ ν_ξ ν_I t s ≠ 0 := by
    rw [one_div_pos] at hPsi_pos
    exact hPsi_pos.ne'
  rw [one_div_one_div]

/-- Zero-argument scale representation: for $t \ge 0$,
$q(t) = 1 / \Psi(W(\mu t))$. -/
theorem zeroSurvivalTailQ_eq_inv_immigScalePsi {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ ν_I : Measure ℕ} {γ α : ℝ} {L l : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l)
    {t : ℝ} (ht : 0 ≤ t) :
    zeroSurvivalTailQ μ ν_ξ ν_I t =
      1 / immigScalePsi ν_I (invScaleW ν_ξ (μ * t)) := by
  have h := survivalTailQ_eq_inv_immigScalePsi hμ hoff himm ht ⟨le_rfl, zero_lt_one⟩
  simpa only [zeroSurvivalTailQ_def, sub_zero, div_one, scaleV_one, add_zero] using h

/-- Regular variation of $q(t) = q(t; 0)$ at $+\infty$ with index $-\alpha / \gamma$. -/
theorem isRegularlyVarying_zeroSurvivalTailQ {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ ν_I : Measure ℕ} {γ α : ℝ} {L l : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) :
    Asymptotics.IsRegularlyVarying (zeroSurvivalTailQ μ ν_ξ ν_I) (-(α / γ)) := by
  let Wμ : ℝ → ℝ := fun t ↦ invScaleW ν_ξ (μ * t)
  have hW := isRegularlyVarying_invScaleW hoff
  have hWμ_top : Tendsto Wμ atTop atTop :=
    (tendsto_invScaleW_atTop hoff).comp (tendsto_id.const_mul_atTop hμ)
  have hWμ_rv : Asymptotics.IsRegularlyVarying Wμ (1 / γ) := by
    refine ⟨(tendsto_id.const_mul_atTop hμ).eventually hW.1, fun c hc ↦ ?_⟩
    have hlim := (hW.tendsto_div hc).comp (tendsto_id.const_mul_atTop hμ)
    refine hlim.congr fun t ↦ ?_
    dsimp only [Wμ, Function.comp_apply, id_eq]
    rw [← mul_assoc, mul_comm c μ, mul_assoc]
  have hcomp_rv : Asymptotics.IsRegularlyVarying (fun t ↦ immigScalePsi ν_I (Wμ t)) (α / γ) := by
    refine ⟨(hWμ_top.eventually (eventually_ge_atTop (1 : ℝ))).mono fun t ht ↦
      immigScalePsi_pos himm ht, fun c hc ↦ ?_⟩
    let c₀ : ℝ := c ^ (1 / γ)
    have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos hc _
    have hunif := (isRegularlyVarying_truncImmigScalePsi himm).tendstoUniformlyOn_div
      (measurable_truncImmigScalePsi himm) (half_pos hc₀_pos) (b := 2 * c₀)
    have hrat : Tendsto (fun t ↦ Wμ (c * t) / Wμ t) atTop (𝓝 c₀) := hWμ_rv.tendsto_div hc
    have hsub : Tendsto (fun t ↦ immigScalePsi ν_I (Wμ (c * t)) / immigScalePsi ν_I (Wμ t) -
        (Wμ (c * t) / Wμ t) ^ α) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨X, hX⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif ε hε)
      obtain ⟨T, hT⟩ := eventually_atTop.mp <|
        (hWμ_top.eventually (eventually_ge_atTop (max X 1))).and <|
        ((tendsto_id.const_mul_atTop hc).eventually
          (hWμ_top.eventually (eventually_ge_atTop (1 : ℝ)))).and <|
        hrat.eventually (Icc_mem_nhds (half_lt_self hc₀_pos) (by linarith : c₀ < 2 * c₀))
      refine ⟨T, fun t ht ↦ ?_⟩
      obtain ⟨hWt_ge, hWct_ge, hr_mem⟩ := hT t ht
      dsimp only [Function.comp_apply, id_eq] at hWct_ge
      have hWt_ge1 : 1 ≤ Wμ t := (le_max_right _ _).trans hWt_ge
      have hWt_pos : 0 < Wμ t := zero_lt_one.trans_le hWt_ge1
      have hstep := hX (Wμ t) ((le_max_left _ _).trans hWt_ge) (Wμ (c * t) / Wμ t) hr_mem
      rw [div_mul_cancel₀ _ hWt_pos.ne'] at hstep
      split_ifs at hstep with h₁
      · rw [Real.dist_eq, abs_sub_comm] at hstep
        simpa only [Real.dist_eq, sub_zero] using hstep
      · exact absurd hWct_ge h₁
    have hrpow : Tendsto (fun t ↦ (Wμ (c * t) / Wμ t) ^ α) atTop (𝓝 (c ^ (α / γ))) := by
      have h := hrat.rpow_const (p := α) (Or.inl hc₀_pos.ne')
      dsimp only [c₀] at h
      rwa [← Real.rpow_mul hc.le, one_div_mul_eq_div] at h
    simpa only [zero_add] using (hsub.add hrpow).congr fun t ↦ sub_add_cancel _ _
  refine hcomp_rv.inv.congr ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [Pi.inv_apply, Wμ]
  rw [zeroSurvivalTailQ_eq_inv_immigScalePsi hμ hoff himm ht, one_div]

lemma survivalTailQ_nonneg {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ ν_I : Measure ℕ} [IsProbabilityMeasure ν_I] {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {t s : ℝ} (ht : 0 ≤ t)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ survivalTailQ μ ν_ξ ν_I t s := by
  rw [survivalTailQ_def, sub_nonneg]
  exact immigrantPgf_le_one ν_I
    (branchingPgf_nonneg hμ hoff ht hs0 hs1) (branchingPgf_le_one hμ hoff ht hs0 hs1)

lemma survivalTailQ_le_one {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ ν_I : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {t s : ℝ} (ht : 0 ≤ t)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    survivalTailQ μ ν_ξ ν_I t s ≤ 1 := by
  rw [survivalTailQ_def, sub_le_self_iff]
  exact immigrantPgf_nonneg ν_I (branchingPgf_nonneg hμ hoff ht hs0 hs1)

lemma survivalTailQ_one_right (μ : ℝ) (ν_ξ ν_I : Measure ℕ) [IsProbabilityMeasure ν_I] (t : ℝ) :
    survivalTailQ μ ν_ξ ν_I t 1 = 0 := by
  simp [branchingPgf_one_right]

lemma antitoneOn_survivalTailQ_left {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ ν_I : Measure ℕ} [IsProbabilityMeasure ν_I] {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    AntitoneOn (fun t ↦ survivalTailQ μ ν_ξ ν_I t s) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht12
  dsimp only [survivalTailQ]
  have hF := monotoneOn_branchingPgf_left hμ hoff hs0 hs1 ht₁ ht₂ ht12
  have hg := monotoneOn_immigrantPgf ν_I
    ⟨branchingPgf_nonneg hμ hoff ht₁ hs0 hs1, branchingPgf_le_one hμ hoff ht₁ hs0 hs1⟩
    ⟨branchingPgf_nonneg hμ hoff ht₂ hs0 hs1, branchingPgf_le_one hμ hoff ht₂ hs0 hs1⟩ hF
  linarith

lemma antitoneOn_survivalTailQ_right {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ ν_I : Measure ℕ} [IsProbabilityMeasure ν_I] {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {t : ℝ} (ht : 0 ≤ t) :
    AntitoneOn (survivalTailQ μ ν_ξ ν_I t) (Icc 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hs12
  dsimp only [survivalTailQ]
  have hF := monotoneOn_branchingPgf_right hμ hoff ht hs₁ hs₂ hs12
  have hg := monotoneOn_immigrantPgf ν_I
    ⟨branchingPgf_nonneg hμ hoff ht hs₁.1 hs₁.2, branchingPgf_le_one hμ hoff ht hs₁.1 hs₁.2⟩
    ⟨branchingPgf_nonneg hμ hoff ht hs₂.1 hs₂.2, branchingPgf_le_one hμ hoff ht hs₂.1 hs₂.2⟩ hF
  linarith

lemma survivalTailQ_le_zeroSurvivalTailQ {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ ν_I : Measure ℕ} [IsProbabilityMeasure ν_I] {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {t s : ℝ} (ht : 0 ≤ t)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    survivalTailQ μ ν_ξ ν_I t s ≤ zeroSurvivalTailQ μ ν_ξ ν_I t := by
  rw [zeroSurvivalTailQ_def]
  exact antitoneOn_survivalTailQ_right hμ hoff ht ⟨le_rfl, zero_le_one⟩ ⟨hs0, hs1⟩ hs0

/-- Convergence $q(t) \to 0$ as $t \to +\infty$. -/
theorem tendsto_zeroSurvivalTailQ_atTop {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ ν_I : Measure ℕ} {γ α : ℝ} {L l : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) :
    Tendsto (zeroSurvivalTailQ μ ν_ξ ν_I) atTop (𝓝 0) := by
  have ⟨_, hα, hlsv, hlcont, hlpos, _⟩ := himm
  let l₁ : ℝ → ℝ := fun x ↦ (l (max 1 x))⁻¹
  have hl₁_cont : Continuous l₁ := by
    refine Continuous.inv₀ ?_ fun x ↦ (hlpos _ (le_max_left 1 x)).ne'
    exact hlcont.comp_continuous (continuous_const.max continuous_id) fun x ↦ le_max_left 1 x
  have hl₁_sv : Asymptotics.IsSlowlyVarying l₁ :=
    hlsv.inv.congr ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
      dsimp only [l₁, Pi.inv_apply]; rw [max_eq_right hx])
  have hPsi_top : Tendsto (immigScalePsi ν_I) atTop atTop := by
    refine (hl₁_sv.tendsto_rpow_mul_atTop hl₁_cont.measurable hα.1).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    dsimp only [l₁]
    rw [max_eq_right hx, immigScalePsi_eq_rpow_div himm hx, div_eq_mul_inv]
  have hcomp_top : Tendsto (fun t ↦ immigScalePsi ν_I (invScaleW ν_ξ (μ * t))) atTop atTop :=
    hPsi_top.comp ((tendsto_invScaleW_atTop hoff).comp (tendsto_id.const_mul_atTop hμ))
  refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hcomp_top).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (zeroSurvivalTailQ_eq_inv_immigScalePsi hμ hoff himm ht).symm

lemma continuousOn_survivalTailQ_left {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ ν_I : Measure ℕ} [IsProbabilityMeasure ν_I] {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ContinuousOn (fun t ↦ survivalTailQ μ ν_ξ ν_I t s) (Ici 0) := by
  rcases eq_or_lt_of_le hs1 with rfl | hlt
  · exact continuousOn_const.congr fun t _ ↦ survivalTailQ_one_right μ ν_ξ ν_I t
  · have hx : 1 ≤ 1 / (1 - s) := (one_le_div (sub_pos.mpr hlt)).mpr (by linarith)
    let y₀ := scaleV ν_ξ (1 / (1 - s))
    have hy₀ : 0 ≤ y₀ := scaleV_nonneg hoff hx
    have hlin_cont : Continuous (fun t : ℝ ↦ μ * t + y₀) :=
      (continuous_const.mul continuous_id).add continuous_const
    have hlin_maps : MapsTo (fun t : ℝ ↦ μ * t + y₀) (Ici 0) (Ici 0) := fun t (ht : 0 ≤ t) ↦ by
      dsimp only [y₀]; exact add_nonneg (mul_nonneg hμ.le ht) hy₀
    have hW_cont : ContinuousOn (fun t ↦ invScaleW ν_ξ (μ * t + y₀)) (Ici 0) :=
      (continuousOn_invScaleW hoff).comp hlin_cont.continuousOn hlin_maps
    have hF_cont : ContinuousOn (fun t ↦ branchingPgf μ ν_ξ t s) (Ici 0) := by
      have h1 : ContinuousOn (fun t ↦ 1 - 1 / invScaleW ν_ξ (μ * t + y₀)) (Ici 0) :=
        continuousOn_const.sub (continuousOn_const.div hW_cont fun t ht ↦
          (zero_lt_one.trans_le (one_le_invScaleW hoff (hlin_maps ht))).ne')
      exact h1.congr fun t _ ↦ branchingPgf_of_lt_one μ ν_ξ t hlt
    have hF_maps : MapsTo (fun t ↦ branchingPgf μ ν_ξ t s) (Ici 0) (Ico 0 1) :=
      fun t ht ↦ branchingPgf_mem_Ico hμ hoff ht ⟨hs0, hlt⟩
    exact continuousOn_const.sub ((continuousOn_immigrantPgf_Ico ν_I).comp hF_cont hF_maps)

lemma intervalIntegrable_zeroSurvivalTailQ {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ ν_I : Measure ℕ} [IsProbabilityMeasure ν_I] {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (zeroSurvivalTailQ μ ν_ξ ν_I) volume a b := by
  have hcont : ContinuousOn (zeroSurvivalTailQ μ ν_ξ ν_I) (Ici 0) :=
    continuousOn_survivalTailQ_left hμ hoff le_rfl zero_le_one
  refine (hcont.mono ?_).intervalIntegrable
  intro t ht
  rcases le_total a b with hab | hab
  · rw [Set.uIcc_of_le hab] at ht; exact ha.trans ht.1
  · rw [Set.uIcc_of_ge hab] at ht; exact hb.trans ht.1

end Papers.arxiv_2501_02277
