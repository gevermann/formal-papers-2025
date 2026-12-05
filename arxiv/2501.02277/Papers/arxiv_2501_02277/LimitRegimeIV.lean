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

public import Papers.arxiv_2501_02277.BranchingAsymptotics
public import Papers.arxiv_2501_02277.PoissonImmigration

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Limit Theorem for Critical MBPNPI in Regime (iv)

Formalizes the fourth limit regime from Section 5 (`\label{limtheor}`, `\label{thm4.6}`(iv)) of
Kosto V. Mitov and Nikolay M. Yanev, *On a class of critical Markov branching processes with
non-homogeneous Poisson immigration* (`arXiv:2501.02277`), when $t q(t) \to 0$ and
$Q(t) \to \infty$:

- Scale $B(x)$ (`slowScaleB`), inverse $\overleftarrow{B}(y)$ (`invSlowScaleB`), normalization
  $A(x) = B(V(\max(1, x)))$ (`logNormA`), and slow variation of $B$ (`isSlowlyVarying_slowScaleB`).
- Exponent limit $I(t; s(t)) \to -(\rho / \mu) \log \sigma$ (`tendsto_mbpnpiExponentI_regime_iv`)
  and p.g.f. limit $\Phi(t; s(t)) \to \sigma^{\rho / \mu}$ (`tendsto_pgf_regime_iv`).
- Weak limit laws (`tendsto_prob_div_logNormA_le`, `tendsto_prob_div_logNormA_rpow_le`) for
  $A(Y(t)) / A(W(t))$ on $(0, 1)$.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02277.slowScaleB`, `Papers.arxiv_2501_02277.invSlowScaleB`,
  `Papers.arxiv_2501_02277.logNormA`: scale function $B$, inverse $\overleftarrow{B}$, and
  logarithmic normalization $A$.
- `Papers.arxiv_2501_02277.isSlowlyVarying_slowScaleB`,
  `Papers.arxiv_2501_02277.tendsto_slowScaleB_atTop`,
  `Papers.arxiv_2501_02277.le_logNormA_div_iff`: slow variation, divergence, and level-set
  equivalence.
- `Papers.arxiv_2501_02277.tendsto_mbpnpiExponentI_regime_iv`,
  `Papers.arxiv_2501_02277.tendsto_pgf_regime_iv`: exponent and p.g.f. limits in Regime (iv).
- `Papers.arxiv_2501_02277.tendsto_prob_div_logNormA_le`,
  `Papers.arxiv_2501_02277.tendsto_prob_div_logNormA_rpow_le`: limiting CDF $x^{\rho / \mu}$ and
  rescaled uniform limit law on $(0, 1)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02277`, Section 5):
- `\label{thm4.6}`(iv) (Theorem 5.1(iv)): `slowScaleB`, `invSlowScaleB`, `logNormA`,
  `tendsto_mbpnpiExponentI_regime_iv`, `tendsto_pgf_regime_iv`,
  `tendsto_prob_div_logNormA_le`, `tendsto_prob_div_logNormA_rpow_le`.

## Formalization Notes

`\label{thm4.6}`(iv) (Theorem 5.1(iv)) in `arXiv:2501.02277` omits $\lim_{t \to \infty}$ in the
display, drops the $1 / \mu$ substitution factor in the proof, and drops $\rho$ in the limit
exponent; the actual weak limit is $x^{\rho / \mu}$ (`tendsto_prob_div_logNormA_le`), reducing to
$x$ after raising to the power $\rho / \mu$ (`tendsto_prob_div_logNormA_rpow_le`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2501_02277

/-! ### 1. Scale Function $B(x)$, Inverse $\overleftarrow{B}(y)$, and Normalization $A(x)$ -/

/-- The scale function $B(x) = \exp\left(\int_0^x \frac{\mathrm{d}u}{\Psi(W(u))}\right)$
used to normalize the critical MBPNPI process in the regime $t q(t) \to 0$, $Q(t) \to \infty$. -/
noncomputable def slowScaleB (ν_ξ ν_I : Measure ℕ) (x : ℝ) : ℝ :=
  Real.exp (∫ u in (0 : ℝ)..x, 1 / immigScalePsi ν_I (invScaleW ν_ξ u))

/-- Definitional unfolding of `slowScaleB`. -/
lemma slowScaleB_def (ν_ξ ν_I : Measure ℕ) (x : ℝ) : slowScaleB ν_ξ ν_I x =
    Real.exp (∫ u in (0 : ℝ)..x, 1 / immigScalePsi ν_I (invScaleW ν_ξ u)) := rfl

/-- Evaluation lemma for `slowScaleB`. -/
@[simp, grind =] lemma slowScaleB_apply (ν_ξ ν_I : Measure ℕ) (x : ℝ) : slowScaleB ν_ξ ν_I x =
    Real.exp (∫ u in (0 : ℝ)..x, 1 / immigScalePsi ν_I (invScaleW ν_ξ u)) := rfl

/-- Value of `slowScaleB` at $x = 0$: $B(0) = 1$. -/
lemma slowScaleB_zero (ν_ξ ν_I : Measure ℕ) : slowScaleB ν_ξ ν_I 0 = 1 := by simp

/-- Strict positivity of `slowScaleB` everywhere on $\mathbb{R}$. -/
lemma slowScaleB_pos (ν_ξ ν_I : Measure ℕ) (x : ℝ) : 0 < slowScaleB ν_ξ ν_I x := Real.exp_pos _

/-- Representation $B(x) = \exp(\mu Q(x / \mu))$ for $x \ge 0$ and $\mu > 0$. -/
theorem slowScaleB_eq_exp_mul_cumSurvivalTailQ {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ ν_I : Measure ℕ} {γ α : ℝ} {L l : ℝ → ℝ} (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) {x : ℝ} (hx : 0 ≤ x) :
    slowScaleB ν_ξ ν_I x = Real.exp (μ * cumSurvivalTailQ μ ν_ξ ν_I (x / μ)) := by
  rw [slowScaleB_def, cumSurvivalTailQ_def]; congr 1
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun u ↦ 1 / immigScalePsi ν_I (invScaleW ν_ξ u)) hμ.ne' (a := 0) (b := x / μ)
  rw [mul_zero, mul_div_cancel₀ x hμ.ne', smul_eq_mul] at hsub
  have hint : ∫ v in (0 : ℝ)..(x / μ), 1 / immigScalePsi ν_I (invScaleW ν_ξ (μ * v)) =
      ∫ v in (0 : ℝ)..(x / μ), zeroSurvivalTailQ μ ν_ξ ν_I v :=
    intervalIntegral.integral_congr fun v hv ↦ by
      rw [Set.uIcc_of_le (div_nonneg hx hμ.le)] at hv
      exact (zeroSurvivalTailQ_eq_inv_immigScalePsi hμ hoff himm hv.1).symm
  rw [← hint, hsub, mul_inv_cancel_left₀ hμ.ne']

private lemma continuousOn_inv_immigScalePsi_invScaleW {ν_ξ ν_I : Measure ℕ} {γ α : ℝ}
    {L l : ℝ → ℝ} (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) :
    ContinuousOn (fun u ↦ 1 / immigScalePsi ν_I (invScaleW ν_ξ u)) (Ici 0) :=
  have : IsProbabilityMeasure ν_I := himm.1
  (continuousOn_survivalTailQ_left (ν_I := ν_I) zero_lt_one hoff le_rfl zero_le_one).congr
    fun _ hu ↦ by simpa only [zeroSurvivalTailQ_def, one_mul] using
      (zeroSurvivalTailQ_eq_inv_immigScalePsi zero_lt_one hoff himm hu).symm

private lemma intervalIntegrable_inv_immigScalePsi_invScaleW {ν_ξ ν_I : Measure ℕ} {γ α : ℝ}
    {L l : ℝ → ℝ} (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun u ↦ 1 / immigScalePsi ν_I (invScaleW ν_ξ u)) volume a b := by
  have : IsProbabilityMeasure ν_I := himm.1
  refine (intervalIntegrable_zeroSurvivalTailQ (ν_I := ν_I) zero_lt_one hoff ha hb).congr
    fun u hu ↦ ?_
  rcases le_total a b with hab | hab <;> [rw [Set.uIoc_of_le hab] at hu;
    rw [Set.uIoc_of_ge hab] at hu] <;>
  simpa only [zeroSurvivalTailQ_def, one_mul] using zeroSurvivalTailQ_eq_inv_immigScalePsi
    zero_lt_one hoff himm (by first | exact ha.trans hu.1.le | exact hb.trans hu.1.le)

/-- Derivative $B'(x) = B(x) / \Psi(W(x))$ for $x > 0$. -/
lemma hasDerivAt_slowScaleB {ν_ξ ν_I : Measure ℕ} {γ α : ℝ} {L l : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (himm : IsInfiniteMeanImmigrant ν_I α l)
    {x : ℝ} (hx : 0 < x) : HasDerivAt (slowScaleB ν_ξ ν_I)
      (slowScaleB ν_ξ ν_I x / immigScalePsi ν_I (invScaleW ν_ξ x)) x := by
  have hcont := (continuousOn_inv_immigScalePsi_invScaleW hoff himm).mono Ioi_subset_Ici_self
  have hderiv := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_inv_immigScalePsi_invScaleW hoff himm le_rfl hx.le)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi (μ := volume) x hx)
    (hcont.continuousAt (isOpen_Ioi.mem_nhds hx))
  have heq : slowScaleB ν_ξ ν_I =
      fun u ↦ Real.exp (∫ s in (0 : ℝ)..u, 1 / immigScalePsi ν_I (invScaleW ν_ξ s)) := rfl
  rw [heq]; convert hderiv.exp using 1; rw [← heq, slowScaleB_def, mul_one_div]

/-- Continuity of `slowScaleB` on $[0, \infty)$. -/
lemma continuousOn_slowScaleB {ν_ξ ν_I : Measure ℕ} {γ α : ℝ} {L l : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (himm : IsInfiniteMeanImmigrant ν_I α l) :
    ContinuousOn (slowScaleB ν_ξ ν_I) (Ici 0) := by
  refine Real.continuous_exp.comp_continuousOn fun x (hx : 0 ≤ x) ↦ ?_
  obtain ⟨b, hxb⟩ := exists_gt x
  have h1 : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, 1 / immigScalePsi ν_I (invScaleW ν_ξ u))
      (Icc 0 b) := by
    rw [← uIcc_of_le (hx.trans hxb.le)]; refine intervalIntegral.continuousOn_primitive_interval ?_
    rw [uIcc_of_le (hx.trans hxb.le)]
    exact ((continuousOn_inv_immigScalePsi_invScaleW hoff himm).mono
      fun _ (h : _ ∈ Icc 0 b) ↦ h.1).integrableOn_Icc
  exact (h1 x ⟨hx, hxb.le⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hxb, fun _ hu ↦ ⟨hu.2, hu.1.le⟩⟩)

/-- Strict monotonicity of `slowScaleB` on $[0, \infty)$. -/
lemma strictMonoOn_slowScaleB {ν_ξ ν_I : Measure ℕ} {γ α : ℝ} {L l : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (himm : IsInfiniteMeanImmigrant ν_I α l) :
    StrictMonoOn (slowScaleB ν_ξ ν_I) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_slowScaleB hoff himm) ?_
  rw [interior_Ici]; intro x (hx : 0 < x); rw [(hasDerivAt_slowScaleB hoff himm hx).deriv]
  exact div_pos (slowScaleB_pos ν_ξ ν_I x) (immigScalePsi_pos himm (one_le_invScaleW hoff hx.le))

/-- Lower bound $1 \le B(x)$ for all $x \ge 0$. -/
lemma one_le_slowScaleB {ν_ξ ν_I : Measure ℕ} {γ α : ℝ} {L l : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (himm : IsInfiniteMeanImmigrant ν_I α l)
    {x : ℝ} (hx : 0 ≤ x) : 1 ≤ slowScaleB ν_ξ ν_I x := by
  rw [← slowScaleB_zero ν_ξ ν_I]
  exact (strictMonoOn_slowScaleB hoff himm).monotoneOn Set.self_mem_Ici hx hx

/-- Divergence $B(x) \to +\infty$ as $x \to +\infty$ when $Q(t) \to +\infty$. -/
theorem tendsto_slowScaleB_atTop {μ : ℝ} (hμ : 0 < μ) {ν_ξ ν_I : Measure ℕ}
    {γ α : ℝ} {L l : ℝ → ℝ} (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l)
    (hQinf : Tendsto (cumSurvivalTailQ μ ν_ξ ν_I) atTop atTop) :
    Tendsto (slowScaleB ν_ξ ν_I) atTop atTop :=
  (Real.tendsto_exp_atTop.comp ((hQinf.comp (tendsto_id.atTop_div_const hμ)).const_mul_atTop hμ)
    ).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦
      (slowScaleB_eq_exp_mul_cumSurvivalTailQ hμ hoff himm hx).symm)

/-- Slow variation of $B(x)$ at $+\infty$ when $t q(t) \to 0$ as $t \to +\infty$. -/
theorem isSlowlyVarying_slowScaleB {μ : ℝ} (hμ : 0 < μ) {ν_ξ ν_I : Measure ℕ}
    {γ α : ℝ} {L l : ℝ → ℝ} (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l)
    (htq0 : Tendsto (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t) atTop (𝓝 0)) :
    Asymptotics.IsSlowlyVarying (slowScaleB ν_ξ ν_I) := by
  have : IsProbabilityMeasure ν_I := himm.1
  let φ : ℝ → ℝ := fun u ↦ 1 / immigScalePsi ν_I (invScaleW ν_ξ u)
  have hφ_anti : AntitoneOn φ (Ici 0) := fun u₁ hu₁ u₂ hu₂ hu12 ↦
    one_div_le_one_div_of_le (immigScalePsi_pos himm (one_le_invScaleW hoff hu₁))
      (monotoneOn_immigScalePsi himm (one_le_invScaleW hoff hu₁)
        ((one_le_invScaleW hoff hu₁).trans ((strictMonoOn_invScaleW hoff).monotoneOn hu₁ hu₂ hu12))
        ((strictMonoOn_invScaleW hoff).monotoneOn hu₁ hu₂ hu12))
  have h_xφ : Tendsto (fun x ↦ x * φ x) atTop (𝓝 0) := by
    have hlim := (htq0.comp (tendsto_id.atTop_div_const hμ)).const_mul μ; rw [mul_zero] at hlim
    refine hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [Function.comp_apply, id_eq, φ]
    rw [zeroSurvivalTailQ_eq_inv_immigScalePsi hμ hoff himm (div_nonneg hx hμ.le),
      mul_div_cancel₀ x hμ.ne']; field_simp [hμ.ne']
  have h_ge1 : ∀ c ≥ (1 : ℝ),
      Tendsto (fun x ↦ slowScaleB ν_ξ ν_I (c * x) / slowScaleB ν_ξ ν_I x) atTop (𝓝 1) := by
    intro c hc
    have h_int : Tendsto (fun x ↦ ∫ u in x..(c * x), φ u) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [mul_zero] using h_xφ.const_mul (c - 1))
        ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
          intervalIntegral.integral_nonneg (le_mul_of_one_le_left hx.le hc) fun u hu ↦
            div_nonneg zero_le_one (immigScalePsi_pos himm
              (one_le_invScaleW hoff (hx.le.trans hu.1))).le)
        ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
          have hxcx := le_mul_of_one_le_left hx.le hc
          calc ∫ u in x..(c * x), φ u ≤ ∫ _ in x..(c * x), φ x :=
                intervalIntegral.integral_mono_on hxcx
                  (intervalIntegrable_inv_immigScalePsi_invScaleW hoff himm hx.le
                    (hx.le.trans hxcx))
                  intervalIntegrable_const fun u hu ↦ hφ_anti hx.le (hx.le.trans hu.1) hu.1
            _ = (c - 1) * (x * φ x) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
    have hexp : Tendsto (fun x ↦ Real.exp (∫ u in x..(c * x), φ u)) atTop (𝓝 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp h_int; rwa [Real.exp_zero] at h
    refine hexp.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_immigScalePsi_invScaleW hoff himm le_rfl hx.le)
      (intervalIntegrable_inv_immigScalePsi_invScaleW hoff himm hx.le
        (hx.le.trans (le_mul_of_one_le_left hx.le hc)))
    dsimp only [Function.comp_apply, φ]
    rw [slowScaleB_def, slowScaleB_def, ← hadj, Real.exp_add]; field_simp [(Real.exp_pos _).ne']
  refine ⟨Eventually.of_forall fun _ ↦ slowScaleB_pos ν_ξ ν_I _, fun c hc ↦ ?_⟩
  rcases le_or_gt 1 c with hc1 | hc1
  · exact h_ge1 c hc1
  · have h1 := ((h_ge1 c⁻¹ ((one_le_inv₀ hc).mpr hc1.le)).comp
      (tendsto_id.const_mul_atTop hc)).inv₀ one_ne_zero
    rw [inv_one] at h1; refine h1.congr fun x ↦ ?_
    dsimp only [Function.comp_apply, id_eq]; rw [inv_mul_cancel_left₀ hc.ne', inv_div]

/-- The inverse function $\overleftarrow{B}(y)$ of the scale function $B(x)$ on $[1, \infty)$. -/
noncomputable def invSlowScaleB (ν_ξ ν_I : Measure ℕ) (y : ℝ) : ℝ :=
  sInf {x : ℝ | 0 ≤ x ∧ y ≤ slowScaleB ν_ξ ν_I x}

/-- Definitional unfolding of `invSlowScaleB`. -/
lemma invSlowScaleB_def (ν_ξ ν_I : Measure ℕ) (y : ℝ) : invSlowScaleB ν_ξ ν_I y =
    sInf {x : ℝ | 0 ≤ x ∧ y ≤ slowScaleB ν_ξ ν_I x} := rfl

/-- Evaluation lemma for `invSlowScaleB`. -/
@[simp, grind =] lemma invSlowScaleB_apply (ν_ξ ν_I : Measure ℕ) (y : ℝ) :
    invSlowScaleB ν_ξ ν_I y = sInf {x : ℝ | 0 ≤ x ∧ y ≤ slowScaleB ν_ξ ν_I x} := rfl

/-- Nonnegativity $\overleftarrow{B}(y) \ge 0$ for all $y \in \mathbb{R}$. -/
lemma nonneg_invSlowScaleB (ν_ξ ν_I : Measure ℕ) (y : ℝ) : 0 ≤ invSlowScaleB ν_ξ ν_I y := by
  rw [invSlowScaleB_def]; by_cases hne : {x : ℝ | 0 ≤ x ∧ y ≤ slowScaleB ν_ξ ν_I x}.Nonempty
  · exact le_csInf hne fun _ h ↦ h.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Right inverse identity $B(\overleftarrow{B}(y)) = y$ for all $y \ge 1$. -/
lemma slowScaleB_invSlowScaleB {μ : ℝ} (hμ : 0 < μ) {ν_ξ ν_I : Measure ℕ} {γ α : ℝ} {L l : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (himm : IsInfiniteMeanImmigrant ν_I α l)
    (hQinf : Tendsto (cumSurvivalTailQ μ ν_ξ ν_I) atTop atTop) {y : ℝ} (hy : 1 ≤ y) :
    slowScaleB ν_ξ ν_I (invSlowScaleB ν_ξ ν_I y) = y := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_slowScaleB_atTop hμ hoff himm hQinf).eventually_ge_atTop y)
  obtain ⟨x₀, hx₀, hxy₀⟩ := intermediate_value_Icc (le_max_left (0 : ℝ) M)
    ((continuousOn_slowScaleB hoff himm).mono fun _ h ↦ h.1)
    ⟨by rw [slowScaleB_zero]; exact hy, hM (max 0 M) (le_max_right _ _)⟩
  have huniq : invSlowScaleB ν_ξ ν_I y = x₀ := by
    rw [invSlowScaleB_def]; refine le_antisymm (csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hx₀.1, hxy₀.ge⟩)
      (le_csInf ⟨x₀, hx₀.1, hxy₀.ge⟩ fun x hx ↦ ?_)
    by_contra hlt; push Not at hlt
    linarith [strictMonoOn_slowScaleB hoff himm hx.1 hx₀.1 hlt, hx.2]
  rw [huniq, hxy₀]

/-- Left inverse identity $\overleftarrow{B}(B(x)) = x$ for all $x \ge 0$. -/
lemma invSlowScaleB_slowScaleB {ν_ξ ν_I : Measure ℕ} {γ α : ℝ} {L l : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (himm : IsInfiniteMeanImmigrant ν_I α l)
    {x : ℝ} (hx : 0 ≤ x) : invSlowScaleB ν_ξ ν_I (slowScaleB ν_ξ ν_I x) = x := by
  rw [invSlowScaleB_def]; refine le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hx, le_rfl⟩)
    (le_csInf ⟨x, hx, le_rfl⟩ fun z hz ↦ ?_)
  by_contra hlt; push Not at hlt; linarith [strictMonoOn_slowScaleB hoff himm hz.1 hx hlt, hz.2]

/-- Strict monotonicity of $\overleftarrow{B}(y)$ on $[1, \infty)$. -/
lemma strictMonoOn_invSlowScaleB {μ : ℝ} (hμ : 0 < μ) {ν_ξ ν_I : Measure ℕ} {γ α : ℝ} {L l : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (himm : IsInfiniteMeanImmigrant ν_I α l)
    (hQinf : Tendsto (cumSurvivalTailQ μ ν_ξ ν_I) atTop atTop) :
    StrictMonoOn (invSlowScaleB ν_ξ ν_I) (Ici 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt; by_contra hle; push Not at hle
  have := (strictMonoOn_slowScaleB hoff himm).monotoneOn
    (nonneg_invSlowScaleB ν_ξ ν_I y₂) (nonneg_invSlowScaleB ν_ξ ν_I y₁) hle
  rw [slowScaleB_invSlowScaleB hμ hoff himm hQinf hy₂,
    slowScaleB_invSlowScaleB hμ hoff himm hQinf hy₁] at this; linarith

/-- Divergence $\overleftarrow{B}(y) \to +\infty$ as $y \to +\infty$. -/
lemma tendsto_invSlowScaleB_atTop {μ : ℝ} (hμ : 0 < μ) {ν_ξ ν_I : Measure ℕ} {γ α : ℝ} {L l : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (himm : IsInfiniteMeanImmigrant ν_I α l)
    (hQinf : Tendsto (cumSurvivalTailQ μ ν_ξ ν_I) atTop atTop) :
    Tendsto (invSlowScaleB ν_ξ ν_I) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M; refine ⟨slowScaleB ν_ξ ν_I (max 0 M), fun y hy ↦ ?_⟩
  have hB0 := one_le_slowScaleB hoff himm (le_max_left 0 M)
  have hle := (strictMonoOn_invSlowScaleB hμ hoff himm hQinf).monotoneOn hB0 (hB0.trans hy) hy
  rw [invSlowScaleB_slowScaleB hoff himm (le_max_left 0 M)] at hle
  exact (le_max_right 0 M).trans hle

/-- Logarithmic normalization $A(x) = B(V(\max(1, x)))$ for $x \ge 0$ ($A(x) = 1$ on $[0, 1]$). -/
noncomputable def logNormA (ν_ξ ν_I : Measure ℕ) (x : ℝ) : ℝ :=
  slowScaleB ν_ξ ν_I (scaleV ν_ξ (max 1 x))

/-- Definitional unfolding of `logNormA`. -/
lemma logNormA_def (ν_ξ ν_I : Measure ℕ) (x : ℝ) :
    logNormA ν_ξ ν_I x = slowScaleB ν_ξ ν_I (scaleV ν_ξ (max 1 x)) := rfl

/-- Evaluation lemma for `logNormA`. -/
@[simp, grind =] lemma logNormA_apply (ν_ξ ν_I : Measure ℕ) (x : ℝ) :
    logNormA ν_ξ ν_I x = slowScaleB ν_ξ ν_I (scaleV ν_ξ (max 1 x)) := rfl

/-- Integral formula $A(x) = \exp(\int_0^{V(x)} (\Psi(W(u)))^{-1}\,\mathrm{d}u)$ for $x \ge 1$. -/
lemma logNormA_eq_exp_integral (ν_ξ ν_I : Measure ℕ) {x : ℝ} (hx : 1 ≤ x) :
    logNormA ν_ξ ν_I x =
      Real.exp (∫ u in (0 : ℝ)..scaleV ν_ξ x, 1 / immigScalePsi ν_I (invScaleW ν_ξ u)) := by
  rw [logNormA_def, max_eq_right hx, slowScaleB_def]

/-- Composition identity $A(W(t)) = B(t)$ for all $t \ge 0$. -/
lemma logNormA_invScaleW {ν_ξ ν_I : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) {t : ℝ} (ht : 0 ≤ t) :
    logNormA ν_ξ ν_I (invScaleW ν_ξ t) = slowScaleB ν_ξ ν_I t := by
  rw [logNormA_def, max_eq_right (one_le_invScaleW hoff ht), scaleV_invScaleW hoff ht]

/-- Equivalence between level sets $A(n) / A(W(t)) \le \sigma$ and
$n \le W(\overleftarrow{B}(\sigma B(t)))$ for all $n \in \mathbb{N}$. -/
theorem le_logNormA_div_iff {μ : ℝ} (hμ : 0 < μ) {ν_ξ ν_I : Measure ℕ} {γ α : ℝ} {L l : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (himm : IsInfiniteMeanImmigrant ν_I α l)
    (hQinf : Tendsto (cumSurvivalTailQ μ ν_ξ ν_I) atTop atTop)
    {σ t : ℝ} (ht : 0 ≤ t) (hσB : 1 ≤ σ * slowScaleB ν_ξ ν_I t) (n : ℕ) :
    logNormA ν_ξ ν_I (n : ℝ) / logNormA ν_ξ ν_I (invScaleW ν_ξ t) ≤ σ ↔
      (n : ℝ) ≤ invScaleW ν_ξ (invSlowScaleB ν_ξ ν_I (σ * slowScaleB ν_ξ ν_I t)) := by
  let B_t := slowScaleB ν_ξ ν_I t; let y_σ := invSlowScaleB ν_ξ ν_I (σ * B_t)
  have hy_σ0 : 0 ≤ y_σ := nonneg_invSlowScaleB ν_ξ ν_I (σ * B_t)
  have hW_ge1 := one_le_invScaleW hoff hy_σ0
  rw [logNormA_invScaleW hoff ht, logNormA_def]
  change slowScaleB ν_ξ ν_I (scaleV ν_ξ (max 1 (n : ℝ))) / B_t ≤ σ ↔ (n : ℝ) ≤ invScaleW ν_ξ y_σ
  rw [div_le_iff₀ (slowScaleB_pos ν_ξ ν_I t), ← slowScaleB_invSlowScaleB hμ hoff himm hQinf hσB,
    (strictMonoOn_slowScaleB hoff himm).le_iff_le (scaleV_nonneg hoff (le_max_left 1 _)) hy_σ0]
  have hiff : scaleV ν_ξ (max 1 (n : ℝ)) ≤ y_σ ↔ max 1 (n : ℝ) ≤ invScaleW ν_ξ y_σ := by
    conv_lhs => rw [← scaleV_invScaleW hoff hy_σ0]
    exact (strictMonoOn_scaleV hoff).le_iff_le (le_max_left 1 _) hW_ge1
  rw [hiff, max_le_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hW_ge1, h⟩⟩

/-! ### 2. Asymptotic Exponent and PGF Limit in Regime (iv) -/

private lemma tendsto_one_sub_exp_neg_div_self :
    Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have hneg : Tendsto (fun u : ℝ ↦ -u) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp))
      (eventually_mem_nhdsWithin.mono fun _ (hu : 0 < _) ↦ (neg_lt_zero.mpr hu).ne)
  refine (hd.tendsto_slope_zero.comp hneg).congr' (eventually_mem_nhdsWithin.mono fun _ _ ↦ by
    dsimp only [Function.comp_apply]
    rw [zero_add, Real.exp_zero, smul_eq_mul, inv_neg, neg_mul, ← div_eq_inv_mul]; ring)

private lemma tendsto_scaleV_inv_one_sub_exp_div_atTop
    {ν_ξ : Measure ℕ} {γ : ℝ} {L : ℝ → ℝ} (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    {w : ℝ → ℝ} (hw_top : Tendsto w atTop atTop) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t ↦ scaleV ν_ξ (1 / (1 - Real.exp (-lam / w t))) / scaleV ν_ξ (w t))
      atTop (𝓝 (lam ^ (-γ))) := by
  let V₁ : ℝ → ℝ := fun x ↦ if 1 ≤ x then scaleV ν_ξ x else 0
  have hV₁_eq : V₁ =ᶠ[atTop] scaleV ν_ξ :=
    (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hV₁_meas : Measurable V₁ := by
    have hcont : Continuous (fun x ↦ scaleV ν_ξ (max 1 x)) :=
      (continuousOn_scaleV hoff).comp_continuous (continuous_const.max continuous_id)
        fun x ↦ le_max_left 1 x
    rw [show V₁ = fun x ↦ if 1 ≤ x then scaleV ν_ξ (max 1 x) else 0 by
      ext x; dsimp only [V₁]; split_ifs with hx <;> [rw [max_eq_right hx]; rfl]]
    exact Measurable.ite measurableSet_Ici hcont.measurable measurable_const
  let c : ℝ → ℝ := fun t ↦ 1 / ((1 - Real.exp (-lam / w t)) * w t)
  have hu_gt0 : Tendsto (fun t ↦ lam / w t) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_const_nhds.div_atTop hw_top)
      ((hw_top.eventually (eventually_gt_atTop (0 : ℝ))).mono fun _ ht ↦ div_pos hlam ht)
  have hc_lim : Tendsto c atTop (𝓝 lam⁻¹) := by
    have h1 := ((tendsto_one_sub_exp_neg_div_self.comp hu_gt0).const_mul lam).inv₀
      (mul_ne_zero hlam.ne' one_ne_zero); rw [mul_one] at h1
    refine h1.congr' ((hw_top.eventually (eventually_gt_atTop (0 : ℝ))).mono fun t ht ↦ ?_)
    dsimp only [Function.comp_apply, c]; rw [one_div]; congr 1; field_simp [ht.ne']
  have hc₀_pos : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hunif := ((isRegularlyVarying_scaleV hoff).congr hV₁_eq.symm).tendstoUniformlyOn_div
    hV₁_meas (half_pos hc₀_pos) (b := 2 * lam⁻¹)
  have hsub : Tendsto (fun t ↦ scaleV ν_ξ (1 / (1 - Real.exp (-lam / w t))) /
      scaleV ν_ξ (w t) - c t ^ γ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨X, hX⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif ε hε)
    obtain ⟨T, hT⟩ := eventually_atTop.mp <| (hw_top.eventually (eventually_ge_atTop (max X 1))).and
      (hc_lim.eventually (Icc_mem_nhds (half_lt_self hc₀_pos) (by linarith : lam⁻¹ < 2 * lam⁻¹)))
    refine ⟨T, fun t ht ↦ ?_⟩; obtain ⟨hwt_ge, hc_mem⟩ := hT t ht
    have hwt_ge1 := (le_max_right X 1).trans hwt_ge; have hwt_pos := zero_lt_one.trans_le hwt_ge1
    have hcw_eq : c t * w t = 1 / (1 - Real.exp (-lam / w t)) := by
      dsimp only [c]; field_simp [hwt_pos.ne']
    have hcw_ge1 : 1 ≤ c t * w t := by
      rw [hcw_eq, one_le_div (sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (div_neg_of_neg_of_pos (neg_lt_zero.mpr hlam) hwt_pos)))]
      linarith [Real.exp_pos (-lam / w t)]
    have hstep := hX (w t) ((le_max_left _ _).trans hwt_ge) (c t) hc_mem
    rw [hcw_eq] at hstep; dsimp only [V₁] at hstep
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcw_ge1 (hcw_eq.symm ▸ h)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hwt_ge1 h), Real.dist_eq, abs_sub_comm] at hstep
    simpa only [Real.dist_eq, sub_zero] using hstep
  have hrpow : Tendsto (fun t ↦ c t ^ γ) atTop (𝓝 (lam ^ (-γ))) := by
    have h := hc_lim.rpow_const (p := γ) (Or.inl hc₀_pos.ne')
    rwa [Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le] at h
  simpa only [zero_add] using (hsub.add hrpow).congr fun t ↦ sub_add_cancel _ _

private lemma tendsto_slowScaleB_comp_div_of_tendsto_div
    {ν_ξ ν_I : Measure ℕ} {γ α : ℝ} {L l : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (himm : IsInfiniteMeanImmigrant ν_I α l)
    (hB_sv : Asymptotics.IsSlowlyVarying (slowScaleB ν_ξ ν_I))
    {a y : ℝ → ℝ} (hy_top : Tendsto y atTop atTop)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hdiv : Tendsto (fun t ↦ a t / y t) atTop (𝓝 c₀)) :
    Tendsto (fun t ↦ slowScaleB ν_ξ ν_I (a t) / slowScaleB ν_ξ ν_I (y t)) atTop (𝓝 1) := by
  let B₁ : ℝ → ℝ := fun x ↦ slowScaleB ν_ξ ν_I (max 0 x)
  have hB₁_eq : B₁ =ᶠ[atTop] slowScaleB ν_ξ ν_I :=
    (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by dsimp only [B₁]; rw [max_eq_right hx]
  have hB₁_meas : Measurable B₁ := ((continuousOn_slowScaleB hoff himm).comp_continuous
    (continuous_const.max continuous_id) fun x ↦ le_max_left 0 x).measurable
  have hunif := (hB_sv.congr hB₁_eq.symm).tendstoUniformlyOn_div
    hB₁_meas (half_pos hc₀) (b := 2 * c₀)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨X, hX⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif ε hε)
  obtain ⟨T, hT⟩ := eventually_atTop.mp <| (hy_top.eventually (eventually_ge_atTop (max X 0))).and
    (hdiv.eventually (Icc_mem_nhds (half_lt_self hc₀) (by linarith : c₀ < 2 * c₀)))
  refine ⟨T, fun t ht ↦ ?_⟩; obtain ⟨hyt_ge, hr_mem⟩ := hT t ht
  have hyt_nonneg := (le_max_right X 0).trans hyt_ge
  have hyt_pos : 0 < y t := (lt_or_eq_of_le hyt_nonneg).resolve_right fun hy0 ↦ by
    rw [← hy0, div_zero] at hr_mem; linarith [hr_mem.1, half_pos hc₀]
  have hat_nonneg : 0 ≤ a t := ((div_nonneg_iff.mp ((half_pos hc₀).le.trans hr_mem.1)).resolve_right
    fun h ↦ not_lt.mpr h.2 hyt_pos).1
  have hstep := hX (y t) ((le_max_left _ _).trans hyt_ge) (a t / y t) hr_mem
  rw [div_mul_cancel₀ _ hyt_pos.ne', dist_comm] at hstep; dsimp only [B₁] at hstep
  rwa [max_eq_right hat_nonneg, max_eq_right hyt_nonneg] at hstep

private lemma tendsto_integral_survivalTailQ_regime_iv {μ : ℝ} (hμ : 0 < μ)
    {ν_ξ ν_I : Measure ℕ} {γ α : ℝ} {L l : ℝ → ℝ}
    (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L) (himm : IsInfiniteMeanImmigrant ν_I α l)
    (htq0 : Tendsto (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t) atTop (𝓝 0))
    (hQinf : Tendsto (cumSurvivalTailQ μ ν_ξ ν_I) atTop atTop)
    {σ lam T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hlam : 0 < lam) (hT : 0 ≤ T) :
    Tendsto (fun t ↦ ∫ u in (0 : ℝ)..(t - T), survivalTailQ μ ν_ξ ν_I u (Real.exp (-lam /
        invScaleW ν_ξ (invSlowScaleB ν_ξ ν_I (σ * slowScaleB ν_ξ ν_I t)))))
      atTop (𝓝 (-(1 / μ) * Real.log σ)) := by
  let B := slowScaleB ν_ξ ν_I; let y : ℝ → ℝ := fun t ↦ invSlowScaleB ν_ξ ν_I (σ * B t)
  let w : ℝ → ℝ := fun t ↦ invScaleW ν_ξ (y t); let s : ℝ → ℝ := fun t ↦ Real.exp (-lam / w t)
  let a : ℝ → ℝ := fun t ↦ scaleV ν_ξ (1 / (1 - s t))
  have hB_sv := isSlowlyVarying_slowScaleB hμ hoff himm htq0
  have hσB_top := (tendsto_slowScaleB_atTop hμ hoff himm hQinf).const_mul_atTop hσ0
  have hy_top : Tendsto y atTop atTop :=
    (tendsto_invSlowScaleB_atTop hμ hoff himm hQinf).comp hσB_top
  have hw_top : Tendsto w atTop atTop := (tendsto_invScaleW_atTop hoff).comp hy_top
  have ha_div_y : Tendsto (fun t ↦ a t / y t) atTop (𝓝 (lam ^ (-γ))) :=
    (tendsto_scaleV_inv_one_sub_exp_div_atTop hoff hw_top hlam).congr fun t ↦ by
      dsimp only [a, s, w]; rw [scaleV_invScaleW hoff (nonneg_invSlowScaleB ν_ξ ν_I _)]
  have hBa_div_Bt : Tendsto (fun t ↦ B (a t) / B t) atTop (𝓝 σ) := by
    have h1 := (tendsto_slowScaleB_comp_div_of_tendsto_div hoff himm hB_sv hy_top
      (Real.rpow_pos_of_pos hlam _) ha_div_y).const_mul σ; rw [mul_one] at h1
    refine h1.congr' ((hσB_top.eventually (eventually_ge_atTop (1 : ℝ))).mono fun t hσB ↦ ?_)
    have hBy : B (y t) = σ * B t := slowScaleB_invSlowScaleB hμ hoff himm hQinf hσB
    dsimp only [B] at hBy ⊢; rw [hBy]; field_simp [(slowScaleB_pos ν_ξ ν_I t).ne']
  let c₁ := lam ^ (-γ); have hc₁ := Real.rpow_pos_of_pos hlam (-γ)
  have ha0 : ∀ {t : ℝ}, 1 < w t → 0 ≤ a t := fun {t} hw1 ↦ scaleV_nonneg hoff
    ((one_le_div (sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
      (neg_lt_zero.mpr hlam) (zero_lt_one.trans hw1))))).mpr
      (by linarith [Real.exp_pos (-lam / w t)]))
  have hB_shift : Tendsto (fun t ↦ B (μ * (t - T) + a t) / B t) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hB_sv.tendsto_div (half_pos hμ))
      (hB_sv.tendsto_div (add_pos hμ (mul_pos two_pos hc₁))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (max 0 (2 * T)),
        hw_top.eventually (eventually_gt_atTop (1 : ℝ))] with t ht hw1
      have ht0 := (le_max_left 0 (2 * T)).trans ht; have ht2T := (le_max_right 0 (2 * T)).trans ht
      have hlo : (μ / 2) * t ≤ μ * (t - T) + a t := by have := ha0 hw1; nlinarith
      exact div_le_div_of_nonneg_right ((strictMonoOn_slowScaleB hoff himm).monotoneOn
        (mul_nonneg (half_pos hμ).le ht0) ((mul_nonneg (half_pos hμ).le ht0).trans hlo) hlo)
        (slowScaleB_pos ν_ξ ν_I t).le
    · filter_upwards [eventually_ge_atTop (max 0 T), hσB_top.eventually (eventually_gt_atTop 1),
        hw_top.eventually (eventually_gt_atTop 1),
        ha_div_y.eventually (eventually_le_nhds (by linarith : c₁ < 2 * c₁))] with
        t ht hσB hw1 ha_le
      have ht0 := (le_max_left 0 T).trans ht; have htT := (le_max_right 0 T).trans ht
      have hy_pos : 0 < y t := by
        have h := strictMonoOn_invSlowScaleB hμ hoff himm hQinf le_rfl hσB.le hσB
        rwa [← slowScaleB_zero ν_ξ ν_I, invSlowScaleB_slowScaleB hoff himm le_rfl] at h
      have hyt_lt : y t < t := by
        have h := strictMonoOn_invSlowScaleB hμ hoff himm hQinf hσB.le
          (one_le_slowScaleB hoff himm ht0) (by nlinarith [one_le_slowScaleB hoff himm ht0])
        rwa [invSlowScaleB_slowScaleB hoff himm ht0] at h
      have hhi : μ * (t - T) + a t ≤ (μ + 2 * c₁) * t := by
        have := (div_le_iff₀ hy_pos).mp ha_le; nlinarith
      exact div_le_div_of_nonneg_right ((strictMonoOn_slowScaleB hoff himm).monotoneOn
        (add_nonneg (mul_nonneg hμ.le (sub_nonneg.mpr htT)) (ha0 hw1))
        (mul_nonneg (add_pos hμ (mul_pos two_pos hc₁)).le ht0) hhi)
        (slowScaleB_pos ν_ξ ν_I t).le
  have hlog : Tendsto (fun t ↦ μ⁻¹ * Real.log ((B (μ * (t - T) + a t) / B t) /
      (B (a t) / B t))) atTop (𝓝 (-(1 / μ) * Real.log σ)) := by
    have h := ((Real.continuousAt_log (div_ne_zero one_ne_zero hσ0.ne')).tendsto.comp
      (hB_shift.div hBa_div_Bt hσ0.ne')).const_mul μ⁻¹
    rwa [show μ⁻¹ * Real.log (1 / σ) = -(1 / μ) * Real.log σ by
      rw [one_div, Real.log_inv]; ring] at h
  refine hlog.congr' (by
    filter_upwards [eventually_ge_atTop T, hw_top.eventually (eventually_gt_atTop 1)] with t htT hw1
    have hs_ico : s t ∈ Ico (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr hlam) (zero_lt_one.trans hw1))⟩
    let φ : ℝ → ℝ := fun z ↦ 1 / immigScalePsi ν_I (invScaleW ν_ξ z)
    have hint_eq : ∫ u in (0 : ℝ)..(t - T), survivalTailQ μ ν_ξ ν_I u (s t) =
        ∫ u in (0 : ℝ)..(t - T), φ (μ * u + a t) := intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le (sub_nonneg.mpr htT)] at hu
      exact survivalTailQ_eq_inv_immigScalePsi hμ hoff himm hu.1 hs_ico
    have hint_sub : ∫ u in (0 : ℝ)..(t - T), φ (μ * u + a t) =
        μ⁻¹ * ∫ z in (a t)..(μ * (t - T) + a t), φ z := by
      simpa only [mul_zero, zero_add, smul_eq_mul] using
        intervalIntegral.integral_comp_mul_add φ hμ.ne' (a t) (a := 0) (b := t - T)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_immigScalePsi_invScaleW hoff himm le_rfl (ha0 hw1))
      (intervalIntegrable_inv_immigScalePsi_invScaleW hoff himm (ha0 hw1)
        (add_nonneg (mul_nonneg hμ.le (sub_nonneg.mpr htT)) (ha0 hw1)))
    have hint_log : ∫ z in (a t)..(μ * (t - T) + a t), φ z =
        Real.log (B (μ * (t - T) + a t) / B (a t)) := by
      rw [eq_sub_of_add_eq' hadj]; dsimp only [B, φ]; rw [slowScaleB_def, slowScaleB_def,
        Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    rw [hint_eq, hint_sub, hint_log]; congr 1
    rw [div_div_div_cancel_right₀ (slowScaleB_pos ν_ξ ν_I t).ne'])

/-- Asymptotic limit of $I(t; s(t))$ in Regime (iv): $I(t; s(t)) \to -(\rho / \mu) \log \sigma$. -/
theorem tendsto_mbpnpiExponentI_regime_iv {μ : ℝ} (hμ : 0 < μ) {ν_ξ ν_I : Measure ℕ}
    {γ α ρ : ℝ} {L l r : ℝ → ℝ} (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
    (htq0 : Tendsto (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t) atTop (𝓝 0))
    (hQinf : Tendsto (cumSurvivalTailQ μ ν_ξ ν_I) atTop atTop)
    {σ lam : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hlam : 0 < lam) :
    Tendsto (fun t ↦ mbpnpiExponentI μ ν_ξ ν_I r t
        (Real.exp (-lam / invScaleW ν_ξ (invSlowScaleB ν_ξ ν_I (σ * slowScaleB ν_ξ ν_I t)))))
      atTop (𝓝 (-(ρ / μ) * Real.log σ)) := by
  have : IsProbabilityMeasure ν_I := himm.1
  let s : ℝ → ℝ := fun t ↦
    Real.exp (-lam / invScaleW ν_ξ (invSlowScaleB ν_ξ ν_I (σ * slowScaleB ν_ξ ν_I t)))
  have hs_mem : ∀ t : ℝ, s t ∈ Icc (0 : ℝ) 1 := fun t ↦ ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le)
      (zero_le_one.trans (one_le_invScaleW hoff (nonneg_invSlowScaleB ν_ξ ν_I _))))⟩
  let L₀ := -(1 / μ) * Real.log σ
  have hL₀_pos : 0 < L₀ := mul_pos_of_neg_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hμ))
    (Real.log_neg hσ0 hσ1)
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := min (1 / 2) ((ε / 3) / (ρ * L₀))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos (div_pos hε three_pos)
    (mul_pos hrate.1 hL₀_pos))
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hrate.2.2.2 (ρ * η) (mul_pos hrate.1 hη_pos)
  let T := max (0 : ℝ) T₀; have hT0 := le_max_left (0 : ℝ) T₀
  have hρ1η_pos : 0 < ρ * (1 + η) := mul_pos hrate.1 (by linarith)
  have hρ1η_sub_pos : 0 < ρ * (1 - η) :=
    mul_pos hrate.1 (by linarith [min_le_left (1 / 2) ((ε / 3) / (ρ * L₀))])
  obtain ⟨t₁, ht₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_integral_survivalTailQ_regime_iv hμ hoff himm htq0 hQinf hσ0 hσ1 hlam hT0)
    ((ε / 3) / (ρ * (1 + η))) (div_pos (div_pos hε three_pos) hρ1η_pos)
  let C_r := ∫ v in (0 : ℝ)..T, r v
  have hq_lim : Tendsto (fun t ↦ zeroSurvivalTailQ μ ν_ξ ν_I (t - T) * C_r) atTop (𝓝 0) := by
    have h := ((tendsto_zeroSurvivalTailQ_atTop hμ hoff himm).comp
      (tendsto_atTop_add_const_right atTop (-T) tendsto_id)).mul_const C_r; rwa [zero_mul] at h
  obtain ⟨t₂, ht₂⟩ := Metric.tendsto_atTop.mp hq_lim (ε / 3) (div_pos hε three_pos)
  refine ⟨max T (max t₁ t₂), fun t ht ↦ ?_⟩; have htT := (le_max_left T (max t₁ t₂)).trans ht
  have hr_sub_int : IntervalIntegrable (fun u ↦ r (t - u)) volume 0 t := by
    have hr_int : IntervalIntegrable r volume 0 t :=
      ⟨((hrate.2.1.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc).mono_set
        Ioc_subset_Icc_self, by simp [Ioc_eq_empty_of_le (hT0.trans htT)]⟩
    simpa only [sub_self, sub_zero] using (hr_int.comp_sub_left t).symm
  have hint_full : IntervalIntegrable
      (fun u ↦ r (t - u) * survivalTailQ μ ν_ξ ν_I u (s t)) volume 0 t := by
    have hcont := (continuousOn_survivalTailQ_left (ν_I := ν_I) hμ hoff
      (hs_mem t).1 (hs_mem t).2).mono fun _ (h : _ ∈ Icc 0 t) ↦ h.1
    have hb := hr_sub_int.1.bdd_mul (c := 1)
      ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (survivalTailQ_nonneg hμ hoff hu.1.le (hs_mem t).1 (hs_mem t).2)]
        exact survivalTailQ_le_one hμ hoff hu.1.le (hs_mem t).1 (hs_mem t).2)
    exact IntervalIntegrable.congr_ae ⟨hb, by simp [Ioc_eq_empty_of_le (hT0.trans htT)]⟩
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have htT_mem : t - T ∈ uIcc 0 t := by
    rw [Set.uIcc_of_le (hT0.trans htT)]; exact ⟨sub_nonneg.mpr htT, sub_le_self t hT0⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hint_full.mono_set (Set.uIcc_subset_uIcc_left htT_mem))
    (hint_full.mono_set (Set.uIcc_subset_uIcc_right htT_mem))
  let J_t := ∫ u in (0 : ℝ)..(t - T), survivalTailQ μ ν_ξ ν_I u (s t)
  have hJ_int : IntervalIntegrable (fun u ↦ survivalTailQ μ ν_ξ ν_I u (s t)) volume 0 (t - T) :=
    ((continuousOn_survivalTailQ_left (ν_I := ν_I) hμ hoff (hs_mem t).1 (hs_mem t).2).mono
      fun _ (h : _ ∈ Icc 0 (t - T)) ↦ h.1).intervalIntegrable_of_Icc (sub_nonneg.mpr htT)
  have hr_bnd : ∀ u ∈ Icc 0 (t - T), ρ * (1 - η) ≤ r (t - u) ∧ r (t - u) ≤ ρ * (1 + η) :=
    fun u hu ↦ by
      have hd := hT₀ (t - u) ((le_max_right _ _).trans (by linarith [hu.2]))
      rw [Real.dist_eq, abs_lt] at hd; exact ⟨by linarith, by linarith⟩
  have hI1_lo : ρ * (1 - η) * J_t ≤
      ∫ u in (0 : ℝ)..(t - T), r (t - u) * survivalTailQ μ ν_ξ ν_I u (s t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (sub_nonneg.mpr htT) (hJ_int.const_mul _)
      (hint_full.mono_set (Set.uIcc_subset_uIcc_left htT_mem)) fun u hu ↦
        mul_le_mul_of_nonneg_right (hr_bnd u hu).1
          (survivalTailQ_nonneg hμ hoff hu.1 (hs_mem t).1 (hs_mem t).2)
  have hI1_hi : (∫ u in (0 : ℝ)..(t - T), r (t - u) * survivalTailQ μ ν_ξ ν_I u (s t)) ≤
      ρ * (1 + η) * J_t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (sub_nonneg.mpr htT)
      (hint_full.mono_set (Set.uIcc_subset_uIcc_left htT_mem)) (hJ_int.const_mul _) fun u hu ↦
        mul_le_mul_of_nonneg_right (hr_bnd u hu).2
          (survivalTailQ_nonneg hμ hoff hu.1 (hs_mem t).1 (hs_mem t).2)
  have hI2_nonneg : 0 ≤ ∫ u in (t - T)..t, r (t - u) * survivalTailQ μ ν_ξ ν_I u (s t) :=
    intervalIntegral.integral_nonneg (sub_le_self t hT0) fun u hu ↦
      mul_nonneg (hrate.2.2.1 (t - u) (sub_nonneg.mpr hu.2))
        (survivalTailQ_nonneg hμ hoff ((sub_nonneg.mpr htT).trans hu.1) (hs_mem t).1 (hs_mem t).2)
  have hI2_le : (∫ u in (t - T)..t, r (t - u) * survivalTailQ μ ν_ξ ν_I u (s t)) ≤
      zeroSurvivalTailQ μ ν_ξ ν_I (t - T) * C_r := by
    have h1 := intervalIntegral.integral_mono_on (sub_le_self t hT0)
      (hint_full.mono_set (Set.uIcc_subset_uIcc_right htT_mem))
      ((hr_sub_int.mono_set (Set.uIcc_subset_uIcc_right htT_mem)).const_mul
        (zeroSurvivalTailQ μ ν_ξ ν_I (t - T))) fun u hu ↦ by
        have hu0 := (sub_nonneg.mpr htT).trans hu.1
        have hq := (survivalTailQ_le_zeroSurvivalTailQ hμ hoff hu0 (hs_mem t).1 (hs_mem t).2).trans
          (antitoneOn_survivalTailQ_left (ν_I := ν_I) hμ hoff le_rfl zero_le_one
            (sub_nonneg.mpr htT) hu0 hu.1)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hq (hrate.2.2.1 (t - u) (sub_nonneg.mpr hu.2))
    rw [intervalIntegral.integral_const_mul, show ∫ u in (t - T)..t, r (t - u) = C_r by
      simpa only [sub_sub_cancel, sub_self] using
        intervalIntegral.integral_comp_sub_left r t (a := t - T) (b := t)] at h1; exact h1
  have hJ_dist := ht₁ t ((le_max_left _ _).trans ((le_max_right _ _).trans ht))
  have hq_dist := ht₂ t ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
  rw [Real.dist_eq, abs_lt] at hJ_dist; rw [Real.dist_eq, sub_zero, abs_lt] at hq_dist
  have hρηL : ρ * η * L₀ ≤ ε / 3 := by
    have h1 : η * (ρ * L₀) ≤ ((ε / 3) / (ρ * L₀)) * (ρ * L₀) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_pos hrate.1 hL₀_pos).le
    rw [div_mul_cancel₀ _ (mul_pos hrate.1 hL₀_pos).ne'] at h1; linarith
  have hterm1 : ρ * (1 + η) * (J_t - L₀) < ε / 3 := (lt_div_iff₀' hρ1η_pos).mp hJ_dist.2
  have hterm2 : -(ε / 3) < ρ * (1 - η) * (J_t - L₀) := by
    refine (div_lt_iff₀' hρ1η_sub_pos).mp (lt_of_le_of_lt ?_ hJ_dist.1)
    rw [neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (div_pos hε three_pos).le hρ1η_sub_pos (by nlinarith [hrate.1])
  have hI_eq : mbpnpiExponentI μ ν_ξ ν_I r t (s t) =
      ∫ u in (0 : ℝ)..t, r (t - u) * survivalTailQ μ ν_ξ ν_I u (s t) := rfl
  rw [Real.dist_eq, hI_eq, ← hadj, show -(ρ / μ) * Real.log σ = ρ * L₀ by dsimp only [L₀]; ring,
    abs_lt]
  exact ⟨by nlinarith [hI1_lo, hI2_nonneg, hq_dist.2], by nlinarith [hI1_hi, hI2_le, hq_dist.2]⟩

/-- P.g.f. convergence along $s(t) = \exp(-\lambda / W(\overleftarrow{B}(\sigma B(t))))$:
$\Phi(t; s(t)) \to \sigma^{\rho / \mu}$ as $t \to \infty$ ($\sigma \in (0, 1)$, $\lambda > 0$). -/
theorem tendsto_pgf_regime_iv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ γ α ρ : ℝ} {ν_ξ ν_I : Measure ℕ} {L l r : ℝ → ℝ}
    {Y : ℝ → Ω → ℕ} (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
    (htq0 : Tendsto (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t) atTop (𝓝 0))
    (hQinf : Tendsto (cumSurvivalTailQ μ ν_ξ ν_I) atTop atTop)
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) {σ lam : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hlam : 0 < lam) :
    Tendsto (fun t ↦ TauCeti.Probability.pgf (Y t) P
        (Real.exp (-lam / invScaleW ν_ξ (invSlowScaleB ν_ξ ν_I (σ * slowScaleB ν_ξ ν_I t)))))
      atTop (𝓝 (σ ^ (ρ / μ))) := by
  have hexp := ((Real.continuous_exp.tendsto _).comp
    (tendsto_mbpnpiExponentI_regime_iv hμ hoff himm hrate htq0 hQinf hσ0 hσ1 hlam).neg)
  rw [show Real.exp (-(-(ρ / μ) * Real.log σ)) = σ ^ (ρ / μ) by
    rw [Real.rpow_def_of_pos hσ0]; congr 1; ring] at hexp
  refine hexp.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  exact (hY.pgf_eq hμ hoff himm hrate ht ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (zero_le_one.trans
      (one_le_invScaleW hoff (nonneg_invSlowScaleB ν_ξ ν_I _))))⟩).symm

/-! ### 3. Weak Limit Theorem (`\label{thm4.6}`(iv)) -/

private lemma pgf_exp_neg_div_sandwich {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → ℕ} (hN : AEMeasurable N P)
    {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    Real.exp (-lam) * P.real {ω | (N ω : ℝ) ≤ c} ≤
      TauCeti.Probability.pgf N P (Real.exp (-lam / c)) ∧
    TauCeti.Probability.pgf N P (Real.exp (-lam / c)) ≤
      P.real {ω | (N ω : ℝ) ≤ c} + Real.exp (-lam) := by
  let N' := hN.mk N; let E : Set Ω := {ω | (N' ω : ℝ) ≤ c}
  have hE : MeasurableSet E := measurableSet_Iic.preimage
    ((measurable_from_top (f := fun n : ℕ ↦ (n : ℝ))).comp hN.measurable_mk)
  have hE_ae : {ω | (N ω : ℝ) ≤ c} =ᵐ[P] E := hN.ae_eq_mk.mono fun ω hω ↦ by simp [E, N', hω]
  let s := Real.exp (-lam / c); have hs0 : 0 ≤ s := (Real.exp_pos _).le
  have hs1 : s ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le)
  have hint_s : Integrable (fun ω ↦ s ^ (N' ω)) P :=
    TauCeti.Probability.integrable_pow_of_abs_le_one hN.measurable_mk.aemeasurable
      (abs_le.mpr ⟨by linarith, hs1⟩)
  have hpow_exp (ω : Ω) : s ^ (N' ω) = Real.exp (-lam * ((N' ω : ℝ) / c)) := by
    dsimp only [s]; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [measureReal_congr hE_ae, TauCeti.Probability.pgf_congr_ae hN.ae_eq_mk,
    TauCeti.Probability.pgf_def]
  refine ⟨?_, ?_⟩
  · rw [show Real.exp (-lam) * P.real E = ∫ ω, E.indicator (fun _ ↦ Real.exp (-lam)) ω ∂P by
      rw [integral_indicator_const _ hE, smul_eq_mul, mul_comm]]
    refine integral_mono ((integrable_const _).indicator hE) hint_s fun ω ↦ ?_
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, hpow_exp]
      exact Real.exp_le_exp.mpr (by nlinarith [(div_le_one hc).mpr hω])
    · rw [Set.indicator_of_notMem hω]; exact pow_nonneg hs0 _
  · rw [show P.real E + Real.exp (-lam) =
        ∫ ω, (E.indicator (fun _ ↦ (1 : ℝ)) ω + Real.exp (-lam)) ∂P by
      rw [integral_add ((integrable_const _).indicator hE) (integrable_const _),
        integral_indicator_const _ hE, integral_const, probReal_univ, smul_eq_mul,
        smul_eq_mul, mul_one, one_mul]]
    refine integral_mono hint_s (((integrable_const _).indicator hE).add (integrable_const _))
      fun ω ↦ ?_
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]; linarith [pow_le_one₀ hs0 hs1 (n := N' ω), Real.exp_pos (-lam)]
    · rw [Set.indicator_of_notMem hω, zero_add, hpow_exp]
      exact Real.exp_le_exp.mpr (by nlinarith [(one_le_div hc).mpr (le_of_not_ge hω)])

/-- Limit distribution in the fourth regime (`\label{thm4.6}`(iv)): when $t q(t) \to 0$ and
$Q(t) \to \infty$, $\lim_{t \to \infty} \mathbf{P}(A(Y(t)) / A(W(t)) \le x) = x^{\rho / \mu}$
for every $x \in (0, 1)$. -/
theorem tendsto_prob_div_logNormA_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ γ α ρ : ℝ} {ν_ξ ν_I : Measure ℕ} {L l r : ℝ → ℝ}
    {Y : ℝ → Ω → ℕ} (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
    (htq0 : Tendsto (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t) atTop (𝓝 0))
    (hQinf : Tendsto (cumSurvivalTailQ μ ν_ξ ν_I) atTop atTop)
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun t ↦ P.real
        {ω | logNormA ν_ξ ν_I (Y t ω : ℝ) / logNormA ν_ξ ν_I (invScaleW ν_ξ t) ≤ x})
      atTop (𝓝 (x ^ (ρ / μ))) := by
  let p : ℝ → ℝ := fun t ↦
    P.real {ω | logNormA ν_ξ ν_I (Y t ω : ℝ) / logNormA ν_ξ ν_I (invScaleW ν_ξ t) ≤ x}
  let L_x := x ^ (ρ / μ); have hLx_pos : 0 < L_x := Real.rpow_pos_of_pos hx.1 _
  rw [Metric.tendsto_atTop]; intro ε hε
  let lam₁ := Real.log (1 + ε / (2 * L_x))
  have hlam₁_pos : 0 < lam₁ := Real.log_pos (by linarith [div_pos hε (mul_pos two_pos hLx_pos)])
  have hexp₁ : Real.exp lam₁ = 1 + ε / (2 * L_x) :=
    Real.exp_log (by linarith [div_pos hε (mul_pos two_pos hLx_pos)])
  let lam₂ := max 1 (-Real.log (ε / 2) + 1)
  have hlam₂_pos : 0 < lam₂ := zero_lt_one.trans_le (le_max_left _ _)
  have hexp_lam₂ : Real.exp (-lam₂) < ε / 2 :=
    (Real.exp_lt_exp.mpr (by linarith [le_max_right (1 : ℝ) (-Real.log (ε / 2) + 1)])).trans_eq
      (Real.exp_log (half_pos hε))
  obtain ⟨t₁, ht₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_pgf_regime_iv hμ hoff himm hrate htq0 hQinf hY hx.1 hx.2 hlam₁_pos)
    (ε / (2 * Real.exp lam₁)) (div_pos hε (mul_pos two_pos (Real.exp_pos lam₁)))
  obtain ⟨t₂, ht₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_pgf_regime_iv hμ hoff himm hrate htq0 hQinf hY hx.1 hx.2 hlam₂_pos) (ε / 2)
    (half_pos hε)
  obtain ⟨t₃, ht₃⟩ := eventually_atTop.mp (((tendsto_slowScaleB_atTop hμ hoff himm hQinf
    ).const_mul_atTop hx.1).eventually (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max 0 (max t₃ (max t₁ t₂)), fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have hxB1 := ht₃ t ((le_max_left _ _).trans ((le_max_right _ _).trans ht))
  let c_t := invScaleW ν_ξ (invSlowScaleB ν_ξ ν_I (x * slowScaleB ν_ξ ν_I t))
  have hc_pos : 0 < c_t := zero_lt_one.trans_le (one_le_invScaleW hoff (nonneg_invSlowScaleB _ _ _))
  have hp_eq : p t = P.real {ω | (Y t ω : ℝ) ≤ c_t} := by
    dsimp only [p, c_t]; congr 1; ext ω; exact le_logNormA_div_iff hμ hoff himm hQinf ht0 hxB1 _
  have hsand₁ := pgf_exp_neg_div_sandwich (P := P) (hY.measurable ht0).aemeasurable hc_pos
    hlam₁_pos
  have hsand₂ := pgf_exp_neg_div_sandwich (P := P) (hY.measurable ht0).aemeasurable hc_pos
    hlam₂_pos
  have hd₁ :=
    ht₁ t ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht)))
  have hd₂ :=
    ht₂ t ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht)))
  rw [Real.dist_eq, abs_lt] at hd₁ hd₂
  have hp_hi : p t < L_x + ε := by
    have h1 := mul_le_mul_of_nonneg_left hsand₁.1 (Real.exp_pos lam₁).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, ← hp_eq] at h1
    have h2 := mul_lt_mul_of_pos_left (by linarith [hd₁.2] :
      TauCeti.Probability.pgf (Y t) P (Real.exp (-lam₁ / c_t)) < L_x + ε / (2 * Real.exp lam₁))
      (Real.exp_pos lam₁)
    have h3 : Real.exp lam₁ * (L_x + ε / (2 * Real.exp lam₁)) = L_x + ε := by
      rw [mul_add, show Real.exp lam₁ * (ε / (2 * Real.exp lam₁)) = ε / 2 by
        field_simp [(Real.exp_pos lam₁).ne'], hexp₁]; field_simp [hLx_pos.ne']; ring
    linarith [h1.trans_lt h2]
  have hp_lo : L_x - ε < p t := by rw [hp_eq]; linarith [hsand₂.2, hd₂.1, hexp_lam₂]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Rescaled uniform limit law in the fourth regime (`\label{thm4.6}`(iv)): for every
$x \in (0, 1)$, $\lim_{t \to \infty} \mathbf{P}((A(Y(t)) / A(W(t)))^{\rho / \mu} \le x) = x$. -/
theorem tendsto_prob_div_logNormA_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ γ α ρ : ℝ} {ν_ξ ν_I : Measure ℕ} {L l r : ℝ → ℝ}
    {Y : ℝ → Ω → ℕ} (hμ : 0 < μ) (hoff : IsCriticalInfiniteVarOffspring ν_ξ γ L)
    (himm : IsInfiniteMeanImmigrant ν_I α l) (hrate : IsAsymptoticPoissonRate r ρ)
    (htq0 : Tendsto (fun t ↦ t * zeroSurvivalTailQ μ ν_ξ ν_I t) atTop (𝓝 0))
    (hQinf : Tendsto (cumSurvivalTailQ μ ν_ξ ν_I) atTop atTop)
    (hY : MBPNPIProcess P μ ν_ξ ν_I r Y) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun t ↦ P.real {ω |
        (logNormA ν_ξ ν_I (Y t ω : ℝ) / logNormA ν_ξ ν_I (invScaleW ν_ξ t)) ^ (ρ / μ) ≤ x})
      atTop (𝓝 x) := by
  have hρμ : 0 < ρ / μ := div_pos hrate.1 hμ; have hμρ : 0 < μ / ρ := div_pos hμ hrate.1
  have hmul₁ : μ / ρ * (ρ / μ) = 1 := by field_simp [hμ.ne', hrate.1.ne']
  have hmul₂ : ρ / μ * (μ / ρ) = 1 := by field_simp [hμ.ne', hrate.1.ne']
  have hx₀ : (x ^ (μ / ρ)) ^ (ρ / μ) = x := by rw [← Real.rpow_mul hx.1.le, hmul₁, Real.rpow_one]
  have hlim := tendsto_prob_div_logNormA_le hμ hoff himm hrate htq0 hQinf hY
    ⟨Real.rpow_pos_of_pos hx.1 _, Real.rpow_lt_one hx.1.le hx.2 hμρ⟩
  rw [hx₀] at hlim; refine hlim.congr fun t ↦ ?_; congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  have ha0 : 0 ≤ logNormA ν_ξ ν_I (Y t ω : ℝ) / logNormA ν_ξ ν_I (invScaleW ν_ξ t) :=
    div_nonneg (slowScaleB_pos _ _ _).le (slowScaleB_pos _ _ _).le
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := Real.rpow_le_rpow ha0 h hρμ.le
    rwa [← Real.rpow_mul hx.1.le, hmul₁, Real.rpow_one] at h1
  · have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ha0 _) h hμρ.le
    rwa [← Real.rpow_mul ha0, hmul₂, Real.rpow_one] at h1

end Papers.arxiv_2501_02277
