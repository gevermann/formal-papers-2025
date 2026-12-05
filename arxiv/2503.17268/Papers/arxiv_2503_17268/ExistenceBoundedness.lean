/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bisna Mary Eldo, Sarbendu Rakshit, Naoki
   Masuda, "Dimensional reduction of dynamical systems on graphons", arXiv:2503.17268,
   https://arxiv.org/abs/2503.17268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2503_17268.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Existence, Uniqueness, and Boundedness of Solutions on Graphons

This module establishes global existence, uniqueness, $C^1(\mathbb{R}; L^q(I))$ regularity,
continuous dependence on initial conditions, Picard contraction arguments, and global Grönwall
boundedness estimates for globally Lipschitz graphon dynamical systems in `arXiv:2503.17268v2`
(extended to bounded invariant domains matching v2 Assumptions 1–2, Theorem 1, and Remark 1
`\label{corol_1}` in `InvariantDomain.lean`).

## Main declarations

- **Canonical solution map**: `graphonSolution`, `graphonSolution_def`, `graphonSolution_zero`,
  `isGraphonSolution_graphonSolution`, `eq_graphonSolution`, `contDiff_graphonSolution`,
  `dist_graphonSolution_le`, `continuous_graphonSolution`.
- **Section 3.1 estimates & Picard operator**: `norm_le_max_exponent`,
  `eLpNorm_coupling_integral_le`, `eLpNorm_weightedDegree_mul_le`, `eq_4f_counterexample`,
  `picardOp`, `picardOp_zero`, `lipschitzWith_picardOp`, `contractingWith_picardOp`,
  `fixedPoint_picardOp_eq_graphonSolution`.
- **Existence, uniqueness, and $L^\infty$ bounds**: `theorem_1_exists_unique_lq`,
  `theorem_1_exists_unique_conj`, `theorem_2_exists_unique_C1`, `theorem_2_picard_contraction`,
  `theorem_2_global_gronwall_bound`, `theorem_2_small_time_bound`.

## Source correspondence

- `arXiv_v2.tex` (`arXiv:2503.17268v2`):
  - Section 3.1 (`\label{theorem_1}`, `\eqref{eq_38}`, `\eqref{eq_b}`, `\eqref{eq_4e}`,
    `\eqref{eq:Kz-eval}`); see `InvariantDomain.lean` for the v2 bounded-domain version of
    Theorem 1 and Remark 1.

## Formalization notes

- `\eqref{eq_4f}` (`arXiv_v2.tex:216–218`) fails as stated for graphons with $\|W\|_{L^2(I^2)} < 1$
  (`eq_4f_counterexample`) and is replaced by the sharp bound `eLpNorm_weightedDegree_mul_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2503_17268

/-! ### 1. Canonical Global Solution Map -/

section CanonicalSolution

variable (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
  (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
  (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- Canonical global solution trajectory `ℝ → L^q(I)` of the graphon ODE IVP with initial
condition `g`. -/
def graphonSolution (g : Lp ℝ q (volume : Measure I)) : ℝ → Lp ℝ q (volume : Measure I) :=
  ODE.globalSolution (graphonRHSLp f G hf hG W q)
    (lipschitzWith_graphonRHSLp f G hf hG W q) g

theorem graphonSolution_def (g : Lp ℝ q (volume : Measure I)) :
    graphonSolution f G hf hG W q g =
      ODE.globalSolution (graphonRHSLp f G hf hG W q)
        (lipschitzWith_graphonRHSLp f G hf hG W q) g := by
  rw [graphonSolution]

@[simp]
theorem graphonSolution_zero (g : Lp ℝ q (volume : Measure I)) :
    graphonSolution f G hf hG W q g 0 = g := by
  rw [graphonSolution_def]
  exact ODE.globalSolution_zero _ _ g

/-- Integral equation satisfied by `graphonSolution`. -/
theorem graphonSolution_eq_integral (g : Lp ℝ q (volume : Measure I)) (t : ℝ) :
    graphonSolution f G hf hG W q g t =
      g + ∫ s in (0 : ℝ)..t,
        graphonRHSLp f G hf hG W q (graphonSolution f G hf hG W q g s) := by
  rw [graphonSolution_def]
  exact ODE.globalSolution_eq_integral _ _ g t

/-- `graphonSolution` is differentiable everywhere with derivative equal to `graphonRHSLp`. -/
theorem hasDerivAt_graphonSolution (g : Lp ℝ q (volume : Measure I)) (t : ℝ) :
    HasDerivAt (graphonSolution f G hf hG W q g)
      (graphonRHSLp f G hf hG W q (graphonSolution f G hf hG W q g t)) t := by
  rw [graphonSolution_def]
  exact ODE.hasDerivAt_globalSolution _ _ g t

/-- `graphonSolution` is continuous in time. -/
theorem continuous_graphonSolution_apply (g : Lp ℝ q (volume : Measure I)) :
    Continuous (graphonSolution f G hf hG W q g) := by
  rw [graphonSolution_def]
  exact ODE.continuous_globalSolution_apply _ _ g

/-- `graphonSolution` solves the graphon ODE IVP in the sense of `IsGraphonSolution`. -/
theorem isGraphonSolution_graphonSolution (g : Lp ℝ q (volume : Measure I)) :
    IsGraphonSolution f G hf hG W q g (graphonSolution f G hf hG W q g) := by
  rw [isGraphonSolution_iff]
  exact ⟨graphonSolution_zero f G hf hG W q g,
    hasDerivAt_graphonSolution f G hf hG W q g⟩

/-- Uniqueness of global solutions to the graphon ODE IVP. -/
theorem eq_graphonSolution {g : Lp ℝ q (volume : Measure I)}
    {x : ℝ → Lp ℝ q (volume : Measure I)}
    (hx : IsGraphonSolution f G hf hG W q g x) :
    x = graphonSolution f G hf hG W q g := by
  rw [isGraphonSolution_iff] at hx
  rw [graphonSolution_def, ← hx.1]
  exact ODE.eq_globalSolution _ _ hx.2

/-- Every solution of the graphon ODE IVP belongs to $C^1(\mathbb{R}; L^q(I))$. -/
theorem contDiff_graphonSolution (g : Lp ℝ q (volume : Measure I)) :
    ContDiff ℝ 1 (graphonSolution f G hf hG W q g) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_graphonSolution f G hf hG W q g t).differentiableAt, ?_⟩
  have hderiv : deriv (graphonSolution f G hf hG W q g) =
      fun t ↦ graphonRHSLp f G hf hG W q (graphonSolution f G hf hG W q g t) := by
    funext t
    exact (hasDerivAt_graphonSolution f G hf hG W q g t).deriv
  rw [hderiv]
  exact (lipschitzWith_graphonRHSLp f G hf hG W q).continuous.comp
    (continuous_graphonSolution_apply f G hf hG W q g)

/-- Grönwall continuous dependence bound on the initial condition for `graphonSolution`. -/
theorem dist_graphonSolution_le (g₁ g₂ : Lp ℝ q (volume : Measure I)) (t : ℝ) :
    dist (graphonSolution f G hf hG W q g₁ t) (graphonSolution f G hf hG W q g₂ t) ≤
      dist g₁ g₂ * Real.exp ((Lf + 2 * LG) * |t|) := by
  rw [graphonSolution_def, graphonSolution_def]
  exact ODE.dist_globalSolution_le _ _ g₁ g₂ t

/-- Joint continuity of `graphonSolution` in time and initial condition. -/
theorem continuous_graphonSolution :
    Continuous fun p : ℝ × Lp ℝ q (volume : Measure I) ↦
      graphonSolution f G hf hG W q p.2 p.1 := by
  simpa only [graphonSolution_def] using
    ODE.continuous_globalSolution (graphonRHSLp f G hf hG W q)
      (lipschitzWith_graphonRHSLp f G hf hG W q)

/-- Continuity of the solution map `g ↦ graphonSolution ... g` into $C(\mathbb{R}; L^q(I))$ with
the compact-open topology. -/
theorem continuous_graphonSolution_continuousMap :
    Continuous fun g : Lp ℝ q (volume : Measure I) ↦
      (⟨graphonSolution f G hf hG W q g,
        continuous_graphonSolution_apply f G hf hG W q g⟩ :
          C(ℝ, Lp ℝ q (volume : Measure I))) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous ((fun p : ℝ × Lp ℝ q (volume : Measure I) ↦
      graphonSolution f G hf hG W q p.2 p.1) ∘
        (fun p : Lp ℝ q (volume : Measure I) × ℝ ↦ (p.2, p.1)))
  exact (continuous_graphonSolution f G hf hG W q).comp
    (continuous_snd.prodMk continuous_fst)

end CanonicalSolution

/-! ### 2. $L^p$ Norm Estimates, Counterexample, and Picard Operator -/

section LpEstimates

/-- Exponent monotonicity on the probability spaces $I$ and $I^2$: $L^q(I)$ and $L^p(I^2)$
seminorms are bounded by the corresponding $L^{p \sqcup q}$ seminorms. -/
theorem norm_le_max_exponent (W : Graphon I (volume : Measure I)) (p q : ℝ≥0∞) (u : I → ℝ) :
    eLpNorm u q (volume : Measure I) ≤ eLpNorm u (p ⊔ q) (volume : Measure I) ∧
      eLpNorm (fun z : I × I ↦ W z.1 z.2) p ((volume : Measure I).prod volume) ≤
        eLpNorm (fun z : I × I ↦ W z.1 z.2) (p ⊔ q) ((volume : Measure I).prod volume) :=
  ⟨eLpNorm_le_eLpNorm_of_exponent_le le_sup_right,
   eLpNorm_le_eLpNorm_of_exponent_le le_sup_left⟩

/-- Every graphon on $(I, \mathrm{volume})$ belongs to $L^r(I^2)$ for every exponent
$r \in [0, \infty]$. -/
theorem memLp_graphon (W : Graphon I (volume : Measure I)) (r : ℝ≥0∞) :
    MemLp (Function.uncurry ⇑W) r ((volume : Measure I).prod volume) :=
  MemLp.of_bound W.measurable.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (W.nonneg z.1 z.2)]
    exact W.le_one z.1 z.2)

/-- For $p > 1$, the conjugate exponent $q = p / (p - 1)$ satisfies `1 ≤ ENNReal.ofReal q`. -/
theorem fact_one_le_conjExponent {p : ℝ} (hp : 1 < p) :
    Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- Hölder and iterated-norm estimate for the coupling kernel on $L^q(I)$ when $p \ge 2$ and
$q = p / (p - 1)$. -/
theorem eLpNorm_coupling_integral_le (W : Graphon I (volume : Measure I)) {p : ℝ} (hp : 2 ≤ p)
    (v : Lp ℝ (ENNReal.ofReal (p / (p - 1))) (volume : Measure I)) :
    eLpNorm (fun y : I ↦ ∫ y' : I, W y y' * |v y'|)
        (ENNReal.ofReal (p / (p - 1))) (volume : Measure I) ≤
      eLpNorm (fun z : I × I ↦ W z.1 z.2) (ENNReal.ofReal p)
        ((volume : Measure I).prod volume) * ‖v‖ₑ := by
  let q : ℝ := p / (p - 1)
  have hp1 : 1 < p := by linarith
  have hp_sub : 0 < p - 1 := by linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    dsimp only [q]
    field_simp
    ring
  have hq_pos : 0 < q := hpq.symm.pos
  have hqp : q ≤ p := by
    have h2 : q ≤ 2 := by
      dsimp only [q]
      rw [div_le_iff₀ hp_sub]
      linarith
    exact h2.trans hp
  have hq0 : ENNReal.ofReal q ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hq_top : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hmeas_prod :
      AEStronglyMeasurable (fun z : I × I ↦ W z.1 z.2 * |v z.2|)
        ((volume : Measure I).prod volume) :=
    (W.measurable.aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable v).norm.comp_snd)
  have hmeas_int : AEStronglyMeasurable (fun y : I ↦ ∫ y' : I, W y y' * |v y'|) volume :=
    hmeas_prod.integral_prod_right'
  have hv_mem : MemLp (fun y' : I ↦ |v y'|) (ENNReal.ofReal q) volume := by
    simpa only [Real.norm_eq_abs] using (Lp.memLp v).norm
  have hv_norm : (∫ y' : I, |v y'| ^ q) ^ (1 / q) = ‖v‖ := by
    have h1 := (Lp.memLp v).eLpNorm_eq_integral_rpow_norm hq0 hq_top
    rw [ENNReal.toReal_ofReal hq_pos.le] at h1
    have hI : 0 ≤ ∫ y' : I, ‖(v : I → ℝ) y'‖ ^ q :=
      integral_nonneg fun y' ↦ Real.rpow_nonneg (norm_nonneg _) _
    have h2 : (eLpNorm (v : I → ℝ) (ENNReal.ofReal q) volume).toReal =
        (∫ y' : I, |v y'| ^ q) ^ (1 / q) := by
      rw [h1, ENNReal.toReal_ofReal (Real.rpow_nonneg hI _)]
      simp only [Real.norm_eq_abs, one_div]
    rw [← h2, Lp.norm_def]
  have hpt : ∀ y : I,
      ‖∫ y' : I, W y y' * |v y'|‖ₑ ≤
        eLpNorm (fun y' : I ↦ W y y') (ENNReal.ofReal p) volume * ‖v‖ₑ := by
    intro y
    have hW_mem : MemLp (fun y' : I ↦ W y y') (ENNReal.ofReal p) volume :=
      MemLp.of_bound
        (W.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        1 (ae_of_all _ fun y' ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (W.nonneg y y')]
          exact W.le_one y y')
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (ae_of_all _ fun y' ↦ W.nonneg y y') (ae_of_all _ fun y' ↦ abs_nonneg (v y'))
      hW_mem hv_mem
    have hW_norm : (∫ y' : I, W y y' ^ p) ^ (1 / p) =
        (eLpNorm (fun y' : I ↦ W y y') (ENNReal.ofReal p) volume).toReal := by
      have h1 := hW_mem.eLpNorm_eq_integral_rpow_norm hp0 hp_top
      rw [ENNReal.toReal_ofReal (by positivity)] at h1
      have hI : 0 ≤ ∫ y' : I, ‖W y y'‖ ^ p :=
        integral_nonneg fun y' ↦ Real.rpow_nonneg (norm_nonneg _) _
      rw [h1, ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), one_div]
      refine congrArg (· ^ p⁻¹) (integral_congr_ae (ae_of_all _ fun y' ↦ ?_))
      dsimp only
      rw [Real.norm_of_nonneg (W.nonneg y y')]
    rw [hW_norm, hv_norm] at hholder
    have hnonneg : 0 ≤ ∫ y' : I, W y y' * |v y'| :=
      integral_nonneg fun y' ↦ mul_nonneg (W.nonneg y y') (abs_nonneg _)
    rw [Real.eNorm_of_nonneg hnonneg]
    calc ENNReal.ofReal (∫ y' : I, W y y' * |v y'|)
        ≤ ENNReal.ofReal
            ((eLpNorm (fun y' : I ↦ W y y') (ENNReal.ofReal p) volume).toReal * ‖v‖) :=
          ENNReal.ofReal_le_ofReal hholder
      _ = ENNReal.ofReal ((eLpNorm (fun y' : I ↦ W y y') (ENNReal.ofReal p) volume).toReal) *
            ENNReal.ofReal ‖v‖ :=
          ENNReal.ofReal_mul ENNReal.toReal_nonneg
      _ = eLpNorm (fun y' : I ↦ W y y') (ENNReal.ofReal p) volume * ‖v‖ₑ := by
          rw [ENNReal.ofReal_toReal hW_mem.eLpNorm_ne_top, Lp.norm_def,
            ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v), ← Lp.eNorm_def]
  have hrhs_meas :
      AEStronglyMeasurable
        (fun y : I ↦ eLpNorm (fun y' : I ↦ W y y') (ENNReal.ofReal p) volume) volume :=
    W.measurable.aestronglyMeasurable.eLpNorm_prod_right
  have h1 : eLpNorm (fun y : I ↦ ∫ y' : I, W y y' * |v y'|) (ENNReal.ofReal q) volume ≤
      eLpNorm (fun y : I ↦ eLpNorm (fun y' : I ↦ W y y') (ENNReal.ofReal p) volume * ‖v‖ₑ)
        (ENNReal.ofReal q) volume :=
    eLpNorm_mono_eNorm_ae hmeas_int (ae_of_all _ fun y ↦ by
      simpa only [eNorm_eq_self] using hpt y)
  have h2 : eLpNorm (fun y : I ↦ eLpNorm (fun y' : I ↦ W y y') (ENNReal.ofReal p) volume * ‖v‖ₑ)
        (ENNReal.ofReal q) volume =
      eLpNorm (fun y : I ↦ eLpNorm (fun y' : I ↦ W y y') (ENNReal.ofReal p) volume)
        (ENNReal.ofReal q) volume * ‖v‖ₑ := by
    have hcomm :
        (fun y : I ↦ eLpNorm (fun y' : I ↦ W y y') (ENNReal.ofReal p) volume * ‖v‖ₑ) =
          fun y : I ↦ ‖v‖ₑ * eLpNorm (fun y' : I ↦ W y y') (ENNReal.ofReal p) volume := by
      funext y
      exact mul_comm _ _
    rw [hcomm, eLpNorm_const_mul_ennreal hrhs_meas, mul_comm]
  have h3 : eLpNorm (fun y : I ↦ eLpNorm (fun y' : I ↦ W y y') (ENNReal.ofReal p) volume)
        (ENNReal.ofReal q) volume ≤
      eLpNorm (fun y : I ↦ eLpNorm (fun y' : I ↦ W y y') (ENNReal.ofReal p) volume)
        (ENNReal.ofReal p) volume :=
    eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hqp)
  have h4 : eLpNorm (fun y : I ↦ eLpNorm (fun y' : I ↦ W y y') (ENNReal.ofReal p) volume)
        (ENNReal.ofReal p) volume =
      eLpNorm (fun z : I × I ↦ W z.1 z.2) (ENNReal.ofReal p) (volume.prod volume) :=
    (TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm W.measurable.aestronglyMeasurable).symm
  calc eLpNorm (fun y : I ↦ ∫ y' : I, W y y' * |v y'|) (ENNReal.ofReal q) volume
      ≤ eLpNorm (fun y : I ↦ eLpNorm (fun y' : I ↦ W y y') (ENNReal.ofReal p) volume * ‖v‖ₑ)
          (ENNReal.ofReal q) volume := h1
    _ = eLpNorm (fun y : I ↦ eLpNorm (fun y' : I ↦ W y y') (ENNReal.ofReal p) volume)
          (ENNReal.ofReal q) volume * ‖v‖ₑ := h2
    _ ≤ eLpNorm (fun y : I ↦ eLpNorm (fun y' : I ↦ W y y') (ENNReal.ofReal p) volume)
          (ENNReal.ofReal p) volume * ‖v‖ₑ := mul_le_mul_of_nonneg_right h3 zero_le
    _ = eLpNorm (fun z : I × I ↦ W z.1 z.2) (ENNReal.ofReal p) (volume.prod volume) * ‖v‖ₑ := by
        rw [h4]

/-- Sharp $L^q(I)$ bound for multiplication by the graphon weighted degree: since
$0 \le s(y) \le 1$, $\|s(\cdot) |u(\cdot)|\|_{L^q(I)} \le \|u\|_{L^q(I)}$ for every
$q \in [0, \infty]$. -/
theorem eLpNorm_weightedDegree_mul_le (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞)
    (u : Lp ℝ q (volume : Measure I)) :
    eLpNorm (fun y : I ↦ graphonWeightedDegree W y * |u y|) q (volume : Measure I) ≤ ‖u‖ₑ := by
  have hmeas : AEStronglyMeasurable (fun y : I ↦ graphonWeightedDegree W y * |u y|) volume :=
    (measurable_graphonWeightedDegree W).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u).norm
  have hmono : eLpNorm (fun y : I ↦ graphonWeightedDegree W y * |u y|) q volume ≤
      eLpNorm (u : I → ℝ) q volume := by
    refine eLpNorm_mono hmeas fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_graphonWeightedDegree_le_one W y)
  simpa only [← Lp.eNorm_def] using hmono

/-- Counterexample refuting the literal bound `≤ ‖W‖_{L^2(I^2)} * ‖u‖_{L^2(I)}` for
`y ↦ ∫ y', W y y' * |u y|`: take the symmetric `Fin 4` hub step graphon supported on
`([0, 1/4) × [0, 1]) ∪ ([0, 1) × [0, 1/4))` and `u = 1_{[0, 1/4)}`. -/
theorem eq_4f_counterexample :
    ¬ (∀ (W : Graphon I (volume : Measure I)),
      IsGraphonAEContinuous W →
      (0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I))) →
      ∀ (u : Lp ℝ 2 (volume : Measure I)),
        eLpNorm (fun y : I ↦ ∫ y' : I, W y y' * |u y|) 2 (volume : Measure I) ≤
          eLpNorm (fun z : I × I ↦ W z.1 z.2) 2 ((volume : Measure I).prod volume) * ‖u‖ₑ) := by
  intro hall
  let A : Fin 4 → Fin 4 → I := fun i j ↦ if i = 0 ∨ j = 0 then 1 else 0
  have hA : ∀ i j, A i j = A j i := fun i j ↦ by
    dsimp only [A]
    simp only [or_comm]
  let W : Graphon I (volume : Measure I) := stepGraphonMap A hA
  have hcell0 : ∀ y : I, cellFin 4 y = 0 ↔ (y : ℝ) < 1 / 4 := fun y ↦ by
    rw [Fin.ext_iff, coe_cellFin, Fin.val_zero,
      cellIdx_eq_iff_of_succ_lt (i := 0) (m := 4) (by norm_num)]
    norm_num
    exact fun _ ↦ y.2.1
  have hW_eq : ∀ q : I × I,
      W q.1 q.2 = if (q.1 : ℝ) < 1 / 4 ∨ (q.2 : ℝ) < 1 / 4 then (1 : ℝ) else 0 := fun q ↦ by
    dsimp only [W]
    rw [stepGraphonMap_apply]
    simp only [A, hcell0]
    split_ifs <;> norm_num
  have hq : (1 / 4 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hmeas_fst :
      ((volume : Measure I).prod (volume : Measure I)) {p : I × I | (p.1 : ℝ) = 1 / 4} = 0 := by
    have hsub : {p : I × I | (p.1 : ℝ) = 1 / 4} = {y : I | (y : ℝ) = 1 / 4} ×ˢ Set.univ := by
      ext p; simp
    rw [hsub, Measure.prod_prod]
    have hsing : ({y : I | (y : ℝ) = 1 / 4} : Set I) = {⟨1 / 4, hq⟩} := by
      ext y; simp [Subtype.ext_iff]
    rw [hsing, measure_singleton, zero_mul]
  have hmeas_snd :
      ((volume : Measure I).prod (volume : Measure I)) {p : I × I | (p.2 : ℝ) = 1 / 4} = 0 := by
    have hsub : {p : I × I | (p.2 : ℝ) = 1 / 4} = Set.univ ×ˢ {y : I | (y : ℝ) = 1 / 4} := by
      ext p; simp
    rw [hsub, Measure.prod_prod]
    have hsing : ({y : I | (y : ℝ) = 1 / 4} : Set I) = {⟨1 / 4, hq⟩} := by
      ext y; simp [Subtype.ext_iff]
    rw [hsing, measure_singleton, mul_zero]
  have hW_ae : IsGraphonAEContinuous W := by
    rw [isGraphonAEContinuous_iff, ae_iff]
    refine measure_mono_null (fun p hp ↦ ?_) (measure_union_null hmeas_fst hmeas_snd)
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
    apply hp
    by_cases hlt : (p.1 : ℝ) < 1 / 4 ∨ (p.2 : ℝ) < 1 / 4
    · have hopen : IsOpen {q : I × I | (q.1 : ℝ) < 1 / 4 ∨ (q.2 : ℝ) < 1 / 4} :=
        (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).union
          (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
      refine (continuousAt_const (y := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hlt] with q hq'
      rw [hW_eq q]
      split_ifs
      rfl
    · push Not at hlt
      have hgt1 : 1 / 4 < (p.1 : ℝ) := lt_of_le_of_ne hlt.1 (Ne.symm hnot.1)
      have hgt2 : 1 / 4 < (p.2 : ℝ) := lt_of_le_of_ne hlt.2 (Ne.symm hnot.2)
      have hopen : IsOpen {q : I × I | 1 / 4 < (q.1 : ℝ) ∧ 1 / 4 < (q.2 : ℝ)} :=
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
          (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
      refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨hgt1, hgt2⟩] with q hq'
      rw [hW_eq q]
      split_ifs with h
      · rcases h with h | h <;> linarith [hq'.1, hq'.2]
      · rfl
  have hW_mem : MemLp (fun z : I × I ↦ W z.1 z.2) 2 (volume.prod volume) :=
    memLp_graphon W 2
  have hW_int : ∫ z : I × I, ‖W z.1 z.2‖ ^ (2 : ℝ) ∂(volume.prod volume) = 7 / 16 := by
    have hsq : (fun z : I × I ↦ ‖W z.1 z.2‖ ^ (2 : ℝ)) =
        fun z : I × I ↦ W z.1 z.2 ^ 2 := by
      funext z
      rw [Real.norm_eq_abs, abs_of_nonneg (W.nonneg z.1 z.2), Real.rpow_two]
    rw [hsq]
    have hint_prod : Integrable (fun z : I × I ↦ W z.1 z.2 ^ 2) (volume.prod volume) := by
      have h2 := hW_mem.integrable_norm_pow two_ne_zero
      simpa only [Real.norm_eq_abs, sq_abs] using h2
    rw [integral_prod _ hint_prod]
    have hinner : ∀ y : I, ∫ y' : I, W y y' ^ 2 =
        stepFun (fun i : Fin 4 ↦ (4 : ℝ)⁻¹ * ∑ j : Fin 4, (A i j : ℝ) ^ 2) y := by
      intro y
      have hslice : (fun y' : I ↦ W y y' ^ 2) =
          stepFun (fun j : Fin 4 ↦ (A (cellFin 4 y) j : ℝ) ^ 2) := by
        funext y'
        dsimp only [W]
        rw [stepGraphonMap_apply, stepFun_apply]
      rw [hslice, integral_stepFun, stepFun_apply]
      norm_num
    simp_rw [hinner]
    rw [integral_stepFun, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four]
    norm_num [A]
  have hW_pos : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)) := by
    have hW_id : (fun z : I × I ↦ W z.1 z.2) = fun z : I × I ↦ ‖W z.1 z.2‖ ^ (2 : ℝ) := by
      funext z
      rw [Real.norm_eq_abs, abs_of_nonneg (W.nonneg z.1 z.2), Real.rpow_two, hW_eq z]
      split_ifs <;> norm_num
    rw [hW_id, hW_int]
    norm_num
  let u₀ : Fin 4 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let u : Lp ℝ 2 (volume : Measure I) := stepFunLp 2 u₀
  have hbound := hall W hW_ae hW_pos u
  have hu_norm_sq : ‖u‖ ^ 2 = 1 / 4 := by
    dsimp only [u]
    rw [norm_stepFunLp_sq u₀, Fin.sum_univ_four]
    norm_num [u₀]
  have hu_norm : ‖u‖ = 1 / 2 := by
    nlinarith [norm_nonneg u]
  have hu_enorm : ‖u‖ₑ = ENNReal.ofReal (1 / 2) := by
    rw [← ofReal_norm, hu_norm]
  have hlhs_ae : (fun y : I ↦ ∫ y' : I, W y y' * |u y|) =ᵐ[volume] stepFun u₀ := by
    filter_upwards [coeFn_stepFunLp 2 u₀] with y hy
    have hcoeff : |u y| = stepFun u₀ y := by
      rw [hy, stepFun_apply]
      dsimp only [u₀]
      split_ifs <;> norm_num
    rw [integral_mul_const, hcoeff,
      show (∫ y' : I, W y y') = graphonWeightedDegree W y by rw [graphonWeightedDegree_def]]
    by_cases hy0 : cellFin 4 y = 0
    · have hs1 : graphonWeightedDegree W y = 1 := by
        rw [graphonWeightedDegree_def]
        have hW1 : (fun y' : I ↦ W y y') = fun _ ↦ (1 : ℝ) := by
          funext y'
          dsimp only [W]
          rw [stepGraphonMap_apply]
          simp [A, hy0]
        dsimp only
        rw [hW1, integral_const, smul_eq_mul, measureReal_def, measure_univ,
          ENNReal.toReal_one, one_mul]
      rw [hs1, one_mul]
    · have hu_zero : stepFun u₀ y = 0 := by
        rw [stepFun_apply]
        dsimp only [u₀]
        simp [hy0]
      rw [hu_zero, mul_zero]
  have hlhs : eLpNorm (fun y : I ↦ ∫ y' : I, W y y' * |u y|) 2 volume =
      ENNReal.ofReal (1 / 2) := by
    rw [eLpNorm_congr_ae hlhs_ae, ← eLpNorm_congr_ae (coeFn_stepFunLp 2 u₀),
      ← Lp.eNorm_def, hu_enorm]
  have hW_eLp : eLpNorm (fun z : I × I ↦ W z.1 z.2) 2 (volume.prod volume) =
      ENNReal.ofReal (Real.sqrt (7 / 16)) := by
    have h1 := hW_mem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    simp only [ENNReal.toReal_ofNat] at h1
    rw [h1, hW_int, ← one_div, ← Real.sqrt_eq_rpow]
  rw [hlhs, hW_eLp, hu_enorm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hbound
  have hle_real : 1 / 2 ≤ Real.sqrt (7 / 16) * (1 / 2) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) (by norm_num))).mp hbound
  have hsqrt_lt : Real.sqrt (7 / 16) < 1 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  linarith

end LpEstimates

/-! ### 3. Contraction Mapping on $C([0, \tau]; L^q(I))$ -/

section PicardContraction

variable (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
  (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
  (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
  (g : Lp ℝ q (volume : Measure I)) (τ : ℝ) (hτ : 0 ≤ τ)

/-- Picard integral operator on `C(Icc 0 τ, L^q(I))` for the graphon ODE IVP. -/
def picardOp (x : C(Icc (0 : ℝ) τ, Lp ℝ q (volume : Measure I))) :
    C(Icc (0 : ℝ) τ, Lp ℝ q (volume : Measure I)) where
  toFun t :=
    g + ∫ s in (0 : ℝ)..(t : ℝ),
      graphonRHSLp f G hf hG W q (x (Set.projIcc 0 τ hτ s))
  continuous_toFun := by
    have hintegrand : Continuous fun s : ℝ ↦
        graphonRHSLp f G hf hG W q (x (Set.projIcc 0 τ hτ s)) :=
      (lipschitzWith_graphonRHSLp f G hf hG W q).continuous.comp
        (x.continuous.comp continuous_projIcc)
    have hprim : Continuous fun r : ℝ ↦
        ∫ s in (0 : ℝ)..r, graphonRHSLp f G hf hG W q (x (Set.projIcc 0 τ hτ s)) :=
      intervalIntegral.continuous_primitive
        (fun a b ↦ hintegrand.intervalIntegrable a b) 0
    exact continuous_const.add (hprim.comp continuous_subtype_val)

theorem picardOp_def (x : C(Icc (0 : ℝ) τ, Lp ℝ q (volume : Measure I))) :
    ⇑(picardOp f G hf hG W q g τ hτ x) = fun t : Icc (0 : ℝ) τ ↦
      g + ∫ s in (0 : ℝ)..(t : ℝ),
        graphonRHSLp f G hf hG W q (x (Set.projIcc 0 τ hτ s)) := by
  funext t
  rw [picardOp]
  rfl

@[simp]
theorem picardOp_apply (x : C(Icc (0 : ℝ) τ, Lp ℝ q (volume : Measure I)))
    (t : Icc (0 : ℝ) τ) :
    picardOp f G hf hG W q g τ hτ x t =
      g + ∫ s in (0 : ℝ)..(t : ℝ),
        graphonRHSLp f G hf hG W q (x (Set.projIcc 0 τ hτ s)) := by
  rw [picardOp]
  rfl

/-- Evaluation of `picardOp` at the zero trajectory in `L^q(I)`. -/
theorem picardOp_zero (t : Icc (0 : ℝ) τ) :
    picardOp f G hf hG W q g τ hτ 0 t =
      g + (t : ℝ) • graphonRHSLp f G hf hG W q 0 := by
  rw [picardOp_apply]
  have hzero : ∀ s : ℝ,
      graphonRHSLp f G hf hG W q ((0 : C(Icc (0 : ℝ) τ, Lp ℝ q volume))
        (Set.projIcc 0 τ hτ s)) = graphonRHSLp f G hf hG W q 0 :=
    fun s ↦ rfl
  simp_rw [hzero, intervalIntegral.integral_const, sub_zero]

/-- Pointwise a.e. representation of `[K 0](t)` matching $g(y) + t (f(0) + s(y) G(0, 0))$. -/
theorem coeFn_picardOp_zero (t : Icc (0 : ℝ) τ) :
    (picardOp f G hf hG W q g τ hτ 0 t : I → ℝ) =ᵐ[volume]
      fun y : I ↦ g y + (t : ℝ) * (f 0 + graphonWeightedDegree W y * G 0 0) := by
  rw [picardOp_zero]
  have h0 : (graphonRHSLp f G hf hG W q 0 : I → ℝ) =ᵐ[volume]
      fun y : I ↦ f 0 + graphonWeightedDegree W y * G 0 0 := by
    filter_upwards [coeFn_graphonRHSLp f G hf hG W q 0,
      Lp.coeFn_zero ℝ q volume] with y hy hz
    have hy0 : (0 : Lp ℝ q (volume : Measure I)) y = 0 := hz
    rw [hy, graphonRHSMap_def, graphonCouplingMap_def]
    dsimp only
    rw [hy0]
    have hsub :
        (fun y' : I ↦ W y y' * G 0 ((0 : Lp ℝ q (volume : Measure I)) y')) =ᵐ[volume]
          fun y' : I ↦ W y y' * G 0 0 := by
      filter_upwards [Lp.coeFn_zero ℝ q volume] with y' hy'
      have hy'0 : (0 : Lp ℝ q (volume : Measure I)) y' = 0 := hy'
      rw [hy'0]
    rw [integral_congr_ae hsub, integral_mul_const,
      show (∫ y' : I, W y y') = graphonWeightedDegree W y by rw [graphonWeightedDegree_def]]
  filter_upwards [Lp.coeFn_add g ((t : ℝ) • graphonRHSLp f G hf hG W q 0),
    Lp.coeFn_smul (t : ℝ) (graphonRHSLp f G hf hG W q 0), h0] with y hadd hsmul hy0
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hy0]

/-- Norm bound on `picardOp 0`. -/
theorem norm_picardOp_zero_le :
    ‖picardOp f G hf hG W q g τ hτ 0‖ ≤ ‖g‖ + τ * (|f 0| + |G 0 0|) := by
  have hnn : 0 ≤ ‖g‖ + τ * (|f 0| + |G 0 0|) := by positivity
  rw [ContinuousMap.norm_le _ hnn]
  intro t
  rw [picardOp_zero]
  calc ‖g + (t : ℝ) • graphonRHSLp f G hf hG W q 0‖
      ≤ ‖g‖ + ‖(t : ℝ) • graphonRHSLp f G hf hG W q 0‖ := norm_add_le _ _
    _ = ‖g‖ + (t : ℝ) * ‖graphonRHSLp f G hf hG W q 0‖ := by
        rw [norm_smul, Real.norm_of_nonneg t.2.1]
    _ ≤ ‖g‖ + τ * (|f 0| + |G 0 0|) := by
        gcongr
        · exact t.2.2
        · exact norm_graphonRHSLp_zero_le f G hf hG W q

/-- General Lipschitz bound for `picardOp` on `C(Icc 0 τ, L^q(I))` with constant
`τ * (Lf + 2 * LG)`. -/
theorem lipschitzWith_picardOp_mul :
    LipschitzWith ⟨τ * (Lf + 2 * LG), mul_nonneg hτ (by linarith [hf.nonneg, hG.nonneg])⟩
      (picardOp f G hf hG W q g τ hτ) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  have hC : 0 ≤ τ * (Lf + 2 * LG) * dist x₁ x₂ :=
    mul_nonneg (mul_nonneg hτ (by linarith [hf.nonneg, hG.nonneg])) dist_nonneg
  change dist (picardOp f G hf hG W q g τ hτ x₁) (picardOp f G hf hG W q g τ hτ x₂) ≤
      τ * (Lf + 2 * LG) * dist x₁ x₂
  rw [ContinuousMap.dist_le hC]
  intro t
  rw [picardOp_apply, picardOp_apply, dist_eq_norm, add_sub_add_left_eq_sub]
  have hcont₁ : Continuous fun s : ℝ ↦
      graphonRHSLp f G hf hG W q (x₁ (Set.projIcc 0 τ hτ s)) :=
    (lipschitzWith_graphonRHSLp f G hf hG W q).continuous.comp
      (x₁.continuous.comp continuous_projIcc)
  have hcont₂ : Continuous fun s : ℝ ↦
      graphonRHSLp f G hf hG W q (x₂ (Set.projIcc 0 τ hτ s)) :=
    (lipschitzWith_graphonRHSLp f G hf hG W q).continuous.comp
      (x₂.continuous.comp continuous_projIcc)
  rw [← intervalIntegral.integral_sub (hcont₁.intervalIntegrable _ _)
    (hcont₂.intervalIntegrable _ _)]
  have hnorm_le :
      ‖∫ s in (0 : ℝ)..(t : ℝ),
          (graphonRHSLp f G hf hG W q (x₁ (Set.projIcc 0 τ hτ s)) -
            graphonRHSLp f G hf hG W q (x₂ (Set.projIcc 0 τ hτ s)))‖ ≤
        ∫ s in (0 : ℝ)..(t : ℝ),
          ‖graphonRHSLp f G hf hG W q (x₁ (Set.projIcc 0 τ hτ s)) -
            graphonRHSLp f G hf hG W q (x₂ (Set.projIcc 0 τ hτ s))‖ :=
    intervalIntegral.norm_integral_le_integral_norm t.2.1
  have hpt : ∀ s : ℝ,
      ‖graphonRHSLp f G hf hG W q (x₁ (Set.projIcc 0 τ hτ s)) -
          graphonRHSLp f G hf hG W q (x₂ (Set.projIcc 0 τ hτ s))‖ ≤
        (Lf + 2 * LG) * dist x₁ x₂ := fun s ↦ by
    calc ‖graphonRHSLp f G hf hG W q (x₁ (Set.projIcc 0 τ hτ s)) -
            graphonRHSLp f G hf hG W q (x₂ (Set.projIcc 0 τ hτ s))‖
        ≤ (Lf + 2 * LG) *
            ‖x₁ (Set.projIcc 0 τ hτ s) - x₂ (Set.projIcc 0 τ hτ s)‖ :=
          norm_graphonRHSLp_sub_le f G hf hG W q _ _
      _ = (Lf + 2 * LG) *
            dist (x₁ (Set.projIcc 0 τ hτ s)) (x₂ (Set.projIcc 0 τ hτ s)) := by
          rw [dist_eq_norm]
      _ ≤ (Lf + 2 * LG) * dist x₁ x₂ := by
          gcongr
          · linarith [hf.nonneg, hG.nonneg]
          · exact ContinuousMap.dist_apply_le_dist _
  have hint_mono :
      ∫ s in (0 : ℝ)..(t : ℝ),
          ‖graphonRHSLp f G hf hG W q (x₁ (Set.projIcc 0 τ hτ s)) -
            graphonRHSLp f G hf hG W q (x₂ (Set.projIcc 0 τ hτ s))‖ ≤
        ∫ _ in (0 : ℝ)..(t : ℝ), (Lf + 2 * LG) * dist x₁ x₂ :=
    intervalIntegral.integral_mono_on t.2.1
      ((hcont₁.sub hcont₂).norm.intervalIntegrable _ _)
      intervalIntegrable_const fun s _ ↦ hpt s
  have hconst :
      ∫ _ in (0 : ℝ)..(t : ℝ), (Lf + 2 * LG) * dist x₁ x₂ =
        (t : ℝ) * ((Lf + 2 * LG) * dist x₁ x₂) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  calc ‖∫ s in (0 : ℝ)..(t : ℝ),
          (graphonRHSLp f G hf hG W q (x₁ (Set.projIcc 0 τ hτ s)) -
            graphonRHSLp f G hf hG W q (x₂ (Set.projIcc 0 τ hτ s)))‖
      ≤ (t : ℝ) * ((Lf + 2 * LG) * dist x₁ x₂) :=
        hnorm_le.trans (hint_mono.trans_eq hconst)
    _ ≤ τ * ((Lf + 2 * LG) * dist x₁ x₂) := by
        gcongr
        · exact mul_nonneg (by linarith [hf.nonneg, hG.nonneg]) dist_nonneg
        · exact t.2.2
    _ = τ * (Lf + 2 * LG) * dist x₁ x₂ := by ring

/-- When `τ * (Lf + 2 * LG) ≤ 1 / 2`, `picardOp` is `1 / 2`-Lipschitz. -/
theorem lipschitzWith_picardOp (hτ_lip : τ * (Lf + 2 * LG) ≤ 1 / 2) :
    LipschitzWith (1 / 2 : ℝ≥0) (picardOp f G hf hG W q g τ hτ) :=
  (lipschitzWith_picardOp_mul f G hf hG W q g τ hτ).weaken hτ_lip

/-- When `τ * (Lf + 2 * LG) ≤ 1 / 2`, `picardOp` is a `(1 / 2)`-contraction on
`C(Icc 0 τ, L^q(I))`. -/
theorem contractingWith_picardOp (hτ_lip : τ * (Lf + 2 * LG) ≤ 1 / 2) :
    ContractingWith (1 / 2 : ℝ≥0) (picardOp f G hf hG W q g τ hτ) :=
  ⟨by norm_num, lipschitzWith_picardOp f G hf hG W q g τ hτ hτ_lip⟩

/-- Restriction of `graphonSolution` to `[0, τ]` is a fixed point of `picardOp`. -/
theorem isFixedPt_picardOp_graphonSolution :
    Function.IsFixedPt (picardOp f G hf hG W q g τ hτ)
      ⟨fun t : Icc (0 : ℝ) τ ↦ graphonSolution f G hf hG W q g t,
        (continuous_graphonSolution_apply f G hf hG W q g).comp continuous_subtype_val⟩ := by
  ext1 t
  rw [picardOp_apply]
  have hcongr :
      ∫ s in (0 : ℝ)..(t : ℝ),
          graphonRHSLp f G hf hG W q
            (graphonSolution f G hf hG W q g (Set.projIcc 0 τ hτ s : ℝ)) =
        ∫ s in (0 : ℝ)..(t : ℝ),
          graphonRHSLp f G hf hG W q (graphonSolution f G hf hG W q g s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le t.2.1] at hs
    have hs_mem : s ∈ Icc (0 : ℝ) τ := ⟨hs.1, hs.2.trans t.2.2⟩
    rw [congrArg Subtype.val (Set.projIcc_of_mem hτ hs_mem)]
  change g + ∫ s in (0 : ℝ)..(t : ℝ),
      graphonRHSLp f G hf hG W q
        (graphonSolution f G hf hG W q g (Set.projIcc 0 τ hτ s : ℝ)) =
      graphonSolution f G hf hG W q g t
  rw [hcongr, ← graphonSolution_eq_integral f G hf hG W q g t]

/-- Any fixed point of `picardOp` on `[0, τ]` coincides with `graphonSolution` on `[0, τ]`. -/
theorem fixedPoint_picardOp_eq_graphonSolution (hτ_lip : τ * (Lf + 2 * LG) ≤ 1 / 2)
    {x : C(Icc (0 : ℝ) τ, Lp ℝ q (volume : Measure I))}
    (hx : Function.IsFixedPt (picardOp f G hf hG W q g τ hτ) x) (t : Icc (0 : ℝ) τ) :
    x t = graphonSolution f G hf hG W q g t := by
  have hc := contractingWith_picardOp f G hf hG W q g τ hτ hτ_lip
  have heq := hc.fixedPoint_unique' hx
    (isFixedPt_picardOp_graphonSolution f G hf hG W q g τ hτ)
  exact congrArg (fun y : C(Icc (0 : ℝ) τ, Lp ℝ q volume) ↦ y t) heq

end PicardContraction

section PicardStepBounds

/-- `0 ≤ (6 * max Lf LG)⁻¹` whenever `0 ≤ Lf`. -/
theorem inv_six_max_lipschitz_nonneg {Lf LG : ℝ} (hLf : 0 ≤ Lf) :
    0 ≤ (6 * max Lf LG)⁻¹ :=
  inv_nonneg.mpr (mul_nonneg (by norm_num) (le_trans hLf (le_max_left _ _)))

/-- The choice `τ = (6 * max Lf LG)⁻¹` satisfies `τ * (Lf + 2 * LG) ≤ 1 / 2`. -/
theorem inv_six_max_lipschitz_mul_le {Lf LG : ℝ} (hLf : 0 ≤ Lf) (hLG : 0 ≤ LG) :
    (6 * max Lf LG)⁻¹ * (Lf + 2 * LG) ≤ 1 / 2 := by
  rcases eq_or_lt_of_le (le_trans hLf (le_max_left Lf LG)) with hL | hL
  · have hLf0 : Lf = 0 := le_antisymm ((le_max_left Lf LG).trans hL.symm.le) hLf
    have hLG0 : LG = 0 := le_antisymm ((le_max_right Lf LG).trans hL.symm.le) hLG
    simp [hLf0, hLG0]
  · have hsum : Lf + 2 * LG ≤ 3 * max Lf LG := by
      linarith [le_max_left Lf LG, le_max_right Lf LG]
    calc (6 * max Lf LG)⁻¹ * (Lf + 2 * LG)
        ≤ (6 * max Lf LG)⁻¹ * (3 * max Lf LG) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (by positivity))
      _ = 1 / 2 := by
          have hne : max Lf LG ≠ 0 := hL.ne'
          field_simp
          norm_num

end PicardStepBounds

/-! ### 4. Existence, Uniqueness, and Boundedness Theorems -/

section MainTheorems

/-- Existence, uniqueness, $C^1(\mathbb{R}; L^q(I))$ regularity, and continuous dependence on the
initial condition for arbitrary $q \in [1, \infty]$. -/
theorem theorem_1_exists_unique_lq (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    (∀ g : Lp ℝ q (volume : Measure I),
      ∃! x : ℝ → Lp ℝ q (volume : Measure I), IsGraphonSolution f G hf hG W q g x) ∧
    (∀ g : Lp ℝ q (volume : Measure I), ∀ x : ℝ → Lp ℝ q (volume : Measure I),
      IsGraphonSolution f G hf hG W q g x → ContDiff ℝ 1 x) ∧
    (∀ g₁ g₂ : Lp ℝ q (volume : Measure I), ∀ t : ℝ,
      dist (graphonSolution f G hf hG W q g₁ t)
        (graphonSolution f G hf hG W q g₂ t) ≤
          dist g₁ g₂ * Real.exp ((Lf + 2 * LG) * |t|)) ∧
    Continuous (fun p : ℝ × Lp ℝ q (volume : Measure I) ↦
      graphonSolution f G hf hG W q p.2 p.1) ∧
    Continuous (fun g : Lp ℝ q (volume : Measure I) ↦
      (⟨graphonSolution f G hf hG W q g,
        continuous_graphonSolution_apply f G hf hG W q g⟩ :
          C(ℝ, Lp ℝ q (volume : Measure I)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g
    exact ⟨graphonSolution f G hf hG W q g,
      isGraphonSolution_graphonSolution f G hf hG W q g,
      fun y hy ↦ eq_graphonSolution f G hf hG W q hy⟩
  · intro g x hx
    rw [eq_graphonSolution f G hf hG W q hx]
    exact contDiff_graphonSolution f G hf hG W q g
  · exact dist_graphonSolution_le f G hf hG W q
  · exact continuous_graphonSolution f G hf hG W q
  · exact continuous_graphonSolution_continuousMap f G hf hG W q

/-- Conjugate-exponent existence, uniqueness, $C^1(\mathbb{R}; L^q(I))$ regularity, and
continuous dependence for $p \ge 2$ and $q = p / (p - 1)$. -/
theorem theorem_1_exists_unique_conj (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) {p : ℝ} (hp : 2 ≤ p) :
    let q : ℝ≥0∞ := ENNReal.ofReal (p / (p - 1))
    let _ : Fact (1 ≤ q) := fact_one_le_conjExponent (by linarith)
    MemLp (Function.uncurry ⇑W) (ENNReal.ofReal p) ((volume : Measure I).prod volume) ∧
      (1 ≤ q) ∧
      (∀ g : Lp ℝ q (volume : Measure I),
        ∃! x : ℝ → Lp ℝ q (volume : Measure I), IsGraphonSolution f G hf hG W q g x) ∧
      (∀ g : Lp ℝ q (volume : Measure I), ∀ x : ℝ → Lp ℝ q (volume : Measure I),
        IsGraphonSolution f G hf hG W q g x → ContDiff ℝ 1 x) ∧
      (∀ g₁ g₂ : Lp ℝ q (volume : Measure I), ∀ t : ℝ,
        dist (graphonSolution f G hf hG W q g₁ t)
          (graphonSolution f G hf hG W q g₂ t) ≤
            dist g₁ g₂ * Real.exp ((Lf + 2 * LG) * |t|)) ∧
      Continuous (fun p : ℝ × Lp ℝ q (volume : Measure I) ↦
        graphonSolution f G hf hG W q p.2 p.1) ∧
      Continuous (fun g : Lp ℝ q (volume : Measure I) ↦
        (⟨graphonSolution f G hf hG W q g,
          continuous_graphonSolution_apply f G hf hG W q g⟩ :
            C(ℝ, Lp ℝ q (volume : Measure I)))) := by
  dsimp only
  let q : ℝ≥0∞ := ENNReal.ofReal (p / (p - 1))
  let hq : Fact (1 ≤ q) := fact_one_le_conjExponent (by linarith)
  have hmain := theorem_1_exists_unique_lq f G hf hG W q
  exact ⟨memLp_graphon W (ENNReal.ofReal p), hq.out, hmain.1, hmain.2.1,
    hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2⟩

/-- Existence, uniqueness, and $C^1(\mathbb{R}; L^\infty(I))$ regularity for $L^\infty(I)$ initial
data. -/
theorem theorem_2_exists_unique_C1 (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) :
    MemLp (Function.uncurry ⇑W) 1 ((volume : Measure I).prod volume) ∧
      (∀ g : Lp ℝ ∞ (volume : Measure I),
        ∃! x : ℝ → Lp ℝ ∞ (volume : Measure I), IsGraphonSolution f G hf hG W ∞ g x) ∧
      (∀ g : Lp ℝ ∞ (volume : Measure I), ∀ x : ℝ → Lp ℝ ∞ (volume : Measure I),
        IsGraphonSolution f G hf hG W ∞ g x → ContDiff ℝ 1 x) := by
  have hmain := theorem_1_exists_unique_lq f G hf hG W ∞
  exact ⟨memLp_graphon W 1, hmain.1, hmain.2.1⟩

/-- Picard contraction on $C([0, \tau]; L^\infty(I))$ for $\tau = (6 \max\{L_f, L_G\})^{-1}$,
with unique fixed point matching `graphonSolution`. -/
theorem theorem_2_picard_contraction (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (g : Lp ℝ ∞ (volume : Measure I)) :
    let τ : ℝ := (6 * max Lf LG)⁻¹
    let hτ : 0 ≤ τ := inv_six_max_lipschitz_nonneg hf.nonneg
    ContractingWith (1 / 2 : ℝ≥0) (picardOp f G hf hG W ∞ g τ hτ) ∧
      ∀ x : C(Icc (0 : ℝ) τ, Lp ℝ ∞ (volume : Measure I)),
        Function.IsFixedPt (picardOp f G hf hG W ∞ g τ hτ) x →
          ∀ t : Icc (0 : ℝ) τ, x t = graphonSolution f G hf hG W ∞ g t := by
  dsimp only
  let τ : ℝ := (6 * max Lf LG)⁻¹
  let hτ : 0 ≤ τ := inv_six_max_lipschitz_nonneg hf.nonneg
  have hτ_lip : τ * (Lf + 2 * LG) ≤ 1 / 2 := inv_six_max_lipschitz_mul_le hf.nonneg hG.nonneg
  exact ⟨contractingWith_picardOp f G hf hG W ∞ g τ hτ hτ_lip,
    fun x hx t ↦ fixedPoint_picardOp_eq_graphonSolution f G hf hG W ∞ g τ hτ hτ_lip hx t⟩

/-- Global $W$-independent Grönwall bound for any $L^q(I)$ graphon ODE solution on $[0, T]$. -/
theorem norm_le_gronwall_of_isGraphonSolution (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {T : ℝ} (hT : 0 < T) (W : Graphon I (volume : Measure I))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (g : Lp ℝ q (volume : Measure I))
    (x : ℝ → Lp ℝ q (volume : Measure I))
    (hx : IsGraphonSolution f G hf hG W q g x) :
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖x t‖ ≤ Real.exp ((Lf + 2 * LG) * T) * ‖g‖ +
        (|f 0| + |G 0 0|) * T * Real.exp ((Lf + 2 * LG) * T) := by
  intro t ht
  rw [isGraphonSolution_iff] at hx
  have hx_cont : ContinuousOn x (Icc 0 T) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hx.2 s).continuousAt).continuousOn
  have hx_init : ‖x 0‖ ≤ ‖g‖ := by rw [hx.1]
  have hK : 0 ≤ Lf + 2 * LG := by linarith [hf.nonneg, hG.nonneg]
  have hε : 0 ≤ |f 0| + |G 0 0| := by positivity
  have hderiv_bound : ∀ s ∈ Ioo (0 : ℝ) T,
      ‖graphonRHSLp f G hf hG W q (x s)‖ ≤ (Lf + 2 * LG) * ‖x s‖ + (|f 0| + |G 0 0|) := by
    intro s _
    calc ‖graphonRHSLp f G hf hG W q (x s)‖
        = ‖(graphonRHSLp f G hf hG W q (x s) - graphonRHSLp f G hf hG W q 0) +
            graphonRHSLp f G hf hG W q 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖graphonRHSLp f G hf hG W q (x s) - graphonRHSLp f G hf hG W q 0‖ +
            ‖graphonRHSLp f G hf hG W q 0‖ := norm_add_le _ _
      _ ≤ (Lf + 2 * LG) * ‖x s - 0‖ + (|f 0| + |G 0 0|) :=
          add_le_add (norm_graphonRHSLp_sub_le f G hf hG W q (x s) 0)
            (norm_graphonRHSLp_zero_le f G hf hG W q)
      _ = (Lf + 2 * LG) * ‖x s‖ + (|f 0| + |G 0 0|) := by rw [sub_zero]
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (t₀ := 0) ⟨le_rfl, hT.le⟩ hx_cont (fun s _ ↦ hx.2 s) hx_init hderiv_bound t ht
  rw [sub_zero, abs_of_nonneg ht.1] at hgron
  have hmono : gronwallBound ‖g‖ (Lf + 2 * LG) (|f 0| + |G 0 0|) t ≤
      gronwallBound ‖g‖ (Lf + 2 * LG) (|f 0| + |G 0 0|) T :=
    gronwallBound_mono (norm_nonneg g) hε hK ht.2
  have hdecomp : gronwallBound ‖g‖ (Lf + 2 * LG) (|f 0| + |G 0 0|) T =
      ‖g‖ * Real.exp ((Lf + 2 * LG) * T) +
        gronwallBound 0 (Lf + 2 * LG) (|f 0| + |G 0 0|) T := by
    by_cases hK0 : Lf + 2 * LG = 0
    · simp [gronwallBound_K0, hK0]
    · simp only [gronwallBound_of_K_ne_0 hK0, zero_mul, zero_add]
  have hzero_bound := TauCeti.gronwallBound_zero_le_mul_exp hK hε (x := T)
  calc ‖x t‖ ≤ gronwallBound ‖g‖ (Lf + 2 * LG) (|f 0| + |G 0 0|) T := hgron.trans hmono
    _ = ‖g‖ * Real.exp ((Lf + 2 * LG) * T) +
          gronwallBound 0 (Lf + 2 * LG) (|f 0| + |G 0 0|) T := hdecomp
    _ ≤ ‖g‖ * Real.exp ((Lf + 2 * LG) * T) +
          (|f 0| + |G 0 0|) * T * Real.exp ((Lf + 2 * LG) * T) := by linarith
    _ = Real.exp ((Lf + 2 * LG) * T) * ‖g‖ +
          (|f 0| + |G 0 0|) * T * Real.exp ((Lf + 2 * LG) * T) := by ring

/-- Global $W$-independent Grönwall bound for $L^\infty(I)$ solutions on $[0, T]$. -/
theorem theorem_2_global_gronwall_bound (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {T : ℝ} (hT : 0 < T) (W : Graphon I (volume : Measure I))
    (g : Lp ℝ ∞ (volume : Measure I)) (x : ℝ → Lp ℝ ∞ (volume : Measure I))
    (hx : IsGraphonSolution f G hf hG W ∞ g x) :
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖x t‖ ≤ Real.exp ((Lf + 2 * LG) * T) * ‖g‖ +
        (|f 0| + |G 0 0|) * T * Real.exp ((Lf + 2 * LG) * T) :=
  norm_le_gronwall_of_isGraphonSolution f G hf hG hT W ∞ g x hx

/-- Small-time $W$-independent and $\mathbf{g}$-linear bound on $[0, T]$ whenever
$(L_f + 2 L_G) T \le 1 / 2$ (which holds in particular for $T \le (6 \max\{L_f, L_G\})^{-1}$). -/
theorem theorem_2_small_time_bound (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {T : ℝ} (hT : 0 < T) (hT_lip : (Lf + 2 * LG) * T ≤ 1 / 2)
    (W : Graphon I (volume : Measure I)) (g : Lp ℝ ∞ (volume : Measure I))
    (x : ℝ → Lp ℝ ∞ (volume : Measure I))
    (hx : IsGraphonSolution f G hf hG W ∞ g x) :
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖x t‖ ≤ 2 * ‖g‖ + 2 * T * (|f 0| + |G 0 0|) ∧
        ‖x t‖ ≤ 4 * ‖g‖ + (2 * T * (|f 0| + |G 0 0|) + 1) := by
  have hx_sol := eq_graphonSolution f G hf hG W ∞ hx
  have hfix := isFixedPt_picardOp_graphonSolution f G hf hG W ∞ g T hT.le
  let xC : C(Icc (0 : ℝ) T, Lp ℝ ∞ (volume : Measure I)) :=
    ⟨fun s : Icc (0 : ℝ) T ↦ graphonSolution f G hf hG W ∞ g s,
      (continuous_graphonSolution_apply f G hf hG W ∞ g).comp continuous_subtype_val⟩
  have hlip := lipschitzWith_picardOp f G hf hG W ∞ g T hT.le (by linarith)
  have hdist0 : ‖picardOp f G hf hG W ∞ g T hT.le xC -
      picardOp f G hf hG W ∞ g T hT.le 0‖ ≤ (1 / 2 : ℝ) * ‖xC‖ := by
    have hd := hlip.dist_le_mul xC 0
    simpa [dist_eq_norm] using hd
  have hK0 := norm_picardOp_zero_le f G hf hG W ∞ g T hT.le
  have hxC_eq : picardOp f G hf hG W ∞ g T hT.le xC = xC := hfix
  have hxC_norm : ‖xC‖ ≤ 2 * ‖g‖ + 2 * T * (|f 0| + |G 0 0|) := by
    have htri : ‖xC‖ ≤
        ‖picardOp f G hf hG W ∞ g T hT.le xC -
          picardOp f G hf hG W ∞ g T hT.le 0‖ +
          ‖picardOp f G hf hG W ∞ g T hT.le 0‖ := by
      calc ‖xC‖ = ‖(picardOp f G hf hG W ∞ g T hT.le xC -
              picardOp f G hf hG W ∞ g T hT.le 0) +
            picardOp f G hf hG W ∞ g T hT.le 0‖ := by
            rw [sub_add_cancel, hxC_eq]
        _ ≤ _ := norm_add_le _ _
    linarith
  intro t ht
  have hpt : ‖x t‖ ≤ ‖xC‖ := by
    rw [hx_sol]
    exact ContinuousMap.norm_coe_le_norm xC ⟨t, ht⟩
  have h1 : ‖x t‖ ≤ 2 * ‖g‖ + 2 * T * (|f 0| + |G 0 0|) := hpt.trans hxC_norm
  have h2 : ‖x t‖ ≤ 4 * ‖g‖ + (2 * T * (|f 0| + |G 0 0|) + 1) := by
    linarith [norm_nonneg g]
  exact ⟨h1, h2⟩

end MainTheorems

end Papers.arxiv_2503_17268
