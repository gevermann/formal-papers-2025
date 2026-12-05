module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charão, Ryo Ikehata, "On the
   system of $2$-D elastic waves with critical space dependent damping", arXiv:2503.06854,
   https://arxiv.org/abs/2503.06854. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ElasticWave.Basic
public import PaperLib.Analysis.PDE.ElasticWave.Propagation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplier Energy Identities and Weighted Differential Inequalities (`arXiv:2503.06854`)

Standing problem hypotheses, energy conservation/dissipation, finite speed of propagation,
multiplier energy identities, and weighted differential inequalities (Sections 1 and 2,
Lemmas 2.1–2.4) for the two-dimensional isotropic linear elastic wave equation with critical
space-dependent damping:
$$\partial_t^2 u - a^2 \Delta u - (b^2 - a^2)\nabla(\mathrm{div}\, u) + V(x)\partial_t u = 0.$$

## Main declarations

- `Papers.arxiv_2503_06854.HasCriticalDampingBounds`,
  `Papers.arxiv_2503_06854.HasInitialSupportRadius`,
  `Papers.arxiv_2503_06854.propagationBall`
- `Papers.arxiv_2503_06854.energy_identity`,
  `Papers.arxiv_2503_06854.finite_propagation_speed`
- `Papers.arxiv_2503_06854.multiplierEnergy`,
  `Papers.arxiv_2503_06854.multiplierDissipation`,
  `Papers.arxiv_2503_06854.lemma_2_1`,
  `Papers.arxiv_2503_06854.lemma_2_2`,
  `Papers.arxiv_2503_06854.lemma_2_3`
- `Papers.arxiv_2503_06854.supercriticalF`,
  `Papers.arxiv_2503_06854.supercriticalG`,
  `Papers.arxiv_2503_06854.lemma_2_4_supercritical`,
  `Papers.arxiv_2503_06854.subcriticalF`,
  `Papers.arxiv_2503_06854.subcriticalG`,
  `Papers.arxiv_2503_06854.lemma_2_4_subcritical`

## Source correspondence

`Ruy-Ryo-2025-April_10.tex` (`arXiv:2503.06854`, lines 67–243):
equations `(1.1)`–`(1.6)`, Lemma 2.1 (`\label{energy-2,def.E,def.F}` and `(2.4)`), Lemma 2.2,
Lemma 2.3, weights `(2.8)`–`(2.9)`, and
Lemma 2.4.

## Formalization Notes

In intermediate display `(2.3)`, the source prints `-f(t)/2` and
`+f(t)V(x)|u_t|^2/2` instead of `-f_t(t)/2` and `+f(t)V(x)|u_t|^2`, whereas the immediately
following rewritten identity `(2.4)` has the exact signs and coefficients;
`multiplierDissipation` and `lemma_2_1` follow `(2.4)`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06854

open PaperLib.Elasticity Elasticity MeasureTheory Metric Set Filter Topology
open scoped ContDiff InnerProductSpace Interval RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1 Standing Hypotheses, Energy Balance, and Finite Propagation Speed -/

/-- Critical space-dependent damping hypothesis `(1.5)`: `V ∈ C^∞(ℝ²)` is strictly positive,
uniformly bounded above, and satisfies `V₀ / (1 + ‖x‖) ≤ V x` for all `x ∈ ℝ²`. -/
def HasCriticalDampingBounds (V₀ : ℝ) (V : E2 → ℝ) : Prop :=
  ContDiff ℝ ∞ V ∧ (∃ M_V : ℝ, ∀ x, 0 < V x ∧ V x ≤ M_V) ∧ ∀ x, V₀ / (1 + ‖x‖) ≤ V x

theorem HasCriticalDampingBounds.contDiff {V₀ : ℝ} {V : E2 → ℝ}
    (hV : HasCriticalDampingBounds V₀ V) : ContDiff ℝ ∞ V := hV.1

theorem HasCriticalDampingBounds.pos {V₀ : ℝ} {V : E2 → ℝ}
    (hV : HasCriticalDampingBounds V₀ V) (x : E2) : 0 < V x := (hV.2.1.choose_spec x).1

theorem HasCriticalDampingBounds.nonneg {V₀ : ℝ} {V : E2 → ℝ}
    (hV : HasCriticalDampingBounds V₀ V) (x : E2) : 0 ≤ V x := (hV.pos x).le

theorem HasCriticalDampingBounds.lower_bound {V₀ : ℝ} {V : E2 → ℝ}
    (hV : HasCriticalDampingBounds V₀ V) (x : E2) : V₀ / (1 + ‖x‖) ≤ V x := hV.2.2 x

/-- Compactly supported smooth initial data hypothesis `(1.6)`: `u₀, u₁ ∈ C^∞(ℝ²; ℝ²)` vanish
outside `closedBall 0 L`. -/
def HasInitialSupportRadius (L : ℝ) (u₀ u₁ : E2 → E2) : Prop :=
  ContDiff ℝ ∞ u₀ ∧ ContDiff ℝ ∞ u₁ ∧ ∀ x, L < ‖x‖ → u₀ x = 0 ∧ u₁ x = 0

theorem HasInitialSupportRadius.contDiff_u₀ {L : ℝ} {u₀ u₁ : E2 → E2}
    (h : HasInitialSupportRadius L u₀ u₁) : ContDiff ℝ ∞ u₀ := h.1

theorem HasInitialSupportRadius.contDiff_u₁ {L : ℝ} {u₀ u₁ : E2 → E2}
    (h : HasInitialSupportRadius L u₀ u₁) : ContDiff ℝ ∞ u₁ := h.2.1

theorem HasInitialSupportRadius.vanish {L : ℝ} {u₀ u₁ : E2 → E2}
    (h : HasInitialSupportRadius L u₀ u₁) {x : E2} (hx : L < ‖x‖) :
    u₀ x = 0 ∧ u₁ x = 0 := h.2.2 x hx

/-- Forward propagation ball `Ω(t) := {x ∈ ℝ² : ‖x‖ ≤ L + b * t}` defined in Section 2. -/
def propagationBall (b L t : ℝ) : Set E2 := Metric.closedBall 0 (L + b * t)

theorem mem_propagationBall_iff (b L t : ℝ) (x : E2) :
    x ∈ propagationBall b L t ↔ ‖x‖ ≤ L + b * t := by
  simp [propagationBall, Metric.mem_closedBall, dist_zero_right]

/-- **Finite speed of propagation `(1.7)`.** For `0 < a ≤ b`, `V ≥ 0` continuous, and initial
data supported in `closedBall 0 L`, any smooth Cauchy solution `u` vanishes for `L + b * t < ‖x‖`
(`t ≥ 0`). -/
theorem finite_propagation_speed {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : E2 → ℝ} (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁)
    {t : ℝ} (ht : 0 ≤ t) {x : E2} (hx : L + b * t < ‖x‖) :
    u t x = 0 :=
  eq_zero_of_lt_norm_nonneg ha hab hV_cont hV_nonneg hcauchy (fun _ hy ↦ hsupp.vanish hy) ht
    (by linarith)

/-- Spatial support inclusion `support (u s) ⊆ closedBall 0 R` on `Ioo (-1) (t + 1)` with
`R = L + b * (t + 1)`. -/
private lemma support_slice_subset_of_Ioo {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : E2 → ℝ} (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁)
    {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : s ∈ Ioo (-1) (t + 1)) :
    Function.support (u s) ⊆ Metric.closedBall 0 (L + b * (t + 1)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  intro x hx; by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  have hs_abs : |s| ≤ t + 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact hx (eq_zero_of_lt_norm ha hab hV_cont hV_nonneg hcauchy (fun _ hy ↦ hsupp.vanish hy)
    (by nlinarith))

/-- Spatial support inclusion for `timeDeriv u s` on `Ioo (-1) (t + 1)`. -/
private lemma support_timeDeriv_slice_subset_of_Ioo {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : E2 → ℝ} (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁)
    {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : s ∈ Ioo (-1) (t + 1)) :
    Function.support (timeDeriv u s) ⊆ Metric.closedBall 0 (L + b * (t + 1)) := by
  intro x hx; by_contra hnot
  have hev : (fun r ↦ u r x) =ᶠ[𝓝 s] 0 := by
    filter_upwards [Ioo_mem_nhds (a := -1) (b := t + 1) hs.1 hs.2] with r hr
    exact Function.notMem_support.mp fun h ↦
      hnot (support_slice_subset_of_Ioo ha hab hV_cont hV_nonneg hcauchy hsupp ht hr h)
  exact hx (by rw [timeDeriv_def, hev.deriv_eq]; simp)

/-- **Global energy identity `(1.3)`.** For `0 < a ≤ b`, `V ≥ 0`
continuous, and compactly supported initial data,
`elasticEnergy a b u t + ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖timeDeriv u s x‖ ^ 2 =
  elasticEnergy a b u 0` for all `t ≥ 0`. -/
theorem energy_identity {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : E2 → ℝ} (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    elasticEnergy a b u t + ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖timeDeriv u s x‖ ^ 2 =
      elasticEnergy a b u 0 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  refine elasticEnergy_add_integral_eq_initial hcauchy.toSolution ht (R := L + b * t) ?_
  intro s hs x hx; by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  exact hx (finite_propagation_speed ha hab hV_cont hV_nonneg hcauchy hsupp hs.1
    (by nlinarith [hs.2]))

/-! ### Multiplier Energy Identities and Weighted Estimates (Lemmas 2.1–2.4) -/

/-- Weighted multiplier energy `e(t)` defined in `(2.2)`. -/
def multiplierEnergy (a b : ℝ) (V : E2 → ℝ) (f g : ℝ → ℝ) (u : ℝ → E2 → E2) (t : ℝ) : ℝ :=
  f t * elasticEnergy a b u t + g t * (∫ x, ⟪u t x, timeDeriv u t x⟫_ℝ) +
    ∫ x, (V x * g t - deriv g t) * (‖u t x‖ ^ 2 / 2)

/-- Multiplier dissipation functional `F(t)` from `(2.4)`. -/
def multiplierDissipation (a b : ℝ) (V : E2 → ℝ) (f g : ℝ → ℝ) (u : ℝ → E2 → E2) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x, ((2 * V x * f t - deriv f t - 2 * g t) * ‖timeDeriv u t x‖ ^ 2 +
      (2 * g t - deriv f t) * (a ^ 2 * gradNormSq (u t) x +
        (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2))) +
    (1 / 2 : ℝ) * ∫ x, (deriv (deriv g) t - V x * deriv g t) * ‖u t x‖ ^ 2

private lemma hasDerivAt_integral_inner_disp_vel {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : E2 → ℝ} (hV_cd : ContDiff ℝ ∞ V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ ∫ x, ⟪u s x, timeDeriv u s x⟫_ℝ)
      (∫ x, (‖timeDeriv u t x‖ ^ 2 - (a ^ 2 * gradNormSq (u t) x +
        (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2 + V x * ⟪u t x, timeDeriv u t x⟫_ℝ))) t := by
  have h1Top : (1 : ℕ∞ω) ≤ ∞ := by norm_num
  have hu := hcauchy.toSolution.contDiff
  have hvel_cd := contDiff_uncurry_timeDeriv hu
  have hacc_cd := contDiff_uncurry_timeDeriv hvel_cd
  let φ : ℝ → E2 → ℝ := fun s x ↦ ⟪u s x, timeDeriv u s x⟫_ℝ
  have hφ_cd : ContDiff ℝ ∞ (Function.uncurry φ) := hu.inner ℝ hvel_cd
  let R := L + b * (t + 1)
  have hnhds : ∀ᶠ s in 𝓝 t, Function.support (φ s) ⊆ Metric.closedBall 0 R := by
    filter_upwards [Ioo_mem_nhds (a := -1) (b := t + 1) (by linarith) (by linarith)] with s hs
    intro x hx; by_contra hnot
    have hu0 : u s x = 0 := Function.notMem_support.mp fun h ↦
      hnot (support_slice_subset_of_Ioo ha hab hV_cd.continuous hV_nonneg hcauchy hsupp ht hs h)
    exact hx (by simp [φ, hu0])
  refine (hasDerivAt_integral_of_support_subset (hφ_cd.of_le h1Top) hnhds).congr_deriv ?_
  have hut_cd := contDiff_slice hu t
  have hvt_cd := contDiff_slice hvel_cd t
  have hut_cs : HasCompactSupport (u t) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R)
    (support_slice_subset_of_Ioo ha hab hV_cd.continuous hV_nonneg hcauchy hsupp ht
      ⟨by linarith, by linarith⟩)
  have hgreen := integral_inner_elasticWaveSpatialOp_eq a b (hut_cd.of_le (by simp))
    (hut_cd.of_le h1Top) hut_cs
  have hpoint : (fun x ↦ deriv (fun r ↦ φ r x) t) = fun x ↦
      ‖timeDeriv u t x‖ ^ 2 + ⟪elasticWaveSpatialOp a b (u t) x, u t x⟫_ℝ -
        V x * ⟪u t x, timeDeriv u t x⟫_ℝ := by
    ext x
    have hd1 := ((contDiff_timeCurve hu x).differentiable (by simp) t).hasDerivAt
    have hd2 := ((contDiff_timeCurve hvel_cd x).differentiable (by simp) t).hasDerivAt
    have hprod := hd1.inner ℝ hd2
    have hpde : timeDeriv (timeDeriv u) t x =
        elasticWaveSpatialOp a b (u t) x - V x • timeDeriv u t x := by
      have h := hcauchy.toSolution.pde t x; simp only [Pi.zero_apply] at h
      rw [← sub_eq_zero]
      calc timeDeriv (timeDeriv u) t x -
            (elasticWaveSpatialOp a b (u t) x - V x • timeDeriv u t x)
          = timeDeriv (timeDeriv u) t x - elasticWaveSpatialOp a b (u t) x +
              V x • timeDeriv u t x := by abel
        _ = 0 := h
    rw [hprod.deriv, ← timeDeriv_def, ← timeDeriv_def, real_inner_self_eq_norm_sq, hpde,
      inner_sub_right, real_inner_smul_right,
      real_inner_comm (u t x) (elasticWaveSpatialOp a b (u t) x)]
    ring
  have hv_cs : HasCompactSupport (timeDeriv u t) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R)
    (support_timeDeriv_slice_subset_of_Ioo ha hab hV_cd.continuous hV_nonneg hcauchy hsupp ht
      ⟨by linarith, by linarith⟩)
  have hint1 : Integrable (fun x ↦ ‖timeDeriv u t x‖ ^ 2) volume :=
    (hvt_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hv_cs.mono' fun x hx ↦ by
        by_contra hxn; apply hx
        have h0 : timeDeriv u t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
        simp [h0.self_of_nhds])
  have hint_op : Integrable (fun x ↦ ⟪elasticWaveSpatialOp a b (u t) x, u t x⟫_ℝ) volume :=
    ((contDiff_elasticWaveSpatialOp a b hut_cd).continuous.inner
      hut_cd.continuous).integrable_of_hasCompactSupport
      (hut_cs.mono' fun x hx ↦ by
        by_contra hxn; apply hx
        have h0 : u t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
        simp [h0.self_of_nhds])
  have hint_damp : Integrable (fun x ↦ V x * ⟪u t x, timeDeriv u t x⟫_ℝ) volume :=
    ((hV_cd.continuous.mul (hut_cd.continuous.inner
      hvt_cd.continuous))).integrable_of_hasCompactSupport
      (hut_cs.mono' fun x hx ↦ by
        by_contra hxn; apply hx
        have h0 : u t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
        simp [h0.self_of_nhds])
  have hint1_op : Integrable
      (fun x ↦ ‖timeDeriv u t x‖ ^ 2 + ⟪elasticWaveSpatialOp a b (u t) x, u t x⟫_ℝ) volume :=
    hint1.add hint_op
  rw [hpoint, integral_sub hint1_op hint_damp, integral_add hint1 hint_op, hgreen]
  simp_rw [gradInner_self_eq_gradNormSq]
  have hint_grad : Integrable (fun x ↦ a ^ 2 * gradNormSq (u t) x) volume :=
    ((continuous_const.mul (contDiff_gradNormSq hut_cd).continuous)).integrable_of_hasCompactSupport
      (hut_cs.mono' fun x hx ↦ by
        by_contra hxn; apply hx
        have h0 : u t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
        have hgrad0 : gradNormSq (u t) x = 0 := (gradNormSq_eq_zero_iff (u t) x).mpr fun i ↦ by
          have hi : (fun y ↦ u t y i) =ᶠ[𝓝 x] 0 := h0.mono fun y hy ↦ by simp [hy]
          rw [gradient, hi.fderiv_eq]; simp
        simp [hgrad0])
  have hint_div : Integrable (fun x ↦ (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2) volume :=
    ((continuous_const.mul ((contDiff_vectorDiv hut_cd).continuous.pow
      2))).integrable_of_hasCompactSupport
      (hut_cs.mono' fun x hx ↦ by
        by_contra hxn; apply hx
        have h0 : u t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
        have hdiv0 : vectorDiv (u t) x = 0 := by
          rw [vectorDiv_eq_sum_fderiv (hut_cd.differentiable (by simp) x)]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hi : (fun y ↦ u t y i) =ᶠ[𝓝 x] 0 := h0.mono fun y hy ↦ by simp [hy]
          rw [hi.fderiv_eq]; simp
        simp [hdiv0])
  have heq_sq : (fun x ↦ a ^ 2 * gradNormSq (u t) x + (b ^ 2 - a ^ 2) * vectorDiv (u t) x *
      vectorDiv (u t) x) = fun x ↦ a ^ 2 * gradNormSq (u t) x +
      (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2 := by ext x; ring
  rw [heq_sq, integral_add hint_grad hint_div]
  have hint_el_all : Integrable
      (fun x ↦ a ^ 2 * gradNormSq (u t) x + (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2) volume :=
    hint_grad.add hint_div
  have hint1_sub_el : Integrable
      (fun x ↦ ‖timeDeriv u t x‖ ^ 2 -
        (a ^ 2 * gradNormSq (u t) x + (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2)) volume :=
    hint1.sub hint_el_all
  have heq_all : (fun x ↦ ‖timeDeriv u t x‖ ^ 2 - (a ^ 2 * gradNormSq (u t) x +
      (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2 + V x * ⟪u t x, timeDeriv u t x⟫_ℝ)) =
      fun x ↦ (‖timeDeriv u t x‖ ^ 2 - (a ^ 2 * gradNormSq (u t) x +
        (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2)) - V x * ⟪u t x, timeDeriv u t x⟫_ℝ := by
    ext x; ring
  rw [heq_all, integral_sub hint1_sub_el hint_damp, integral_sub hint1 hint_el_all,
    integral_add hint_grad hint_div]
  ring

private lemma hasCompactSupport_slice {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : E2 → ℝ} (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁) (s : ℝ) :
    HasCompactSupport (u s) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  by_cases hs0 : 0 ≤ s
  · exact HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (L + b * (s + 1)))
      (support_slice_subset_of_Ioo ha hab hV_cont hV_nonneg hcauchy hsupp hs0
        ⟨by linarith, by linarith⟩)
  · push Not at hs0
    exact HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (L + b * (|s| + 1))) fun x hx ↦ by
        by_contra hnot
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
        exact hx (eq_zero_of_lt_norm ha hab hV_cont hV_nonneg hcauchy
          (fun _ hy ↦ hsupp.vanish hy) (by nlinarith [abs_nonneg s]))

private lemma integrable_mul_norm_sq_slice {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : E2 → ℝ} (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁)
    {w : E2 → ℝ} (hw_cont : Continuous w) (s : ℝ) :
    Integrable (fun x ↦ w x * ‖u s x‖ ^ 2) volume := by
  have hu := hcauchy.toSolution.contDiff
  have hcs := hasCompactSupport_slice ha hab hV_cont hV_nonneg hcauchy hsupp s
  exact (hw_cont.mul ((contDiff_slice hu s).continuous.norm.pow 2)).integrable_of_hasCompactSupport
    (hcs.mono' fun x hx ↦ by
      by_contra hxn; apply hx
      have h0 : u s =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
      simp [h0.self_of_nhds])

private lemma continuousOn_integral_of_support {φ : ℝ → E2 → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) {t₀ t R : ℝ}
    (hsupp : ∀ s ∈ Ioo (t₀ - 1) (t + 1), Function.support (φ s) ⊆ Metric.closedBall 0 R) :
    ContinuousOn (fun s ↦ ∫ x, φ s x) (Icc t₀ t) := by
  intro s hs
  have hnhds : ∀ᶠ r in 𝓝 s, Function.support (φ r) ⊆ Metric.closedBall 0 R := by
    filter_upwards [Ioo_mem_nhds (a := t₀ - 1) (b := t + 1)
      (by linarith [hs.1]) (by linarith [hs.2])] with r hr
    exact hsupp r hr
  exact (hasDerivAt_integral_of_support_subset hφ hnhds).continuousAt.continuousWithinAt

private lemma continuousOn_integral_mul_norm_sq {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : E2 → ℝ} (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁)
    {w : E2 → ℝ} (hw_cd : ContDiff ℝ ∞ w) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) :
    ContinuousOn (fun s ↦ ∫ x, w x * ‖u s x‖ ^ 2) (Icc t₀ t) := by
  have hu := hcauchy.toSolution.contDiff
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hcd : ContDiff ℝ 1 (Function.uncurry fun s x ↦ w x * ‖u s x‖ ^ 2) := by
    have hsq : ContDiff ℝ ∞ (fun q : ℝ × E2 ↦ ⟪u q.1 q.2, u q.1 q.2⟫_ℝ) := hu.inner ℝ hu
    have heq : (Function.uncurry fun s x ↦ w x * ‖u s x‖ ^ 2) =
        fun q : ℝ × E2 ↦ w q.2 * ⟪u q.1 q.2, u q.1 q.2⟫_ℝ := by
      ext ⟨s, x⟩; simp
    rw [heq]; exact ((hw_cd.comp contDiff_snd).mul hsq).of_le (by simp)
  refine continuousOn_integral_of_support hcd (R := L + b * (|t| + 2)) fun s hs x hx ↦ ?_
  by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  have : |s| ≤ |t| + 2 := abs_le.mpr ⟨by linarith [ht₀, hs.1, abs_nonneg t],
    by linarith [hs.2, le_abs_self t]⟩
  have hu0 : u s x = 0 := eq_zero_of_lt_norm ha hab hV_cont hV_nonneg hcauchy
    (fun _ hz ↦ hsupp.vanish hz) (by nlinarith)
  exact hx (by simp [hu0])

private lemma multiplierEnergy_eq_sub {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : E2 → ℝ} (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁) (f g : ℝ → ℝ) :
    multiplierEnergy a b V f g u = fun s ↦
      (f s * elasticEnergy a b u s + g s * (∫ x, ⟪u s x, timeDeriv u s x⟫_ℝ)) -
        (1 / 2 : ℝ) * (deriv g s * (∫ x, ‖u s x‖ ^ 2) - g s * (∫ x, V x * ‖u s x‖ ^ 2)) := by
  ext s
  have hVi := integrable_mul_norm_sq_slice ha hab hV_cont hV_nonneg hcauchy hsupp hV_cont s
  have hui : Integrable (fun x ↦ ‖u s x‖ ^ 2) volume := by
    simpa using integrable_mul_norm_sq_slice ha hab hV_cont hV_nonneg hcauchy hsupp
      (w := fun _ ↦ (1 : ℝ)) continuous_const s
  have h1 : (fun x ↦ (V x * g s - deriv g s) * (‖u s x‖ ^ 2 / 2)) =
      fun x ↦ (1 / 2 : ℝ) * (g s * (V x * ‖u s x‖ ^ 2) - deriv g s * ‖u s x‖ ^ 2) := by
    ext x; ring
  simp only [multiplierEnergy]
  rw [h1, integral_const_mul, integral_sub (hVi.const_mul _) (hui.const_mul _),
    integral_const_mul, integral_const_mul]
  ring

private lemma hasDerivAt_integral_weighted_norm_sq {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : E2 → ℝ} (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁)
    {w : E2 → ℝ} (hw_cd : ContDiff ℝ ∞ w) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ ∫ x, w x * ‖u s x‖ ^ 2)
      (∫ x, 2 * w x * ⟪u t x, timeDeriv u t x⟫_ℝ) t := by
  have h1Top : (1 : ℕ∞ω) ≤ ∞ := by norm_num
  have hu := hcauchy.toSolution.contDiff
  let ψ : ℝ → E2 → ℝ := fun s x ↦ w x * ‖u s x‖ ^ 2
  have hψ_cd : ContDiff ℝ ∞ (Function.uncurry ψ) := by
    have hsq : ContDiff ℝ ∞ (fun q : ℝ × E2 ↦ ⟪u q.1 q.2, u q.1 q.2⟫_ℝ) := hu.inner ℝ hu
    have heq : Function.uncurry ψ = fun q : ℝ × E2 ↦ w q.2 * ⟪u q.1 q.2, u q.1 q.2⟫_ℝ := by
      ext ⟨s, x⟩; simp [ψ]
    rw [heq]
    exact (hw_cd.comp contDiff_snd).mul hsq
  let R := L + b * (t + 1)
  have hnhds : ∀ᶠ s in 𝓝 t, Function.support (ψ s) ⊆ Metric.closedBall 0 R := by
    filter_upwards [Ioo_mem_nhds (a := -1) (b := t + 1) (by linarith) (by linarith)] with s hs
    intro x hx; by_contra hnot
    have hu0 : u s x = 0 := Function.notMem_support.mp fun h ↦
      hnot (support_slice_subset_of_Ioo ha hab hV_cont hV_nonneg hcauchy hsupp ht hs h)
    exact hx (by simp [ψ, hu0])
  refine (hasDerivAt_integral_of_support_subset (hψ_cd.of_le h1Top) hnhds).congr_deriv ?_
  congr 1; ext x
  have hd := ((contDiff_timeCurve hu x).differentiable (by simp) t).hasDerivAt
  have hsq : HasDerivAt (fun r ↦ ‖u r x‖ ^ 2) (2 * ⟪u t x, timeDeriv u t x⟫_ℝ) t := by
    have h1 := hd.inner ℝ hd
    have heq : (fun r ↦ ‖u r x‖ ^ 2) = fun r ↦ ⟪u r x, u r x⟫_ℝ :=
      funext fun r ↦ (real_inner_self_eq_norm_sq (u r x)).symm
    rw [heq]; refine h1.congr_deriv ?_
    rw [← timeDeriv_def, real_inner_comm (timeDeriv u t x) (u t x)]; ring
  have hmul : HasDerivAt (fun r ↦ ψ r x) (w x * (2 * ⟪u t x, timeDeriv u t x⟫_ℝ)) t :=
    hsq.const_mul (w x)
  rw [hmul.deriv]; ring

/-- **Lemma 2.1 (`\label{energy-2}`, `(2.4)` `\label{ike3}`).** For smooth weights `f, g` and any
smooth Cauchy solution `u` with compactly supported initial data, the weighted multiplier energy
`multiplierEnergy` satisfies `(d/dt) e(t) + F(t) = 0` for all `t ≥ 0`. -/
theorem lemma_2_1 {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : E2 → ℝ} (hV_cd : ContDiff ℝ ∞ V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi (-1))) (hg : ContDiffOn ℝ ∞ g (Ioi (-1)))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (multiplierEnergy a b V f g u) (-multiplierDissipation a b V f g u t) t := by
  have hu := hcauchy.toSolution.contDiff
  have hvel_cd := contDiff_uncurry_timeDeriv hu
  have ht_Ioi : t ∈ Ioi (-1 : ℝ) := mem_Ioi.mpr (by linarith)
  let R := L + b * (t + 1)
  have hnhds_u : ∀ᶠ s in 𝓝 t, Function.support (u s) ⊆ Metric.closedBall 0 R := by
    filter_upwards [Ioo_mem_nhds (a := -1) (b := t + 1) (by linarith) (by linarith)] with s hs
    exact support_slice_subset_of_Ioo ha hab hV_cd.continuous hV_nonneg hcauchy hsupp ht hs
  have hE := hasDerivAt_elasticEnergy_of_inhomog hcauchy.toSolution hnhds_u
  simp only [Pi.zero_apply, zero_sub, inner_neg_left, integral_neg, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hE
  have hI := hasDerivAt_integral_inner_disp_vel ha hab hV_cd hV_nonneg hcauchy hsupp ht
  have hVu := hasDerivAt_integral_weighted_norm_sq ha hab hV_cd.continuous hV_nonneg
    hcauchy hsupp hV_cd ht
  have hu2 := hasDerivAt_integral_weighted_norm_sq ha hab hV_cd.continuous hV_nonneg
    hcauchy hsupp (w := fun _ ↦ (1 : ℝ)) contDiff_const ht
  simp only [one_mul] at hu2
  have hf_at : ContDiffAt ℝ ∞ f t := (hf t ht_Ioi).contDiffAt (Ioi_mem_nhds ht_Ioi)
  have hg_at : ContDiffAt ℝ ∞ g t := (hg t ht_Ioi).contDiffAt (Ioi_mem_nhds ht_Ioi)
  have hg'_on : ContDiffOn ℝ ∞ (deriv g) (Ioi (-1)) := hg.deriv_of_isOpen isOpen_Ioi (by simp)
  have hg'_at : ContDiffAt ℝ ∞ (deriv g) t :=
    (hg'_on t ht_Ioi).contDiffAt (Ioi_mem_nhds ht_Ioi)
  have hf_d := (hf_at.differentiableAt (by simp)).hasDerivAt
  have hg_d := (hg_at.differentiableAt (by simp)).hasDerivAt
  have hg'_d := (hg'_at.differentiableAt (by simp)).hasDerivAt
  have hut_cs := hasCompactSupport_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp t
  have hint_Vu := integrable_mul_norm_sq_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
    hV_cd.continuous t
  have hint_u2 : Integrable (fun x ↦ ‖u t x‖ ^ 2) volume := by
    simpa using integrable_mul_norm_sq_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
      (w := fun _ ↦ (1 : ℝ)) continuous_const t
  have he_eq : multiplierEnergy a b V f g u = fun s ↦
      f s * elasticEnergy a b u s + g s * (∫ x, ⟪u s x, timeDeriv u s x⟫_ℝ) +
        (1 / 2 : ℝ) * (g s * (∫ x, V x * ‖u s x‖ ^ 2) - deriv g s * (∫ x, ‖u s x‖ ^ 2)) := by
    rw [multiplierEnergy_eq_sub ha hab hV_cd.continuous hV_nonneg hcauchy hsupp f g]
    ext s; ring
  rw [he_eq]
  have htot := ((hf_d.mul hE).add (hg_d.mul hI)).add
    (((hg_d.mul hVu).sub (hg'_d.mul hu2)).const_mul (1 / 2 : ℝ))
  refine htot.congr_deriv ?_
  have hv_cs : HasCompactSupport (timeDeriv u t) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R)
    (support_timeDeriv_slice_subset_of_Ioo ha hab hV_cd.continuous hV_nonneg hcauchy hsupp ht
      ⟨by linarith, by linarith⟩)
  have hint_vel : Integrable (fun x ↦ ‖timeDeriv u t x‖ ^ 2) volume :=
    ((contDiff_slice hvel_cd t).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hv_cs.mono' fun x hx ↦ by
        by_contra hxn; apply hx
        have h0 : timeDeriv u t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
        simp [h0.self_of_nhds])
  have hint_Vvel : Integrable (fun x ↦ V x * ‖timeDeriv u t x‖ ^ 2) volume :=
    (hV_cd.continuous.mul
      ((contDiff_slice hvel_cd t).continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (hv_cs.mono' fun x hx ↦ by
        by_contra hxn; apply hx
        have h0 : timeDeriv u t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
        simp [h0.self_of_nhds])
  have hint_grad : Integrable (fun x ↦ a ^ 2 * gradNormSq (u t) x) volume :=
    ((continuous_const.mul (contDiff_gradNormSq (contDiff_slice hu
      t)).continuous)).integrable_of_hasCompactSupport
      (hut_cs.mono' fun x hx ↦ by
        by_contra hxn; apply hx
        have h0 : u t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
        have hgrad0 : gradNormSq (u t) x = 0 := (gradNormSq_eq_zero_iff (u t) x).mpr fun i ↦ by
          have hi : (fun y ↦ u t y i) =ᶠ[𝓝 x] 0 := h0.mono fun y hy ↦ by simp [hy]
          rw [gradient, hi.fderiv_eq]; simp
        simp [hgrad0])
  have hint_div : Integrable (fun x ↦ (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2) volume :=
    ((continuous_const.mul
      ((contDiff_vectorDiv (contDiff_slice hu t)).continuous.pow
        2))).integrable_of_hasCompactSupport
      (hut_cs.mono' fun x hx ↦ by
        by_contra hxn; apply hx
        have h0 : u t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
        have hdiv0 : vectorDiv (u t) x = 0 := by
          rw [vectorDiv_eq_sum_fderiv ((contDiff_slice hu t).differentiable (by simp) x)]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hi : (fun y ↦ u t y i) =ᶠ[𝓝 x] 0 := h0.mono fun y hy ↦ by simp [hy]
          rw [hi.fderiv_eq]; simp
        simp [hdiv0])
  have hint_el : Integrable (fun x ↦ a ^ 2 * gradNormSq (u t) x +
      (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2) volume := hint_grad.add hint_div
  have hint_inn : Integrable (fun x ↦ ⟪u t x, timeDeriv u t x⟫_ℝ) volume :=
    ((contDiff_slice hu t).continuous.inner
      (contDiff_slice hvel_cd t).continuous).integrable_of_hasCompactSupport
      (hut_cs.mono' fun x hx ↦ by
        by_contra hxn; apply hx
        have h0 : u t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
        simp [h0.self_of_nhds])
  have hint_Vinn : Integrable (fun x ↦ V x * ⟪u t x, timeDeriv u t x⟫_ℝ) volume :=
    (hV_cd.continuous.mul ((contDiff_slice hu t).continuous.inner
      (contDiff_slice hvel_cd t).continuous)).integrable_of_hasCompactSupport
      (hut_cs.mono' fun x hx ↦ by
        by_contra hxn; apply hx
        have h0 : u t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
        simp [h0.self_of_nhds])
  have hE_exp : elasticEnergy a b u t = (1 / 2 : ℝ) * ((∫ x, ‖timeDeriv u t x‖ ^ 2) +
      ∫ x, (a ^ 2 * gradNormSq (u t) x + (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2)) := by
    rw [elasticEnergy_def]
    have hsplit : (fun x ↦ elasticEnergyDensity a b (u t) (timeDeriv u t) x) =
        fun x ↦ (1 / 2 : ℝ) * (‖timeDeriv u t x‖ ^ 2 +
          (a ^ 2 * gradNormSq (u t) x + (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2)) := by
      ext x; rw [elasticEnergyDensity_def]; ring
    rw [hsplit, integral_const_mul, integral_add hint_vel hint_el]
  have hI_exp : (∫ x, (‖timeDeriv u t x‖ ^ 2 - (a ^ 2 * gradNormSq (u t) x +
      (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2 + V x * ⟪u t x, timeDeriv u t x⟫_ℝ))) =
      (∫ x, ‖timeDeriv u t x‖ ^ 2) -
        (∫ x, (a ^ 2 * gradNormSq (u t) x + (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2)) -
        ∫ x, V x * ⟪u t x, timeDeriv u t x⟫_ℝ := by
    have hint1_sub_el : Integrable
        (fun x ↦ ‖timeDeriv u t x‖ ^ 2 -
          (a ^ 2 * gradNormSq (u t) x + (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2)) volume :=
      hint_vel.sub hint_el
    have heq : (fun x ↦ ‖timeDeriv u t x‖ ^ 2 - (a ^ 2 * gradNormSq (u t) x +
        (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2 + V x * ⟪u t x, timeDeriv u t x⟫_ℝ)) =
        fun x ↦ (‖timeDeriv u t x‖ ^ 2 - (a ^ 2 * gradNormSq (u t) x +
          (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2)) - V x * ⟪u t x, timeDeriv u t x⟫_ℝ := by
      ext x; ring
    rw [heq, integral_sub hint1_sub_el hint_Vinn, integral_sub hint_vel hint_el]
  have hVu_exp : (∫ x, 2 * V x * ⟪u t x, timeDeriv u t x⟫_ℝ) =
      2 * ∫ x, V x * ⟪u t x, timeDeriv u t x⟫_ℝ := by
    have heq : (fun x ↦ 2 * V x * ⟪u t x, timeDeriv u t x⟫_ℝ) =
        fun x ↦ 2 * (V x * ⟪u t x, timeDeriv u t x⟫_ℝ) := by ext x; ring
    rw [heq, integral_const_mul]
  have hu2_exp : (∫ x, 2 * (1 : ℝ) * ⟪u t x, timeDeriv u t x⟫_ℝ) =
      2 * ∫ x, ⟪u t x, timeDeriv u t x⟫_ℝ := by
    have heq : (fun x ↦ 2 * (1 : ℝ) * ⟪u t x, timeDeriv u t x⟫_ℝ) =
        fun x ↦ 2 * ⟪u t x, timeDeriv u t x⟫_ℝ := by ext x; ring
    rw [heq, integral_const_mul]
  have hint_1a : Integrable
      (fun x ↦ 2 * f t * (V x * ‖timeDeriv u t x‖ ^ 2) - deriv f t * ‖timeDeriv u t x‖ ^ 2)
      volume :=
    (hint_Vvel.const_mul (2 * f t)).sub (hint_vel.const_mul (deriv f t))
  have hint_1b : Integrable
      (fun x ↦ (2 * f t * (V x * ‖timeDeriv u t x‖ ^ 2) - deriv f t * ‖timeDeriv u t x‖ ^ 2) -
        2 * g t * ‖timeDeriv u t x‖ ^ 2) volume :=
    hint_1a.sub (hint_vel.const_mul (2 * g t))
  have hF_exp : multiplierDissipation a b V f g u t =
      (1 / 2 : ℝ) * ((2 * f t * (∫ x, V x * ‖timeDeriv u t x‖ ^ 2) -
        deriv f t * (∫ x, ‖timeDeriv u t x‖ ^ 2) - 2 * g t * (∫ x, ‖timeDeriv u t x‖ ^ 2)) +
        (2 * g t - deriv f t) * (∫ x, (a ^ 2 * gradNormSq (u t) x +
          (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2))) +
      (1 / 2 : ℝ) * (deriv (deriv g) t * (∫ x, ‖u t x‖ ^ 2) -
        deriv g t * (∫ x, V x * ‖u t x‖ ^ 2)) := by
    simp only [multiplierDissipation]
    have h1 : (fun x ↦ (2 * V x * f t - deriv f t - 2 * g t) * ‖timeDeriv u t x‖ ^ 2 +
        (2 * g t - deriv f t) * (a ^ 2 * gradNormSq (u t) x +
          (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2)) =
        fun x ↦ ((2 * f t * (V x * ‖timeDeriv u t x‖ ^ 2) -
          deriv f t * ‖timeDeriv u t x‖ ^ 2) - 2 * g t * ‖timeDeriv u t x‖ ^ 2) +
          (2 * g t - deriv f t) * (a ^ 2 * gradNormSq (u t) x +
            (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2) := by ext x; ring
    have h2 : (fun x ↦ (deriv (deriv g) t - V x * deriv g t) * ‖u t x‖ ^ 2) =
        fun x ↦ deriv (deriv g) t * ‖u t x‖ ^ 2 - deriv g t * (V x * ‖u t x‖ ^ 2) := by
      ext x; ring
    rw [h1, h2, integral_add hint_1b (hint_el.const_mul (2 * g t - deriv f t)),
      integral_sub hint_1a (hint_vel.const_mul (2 * g t)),
      integral_sub (hint_Vvel.const_mul (2 * f t)) (hint_vel.const_mul (deriv f t)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub (hint_u2.const_mul _) (hint_Vu.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hE_exp, hI_exp, hVu_exp, hu2_exp, hF_exp]
  ring

/-- **Lemma 2.2 (`\label{lema2}`, `(2.5)` `\label{ike1}`).** Under conditions `(i)` and `(ii)` on
`propagationBall b L t` for `t ≥ t₀ ≥ 0`, the derivative of `f(t)E_u(t) + g(t) ∫ u · u_t dx` is
bounded above by `(1/2) ∫ [V(x) g_t - g_{tt}] |u|^2 dx + (d/dt) ∫ [g_t - V(x) g](|u|^2/2) dx`. -/
theorem lemma_2_2 {a b L t₀ : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht₀ : 0 ≤ t₀)
    {V : E2 → ℝ} (hV_cd : ContDiff ℝ ∞ V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi (-1))) (hg : ContDiffOn ℝ ∞ g (Ioi (-1)))
    (h_cond_i : ∀ t ≥ t₀, ∀ x ∈ propagationBall b L t,
      0 ≤ 2 * f t * V x - deriv f t - 2 * g t)
    (h_cond_ii : ∀ t ≥ t₀, 0 ≤ 2 * g t - deriv f t)
    {t : ℝ} (ht : t₀ ≤ t) :
    deriv (fun s ↦ f s * elasticEnergy a b u s + g s * ∫ x, ⟪u s x, timeDeriv u s x⟫_ℝ) t ≤
      ((1 / 2 : ℝ) * ∫ x, (V x * deriv g t - deriv (deriv g) t) * ‖u t x‖ ^ 2) +
        deriv (fun s ↦ (1 / 2 : ℝ) * ∫ x, (deriv g s - V x * g s) * ‖u s x‖ ^ 2) t := by
  have ht_nonneg : 0 ≤ t := ht₀.trans ht
  have ht_Ioi : t ∈ Ioi (-1 : ℝ) := mem_Ioi.mpr (by linarith)
  have h_all := lemma_2_1 ha hab hV_cd hV_nonneg hcauchy hsupp hf hg ht_nonneg
  let A : ℝ → ℝ := fun s ↦ f s * elasticEnergy a b u s + g s * ∫ x, ⟪u s x, timeDeriv u s x⟫_ℝ
  let B : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ∫ x, (deriv g s - V x * g s) * ‖u s x‖ ^ 2
  have hB_eq : B = fun s ↦ (1 / 2 : ℝ) *
      (deriv g s * (∫ x, ‖u s x‖ ^ 2) - g s * (∫ x, V x * ‖u s x‖ ^ 2)) := by
    ext s
    have hVi := integrable_mul_norm_sq_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
      hV_cd.continuous s
    have hui : Integrable (fun x ↦ ‖u s x‖ ^ 2) volume := by
      simpa using integrable_mul_norm_sq_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
        (w := fun _ ↦ (1 : ℝ)) continuous_const s
    have h1 : (fun x ↦ (deriv g s - V x * g s) * ‖u s x‖ ^ 2) =
        fun x ↦ deriv g s * ‖u s x‖ ^ 2 - g s * (V x * ‖u s x‖ ^ 2) := by ext x; ring
    dsimp only [B]
    rw [h1, integral_sub (hui.const_mul _) (hVi.const_mul _),
      integral_const_mul, integral_const_mul]
  have hB_diff : DifferentiableAt ℝ B t := by
    have hVu := hasDerivAt_integral_weighted_norm_sq ha hab hV_cd.continuous hV_nonneg
      hcauchy hsupp hV_cd ht_nonneg
    have hu2 := hasDerivAt_integral_weighted_norm_sq ha hab hV_cd.continuous hV_nonneg
      hcauchy hsupp (w := fun _ ↦ (1 : ℝ)) contDiff_const ht_nonneg
    simp only [one_mul] at hu2
    have hg_at : ContDiffAt ℝ ∞ g t := (hg t ht_Ioi).contDiffAt (Ioi_mem_nhds ht_Ioi)
    have hg'_at : ContDiffAt ℝ ∞ (deriv g) t :=
      ((hg.deriv_of_isOpen isOpen_Ioi (by simp)) t ht_Ioi).contDiffAt (Ioi_mem_nhds ht_Ioi)
    rw [hB_eq]
    exact (((hg'_at.differentiableAt (by simp)).hasDerivAt.mul hu2).sub
      ((hg_at.differentiableAt (by simp)).hasDerivAt.mul hVu)).const_mul (1 / 2 : ℝ)
      |>.differentiableAt
  have h_split : multiplierEnergy a b V f g u = fun s ↦ A s - B s := by
    rw [multiplierEnergy_eq_sub ha hab hV_cd.continuous hV_nonneg hcauchy hsupp f g, hB_eq]
  have hA_diff : DifferentiableAt ℝ A t := by
    have hsub : DifferentiableAt ℝ (fun s ↦ A s - B s) t := h_split ▸ h_all.differentiableAt
    convert hsub.add hB_diff using 1; ext s; simp only [Pi.add_apply]; ring
  have hderiv_rel : deriv A t - deriv B t = -multiplierDissipation a b V f g u t := by
    have h1 : deriv (fun s ↦ A s - B s) t = deriv A t - deriv B t :=
      (hA_diff.hasDerivAt.sub hB_diff.hasDerivAt).deriv
    rw [← h1, ← h_split, h_all.deriv]
  have hF_lb : (1 / 2 : ℝ) * ∫ x, (deriv (deriv g) t - V x * deriv g t) * ‖u t x‖ ^ 2 ≤
      multiplierDissipation a b V f g u t := by
    have hF_def : multiplierDissipation a b V f g u t =
        ((1 / 2 : ℝ) * (∫ x, ((2 * V x * f t - deriv f t - 2 * g t) * ‖timeDeriv u t x‖ ^ 2 +
          (2 * g t - deriv f t) * (a ^ 2 * gradNormSq (u t) x +
            (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2)))) +
        (1 / 2 : ℝ) * ∫ x, (deriv (deriv g) t - V x * deriv g t) * ‖u t x‖ ^ 2 := rfl
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (∫ x, ((2 * V x * f t - deriv f t - 2 * g t) *
        ‖timeDeriv u t x‖ ^ 2 + (2 * g t - deriv f t) * (a ^ 2 * gradNormSq (u t) x +
          (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2))) := by
      refine mul_nonneg (by norm_num) (integral_nonneg (f := fun x ↦ _) fun x ↦ ?_)
      have hterm1 : 0 ≤ (2 * V x * f t - deriv f t - 2 * g t) * ‖timeDeriv u t x‖ ^ 2 := by
        by_cases hx : x ∈ propagationBall b L t
        · have hc := h_cond_i t ht x hx
          exact mul_nonneg (by linarith) (sq_nonneg _)
        · rw [mem_propagationBall_iff, not_le] at hx
          have hb : 0 < b := lt_of_lt_of_le ha hab
          have hev : (fun r ↦ u r x) =ᶠ[𝓝 t] 0 := by
            have hopen : IsOpen {r : ℝ | L + b * r < ‖x‖} :=
              isOpen_lt (continuous_const.add (continuous_const.mul continuous_id)) continuous_const
            by_cases ht_pos : 0 < t
            · filter_upwards [hopen.mem_nhds hx, Ioi_mem_nhds ht_pos] with r hr hr0
              exact finite_propagation_speed ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
                hr0.le hr
            · have ht0 : t = 0 := le_antisymm (not_lt.mp ht_pos) ht_nonneg
              have hLx : L < ‖x‖ := by rw [ht0, mul_zero, add_zero] at hx; exact hx
              let δ := (‖x‖ - L) / (2 * b)
              have hδ : 0 < δ := by positivity
              filter_upwards [Ioo_mem_nhds (by linarith : -δ < t) (by linarith : t < δ)] with r hr
              have hr_abs : |r| < δ := abs_lt.mpr hr
              have hrb : b * |r| + L < ‖x‖ := by
                have h1 : b * |r| ≤ b * δ := mul_le_mul_of_nonneg_left hr_abs.le hb.le
                have h2 : b * δ = (‖x‖ - L) / 2 := by dsimp only [δ]; field_simp [hb.ne']
                linarith
              exact eq_zero_of_lt_norm ha hab hV_cd.continuous hV_nonneg hcauchy
                (fun _ hy ↦ hsupp.vanish hy) hrb
          have hv0 : timeDeriv u t x = 0 := by rw [timeDeriv_def, hev.deriv_eq]; simp
          simp [hv0]
      have hterm2 : 0 ≤ (2 * g t - deriv f t) * (a ^ 2 * gradNormSq (u t) x +
          (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2) := by
        have hba : 0 ≤ b ^ 2 - a ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hab)
        have hg := gradNormSq_nonneg (u t) x
        have hdiv : 0 ≤ (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2 := by positivity
        have ha2 : 0 ≤ a ^ 2 * gradNormSq (u t) x := by positivity
        exact mul_nonneg (h_cond_ii t ht) (by linarith)
      exact add_nonneg hterm1 hterm2
    linarith [hF_def, hnonneg]
  have hneg_int : -(∫ x, (deriv (deriv g) t - V x * deriv g t) * ‖u t x‖ ^ 2) =
      ∫ x, (V x * deriv g t - deriv (deriv g) t) * ‖u t x‖ ^ 2 := by
    rw [← integral_neg]; congr 1; ext x; ring
  change deriv A t ≤ ((1 / 2 : ℝ) * ∫ x, (V x * deriv g t - deriv (deriv g) t) * ‖u t x‖ ^ 2) +
    deriv B t
  linarith [hderiv_rel, hF_lb, hneg_int]

/-- Initial energy constant `C(t₀)` at `t = t₀` defined in `(2.7)`. -/
def lemma23Const (a b : ℝ) (V : E2 → ℝ) (f g : ℝ → ℝ) (u : ℝ → E2 → E2) (t₀ : ℝ) : ℝ :=
  f t₀ * elasticEnergy a b u t₀ + g t₀ * (∫ x, |⟪u t₀ x, timeDeriv u t₀ x⟫_ℝ|) +
    (1 / 2 : ℝ) * ∫ x, |deriv g t₀ - V x * g t₀| * ‖u t₀ x‖ ^ 2

/-- **Lemma 2.3 (`\label{lema3}`, `(2.6)` `\label{ike2}`).** Under hypotheses `(i)`–`(v)` for
`t ≥ t₀ ≥ 0`, integrating `(2.5)` over `[t₀, t]` yields the weighted energy bound `(2.6)`. -/
theorem lemma_2_3 {a b L V₀ C₁ C₂ C₃ t₀ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hV₀ : 0 < V₀) (ht₀ : 0 ≤ t₀)
    {V : E2 → ℝ} (hV_cd : ContDiff ℝ ∞ V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : HasInitialSupportRadius L u₀ u₁)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi (-1))) (hg : ContDiffOn ℝ ∞ g (Ioi (-1)))
    (hg_nonneg : 0 ≤ g t₀)
    (h_cond_i : ∀ t ≥ t₀, ∀ x ∈ propagationBall b L t,
      0 ≤ 2 * f t * V x - deriv f t - 2 * g t)
    (h_cond_ii : ∀ t ≥ t₀, 0 ≤ 2 * g t - deriv f t)
    (h_cond_iii : ∀ t ≥ t₀, -deriv (deriv g) t ≤ C₁ / (1 + t))
    (h_cond_iv : ∀ t ≥ t₀, deriv g t ≤ C₂)
    (h_cond_v : ∀ t ≥ t₀, ∀ x, deriv g t - V x * g t ≤ C₃)
    {t : ℝ} (ht : t₀ ≤ t) :
    f t * elasticEnergy a b u t + g t * ∫ x, ⟪u t x, timeDeriv u t x⟫_ℝ ≤
      lemma23Const a b V f g u t₀ +
        ((C₃ / 2) * ∫ x, ‖u t x‖ ^ 2) +
        ((C₂ / 2) * ∫ s in t₀..t, ∫ x, V x * ‖u s x‖ ^ 2) +
        (C₁ / (2 * V₀)) * ∫ s in t₀..t, ∫ x, (V₀ / (1 + s)) * ‖u s x‖ ^ 2 := by
  have hu := hcauchy.toSolution.contDiff
  have hvel_cd := contDiff_uncurry_timeDeriv hu
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hIcc_Ioi : Icc t₀ t ⊆ Ioi (-1 : ℝ) := fun s hs ↦ mem_Ioi.mpr (by linarith [ht₀, hs.1])
  have hf'_on : ContDiffOn ℝ ∞ (deriv f) (Ioi (-1)) := hf.deriv_of_isOpen isOpen_Ioi (by simp)
  have hg'_on : ContDiffOn ℝ ∞ (deriv g) (Ioi (-1)) := hg.deriv_of_isOpen isOpen_Ioi (by simp)
  have hg''_on : ContDiffOn ℝ ∞ (deriv (deriv g)) (Ioi (-1)) :=
    hg'_on.deriv_of_isOpen isOpen_Ioi (by simp)
  have hVus_cont : ContinuousOn (fun s ↦ ∫ x, V x * ‖u s x‖ ^ 2) (Icc t₀ t) :=
    continuousOn_integral_mul_norm_sq ha hab hV_cd.continuous hV_nonneg hcauchy hsupp hV_cd ht₀
  have hu2s_cont : ContinuousOn (fun s ↦ ∫ x, ‖u s x‖ ^ 2) (Icc t₀ t) := by
    simpa using continuousOn_integral_mul_norm_sq ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
      (w := fun _ ↦ (1 : ℝ)) contDiff_const ht₀
  have hvel_supp : ∀ s ∈ Ioo (t₀ - 1) (t + 1), ∀ x,
      x ∉ Metric.closedBall (0 : E2) (L + b * (|t| + 2)) → timeDeriv u s x = 0 := by
    intro s hs x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have : |s| ≤ |t| + 2 := abs_le.mpr ⟨by linarith [ht₀, hs.1, abs_nonneg t],
      by linarith [hs.2, le_abs_self t]⟩
    have hev : (fun r ↦ u r x) =ᶠ[𝓝 s] 0 := by
      filter_upwards [(isOpen_lt ((continuous_const.mul continuous_abs).add continuous_const)
        continuous_const).mem_nhds (by nlinarith : b * |s| + L < ‖x‖)] with r hr
      exact eq_zero_of_lt_norm ha hab hV_cd.continuous hV_nonneg hcauchy
        (fun _ hz ↦ hsupp.vanish hz) hr
    rw [timeDeriv_def, hev.deriv_eq]; simp
  have hu_supp : ∀ s ∈ Ioo (t₀ - 1) (t + 1), ∀ x,
      x ∉ Metric.closedBall (0 : E2) (L + b * (|t| + 2)) → u s x = 0 := by
    intro s hs x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have : |s| ≤ |t| + 2 := abs_le.mpr ⟨by linarith [ht₀, hs.1, abs_nonneg t],
      by linarith [hs.2, le_abs_self t]⟩
    exact eq_zero_of_lt_norm ha hab hV_cd.continuous hV_nonneg hcauchy
      (fun _ hz ↦ hsupp.vanish hz) (by nlinarith)
  let A : ℝ → ℝ := fun s ↦ f s * elasticEnergy a b u s + g s * ∫ x, ⟪u s x, timeDeriv u s x⟫_ℝ
  let B : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ∫ x, (deriv g s - V x * g s) * ‖u s x‖ ^ 2
  let Q : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ∫ x, (V x * deriv g s - deriv (deriv g) s) * ‖u s x‖ ^ 2
  have hB_eq : B = fun s ↦ (1 / 2 : ℝ) *
      (deriv g s * (∫ x, ‖u s x‖ ^ 2) - g s * (∫ x, V x * ‖u s x‖ ^ 2)) := by
    ext s
    have hVi := integrable_mul_norm_sq_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
      hV_cd.continuous s
    have hui : Integrable (fun x ↦ ‖u s x‖ ^ 2) volume := by
      simpa using integrable_mul_norm_sq_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
        (w := fun _ ↦ (1 : ℝ)) continuous_const s
    have h1 : (fun x ↦ (deriv g s - V x * g s) * ‖u s x‖ ^ 2) =
        fun x ↦ deriv g s * ‖u s x‖ ^ 2 - g s * (V x * ‖u s x‖ ^ 2) := by ext x; ring
    dsimp only [B]
    rw [h1, integral_sub (hui.const_mul _) (hVi.const_mul _),
      integral_const_mul, integral_const_mul]
  have h_split : multiplierEnergy a b V f g u = fun r ↦ A r - B r := by
    rw [multiplierEnergy_eq_sub ha hab hV_cd.continuous hV_nonneg hcauchy hsupp f g, hB_eq]
  have h_diff_AB : ∀ s ∈ Icc t₀ t, HasDerivAt (fun r ↦ A r - B r)
      (-multiplierDissipation a b V f g u s) s := fun s hs ↦ by
    rw [← h_split]; exact lemma_2_1 ha hab hV_cd hV_nonneg hcauchy hsupp hf hg (ht₀.trans hs.1)
  have h_cont_F : ContinuousOn (fun s ↦ -multiplierDissipation a b V f g u s) (Icc t₀ t) := by
    have hvel_sq_cd : ContDiff ℝ 1 (Function.uncurry fun s x ↦ ‖timeDeriv u s x‖ ^ 2) := by
      have heq : (Function.uncurry fun s x ↦ ‖timeDeriv u s x‖ ^ 2) =
          fun q : ℝ × E2 ↦ ⟪timeDeriv u q.1 q.2, timeDeriv u q.1 q.2⟫_ℝ := by
        ext ⟨s, x⟩; simp
      rw [heq]; exact (hvel_cd.inner ℝ hvel_cd).of_le (by simp)
    have hvel_sq_cont : ContinuousOn (fun s ↦ ∫ x, ‖timeDeriv u s x‖ ^ 2) (Icc t₀ t) :=
      continuousOn_integral_of_support hvel_sq_cd (R := L + b * (|t| + 2)) fun s hs x hx ↦ by
        by_contra hnot; exact hx (by simp [hvel_supp s hs x hnot])
    have hVvel_cd : ContDiff ℝ 1 (Function.uncurry fun s x ↦ V x * ‖timeDeriv u s x‖ ^ 2) := by
      have heq : (Function.uncurry fun s x ↦ V x * ‖timeDeriv u s x‖ ^ 2) =
          fun q : ℝ × E2 ↦ V q.2 * ⟪timeDeriv u q.1 q.2, timeDeriv u q.1 q.2⟫_ℝ := by
        ext ⟨s, x⟩; simp
      rw [heq]; exact ((hV_cd.comp contDiff_snd).mul (hvel_cd.inner ℝ hvel_cd)).of_le (by simp)
    have hVvel_cont : ContinuousOn (fun s ↦ ∫ x, V x * ‖timeDeriv u s x‖ ^ 2) (Icc t₀ t) :=
      continuousOn_integral_of_support hVvel_cd (R := L + b * (|t| + 2)) fun s hs x hx ↦ by
        by_contra hnot; exact hx (by simp [hvel_supp s hs x hnot])
    have hel_cd : ContDiff ℝ 1 (Function.uncurry fun s x ↦
        a ^ 2 * gradNormSq (u s) x + (b ^ 2 - a ^ 2) * vectorDiv (u s) x ^ 2) := by
      have heq : (Function.uncurry fun s x ↦
          a ^ 2 * gradNormSq (u s) x + (b ^ 2 - a ^ 2) * vectorDiv (u s) x ^ 2) =
          fun q : ℝ × E2 ↦ a ^ 2 * gradNormSq (u q.1) q.2 +
            (b ^ 2 - a ^ 2) * vectorDiv (u q.1) q.2 ^ 2 := rfl
      rw [heq]
      exact ((contDiff_const.mul (contDiff_uncurry_gradNormSq hu)).add
        (contDiff_const.mul ((contDiff_uncurry_vectorDiv hu).pow 2))).of_le (by simp)
    have hel_cont : ContinuousOn (fun s ↦ ∫ x, a ^ 2 * gradNormSq (u s) x +
        (b ^ 2 - a ^ 2) * vectorDiv (u s) x ^ 2) (Icc t₀ t) :=
      continuousOn_integral_of_support hel_cd (R := L + b * (|t| + 2)) fun s hs x hx ↦ by
        by_contra hnot
        have hnot_ball : x ∉ Metric.closedBall (0 : E2) (L + b * (|t| + 2)) := hnot
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot_ball
        have : |s| ≤ |t| + 2 := abs_le.mpr ⟨by linarith [ht₀, hs.1, abs_nonneg t],
          by linarith [hs.2, le_abs_self t]⟩
        have hs_bd : b * |s| + L < ‖x‖ := by nlinarith
        have hev : (fun y ↦ u s y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hs_bd] with y hy
          exact eq_zero_of_lt_norm ha hab hV_cd.continuous hV_nonneg hcauchy
            (fun _ hz ↦ hsupp.vanish hz) hy
        have hgrad0 : gradNormSq (u s) x = 0 := (gradNormSq_eq_zero_iff (u s) x).mpr fun i ↦ by
          have hi : (fun y ↦ u s y i) =ᶠ[𝓝 x] 0 := hev.mono fun y hy ↦ by simp [hy]
          rw [gradient, hi.fderiv_eq]; simp
        have hdiv0 : vectorDiv (u s) x = 0 := by
          rw [vectorDiv_eq_sum_fderiv ((contDiff_slice hu s).differentiable (by simp) x)]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hi : (fun y ↦ u s y i) =ᶠ[𝓝 x] 0 := hev.mono fun y hy ↦ by simp [hy]
          rw [hi.fderiv_eq]; simp
        exact hx (by simp [hgrad0, hdiv0])
    have hF_eq : ∀ s ∈ Icc t₀ t, -multiplierDissipation a b V f g u s =
        -(((1 / 2 : ℝ) * (((2 * f s * (∫ x, V x * ‖timeDeriv u s x‖ ^ 2) -
          deriv f s * (∫ x, ‖timeDeriv u s x‖ ^ 2)) - 2 * g s * (∫ x, ‖timeDeriv u s x‖ ^ 2)) +
          (2 * g s - deriv f s) * (∫ x, a ^ 2 * gradNormSq (u s) x +
            (b ^ 2 - a ^ 2) * vectorDiv (u s) x ^ 2))) +
          (1 / 2 : ℝ) * (deriv (deriv g) s * (∫ x, ‖u s x‖ ^ 2) -
            deriv g s * (∫ x, V x * ‖u s x‖ ^ 2))) := by
      intro s _
      have hv_cs : HasCompactSupport (timeDeriv u s) :=
        HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall 0 (L + b * (|t| + 2))) fun x hx ↦ by
          by_contra hnot; exact hx (hvel_supp s ⟨by linarith [‹s ∈ Icc t₀ t›.1],
            by linarith [‹s ∈ Icc t₀ t›.2]⟩ x hnot)
      have hint_vel : Integrable (fun x ↦ ‖timeDeriv u s x‖ ^ 2) volume :=
        ((contDiff_slice hvel_cd s).continuous.norm.pow 2).integrable_of_hasCompactSupport
          (hv_cs.mono' fun x hx ↦ by
            by_contra hxn; apply hx
            have h0 : timeDeriv u s =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
            simp [h0.self_of_nhds])
      have hint_Vvel : Integrable (fun x ↦ V x * ‖timeDeriv u s x‖ ^ 2) volume :=
        (hV_cd.continuous.mul
          ((contDiff_slice hvel_cd s).continuous.norm.pow 2)).integrable_of_hasCompactSupport
          (hv_cs.mono' fun x hx ↦ by
            by_contra hxn; apply hx
            have h0 : timeDeriv u s =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
            simp [h0.self_of_nhds])
      have hut_cs := hasCompactSupport_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp s
      have hint_grad : Integrable (fun x ↦ a ^ 2 * gradNormSq (u s) x) volume :=
        (continuous_const.mul (contDiff_gradNormSq (contDiff_slice hu
          s)).continuous).integrable_of_hasCompactSupport
          (hut_cs.mono' fun x hx ↦ by
            by_contra hxn; apply hx
            have h0 : u s =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
            have hgrad0 : gradNormSq (u s) x = 0 := (gradNormSq_eq_zero_iff (u s) x).mpr fun i ↦ by
              have hi : (fun y ↦ u s y i) =ᶠ[𝓝 x] 0 := h0.mono fun y hy ↦ by simp [hy]
              rw [gradient, hi.fderiv_eq]; simp
            simp [hgrad0])
      have hint_div : Integrable (fun x ↦ (b ^ 2 - a ^ 2) * vectorDiv (u s) x ^ 2) volume :=
        (continuous_const.mul
          ((contDiff_vectorDiv (contDiff_slice hu s)).continuous.pow
            2)).integrable_of_hasCompactSupport
          (hut_cs.mono' fun x hx ↦ by
            by_contra hxn; apply hx
            have h0 : u s =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
            have hdiv0 : vectorDiv (u s) x = 0 := by
              rw [vectorDiv_eq_sum_fderiv ((contDiff_slice hu s).differentiable (by simp) x)]
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              have hi : (fun y ↦ u s y i) =ᶠ[𝓝 x] 0 := h0.mono fun y hy ↦ by simp [hy]
              rw [hi.fderiv_eq]; simp
            simp [hdiv0])
      have hint_el : Integrable
          (fun x ↦ a ^ 2 * gradNormSq (u s) x + (b ^ 2 - a ^ 2) * vectorDiv (u s) x ^ 2) volume :=
        hint_grad.add hint_div
      have hint_1a : Integrable
          (fun x ↦ 2 * f s * (V x * ‖timeDeriv u s x‖ ^ 2) - deriv f s * ‖timeDeriv u s x‖ ^ 2)
          volume :=
        (hint_Vvel.const_mul (2 * f s)).sub (hint_vel.const_mul (deriv f s))
      have hint_1 : Integrable
          (fun x ↦ (2 * f s * (V x * ‖timeDeriv u s x‖ ^ 2) - deriv f s * ‖timeDeriv u s x‖ ^ 2) -
            2 * g s * ‖timeDeriv u s x‖ ^ 2) volume :=
        hint_1a.sub (hint_vel.const_mul (2 * g s))
      have hint_Vi := integrable_mul_norm_sq_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
        hV_cd.continuous s
      have hint_u2 : Integrable (fun x ↦ ‖u s x‖ ^ 2) volume := by
        simpa using integrable_mul_norm_sq_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
          (w := fun _ ↦ (1 : ℝ)) continuous_const s
      dsimp only [multiplierDissipation]
      have h1 : ∀ x, (2 * V x * f s - deriv f s - 2 * g s) * ‖timeDeriv u s x‖ ^ 2 +
          (2 * g s - deriv f s) * (a ^ 2 * gradNormSq (u s) x +
            (b ^ 2 - a ^ 2) * vectorDiv (u s) x ^ 2) =
          ((2 * f s * (V x * ‖timeDeriv u s x‖ ^ 2) -
            deriv f s * ‖timeDeriv u s x‖ ^ 2) - 2 * g s * ‖timeDeriv u s x‖ ^ 2) +
            (2 * g s - deriv f s) * (a ^ 2 * gradNormSq (u s) x +
              (b ^ 2 - a ^ 2) * vectorDiv (u s) x ^ 2) := fun x ↦ by ring
      have h2 : ∀ x, (deriv (deriv g) s - V x * deriv g s) * ‖u s x‖ ^ 2 =
          deriv (deriv g) s * ‖u s x‖ ^ 2 - deriv g s * (V x * ‖u s x‖ ^ 2) := fun x ↦ by ring
      simp_rw [h1, h2]
      rw [integral_add hint_1 (hint_el.const_mul (2 * g s - deriv f s)),
        integral_sub hint_1a (hint_vel.const_mul (2 * g s)),
        integral_sub (hint_Vvel.const_mul (2 * f s)) (hint_vel.const_mul (deriv f s)),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_sub (hint_u2.const_mul _) (hint_Vi.const_mul _),
        integral_const_mul, integral_const_mul]
    have hf_c : ContinuousOn f (Icc t₀ t) := hf.continuousOn.mono hIcc_Ioi
    have hf'_c : ContinuousOn (deriv f) (Icc t₀ t) := hf'_on.continuousOn.mono hIcc_Ioi
    have hg_c : ContinuousOn g (Icc t₀ t) := hg.continuousOn.mono hIcc_Ioi
    have hg'_c : ContinuousOn (deriv g) (Icc t₀ t) := hg'_on.continuousOn.mono hIcc_Ioi
    have hg''_c : ContinuousOn (deriv (deriv g)) (Icc t₀ t) := hg''_on.continuousOn.mono hIcc_Ioi
    refine ContinuousOn.congr (ContinuousOn.neg (ContinuousOn.add
      (continuousOn_const.mul (ContinuousOn.add
        ((((continuousOn_const.mul hf_c).mul hVvel_cont).sub (hf'_c.mul hvel_sq_cont)).sub
          ((continuousOn_const.mul hg_c).mul hvel_sq_cont))
        (((continuousOn_const.mul hg_c).sub hf'_c).mul hel_cont)))
      (continuousOn_const.mul ((hg''_c.mul hu2s_cont).sub (hg'_c.mul hVus_cont))))) hF_eq
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (DifferentiableOn.continuousOn fun s hs ↦ (h_diff_AB s
      hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ h_diff_AB s (Ioo_subset_Icc_self hs))
    (h_cont_F.intervalIntegrable_of_Icc ht)
  have hB_cont : ContinuousOn B (Icc t₀ t) := by
    rw [hB_eq]
    exact continuousOn_const.mul
      (((hg'_on.continuousOn.mono hIcc_Ioi).mul hu2s_cont).sub
        ((hg.continuousOn.mono hIcc_Ioi).mul hVus_cont))
  have hB_hasDeriv : ∀ s ∈ Icc t₀ t, HasDerivAt B
      ((1 / 2 : ℝ) * ((deriv (deriv g) s * (∫ x, ‖u s x‖ ^ 2) +
          deriv g s * (∫ x, 2 * (1 : ℝ) * ⟪u s x, timeDeriv u s x⟫_ℝ)) -
        (deriv g s * (∫ x, V x * ‖u s x‖ ^ 2) +
          g s * (∫ x, 2 * V x * ⟪u s x, timeDeriv u s x⟫_ℝ)))) s := by
    intro s hs
    have hs_nonneg : 0 ≤ s := ht₀.trans hs.1
    have hs_Ioi : s ∈ Ioi (-1 : ℝ) := hIcc_Ioi hs
    have hVu := hasDerivAt_integral_weighted_norm_sq ha hab hV_cd.continuous hV_nonneg
      hcauchy hsupp hV_cd hs_nonneg
    have hu2 := hasDerivAt_integral_weighted_norm_sq ha hab hV_cd.continuous hV_nonneg
      hcauchy hsupp (w := fun _ ↦ (1 : ℝ)) contDiff_const hs_nonneg
    simp only [one_mul] at hu2
    have hg_d := ((hg s hs_Ioi).contDiffAt (Ioi_mem_nhds hs_Ioi)).differentiableAt
      (by simp) |>.hasDerivAt
    have hg'_d := ((hg'_on s hs_Ioi).contDiffAt (Ioi_mem_nhds hs_Ioi)).differentiableAt
      (by simp) |>.hasDerivAt
    rw [hB_eq]
    exact (((hg'_d.mul hu2).sub (hg_d.mul hVu)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hB_diff_all : ∀ s ∈ Icc t₀ t, HasDerivAt B (deriv B s) s := fun s hs ↦ by
    have h := hB_hasDeriv s hs; rwa [h.deriv]
  have hB_deriv_cont : ContinuousOn (deriv B) (Icc t₀ t) := by
    have h2inn_cd : ContDiff ℝ 1 (Function.uncurry fun s x ↦ 2 * (1 : ℝ) * ⟪u s x, timeDeriv u
      s x⟫_ℝ) := by
      have heq : (Function.uncurry fun s x ↦ 2 * (1 : ℝ) * ⟪u s x, timeDeriv u s x⟫_ℝ) =
          fun q : ℝ × E2 ↦ 2 * (1 : ℝ) * ⟪u q.1 q.2, timeDeriv u q.1 q.2⟫_ℝ := rfl
      rw [heq]; exact (contDiff_const.mul (hu.inner ℝ hvel_cd)).of_le (by simp)
    have h2inn_cont : ContinuousOn (fun s ↦ ∫ x, 2 * (1 : ℝ) * ⟪u s x, timeDeriv u s x⟫_ℝ) (Icc
      t₀ t) :=
      continuousOn_integral_of_support h2inn_cd (R := L + b * (|t| + 2)) fun s hs x hx ↦ by
        by_contra hnot; exact hx (by simp [hu_supp s hs x hnot])
    have h2Vinn_cd : ContDiff ℝ 1 (Function.uncurry fun s x ↦ 2 * V x * ⟪u s x, timeDeriv u s
      x⟫_ℝ) := by
      have heq : (Function.uncurry fun s x ↦ 2 * V x * ⟪u s x, timeDeriv u s x⟫_ℝ) =
          fun q : ℝ × E2 ↦ (2 * V q.2) * ⟪u q.1 q.2, timeDeriv u q.1 q.2⟫_ℝ := rfl
      rw [heq]
      exact ((contDiff_const.mul (hV_cd.comp contDiff_snd)).mul (hu.inner ℝ hvel_cd)).of_le (by
        simp)
    have h2Vinn_cont : ContinuousOn (fun s ↦ ∫ x, 2 * V x * ⟪u s x, timeDeriv u s x⟫_ℝ) (Icc t₀
      t) :=
      continuousOn_integral_of_support h2Vinn_cd (R := L + b * (|t| + 2)) fun s hs x hx ↦ by
        by_contra hnot; exact hx (by simp [hu_supp s hs x hnot])
    have hd_eq : ∀ s ∈ Icc t₀ t, deriv B s =
        (1 / 2 : ℝ) * ((deriv (deriv g) s * (∫ x, ‖u s x‖ ^ 2) +
            deriv g s * (∫ x, 2 * (1 : ℝ) * ⟪u s x, timeDeriv u s x⟫_ℝ)) -
          (deriv g s * (∫ x, V x * ‖u s x‖ ^ 2) +
            g s * (∫ x, 2 * V x * ⟪u s x, timeDeriv u s x⟫_ℝ))) := fun s hs ↦
      (hB_hasDeriv s hs).deriv
    refine ContinuousOn.congr (continuousOn_const.mul
      ((((hg''_on.continuousOn.mono hIcc_Ioi).mul hu2s_cont).add
        ((hg'_on.continuousOn.mono hIcc_Ioi).mul h2inn_cont)).sub
        (((hg'_on.continuousOn.mono hIcc_Ioi).mul hVus_cont).add
          ((hg.continuousOn.mono hIcc_Ioi).mul h2Vinn_cont)))) hd_eq
  have hQ_cont : ContinuousOn Q (Icc t₀ t) := by
    have hQ_eq : ∀ s ∈ Icc t₀ t, Q s = (1 / 2 : ℝ) *
        (deriv g s * (∫ x, V x * ‖u s x‖ ^ 2) - deriv (deriv g) s * (∫ x, ‖u s x‖ ^ 2)) := fun
          s _ ↦ by
      have hVi := integrable_mul_norm_sq_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
        hV_cd.continuous s
      have hui : Integrable (fun x ↦ ‖u s x‖ ^ 2) volume := by
        simpa using integrable_mul_norm_sq_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
          (w := fun _ ↦ (1 : ℝ)) continuous_const s
      have h1 : (fun x ↦ (V x * deriv g s - deriv (deriv g) s) * ‖u s x‖ ^ 2) =
          fun x ↦ deriv g s * (V x * ‖u s x‖ ^ 2) - deriv (deriv g) s * ‖u s x‖ ^ 2 := by
        ext x; ring
      dsimp only [Q]
      rw [h1, integral_sub (hVi.const_mul _) (hui.const_mul _),
        integral_const_mul, integral_const_mul]
    refine ContinuousOn.congr (continuousOn_const.mul
      (((hg'_on.continuousOn.mono hIcc_Ioi).mul hVus_cont).sub
        ((hg''_on.continuousOn.mono hIcc_Ioi).mul hu2s_cont))) hQ_eq
  have hFTC_B := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hB_cont
    (fun s hs ↦ hB_diff_all s (Ioo_subset_Icc_self hs))
    (hB_deriv_cont.intervalIntegrable_of_Icc ht)
  have h_int_mono : (∫ s in t₀..t, -multiplierDissipation a b V f g u s) ≤
      ∫ s in t₀..t, Q s := by
    refine intervalIntegral.integral_mono_on ht (h_cont_F.intervalIntegrable_of_Icc ht)
      (hQ_cont.intervalIntegrable_of_Icc ht) fun s hs ↦ ?_
    have h2 := lemma_2_2 ha hab ht₀ hV_cd hV_nonneg hcauchy hsupp hf hg h_cond_i h_cond_ii hs.1
    have h1 := lemma_2_1 ha hab hV_cd hV_nonneg hcauchy hsupp hf hg (ht₀.trans hs.1)
    have hderiv_rel : deriv A s - deriv B s = -multiplierDissipation a b V f g u s := by
      have hAB_d : DifferentiableAt ℝ (fun r ↦ A r - B r) s := h_split ▸ h1.differentiableAt
      have hB_d := (hB_diff_all s hs).differentiableAt
      have hA_d : DifferentiableAt ℝ A s := by
        convert hAB_d.add hB_d using 1; ext r; simp only [Pi.add_apply]; ring
      have h4 : deriv (fun r ↦ A r - B r) s = deriv A s - deriv B s :=
        (hA_d.hasDerivAt.sub hB_d.hasDerivAt).deriv
      rw [← h4, ← h_split, h1.deriv]
    dsimp only [A, Q, B] at hderiv_rel h2 ⊢; linarith
  have hAt0_le : A t₀ ≤ f t₀ * elasticEnergy a b u t₀ +
      g t₀ * (∫ x, |⟪u t₀ x, timeDeriv u t₀ x⟫_ℝ|) := by
    dsimp only [A]
    have hut0_cs := hasCompactSupport_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp t₀
    have hint_inn : Integrable (fun x ↦ ⟪u t₀ x, timeDeriv u t₀ x⟫_ℝ) volume :=
      ((contDiff_slice hu t₀).continuous.inner
        (contDiff_slice hvel_cd t₀).continuous).integrable_of_hasCompactSupport
        (hut0_cs.mono' fun x hx ↦ by
          by_contra hxn; apply hx
          have h0 : u t₀ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
          simp [h0.self_of_nhds])
    have hint_abs : Integrable (fun x ↦ |⟪u t₀ x, timeDeriv u t₀ x⟫_ℝ|) volume := hint_inn.abs
    have hle := integral_mono hint_inn hint_abs fun x ↦ le_abs_self _
    have hmul := mul_le_mul_of_nonneg_left hle hg_nonneg
    linarith
  have hBt0_le : -B t₀ ≤ (1 / 2 : ℝ) * ∫ x, |deriv g t₀ - V x * g t₀| * ‖u t₀ x‖ ^ 2 := by
    dsimp only [B]; rw [← mul_neg, ← integral_neg]
    have hint_neg : Integrable (fun x ↦ -((deriv g t₀ - V x * g t₀) * ‖u t₀ x‖ ^ 2)) volume :=
      (integrable_mul_norm_sq_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
        (continuous_const.sub (hV_cd.continuous.mul continuous_const)) t₀).neg
    have hint_abs := integrable_mul_norm_sq_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
      (w := fun x ↦ |deriv g t₀ - V x * g t₀|)
      ((continuous_const.sub (hV_cd.continuous.mul continuous_const)).abs) t₀
    refine mul_le_mul_of_nonneg_left (integral_mono hint_neg hint_abs fun x ↦ ?_) (by norm_num)
    calc -((deriv g t₀ - V x * g t₀) * ‖u t₀ x‖ ^ 2)
        = -(deriv g t₀ - V x * g t₀) * ‖u t₀ x‖ ^ 2 := by ring
      _ ≤ |deriv g t₀ - V x * g t₀| * ‖u t₀ x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg _)
  have hBt_le : B t ≤ (C₃ / 2) * ∫ x, ‖u t x‖ ^ 2 := by
    dsimp only [B]
    have hint_lhs := integrable_mul_norm_sq_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
      (w := fun x ↦ deriv g t - V x * g t)
      (continuous_const.sub (hV_cd.continuous.mul continuous_const)) t
    have hint_rhs := integrable_mul_norm_sq_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
      (w := fun _ ↦ C₃) continuous_const t
    have hle := integral_mono hint_lhs hint_rhs fun x ↦
      mul_le_mul_of_nonneg_right (h_cond_v t ht x) (sq_nonneg _)
    rw [integral_const_mul] at hle
    calc (1 / 2 : ℝ) * ∫ x, (deriv g t - V x * g t) * ‖u t x‖ ^ 2
        ≤ (1 / 2 : ℝ) * (C₃ * ∫ x, ‖u t x‖ ^ 2) := mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = (C₃ / 2) * ∫ x, ‖u t x‖ ^ 2 := by ring
  let R₁ : ℝ → ℝ := fun s ↦ (C₂ / 2) * ∫ x, V x * ‖u s x‖ ^ 2
  let R₂ : ℝ → ℝ := fun s ↦ (C₁ / (2 * V₀)) * ∫ x, (V₀ / (1 + s)) * ‖u s x‖ ^ 2
  have hQ_le : ∀ s ∈ Icc t₀ t, Q s ≤ R₁ s + R₂ s := fun s hs ↦ by
    dsimp only [Q, R₁, R₂]
    have hs_nonneg : 0 ≤ s := ht₀.trans hs.1
    have h1s_pos : 0 < 1 + s := by linarith
    have hint_Q := integrable_mul_norm_sq_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
      (w := fun x ↦ V x * deriv g s - deriv (deriv g) s)
      ((hV_cd.continuous.mul continuous_const).sub continuous_const) s
    have hint_V := integrable_mul_norm_sq_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
      hV_cd.continuous s
    have hint_u2 : Integrable (fun x ↦ ‖u s x‖ ^ 2) volume := by
      simpa using integrable_mul_norm_sq_slice ha hab hV_cd.continuous hV_nonneg hcauchy hsupp
        (w := fun _ ↦ (1 : ℝ)) continuous_const s
    have hint_R : Integrable (fun x ↦ C₂ * (V x * ‖u s x‖ ^ 2) + (C₁ / (1 + s)) * ‖u s x‖ ^ 2)
      volume :=
      (hint_V.const_mul C₂).add (hint_u2.const_mul (C₁ / (1 + s)))
    have hpt : ∀ x, (V x * deriv g s - deriv (deriv g) s) * ‖u s x‖ ^ 2 ≤
        C₂ * (V x * ‖u s x‖ ^ 2) + (C₁ / (1 + s)) * ‖u s x‖ ^ 2 := fun x ↦ by
      have h1 := mul_le_mul_of_nonneg_left (h_cond_iv s hs.1) (hV_nonneg x)
      have h2 := h_cond_iii s hs.1
      have h3 : V x * deriv g s - deriv (deriv g) s ≤ C₂ * V x + C₁ / (1 + s) := by linarith
      calc (V x * deriv g s - deriv (deriv g) s) * ‖u s x‖ ^ 2
          ≤ (C₂ * V x + C₁ / (1 + s)) * ‖u s x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
        _ = C₂ * (V x * ‖u s x‖ ^ 2) + (C₁ / (1 + s)) * ‖u s x‖ ^ 2 := by ring
    have hmono := integral_mono hint_Q hint_R hpt
    rw [integral_add (hint_V.const_mul C₂) (hint_u2.const_mul (C₁ / (1 + s))),
      integral_const_mul, integral_const_mul] at hmono
    have hV0_cancel : (C₁ / (2 * V₀)) * ∫ x, (V₀ / (1 + s)) * ‖u s x‖ ^ 2 =
        (1 / 2 : ℝ) * ((C₁ / (1 + s)) * ∫ x, ‖u s x‖ ^ 2) := by
      rw [integral_const_mul]; field_simp [hV₀.ne', h1s_pos.ne']
    have h1 := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 : (1 / 2 : ℝ) * (C₂ * (∫ x, V x * ‖u s x‖ ^ 2) +
        (C₁ / (1 + s)) * (∫ x, ‖u s x‖ ^ 2)) =
        (C₂ / 2) * (∫ x, V x * ‖u s x‖ ^ 2) +
          (C₁ / (2 * V₀)) * ∫ x, (V₀ / (1 + s)) * ‖u s x‖ ^ 2 := by
      rw [hV0_cancel]; ring
    exact h1.trans_eq h2
  have hR1_cont : ContinuousOn R₁ (Icc t₀ t) := hVus_cont.const_mul (C₂ / 2)
  have hR2_cont : ContinuousOn R₂ (Icc t₀ t) := by
    have h_eq2 : ∀ s ∈ Icc t₀ t, R₂ s = (C₁ / (2 * V₀)) * ((V₀ / (1 + s)) * ∫ x, ‖u s x‖ ^ 2) :=
      fun s _ ↦ by dsimp only [R₂]; rw [integral_const_mul]
    refine ContinuousOn.congr (continuousOn_const.mul ((continuousOn_const.div
      (continuousOn_const.add continuousOn_id)
        fun s hs ↦ by simp only [Pi.add_apply, id_eq]; linarith [ht₀, hs.1]).mul
      hu2s_cont)) h_eq2
  have hQ_int_le : (∫ s in t₀..t, Q s) ≤ (∫ s in t₀..t, R₁ s) + ∫ s in t₀..t, R₂ s := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) ht
      (hQ_cont.intervalIntegrable_of_Icc ht)
      ((hR1_cont.add hR2_cont).intervalIntegrable_of_Icc ht) hQ_le
    simp only [Pi.add_apply] at h1
    rwa [intervalIntegral.integral_add (hR1_cont.intervalIntegrable_of_Icc ht)
      (hR2_cont.intervalIntegrable_of_Icc ht)] at h1
  have hR1_pull : (∫ s in t₀..t, R₁ s) = (C₂ / 2) * ∫ s in t₀..t, ∫ x, V x * ‖u s x‖ ^ 2 := by
    dsimp only [R₁]; rw [intervalIntegral.integral_const_mul]
  have hR2_pull : (∫ s in t₀..t, R₂ s) =
      (C₁ / (2 * V₀)) * ∫ s in t₀..t, ∫ x, (V₀ / (1 + s)) * ‖u s x‖ ^ 2 := by
    dsimp only [R₂]; rw [intervalIntegral.integral_const_mul]
  have hFTC' : A t - B t - (A t₀ - B t₀) ≤ ∫ s in t₀..t, Q s := hFTC.symm.trans_le h_int_mono
  change A t ≤ lemma23Const a b V f g u t₀ + ((C₃ / 2) * ∫ x, ‖u t x‖ ^ 2) +
    ((C₂ / 2) * ∫ s in t₀..t, ∫ x, V x * ‖u s x‖ ^ 2) +
    (C₁ / (2 * V₀)) * ∫ s in t₀..t, ∫ x, (V₀ / (1 + s)) * ‖u s x‖ ^ 2
  dsimp only [lemma23Const]
  linarith [hFTC', hFTC_B, hAt0_le, hBt0_le, hBt_le, hQ_int_le, hR1_pull, hR2_pull]

/-! ### Explicit Weights (2.8)–(2.9) and Lemma 2.4 -/

/-- Supercritical weight `f(t) = (1 + t)^2` from `(2.8)` (`\label{f-g-1}`, regime `V₀ > 2b`). -/
@[expose] def supercriticalF (t : ℝ) : ℝ := (1 + t) ^ 2

@[simp] theorem supercriticalF_def (t : ℝ) : supercriticalF t = (1 + t) ^ 2 := rfl

/-- Supercritical weight `g(t) = 1 + t` from `(2.8)` (`\label{f-g-1}`, regime `V₀ > 2b`). -/
@[expose] def supercriticalG (t : ℝ) : ℝ := 1 + t

@[simp] theorem supercriticalG_def (t : ℝ) : supercriticalG t = 1 + t := rfl

/-- **Lemma 2.4 (supercritical regime `V₀ > 2b`, `(2.8)` and `\label{i-v}`).** For `V₀ > 2b` and
critical damping `V(x) ≥ V₀ / (1 + ‖x‖)`, the weights `f(t) = (1 + t)^2` and `g(t) = 1 + t`
satisfy `(i)`–`(v)` of Lemmas 2.2 and 2.3 for all `t ≥ t₀` with `C₁ = C₂ = C₃ = 1`. -/
theorem lemma_2_4_supercritical {b L V₀ : ℝ} (hb : 0 < b) (hV₀ : 2 * b < V₀)
    {V : E2 → ℝ} (hV : HasCriticalDampingBounds V₀ V) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧
      ContDiffOn ℝ ∞ supercriticalF (Ioi (-1)) ∧ ContDiffOn ℝ ∞ supercriticalG (Ioi (-1)) ∧
      0 ≤ supercriticalG t₀ ∧
      (∀ t ≥ t₀, ∀ x ∈ propagationBall b L t,
        0 ≤ 2 * supercriticalF t * V x - deriv supercriticalF t - 2 * supercriticalG t) ∧
      (∀ t ≥ t₀, 0 ≤ 2 * supercriticalG t - deriv supercriticalF t) ∧
      (∀ t ≥ t₀, -deriv (deriv supercriticalG) t ≤ 1 / (1 + t)) ∧
      (∀ t ≥ t₀, deriv supercriticalG t ≤ 1) ∧
      (∀ t ≥ t₀, ∀ x, deriv supercriticalG t - V x * supercriticalG t ≤ 1) := by
  have hf_cd : ContDiff ℝ ∞ supercriticalF := (contDiff_const.add contDiff_id).pow 2
  have hg_cd : ContDiff ℝ ∞ supercriticalG := contDiff_const.add contDiff_id
  have hf_deriv : ∀ t, deriv supercriticalF t = 2 * (1 + t) := fun t ↦ by
    have hd : HasDerivAt supercriticalF (2 * (1 + t) ^ 1 * 1) t :=
      ((hasDerivAt_id t).const_add (1 : ℝ)).pow 2
    rw [hd.deriv]; ring
  have hg_deriv : ∀ t, deriv supercriticalG t = 1 := fun t ↦
    ((hasDerivAt_id t).const_add (1 : ℝ)).deriv
  have hg_deriv2 : ∀ t, deriv (deriv supercriticalG) t = 0 := fun t ↦ by
    have heq : deriv supercriticalG = fun _ ↦ (1 : ℝ) := funext hg_deriv
    rw [heq]; simp
  refine ⟨max 0 ((2 * (1 + L) - V₀) / (V₀ - 2 * b)), le_max_left _ _,
    hf_cd.contDiffOn, hg_cd.contDiffOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ht0 := le_max_left (0 : ℝ) ((2 * (1 + L) - V₀) / (V₀ - 2 * b))
    dsimp only [supercriticalG]; linarith
  · intro t ht x hx
    rw [mem_propagationBall_iff] at hx
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
    have ht1 : (2 * (1 + L) - V₀) / (V₀ - 2 * b) ≤ t := (le_max_right _ _).trans ht
    have hV₀_sub : 0 < V₀ - 2 * b := by linarith
    have hlin : 2 * (1 + L) - V₀ ≤ (V₀ - 2 * b) * t := by
      have h := (div_le_iff₀ hV₀_sub).mp ht1; linarith
    have h1x : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
    have h1Lt : 0 < 1 + L + b * t := by nlinarith [norm_nonneg x]
    have hV_lb : V₀ / (1 + L + b * t) ≤ V x :=
      (div_le_div_of_nonneg_left (by linarith) h1x (by linarith)).trans (hV.lower_bound x)
    have h1t_pos : 0 < 1 + t := by linarith
    rw [hf_deriv, supercriticalF, supercriticalG]
    have hcore : 2 ≤ (1 + t) * V x := by
      calc (2 : ℝ) ≤ (1 + t) * (V₀ / (1 + L + b * t)) := by
            rw [← mul_div_assoc, le_div_iff₀ h1Lt]; nlinarith
        _ ≤ (1 + t) * V x := mul_le_mul_of_nonneg_left hV_lb h1t_pos.le
    nlinarith
  · intro t _; rw [hf_deriv, supercriticalG]; ring_nf; exact le_rfl
  · intro t ht; rw [hg_deriv2, neg_zero]
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
    exact div_nonneg zero_le_one (by linarith)
  · intro t _; rw [hg_deriv]
  · intro t ht x; rw [hg_deriv, supercriticalG]
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
    have hVx := (hV.pos x).le
    nlinarith

/-- Subcritical weight `f(t) = (1 + t)^{V₀/b - δ}` from `(2.9)` (`\label{f-g-2}`, regime
`b < V₀ ≤ 2b`). -/
@[expose] def subcriticalF (V₀ b δ t : ℝ) : ℝ := (1 + t) ^ (V₀ / b - δ)

@[simp] theorem subcriticalF_def (V₀ b δ t : ℝ) :
    subcriticalF V₀ b δ t = (1 + t) ^ (V₀ / b - δ) := rfl

/-- Subcritical weight `g(t) = ((V₀ - bδ)/(2b)) (1 + t)^{V₀/b - 1 - δ}` from `(2.9)`
(`\label{f-g-2}`, regime `b < V₀ ≤ 2b`). -/
@[expose] def subcriticalG (V₀ b δ t : ℝ) : ℝ :=
  ((V₀ - b * δ) / (2 * b)) * (1 + t) ^ (V₀ / b - 1 - δ)

@[simp] theorem subcriticalG_def (V₀ b δ t : ℝ) :
    subcriticalG V₀ b δ t = ((V₀ - b * δ) / (2 * b)) * (1 + t) ^ (V₀ / b - 1 - δ) := rfl

/-- **Lemma 2.4 (subcritical/borderline regime `b < V₀ ≤ 2b`, `(2.9)` and `\label{i-v}`).**
For `b < V₀ ≤ 2b` and `0 < δ < (V₀ - b) / b`, the weights `(2.9)` satisfy `(i)`–`(v)` of Lemmas
2.2 and 2.3 for all `t ≥ t₀` with explicit positive constants `C₁, C₂, C₃`. -/
theorem lemma_2_4_subcritical {b L V₀ δ : ℝ} (hb : 0 < b) (hV₀_lo : b < V₀) (hV₀_hi : V₀ ≤ 2 * b)
    (hδ_pos : 0 < δ) (hδ_hi : δ < (V₀ - b) / b)
    {V : E2 → ℝ} (hV : HasCriticalDampingBounds V₀ V) :
    ∃ t₀ C₁ C₂ C₃ : ℝ, 0 ≤ t₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ContDiffOn ℝ ∞ (subcriticalF V₀ b δ) (Ioi (-1)) ∧
      ContDiffOn ℝ ∞ (subcriticalG V₀ b δ) (Ioi (-1)) ∧
      0 ≤ subcriticalG V₀ b δ t₀ ∧
      (∀ t ≥ t₀, ∀ x ∈ propagationBall b L t,
        0 ≤ 2 * subcriticalF V₀ b δ t * V x - deriv (subcriticalF V₀ b δ) t -
          2 * subcriticalG V₀ b δ t) ∧
      (∀ t ≥ t₀, 0 ≤ 2 * subcriticalG V₀ b δ t - deriv (subcriticalF V₀ b δ) t) ∧
      (∀ t ≥ t₀, -deriv (deriv (subcriticalG V₀ b δ)) t ≤ C₁ / (1 + t)) ∧
      (∀ t ≥ t₀, deriv (subcriticalG V₀ b δ) t ≤ C₂) ∧
      (∀ t ≥ t₀, ∀ x, deriv (subcriticalG V₀ b δ) t - V x * subcriticalG V₀ b δ t ≤ C₃) := by
  let γ := V₀ / b - δ
  have hγ_gt1 : 1 < γ := by
    dsimp only [γ]; rw [lt_sub_iff_add_lt, lt_div_iff₀ hb]
    have h1 := (lt_div_iff₀ hb).mp hδ_hi
    linarith
  have hγ_le2 : γ < 2 := by
    dsimp only [γ]
    have hV₀_div : V₀ / b ≤ 2 := (div_le_iff₀ hb).mpr (by linarith)
    linarith
  have hγ_coeff : (V₀ - b * δ) / (2 * b) = γ / 2 := by
    dsimp only [γ]; field_simp [hb.ne']
  have hbase_cd : ContDiffOn ℝ ∞ (fun t : ℝ ↦ 1 + t) (Ioi (-1)) :=
    (contDiff_const.add contDiff_id).contDiffOn
  have hbase_ne : ∀ t ∈ Ioi (-1 : ℝ), 1 + t ≠ 0 := fun t ht ↦ by
    rw [mem_Ioi] at ht; linarith
  have hf_on : ContDiffOn ℝ ∞ (subcriticalF V₀ b δ) (Ioi (-1)) :=
    hbase_cd.rpow_const_of_ne hbase_ne
  have hg_on : ContDiffOn ℝ ∞ (subcriticalG V₀ b δ) (Ioi (-1)) :=
    contDiffOn_const.mul (hbase_cd.rpow_const_of_ne hbase_ne)
  have hf_deriv : ∀ t ∈ Ioi (-1 : ℝ), deriv (subcriticalF V₀ b δ) t = γ * (1 + t) ^ (γ - 1) := by
    intro t ht; rw [mem_Ioi] at ht
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    have hd := (h1.rpow_const (p := V₀ / b - δ) (Or.inl (by linarith : 1 + t ≠ 0))).deriv
    rw [show subcriticalF V₀ b δ = fun r ↦ (1 + r) ^ (V₀ / b - δ) from rfl, hd]
    dsimp only [γ]; ring
  have hg_deriv : ∀ t ∈ Ioi (-1 : ℝ),
      deriv (subcriticalG V₀ b δ) t = (γ / 2) * (γ - 1) * (1 + t) ^ (γ - 2) := by
    intro t ht; rw [mem_Ioi] at ht
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    have hd := ((h1.rpow_const (p := V₀ / b - 1 - δ)
      (Or.inl (by linarith : 1 + t ≠ 0))).const_mul ((V₀ - b * δ) / (2 * b))).deriv
    have hexp : V₀ / b - 1 - δ - 1 = γ - 2 := by dsimp only [γ]; ring
    rw [show subcriticalG V₀ b δ = fun r ↦ ((V₀ - b * δ) / (2 * b)) * (1 + r) ^ (V₀ / b - 1 - δ)
        from rfl, hd, hγ_coeff, hexp]
    ring
  have hg_deriv2 : ∀ t ∈ Ioi (-1 : ℝ),
      deriv (deriv (subcriticalG V₀ b δ)) t = (γ / 2) * (γ - 1) * (γ - 2) * (1 + t) ^ (γ - 3) := by
    intro t ht
    have heq : EqOn (deriv (subcriticalG V₀ b δ))
        (fun r ↦ (γ / 2) * (γ - 1) * (1 + r) ^ (γ - 2)) (Ioi (-1)) := hg_deriv
    rw [(heq.deriv isOpen_Ioi) ht]
    rw [mem_Ioi] at ht
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    have hd := ((h1.rpow_const (p := γ - 2) (Or.inl (by linarith : 1 + t ≠ 0))).const_mul
      ((γ / 2) * (γ - 1))).deriv
    have hexp : γ - 2 - 1 = γ - 3 := by ring
    rw [hd, hexp]; ring
  let t₀ := max 0 ((γ * (1 + L) - V₀) / (b * δ))
  let C₁ := (γ / 2) * (γ - 1) * (2 - γ)
  let C₂ := (γ / 2) * (γ - 1)
  have hC₁_pos : 0 < C₁ := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hC₂_pos : 0 < C₂ := mul_pos (by linarith) (by linarith)
  have ht0_nn : 0 ≤ t₀ := le_max_left (0 : ℝ) ((γ * (1 + L) - V₀) / (b * δ))
  refine ⟨t₀, C₁, C₂, C₂, ht0_nn, hC₁_pos, hC₂_pos, hC₂_pos,
    hf_on, hg_on, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [subcriticalG, hγ_coeff]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  · intro t ht x hx
    rw [mem_propagationBall_iff] at hx
    have ht0 : 0 ≤ t := ht0_nn.trans ht
    have ht_Ioi : t ∈ Ioi (-1 : ℝ) := mem_Ioi.mpr (by linarith)
    have ht1 : (γ * (1 + L) - V₀) / (b * δ) ≤ t :=
      (le_max_right (0 : ℝ) ((γ * (1 + L) - V₀) / (b * δ))).trans ht
    have hlin : γ * (1 + L) - V₀ ≤ (b * δ) * t := by
      have h := (div_le_iff₀ (mul_pos hb hδ_pos)).mp ht1; linarith
    have h1x : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
    have h1Lt : 0 < 1 + L + b * t := by nlinarith [norm_nonneg x]
    have hV_lb : V₀ / (1 + L + b * t) ≤ V x :=
      (div_le_div_of_nonneg_left (by linarith) h1x (by linarith)).trans (hV.lower_bound x)
    have h1t_pos : 0 < 1 + t := by linarith
    rw [hf_deriv t ht_Ioi, subcriticalF, subcriticalG, hγ_coeff]
    have hrpow : (1 + t) ^ (V₀ / b - δ) = (1 + t) * (1 + t) ^ (γ - 1) := by
      have hexp : V₀ / b - δ = 1 + (γ - 1) := by dsimp only [γ]; ring
      rw [hexp, Real.rpow_add h1t_pos, Real.rpow_one]
    have hexp2 : V₀ / b - 1 - δ = γ - 1 := by dsimp only [γ]; ring
    rw [hrpow, hexp2]
    have hcore : γ ≤ (1 + t) * V x := by
      calc γ ≤ (1 + t) * (V₀ / (1 + L + b * t)) := by
            rw [← mul_div_assoc, le_div_iff₀ h1Lt]
            have hV₀_eq : V₀ = b * (γ + δ) := by dsimp only [γ]; field_simp [hb.ne']; ring
            nlinarith
        _ ≤ (1 + t) * V x := mul_le_mul_of_nonneg_left hV_lb h1t_pos.le
    have hpow_nn : 0 ≤ (1 + t) ^ (γ - 1) := Real.rpow_nonneg h1t_pos.le _
    have h_alg : 2 * ((1 + t) * (1 + t) ^ (γ - 1)) * V x - γ * (1 + t) ^ (γ - 1) -
        2 * (γ / 2 * (1 + t) ^ (γ - 1)) = 2 * ((1 + t) * V x - γ) * (1 + t) ^ (γ - 1) := by ring
    rw [h_alg]; exact mul_nonneg (by linarith) hpow_nn
  · intro t ht
    have ht0 : 0 ≤ t := ht0_nn.trans ht
    have ht_Ioi : t ∈ Ioi (-1 : ℝ) := mem_Ioi.mpr (by linarith)
    rw [hf_deriv t ht_Ioi, subcriticalG, hγ_coeff]
    have hexp : V₀ / b - 1 - δ = γ - 1 := by dsimp only [γ]; ring
    rw [hexp]; ring_nf; exact le_rfl
  · intro t ht
    have ht0 : 0 ≤ t := ht0_nn.trans ht
    have ht_Ioi : t ∈ Ioi (-1 : ℝ) := mem_Ioi.mpr (by linarith)
    have h1t_ge1 : 1 ≤ 1 + t := by linarith
    rw [hg_deriv2 t ht_Ioi]
    have h_neg : -((γ / 2) * (γ - 1) * (γ - 2) * (1 + t) ^ (γ - 3)) =
        C₁ * (1 + t) ^ (γ - 3) := by dsimp only [C₁]; ring
    rw [h_neg, div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1t_ge1 (by linarith))
      hC₁_pos.le
  · intro t ht
    have ht0 : 0 ≤ t := ht0_nn.trans ht
    have ht_Ioi : t ∈ Ioi (-1 : ℝ) := mem_Ioi.mpr (by linarith)
    have h1t_ge1 : 1 ≤ 1 + t := by linarith
    rw [hg_deriv t ht_Ioi]
    have hpow_le : (1 + t) ^ (γ - 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1t_ge1 (by linarith)
    calc (γ / 2) * (γ - 1) * (1 + t) ^ (γ - 2)
        ≤ C₂ * 1 := mul_le_mul_of_nonneg_left hpow_le hC₂_pos.le
      _ = C₂ := mul_one C₂
  · intro t ht x
    have ht0 : 0 ≤ t := ht0_nn.trans ht
    have ht_Ioi : t ∈ Ioi (-1 : ℝ) := mem_Ioi.mpr (by linarith)
    have h1t_ge1 : 1 ≤ 1 + t := by linarith
    rw [hg_deriv t ht_Ioi, subcriticalG, hγ_coeff]
    have hpow_le : (1 + t) ^ (γ - 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1t_ge1 (by linarith)
    have hVx : 0 ≤ V x := (hV.pos x).le
    have hg_nn : 0 ≤ (γ / 2) * (1 + t) ^ (V₀ / b - 1 - δ) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
    have h1 := mul_le_mul_of_nonneg_left hpow_le hC₂_pos.le
    have h2 := mul_nonneg hVx hg_nn
    dsimp only [C₂] at h1 ⊢
    linarith

end Papers.arxiv_2503_06854

end
