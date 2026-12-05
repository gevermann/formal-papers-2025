module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourav Banerjee, "Generalized Jensen's
   inequality motivated from thermodynamics", arXiv:2507.12206,
   https://arxiv.org/abs/2507.12206. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unique Equilibrium Temperature and Monotone Weight Integral Inequalities

This module formalizes the main theorem, thermodynamic entropy motivation, and proof analysis of
Gourav Banerjee, *"Generalized Jensen's inequality motivated from thermodynamics"*
(`arXiv:2507.12206`), under standard Lean axioms.

Given a finite family of positive continuous thermal capacity functions `f i : ℝ → ℝ` on `(0, ∞)`
and positive initial temperatures `x i > 0`, the net heat exchanged when bringing all bodies to a
common temperature `t > 0` is modeled by the functional
$$\mathrm{heatExchangeSum}(f, x, t) = \sum_i \int_{x_i}^t f_i(u)\,du.$$
Using the fundamental theorem of calculus, the mean value theorem, and the intermediate value
theorem, we establish:

1. Differentiability, continuity, local Lipschitz continuity on compact positive intervals,
   additivity of increments, and strict monotonicity of `heatExchangeSum f x` on `(0, ∞)`.
2. Existence and uniqueness of the positive equilibrium temperature `x₀ > 0` satisfying
   `∑ i, ∫ u in x i..x₀, f i u = 0`, together with the canonical witness `equilibriumTemp f x` and
   its containment in closed intervals, open intervals (for spread temperatures), and convex sets.
3. The monotone-weight integral inequalities
   `0 ≤ ∑ i, ∫ u in x i..equilibriumTemp f x, f i u * g u` for antitone `g` and
   `∑ i, ∫ u in x i..equilibriumTemp f x, f i u * g u ≤ 0` for monotone `g`, in both the ordered
   `Fin (n + 1)` formulation with an explicit `IntegrableOn` hypothesis and the general finite
   index-set formulation on arbitrary convex sets (plus strict inequality criteria when `g` is
   strictly monotone or strictly antitone and at least two temperatures differ).
4. The thermodynamic entropy production inequality
   `0 ≤ ∑ i, ∫ u in x i..equilibriumTemp f x, f i u / u` (strictly positive unless all initial
   temperatures already coincide).
5. The extension to non-negative integrable heat capacities on `[a, b]`, showing existence of an
   equilibrium point and persistence of the monotone-weight integral inequalities, alongside an
   explicit two-body system demonstrating that uniqueness of `x₀` fails when strict positivity is
   relaxed to non-negativity.
6. A concrete three-body benchmark with polynomial heat capacities `1`, `2T`, `3T²` at initial
   temperatures `1, 2, 3`, verifying all hypotheses, strict interior containment of the
   equilibrium temperature, cubic heat balance, and strictly positive entropy production.

## Main declarations

* `Papers.arxiv_2507_12206.heatExchangeSum`: net heat exchange `∑ i, ∫ u in x i..t, f i u`.
* `Papers.arxiv_2507_12206.hasDerivAt_heatExchangeSum`,
  `Papers.arxiv_2507_12206.exists_lipschitzOnWith_heatExchangeSum_Icc`,
  `Papers.arxiv_2507_12206.strictMonoOn_heatExchangeSum`: calculus and monotonicity properties
  of the heat-exchange functional on `(0, ∞)`.
* `Papers.arxiv_2507_12206.existsUnique_equilibriumTemp`,
  `Papers.arxiv_2507_12206.existsUnique_equilibriumTemp_fin`,
  `Papers.arxiv_2507_12206.equilibriumTemp`: unique positive equilibrium temperature and its
  canonical witness.
* `Papers.arxiv_2507_12206.sum_integral_mul_nonneg_of_antitoneOn_fin`,
  `Papers.arxiv_2507_12206.sum_integral_mul_nonpos_of_monotoneOn_fin`: ordered `Fin (n + 1)`
  monotone-weight integral inequalities matching the paper's main statement.
* `Papers.arxiv_2507_12206.sum_integral_mul_nonneg_of_antitoneOn`,
  `Papers.arxiv_2507_12206.sum_integral_mul_nonpos_of_monotoneOn`,
  `Papers.arxiv_2507_12206.sum_integral_mul_pos_of_strictAntiOn`,
  `Papers.arxiv_2507_12206.sum_integral_mul_neg_of_strictMonoOn`: general convex-domain and
  strict monotone-weight integral inequalities.
* `Papers.arxiv_2507_12206.thermodynamic_entropy_change_nonneg`,
  `Papers.arxiv_2507_12206.thermodynamic_entropy_change_pos`: non-negativity and strict
  positivity of total thermodynamic entropy production.
* `Papers.arxiv_2507_12206.exists_equilibrium_of_nonneg_integrableOn`,
  `Papers.arxiv_2507_12206.existsUnique_equilibrium_of_pos_integrableOn`,
  `Papers.arxiv_2507_12206.sum_integral_mul_nonneg_of_nonneg_integrableOn`,
  `Papers.arxiv_2507_12206.sum_integral_mul_nonpos_of_nonneg_integrableOn`,
  `Papers.arxiv_2507_12206.exists_nonunique_equilibrium_of_nonneg_integrableOn`: existence,
  uniqueness for strictly positive integrable capacities, inequality persistence, and
  non-uniqueness under non-negative integrable heat capacities.
* `Papers.arxiv_2507_12206.three_body_polynomial_heat_capacity_benchmark`: concrete three-body
  system with non-constant polynomial heat capacities.

## Source correspondence

* *The Main Result* (`main.tex`, lines 75–91): `existsUnique_equilibriumTemp_fin`,
  `sum_integral_mul_nonneg_of_antitoneOn_fin`, `sum_integral_mul_nonpos_of_monotoneOn_fin`, and
  their general index-set counterparts `existsUnique_equilibriumTemp`,
  `sum_integral_mul_nonneg_of_antitoneOn`, `sum_integral_mul_nonpos_of_monotoneOn`.
* Section 1, *Motivation from Thermodynamics* (`main.tex`, lines 94–125):
  `heatExchangeSum`, `thermodynamic_entropy_change_nonneg`, `thermodynamic_entropy_change_pos`,
  `thermodynamic_entropy_change_nonneg_fin`, `thermodynamic_entropy_change_pos_fin`.
* Section 2, *Proof* (`main.tex`, lines 127–174): `hasDerivAt_heatExchangeSum`,
  `exists_lipschitzOnWith_heatExchangeSum_Icc`, `heatExchangeSum_first_nonpos`,
  `heatExchangeSum_last_nonneg`, `heatExchangeSum_sub_eq`, `strictMonoOn_heatExchangeSum`.
* Section 2, *Note* (`main.tex`, lines 175–177): `exists_equilibrium_of_nonneg_integrableOn`,
  `existsUnique_equilibrium_of_pos_integrableOn`,
  `sum_integral_mul_nonneg_of_nonneg_integrableOn`,
  `sum_integral_mul_nonpos_of_nonneg_integrableOn`,
  `exists_nonunique_equilibrium_of_nonneg_integrableOn`.

## Formalization notes

In Section 2, *Note* (`main.tex`, line 176), the preprint remarks that for non-negative integrable
capacities, continuity is what gives uniqueness of `x₀`. In fact, continuity without strict
positivity does not force uniqueness (`exists_nonunique_equilibrium_of_nonneg_integrableOn`),
whereas strict positivity of integrable capacities on `[a, b]` already forces uniqueness without
requiring continuity (`existsUnique_equilibrium_of_pos_integrableOn`).
-/

public section

namespace Papers.arxiv_2507_12206

open MeasureTheory Set Filter
open scoped Topology Interval NNReal ENNReal

/-! ### 1. The Heat-Exchange Functional and Calculus on `(0, ∞)` -/

/-- Total net heat exchanged `∑ i, ∫ u in x i..t, f i u` when a finite family of bodies with
temperature-dependent thermal capacities `f i : ℝ → ℝ` and initial temperatures `x i` is brought
to temperature `t`. -/
noncomputable def heatExchangeSum {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (x : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∫ u in x i..t, f i u

/-- Unfolding identity for `heatExchangeSum`. -/
lemma heatExchangeSum_def {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (x : ι → ℝ) (t : ℝ) :
    heatExchangeSum f x t = ∑ i, ∫ u in x i..t, f i u := by
  rfl

/-- Evaluation of `heatExchangeSum` as a finite sum of interval integrals. -/
@[simp, grind =]
lemma heatExchangeSum_apply {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (x : ι → ℝ) (t : ℝ) :
    heatExchangeSum f x t = ∑ i, ∫ u in x i..t, f i u := by
  rfl

private lemma uIcc_subset_Ioi_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    uIcc a b ⊆ Ioi 0 := by
  intro u hu
  exact lt_of_lt_of_le (lt_min ha hb) hu.1

private lemma intervalIntegrable_of_continuousOn_Ioi {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Ioi 0)) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable g volume a b :=
  (hg.mono (uIcc_subset_Ioi_zero ha hb)).intervalIntegrable

private lemma hasDerivAt_integral_of_continuousOn_Ioi {g : ℝ → ℝ} {a t : ℝ}
    (hg : ContinuousOn g (Ioi 0)) (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ u in a..s, g u) (g t) t := by
  have hmem : Ioi (0 : ℝ) ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht
  have hmeas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      (hg.aestronglyMeasurable measurableSet_Ioi) hmem
  have hcont : ContinuousAt g t := hg.continuousAt hmem
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_of_continuousOn_Ioi hg ha ht) hmeas hcont

/-- If each thermal capacity `f i` is continuous on `(0, ∞)` and each initial temperature `x i` is
positive, then `heatExchangeSum f x` has derivative `∑ i, f i t` at every `t > 0`. -/
theorem hasDerivAt_heatExchangeSum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {x : ι → ℝ} {t : ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0)) (hx_pos : ∀ i, 0 < x i) (ht : 0 < t) :
    HasDerivAt (heatExchangeSum f x) (∑ i, f i t) t := by
  change HasDerivAt (fun s ↦ ∑ i ∈ Finset.univ, ∫ u in x i..s, f i u)
    (∑ i ∈ Finset.univ, f i t) t
  exact HasDerivAt.fun_sum fun i _ ↦
    hasDerivAt_integral_of_continuousOn_Ioi (hf_cont i) (hx_pos i) ht

/-- Continuity of `heatExchangeSum f x` on `(0, ∞)` for continuous capacities on `(0, ∞)` and
positive initial temperatures. -/
theorem continuousOn_heatExchangeSum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {x : ι → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0)) (hx_pos : ∀ i, 0 < x i) :
    ContinuousOn (heatExchangeSum f x) (Ioi 0) := by
  intro t ht
  exact (hasDerivAt_heatExchangeSum hf_cont hx_pos ht).continuousAt.continuousWithinAt

/-- On every compact positive interval `[a, b]` with `0 < a` and `a ≤ b`, the heat-exchange
functional `heatExchangeSum f x` is Lipschitz continuous. -/
theorem exists_lipschitzOnWith_heatExchangeSum_Icc {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ} {a b : ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0)) (hx_pos : ∀ i, 0 < x i)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ K : ℝ≥0, LipschitzOnWith K (heatExchangeSum f x) (Icc a b) := by
  have hsub : Icc a b ⊆ Ioi 0 := fun u hu ↦ lt_of_lt_of_le ha hu.1
  have hsum_cont : ContinuousOn (fun u ↦ ‖∑ i, f i u‖₊) (Icc a b) :=
    continuous_nnNorm.comp_continuousOn
      (continuousOn_finsetSum Finset.univ fun i _ ↦ (hf_cont i).mono hsub)
  have hne : (Icc a b).Nonempty := nonempty_Icc.mpr hab
  obtain ⟨u₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hsum_cont
  refine ⟨‖∑ i, f i u₀‖₊, (convex_Icc a b).lipschitzOnWith_of_nnNorm_deriv_le ?_ ?_⟩
  · intro u hu
    exact (hasDerivAt_heatExchangeSum hf_cont hx_pos (hsub hu)).differentiableAt
  · intro u hu
    rw [(hasDerivAt_heatExchangeSum hf_cont hx_pos (hsub hu)).deriv]
    exact hmax hu

/-- Increment formula for `heatExchangeSum`: the difference between values at `t₂ > 0` and `t₁ > 0`
equals `∑ i, ∫ u in t₁..t₂, f i u`. -/
theorem heatExchangeSum_sub_eq {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {x : ι → ℝ} {t₁ t₂ : ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0)) (hx_pos : ∀ i, 0 < x i)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    heatExchangeSum f x t₂ - heatExchangeSum f x t₁ = ∑ i, ∫ u in t₁..t₂, f i u := by
  rw [heatExchangeSum_def, heatExchangeSum_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := intervalIntegrable_of_continuousOn_Ioi (hf_cont i) (hx_pos i) ht₁
  have h2 := intervalIntegrable_of_continuousOn_Ioi (hf_cont i) ht₁ ht₂
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]

private lemma intervalIntegral_pos_of_continuousOn_pos {g : ℝ → ℝ} {a b : ℝ}
    (hg_cont : ContinuousOn g (Ioi 0)) (hg_pos : ∀ u ∈ Ioi 0, 0 < g u)
    (ha : 0 < a) (hab : a < b) :
    0 < ∫ u in a..b, g u := by
  have hsub : Icc a b ⊆ Ioi 0 := fun u hu ↦ lt_of_lt_of_le ha hu.1
  exact intervalIntegral.integral_pos hab (hg_cont.mono hsub)
    (fun u hu ↦ (hg_pos u (hsub (Ioc_subset_Icc_self hu))).le)
    ⟨a, left_mem_Icc.mpr hab.le, hg_pos a ha⟩

/-- When the index type `ι` is nonempty and all capacities `f i` are continuous and strictly
positive on `(0, ∞)`, `heatExchangeSum f x` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_heatExchangeSum {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx_pos : ∀ i, 0 < x i) :
    StrictMonoOn (heatExchangeSum f x) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hpos : 0 < ∑ i, ∫ u in t₁..t₂, f i u :=
    Finset.sum_pos
      (fun i _ ↦ intervalIntegral_pos_of_continuousOn_pos (hf_cont i) (hf_pos i) ht₁ hlt)
      Finset.univ_nonempty
  linarith [heatExchangeSum_sub_eq hf_cont hx_pos ht₁ ht₂]

private lemma heatExchangeSum_nonpos_of_forall_ge {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ} {a : ℝ}
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (ha : 0 < a) (hge : ∀ i, a ≤ x i) :
    heatExchangeSum f x a ≤ 0 := by
  rw [heatExchangeSum_def]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [intervalIntegral.integral_symm]
  have hnonneg : 0 ≤ ∫ u in a..x i, f i u :=
    intervalIntegral.integral_nonneg (hge i) fun u hu ↦
      (hf_pos i u (lt_of_lt_of_le ha hu.1)).le
  linarith

private lemma heatExchangeSum_nonneg_of_forall_le {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ} {b : ℝ}
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx_pos : ∀ i, 0 < x i) (hle : ∀ i, x i ≤ b) :
    0 ≤ heatExchangeSum f x b := by
  rw [heatExchangeSum_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact intervalIntegral.integral_nonneg (hle i) fun u hu ↦
    (hf_pos i u (lt_of_lt_of_le (hx_pos i) hu.1)).le

/-- For strictly ordered positive initial temperatures `x : Fin (n + 1) → ℝ`, the heat-exchange
functional at the lowest temperature `x 0` is non-positive. -/
theorem heatExchangeSum_first_nonpos {n : ℕ} {f : Fin (n + 1) → ℝ → ℝ} {x : Fin (n + 1) → ℝ}
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx0 : 0 < x 0) (hx_mono : StrictMono x) :
    heatExchangeSum f x (x 0) ≤ 0 :=
  heatExchangeSum_nonpos_of_forall_ge hf_pos hx0 fun i ↦ hx_mono.monotone (Fin.zero_le i)

/-- For strictly ordered positive initial temperatures `x : Fin (n + 1) → ℝ`, the heat-exchange
functional at the highest temperature `x (Fin.last n)` is non-negative. -/
theorem heatExchangeSum_last_nonneg {n : ℕ} {f : Fin (n + 1) → ℝ → ℝ} {x : Fin (n + 1) → ℝ}
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx0 : 0 < x 0) (hx_mono : StrictMono x) :
    0 ≤ heatExchangeSum f x (x (Fin.last n)) :=
  heatExchangeSum_nonneg_of_forall_le hf_pos
    (fun i ↦ lt_of_lt_of_le hx0 (hx_mono.monotone (Fin.zero_le i)))
    (fun i ↦ hx_mono.monotone (Fin.le_last i))

/-- For at least two strictly ordered positive initial temperatures `x : Fin (n + 2) → ℝ`, the
heat-exchange functional at the lowest temperature `x 0` is strictly negative. -/
theorem heatExchangeSum_first_neg {n : ℕ} {f : Fin (n + 2) → ℝ → ℝ} {x : Fin (n + 2) → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx0 : 0 < x 0) (hx_mono : StrictMono x) :
    heatExchangeSum f x (x 0) < 0 := by
  rw [heatExchangeSum_def]
  have hge : ∀ i ∈ Finset.univ, 0 ≤ -∫ u in x i..x 0, f i u := by
    intro i _
    rw [intervalIntegral.integral_symm, neg_neg]
    exact intervalIntegral.integral_nonneg (hx_mono.monotone (Fin.zero_le i)) fun u hu ↦
      (hf_pos i u (lt_of_lt_of_le hx0 hu.1)).le
  have hgt : 0 < -∫ u in x (Fin.last (n + 1))..x 0, f (Fin.last (n + 1)) u := by
    rw [intervalIntegral.integral_symm, neg_neg]
    exact intervalIntegral_pos_of_continuousOn_pos (hf_cont _) (hf_pos _) hx0
      (hx_mono (Fin.zero_lt_one.trans_le (Fin.le_last 1)))
  have hsum_pos := Finset.sum_pos' hge ⟨Fin.last (n + 1), Finset.mem_univ _, hgt⟩
  rw [Finset.sum_neg_distrib] at hsum_pos
  linarith

/-- For at least two strictly ordered positive initial temperatures `x : Fin (n + 2) → ℝ`, the
heat-exchange functional at the highest temperature `x (Fin.last (n + 1))` is strictly positive. -/
theorem heatExchangeSum_last_pos {n : ℕ} {f : Fin (n + 2) → ℝ → ℝ} {x : Fin (n + 2) → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx0 : 0 < x 0) (hx_mono : StrictMono x) :
    0 < heatExchangeSum f x (x (Fin.last (n + 1))) := by
  rw [heatExchangeSum_def]
  have hge : ∀ i ∈ Finset.univ, 0 ≤ ∫ u in x i..x (Fin.last (n + 1)), f i u := by
    intro i _
    exact intervalIntegral.integral_nonneg (hx_mono.monotone (Fin.le_last i)) fun u hu ↦
      (hf_pos i u (lt_of_lt_of_le (lt_of_lt_of_le hx0 (hx_mono.monotone (Fin.zero_le i))) hu.1)).le
  have hgt : 0 < ∫ u in x 0..x (Fin.last (n + 1)), f 0 u :=
    intervalIntegral_pos_of_continuousOn_pos (hf_cont 0) (hf_pos 0) hx0
      (hx_mono (Fin.zero_lt_one.trans_le (Fin.le_last 1)))
  exact Finset.sum_pos' hge ⟨0, Finset.mem_univ 0, hgt⟩

/-! ### 2. Unique Equilibrium Temperature and `equilibriumTemp` API -/

/-- Existence and uniqueness of the positive equilibrium temperature `x₀ > 0` satisfying
`∑ i, ∫ u in x i..x₀, f i u = 0` for any nonempty finite family of continuous positive thermal
capacities on `(0, ∞)` and positive initial temperatures. -/
theorem existsUnique_equilibriumTemp {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx_pos : ∀ i, 0 < x i) :
    ∃! x₀ : ℝ, 0 < x₀ ∧ ∑ i, ∫ u in x i..x₀, f i u = 0 := by
  obtain ⟨imin, _, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  let a := x imin
  let b := x imax
  have ha_pos : 0 < a := hx_pos imin
  have ha_le : ∀ i, a ≤ x i := fun i ↦ hmin i (Finset.mem_univ i)
  have hb_ge : ∀ i, x i ≤ b := fun i ↦ hmax i (Finset.mem_univ i)
  have hab : a ≤ b := ha_le imax
  have hsub : Icc a b ⊆ Ioi 0 := fun u hu ↦ lt_of_lt_of_le ha_pos hu.1
  have hcont : ContinuousOn (heatExchangeSum f x) (Icc a b) :=
    (continuousOn_heatExchangeSum hf_cont hx_pos).mono hsub
  have hfa : heatExchangeSum f x a ≤ 0 := heatExchangeSum_nonpos_of_forall_ge hf_pos ha_pos ha_le
  have hfb : 0 ≤ heatExchangeSum f x b := heatExchangeSum_nonneg_of_forall_le hf_pos hx_pos hb_ge
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc hab hcont ⟨hfa, hfb⟩
  have hx₀_pos : 0 < x₀ := hsub hx₀_mem
  have hsmono := strictMonoOn_heatExchangeSum hf_cont hf_pos hx_pos
  refine ⟨x₀, ⟨hx₀_pos, hx₀_eq⟩, ?_⟩
  rintro y ⟨hy_pos, hy_eq⟩
  exact hsmono.injOn hy_pos hx₀_pos (hy_eq.trans hx₀_eq.symm)

/-- Existence and uniqueness of the positive equilibrium temperature `x₀ > 0` for `n + 1` bodies
with continuous positive thermal capacities on `(0, ∞)` and strictly increasing positive initial
temperatures `0 < x 0 < x 1 < ⋯ < x n`. -/
theorem existsUnique_equilibriumTemp_fin {n : ℕ}
    {f : Fin (n + 1) → ℝ → ℝ} {x : Fin (n + 1) → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx0 : 0 < x 0) (hx_mono : StrictMono x) :
    ∃! x₀ : ℝ, 0 < x₀ ∧ ∑ i, ∫ u in x i..x₀, f i u = 0 :=
  existsUnique_equilibriumTemp hf_cont hf_pos fun i ↦
    lt_of_lt_of_le hx0 (hx_mono.monotone (Fin.zero_le i))

/-- Canonical equilibrium temperature associated with thermal capacities `f` and initial
temperatures `x`, defined as the unique positive root of `heatExchangeSum f x` when one exists and
`0` otherwise. -/
noncomputable def equilibriumTemp {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  by classical exact
    if h : ∃ x₀ : ℝ, 0 < x₀ ∧ heatExchangeSum f x x₀ = 0 then Classical.choose h else 0

/-- Unfolding identity for `equilibriumTemp`. -/
lemma equilibriumTemp_def {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (x : ι → ℝ) :
    equilibriumTemp f x =
      by classical exact
        if h : ∃ x₀ : ℝ, 0 < x₀ ∧ heatExchangeSum f x x₀ = 0 then Classical.choose h else 0 := by
  rfl

private lemma equilibriumTemp_spec {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx_pos : ∀ i, 0 < x i) :
    0 < equilibriumTemp f x ∧ heatExchangeSum f x (equilibriumTemp f x) = 0 := by
  classical
  have hex : ∃ x₀ : ℝ, 0 < x₀ ∧ heatExchangeSum f x x₀ = 0 :=
    (existsUnique_equilibriumTemp hf_cont hf_pos hx_pos).exists
  have hdef : equilibriumTemp f x = Classical.choose hex := by
    rw [equilibriumTemp_def, dite_eq_left hex]
  rw [hdef]
  exact Classical.choose_spec hex

/-- The equilibrium temperature `equilibriumTemp f x` is strictly positive whenever all capacities
are continuous and positive on `(0, ∞)` and all initial temperatures are positive. -/
theorem equilibriumTemp_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx_pos : ∀ i, 0 < x i) :
    0 < equilibriumTemp f x :=
  (equilibriumTemp_spec hf_cont hf_pos hx_pos).1

/-- The net heat exchange `heatExchangeSum f x` vanishes at `equilibriumTemp f x`. -/
theorem heatExchangeSum_equilibriumTemp {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx_pos : ∀ i, 0 < x i) :
    heatExchangeSum f x (equilibriumTemp f x) = 0 :=
  (equilibriumTemp_spec hf_cont hf_pos hx_pos).2

/-- Total heat conservation identity `∑ i, ∫ u in x i..equilibriumTemp f x, f i u = 0`. -/
theorem sum_integral_equilibriumTemp_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx_pos : ∀ i, 0 < x i) :
    ∑ i, ∫ u in x i..equilibriumTemp f x, f i u = 0 :=
  heatExchangeSum_equilibriumTemp hf_cont hf_pos hx_pos

/-- Uniqueness characterization: any positive `x₀` at which the total heat exchange vanishes equals
`equilibriumTemp f x`. -/
theorem eq_equilibriumTemp_of_sum_integral_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ} {x₀ : ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx_pos : ∀ i, 0 < x i)
    (hx₀_pos : 0 < x₀) (hx₀_eq : ∑ i, ∫ u in x i..x₀, f i u = 0) :
    x₀ = equilibriumTemp f x := by
  have huniq := existsUnique_equilibriumTemp hf_cont hf_pos hx_pos
  exact huniq.unique ⟨hx₀_pos, hx₀_eq⟩
    ⟨equilibriumTemp_pos hf_cont hf_pos hx_pos,
      sum_integral_equilibriumTemp_eq_zero hf_cont hf_pos hx_pos⟩

/-- Necessary and sufficient condition for `equilibriumTemp f x` to equal `x₀`. -/
theorem equilibriumTemp_eq_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ} {x₀ : ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx_pos : ∀ i, 0 < x i) :
    equilibriumTemp f x = x₀ ↔ 0 < x₀ ∧ ∑ i, ∫ u in x i..x₀, f i u = 0 := by
  constructor
  · rintro rfl
    exact ⟨equilibriumTemp_pos hf_cont hf_pos hx_pos,
      sum_integral_equilibriumTemp_eq_zero hf_cont hf_pos hx_pos⟩
  · rintro ⟨hx₀_pos, hx₀_eq⟩
    exact (eq_equilibriumTemp_of_sum_integral_eq_zero hf_cont hf_pos hx_pos hx₀_pos hx₀_eq).symm

/-- If every initial temperature lies in `[a, b]` with `0 < a`, then `equilibriumTemp f x` also
lies in `[a, b]`. -/
theorem equilibriumTemp_mem_Icc_of_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ} {a b : ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (ha : 0 < a) (ha_le : ∀ i, a ≤ x i) (hb_ge : ∀ i, x i ≤ b) :
    equilibriumTemp f x ∈ Icc a b := by
  have hx_pos : ∀ i, 0 < x i := fun i ↦ lt_of_lt_of_le ha (ha_le i)
  have ⟨i₀⟩ := ‹Nonempty ι›
  have hab : a ≤ b := (ha_le i₀).trans (hb_ge i₀)
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hsmono := strictMonoOn_heatExchangeSum hf_cont hf_pos hx_pos
  have hx₀_pos := equilibriumTemp_pos hf_cont hf_pos hx_pos
  have hx₀_zero := heatExchangeSum_equilibriumTemp hf_cont hf_pos hx_pos
  have hfa := heatExchangeSum_nonpos_of_forall_ge hf_pos ha ha_le
  have hfb := heatExchangeSum_nonneg_of_forall_le hf_pos hx_pos hb_ge
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have := hsmono hx₀_pos ha hlt
    linarith
  · by_contra hgt
    push Not at hgt
    have := hsmono hb hx₀_pos hgt
    linarith

/-- If every initial temperature belongs to a convex set `s ⊆ ℝ`, then `equilibriumTemp f x ∈ s`. -/
theorem equilibriumTemp_mem_of_convex {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ} {s : Set ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx_pos : ∀ i, 0 < x i)
    (hs : Convex ℝ s) (hx_mem : ∀ i, x i ∈ s) :
    equilibriumTemp f x ∈ s := by
  obtain ⟨imin, _, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hmem := equilibriumTemp_mem_Icc_of_bounds hf_cont hf_pos (hx_pos imin)
    (fun i ↦ hmin i (Finset.mem_univ i)) (fun i ↦ hmax i (Finset.mem_univ i))
  exact hs.ordConnected.out (hx_mem imin) (hx_mem imax) hmem

/-- For strictly ordered positive temperatures `x : Fin (n + 1) → ℝ`, the equilibrium temperature
lies in `[x 0, x (Fin.last n)]`. -/
theorem equilibriumTemp_mem_Icc_fin {n : ℕ}
    {f : Fin (n + 1) → ℝ → ℝ} {x : Fin (n + 1) → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx0 : 0 < x 0) (hx_mono : StrictMono x) :
    equilibriumTemp f x ∈ Icc (x 0) (x (Fin.last n)) :=
  equilibriumTemp_mem_Icc_of_bounds hf_cont hf_pos hx0
    (fun i ↦ hx_mono.monotone (Fin.zero_le i))
    (fun i ↦ hx_mono.monotone (Fin.le_last i))

/-- For at least two strictly ordered positive temperatures `x : Fin (n + 2) → ℝ`, the equilibrium
temperature lies strictly inside the open interval `(x 0, x (Fin.last (n + 1)))`. -/
theorem equilibriumTemp_mem_Ioo_fin {n : ℕ}
    {f : Fin (n + 2) → ℝ → ℝ} {x : Fin (n + 2) → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx0 : 0 < x 0) (hx_mono : StrictMono x) :
    equilibriumTemp f x ∈ Ioo (x 0) (x (Fin.last (n + 1))) := by
  have hx_pos : ∀ i, 0 < x i := fun i ↦ lt_of_lt_of_le hx0 (hx_mono.monotone (Fin.zero_le i))
  have hmem := equilibriumTemp_mem_Icc_fin hf_cont hf_pos hx0 hx_mono
  have hx₀_zero := heatExchangeSum_equilibriumTemp hf_cont hf_pos hx_pos
  have hf0 := heatExchangeSum_first_neg hf_cont hf_pos hx0 hx_mono
  have hfl := heatExchangeSum_last_pos hf_cont hf_pos hx0 hx_mono
  refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
  · intro heq
    rw [← heq] at hx₀_zero
    linarith
  · intro heq
    rw [heq] at hx₀_zero
    linarith

/-! ### 3. Monotone-Weight Integrability and Integral Inequalities -/

/-- If `f` is continuous on `(0, ∞)` and `g` is monotone on a convex set `s` containing positive
endpoints `a, b`, then `u ↦ f u * g u` is interval-integrable on `a..b`. -/
theorem intervalIntegrable_mul_of_monotoneOn {f g : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (ha : 0 < a) (hb : 0 < b)
    (hs : Convex ℝ s) (ha_mem : a ∈ s) (hb_mem : b ∈ s) (hg : MonotoneOn g s) :
    IntervalIntegrable (fun u ↦ f u * g u) volume a b := by
  have huIcc_s : uIcc a b ⊆ s := hs.ordConnected.uIcc_subset ha_mem hb_mem
  have hg_int : IntervalIntegrable g volume a b := (hg.mono huIcc_s).intervalIntegrable
  have hf_uIcc : ContinuousOn f (uIcc a b) := hf_cont.mono (uIcc_subset_Ioi_zero ha hb)
  exact hg_int.continuousOn_mul hf_uIcc

/-- If `f` is continuous on `(0, ∞)` and `g` is antitone on a convex set `s` containing positive
endpoints `a, b`, then `u ↦ f u * g u` is interval-integrable on `a..b`. -/
theorem intervalIntegrable_mul_of_antitoneOn {f g : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (ha : 0 < a) (hb : 0 < b)
    (hs : Convex ℝ s) (ha_mem : a ∈ s) (hb_mem : b ∈ s) (hg : AntitoneOn g s) :
    IntervalIntegrable (fun u ↦ f u * g u) volume a b := by
  have huIcc_s : uIcc a b ⊆ s := hs.ordConnected.uIcc_subset ha_mem hb_mem
  have hg_int : IntervalIntegrable g volume a b := (hg.mono huIcc_s).intervalIntegrable
  have hf_uIcc : ContinuousOn f (uIcc a b) := hf_cont.mono (uIcc_subset_Ioi_zero ha hb)
  exact hg_int.continuousOn_mul hf_uIcc

private lemma mul_const_le_mul_of_antitoneOn_interval {f g : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hf_nonneg : ∀ u ∈ uIcc a b, 0 ≤ f u)
    (hs : Convex ℝ s) (ha_mem : a ∈ s) (hb_mem : b ∈ s)
    (hg : AntitoneOn g s)
    (hf_int : IntervalIntegrable f volume a b)
    (hfg_int : IntervalIntegrable (fun u ↦ f u * g u) volume a b) :
    ∫ u in a..b, f u * g b ≤ ∫ u in a..b, f u * g u := by
  have huIcc_s : uIcc a b ⊆ s := hs.ordConnected.uIcc_subset ha_mem hb_mem
  rcases le_total a b with hab | hba
  · refine intervalIntegral.integral_mono_on hab (hf_int.mul_const (g b)) hfg_int ?_
    intro u hu
    have hu_uIcc : u ∈ uIcc a b := (uIcc_of_le hab).symm ▸ hu
    exact mul_le_mul_of_nonneg_left (hg (huIcc_s hu_uIcc) hb_mem hu.2) (hf_nonneg u hu_uIcc)
  · rw [intervalIntegral.integral_symm b a (f := fun u ↦ f u * g b),
      intervalIntegral.integral_symm b a (f := fun u ↦ f u * g u)]
    refine neg_le_neg (intervalIntegral.integral_mono_on hba hfg_int.symm
      (hf_int.symm.mul_const (g b)) ?_)
    intro u hu
    have hu_uIcc : u ∈ uIcc a b := (uIcc_of_ge hba).symm ▸ hu
    exact mul_le_mul_of_nonneg_left (hg hb_mem (huIcc_s hu_uIcc) hu.1) (hf_nonneg u hu_uIcc)

private lemma mul_le_mul_const_of_monotoneOn_interval {f g : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hf_nonneg : ∀ u ∈ uIcc a b, 0 ≤ f u)
    (hs : Convex ℝ s) (ha_mem : a ∈ s) (hb_mem : b ∈ s)
    (hg : MonotoneOn g s)
    (hf_int : IntervalIntegrable f volume a b)
    (hfg_int : IntervalIntegrable (fun u ↦ f u * g u) volume a b) :
    ∫ u in a..b, f u * g u ≤ ∫ u in a..b, f u * g b := by
  have huIcc_s : uIcc a b ⊆ s := hs.ordConnected.uIcc_subset ha_mem hb_mem
  rcases le_total a b with hab | hba
  · refine intervalIntegral.integral_mono_on hab hfg_int (hf_int.mul_const (g b)) ?_
    intro u hu
    have hu_uIcc : u ∈ uIcc a b := (uIcc_of_le hab).symm ▸ hu
    exact mul_le_mul_of_nonneg_left (hg (huIcc_s hu_uIcc) hb_mem hu.2) (hf_nonneg u hu_uIcc)
  · rw [intervalIntegral.integral_symm b a (f := fun u ↦ f u * g u),
      intervalIntegral.integral_symm b a (f := fun u ↦ f u * g b)]
    refine neg_le_neg (intervalIntegral.integral_mono_on hba (hf_int.symm.mul_const (g b))
      hfg_int.symm ?_)
    intro u hu
    have hu_uIcc : u ∈ uIcc a b := (uIcc_of_ge hba).symm ▸ hu
    exact mul_le_mul_of_nonneg_left (hg hb_mem (huIcc_s hu_uIcc) hu.1) (hf_nonneg u hu_uIcc)

/-- Antitone-weight equilibrium integral inequality on ordered `Fin (n + 1)` temperatures: if `f i`
are continuous and positive on `(0, ∞)`, `0 < x 0 < x 1 < ⋯ < x n`, and `g` is antitone and
integrable on `[x 0, x n]`, then `0 ≤ ∑ i, ∫ u in x i..equilibriumTemp f x, f i u * g u`. -/
theorem sum_integral_mul_nonneg_of_antitoneOn_fin {n : ℕ}
    {f : Fin (n + 1) → ℝ → ℝ} {x : Fin (n + 1) → ℝ} {g : ℝ → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx0 : 0 < x 0) (hx_mono : StrictMono x)
    (hg_anti : AntitoneOn g (Icc (x 0) (x (Fin.last n))))
    (hg_int : IntegrableOn g (Icc (x 0) (x (Fin.last n))) volume) :
    0 ≤ ∑ i, ∫ u in x i..equilibriumTemp f x, f i u * g u := by
  let x₀ := equilibriumTemp f x
  let I := Icc (x 0) (x (Fin.last n))
  have hx_pos : ∀ i, 0 < x i := fun i ↦ lt_of_lt_of_le hx0 (hx_mono.monotone (Fin.zero_le i))
  have hx_mem : ∀ i, x i ∈ I := fun i ↦
    ⟨hx_mono.monotone (Fin.zero_le i), hx_mono.monotone (Fin.le_last i)⟩
  have hx₀_mem : x₀ ∈ I := equilibriumTemp_mem_Icc_fin hf_cont hf_pos hx0 hx_mono
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le hx0 hx₀_mem.1
  have hsum_zero : ∑ i, ∫ u in x i..x₀, f i u = 0 :=
    sum_integral_equilibriumTemp_eq_zero hf_cont hf_pos hx_pos
  have hterm : ∀ i, ∫ u in x i..x₀, f i u * g x₀ ≤ ∫ u in x i..x₀, f i u * g u := by
    intro i
    have huIcc_sub : uIcc (x i) x₀ ⊆ I :=
      (convex_Icc (x 0) (x (Fin.last n))).ordConnected.uIcc_subset (hx_mem i) hx₀_mem
    have hg_interval : IntervalIntegrable g volume (x i) x₀ :=
      (hg_int.mono_set huIcc_sub).intervalIntegrable
    have hf_uIcc : ContinuousOn (f i) (uIcc (x i) x₀) :=
      (hf_cont i).mono (uIcc_subset_Ioi_zero (hx_pos i) hx₀_pos)
    have hfg_interval : IntervalIntegrable (fun u ↦ f i u * g u) volume (x i) x₀ :=
      hg_interval.continuousOn_mul hf_uIcc
    exact mul_const_le_mul_of_antitoneOn_interval
      (fun u hu ↦ (hf_pos i u (uIcc_subset_Ioi_zero (hx_pos i) hx₀_pos hu)).le)
      (convex_Icc _ _) (hx_mem i) hx₀_mem hg_anti hf_uIcc.intervalIntegrable hfg_interval
  have hsum_const : ∑ i, ∫ u in x i..x₀, f i u * g x₀ = 0 := by
    simp_rw [intervalIntegral.integral_mul_const, ← Finset.sum_mul, hsum_zero, zero_mul]
  have hsum_le : ∑ i, ∫ u in x i..x₀, f i u * g x₀ ≤ ∑ i, ∫ u in x i..x₀, f i u * g u :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  exact hsum_const.symm.trans_le hsum_le

/-- Monotone-weight equilibrium integral inequality on ordered `Fin (n + 1)` temperatures: if `f i`
are continuous and positive on `(0, ∞)`, `0 < x 0 < x 1 < ⋯ < x n`, and `g` is monotone and
integrable on `[x 0, x n]`, then `∑ i, ∫ u in x i..equilibriumTemp f x, f i u * g u ≤ 0`. -/
theorem sum_integral_mul_nonpos_of_monotoneOn_fin {n : ℕ}
    {f : Fin (n + 1) → ℝ → ℝ} {x : Fin (n + 1) → ℝ} {g : ℝ → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx0 : 0 < x 0) (hx_mono : StrictMono x)
    (hg_mono : MonotoneOn g (Icc (x 0) (x (Fin.last n))))
    (hg_int : IntegrableOn g (Icc (x 0) (x (Fin.last n))) volume) :
    ∑ i, ∫ u in x i..equilibriumTemp f x, f i u * g u ≤ 0 := by
  let x₀ := equilibriumTemp f x
  let I := Icc (x 0) (x (Fin.last n))
  have hx_pos : ∀ i, 0 < x i := fun i ↦ lt_of_lt_of_le hx0 (hx_mono.monotone (Fin.zero_le i))
  have hx_mem : ∀ i, x i ∈ I := fun i ↦
    ⟨hx_mono.monotone (Fin.zero_le i), hx_mono.monotone (Fin.le_last i)⟩
  have hx₀_mem : x₀ ∈ I := equilibriumTemp_mem_Icc_fin hf_cont hf_pos hx0 hx_mono
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le hx0 hx₀_mem.1
  have hsum_zero : ∑ i, ∫ u in x i..x₀, f i u = 0 :=
    sum_integral_equilibriumTemp_eq_zero hf_cont hf_pos hx_pos
  have hterm : ∀ i, ∫ u in x i..x₀, f i u * g u ≤ ∫ u in x i..x₀, f i u * g x₀ := by
    intro i
    have huIcc_sub : uIcc (x i) x₀ ⊆ I :=
      (convex_Icc (x 0) (x (Fin.last n))).ordConnected.uIcc_subset (hx_mem i) hx₀_mem
    have hg_interval : IntervalIntegrable g volume (x i) x₀ :=
      (hg_int.mono_set huIcc_sub).intervalIntegrable
    have hf_uIcc : ContinuousOn (f i) (uIcc (x i) x₀) :=
      (hf_cont i).mono (uIcc_subset_Ioi_zero (hx_pos i) hx₀_pos)
    have hfg_interval : IntervalIntegrable (fun u ↦ f i u * g u) volume (x i) x₀ :=
      hg_interval.continuousOn_mul hf_uIcc
    exact mul_le_mul_const_of_monotoneOn_interval
      (fun u hu ↦ (hf_pos i u (uIcc_subset_Ioi_zero (hx_pos i) hx₀_pos hu)).le)
      (convex_Icc _ _) (hx_mem i) hx₀_mem hg_mono hf_uIcc.intervalIntegrable hfg_interval
  have hsum_const : ∑ i, ∫ u in x i..x₀, f i u * g x₀ = 0 := by
    simp_rw [intervalIntegral.integral_mul_const, ← Finset.sum_mul, hsum_zero, zero_mul]
  have hsum_le : ∑ i, ∫ u in x i..x₀, f i u * g u ≤ ∑ i, ∫ u in x i..x₀, f i u * g x₀ :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  exact hsum_le.trans_eq hsum_const

/-- General convex-domain antitone-weight inequality: for any nonempty finite family of continuous
positive capacities `f i` on `(0, ∞)`, positive temperatures `x i ∈ s` in a convex set `s`, and
`g` antitone on `s`, we have `0 ≤ ∑ i, ∫ u in x i..equilibriumTemp f x, f i u * g u`. -/
theorem sum_integral_mul_nonneg_of_antitoneOn {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx_pos : ∀ i, 0 < x i)
    (hs : Convex ℝ s) (hx_mem : ∀ i, x i ∈ s) (hg : AntitoneOn g s) :
    0 ≤ ∑ i, ∫ u in x i..equilibriumTemp f x, f i u * g u := by
  let x₀ := equilibriumTemp f x
  have hx₀_pos : 0 < x₀ := equilibriumTemp_pos hf_cont hf_pos hx_pos
  have hx₀_mem : x₀ ∈ s := equilibriumTemp_mem_of_convex hf_cont hf_pos hx_pos hs hx_mem
  have hsum_zero : ∑ i, ∫ u in x i..x₀, f i u = 0 :=
    sum_integral_equilibriumTemp_eq_zero hf_cont hf_pos hx_pos
  have hterm : ∀ i, ∫ u in x i..x₀, f i u * g x₀ ≤ ∫ u in x i..x₀, f i u * g u := by
    intro i
    exact mul_const_le_mul_of_antitoneOn_interval
      (fun u hu ↦ (hf_pos i u (uIcc_subset_Ioi_zero (hx_pos i) hx₀_pos hu)).le)
      hs (hx_mem i) hx₀_mem hg
      (intervalIntegrable_of_continuousOn_Ioi (hf_cont i) (hx_pos i) hx₀_pos)
      (intervalIntegrable_mul_of_antitoneOn (hf_cont i) (hx_pos i) hx₀_pos hs (hx_mem i)
        hx₀_mem hg)
  have hsum_const : ∑ i, ∫ u in x i..x₀, f i u * g x₀ = 0 := by
    simp_rw [intervalIntegral.integral_mul_const, ← Finset.sum_mul, hsum_zero, zero_mul]
  have hsum_le : ∑ i, ∫ u in x i..x₀, f i u * g x₀ ≤ ∑ i, ∫ u in x i..x₀, f i u * g u :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  exact hsum_const.symm.trans_le hsum_le

/-- General convex-domain monotone-weight inequality: for any nonempty finite family of continuous
positive capacities `f i` on `(0, ∞)`, positive temperatures `x i ∈ s` in a convex set `s`, and
`g` monotone on `s`, we have `∑ i, ∫ u in x i..equilibriumTemp f x, f i u * g u ≤ 0`. -/
theorem sum_integral_mul_nonpos_of_monotoneOn {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx_pos : ∀ i, 0 < x i)
    (hs : Convex ℝ s) (hx_mem : ∀ i, x i ∈ s) (hg : MonotoneOn g s) :
    ∑ i, ∫ u in x i..equilibriumTemp f x, f i u * g u ≤ 0 := by
  have h := sum_integral_mul_nonneg_of_antitoneOn hf_cont hf_pos hx_pos hs hx_mem hg.neg
  have hrew : (∑ i, ∫ u in x i..equilibriumTemp f x, f i u * (-g u)) =
      -(∑ i, ∫ u in x i..equilibriumTemp f x, f i u * g u) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [mul_neg, intervalIntegral.integral_neg]
  linarith

private lemma mul_const_lt_mul_of_strictAntiOn_interval {f g : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hf_pos : ∀ u ∈ Ioi 0, 0 < f u)
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hs : Convex ℝ s) (ha_mem : a ∈ s) (hb_mem : b ∈ s)
    (hg : StrictAntiOn g s) :
    ∫ u in a..b, f u * g b < ∫ u in a..b, f u * g u := by
  have huIcc_s : uIcc a b ⊆ s := hs.ordConnected.uIcc_subset ha_mem hb_mem
  have hf_int := intervalIntegrable_of_continuousOn_Ioi hf_cont ha hb
  have hfg_int := intervalIntegrable_mul_of_antitoneOn hf_cont ha hb hs ha_mem hb_mem hg.antitoneOn
  rw [← sub_pos, ← intervalIntegral.integral_sub hfg_int (hf_int.mul_const (g b))]
  have hsub_int : IntervalIntegrable (fun u ↦ f u * g u - f u * g b) volume a b :=
    hfg_int.sub (hf_int.mul_const (g b))
  rcases hne.lt_or_gt with hab | hba
  · refine intervalIntegral.intervalIntegral_pos_of_pos_on hsub_int ?_ hab
    intro u hu
    have hu_s : u ∈ s := huIcc_s ((uIcc_of_le hab.le).symm ▸ Ioo_subset_Icc_self hu)
    have hfu : 0 < f u := hf_pos u (lt_of_lt_of_le ha hu.1.le)
    have hgu : g b < g u := hg hu_s hb_mem hu.2
    nlinarith
  · rw [intervalIntegral.integral_symm b a]
    have hneg_eq : -(∫ u in b..a, f u * g u - f u * g b) =
        ∫ u in b..a, f u * g b - f u * g u := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      ring
    rw [hneg_eq]
    have hrev_int : IntervalIntegrable (fun u ↦ f u * g b - f u * g u) volume b a :=
      (hf_int.symm.mul_const (g b)).sub hfg_int.symm
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hrev_int ?_ hba
    intro u hu
    have hu_s : u ∈ s := huIcc_s ((uIcc_of_ge hba.le).symm ▸ Ioo_subset_Icc_self hu)
    have hfu : 0 < f u := hf_pos u (lt_of_lt_of_le hb hu.1.le)
    have hgu : g u < g b := hg hb_mem hu_s hu.1
    nlinarith

/-- Strict antitone-weight inequality: if `g` is strictly antitone on a convex set `s` containing
all initial temperatures `x i > 0` and at least two bodies have distinct initial temperatures, then
`0 < ∑ i, ∫ u in x i..equilibriumTemp f x, f i u * g u`. -/
theorem sum_integral_mul_pos_of_strictAntiOn {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx_pos : ∀ i, 0 < x i)
    (hs : Convex ℝ s) (hx_mem : ∀ i, x i ∈ s)
    (hg : StrictAntiOn g s) (hne : ∃ i j, x i ≠ x j) :
    0 < ∑ i, ∫ u in x i..equilibriumTemp f x, f i u * g u := by
  let x₀ := equilibriumTemp f x
  have hx₀_pos : 0 < x₀ := equilibriumTemp_pos hf_cont hf_pos hx_pos
  have hx₀_mem : x₀ ∈ s := equilibriumTemp_mem_of_convex hf_cont hf_pos hx_pos hs hx_mem
  have hsum_zero : ∑ i, ∫ u in x i..x₀, f i u = 0 :=
    sum_integral_equilibriumTemp_eq_zero hf_cont hf_pos hx_pos
  obtain ⟨i₁, i₂, hi₁₂⟩ := hne
  have hex_ne : ∃ k, x k ≠ x₀ := by
    by_cases h1 : x i₁ = x₀
    · exact ⟨i₂, fun h2 ↦ hi₁₂ (h1.trans h2.symm)⟩
    · exact ⟨i₁, h1⟩
  obtain ⟨k, hk_ne⟩ := hex_ne
  have hle : ∀ i ∈ Finset.univ, ∫ u in x i..x₀, f i u * g x₀ ≤ ∫ u in x i..x₀, f i u * g u := by
    intro i _
    exact mul_const_le_mul_of_antitoneOn_interval
      (fun u hu ↦ (hf_pos i u (uIcc_subset_Ioi_zero (hx_pos i) hx₀_pos hu)).le)
      hs (hx_mem i) hx₀_mem hg.antitoneOn
      (intervalIntegrable_of_continuousOn_Ioi (hf_cont i) (hx_pos i) hx₀_pos)
      (intervalIntegrable_mul_of_antitoneOn (hf_cont i) (hx_pos i) hx₀_pos hs (hx_mem i)
        hx₀_mem hg.antitoneOn)
  have hlt : ∫ u in x k..x₀, f k u * g x₀ < ∫ u in x k..x₀, f k u * g u :=
    mul_const_lt_mul_of_strictAntiOn_interval (hf_cont k) (hf_pos k) (hx_pos k) hx₀_pos hk_ne
      hs (hx_mem k) hx₀_mem hg
  have hsum_lt := Finset.sum_lt_sum hle ⟨k, Finset.mem_univ k, hlt⟩
  have hsum_const : ∑ i, ∫ u in x i..x₀, f i u * g x₀ = 0 := by
    simp_rw [intervalIntegral.integral_mul_const, ← Finset.sum_mul, hsum_zero, zero_mul]
  exact hsum_const.symm.trans_lt hsum_lt

/-- Strict monotone-weight inequality: if `g` is strictly monotone on a convex set `s` containing
all initial temperatures `x i > 0` and at least two bodies have distinct initial temperatures, then
`∑ i, ∫ u in x i..equilibriumTemp f x, f i u * g u < 0`. -/
theorem sum_integral_mul_neg_of_strictMonoOn {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx_pos : ∀ i, 0 < x i)
    (hs : Convex ℝ s) (hx_mem : ∀ i, x i ∈ s)
    (hg : StrictMonoOn g s) (hne : ∃ i j, x i ≠ x j) :
    ∑ i, ∫ u in x i..equilibriumTemp f x, f i u * g u < 0 := by
  have h := sum_integral_mul_pos_of_strictAntiOn hf_cont hf_pos hx_pos hs hx_mem hg.neg hne
  have hrew : (∑ i, ∫ u in x i..equilibriumTemp f x, f i u * (-g u)) =
      -(∑ i, ∫ u in x i..equilibriumTemp f x, f i u * g u) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [mul_neg, intervalIntegral.integral_neg]
  linarith

/-! ### 4. Thermodynamic Entropy Production Inequality -/

/-- Second law of thermodynamics for isolated multi-body thermal equilibration: the total entropy
change `∑ i, ∫ u in x i..equilibriumTemp f x, f i u / u` is always non-negative. -/
theorem thermodynamic_entropy_change_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx_pos : ∀ i, 0 < x i) :
    0 ≤ ∑ i, ∫ u in x i..equilibriumTemp f x, f i u / u := by
  have h := sum_integral_mul_nonneg_of_antitoneOn hf_cont hf_pos hx_pos
    (convex_Ioi (0 : ℝ)) hx_pos strictAntiOn_inv_pos.antitoneOn
  simpa only [div_eq_mul_inv] using h

/-- Strict thermodynamic entropy production: whenever at least two bodies start at distinct
positive temperatures, the total entropy change
`∑ i, ∫ u in x i..equilibriumTemp f x, f i u / u` is strictly positive. -/
theorem thermodynamic_entropy_change_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx_pos : ∀ i, 0 < x i) (hne : ∃ i j, x i ≠ x j) :
    0 < ∑ i, ∫ u in x i..equilibriumTemp f x, f i u / u := by
  have h := sum_integral_mul_pos_of_strictAntiOn hf_cont hf_pos hx_pos
    (convex_Ioi (0 : ℝ)) hx_pos strictAntiOn_inv_pos hne
  simpa only [div_eq_mul_inv] using h

/-- Specialization of non-negative entropy production to ordered `Fin (n + 1)` temperatures. -/
theorem thermodynamic_entropy_change_nonneg_fin {n : ℕ}
    {f : Fin (n + 1) → ℝ → ℝ} {x : Fin (n + 1) → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx0 : 0 < x 0) (hx_mono : StrictMono x) :
    0 ≤ ∑ i, ∫ u in x i..equilibriumTemp f x, f i u / u :=
  thermodynamic_entropy_change_nonneg hf_cont hf_pos fun i ↦
    lt_of_lt_of_le hx0 (hx_mono.monotone (Fin.zero_le i))

/-- Specialization of strictly positive entropy production to at least two strictly ordered
temperatures `x : Fin (n + 2) → ℝ`. -/
theorem thermodynamic_entropy_change_pos_fin {n : ℕ}
    {f : Fin (n + 2) → ℝ → ℝ} {x : Fin (n + 2) → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0))
    (hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u)
    (hx0 : 0 < x 0) (hx_mono : StrictMono x) :
    0 < ∑ i, ∫ u in x i..equilibriumTemp f x, f i u / u :=
  thermodynamic_entropy_change_pos hf_cont hf_pos
    (fun i ↦ lt_of_lt_of_le hx0 (hx_mono.monotone (Fin.zero_le i)))
    ⟨0, 1, (hx_mono Fin.zero_lt_one).ne⟩

/-! ### 5. Non-Negative Integrable Heat Capacities and Non-Uniqueness -/

/-- Existence of an equilibrium temperature `x₀ ∈ [a, b]` when continuity and strict positivity of
`f i` are relaxed to non-negativity and Lebesgue integrability on `[a, b]`. -/
theorem exists_equilibrium_of_nonneg_integrableOn {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hx : ∀ i, x i ∈ Icc a b)
    (hf_int : ∀ i, IntegrableOn (f i) (Icc a b) volume)
    (hf_nonneg : ∀ i, ∀ u ∈ Icc a b, 0 ≤ f i u) :
    ∃ x₀ ∈ Icc a b, ∑ i, ∫ u in x i..x₀, f i u = 0 := by
  have huIcc_eq : uIcc a b = Icc a b := uIcc_of_le hab
  have hcont_i : ∀ i, ContinuousOn (fun t ↦ ∫ u in x i..t, f i u) (Icc a b) := by
    intro i
    have hint : IntervalIntegrable (f i) volume a b :=
      (huIcc_eq.symm ▸ hf_int i).intervalIntegrable
    have hxi : x i ∈ uIcc a b := huIcc_eq.symm ▸ hx i
    simpa only [huIcc_eq] using intervalIntegral.continuousOn_primitive_interval' hint hxi
  have hcont : ContinuousOn (heatExchangeSum f x) (Icc a b) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ hcont_i i
  have hfa : heatExchangeSum f x a ≤ 0 := by
    rw [heatExchangeSum_def]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [intervalIntegral.integral_symm]
    have hnn : 0 ≤ ∫ u in a..x i, f i u :=
      intervalIntegral.integral_nonneg (hx i).1 fun u hu ↦
        hf_nonneg i u ⟨hu.1, hu.2.trans (hx i).2⟩
    linarith
  have hfb : 0 ≤ heatExchangeSum f x b := by
    rw [heatExchangeSum_def]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact intervalIntegral.integral_nonneg (hx i).2 fun u hu ↦
      hf_nonneg i u ⟨(hx i).1.trans hu.1, hu.2⟩
  exact intermediate_value_Icc hab hcont ⟨hfa, hfb⟩

/-- Uniqueness of the equilibrium temperature `x₀ ∈ [a, b]` for strictly positive
Lebesgue-integrable capacities on `[a, b]` without any continuity assumption: strict positivity of
`f i` on `[a, b]` alone makes `t ↦ ∑ i, ∫ u in x i..t, f i u` strictly increasing on `[a, b]`. -/
theorem existsUnique_equilibrium_of_pos_integrableOn {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hx : ∀ i, x i ∈ Icc a b)
    (hf_int : ∀ i, IntegrableOn (f i) (Icc a b) volume)
    (hf_pos : ∀ i, ∀ u ∈ Icc a b, 0 < f i u) :
    ∃! x₀ : ℝ, x₀ ∈ Icc a b ∧ ∑ i, ∫ u in x i..x₀, f i u = 0 := by
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := exists_equilibrium_of_nonneg_integrableOn hab hx hf_int
    (fun i u hu ↦ (hf_pos i u hu).le)
  have hsmono : StrictMonoOn (heatExchangeSum f x) (Icc a b) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    have hsub_eq : heatExchangeSum f x t₂ - heatExchangeSum f x t₁ =
        ∑ i, ∫ u in t₁..t₂, f i u := by
      rw [heatExchangeSum_def, heatExchangeSum_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : IntervalIntegrable (f i) volume (x i) t₁ :=
        ((hf_int i).mono_set
          ((convex_Icc a b).ordConnected.uIcc_subset (hx i) ht₁)).intervalIntegrable
      have h2 : IntervalIntegrable (f i) volume t₁ t₂ :=
        ((hf_int i).mono_set
          ((convex_Icc a b).ordConnected.uIcc_subset ht₁ ht₂)).intervalIntegrable
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hpos : 0 < ∑ i, ∫ u in t₁..t₂, f i u := by
      refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
      have hint : IntervalIntegrable (f i) volume t₁ t₂ :=
        ((hf_int i).mono_set
          ((convex_Icc a b).ordConnected.uIcc_subset ht₁ ht₂)).intervalIntegrable
      exact intervalIntegral.intervalIntegral_pos_of_pos_on hint
        (fun u hu ↦ hf_pos i u ⟨ht₁.1.trans hu.1.le, hu.2.le.trans ht₂.2⟩) hlt
    linarith
  refine ⟨x₀, ⟨hx₀_mem, hx₀_eq⟩, ?_⟩
  rintro y ⟨hy_mem, hy_eq⟩
  exact hsmono.injOn hy_mem hx₀_mem (hy_eq.trans hx₀_eq.symm)

private lemma intervalIntegrable_mul_of_integrableOn_antitoneOn {f g : ℝ → ℝ} {a b c d : ℝ}
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b)
    (hf_int : IntegrableOn f (Icc a b) volume)
    (hg_anti : AntitoneOn g (Icc a b)) :
    IntervalIntegrable (fun u ↦ f u * g u) volume c d := by
  have huIcc_sub : uIcc c d ⊆ Icc a b :=
    (convex_Icc a b).ordConnected.uIcc_subset hc hd
  have hf_sub : IntegrableOn f (uIcc c d) volume := hf_int.mono_set huIcc_sub
  have hg_lp : MemLp g ∞ (volume.restrict (uIcc c d)) :=
    (hg_anti.mono huIcc_sub).memLp_isCompact isCompact_uIcc
  have hfg_sub : IntegrableOn (fun u ↦ f u * g u) (uIcc c d) volume :=
    Integrable.mul_of_top_left hf_sub hg_lp
  exact hfg_sub.intervalIntegrable

/-- Persistence of the antitone-weight integral inequality when the capacities `f i` are merely
non-negative and integrable on `[a, b]` and `x₀ ∈ [a, b]` is any equilibrium point satisfying
`∑ i, ∫ u in x i..x₀, f i u = 0`. -/
theorem sum_integral_mul_nonneg_of_nonneg_integrableOn {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ} {g : ℝ → ℝ} {a b x₀ : ℝ}
    (hx : ∀ i, x i ∈ Icc a b) (hx₀ : x₀ ∈ Icc a b)
    (hf_int : ∀ i, IntegrableOn (f i) (Icc a b) volume)
    (hf_nonneg : ∀ i, ∀ u ∈ Icc a b, 0 ≤ f i u)
    (heq : ∑ i, ∫ u in x i..x₀, f i u = 0)
    (hg_anti : AntitoneOn g (Icc a b)) :
    0 ≤ ∑ i, ∫ u in x i..x₀, f i u * g u := by
  have hterm : ∀ i, ∫ u in x i..x₀, f i u * g x₀ ≤ ∫ u in x i..x₀, f i u * g u := by
    intro i
    have huIcc_sub : uIcc (x i) x₀ ⊆ Icc a b :=
      (convex_Icc a b).ordConnected.uIcc_subset (hx i) hx₀
    exact mul_const_le_mul_of_antitoneOn_interval
      (fun u hu ↦ hf_nonneg i u (huIcc_sub hu))
      (convex_Icc a b) (hx i) hx₀ hg_anti
      ((hf_int i).mono_set huIcc_sub).intervalIntegrable
      (intervalIntegrable_mul_of_integrableOn_antitoneOn (hx i) hx₀ (hf_int i) hg_anti)
  have hsum_const : ∑ i, ∫ u in x i..x₀, f i u * g x₀ = 0 := by
    simp_rw [intervalIntegral.integral_mul_const, ← Finset.sum_mul, heq, zero_mul]
  have hsum_le : ∑ i, ∫ u in x i..x₀, f i u * g x₀ ≤ ∑ i, ∫ u in x i..x₀, f i u * g u :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  exact hsum_const.symm.trans_le hsum_le

/-- Persistence of the monotone-weight integral inequality when the capacities `f i` are merely
non-negative and integrable on `[a, b]` and `x₀ ∈ [a, b]` is any equilibrium point satisfying
`∑ i, ∫ u in x i..x₀, f i u = 0`. -/
theorem sum_integral_mul_nonpos_of_nonneg_integrableOn {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} {x : ι → ℝ} {g : ℝ → ℝ} {a b x₀ : ℝ}
    (hx : ∀ i, x i ∈ Icc a b) (hx₀ : x₀ ∈ Icc a b)
    (hf_int : ∀ i, IntegrableOn (f i) (Icc a b) volume)
    (hf_nonneg : ∀ i, ∀ u ∈ Icc a b, 0 ≤ f i u)
    (heq : ∑ i, ∫ u in x i..x₀, f i u = 0)
    (hg_mono : MonotoneOn g (Icc a b)) :
    ∑ i, ∫ u in x i..x₀, f i u * g u ≤ 0 := by
  have h := sum_integral_mul_nonneg_of_nonneg_integrableOn hx hx₀ hf_int hf_nonneg heq hg_mono.neg
  have hrew : (∑ i, ∫ u in x i..x₀, f i u * (-g u)) = -(∑ i, ∫ u in x i..x₀, f i u * g u) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [mul_neg, intervalIntegral.integral_neg]
  linarith

/-- Non-uniqueness witness under non-negative integrable (even continuous) capacities: on `[1, 4]`
with `f i u = max 0 (|u - 5 / 2| - 1 / 2)` and initial temperatures `x = ![1, 4]`, every capacity
is continuous, non-negative, and integrable on `[1, 4]`, yet both `x₀ = 2` and `x₀ = 3` satisfy
`∑ i : Fin 2, ∫ u in x i..x₀, f i u = 0`, showing that strict positivity of `f i` is needed for
uniqueness of the equilibrium temperature. -/
theorem exists_nonunique_equilibrium_of_nonneg_integrableOn :
    ∃ (f : Fin 2 → ℝ → ℝ) (x : Fin 2 → ℝ) (x₀ y₀ : ℝ),
      StrictMono x ∧
      (∀ i, x i ∈ Icc (1 : ℝ) 4) ∧
      (∀ i, Continuous (f i)) ∧
      (∀ i, IntegrableOn (f i) (Icc (1 : ℝ) 4) volume) ∧
      (∀ i, ∀ u ∈ Icc (1 : ℝ) 4, 0 ≤ f i u) ∧
      x₀ ∈ Icc (1 : ℝ) 4 ∧ y₀ ∈ Icc (1 : ℝ) 4 ∧ x₀ ≠ y₀ ∧
      (∑ i : Fin 2, ∫ u in x i..x₀, f i u = 0) ∧
      (∑ i : Fin 2, ∫ u in x i..y₀, f i u = 0) := by
  let φ : ℝ → ℝ := fun u ↦ max 0 (|u - 5 / 2| - 1 / 2)
  have hφ_cont : Continuous φ :=
    continuous_const.max ((continuous_id.sub continuous_const).abs.sub continuous_const)
  have hφ_int12 : ∫ u in (1 : ℝ)..2, φ u = 1 / 2 := by
    have heq : EqOn φ (fun u ↦ 2 - u) (uIcc (1 : ℝ) 2) := by
      intro u hu
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
      simp only [φ]
      rw [abs_of_nonpos (by linarith [hu.2]), max_eq_right (by linarith [hu.2])]
      ring
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ u ∈ uIcc (1 : ℝ) 2,
        HasDerivAt (fun t : ℝ ↦ 2 * t - t ^ 2 / 2) (2 - u) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) u := (hasDerivAt_id u).const_mul 2
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (((2 : ℕ) * u ^ (2 - 1)) / 2) u :=
        (hasDerivAt_pow 2 u).div_const 2
      convert h1.sub h2 using 1
      norm_num
    have hint_lin : IntervalIntegrable (fun u : ℝ ↦ 2 - u) volume 1 2 :=
      (continuous_const.sub continuous_id).intervalIntegrable 1 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_lin]
    norm_num
  have hφ_int23 : ∫ u in (2 : ℝ)..3, φ u = 0 := by
    have heq : EqOn φ (fun _ ↦ (0 : ℝ)) (uIcc (2 : ℝ) 3) := by
      intro u hu
      rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hu
      simp only [φ]
      have habs : |u - 5 / 2| ≤ 1 / 2 := by
        rw [abs_le]
        constructor <;> linarith [hu.1, hu.2]
      exact max_eq_left (by linarith)
    rw [intervalIntegral.integral_congr heq]
    simp
  have hφ_int34 : ∫ u in (3 : ℝ)..4, φ u = 1 / 2 := by
    have heq : EqOn φ (fun u ↦ u - 3) (uIcc (3 : ℝ) 4) := by
      intro u hu
      rw [uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)] at hu
      simp only [φ]
      rw [abs_of_nonneg (by linarith [hu.1]), max_eq_right (by linarith [hu.1])]
      ring
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ u ∈ uIcc (3 : ℝ) 4,
        HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - 3 * t) (u - 3) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (((2 : ℕ) * u ^ (2 - 1)) / 2) u :=
        (hasDerivAt_pow 2 u).div_const 2
      have h2 : HasDerivAt (fun t : ℝ ↦ 3 * t) (3 * 1) u := (hasDerivAt_id u).const_mul 3
      convert h1.sub h2 using 1
      norm_num
    have hint_lin : IntervalIntegrable (fun u : ℝ ↦ u - 3) volume 3 4 :=
      (continuous_id.sub continuous_const).intervalIntegrable 3 4
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_lin]
    norm_num
  have hφ_int24 : ∫ u in (2 : ℝ)..4, φ u = 1 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable 2 3) (hφ_cont.intervalIntegrable 3 4), hφ_int23, hφ_int34]
    norm_num
  have hφ_int13 : ∫ u in (1 : ℝ)..3, φ u = 1 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable 1 2) (hφ_cont.intervalIntegrable 2 3), hφ_int12, hφ_int23]
    norm_num
  refine ⟨fun _ ↦ φ, ![1, 4], 2, 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i
    fin_cases i <;> norm_num
  · exact fun _ ↦ hφ_cont
  · exact fun _ ↦ hφ_cont.integrableOn_Icc
  · exact fun _ _ _ ↦ le_max_left 0 _
  · norm_num
  · norm_num
  · norm_num
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [intervalIntegral.integral_symm 2 4, hφ_int12, hφ_int24]
    norm_num
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [intervalIntegral.integral_symm 3 4, hφ_int13, hφ_int34]
    norm_num

/-! ### 6. Concrete Three-Body Polynomial Heat-Capacity Benchmark -/

/-- Explicit three-body benchmark with distinct positive initial temperatures `x = ![1, 2, 3]` and
non-constant polynomial thermal capacities `f 0 T = 1`, `f 1 T = 2 T`, `f 2 T = 3 T²`: verifies
all hypotheses of `existsUnique_equilibriumTemp_fin`, strict interior containment
`equilibriumTemp f x ∈ (1, 3)`, the exact cubic heat-balance equation
`(x₀ - 1) + (x₀² - 4) + (x₀³ - 27) = 0`, and strictly positive total entropy production. -/
theorem three_body_polynomial_heat_capacity_benchmark :
    let f : Fin 3 → ℝ → ℝ := ![fun _ ↦ 1, fun T ↦ 2 * T, fun T ↦ 3 * T ^ 2]
    let x : Fin 3 → ℝ := ![1, 2, 3]
    let x₀ := equilibriumTemp f x
    (∀ i, ContinuousOn (f i) (Ioi 0)) ∧
    (∀ i, ∀ u ∈ Ioi 0, 0 < f i u) ∧
    0 < x 0 ∧ StrictMono x ∧
    (∃! t : ℝ, 0 < t ∧ ∑ i, ∫ u in x i..t, f i u = 0) ∧
    x₀ ∈ Ioo 1 3 ∧
    (x₀ - 1) + (x₀ ^ 2 - 4) + (x₀ ^ 3 - 27) = 0 ∧
    0 < ∑ i : Fin 3, ∫ u in x i..x₀, f i u / u := by
  intro f x x₀
  have hf_cont : ∀ i, ContinuousOn (f i) (Ioi 0) := by
    intro i
    fin_cases i
    · exact continuousOn_const
    · exact (continuous_const.mul continuous_id).continuousOn
    · exact (continuous_const.mul (continuous_pow 2)).continuousOn
  have hf_pos : ∀ i, ∀ u ∈ Ioi 0, 0 < f i u := by
    intro i u hu
    have hu' : 0 < u := hu
    fin_cases i
    · change (0 : ℝ) < 1; norm_num
    · change (0 : ℝ) < 2 * u; positivity
    · change (0 : ℝ) < 3 * u ^ 2; positivity
  have hx0 : 0 < x 0 := by change (0 : ℝ) < 1; norm_num
  have hx_mono : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [x]
  have huniq := existsUnique_equilibriumTemp_fin hf_cont hf_pos hx0 hx_mono
  have hmem_Ioo : x₀ ∈ Ioo 1 3 := by
    simpa [x, x₀] using equilibriumTemp_mem_Ioo_fin hf_cont hf_pos hx0 hx_mono
  have hentropy : 0 < ∑ i : Fin 3, ∫ u in x i..x₀, f i u / u :=
    thermodynamic_entropy_change_pos_fin hf_cont hf_pos hx0 hx_mono
  have hsum_zero : ∑ i : Fin 3, ∫ u in x i..x₀, f i u = 0 :=
    sum_integral_equilibriumTemp_eq_zero hf_cont hf_pos
      (fun i ↦ lt_of_lt_of_le hx0 (hx_mono.monotone (Fin.zero_le i)))
  have hint0 : ∫ u in (1 : ℝ)..x₀, (1 : ℝ) = x₀ - 1 := by
    simp
  have hint1 : ∫ u in (2 : ℝ)..x₀, 2 * u = x₀ ^ 2 - 4 := by
    have hd : ∀ u ∈ uIcc (2 : ℝ) x₀, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
      intro u _
      simpa using hasDerivAt_pow 2 u
    have hint_fn : IntervalIntegrable (fun u : ℝ ↦ 2 * u) volume 2 x₀ :=
      (continuous_const.mul continuous_id).intervalIntegrable 2 x₀
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_fn]
    ring
  have hint2 : ∫ u in (3 : ℝ)..x₀, 3 * u ^ 2 = x₀ ^ 3 - 27 := by
    have hd : ∀ u ∈ uIcc (3 : ℝ) x₀, HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * u ^ 2) u := by
      intro u _
      simpa [Nat.cast_ofNat] using hasDerivAt_pow 3 u
    have hint_fn : IntervalIntegrable (fun u : ℝ ↦ 3 * u ^ 2) volume 3 x₀ :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 3 x₀
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_fn]
    ring
  have hpoly : (x₀ - 1) + (x₀ ^ 2 - 4) + (x₀ ^ 3 - 27) = 0 := by
    rw [Fin.sum_univ_three] at hsum_zero
    change (∫ u in (1 : ℝ)..x₀, (1 : ℝ)) + (∫ u in (2 : ℝ)..x₀, 2 * u) +
      (∫ u in (3 : ℝ)..x₀, 3 * u ^ 2) = 0 at hsum_zero
    rw [hint0, hint1, hint2] at hsum_zero
    exact hsum_zero
  exact ⟨hf_cont, hf_pos, hx0, hx_mono, huniq, hmem_Ioo, hpoly, hentropy⟩

end Papers.arxiv_2507_12206
