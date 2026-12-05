module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Chen, Jiameng Lyu, Shilin Yuan, Yuan Zhou, "Learning When to Restart: Nonstationary Newsvendor
from Uncensored to Censored Demand", arXiv:2509.18709 (v1), https://arxiv.org/abs/2509.18709.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
public import Papers.arxiv_2509_18709.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# General-Distribution Minimax Dynamic Regret Lower Bounds

Minimax dynamic regret lower bounds for the nonstationary uncensored newsvendor problem over
continuous-CDF demand instances bounded in `[0, xBar]` under switch-number (`S`) and
total-variation (`V`) budgets (`arXiv:2509.18709v1`, Section `\ref{subsec:uncensored-lb}` and
Section `\ref{sec:Proof of  Theoremthm:lb_cxv}`).

## Main declarations

* `CausalPolicy`, `RandCausalPolicy`, `RandCausalPolicy.fixSeed`, `clampOrder`,
  `optNewsvendorCost`, `expectedDynamicRegret`, `expectedDynamicRegretRand`,
  `expectedDynamicRegret_eq_of_mem_Icc`, `expectedDynamicRegret_randCausal_eq`:
  admissible causal and randomized policies, optimal single-period newsvendor cost, and expected
  dynamic regret under the independent demand product measure.
* `IsContinuousInstanceS`, `IsContinuousInstanceV`: continuous-CDF demand instance classes on
  `[0, xBar]` satisfying switch-number and total-variation budgets.
* `pEps`, `lbTwoModeMeasure`, `isProbabilityMeasure_lbTwoModeMeasure`,
  `lbTwoModeMeasure_compl_Icc_eq_zero`, `cdf_lbTwoModeMeasure`, `continuous_cdf_lbTwoModeMeasure`,
  `probTvDist_lbTwoModeMeasure_le`, `klDiv_lbTwoModeMeasure_le_binaryKL`,
  `toReal_klDiv_lbTwoModeMeasure_le`, `newsvendorCost_lbTwoModeMeasure_sub_opt_ge`,
  `newsvendorCost_lbTwoModeMeasure_neg_sub_opt_ge`: two-mode continuous-CDF hard distributions
  `D_a(ε)` and `D_b(ε)` on `[0, 4]` with TV, KL, and newsvendor regret-margin guarantees.
* `batchDist`, `switchCount_batchDist_le`, `two_mul_tvVariation_batchDist_le`,
  `batch_minimax_avg_lower_bound`, `batch_minimax_avg_lower_bound_rand`: batch minimax reduction
  via product KL tensorization and the Bretagnolle–Huber testing inequality.
* `thm_lb_cxv_switch`, `thm_lb_cxv_switch_mem_Icc`, `thm_lb_cxv_switch_rand`,
  `thm_lb_cxv_tv`, `thm_lb_cxv_tv_mem_Icc`, `thm_lb_cxv_tv_rand`:
  `Ω(√(S * T))` and `Ω(V ^ (1/3) * T ^ (2/3))` minimax dynamic regret lower bounds for
  deterministic and randomized causal policies.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.18709v1`):
* `\label{sec: Problem Formulation}`, `\label{eq:regret}`, `\label{def:S}`, `\label{def:V}` —
  `CausalPolicy`, `RandCausalPolicy`, `expectedDynamicRegret`, `IsContinuousInstanceS`,
  `IsContinuousInstanceV`.
* `\label{thm:lb_cxv}`, `\label{sec:Proof of  Theoremthm:lb_cxv}` — `lbTwoModeMeasure`,
  `batch_minimax_avg_lower_bound`, `thm_lb_cxv_switch`, `thm_lb_cxv_tv`.
* `\label{le:Bretagnolle-Huber inequality}` —
  `half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add` (from `DivergenceBounds`).

## Formalization notes

* `\label{thm:lb_cxv}` implicitly requires `4 ≤ xBar`, `S ≤ T`, and `V ≤ T` (the printed
  statements fail for `xBar < 4`, `S > T`, or `V > T`; see `README.md#formalization-notes`).
* `\label{subsec:proof-of-V-general-lb}` (`main.tex:1393`) writes `TV(D_a, D_b) = 4ε` under the
  `1/2`-normalized TV convention of `main.tex:304` (actual `probTvDist` is `2ε`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_18709

/-! ### 1. Admissible Policies, Dynamic Regret, and Continuous-CDF Instance Classes -/

section PoliciesAndInstances

/-- Prefix projection extracting the first `t` demand observations `D_0, ..., D_{t-1}`. -/
def historyPrefix {T : ℕ} (t : Fin T) (ω : Fin T → ℝ) : Fin t.val → ℝ :=
  fun k ↦ ω ⟨k.val, k.isLt.trans t.isLt⟩

theorem historyPrefix_def {T : ℕ} (t : Fin T) (ω : Fin T → ℝ) :
    historyPrefix t ω = fun k ↦ ω ⟨k.val, k.isLt.trans t.isLt⟩ := rfl

/-- Prefix projection `historyPrefix t` is measurable. -/
@[fun_prop]
theorem measurable_historyPrefix {T : ℕ} (t : Fin T) :
    Measurable (historyPrefix (T := T) t) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (⟨k.val, k.isLt.trans t.isLt⟩ : Fin T)

/-- Pushing forward a product probability measure on `Fin T → ℝ` along `historyPrefix t` yields
the prefix product measure on `Fin t.val → ℝ`. -/
theorem map_historyPrefix {T : ℕ} (μ : Fin T → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (t : Fin T) :
    (Measure.pi μ).map (historyPrefix t) =
      Measure.pi (fun k : Fin t.val ↦ μ ⟨k.val, k.isLt.trans t.isLt⟩) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_historyPrefix t) (MeasurableSet.univ_pi hs)]
  have hpre : historyPrefix t ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : Fin T ↦ if h : i.val < t.val then s ⟨i.val, h⟩ else Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, historyPrefix_def]
    refine ⟨fun h i ↦ ?_, fun h k ↦ ?_⟩
    · by_cases hi : i.val < t.val
      · rw [dite_eq_left hi]; exact h ⟨i.val, hi⟩
      · rw [dite_eq_right hi]; trivial
    · have hk := h ⟨k.val, k.isLt.trans t.isLt⟩; rwa [dite_eq_left k.isLt] at hk
  have htail : (∏ i ∈ Finset.univ.filter (fun i : Fin T ↦ ¬ i.val < t.val),
      μ i (if h : i.val < t.val then s ⟨i.val, h⟩ else Set.univ)) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by rw [dite_eq_right (Finset.mem_filter.mp hi).2, measure_univ]
  rw [hpre, Measure.pi_pi, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i : Fin T ↦ i.val < t.val), htail, mul_one]
  symm
  refine Finset.prod_bij (fun k _ ↦ (⟨k.val, k.isLt.trans t.isLt⟩ : Fin T))
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    fun k _ ↦ by rw [dite_eq_left k.isLt]

/-- Deterministic admissible causal ordering policy over horizon `T`: at period `t`, `decide t`
maps historical demands `(D_0, ..., D_{t-1})` measurably to an order level. -/
structure CausalPolicy (T : ℕ) where
  /-- Order-quantity decision map at each period `t`. -/
  decide : (t : Fin T) → (Fin t.val → ℝ) → ℝ
  /-- Measurability of each period's decision rule with respect to the demand history. -/
  measurable_decide : ∀ t, Measurable (decide t)

instance instNonemptyCausalPolicy (T : ℕ) : Nonempty (CausalPolicy T) :=
  ⟨{ decide := fun _ _ ↦ 0, measurable_decide := fun _ ↦ measurable_const }⟩

/-- Randomized admissible causal ordering policy with probability seed space `Ω`. -/
structure RandCausalPolicy (Ω : Type*) [MeasurableSpace Ω] (T : ℕ) where
  /-- Probability distribution over internal randomization seeds. -/
  seed : Measure Ω
  /-- Proof that `seed` is a probability measure. -/
  isProb_seed : IsProbabilityMeasure seed
  /-- Jointly measurable randomized decision rule at each period `t`. -/
  decide : (t : Fin T) → Ω → (Fin t.val → ℝ) → ℝ
  /-- Joint measurability in `(seed, history)` at each period `t`. -/
  measurable_decide : ∀ t, Measurable (Function.uncurry (decide t))

/-- Fixing a seed `u : Ω` in a randomized policy yields a deterministic `CausalPolicy T`. -/
def RandCausalPolicy.fixSeed {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    (ρ : RandCausalPolicy Ω T) (u : Ω) : CausalPolicy T where
  decide t := ρ.decide t u
  measurable_decide t := (ρ.measurable_decide t).comp (measurable_const.prodMk measurable_id)

instance instNonemptyRandCausalPolicy {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω] (T : ℕ) :
    Nonempty (RandCausalPolicy Ω T) :=
  Nonempty.elim inferInstance fun u₀ ↦
    ⟨{ seed := Measure.dirac u₀, isProb_seed := inferInstance,
       decide := fun _ _ _ ↦ 0, measurable_decide := fun _ ↦ measurable_const }⟩

/-- Metric projection onto the feasible order interval `[0, xBar]`. -/
def clampOrder (xBar x : ℝ) : ℝ := max 0 (min xBar x)

theorem clampOrder_def (xBar x : ℝ) : clampOrder xBar x = max 0 (min xBar x) := rfl

theorem clampOrder_mem_Icc {xBar : ℝ} (hxBar : 0 ≤ xBar) (x : ℝ) :
    clampOrder xBar x ∈ Set.Icc 0 xBar := ⟨le_max_left _ _, max_le hxBar (min_le_left _ _)⟩

theorem clampOrder_eq_self_of_mem_Icc {xBar x : ℝ} (hx : x ∈ Set.Icc 0 xBar) :
    clampOrder xBar x = x := by rw [clampOrder_def, min_eq_right hx.2, max_eq_right hx.1]

@[fun_prop] theorem measurable_clampOrder (xBar : ℝ) : Measurable (clampOrder xBar) :=
  (continuous_const.max (continuous_const.min continuous_id)).measurable

/-- Optimal single-period expected newsvendor cost over the feasible interval `[0, xBar]`. -/
def optNewsvendorCost (h b xBar : ℝ) (μ : Measure ℝ) : ℝ :=
  sInf (newsvendorCost h b μ '' Set.Icc 0 xBar)

theorem optNewsvendorCost_def (h b xBar : ℝ) (μ : Measure ℝ) :
    optNewsvendorCost h b xBar μ = sInf (newsvendorCost h b μ '' Set.Icc 0 xBar) := rfl

private lemma newsvendorCost_nonneg {h b : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (μ : Measure ℝ)
    (x : ℝ) : 0 ≤ newsvendorCost h b μ x :=
  integral_nonneg fun d ↦ newsvendorLoss_nonneg hh hb x d

theorem optNewsvendorCost_nonneg {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    (μ : Measure ℝ) : 0 ≤ optNewsvendorCost h b xBar μ :=
  le_csInf ((Set.nonempty_Icc.mpr hxBar).image _) fun _ ⟨y, _, hy⟩ ↦
    hy ▸ newsvendorCost_nonneg hh hb μ y

theorem optNewsvendorCost_le {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (μ : Measure ℝ)
    {y : ℝ} (hy : y ∈ Set.Icc 0 xBar) : optNewsvendorCost h b xBar μ ≤ newsvendorCost h b μ y :=
  csInf_le ⟨0, fun _ ⟨z, _, hz⟩ ↦ hz ▸ newsvendorCost_nonneg hh hb μ z⟩ ⟨y, hy, rfl⟩

private lemma newsvendorCost_le_of_mem_Icc {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : μ (Set.Icc 0 xBar)ᶜ = 0)
    {x : ℝ} (hx : x ∈ Set.Icc 0 xBar) : newsvendorCost h b μ x ≤ (h + b) * xBar :=
  (integral_mono_ae (integrable_newsvendorLoss hsupp x) (integrable_const _)
    ((ae_iff.mpr hsupp).mono fun _ hd ↦ newsvendorLoss_le_of_mem_Icc hh hb hx hd)).trans_eq
    (by simp [integral_const, probReal_univ])

/-- Projecting any `x : ℝ` onto `[0, xBar]` never increases newsvendor cost against a measure
supported on `[0, xBar]`. -/
theorem newsvendorCost_clampOrder_le {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : μ (Set.Icc 0 xBar)ᶜ = 0) (x : ℝ) :
    newsvendorCost h b μ (clampOrder xBar x) ≤ newsvendorCost h b μ x := by
  rcases le_total x 0 with hx0 | hx0
  · rw [show clampOrder xBar x = 0 from by
      rw [clampOrder_def, min_eq_right (hx0.trans hxBar), max_eq_left hx0]]
    refine integral_mono_ae (integrable_newsvendorLoss hsupp 0)
      (integrable_newsvendorLoss hsupp x) ((ae_iff.mpr hsupp).mono fun d hd ↦ ?_)
    rw [newsvendorLoss_def, newsvendorLoss_def, max_eq_right (sub_nonpos.mpr hd.1),
      max_eq_left (sub_nonneg.mpr hd.1), max_eq_right (sub_nonpos.mpr (hx0.trans hd.1)),
      max_eq_left (sub_nonneg.mpr (hx0.trans hd.1))]
    nlinarith [hb, hd.1]
  · rcases le_total x xBar with hxx | hxx
    · rw [clampOrder_eq_self_of_mem_Icc ⟨hx0, hxx⟩]
    · rw [show clampOrder xBar x = xBar from by
        rw [clampOrder_def, min_eq_left hxx, max_eq_right hxBar]]
      refine integral_mono_ae (integrable_newsvendorLoss hsupp xBar)
        (integrable_newsvendorLoss hsupp x) ((ae_iff.mpr hsupp).mono fun d hd ↦ ?_)
      rw [newsvendorLoss_def, newsvendorLoss_def, max_eq_left (sub_nonneg.mpr hd.2),
        max_eq_right (sub_nonpos.mpr hd.2), max_eq_left (sub_nonneg.mpr (hd.2.trans hxx)),
        max_eq_right (sub_nonpos.mpr (hd.2.trans hxx))]
      nlinarith [hh, hd.2]

private lemma continuous_newsvendorCost {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : μ (Set.Icc 0 xBar)ᶜ = 0) :
    Continuous (newsvendorCost h b μ) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (h + b + 1), by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rw [newsvendorCost_def, newsvendorCost_def,
    ← integral_sub (integrable_newsvendorLoss hsupp y) (integrable_newsvendorLoss hsupp x),
    ← Real.norm_eq_abs]
  have hbd : ‖∫ d, newsvendorLoss h b y d - newsvendorLoss h b x d ∂μ‖ ≤ (h + b) * |y - x| :=
    (norm_integral_le_integral_norm _).trans <|
      (integral_mono ((integrable_newsvendorLoss hsupp y).sub
        (integrable_newsvendorLoss hsupp x)).norm (integrable_const _) fun d ↦ by
          rw [Real.norm_eq_abs]; exact abs_newsvendorLoss_sub_le hh hb y x d).trans_eq
        (by simp [integral_const, probReal_univ])
  have h1 : (h + b) * |y - x| ≤ (h + b + 1) * |y - x| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have h2 := mul_lt_mul_of_pos_left hy (by positivity : 0 < h + b + 1)
  rw [mul_div_cancel₀ _ (by positivity)] at h2
  linarith

private lemma integrable_clamped_sub_opt {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    (hsupp : μ (Set.Icc 0 xBar)ᶜ = 0) {f : α → ℝ} (hf : Measurable f) :
    Integrable (fun a ↦ newsvendorCost h b μ (clampOrder xBar (f a)) -
      optNewsvendorCost h b xBar μ) P := by
  have hmeas : Measurable (fun a ↦ newsvendorCost h b μ (clampOrder xBar (f a)) -
      optNewsvendorCost h b xBar μ) :=
    ((continuous_newsvendorCost hh hb hsupp).measurable.comp
      ((measurable_clampOrder xBar).comp hf)).sub measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((h + b) * xBar) (ae_of_all _ fun a ↦ ?_)
  have h0 := optNewsvendorCost_nonneg hh hb hxBar μ
  have h1 := optNewsvendorCost_le hh hb μ (clampOrder_mem_Icc hxBar (f a))
  have h2 := newsvendorCost_le_of_mem_Icc hh hb hsupp (clampOrder_mem_Icc hxBar (f a))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith

private lemma integral_clamped_sub_opt_le {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    (hsupp : μ (Set.Icc 0 xBar)ᶜ = 0) {f : α → ℝ} (hf : Measurable f) :
    ∫ a, (newsvendorCost h b μ (clampOrder xBar (f a)) - optNewsvendorCost h b xBar μ) ∂P ≤
      (h + b) * xBar :=
  (integral_mono (integrable_clamped_sub_opt hh hb hxBar hsupp hf)
    (integrable_const ((h + b) * xBar)) fun a ↦ by
      have h0 := optNewsvendorCost_nonneg hh hb hxBar μ
      have h2 := newsvendorCost_le_of_mem_Icc hh hb hsupp (clampOrder_mem_Icc hxBar (f a))
      linarith).trans_eq (by simp [integral_const, probReal_univ])

/-- Expected `T`-period dynamic regret of a deterministic causal policy `π` against demand
distribution sequence `G` under unit costs `h, b` and feasible order interval `[0, xBar]`. -/
def expectedDynamicRegret (h b xBar : ℝ) (T : ℕ) (π : CausalPolicy T)
    (G : ℕ → Measure ℝ) : ℝ :=
  ∑ t : Fin T, ∫ ω, (newsvendorCost h b (G t.val)
      (clampOrder xBar (π.decide t (historyPrefix t ω))) -
    optNewsvendorCost h b xBar (G t.val)) ∂(Measure.pi fun i : Fin T ↦ G i.val)

theorem expectedDynamicRegret_def (h b xBar : ℝ) (T : ℕ) (π : CausalPolicy T)
    (G : ℕ → Measure ℝ) :
    expectedDynamicRegret h b xBar T π G =
      ∑ t : Fin T, ∫ ω, (newsvendorCost h b (G t.val)
          (clampOrder xBar (π.decide t (historyPrefix t ω))) -
        optNewsvendorCost h b xBar (G t.val)) ∂(Measure.pi fun i : Fin T ↦ G i.val) := rfl

theorem expectedDynamicRegret_eq_of_mem_Icc {h b xBar : ℝ} {T : ℕ} {π : CausalPolicy T}
    (hmem : ∀ t hist, π.decide t hist ∈ Set.Icc 0 xBar) (G : ℕ → Measure ℝ) :
    expectedDynamicRegret h b xBar T π G =
      ∑ t : Fin T, ∫ ω, (newsvendorCost h b (G t.val) (π.decide t (historyPrefix t ω)) -
        optNewsvendorCost h b xBar (G t.val)) ∂(Measure.pi fun i : Fin T ↦ G i.val) := by
  rw [expectedDynamicRegret_def]
  refine Finset.sum_congr rfl fun t _ ↦ integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [clampOrder_eq_self_of_mem_Icc (hmem t (historyPrefix t ω))]

private lemma expectedDynamicRegret_le_bound {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hxBar : 0 ≤ xBar) {T : ℕ} (π : CausalPolicy T) {G : ℕ → Measure ℝ}
    (hprob : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0) :
    expectedDynamicRegret h b xBar T π G ≤ (T : ℝ) * ((h + b) * xBar) := by
  have _ : ∀ i : Fin T, IsProbabilityMeasure (G i.val) := fun i ↦ hprob i.val i.isLt
  rw [expectedDynamicRegret_def]
  exact (Finset.sum_le_sum fun t _ ↦ integral_clamped_sub_opt_le hh hb hxBar (hsupp t.val t.isLt)
    ((π.measurable_decide t).comp (measurable_historyPrefix t))).trans_eq (by simp)

/-- Expected `T`-period dynamic regret of a randomized causal policy `ρ` under the product of its
seed measure and the independent demand product measure. -/
def expectedDynamicRegretRand (h b xBar : ℝ) (T : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (ρ : RandCausalPolicy Ω T) (G : ℕ → Measure ℝ) : ℝ :=
  ∑ t : Fin T, ∫ p : Ω × (Fin T → ℝ),
    (newsvendorCost h b (G t.val) (clampOrder xBar (ρ.decide t p.1 (historyPrefix t p.2))) -
      optNewsvendorCost h b xBar (G t.val)) ∂(ρ.seed.prod (Measure.pi fun i : Fin T ↦ G i.val))

theorem expectedDynamicRegretRand_def (h b xBar : ℝ) (T : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (ρ : RandCausalPolicy Ω T) (G : ℕ → Measure ℝ) :
    expectedDynamicRegretRand h b xBar T ρ G =
      ∑ t : Fin T, ∫ p : Ω × (Fin T → ℝ),
        (newsvendorCost h b (G t.val) (clampOrder xBar (ρ.decide t p.1 (historyPrefix t p.2))) -
          optNewsvendorCost h b xBar (G t.val))
        ∂(ρ.seed.prod (Measure.pi fun i : Fin T ↦ G i.val)) := rfl

private lemma integrable_randTerm {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ρ : RandCausalPolicy Ω T) {G : ℕ → Measure ℝ}
    (hprob : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0) (t : Fin T) :
    Integrable (fun p : Ω × (Fin T → ℝ) ↦
      newsvendorCost h b (G t.val) (clampOrder xBar (ρ.decide t p.1 (historyPrefix t p.2))) -
        optNewsvendorCost h b xBar (G t.val))
      (ρ.seed.prod (Measure.pi fun i : Fin T ↦ G i.val)) := by
  have _ := ρ.isProb_seed
  have _ : ∀ i : Fin T, IsProbabilityMeasure (G i.val) := fun i ↦ hprob i.val i.isLt
  exact integrable_clamped_sub_opt hh hb hxBar (hsupp t.val t.isLt)
    ((ρ.measurable_decide t).comp (measurable_fst.prodMk
      ((measurable_historyPrefix t).comp measurable_snd)))

/-- Fubini theorem for randomized causal policies. -/
theorem expectedDynamicRegret_randCausal_eq {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hxBar : 0 ≤ xBar) {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ρ : RandCausalPolicy Ω T)
    {G : ℕ → Measure ℝ} (hprob : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0) :
    expectedDynamicRegretRand h b xBar T ρ G =
      ∫ u, expectedDynamicRegret h b xBar T (ρ.fixSeed u) G ∂ρ.seed := by
  have _ := ρ.isProb_seed
  have _ : ∀ i : Fin T, IsProbabilityMeasure (G i.val) := fun i ↦ hprob i.val i.isLt
  rw [expectedDynamicRegretRand_def]
  simp_rw [fun t : Fin T ↦ MeasureTheory.integral_prod _
    (integrable_randTerm hh hb hxBar ρ hprob hsupp t)]
  rw [← integral_finsetSum _ fun t _ ↦
    (integrable_randTerm hh hb hxBar ρ hprob hsupp t).integral_prod_left]
  rfl

private lemma integrable_expectedDynamicRegret_fixSeed {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hxBar : 0 ≤ xBar) {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ρ : RandCausalPolicy Ω T)
    {G : ℕ → Measure ℝ} (hprob : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0) :
    Integrable (fun u ↦ expectedDynamicRegret h b xBar T (ρ.fixSeed u) G) ρ.seed := by
  have _ := ρ.isProb_seed
  have _ : ∀ i : Fin T, IsProbabilityMeasure (G i.val) := fun i ↦ hprob i.val i.isLt
  exact integrable_finsetSum Finset.univ fun t _ ↦
    (integrable_randTerm hh hb hxBar ρ hprob hsupp t).integral_prod_left

private lemma expectedDynamicRegretRand_le_bound {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hxBar : 0 ≤ xBar) {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ρ : RandCausalPolicy Ω T)
    {G : ℕ → Measure ℝ} (hprob : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0) :
    expectedDynamicRegretRand h b xBar T ρ G ≤ (T : ℝ) * ((h + b) * xBar) := by
  have _ := ρ.isProb_seed
  rw [expectedDynamicRegret_randCausal_eq hh hb hxBar ρ hprob hsupp]
  exact (integral_mono (integrable_expectedDynamicRegret_fixSeed hh hb hxBar ρ hprob hsupp)
    (integrable_const _) fun _ ↦ expectedDynamicRegret_le_bound hh hb hxBar _ hprob hsupp).trans_eq
    (by simp [integral_const, probReal_univ])

/-- Continuous-CDF `T`-period demand distribution class on `[0, xBar]` with switch budget `S`. -/
def IsContinuousInstanceS (T : ℕ) (xBar : ℝ) (S : ℕ) (G : ℕ → Measure ℝ) : Prop :=
  (∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 xBar)ᶜ = 0 ∧ Continuous (cdf (G t))) ∧
    switchCount G 0 (T - 1) ≤ S

theorem isContinuousInstanceS_def (T : ℕ) (xBar : ℝ) (S : ℕ) (G : ℕ → Measure ℝ) :
    IsContinuousInstanceS T xBar S G =
      ((∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 xBar)ᶜ = 0 ∧
        Continuous (cdf (G t))) ∧ switchCount G 0 (T - 1) ≤ S) := rfl

@[simp, grind =]
theorem isContinuousInstanceS_iff {T : ℕ} {xBar : ℝ} {S : ℕ} {G : ℕ → Measure ℝ} :
    IsContinuousInstanceS T xBar S G ↔
      (∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 xBar)ᶜ = 0 ∧
        Continuous (cdf (G t))) ∧ switchCount G 0 (T - 1) ≤ S := Iff.rfl

/-- Continuous-CDF `T`-period demand distribution class on `[0, xBar]` with TV budget `V`. -/
def IsContinuousInstanceV (T : ℕ) (xBar : ℝ) (V : ℝ) (G : ℕ → Measure ℝ) : Prop :=
  (∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 xBar)ᶜ = 0 ∧ Continuous (cdf (G t))) ∧
    tvVariation G 0 (T - 1) ≤ V

theorem isContinuousInstanceV_def (T : ℕ) (xBar : ℝ) (V : ℝ) (G : ℕ → Measure ℝ) :
    IsContinuousInstanceV T xBar V G =
      ((∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 xBar)ᶜ = 0 ∧
        Continuous (cdf (G t))) ∧ tvVariation G 0 (T - 1) ≤ V) := rfl

@[simp, grind =]
theorem isContinuousInstanceV_iff {T : ℕ} {xBar : ℝ} {V : ℝ} {G : ℕ → Measure ℝ} :
    IsContinuousInstanceV T xBar V G ↔
      (∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 xBar)ᶜ = 0 ∧
        Continuous (cdf (G t))) ∧ tvVariation G 0 (T - 1) ≤ V := Iff.rfl

end PoliciesAndInstances

/-! ### 2. Two-Mode Continuous-CDF Hard Distributions -/

section TwoModeHardDistributions

/-- Clamped mode-selection weight `1 / 2 + ε` in `unitInterval`. -/
def pEps (ε : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (1 / 2 + ε)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem pEps_def (ε : ℝ) : (pEps ε : ℝ) = max 0 (min 1 (1 / 2 + ε)) := rfl

theorem pEps_coe_of_abs_le {ε : ℝ} (hε : |ε| ≤ 1 / 2) : (pEps ε : ℝ) = 1 / 2 + ε := by
  obtain ⟨_, _⟩ := abs_le.mp hε
  rw [pEps_def, min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma isProbabilityMeasure_volume_Ico :
    IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩

private lemma measurable_twoModeMap :
    Measurable (fun p : Bool × ℝ ↦ if p.1 then p.2 else p.2 + 3) :=
  Measurable.ite (measurable_fst (measurableSet_singleton true))
    measurable_snd (measurable_snd.add measurable_const)

/-- Continuous-CDF two-mode distribution on `[0, 4]` putting weight `1/2 + ε` uniformly on
`[0, 1)` and weight `1/2 - ε` uniformly on `[3, 4)` (`D_a(ε)` for `ε > 0`, `D_b(ε)` as
`lbTwoModeMeasure (-ε)`). -/
def lbTwoModeMeasure (ε : ℝ) : Measure ℝ :=
  (Measure.prod (bernoulliMeasure true false (pEps ε))
    (volume.restrict (Set.Ico (0 : ℝ) 1))).map (fun p : Bool × ℝ ↦ if p.1 then p.2 else p.2 + 3)

theorem lbTwoModeMeasure_def (ε : ℝ) :
    lbTwoModeMeasure ε =
      (Measure.prod (bernoulliMeasure true false (pEps ε))
        (volume.restrict (Set.Ico (0 : ℝ) 1))).map
          (fun p : Bool × ℝ ↦ if p.1 then p.2 else p.2 + 3) := rfl

theorem isProbabilityMeasure_lbTwoModeMeasure (ε : ℝ) :
    IsProbabilityMeasure (lbTwoModeMeasure ε) := by
  have _ := isProbabilityMeasure_volume_Ico; rw [lbTwoModeMeasure_def]; infer_instance

theorem lbTwoModeMeasure_compl_Icc_eq_zero {xBar : ℝ} (hxBar : 4 ≤ xBar) (ε : ℝ) :
    lbTwoModeMeasure ε (Set.Icc 0 xBar)ᶜ = 0 := by
  have _ := isProbabilityMeasure_volume_Ico
  rw [lbTwoModeMeasure_def, Measure.map_apply measurable_twoModeMap measurableSet_Icc.compl]
  have hsub : (fun p : Bool × ℝ ↦ if p.1 then p.2 else p.2 + 3) ⁻¹' (Set.Icc 0 xBar)ᶜ ⊆
      Set.univ ×ˢ (Set.Ico (0 : ℝ) 1)ᶜ := by
    rintro ⟨c, u⟩ hu
    refine ⟨Set.mem_univ _, fun hIco ↦ hu ?_⟩
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Icc] <;>
      exact ⟨by linarith [hIco.1, hIco.2], by linarith [hIco.1, hIco.2]⟩
  exact measure_mono_null hsub (by
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ico.compl, Set.compl_inter_self,
      measure_empty, mul_zero])

private lemma volume_Iic_inter_Ico (z : ℝ) :
    (volume.restrict (Set.Ico (0 : ℝ) 1)).real (Set.Iic z) = max 0 (min 1 z) := by
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iic]
  rcases le_or_gt 1 z with hz | hz
  · have hinter : Set.Iic z ∩ Set.Ico (0 : ℝ) 1 = Set.Ico 0 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ico]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.le.trans hz, h⟩⟩
    rw [hinter, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal zero_le_one,
      min_eq_left hz, max_eq_right zero_le_one]
  · have hsub1 : Set.Ico (0 : ℝ) z ⊆ Set.Iic z ∩ Set.Ico (0 : ℝ) 1 :=
      fun u hu ↦ ⟨hu.2.le, hu.1, hu.2.trans hz⟩
    have hsub2 : Set.Iic z ∩ Set.Ico (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) z :=
      fun u hu ↦ ⟨hu.2.1, hu.1⟩
    have hvol : volume (Set.Iic z ∩ Set.Ico (0 : ℝ) 1) = ENNReal.ofReal z :=
      le_antisymm ((measure_mono hsub2).trans_eq (by rw [Real.volume_Icc, sub_zero]))
        ((measure_mono hsub1).trans_eq' (by rw [Real.volume_Ico, sub_zero]))
    rw [hvol, ENNReal.toReal_ofReal', min_eq_right hz.le, max_comm]

private lemma prod_bernoulli_measureReal_apply (p : unitInterval) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {S : Set (Bool × ℝ)} (hS : MeasurableSet S) :
    (Measure.prod (bernoulliMeasure true false p) ν).real S =
      (p : ℝ) * ν.real (Prod.mk true ⁻¹' S) +
        (1 - (p : ℝ)) * ν.real (Prod.mk false ⁻¹' S) := by
  have h2 : MeasurableSet (Prod.mk false ⁻¹' S) := measurable_prodMk_left hS
  have hpart : S = ({true} ×ˢ (Prod.mk true ⁻¹' S)) ∪ ({false} ×ˢ (Prod.mk false ⁻¹' S)) := by
    ext ⟨c, u⟩; cases c <;> simp
  have hdisj : Disjoint ({true} ×ˢ (Prod.mk true ⁻¹' S)) ({false} ×ˢ (Prod.mk false ⁻¹' S)) := by
    rw [Set.disjoint_left]; rintro ⟨c, u⟩ ⟨hc1, _⟩ ⟨hc2, _⟩
    rw [Set.mem_singleton_iff] at hc1 hc2; subst hc1; cases hc2
  conv_lhs => rw [hpart]
  rw [measureReal_union hdisj ((measurableSet_singleton false).prod h2),
    measureReal_def, measureReal_def, Measure.prod_prod, Measure.prod_prod,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    ← measureReal_def, ← measureReal_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp),
    bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl]

/-- Closed-form CDF of `lbTwoModeMeasure ε`. -/
theorem cdf_lbTwoModeMeasure (ε y : ℝ) :
    cdf (lbTwoModeMeasure ε) y =
      (pEps ε : ℝ) * max 0 (min 1 y) + (1 - (pEps ε : ℝ)) * max 0 (min 1 (y - 3)) := by
  have _ := isProbabilityMeasure_lbTwoModeMeasure ε
  have _ := isProbabilityMeasure_volume_Ico
  rw [cdf_eq_real, lbTwoModeMeasure_def,
    map_measureReal_apply measurable_twoModeMap measurableSet_Iic,
    prod_bernoulli_measureReal_apply _ _ (measurable_twoModeMap measurableSet_Iic)]
  have hT : Prod.mk true ⁻¹'
      ((fun p : Bool × ℝ ↦ if p.1 then p.2 else p.2 + 3) ⁻¹' Set.Iic y) = Set.Iic y := rfl
  have hF : Prod.mk false ⁻¹'
      ((fun p : Bool × ℝ ↦ if p.1 then p.2 else p.2 + 3) ⁻¹' Set.Iic y) = Set.Iic (y - 3) := by
    ext u; simp only [Set.mem_preimage, Bool.false_eq_true, ↓reduceIte, Set.mem_Iic]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hT, hF, volume_Iic_inter_Ico y, volume_Iic_inter_Ico (y - 3)]

/-- `lbTwoModeMeasure ε` has a globally continuous CDF on `ℝ`. -/
theorem continuous_cdf_lbTwoModeMeasure (ε : ℝ) : Continuous (cdf (lbTwoModeMeasure ε)) := by
  rw [show (cdf (lbTwoModeMeasure ε) : ℝ → ℝ) = fun y ↦
      (pEps ε : ℝ) * max 0 (min 1 y) + (1 - (pEps ε : ℝ)) * max 0 (min 1 (y - 3)) from
    funext (cdf_lbTwoModeMeasure ε)]
  fun_prop

/-- Total-variation bound `probTvDist (lbTwoModeMeasure ε) (lbTwoModeMeasure (-ε)) ≤ 2 * |ε|`. -/
theorem probTvDist_lbTwoModeMeasure_le (ε : ℝ) :
    probTvDist (lbTwoModeMeasure ε) (lbTwoModeMeasure (-ε)) ≤ 2 * |ε| := by
  have _ := isProbabilityMeasure_lbTwoModeMeasure ε
  have _ := isProbabilityMeasure_lbTwoModeMeasure (-ε)
  have _ := isProbabilityMeasure_volume_Ico
  by_cases hε : |ε| ≤ 1 / 2
  · rw [probTvDist_eq_iSup_abs_measureReal_sub]
    refine ciSup_le fun B ↦ ?_
    by_cases hB : MeasurableSet B
    · rw [ciSup_pos hB, lbTwoModeMeasure_def, lbTwoModeMeasure_def,
        map_measureReal_apply measurable_twoModeMap hB,
        map_measureReal_apply measurable_twoModeMap hB]
      set S := (fun p : Bool × ℝ ↦ if p.1 then p.2 else p.2 + 3) ⁻¹' B
      have hS : MeasurableSet S := measurable_twoModeMap hB
      rw [prod_bernoulli_measureReal_apply _ _ hS, prod_bernoulli_measureReal_apply _ _ hS,
        pEps_coe_of_abs_le hε, pEps_coe_of_abs_le (by rwa [abs_neg])]
      set ν := volume.restrict (Set.Ico (0 : ℝ) 1)
      set a := ν.real (Prod.mk true ⁻¹' S)
      set b := ν.real (Prod.mk false ⁻¹' S)
      have ha0 : 0 ≤ a := measureReal_nonneg
      have hb0 : 0 ≤ b := measureReal_nonneg
      have ha1 : a ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hb1 : b ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      rw [show (1 / 2 + ε) * a + (1 - (1 / 2 + ε)) * b -
          ((1 / 2 + -ε) * a + (1 - (1 / 2 + -ε)) * b) = (2 * ε) * (a - b) by ring,
        abs_mul, show |2 * ε| = 2 * |ε| by rw [abs_mul, abs_of_pos two_pos]]
      exact (mul_le_mul_of_nonneg_left
        (abs_le.mpr (⟨by linarith, by linarith⟩ : -1 ≤ a - b ∧ a - b ≤ 1))
        (by positivity)).trans_eq (mul_one _)
    · simp [hB, abs_nonneg]
  · push Not at hε; exact (probTvDist_le_one _ _).trans (by linarith)

/-- Data-processing and product-KL bound on `klDiv (lbTwoModeMeasure ε) (lbTwoModeMeasure (-ε))`. -/
theorem klDiv_lbTwoModeMeasure_le_binaryKL (ε : ℝ) :
    klDiv (lbTwoModeMeasure ε) (lbTwoModeMeasure (-ε)) ≤ binaryKL (pEps ε) (pEps (-ε)) := by
  have _ := isProbabilityMeasure_volume_Ico
  rw [lbTwoModeMeasure_def, lbTwoModeMeasure_def, binaryKL_def]
  calc klDiv ((Measure.prod (bernoulliMeasure true false (pEps ε))
          (volume.restrict (Set.Ico (0 : ℝ) 1))).map _)
        ((Measure.prod (bernoulliMeasure true false (pEps (-ε)))
          (volume.restrict (Set.Ico (0 : ℝ) 1))).map _)
    _ ≤ klDiv (Measure.prod (bernoulliMeasure true false (pEps ε))
          (volume.restrict (Set.Ico (0 : ℝ) 1)))
        (Measure.prod (bernoulliMeasure true false (pEps (-ε)))
          (volume.restrict (Set.Ico (0 : ℝ) 1))) :=
        klDiv_map_le _ _ measurable_twoModeMap
    _ = klDiv (bernoulliMeasure true false (pEps ε)) (bernoulliMeasure true false (pEps (-ε))) := by
        rw [Measure.klDiv_prod_left _, measure_univ, one_mul]

/-- Quadratic upper bound on `binaryKL (pEps ε) (pEps (-ε))` for `|ε| ≤ 1 / 4`. -/
theorem binaryKL_pEps_le {ε : ℝ} (hε : |ε| ≤ 1 / 4) :
    binaryKL (pEps ε) (pEps (-ε)) ≤ ENNReal.ofReal (16 * ε ^ 2) := by
  obtain ⟨_, _⟩ := abs_le.mp hε
  have hp1 : (pEps ε : ℝ) = 1 / 2 + ε := pEps_coe_of_abs_le (hε.trans (by norm_num))
  have hp2 : (pEps (-ε) : ℝ) = 1 / 2 - ε := by
    rw [pEps_coe_of_abs_le (by rw [abs_neg]; exact hε.trans (by norm_num))]; ring
  have hpos1 : 0 < 1 / 2 + ε := by linarith
  have hpos2 : 0 < 1 / 2 - ε := by linarith
  rw [binaryKL_of_pos_of_lt_one (pEps ε) (by rw [hp2]; exact hpos2) (by rw [hp2]; linarith),
    hp1, hp2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hinv : Real.log ((1 / 2 - ε) / (1 / 2 + ε)) = -Real.log ((1 / 2 + ε) / (1 / 2 - ε)) := by
    rw [← Real.log_inv, inv_div]
  rw [show (1 / 2 + ε) * Real.log ((1 / 2 + ε) / (1 / 2 - ε)) +
      (1 - (1 / 2 + ε)) * Real.log ((1 - (1 / 2 + ε)) / (1 - (1 / 2 - ε))) =
      2 * ε * Real.log ((1 / 2 + ε) / (1 / 2 - ε)) by
    rw [show 1 - (1 / 2 + ε) = 1 / 2 - ε by ring, show 1 - (1 / 2 - ε) = 1 / 2 + ε by ring, hinv]
    ring]
  rcases le_or_gt 0 ε with hnonneg | hneg
  · have hdiv : (1 / 2 + ε) / (1 / 2 - ε) - 1 = 2 * ε / (1 / 2 - ε) := by
      rw [div_sub_one hpos2.ne']; ring
    have hbd : 2 * ε / (1 / 2 - ε) ≤ 8 * ε := by rw [div_le_iff₀ hpos2]; nlinarith
    exact (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos
      (div_pos hpos1 hpos2)).trans (hdiv ▸ hbd)) (by linarith)).trans_eq (by ring)
  · rw [show 2 * ε * Real.log ((1 / 2 + ε) / (1 / 2 - ε)) =
      2 * (-ε) * Real.log ((1 / 2 - ε) / (1 / 2 + ε)) by rw [hinv]; ring]
    have hdiv : (1 / 2 - ε) / (1 / 2 + ε) - 1 = 2 * (-ε) / (1 / 2 + ε) := by
      rw [div_sub_one hpos1.ne']; ring
    have hbd : 2 * (-ε) / (1 / 2 + ε) ≤ 8 * (-ε) := by rw [div_le_iff₀ hpos1]; nlinarith
    exact (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos
      (div_pos hpos2 hpos1)).trans (hdiv ▸ hbd)) (by linarith)).trans_eq (by ring)

theorem toReal_klDiv_lbTwoModeMeasure_le {ε : ℝ} (hε : |ε| ≤ 1 / 4) :
    klDiv (lbTwoModeMeasure ε) (lbTwoModeMeasure (-ε)) ≠ ∞ ∧
      (klDiv (lbTwoModeMeasure ε) (lbTwoModeMeasure (-ε))).toReal ≤ 16 * ε ^ 2 := by
  have hle := (klDiv_lbTwoModeMeasure_le_binaryKL ε).trans (binaryKL_pEps_le hε)
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle, ?_⟩
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (by positivity)] at hr

/-- Newsvendor regret margin under `D_a(ε) = lbTwoModeMeasure ε`: for `x ≥ 2`, excess cost
over the optimal cost on `[0, xBar]` is at least `2 * ε`. -/
theorem newsvendorCost_lbTwoModeMeasure_sub_opt_ge {xBar ε x : ℝ} (hxBar : 4 ≤ xBar)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (hx : 2 ≤ x) :
    2 * ε ≤ newsvendorCost 1 1 (lbTwoModeMeasure ε) x -
      optNewsvendorCost 1 1 xBar (lbTwoModeMeasure ε) := by
  have _ := isProbabilityMeasure_lbTwoModeMeasure ε
  have hsupp := lbTwoModeMeasure_compl_Icc_eq_zero hxBar ε
  have hopt : optNewsvendorCost 1 1 xBar (lbTwoModeMeasure ε) ≤
      newsvendorCost 1 1 (lbTwoModeMeasure ε) 1 :=
    optNewsvendorCost_le zero_le_one zero_le_one _ ⟨zero_le_one, by linarith⟩
  have hsub := newsvendorCost_sub_eq_integral_grad (h := 1) (b := 1) hsupp x 1
  have hg_cont : Continuous (newsvendorGrad 1 1 (lbTwoModeMeasure ε)) := by
    rw [show newsvendorGrad 1 1 (lbTwoModeMeasure ε) =
      fun u ↦ (1 + 1) * cdf (lbTwoModeMeasure ε) u - 1 from funext (newsvendorGrad_def 1 1 _)]
    exact (continuous_const.mul (continuous_cdf_lbTwoModeMeasure ε)).sub continuous_const
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 1 2)
    (hg_cont.intervalIntegrable (μ := volume) 2 x)).symm
  have hp : (pEps ε : ℝ) = 1 / 2 + ε :=
    pEps_coe_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hint12 : ∫ u in (1 : ℝ)..2, newsvendorGrad 1 1 (lbTwoModeMeasure ε) u = 2 * ε := by
    have hcongr : Set.EqOn (newsvendorGrad 1 1 (lbTwoModeMeasure ε)) (fun _ ↦ 2 * ε)
        (Set.uIcc 1 2) := fun u hu ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hu
      rw [newsvendorGrad_def, cdf_lbTwoModeMeasure, hp,
        show min 1 u = 1 from min_eq_left hu.1, max_eq_right zero_le_one,
        show min 1 (u - 3) = u - 3 from min_eq_right (by linarith [hu.2]),
        max_eq_left (by linarith [hu.2])]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hint2x : 0 ≤ ∫ u in (2 : ℝ)..x, newsvendorGrad 1 1 (lbTwoModeMeasure ε) u := by
    refine intervalIntegral.integral_nonneg hx fun u hu ↦ ?_
    rw [newsvendorGrad_def, cdf_lbTwoModeMeasure, hp,
      show min 1 u = 1 from min_eq_left (by linarith [hu.1]), max_eq_right zero_le_one]
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (1 / 2 + ε))
      (le_max_left 0 (min 1 (u - 3)))]
  linarith

/-- Symmetric newsvendor regret margin under `D_b(ε) = lbTwoModeMeasure (-ε)`: for `x ≤ 2`,
excess cost over the optimal cost on `[0, xBar]` is at least `2 * ε`. -/
theorem newsvendorCost_lbTwoModeMeasure_neg_sub_opt_ge {xBar ε x : ℝ} (hxBar : 4 ≤ xBar)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (hx : x ≤ 2) :
    2 * ε ≤ newsvendorCost 1 1 (lbTwoModeMeasure (-ε)) x -
      optNewsvendorCost 1 1 xBar (lbTwoModeMeasure (-ε)) := by
  have _ := isProbabilityMeasure_lbTwoModeMeasure (-ε)
  have hsupp := lbTwoModeMeasure_compl_Icc_eq_zero hxBar (-ε)
  have hopt : optNewsvendorCost 1 1 xBar (lbTwoModeMeasure (-ε)) ≤
      newsvendorCost 1 1 (lbTwoModeMeasure (-ε)) 3 :=
    optNewsvendorCost_le zero_le_one zero_le_one _ ⟨by norm_num, by linarith⟩
  have hsub := newsvendorCost_sub_eq_integral_grad (h := 1) (b := 1) hsupp x 3
  have hg_cont : Continuous (fun u ↦ -newsvendorGrad 1 1 (lbTwoModeMeasure (-ε)) u) := by
    rw [show (fun u ↦ -newsvendorGrad 1 1 (lbTwoModeMeasure (-ε)) u) =
        fun u ↦ -((1 + 1) * cdf (lbTwoModeMeasure (-ε)) u - 1) from
      funext fun u ↦ congrArg Neg.neg (newsvendorGrad_def 1 1 _ u)]
    exact ((continuous_const.mul (continuous_cdf_lbTwoModeMeasure (-ε))).sub continuous_const).neg
  have hsymm : ∫ u in (3 : ℝ)..x, newsvendorGrad 1 1 (lbTwoModeMeasure (-ε)) u =
      ∫ u in x..(3 : ℝ), (-newsvendorGrad 1 1 (lbTwoModeMeasure (-ε)) u) := by
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_neg]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) x 2)
    (hg_cont.intervalIntegrable (μ := volume) 2 3)).symm
  have hp : (pEps (-ε) : ℝ) = 1 / 2 - ε := by
    rw [pEps_coe_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
  have hint23 : ∫ u in (2 : ℝ)..3, (-newsvendorGrad 1 1 (lbTwoModeMeasure (-ε)) u) = 2 * ε := by
    have hcongr : Set.EqOn (fun u ↦ -newsvendorGrad 1 1 (lbTwoModeMeasure (-ε)) u)
        (fun _ ↦ 2 * ε) (Set.uIcc 2 3) := fun u hu ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hu; dsimp only
      rw [newsvendorGrad_def, cdf_lbTwoModeMeasure, hp,
        show min 1 u = 1 from min_eq_left (by linarith [hu.1]), max_eq_right zero_le_one,
        show min 1 (u - 3) = u - 3 from min_eq_right (by linarith [hu.2]),
        max_eq_left (by linarith [hu.2])]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hintx2 : 0 ≤ ∫ u in x..(2 : ℝ), (-newsvendorGrad 1 1 (lbTwoModeMeasure (-ε)) u) := by
    refine intervalIntegral.integral_nonneg hx fun u hu ↦ ?_
    rw [newsvendorGrad_def, cdf_lbTwoModeMeasure, hp,
      show max 0 (min 1 (u - 3)) = 0 from max_eq_left (min_le_of_right_le (by linarith [hu.2]))]
    have hle1 : max 0 (min 1 u) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    nlinarith [mul_le_mul_of_nonneg_left hle1 (by linarith : (0 : ℝ) ≤ 1 / 2 - ε)]
  linarith

end TwoModeHardDistributions

/-! ### 3. Batch Instance Construction and Minimax Reduction -/

section BatchReduction

/-- Disjoint-batch demand distribution sequence over `K` batches of length at most `Δ`: period `t`
follows `lbTwoModeMeasure ε` if `σ ⟨t / Δ, _⟩ = true` and `lbTwoModeMeasure (-ε)` otherwise. -/
def batchDist {K : ℕ} (Δ : ℕ) (ε : ℝ) (σ : Fin K → Bool) (t : ℕ) : Measure ℝ :=
  if h : t / Δ < K then
    if σ ⟨t / Δ, h⟩ then lbTwoModeMeasure ε else lbTwoModeMeasure (-ε)
  else lbTwoModeMeasure ε

theorem batchDist_def {K : ℕ} (Δ : ℕ) (ε : ℝ) (σ : Fin K → Bool) (t : ℕ) :
    batchDist Δ ε σ t =
      if h : t / Δ < K then
        if σ ⟨t / Δ, h⟩ then lbTwoModeMeasure ε else lbTwoModeMeasure (-ε)
      else lbTwoModeMeasure ε := rfl

private lemma isProbabilityMeasure_batchDist {K : ℕ} (Δ : ℕ) (ε : ℝ) (σ : Fin K → Bool) (t : ℕ) :
    IsProbabilityMeasure (batchDist Δ ε σ t) := by
  rw [batchDist_def]; split_ifs <;> exact isProbabilityMeasure_lbTwoModeMeasure _

private lemma batchDist_compl_Icc_eq_zero {K : ℕ} (Δ : ℕ) {xBar : ℝ} (hxBar : 4 ≤ xBar)
    (ε : ℝ) (σ : Fin K → Bool) (t : ℕ) : batchDist Δ ε σ t (Set.Icc 0 xBar)ᶜ = 0 := by
  rw [batchDist_def]; split_ifs <;> exact lbTwoModeMeasure_compl_Icc_eq_zero hxBar _

private lemma continuous_cdf_batchDist {K : ℕ} (Δ : ℕ) (ε : ℝ) (σ : Fin K → Bool) (t : ℕ) :
    Continuous (cdf (batchDist Δ ε σ t)) := by
  rw [batchDist_def]; split_ifs <;> exact continuous_cdf_lbTwoModeMeasure _

private lemma batchDist_eq_of_div_eq {K : ℕ} {Δ : ℕ} (ε : ℝ) (σ : Fin K → Bool) {t₁ t₂ : ℕ}
    (hdiv : t₁ / Δ = t₂ / Δ) : batchDist Δ ε σ t₁ = batchDist Δ ε σ t₂ := by
  simp only [batchDist_def, hdiv]

private lemma filter_div_ne_subset_image_Icc {T K Δ : ℕ} (hΔ : 1 ≤ Δ) (hTK : T ≤ K * Δ) :
    (Finset.Ioc 0 (T - 1)).filter (fun t ↦ t / Δ ≠ (t - 1) / Δ) ⊆
      (Finset.Icc 1 (K - 1)).image (· * Δ) := by
  intro t ht
  rw [Finset.mem_filter, Finset.mem_Ioc] at ht
  rcases ht with ⟨⟨ht0, htT⟩, hne⟩
  have hmod : t % Δ = 0 := by
    by_contra hmod0
    have hdiv1 : t = Δ * (t / Δ) + t % Δ := (Nat.div_add_mod t Δ).symm
    have hrΔ : t % Δ < Δ := Nat.mod_lt t hΔ
    have hsub : t - 1 = Δ * (t / Δ) + (t % Δ - 1) := by omega
    have hzero : (t % Δ - 1) / Δ = 0 := Nat.div_eq_of_lt (by omega)
    have heq : (t - 1) / Δ = t / Δ := by rw [hsub, Nat.mul_add_div hΔ, hzero, add_zero]
    exact hne heq.symm
  have hteq : (t / Δ) * Δ = t := by
    have h := Nat.div_add_mod t Δ; rw [hmod, add_zero, mul_comm] at h; exact h
  have hq1 : 1 ≤ t / Δ := Nat.div_pos (by
    by_contra hlt
    have hqz : t / Δ = 0 := Nat.div_eq_of_lt (not_le.mp hlt)
    rw [hqz, zero_mul] at hteq; omega) hΔ
  have hltT : t < T := by omega
  have hqK : t / Δ ≤ K - 1 :=
    Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul (by nlinarith [hltT, hTK] : t < Δ * K))
  exact Finset.mem_image.mpr ⟨t / Δ, Finset.mem_Icc.mpr ⟨hq1, hqK⟩, hteq⟩

/-- `batchDist Δ ε σ` has at most `K - 1` switches across `[0, T - 1]` when `T ≤ K * Δ`. -/
theorem switchCount_batchDist_le {T K Δ : ℕ} (hΔ : 1 ≤ Δ) (hTK : T ≤ K * Δ)
    (ε : ℝ) (σ : Fin K → Bool) :
    switchCount (batchDist Δ ε σ) 0 (T - 1) ≤ K - 1 := by
  classical
  rw [switchCount_def]
  calc ∑ t ∈ Finset.Ioc 0 (T - 1),
        @ite _ (batchDist Δ ε σ t = batchDist Δ ε σ (t - 1)) (Classical.propDecidable _) 0 1
    _ ≤ ∑ _t ∈ (Finset.Ioc 0 (T - 1)).filter (fun t ↦ t / Δ ≠ (t - 1) / Δ), 1 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun t _ ↦ ?_
        by_cases hdiv : t / Δ = (t - 1) / Δ
        · simp [batchDist_eq_of_div_eq ε σ hdiv, hdiv]
        · simp only [hdiv, ne_eq, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
    _ = ((Finset.Ioc 0 (T - 1)).filter (fun t ↦ t / Δ ≠ (t - 1) / Δ)).card := by simp
    _ ≤ ((Finset.Icc 1 (K - 1)).image (· * Δ)).card :=
        Finset.card_le_card (filter_div_ne_subset_image_Icc hΔ hTK)
    _ ≤ (Finset.Icc 1 (K - 1)).card := Finset.card_image_le
    _ = K - 1 := by rw [Nat.card_Icc]; omega

/-- `batchDist Δ ε σ` satisfies `2 * tvVariation ≤ (K - 1) * (4 * |ε|)` across `[0, T - 1]` when
`T ≤ K * Δ`. -/
theorem two_mul_tvVariation_batchDist_le {T K Δ : ℕ} (hΔ : 1 ≤ Δ) (hTK : T ≤ K * Δ)
    (ε : ℝ) (σ : Fin K → Bool) :
    2 * tvVariation (batchDist Δ ε σ) 0 (T - 1) ≤ ((K - 1 : ℕ) : ℝ) * (4 * |ε|) := by
  rw [tvVariation_def]
  have hstep : ∀ t ∈ Finset.Ioc 0 (T - 1),
      probTvDist (batchDist Δ ε σ t) (batchDist Δ ε σ (t - 1)) ≤ 2 * |ε| := fun t _ ↦ by
    have hc : ∀ s : ℕ, batchDist Δ ε σ s = lbTwoModeMeasure ε ∨
        batchDist Δ ε σ s = lbTwoModeMeasure (-ε) := fun s ↦ by
      rw [batchDist_def]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl; exact Or.inl rfl]
    rcases hc t with ht | ht <;> rcases hc (t - 1) with ht' | ht' <;> rw [ht, ht']
    · rw [probTvDist_self]; positivity
    · exact probTvDist_lbTwoModeMeasure_le ε
    · rw [probTvDist_comm]; exact probTvDist_lbTwoModeMeasure_le ε
    · rw [probTvDist_self]; positivity
  have hcard : (((Finset.Ioc 0 (T - 1)).filter (fun t ↦ t / Δ ≠ (t - 1) / Δ)).card : ℝ) ≤
      ((K - 1 : ℕ) : ℝ) := by
    have h1 := Finset.card_le_card (filter_div_ne_subset_image_Icc hΔ hTK)
    have h2 : ((Finset.Icc 1 (K - 1)).image (· * Δ)).card ≤ (Finset.Icc 1 (K - 1)).card :=
      Finset.card_image_le
    rw [Nat.card_Icc] at h2
    exact_mod_cast (h1.trans h2).trans (by omega)
  have hsum : ∑ t ∈ Finset.Ioc 0 (T - 1),
      probTvDist (batchDist Δ ε σ t) (batchDist Δ ε σ (t - 1)) ≤
      ((K - 1 : ℕ) : ℝ) * (2 * |ε|) := by
    calc ∑ t ∈ Finset.Ioc 0 (T - 1), probTvDist (batchDist Δ ε σ t) (batchDist Δ ε σ (t - 1))
      _ ≤ ∑ t ∈ (Finset.Ioc 0 (T - 1)).filter (fun t ↦ t / Δ ≠ (t - 1) / Δ), (2 * |ε|) := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun t ht ↦ ?_
          by_cases hdiv : t / Δ = (t - 1) / Δ
          · rw [batchDist_eq_of_div_eq ε σ hdiv, probTvDist_self, ite_eq_right (not_not.mpr hdiv)]
          · rw [ite_eq_left hdiv]; exact hstep t ht
      _ = (((Finset.Ioc 0 (T - 1)).filter (fun t ↦ t / Δ ≠ (t - 1) / Δ)).card : ℝ) * (2 * |ε|) :=
          by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((K - 1 : ℕ) : ℝ) * (2 * |ε|) := by gcongr
  linarith

private lemma flipAt_involutive {K : ℕ} (j : Fin K) :
    Function.Involutive (fun (σ : Fin K → Bool) (k : Fin K) ↦ if k = j then !σ k else σ k) := by
  intro σ; funext k; by_cases hk : k = j <;> simp [hk]

private lemma card_filter_div_eq_le_mod (t Δ : ℕ) :
    (Finset.univ.filter (fun k : Fin t ↦ k.val / Δ = t / Δ)).card ≤ t % Δ := by
  have hinj : Set.InjOn (fun k : Fin t ↦ k.val - (t / Δ) * Δ)
      ↑(Finset.univ.filter (fun k : Fin t ↦ k.val / Δ = t / Δ)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    have ha0 : (t / Δ) * Δ ≤ a.val := ha.2 ▸ Nat.div_mul_le_self a.val Δ
    have hb0 : (t / Δ) * Δ ≤ b.val := hb.2 ▸ Nat.div_mul_le_self b.val Δ
    dsimp only at hab; exact Fin.ext (by omega)
  have hmaps : Set.MapsTo (fun k : Fin t ↦ k.val - (t / Δ) * Δ)
      ↑(Finset.univ.filter (fun k : Fin t ↦ k.val / Δ = t / Δ)) ↑(Finset.range (t % Δ)) := by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_filter] at hk
    have hk0 : (t / Δ) * Δ ≤ k.val := hk.2 ▸ Nat.div_mul_le_self k.val Δ
    have hdivt : (t / Δ) * Δ + t % Δ = t := by linarith [Nat.div_add_mod t Δ]
    rw [Finset.mem_coe, Finset.mem_range]; have _ := k.isLt; dsimp only; omega
  simpa using Finset.card_le_card_of_injOn _ hmaps hinj

private lemma one_period_avg_lower_bound {T K Δ : ℕ} (hΔ : 1 ≤ Δ) (hTK : T ≤ K * Δ)
    {xBar ε : ℝ} (hxBar : 4 ≤ xBar) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (π : CausalPolicy T) (t : Fin T) :
    (1 / 2 : ℝ) * ε * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) ≤
      ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ σ : Fin K → Bool,
        ∫ ω, (newsvendorCost 1 1 (batchDist Δ ε σ t.val)
          (clampOrder xBar (π.decide t (historyPrefix t ω))) -
          optNewsvendorCost 1 1 xBar (batchDist Δ ε σ t.val))
          ∂(Measure.pi fun i : Fin T ↦ batchDist Δ ε σ i.val) := by
  let G (σ : Fin K → Bool) := batchDist Δ ε σ
  let P (σ : Fin K → Bool) : Measure (Fin T → ℝ) := Measure.pi fun i : Fin T ↦ G σ i.val
  let Q (σ : Fin K → Bool) : Measure (Fin t.val → ℝ) :=
    Measure.pi fun k : Fin t.val ↦ G σ k.val
  have _ : ∀ σ i, IsProbabilityMeasure (G σ i) := fun σ i ↦ isProbabilityMeasure_batchDist Δ ε σ i
  have _ : ∀ σ, IsProbabilityMeasure (P σ) := fun σ ↦ Measure.pi.instIsProbabilityMeasure _
  have _ : ∀ σ, IsProbabilityMeasure (Q σ) := fun σ ↦ Measure.pi.instIsProbabilityMeasure _
  let B : Set (Fin t.val → ℝ) := {h | 2 < clampOrder xBar (π.decide t h)}
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const ((measurable_clampOrder xBar).comp (π.measurable_decide t))
  let A : Set (Fin T → ℝ) := historyPrefix t ⁻¹' B
  have hA : MeasurableSet A := measurable_historyPrefix t hB
  let j : Fin K := ⟨t.val / Δ, Nat.div_lt_of_lt_mul (by nlinarith [t.isLt, hTK] : t.val < Δ * K)⟩
  have hterm : ∀ σ (b : Bool), σ j = b →
      (2 * ε) * (if b then (Q σ).real B else (Q σ).real Bᶜ) ≤
        ∫ ω, (newsvendorCost 1 1 (G σ t.val) (clampOrder xBar (π.decide t (historyPrefix t ω))) -
          optNewsvendorCost 1 1 xBar (G σ t.val)) ∂(P σ) := fun σ b hσj ↦ by
    have hint := integrable_clamped_sub_opt (P := P σ) (μ := G σ t.val) zero_le_one zero_le_one
      (by linarith) (batchDist_compl_Icc_eq_zero Δ hxBar ε σ t.val)
      ((π.measurable_decide t).comp (measurable_historyPrefix t))
    have hQ : Q σ = (P σ).map (historyPrefix t) := (map_historyPrefix (fun i ↦ G σ i.val) t).symm
    cases b
    · have hGt : G σ t.val = lbTwoModeMeasure (-ε) := by
        dsimp only [G]
        rw [batchDist_def, dite_eq_left j.isLt, ite_eq_right (show σ ⟨t.val / Δ, j.isLt⟩ ≠ true
          from by simpa [j] using hσj)]
      have hmap : (P σ).real Aᶜ = (Q σ).real Bᶜ := by
        rw [hQ, show Aᶜ = historyPrefix t ⁻¹' Bᶜ by rfl,
          map_measureReal_apply (measurable_historyPrefix t) hB.compl]
      rw [ite_eq_right (by simp), ← hmap, mul_comm (2 * ε), ← smul_eq_mul, ← setIntegral_const,
        ← integral_indicator hA.compl]
      refine integral_mono ((integrable_const (2 * ε)).indicator hA.compl) hint fun ω ↦ ?_
      by_cases hω : ω ∈ Aᶜ
      · rw [Set.indicator_of_mem hω, hGt]
        exact newsvendorCost_lbTwoModeMeasure_neg_sub_opt_ge hxBar hε0.le hε1 (not_lt.mp hω)
      · rw [Set.indicator_of_notMem hω]
        exact sub_nonneg.mpr (optNewsvendorCost_le zero_le_one zero_le_one _
          (clampOrder_mem_Icc (by linarith) (π.decide t (historyPrefix t ω))))
    · have hGt : G σ t.val = lbTwoModeMeasure ε := by
        dsimp only [G]; rw [batchDist_def, dite_eq_left j.isLt, ite_eq_left hσj]
      have hmap : (P σ).real A = (Q σ).real B := by
        rw [hQ, map_measureReal_apply (measurable_historyPrefix t) hB]
      rw [ite_eq_left rfl, ← hmap, mul_comm (2 * ε), ← smul_eq_mul, ← setIntegral_const,
        ← integral_indicator hA]
      refine integral_mono ((integrable_const (2 * ε)).indicator hA) hint fun ω ↦ ?_
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω, hGt]
        exact newsvendorCost_lbTwoModeMeasure_sub_opt_ge hxBar hε0.le hε1 (le_of_lt hω)
      · rw [Set.indicator_of_notMem hω]
        exact sub_nonneg.mpr (optNewsvendorCost_le zero_le_one zero_le_one _
          (clampOrder_mem_Icc (by linarith) (π.decide t (historyPrefix t ω))))
  let flip : (Fin K → Bool) ≃ (Fin K → Bool) := (flipAt_involutive j).toPerm
  let term (σ : Fin K → Bool) : ℝ :=
    ∫ ω, (newsvendorCost 1 1 (G σ t.val) (clampOrder xBar (π.decide t (historyPrefix t ω))) -
      optNewsvendorCost 1 1 xBar (G σ t.val)) ∂(P σ)
  have hpair : ∀ σ : Fin K → Bool,
      ε * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) ≤ term σ + term (flip σ) := fun σ ↦ by
    let σT : Fin K → Bool := Function.update σ j true
    let σF : Fin K → Bool := Function.update σ j false
    have hpair_eq : term σ + term (flip σ) = term σT + term σF := by
      have hflip_def : ∀ k, flip σ k = if k = j then !σ k else σ k := fun _ ↦ rfl
      cases hσj : σ j
      · have h1 : σ = σF := by funext k; by_cases hk : k = j <;> simp [σF, hk, hσj]
        have h2 : flip σ = σT := by funext k; by_cases hk : k = j <;> simp [σT, hflip_def, hk, hσj]
        rw [h2, h1, add_comm]
      · have h1 : σ = σT := by funext k; by_cases hk : k = j <;> simp [σT, hk, hσj]
        have h2 : flip σ = σF := by funext k; by_cases hk : k = j <;> simp [σF, hflip_def, hk, hσj]
        rw [h2, h1]
    rw [hpair_eq]
    have hT := by simpa using hterm σT true (by simp [σT])
    have hF := by simpa using hterm σF false (by simp [σF])
    have hkl_coord : ∀ k : Fin t.val, klDiv (G σF k.val) (G σT k.val) ≠ ∞ ∧
        (klDiv (G σF k.val) (G σT k.val)).toReal ≤
          if k.val / Δ = t.val / Δ then 16 * ε ^ 2 else 0 := fun k ↦ by
      have hklt : k.val / Δ < K :=
        Nat.div_lt_of_lt_mul (by nlinarith [k.isLt, t.isLt, hTK] : k.val < Δ * K)
      by_cases hdiv : k.val / Δ = t.val / Δ
      · have heqj : (⟨k.val / Δ, hklt⟩ : Fin K) = j := Fin.ext hdiv
        have hGF : G σF k.val = lbTwoModeMeasure (-ε) := by
          dsimp only [G]; rw [batchDist_def, dite_eq_left hklt, heqj]; simp [σF]
        have hGT : G σT k.val = lbTwoModeMeasure ε := by
          dsimp only [G]; rw [batchDist_def, dite_eq_left hklt, heqj]; simp [σT]
        have hkl := toReal_klDiv_lbTwoModeMeasure_le (ε := -ε)
          (by rw [abs_neg, abs_of_pos hε0]; exact hε1)
        simp only [neg_neg, neg_sq] at hkl; rw [hGF, hGT, ite_eq_left hdiv]; exact hkl
      · have hne_j : (⟨k.val / Δ, hklt⟩ : Fin K) ≠ j := fun hc ↦ hdiv (congrArg Fin.val hc)
        have hGF_eq_GT : G σF k.val = G σT k.val := by
          dsimp only [G]; rw [batchDist_def, batchDist_def, dite_eq_left hklt, dite_eq_left hklt]
          simp [σF, σT, Function.update_of_ne hne_j]
        rw [hGF_eq_GT, klDiv_self, ite_eq_right hdiv]; simp
    have hkl_fin : klDiv (Q σF) (Q σT) ≠ ∞ := (klDiv_pi_ne_top_iff _ _).mpr fun k ↦ (hkl_coord k).1
    have hkl_le : (klDiv (Q σF) (Q σT)).toReal ≤ ((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2 := by
      rw [toReal_klDiv_pi_eq_sum fun k ↦ (hkl_coord k).1]
      have hle1 : ((Finset.univ.filter (fun k : Fin t.val ↦ k.val / Δ = t.val / Δ)).card : ℝ) ≤
          ((t.val % Δ : ℕ) : ℝ) := by exact_mod_cast card_filter_div_eq_le_mod t.val Δ
      have hmod_le : t.val % Δ ≤ Δ - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt t.val hΔ)
      have hle2 : ((t.val % Δ : ℕ) : ℝ) ≤ ((Δ - 1 : ℕ) : ℝ) := by exact_mod_cast hmod_le
      calc ∑ k : Fin t.val, (klDiv (G σF k.val) (G σT k.val)).toReal
        _ ≤ ∑ k : Fin t.val, if k.val / Δ = t.val / Δ then 16 * ε ^ 2 else 0 :=
            Finset.sum_le_sum fun k _ ↦ (hkl_coord k).2
        _ = ((Finset.univ.filter (fun k : Fin t.val ↦ k.val / Δ = t.val / Δ)).card : ℝ) *
              (16 * ε ^ 2) := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((t.val % Δ : ℕ) : ℝ) * (16 * ε ^ 2) := by gcongr
        _ ≤ ((Δ - 1 : ℕ) : ℝ) * (16 * ε ^ 2) := by gcongr
        _ = ((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2 := by ring
    have hbh := half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add
      (μ := Q σF) (ν := Q σT) hkl_fin hB
    have hexp := Real.exp_le_exp.mpr (neg_le_neg hkl_le)
    nlinarith
  have hsum_flip : ∑ σ : Fin K → Bool, term (flip σ) = ∑ σ : Fin K → Bool, term σ :=
    Fintype.sum_equiv flip _ _ fun _ ↦ rfl
  have hsum2 : ((2 ^ K : ℕ) : ℝ) * (ε * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2))) ≤
      2 * ∑ σ : Fin K → Bool, term σ :=
    (show ((2 ^ K : ℕ) : ℝ) * (ε * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2))) =
        ∑ _σ : Fin K → Bool, ε * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) by
      simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]).trans_le <|
      (Finset.sum_le_sum fun σ _ ↦ hpair σ).trans_eq
        (by rw [Finset.sum_add_distrib, hsum_flip]; ring)
  exact (le_inv_mul_iff₀ (by positivity : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ))).mpr (by linarith)

/-- Batch minimax reduction for deterministic causal policies. -/
theorem batch_minimax_avg_lower_bound {T K Δ : ℕ} (hΔ : 1 ≤ Δ) (hTK : T ≤ K * Δ)
    {xBar ε : ℝ} (hxBar : 4 ≤ xBar) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (π : CausalPolicy T) :
    (1 / 2 : ℝ) * (T : ℝ) * ε * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) ≤
      ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ σ : Fin K → Bool,
        expectedDynamicRegret 1 1 xBar T π (batchDist Δ ε σ) := by
  simp_rw [expectedDynamicRegret_def]; rw [Finset.sum_comm, Finset.mul_sum]
  exact (show (1 / 2 : ℝ) * (T : ℝ) * ε * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) =
      ∑ _t : Fin T, (1 / 2 : ℝ) * ε * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) by
    simp [Finset.sum_const]; ring).trans_le
    (Finset.sum_le_sum fun t _ ↦ one_period_avg_lower_bound hΔ hTK hxBar hε0 hε1 π t)

/-- Batch minimax reduction for randomized causal policies via Fubini over the seed measure. -/
theorem batch_minimax_avg_lower_bound_rand {T K Δ : ℕ} (hΔ : 1 ≤ Δ) (hTK : T ≤ K * Δ)
    {xBar ε : ℝ} (hxBar : 4 ≤ xBar) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    {Ω : Type*} [MeasurableSpace Ω] (ρ : RandCausalPolicy Ω T) :
    (1 / 2 : ℝ) * (T : ℝ) * ε * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) ≤
      ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ σ : Fin K → Bool,
        expectedDynamicRegretRand 1 1 xBar T ρ (batchDist Δ ε σ) := by
  have _ := ρ.isProb_seed
  have hint : ∀ σ : Fin K → Bool,
      Integrable (fun u ↦ expectedDynamicRegret 1 1 xBar T (ρ.fixSeed u) (batchDist Δ ε σ))
        ρ.seed := fun σ ↦
    integrable_expectedDynamicRegret_fixSeed zero_le_one zero_le_one (by linarith) ρ
      (fun t _ ↦ isProbabilityMeasure_batchDist Δ ε σ t)
      (fun t _ ↦ batchDist_compl_Icc_eq_zero Δ hxBar ε σ t)
  have havg : ∫ u, ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ σ : Fin K → Bool,
      expectedDynamicRegret 1 1 xBar T (ρ.fixSeed u) (batchDist Δ ε σ) ∂ρ.seed =
      ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ σ : Fin K → Bool,
        expectedDynamicRegretRand 1 1 xBar T ρ (batchDist Δ ε σ) := by
    rw [integral_const_mul, integral_finsetSum _ fun σ _ ↦ hint σ]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    exact (expectedDynamicRegret_randCausal_eq zero_le_one zero_le_one (by linarith) ρ
      (fun t _ ↦ isProbabilityMeasure_batchDist Δ ε σ t)
      (fun t _ ↦ batchDist_compl_Icc_eq_zero Δ hxBar ε σ t)).symm
  rw [← havg]
  exact (show (1 / 2 : ℝ) * (T : ℝ) * ε * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) =
      ∫ _, ((1 / 2 : ℝ) * (T : ℝ) * ε *
        Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2))) ∂ρ.seed by
      simp [integral_const, probReal_univ]).trans_le
    (integral_mono (integrable_const _) ((integrable_finsetSum _ fun σ _ ↦ hint σ).const_mul _)
      fun u ↦ batch_minimax_avg_lower_bound hΔ hTK hxBar hε0 hε1 (ρ.fixSeed u))

end BatchReduction

/-! ### 4. Main Theorems (`\label{thm:lb_cxv}`) and Randomized Corollaries -/

section MainTheorems

private lemma avg_le_ciSup_of_mem {K : ℕ} {α : Type*} (P : α → Prop) (f : α → ℝ)
    (hbdd : BddAbove (Set.range fun g : {x // P x} ↦ f g.1))
    (g : (Fin K → Bool) → α) (hg : ∀ σ, P (g σ)) :
    ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ σ : Fin K → Bool, f (g σ) ≤ ⨆ x : {x // P x}, f x.1 :=
  (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ))).mpr <|
    (Finset.sum_le_sum fun σ _ ↦ le_ciSup hbdd ⟨g σ, hg σ⟩).trans_eq
      (by simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin])

private lemma lb_cxv_switch_params {T S : ℕ} (hS : 1 ≤ S) (hST : S ≤ T) :
    ∃ (K Δ : ℕ) (ε : ℝ), 1 ≤ K ∧ 1 ≤ Δ ∧ T ≤ K * Δ ∧ K - 1 ≤ S ∧
      0 < ε ∧ ε ≤ 1 / 4 ∧
      (Real.exp (-16) / 4) * Real.sqrt ((S : ℝ) * (T : ℝ)) ≤
        (1 / 2 : ℝ) * (T : ℝ) * ε * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) := by
  let Δ : ℕ := (T + S - 1) / S
  let K : ℕ := (T + Δ - 1) / Δ
  have hΔ : 1 ≤ Δ := Nat.div_pos (by omega) hS
  have hT_le_SΔ : T ≤ S * Δ := by
    have hlt : T + S - 1 < S * Δ + S := by
      simpa [Δ, Nat.mul_succ] using Nat.lt_mul_div_succ (T + S - 1) hS
    omega
  have hSΔ_le : S * Δ ≤ 2 * T := by
    have h1 : S * Δ ≤ T + S := by
      rw [mul_comm]; exact (Nat.div_mul_le_self (T + S - 1) S).trans (Nat.sub_le _ _)
    omega
  have hK : 1 ≤ K := Nat.div_pos (by omega) hΔ
  have hT_le_KΔ : T ≤ K * Δ := by
    have hlt : T + Δ - 1 < K * Δ + Δ := by
      rw [mul_comm K Δ]; simpa [K, Nat.mul_succ] using Nat.lt_mul_div_succ (T + Δ - 1) hΔ
    by_contra hlt'
    have h1 : K * Δ + 1 ≤ T := Nat.succ_le_of_lt (not_le.mp hlt')
    omega
  have hKS : K ≤ S := by
    have hlt : T + Δ - 1 < Δ * (S + 1) := by
      have h1 : T ≤ Δ * S := by nlinarith [hT_le_SΔ]
      rw [mul_add, mul_one]; omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)
  by_cases hbig : 17 ≤ Δ
  · refine ⟨K, Δ, (Real.sqrt (Δ : ℝ))⁻¹, hK, hΔ, hT_le_KΔ, by omega,
      inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)), ?_, ?_⟩
    · have h4 : (4 : ℝ) ≤ Real.sqrt (Δ : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 16 ≤ Δ))
      simpa using inv_anti₀ (by norm_num) h4
    · have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
      have hspos : 0 < Real.sqrt (Δ : ℝ) := Real.sqrt_pos.mpr hΔ_pos
      have hexp_le : ((Δ - 1 : ℕ) : ℝ) * 16 * ((Real.sqrt (Δ : ℝ))⁻¹) ^ 2 ≤ 16 := by
        rw [inv_pow, Real.sq_sqrt hΔ_pos.le]
        have hsub : ((Δ - 1 : ℕ) : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast Nat.sub_le Δ 1
        calc ((Δ - 1 : ℕ) : ℝ) * 16 * (Δ : ℝ)⁻¹
          _ ≤ (Δ : ℝ) * 16 * (Δ : ℝ)⁻¹ := by gcongr
          _ = 16 := by field_simp [hΔ_pos.ne']
      have hexp := Real.exp_le_exp.mpr (neg_le_neg hexp_le)
      have hsqrt_le : Real.sqrt ((S : ℝ) * (T : ℝ)) * Real.sqrt (Δ : ℝ) ≤ 2 * (T : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        have hreal : (S : ℝ) * (Δ : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast hSΔ_le
        exact (Real.sqrt_le_sqrt (by nlinarith [show (0 : ℝ) ≤ (T : ℝ) by positivity])).trans_eq
          (Real.sqrt_sq (by positivity))
      have hrate : (1 / 4 : ℝ) * Real.sqrt ((S : ℝ) * (T : ℝ)) ≤
          (1 / 2 : ℝ) * (T : ℝ) * (Real.sqrt (Δ : ℝ))⁻¹ :=
        (le_mul_inv_iff₀ hspos).mpr (by linarith [hsqrt_le])
      calc (Real.exp (-16) / 4) * Real.sqrt ((S : ℝ) * (T : ℝ))
        _ = ((1 / 4 : ℝ) * Real.sqrt ((S : ℝ) * (T : ℝ))) * Real.exp (-16) := by ring
        _ ≤ ((1 / 2 : ℝ) * (T : ℝ) * (Real.sqrt (Δ : ℝ))⁻¹) *
              Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ((Real.sqrt (Δ : ℝ))⁻¹) ^ 2)) :=
            mul_le_mul hrate hexp (Real.exp_pos _).le (by positivity)
        _ = (1 / 2 : ℝ) * (T : ℝ) * (Real.sqrt (Δ : ℝ))⁻¹ *
              Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ((Real.sqrt (Δ : ℝ))⁻¹) ^ 2)) := by ring
  · push Not at hbig
    refine ⟨K, Δ, (1 / 5 : ℝ), hK, hΔ, hT_le_KΔ, by omega, by norm_num, by norm_num, ?_⟩
    have h15 : ((Δ - 1 : ℕ) : ℝ) ≤ 15 := by exact_mod_cast (by omega : Δ - 1 ≤ 15)
    have hexp := Real.exp_le_exp.mpr (neg_le_neg (by nlinarith :
      ((Δ - 1 : ℕ) : ℝ) * 16 * (1 / 5 : ℝ) ^ 2 ≤ 10))
    have hexp6 : (5 / 2 : ℝ) ≤ Real.exp 6 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (5 / 2 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
        _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h2 6
        _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
    have hconst : Real.exp (-16) / 4 ≤ (1 / 2 : ℝ) * (1 / 5 : ℝ) * Real.exp (-10) := by
      rw [show Real.exp (-10) = Real.exp (-16) * Real.exp 6 by rw [← Real.exp_add]; norm_num]
      nlinarith [Real.exp_pos (-16)]
    have hST_sqrt : Real.sqrt ((S : ℝ) * (T : ℝ)) ≤ (T : ℝ) := by
      have h1 : (S : ℝ) ≤ (T : ℝ) := by exact_mod_cast hST
      exact (Real.sqrt_le_sqrt (by nlinarith [show (0 : ℝ) ≤ (T : ℝ) by positivity])).trans_eq
        (Real.sqrt_sq (by positivity))
    calc (Real.exp (-16) / 4) * Real.sqrt ((S : ℝ) * (T : ℝ))
      _ ≤ (Real.exp (-16) / 4) * (T : ℝ) := by gcongr
      _ ≤ ((1 / 2 : ℝ) * (1 / 5 : ℝ) * Real.exp (-10)) * (T : ℝ) := by gcongr
      _ ≤ ((1 / 2 : ℝ) * (1 / 5 : ℝ) *
            Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * (1 / 5 : ℝ) ^ 2))) * (T : ℝ) := by gcongr
      _ = (1 / 2 : ℝ) * (T : ℝ) * (1 / 5 : ℝ) *
            Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * (1 / 5 : ℝ) ^ 2)) := by ring

private lemma lb_cxv_tv_params {T : ℕ} {V : ℝ} (hT : 1 ≤ T) (hV0 : 0 < V) (hVT : V ≤ (T : ℝ)) :
    ∃ (K Δ : ℕ) (ε : ℝ), 1 ≤ K ∧ 1 ≤ Δ ∧ T ≤ K * Δ ∧
      ((K - 1 : ℕ) : ℝ) * (4 * ε) ≤ V ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧
      (Real.exp (-16) / 16) * V ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) ≤
        (1 / 2 : ℝ) * (T : ℝ) * ε * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) := by
  let y : ℝ := ((T : ℝ) / V) ^ ((2 : ℝ) / 3)
  let Δ₀ : ℕ := Nat.ceil y
  have hy1 : 1 ≤ y := Real.one_le_rpow ((one_le_div hV0).mpr hVT) (by norm_num)
  have hΔ₀ : 1 ≤ Δ₀ := Nat.one_le_cast.mp (hy1.trans (Nat.le_ceil y))
  by_cases hT_lt : T < Δ₀
  · let ε : ℝ := (4 * Real.sqrt (T : ℝ))⁻¹
    refine ⟨1, T, ε, le_rfl, hT, by simp, by simp [hV0.le], inv_pos.mpr (by positivity), ?_, ?_⟩
    · have h1 : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
      simpa [ε] using inv_anti₀ (by norm_num) (by linarith : (4 : ℝ) ≤ 4 * Real.sqrt (T : ℝ))
    · have hT32 : (T : ℝ) ^ ((3 : ℝ) / 2) ≤ (T : ℝ) / V :=
        (Real.rpow_le_rpow (by positivity) (Nat.lt_ceil.mp hT_lt).le (by norm_num)).trans_eq
          (by dsimp [y]; rw [← Real.rpow_mul (div_nonneg (Nat.cast_nonneg T) hV0.le)]; norm_num)
      have hVT32 : V * (T : ℝ) ^ ((3 : ℝ) / 2) ≤ (T : ℝ) := by linarith [(le_div_iff₀ hV0).mp hT32]
      have hVT2 : V * (T : ℝ) ^ 2 ≤ (Real.sqrt (T : ℝ)) ^ 3 := by
        have hT2 : (T : ℝ) ^ 2 = (T : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (T : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity),
            show (3 : ℝ) / 2 + 1 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
        have hsq3 : (Real.sqrt (T : ℝ)) ^ 3 = (T : ℝ) * Real.sqrt (T : ℝ) := by
          rw [pow_succ', Real.sq_sqrt (Nat.cast_nonneg T), mul_comm]
        rw [hT2, ← mul_assoc, hsq3]; exact mul_le_mul_of_nonneg_right hVT32 (Real.sqrt_nonneg _)
      have hrate : V ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) ≤ Real.sqrt (T : ℝ) := by
        rw [← pow_le_pow_iff_left₀ (by positivity) (Real.sqrt_nonneg _) (by norm_num : 3 ≠ 0)]
        have hlhs : (V ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = V * (T : ℝ) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (V ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hV0.le,
            ← Real.rpow_natCast ((T : ℝ) ^ ((2 : ℝ) / 3)), ← Real.rpow_mul (Nat.cast_nonneg T)]
          norm_num
        rwa [hlhs]
      have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
      have hspos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
      have hexp_le : ((T - 1 : ℕ) : ℝ) * 16 * ε ^ 2 ≤ 16 := by
        rw [show ε ^ 2 = (16 * (T : ℝ))⁻¹ by
          dsimp [ε]; rw [inv_pow, mul_pow, Real.sq_sqrt hTpos.le]; norm_num]
        have hsub : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T 1
        calc ((T - 1 : ℕ) : ℝ) * 16 * (16 * (T : ℝ))⁻¹
          _ ≤ (T : ℝ) * 16 * (16 * (T : ℝ))⁻¹ := by gcongr
          _ = 1 := by field_simp [hTpos.ne']
          _ ≤ 16 := by norm_num
      have hexp := Real.exp_le_exp.mpr (neg_le_neg hexp_le)
      have hsq : (1 / 2 : ℝ) * (T : ℝ) * ε = (1 / 8 : ℝ) * Real.sqrt (T : ℝ) := by
        calc (1 / 2 : ℝ) * (T : ℝ) * ε
          _ = (1 / 2 : ℝ) * (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) *
                (4 * Real.sqrt (T : ℝ))⁻¹ := by
              dsimp [ε]; rw [Real.mul_self_sqrt (Nat.cast_nonneg T)]
          _ = (1 / 8 : ℝ) * Real.sqrt (T : ℝ) := by field_simp [hspos.ne']; norm_num
      rw [hsq]
      calc (Real.exp (-16) / 16) * V ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)
        _ = (Real.exp (-16) / 16) * (V ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by ring
        _ ≤ (Real.exp (-16) / 16) * Real.sqrt (T : ℝ) := by gcongr
        _ ≤ (Real.exp (-16) / 8) * Real.sqrt (T : ℝ) := by gcongr; norm_num
        _ = (1 / 8 : ℝ) * Real.sqrt (T : ℝ) * Real.exp (-16) := by ring
        _ ≤ (1 / 8 : ℝ) * Real.sqrt (T : ℝ) *
              Real.exp (-(((T - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) := by gcongr
  · let K : ℕ := (T + Δ₀ - 1) / Δ₀
    let ε : ℝ := (4 * Real.sqrt (Δ₀ : ℝ))⁻¹
    have hK : 1 ≤ K := Nat.div_pos (by omega) hΔ₀
    have hT_le_KΔ : T ≤ K * Δ₀ := by
      have hlt : T + Δ₀ - 1 < K * Δ₀ + Δ₀ := by
        rw [mul_comm K Δ₀]; simpa [K, Nat.mul_succ] using Nat.lt_mul_div_succ (T + Δ₀ - 1) hΔ₀
      by_contra hlt'
      have h1 : K * Δ₀ + 1 ≤ T := Nat.succ_le_of_lt (not_le.mp hlt')
      omega
    have hKm1_lt : (K - 1) * Δ₀ < T := by
      have hmul : K * Δ₀ ≤ (T + Δ₀ - 1 : ℕ) := Nat.div_mul_le_self (T + Δ₀ - 1) Δ₀
      have hKmul : K * Δ₀ = (K - 1) * Δ₀ + Δ₀ := by
        calc K * Δ₀ = ((K - 1) + 1) * Δ₀ := by rw [Nat.sub_add_cancel hK]
          _ = (K - 1) * Δ₀ + Δ₀ := by ring
      omega
    have hΔ₀_pos : (0 : ℝ) < (Δ₀ : ℝ) := by positivity
    have hsΔ : 0 < Real.sqrt (Δ₀ : ℝ) := Real.sqrt_pos.mpr hΔ₀_pos
    have htv : ((K - 1 : ℕ) : ℝ) * (4 * ε) ≤ V := by
      rw [show 4 * ε = (Real.sqrt (Δ₀ : ℝ))⁻¹ by dsimp [ε]; field_simp [hsΔ.ne']]
      have hKm1 : ((K - 1 : ℕ) : ℝ) ≤ (T : ℝ) / (Δ₀ : ℝ) := by
        rw [le_div_iff₀ hΔ₀_pos]; exact_mod_cast hKm1_lt.le
      have hcub : ((T : ℝ) / V) ^ 2 ≤ ((Δ₀ : ℝ) * Real.sqrt (Δ₀ : ℝ)) ^ 2 := by
        have hy3 : y ^ 3 = ((T : ℝ) / V) ^ 2 := by
          dsimp [y]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (Nat.cast_nonneg T) hV0.le)]
          norm_num
        have hΔ3 : ((Δ₀ : ℝ) * Real.sqrt (Δ₀ : ℝ)) ^ 2 = (Δ₀ : ℝ) ^ 3 := by
          rw [mul_pow, Real.sq_sqrt hΔ₀_pos.le]; ring
        rw [← hy3, hΔ3]; exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil y) 3
      have hTV_le := le_of_sq_le_sq hcub (by positivity)
      have hT_le_VΔ : (T : ℝ) ≤ V * ((Δ₀ : ℝ) * Real.sqrt (Δ₀ : ℝ)) := by
        linarith [(div_le_iff₀ hV0).mp hTV_le]
      calc ((K - 1 : ℕ) : ℝ) * (Real.sqrt (Δ₀ : ℝ))⁻¹
        _ ≤ ((T : ℝ) / (Δ₀ : ℝ)) * (Real.sqrt (Δ₀ : ℝ))⁻¹ := by gcongr
        _ = (T : ℝ) / ((Δ₀ : ℝ) * Real.sqrt (Δ₀ : ℝ)) := by field_simp [hΔ₀_pos.ne', hsΔ.ne']
        _ ≤ V := (div_le_iff₀ (by positivity)).mpr hT_le_VΔ
    refine ⟨K, Δ₀, ε, hK, hΔ₀, hT_le_KΔ, htv, inv_pos.mpr (by positivity), ?_, ?_⟩
    · have h1 : (1 : ℝ) ≤ Real.sqrt (Δ₀ : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hΔ₀)
      simpa [ε] using inv_anti₀ (by norm_num) (by linarith : (4 : ℝ) ≤ 4 * Real.sqrt (Δ₀ : ℝ))
    · have hexp_le : ((Δ₀ - 1 : ℕ) : ℝ) * 16 * ε ^ 2 ≤ 16 := by
        rw [show ε ^ 2 = (16 * (Δ₀ : ℝ))⁻¹ by
          dsimp [ε]; rw [inv_pow, mul_pow, Real.sq_sqrt hΔ₀_pos.le]; norm_num]
        have hsub : ((Δ₀ - 1 : ℕ) : ℝ) ≤ (Δ₀ : ℝ) := by exact_mod_cast Nat.sub_le Δ₀ 1
        calc ((Δ₀ - 1 : ℕ) : ℝ) * 16 * (16 * (Δ₀ : ℝ))⁻¹
          _ ≤ (Δ₀ : ℝ) * 16 * (16 * (Δ₀ : ℝ))⁻¹ := by gcongr
          _ = 1 := by field_simp [hΔ₀_pos.ne']
          _ ≤ 16 := by norm_num
      have hexp := Real.exp_le_exp.mpr (neg_le_neg hexp_le)
      have hΔ_lt : (Δ₀ : ℝ) < y + 1 := Nat.ceil_lt_add_one (by positivity)
      have hΔ_le4 : (Δ₀ : ℝ) ≤ (2 * ((T : ℝ) / V) ^ ((1 : ℝ) / 3)) ^ 2 := by
        have hy_sq : ((2 * ((T : ℝ) / V) ^ ((1 : ℝ) / 3)) ^ 2) = 4 * y := by
          dsimp [y]; rw [mul_pow, ← Real.rpow_natCast (((T : ℝ) / V) ^ ((1 : ℝ) / 3)),
            ← Real.rpow_mul (div_nonneg (Nat.cast_nonneg T) hV0.le)]; norm_num
        rw [hy_sq]; linarith
      have hsΔ_le : Real.sqrt (Δ₀ : ℝ) ≤ 2 * ((T : ℝ) / V) ^ ((1 : ℝ) / 3) :=
        (Real.sqrt_le_iff).mpr ⟨by positivity, hΔ_le4⟩
      have hprod_le : V ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Δ₀ : ℝ) ≤
          2 * (T : ℝ) := by
        calc V ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Δ₀ : ℝ)
          _ ≤ V ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) *
                (2 * ((T : ℝ) / V) ^ ((1 : ℝ) / 3)) := by gcongr
          _ = 2 * ((T : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3)) := by
              rw [Real.div_rpow (Nat.cast_nonneg T) hV0.le]
              field_simp [(Real.rpow_pos_of_pos hV0 _).ne']
          _ = 2 * (T : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
      have hrate : (1 / 16 : ℝ) * (V ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) ≤
          (1 / 2 : ℝ) * (T : ℝ) * ε := by
        have hε_eq : (1 / 2 : ℝ) * (T : ℝ) * ε =
            ((1 / 8 : ℝ) * (T : ℝ)) * (Real.sqrt (Δ₀ : ℝ))⁻¹ := by
          dsimp [ε]; rw [mul_inv]; ring
        rw [hε_eq, le_mul_inv_iff₀ hsΔ]
        linarith [hprod_le]
      calc (Real.exp (-16) / 16) * V ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)
        _ = (1 / 16 : ℝ) * (V ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) * Real.exp (-16) := by ring
        _ ≤ (1 / 2 : ℝ) * (T : ℝ) * ε * Real.exp (-(((Δ₀ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) :=
            mul_le_mul hrate hexp (Real.exp_pos _).le (by positivity)

private lemma batchDist_mem_S {T K Δ S : ℕ} {xBar : ℝ} (hΔ : 1 ≤ Δ) (hTK : T ≤ K * Δ)
    (hKS : K - 1 ≤ S) (hxBar : 4 ≤ xBar) (ε : ℝ) (σ : Fin K → Bool) :
    IsContinuousInstanceS T xBar S (batchDist Δ ε σ) :=
  ⟨fun t _ ↦ ⟨isProbabilityMeasure_batchDist Δ ε σ t,
    batchDist_compl_Icc_eq_zero Δ hxBar ε σ t, continuous_cdf_batchDist Δ ε σ t⟩,
    (switchCount_batchDist_le hΔ hTK ε σ).trans hKS⟩

private lemma batchDist_mem_V {T K Δ : ℕ} {xBar V ε : ℝ} (hΔ : 1 ≤ Δ) (hTK : T ≤ K * Δ)
    (hε0 : 0 ≤ ε) (htv : ((K - 1 : ℕ) : ℝ) * (4 * ε) ≤ V) (hxBar : 4 ≤ xBar) (σ : Fin K → Bool) :
    IsContinuousInstanceV T xBar V (batchDist Δ ε σ) := by
  refine ⟨fun t _ ↦ ⟨isProbabilityMeasure_batchDist Δ ε σ t,
    batchDist_compl_Icc_eq_zero Δ hxBar ε σ t, continuous_cdf_batchDist Δ ε σ t⟩, ?_⟩
  have h2tv := two_mul_tvVariation_batchDist_le (T := T) hΔ hTK ε σ
  rw [abs_of_nonneg hε0] at h2tv
  linarith [tvVariation_nonneg (batchDist Δ ε σ) 0 (T - 1)]

private lemma bddAbove_expectedDynamicRegret {T : ℕ} {xBar : ℝ} (hxBar : 0 ≤ xBar)
    (P : (ℕ → Measure ℝ) → Prop)
    (hP : ∀ G, P G → ∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 xBar)ᶜ = 0)
    (π : CausalPolicy T) :
    BddAbove (Set.range fun G : {G // P G} ↦ expectedDynamicRegret 1 1 xBar T π G.1) := by
  refine ⟨(T : ℝ) * ((1 + 1) * xBar), ?_⟩
  rintro _ ⟨G, rfl⟩
  exact expectedDynamicRegret_le_bound zero_le_one zero_le_one hxBar π
    (fun t ht ↦ (hP G.1 G.2 t ht).1) (fun t ht ↦ (hP G.1 G.2 t ht).2)

private lemma bddAbove_expectedDynamicRegretRand {T : ℕ} {xBar : ℝ} (hxBar : 0 ≤ xBar)
    (P : (ℕ → Measure ℝ) → Prop)
    (hP : ∀ G, P G → ∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 xBar)ᶜ = 0)
    {Ω : Type*} [MeasurableSpace Ω] (ρ : RandCausalPolicy Ω T) :
    BddAbove (Set.range fun G : {G // P G} ↦ expectedDynamicRegretRand 1 1 xBar T ρ G.1) := by
  refine ⟨(T : ℝ) * ((1 + 1) * xBar), ?_⟩
  rintro _ ⟨G, rfl⟩
  exact expectedDynamicRegretRand_le_bound zero_le_one zero_le_one hxBar ρ
    (fun t ht ↦ (hP G.1 G.2 t ht).1) (fun t ht ↦ (hP G.1 G.2 t ht).2)

private lemma zero_le_ciSup_expectedDynamicRegret {T : ℕ} {xBar : ℝ} (hxBar : 0 ≤ xBar)
    {P : (ℕ → Measure ℝ) → Prop}
    (hP : ∀ G, P G → ∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 xBar)ᶜ = 0)
    {G₀ : ℕ → Measure ℝ} (hG₀ : P G₀) (π : CausalPolicy T) :
    0 ≤ ⨆ G : {G // P G}, expectedDynamicRegret 1 1 xBar T π G.1 :=
  le_ciSup_of_le (bddAbove_expectedDynamicRegret hxBar P hP π) ⟨G₀, hG₀⟩
    (Finset.sum_nonneg fun t _ ↦ integral_nonneg fun ω ↦ sub_nonneg.mpr
      (optNewsvendorCost_le zero_le_one zero_le_one _
        (clampOrder_mem_Icc hxBar (π.decide t (historyPrefix t ω)))))

private lemma zero_le_ciSup_expectedDynamicRegretRand {T : ℕ} {xBar : ℝ} (hxBar : 0 ≤ xBar)
    {P : (ℕ → Measure ℝ) → Prop}
    (hP : ∀ G, P G → ∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 xBar)ᶜ = 0)
    {G₀ : ℕ → Measure ℝ} (hG₀ : P G₀) {Ω : Type*} [MeasurableSpace Ω]
    (ρ : RandCausalPolicy Ω T) :
    0 ≤ ⨆ G : {G // P G}, expectedDynamicRegretRand 1 1 xBar T ρ G.1 :=
  le_ciSup_of_le (bddAbove_expectedDynamicRegretRand hxBar P hP ρ) ⟨G₀, hG₀⟩
    (Finset.sum_nonneg fun t _ ↦ integral_nonneg fun p ↦ sub_nonneg.mpr
      (optNewsvendorCost_le zero_le_one zero_le_one _
        (clampOrder_mem_Icc hxBar (ρ.decide t p.1 (historyPrefix t p.2)))))

/-- **Theorem (`\label{thm:lb_cxv}`, part 1)**: minimax dynamic regret lower bound
`(exp (-16) / 4) * √(S * T)` over continuous-CDF demand instances on `[0, xBar]` with switch-number
budget `S` (`1 ≤ T`, `S ≤ T`, `4 ≤ xBar`) and `h = b = 1`. -/
theorem thm_lb_cxv_switch {T S : ℕ} {xBar : ℝ} (hT : 1 ≤ T) (hST : S ≤ T) (hxBar : 4 ≤ xBar) :
    (Real.exp (-16) / 4) * Real.sqrt ((S : ℝ) * (T : ℝ)) ≤
      ⨅ π : CausalPolicy T, ⨆ G : {G // IsContinuousInstanceS T xBar S G},
        expectedDynamicRegret 1 1 xBar T π G.1 := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero]
    exact le_ciInf fun π ↦ zero_le_ciSup_expectedDynamicRegret (by linarith)
      (fun _ hG t ht ↦ ⟨(hG.1 t ht).1, (hG.1 t ht).2.1⟩)
      (batchDist_mem_S (T := T) (K := 1) hT (by omega) (by omega) hxBar 0
        (fun _ : Fin 1 ↦ true)) π
  · obtain ⟨K, Δ, ε, _, hΔ, hTK, hKS, hε0, hε1, hbound⟩ := lb_cxv_switch_params hS hST
    refine le_ciInf fun π ↦ hbound.trans
      ((batch_minimax_avg_lower_bound hΔ hTK hxBar hε0 hε1 π).trans
        (avg_le_ciSup_of_mem (IsContinuousInstanceS T xBar S) (expectedDynamicRegret 1 1 xBar T π)
          (bddAbove_expectedDynamicRegret (by linarith) _
            (fun _ hG t ht ↦ ⟨(hG.1 t ht).1, (hG.1 t ht).2.1⟩) π)
          (batchDist Δ ε) fun σ ↦ batchDist_mem_S hΔ hTK hKS hxBar ε σ))

theorem thm_lb_cxv_switch_mem_Icc {T S : ℕ} {xBar : ℝ} (hT : 1 ≤ T) (hST : S ≤ T)
    (hxBar : 4 ≤ xBar) :
    (Real.exp (-16) / 4) * Real.sqrt ((S : ℝ) * (T : ℝ)) ≤
      ⨅ π : {π : CausalPolicy T // ∀ t hist, π.decide t hist ∈ Set.Icc 0 xBar},
        ⨆ G : {G // IsContinuousInstanceS T xBar S G},
          ∑ t : Fin T, ∫ ω, (newsvendorCost 1 1 (G.1 t.val) (π.1.decide t (historyPrefix t ω)) -
            optNewsvendorCost 1 1 xBar (G.1 t.val)) ∂(Measure.pi fun i : Fin T ↦ G.1 i.val) := by
  have _ : Nonempty {π : CausalPolicy T // ∀ t hist, π.decide t hist ∈ Set.Icc 0 xBar} :=
    ⟨⟨{ decide := fun _ _ ↦ 0, measurable_decide := fun _ ↦ measurable_const },
      fun _ _ ↦ ⟨le_rfl, by linarith⟩⟩⟩
  refine le_ciInf fun π ↦ ?_
  rw [show (fun G : {G // IsContinuousInstanceS T xBar S G} ↦
      ∑ t : Fin T, ∫ ω, (newsvendorCost 1 1 (G.1 t.val) (π.1.decide t (historyPrefix t ω)) -
        optNewsvendorCost 1 1 xBar (G.1 t.val)) ∂(Measure.pi fun i : Fin T ↦ G.1 i.val)) =
      fun G : {G // IsContinuousInstanceS T xBar S G} ↦ expectedDynamicRegret 1 1 xBar T π.1 G.1
    from funext fun G ↦ (expectedDynamicRegret_eq_of_mem_Icc π.2 G.1).symm]
  refine (thm_lb_cxv_switch hT hST hxBar).trans (ciInf_le ⟨0, by
    rintro _ ⟨π', rfl⟩
    exact zero_le_ciSup_expectedDynamicRegret (by linarith)
      (fun _ hG t ht ↦ ⟨(hG.1 t ht).1, (hG.1 t ht).2.1⟩)
      (batchDist_mem_S (T := T) (K := 1) hT (by omega) (by omega) hxBar 0
        (fun _ : Fin 1 ↦ true)) π'⟩ π.1)

/-- Randomized-policy corollary of `thm_lb_cxv_switch`. -/
theorem thm_lb_cxv_switch_rand {T S : ℕ} {xBar : ℝ} (hT : 1 ≤ T) (hST : S ≤ T) (hxBar : 4 ≤ xBar)
    {Ω : Type*} [MeasurableSpace Ω] (ρ : RandCausalPolicy Ω T) :
    (Real.exp (-16) / 4) * Real.sqrt ((S : ℝ) * (T : ℝ)) ≤
      ⨆ G : {G // IsContinuousInstanceS T xBar S G},
        expectedDynamicRegretRand 1 1 xBar T ρ G.1 := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero]
    exact zero_le_ciSup_expectedDynamicRegretRand (by linarith)
      (fun _ hG t ht ↦ ⟨(hG.1 t ht).1, (hG.1 t ht).2.1⟩)
      (batchDist_mem_S (T := T) (K := 1) hT (by omega) (by omega) hxBar 0
        (fun _ : Fin 1 ↦ true)) ρ
  · obtain ⟨K, Δ, ε, _, hΔ, hTK, hKS, hε0, hε1, hbound⟩ := lb_cxv_switch_params hS hST
    exact hbound.trans
      ((batch_minimax_avg_lower_bound_rand hΔ hTK hxBar hε0 hε1 ρ).trans
        (avg_le_ciSup_of_mem (IsContinuousInstanceS T xBar S)
          (expectedDynamicRegretRand 1 1 xBar T ρ)
          (bddAbove_expectedDynamicRegretRand (by linarith) _
            (fun _ hG t ht ↦ ⟨(hG.1 t ht).1, (hG.1 t ht).2.1⟩) ρ)
          (batchDist Δ ε) fun σ ↦ batchDist_mem_S hΔ hTK hKS hxBar ε σ))

/-- **Theorem (`\label{thm:lb_cxv}`, part 2)**: minimax dynamic regret lower bound
`(exp (-16) / 16) * V ^ (1/3) * T ^ (2/3)` over continuous-CDF demand instances on `[0, xBar]`
with total-variation budget `V` (`1 ≤ T`, `0 ≤ V ≤ T`, `4 ≤ xBar`) and `h = b = 1`. -/
theorem thm_lb_cxv_tv {T : ℕ} {V xBar : ℝ} (hT : 1 ≤ T) (hV0 : 0 ≤ V) (hVT : V ≤ (T : ℝ))
    (hxBar : 4 ≤ xBar) :
    (Real.exp (-16) / 16) * V ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) ≤
      ⨅ π : CausalPolicy T, ⨆ G : {G // IsContinuousInstanceV T xBar V G},
        expectedDynamicRegret 1 1 xBar T π G.1 := by
  rcases eq_or_lt_of_le hV0 with rfl | hV0'
  · rw [Real.zero_rpow (by norm_num), mul_zero, zero_mul]
    exact le_ciInf fun π ↦ zero_le_ciSup_expectedDynamicRegret (by linarith)
      (fun _ hG t ht ↦ ⟨(hG.1 t ht).1, (hG.1 t ht).2.1⟩)
      (batchDist_mem_V (T := T) (K := 1) hT (by omega) le_rfl (by simp) hxBar
        (fun _ : Fin 1 ↦ true)) π
  · obtain ⟨K, Δ, ε, _, hΔ, hTK, htv, hε0, hε1, hbound⟩ := lb_cxv_tv_params hT hV0' hVT
    refine le_ciInf fun π ↦ hbound.trans
      ((batch_minimax_avg_lower_bound hΔ hTK hxBar hε0 hε1 π).trans
        (avg_le_ciSup_of_mem (IsContinuousInstanceV T xBar V) (expectedDynamicRegret 1 1 xBar T π)
          (bddAbove_expectedDynamicRegret (by linarith) _
            (fun _ hG t ht ↦ ⟨(hG.1 t ht).1, (hG.1 t ht).2.1⟩) π)
          (batchDist Δ ε) fun σ ↦ batchDist_mem_V hΔ hTK hε0.le htv hxBar σ))

theorem thm_lb_cxv_tv_mem_Icc {T : ℕ} {V xBar : ℝ} (hT : 1 ≤ T) (hV0 : 0 ≤ V) (hVT : V ≤ (T : ℝ))
    (hxBar : 4 ≤ xBar) :
    (Real.exp (-16) / 16) * V ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) ≤
      ⨅ π : {π : CausalPolicy T // ∀ t hist, π.decide t hist ∈ Set.Icc 0 xBar},
        ⨆ G : {G // IsContinuousInstanceV T xBar V G},
          ∑ t : Fin T, ∫ ω, (newsvendorCost 1 1 (G.1 t.val) (π.1.decide t (historyPrefix t ω)) -
            optNewsvendorCost 1 1 xBar (G.1 t.val)) ∂(Measure.pi fun i : Fin T ↦ G.1 i.val) := by
  have _ : Nonempty {π : CausalPolicy T // ∀ t hist, π.decide t hist ∈ Set.Icc 0 xBar} :=
    ⟨⟨{ decide := fun _ _ ↦ 0, measurable_decide := fun _ ↦ measurable_const },
      fun _ _ ↦ ⟨le_rfl, by linarith⟩⟩⟩
  refine le_ciInf fun π ↦ ?_
  rw [show (fun G : {G // IsContinuousInstanceV T xBar V G} ↦
      ∑ t : Fin T, ∫ ω, (newsvendorCost 1 1 (G.1 t.val) (π.1.decide t (historyPrefix t ω)) -
        optNewsvendorCost 1 1 xBar (G.1 t.val)) ∂(Measure.pi fun i : Fin T ↦ G.1 i.val)) =
      fun G : {G // IsContinuousInstanceV T xBar V G} ↦ expectedDynamicRegret 1 1 xBar T π.1 G.1
    from funext fun G ↦ (expectedDynamicRegret_eq_of_mem_Icc π.2 G.1).symm]
  refine (thm_lb_cxv_tv hT hV0 hVT hxBar).trans (ciInf_le ⟨0, by
    rintro _ ⟨π', rfl⟩
    exact zero_le_ciSup_expectedDynamicRegret (by linarith)
      (fun _ hG t ht ↦ ⟨(hG.1 t ht).1, (hG.1 t ht).2.1⟩)
      (batchDist_mem_V (T := T) (K := 1) hT (by omega) le_rfl (by simp [hV0]) hxBar
        (fun _ : Fin 1 ↦ true)) π'⟩ π.1)

/-- Randomized-policy corollary of `thm_lb_cxv_tv`. -/
theorem thm_lb_cxv_tv_rand {T : ℕ} {V xBar : ℝ} (hT : 1 ≤ T) (hV0 : 0 ≤ V) (hVT : V ≤ (T : ℝ))
    (hxBar : 4 ≤ xBar) {Ω : Type*} [MeasurableSpace Ω] (ρ : RandCausalPolicy Ω T) :
    (Real.exp (-16) / 16) * V ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) ≤
      ⨆ G : {G // IsContinuousInstanceV T xBar V G},
        expectedDynamicRegretRand 1 1 xBar T ρ G.1 := by
  rcases eq_or_lt_of_le hV0 with rfl | hV0'
  · rw [Real.zero_rpow (by norm_num), mul_zero, zero_mul]
    exact zero_le_ciSup_expectedDynamicRegretRand (by linarith)
      (fun _ hG t ht ↦ ⟨(hG.1 t ht).1, (hG.1 t ht).2.1⟩)
      (batchDist_mem_V (T := T) (K := 1) hT (by omega) le_rfl (by simp) hxBar
        (fun _ : Fin 1 ↦ true)) ρ
  · obtain ⟨K, Δ, ε, _, hΔ, hTK, htv, hε0, hε1, hbound⟩ := lb_cxv_tv_params hT hV0' hVT
    exact hbound.trans
      ((batch_minimax_avg_lower_bound_rand hΔ hTK hxBar hε0 hε1 ρ).trans
        (avg_le_ciSup_of_mem (IsContinuousInstanceV T xBar V)
          (expectedDynamicRegretRand 1 1 xBar T ρ)
          (bddAbove_expectedDynamicRegretRand (by linarith) _
            (fun _ hG t ht ↦ ⟨(hG.1 t ht).1, (hG.1 t ht).2.1⟩) ρ)
          (batchDist Δ ε) fun σ ↦ batchDist_mem_V hΔ hTK hε0.le htv hxBar σ))

end MainTheorems

end Papers.arxiv_2509_18709
