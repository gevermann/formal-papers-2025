module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananya Omanwar, Fady Alajaji, Tamás Linder,
   "Bounds on the Excess Minimum Risk via Generalized Information Divergence Measures",
   arXiv:2505.24117 (v1), https://arxiv.org/abs/2505.24117v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24117.ExamplesDiscrete

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Monotone
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Examples 2 and 3 (Gaussian Additive Noise Channels with State-Dependent Sub-Gaussian Loss)

Complete formalization of Examples 2 and 3 from Section 4 of *"Bounds on the Excess Minimum Risk
via Generalized Information Divergence Measures"* (`arXiv:2505.24117v1`) by Ananya Omanwar, Fady
Alajaji, and Tamás Linder: Gaussian additive noise channels (`paper.tex:904–933`) and reverse
Gaussian additive noise channels (`paper.tex:935–953`) under the truncated absolute-error loss
$l(y, y') = \min\{|y - y'|, |y - c|\}$ ($c > 0$) with state-dependent sub-Gaussian parameter
$\sigma^2(y) = (|y| + c)^2 / 4$. All declarations in this module are proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2505_24117.truncatedAbsLoss`,
  `Papers.arxiv_2505_24117.truncatedAbsSigmaSq`,
  `Papers.arxiv_2505_24117.isCenteredSubgaussian_truncatedAbsLoss`,
  `Papers.arxiv_2505_24117.integral_truncatedAbsSigmaSq_gaussianReal`,
  `Papers.arxiv_2505_24117.exists_isOptimalEstimator_truncatedAbsLoss` — truncated
  absolute-error loss, state-dependent Hoeffding parameter, Gaussian moment evaluation, and
  measurable optimal estimator existence.
* `Papers.arxiv_2505_24117.gaussianNoiseTripleMeasure`,
  `Papers.arxiv_2505_24117.example2_gaussian_additive_channel`,
  `Papers.arxiv_2505_24117.example2_concrete_witness` — Example 2 (`paper.tex:904–933`).
* `Papers.arxiv_2505_24117.example3_reverse_gaussian_channel`,
  `Papers.arxiv_2505_24117.example3_concrete_witness` — Example 3 (`paper.tex:935–953`).

## Source correspondence

Corresponds to `paper.tex` Section 4 (`paper.tex:904–953`,
`1027–1038`).
-/

public section

namespace Papers.arxiv_2505_24117

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal Real BigOperators Topology

/-! ### 1. Truncated Absolute-Error Loss, State-Dependent Sub-Gaussianity, and Optimal Estimator -/

section TruncatedAbsLoss

/-- Truncated absolute-error loss $l(y, y') = \min\{|y - y'|, |y - c|\}$ (`paper.tex:909`). -/
def truncatedAbsLoss (c y y' : ℝ) : ℝ := min |y - y'| |y - c|

/-- Definitional unfolding of `truncatedAbsLoss`. -/
@[simp, grind =]
theorem truncatedAbsLoss_def (c y y' : ℝ) :
    truncatedAbsLoss c y y' = min |y - y'| |y - c| := (rfl)

/-- Non-negativity of `truncatedAbsLoss`. -/
theorem truncatedAbsLoss_nonneg (c y y' : ℝ) : 0 ≤ truncatedAbsLoss c y y' :=
  le_min (abs_nonneg _) (abs_nonneg _)

/-- Pointwise upper bound $l(y, y') \le |y - c| \le |y| + c$ for $c > 0$ (`paper.tex:910–914`). -/
theorem truncatedAbsLoss_le_add_abs (c y y' : ℝ) (hc : 0 < c) :
    truncatedAbsLoss c y y' ≤ |y| + c :=
  (min_le_right _ _).trans ((abs_sub _ _).trans_eq (by rw [abs_of_pos hc]))

/-- Joint measurability of `truncatedAbsLoss c`. -/
theorem measurable_truncatedAbsLoss (c : ℝ) : Measurable (Function.uncurry (truncatedAbsLoss c)) :=
  ((continuous_abs.comp (continuous_fst.sub continuous_snd)).min
    (continuous_abs.comp (continuous_fst.sub continuous_const))).measurable

/-- State-dependent sub-Gaussian parameter $\sigma^2(y) = (|y| + c)^2 / 4$ (`paper.tex:918`). -/
noncomputable def truncatedAbsSigmaSq (c : ℝ) (hc : 0 < c) (y : ℝ) : ℝ≥0 :=
  ⟨(|y| + c) ^ 2 / 4, by positivity⟩

/-- Real coercion of `truncatedAbsSigmaSq`. -/
@[simp, grind =]
theorem coe_truncatedAbsSigmaSq (c : ℝ) (hc : 0 < c) (y : ℝ) :
    ((truncatedAbsSigmaSq c hc y : ℝ≥0) : ℝ) = (|y| + c) ^ 2 / 4 := (rfl)

/-- Measurability of `truncatedAbsSigmaSq c hc`. -/
theorem measurable_truncatedAbsSigmaSq (c : ℝ) (hc : 0 < c) :
    Measurable (truncatedAbsSigmaSq c hc) := by
  have hcont : Continuous (fun y : ℝ ↦ (|y| + c) ^ 2 / 4) :=
    ((continuous_abs.add continuous_const).pow 2).div_const 4
  exact hcont.measurable.subtype_mk

/-- By Hoeffding's lemma (`isCenteredSubgaussian_of_mem_Icc`), $x \mapsto l(y, f(x))$ is centered
$\sigma^2(y)$-sub-Gaussian under any probability measure $\nu$ on $\mathbb{R}$
(`paper.tex:916–919`). -/
theorem isCenteredSubgaussian_truncatedAbsLoss (c : ℝ) (hc : 0 < c) (y : ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    IsCenteredSubgaussian (fun x ↦ truncatedAbsLoss c y (f x)) (truncatedAbsSigmaSq c hc y) ν := by
  have h_eq : truncatedAbsSigmaSq c hc y = ⟨(|y| + c) ^ 2 / 4, by positivity⟩ := rfl
  rw [h_eq]
  exact isCenteredSubgaussian_of_mem_Icc (by positivity)
    ((measurable_truncatedAbsLoss c).comp (measurable_const.prodMk hf)).aemeasurable
    (Filter.Eventually.of_forall fun x ↦
      ⟨truncatedAbsLoss_nonneg c y (f x), truncatedAbsLoss_le_add_abs c y (f x) hc⟩)

private lemma integrable_truncatedAbsSigmaSq_gaussianReal (vY : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ ((truncatedAbsSigmaSq c hc y : ℝ≥0) : ℝ)) (gaussianReal 0 vY) := by
  have h_eq : (fun y : ℝ ↦ ((truncatedAbsSigmaSq c hc y : ℝ≥0) : ℝ)) =
      fun y : ℝ ↦ (1 / 4 : ℝ) * y ^ 2 + ((1 / 4 : ℝ) * c ^ 2 + (c / 2) * |y|) := by
    ext y; simp only [coe_truncatedAbsSigmaSq]; have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith [sq_nonneg (|y| + c)]
  rw [h_eq]
  have h_sq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 vY) := by
    simpa using (ProbabilityTheory.memLp_id_gaussianReal 2 (μ := 0) (v := vY)).integrable_sq
  have h_abs : Integrable (fun y : ℝ ↦ |y|) (gaussianReal 0 vY) :=
    TauCeti.Probability.integrable_abs_gaussianReal 0 vY
  exact (h_sq.const_mul _).add ((integrable_const _).add (h_abs.const_mul _))

/-- Exact expectation $\mathbb{E}[\sigma^2(Y)] = (v_Y + c^2 + 2 c \sqrt{2 v_Y / \pi}) / 4$ when
$Y \sim \mathcal{N}(0, v_Y)$ (`paper.tex:923–928, 944–947`). -/
theorem integral_truncatedAbsSigmaSq_gaussianReal (vY : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    ∫ y, ((truncatedAbsSigmaSq c hc y : ℝ≥0) : ℝ) ∂(gaussianReal 0 vY) =
      ((vY : ℝ) + c ^ 2 + 2 * c * √(2 * (vY : ℝ) / π)) / 4 := by
  have h_eq : (fun y : ℝ ↦ ((truncatedAbsSigmaSq c hc y : ℝ≥0) : ℝ)) =
      fun y : ℝ ↦ (1 / 4 : ℝ) * y ^ 2 + ((1 / 4 : ℝ) * c ^ 2 + (c / 2) * |y|) := by
    ext y; simp only [coe_truncatedAbsSigmaSq]; have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith [sq_nonneg (|y| + c)]
  have h_sq_int : Integrable (fun y : ℝ ↦ (1 / 4 : ℝ) * y ^ 2) (gaussianReal 0 vY) := by
    simpa using
      ((ProbabilityTheory.memLp_id_gaussianReal 2 (μ := 0) (v := vY)).integrable_sq).const_mul
        (1 / 4 : ℝ)
  have h_abs_int : Integrable (fun y : ℝ ↦ (c / 2) * |y|) (gaussianReal 0 vY) :=
    (TauCeti.Probability.integrable_abs_gaussianReal 0 vY).const_mul (c / 2)
  have h_tail : Integrable (fun y : ℝ ↦ (1 / 4 : ℝ) * c ^ 2 + (c / 2) * |y|)
      (gaussianReal 0 vY) := (integrable_const _).add h_abs_int
  rw [h_eq, integral_add h_sq_int h_tail, integral_add (integrable_const _) h_abs_int,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
    TauCeti.Probability.integral_sq_gaussianReal 0 vY,
    TauCeti.Probability.integral_abs_gaussianReal vY]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, zero_pow two_ne_zero,
    add_zero]
  ring

private lemma truncatedAbsLoss_lipschitz (c y a₁ a₂ : ℝ) :
    |truncatedAbsLoss c y a₁ - truncatedAbsLoss c y a₂| ≤ |a₁ - a₂| := by
  simp only [truncatedAbsLoss_def]
  refine (abs_min_sub_min_le_max |y - a₁| |y - c| |y - a₂| |y - c|).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm]

private lemma integrable_truncatedAbsLoss_of_integrable_id {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : Integrable id ν) (c : ℝ) (hc : 0 < c) (a : ℝ) :
    Integrable (fun y : ℝ ↦ truncatedAbsLoss c y a) ν := by
  refine Integrable.mono' (hν.norm.add (integrable_const c))
    ((measurable_truncatedAbsLoss c).comp (measurable_id.prodMk measurable_const)
      ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (truncatedAbsLoss_nonneg c y a)]
  exact truncatedAbsLoss_le_add_abs c y a hc

private lemma integral_truncatedAbsLoss_eq_toReal_lintegral {ν : Measure ℝ}
    (c : ℝ) (a : ℝ) :
    ∫ y, truncatedAbsLoss c y a ∂ν =
      (∫⁻ y, ENNReal.ofReal (truncatedAbsLoss c y a) ∂ν).toReal := by
  have hmeas : Measurable (fun y : ℝ ↦ truncatedAbsLoss c y a) :=
    (measurable_truncatedAbsLoss c).comp (measurable_id.prodMk measurable_const)
  by_cases hint : Integrable (fun y : ℝ ↦ truncatedAbsLoss c y a) ν
  · rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun y ↦ truncatedAbsLoss_nonneg c y a),
      ENNReal.toReal_ofReal (integral_nonneg fun y ↦ truncatedAbsLoss_nonneg c y a)]
  · rw [integral_undef hint]
    have hnotfin : ¬ HasFiniteIntegral (fun y : ℝ ↦ truncatedAbsLoss c y a) ν :=
      fun hfin ↦ hint ⟨hmeas.aestronglyMeasurable, hfin⟩
    rw [hasFiniteIntegral_def, not_lt, top_le_iff] at hnotfin
    have heq : (fun y : ℝ ↦ ‖truncatedAbsLoss c y a‖ₑ) =
        fun y ↦ ENNReal.ofReal (truncatedAbsLoss c y a) := by
      ext y; exact Real.eNorm_of_nonneg (truncatedAbsLoss_nonneg c y a)
    rw [← heq, hnotfin, ENNReal.toReal_top]

/-- Existence of a measurable optimal estimator $f^* : \mathbb{R} \to \mathbb{R}$ attaining the
minimum expected risk $L_l^*(Y \mid X)$ for `truncatedAbsLoss c` whenever $Y$ is integrable
(`paper.tex:910–916`). -/
theorem exists_isOptimalEstimator_truncatedAbsLoss {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y X : Ω → ℝ}
    (hY : Measurable Y) (hX : Measurable X) (hY_int : Integrable Y μ) {c : ℝ} (hc : 0 < c) :
    ∃ f : ℝ → ℝ, IsOptimalEstimator (truncatedAbsLoss c) Y X μ f := by
  let κ : Kernel ℝ ℝ := condDistrib Y X μ
  have h_disint : (μ.map X) ⊗ₘ κ = μ.map (fun ω ↦ (X ω, Y ω)) :=
    compProd_map_condDistrib hX.aemeasurable hY.aemeasurable
  let φ_abs : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ y, ENNReal.ofReal |y| ∂(κ x)
  have h_abs_meas : Measurable (fun xy : ℝ × ℝ ↦ ENNReal.ofReal |xy.2|) :=
    (continuous_abs.measurable.comp measurable_snd).ennreal_ofReal
  have hφ_abs_meas : Measurable φ_abs := h_abs_meas.lintegral_kernel_prod_right' (κ := κ)
  have h_lint_lt : ∫⁻ x, φ_abs x ∂(μ.map X) < ⊤ := by
    rw [← Measure.lintegral_compProd h_abs_meas, h_disint, lintegral_map h_abs_meas (hX.prodMk hY)]
    have heq : (fun ω ↦ ENNReal.ofReal |Y ω|) = fun ω ↦ ‖Y ω‖ₑ := by
      ext ω; exact (Real.eNorm_eq_ofReal_abs (Y ω)).symm
    simp_rw [heq]
    exact hY_int.2
  let N₀ : Set ℝ := {x : ℝ | φ_abs x < ⊤}
  have hN₀_meas : MeasurableSet N₀ := measurableSet_lt hφ_abs_meas measurable_const
  have hN₀_ae : ∀ᵐ x ∂(μ.map X), x ∈ N₀ := ae_lt_top hφ_abs_meas h_lint_lt.ne
  have hN₀_int : ∀ x ∈ N₀, Integrable id (κ x) := fun x hx ↦ by
    refine ⟨aestronglyMeasurable_id, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (fun y : ℝ ↦ ‖id y‖ₑ) = fun y ↦ ENNReal.ofReal |y| := by
      ext y; exact Real.eNorm_eq_ofReal_abs y
    simp_rw [heq]
    exact hx
  let G : ℝ → ℝ → ℝ := fun x a ↦ ∫ y, truncatedAbsLoss c y a ∂(κ x)
  have hG_meas : ∀ a : ℝ, Measurable (fun x ↦ G x a) := fun a ↦ by
    have h_eq : (fun x ↦ G x a) =
        fun x ↦ (∫⁻ y, ENNReal.ofReal (truncatedAbsLoss c y a) ∂(κ x)).toReal := by
      ext x; exact integral_truncatedAbsLoss_eq_toReal_lintegral c a
    rw [h_eq]
    exact ((measurable_truncatedAbsLoss c).comp
      (measurable_snd.prodMk measurable_const)).ennreal_ofReal.lintegral_kernel_prod_right'
      (κ := κ) |>.ennreal_toReal
  have hG_lip : ∀ x ∈ N₀, ∀ a₁ a₂ : ℝ, |G x a₁ - G x a₂| ≤ |a₁ - a₂| := fun x hx a₁ a₂ ↦ by
    have hint₁ := integrable_truncatedAbsLoss_of_integrable_id (hN₀_int x hx) c hc a₁
    have hint₂ := integrable_truncatedAbsLoss_of_integrable_id (hN₀_int x hx) c hc a₂
    calc |G x a₁ - G x a₂|
        = |∫ y, (truncatedAbsLoss c y a₁ - truncatedAbsLoss c y a₂) ∂(κ x)| := by
          rw [← integral_sub hint₁ hint₂]
      _ ≤ ∫ y, |truncatedAbsLoss c y a₁ - truncatedAbsLoss c y a₂| ∂(κ x) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _y, |a₁ - a₂| ∂(κ x) :=
          integral_mono (hint₁.sub hint₂).abs (integrable_const _)
            fun y ↦ truncatedAbsLoss_lipschitz c y a₁ a₂
      _ = |a₁ - a₂| := by simp
  have hG_cont : ∀ x ∈ N₀, Continuous (G x) := fun x hx ↦
    Metric.continuous_iff.mpr fun a₀ ε hε ↦ ⟨ε, hε, fun a ha ↦ by
      rw [Real.dist_eq] at ha ⊢
      exact (hG_lip x hx a a₀).trans_lt ha⟩
  have hG_nonneg : ∀ x a, 0 ≤ G x a := fun x a ↦
    integral_nonneg fun y ↦ truncatedAbsLoss_nonneg c y a
  let m : ℝ → ℝ := fun x ↦ ⨅ q : ℚ, G x q
  have hm_meas : Measurable m := Measurable.iInf fun q ↦ hG_meas q
  have hm_le : ∀ x ∈ N₀, ∀ a : ℝ, m x ≤ G x a := fun x hx a ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_self a hε)
    have hq_dist : |(q : ℝ) - a| < ε := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have hm_bdd : BddBelow (Set.range fun r : ℚ ↦ G x r) :=
      ⟨0, by rintro _ ⟨r, rfl⟩; exact hG_nonneg x r⟩
    calc m x ≤ G x q := ciInf_le hm_bdd q
      _ ≤ G x a + |G x q - G x a| := by linarith [le_abs_self (G x q - G x a)]
      _ ≤ G x a + |(q : ℝ) - a| := by linarith [hG_lip x hx q a]
      _ ≤ G x a + ε := by linarith
  have hG_lim_top : ∀ x ∈ N₀, Tendsto (G x) atTop (nhds (G x c)) := fun x hx ↦ by
    refine tendsto_integral_filter_of_dominated_convergence (fun y : ℝ ↦ |y| + c)
      (Eventually.of_forall fun a ↦
        ((measurable_truncatedAbsLoss c).comp (measurable_id.prodMk measurable_const)
          ).aestronglyMeasurable)
      (Eventually.of_forall fun a ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (truncatedAbsLoss_nonneg c y a)]
        exact truncatedAbsLoss_le_add_abs c y a hc)
      ((hN₀_int x hx).norm.add (integrable_const c))
      (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (y + |y - c|)] with a ha
    have hle : |y - c| ≤ |y - a| := by
      have : y - a ≤ -|y - c| := by linarith
      exact (le_neg.mp this).trans (neg_le_abs _)
    simp [truncatedAbsLoss_def, min_eq_right hle]
  have hG_lim_bot : ∀ x ∈ N₀, Tendsto (G x) atBot (nhds (G x c)) := fun x hx ↦ by
    refine tendsto_integral_filter_of_dominated_convergence (fun y : ℝ ↦ |y| + c)
      (Eventually.of_forall fun a ↦
        ((measurable_truncatedAbsLoss c).comp (measurable_id.prodMk measurable_const)
          ).aestronglyMeasurable)
      (Eventually.of_forall fun a ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (truncatedAbsLoss_nonneg c y a)]
        exact truncatedAbsLoss_le_add_abs c y a hc)
      ((hN₀_int x hx).norm.add (integrable_const c))
      (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_le_atBot (y - |y - c|)] with a ha
    have hle : |y - c| ≤ |y - a| := by
      have : |y - c| ≤ y - a := by linarith
      exact this.trans (le_abs_self _)
    simp [truncatedAbsLoss_def, min_eq_right hle]
  let B : Set ℝ := N₀ ∩ {x : ℝ | m x < G x c}
  have hB_meas : MeasurableSet B := hN₀_meas.inter (measurableSet_lt hm_meas (hG_meas c))
  have hB_trap : ∀ x ∈ B, ∃ R : ℝ, 0 < R ∧
      ∀ a : ℝ, R < |a| → (G x c + m x) / 2 < G x a := fun x ⟨hx, hlt_mem⟩ ↦ by
    have hlt : m x < G x c := hlt_mem
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp ((hG_lim_top x hx).eventually (Ioi_mem_nhds
      (show G x c - (G x c - m x) / 2 < G x c by linarith)))
    obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp ((hG_lim_bot x hx).eventually (Ioi_mem_nhds
      (show G x c - (G x c - m x) / 2 < G x c by linarith)))
    refine ⟨max (max |R₁| |R₂|) 1, by positivity, fun a ha ↦ ?_⟩
    have ha1 : |R₁| < |a| := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) ha
    have ha2 : |R₂| < |a| := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) ha
    rcases le_or_gt 0 a with ha0 | ha0
    · rw [abs_of_nonneg ha0] at ha1
      have := hR₁ a ((le_abs_self R₁).trans ha1.le)
      linarith
    · rw [abs_of_neg ha0] at ha2
      have := hR₂ a (by linarith [neg_le_abs R₂])
      linarith
  have hS_props : ∀ x ∈ B, {a : ℝ | G x a = m x}.Nonempty ∧ BddBelow {a : ℝ | G x a = m x} ∧
      sInf {a : ℝ | G x a = m x} ∈ {a : ℝ | G x a = m x} := fun x hxB ↦ by
    have hlt_c : m x < G x c := hxB.2
    obtain ⟨R, hR₀, hR⟩ := hB_trap x hxB
    have hK_ne : (Set.Icc (-R) R).Nonempty := Set.nonempty_Icc.mpr (by linarith)
    obtain ⟨a₀, ha₀_mem, ha₀_min⟩ :=
      (isCompact_Icc (a := -R) (b := R)).exists_isMinOn hK_ne (hG_cont x hxB.1).continuousOn
    have ha₀_le_m : G x a₀ ≤ m x := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let ε' := min ε ((G x c - m x) / 2)
      have hε' : 0 < ε' := lt_min hε (by linarith)
      have hex_r : ∃ r : ℚ, G x r < m x + ε' := by
        by_contra! hall
        have : m x + ε' ≤ m x := le_ciInf hall
        linarith
      obtain ⟨r, hr⟩ := hex_r
      have hr_in : (r : ℝ) ∈ Set.Icc (-R) R := by
        by_contra hnot
        have habs : R < |(r : ℝ)| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h1 | h2
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
          · exact lt_of_lt_of_le h2 (le_abs_self _)
        have := hR r habs
        linarith [min_le_right ε ((G x c - m x) / 2)]
      have hmin_r : G x a₀ ≤ G x r := ha₀_min hr_in
      linarith [min_le_left ε ((G x c - m x) / 2)]
    have ha₀_eq : G x a₀ = m x := le_antisymm ha₀_le_m (hm_le x hxB.1 a₀)
    have hS_ne : {a : ℝ | G x a = m x}.Nonempty := ⟨a₀, ha₀_eq⟩
    have hS_bdd : BddBelow {a : ℝ | G x a = m x} := by
      refine ⟨-R, fun a ha ↦ ?_⟩
      have ha_eq : G x a = m x := ha
      by_contra hlt
      have := hR a (lt_of_lt_of_le (by linarith) (neg_le_abs a))
      linarith
    have hS_closed : IsClosed {a : ℝ | G x a = m x} :=
      isClosed_singleton.preimage (hG_cont x hxB.1)
    exact ⟨hS_ne, hS_bdd, hS_closed.csInf_mem hS_ne hS_bdd⟩
  let f : ℝ → ℝ := fun x ↦ if x ∈ B then sInf {a : ℝ | G x a = m x} else c
  have hf_meas : Measurable f := by
    refine measurable_of_Iic fun t ↦ ?_
    have h_split : f ⁻¹' Set.Iic t =
        (B ∩ {x : ℝ | sInf {a : ℝ | G x a = m x} ≤ t}) ∪ (Bᶜ ∩ {x : ℝ | c ≤ t}) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, f, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred, Set.mem_compl_iff]
      by_cases hx : x ∈ B <;> simp [hx]
    rw [h_split]
    refine MeasurableSet.union ?_
      (hB_meas.compl.inter (measurableSet_le measurable_const measurable_const))
    let Q : ℕ → ℕ → Type := fun k n ↦
      {q : ℚ // (q : ℝ) ∈ Set.Icc (min (-(n : ℝ)) (t - 1)) (t + 1 / ((k : ℝ) + 1))}
    have hQ_ne : ∀ k n, Nonempty (Q k n) := fun k n ↦ by
      have hlt : t - 1 < t + 1 / ((k : ℝ) + 1) := by
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
      exact ⟨⟨q, (min_le_right _ _).trans hq₁.le, hq₂.le⟩⟩
    have h_char : B ∩ {x : ℝ | sInf {a : ℝ | G x a = m x} ≤ t} =
        B ∩ ⋂ k : ℕ, ⋃ n : ℕ, {x : ℝ | (⨅ q : Q k n, (G x q - m x)) = 0} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred, Set.mem_iInter, Set.mem_iUnion]
      refine and_congr_right fun hxB ↦ ⟨fun hinf k ↦ ?_, fun hall ↦ ?_⟩
      · have hlt_c : m x < G x c := hxB.2
        obtain ⟨R, hR₀, hR⟩ := hB_trap x hxB
        obtain ⟨n, hn⟩ := exists_nat_gt R
        refine ⟨n, ?_⟩
        let a₀ := sInf {a : ℝ | G x a = m x}
        have ha₀_mem : G x a₀ = m x := (hS_props x hxB).2.2
        have ha₀_ge : -(n : ℝ) ≤ a₀ := by
          have hge_R : -R ≤ a₀ := by
            by_contra hlt
            have := hR a₀ (lt_of_lt_of_le (by linarith) (neg_le_abs a₀))
            linarith
          linarith
        have ha₀_in : a₀ ∈ Set.Icc (min (-(n : ℝ)) (t - 1)) (t + 1 / ((k : ℝ) + 1)) := by
          refine ⟨(min_le_left _ _).trans ha₀_ge, ?_⟩
          have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        have h_bdd : BddBelow (Set.range fun q : Q k n ↦ G x q - m x) :=
          ⟨0, by rintro _ ⟨q, rfl⟩; linarith [hm_le x hxB.1 q]⟩
        refine le_antisymm ?_ (le_ciInf fun q ↦ by linarith [hm_le x hxB.1 q])
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        let u := min (-(n : ℝ)) (t - 1)
        let v := t + 1 / ((k : ℝ) + 1)
        have huv : u < v := by
          have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hex_q : ∃ q : Q k n, |(q : ℝ) - a₀| < ε := by
          by_cases hau : u < a₀
          · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (max_lt hau (sub_lt_self a₀ hε))
            refine ⟨⟨q, (lt_of_le_of_lt (le_max_left _ _) hq₁).le, hq₂.le.trans ha₀_in.2⟩,
              abs_sub_lt_iff.mpr ⟨by linarith, by linarith [lt_of_le_of_lt (le_max_right _ _) hq₁]⟩⟩
          · have hau_eq : a₀ = u := le_antisymm (not_lt.mp hau) ha₀_in.1
            obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (lt_min huv (lt_add_of_pos_right u hε))
            have hq_v : (q : ℝ) < v := lt_of_lt_of_le hq₂ (min_le_left v (u + ε))
            have hq_e : (q : ℝ) < u + ε := lt_of_lt_of_le hq₂ (min_le_right v (u + ε))
            refine ⟨⟨q, hq₁.le, hq_v.le⟩, ?_⟩
            dsimp only
            exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
        obtain ⟨q, hq_dist⟩ := hex_q
        calc (⨅ r : Q k n, (G x r - m x))
            ≤ G x q - m x := ciInf_le h_bdd q
          _ = G x q - G x a₀ := by rw [ha₀_mem]
          _ ≤ |G x q - G x a₀| := le_abs_self _
          _ ≤ |(q : ℝ) - a₀| := hG_lip x hxB.1 q a₀
          _ ≤ ε := hq_dist.le
      · have hlt_c : m x < G x c := hxB.2
        by_contra! hlt
        obtain ⟨R, hR₀, hR⟩ := hB_trap x hxB
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / (sInf {a : ℝ | G x a = m x} - t))
        have hk_lt : t + 1 / ((k : ℝ) + 1) < sInf {a : ℝ | G x a = m x} := by
          have hpos1 : 0 < sInf {a : ℝ | G x a = m x} - t := sub_pos.mpr hlt
          have hpos2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have h1 : 1 / (sInf {a : ℝ | G x a = m x} - t) < (k : ℝ) + 1 := by linarith
          rw [div_lt_iff₀ hpos1] at h1
          have h2 : 1 / ((k : ℝ) + 1) < sInf {a : ℝ | G x a = m x} - t := by
            rw [div_lt_iff₀ hpos2]; linarith
          linarith
        obtain ⟨n, hn⟩ := hall k
        by_cases hKR : t + 1 / ((k : ℝ) + 1) < -R
        · let ε := (G x c - m x) / 2
          have hε : 0 < ε := by positivity
          have hex_q : ∃ q : Q k n, G x q - m x < ε := by
            by_contra! hge
            have : ε ≤ ⨅ q : Q k n, (G x q - m x) := le_ciInf hge
            linarith
          obtain ⟨q, hq⟩ := hex_q
          dsimp only [ε] at hq
          have hq_ge : -R ≤ q := by
            by_contra hlt_R
            have := hR q (lt_of_lt_of_le (by linarith) (neg_le_abs _))
            linarith
          linarith [q.2.2]
        · push Not at hKR
          let K : Set ℝ := Set.Icc (-R) (t + 1 / ((k : ℝ) + 1))
          obtain ⟨b₀, hb₀_mem, hb₀_min⟩ :=
            (isCompact_Icc (a := -R) (b := t + 1 / ((k : ℝ) + 1))).exists_isMinOn
              (Set.nonempty_Icc.mpr hKR) (hG_cont x hxB.1).continuousOn
          have hb₀_gt : m x < G x b₀ := by
            refine lt_of_le_of_ne (hm_le x hxB.1 b₀) fun heq ↦ ?_
            have hb₀_in_S : b₀ ∈ {a : ℝ | G x a = m x} := heq.symm
            have : sInf {a : ℝ | G x a = m x} ≤ b₀ := csInf_le (hS_props x hxB).2.1 hb₀_in_S
            linarith [hb₀_mem.2]
          let ε := min ((G x c - m x) / 2) ((G x b₀ - m x) / 2)
          have hε : 0 < ε := lt_min (by positivity) (by positivity)
          have hex_q : ∃ q : Q k n, G x q - m x < ε := by
            by_contra! hge
            have : ε ≤ ⨅ q : Q k n, (G x q - m x) := le_ciInf hge
            linarith
          obtain ⟨q, hq⟩ := hex_q
          dsimp only [ε] at hq
          have hq_ge : -R ≤ q := by
            by_contra hlt_R
            have := hR q (lt_of_lt_of_le (by linarith) (neg_le_abs _))
            linarith [min_le_left ((G x c - m x) / 2) ((G x b₀ - m x) / 2)]
          have hmin_q : G x b₀ ≤ G x q := hb₀_min ⟨hq_ge, q.2.2⟩
          linarith [min_le_right ((G x c - m x) / 2) ((G x b₀ - m x) / 2)]
    rw [h_char]
    refine hB_meas.inter (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun n ↦ ?_)
    have h_diff_meas : Measurable (fun x : ℝ ↦ ⨅ q : Q k n, (G x q - m x)) :=
      Measurable.iInf fun q ↦ (hG_meas q).sub hm_meas
    exact (measurableSet_singleton 0).preimage h_diff_meas
  have hf_opt_pt : ∀ x ∈ N₀, ∀ g : ℝ → ℝ, G x (f x) ≤ G x (g x) := fun x hx g ↦ by
    have hfx_eq : G x (f x) = m x := by
      dsimp only [f]
      split_ifs with hxB
      · exact (hS_props x hxB).2.2
      · have hnotlt : ¬ (m x < G x c) := fun hlt ↦ hxB ⟨hx, hlt⟩
        exact le_antisymm (not_lt.mp hnotlt) (hm_le x hx c)
    rw [hfx_eq]
    exact hm_le x hx (g x)
  have h_risk_eq : ∀ g : ℝ → ℝ, Measurable g →
      expectedRisk (truncatedAbsLoss c) Y X g μ =
        ∫⁻ x, ENNReal.ofReal (G x (g x)) ∂(μ.map X) := fun g hg ↦ by
    have h_meas_xy :
        Measurable (fun xy : ℝ × ℝ ↦ ENNReal.ofReal (truncatedAbsLoss c xy.2 (g xy.1))) :=
      ((measurable_truncatedAbsLoss c).comp
        (measurable_snd.prodMk (hg.comp measurable_fst))).ennreal_ofReal
    rw [expectedRisk_def,
      ← lintegral_map h_meas_xy (hX.prodMk hY), ← h_disint, Measure.lintegral_compProd h_meas_xy]
    refine lintegral_congr_ae ?_
    filter_upwards [hN₀_ae] with x hx
    have hint_g := integrable_truncatedAbsLoss_of_integrable_id (hN₀_int x hx) c hc (g x)
    dsimp only [G]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g
      (Filter.Eventually.of_forall fun y ↦ truncatedAbsLoss_nonneg c y (g x))]
  refine ⟨f, isOptimalEstimator_iff.mpr ⟨hf_meas, le_antisymm ?_
    (minExpectedRisk_le_of_measurable hf_meas)⟩⟩
  rw [minExpectedRisk_def]
  refine le_iInf₂ fun g hg ↦ ?_
  rw [h_risk_eq f hf_meas, h_risk_eq g hg]
  refine lintegral_mono_ae ?_
  filter_upwards [hN₀_ae] with x hx
  exact ENNReal.ofReal_le_ofReal (hf_opt_pt x hx g)

end TruncatedAbsLoss

/-! ### 2. Gaussian Additive Noise Channels (Examples 2 and 3) -/

section GaussianExamples

/-- Product Gaussian probability measure on `Fin 3 → ℝ` for three independent centered normal
variables with variances $(v_0, v_1, v_2)$. -/
noncomputable def gaussianNoiseTripleMeasure (v₀ v₁ v₂ : ℝ≥0) : Measure (Fin 3 → ℝ) :=
  Measure.pi ![gaussianReal 0 v₀, gaussianReal 0 v₁, gaussianReal 0 v₂]

instance instIsProbabilityMeasureGaussianNoiseTriple (v₀ v₁ v₂ : ℝ≥0) :
    IsProbabilityMeasure (gaussianNoiseTripleMeasure v₀ v₁ v₂) := by
  let ν : Fin 3 → Measure ℝ := ![gaussianReal 0 v₀, gaussianReal 0 v₁, gaussianReal 0 v₂]
  have hν : ∀ i : Fin 3, IsProbabilityMeasure (ν i) := fun i ↦ by
    fin_cases i <;> dsimp [ν] <;> infer_instance
  exact @Measure.pi.instIsProbabilityMeasure (Fin 3) (fun _ ↦ ℝ) inferInstance inferInstance ν hν

private lemma gaussianNoiseTripleMeasure_map_coord (v₀ v₁ v₂ : ℝ≥0) (i : Fin 3) :
    (gaussianNoiseTripleMeasure v₀ v₁ v₂).map (fun ω : Fin 3 → ℝ ↦ ω i) =
      ![gaussianReal 0 v₀, gaussianReal 0 v₁, gaussianReal 0 v₂] i := by
  let ν : Fin 3 → Measure ℝ := ![gaussianReal 0 v₀, gaussianReal 0 v₁, gaussianReal 0 v₂]
  have hν : ∀ j : Fin 3, IsProbabilityMeasure (ν j) := fun j ↦ by
    fin_cases j <;> dsimp [ν] <;> infer_instance
  exact (MeasureTheory.measurePreserving_eval (μ := ν) i).map_eq

private lemma integrable_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} {v : ℝ≥0}
    (hY : Measurable Y) (hY_law : HasLaw Y (gaussianReal 0 v) μ) : Integrable Y μ := by
  have h_id : Integrable id (gaussianReal 0 v) :=
    (ProbabilityTheory.memLp_id_gaussianReal 1 (μ := 0) (v := v)).integrable le_rfl
  have h_map : Integrable id (μ.map Y) := hY_law.map_eq.symm ▸ h_id
  exact h_map.comp_aemeasurable hY.aemeasurable

private lemma integrable_and_integral_truncatedAbsSigmaSq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} {v : ℝ≥0}
    (hY : Measurable Y) (hY_law : HasLaw Y (gaussianReal 0 v) μ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun ω ↦ ((truncatedAbsSigmaSq c hc (Y ω) : ℝ≥0) : ℝ)) μ ∧
      ∫ ω, ((truncatedAbsSigmaSq c hc (Y ω) : ℝ≥0) : ℝ) ∂μ =
        ((v : ℝ) + c ^ 2 + 2 * c * √(2 * (v : ℝ) / π)) / 4 := by
  have h_gauss := integrable_truncatedAbsSigmaSq_gaussianReal v hc
  have h_map : Integrable (fun y : ℝ ↦ ((truncatedAbsSigmaSq c hc y : ℝ≥0) : ℝ)) (μ.map Y) :=
    hY_law.map_eq.symm ▸ h_gauss
  refine ⟨h_map.comp_aemeasurable hY.aemeasurable, ?_⟩
  rw [← integral_map hY.aemeasurable h_map.aestronglyMeasurable, hY_law.map_eq,
    integral_truncatedAbsSigmaSq_gaussianReal v hc]

private lemma minExpectedRisk_truncatedAbsLoss_ne_top {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (W : Ω → 𝒳)
    (hY : Measurable Y) (hY_int : Integrable Y μ) {c : ℝ} (hc : 0 < c) :
    minExpectedRisk (truncatedAbsLoss c) Y W μ ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt
    (minExpectedRisk_le_of_measurable (f := fun _ ↦ c) measurable_const) ?_)
  have hint_c : Integrable (fun ω ↦ truncatedAbsLoss c (Y ω) c) μ := by
    refine Integrable.mono' (hY_int.norm.add (integrable_const c))
      ((measurable_truncatedAbsLoss c).comp (hY.prodMk measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (truncatedAbsLoss_nonneg c _ _)]
    exact truncatedAbsLoss_le_add_abs c (Y ω) c hc
  exact expectedRisk_lt_top hint_c

/-- Example 2 (`paper.tex:904–933`): Gaussian additive noise channel $X = Y + W_1$,
$Z = X + W_2 = Y + W_1 + W_2$ with independent $Y \sim \mathcal{N}(0, v_0)$,
$W_1 \sim \mathcal{N}(0, v_1)$, $W_2 \sim \mathcal{N}(0, v_2)$ and truncated absolute-error loss
$l(y, y') = \min\{|y - y'|, |y - c|\}$ ($c > 0$). Verifies the Markov chain $Y \to X \to Z$,
the expected state-dependent sub-Gaussian parameter $\mathbb{E}[\sigma^2(Y)]$, existence of an
optimal estimator $f^*$, and both the $\alpha$-Jensen–Shannon bound (Theorem 2) and the mutual
information bound for all $\alpha \in (0, 1)$. -/
theorem example2_gaussian_additive_channel {v₀ v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0)
    {c : ℝ} (hc : 0 < c) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let μ := gaussianNoiseTripleMeasure v₀ v₁ v₂
    let Y : (Fin 3 → ℝ) → ℝ := fun ω ↦ ω 0
    let W₁ : (Fin 3 → ℝ) → ℝ := fun ω ↦ ω 1
    let W₂ : (Fin 3 → ℝ) → ℝ := fun ω ↦ ω 2
    let X : (Fin 3 → ℝ) → ℝ := fun ω ↦ Y ω + W₁ ω
    let Z : (Fin 3 → ℝ) → ℝ := fun ω ↦ X ω + W₂ ω
    have hX : Measurable X := (measurable_pi_apply 0).add (measurable_pi_apply 1)
    IsProbabilityMeasure μ ∧
      (∀ ω, Z ω = Y ω + W₁ ω + W₂ ω) ∧
      iIndepFun (fun i ω ↦ ω i) μ ∧
      Y ⟂ᵢ[X, hX; μ] Z ∧
      ∫ ω, ((truncatedAbsSigmaSq c hc (Y ω) : ℝ≥0) : ℝ) ∂μ =
        ((v₀ : ℝ) + c ^ 2 + 2 * c * √(2 * (v₀ : ℝ) / π)) / 4 ∧
      (∃ f : ℝ → ℝ, IsOptimalEstimator (truncatedAbsLoss c) Y X μ f) ∧
      0 ≤ excessMinRisk (truncatedAbsLoss c) Y X Z μ ∧
      excessMinRisk (truncatedAbsLoss c) Y X Z μ ≤
        √((2 * ∫ ω, ((truncatedAbsSigmaSq c hc (Y ω) : ℝ≥0) : ℝ) ∂μ) / (α * (1 - α)) *
          (condAlphaJensenShannonDiv α (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ)
            (condDistrib Y Z μ ×ₖ condDistrib X Z μ) (μ.map Z)).toReal) ∧
      excessMinRisk (truncatedAbsLoss c) Y X Z μ ≤
        √(2 * (∫ ω, ((truncatedAbsSigmaSq c hc (Y ω) : ℝ≥0) : ℝ) ∂μ) *
          ((InformationTheory.mutualInfoRV X Y μ).toReal -
            (InformationTheory.mutualInfoRV Z Y μ).toReal)) := by
  intro μ Y W₁ W₂ X Z hX
  let ν : Fin 3 → Measure ℝ := ![gaussianReal 0 v₀, gaussianReal 0 v₁, gaussianReal 0 v₂]
  have hν : ∀ i : Fin 3, IsProbabilityMeasure (ν i) := fun i ↦ by
    fin_cases i <;> dsimp [ν] <;> infer_instance
  have hμ_prob : IsProbabilityMeasure μ := instIsProbabilityMeasureGaussianNoiseTriple v₀ v₁ v₂
  have hY : Measurable Y := measurable_pi_apply 0
  have hW₁ : Measurable W₁ := measurable_pi_apply 1
  have hW₂ : Measurable W₂ := measurable_pi_apply 2
  have hZ : Measurable Z := hX.add hW₂
  have hindep_all : iIndepFun (fun i ω ↦ ω i) μ := by
    change iIndepFun (fun i ω ↦ ω i) (Measure.pi ν)
    exact @iIndepFun_pi (Fin 3) inferInstance (fun _ ↦ ℝ) inferInstance ν hν
      (fun _ ↦ ℝ) inferInstance (fun _ x ↦ x) fun _ ↦ aemeasurable_id
  have hindep_01_2 : IndepFun (fun ω ↦ (ω 0, ω 1)) (fun ω ↦ ω 2) μ :=
    hindep_all.indepFun_prodMk (fun _ ↦ measurable_pi_apply _) 0 1 2 (by decide) (by decide)
  have hindep_YX_W2 : IndepFun (fun ω ↦ (Y ω, X ω)) W₂ μ := by
    have hcomp : (fun ω ↦ (Y ω, X ω)) = (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) ∘
        (fun ω ↦ (ω 0, ω 1)) := rfl
    rw [hcomp]
    exact hindep_01_2.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd)) measurable_id
  have hmarkov : Y ⟂ᵢ[X, hX; μ] Z :=
    condIndepFun_of_indepFun_pair (φ := fun p : ℝ × ℝ ↦ p.1 + p.2)
      hY hX hW₂ (measurable_fst.add measurable_snd) hindep_YX_W2
  have hY_law : HasLaw Y (gaussianReal 0 v₀) μ :=
    ⟨hY.aemeasurable, gaussianNoiseTripleMeasure_map_coord v₀ v₁ v₂ 0⟩
  have hW₁_law : HasLaw W₁ (gaussianReal 0 v₁) μ :=
    ⟨hW₁.aemeasurable, gaussianNoiseTripleMeasure_map_coord v₀ v₁ v₂ 1⟩
  have hYW₁_ind : IndepFun Y W₁ μ := hindep_all.indepFun (by decide : (0 : Fin 3) ≠ 1)
  have hY_int : Integrable Y μ := integrable_of_hasLaw_gaussianReal hY hY_law
  have hσ_meas : Measurable (truncatedAbsSigmaSq c hc) := measurable_truncatedAbsSigmaSq c hc
  obtain ⟨hσ_int, hσ_eval⟩ := integrable_and_integral_truncatedAbsSigmaSq hY hY_law hc
  obtain ⟨f, hf⟩ := exists_isOptimalEstimator_truncatedAbsLoss hY hX hY_int hc
  have hfin_X : minExpectedRisk (truncatedAbsLoss c) Y X μ ≠ ⊤ :=
    minExpectedRisk_truncatedAbsLoss_ne_top X hY hY_int hc
  have hZ_fin : minExpectedRisk (truncatedAbsLoss c) Y Z μ ≠ ⊤ :=
    minExpectedRisk_truncatedAbsLoss_ne_top Z hY hY_int hc
  have hsubG_all : ∀ (β : ℝ), 0 ≤ β → β ≤ 1 →
      ∀ᵐ z ∂(μ.map Z), ∀ᵐ y ∂(condDistrib Y Z μ z),
        IsCenteredSubgaussian (fun x ↦ truncatedAbsLoss c y (f x)) (truncatedAbsSigmaSq c hc y)
          (alphaCondMixture β (Kernel.sectR (condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z)
            (condDistrib X Z μ z) y) := fun β hβ₀ hβ₁ ↦ by
    refine Filter.Eventually.of_forall fun z ↦ Filter.Eventually.of_forall fun y ↦ ?_
    have hM_prob := (isMarkovKernel_alphaCondMixture hβ₀ hβ₁
      (Kernel.sectR (condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z)
      (condDistrib X Z μ z)).isProbabilityMeasure y
    exact isCenteredSubgaussian_truncatedAbsLoss c hc y hf.measurable
  have hMI_YX : InformationTheory.mutualInfoRV Y X μ ≠ ⊤ := by
    have hY_L2 : MemLp id 2 (μ.map Y) := by
      rw [hY_law.map_eq]; exact ProbabilityTheory.memLp_id_gaussianReal 2
    exact mutualInfoRV_add_gaussianReal_ne_top hY hW₁ hYW₁_ind hY_L2 hv₁ hW₁_law
  have hMI_XY : InformationTheory.mutualInfoRV X Y μ ≠ ⊤ := by
    rw [InformationTheory.mutualInfoRV_comm hX.aemeasurable hY.aemeasurable]
    exact hMI_YX
  have hIoo : ∀ᶠ β in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ᵐ z ∂(μ.map Z), ∀ᵐ y ∂(condDistrib Y Z μ z),
        IsCenteredSubgaussian (fun x ↦ truncatedAbsLoss c y (f x)) (truncatedAbsSigmaSq c hc y)
          (alphaCondMixture β (Kernel.sectR (condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z)
            (condDistrib X Z μ z) y) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      mem_nhdsWithin.2 ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
    filter_upwards [hmem] with β hβ
    exact hsubG_all β hβ.1.le hβ.2.le
  refine ⟨hμ_prob, fun ω ↦ rfl, hindep_all, hmarkov, hσ_eval, ⟨f, hf⟩,
    excessMinRisk_nonneg hY hX hZ (measurable_truncatedAbsLoss c) hmarkov hZ_fin,
    excessMinRisk_le_alphaJS hY hX hZ (measurable_truncatedAbsLoss c)
      (truncatedAbsLoss_nonneg c) hmarkov hf hfin_X hσ_meas hσ_int hα₀ hα₁
      (hsubG_all α hα₀.le hα₁.le),
    excessMinRisk_le_mutualInfoRV_sub hY hX hZ (measurable_truncatedAbsLoss c)
      (truncatedAbsLoss_nonneg c) hmarkov hf hfin_X hσ_meas hσ_int hIoo hMI_XY⟩

/-- Concrete joint inhabitation for Example 2 (`paper.tex:923–932, 1030`) with
$\hat{\sigma}^2 = 1$, $\sigma_1^2 = 1$, $\sigma_2^2 = 1$, $c = 1$, and
$\alpha = 1/4 \in (0, 0.3)$. -/
theorem example2_concrete_witness :
    let μ := gaussianNoiseTripleMeasure 1 1 1
    let Y : (Fin 3 → ℝ) → ℝ := fun ω ↦ ω 0
    let X : (Fin 3 → ℝ) → ℝ := fun ω ↦ ω 0 + ω 1
    let Z : (Fin 3 → ℝ) → ℝ := fun ω ↦ ω 0 + ω 1 + ω 2
    ∫ ω, ((truncatedAbsSigmaSq 1 zero_lt_one (Y ω) : ℝ≥0) : ℝ) ∂μ =
      (1 + 1 ^ 2 + 2 * 1 * √(2 / π)) / 4 ∧
    (∃ f : ℝ → ℝ, IsOptimalEstimator (truncatedAbsLoss 1) Y X μ f) ∧
    0 ≤ excessMinRisk (truncatedAbsLoss 1) Y X Z μ ∧
    excessMinRisk (truncatedAbsLoss 1) Y X Z μ ≤
      √((2 * ∫ ω, ((truncatedAbsSigmaSq 1 zero_lt_one (Y ω) : ℝ≥0) : ℝ) ∂μ) /
        ((1 / 4) * (1 - 1 / 4)) *
        (condAlphaJensenShannonDiv (1 / 4) (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ)
          (condDistrib Y Z μ ×ₖ condDistrib X Z μ) (μ.map Z)).toReal) := by
  have h := example2_gaussian_additive_channel (v₀ := 1) (v₁ := 1) (v₂ := 1)
    one_ne_zero (c := 1) zero_lt_one (α := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, _, hσ, hf, hnonneg, hjs, _⟩ := h
  refine ⟨?_, hf, hnonneg, hjs⟩
  simpa using hσ

/-- Example 3 (`paper.tex:935–953`): reverse Gaussian additive noise channel $X = Z + W_1$,
$Y = X + W_2 = Z + W_1 + W_2$ with independent $Z \sim \mathcal{N}(0, v_Z)$,
$W_1 \sim \mathcal{N}(0, v_1)$, $W_2 \sim \mathcal{N}(0, v_2)$ and truncated absolute-error loss
$l(y, y') = \min\{|y - y'|, |y - c|\}$ ($c > 0$). Verifies the Markov chain $Z \to X \to Y$
(equivalently $Y \to X \to Z$), $Y \sim \mathcal{N}(0, v_Z + v_1 + v_2)$, the expected
sub-Gaussian parameter $\mathbb{E}[\sigma^2(Y)]$, existence of an optimal estimator $f^*$, and
both the $\alpha$-Jensen–Shannon bound (Theorem 2) and the mutual information bound for all
$\alpha \in (0, 1)$. -/
theorem example3_reverse_gaussian_channel {vZ v₁ v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0)
    {c : ℝ} (hc : 0 < c) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let μ := gaussianNoiseTripleMeasure vZ v₁ v₂
    let Z : (Fin 3 → ℝ) → ℝ := fun ω ↦ ω 0
    let W₁ : (Fin 3 → ℝ) → ℝ := fun ω ↦ ω 1
    let W₂ : (Fin 3 → ℝ) → ℝ := fun ω ↦ ω 2
    let X : (Fin 3 → ℝ) → ℝ := fun ω ↦ Z ω + W₁ ω
    let Y : (Fin 3 → ℝ) → ℝ := fun ω ↦ X ω + W₂ ω
    have hX : Measurable X := (measurable_pi_apply 0).add (measurable_pi_apply 1)
    IsProbabilityMeasure μ ∧
      (∀ ω, Y ω = Z ω + W₁ ω + W₂ ω) ∧
      iIndepFun (fun i ω ↦ ω i) μ ∧
      Z ⟂ᵢ[X, hX; μ] Y ∧
      Y ⟂ᵢ[X, hX; μ] Z ∧
      HasLaw Y (gaussianReal 0 (vZ + v₁ + v₂)) μ ∧
      ∫ ω, ((truncatedAbsSigmaSq c hc (Y ω) : ℝ≥0) : ℝ) ∂μ =
        (((vZ + v₁ + v₂ : ℝ≥0) : ℝ) + c ^ 2 +
          2 * c * √(2 * ((vZ + v₁ + v₂ : ℝ≥0) : ℝ) / π)) / 4 ∧
      (∃ f : ℝ → ℝ, IsOptimalEstimator (truncatedAbsLoss c) Y X μ f) ∧
      0 ≤ excessMinRisk (truncatedAbsLoss c) Y X Z μ ∧
      excessMinRisk (truncatedAbsLoss c) Y X Z μ ≤
        √((2 * ∫ ω, ((truncatedAbsSigmaSq c hc (Y ω) : ℝ≥0) : ℝ) ∂μ) / (α * (1 - α)) *
          (condAlphaJensenShannonDiv α (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ)
            (condDistrib Y Z μ ×ₖ condDistrib X Z μ) (μ.map Z)).toReal) ∧
      excessMinRisk (truncatedAbsLoss c) Y X Z μ ≤
        √(2 * (∫ ω, ((truncatedAbsSigmaSq c hc (Y ω) : ℝ≥0) : ℝ) ∂μ) *
          ((InformationTheory.mutualInfoRV X Y μ).toReal -
            (InformationTheory.mutualInfoRV Z Y μ).toReal)) := by
  intro μ Z W₁ W₂ X Y hX
  let ν : Fin 3 → Measure ℝ := ![gaussianReal 0 vZ, gaussianReal 0 v₁, gaussianReal 0 v₂]
  have hν : ∀ i : Fin 3, IsProbabilityMeasure (ν i) := fun i ↦ by
    fin_cases i <;> dsimp [ν] <;> infer_instance
  have hμ_prob : IsProbabilityMeasure μ := instIsProbabilityMeasureGaussianNoiseTriple vZ v₁ v₂
  have hZ : Measurable Z := measurable_pi_apply 0
  have hW₁ : Measurable W₁ := measurable_pi_apply 1
  have hW₂ : Measurable W₂ := measurable_pi_apply 2
  have hY : Measurable Y := hX.add hW₂
  have hindep_all : iIndepFun (fun i ω ↦ ω i) μ := by
    change iIndepFun (fun i ω ↦ ω i) (Measure.pi ν)
    exact @iIndepFun_pi (Fin 3) inferInstance (fun _ ↦ ℝ) inferInstance ν hν
      (fun _ ↦ ℝ) inferInstance (fun _ x ↦ x) fun _ ↦ aemeasurable_id
  have hindep_01_2 : IndepFun (fun ω ↦ (ω 0, ω 1)) (fun ω ↦ ω 2) μ :=
    hindep_all.indepFun_prodMk (fun _ ↦ measurable_pi_apply _) 0 1 2 (by decide) (by decide)
  have hindep_ZX_W2 : IndepFun (fun ω ↦ (Z ω, X ω)) W₂ μ := by
    have hcomp : (fun ω ↦ (Z ω, X ω)) = (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) ∘
        (fun ω ↦ (ω 0, ω 1)) := rfl
    rw [hcomp]
    exact hindep_01_2.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd)) measurable_id
  have hmarkov_rev : Z ⟂ᵢ[X, hX; μ] Y :=
    condIndepFun_of_indepFun_pair (φ := fun p : ℝ × ℝ ↦ p.1 + p.2)
      hZ hX hW₂ (measurable_fst.add measurable_snd) hindep_ZX_W2
  have hmarkov : Y ⟂ᵢ[X, hX; μ] Z := hmarkov_rev.symm
  have hZ_law : HasLaw Z (gaussianReal 0 vZ) μ :=
    ⟨hZ.aemeasurable, gaussianNoiseTripleMeasure_map_coord vZ v₁ v₂ 0⟩
  have hW₁_law : HasLaw W₁ (gaussianReal 0 v₁) μ :=
    ⟨hW₁.aemeasurable, gaussianNoiseTripleMeasure_map_coord vZ v₁ v₂ 1⟩
  have hW₂_law : HasLaw W₂ (gaussianReal 0 v₂) μ :=
    ⟨hW₂.aemeasurable, gaussianNoiseTripleMeasure_map_coord vZ v₁ v₂ 2⟩
  have hZW₁_ind : IndepFun Z W₁ μ := hindep_all.indepFun (by decide : (0 : Fin 3) ≠ 1)
  have hX_law : HasLaw X (gaussianReal 0 (vZ + v₁)) μ := by
    refine ⟨hX.aemeasurable, ?_⟩
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hZW₁_ind hZ_law hW₁_law
    simpa [X, Pi.add_def, zero_add] using hadd
  have hXW₂_ind : IndepFun X W₂ μ := by
    have hcomp : X = (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ (fun ω ↦ (ω 0, ω 1)) := rfl
    rw [hcomp]
    exact hindep_01_2.comp (measurable_fst.add measurable_snd) measurable_id
  have hY_law : HasLaw Y (gaussianReal 0 (vZ + v₁ + v₂)) μ := by
    refine ⟨hY.aemeasurable, ?_⟩
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hXW₂_ind hX_law hW₂_law
    simpa [Y, Pi.add_def, zero_add] using hadd
  have hY_int : Integrable Y μ := integrable_of_hasLaw_gaussianReal hY hY_law
  have hσ_meas : Measurable (truncatedAbsSigmaSq c hc) := measurable_truncatedAbsSigmaSq c hc
  obtain ⟨hσ_int, hσ_eval⟩ := integrable_and_integral_truncatedAbsSigmaSq hY hY_law hc
  obtain ⟨f, hf⟩ := exists_isOptimalEstimator_truncatedAbsLoss hY hX hY_int hc
  have hfin_X : minExpectedRisk (truncatedAbsLoss c) Y X μ ≠ ⊤ :=
    minExpectedRisk_truncatedAbsLoss_ne_top X hY hY_int hc
  have hZ_fin : minExpectedRisk (truncatedAbsLoss c) Y Z μ ≠ ⊤ :=
    minExpectedRisk_truncatedAbsLoss_ne_top Z hY hY_int hc
  have hsubG_all : ∀ (β : ℝ), 0 ≤ β → β ≤ 1 →
      ∀ᵐ z ∂(μ.map Z), ∀ᵐ y ∂(condDistrib Y Z μ z),
        IsCenteredSubgaussian (fun x ↦ truncatedAbsLoss c y (f x)) (truncatedAbsSigmaSq c hc y)
          (alphaCondMixture β (Kernel.sectR (condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z)
            (condDistrib X Z μ z) y) := fun β hβ₀ hβ₁ ↦ by
    refine Filter.Eventually.of_forall fun z ↦ Filter.Eventually.of_forall fun y ↦ ?_
    have hM_prob := (isMarkovKernel_alphaCondMixture hβ₀ hβ₁
      (Kernel.sectR (condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z)
      (condDistrib X Z μ z)).isProbabilityMeasure y
    exact isCenteredSubgaussian_truncatedAbsLoss c hc y hf.measurable
  have hMI_XY : InformationTheory.mutualInfoRV X Y μ ≠ ⊤ := by
    have hX_L2 : MemLp id 2 (μ.map X) := by
      rw [hX_law.map_eq]; exact ProbabilityTheory.memLp_id_gaussianReal 2
    exact mutualInfoRV_add_gaussianReal_ne_top hX hW₂ hXW₂_ind hX_L2 hv₂ hW₂_law
  have hIoo : ∀ᶠ β in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ᵐ z ∂(μ.map Z), ∀ᵐ y ∂(condDistrib Y Z μ z),
        IsCenteredSubgaussian (fun x ↦ truncatedAbsLoss c y (f x)) (truncatedAbsSigmaSq c hc y)
          (alphaCondMixture β (Kernel.sectR (condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z)
            (condDistrib X Z μ z) y) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      mem_nhdsWithin.2 ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
    filter_upwards [hmem] with β hβ
    exact hsubG_all β hβ.1.le hβ.2.le
  refine ⟨hμ_prob, fun ω ↦ rfl, hindep_all, hmarkov_rev, hmarkov, hY_law, hσ_eval, ⟨f, hf⟩,
    excessMinRisk_nonneg hY hX hZ (measurable_truncatedAbsLoss c) hmarkov hZ_fin,
    excessMinRisk_le_alphaJS hY hX hZ (measurable_truncatedAbsLoss c)
      (truncatedAbsLoss_nonneg c) hmarkov hf hfin_X hσ_meas hσ_int hα₀ hα₁
      (hsubG_all α hα₀.le hα₁.le),
    excessMinRisk_le_mutualInfoRV_sub hY hX hZ (measurable_truncatedAbsLoss c)
      (truncatedAbsLoss_nonneg c) hmarkov hf hfin_X hσ_meas hσ_int hIoo hMI_XY⟩

/-- Concrete joint inhabitation for Example 3 (`paper.tex:944–953, 1036`) with
$\hat{\sigma}^2 = 2$, $\sigma_1^2 = 39$, $\sigma_2^2 = 1$, $c = 1$, and
$\alpha = 1/2 \in (0, 0.7)$. -/
theorem example3_concrete_witness :
    let μ := gaussianNoiseTripleMeasure 2 39 1
    let Z : (Fin 3 → ℝ) → ℝ := fun ω ↦ ω 0
    let X : (Fin 3 → ℝ) → ℝ := fun ω ↦ ω 0 + ω 1
    let Y : (Fin 3 → ℝ) → ℝ := fun ω ↦ ω 0 + ω 1 + ω 2
    ∫ ω, ((truncatedAbsSigmaSq 1 zero_lt_one (Y ω) : ℝ≥0) : ℝ) ∂μ =
      (42 + 1 ^ 2 + 2 * 1 * √(84 / π)) / 4 ∧
    (∃ f : ℝ → ℝ, IsOptimalEstimator (truncatedAbsLoss 1) Y X μ f) ∧
    0 ≤ excessMinRisk (truncatedAbsLoss 1) Y X Z μ ∧
    excessMinRisk (truncatedAbsLoss 1) Y X Z μ ≤
      √((2 * ∫ ω, ((truncatedAbsSigmaSq 1 zero_lt_one (Y ω) : ℝ≥0) : ℝ) ∂μ) /
        ((1 / 2) * (1 - 1 / 2)) *
        (condAlphaJensenShannonDiv (1 / 2) (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ)
          (condDistrib Y Z μ ×ₖ condDistrib X Z μ) (μ.map Z)).toReal) := by
  have h := example3_reverse_gaussian_channel (vZ := 2) (v₁ := 39) (v₂ := 1)
    one_ne_zero (c := 1) zero_lt_one (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, _, _, _, hσ, hf, hnonneg, hjs, _⟩ := h
  refine ⟨?_, hf, hnonneg, hjs⟩
  have hv : ((2 + 39 + 1 : ℝ≥0) : ℝ) = 42 := by norm_num
  rw [hσ, hv]
  norm_num

end GaussianExamples

end Papers.arxiv_2505_24117
