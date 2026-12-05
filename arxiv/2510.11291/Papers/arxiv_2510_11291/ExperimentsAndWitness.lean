module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Bilal, Xiaolong Xu,
   "Network-Optimised Spiking Neural Network (NOS) Scheduling for 6G O-RAN: Spectral Margin and
   Delay-Tail Control", arXiv:2510.11291 (v2), https://arxiv.org/abs/2510.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2510_11291.ExperimentalSetup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Utilisation Headroom, Tail-Quantile Laws, and Calibration Ordering

Formalization of Section V (`\label{sec:exp}`, `References.tex:563–620`, Figures 2–5) for
Muhammad Bilal and Xiaolong Xu, *"Network-Optimised Spiking Neural Network (NOS) Scheduling for
6G O-RAN: Spectral Margin and Delay-Tail Control"* (`arXiv:2510.11291v2`), under standard Lean
axioms.

Covers the saturating utilisation law `aucFromMargin`, the dimensionless plotted utilisation
ratio `aucUtilRatio` (`\mathrm{AUC}_{\mathrm{util}} / \gamma_{\mathrm{eff}} \in [0, 1]`,
`References.tex:563–568`), the $10^{-3}$-tail proxies `maxQFromMargin` and `p999FromMargin`,
single-gain `match_p999_floor` calibration existence, and cross-topology / delay-sweep ordering
laws. See `Papers.arxiv_2510_11291.ExperimentalSetup` for experimental topologies and DU
compute budgets, and `Papers.arxiv_2510_11291.Ring8Witness` for the concrete 8-cell `ring8`
Markov witness.

## Main declarations

* `Papers.arxiv_2510_11291.aucFromMargin`, `Papers.arxiv_2510_11291.aucUtilRatio`,
  `Papers.arxiv_2510_11291.aucUtilRatio_of_pos`,
  `Papers.arxiv_2510_11291.aucUtilRatio_of_nonpos`,
  `Papers.arxiv_2510_11291.aucUtilRatio_mem_Icc`,
  `Papers.arxiv_2510_11291.aucUtilRatio_pos_and_lt_one`,
  `Papers.arxiv_2510_11291.aucUtilRatio_expSetup_bounds`.
* `Papers.arxiv_2510_11291.maxQFromMargin`, `Papers.arxiv_2510_11291.p999FromMargin`,
  `Papers.arxiv_2510_11291.backlogTailProxy_maxQFromMargin`,
  `Papers.arxiv_2510_11291.delayTailProxy_p999FromMargin`.
* `Papers.arxiv_2510_11291.auc_gt_of_p999_le_of_cap_gt`,
  `Papers.arxiv_2510_11291.calibratedGain_pos_of_p999_parity`,
  `Papers.arxiv_2510_11291.scheduler_ordering_under_floor_calibration`,
  `Papers.arxiv_2510_11291.delay_sweep_monotonicity`,
  `Papers.arxiv_2510_11291.worstCaseCalibratedMargin_ge`,
  `Papers.arxiv_2510_11291.exists_p999_parity_margin_and_calibratedGain`,
  `Papers.arxiv_2510_11291.calibrated_scheduler_ordering`.
-/

public section

namespace Papers.arxiv_2510_11291

/-! ## Section 1: Utilisation (AUC), Dimensionless Ratio, `MaxQ`, and `p99.9` Tail Laws -/

/-- Saturating area-under-curve utilisation law mapping spectral margin $\delta$ to
$\mathrm{AUC} = \gamma_{\mathrm{eff}} \frac{\kappa_u \delta}{1 + \kappa_u \delta}$ for $\delta > 0$,
clamped at $0.05\,\gamma_{\mathrm{eff}}$ when $\delta \le 0$. -/
@[expose] noncomputable def aucFromMargin (γEff κu δ : ℝ) : ℝ :=
  if 0 < δ then γEff * ((κu * δ) / (1 + κu * δ)) else (1 / 20) * γEff

lemma aucFromMargin_def (γEff κu δ : ℝ) :
    aucFromMargin γEff κu δ =
      if 0 < δ then γEff * ((κu * δ) / (1 + κu * δ)) else (1 / 20) * γEff := rfl

theorem aucFromMargin_of_pos {δ : ℝ} (hδ : 0 < δ) (γEff κu : ℝ) :
    aucFromMargin γEff κu δ = γEff * ((κu * δ) / (1 + κu * δ)) := by
  rw [aucFromMargin_def, ite_eq_left_iff]
  exact fun h ↦ False.elim (h hδ)

theorem aucFromMargin_of_nonpos {δ : ℝ} (hδ : δ ≤ 0) (γEff κu : ℝ) :
    aucFromMargin γEff κu δ = (1 / 20) * γEff := by
  rw [aucFromMargin_def, ite_eq_right_iff]
  exact fun h ↦ False.elim ((not_lt.mpr hδ) h)

/-- Dimensionless plotted utilisation headroom ratio
$\mathrm{AUC}_{\mathrm{util}} / \gamma_{\mathrm{eff}}$. -/
@[expose] noncomputable def aucUtilRatio (γEff κu δ : ℝ) : ℝ :=
  aucFromMargin γEff κu δ / γEff

lemma aucUtilRatio_def (γEff κu δ : ℝ) :
    aucUtilRatio γEff κu δ = aucFromMargin γEff κu δ / γEff := rfl

/-- For non-zero effective radio cap $\gamma_{\mathrm{eff}} \ne 0$ and positive margin
$\delta > 0$, the plotted utilisation ratio equals $\frac{\kappa_u \delta}{1 + \kappa_u \delta}$. -/
theorem aucUtilRatio_of_pos {γEff κu δ : ℝ} (hγ : γEff ≠ 0) (hδ : 0 < δ) :
    aucUtilRatio γEff κu δ = κu * δ / (1 + κu * δ) := by
  rw [aucUtilRatio_def, aucFromMargin_of_pos hδ, mul_comm γEff _, mul_div_assoc, div_self hγ,
    mul_one]

/-- For non-zero effective radio cap $\gamma_{\mathrm{eff}} \ne 0$ and non-positive margin
$\delta \le 0$, the plotted utilisation ratio clamps to $1 / 20 = 0.05$. -/
theorem aucUtilRatio_of_nonpos {γEff κu δ : ℝ} (hγ : γEff ≠ 0) (hδ : δ ≤ 0) :
    aucUtilRatio γEff κu δ = 1 / 20 := by
  rw [aucUtilRatio_def, aucFromMargin_of_nonpos hδ, mul_div_assoc, div_self hγ, mul_one]

/-- For positive effective radio cap $\gamma_{\mathrm{eff}} > 0$ and $\kappa_u \ge 0$, the plotted
ratio $\mathrm{AUC}_{\mathrm{util}} / \gamma_{\mathrm{eff}}$ lies in $[0, 1]$. -/
theorem aucUtilRatio_mem_Icc {γEff κu δ : ℝ} (hγ : 0 < γEff) (hκ : 0 ≤ κu) :
    aucUtilRatio γEff κu δ ∈ Set.Icc 0 1 := by
  by_cases hδ : 0 < δ
  · rw [aucUtilRatio_of_pos hγ.ne' hδ]
    have hprod : 0 ≤ κu * δ := mul_nonneg hκ hδ.le
    have hden : 0 < 1 + κu * δ := by linarith
    exact ⟨div_nonneg hprod hden.le, (div_le_one hden).mpr (by linarith)⟩
  · rw [aucUtilRatio_of_nonpos hγ.ne' (not_lt.mp hδ)]
    exact ⟨by norm_num, by norm_num⟩

/-- For positive effective radio cap $\gamma_{\mathrm{eff}} > 0$ and $\kappa_u > 0$, the plotted
ratio $\mathrm{AUC}_{\mathrm{util}} / \gamma_{\mathrm{eff}}$ lies strictly inside $(0, 1)$. -/
theorem aucUtilRatio_pos_and_lt_one {γEff κu δ : ℝ} (hγ : 0 < γEff) (hκ : 0 < κu) :
    0 < aucUtilRatio γEff κu δ ∧ aucUtilRatio γEff κu δ < 1 := by
  by_cases hδ : 0 < δ
  · rw [aucUtilRatio_of_pos hγ.ne' hδ]
    have hprod : 0 < κu * δ := mul_pos hκ hδ
    have hden : 0 < 1 + κu * δ := by linarith
    exact ⟨div_pos hprod hden, (div_lt_one hden).mpr (by linarith)⟩
  · rw [aucUtilRatio_of_nonpos hγ.ne' (not_lt.mp hδ)]
    exact ⟨by norm_num, by norm_num⟩

/-- Concrete experimental verification (`Section V`) for `effectiveRadioCap` with $U_c = 8$,
$0 \le E / C \le 8$, budget $120\,\mu\text{s}$, $\gamma_c^{\mathrm{nom}} = 19 / 20$, and
$\kappa_u = 25$: all three schedulers (`NOS`, `PF`, `BP`) satisfy
$\mathrm{AUC}_{\mathrm{util}} / \gamma_{\mathrm{eff}} \in [0, 1]$ (and strictly inside $(0, 1)$)
for every margin $\delta \in \mathbb{R}$. -/
theorem aucUtilRatio_expSetup_bounds {ecRatio : ℝ} (hec0 : 0 ≤ ecRatio) (hec8 : ecRatio ≤ 8)
    (δ : ℝ) :
    (aucUtilRatio (effectiveRadioCap (19 / 20) (duCostNOS 8 ecRatio) 120) 25 δ ∈ Set.Icc 0 1 ∧
      0 < aucUtilRatio (effectiveRadioCap (19 / 20) (duCostNOS 8 ecRatio) 120) 25 δ ∧
      aucUtilRatio (effectiveRadioCap (19 / 20) (duCostNOS 8 ecRatio) 120) 25 δ < 1) ∧
    (aucUtilRatio (effectiveRadioCap (19 / 20) (duCostPF 8) 120) 25 δ ∈ Set.Icc 0 1 ∧
      0 < aucUtilRatio (effectiveRadioCap (19 / 20) (duCostPF 8) 120) 25 δ ∧
      aucUtilRatio (effectiveRadioCap (19 / 20) (duCostPF 8) 120) 25 δ < 1) ∧
    (aucUtilRatio (effectiveRadioCap (19 / 20) (duCostBP 8 ecRatio) 120) 25 δ ∈ Set.Icc 0 1 ∧
      0 < aucUtilRatio (effectiveRadioCap (19 / 20) (duCostBP 8 ecRatio) 120) 25 δ ∧
      aucUtilRatio (effectiveRadioCap (19 / 20) (duCostBP 8 ecRatio) 120) 25 δ < 1) := by
  obtain ⟨hBP_pos, hBP_PF, hPF_NOS, _⟩ := effectiveRadioCap_expSetup_ordering hec0 hec8
  have hPF_pos : 0 < effectiveRadioCap (19 / 20) (duCostPF 8) 120 := hBP_pos.trans hBP_PF
  have hNOS_pos : 0 < effectiveRadioCap (19 / 20) (duCostNOS 8 ecRatio) 120 :=
    hPF_pos.trans hPF_NOS
  have hκ : (0 : ℝ) < 25 := by norm_num
  refine ⟨⟨aucUtilRatio_mem_Icc hNOS_pos hκ.le, aucUtilRatio_pos_and_lt_one hNOS_pos hκ⟩,
    ⟨aucUtilRatio_mem_Icc hPF_pos hκ.le, aucUtilRatio_pos_and_lt_one hPF_pos hκ⟩,
    ⟨aucUtilRatio_mem_Icc hBP_pos hκ.le, aucUtilRatio_pos_and_lt_one hBP_pos hκ⟩⟩

/-- For $\gamma_{\mathrm{eff}} > 0$, $\kappa_u > 0$, and $\delta > 0$, `aucFromMargin` is strictly
positive and strictly bounded above by the effective radio cap $\gamma_{\mathrm{eff}}$. -/
theorem aucFromMargin_pos_and_lt_cap {γEff κu δ : ℝ}
    (hγ : 0 < γEff) (hκ : 0 < κu) (hδ : 0 < δ) :
    0 < aucFromMargin γEff κu δ ∧ aucFromMargin γEff κu δ < γEff := by
  rw [aucFromMargin_of_pos hδ]
  have hprod : 0 < κu * δ := mul_pos hκ hδ
  have hden : 0 < 1 + κu * δ := by linarith
  have hfrac_lt : (κu * δ) / (1 + κu * δ) < 1 := (div_lt_one hden).mpr (by linarith)
  exact ⟨mul_pos hγ (div_pos hprod hden), by nlinarith⟩

/-- For $\gamma_{\mathrm{eff}} > 0$ and $\kappa_u > 0$, `aucFromMargin γEff κu` is strictly
increasing in the spectral margin $\delta$ on $(0, \infty)$. -/
theorem strictMonoOn_aucFromMargin {γEff κu : ℝ} (hγ : 0 < γEff) (hκ : 0 < κu) :
    StrictMonoOn (aucFromMargin γEff κu) (Set.Ioi 0) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  change 0 < δ₁ at hδ₁
  change 0 < δ₂ at hδ₂
  rw [aucFromMargin_of_pos hδ₁, aucFromMargin_of_pos hδ₂]
  have hden₁ : 0 < 1 + κu * δ₁ := by positivity
  have hden₂ : 0 < 1 + κu * δ₂ := by positivity
  refine mul_lt_mul_of_pos_left ?_ hγ
  rw [div_lt_div_iff₀ hden₁ hden₂]
  nlinarith

/-- For fixed positive margin $\delta > 0$ and $\kappa_u > 0$, `aucFromMargin` is strictly
increasing in the effective radio cap $\gamma_{\mathrm{eff}}$. -/
theorem aucFromMargin_lt_of_cap_lt {γ₁ γ₂ κu δ : ℝ}
    (hγ : γ₁ < γ₂) (hκ : 0 < κu) (hδ : 0 < δ) :
    aucFromMargin γ₁ κu δ < aucFromMargin γ₂ κu δ := by
  rw [aucFromMargin_of_pos hδ, aucFromMargin_of_pos hδ]
  exact mul_lt_mul_of_pos_right hγ (div_pos (mul_pos hκ hδ) (by positivity))

/-- Joint strict monotonicity of `aucFromMargin` in $(\gamma_{\mathrm{eff}}, \delta)$. -/
theorem aucFromMargin_lt_of_cap_and_margin {γ₁ γ₂ κu δ₁ δ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) (hκ : 0 < κu) (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂)
    (hstrict : γ₁ < γ₂ ∨ δ₁ < δ₂) :
    aucFromMargin γ₁ κu δ₁ < aucFromMargin γ₂ κu δ₂ := by
  have hγ₂ : 0 < γ₂ := lt_of_lt_of_le hγ₁ hγ
  have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hδ
  rcases hstrict with hγ_lt | hδ_lt
  · exact (aucFromMargin_lt_of_cap_lt hγ_lt hκ hδ₁).trans_le
      ((strictMonoOn_aucFromMargin hγ₂ hκ).monotoneOn hδ₁ hδ₂ hδ)
  · refine ((strictMonoOn_aucFromMargin hγ₁ hκ) hδ₁ hδ₂ hδ_lt).trans_le ?_
    rcases eq_or_lt_of_le hγ with rfl | hγ_lt
    · exact le_rfl
    · exact (aucFromMargin_lt_of_cap_lt hγ_lt hκ hδ₂).le

/-- Maximum queue-backlog $10^{-3}$-tail quantile proxy
$\mathrm{MaxQ}(\delta) = \sqrt{\frac{\log 1000}{\kappa_\theta \delta}}$. -/
@[expose] noncomputable def maxQFromMargin (κθ δ : ℝ) : ℝ :=
  Real.sqrt (Real.log 1000 / (κθ * δ))

lemma maxQFromMargin_def (κθ δ : ℝ) :
    maxQFromMargin κθ δ = Real.sqrt (Real.log 1000 / (κθ * δ)) := rfl

/-- $99.9\text{th}$-percentile clearing-delay proxy
$p_{99.9}(\delta) = \frac{1}{\mu_{\min} \bar{x}} \sqrt{\frac{\log 1000}{\kappa_\theta \delta}}$. -/
@[expose] noncomputable def p999FromMargin (μMin xBar κθ δ : ℝ) : ℝ :=
  (1 / (μMin * xBar)) * maxQFromMargin κθ δ

lemma p999FromMargin_def (μMin xBar κθ δ : ℝ) :
    p999FromMargin μMin xBar κθ δ = (1 / (μMin * xBar)) * maxQFromMargin κθ δ := rfl

private lemma log_1000_pos : 0 < Real.log (1000 : ℝ) := Real.log_pos (by norm_num)

theorem maxQFromMargin_pos {κθ δ : ℝ} (hκ : 0 < κθ) (hδ : 0 < δ) :
    0 < maxQFromMargin κθ δ := by
  rw [maxQFromMargin_def]
  exact Real.sqrt_pos.mpr (div_pos log_1000_pos (mul_pos hκ hδ))

theorem p999FromMargin_pos {μMin xBar κθ δ : ℝ}
    (hμ : 0 < μMin) (hx : 0 < xBar) (hκ : 0 < κθ) (hδ : 0 < δ) :
    0 < p999FromMargin μMin xBar κθ δ := by
  rw [p999FromMargin_def]
  exact mul_pos (one_div_pos.mpr (mul_pos hμ hx)) (maxQFromMargin_pos hκ hδ)

/-- For $\kappa_\theta > 0$, `maxQFromMargin κθ` is strictly decreasing in the spectral margin
$\delta$ on $(0, \infty)$. -/
theorem strictAntiOn_maxQFromMargin {κθ : ℝ} (hκ : 0 < κθ) :
    StrictAntiOn (maxQFromMargin κθ) (Set.Ioi 0) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  change 0 < δ₁ at hδ₁
  change 0 < δ₂ at hδ₂
  rw [maxQFromMargin_def, maxQFromMargin_def]
  exact Real.sqrt_lt_sqrt (div_nonneg log_1000_pos.le (by positivity))
    (div_lt_div_of_pos_left log_1000_pos (mul_pos hκ hδ₁) (mul_lt_mul_of_pos_left hlt hκ))

/-- For $\mu_{\min} > 0$, $\bar{x} > 0$, and $\kappa_\theta > 0$, `p999FromMargin μMin xBar κθ` is
strictly decreasing in the spectral margin $\delta$ on $(0, \infty)$. -/
theorem strictAntiOn_p999FromMargin {μMin xBar κθ : ℝ}
    (hμ : 0 < μMin) (hx : 0 < xBar) (hκ : 0 < κθ) :
    StrictAntiOn (p999FromMargin μMin xBar κθ) (Set.Ioi 0) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  rw [p999FromMargin_def, p999FromMargin_def]
  exact mul_lt_mul_of_pos_left (strictAntiOn_maxQFromMargin hκ hδ₁ hδ₂ hlt)
    (one_div_pos.mpr (mul_pos hμ hx))

/-- For fixed positive $\mu_{\min}, \kappa_\theta, \delta > 0$, `p999FromMargin` is strictly
decreasing in the normalised mean allocation $\bar{x} > 0$. -/
theorem p999FromMargin_lt_of_xBar_lt {μMin xBar₁ xBar₂ κθ δ : ℝ}
    (hμ : 0 < μMin) (hx₁ : 0 < xBar₁) (hx : xBar₁ < xBar₂) (hκ : 0 < κθ) (hδ : 0 < δ) :
    p999FromMargin μMin xBar₂ κθ δ < p999FromMargin μMin xBar₁ κθ δ := by
  rw [p999FromMargin_def, p999FromMargin_def]
  exact mul_lt_mul_of_pos_right
    (one_div_lt_one_div_of_lt (mul_pos hμ hx₁) (mul_lt_mul_of_pos_left hx hμ))
    (maxQFromMargin_pos hκ hδ)

/-- Joint strict antitonicity of `p999FromMargin` in $(\bar{x}, \delta)$. -/
theorem p999FromMargin_lt_of_xBar_and_margin {μMin xBar₁ xBar₂ κθ δ₁ δ₂ : ℝ}
    (hμ : 0 < μMin) (hx₁ : 0 < xBar₁) (hx : xBar₁ ≤ xBar₂)
    (hκ : 0 < κθ) (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) (hstrict : xBar₁ < xBar₂ ∨ δ₁ < δ₂) :
    p999FromMargin μMin xBar₂ κθ δ₂ < p999FromMargin μMin xBar₁ κθ δ₁ := by
  have hx₂ : 0 < xBar₂ := lt_of_lt_of_le hx₁ hx
  have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hδ
  rcases hstrict with hx_lt | hδ_lt
  · exact ((strictAntiOn_p999FromMargin hμ hx₂ hκ).antitoneOn hδ₁ hδ₂ hδ).trans_lt
      (p999FromMargin_lt_of_xBar_lt hμ hx₁ hx_lt hκ hδ₁)
  · refine ((strictAntiOn_p999FromMargin hμ hx₂ hκ) hδ₁ hδ₂ hδ_lt).trans_le ?_
    rcases eq_or_lt_of_le hx with rfl | hx_lt
    · exact le_rfl
    · exact (p999FromMargin_lt_of_xBar_lt hμ hx₁ hx_lt hκ hδ₁).le

/-- In nominal-cap mode ($\gamma_{\mathrm{ref}} = \gamma_c^{\mathrm{nom}}$), whenever
$\mathrm{AUC} \le \gamma_c^{\mathrm{nom}}$ and $\gamma_c^{\mathrm{nom}} > 0$,
`meanAllocProxy auc γNom 0 = auc / γNom`. -/
theorem meanAllocProxy_nominal_eq {auc γNom : ℝ} (hγ : 0 < γNom) (hle : auc ≤ γNom) :
    meanAllocProxy auc γNom 0 = auc / γNom := by
  rw [meanAllocProxy_def, add_zero]
  exact min_eq_right ((div_le_one hγ).mpr hle)

/-- In effective-cap mode ($\gamma_{\mathrm{ref}} = \gamma_{\mathrm{eff}}$), the effective radio
cap cancels out of `meanAllocProxy`, giving $\bar{x} =
  \frac{\kappa_u \delta}{1 + \kappa_u \delta}$. -/
theorem meanAllocProxy_effective_eq {γEff κu δ : ℝ}
    (hγ : 0 < γEff) (hκ : 0 < κu) (hδ : 0 < δ) :
    meanAllocProxy (aucFromMargin γEff κu δ) γEff 0 = (κu * δ) / (1 + κu * δ) := by
  rw [meanAllocProxy_def, add_zero, aucFromMargin_of_pos hδ]
  have hcancel : (γEff * ((κu * δ) / (1 + κu * δ))) / γEff = (κu * δ) / (1 + κu * δ) := by
    field_simp [hγ.ne']
  rw [hcancel]
  exact min_eq_right
    ((div_lt_one (by positivity : 0 < 1 + κu * δ)).mpr (by linarith [mul_pos hκ hδ])).le

/-- **Exact $99.9\text{th}$-Percentile Backlog Quantile Identity**: for $\kappa_\theta > 0$ and
$\delta > 0$, evaluating the sub-Gaussian backlog CCDF proxy at `maxQFromMargin κθ δ` with unit
scale $\varsigma = 1$ yields the exact tail probability $10^{-3} = 1 / 1000$. -/
@[simp, grind =]
theorem backlogTailProxy_maxQFromMargin {κθ δ : ℝ} (hκ : 0 < κθ) (hδ : 0 < δ) :
    backlogTailProxy (κθ * δ) 1 (maxQFromMargin κθ δ) = 1 / 1000 := by
  have hprod : 0 < κθ * δ := mul_pos hκ hδ
  have hsq : (maxQFromMargin κθ δ) ^ 2 = Real.log 1000 / (κθ * δ) := by
    rw [maxQFromMargin_def]
    exact Real.sq_sqrt (div_nonneg log_1000_pos.le hprod.le)
  rw [backlogTailProxy_def, hsq, one_pow, div_one]
  have hcancel : -(κθ * δ) * (Real.log 1000 / (κθ * δ)) = -Real.log 1000 := by
    field_simp [hprod.ne']
  rw [hcancel, Real.exp_neg, Real.exp_log (by norm_num), one_div]

/-- **Exact $99.9\text{th}$-Percentile Delay Quantile Identity**: for $\mu_{\min} > 0$,
$\bar{x} > 0$, $\kappa_\theta > 0$, and $\delta > 0$, evaluating `delayTailProxy` with
`tailExponentProxy κθ δ μMin xBar` at `p999FromMargin μMin xBar κθ δ` yields the exact tail
probability $10^{-3} = 1 / 1000$. -/
@[simp, grind =]
theorem delayTailProxy_p999FromMargin {μMin xBar κθ δ : ℝ}
    (hμ : 0 < μMin) (hx : 0 < xBar) (hκ : 0 < κθ) (hδ : 0 < δ) :
    delayTailProxy (tailExponentProxy κθ δ μMin xBar)
      (p999FromMargin μMin xBar κθ δ) = 1 / 1000 := by
  have hs : 0 < μMin * xBar := mul_pos hμ hx
  have hprod : 0 < κθ * δ := mul_pos hκ hδ
  have hsq : (maxQFromMargin κθ δ) ^ 2 = Real.log 1000 / (κθ * δ) := by
    rw [maxQFromMargin_def]
    exact Real.sq_sqrt (div_nonneg log_1000_pos.le hprod.le)
  have hpsq : (p999FromMargin μMin xBar κθ δ) ^ 2 =
      (1 / (μMin * xBar)) ^ 2 * (Real.log 1000 / (κθ * δ)) := by
    rw [p999FromMargin_def, mul_pow, hsq]
  rw [delayTailProxy_def, tailExponentProxy_def, hpsq]
  have hcancel : -(κθ * δ * (μMin * xBar) ^ 2) *
      ((1 / (μMin * xBar)) ^ 2 * (Real.log 1000 / (κθ * δ))) = -Real.log 1000 := by
    field_simp [hs.ne', hprod.ne']
  rw [hcancel, Real.exp_neg, Real.exp_log (by norm_num), one_div]

/-- Larger sub-Gaussian tail exponent $\theta$ produces a strictly tighter (smaller) analytic delay
tail bound $\exp(-\theta \tau^2)$ at every positive delay threshold $\tau > 0$. -/
theorem delayTailProxy_lt_of_lt {θ₁ θ₂ τ : ℝ} (hθ : θ₁ < θ₂) (hτ : 0 < τ) :
    delayTailProxy θ₂ τ < delayTailProxy θ₁ τ := by
  rw [delayTailProxy_def, delayTailProxy_def, Real.exp_lt_exp]
  have hsq : 0 < τ ^ 2 := sq_pos_of_pos hτ
  nlinarith

/-- Joint strict monotonicity of the sub-Gaussian tail exponent proxy
$\theta = \kappa_\theta \delta (\mu_{\min} \bar{x})^2$ in $(\delta, \bar{x})$. -/
theorem tailExponentProxy_lt_of_margin_and_xBar {κθ δ₁ δ₂ μMin xBar₁ xBar₂ : ℝ}
    (hκ : 0 < κθ) (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂)
    (hμ : 0 < μMin) (hx₁ : 0 < xBar₁) (hx : xBar₁ ≤ xBar₂)
    (hstrict : δ₁ < δ₂ ∨ xBar₁ < xBar₂) :
    tailExponentProxy κθ δ₁ μMin xBar₁ < tailExponentProxy κθ δ₂ μMin xBar₂ := by
  rw [tailExponentProxy_def, tailExponentProxy_def]
  rcases hstrict with hδ_lt | hx_lt
  · exact mul_lt_mul (mul_lt_mul_of_pos_left hδ_lt hκ)
      (pow_le_pow_left₀ (mul_pos hμ hx₁).le (mul_le_mul_of_nonneg_left hx hμ.le) 2)
      (sq_pos_of_pos (mul_pos hμ hx₁)) (mul_pos hκ (hδ₁.trans hδ_lt)).le
  · exact mul_lt_mul' (mul_le_mul_of_nonneg_left hδ hκ.le)
      (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hx_lt hμ) (mul_pos hμ hx₁).le two_ne_zero)
      (sq_nonneg _) (mul_pos hκ (lt_of_lt_of_le hδ₁ hδ))

/-! ## Section 2: Figures 2–5 Ordering Laws and `match_p999_floor` Calibration -/

private lemma p999FromMargin_le_and_lt_iff {μMin x₁ x₂ κθ δ₁ δ₂ : ℝ}
    (hμ : 0 < μMin) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hκ : 0 < κθ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    (p999FromMargin μMin x₁ κθ δ₁ ≤ p999FromMargin μMin x₂ κθ δ₂ ↔
      x₂ * Real.sqrt δ₂ ≤ x₁ * Real.sqrt δ₁) ∧
    (p999FromMargin μMin x₁ κθ δ₁ < p999FromMargin μMin x₂ κθ δ₂ ↔
      x₂ * Real.sqrt δ₂ < x₁ * Real.sqrt δ₁) := by
  have hL : 0 < Real.sqrt (Real.log 1000 / κθ) / μMin :=
    div_pos (Real.sqrt_pos.mpr (div_pos log_1000_pos hκ)) hμ
  have hrew : ∀ x δ : ℝ, 0 < x → 0 < δ →
      p999FromMargin μMin x κθ δ =
        (Real.sqrt (Real.log 1000 / κθ) / μMin) / (x * Real.sqrt δ) := fun x δ hx hδ ↦ by
    rw [p999FromMargin_def, maxQFromMargin_def,
      show Real.log 1000 / (κθ * δ) = (Real.log 1000 / κθ) * δ⁻¹ by ring,
      Real.sqrt_mul (div_pos log_1000_pos hκ).le, Real.sqrt_inv]
    field_simp [hμ.ne', hx.ne', (Real.sqrt_pos.mpr hδ).ne']
  rw [hrew x₁ δ₁ hx₁ hδ₁, hrew x₂ δ₂ hx₂ hδ₂]
  have hp1 : 0 < x₁ * Real.sqrt δ₁ := mul_pos hx₁ (Real.sqrt_pos.mpr hδ₁)
  have hp2 : 0 < x₂ * Real.sqrt δ₂ := mul_pos hx₂ (Real.sqrt_pos.mpr hδ₂)
  exact ⟨div_le_div_iff_of_pos_left hL hp1 hp2, div_lt_div_iff_of_pos_left hL hp1 hp2⟩

/-- **Tail-Parity Calibration Equivalence**: for positive $\mu_{\min}, \kappa_\theta, \bar{x}_1,
\bar{x}_2, \delta_1, \delta_2 > 0$, two schedulers have identical $99.9\text{th}$-percentile delay
proxies if and only if $\bar{x}_1 \sqrt{\delta_1} = \bar{x}_2 \sqrt{\delta_2}$. -/
theorem p999FromMargin_eq_iff_xBar_mul_sqrt_eq {μMin xBar₁ xBar₂ κθ δ₁ δ₂ : ℝ}
    (hμ : 0 < μMin) (hx₁ : 0 < xBar₁) (hx₂ : 0 < xBar₂)
    (hκ : 0 < κθ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    p999FromMargin μMin xBar₁ κθ δ₁ = p999FromMargin μMin xBar₂ κθ δ₂ ↔
      xBar₁ * Real.sqrt δ₁ = xBar₂ * Real.sqrt δ₂ := by
  have h12 := (p999FromMargin_le_and_lt_iff hμ hx₁ hx₂ hκ hδ₁ hδ₂).1
  have h21 := (p999FromMargin_le_and_lt_iff hμ hx₂ hx₁ hκ hδ₂ hδ₁).1
  exact ⟨fun h ↦ le_antisymm (h21.mp h.symm.le) (h12.mp h.le),
    fun h ↦ le_antisymm (h12.mpr h.symm.le) (h21.mpr h.le)⟩

/-- **Nominal-Cap Tail-Parity Utilisation Gain (`match_p999_floor`)**: in nominal-cap mode
($\bar{x}^{(s)} = \mathrm{AUC}^{(s)} / \gamma_{\mathrm{nom}}$), whenever `NOS` has strictly larger
effective radio cap $\gamma_{\mathrm{PF}} < \gamma_{\mathrm{NOS}}$ than `PF` and satisfies
$\delta_{\mathrm{NOS}} \le \delta_{\mathrm{PF}}$ and
$p_{99.9}^{(\mathrm{NOS})} \le p_{99.9}^{(\mathrm{PF})}$, `NOS` strictly outperforms `PF` in
utilisation: $\mathrm{AUC}_{\mathrm{PF}} < \mathrm{AUC}_{\mathrm{NOS}}$. -/
theorem auc_gt_of_p999_le_of_cap_gt
    {γNom γPF γNOS κu κθ μMin δPF δNOS : ℝ}
    (hγNom : 0 < γNom) (hγPF : 0 < γPF) (hγ_lt : γPF < γNOS)
    (hκu : 0 < κu) (hκθ : 0 < κθ) (hμ : 0 < μMin)
    (hδNOS : 0 < δNOS) (hδ_le : δNOS ≤ δPF)
    (hp999 : p999FromMargin μMin (aucFromMargin γNOS κu δNOS / γNom) κθ δNOS ≤
      p999FromMargin μMin (aucFromMargin γPF κu δPF / γNom) κθ δPF) :
    aucFromMargin γPF κu δPF < aucFromMargin γNOS κu δNOS := by
  rcases eq_or_lt_of_le hδ_le with rfl | hδ_lt
  · exact aucFromMargin_lt_of_cap_lt hγ_lt hκu hδNOS
  · by_contra hle
    push Not at hle
    have hxNOS : 0 < aucFromMargin γNOS κu δNOS / γNom :=
      div_pos (aucFromMargin_pos_and_lt_cap (hγPF.trans hγ_lt) hκu hδNOS).1 hγNom
    have hlt := p999FromMargin_lt_of_xBar_and_margin hμ hxNOS
      (div_le_div_of_nonneg_right hle hγNom.le) hκθ hδNOS hδ_lt.le (Or.inr hδ_lt)
    linarith

/-- In effective-cap mode
($\bar{x}_{\mathrm{eff}}(\delta) = \frac{\kappa_u \delta}{1 + \kappa_u \delta}$),
the $99.9\text{th}$-percentile clearing delay is strictly decreasing in $\delta > 0$. -/
theorem strictAntiOn_p999_effective {μMin κu κθ : ℝ}
    (hμ : 0 < μMin) (hκu : 0 < κu) (hκθ : 0 < κθ) :
    StrictAntiOn (fun δ : ℝ ↦ p999FromMargin μMin ((κu * δ) / (1 + κu * δ)) κθ δ)
      (Set.Ioi 0) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  change 0 < δ₁ at hδ₁
  change 0 < δ₂ at hδ₂
  have hx₁ : 0 < (κu * δ₁) / (1 + κu * δ₁) := div_pos (mul_pos hκu hδ₁) (by positivity)
  have hden₁ : 0 < 1 + κu * δ₁ := by positivity
  have hden₂ : 0 < 1 + κu * δ₂ := by positivity
  have hx_lt : (κu * δ₁) / (1 + κu * δ₁) < (κu * δ₂) / (1 + κu * δ₂) := by
    rw [div_lt_div_iff₀ hden₁ hden₂]
    nlinarith
  exact p999FromMargin_lt_of_xBar_and_margin hμ hx₁ hx_lt.le hκθ hδ₁ hlt.le (Or.inl hx_lt)

/-- In effective-cap mode, two positive margins produce equal $99.9\text{th}$-percentile delay
proxies if and only if they are equal. -/
theorem p999_effective_eq_iff {μMin κu κθ δ₁ δ₂ : ℝ}
    (hμ : 0 < μMin) (hκu : 0 < κu) (hκθ : 0 < κθ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    p999FromMargin μMin ((κu * δ₁) / (1 + κu * δ₁)) κθ δ₁ =
      p999FromMargin μMin ((κu * δ₂) / (1 + κu * δ₂)) κθ δ₂ ↔ δ₁ = δ₂ :=
  ((strictAntiOn_p999_effective hμ hκu hκθ).eq_iff_eq hδ₁ hδ₂).trans eq_comm

/-- **Worst-Case `match_p999_floor` Calibration Positivity**: at the worst-case design point
(`ring8Matrix w` with $w > 0$, delay $\Delta \ge 0$), whenever $\gamma_{\mathrm{PF}} <
\gamma_{\mathrm{NOS}}$, $\Delta_{\mathrm{DU}}^{(\mathrm{NOS})} \le
\Delta_{\mathrm{DU}}^{(\mathrm{PF})}$, and $\delta_{\mathrm{NOS}} > 0$ achieves exact
$p_{99.9}$-parity with `PF`
($\delta_{\mathrm{PF}} = k_\star(\Delta + \Delta_{\mathrm{DU}}^{(\mathrm{PF})})$),
we have $\delta_{\mathrm{NOS}} < \delta_{\mathrm{PF}}$ and strictly positive coupling gain
`calibratedGain (kStarEnvelope k0 τCtrl (Δ + ΔduNOS)) δNOS 1 (ring8Matrix w) > 0`. -/
theorem calibratedGain_pos_of_p999_parity
    {k0 τCtrl Δ ΔduNOS ΔduPF w γNom γPF γNOS κu κθ μMin δNOS : ℝ}
    (hk0 : 0 < k0) (hτ : 0 < τCtrl) (hΔ : 0 ≤ Δ)
    (hduNOS : 0 ≤ ΔduNOS) (hdu_le : ΔduNOS ≤ ΔduPF) (hw : 0 < w)
    (hγNom : 0 < γNom) (hγPF : 0 < γPF) (hγ_lt : γPF < γNOS)
    (hκu : 0 < κu) (hκθ : 0 < κθ) (hμ : 0 < μMin)
    (hp999 : p999FromMargin μMin (aucFromMargin γNOS κu δNOS / γNom) κθ δNOS =
      p999FromMargin μMin
        (aucFromMargin γPF κu (kStarEnvelope k0 τCtrl (Δ + ΔduPF)) / γNom)
        κθ (kStarEnvelope k0 τCtrl (Δ + ΔduPF))) :
    δNOS < kStarEnvelope k0 τCtrl (Δ + ΔduPF) ∧
      0 < calibratedGain (kStarEnvelope k0 τCtrl (Δ + ΔduNOS)) δNOS 1 (ring8Matrix w) := by
  set δPF : ℝ := kStarEnvelope k0 τCtrl (Δ + ΔduPF)
  have hδPF : 0 < δPF := kStarEnvelope_pos hk0 τCtrl (Δ + ΔduPF)
  have hlt_PF : δNOS < δPF := by
    by_contra hle
    push Not at hle
    have hxPF : 0 < aucFromMargin γPF κu δPF / γNom :=
      div_pos (aucFromMargin_pos_and_lt_cap hγPF hκu hδPF).1 hγNom
    have hx_lt : aucFromMargin γPF κu δPF / γNom < aucFromMargin γNOS κu δNOS / γNom :=
      div_lt_div_of_pos_right
        (aucFromMargin_lt_of_cap_and_margin hγPF hγ_lt.le hκu hδPF hle (Or.inl hγ_lt)) hγNom
    have hp_lt := p999FromMargin_lt_of_xBar_and_margin hμ hxPF hx_lt.le hκθ hδPF hle (Or.inl hx_lt)
    linarith
  have hPF_le_NOS : δPF ≤ kStarEnvelope k0 τCtrl (Δ + ΔduNOS) :=
    (strictAntiOn_kStarEnvelope hk0 hτ).antitoneOn
      (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have hρ : 0 < (ring8Matrix w).realSpectralRadius := by
    rw [realSpectralRadius_ring8Matrix hw.le]
    linarith
  exact ⟨hlt_PF, calibratedGain_pos (hlt_PF.trans_le hPF_le_NOS) zero_lt_one hρ⟩

/-- **Floored Calibration Ordering Across Schedulers (Figures 2–5)**: when `NOS` and `PF` share
equal effective delay ($\delta_{\mathrm{NOS}} = \delta_{\mathrm{PF}}$ under the non-negative gain
floor $g = 0$) while `BP` has strictly smaller effective margin
($0 < \delta_{\mathrm{BP}} < \delta_{\mathrm{PF}}$) and DU compute headroom orders effective radio
caps $0 < \gamma_{\mathrm{BP}} < \gamma_{\mathrm{PF}} < \gamma_{\mathrm{NOS}}$, the nominal-cap
metrics satisfy all four ordering laws shown in Figures 2–5:
$\mathrm{AUC}_{\mathrm{BP}} < \mathrm{AUC}_{\mathrm{PF}} < \mathrm{AUC}_{\mathrm{NOS}}$,
$\mathrm{MaxQ}_{\mathrm{NOS}} = \mathrm{MaxQ}_{\mathrm{PF}} < \mathrm{MaxQ}_{\mathrm{BP}}$,
$p_{99.9}^{(\mathrm{NOS})} < p_{99.9}^{(\mathrm{PF})} < p_{99.9}^{(\mathrm{BP})}$, and
$\theta_{\mathrm{BP}} < \theta_{\mathrm{PF}} < \theta_{\mathrm{NOS}}$. -/
theorem scheduler_ordering_under_floor_calibration
    {γNom γBP γPF γNOS κu κθ μMin δBP δPF : ℝ}
    (hγNom : 0 < γNom) (hγBP : 0 < γBP) (hγ_BP_PF : γBP < γPF) (hγ_PF_NOS : γPF < γNOS)
    (hκu : 0 < κu) (hκθ : 0 < κθ) (hμ : 0 < μMin)
    (hδBP : 0 < δBP) (hδ_BP_PF : δBP < δPF) :
    let aucBP := aucFromMargin γBP κu δBP
    let aucPF := aucFromMargin γPF κu δPF
    let aucNOS := aucFromMargin γNOS κu δPF
    let xBP := aucBP / γNom
    let xPF := aucPF / γNom
    let xNOS := aucNOS / γNom
    (aucBP < aucPF ∧ aucPF < aucNOS) ∧
    (maxQFromMargin κθ δPF < maxQFromMargin κθ δBP) ∧
    (p999FromMargin μMin xNOS κθ δPF < p999FromMargin μMin xPF κθ δPF ∧
      p999FromMargin μMin xPF κθ δPF < p999FromMargin μMin xBP κθ δBP) ∧
    (tailExponentProxy κθ δBP μMin xBP < tailExponentProxy κθ δPF μMin xPF ∧
      tailExponentProxy κθ δPF μMin xPF < tailExponentProxy κθ δPF μMin xNOS) := by
  have hγPF : 0 < γPF := hγBP.trans hγ_BP_PF
  have hγNOS : 0 < γNOS := hγPF.trans hγ_PF_NOS
  have hδPF : 0 < δPF := hδBP.trans hδ_BP_PF
  have haucBP_PF : aucFromMargin γBP κu δBP < aucFromMargin γPF κu δPF :=
    aucFromMargin_lt_of_cap_and_margin hγBP hγ_BP_PF.le hκu hδBP hδ_BP_PF.le (Or.inl hγ_BP_PF)
  have haucPF_NOS : aucFromMargin γPF κu δPF < aucFromMargin γNOS κu δPF :=
    aucFromMargin_lt_of_cap_lt hγ_PF_NOS hκu hδPF
  have hxBP : 0 < aucFromMargin γBP κu δBP / γNom :=
    div_pos (aucFromMargin_pos_and_lt_cap hγBP hκu hδBP).1 hγNom
  have hxPF : 0 < aucFromMargin γPF κu δPF / γNom :=
    div_pos (aucFromMargin_pos_and_lt_cap hγPF hκu hδPF).1 hγNom
  have hxBP_PF := div_lt_div_of_pos_right haucBP_PF hγNom
  have hxPF_NOS := div_lt_div_of_pos_right haucPF_NOS hγNom
  exact ⟨⟨haucBP_PF, haucPF_NOS⟩, strictAntiOn_maxQFromMargin hκθ hδBP hδPF hδ_BP_PF,
    ⟨p999FromMargin_lt_of_xBar_lt hμ hxPF hxPF_NOS hκθ hδPF,
      p999FromMargin_lt_of_xBar_and_margin hμ hxBP hxBP_PF.le hκθ hδBP hδ_BP_PF.le
        (Or.inl hxBP_PF)⟩,
    ⟨tailExponentProxy_lt_of_margin_and_xBar hκθ hδBP hδ_BP_PF.le hμ hxBP hxBP_PF.le
        (Or.inl hδ_BP_PF),
      tailExponentProxy_lt_of_margin_and_xBar hκθ hδPF le_rfl hμ hxPF hxPF_NOS.le
        (Or.inr hxPF_NOS)⟩⟩

/-- **Delay-Sweep Monotonicity (Figures 2–5 across $\Delta \in \{5, 12, 20\}\,\text{ms}$)**:
as increasing control delay reduces the positive spectral margin ($0 < \delta_2 < \delta_1$) at
fixed effective radio cap $\gamma_{\mathrm{eff}} > 0$ and reference cap $\gamma_{\mathrm{nom}} > 0$,
$\mathrm{AUC}$ strictly decreases while $\mathrm{MaxQ}$, $p_{99.9}$, and delay-tail probabilities
strictly increase. -/
theorem delay_sweep_monotonicity
    {γNom γEff κu κθ μMin δ₁ δ₂ : ℝ}
    (hγNom : 0 < γNom) (hγEff : 0 < γEff) (hκu : 0 < κu) (hκθ : 0 < κθ) (hμ : 0 < μMin)
    (hδ₂ : 0 < δ₂) (hδ : δ₂ < δ₁) :
    let auc₁ := aucFromMargin γEff κu δ₁
    let auc₂ := aucFromMargin γEff κu δ₂
    let x₁ := auc₁ / γNom
    let x₂ := auc₂ / γNom
    auc₂ < auc₁ ∧
    maxQFromMargin κθ δ₁ < maxQFromMargin κθ δ₂ ∧
    p999FromMargin μMin x₁ κθ δ₁ < p999FromMargin μMin x₂ κθ δ₂ ∧
    tailExponentProxy κθ δ₂ μMin x₂ < tailExponentProxy κθ δ₁ μMin x₁ := by
  have hδ₁ : 0 < δ₁ := hδ₂.trans hδ
  have hauc := strictMonoOn_aucFromMargin hγEff hκu hδ₂ hδ₁ hδ
  have hx₂ : 0 < aucFromMargin γEff κu δ₂ / γNom :=
    div_pos (aucFromMargin_pos_and_lt_cap hγEff hκu hδ₂).1 hγNom
  have hx := div_lt_div_of_pos_right hauc hγNom
  exact ⟨hauc, strictAntiOn_maxQFromMargin hκθ hδ₂ hδ₁ hδ,
    p999FromMargin_lt_of_xBar_and_margin hμ hx₂ hx.le hκθ hδ₂ hδ.le (Or.inl hx),
    tailExponentProxy_lt_of_margin_and_xBar hκθ hδ₂ hδ.le hμ hx₂ hx.le (Or.inl hδ)⟩

/-- **Worst-Case Single-Gain Calibration Domination**: when a single coupling gain $g \ge 0$ is
fixed at the worst spectral radius (`ring8Matrix w`) and maximum delay $\Delta_{\max}$, the
resulting NOS spectral margin at any topology $W$ with $\rho(W) \le \rho(\mathrm{ring8}(w))$
(including `pair2`, `line4`, and `ring8`) and any delay $\Delta \in [0, \Delta_{\max}]$ is at least
the worst-case calibrated margin:
$\delta_{\mathrm{NOS}}(W, \Delta) \ge \delta_{\mathrm{NOS}}(\mathrm{ring8}(w), \Delta_{\max})$. -/
theorem worstCaseCalibratedMargin_ge {N : ℕ} {k0 τCtrl Δ Δmax g H w : ℝ}
    {W : Matrix (Fin N) (Fin N) ℝ}
    (hk0 : 0 < k0) (hτ : 0 < τCtrl) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ Δmax)
    (hg : 0 ≤ g) (hH : 0 ≤ H)
    (hρ : W.realSpectralRadius ≤ (ring8Matrix w).realSpectralRadius) :
    spectralMargin (kStarEnvelope k0 τCtrl Δmax) g H (ring8Matrix w) ≤
      spectralMargin (kStarEnvelope k0 τCtrl Δ) g H W := by
  rw [spectralMargin_def, spectralMargin_def]
  have hk_le := (strictAntiOn_kStarEnvelope hk0 hτ).antitoneOn hΔ0 (hΔ0.trans hΔ) hΔ
  have hfb_le : perronFeedbackGain g H W ≤ perronFeedbackGain g H (ring8Matrix w) := by
    rw [perronFeedbackGain_def, perronFeedbackGain_def]
    exact mul_le_mul_of_nonneg_left hρ (mul_nonneg hg hH)
  linarith

/-- **Existence of Worst-Case `match_p999_floor` Calibration Margin and Coupling Gain**:
at the worst-case `ring8` topology with edge weight $w > 0$ and delay $\Delta_{\max} \ge 0$,
whenever $\gamma_{\mathrm{PF}} < \gamma_{\mathrm{NOS}}$ and
$\Delta_{\mathrm{DU}}^{(\mathrm{NOS})} \le \Delta_{\mathrm{DU}}^{(\mathrm{PF})}$, there exist a
strictly positive NOS spectral margin $\delta_{\mathrm{NOS}} \in (0, \delta_{\mathrm{PF}})$ and a
strictly positive single coupling gain $g > 0$ achieving exact $p_{99.9}$-parity between `NOS`
and `PF`. -/
theorem exists_p999_parity_margin_and_calibratedGain
    {k0 τCtrl Δmax ΔduNOS ΔduPF w γNom γPF γNOS κu κθ μMin : ℝ}
    (hk0 : 0 < k0) (hτ : 0 < τCtrl) (hΔ : 0 ≤ Δmax)
    (hduNOS : 0 ≤ ΔduNOS) (hdu_le : ΔduNOS ≤ ΔduPF) (hw : 0 < w)
    (hγNom : 0 < γNom) (hγPF : 0 < γPF) (hγ_lt : γPF < γNOS)
    (hκu : 0 < κu) (hκθ : 0 < κθ) (hμ : 0 < μMin) :
    ∃ δNOS > 0, ∃ g > 0,
      δNOS < kStarEnvelope k0 τCtrl (Δmax + ΔduPF) ∧
      g = calibratedGain (kStarEnvelope k0 τCtrl (Δmax + ΔduNOS)) δNOS 1 (ring8Matrix w) ∧
      spectralMargin (kStarEnvelope k0 τCtrl (Δmax + ΔduNOS)) g 1 (ring8Matrix w) = δNOS ∧
      p999FromMargin μMin (aucFromMargin γNOS κu δNOS / γNom) κθ δNOS =
        p999FromMargin μMin
          (aucFromMargin γPF κu (kStarEnvelope k0 τCtrl (Δmax + ΔduPF)) / γNom)
          κθ (kStarEnvelope k0 τCtrl (Δmax + ΔduPF)) := by
  set δPF : ℝ := kStarEnvelope k0 τCtrl (Δmax + ΔduPF)
  have hδPF_pos : 0 < δPF := kStarEnvelope_pos hk0 τCtrl (Δmax + ΔduPF)
  have hγNOS : 0 < γNOS := hγPF.trans hγ_lt
  let f : ℝ → ℝ := fun δ ↦ ((γNOS * ((κu * δ) / (1 + κu * δ))) / γNom) * Real.sqrt δ
  have hf_cont : ContinuousOn f (Set.Icc 0 δPF) := by
    refine ContinuousOn.mul ?_ Real.continuous_sqrt.continuousOn
    refine ContinuousOn.div_const (ContinuousOn.mul continuousOn_const ?_) γNom
    exact ContinuousOn.div (continuousOn_const.mul continuousOn_id)
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (fun δ hδ ↦ (by nlinarith [hδ.1] : 0 < 1 + κu * δ).ne')
  have hf0 : f 0 = 0 := by simp [f]
  have hfPF : f δPF = (aucFromMargin γNOS κu δPF / γNom) * Real.sqrt δPF := by
    simp [f, aucFromMargin_of_pos hδPF_pos]
  set target : ℝ := (aucFromMargin γPF κu δPF / γNom) * Real.sqrt δPF
  have htarget_pos : 0 < target := mul_pos
    (div_pos (aucFromMargin_pos_and_lt_cap hγPF hκu hδPF_pos).1 hγNom) (Real.sqrt_pos.mpr hδPF_pos)
  have htarget_lt : target < f δPF := by
    rw [hfPF]
    exact mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right (aucFromMargin_lt_of_cap_lt hγ_lt hκu hδPF_pos) hγNom)
      (Real.sqrt_pos.mpr hδPF_pos)
  obtain ⟨δNOS, hδNOS_mem, hδNOS_eq⟩ :=
    intermediate_value_Icc hδPF_pos.le hf_cont ⟨by linarith, htarget_lt.le⟩
  have hδNOS_pos : 0 < δNOS := by
    rcases eq_or_lt_of_le hδNOS_mem.1 with h0 | hpos
    · rw [← h0, hf0] at hδNOS_eq; linarith
    · exact hpos
  have hmul_sqrt :
      (aucFromMargin γNOS κu δNOS / γNom) * Real.sqrt δNOS =
        (aucFromMargin γPF κu δPF / γNom) * Real.sqrt δPF := by
    have hfNOS : f δNOS = (aucFromMargin γNOS κu δNOS / γNom) * Real.sqrt δNOS := by
      simp [f, aucFromMargin_of_pos hδNOS_pos]
    rw [← hfNOS, hδNOS_eq]
  have hxNOS_pos : 0 < aucFromMargin γNOS κu δNOS / γNom :=
    div_pos (aucFromMargin_pos_and_lt_cap hγNOS hκu hδNOS_pos).1 hγNom
  have hxPF_pos : 0 < aucFromMargin γPF κu δPF / γNom :=
    div_pos (aucFromMargin_pos_and_lt_cap hγPF hκu hδPF_pos).1 hγNom
  have hp999 := (p999FromMargin_eq_iff_xBar_mul_sqrt_eq
    hμ hxNOS_pos hxPF_pos hκθ hδNOS_pos hδPF_pos).mpr hmul_sqrt
  obtain ⟨hlt_PF, hg_pos⟩ := calibratedGain_pos_of_p999_parity
    hk0 hτ hΔ hduNOS hdu_le hw hγNom hγPF hγ_lt hκu hκθ hμ hp999
  set g : ℝ := calibratedGain (kStarEnvelope k0 τCtrl (Δmax + ΔduNOS)) δNOS 1 (ring8Matrix w)
  have hρ_ne : (ring8Matrix w).realSpectralRadius ≠ 0 := by
    rw [realSpectralRadius_ring8Matrix hw.le]; linarith
  exact ⟨δNOS, hδNOS_pos, g, hg_pos, hlt_PF, rfl,
    spectralMargin_calibratedGain (kStarEnvelope k0 τCtrl (Δmax + ΔduNOS)) δNOS
      one_ne_zero hρ_ne, hp999⟩

private lemma poly_cube_div_quad {a b C κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (hba : b ≤ a) :
    b ^ 3 / (C + κ ^ 2 * b ^ 2) ≤ a ^ 3 / (C + κ ^ 2 * a ^ 2) ∧
      (b < a → b ^ 3 / (C + κ ^ 2 * b ^ 2) < a ^ 3 / (C + κ ^ 2 * a ^ 2)) := by
  have hda : 0 < C + κ ^ 2 * a ^ 2 := by positivity
  have hdb : 0 < C + κ ^ 2 * b ^ 2 := by positivity
  have hpoly : a ^ 3 * (C + κ ^ 2 * b ^ 2) - b ^ 3 * (C + κ ^ 2 * a ^ 2) =
      (a - b) * (C * (a ^ 2 + a * b + b ^ 2) + κ ^ 2 * a ^ 2 * b ^ 2) := by ring
  have hfac : 0 < C * (a ^ 2 + a * b + b ^ 2) + κ ^ 2 * a ^ 2 * b ^ 2 := by positivity
  exact ⟨(div_le_div_iff₀ hdb hda).mpr (by nlinarith), fun hlt ↦
    (div_lt_div_iff₀ hdb hda).mpr (by nlinarith)⟩

private lemma xBar_mul_sqrt_calibrated_mono
    {γNom γPF γNOS κu δPF_star δNOS_star δPF : ℝ}
    (hγNom : 0 < γNom) (hγPF : 0 < γPF) (hγNOS : 0 < γNOS) (hκu : 0 < κu)
    (hδNOS_star : 0 < δNOS_star) (hδ_star_lt : δNOS_star < δPF_star)
    (hδPF_ge : δPF_star ≤ δPF)
    (h_eq :
      (aucFromMargin γNOS κu δNOS_star / γNom) * Real.sqrt δNOS_star =
        (aucFromMargin γPF κu δPF_star / γNom) * Real.sqrt δPF_star) :
    let δNOS_ring := δPF - (δPF_star - δNOS_star)
    (aucFromMargin γPF κu δPF / γNom) * Real.sqrt δPF ≤
      (aucFromMargin γNOS κu δNOS_ring / γNom) * Real.sqrt δNOS_ring ∧
    (δPF_star < δPF →
      (aucFromMargin γPF κu δPF / γNom) * Real.sqrt δPF <
        (aucFromMargin γNOS κu δNOS_ring / γNom) * Real.sqrt δNOS_ring) := by
  intro δNOS_ring
  have hδPF_star : 0 < δPF_star := hδNOS_star.trans hδ_star_lt
  have hδPF : 0 < δPF := hδPF_star.trans_le hδPF_ge
  have hδNOS_ring : 0 < δNOS_ring := by dsimp [δNOS_ring]; linarith
  rw [aucFromMargin_of_pos hδNOS_star, aucFromMargin_of_pos hδPF_star] at h_eq
  rw [aucFromMargin_of_pos hδPF, aucFromMargin_of_pos hδNOS_ring]
  have hkγ : 0 < κu / γNom := div_pos hκu hγNom
  have hP_star_pos : 0 < δPF_star * Real.sqrt δPF_star / (1 + κu * δPF_star) := by positivity
  have h_rat :
      γNOS * (δNOS_star * Real.sqrt δNOS_star / (1 + κu * δNOS_star)) =
        γPF * (δPF_star * Real.sqrt δPF_star / (1 + κu * δPF_star)) := by
    have h1 : (κu / γNom) * (γNOS * (δNOS_star * Real.sqrt δNOS_star / (1 + κu * δNOS_star))) =
        (κu / γNom) * (γPF * (δPF_star * Real.sqrt δPF_star / (1 + κu * δPF_star))) := by
      calc _ = (γNOS * (κu * δNOS_star / (1 + κu * δNOS_star)) / γNom) * Real.sqrt δNOS_star := by
            ring
        _ = (γPF * (κu * δPF_star / (1 + κu * δPF_star)) / γNom) * Real.sqrt δPF_star := h_eq
        _ = _ := by ring
    exact mul_left_cancel₀ hkγ.ne' h1
  have hγPF_eq : γPF =
      (γNOS / (δPF_star * Real.sqrt δPF_star / (1 + κu * δPF_star))) *
        (δNOS_star * Real.sqrt δNOS_star / (1 + κu * δNOS_star)) := by
    have hswap : (γNOS / (δPF_star * Real.sqrt δPF_star / (1 + κu * δPF_star))) *
          (δNOS_star * Real.sqrt δNOS_star / (1 + κu * δNOS_star)) =
        (γNOS * (δNOS_star * Real.sqrt δNOS_star / (1 + κu * δNOS_star))) /
          (δPF_star * Real.sqrt δPF_star / (1 + κu * δPF_star)) := by ring
    rw [hswap, h_rat]; field_simp [hP_star_pos.ne']
  have hscale_pos : 0 < γNOS / (δPF_star * Real.sqrt δPF_star / (1 + κu * δPF_star)) :=
    div_pos hγNOS hP_star_pos
  have hC_pos : 0 < 1 + κu * (δPF + δNOS_star) := by positivity
  set a : ℝ := Real.sqrt (δNOS_ring * δPF_star)
  set b : ℝ := Real.sqrt (δNOS_star * δPF)
  set C : ℝ := 1 + κu * (δPF + δNOS_star)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (mul_pos hδNOS_ring hδPF_star)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (mul_pos hδNOS_star hδPF)
  have hcube : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      u * Real.sqrt u * (v * Real.sqrt v) = Real.sqrt (u * v) ^ 3 := fun u v hu hv ↦ by
    have hsq : Real.sqrt (u * v) ^ 2 = u * v := Real.sq_sqrt (mul_nonneg hu hv)
    calc u * Real.sqrt u * (v * Real.sqrt v) = (u * v) * (Real.sqrt u * Real.sqrt v) := by ring
      _ = Real.sqrt (u * v) ^ 2 * Real.sqrt (u * v) := by rw [hsq, Real.sqrt_mul hu]
      _ = Real.sqrt (u * v) ^ 3 := by ring
  have hdenA : (1 + κu * δNOS_ring) * (1 + κu * δPF_star) = C + κu ^ 2 * a ^ 2 := by
    dsimp [a, C, δNOS_ring]; rw [Real.sq_sqrt (mul_pos hδNOS_ring hδPF_star).le]; ring
  have hdenB : (1 + κu * δNOS_star) * (1 + κu * δPF) = C + κu ^ 2 * b ^ 2 := by
    dsimp [b, C]; rw [Real.sq_sqrt (mul_pos hδNOS_star hδPF).le]; ring
  have h_lhs_eq : (γPF * ((κu * δPF) / (1 + κu * δPF)) / γNom) * Real.sqrt δPF =
      (κu / γNom) * (γNOS / (δPF_star * Real.sqrt δPF_star / (1 + κu * δPF_star))) *
        (b ^ 3 / (C + κu ^ 2 * b ^ 2)) := by
    have hNP : (δNOS_star * Real.sqrt δNOS_star / (1 + κu * δNOS_star)) *
        (δPF * Real.sqrt δPF / (1 + κu * δPF)) = b ^ 3 / (C + κu ^ 2 * b ^ 2) := by
      rw [div_mul_div_comm, hdenB, hcube δNOS_star δPF hδNOS_star.le hδPF.le]
    rw [hγPF_eq, ← hNP]; ring
  have h_rhs_eq : (γNOS * ((κu * δNOS_ring) / (1 + κu * δNOS_ring)) / γNom) * Real.sqrt δNOS_ring =
      (κu / γNom) * (γNOS / (δPF_star * Real.sqrt δPF_star / (1 + κu * δPF_star))) *
        (a ^ 3 / (C + κu ^ 2 * a ^ 2)) := by
    have hNP : (δNOS_ring * Real.sqrt δNOS_ring / (1 + κu * δNOS_ring)) *
        (δPF_star * Real.sqrt δPF_star / (1 + κu * δPF_star)) = a ^ 3 / (C + κu ^ 2 * a ^ 2) := by
      rw [div_mul_div_comm, hdenA, hcube δNOS_ring δPF_star hδNOS_ring.le hδPF_star.le]
    rw [← hNP]; field_simp [hP_star_pos.ne']
  rw [h_lhs_eq, h_rhs_eq]
  have hBA_diff : δNOS_ring * δPF_star - δNOS_star * δPF =
      (δPF_star - δNOS_star) * (δPF - δPF_star) := by dsimp [δNOS_ring]; ring
  obtain ⟨hcore_le, hcore_lt⟩ :=
    poly_cube_div_quad ha_pos hb_pos hC_pos (Real.sqrt_le_sqrt (by nlinarith))
  refine ⟨mul_le_mul_of_nonneg_left hcore_le (mul_nonneg hkγ.le hscale_pos.le), fun hlt ↦ ?_⟩
  exact mul_lt_mul_of_pos_left
    (hcore_lt (Real.sqrt_lt_sqrt (mul_pos hδNOS_star hδPF).le (by nlinarith)))
    (mul_pos hkγ hscale_pos)

/-- **Cross-Topology and Delay-Sweep Ordering Under Single-Gain `match_p999_floor` Calibration**:
when a single coupling gain $g$ is fixed once at $(\mathrm{ring8}(w), \Delta_{\max})$ by exact
$p_{99.9}$-parity with `PF` ($\delta_{\mathrm{NOS}}^* \in (0, k_\star(\Delta_{\max}))$), reusing
$g$ across any topology $W$ with $0 \le \rho(W) \le \rho(\mathrm{ring8}(w))$ (`pair2`, `line4`,
`ring8`) and any $\Delta \in [0, \Delta_{\max}]$ preserves stability margins
($0 < \delta_{\mathrm{BP}} \le \delta_{\mathrm{PF}}$ strict for $\Delta > 0$,
$0 < \delta_{\mathrm{NOS}} \le \delta_{\mathrm{PF}}$ strict for $\rho(W) > 0$),
$\mathrm{AUC}_{\mathrm{BP}} < \mathrm{AUC}_{\mathrm{PF}} < \mathrm{AUC}_{\mathrm{NOS}}$,
$p_{99.9}^{(\mathrm{NOS})} \le p_{99.9}^{(\mathrm{PF})} < p_{99.9}^{(\mathrm{BP})}$, and
$\theta_{\mathrm{BP}} < \theta_{\mathrm{PF}} \le \theta_{\mathrm{NOS}}$ (with strict `NOS`/`PF`
inequalities whenever $\Delta < \Delta_{\max}$ or $\rho(W) < \rho(\mathrm{ring8}(w))$). -/
theorem calibrated_scheduler_ordering
    {N : ℕ} {k0 τCtrl Δmax Δ w γNom γBP γPF γNOS κu κθ μMin φObs δNOS_star g : ℝ}
    {W : Matrix (Fin N) (Fin N) ℝ}
    (hk0 : 0 < k0) (hτ : 0 < τCtrl) (hΔmax : 0 ≤ Δmax) (hw : 0 < w)
    (hγNom : 0 < γNom) (hγBP : 0 < γBP) (hγ_BP_PF : γBP < γPF) (hγ_PF_NOS : γPF < γNOS)
    (hκu : 0 < κu) (hκθ : 0 < κθ) (hμ : 0 < μMin) (hφ : 0 < φObs)
    (hδNOS_star : 0 < δNOS_star)
    (hp999_star :
      p999FromMargin μMin (aucFromMargin γNOS κu δNOS_star / γNom) κθ δNOS_star =
        p999FromMargin μMin
          (aucFromMargin γPF κu (kStarEnvelope k0 τCtrl Δmax) / γNom)
          κθ (kStarEnvelope k0 τCtrl Δmax))
    (hg_eq : g = calibratedGain (kStarEnvelope k0 τCtrl Δmax) δNOS_star 1 (ring8Matrix w))
    (hW0 : 0 ≤ W.realSpectralRadius)
    (hW_le : W.realSpectralRadius ≤ (ring8Matrix w).realSpectralRadius)
    (hΔ0 : 0 ≤ Δ) (hΔ_le : Δ ≤ Δmax) :
    let δNOS := spectralMargin (kStarEnvelope k0 τCtrl Δ) g 1 W
    let δPF := kStarEnvelope k0 τCtrl Δ
    let δBP := kStarEnvelope k0 τCtrl (Δ + φObs * Δ)
    let aucBP := aucFromMargin γBP κu δBP
    let aucPF := aucFromMargin γPF κu δPF
    let aucNOS := aucFromMargin γNOS κu δNOS
    let xBP := aucBP / γNom
    let xPF := aucPF / γNom
    let xNOS := aucNOS / γNom
    (0 < δBP ∧ δBP ≤ δPF ∧ (0 < Δ → δBP < δPF) ∧
      0 < δNOS ∧ δNOS ≤ δPF ∧ (0 < W.realSpectralRadius → δNOS < δPF)) ∧
    (aucBP < aucPF ∧ aucPF < aucNOS) ∧
    (p999FromMargin μMin xNOS κθ δNOS ≤ p999FromMargin μMin xPF κθ δPF ∧
      ((Δ < Δmax ∨ W.realSpectralRadius < (ring8Matrix w).realSpectralRadius) →
        p999FromMargin μMin xNOS κθ δNOS < p999FromMargin μMin xPF κθ δPF) ∧
      p999FromMargin μMin xPF κθ δPF < p999FromMargin μMin xBP κθ δBP) ∧
    (tailExponentProxy κθ δBP μMin xBP < tailExponentProxy κθ δPF μMin xPF ∧
      tailExponentProxy κθ δPF μMin xPF ≤ tailExponentProxy κθ δNOS μMin xNOS ∧
      ((Δ < Δmax ∨ W.realSpectralRadius < (ring8Matrix w).realSpectralRadius) →
        tailExponentProxy κθ δPF μMin xPF < tailExponentProxy κθ δNOS μMin xNOS)) := by
  intro δNOS δPF δBP aucBP aucPF aucNOS xBP xPF xNOS
  have hγPF : 0 < γPF := hγBP.trans hγ_BP_PF
  have hγNOS : 0 < γNOS := hγPF.trans hγ_PF_NOS
  set δPF_star : ℝ := kStarEnvelope k0 τCtrl Δmax
  have hδPF_star : 0 < δPF_star := kStarEnvelope_pos hk0 τCtrl Δmax
  have hp999_star' :
      p999FromMargin μMin (aucFromMargin γNOS κu δNOS_star / γNom) κθ δNOS_star =
        p999FromMargin μMin (aucFromMargin γPF κu δPF_star / γNom) κθ δPF_star := by
    simpa [δPF_star] using hp999_star
  obtain ⟨hδ_star_lt_raw, hg_pos_raw⟩ := calibratedGain_pos_of_p999_parity
    hk0 hτ hΔmax le_rfl le_rfl hw hγNom hγPF hγ_PF_NOS hκu hκθ hμ (by simpa using hp999_star')
  have hδ_star_lt : δNOS_star < δPF_star := by simpa [δPF_star] using hδ_star_lt_raw
  have hg_pos : 0 < g := by simpa [hg_eq, δPF_star] using hg_pos_raw
  have hρ_ring_ne : (ring8Matrix w).realSpectralRadius ≠ 0 := by
    rw [realSpectralRadius_ring8Matrix hw.le]; linarith
  have hmargin_star : spectralMargin δPF_star g 1 (ring8Matrix w) = δNOS_star := by
    rw [hg_eq]; exact spectralMargin_calibratedGain δPF_star δNOS_star one_ne_zero hρ_ring_ne
  have hδBP_pos : 0 < δBP := kStarEnvelope_pos hk0 τCtrl (Δ + φObs * Δ)
  have hδPF_pos : 0 < δPF := kStarEnvelope_pos hk0 τCtrl Δ
  have hδBP_le_PF : δBP ≤ δPF := (strictAntiOn_kStarEnvelope hk0 hτ).antitoneOn
    hΔ0 (show 0 ≤ Δ + φObs * Δ by nlinarith) (show Δ ≤ Δ + φObs * Δ by nlinarith)
  have hδBP_lt_PF : 0 < Δ → δBP < δPF := fun hΔ_pos ↦ strictAntiOn_kStarEnvelope hk0 hτ
    hΔ0 (show 0 ≤ Δ + φObs * Δ by nlinarith) (show Δ < Δ + φObs * Δ by nlinarith)
  have hδNOS_ge_star : δNOS_star ≤ δNOS := by
    rw [← hmargin_star]
    exact worstCaseCalibratedMargin_ge hk0 hτ hΔ0 hΔ_le hg_pos.le zero_le_one hW_le
  have hδNOS_pos : 0 < δNOS := lt_of_lt_of_le hδNOS_star hδNOS_ge_star
  have hδNOS_le_PF : δNOS ≤ δPF := by
    dsimp [δNOS]; rw [spectralMargin_def, perronFeedbackGain_def]
    linarith [mul_nonneg hg_pos.le (mul_nonneg zero_le_one hW0)]
  have hδNOS_lt_PF : 0 < W.realSpectralRadius → δNOS < δPF := fun hW_pos ↦ by
    dsimp [δNOS]; rw [spectralMargin_def, perronFeedbackGain_def]
    linarith [mul_pos hg_pos (mul_pos zero_lt_one hW_pos)]
  have haucBP_PF : aucBP < aucPF := aucFromMargin_lt_of_cap_and_margin
    hγBP hγ_BP_PF.le hκu hδBP_pos hδBP_le_PF (Or.inl hγ_BP_PF)
  have hmul_star_eq := (p999FromMargin_eq_iff_xBar_mul_sqrt_eq hμ
    (div_pos (aucFromMargin_pos_and_lt_cap hγNOS hκu hδNOS_star).1 hγNom)
    (div_pos (aucFromMargin_pos_and_lt_cap hγPF hκu hδPF_star).1 hγNom)
    hκθ hδNOS_star hδPF_star).mp hp999_star'
  set δNOS_ring : ℝ := spectralMargin δPF g 1 (ring8Matrix w)
  have hδNOS_ring_eq : δNOS_ring = δPF - (δPF_star - δNOS_star) := by
    have h1 : δNOS_star = δPF_star - g * 1 * (ring8Matrix w).realSpectralRadius := by
      rw [← hmargin_star, spectralMargin_def, perronFeedbackGain_def]
    dsimp [δNOS_ring]; rw [spectralMargin_def, perronFeedbackGain_def]; linarith
  have hδPF_star_le : δPF_star ≤ δPF :=
    (strictAntiOn_kStarEnvelope hk0 hτ).antitoneOn hΔ0 hΔmax hΔ_le
  have hδNOS_ring_pos : 0 < δNOS_ring := by rw [hδNOS_ring_eq]; linarith
  have hδNOS_ring_le : δNOS_ring ≤ δNOS := by
    dsimp [δNOS_ring, δNOS]
    rw [spectralMargin_def, spectralMargin_def, perronFeedbackGain_def, perronFeedbackGain_def]
    linarith [mul_le_mul_of_nonneg_left hW_le (mul_nonneg hg_pos.le zero_le_one)]
  have hδNOS_ring_lt : W.realSpectralRadius < (ring8Matrix w).realSpectralRadius →
      δNOS_ring < δNOS := fun hlt ↦ by
    dsimp [δNOS_ring, δNOS]
    rw [spectralMargin_def, spectralMargin_def, perronFeedbackGain_def, perronFeedbackGain_def]
    linarith [mul_lt_mul_of_pos_left hlt (mul_pos hg_pos zero_lt_one)]
  obtain ⟨hmul_ring_le, hmul_ring_lt⟩ := xBar_mul_sqrt_calibrated_mono hγNom hγPF hγNOS hκu
    hδNOS_star hδ_star_lt hδPF_star_le hmul_star_eq
  rw [← hδNOS_ring_eq] at hmul_ring_le hmul_ring_lt
  have hxPF_pos : 0 < xPF := div_pos (aucFromMargin_pos_and_lt_cap hγPF hκu hδPF_pos).1 hγNom
  have hxNOS_pos : 0 < xNOS := div_pos (aucFromMargin_pos_and_lt_cap hγNOS hκu hδNOS_pos).1 hγNom
  have hxNOS_ring_pos : 0 < aucFromMargin γNOS κu δNOS_ring / γNom :=
    div_pos (aucFromMargin_pos_and_lt_cap hγNOS hκu hδNOS_ring_pos).1 hγNom
  obtain ⟨hring_le_iff, hring_lt_iff⟩ := p999FromMargin_le_and_lt_iff
    hμ hxNOS_ring_pos hxPF_pos hκθ hδNOS_ring_pos hδPF_pos
  have hp999_W_of_lt : δNOS_ring < δNOS →
      p999FromMargin μMin xNOS κθ δNOS <
        p999FromMargin μMin (aucFromMargin γNOS κu δNOS_ring / γNom) κθ δNOS_ring := fun hlt ↦ by
    have hx_lt := div_lt_div_of_pos_right
      (strictMonoOn_aucFromMargin hγNOS hκu hδNOS_ring_pos hδNOS_pos hlt) hγNom
    exact p999FromMargin_lt_of_xBar_and_margin hμ hxNOS_ring_pos hx_lt.le
      hκθ hδNOS_ring_pos hlt.le (Or.inl hx_lt)
  have hp999_W_le :
      p999FromMargin μMin xNOS κθ δNOS ≤
        p999FromMargin μMin (aucFromMargin γNOS κu δNOS_ring / γNom) κθ δNOS_ring := by
    rcases eq_or_lt_of_le hδNOS_ring_le with heq | hlt
    · simp [xNOS, aucNOS, heq]
    · exact (hp999_W_of_lt hlt).le
  have hp999_NOS_le_PF := hp999_W_le.trans (hring_le_iff.mpr hmul_ring_le)
  have hp999_NOS_lt_PF :
      (Δ < Δmax ∨ W.realSpectralRadius < (ring8Matrix w).realSpectralRadius) →
        p999FromMargin μMin xNOS κθ δNOS < p999FromMargin μMin xPF κθ δPF := by
    rintro (hΔ_lt | hW_lt)
    · exact lt_of_le_of_lt hp999_W_le (hring_lt_iff.mpr
        (hmul_ring_lt (strictAntiOn_kStarEnvelope hk0 hτ hΔ0 hΔmax hΔ_lt)))
    · exact lt_of_lt_of_le (hp999_W_of_lt (hδNOS_ring_lt hW_lt)) (hring_le_iff.mpr hmul_ring_le)
  have hxBP_pos : 0 < xBP := div_pos (aucFromMargin_pos_and_lt_cap hγBP hκu hδBP_pos).1 hγNom
  have hxBP_PF : xBP < xPF := div_lt_div_of_pos_right haucBP_PF hγNom
  have htheta_eq : ∀ x δ : ℝ, 0 < δ →
      tailExponentProxy κθ δ μMin x = κθ * μMin ^ 2 * (x * Real.sqrt δ) ^ 2 := fun x δ hδ ↦ by
    rw [tailExponentProxy_def, mul_pow, mul_pow, Real.sq_sqrt hδ.le]; ring
  obtain ⟨h_le_iff, h_lt_iff⟩ :=
    p999FromMargin_le_and_lt_iff hμ hxNOS_pos hxPF_pos hκθ hδNOS_pos hδPF_pos
  refine ⟨⟨hδBP_pos, hδBP_le_PF, hδBP_lt_PF, hδNOS_pos, hδNOS_le_PF, hδNOS_lt_PF⟩,
    ⟨haucBP_PF, auc_gt_of_p999_le_of_cap_gt
      hγNom hγPF hγ_PF_NOS hκu hκθ hμ hδNOS_pos hδNOS_le_PF hp999_NOS_le_PF⟩,
    ⟨hp999_NOS_le_PF, hp999_NOS_lt_PF, p999FromMargin_lt_of_xBar_and_margin
      hμ hxBP_pos hxBP_PF.le hκθ hδBP_pos hδBP_le_PF (Or.inl hxBP_PF)⟩,
    ⟨tailExponentProxy_lt_of_margin_and_xBar hκθ hδBP_pos hδBP_le_PF
      hμ hxBP_pos hxBP_PF.le (Or.inr hxBP_PF), ?_, fun hstrict ↦ ?_⟩⟩
  · rw [htheta_eq xPF δPF hδPF_pos, htheta_eq xNOS δNOS hδNOS_pos]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_pos hxPF_pos (Real.sqrt_pos.mpr hδPF_pos)).le
      (h_le_iff.mp hp999_NOS_le_PF) 2) (by positivity)
  · rw [htheta_eq xPF δPF hδPF_pos, htheta_eq xNOS δNOS hδNOS_pos]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (h_lt_iff.mp (hp999_NOS_lt_PF hstrict))
      (mul_pos hxPF_pos (Real.sqrt_pos.mpr hδPF_pos)).le two_ne_zero) (by positivity)

end Papers.arxiv_2510_11291
