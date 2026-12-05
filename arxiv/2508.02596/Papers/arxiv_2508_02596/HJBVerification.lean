module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Biffis, Cristina Di Girolami,
   Salvatore Federico, Fausto Gozzi, "High risk aversion Merton's problem without transversality
   conditions", arXiv:2508.02596, https://arxiv.org/abs/2508.02596. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02596.HJBSupersolution

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# HJB Subsolution Verification and Value Constant (`arXiv:2508.02596`, Propositions 3.3–3.4)

Formalizes the classical HJB subsolution half and full verification of Proposition 3.3
(`\label{SolvesHJB}`) together with Proposition 3.4 (`\label{expression a}`, `\eqref{Equa}`) in
Subsection 3.3 (`\label{sec:HJB}`):
1. `valueFunction_hjb_subsolution`: via the $C^2$ cubic test function
   $\varphi(y) = V(y) + |y - x|^3$ (`\eqref{pops}`), stopped Itô formula on $[0, \tau^h_{c,\pi}]$
   where $\tau^h_{c,\pi} = \inf\{s \ge 0 : |X_s - x| \ge \varepsilon\} \wedge h$, and the exit-time
   lower bound `\eqref{lastIneq1}`–`\eqref{lastIneq2}`.
2. `valueFunction_solvesHJB` (Proposition 3.3 `\label{SolvesHJB}`): `valueReal ℱ W P p` is a
   classical solution of `\eqref{HJB3}` on `(0, ∞)`.
3. `valueConstant_eq` (Proposition 3.4 `\label{expression a}`, `\eqref{Equa}`):
   $$a = \left(\frac{\rho - (1 - \gamma)\left(r + \frac{\lambda^2}{2\gamma}\right)}
     {\gamma}\right)^{-\gamma}.$$

## Main declarations

* `Papers.«arxiv-2508.02596».valueFunction_hjb_subsolution`
* `Papers.«arxiv-2508.02596».valueFunction_solvesHJB`
* `Papers.«arxiv-2508.02596».valueFunction_solvesHJBMerton3`
* `Papers.«arxiv-2508.02596».hjb_nonuniqueness`
* `Papers.«arxiv-2508.02596».valueConstant_eq`

## Source correspondence

* `2025-07-31_FINAL2.tex` (`arXiv:2508.02596`, Subsection 3.3):
  * Proposition 3.3 (`\label{SolvesHJB}`): `valueFunction_hjb_subsolution`,
    `valueFunction_solvesHJB`, `valueFunction_solvesHJBMerton3`.
  * Proposition 3.4 (`\label{expression a}`, `\eqref{Equa}`): `valueConstant_eq`.
  * Remark 3.5 (`\label{rm:uniq}`): `hjb_nonuniqueness`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2508_02596

section PrivateHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private def subsolCubicPerturb (x y : ℝ) : ℝ :=
  |y - x| ^ 3

private lemma subsolCubicPerturb_self (x : ℝ) : subsolCubicPerturb x x = 0 := by
  simp [subsolCubicPerturb]

private lemma subsolCubicPerturb_nonneg (x y : ℝ) : 0 ≤ subsolCubicPerturb x y :=
  pow_nonneg (abs_nonneg _) 3

private lemma hasDerivAt_subsolCubicPerturb (x y : ℝ) :
    HasDerivAt (subsolCubicPerturb x) (3 * (y - x) * |y - x|) y := by
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hev : subsolCubicPerturb x =ᶠ[𝓝 y] fun z : ℝ ↦ (x - z) ^ 3 := by
      filter_upwards [Iio_mem_nhds hlt] with z (hz : z < x)
      simp only [subsolCubicPerturb, abs_of_neg (sub_neg.mpr hz), neg_sub]
    have hd : HasDerivAt (fun z : ℝ ↦ (x - z) ^ 3) (3 * (x - y) ^ 2 * (-1)) y :=
      (((hasDerivAt_const y x).fun_sub (hasDerivAt_id y)).fun_pow 3).congr_deriv
        (by simp only [id_eq]; norm_num)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg (sub_neg.mpr hlt)]
    ring
  · simp only [sub_self, mul_zero, zero_mul]
    rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun z : ℝ ↦ ‖slope (subsolCubicPerturb y) y z‖) =
        fun z : ℝ ↦ |z - y| ^ 2 := by
      ext z
      by_cases hzy : z = y
      · subst hzy; simp
      · have hne : z - y ≠ 0 := sub_ne_zero.mpr hzy
        rw [slope_def_field, subsolCubicPerturb_self, sub_zero, Real.norm_eq_abs, abs_div,
          subsolCubicPerturb, abs_pow, abs_abs]
        field_simp [abs_ne_zero.mpr hne]
    rw [hnorm]
    have hlim : Tendsto (fun z : ℝ ↦ |z - y| ^ 2) (𝓝[≠] y) (𝓝 (|y - y| ^ 2)) :=
      ((continuous_abs.comp (continuous_id.sub continuous_const)).pow
        2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hlim
  · have hev : subsolCubicPerturb x =ᶠ[𝓝 y] fun z : ℝ ↦ (z - x) ^ 3 := by
      filter_upwards [Ioi_mem_nhds hgt] with z (hz : x < z)
      simp only [subsolCubicPerturb, abs_of_pos (sub_pos.mpr hz)]
    have hd : HasDerivAt (fun z : ℝ ↦ (z - x) ^ 3) (3 * (y - x) ^ 2 * 1) y :=
      (((hasDerivAt_id y).fun_sub (hasDerivAt_const y x)).fun_pow 3).congr_deriv
        (by simp only [id_eq]; norm_num)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos (sub_pos.mpr hgt)]
    ring

private lemma deriv_subsolCubicPerturb (x : ℝ) :
    deriv (subsolCubicPerturb x) = fun y : ℝ ↦ 3 * (y - x) * |y - x| :=
  funext fun y ↦ (hasDerivAt_subsolCubicPerturb x y).deriv

private lemma hasDerivAt_deriv_subsolCubicPerturb (x y : ℝ) :
    HasDerivAt (deriv (subsolCubicPerturb x)) (6 * |y - x|) y := by
  rw [deriv_subsolCubicPerturb]
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hev : (fun z : ℝ ↦ 3 * (z - x) * |z - x|) =ᶠ[𝓝 y]
        fun z : ℝ ↦ 3 * (z - x) * (x - z) := by
      filter_upwards [Iio_mem_nhds hlt] with z (hz : z < x)
      simp only [abs_of_neg (sub_neg.mpr hz), neg_sub]
    have hd : HasDerivAt (fun z : ℝ ↦ 3 * (z - x) * (x - z))
        (3 * 1 * (x - y) + 3 * (y - x) * (-1)) y :=
      (((hasDerivAt_const y (3 : ℝ)).fun_mul
        ((hasDerivAt_id y).fun_sub (hasDerivAt_const y x))).fun_mul
        ((hasDerivAt_const y x).fun_sub (hasDerivAt_id y))).congr_deriv
        (by simp only [id_eq]; ring)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg (sub_neg.mpr hlt)]
    ring
  · simp only [sub_self, abs_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun z : ℝ ↦ ‖slope (fun w : ℝ ↦ 3 * (w - y) * |w - y|) y z‖) =
        fun z : ℝ ↦ 3 * |z - y| := by
      ext z
      by_cases hzy : z = y
      · subst hzy; simp
      · have hne : z - y ≠ 0 := sub_ne_zero.mpr hzy
        rw [slope_def_field]
        simp only [sub_self, mul_zero, zero_mul, sub_zero, Real.norm_eq_abs, abs_div, abs_mul]
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_abs]
        field_simp [abs_ne_zero.mpr hne]
    rw [hnorm]
    have hlim : Tendsto (fun z : ℝ ↦ 3 * |z - y|) (𝓝[≠] y) (𝓝 (3 * |y - y|)) :=
      (continuous_const.mul
        (continuous_abs.comp (continuous_id.sub continuous_const))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    simpa using hlim
  · have hev : (fun z : ℝ ↦ 3 * (z - x) * |z - x|) =ᶠ[𝓝 y]
        fun z : ℝ ↦ 3 * (z - x) * (z - x) := by
      filter_upwards [Ioi_mem_nhds hgt] with z (hz : x < z)
      simp only [abs_of_pos (sub_pos.mpr hz)]
    have hd : HasDerivAt (fun z : ℝ ↦ 3 * (z - x) * (z - x))
        (3 * 1 * (y - x) + 3 * (y - x) * 1) y :=
      (((hasDerivAt_const y (3 : ℝ)).fun_mul
        ((hasDerivAt_id y).fun_sub (hasDerivAt_const y x))).fun_mul
        ((hasDerivAt_id y).fun_sub (hasDerivAt_const y x))).congr_deriv
        (by simp only [id_eq]; ring)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos (sub_pos.mpr hgt)]
    ring

private lemma deriv_deriv_subsolCubicPerturb (x : ℝ) :
    deriv (deriv (subsolCubicPerturb x)) = fun y : ℝ ↦ 6 * |y - x| :=
  funext fun y ↦ (hasDerivAt_deriv_subsolCubicPerturb x y).deriv

private lemma contDiff_subsolCubicPerturb (x : ℝ) : ContDiff ℝ 2 (subsolCubicPerturb x) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_subsolCubicPerturb x y).differentiableAt, by simp, ?_⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_deriv_subsolCubicPerturb x y).differentiableAt, by simp, ?_⟩
  rw [Nat.cast_zero, contDiff_zero, deriv_deriv_subsolCubicPerturb]
  exact continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))

private lemma hamiltonianCV_ennreal_bound {r σ lam ρ γ x p P v δ : ℝ}
    (hσ : 0 < σ) (hγ : 1 < γ) (hp : 0 < p) (hP : P < 0)
    (hhjb : δ + hamiltonianMax r lam γ x p P ≤ ρ * v) (c π : ℝ) :
    ENNReal.ofReal δ ≤
      ENNReal.ofReal (ρ * v - (r * x * p + π * σ * lam * p +
        (1 / 2) * π ^ 2 * σ ^ 2 * P - c * p)) +
      crraNegDisutility γ c := by
  by_cases hc : c ≤ 0
  · rw [crraNegDisutility_def, ite_eq_left hc, add_top]
    exact le_top
  · push Not at hc
    rw [crraNegDisutility_of_pos hc]
    have hcv := hamiltonianCV_le_hamiltonianMax r σ lam γ x p P c π hσ hγ hp hP hc
    rw [hamiltonianCV_def] at hcv
    have h1γ : 0 < γ - 1 := by linarith
    have h1γ' : 1 - γ ≠ 0 := by linarith
    have hneg_eq : -(c ^ (1 - γ) / (1 - γ)) = c ^ (1 - γ) / (γ - 1) := by
      field_simp [h1γ.ne', h1γ']
      ring
    have hreal : δ ≤ (ρ * v - (r * x * p + π * σ * lam * p +
        (1 / 2) * π ^ 2 * σ ^ 2 * P - c * p)) + c ^ (1 - γ) / (γ - 1) := by
      linarith
    exact (ENNReal.ofReal_le_ofReal hreal).trans ENNReal.ofReal_add_le

private lemma exitTimeBall_weighted_ge {X : ℝ≥0 → Ω → ℝ} {x ε δ : ℝ} {h : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun t ↦ X t ω)) (h0 : X 0 ω = x) (hε : 0 < ε) (hδ : 0 < δ)
    (hh0 : 0 < h) (hh1 : (h : ℝ) < 1) :
    min δ (ε ^ 3) * (h : ℝ) ≤
      δ * ((exitTimeBall X x ε h ω).untopA : ℝ) +
        |X (exitTimeBall X x ε h ω).untopA ω - x| ^ 3 := by
  have hfin : exitTimeBall X x ε h ω ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (exitTimeBall_le_horizon X x ε h ω) (WithTop.coe_lt_top h))
  let u : ℝ≥0 := (exitTimeBall X x ε h ω).untopA
  have hu_coe : (u : WithTop ℝ≥0) = exitTimeBall X x ε h ω := by
    dsimp only [u]
    rw [WithTop.untopA_eq_untop hfin, WithTop.coe_untop]
  rcases lt_or_eq_of_le (exitTimeBall_le_horizon X x ε h ω) with hlt | heq
  · rw [exitTimeBall_def] at hlt
    have hhit_lt : hittingAfter X (Ioo (x - ε) (x + ε))ᶜ 0 ω < (h : WithTop ℝ≥0) :=
      (min_lt_iff.mp hlt).resolve_right (lt_irrefl _)
    have hhit_eq : hittingAfter X (Ioo (x - ε) (x + ε))ᶜ 0 ω = (u : WithTop ℝ≥0) := by
      rw [hu_coe, exitTimeBall_def]
      exact (min_eq_left hhit_lt.le).symm
    have hhit_ne : hittingAfter X (Ioo (x - ε) (x + ε))ᶜ 0 ω ≠ ⊤ := by
      rw [hhit_eq]; exact WithTop.coe_ne_top
    obtain ⟨v, hv_eq, _, hv_mem⟩ :=
      isOpen_Ioo.isClosed_compl.exists_hittingAfter_eq hc hhit_ne
    have huv : u = v := WithTop.coe_inj.mp (hhit_eq.symm.trans hv_eq)
    have hmem_icc : X u ω ∈ Icc (x - ε) (x + ε) :=
      exitTimeBall_mem_Icc hc h0 hε hh0 hu_coe.le
    have hnot_ioo : X u ω ∉ Ioo (x - ε) (x + ε) := huv ▸ hv_mem
    have habs : |X u ω - x| = ε := by
      rw [mem_Icc] at hmem_icc
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hnot_ioo
      rcases hnot_ioo with hle | hge
      · have heq' : X u ω = x - ε := le_antisymm hle hmem_icc.1
        rw [heq', sub_sub_cancel_left, abs_neg, abs_of_pos hε]
      · have heq' : X u ω = x + ε := le_antisymm hmem_icc.2 hge
        rw [heq', add_sub_cancel_left, abs_of_pos hε]
    have h1 : min δ (ε ^ 3) * (h : ℝ) ≤ ε ^ 3 := by
      calc min δ (ε ^ 3) * (h : ℝ)
          ≤ ε ^ 3 * 1 := mul_le_mul (min_le_right _ _) hh1.le (NNReal.coe_nonneg h) (by positivity)
        _ = ε ^ 3 := mul_one _
    have h2 : 0 ≤ δ * (u : ℝ) := mul_nonneg hδ.le u.coe_nonneg
    rw [habs]
    linarith
  · have huh : u = h := WithTop.coe_inj.mp (hu_coe.trans heq)
    have h1 : min δ (ε ^ 3) * (h : ℝ) ≤ δ * (u : ℝ) := by
      rw [huh]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (NNReal.coe_nonneg h)
    have h2 : 0 ≤ |X u ω - x| ^ 3 := pow_nonneg (abs_nonneg _) 3
    linarith

end PrivateHelpers

/-! ### Proposition 3.3 (`\label{SolvesHJB}`) and Proposition 3.4 (`\label{expression a}`) -/

section MainTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Proposition 3.3 (`\label{SolvesHJB}`, subsolution part)**: `valueReal ℱ W P p` is a
classical subsolution of `\eqref{HJB3}` on `(0, ∞)`, proved via `\eqref{DPP}`
(`dynamicProgrammingPrinciple`) and the cubic perturbation
$\varphi(y) = V(y) + |y - x|^3$ (`\eqref{pops}`). -/
theorem valueFunction_hjb_subsolution {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [ℱ.IsComplete P]
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (p : MertonParams) :
    IsHJBSubsolution p.r p.lam p.ρ p.γ (valueReal ℱ W P p) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let a : ℝ := valueConstant ℱ W P p
  have ha : 0 < a := valueConstant_pos hW hcW hWp p
  let V : ℝ → ℝ := valueReal ℱ W P p
  refine ⟨contDiffOn_powerValueReal p.hγ, fun x hx ↦ ?_⟩
  let p₁ : ℝ := deriv V x
  let p₂ : ℝ := deriv (deriv V) x
  have hp₁ : 0 < p₁ := by
    change 0 < deriv (powerValueReal p.γ a) x
    rw [deriv_powerValueReal p.hγ hx]
    exact mul_pos ha (Real.rpow_pos_of_pos hx _)
  have hp₂ : p₂ < 0 := by
    change deriv (deriv (powerValueReal p.γ a)) x < 0
    rw [deriv_deriv_powerValueReal p.hγ hx]
    have hpos : 0 < a * p.γ * x ^ (-p.γ - 1) :=
      mul_pos (mul_pos ha (by linarith [p.hγ])) (Real.rpow_pos_of_pos hx _)
    linarith
  refine ⟨hp₁, hp₂, ?_⟩
  by_contra hnot
  push Not at hnot
  let δ : ℝ := (p.ρ * V x - hamiltonianMax p.r p.lam p.γ x p₁ p₂) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hnot)
  have hV_eq : V = powerValueReal p.γ a := rfl
  let φ : ℝ → ℝ := fun y ↦ V y + subsolCubicPerturb x y
  have hV_c2 : ContDiffOn ℝ 2 V (Ioi 0) := contDiffOn_powerValueReal p.hγ
  have hV_meas : Measurable V :=
    (measurable_const.mul (measurable_id.pow_const (1 - p.γ))).div_const (1 - p.γ)
  have hφ_c2 : ContDiffOn ℝ 2 φ (Ioi 0) :=
    hV_c2.add (contDiff_subsolCubicPerturb x).contDiffOn
  have hφ_meas : Measurable φ :=
    hV_meas.add (contDiff_subsolCubicPerturb x).continuous.measurable
  have hφ_x : φ x = V x := by simp [φ, subsolCubicPerturb_self]
  have hdφ_eq : ∀ {y : ℝ}, 0 < y → deriv φ y = deriv V y + 3 * (y - x) * |y - x| := by
    intro y hy
    change deriv (fun z ↦ V z + subsolCubicPerturb x z) y = _
    rw [hV_eq, deriv_powerValueReal p.hγ hy]
    exact ((hasDerivAt_powerValueReal (a := a) p.hγ hy).fun_add
      (hasDerivAt_subsolCubicPerturb x y)).deriv
  have hd2φ_eq : ∀ {y : ℝ}, 0 < y → deriv (deriv φ) y = deriv (deriv V) y + 6 * |y - x| := by
    intro y hy
    have hd1_sub : deriv (subsolCubicPerturb x) = fun z : ℝ ↦ 3 * (z - x) * |z - x| :=
      funext fun z ↦ (hasDerivAt_subsolCubicPerturb x z).deriv
    have hev : deriv φ =ᶠ[𝓝 y] fun z : ℝ ↦ deriv (powerValueReal p.γ a) z +
        deriv (subsolCubicPerturb x) z := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      rw [hdφ_eq hz, hV_eq, hd1_sub]
    rw [hev.deriv_eq, hV_eq, deriv_deriv_powerValueReal p.hγ hy]
    exact ((hasDerivAt_deriv_powerValueReal (a := a) p.hγ hy).fun_add
      (hasDerivAt_deriv_subsolCubicPerturb x y)).deriv
  have hdφ_x : deriv φ x = p₁ := by simp [hdφ_eq hx, p₁]
  have hd2φ_x : deriv (deriv φ) x = p₂ := by simp [hd2φ_eq hx, p₂]
  let g_sub : ℝ → ℝ := fun y ↦
    p.ρ * φ y - hamiltonianMax p.r p.lam p.γ y (deriv φ y) (deriv (deriv φ) y)
  have hφ_contOn : ContinuousOn φ (Ioi 0) := hφ_c2.continuousOn
  have hd1_contOn : ContinuousOn (deriv φ) (Ioi 0) :=
    hφ_c2.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hd2_contOn : ContinuousOn (deriv (deriv φ)) (Ioi 0) := by
    have hc1 : ContDiffOn ℝ 1 (deriv φ) (Ioi 0) := by
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hφ_c2
      exact hφ_c2.2.2
    exact hc1.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hφ_at : ContinuousAt φ x := hφ_contOn.continuousAt (Ioi_mem_nhds hx)
  have hd1_at : ContinuousAt (deriv φ) x := hd1_contOn.continuousAt (Ioi_mem_nhds hx)
  have hd2_at : ContinuousAt (deriv (deriv φ)) x := hd2_contOn.continuousAt (Ioi_mem_nhds hx)
  have hg_cont : ContinuousAt g_sub x := by
    have hpow_at : ContinuousAt (fun y : ℝ ↦ (deriv φ y) ^ ((p.γ - 1) / p.γ)) x :=
      (Real.continuousAt_rpow_const (deriv φ x) ((p.γ - 1) / p.γ)
        (Or.inl (by rw [hdφ_x]; exact hp₁.ne'))).comp hd1_at
    have hdiv_at : ContinuousAt
        (fun y : ℝ ↦ (deriv φ y) ^ 2 / deriv (deriv φ) y) x :=
      (hd1_at.pow 2).div hd2_at (by rw [hd2φ_x]; exact hp₂.ne)
    dsimp only [g_sub]
    simp only [hamiltonianMax_def]
    fun_prop
  have hgx : g_sub x = 2 * δ := by
    dsimp only [g_sub, δ]
    rw [hφ_x, hdφ_x, hd2φ_x]
    ring
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hg_cont δ hδ
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp hd1_at (p₁ / 2) (half_pos hp₁)
  obtain ⟨r₃, hr₃_pos, hr₃⟩ :=
    Metric.continuousAt_iff.mp hd2_at ((-p₂) / 2) (half_pos (neg_pos.mpr hp₂))
  let ε : ℝ := min (min (r₁ / 2) (r₂ / 2)) (min (r₃ / 2) (x / 2))
  have hε_pos : 0 < ε :=
    lt_min (lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)) (lt_min (half_pos hr₃_pos) (half_pos hx))
  have hε_lt_x : ε < x := by
    have : ε ≤ x / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hicc_sub : Icc (x - ε) (x + ε) ⊆ Ioi 0 := fun y hy ↦
    lt_of_lt_of_le (sub_pos.mpr hε_lt_x) hy.1
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ_contOn.mono hicc_sub)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd1_contOn.mono hicc_sub)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd2_contOn.mono hicc_sub)
  have hball_props : ∀ y ∈ Icc (x - ε) (x + ε),
      0 < deriv φ y ∧ deriv (deriv φ) y < 0 ∧
        δ + hamiltonianMax p.r p.lam p.γ y (deriv φ y) (deriv (deriv φ) y) ≤ p.ρ * φ y := by
    intro y hy
    have hdist_y : |y - x| ≤ ε := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hd1_r : dist y x < r₂ := by
      rw [Real.dist_eq]
      have : ε ≤ r₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hd2_r : dist y x < r₃ := by
      rw [Real.dist_eq]
      have : ε ≤ r₃ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hg_r : dist y x < r₁ := by
      rw [Real.dist_eq]
      have : ε ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have h1 := hr₂ hd1_r
    rw [Real.dist_eq, hdφ_x, abs_lt] at h1
    have h2 := hr₃ hd2_r
    rw [Real.dist_eq, hd2φ_x, abs_lt] at h2
    have h3 := hr₁ hg_r
    rw [Real.dist_eq, hgx, abs_lt] at h3
    dsimp only [g_sub] at h3
    exact ⟨by linarith [h1.1], by linarith [h2.2], by linarith [h3.1]⟩
  let h : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hh0 : 0 < h := by
    change (0 : ℝ) < 1 / 2
    norm_num
  have hh1 : (h : ℝ) < 1 := by
    change (1 / 2 : ℝ) < 1
    norm_num
  let τ_fam : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → Ω → WithTop ℝ≥0 :=
    fun _ _ X ↦ exitTimeBall (contMod X x) x ε h
  have hdpp_eq := dynamicProgrammingPrinciple hW hcW hWp p hx hh0 τ_fam (fun _ _ X _ _ hX _ ↦
    ⟨exitTimeBall_isStoppingTime
      (contMod_adapted (fun t ↦ (hX.2.isStronglyPredictable_X.stronglyAdapted t).measurable)
        hX.2.ae_continuous_X x)
      (contMod_continuous X x) x ε h, exitTimeBall_le_horizon (contMod X x) x ε h⟩)
  let c_const : ℝ := Real.exp (-|p.ρ| * (h : ℝ)) * (min δ (ε ^ 3) * (h : ℝ))
  have hc_const_pos : 0 < c_const := by
    have : 0 < min δ (ε ^ 3) := lt_min hδ (pow_pos hε_pos 3)
    positivity
  have h_all_adm : ∀ (c π X : ℝ≥0 → Ω → ℝ)
      (_ : IsLocL1Control ℱ P c) (hπ : IsLocL2Control ℱ P π)
      (hX : IsWealthProcess ℱ W P p.r p.σ p.lam x c π X)
      (_ : ∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω),
      ENNReal.ofReal c_const + ENNReal.ofReal (-V x) ≤
        ∫⁻ ω,
          ((∫⁻ s in stoppingHorizonSet (τ_fam c π X ω),
            ENNReal.ofReal (Real.exp (-p.ρ * (s : ℝ))) * crraNegDisutility p.γ (c s ω)
            ∂nnvolume) +
          ENNReal.ofReal (Real.exp (-p.ρ * ((τ_fam c π X ω).untopA : ℝ))) *
            valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ
              (stoppedValue X (τ_fam c π X) ω)) ∂P := by
    intro c π X hc hπ hX _
    let τ : Ω → WithTop ℝ≥0 := τ_fam c π X
    have hτ_st : IsStoppingTime ℱ τ :=
      exitTimeBall_isStoppingTime
        (contMod_adapted (fun t ↦ (hX.2.isStronglyPredictable_X.stronglyAdapted t).measurable)
          hX.2.ae_continuous_X x)
        (contMod_continuous X x) x ε h
    have hτ_le : ∀ ω, τ ω ≤ (h : WithTop ℝ≥0) := exitTimeBall_le_horizon (contMod X x) x ε h
    have hX_mem : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → X s ω ∈ Icc (x - ε) (x + ε) := by
      filter_upwards [contMod_ae_eq hX.2.ae_continuous_X x, hX.1] with ω hmod h0 s hs
      have hXcont0 : contMod X x 0 ω = x := by rw [hmod 0, h0]
      have hmem := exitTimeBall_mem_Icc (contMod_continuous X x ω) hXcont0 hε_pos hh0 hs
      rwa [hmod s] at hmem
    obtain ⟨H, hH_bi, hito⟩ :=
      ito_stopped_discount_identity hε_lt_x hX hπ hτ_st hτ_le hφ_c2 hφ_meas hX_mem
    obtain ⟨hH_int, hH_zero⟩ := integrable_and_integral_localItoIntegral_eq_zero hW hcW hH_bi h
    let A : Ω → ℝ := fun ω ↦ -V x - hW.localItoIntegral H h ω
    let B : Ω → ℝ := fun ω ↦ Real.exp (-p.ρ * ((τ ω).untopA : ℝ)) * (-V (stoppedValue X τ ω))
    let C : Ω → ℝ := fun ω ↦
      Real.exp (-p.ρ * ((τ ω).untopA : ℝ)) * subsolCubicPerturb x (stoppedValue X τ ω)
    let D_sub : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ s in stoppingHorizonSet (τ ω),
      ENNReal.ofReal (Real.exp (-p.ρ * (s : ℝ)) * δ) ∂nnvolume
    let E : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ s in stoppingHorizonSet (τ ω),
      ENNReal.ofReal (Real.exp (-p.ρ * (s : ℝ))) * crraNegDisutility p.γ (c s ω) ∂nnvolume
    have hA_int : Integrable A P := (integrable_const (-V x)).sub hH_int
    have hA_max_int : Integrable (fun ω ↦ max (A ω) 0) P := hA_int.sup (integrable_const 0)
    have hA_neg_max_int : Integrable (fun ω ↦ max (-A ω) 0) P :=
      hA_int.neg.sup (integrable_const 0)
    have hA_split : ∫ ω, max (A ω) 0 ∂P = -V x + ∫ ω, max (-A ω) 0 ∂P := by
      have hpt : ∀ ω, max (A ω) 0 = A ω + max (-A ω) 0 := fun ω ↦ by
        rcases le_total (A ω) 0 with hA_le | hA_ge
        · rw [max_eq_right hA_le, max_eq_left (neg_nonneg.mpr hA_le)]
          ring
        · rw [max_eq_left hA_ge, max_eq_right (neg_nonpos.mpr hA_ge)]
          ring
      rw [integral_congr_ae (.of_forall hpt), integral_add hA_int hA_neg_max_int]
      have hA_ev : ∫ ω, A ω ∂P = -V x := by
        dsimp only [A]
        rw [integral_sub (integrable_const (-V x)) hH_int, hH_zero, sub_zero,
          integral_const, probReal_univ, one_smul]
      rw [hA_ev]
    have hπ2_prod_int : Integrable (fun p_pair : ℝ≥0 × Ω ↦ (π p_pair.1 p_pair.2) ^ 2)
        ((timeMeasure h).prod P) := by
      rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc]
      have h1 := (hπ.memLp h).integrable_norm_rpow (by norm_num) (by norm_num)
      exact h1.congr (.of_forall fun p_pair ↦ by
        simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two]
        exact sq_abs (π p_pair.1 p_pair.2))
    have hae_main : ∀ᵐ ω ∂P,
        ENNReal.ofReal c_const + ENNReal.ofReal (max (A ω) 0) ≤
          (E ω + ENNReal.ofReal (B ω)) + ENNReal.ofReal (max (-A ω) 0) := by
      filter_upwards [hito, hX_mem, contMod_ae_eq hX.2.ae_continuous_X x, hX.1,
        (hc.2.2 h).prod_left_ae, hπ2_prod_int.prod_left_ae] with
        ω hω_ito hω_mem hmod h0 hc_int_h hπ2_int_h
      by_cases hE_top : E ω = ⊤
      · rw [hE_top, top_add, top_add]
        exact le_top
      · have hfin : τ ω ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (hτ_le ω) (WithTop.coe_lt_top h))
        have hle_self : (((τ ω).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := by
          rw [WithTop.untopA_eq_untop hfin, WithTop.coe_untop]
        have hmem_stop : stoppedValue X τ ω ∈ Icc (x - ε) (x + ε) := hω_mem (τ ω).untopA hle_self
        have hV_nonpos : V (stoppedValue X τ ω) ≤ 0 :=
          (valueReal_neg hW hcW hWp p (lt_of_lt_of_le (sub_pos.mpr hε_lt_x) hmem_stop.1)).le
        have hB_nn : 0 ≤ B ω := mul_nonneg (Real.exp_pos _).le (neg_nonneg.mpr hV_nonpos)
        have hC_nn : 0 ≤ C ω :=
          mul_nonneg (Real.exp_pos _).le (subsolCubicPerturb_nonneg x (stoppedValue X τ ω))
        let f_neg : ℝ≥0 → ℝ := fun s ↦
          Real.exp (-p.ρ * (s : ℝ)) *
            (p.ρ * φ (X s ω) -
              (deriv φ (X s ω) * (p.r * X s ω + p.σ * p.lam * π s ω - c s ω) +
                (1 / 2) * deriv (deriv φ) (X s ω) * (p.σ * π s ω) ^ 2))
        let I_drift : ℝ := ∫ s in stoppingHorizonSet (τ ω),
          Real.exp (-p.ρ * (s : ℝ)) *
            (-p.ρ * φ (X s ω) +
              (deriv φ (X s ω) * (p.r * X s ω + p.σ * p.lam * π s ω - c s ω) +
                (1 / 2) * deriv (deriv φ) (X s ω) * (p.σ * π s ω) ^ 2)) ∂nnvolume
        have hneg_id : -I_drift = ∫ s in stoppingHorizonSet (τ ω), f_neg s ∂nnvolume := by
          dsimp only [I_drift, f_neg]
          rw [← integral_neg]
          refine setIntegral_congr_fun (measurableSet_stoppingHorizonSet (τ ω)) fun s _ ↦ by ring
        have hm_X : Measurable (fun s : ℝ≥0 ↦ X s ω) :=
          (hX.2.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const)
        have hm_c : Measurable (fun s : ℝ≥0 ↦ c s ω) :=
          (hc.1.mono ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const)
        have hm_π : Measurable (fun s : ℝ≥0 ↦ π s ω) :=
          (hπ.1.mono ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const)
        have hm_f_real : Measurable (fun s : ℝ≥0 ↦
            Real.exp (-p.ρ * (s : ℝ)) *
              (p.ρ * φ (X s ω) -
                ((a * (X s ω) ^ (-p.γ) + 3 * (X s ω - x) * |X s ω - x|) *
                  (p.r * X s ω + p.σ * p.lam * π s ω - c s ω) +
                  (1 / 2) * (-(a * p.γ * (X s ω) ^ (-p.γ - 1)) + 6 * |X s ω - x|) *
                    (p.σ * π s ω) ^ 2))) := by
          have hm1 : Measurable (fun s : ℝ≥0 ↦ Real.exp (-p.ρ * (s : ℝ))) :=
            Real.measurable_exp.comp (measurable_const.mul NNReal.continuous_coe.measurable)
          have hm2 : Measurable (fun s : ℝ≥0 ↦ φ (X s ω)) := hφ_meas.comp hm_X
          have hm3 : Measurable (fun s : ℝ≥0 ↦
              a * (X s ω) ^ (-p.γ) + 3 * (X s ω - x) * |X s ω - x|) := by
            have h_abs : Measurable (fun s : ℝ≥0 ↦ |X s ω - x|) :=
              continuous_abs.measurable.comp (hm_X.sub measurable_const)
            fun_prop
          have hm4 : Measurable (fun s : ℝ≥0 ↦
              -(a * p.γ * (X s ω) ^ (-p.γ - 1)) + 6 * |X s ω - x|) := by
            have h_abs : Measurable (fun s : ℝ≥0 ↦ |X s ω - x|) :=
              continuous_abs.measurable.comp (hm_X.sub measurable_const)
            fun_prop
          exact hm1.mul ((measurable_const.mul hm2).sub
            ((hm3.mul (((measurable_const.mul hm_X).add
              (measurable_const.mul hm_π)).sub hm_c)).add
              ((measurable_const.mul hm4).mul
                ((measurable_const.mul hm_π).pow_const 2))))
        have hmem_ae : ∀ᵐ s ∂(nnvolume.restrict (stoppingHorizonSet (τ ω))),
            s ∈ stoppingHorizonSet (τ ω) :=
          (ae_restrict_iff' (measurableSet_stoppingHorizonSet (τ ω))).mpr (.of_forall fun _ hs ↦ hs)
        have hf_aem : AEMeasurable f_neg (nnvolume.restrict (stoppingHorizonSet (τ ω))) := by
          refine hm_f_real.aemeasurable.congr (hmem_ae.mono fun s hs ↦ ?_)
          have hXs_pos : 0 < X s ω := lt_of_lt_of_le (sub_pos.mpr hε_lt_x) (hω_mem s hs.2).1
          dsimp only [f_neg]
          rw [hdφ_eq hXs_pos, hd2φ_eq hXs_pos, hV_eq,
            deriv_powerValueReal p.hγ hXs_pos, deriv_deriv_powerValueReal p.hγ hXs_pos]
        have hm_crra : Measurable (fun s : ℝ≥0 ↦ crraNegDisutility p.γ (c s ω)) := by
          simp only [crraNegDisutility_def]
          refine Measurable.ite (measurableSet_le hm_c measurable_const) measurable_const ?_
          exact ((hm_c.pow_const (1 - p.γ)).div_const (p.γ - 1)).ennreal_ofReal
        have hae_c_pos : ∀ᵐ s ∂(nnvolume.restrict (stoppingHorizonSet (τ ω))), 0 < c s ω := by
          dsimp only [E] at hE_top
          have hae_fin := ae_lt_top'
            ((Real.measurable_exp.comp
              (measurable_const.mul NNReal.continuous_coe.measurable)).ennreal_ofReal.mul
              hm_crra).aemeasurable hE_top
          filter_upwards [hae_fin] with s hs_fin
          by_contra hc_le
          push Not at hc_le
          dsimp only [Pi.mul_apply, Function.comp_apply] at hs_fin
          rw [crraNegDisutility_def, ite_eq_left hc_le] at hs_fin
          rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at hs_fin
          exact lt_irrefl _ hs_fin
        have hf_int : IntegrableOn f_neg (stoppingHorizonSet (τ ω)) nnvolume := by
          have hsub_h : stoppingHorizonSet (τ ω) ⊆ Ioc 0 h := fun s hs ↦
            ⟨WithTop.coe_pos.mp hs.1, WithTop.coe_le_coe.mp (hs.2.trans (hτ_le ω))⟩
          have hc_on : IntegrableOn (fun s ↦ c s ω) (stoppingHorizonSet (τ ω)) nnvolume := by
            rw [timeMeasure_def, ← nnvolume_def] at hc_int_h
            exact IntegrableOn.mono_set hc_int_h hsub_h
          have hπ2_on : IntegrableOn (fun s ↦ (π s ω) ^ 2) (stoppingHorizonSet (τ ω)) nnvolume := by
            rw [timeMeasure_def, ← nnvolume_def] at hπ2_int_h
            exact IntegrableOn.mono_set hπ2_int_h hsub_h
          have hfin_meas : nnvolume (stoppingHorizonSet (τ ω)) < ⊤ := by
            rw [nnvolume_stoppingHorizonSet_eq ω (hτ_le ω)]
            exact ENNReal.ofReal_lt_top
          let K₀ : ℝ := |p.ρ| * |M₀| + |M₁| * (|p.r| * (|x - ε| + |x + ε|) + |p.σ * p.lam|)
          let K₁ : ℝ := |M₁|
          let K₂ : ℝ := |M₁| * |p.σ * p.lam| + (1 / 2) * |M₂| * p.σ ^ 2
          let B_const : ℝ := Real.exp (|p.ρ| * (h : ℝ)) * (K₀ + K₁ + K₂)
          have hdom_int : IntegrableOn
              (fun s ↦ B_const * (1 + c s ω + (π s ω) ^ 2)) (stoppingHorizonSet (τ ω)) nnvolume :=
            (((integrableOn_const (hs := hfin_meas.ne)).add hc_on).add hπ2_on).const_mul B_const
          refine hdom_int.mono' hf_aem.aestronglyMeasurable ?_
          filter_upwards [hmem_ae] with s hs
          have hXs_mem := hω_mem s hs.2
          have hs_h : (s : ℝ) ≤ (h : ℝ) :=
            NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp (hs.2.trans (hτ_le ω)))
          have hexp_bd : Real.exp (-p.ρ * (s : ℝ)) ≤ Real.exp (|p.ρ| * (h : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : -p.ρ * (s : ℝ) ≤ |p.ρ| * (s : ℝ) :=
              mul_le_mul_of_nonneg_right (neg_le_abs p.ρ) s.coe_nonneg
            have h2 : |p.ρ| * (s : ℝ) ≤ |p.ρ| * (h : ℝ) :=
              mul_le_mul_of_nonneg_left hs_h (abs_nonneg p.ρ)
            linarith
          have hφ_bd : |φ (X s ω)| ≤ |M₀| :=
            (Real.norm_eq_abs _ ▸ hM₀ (X s ω) hXs_mem).trans (le_abs_self M₀)
          have hd1_bd : |deriv φ (X s ω)| ≤ |M₁| :=
            (Real.norm_eq_abs _ ▸ hM₁ (X s ω) hXs_mem).trans (le_abs_self M₁)
          have hd2_bd : |deriv (deriv φ) (X s ω)| ≤ |M₂| :=
            (Real.norm_eq_abs _ ▸ hM₂ (X s ω) hXs_mem).trans (le_abs_self M₂)
          have hX_bd : |X s ω| ≤ |x - ε| + |x + ε| := by
            rcases le_total 0 (X s ω) with hX0 | hX0
            · rw [abs_of_nonneg hX0]
              linarith [hXs_mem.2, le_abs_self (x + ε), abs_nonneg (x - ε)]
            · rw [abs_of_nonpos hX0]
              linarith [hXs_mem.1, neg_le_abs (x - ε), abs_nonneg (x + ε)]
          have hπ_bd : |π s ω| ≤ 1 + (π s ω) ^ 2 := by
            nlinarith [abs_nonneg (π s ω), sq_abs (π s ω)]
          have hc_nn : 0 ≤ c s ω := hc.2.1 s ω
          have hπ2_nn : 0 ≤ (π s ω) ^ 2 := sq_nonneg (π s ω)
          rw [Real.norm_eq_abs]
          dsimp only [f_neg, B_const]
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have htri1 : |p.ρ * φ (X s ω) -
              (deriv φ (X s ω) * (p.r * X s ω + p.σ * p.lam * π s ω - c s ω) +
                (1 / 2) * deriv (deriv φ) (X s ω) * (p.σ * π s ω) ^ 2)| ≤
              K₀ + K₁ * c s ω + K₂ * (π s ω) ^ 2 := by
            have ha1 : |p.ρ * φ (X s ω)| ≤ |p.ρ| * |M₀| := by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left hφ_bd (abs_nonneg _)
            have ha2 : |p.r * X s ω + p.σ * p.lam * π s ω - c s ω| ≤
                |p.r| * (|x - ε| + |x + ε|) + |p.σ * p.lam| +
                  c s ω + |p.σ * p.lam| * (π s ω) ^ 2 := by
              have hb1 : |p.r * X s ω| ≤ |p.r| * (|x - ε| + |x + ε|) := by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left hX_bd (abs_nonneg _)
              have hb2 : |p.σ * p.lam * π s ω| ≤ |p.σ * p.lam| * (1 + (π s ω) ^ 2) := by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left hπ_bd (abs_nonneg _)
              have hb3 : |c s ω| = c s ω := abs_of_nonneg hc_nn
              calc |p.r * X s ω + p.σ * p.lam * π s ω - c s ω|
                  ≤ |p.r * X s ω + p.σ * p.lam * π s ω| + |c s ω| := abs_sub _ _
                _ ≤ |p.r * X s ω| + |p.σ * p.lam * π s ω| + |c s ω| :=
                  add_le_add (abs_add_le _ _) le_rfl
                _ ≤ _ := by linarith
            have ha3 : |deriv φ (X s ω) * (p.r * X s ω + p.σ * p.lam * π s ω - c s ω)| ≤
                |M₁| * (|p.r| * (|x - ε| + |x + ε|) + |p.σ * p.lam| +
                  c s ω + |p.σ * p.lam| * (π s ω) ^ 2) := by
              rw [abs_mul]
              exact mul_le_mul hd1_bd ha2 (abs_nonneg _) (abs_nonneg _)
            have ha4 : |(1 / 2) * deriv (deriv φ) (X s ω) * (p.σ * π s ω) ^ 2| ≤
                (1 / 2) * |M₂| * p.σ ^ 2 * (π s ω) ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                mul_pow, abs_of_nonneg (mul_nonneg (sq_nonneg _) hπ2_nn)]
              calc (1 / 2) * |deriv (deriv φ) (X s ω)| * (p.σ ^ 2 * (π s ω) ^ 2)
                  ≤ (1 / 2) * |M₂| * (p.σ ^ 2 * (π s ω) ^ 2) := by gcongr
                _ = (1 / 2) * |M₂| * p.σ ^ 2 * (π s ω) ^ 2 := by ring
            calc |p.ρ * φ (X s ω) -
                (deriv φ (X s ω) * (p.r * X s ω + p.σ * p.lam * π s ω - c s ω) +
                  (1 / 2) * deriv (deriv φ) (X s ω) * (p.σ * π s ω) ^ 2)|
                ≤ |p.ρ * φ (X s ω)| +
                  |deriv φ (X s ω) * (p.r * X s ω + p.σ * p.lam * π s ω - c s ω) +
                    (1 / 2) * deriv (deriv φ) (X s ω) * (p.σ * π s ω) ^ 2| := abs_sub _ _
              _ ≤ |p.ρ * φ (X s ω)| +
                  (|deriv φ (X s ω) * (p.r * X s ω + p.σ * p.lam * π s ω - c s ω)| +
                    |(1 / 2) * deriv (deriv φ) (X s ω) * (p.σ * π s ω) ^ 2|) :=
                add_le_add le_rfl (abs_add_le _ _)
              _ ≤ _ := by dsimp only [K₀, K₁, K₂]; linarith
          have hK₀ : K₀ ≤ K₀ * (1 + c s ω + (π s ω) ^ 2) :=
            le_mul_of_one_le_right (by dsimp only [K₀]; positivity) (by linarith)
          have hK₁ : K₁ * c s ω ≤ K₁ * (1 + c s ω + (π s ω) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by dsimp only [K₁]; positivity)
          have hK₂ : K₂ * (π s ω) ^ 2 ≤ K₂ * (1 + c s ω + (π s ω) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by dsimp only [K₂]; positivity)
          have hsum_le : |p.ρ * φ (X s ω) -
              (deriv φ (X s ω) * (p.r * X s ω + p.σ * p.lam * π s ω - c s ω) +
                (1 / 2) * deriv (deriv φ) (X s ω) * (p.σ * π s ω) ^ 2)| ≤
              (K₀ + K₁ + K₂) * (1 + c s ω + (π s ω) ^ 2) := by
            linarith
          calc Real.exp (-p.ρ * (s : ℝ)) *
                |p.ρ * φ (X s ω) -
                  (deriv φ (X s ω) * (p.r * X s ω + p.σ * p.lam * π s ω - c s ω) +
                    (1 / 2) * deriv (deriv φ) (X s ω) * (p.σ * π s ω) ^ 2)|
              ≤ Real.exp (|p.ρ| * (h : ℝ)) * ((K₀ + K₁ + K₂) * (1 + c s ω + (π s ω) ^ 2)) :=
                mul_le_mul hexp_bd hsum_le (abs_nonneg _) (Real.exp_pos _).le
            _ = (Real.exp (|p.ρ| * (h : ℝ)) * (K₀ + K₁ + K₂)) * (1 + c s ω + (π s ω) ^ 2) := by
                ring
        let c_term : ℝ≥0 → ℝ := fun s ↦
          Real.exp (-p.ρ * (s : ℝ)) * ((c s ω) ^ (1 - p.γ) / (p.γ - 1))
        have hc_term_nn : ∀ s, 0 ≤ c_term s := fun s ↦
          mul_nonneg (Real.exp_pos _).le
            (div_nonneg (Real.rpow_nonneg (hc.2.1 s ω) _) (by linarith [p.hγ]))
        have hm_cterm : Measurable c_term :=
          (Real.measurable_exp.comp (measurable_const.mul NNReal.continuous_coe.measurable)).mul
            ((hm_c.pow_const (1 - p.γ)).div_const (p.γ - 1))
        have hE_eq_cterm : E ω = ∫⁻ s in stoppingHorizonSet (τ ω),
            ENNReal.ofReal (c_term s) ∂nnvolume := by
          dsimp only [E, c_term]
          refine lintegral_congr_ae (hae_c_pos.mono fun s hcs ↦ ?_)
          dsimp only
          rw [crraNegDisutility_of_pos hcs, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        have hc_term_int : IntegrableOn c_term (stoppingHorizonSet (τ ω)) nnvolume := by
          refine ⟨hm_cterm.aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_ofReal (.of_forall hc_term_nn), ← hE_eq_cterm]
          exact lt_top_iff_ne_top.mpr hE_top
        let I_c : ℝ := ∫ s in stoppingHorizonSet (τ ω), c_term s ∂nnvolume
        have hIc_nn : 0 ≤ I_c :=
          setIntegral_nonneg_ae (measurableSet_stoppingHorizonSet (τ ω))
            (.of_forall fun s _ ↦ hc_term_nn s)
        have hIc_enn : ENNReal.ofReal I_c = E ω :=
          (ofReal_integral_eq_lintegral_ofReal hc_term_int (.of_forall hc_term_nn)).trans
            hE_eq_cterm.symm
        let g_pos : ℝ≥0 → ℝ := fun s ↦ f_neg s + c_term s
        have hg_int : IntegrableOn g_pos (stoppingHorizonSet (τ ω)) nnvolume :=
          hf_int.add hc_term_int
        have hg_delta : ∀ᵐ (s : ℝ≥0) ∂(nnvolume.restrict (stoppingHorizonSet (τ ω))),
            Real.exp (-p.ρ * (s : ℝ)) * δ ≤ g_pos s := by
          filter_upwards [hmem_ae, hae_c_pos] with s hs hcs
          obtain ⟨hp_pos, hP_neg, hhjb_s⟩ := hball_props (X s ω) (hω_mem s hs.2)
          have hcv := hamiltonianCV_le_hamiltonianMax p.r p.σ p.lam p.γ (X s ω)
            (deriv φ (X s ω)) (deriv (deriv φ) (X s ω)) (c s ω) (π s ω)
            p.hσ p.hγ hp_pos hP_neg hcs
          rw [hamiltonianCV_def] at hcv
          have h1γ : 0 < p.γ - 1 := by linarith [p.hγ]
          have h1γ' : 1 - p.γ ≠ 0 := by linarith [p.hγ]
          have hneg_eq : -((c s ω) ^ (1 - p.γ) / (1 - p.γ)) =
              (c s ω) ^ (1 - p.γ) / (p.γ - 1) := by
            field_simp [h1γ.ne', h1γ']
            ring
          dsimp only [g_pos, f_neg, c_term]
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have halg : deriv φ (X s ω) * (p.r * X s ω + p.σ * p.lam * π s ω - c s ω) +
              (1 / 2) * deriv (deriv φ) (X s ω) * (p.σ * π s ω) ^ 2 =
              p.r * X s ω * deriv φ (X s ω) + π s ω * p.σ * p.lam * deriv φ (X s ω) +
              1 / 2 * π s ω ^ 2 * p.σ ^ 2 * deriv (deriv φ) (X s ω) - c s ω * deriv φ (X s ω) := by
            ring
          rw [halg]
          linarith
        have hg_nn : ∀ᵐ (s : ℝ≥0) ∂(nnvolume.restrict (stoppingHorizonSet (τ ω))), 0 ≤ g_pos s :=
          hg_delta.mono fun s hs ↦ le_trans (mul_nonneg (Real.exp_pos _).le hδ.le) hs
        have h_sum_nn : 0 ≤ -I_drift + I_c := by
          rw [hneg_id, ← integral_add hf_int hc_term_int]
          exact setIntegral_nonneg_ae (measurableSet_stoppingHorizonSet (τ ω))
            ((ae_restrict_iff' (measurableSet_stoppingHorizonSet (τ ω))).mp hg_nn)
        have hD_le : D_sub ω ≤ ENNReal.ofReal (-I_drift + I_c) := by
          have hstep1 : D_sub ω ≤ ∫⁻ s in stoppingHorizonSet (τ ω),
              ENNReal.ofReal (g_pos s) ∂nnvolume := by
            refine lintegral_mono_ae (hg_delta.mono fun s hs ↦ ?_)
            exact ENNReal.ofReal_le_ofReal hs
          refine hstep1.trans ?_
          rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
            integral_add hf_int hc_term_int, ← hneg_id]
        have h_id_real : (B ω + I_c) + max (-A ω) 0 = (-I_drift + I_c) + C ω + max (A ω) 0 := by
          have h1 : B ω - A ω - C ω = -I_drift := by
            dsimp only [A, B, C, I_drift]
            linarith [hω_ito, hφ_x]
          rcases le_total (A ω) 0 with hA_le | hA_ge
          · rw [max_eq_right hA_le, max_eq_left (neg_nonneg.mpr hA_le)]
            linarith
          · rw [max_eq_left hA_ge, max_eq_right (neg_nonpos.mpr hA_ge)]
            linarith
        have h_enn1 : D_sub ω + ENNReal.ofReal (C ω) + ENNReal.ofReal (max (A ω) 0) ≤
            (E ω + ENNReal.ofReal (B ω)) + ENNReal.ofReal (max (-A ω) 0) := by
          have hstep : ENNReal.ofReal (-I_drift + I_c) + ENNReal.ofReal (C ω) +
              ENNReal.ofReal (max (A ω) 0) ≤
              ENNReal.ofReal (B ω) + ENNReal.ofReal I_c + ENNReal.ofReal (max (-A ω) 0) := by
            rw [← ENNReal.ofReal_add h_sum_nn hC_nn,
              ← ENNReal.ofReal_add (add_nonneg h_sum_nn hC_nn) (le_max_right _ _),
              ← h_id_real, ENNReal.ofReal_add (add_nonneg hB_nn hIc_nn) (le_max_right _ _),
              ENNReal.ofReal_add hB_nn hIc_nn]
          calc D_sub ω + ENNReal.ofReal (C ω) + ENNReal.ofReal (max (A ω) 0)
              ≤ ENNReal.ofReal (-I_drift + I_c) + ENNReal.ofReal (C ω) +
                  ENNReal.ofReal (max (A ω) 0) :=
                add_le_add (add_le_add hD_le le_rfl) le_rfl
            _ ≤ ENNReal.ofReal (B ω) + ENNReal.ofReal I_c + ENNReal.ofReal (max (-A ω) 0) := hstep
            _ = (E ω + ENNReal.ofReal (B ω)) + ENNReal.ofReal (max (-A ω) 0) := by
                rw [hIc_enn, add_comm (ENNReal.ofReal (B ω)) (E ω)]
        have h_wt : ENNReal.ofReal c_const ≤ D_sub ω + ENNReal.ofReal (C ω) := by
          have hXcont0 : contMod X x 0 ω = x := by rw [hmod 0, h0]
          have hge_w := exitTimeBall_weighted_ge (contMod_continuous X x ω) hXcont0
            hε_pos hδ hh0 hh1
          have hstop_mod : contMod X x (τ ω).untopA ω = stoppedValue X τ ω := hmod (τ ω).untopA
          rw [hstop_mod] at hge_w
          have huntop_h : ((τ ω).untopA : ℝ) ≤ (h : ℝ) :=
            NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp (hle_self.trans (hτ_le ω)))
          have hexp_stop : Real.exp (-|p.ρ| * (h : ℝ)) ≤ Real.exp (-p.ρ * ((τ ω).untopA : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : -|p.ρ| * (h : ℝ) ≤ -|p.ρ| * ((τ ω).untopA : ℝ) :=
              mul_le_mul_of_nonpos_left huntop_h (neg_nonpos.mpr (abs_nonneg _))
            have h2 : -|p.ρ| * ((τ ω).untopA : ℝ) ≤ -p.ρ * ((τ ω).untopA : ℝ) :=
              mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self p.ρ)) (NNReal.coe_nonneg _)
            linarith
          have hC_ge : ENNReal.ofReal (Real.exp (-|p.ρ| * (h : ℝ)) *
              subsolCubicPerturb x (stoppedValue X τ ω)) ≤ ENNReal.ofReal (C ω) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hexp_stop
              (subsolCubicPerturb_nonneg x (stoppedValue X τ ω)))
          have hD_ge : ENNReal.ofReal (Real.exp (-|p.ρ| * (h : ℝ)) *
              (δ * ((τ ω).untopA : ℝ))) ≤ D_sub ω := by
            have hmono : ∫⁻ _ in stoppingHorizonSet (τ ω),
                ENNReal.ofReal (Real.exp (-|p.ρ| * (h : ℝ)) * δ) ∂nnvolume ≤ D_sub ω := by
              refine setLIntegral_mono' (measurableSet_stoppingHorizonSet (τ ω)) fun s hs ↦ ?_
              have hs_h : (s : ℝ) ≤ (h : ℝ) :=
                NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp (hs.2.trans (hτ_le ω)))
              refine ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hδ.le)
              have h1 : -|p.ρ| * (h : ℝ) ≤ -|p.ρ| * (s : ℝ) :=
                mul_le_mul_of_nonpos_left hs_h (neg_nonpos.mpr (abs_nonneg _))
              have h2 : -|p.ρ| * (s : ℝ) ≤ -p.ρ * (s : ℝ) :=
                mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self p.ρ)) s.coe_nonneg
              linarith
            rw [setLIntegral_const, nnvolume_stoppingHorizonSet_eq ω (hτ_le ω),
              ← ENNReal.ofReal_mul (by positivity),
              show Real.exp (-|p.ρ| * (h : ℝ)) * δ * ((τ ω).untopA : ℝ) =
                Real.exp (-|p.ρ| * (h : ℝ)) * (δ * ((τ ω).untopA : ℝ)) by ring] at hmono
            exact hmono
          calc ENNReal.ofReal c_const
              ≤ ENNReal.ofReal (Real.exp (-|p.ρ| * (h : ℝ)) *
                  (δ * ((τ ω).untopA : ℝ) + subsolCubicPerturb x (stoppedValue X τ ω))) :=
                ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hge_w (Real.exp_pos _).le)
            _ = ENNReal.ofReal (Real.exp (-|p.ρ| * (h : ℝ)) * (δ * ((τ ω).untopA : ℝ))) +
                  ENNReal.ofReal (Real.exp (-|p.ρ| * (h : ℝ)) *
                    subsolCubicPerturb x (stoppedValue X τ ω)) := by
                rw [mul_add, ENNReal.ofReal_add (by positivity)
                  (mul_nonneg (Real.exp_pos _).le (subsolCubicPerturb_nonneg _ _))]
            _ ≤ D_sub ω + ENNReal.ofReal (C ω) := add_le_add hD_ge hC_ge
        exact (add_le_add h_wt le_rfl).trans h_enn1
    have h_int_ineq := lintegral_mono_ae hae_main
    have hm_E : AEMeasurable E P := by
      have hm_set : MeasurableSet {p_pair : ℝ≥0 × Ω | (p_pair.1 : WithTop ℝ≥0) ≤ τ p_pair.2} :=
        measurableSet_le (WithTop.measurable_coe.comp measurable_fst)
          (hτ_st.measurable'.comp measurable_snd)
      have hm_c : Measurable (Function.uncurry c) :=
        (hc.1.mono ℱ.predictable_le_prod).measurable
      have hm_fn : Measurable (fun p_pair : ℝ≥0 × Ω ↦
          ENNReal.ofReal (Real.exp (-p.ρ * (p_pair.1 : ℝ))) *
            crraNegDisutility p.γ (c p_pair.1 p_pair.2)) := by
        refine ((Real.measurable_exp.comp (measurable_const.mul
          (NNReal.continuous_coe.measurable.comp measurable_fst))).ennreal_ofReal).mul ?_
        simp only [crraNegDisutility_def]
        refine Measurable.ite (measurableSet_le hm_c measurable_const) measurable_const ?_
        exact ((hm_c.pow_const (1 - p.γ)).div_const (p.γ - 1)).ennreal_ofReal
      have heq_E : E = fun ω ↦ ∫⁻ s in Ioc 0 h,
          {p_pair : ℝ≥0 × Ω | (p_pair.1 : WithTop ℝ≥0) ≤ τ p_pair.2}.indicator
            (fun p_pair ↦ ENNReal.ofReal (Real.exp (-p.ρ * (p_pair.1 : ℝ))) *
              crraNegDisutility p.γ (c p_pair.1 p_pair.2)) (s, ω) ∂nnvolume := by
        ext ω
        have hsub : stoppingHorizonSet (τ ω) ⊆ Ioc 0 h := fun s hs ↦
          ⟨WithTop.coe_pos.mp hs.1, WithTop.coe_le_coe.mp (hs.2.trans (hτ_le ω))⟩
        dsimp only [E]
        rw [← lintegral_indicator measurableSet_Ioc,
          ← lintegral_indicator (measurableSet_stoppingHorizonSet (τ ω))]
        refine lintegral_congr fun s ↦ ?_
        by_cases hs0 : 0 < s
        · by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ ω
          · have hm1 : s ∈ stoppingHorizonSet (τ ω) := ⟨WithTop.coe_pos.mpr hs0, hsτ⟩
            have hm2 : s ∈ Ioc 0 h := hsub hm1
            rw [Set.indicator_of_mem hm2, Set.indicator_of_mem hm1, Set.indicator_of_mem hsτ]
          · have hm1 : s ∉ stoppingHorizonSet (τ ω) := fun hm ↦ hsτ hm.2
            rw [Set.indicator_of_notMem hm1]
            by_cases hm2 : s ∈ Ioc 0 h
            · rw [Set.indicator_of_mem hm2, Set.indicator_of_notMem hsτ]
            · rw [Set.indicator_of_notMem hm2]
        · have hs_eq0 : s = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hs0)
          subst hs_eq0
          have h0_not : (0 : ℝ≥0) ∉ Ioc 0 h := by simp
          have h0_not_stop : (0 : ℝ≥0) ∉ stoppingHorizonSet (τ ω) :=
            fun hm ↦ lt_irrefl (0 : WithTop ℝ≥0) hm.1
          rw [Set.indicator_of_notMem h0_not_stop, Set.indicator_of_notMem h0_not]
      rw [heq_E]
      exact (hm_fn.indicator hm_set).lintegral_prod_left'.aemeasurable
    have hm_B : AEMeasurable (fun ω ↦ ENNReal.ofReal (B ω)) P := by
      have hm_X : Measurable (Function.uncurry X) :=
        (hX.2.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable
      have huntop_m : Measurable (fun ω ↦ (τ ω).untopA) :=
        measurable_untopA_of_isStoppingTime hτ_st hτ_le
      have hm_V_stop : Measurable (fun ω ↦ -V (X (τ ω).untopA ω)) :=
        hV_meas.neg.comp (hm_X.comp (huntop_m.prodMk measurable_id))
      exact ((Real.measurable_exp.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp huntop_m))).mul
          hm_V_stop).ennreal_ofReal.aemeasurable
    have hV_nonpos_x : 0 ≤ -V x := neg_nonneg.mpr (valueReal_neg hW hcW hWp p hx).le
    have h_int_nn : 0 ≤ ∫ ω, max (-A ω) 0 ∂P :=
      integral_nonneg fun ω ↦ le_max_right (-A ω) (0 : ℝ)
    rw [lintegral_add_left' aemeasurable_const, lintegral_const, measure_univ, mul_one,
      ← ofReal_integral_eq_lintegral_ofReal hA_max_int
        (.of_forall fun ω ↦ le_max_right (A ω) (0 : ℝ)),
      hA_split] at h_int_ineq
    have hB_ae : ∀ᵐ ω ∂P, ENNReal.ofReal (B ω) =
        ENNReal.ofReal (Real.exp (-p.ρ * ((τ ω).untopA : ℝ))) *
          valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ (stoppedValue X τ ω) := by
      filter_upwards [hX_mem] with ω hω_mem
      have hfin : τ ω ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (hτ_le ω) (WithTop.coe_lt_top h))
      have hle_self : (((τ ω).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := by
        rw [WithTop.untopA_eq_untop hfin, WithTop.coe_untop]
      have hstop_pos : 0 < stoppedValue X τ ω :=
        lt_of_lt_of_le (sub_pos.mpr hε_lt_x) (hω_mem (τ ω).untopA hle_self).1
      rw [valueDisutility_eq_ofReal_power hW hcW hWp p hstop_pos,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      dsimp only [B, V, a]
      rw [valueReal_def, powerValueReal_def]
      have h1γ : 1 - p.γ ≠ 0 := by linarith [p.hγ]
      have hγ1 : p.γ - 1 ≠ 0 := by linarith [p.hγ]
      field_simp [h1γ, hγ1]
      ring
    change ENNReal.ofReal c_const + ENNReal.ofReal (-V x + ∫ ω, max (-A ω) 0 ∂P) ≤
      ∫⁻ ω, (E ω + ENNReal.ofReal (B ω)) + ENNReal.ofReal (max (-A ω) 0) ∂P at h_int_ineq
    rw [ENNReal.ofReal_add hV_nonpos_x h_int_nn,
      lintegral_add_right' (fun ω ↦ E ω + ENNReal.ofReal (B ω))
        hA_neg_max_int.aemeasurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hA_neg_max_int
        (.of_forall fun ω ↦ le_max_right (-A ω) (0 : ℝ)),
      ← add_assoc] at h_int_ineq
    have h_int_ineq' := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h_int_ineq
    refine h_int_ineq'.trans_eq (lintegral_congr_ae (hB_ae.mono fun ω hBω ↦ ?_))
    dsimp only [E, τ]
    rw [hBω]
  have hdpp_ge : ENNReal.ofReal c_const + ENNReal.ofReal (-V x) ≤
      valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ x := by
    rw [hdpp_eq]
    exact le_iInf fun c ↦ le_iInf fun π ↦ le_iInf fun X ↦
      le_iInf fun hc ↦ le_iInf fun hπ ↦ le_iInf fun hX ↦ le_iInf fun hX_nn ↦
        h_all_adm c π X hc hπ hX hX_nn
  have hV_enn : valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ x = ENNReal.ofReal (-V x) := by
    rw [valueDisutility_eq_ofReal_power hW hcW hWp p hx]
    congr 1
    dsimp only [V]
    rw [valueReal_def, powerValueReal_def]
    have h1γ : 1 - p.γ ≠ 0 := by linarith [p.hγ]
    have hγ1 : p.γ - 1 ≠ 0 := by linarith [p.hγ]
    field_simp [h1γ, hγ1]
    ring
  rw [hV_enn] at hdpp_ge
  have hlt : ENNReal.ofReal (-V x) < ENNReal.ofReal c_const + ENNReal.ofReal (-V x) := by
    rw [← ENNReal.ofReal_add hc_const_pos.le (neg_nonneg.mpr (valueReal_neg hW hcW hWp p hx).le)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [valueReal_neg hW hcW hWp p hx])).mpr
      (by linarith)
  exact not_lt_of_ge hdpp_ge hlt

/-- **Proposition 3.3 (`\label{SolvesHJB}`)**: `valueReal ℱ W P p` is a classical solution of
`\eqref{HJB3}` on `(0, ∞)`. -/
theorem valueFunction_solvesHJB {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [ℱ.IsComplete P]
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (p : MertonParams) :
    SolvesHJBClassical p.r p.lam p.ρ p.γ (valueReal ℱ W P p) :=
  (solvesHJBClassical_iff p.r p.lam p.ρ p.γ (valueReal ℱ W P p)).mpr
    ⟨valueFunction_hjb_supersolution hW hcW hWp p,
     valueFunction_hjb_subsolution hW hcW hWp p⟩

/-- **Proposition 3.3 (`\label{SolvesHJB}`, `\eqref{HJBMerton3}` form)**: `valueReal ℱ W P p`
solves the supremum-form HJB equation `\eqref{HJBMerton3}` classically on `(0, ∞)`. -/
theorem valueFunction_solvesHJBMerton3 {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [ℱ.IsComplete P]
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (p : MertonParams) :
    SolvesHJBMerton3 p.r p.σ p.lam p.ρ p.γ (valueReal ℱ W P p) :=
  solvesHJBMerton3_of_solvesHJBClassical p.hσ p.hγ (valueFunction_solvesHJB hW hcW hWp p)

/-- **Remark 3.5 (`\label{rm:uniq}`)**: without boundary conditions, `\eqref{HJBMerton3}`
(`SolvesHJBMerton3`) admits both the trivial solution `v ≡ 0` and the non-zero value function
`valueReal ℱ W P p` (`∀ x > 0, valueReal ℱ W P p x ≠ 0`). -/
theorem hjb_nonuniqueness {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [ℱ.IsComplete P]
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (p : MertonParams) :
    SolvesHJBMerton3 p.r p.σ p.lam p.ρ p.γ (0 : ℝ → ℝ) ∧
      SolvesHJBMerton3 p.r p.σ p.lam p.ρ p.γ (valueReal ℱ W P p) ∧
      (∀ x : ℝ, 0 < x → valueReal ℱ W P p x ≠ 0) :=
  ⟨(hjb_nonuniqueness_zero_solution hW hcW hWp p).1,
   valueFunction_solvesHJBMerton3 hW hcW hWp p,
   (hjb_nonuniqueness_zero_solution hW hcW hWp p).2⟩

/-- **Proposition 3.4 (`\label{expression a}`, `\eqref{Equa}`)**: the value constant `a` in
`V(x) = a x^{1 - γ} / (1 - γ)` equals
`a = ((ρ - (1 - γ) (r + λ^2 / (2 γ))) / γ)^{-γ}`. -/
theorem valueConstant_eq {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [ℱ.IsComplete P]
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (p : MertonParams) :
    valueConstant ℱ W P p = optimalValueConstant p :=
  powerValueReal_solvesHJB_imp_const_eq p (valueConstant_pos hW hcW hWp p)
    (valueFunction_solvesHJB hW hcW hWp p)

end MainTheorems

end Papers.arxiv_2508_02596
