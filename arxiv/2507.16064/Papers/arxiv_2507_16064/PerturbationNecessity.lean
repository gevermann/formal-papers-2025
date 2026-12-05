module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carl D. Offner, "A Best Possible General
   Form of the Master Theorem for Divide-and-Conquer Recurrences", arXiv:2507.16064,
   https://arxiv.org/abs/2507.16064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16064.PerturbationSufficiency
public import Papers.arxiv_2507_16064.AkraBazziKernel
public import Papers.arxiv_2507_16064.MasterTheorem
public import PaperLib.Analysis.Asymptotics.ORegular.Basic
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Necessity of Perturbation Conditions and Characterization Theorem

This module formalizes Section 6.2 (`subsec:restrict`), Section 7 (Part 2, necessity,
`sec:key_theorem`), and the Remark on Leighton's $1 / \log^\alpha x$ examples of Carl D. Offner
(`arXiv:2507.16064`, `divide_and_conquer.tex`):
- Necessity of $\lim_{x \to \infty} \lambda(x) = 0$ and $\lim_{x \to \infty} \mu(x) = 0$ when
  $\|\mu\| > 1$, together with the Case-1 disproof of the literal `q < p` inequality in
  Section 6.2 (`abPhi_add_eps`, `exists_shifted_exponent_add`, `sec6_2_q_lt_p_literal_false`,
  `sec6_2_q_lt_p_counterexample`, `exists_shifted_exponent_sub`, `lim_mu_eq_zero_necessary`,
  `lim_lam_eq_zero_necessary`, and `lim_pos_sufficient_of_p_zero`).
- Measurable stage-wise solution `perturbedRecurrenceSol` (`perturbedRecurrenceSol_measurable`,
  `perturbedRecurrenceSol_eq_one_of_lt`, `perturbedRecurrenceSol_rec`,
  `perturbedRecurrenceSol_bdd_init`, `perturbedRecurrenceSol_integrableOn`).
- Necessity when $\int_1^\infty \mu(t)/t\,dt = \infty$ or
  $\int_1^\infty \lambda(t)/t\,dt = \infty$ (`necessity_of_not_integrableOn_mu`,
  `necessity_of_not_integrableOn_lam`), concrete $(a > 1, b = 3)$ witnesses
  (`necessity_mu_concrete_a_gt_1_b_3`, `necessity_lam_concrete_a_gt_1_b_3`), and the full
  characterizations (`akra_bazzi_perturbation_iff_of_measure_gt_one`,
  `akra_bazzi_perturbation_iff_universal`).
- Leighton's $1 / \log^\alpha x$ family (`leightonWeight`, `leighton_log_rpow_sufficient`,
  `leighton_log_one_counterexample`) and `fixed_prob_measure_necessity_counterexample`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2507_16064

/-! ### 1. Section 6.2: Necessity of $\lambda, \mu \to 0$ and Shifted Exponents -/

private lemma measure_Icc_toReal_eq_univ_nec {μ : Measure ℝ} {m M : ℝ}
    (hμ_supp : μ (Set.Icc m M)ᶜ = 0) : (μ (Set.Icc m M)).toReal = (μ Set.univ).toReal := by
  have h := measure_add_measure_compl (s := Set.Icc m M) measurableSet_Icc (μ := μ)
  rw [hμ_supp, add_zero] at h; rw [h]

private lemma dirac3_smul_props {a : ℝ} (ha : 1 ≤ a) :
    let μ : Measure ℝ := (ENNReal.ofReal a) • Measure.dirac (3 : ℝ)
    IsFiniteMeasure μ ∧ μ (Set.Icc 3 3)ᶜ = 0 ∧ (μ Set.univ).toReal = a ∧
      abExponent μ 3 3 = Real.logb 3 a := by
  intro μ; have ha0 := zero_le_one.trans ha
  have hμ_eq : μ = diracBranchMeasure (fun _ : Unit ↦ a) (fun _ : Unit ↦ (3 : ℝ)) := by
    rw [diracBranchMeasure_def]; simp [μ]
  have hsupp : μ (Set.Icc 3 3)ᶜ = 0 :=
    hμ_eq ▸ diracBranchMeasure_compl_Icc _ _ fun _ ↦ ⟨le_rfl, le_rfl⟩
  have huniv : (μ Set.univ).toReal = a := by
    rw [hμ_eq, diracBranchMeasure_univ (fun _ ↦ ha0)]; simp
  have hfin : IsFiniteMeasure μ := hμ_eq ▸ isFiniteMeasure_diracBranchMeasure _ _
  refine ⟨hfin, hsupp, huniv, (abExponent_unique
    (by norm_num) (by rw [measure_Icc_toReal_eq_univ_nec hsupp, huniv]; exact ha) ?_).symm⟩
  rw [abPhi_def, hμ_eq, integral_diracBranchMeasure_eq_sum (fun _ ↦ ha0)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩), Fintype.sum_unique, Real.rpow_neg (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le ha)]
  field_simp [(zero_lt_one.trans_le ha).ne']

private lemma not_rpow_isBigO_of_lt {p q : ℝ} (hpq : p < q) :
    ¬ ((fun x : ℝ ↦ x ^ q) =O[atTop] fun x : ℝ ↦ x ^ p) := fun hO ↦ by
  obtain ⟨C, hC⟩ := hO.bound; obtain ⟨X, hX⟩ := eventually_atTop.mp hC
  obtain ⟨x, hx⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr hpq)).eventually_gt_atTop (max 1 C))
  let y : ℝ := max (max 1 X) x
  have hy0 : 0 < y := zero_lt_one.trans_le ((le_max_left 1 X).trans (le_max_left _ _))
  have hbd := hX y ((le_max_right 1 X).trans (le_max_left _ _))
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hy0 q), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hy0 p), ← sub_add_cancel q p, Real.rpow_add hy0] at hbd
  linarith [le_of_mul_le_mul_right hbd (Real.rpow_pos_of_pos hy0 p),
    hx y (le_max_right _ _), le_max_right (1 : ℝ) C]

private lemma not_rpow_isTheta_rpow_of_ne {p q : ℝ} (hpq : p ≠ q) :
    ¬ ((fun x : ℝ ↦ x ^ q) =Θ[atTop] fun x : ℝ ↦ x ^ p) :=
  hpq.lt_or_gt.elim (fun h hθ ↦ not_rpow_isBigO_of_lt h hθ.1)
    fun h hθ ↦ not_rpow_isBigO_of_lt h hθ.2

private lemma shiftedPhi_rpow_cont {m M : ℝ} {α : ℝ → ℝ} (q : ℝ)
    (hα_cont : ContinuousOn α (Set.Icc m M)) (hα_pos : ∀ t ∈ Set.Icc m M, 0 < α t) :
    ContinuousOn (fun t : ℝ ↦ (α t) ^ (-q)) (Set.Icc m M) :=
  ContinuousOn.rpow_const hα_cont fun t ht ↦ Or.inl (hα_pos t ht).ne'

private lemma shiftedPhi_integrableOn {μ : Measure ℝ} {m M : ℝ} {α : ℝ → ℝ} (q : ℝ)
    [IsFiniteMeasure μ] (hα_cont : ContinuousOn α (Set.Icc m M))
    (hα_pos : ∀ t ∈ Set.Icc m M, 0 < α t) :
    IntegrableOn (fun t : ℝ ↦ (α t) ^ (-q)) (Set.Icc m M) μ :=
  (shiftedPhi_rpow_cont q hα_cont hα_pos).integrableOn_compact isCompact_Icc

private lemma setIntegral_lt_of_continuousOn_lt {μ : Measure ℝ} {m M : ℝ} {f g : ℝ → ℝ}
    [IsFiniteMeasure μ] (hmM : m ≤ M) (hμ : 0 < (μ (Set.Icc m M)).toReal)
    (hf_cont : ContinuousOn f (Set.Icc m M)) (hg_cont : ContinuousOn g (Set.Icc m M))
    (hfg : ∀ t ∈ Set.Icc m M, f t < g t) :
    ∫ t in Set.Icc m M, f t ∂μ < ∫ t in Set.Icc m M, g t ∂μ := by
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hmM) (hg_cont.sub hf_cont)
  have hf_int := hf_cont.integrableOn_compact isCompact_Icc (μ := μ)
  have hg_int := hg_cont.integrableOn_compact isCompact_Icc (μ := μ)
  have hle := setIntegral_mono_on integrableOn_const (hg_int.sub hf_int)
    measurableSet_Icc fun t ht ↦ ht₀_min ht
  simp only [Pi.sub_apply, setIntegral_const, smul_eq_mul, Measure.real_def,
    integral_sub hg_int hf_int] at hle
  linarith [mul_pos hμ (sub_pos.mpr (hfg t₀ ht₀_mem))]

private lemma shiftedPhi_lt_of_lt {μ : Measure ℝ} {m M q : ℝ} {α β : ℝ → ℝ}
    [IsFiniteMeasure μ] (hmM : m ≤ M) (hμ : 0 < (μ (Set.Icc m M)).toReal) (hq : 0 < q)
    (hα_cont : ContinuousOn α (Set.Icc m M)) (hβ_cont : ContinuousOn β (Set.Icc m M))
    (hα_pos : ∀ t ∈ Set.Icc m M, 0 < α t) (hαβ : ∀ t ∈ Set.Icc m M, α t < β t) :
    ∫ t in Set.Icc m M, (β t) ^ (-q) ∂μ < ∫ t in Set.Icc m M, (α t) ^ (-q) ∂μ := by
  have hβ_pos : ∀ t ∈ Set.Icc m M, 0 < β t := fun t ht ↦ (hα_pos t ht).trans (hαβ t ht)
  refine setIntegral_lt_of_continuousOn_lt hmM hμ (shiftedPhi_rpow_cont q hβ_cont hβ_pos)
    (shiftedPhi_rpow_cont q hα_cont hα_pos) fun t ht ↦ ?_
  rw [Real.rpow_neg (hβ_pos t ht).le, Real.rpow_neg (hα_pos t ht).le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos (hα_pos t ht) q)
    (Real.rpow_lt_rpow (hα_pos t ht).le (hαβ t ht) hq)

private lemma shiftedPhi_continuous {μ : Measure ℝ} {m M : ℝ} {α : ℝ → ℝ} [IsFiniteMeasure μ]
    (hmM : m ≤ M) (hα_cont : ContinuousOn α (Set.Icc m M))
    (hα_gt : ∀ t ∈ Set.Icc m M, 1 < α t) :
    Continuous (fun q : ℝ ↦ ∫ t in Set.Icc m M, (α t) ^ (-q) ∂μ) := by
  obtain ⟨t₀, ht₀_mem, ht₀⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hmM) hα_cont
  obtain ⟨t₁, _, ht₁⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hmM) hα_cont
  refine continuous_iff_continuousAt.mpr fun q₀ ↦
    (ContinuousOn.continuousAt (s := Set.Icc (q₀ - 1) (q₀ + 1)) ?_
      (Icc_mem_nhds (by linarith) (by linarith)))
  rw [continuousOn_iff_continuous_domRestrict]
  refine MeasureTheory.continuous_of_dominated
    (bound := fun _ ↦ max (α t₀ ^ (1 - q₀)) (α t₁ ^ (1 - q₀)))
    (fun q ↦ (shiftedPhi_rpow_cont q hα_cont fun t ht ↦ zero_lt_one.trans (hα_gt t ht))
      |>.aestronglyMeasurable measurableSet_Icc) (fun q ↦ ?_) (integrable_const _) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht_pos := zero_lt_one.trans (hα_gt t ht)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    exact (Real.rpow_le_rpow_of_exponent_le (hα_gt t ht).le (by linarith [q.2.1])).trans
      ((le_or_gt 0 (1 - q₀)).elim
        (fun hr ↦ (Real.rpow_le_rpow ht_pos.le (ht₁ ht) hr).trans (le_max_right _ _))
        fun hr ↦ (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans (hα_gt t₀ ht₀_mem))
          (ht₀ ht) hr.le).trans (le_max_left _ _))
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact Continuous.rpow continuous_const (continuous_neg.comp continuous_subtype_val)
      fun _ ↦ Or.inl (zero_lt_one.trans (hα_gt t ht)).ne'

private lemma shiftedPhi_strictAnti {μ : Measure ℝ} {m M : ℝ} {α : ℝ → ℝ} [IsFiniteMeasure μ]
    (hmM : m ≤ M) (hμ : 0 < (μ (Set.Icc m M)).toReal)
    (hα_cont : ContinuousOn α (Set.Icc m M)) (hα_gt : ∀ t ∈ Set.Icc m M, 1 < α t) :
    StrictAnti (fun q : ℝ ↦ ∫ t in Set.Icc m M, (α t) ^ (-q) ∂μ) := fun _ _ hq ↦
  setIntegral_lt_of_continuousOn_lt hmM hμ
    (shiftedPhi_rpow_cont _ hα_cont fun t ht ↦ zero_lt_one.trans (hα_gt t ht))
    (shiftedPhi_rpow_cont _ hα_cont fun t ht ↦ zero_lt_one.trans (hα_gt t ht))
    fun t ht ↦ Real.rpow_lt_rpow_of_exponent_lt (hα_gt t ht) (neg_lt_neg hq)

private lemma exists_unique_shiftedPhi_eq_one {μ : Measure ℝ} {m M : ℝ} {α : ℝ → ℝ}
    [IsFiniteMeasure μ] (hmM : m ≤ M) (hμ : 1 < (μ (Set.Icc m M)).toReal)
    (hα_cont : ContinuousOn α (Set.Icc m M)) (hα_gt : ∀ t ∈ Set.Icc m M, 1 < α t) :
    ∃ q : ℝ, 0 < q ∧ (∫ t in Set.Icc m M, (α t) ^ (-q) ∂μ = 1) ∧
      (∀ q' : ℝ, ∫ t in Set.Icc m M, (α t) ^ (-q') ∂μ = 1 → q' = q) := by
  have hα_pos : ∀ t ∈ Set.Icc m M, 0 < α t := fun t ht ↦ zero_lt_one.trans (hα_gt t ht)
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hmM) hα_cont
  have ha₀ : 1 < α t₀ := hα_gt t₀ ht₀_mem
  have hlim : Tendsto (fun q : ℝ ↦ ∫ t in Set.Icc m M, (α t) ^ (-q) ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [Real.rpow_def_of_pos (zero_lt_one.trans ha₀), mul_comm] using
        ((Real.tendsto_exp_atBot.comp (Tendsto.atBot_mul_const (Real.log_pos ha₀)
          tendsto_neg_atTop_atBot)).mul_const (μ (Set.Icc m M)).toReal))
      (Eventually.of_forall fun q ↦ setIntegral_nonneg measurableSet_Icc fun t ht ↦
        Real.rpow_nonneg (hα_pos t ht).le _)
      (eventually_atTop.mpr ⟨0, fun q hq ↦ by
        simpa [Real.rpow_def_of_pos (zero_lt_one.trans ha₀), Measure.real_def, mul_comm] using
          setIntegral_mono_on (shiftedPhi_integrableOn (μ := μ) q hα_cont hα_pos)
            integrableOn_const measurableSet_Icc fun t ht ↦ Real.rpow_le_rpow_of_nonpos
              (zero_lt_one.trans ha₀) (ht₀_min ht) (neg_nonpos.mpr hq)⟩)
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  have h0_eq : ∫ t in Set.Icc m M, (α t) ^ (-(0 : ℝ)) ∂μ = (μ (Set.Icc m M)).toReal := by
    simp [Measure.real_def]
  obtain ⟨q, hq_mem, hq_eq⟩ := intermediate_value_Icc' (zero_le_one.trans (le_max_left 1 Q₀))
    (shiftedPhi_continuous (μ := μ) hmM hα_cont hα_gt).continuousOn
    ⟨(hQ₀ (max 1 Q₀) (le_max_right 1 Q₀)).le, by rw [h0_eq]; exact hμ.le⟩
  exact ⟨q, lt_of_le_of_ne hq_mem.1 fun hz ↦ by
      dsimp only at hq_eq; rw [← hz, h0_eq] at hq_eq; linarith,
    hq_eq, fun q' hq' ↦ (shiftedPhi_strictAnti (μ := μ) hmM (zero_lt_one.trans hμ) hα_cont
      hα_gt).injective (hq'.trans hq_eq.symm)⟩

private lemma shifted_sol_of_integral_eq_one {μ : Measure ℝ} {m M q s x : ℝ} {α : ℝ → ℝ}
    (hx : 0 < x) (hα_pos : ∀ t ∈ Set.Icc m M, 0 < α t)
    (hq_eq : ∫ t in Set.Icc m M, (α t) ^ (-q) ∂μ = 1)
    (hfac : ∀ t ∈ Set.Icc m M, x / t + s * x = x / α t) :
    x ^ q = ∫ t in Set.Icc m M, (x / t + s * x) ^ q ∂μ := by
  have hcongr : EqOn (fun t : ℝ ↦ (x / t + s * x) ^ q)
      (fun t : ℝ ↦ x ^ q * (α t) ^ (-q)) (Set.Icc m M) := fun t ht ↦ by
    dsimp only; rw [hfac t ht, Real.div_rpow hx.le (hα_pos t ht).le, div_eq_mul_inv,
      Real.rpow_neg (hα_pos t ht).le]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_const_mul, hq_eq, mul_one]

/-- Shifted characteristic integral $\phi_{+\varepsilon}(q)$ for positive perturbations
$+\varepsilon x$ over $[m, M]$. -/
noncomputable def abPhi_add_eps (μ : Measure ℝ) (m M ε q : ℝ) : ℝ :=
  ∫ t in Set.Icc m M, (t / (1 + ε * t)) ^ (-q) ∂μ

/-- Definitional unfolding of `abPhi_add_eps`. -/
theorem abPhi_add_eps_def (μ : Measure ℝ) (m M ε q : ℝ) :
    abPhi_add_eps μ m M ε q = ∫ t in Set.Icc m M, (t / (1 + ε * t)) ^ (-q) ∂μ := by rfl

private lemma add_eps_alpha_bounds {m M ε : ℝ} (hm : 1 < m) (hε_pos : 0 < ε)
    (hε_lt : ε < 1 - 1 / m) :
    (∀ t ∈ Set.Icc m M, 1 < t / (1 + ε * t) ∧ t / (1 + ε * t) < t) ∧
      ContinuousOn (fun t : ℝ ↦ t / (1 + ε * t)) (Set.Icc m M) := by
  have hm0 := zero_lt_one.trans hm
  refine ⟨fun t ht ↦ ?_, (continuousOn_id' _).div (continuousOn_const.add
    (continuousOn_const.mul (continuousOn_id' _))) fun t ht ↦
      by linarith [mul_pos hε_pos (hm0.trans_le ht.1)]⟩
  have ht0 := hm0.trans_le ht.1
  have h1 : ε < 1 - 1 / t :=
    hε_lt.trans_le (by have := one_div_le_one_div_of_le hm0 ht.1; linarith)
  have h2 := mul_lt_mul_of_pos_right h1 ht0
  rw [sub_mul, one_mul, one_div_mul_cancel ht0.ne'] at h2
  exact ⟨(one_lt_div (by nlinarith)).mpr (by linarith), div_lt_self ht0 (by nlinarith)⟩

/-- For $0 < \varepsilon < 1 - 1 / m$ and $\|\mu\| > 1$, $\phi_{+\varepsilon}$ strictly exceeds
`abPhi` at every $q > 0$, and $\alpha(t) = t / (1 + \varepsilon t)$ satisfies $1 < \alpha(t) < t$
on $[m, M]$. -/
theorem abPhi_add_eps_gt_abPhi {μ : Measure ℝ} {m M ε q : ℝ} [IsFiniteMeasure μ]
    (hm : 1 < m) (hmM : m ≤ M) (hμ : 0 < (μ (Set.Icc m M)).toReal) (hε_pos : 0 < ε)
    (hε_lt : ε < 1 - 1 / m) (hq : 0 < q) :
    (∀ t ∈ Set.Icc m M, 1 < t / (1 + ε * t) ∧ t / (1 + ε * t) < t) ∧
      abPhi μ m M q < abPhi_add_eps μ m M ε q := by
  obtain ⟨hα_bd, hα_cont⟩ := add_eps_alpha_bounds (M := M) hm hε_pos hε_lt
  refine ⟨hα_bd, ?_⟩; rw [abPhi_def, abPhi_add_eps_def]
  exact shiftedPhi_lt_of_lt hmM hμ hq hα_cont (continuousOn_id' _)
    (fun t ht ↦ zero_lt_one.trans (hα_bd t ht).1) (fun t ht ↦ (hα_bd t ht).2)

/-- Shifted exponent existence and strict increase $p < q$ for positive perturbations
$+\varepsilon x$ with $0 < \varepsilon < 1 - 1 / m$ when $\|\mu\| > 1$. -/
theorem exists_shifted_exponent_add {μ : Measure ℝ} {m M ε : ℝ} [IsFiniteMeasure μ]
    (hm : 1 < m) (hmM : m ≤ M) (hμ_supp : μ (Set.Icc m M)ᶜ = 0)
    (hμ_gt : 1 < (μ Set.univ).toReal) (hε_pos : 0 < ε) (hε_lt : ε < 1 - 1 / m) :
    (∀ t ∈ Set.Icc m M, 1 < t / (1 + ε * t) ∧ t / (1 + ε * t) < t) ∧
      ∃ q : ℝ, 0 < q ∧ (∫ t in Set.Icc m M, (t / (1 + ε * t)) ^ (-q) ∂μ = 1) ∧
        (∀ q' : ℝ, ∫ t in Set.Icc m M, (t / (1 + ε * t)) ^ (-q') ∂μ = 1 → q' = q) ∧
        abExponent μ m M < q ∧
        (∀ x > 0, x ^ q = ∫ t in Set.Icc m M, (x / t + ε * x) ^ q ∂μ) ∧
        ¬ ((fun x : ℝ ↦ x ^ q) =Θ[atTop] fun x : ℝ ↦ x ^ abExponent μ m M) := by
  have hμ_Icc : 1 < (μ (Set.Icc m M)).toReal := by rwa [measure_Icc_toReal_eq_univ_nec hμ_supp]
  obtain ⟨hα_bd, hα_cont⟩ := add_eps_alpha_bounds (M := M) hm hε_pos hε_lt
  obtain ⟨q, hq_pos, hq_eq, hq_uniq⟩ :=
    exists_unique_shiftedPhi_eq_one hmM hμ_Icc hα_cont fun t ht ↦ (hα_bd t ht).1
  have hphi := (abPhi_add_eps_gt_abPhi hm hmM (zero_lt_one.trans hμ_Icc) hε_pos hε_lt
    ((abExponent_pos_iff hm hμ_Icc.le).mpr hμ_Icc)).2
  rw [abPhi_add_eps_def, abPhi_abExponent hm hμ_Icc.le] at hphi
  have hp_lt_q : abExponent μ m M < q := (shiftedPhi_strictAnti (μ := μ) hmM
    (zero_lt_one.trans hμ_Icc) hα_cont fun t ht ↦ (hα_bd t ht).1).lt_iff_gt.mp (hq_eq.symm ▸ hphi)
  exact ⟨hα_bd, q, hq_pos, hq_eq, hq_uniq, hp_lt_q, fun x hx ↦
    shifted_sol_of_integral_eq_one hx (fun t ht ↦ zero_lt_one.trans (hα_bd t ht).1) hq_eq
      fun t ht ↦ by have ht0 := (zero_lt_one.trans hm).trans_le ht.1
                    have hd : 0 < 1 + ε * t := by nlinarith
                    field_simp [ht0.ne', hd.ne'],
    not_rpow_isTheta_rpow_of_ne hp_lt_q.ne⟩

/-- Disproof of the literal exponent decrease $q < p$ for positive perturbations
$+\varepsilon x$ ($0 < \varepsilon < 1 - 1/m$, $\|\mu\| > 1$). -/
theorem sec6_2_q_lt_p_literal_false {μ : Measure ℝ} {m M ε q : ℝ} [IsFiniteMeasure μ]
    (hm : 1 < m) (hmM : m ≤ M) (hμ_supp : μ (Set.Icc m M)ᶜ = 0)
    (hμ_gt : 1 < (μ Set.univ).toReal) (hε_pos : 0 < ε) (hε_lt : ε < 1 - 1 / m)
    (hq : ∫ t in Set.Icc m M, (t / (1 + ε * t)) ^ (-q) ∂μ = 1) :
    ¬ (q < abExponent μ m M) := by
  obtain ⟨_, _, _, _, hq_uniq, hp_lt_q₀, _, _⟩ :=
    exists_shifted_exponent_add hm hmM hμ_supp hμ_gt hε_pos hε_lt
  rw [hq_uniq q hq]; exact not_lt_of_gt hp_lt_q₀

/-- Concrete counterexample showing `p < q` rather than `q < p`: $a = 2$, $b = 3$,
$\mu = 2 \delta_3$, $\varepsilon = 1 / 12$, giving $p = \log_3 2 < q = \log_{12/5} 2$. -/
theorem sec6_2_q_lt_p_counterexample :
    let μ : Measure ℝ := (2 : ENNReal) • Measure.dirac (3 : ℝ)
    let p : ℝ := abExponent μ 3 3
    let q : ℝ := Real.logb (12 / 5) 2
    p = Real.logb 3 2 ∧ p < q ∧ ¬ (q < p) ∧
      (∫ t in Set.Icc 3 3, (t / (1 + (1 / 12) * t)) ^ (-q) ∂μ = 1) ∧
      (∀ x > 0, x ^ q = ∫ t in Set.Icc 3 3, (x / t + (1 / 12) * x) ^ q ∂μ) ∧
      ¬ ((fun x : ℝ ↦ x ^ q) =Θ[atTop] fun x : ℝ ↦ x ^ p) := by
  intro μ p q
  obtain ⟨hfin, hsupp, huniv, hp_eq⟩ := dirac3_smul_props (a := 2) (by norm_num)
  rw [show (ENNReal.ofReal 2) • Measure.dirac (3 : ℝ) = μ by simp [μ]] at hfin hsupp huniv hp_eq
  have : IsFiniteMeasure μ := hfin
  have hq_int : ∫ t in Set.Icc 3 3, (t / (1 + (1 / 12) * t)) ^ (-q) ∂μ = 1 := by
    rw [show μ = diracBranchMeasure (fun _ : Unit ↦ (2 : ℝ)) (fun _ : Unit ↦ (3 : ℝ)) by
        rw [diracBranchMeasure_def]; simp [μ], integral_diracBranchMeasure_eq_sum
        (fun _ ↦ by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩), Fintype.sum_unique,
      show (3 : ℝ) / (1 + 1 / 12 * 3) = 12 / 5 by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]; norm_num
  obtain ⟨_, q₀, _, _, hq_uniq, hp_lt_q₀, hsol, hnot⟩ := exists_shifted_exponent_add (μ := μ)
    (m := 3) (M := 3) (ε := 1 / 12) (by norm_num) le_rfl hsupp (by rw [huniv]; norm_num)
    (by norm_num) (by norm_num)
  have hq_eq : q = q₀ := hq_uniq q hq_int
  exact ⟨hp_eq, hq_eq ▸ hp_lt_q₀, not_lt_of_gt (hq_eq ▸ hp_lt_q₀), hq_int,
    by simpa [hq_eq] using hsol, by simpa [hq_eq] using hnot⟩

/-- Shifted exponent existence and strict decrease $0 < q < p$ for negative perturbations
$-\varepsilon x$ with $0 < \varepsilon < 1 / M$ when $\|\mu\| > 1$. -/
theorem exists_shifted_exponent_sub {μ : Measure ℝ} {m M ε : ℝ} [IsFiniteMeasure μ]
    (hm : 1 < m) (hmM : m ≤ M) (hμ_supp : μ (Set.Icc m M)ᶜ = 0)
    (hμ_gt : 1 < (μ Set.univ).toReal) (hε_pos : 0 < ε) (hε_lt : ε < 1 / M) :
    (∀ t ∈ Set.Icc m M, t < t / (1 - ε * t)) ∧
      ∃ q : ℝ, 0 < q ∧ (∫ t in Set.Icc m M, (t / (1 - ε * t)) ^ (-q) ∂μ = 1) ∧
        (∀ q' : ℝ, ∫ t in Set.Icc m M, (t / (1 - ε * t)) ^ (-q') ∂μ = 1 → q' = q) ∧
        q < abExponent μ m M ∧
        (∀ x > 0, x ^ q = ∫ t in Set.Icc m M, (x / t - ε * x) ^ q ∂μ) ∧
        ¬ ((fun x : ℝ ↦ x ^ q) =Θ[atTop] fun x : ℝ ↦ x ^ abExponent μ m M) := by
  have hm0 := zero_lt_one.trans hm; have hM0 := hm0.trans_le hmM
  have hμ_Icc : 1 < (μ (Set.Icc m M)).toReal := by rwa [measure_Icc_toReal_eq_univ_nec hμ_supp]
  have hden : ∀ t ∈ Set.Icc m M, 0 < 1 - ε * t := fun t ht ↦ by
    have h2 := mul_lt_mul_of_pos_right hε_lt hM0; rw [one_div_mul_cancel hM0.ne'] at h2
    nlinarith [mul_le_mul_of_nonneg_left ht.2 hε_pos.le]
  have hβ_bd : ∀ t ∈ Set.Icc m M, t < t / (1 - ε * t) := fun t ht ↦
    (lt_div_iff₀ (hden t ht)).mpr (by nlinarith [mul_pos hε_pos (hm0.trans_le ht.1)])
  have hβ_gt1 : ∀ t ∈ Set.Icc m M, 1 < t / (1 - ε * t) :=
    fun t ht ↦ (hm.trans_le ht.1).trans (hβ_bd t ht)
  have hβ_cont : ContinuousOn (fun t : ℝ ↦ t / (1 - ε * t)) (Set.Icc m M) :=
    (continuousOn_id' (Set.Icc m M)).div (continuousOn_const.sub
      (continuousOn_const.mul (continuousOn_id' _))) fun t ht ↦ (hden t ht).ne'
  obtain ⟨q, hq_pos, hq_eq, hq_uniq⟩ := exists_unique_shiftedPhi_eq_one hmM hμ_Icc hβ_cont hβ_gt1
  have hphi := shiftedPhi_lt_of_lt (μ := μ) hmM (zero_lt_one.trans hμ_Icc)
    ((abExponent_pos_iff hm hμ_Icc.le).mpr hμ_Icc) (continuousOn_id' _) hβ_cont
    (fun t ht ↦ hm0.trans_le ht.1) hβ_bd
  rw [← abPhi_def, abPhi_abExponent hm hμ_Icc.le] at hphi
  have hq_lt_p : q < abExponent μ m M := (shiftedPhi_strictAnti (μ := μ) hmM
    (zero_lt_one.trans hμ_Icc) hβ_cont hβ_gt1).lt_iff_gt.mp (hq_eq.symm ▸ hphi)
  exact ⟨hβ_bd, q, hq_pos, hq_eq, hq_uniq, hq_lt_p, fun x hx ↦ by
    simpa [sub_eq_add_neg, neg_mul] using shifted_sol_of_integral_eq_one (s := -ε) hx
      (fun t ht ↦ zero_lt_one.trans (hβ_gt1 t ht)) hq_eq fun t ht ↦ by
        have ht0 := hm0.trans_le ht.1; have hd := hden t ht; field_simp [ht0.ne', hd.ne']; ring,
    not_rpow_isTheta_rpow_of_ne hq_lt_p.ne'⟩

private lemma le_of_antitoneOn_tendsto {φ : ℝ → ℝ} {L : ℝ}
    (hφ_anti : AntitoneOn φ (Set.Ici 1)) (hφ_lim : Tendsto φ atTop (𝓝 L)) :
    ∀ x ≥ 1, L ≤ φ x := fun x hx ↦
  le_of_tendsto hφ_lim (eventually_atTop.mpr ⟨x, fun _ hy ↦ hφ_anti hx (hx.trans hy) hy⟩)

private lemma not_isTheta_zero_rhs {x₀ p : ℝ} {T : ℝ → ℝ}
    (hnot : ¬ (T =Θ[atTop] fun x : ℝ ↦ x ^ p)) :
    ¬ (T =Θ[atTop] fun x : ℝ ↦ x ^ p *
      (1 + ∫ t in x₀..x, t ^ (-p - 1) * (fun _ : ℝ ↦ (0 : ℝ)) t)) := by
  rwa [show (fun x : ℝ ↦ x ^ p * (1 + ∫ t in x₀..x, t ^ (-p - 1) * (fun _ : ℝ ↦ (0 : ℝ)) t)) =
    fun x : ℝ ↦ x ^ p by ext x; simp]

private lemma rpow_sol_witness {μ : Measure ℝ} {m M m₀ M₀ x₀ q s : ℝ} [IsFiniteMeasure μ]
    (hm₀ : 1 < m₀) (hm : 0 < m) (hM₀ : 0 < M₀) (hx₀_ge1 : 1 ≤ x₀) (hx₀_gt : M₀ < x₀)
    (hq : 0 < q) (hlow : ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, x / M₀ ≤ x / t + s * x)
    (hsol : ∀ x > 0, x ^ q = ∫ t in Set.Icc m M, (x / t + s * x) ^ q ∂μ)
    (hnot : ¬ ((fun x : ℝ ↦ x ^ q) =Θ[atTop] fun x : ℝ ↦ x ^ abExponent μ m M)) :
    let T : ℝ → ℝ := fun x ↦ x ^ q
    Measurable T ∧ (∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧
        ∀ x ∈ Set.Icc 1 (m₀ * x₀), a₀ ≤ T x ∧ T x ≤ a₁) ∧
      (∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + s * x)) (Set.Icc m M) μ) ∧
      (∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t + s * x) ∂μ) + (fun _ : ℝ ↦ (0 : ℝ)) x) ∧
      ¬ (T =Θ[atTop] fun x : ℝ ↦ x ^ abExponent μ m M *
        (1 + ∫ t in x₀..x, t ^ (-abExponent μ m M - 1) * (fun _ : ℝ ↦ (0 : ℝ)) t)) :=
  ⟨measurable_id.pow_const q, ⟨1, (m₀ * x₀) ^ q, zero_lt_one,
    Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hm₀.le hx₀_ge1) hq.le, fun _ hx ↦
      ⟨Real.one_le_rpow hx.1 hq.le, Real.rpow_le_rpow (zero_le_one.trans hx.1) hx.2 hq.le⟩⟩,
    fun x hx ↦ (((ContinuousOn.div continuousOn_const (continuousOn_id' (Set.Icc m M))
      fun t ht ↦ (hm.trans_le ht.1).ne').add continuousOn_const).rpow_const fun t ht ↦
        Or.inl ((div_pos ((hM₀.trans hx₀_gt).trans_le hx) hM₀).trans_le
          (hlow x hx t ht)).ne') |>.integrableOn_compact isCompact_Icc,
    fun x hx ↦ by rw [add_zero]; exact hsol x (zero_lt_one.trans_le (hx₀_ge1.trans hx)),
    not_isTheta_zero_rhs hnot⟩

/-- Necessity of $\lim_{x \to \infty} \mu(x) = 0$ when $\|\mu\| > 1$: if $\mu(x) \downarrow
L_\mu > 0$, $h(x, t) = \varepsilon x$ ($\varepsilon = \min(L_\mu, (1 - 1/m)/2)$) admits a
power solution $T(x) = x^q$ ($g \equiv 0$, $q > p$) violating the Akra–Bazzi $\Theta$ bound. -/
theorem lim_mu_eq_zero_necessary {μ : Measure ℝ} {m M L_mu : ℝ}
    {lam mu : ℝ → ℝ} [IsFiniteMeasure μ] (hm : 1 < m) (hmM : m ≤ M)
    (hμ_supp : μ (Set.Icc m M)ᶜ = 0) (hμ_gt : 1 < (μ Set.univ).toReal)
    (hlam_nn : ∀ x ≥ 1, 0 ≤ lam x)
    (hmu_anti : AntitoneOn mu (Set.Ici 1))
    (hmu_lim : Tendsto mu atTop (𝓝 L_mu)) (hL : 0 < L_mu) :
    let ε : ℝ := min L_mu ((1 - 1 / m) / 2)
    let m₀ : ℝ := 2 * m / (m + 1)
    let M₀ : ℝ := M + 1
    let x₀ : ℝ := M₀ + 1
    let h : ℝ → ℝ → ℝ := fun x _ ↦ ε * x
    let g : ℝ → ℝ := fun _ ↦ 0
    1 < m₀ ∧ m₀ < m ∧ M < M₀ ∧ M₀ < x₀ ∧
      h ∈ PerturbationClass m M x₀ lam mu ∧
      (∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, x / M₀ ≤ x / t + h x t ∧ x / t + h x t ≤ x / m₀) ∧
      ∃ q : ℝ, abExponent μ m M < q ∧
        let T : ℝ → ℝ := fun x ↦ x ^ q
        Measurable T ∧
        (∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (m₀ * x₀), a₀ ≤ T x ∧ T x ≤ a₁) ∧
        (∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc m M) μ) ∧
        (∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t + h x t) ∂μ) + g x) ∧
        ¬ (T =Θ[atTop] (fun x : ℝ ↦ x ^ abExponent μ m M *
          (1 + ∫ t in x₀..x, t ^ (-abExponent μ m M - 1) * g t))) := by
  intro ε m₀ M₀ x₀ h g
  have hm0 := zero_lt_one.trans hm
  have hm_sub : 0 < 1 - 1 / m := sub_pos.mpr ((div_lt_one hm0).mpr hm)
  have hε_pos : 0 < ε := lt_min hL (half_pos hm_sub)
  have hm₀_gt1 : 1 < m₀ := by dsimp [m₀]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hx₀_ge1 : 1 ≤ x₀ := hm.le.trans (hmM.trans ((lt_add_one M).le.trans (lt_add_one M₀).le))
  have hh_mem : h ∈ PerturbationClass m M x₀ lam mu := by
    rw [mem_perturbationClass_iff]; intro x hx _ _; have hx1 := hx₀_ge1.trans hx
    have hε_mu : ε ≤ mu x :=
      (min_le_left _ _).trans (le_of_antitoneOn_tendsto hmu_anti hmu_lim x hx1)
    exact ⟨by dsimp [h]; nlinarith [hlam_nn x hx1],
      by dsimp [h]; nlinarith [zero_le_one.trans hx1]⟩
  have heq1 : ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M,
      x / M₀ ≤ x / t + h x t ∧ x / t + h x t ≤ x / m₀ := fun x hx t ht ↦ by
    have hx0 := zero_lt_one.trans_le (hx₀_ge1.trans hx)
    have hlow :=
      div_le_div_of_nonneg_left hx0.le (hm0.trans_le ht.1) (ht.2.trans (lt_add_one M).le)
    have h1 := div_le_div_of_nonneg_left hx0.le hm0 ht.1
    have h3 : 1 / m + (1 - 1 / m) / 2 = 1 / m₀ := by dsimp [m₀]; field_simp [hm0.ne']; ring
    rw [div_eq_mul_inv x m, ← one_div] at h1
    exact ⟨by dsimp [h]; linarith [mul_nonneg hε_pos.le hx0.le], by
      dsimp [h]
      nlinarith [min_le_right L_mu ((1 - 1 / m) / 2), show x * (1 / m₀) = x / m₀ by ring]⟩
  obtain ⟨_, q, hq_pos, _, _, hp_lt_q, hsol, hnot⟩ := exists_shifted_exponent_add hm hmM hμ_supp
    hμ_gt hε_pos ((min_le_right _ _).trans_lt (half_lt_self hm_sub))
  exact ⟨hm₀_gt1, by dsimp [m₀]; rw [div_lt_iff₀ (by linarith)]; nlinarith, lt_add_one M,
    lt_add_one M₀, hh_mem, heq1, q, hp_lt_q, rpow_sol_witness (m₀ := m₀) (M₀ := M₀) hm₀_gt1 hm0
      ((hm0.trans_le hmM).trans (lt_add_one M)) hx₀_ge1 (lt_add_one M₀) hq_pos
      (fun x hx t ht ↦ (heq1 x hx t ht).1) hsol hnot⟩

/-- Necessity of $\lim_{x \to \infty} \lambda(x) = 0$ when $\|\mu\| > 1$: if $\lambda(x)
\downarrow L_\lambda > 0$, $h(x, t) = -\varepsilon x$ ($\varepsilon = \min(L_\lambda, 1/(2M))$)
admits a power solution $T(x) = x^q$ ($g \equiv 0$, $0 < q < p$) violating the $\Theta$ bound. -/
theorem lim_lam_eq_zero_necessary {μ : Measure ℝ} {m M L_lam : ℝ}
    {lam mu : ℝ → ℝ} [IsFiniteMeasure μ] (hm : 1 < m) (hmM : m ≤ M)
    (hμ_supp : μ (Set.Icc m M)ᶜ = 0) (hμ_gt : 1 < (μ Set.univ).toReal)
    (hlam_anti : AntitoneOn lam (Set.Ici 1))
    (hlam_lim : Tendsto lam atTop (𝓝 L_lam))
    (hmu_nn : ∀ x ≥ 1, 0 ≤ mu x) (hL : 0 < L_lam) :
    let ε : ℝ := min L_lam (1 / (2 * M))
    let m₀ : ℝ := (1 + m) / 2
    let M₀ : ℝ := 2 * M
    let x₀ : ℝ := M₀ + 1
    let h : ℝ → ℝ → ℝ := fun x _ ↦ -ε * x
    let g : ℝ → ℝ := fun _ ↦ 0
    1 < m₀ ∧ m₀ < m ∧ M < M₀ ∧ M₀ < x₀ ∧
      h ∈ PerturbationClass m M x₀ lam mu ∧
      (∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, x / M₀ ≤ x / t + h x t ∧ x / t + h x t ≤ x / m₀) ∧
      ∃ q : ℝ, 0 < q ∧ q < abExponent μ m M ∧
        let T : ℝ → ℝ := fun x ↦ x ^ q
        Measurable T ∧
        (∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (m₀ * x₀), a₀ ≤ T x ∧ T x ≤ a₁) ∧
        (∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc m M) μ) ∧
        (∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t + h x t) ∂μ) + g x) ∧
        ¬ (T =Θ[atTop] (fun x : ℝ ↦ x ^ abExponent μ m M *
          (1 + ∫ t in x₀..x, t ^ (-abExponent μ m M - 1) * g t))) := by
  intro ε m₀ M₀ x₀ h g
  have hm0 := zero_lt_one.trans hm; have hM0 := hm0.trans_le hmM
  have hε_pos : 0 < ε := lt_min hL (div_pos one_pos (by positivity))
  have hε_lt : ε < 1 / M := (min_le_right _ _).trans_lt
    (by rw [one_div, one_div]; exact inv_strictAnti₀ hM0 (by linarith))
  have hx₀_ge1 : 1 ≤ x₀ := hm.le.trans (hmM.trans (by dsimp [M₀, x₀]; linarith))
  have hh_mem : h ∈ PerturbationClass m M x₀ lam mu := by
    rw [mem_perturbationClass_iff]; intro x hx _ _; have hx1 := hx₀_ge1.trans hx
    have hε_lam : ε ≤ lam x :=
      (min_le_left _ _).trans (le_of_antitoneOn_tendsto hlam_anti hlam_lim x hx1)
    exact ⟨by dsimp [h]; nlinarith [zero_le_one.trans hx1],
      by dsimp [h]; nlinarith [hmu_nn x hx1, hε_pos, zero_le_one.trans hx1]⟩
  have heq1 : ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M,
      x / M₀ ≤ x / t + h x t ∧ x / t + h x t ≤ x / m₀ := fun x hx t ht ↦ by
    have hx0 := zero_lt_one.trans_le (hx₀_ge1.trans hx)
    have h2 : ε * x ≤ x / (2 * M) :=
      (mul_le_mul_of_nonneg_right (min_le_right L_lam (1 / (2 * M))) hx0.le).trans_eq (by ring)
    have h3 : x / M₀ = x / M - x / (2 * M) := by dsimp [M₀]; field_simp [hM0.ne']; ring
    have hup : x / t - ε * x ≤ x / m₀ := (sub_le_self _ (mul_nonneg hε_pos.le hx0.le)).trans
      ((div_le_div_of_nonneg_left hx0.le hm0 ht.1).trans
        (div_le_div_of_nonneg_left hx0.le (by dsimp [m₀]; linarith) (by dsimp [m₀]; linarith)))
    exact ⟨by dsimp [h]; linarith [div_le_div_of_nonneg_left hx0.le (hm0.trans_le ht.1) ht.2],
      by dsimp [h]; linarith⟩
  obtain ⟨_, q, hq_pos, _, _, hq_lt_p, hsol, hnot⟩ :=
    exists_shifted_exponent_sub hm hmM hμ_supp hμ_gt hε_pos hε_lt
  exact ⟨by dsimp [m₀]; linarith, by dsimp [m₀]; linarith, by dsimp [M₀]; linarith, lt_add_one M₀,
    hh_mem, heq1, q, hq_pos, hq_lt_p, rpow_sol_witness (m₀ := m₀) (M₀ := M₀) (s := -ε)
      (by dsimp [m₀]; linarith) hm0 (by dsimp [M₀]; positivity) hx₀_ge1 (lt_add_one M₀) hq_pos
      (fun x hx t ht ↦ (heq1 x hx t ht).1)
      (fun x hx ↦ by simpa [sub_eq_add_neg, neg_mul] using hsol x hx) hnot⟩

/-- Boundary counterexample for $\|\mu\| = 1$ ($p = 0$): for $\mu = \delta_3$ and constant
$\lambda = \mu_{\text{pert}} = 1/24$, every admissible solution satisfies the Akra–Bazzi $\Theta$
asymptotic by `akra_bazzi_perturbation_sufficient_of_p_zero`. -/
theorem lim_pos_sufficient_of_p_zero :
    let μ : Measure ℝ := Measure.dirac (3 : ℝ)
    let lam : ℝ → ℝ := fun _ ↦ 1 / 24
    let mu_pert : ℝ → ℝ := fun _ ↦ 1 / 24
    abExponent μ 3 3 = 0 ∧
      Tendsto lam atTop (𝓝 (1 / 24)) ∧ Tendsto mu_pert atTop (𝓝 (1 / 24)) ∧
      ∀ {x_g x₀ : ℝ} {T g : ℝ → ℝ} {h : ℝ → ℝ → ℝ},
        max 4 (4 * x_g) < x₀ →
        Asymptotics.IsORegularOn g x_g → Measurable g →
        h ∈ PerturbationClass 3 3 x₀ lam mu_pert →
        (∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (2 * x₀), a₀ ≤ T x ∧ T x ≤ a₁) →
        (∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc 3 3) μ) →
        (∀ x ≥ x₀, T x = (∫ t in Set.Icc 3 3, T (x / t + h x t) ∂μ) + g x) →
        T =Θ[atTop] (fun x : ℝ ↦ x ^ abExponent μ 3 3 *
          (1 + ∫ t in x₀..x, t ^ (-abExponent μ 3 3 - 1) * g t)) := by
  intro μ lam mu_pert
  obtain ⟨hfin, hsupp, huniv, hp⟩ := dirac3_smul_props (a := 1) le_rfl
  rw [show (ENNReal.ofReal 1) • Measure.dirac (3 : ℝ) = μ by simp [μ]] at hfin hsupp huniv hp
  have : IsFiniteMeasure μ := hfin; have hp0 : abExponent μ 3 3 = 0 := by simpa using hp
  exact ⟨hp0, tendsto_const_nhds, tendsto_const_nhds, fun hx₀ hg_or hg_meas hh hT_bd hInt hrec ↦
    akra_bazzi_perturbation_sufficient_of_p_zero (μ := μ) (m := 3) (M := 3) (m₀ := 2) (M₀ := 4)
      (by norm_num) (by norm_num) le_rfl (by norm_num) hsupp (by rw [huniv]) hp0 hx₀ hg_or
      hg_meas (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) hh hT_bd hInt hrec⟩

/-! ### 2. Stage-Wise Perturbed Recurrence Construction -/

/-- Clamped extension of a function antitone on $[1, \infty)$ to a globally antitone, hence
measurable, function on $\mathbb{R}$. -/
theorem antitone_clamp_measurable {φ : ℝ → ℝ} (hφ_anti : AntitoneOn φ (Set.Ici 1)) :
    Measurable (fun x : ℝ ↦ if 1 ≤ x then φ x else φ 1) :=
  Antitone.measurable fun _ _ hxy ↦ by
    split_ifs with hy hx hx
    exacts [hφ_anti hx hy hxy, hφ_anti le_rfl hy hy, by linarith, le_rfl]

/-- Finite-stage recursion computing $T$ for $T(x) = \int_{[m, M]} T(x / t + \delta(x))\,d\mu(t)$
with $T(x) = 1$ for $x < x_0$. -/
noncomputable def perturbedRecurrenceStage (μ : Measure ℝ) (m M x₀ : ℝ) (δ : ℝ → ℝ) :
    ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, x => if x < x₀ then 1 else
      ∫ t in Set.Icc m M, perturbedRecurrenceStage μ m M x₀ δ k (x / t + δ x) ∂μ

/-- Base stage equality for `perturbedRecurrenceStage`. -/
@[simp]
theorem perturbedRecurrenceStage_zero (μ : Measure ℝ) (m M x₀ : ℝ) (δ : ℝ → ℝ) (x : ℝ) :
    perturbedRecurrenceStage μ m M x₀ δ 0 x = 1 := by rfl

/-- Step equation for `perturbedRecurrenceStage`. -/
theorem perturbedRecurrenceStage_succ (μ : Measure ℝ) (m M x₀ : ℝ) (δ : ℝ → ℝ) (k : ℕ)
    (x : ℝ) :
    perturbedRecurrenceStage μ m M x₀ δ (k + 1) x =
      if x < x₀ then 1 else
        ∫ t in Set.Icc m M, perturbedRecurrenceStage μ m M x₀ δ k (x / t + δ x) ∂μ := by rfl

/-- Stage-wise solution $T$ evaluated at $K(x) = N_{\mathrm{step}} \lceil \max(0, x / x_0) \rceil$
(with $2 \le m_0^{N_{\mathrm{step}}}$). -/
noncomputable def perturbedRecurrenceSol (μ : Measure ℝ) (m M _m₀ _M₀ x₀ : ℝ) (δ : ℝ → ℝ)
    (N_step : ℕ) (x : ℝ) : ℝ :=
  perturbedRecurrenceStage μ m M x₀ δ (N_step * Nat.ceil (max 0 (x / x₀))) x

/-- Unapplied definitional unfolding of `perturbedRecurrenceSol`. -/
theorem perturbedRecurrenceSol_def (μ : Measure ℝ) (m M m₀ M₀ x₀ : ℝ) (δ : ℝ → ℝ)
    (N_step : ℕ) :
    perturbedRecurrenceSol μ m M m₀ M₀ x₀ δ N_step = fun x ↦
      perturbedRecurrenceStage μ m M x₀ δ (N_step * Nat.ceil (max 0 (x / x₀))) x := by rfl

/-- Applied definitional characterization of `perturbedRecurrenceSol`. -/
@[simp]
theorem perturbedRecurrenceSol_apply (μ : Measure ℝ) (m M m₀ M₀ x₀ : ℝ) (δ : ℝ → ℝ)
    (N_step : ℕ) (x : ℝ) :
    perturbedRecurrenceSol μ m M m₀ M₀ x₀ δ N_step x =
      perturbedRecurrenceStage μ m M x₀ δ (N_step * Nat.ceil (max 0 (x / x₀))) x := by rfl

private lemma perturbedRecurrenceStage_eq_one_of_lt (μ : Measure ℝ) (m M x₀ : ℝ) (δ : ℝ → ℝ)
    {x : ℝ} (hx : x < x₀) : ∀ k : ℕ, perturbedRecurrenceStage μ m M x₀ δ k x = 1
  | 0 => perturbedRecurrenceStage_zero μ m M x₀ δ x
  | k + 1 => by rw [perturbedRecurrenceStage_succ, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

private lemma perturbedRecurrenceStage_stabilizes (μ : Measure ℝ) (m M m₀ x₀ : ℝ) (δ : ℝ → ℝ)
    (hm₀ : 1 < m₀) (hδ_up : ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, x / t + δ x ≤ x / m₀) :
    ∀ k a b : ℕ, k ≤ a → k ≤ b → ∀ x : ℝ, x < x₀ * m₀ ^ k →
      perturbedRecurrenceStage μ m M x₀ δ a x = perturbedRecurrenceStage μ m M x₀ δ b x := by
  intro k; induction k with
  | zero =>
    intro a b _ _ x hx; simp only [pow_zero, mul_one] at hx
    rw [perturbedRecurrenceStage_eq_one_of_lt μ m M x₀ δ hx a,
      perturbedRecurrenceStage_eq_one_of_lt μ m M x₀ δ hx b]
  | succ k ih =>
    intro a b ha hb x hx
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    rw [perturbedRecurrenceStage_succ, perturbedRecurrenceStage_succ]; split_ifs with hlt
    · rfl
    · exact setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ih a' b' (by omega) (by omega) _
        ((hδ_up x (not_lt.mp hlt) t ht).trans_lt ((div_lt_iff₀ (zero_lt_one.trans hm₀)).mpr
          (hx.trans_eq (by rw [pow_succ, mul_assoc]))))

private lemma lt_x0_mul_m0_pow_stage (m₀ x₀ : ℝ) (N_step : ℕ)
    (hN : 2 ≤ m₀ ^ N_step) (hx₀ : 0 < x₀) (x : ℝ) :
    x < x₀ * m₀ ^ (N_step * Nat.ceil (max 0 (x / x₀))) := by
  by_cases hx0 : x ≤ 0
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hx0 hx₀.le), Nat.ceil_zero, mul_zero,
      pow_zero, mul_one]; exact hx0.trans_lt hx₀
  · exact (div_lt_iff₀ hx₀).mp (((le_max_right 0 (x / x₀)).trans (Nat.le_ceil _)).trans_lt
      ((by exact_mod_cast Nat.lt_pow_self one_lt_two :
        (Nat.ceil (max 0 (x / x₀)) : ℝ) < (2 : ℝ) ^ _).trans_le
        (pow_mul m₀ N_step _ ▸ pow_le_pow_left₀ (by norm_num) hN _))) |>.trans_eq (mul_comm _ x₀)

private lemma perturbedRecurrenceSol_eq_stage_of_lt {μ : Measure ℝ} {m M m₀ M₀ x₀ : ℝ}
    {δ : ℝ → ℝ} {N_step : ℕ} (hm₀ : 1 < m₀) (hN : 2 ≤ m₀ ^ N_step) (hx₀ : 0 < x₀)
    (hδ_up : ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, x / t + δ x ≤ x / m₀)
    {k : ℕ} {y : ℝ} (hy : y < x₀ * m₀ ^ k) :
    perturbedRecurrenceSol μ m M m₀ M₀ x₀ δ N_step y =
      perturbedRecurrenceStage μ m M x₀ δ k y := by
  rw [perturbedRecurrenceSol_apply]; let Ky := N_step * Nat.ceil (max 0 (y / x₀))
  refine perturbedRecurrenceStage_stabilizes μ m M m₀ x₀ δ hm₀ hδ_up
    (min k Ky) Ky k (min_le_right _ _) (min_le_left _ _) y ?_
  rcases min_cases k Ky with ⟨h, _⟩ | ⟨h, _⟩ <;>
    [rwa [h]; (rw [h]; exact lt_x0_mul_m0_pow_stage m₀ x₀ N_step hN hx₀ y)]

private lemma perturbedRecurrenceStage_measurable {μ : Measure ℝ} {m M x₀ : ℝ} {δ : ℝ → ℝ}
    [IsFiniteMeasure μ] (hδ : Measurable δ) :
    ∀ k : ℕ, Measurable (perturbedRecurrenceStage μ m M x₀ δ k)
  | 0 => measurable_const
  | k + 1 => by
    rw [show perturbedRecurrenceStage μ m M x₀ δ (k + 1) = fun x ↦ if x < x₀ then 1 else
      ∫ t in Set.Icc m M, perturbedRecurrenceStage μ m M x₀ δ k (x / t + δ x) ∂μ from
      funext (perturbedRecurrenceStage_succ μ m M x₀ δ k)]
    exact Measurable.ite measurableSet_Iio measurable_const (((perturbedRecurrenceStage_measurable
      hδ k).comp ((measurable_fst.div measurable_snd).add (hδ.comp measurable_fst)))
      |>.stronglyMeasurable.integral_prod_right'.measurable)

/-- Measurability of `perturbedRecurrenceSol` whenever $\delta$ is measurable. -/
theorem perturbedRecurrenceSol_measurable {μ : Measure ℝ} {m M m₀ M₀ x₀ : ℝ} {δ : ℝ → ℝ}
    {N_step : ℕ} [IsFiniteMeasure μ] (hδ : Measurable δ) :
    Measurable (perturbedRecurrenceSol μ m M m₀ M₀ x₀ δ N_step) := by
  rw [perturbedRecurrenceSol_def]; intro s hs
  rw [show (fun x ↦ perturbedRecurrenceStage μ m M x₀ δ
      (N_step * Nat.ceil (max 0 (x / x₀))) x) ⁻¹' s =
      ⋃ k : ℕ, ((fun x : ℝ ↦ N_step * Nat.ceil (max 0 (x / x₀))) ⁻¹' {k}) ∩
        ((perturbedRecurrenceStage μ m M x₀ δ k) ⁻¹' s) by ext x; simp [Set.mem_iUnion]]
  exact MeasurableSet.iUnion fun k ↦ ((((Nat.ceil_mono (R := ℝ)).measurable.comp
    (continuous_const.max (continuous_id.div_const x₀)).measurable).const_mul N_step)
    (MeasurableSet.singleton k)).inter ((perturbedRecurrenceStage_measurable hδ k) hs)

/-- Below $x_0$, `perturbedRecurrenceSol` equals $1$. -/
theorem perturbedRecurrenceSol_eq_one_of_lt (μ : Measure ℝ) (m M m₀ M₀ x₀ : ℝ) (δ : ℝ → ℝ)
    (N_step : ℕ) {x : ℝ} (hx : x < x₀) :
    perturbedRecurrenceSol μ m M m₀ M₀ x₀ δ N_step x = 1 :=
  perturbedRecurrenceSol_apply .. ▸ perturbedRecurrenceStage_eq_one_of_lt μ m M x₀ δ hx _

/-- The stage-wise construction `perturbedRecurrenceSol` satisfies the homogeneous perturbed
recurrence $T(x) = \int_{[m, M]} T(x / t + \delta(x))\,d\mu(t)$ for all $x \ge x_0$. -/
theorem perturbedRecurrenceSol_rec {μ : Measure ℝ} {m M m₀ M₀ x₀ : ℝ} {δ : ℝ → ℝ}
    {N_step : ℕ} (hm₀ : 1 < m₀) (hN : 2 ≤ m₀ ^ N_step) (hx₀ : M₀ < x₀) (hM₀ : 0 < M₀)
    (hδ_bd : ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, x / M₀ ≤ x / t + δ x ∧ x / t + δ x ≤ x / m₀) :
    let T := perturbedRecurrenceSol μ m M m₀ M₀ x₀ δ N_step
    ∀ x ≥ x₀, T x = ∫ t in Set.Icc m M, T (x / t + δ x) ∂μ := by
  intro T x hx; have hx₀_pos := hM₀.trans hx₀
  have hN_pos : 0 < N_step := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, pow_zero] at hN; linarith
  have hceil_pos : 0 < Nat.ceil (max 0 (x / x₀)) := Nat.ceil_pos.mpr
    (lt_of_lt_of_le zero_lt_one ((one_le_div hx₀_pos).mpr hx |>.trans (le_max_right _ _)))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hN_pos hceil_pos).ne'
  have hk' : N_step * Nat.ceil (max 0 (x / x₀)) = k + 1 := hk
  dsimp [T]; rw [perturbedRecurrenceSol_apply, hk', perturbedRecurrenceStage_succ,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht ↦ (perturbedRecurrenceSol_eq_stage_of_lt
    hm₀ hN hx₀_pos (fun z hz s hs ↦ (hδ_bd z hz s hs).2) ((hδ_bd x hx t ht).2.trans_lt
      ((div_lt_iff₀ (zero_lt_one.trans hm₀)).mpr ((hk' ▸ lt_x0_mul_m0_pow_stage m₀ x₀ N_step hN
        hx₀_pos x).trans_eq (by rw [pow_succ, mul_assoc]))))).symm

private lemma integrableOn_shift_of_bound {μ : Measure ℝ} {m M : ℝ} (x : ℝ) {f : ℝ → ℝ}
    (c C : ℝ) [IsFiniteMeasure μ] (hf : Measurable f)
    (hbd : ∀ t ∈ Set.Icc m M, 1 ≤ f (x / t + c) ∧ f (x / t + c) ≤ C) :
    IntegrableOn (fun t ↦ f (x / t + c)) (Set.Icc m M) μ := by
  refine Integrable.of_bound (hf.comp ((measurable_const.div measurable_id).add
    measurable_const)).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hbd t ht).1)]; exact (hbd t ht).2

private lemma perturbedRecurrenceStage_bounds {μ : Measure ℝ} {m M : ℝ} (x₀ : ℝ) {δ : ℝ → ℝ}
    [IsFiniteMeasure μ] (hμ_supp : μ (Set.Icc m M)ᶜ = 0) (hμ_ge : 1 ≤ (μ Set.univ).toReal)
    (hδ : Measurable δ) :
    ∀ k : ℕ, ∀ x : ℝ, 1 ≤ perturbedRecurrenceStage μ m M x₀ δ k x ∧
      perturbedRecurrenceStage μ m M x₀ δ k x ≤ (μ (Set.Icc m M)).toReal ^ k := by
  have hμ_Icc : 1 ≤ (μ (Set.Icc m M)).toReal := by rwa [measure_Icc_toReal_eq_univ_nec hμ_supp]
  intro k; induction k with
  | zero => intro x; rw [perturbedRecurrenceStage_zero, pow_zero]; exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    intro x; rw [perturbedRecurrenceStage_succ]; split_ifs
    · exact ⟨le_rfl, one_le_pow₀ hμ_Icc⟩
    · have hint := integrableOn_shift_of_bound (m := m) (M := M) (μ := μ) x (δ x)
        ((μ (Set.Icc m M)).toReal ^ k) (perturbedRecurrenceStage_measurable hδ k) fun t _ ↦ ih _
      have hlow :=
        setIntegral_mono_on integrableOn_const hint measurableSet_Icc fun t _ ↦ (ih _).1
      have hup :=
        setIntegral_mono_on hint integrableOn_const measurableSet_Icc fun t _ ↦ (ih _).2
      simp only [setIntegral_const, smul_eq_mul, Measure.real_def, mul_one] at hlow hup
      exact ⟨hμ_Icc.trans hlow, hup.trans_eq (pow_succ' _ _).symm⟩

/-- Uniform positive lower and upper bounds for `perturbedRecurrenceSol` on $[1, m_0 x_0]$. -/
theorem perturbedRecurrenceSol_bdd_init {μ : Measure ℝ} {m M m₀ M₀ x₀ : ℝ} {δ : ℝ → ℝ}
    {N_step : ℕ} [IsFiniteMeasure μ] (hm₀ : 1 < m₀) (hN : 2 ≤ m₀ ^ N_step)
    (hx₀ : 0 < x₀) (hμ_supp : μ (Set.Icc m M)ᶜ = 0) (hμ_ge : 1 ≤ (μ Set.univ).toReal)
    (hδ : Measurable δ)
    (hδ_up : ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, x / t + δ x ≤ x / m₀) :
    let T := perturbedRecurrenceSol μ m M m₀ M₀ x₀ δ N_step
    ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (m₀ * x₀), a₀ ≤ T x ∧ T x ≤ a₁ := by
  have hμ_Icc : 1 ≤ (μ (Set.Icc m M)).toReal := by rwa [measure_Icc_toReal_eq_univ_nec hμ_supp]
  refine ⟨1, (μ (Set.Icc m M)).toReal ^ 2, zero_lt_one, one_le_pow₀ hμ_Icc, fun x hx ↦ ?_⟩
  rw [perturbedRecurrenceSol_eq_stage_of_lt hm₀ hN hx₀ hδ_up
    (by nlinarith [hx.2, show m₀ < m₀ ^ 2 by nlinarith] : x < x₀ * m₀ ^ 2)]
  exact perturbedRecurrenceStage_bounds x₀ hμ_supp hμ_ge hδ 2 x

/-- Bochner integrability of $t \mapsto T(x / t + \delta(x))$ on $[m, M]$ for all $x \ge x_0$
when $T = \mathrm{perturbedRecurrenceSol}$. -/
theorem perturbedRecurrenceSol_integrableOn {μ : Measure ℝ} {m M m₀ M₀ x₀ : ℝ} {δ : ℝ → ℝ}
    {N_step : ℕ} [IsFiniteMeasure μ] (hm₀ : 1 < m₀) (hN : 2 ≤ m₀ ^ N_step)
    (hx₀ : 0 < x₀) (hμ_supp : μ (Set.Icc m M)ᶜ = 0) (hμ_ge : 1 ≤ (μ Set.univ).toReal)
    (hδ : Measurable δ)
    (hδ_up : ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, x / t + δ x ≤ x / m₀) :
    let T := perturbedRecurrenceSol μ m M m₀ M₀ x₀ δ N_step
    ∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + δ x)) (Set.Icc m M) μ := fun x hx ↦ by
  let Kx := N_step * Nat.ceil (max 0 (x / x₀))
  refine integrableOn_shift_of_bound x (δ x) ((μ (Set.Icc m M)).toReal ^ Kx)
    (perturbedRecurrenceSol_measurable hδ) fun t ht ↦ ?_
  rw [perturbedRecurrenceSol_eq_stage_of_lt hm₀ hN hx₀ hδ_up
    (((hδ_up x hx t ht).trans_lt (div_lt_self (hx₀.trans_le hx) hm₀)).trans
      (lt_x0_mul_m0_pow_stage m₀ x₀ N_step hN hx₀ x))]
  exact perturbedRecurrenceStage_bounds x₀ hμ_supp hμ_ge hδ Kx (x / t + δ x)

/-! ### 3. Section 7 (Part 2): Necessity and Full Characterization -/

private lemma not_isTheta_of_lower_ratio_tendsto_atTop {p x₀ m₀ : ℝ} {r : ℕ} {T : ℝ → ℝ}
    {ψ : ℕ → ℝ} (hψ : Tendsto ψ atTop atTop)
    (hbd : ∀ q : ℕ, ∀ x ≥ x₀ * m₀ ^ (q * r), ψ q * x ^ p ≤ T x) :
    ¬ (T =Θ[atTop] fun x : ℝ ↦ x ^ p) := fun hθ ↦ by
  obtain ⟨C, hC⟩ := hθ.1.bound; obtain ⟨X, hX⟩ := eventually_atTop.mp hC
  obtain ⟨q, hq⟩ := eventually_atTop.mp (hψ.eventually_gt_atTop (max 1 C))
  let x := max (max 1 X) (x₀ * m₀ ^ (q * r))
  have hx1 : 1 ≤ x := (le_max_left 1 X).trans (le_max_left _ _)
  have hxp := Real.rpow_pos_of_pos (zero_lt_one.trans_le hx1) p
  have hTx := hbd q x (le_max_right _ _)
  have hO := hX x ((le_max_right 1 X).trans (le_max_left _ _))
  rw [Real.norm_eq_abs, abs_of_nonneg ((mul_nonneg (lt_of_lt_of_le (lt_max_of_lt_left zero_lt_one)
    (hq q le_rfl).le).le hxp.le).trans hTx), Real.norm_eq_abs, abs_of_pos hxp] at hO
  linarith [le_of_mul_le_mul_right (hTx.trans hO) hxp, hq q le_rfl, le_max_right (1 : ℝ) C]

private lemma not_isTheta_of_upper_ratio_tendsto_zero {p x₀ m₀ : ℝ} {r : ℕ} {T : ℝ → ℝ}
    {Ψ : ℕ → ℝ} (hΨ : Tendsto Ψ atTop (𝓝 0)) (hT_nn : ∀ x ≥ 1, 0 ≤ T x)
    (hbd : ∀ q : ℕ, ∀ x ≥ x₀ * m₀ ^ (q * r), T x ≤ Ψ q * x ^ p) :
    ¬ (T =Θ[atTop] fun x : ℝ ↦ x ^ p) := fun hθ ↦ by
  obtain ⟨C, hC⟩ := hθ.2.bound; obtain ⟨X, hX⟩ := eventually_atTop.mp hC
  let C' := max 1 C; have hC' : 0 < C' := lt_max_of_lt_left zero_lt_one
  obtain ⟨q, hq⟩ := eventually_atTop.mp (hΨ.eventually (gt_mem_nhds (inv_pos.mpr hC')))
  let x := max (max 1 X) (x₀ * m₀ ^ (q * r))
  have hx1 : 1 ≤ x := (le_max_left 1 X).trans (le_max_left _ _)
  have hxp := Real.rpow_pos_of_pos (zero_lt_one.trans_le hx1) p
  have hO := hX x ((le_max_right 1 X).trans (le_max_left _ _))
  rw [Real.norm_eq_abs, abs_of_pos hxp, Real.norm_eq_abs, abs_of_nonneg (hT_nn x hx1)] at hO
  nlinarith [mul_le_mul_of_nonneg_left (hbd q x (le_max_right _ _)) hC'.le,
    hO.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) (hT_nn x hx1)),
    mul_lt_mul_of_pos_right (show C' * Ψ q < 1 by
      simpa [mul_inv_cancel₀ hC'.ne'] using mul_lt_mul_of_pos_left (hq q le_rfl) hC') hxp]

private lemma not_summable_mul_shift {φ : ℝ → ℝ} {x₀ m₀ c : ℝ} {r : ℕ}
    (hφ_anti : AntitoneOn φ (Set.Ici 1)) (hφ_nn : ∀ x ≥ 1, 0 ≤ φ x)
    (hx₀ : 1 ≤ x₀) (hm₀ : 1 < m₀) (hr : 1 ≤ r) (hc : 0 < c)
    (hni : ¬ IntegrableOn (fun t ↦ φ t / t) (Set.Ioi 1) volume) :
    ¬ Summable (fun i : ℕ ↦ c * φ (x₀ * m₀ ^ ((i + 2) * r))) := fun hs ↦
  hni ((antitone_integrableOn_div_iff_summable hφ_anti hφ_nn
    (one_le_mul_of_one_le_of_one_le hx₀ (one_le_pow₀ hm₀.le))
    (one_lt_pow₀ hm₀ (Nat.pos_iff_ne_zero.mp hr))).mpr
    ((by simpa [inv_mul_cancel_left₀ hc.ne'] using hs.const_smul c⁻¹ :
      Summable (fun i : ℕ ↦ φ (x₀ * m₀ ^ ((i + 2) * r)))).congr fun i ↦ by
      rw [mul_assoc, ← pow_mul, ← pow_add, show 2 * r + r * i = (i + 2) * r by ring]))

private lemma div_rpow_eq_mul_rpow_neg {x t p : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    (x / t) ^ p = x ^ p * t ^ (-p) := by
  rw [Real.div_rpow hx ht, div_eq_mul_inv, Real.rpow_neg ht]

private lemma rec_rpow_mono_lower {μ : Measure ℝ} {m M p x c : ℝ} {T y : ℝ → ℝ}
    [IsFiniteMeasure μ] (hm : 0 < m) (hp : abPhi μ m M p = 1)
    (hInt : IntegrableOn (fun t ↦ T (y t)) (Set.Icc m M) μ)
    (hrec : T x = ∫ t in Set.Icc m M, T (y t) ∂μ)
    (hpt : ∀ t ∈ Set.Icc m M, (c * x ^ p) * t ^ (-p) ≤ T (y t)) : c * x ^ p ≤ T x := by
  simpa [integral_const_mul, ← abPhi_def, hp, mul_one, ← hrec] using setIntegral_mono_on
    ((shiftedPhi_integrableOn p (continuousOn_id' _) fun t ht ↦ hm.trans_le ht.1).const_mul _)
    hInt measurableSet_Icc hpt

private lemma rec_rpow_mono_upper {μ : Measure ℝ} {m M p x c : ℝ} {T y : ℝ → ℝ}
    [IsFiniteMeasure μ] (hm : 0 < m) (hp : abPhi μ m M p = 1)
    (hInt : IntegrableOn (fun t ↦ T (y t)) (Set.Icc m M) μ)
    (hrec : T x = ∫ t in Set.Icc m M, T (y t) ∂μ)
    (hpt : ∀ t ∈ Set.Icc m M, T (y t) ≤ (c * x ^ p) * t ^ (-p)) : T x ≤ c * x ^ p := by
  simpa [integral_const_mul, ← abPhi_def, hp, mul_one, ← hrec] using setIntegral_mono_on hInt
    ((shiftedPhi_integrableOn p (continuousOn_id' _) fun t ht ↦ hm.trans_le ht.1).const_mul _)
    measurableSet_Icc hpt

private lemma forall_ge_of_Ico_pow {m₀ A B : ℝ} (hm₀ : 1 < m₀) (hB : 0 < B) {P : ℝ → Prop}
    (h0 : ∀ x ∈ Set.Ico A B, P x)
    (hstep : ∀ k : ℕ, (∀ y ∈ Set.Ico A (B * m₀ ^ k), P y) →
      ∀ x ∈ Set.Ico (B * m₀ ^ k) (B * m₀ ^ (k + 1)), P x) : ∀ x ≥ A, P x := by
  have hind (k : ℕ) : ∀ y ∈ Set.Ico A (B * m₀ ^ k), P y := by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      exact fun y hy ↦ (lt_or_ge y (B * m₀ ^ k)).elim (fun h ↦ ih y ⟨hy.1, h⟩)
        fun h ↦ hstep k ih y ⟨h, hy.2⟩
  intro x hx; obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (x / B) hm₀
  exact hind k x ⟨hx, (div_lt_iff₀ hB).mp hk |>.trans_eq (mul_comm _ B)⟩

private lemma extend_rpow_lower {μ : Measure ℝ} {m M m₀ M₀ x₀ p A B c : ℝ} {T : ℝ → ℝ}
    {h : ℝ → ℝ → ℝ} [IsFiniteMeasure μ] (hm₀ : 1 < m₀) (hm : 0 < m) (hx₀ : 0 < x₀)
    (hp : 0 ≤ p) (hp_eq : abPhi μ m M p = 1) (hc : 0 ≤ c) (hx₀_B : x₀ ≤ B)
    (hInt : ∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc m M) μ)
    (hrec : ∀ x ≥ x₀, T x = ∫ t in Set.Icc m M, T (x / t + h x t) ∂μ)
    (hA : ∀ x ≥ B, A ≤ x / M₀)
    (hbd : ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, x / M₀ ≤ x / t + h x t ∧ x / t + h x t ≤ x / m₀)
    (hcmp : ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, x / t ≤ x / t + h x t)
    (hbase : ∀ x ∈ Set.Ico A B, c * x ^ p ≤ T x) : ∀ x ≥ A, c * x ^ p ≤ T x :=
  forall_ge_of_Ico_pow hm₀ (hx₀.trans_le hx₀_B) hbase fun k ih x hx ↦ by
    have hxB := (le_mul_of_one_le_right (hx₀.trans_le hx₀_B).le (one_le_pow₀ hm₀.le)).trans hx.1
    have hxx₀ := hx₀_B.trans hxB
    refine rec_rpow_mono_lower hm hp_eq (hInt x hxx₀) (hrec x hxx₀) fun t ht ↦ ?_
    have ht0 := hm.trans_le ht.1; have hbt := hbd x hxx₀ t ht
    refine le_trans (le_of_eq (by rw [mul_assoc,
      ← div_rpow_eq_mul_rpow_neg (hx₀.trans_le hxx₀).le ht0.le]))
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (div_nonneg (hx₀.trans_le hxx₀).le ht0.le) (hcmp x hxx₀ t ht) hp) hc).trans
        (ih _ ⟨(hA x hxB).trans hbt.1, hbt.2.trans_lt ((div_lt_iff₀
          (zero_lt_one.trans hm₀)).mpr (hx.2.trans_eq (by rw [pow_succ, mul_assoc])))⟩))

private lemma extend_rpow_upper {μ : Measure ℝ} {m M m₀ M₀ x₀ p A B c : ℝ} {T : ℝ → ℝ}
    {h : ℝ → ℝ → ℝ} [IsFiniteMeasure μ] (hm₀ : 1 < m₀) (hm : 0 < m) (hx₀ : 0 < x₀)
    (hp : 0 ≤ p) (hp_eq : abPhi μ m M p = 1) (hc : 0 ≤ c) (hA_nn : 0 ≤ A) (hx₀_B : x₀ ≤ B)
    (hInt : ∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc m M) μ)
    (hrec : ∀ x ≥ x₀, T x = ∫ t in Set.Icc m M, T (x / t + h x t) ∂μ)
    (hA : ∀ x ≥ B, A ≤ x / M₀)
    (hbd : ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, x / M₀ ≤ x / t + h x t ∧ x / t + h x t ≤ x / m₀)
    (hcmp : ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, x / t + h x t ≤ x / t)
    (hbase : ∀ x ∈ Set.Ico A B, T x ≤ c * x ^ p) : ∀ x ≥ A, T x ≤ c * x ^ p :=
  forall_ge_of_Ico_pow hm₀ (hx₀.trans_le hx₀_B) hbase fun k ih x hx ↦ by
    have hxB := (le_mul_of_one_le_right (hx₀.trans_le hx₀_B).le (one_le_pow₀ hm₀.le)).trans hx.1
    have hxx₀ := hx₀_B.trans hxB
    refine rec_rpow_mono_upper hm hp_eq (hInt x hxx₀) (hrec x hxx₀) fun t ht ↦ ?_
    have ht0 := hm.trans_le ht.1; have hbt := hbd x hxx₀ t ht
    refine ((ih _ ⟨(hA x hxB).trans hbt.1, hbt.2.trans_lt ((div_lt_iff₀
      (zero_lt_one.trans hm₀)).mpr (hx.2.trans_eq (by rw [pow_succ, mul_assoc])))⟩).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (hA_nn.trans ((hA x hxB).trans hbt.1)) (hcmp x hxx₀ t ht) hp) hc)).trans_eq ?_
    rw [div_rpow_eq_mul_rpow_neg (hx₀.trans_le hxx₀).le ht0.le, mul_assoc]

private lemma perturbed_witness_setup {μ : Measure ℝ} {m M m₀ M₀ : ℝ}
    {lam mu_pert : ℝ → ℝ} (δ : ℝ → ℝ) (h : ℝ → ℝ → ℝ) [IsFiniteMeasure μ]
    (hm₀ : 1 < m₀) (hm₀m : m₀ < m) (hmM : m ≤ M) (hMM₀ : M < M₀)
    (hμ_supp : μ (Set.Icc m M)ᶜ = 0) (hμ_gt : 1 < (μ Set.univ).toReal)
    (hlam_nn : ∀ x ≥ 1, 0 ≤ lam x) (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hmu_nn : ∀ x ≥ 1, 0 ≤ mu_pert x) (hmu_lim : Tendsto mu_pert atTop (𝓝 0))
    (hδ_meas : Measurable δ) (hδ_eq : ∀ x ≥ 1, ∀ t, δ x = h x t)
    (hh_mem : ∀ x₀ ≥ 1, h ∈ PerturbationClass m M x₀ lam mu_pert) :
    ∃ (x₀ : ℝ) (N_step r : ℕ), max 4 M₀ < x₀ ∧ 1 ≤ r ∧ 1 ≤ x₀ ∧
      (∀ x ≥ x₀, 1 ≤ x / M₀) ∧
      (∀ q : ℕ, ∀ x ≥ x₀ * m₀ ^ ((q + 1) * r), x₀ * m₀ ^ (q * r) ≤ x / M₀) ∧
      (∀ i : ℕ, 1 ≤ x₀ * m₀ ^ ((i + 2) * r)) ∧
      (∀ x ≥ x₀, 1 / M₀ ≤ 1 / M - lam x ∧ 0 < 1 - M * lam x ∧ 1 / m + mu_pert x ≤ 1 / m₀) ∧
      (∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, x / M₀ ≤ x / t + h x t ∧ x / t + h x t ≤ x / m₀) ∧
      let T : ℝ → ℝ := perturbedRecurrenceSol μ m M m₀ M₀ x₀ δ N_step
      0 < abExponent μ m M ∧ abPhi μ m M (abExponent μ m M) = 1 ∧
      Measurable T ∧ (∀ x : ℝ, 1 ≤ T x) ∧ (∀ x < x₀, T x = 1) ∧
      (∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (m₀ * x₀), a₀ ≤ T x ∧ T x ≤ a₁) ∧
      (∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc m M) μ) ∧
      (∀ x ≥ x₀, T x = ∫ t in Set.Icc m M, T (x / t + h x t) ∂μ) := by
  have hm := hm₀.trans hm₀m; have hM₀_pos := ((zero_lt_one.trans hm).trans_le hmM).trans hMM₀
  have hμ_Icc : 1 < (μ (Set.Icc m M)).toReal := by rwa [measure_Icc_toReal_eq_univ_nec hμ_supp]
  obtain ⟨N_step, hN_gt⟩ := pow_unbounded_of_one_lt (2 : ℝ) hm₀
  obtain ⟨r, hr_gt⟩ := pow_unbounded_of_one_lt M₀ hm₀
  obtain ⟨x₀, hx₀_min, hx₀_M₀, hcoeff, hh_eq⟩ := exists_x0_perturbation_bounds
    (x_min := max 4 M₀ + 1) hm₀ hm₀m hmM hMM₀ hlam_nn hmu_nn hlam_lim hmu_lim
  have hx₀_gt := (lt_add_one (max 4 M₀)).trans_le hx₀_min; have hx₀_pos := hM₀_pos.trans hx₀_M₀
  have hx₀_ge1 : 1 ≤ x₀ := by linarith [le_max_left (4 : ℝ) M₀]
  have hδ_bd : ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, x / M₀ ≤ x / t + δ x ∧ x / t + δ x ≤ x / m₀ :=
    fun x hx t ht ↦ by
      rw [hδ_eq x (hx₀_ge1.trans hx) t]; have he := hh_eq h (hh_mem x₀ hx₀_ge1) x hx t ht
      exact ⟨he.1.1.trans he.1.2.1, he.1.2.2.1.trans he.1.2.2.2⟩
  exact ⟨x₀, N_step, r, hx₀_gt,
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, pow_zero] at hr_gt; linarith, hx₀_ge1,
    fun _ hx ↦ (one_le_div hM₀_pos).mpr (((le_max_right (4 : ℝ) M₀).trans_lt hx₀_gt).le.trans hx),
    fun q x hx ↦ (le_div_iff₀ hM₀_pos).mpr ((mul_le_mul_of_nonneg_left hr_gt.le (mul_nonneg
      hx₀_pos.le (pow_nonneg (zero_lt_one.trans hm₀).le _))).trans
      (hx.trans_eq' (by rw [mul_assoc, ← pow_add, add_mul, one_mul]))),
    fun _ ↦ hx₀_ge1.trans (le_mul_of_one_le_right hx₀_pos.le (one_le_pow₀ hm₀.le)),
    fun x hx ↦ ⟨(hcoeff x hx).1, (hcoeff x hx).2.2.1, (hcoeff x hx).2.2.2⟩,
    fun x hx t ht ↦ by simpa [hδ_eq x (hx₀_ge1.trans hx) t] using hδ_bd x hx t ht,
    (abExponent_pos_iff hm hμ_Icc.le).mpr hμ_Icc, abPhi_abExponent hm hμ_Icc.le,
    perturbedRecurrenceSol_measurable hδ_meas,
    fun x ↦ (perturbedRecurrenceStage_bounds x₀ hμ_supp hμ_gt.le hδ_meas _ x).1,
    fun x hx ↦ perturbedRecurrenceSol_eq_one_of_lt _ _ _ _ _ _ _ _ hx,
    perturbedRecurrenceSol_bdd_init hm₀ hN_gt.le hx₀_pos hμ_supp hμ_gt.le hδ_meas
      fun x hx t ht ↦ (hδ_bd x hx t ht).2,
    fun x hx ↦ (perturbedRecurrenceSol_integrableOn hm₀ hN_gt.le hx₀_pos hμ_supp hμ_gt.le hδ_meas
      (fun z hz s hs ↦ (hδ_bd z hz s hs).2) x hx).congr_fun
      (fun t _ ↦ by rw [hδ_eq x (hx₀_ge1.trans hx) t]) measurableSet_Icc,
    fun x hx ↦ (perturbedRecurrenceSol_rec hm₀ hN_gt.le hx₀_M₀ hM₀_pos hδ_bd x hx).trans
      (setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by rw [hδ_eq x (hx₀_ge1.trans hx) t])⟩

private lemma necessity_of_not_integrableOn_mu_given {μ : Measure ℝ} {m M m₀ M₀ : ℝ}
    {lam mu_pert : ℝ → ℝ} [IsFiniteMeasure μ] (hm₀ : 1 < m₀) (hm₀m : m₀ < m)
    (hmM : m ≤ M) (hMM₀ : M < M₀) (hμ_supp : μ (Set.Icc m M)ᶜ = 0)
    (hμ_gt : 1 < (μ Set.univ).toReal)
    (hlam_nn : ∀ x ≥ 1, 0 ≤ lam x) (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hmu_anti : AntitoneOn mu_pert (Set.Ici 1)) (hmu_nn : ∀ x ≥ 1, 0 ≤ mu_pert x)
    (hmu_lim : Tendsto mu_pert atTop (𝓝 0))
    (hmu_nint : ¬ IntegrableOn (fun t ↦ mu_pert t / t) (Set.Ioi 1) volume) :
    ∃ (x₀ : ℝ) (T : ℝ → ℝ), max 4 M₀ < x₀ ∧
      (∀ x ≥ x₀, 1 / M₀ ≤ 1 / M - lam x ∧ 1 / m + mu_pert x ≤ 1 / m₀) ∧
      (fun x _ ↦ x * mu_pert x) ∈ PerturbationClass m M x₀ lam mu_pert ∧ Measurable T ∧
      (∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (m₀ * x₀), a₀ ≤ T x ∧ T x ≤ a₁) ∧
      (∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + x * mu_pert x)) (Set.Icc m M) μ) ∧
      (∀ x ≥ x₀, T x = ∫ t in Set.Icc m M, T (x / t + x * mu_pert x) ∂μ) ∧
      ¬ (T =Θ[atTop] fun x : ℝ ↦ x ^ abExponent μ m M) := by
  have hm_pos := (zero_lt_one.trans hm₀).trans hm₀m
  let δ := fun x : ℝ ↦ x * (if 1 ≤ x then mu_pert x else mu_pert 1)
  let h := fun x (_ : ℝ) ↦ x * mu_pert x
  have hh_mem : ∀ x₀ ≥ 1, h ∈ PerturbationClass m M x₀ lam mu_pert := fun x₀ hx₀ ↦
    (mem_perturbationClass_iff ..).mpr fun x hx _ _ ↦
      ⟨by dsimp [h]; nlinarith [hlam_nn x (hx₀.trans hx), hmu_nn x (hx₀.trans hx)], le_rfl⟩
  obtain ⟨x₀, N_step, r, hx₀_gt, hr_pos, hx₀_ge1, hdiv1, hstep, hi, hcoeff, h_bd,
    hp_pos, hp_eq, hT_meas, hT_ge1, _, hT_bd, hInt, hrec⟩ :=
    perturbed_witness_setup δ h hm₀ hm₀m hmM hMM₀ hμ_supp hμ_gt hlam_nn hlam_lim hmu_nn hmu_lim
      (measurable_id.mul (antitone_clamp_measurable hmu_anti))
      (fun x hx _ ↦ by simp [δ, h, hx]) hh_mem
  have hx₀_pos := zero_lt_one.trans_le hx₀_ge1
  let p := abExponent μ m M; let T := perturbedRecurrenceSol μ m M m₀ M₀ x₀ δ N_step
  have hy_ge : ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, x / t ≤ x / t + h x t := fun x hx _ _ ↦ by
    dsimp [h]; linarith [mul_nonneg (hx₀_pos.trans_le hx).le (hmu_nn x (hx₀_ge1.trans hx))]
  let ψ : ℕ → ℝ := fun q ↦
    (1 / x₀ ^ p) * ∏ i ∈ Finset.range q, (1 + m * mu_pert (x₀ * m₀ ^ ((i + 2) * r))) ^ p
  have hψ_nn : ∀ q : ℕ, 0 ≤ ψ q := fun _ ↦ mul_nonneg (by positivity) (Finset.prod_nonneg
    fun i _ ↦ Real.rpow_nonneg (by linarith [mul_nonneg hm_pos.le (hmu_nn _ (hi i))]) p)
  have h_outer : ∀ q : ℕ, ∀ x ≥ x₀ * m₀ ^ (q * r), ψ q * x ^ p ≤ T x := fun q ↦ by
    induction q with
    | zero =>
      intro x hx; rw [zero_mul, pow_zero, mul_one] at hx; rw [show ψ 0 = 1 / x₀ ^ p by simp [ψ]]
      exact extend_rpow_lower hm₀ hm_pos hx₀_pos hp_pos.le hp_eq (by positivity) le_rfl
        hInt hrec hdiv1 h_bd hy_ge (fun z hz ↦ le_trans (by
          rw [one_div_mul_eq_div, div_le_one (Real.rpow_pos_of_pos hx₀_pos p)]
          exact Real.rpow_le_rpow (zero_le_one.trans hz.1) hz.2.le hp_pos.le) (hT_ge1 z))
        x (hx₀_ge1.trans hx)
    | succ q ih =>
      have hx₀_B : x₀ ≤ x₀ * m₀ ^ ((q + 2) * r) :=
        le_mul_of_one_le_right hx₀_pos.le (one_le_pow₀ hm₀.le)
      refine extend_rpow_lower hm₀ hm_pos hx₀_pos hp_pos.le hp_eq (hψ_nn (q + 1)) hx₀_B hInt
        hrec (hstep (q + 1)) h_bd hy_ge fun x hx ↦ ?_
      have hx_x₀ := (le_mul_of_one_le_right hx₀_pos.le (one_le_pow₀ hm₀.le)).trans hx.1
      have hx_pos := hx₀_pos.trans_le hx_x₀
      refine rec_rpow_mono_lower hm_pos hp_eq (hInt x hx_x₀) (hrec x hx_x₀) fun t ht ↦ ?_
      have ht0 := hm_pos.trans_le ht.1
      have hfp : 0 ≤ 1 + m * mu_pert (x₀ * m₀ ^ ((q + 2) * r)) :=
        add_nonneg zero_le_one (mul_nonneg hm_pos.le (hmu_nn _ (hi q)))
      have h_mu_low : 1 + m * mu_pert (x₀ * m₀ ^ ((q + 2) * r)) ≤ 1 + t * mu_pert x := by
        nlinarith [ht.1, hmu_nn _ (hi q), hmu_anti (hx₀_ge1.trans hx_x₀) (hi q) hx.2.le]
      calc (ψ (q + 1) * x ^ p) * t ^ (-p) = ψ q * ((x / t) ^ p *
            (1 + m * mu_pert (x₀ * m₀ ^ ((q + 2) * r))) ^ p) := by dsimp [ψ]; rw [
              Finset.prod_range_succ, div_rpow_eq_mul_rpow_neg hx_pos.le ht0.le]; ring
        _ ≤ ψ q * (x / t + h x t) ^ p := mul_le_mul_of_nonneg_left (by
            rw [show x / t + h x t = (x / t) * (1 + t * mu_pert x) by
                dsimp [h]; field_simp [ht0.ne'],
              Real.mul_rpow (div_nonneg hx_pos.le ht0.le) (hfp.trans h_mu_low)]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hfp h_mu_low hp_pos.le)
              (Real.rpow_nonneg (div_nonneg hx_pos.le ht0.le) p)) (hψ_nn q)
        _ ≤ T (x / t + h x t) := ih _ ((hstep q x hx.1).trans (h_bd x hx_x₀ t ht).1)
  exact ⟨x₀, T, hx₀_gt, fun x hx ↦ ⟨(hcoeff x hx).1, (hcoeff x hx).2.2⟩, hh_mem x₀ hx₀_ge1,
    hT_meas, hT_bd, hInt, hrec, not_isTheta_of_lower_ratio_tendsto_atTop
      ((tendsto_prod_one_add_rpow_atTop hp_pos (fun i ↦ mul_nonneg hm_pos.le (hmu_nn _ (hi i)))
        (not_summable_mul_shift hmu_anti hmu_nn hx₀_ge1 hm₀ hr_pos hm_pos hmu_nint))
        |>.const_mul_atTop (div_pos one_pos (Real.rpow_pos_of_pos hx₀_pos p))) h_outer⟩

/-- Necessity of $\int_1^\infty \frac{\mu(t)}{t}\,dt < \infty$ when $\|\mu\| > 1$. -/
theorem necessity_of_not_integrableOn_mu {μ : Measure ℝ} {m M : ℝ} {lam mu_pert : ℝ → ℝ}
    [IsFiniteMeasure μ] (hm : 1 < m) (hmM : m ≤ M) (hμ_supp : μ (Set.Icc m M)ᶜ = 0)
    (hμ_gt : 1 < (μ Set.univ).toReal)
    (hlam_nn : ∀ x ≥ 1, 0 ≤ lam x) (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hmu_anti : AntitoneOn mu_pert (Set.Ici 1)) (hmu_nn : ∀ x ≥ 1, 0 ≤ mu_pert x)
    (hmu_lim : Tendsto mu_pert atTop (𝓝 0))
    (hmu_nint : ¬ IntegrableOn (fun t ↦ mu_pert t / t) (Set.Ioi 1) volume) :
    ∃ (m₀ M₀ x₀ : ℝ) (T : ℝ → ℝ),
      let h : ℝ → ℝ → ℝ := fun x _ ↦ x * mu_pert x
      let g : ℝ → ℝ := fun _ ↦ 0
      1 < m₀ ∧ m₀ < m ∧ M < M₀ ∧ max 4 M₀ < x₀ ∧
        (∀ x ≥ x₀, 1 / M₀ ≤ 1 / M - lam x ∧ 1 / m + mu_pert x ≤ 1 / m₀) ∧
        h ∈ PerturbationClass m M x₀ lam mu_pert ∧
        Measurable T ∧
        (∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (m₀ * x₀), a₀ ≤ T x ∧ T x ≤ a₁) ∧
        (∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc m M) μ) ∧
        (∀ x ≥ x₀,
          T x = (∫ t in Set.Icc m M, T (x / t + h x t) ∂μ) + g x) ∧
        ¬ (T =Θ[atTop] (fun x : ℝ ↦ x ^ abExponent μ m M *
          (1 + ∫ t in x₀..x, t ^ (-abExponent μ m M - 1) * g t))) := by
  obtain ⟨x₀, T, hx₀, hbd, hh, hTm, hTbd, hInt, hrec, hnot⟩ :=
    necessity_of_not_integrableOn_mu_given (m₀ := (1 + m) / 2) (M₀ := M + 1) (by linarith)
      (by linarith) hmM (lt_add_one M) hμ_supp hμ_gt hlam_nn hlam_lim hmu_anti hmu_nn hmu_lim
      hmu_nint
  exact ⟨(1 + m) / 2, M + 1, x₀, T, by linarith, by linarith, lt_add_one M, hx₀, hbd, hh, hTm,
    hTbd, hInt, fun x hx ↦ by dsimp; rw [add_zero]; exact hrec x hx, not_isTheta_zero_rhs hnot⟩

private lemma necessity_of_not_integrableOn_lam_given {μ : Measure ℝ} {m M m₀ M₀ : ℝ}
    {lam mu_pert : ℝ → ℝ} [IsFiniteMeasure μ] (hm₀ : 1 < m₀) (hm₀m : m₀ < m)
    (hmM : m ≤ M) (hMM₀ : M < M₀) (hμ_supp : μ (Set.Icc m M)ᶜ = 0)
    (hμ_gt : 1 < (μ Set.univ).toReal)
    (hlam_anti : AntitoneOn lam (Set.Ici 1)) (hlam_nn : ∀ x ≥ 1, 0 ≤ lam x)
    (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hmu_nn : ∀ x ≥ 1, 0 ≤ mu_pert x) (hmu_lim : Tendsto mu_pert atTop (𝓝 0))
    (hlam_nint : ¬ IntegrableOn (fun t ↦ lam t / t) (Set.Ioi 1) volume) :
    ∃ (x₀ : ℝ) (T : ℝ → ℝ), max 4 M₀ < x₀ ∧
      (∀ x ≥ x₀, 1 / M₀ ≤ 1 / M - lam x ∧ 1 / m + mu_pert x ≤ 1 / m₀) ∧
      (fun x _ ↦ -x * lam x) ∈ PerturbationClass m M x₀ lam mu_pert ∧ Measurable T ∧
      (∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (m₀ * x₀), a₀ ≤ T x ∧ T x ≤ a₁) ∧
      (∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + -x * lam x)) (Set.Icc m M) μ) ∧
      (∀ x ≥ x₀, T x = ∫ t in Set.Icc m M, T (x / t + -x * lam x) ∂μ) ∧
      ¬ (T =Θ[atTop] fun x : ℝ ↦ x ^ abExponent μ m M) := by
  have hm_pos := (zero_lt_one.trans hm₀).trans hm₀m
  let δ := fun x : ℝ ↦ -x * (if 1 ≤ x then lam x else lam 1)
  let h := fun x (_ : ℝ) ↦ -x * lam x
  have hh_mem : ∀ x₀ ≥ 1, h ∈ PerturbationClass m M x₀ lam mu_pert := fun x₀ hx₀ ↦
    (mem_perturbationClass_iff ..).mpr fun x hx _ _ ↦
      ⟨le_rfl, by dsimp [h]; nlinarith [hlam_nn x (hx₀.trans hx), hmu_nn x (hx₀.trans hx)]⟩
  obtain ⟨x₀, N_step, r, hx₀_gt, hr_pos, hx₀_ge1, hdiv1, hstep, hi, hcoeff, h_bd,
    hp_pos, hp_eq, hT_meas, hT_ge1, hT_lt, hT_bd, hInt, hrec⟩ :=
    perturbed_witness_setup δ h hm₀ hm₀m hmM hMM₀ hμ_supp hμ_gt hlam_nn hlam_lim hmu_nn hmu_lim
      (measurable_id.neg.mul (antitone_clamp_measurable hlam_anti))
      (fun x hx _ ↦ by simp [δ, h, hx]) hh_mem
  have hx₀_pos := zero_lt_one.trans_le hx₀_ge1
  let p := abExponent μ m M; let T := perturbedRecurrenceSol μ m M m₀ M₀ x₀ δ N_step
  have hy_le : ∀ x ≥ x₀, ∀ t ∈ Set.Icc m M, x / t + h x t ≤ x / t := fun x hx _ _ ↦ by
    dsimp [h]; linarith [mul_nonneg (hx₀_pos.trans_le hx).le (hlam_nn x (hx₀_ge1.trans hx))]
  have hv_bd : ∀ i : ℕ, 0 ≤ m * lam (x₀ * m₀ ^ ((i + 2) * r)) ∧
      m * lam (x₀ * m₀ ^ ((i + 2) * r)) ≤ 1 := fun i ↦ by
    have hM := (hcoeff _ (le_mul_of_one_le_right hx₀_pos.le
      (one_le_pow₀ hm₀.le (n := (i + 2) * r)))).2.1
    exact ⟨mul_nonneg hm_pos.le (hlam_nn _ (hi i)),
      by linarith [mul_le_mul_of_nonneg_right hmM (hlam_nn _ (hi i))]⟩
  let Ψ : ℕ → ℝ := fun q ↦ ∏ i ∈ Finset.range q, (1 - m * lam (x₀ * m₀ ^ ((i + 2) * r))) ^ p
  have hΨ_nn : ∀ q : ℕ, 0 ≤ Ψ q := fun _ ↦
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (by linarith [(hv_bd i).2]) p
  have h_outer : ∀ q : ℕ, ∀ x ≥ x₀ * m₀ ^ (q * r), T x ≤ Ψ q * x ^ p := fun q ↦ by
    induction q with
    | zero =>
      intro x hx; rw [zero_mul, pow_zero, mul_one] at hx; rw [show Ψ 0 = 1 by simp [Ψ]]
      exact extend_rpow_upper hm₀ hm_pos hx₀_pos hp_pos.le hp_eq zero_le_one zero_le_one
        le_rfl hInt hrec hdiv1 h_bd hy_le
        (fun z hz ↦ by rw [hT_lt z hz.2, one_mul]; exact Real.one_le_rpow hz.1 hp_pos.le)
        x (hx₀_ge1.trans hx)
    | succ q ih =>
      have hx₀_B : x₀ ≤ x₀ * m₀ ^ ((q + 2) * r) :=
        le_mul_of_one_le_right hx₀_pos.le (one_le_pow₀ hm₀.le)
      refine extend_rpow_upper hm₀ hm_pos hx₀_pos hp_pos.le hp_eq (hΨ_nn (q + 1)) (by positivity)
        hx₀_B hInt hrec (hstep (q + 1)) h_bd hy_le fun x hx ↦ ?_
      have hx_x₀ := (le_mul_of_one_le_right hx₀_pos.le (one_le_pow₀ hm₀.le)).trans hx.1
      have hx_pos := hx₀_pos.trans_le hx_x₀
      refine rec_rpow_mono_upper hm_pos hp_eq (hInt x hx_x₀) (hrec x hx_x₀) fun t ht ↦ ?_
      have ht0 := hm_pos.trans_le ht.1
      have h_lam_up : 1 - t * lam x ≤ 1 - m * lam (x₀ * m₀ ^ ((q + 2) * r)) := by
        nlinarith [ht.1, hlam_nn _ (hi q), hlam_anti (hx₀_ge1.trans hx_x₀) (hi q) hx.2.le]
      have h_tlam_nn : 0 ≤ 1 - t * lam x := by
        linarith [mul_le_mul_of_nonneg_right ht.2 (hlam_nn x (hx₀_ge1.trans hx_x₀)),
          (hcoeff x hx_x₀).2.1]
      calc T (x / t + h x t) ≤ Ψ q * (x / t + h x t) ^ p :=
            ih _ ((hstep q x hx.1).trans (h_bd x hx_x₀ t ht).1)
        _ ≤ Ψ q * ((x / t) ^ p * (1 - m * lam (x₀ * m₀ ^ ((q + 2) * r))) ^ p) :=
            mul_le_mul_of_nonneg_left (by
              rw [show x / t + h x t = (x / t) * (1 - t * lam x) by
                  dsimp [h]; field_simp [ht0.ne']; ring,
                Real.mul_rpow (div_nonneg hx_pos.le ht0.le) h_tlam_nn]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h_tlam_nn h_lam_up hp_pos.le)
                (Real.rpow_nonneg (div_nonneg hx_pos.le ht0.le) p)) (hΨ_nn q)
        _ = (Ψ (q + 1) * x ^ p) * t ^ (-p) := by dsimp [Ψ]; rw [
            Finset.prod_range_succ, div_rpow_eq_mul_rpow_neg hx_pos.le ht0.le]; ring
  exact ⟨x₀, T, hx₀_gt, fun x hx ↦ ⟨(hcoeff x hx).1, (hcoeff x hx).2.2⟩, hh_mem x₀ hx₀_ge1,
    hT_meas, hT_bd, hInt, hrec, not_isTheta_of_upper_ratio_tendsto_zero
      (tendsto_prod_one_sub_rpow_zero hp_pos hv_bd
        (not_summable_mul_shift hlam_anti hlam_nn hx₀_ge1 hm₀ hr_pos hm_pos hlam_nint))
      (fun x _ ↦ zero_le_one.trans (hT_ge1 x)) h_outer⟩

/-- Necessity of $\int_1^\infty \frac{\lambda(t)}{t}\,dt < \infty$ when $\|\mu\| > 1$. -/
theorem necessity_of_not_integrableOn_lam {μ : Measure ℝ} {m M : ℝ} {lam mu_pert : ℝ → ℝ}
    [IsFiniteMeasure μ] (hm : 1 < m) (hmM : m ≤ M) (hμ_supp : μ (Set.Icc m M)ᶜ = 0)
    (hμ_gt : 1 < (μ Set.univ).toReal)
    (hlam_anti : AntitoneOn lam (Set.Ici 1)) (hlam_nn : ∀ x ≥ 1, 0 ≤ lam x)
    (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hmu_nn : ∀ x ≥ 1, 0 ≤ mu_pert x) (hmu_lim : Tendsto mu_pert atTop (𝓝 0))
    (hlam_nint : ¬ IntegrableOn (fun t ↦ lam t / t) (Set.Ioi 1) volume) :
    ∃ (m₀ M₀ x₀ : ℝ) (T : ℝ → ℝ),
      let h : ℝ → ℝ → ℝ := fun x _ ↦ -x * lam x
      let g : ℝ → ℝ := fun _ ↦ 0
      1 < m₀ ∧ m₀ < m ∧ M < M₀ ∧ max 4 M₀ < x₀ ∧
        (∀ x ≥ x₀, 1 / M₀ ≤ 1 / M - lam x ∧ 1 / m + mu_pert x ≤ 1 / m₀) ∧
        h ∈ PerturbationClass m M x₀ lam mu_pert ∧
        Measurable T ∧
        (∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (m₀ * x₀), a₀ ≤ T x ∧ T x ≤ a₁) ∧
        (∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc m M) μ) ∧
        (∀ x ≥ x₀,
          T x = (∫ t in Set.Icc m M, T (x / t + h x t) ∂μ) + g x) ∧
        ¬ (T =Θ[atTop] (fun x : ℝ ↦ x ^ abExponent μ m M *
          (1 + ∫ t in x₀..x, t ^ (-abExponent μ m M - 1) * g t))) := by
  obtain ⟨x₀, T, hx₀, hbd, hh, hTm, hTbd, hInt, hrec, hnot⟩ :=
    necessity_of_not_integrableOn_lam_given (m₀ := (1 + m) / 2) (M₀ := M + 1) (by linarith)
      (by linarith) hmM (lt_add_one M) hμ_supp hμ_gt hlam_anti hlam_nn hlam_lim hmu_nn hmu_lim
      hlam_nint
  exact ⟨(1 + m) / 2, M + 1, x₀, T, by linarith, by linarith, lt_add_one M, hx₀, hbd, hh, hTm,
    hTbd, hInt, fun x hx ↦ by dsimp; rw [add_zero]; exact hrec x hx, not_isTheta_zero_rhs hnot⟩

private lemma concrete_dirac3_package {a : ℝ} (ha : 1 < a) {lam mu_pert : ℝ → ℝ} (f : ℝ → ℝ)
    (hw : ∀ {μ : Measure ℝ} [IsFiniteMeasure μ], μ (Set.Icc 3 3)ᶜ = 0 →
      1 < (μ Set.univ).toReal → ∃ (x₀ : ℝ) (T : ℝ → ℝ), max 4 (4 : ℝ) < x₀ ∧
        (∀ x ≥ x₀, 1 / (4 : ℝ) ≤ 1 / 3 - lam x ∧ 1 / 3 + mu_pert x ≤ 1 / 2) ∧
        (fun x _ ↦ f x) ∈ PerturbationClass 3 3 x₀ lam mu_pert ∧ Measurable T ∧
        (∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (2 * x₀), a₀ ≤ T x ∧ T x ≤ a₁) ∧
        (∀ x ≥ x₀, T x = ∫ t in Set.Icc 3 3, T (x / t + f x) ∂μ) ∧
        ¬ (T =Θ[atTop] fun x : ℝ ↦ x ^ abExponent μ 3 3)) :
    let μ : Measure ℝ := (ENNReal.ofReal a) • Measure.dirac (3 : ℝ)
    ∃ (x₀ : ℝ) (T : ℝ → ℝ) (h : ℝ → ℝ → ℝ),
      4 < x₀ ∧ (∀ x ≥ x₀, 1 / 4 ≤ 1 / 3 - lam x ∧ 1 / 3 + mu_pert x ≤ 1 / 2) ∧
      h ∈ PerturbationClass 3 3 x₀ lam mu_pert ∧ (∀ x, h x 3 = f x) ∧ Measurable T ∧
      (∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (2 * x₀), a₀ ≤ T x ∧ T x ≤ a₁) ∧
      (∀ x ≥ x₀, T x = a * T (x / 3 + h x 3)) ∧
      (∀ x ≥ x₀, T x = ∫ t in Set.Icc 3 3, T (x / t + h x t) ∂μ) ∧
      ¬ (T =Θ[atTop] fun x : ℝ ↦ x ^ Real.logb 3 a) := by
  intro μ; obtain ⟨hfin, hsupp, huniv, hp⟩ := dirac3_smul_props ha.le
  obtain ⟨x₀, T, hx₀, hbd, hh, hTm, hTbd, hrec, hnot⟩ :=
    @hw μ hfin hsupp (by rw [huniv]; exact ha)
  refine ⟨x₀, T, fun x _ ↦ f x, (le_max_left (4 : ℝ) 4).trans_lt hx₀, hbd, hh, fun _ ↦ rfl,
    hTm, hTbd, fun x hx ↦ ?_, hrec, by dsimp only [μ] at hnot; rw [hp] at hnot; exact hnot⟩
  rw [hrec x hx]; dsimp only [μ]
  rw [show (ENNReal.ofReal a) • Measure.dirac (3 : ℝ) = diracBranchMeasure
      (fun _ : Unit ↦ a) (fun _ : Unit ↦ (3 : ℝ)) by rw [diracBranchMeasure_def]; simp,
    integral_diracBranchMeasure_eq_sum (fun _ ↦ zero_le_one.trans ha.le)
      (fun _ ↦ ⟨le_rfl, le_rfl⟩), Fintype.sum_unique]

/-- Concrete necessity witness for divergent $\int_1^\infty \frac{\mu(t)}{t}\,dt$:
$\mu = a \delta_3$ ($a > 1$), $m = M = 3$, $m_0 = 2$, $M_0 = 4$, $p = \log_3 a$,
$h(x, t) = x \mu(x)$, $g \equiv 0$. -/
theorem necessity_mu_concrete_a_gt_1_b_3 {a : ℝ} (ha : 1 < a) {lam mu_pert : ℝ → ℝ}
    (hlam_nn : ∀ x ≥ 1, 0 ≤ lam x) (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hmu_anti : AntitoneOn mu_pert (Set.Ici 1)) (hmu_nn : ∀ x ≥ 1, 0 ≤ mu_pert x)
    (hmu_lim : Tendsto mu_pert atTop (𝓝 0))
    (hmu_nint : ¬ IntegrableOn (fun t ↦ mu_pert t / t) (Set.Ioi 1) volume) :
    let μ : Measure ℝ := (ENNReal.ofReal a) • Measure.dirac (3 : ℝ)
    ∃ (x₀ : ℝ) (T : ℝ → ℝ) (h : ℝ → ℝ → ℝ),
      4 < x₀ ∧
      (∀ x ≥ x₀, 1 / 4 ≤ 1 / 3 - lam x ∧ 1 / 3 + mu_pert x ≤ 1 / 2) ∧
      h ∈ PerturbationClass 3 3 x₀ lam mu_pert ∧
      (∀ x, h x 3 = x * mu_pert x) ∧ Measurable T ∧
      (∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (2 * x₀), a₀ ≤ T x ∧ T x ≤ a₁) ∧
      (∀ x ≥ x₀, T x = a * T (x / 3 + h x 3)) ∧
      (∀ x ≥ x₀, T x = ∫ t in Set.Icc 3 3, T (x / t + h x t) ∂μ) ∧
      ¬ (T =Θ[atTop] fun x : ℝ ↦ x ^ Real.logb 3 a) :=
  concrete_dirac3_package ha (fun x ↦ x * mu_pert x) fun hs hu ↦
    let ⟨x₀, T, hx₀, hbd, hh, hTm, hTbd, _, hrec, hnot⟩ :=
      necessity_of_not_integrableOn_mu_given (m₀ := 2) (M₀ := 4) (by norm_num) (by norm_num)
        le_rfl (by norm_num) hs hu hlam_nn hlam_lim hmu_anti hmu_nn hmu_lim hmu_nint
    ⟨x₀, T, hx₀, hbd, hh, hTm, hTbd, hrec, hnot⟩

/-- Concrete necessity witness for divergent $\int_1^\infty \frac{\lambda(t)}{t}\,dt$:
$\mu = a \delta_3$ ($a > 1$), $m = M = 3$, $m_0 = 2$, $M_0 = 4$, $p = \log_3 a$,
$h(x, t) = -x \lambda(x)$, $g \equiv 0$. -/
theorem necessity_lam_concrete_a_gt_1_b_3 {a : ℝ} (ha : 1 < a) {lam mu_pert : ℝ → ℝ}
    (hlam_anti : AntitoneOn lam (Set.Ici 1)) (hlam_nn : ∀ x ≥ 1, 0 ≤ lam x)
    (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hmu_nn : ∀ x ≥ 1, 0 ≤ mu_pert x) (hmu_lim : Tendsto mu_pert atTop (𝓝 0))
    (hlam_nint : ¬ IntegrableOn (fun t ↦ lam t / t) (Set.Ioi 1) volume) :
    let μ : Measure ℝ := (ENNReal.ofReal a) • Measure.dirac (3 : ℝ)
    ∃ (x₀ : ℝ) (T : ℝ → ℝ) (h : ℝ → ℝ → ℝ),
      4 < x₀ ∧
      (∀ x ≥ x₀, 1 / 4 ≤ 1 / 3 - lam x ∧ 1 / 3 + mu_pert x ≤ 1 / 2) ∧
      h ∈ PerturbationClass 3 3 x₀ lam mu_pert ∧
      (∀ x, h x 3 = -x * lam x) ∧ Measurable T ∧
      (∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (2 * x₀), a₀ ≤ T x ∧ T x ≤ a₁) ∧
      (∀ x ≥ x₀, T x = a * T (x / 3 + h x 3)) ∧
      (∀ x ≥ x₀, T x = ∫ t in Set.Icc 3 3, T (x / t + h x t) ∂μ) ∧
      ¬ (T =Θ[atTop] fun x : ℝ ↦ x ^ Real.logb 3 a) :=
  concrete_dirac3_package ha (fun x ↦ -x * lam x) fun hs hu ↦
    let ⟨x₀, T, hx₀, hbd, hh, hTm, hTbd, _, hrec, hnot⟩ :=
      necessity_of_not_integrableOn_lam_given (m₀ := 2) (M₀ := 4) (by norm_num) (by norm_num)
        le_rfl (by norm_num) hs hu hlam_anti hlam_nn hlam_lim hmu_nn hmu_lim hlam_nint
    ⟨x₀, T, hx₀, hbd, hh, hTm, hTbd, hrec, hnot⟩

/-- Full necessary and sufficient characterization for a fixed measure $\mu$
with $\|\mu\| > 1$. -/
theorem akra_bazzi_perturbation_iff_of_measure_gt_one {μ : Measure ℝ} {m M : ℝ}
    {lam mu_pert : ℝ → ℝ} [IsFiniteMeasure μ] (hm : 1 < m) (hmM : m ≤ M)
    (hμ_supp : μ (Set.Icc m M)ᶜ = 0) (hμ_gt : 1 < (μ Set.univ).toReal)
    (hlam_anti : AntitoneOn lam (Set.Ici 1)) (hlam_nn : ∀ x ≥ 1, 0 ≤ lam x)
    (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hmu_anti : AntitoneOn mu_pert (Set.Ici 1)) (hmu_nn : ∀ x ≥ 1, 0 ≤ mu_pert x)
    (hmu_lim : Tendsto mu_pert atTop (𝓝 0)) :
    (∀ (m₀ M₀ x_g x₀ : ℝ) (T g : ℝ → ℝ) (h : ℝ → ℝ → ℝ),
      1 < m₀ → m₀ ≤ m → M ≤ M₀ → max M₀ (M₀ * x_g) < x₀ →
      Asymptotics.IsORegularOn g x_g → Measurable g →
      (∀ x ≥ x₀, 1 / M₀ ≤ 1 / M - lam x) → (∀ x ≥ x₀, 1 / m + mu_pert x ≤ 1 / m₀) →
      h ∈ PerturbationClass m M x₀ lam mu_pert →
      (∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (m₀ * x₀), a₀ ≤ T x ∧ T x ≤ a₁) →
      (∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc m M) μ) →
      (∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t + h x t) ∂μ) + g x) →
      T =Θ[atTop] (fun x : ℝ ↦ x ^ abExponent μ m M *
        (1 + ∫ t in x₀..x, t ^ (-abExponent μ m M - 1) * g t))) ↔
      IntegrableOn (fun t ↦ lam t / t) (Set.Ioi 1) volume ∧
        IntegrableOn (fun t ↦ mu_pert t / t) (Set.Ioi 1) volume := by
  have hg_or := (Asymptotics.isORegularWindow_const le_rfl one_lt_two).isORegularOn
  have hx0 : ∀ {M₀ x₀ : ℝ}, M < M₀ → max 4 M₀ < x₀ → max M₀ (M₀ * 0) < x₀ := fun hMM₀ hx₀ ↦ by
    rw [mul_zero, max_eq_left (((zero_lt_one.trans hm).trans_le hmM).trans hMM₀).le]
    exact (le_max_right (4 : ℝ) _).trans_lt hx₀
  refine ⟨fun hall ↦ ⟨?_, ?_⟩, fun ⟨hli, hmi⟩ m₀ M₀ x_g x₀ T g h hm₀ hm₀m hMM₀ hx₀
      hg_or' hg_meas hlb hmb hh hTbd hInt hrec ↦ akra_bazzi_perturbation_sufficient hm₀ hm₀m hmM
        hMM₀ hμ_supp hμ_gt.le hx₀ hg_or' hg_meas hlam_anti hlam_nn hli hmu_anti hmu_nn hmi hlb
        hmb hh hTbd hInt hrec⟩ <;> by_contra hni
  · obtain ⟨m₀, M₀, x₀, T, hm₀, hm₀m, hMM₀, hx₀, hbd, hh, _, hTbd, hInt, hrec, hnot⟩ :=
      necessity_of_not_integrableOn_lam hm hmM hμ_supp hμ_gt hlam_anti hlam_nn hlam_lim
        hmu_nn hmu_lim hni
    exact hnot (hall m₀ M₀ 0 x₀ T _ _ hm₀ hm₀m.le hMM₀.le (hx0 hMM₀ hx₀) hg_or
      measurable_const (fun x hx ↦ (hbd x hx).1) (fun x hx ↦ (hbd x hx).2) hh hTbd hInt hrec)
  · obtain ⟨m₀, M₀, x₀, T, hm₀, hm₀m, hMM₀, hx₀, hbd, hh, _, hTbd, hInt, hrec, hnot⟩ :=
      necessity_of_not_integrableOn_mu hm hmM hμ_supp hμ_gt hlam_nn hlam_lim
        hmu_anti hmu_nn hmu_lim hni
    exact hnot (hall m₀ M₀ 0 x₀ T _ _ hm₀ hm₀m.le hMM₀.le (hx0 hMM₀ hx₀) hg_or
      measurable_const (fun x hx ↦ (hbd x hx).1) (fun x hx ↦ (hbd x hx).2) hh hTbd hInt hrec)

/-- Universal necessary and sufficient characterization across all finite measures $\mu$ with
$\|\mu\| \ge 1$ and $1 < m \le M$. -/
theorem akra_bazzi_perturbation_iff_universal {lam mu_pert : ℝ → ℝ}
    (hlam_anti : AntitoneOn lam (Set.Ici 1)) (hlam_nn : ∀ x ≥ 1, 0 ≤ lam x)
    (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hmu_anti : AntitoneOn mu_pert (Set.Ici 1)) (hmu_nn : ∀ x ≥ 1, 0 ≤ mu_pert x)
    (hmu_lim : Tendsto mu_pert atTop (𝓝 0)) :
    (∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (m M m₀ M₀ x_g x₀ : ℝ)
      (T g : ℝ → ℝ) (h : ℝ → ℝ → ℝ),
      1 < m₀ → m₀ ≤ m → m ≤ M → M ≤ M₀ →
      μ (Set.Icc m M)ᶜ = 0 → 1 ≤ (μ Set.univ).toReal →
      max M₀ (M₀ * x_g) < x₀ →
      Asymptotics.IsORegularOn g x_g → Measurable g →
      (∀ x ≥ x₀, 1 / M₀ ≤ 1 / M - lam x) → (∀ x ≥ x₀, 1 / m + mu_pert x ≤ 1 / m₀) →
      h ∈ PerturbationClass m M x₀ lam mu_pert →
      (∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (m₀ * x₀), a₀ ≤ T x ∧ T x ≤ a₁) →
      (∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc m M) μ) →
      (∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t + h x t) ∂μ) + g x) →
      T =Θ[atTop] (fun x : ℝ ↦ x ^ abExponent μ m M *
        (1 + ∫ t in x₀..x, t ^ (-abExponent μ m M - 1) * g t))) ↔
      IntegrableOn (fun t ↦ lam t / t) (Set.Ioi 1) volume ∧
        IntegrableOn (fun t ↦ mu_pert t / t) (Set.Ioi 1) volume := by
  refine ⟨fun hall ↦ ?_, fun ⟨hli, hmi⟩ μ _ m M m₀ M₀ x_g x₀ T g h hm₀ hm₀m hmM hMM₀ hμ_supp
      hμ_ge hx₀ hg_or hg_meas hlb hmb hh hTbd hInt hrec ↦ akra_bazzi_perturbation_sufficient hm₀
        hm₀m hmM hMM₀ hμ_supp hμ_ge hx₀ hg_or hg_meas hlam_anti hlam_nn hli hmu_anti hmu_nn hmi
        hlb hmb hh hTbd hInt hrec⟩
  obtain ⟨hfin, hsupp, huniv, _⟩ := dirac3_smul_props (a := 2) (by norm_num)
  exact (@akra_bazzi_perturbation_iff_of_measure_gt_one ((ENNReal.ofReal 2) • Measure.dirac 3) 3 3
      lam mu_pert hfin (by norm_num) le_rfl hsupp (by rw [huniv]; norm_num) hlam_anti hlam_nn
      hlam_lim hmu_anti hmu_nn hmu_lim).mp
    fun m₀ M₀ x_g x₀ T g h hm₀ hm₀m hMM₀ hx₀ hg_or hg_meas hlb hmb hh hTbd hInt hrec ↦
      hall ((ENNReal.ofReal 2) • Measure.dirac 3) 3 3 m₀ M₀ x_g x₀ T g h hm₀ hm₀m le_rfl hMM₀
        hsupp (by rw [huniv]; norm_num) hx₀ hg_or hg_meas hlb hmb hh hTbd hInt hrec

/-! ### 4. Leighton's $1 / \log^\alpha x$ Perturbations and $\|\mu\| = 1$ Sharpness -/

/-- Clamped Leighton weight $\varphi_\alpha(x) = (\log(\max(\mathrm{e}, x)))^{-\alpha}$. -/
noncomputable def leightonWeight (α x : ℝ) : ℝ := (Real.log (max (Real.exp 1) x)) ^ (-α)

/-- Unapplied definitional unfolding of `leightonWeight`. -/
theorem leightonWeight_def (α : ℝ) :
    leightonWeight α = fun x ↦ (Real.log (max (Real.exp 1) x)) ^ (-α) := by rfl

/-- Applied definitional characterization of `leightonWeight`. -/
@[simp]
theorem leightonWeight_apply (α x : ℝ) :
    leightonWeight α x = (Real.log (max (Real.exp 1) x)) ^ (-α) := by rfl

/-- Exact formula `leightonWeight α x = (Real.log x ^ α)⁻¹` for $x \ge \mathrm{e}$. -/
theorem leightonWeight_eq_inv_log_rpow {α x : ℝ} (hx : Real.exp 1 ≤ x) :
    leightonWeight α x = (Real.log x ^ α)⁻¹ := by
  rw [leightonWeight_apply, max_eq_right hx,
    Real.rpow_neg (Real.log_nonneg ((Real.one_le_exp zero_le_one).trans hx))]

/-- Nonnegativity of `leightonWeight` everywhere. -/
theorem leightonWeight_nonneg (α x : ℝ) : 0 ≤ leightonWeight α x :=
  Real.rpow_nonneg (Real.log_nonneg ((Real.one_le_exp zero_le_one).trans (le_max_left _ _))) _

/-- Antitonicity of `leightonWeight α` on $[1, \infty)$ for $\alpha \ge 0$. -/
theorem leightonWeight_antitoneOn {α : ℝ} (hα : 0 ≤ α) :
    AntitoneOn (leightonWeight α) (Set.Ici 1) := fun x _ y _ hxy ↦
  Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (le_max_left (Real.exp 1) x)))
    (Real.log_le_log ((Real.exp_pos 1).trans_le (le_max_left _ _)) (max_le_max_left _ hxy))
    (neg_nonpos.mpr hα)

/-- Convergence `leightonWeight α x → 0` as $x \to \infty$ for $\alpha > 0$. -/
theorem leightonWeight_tendsto_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (leightonWeight α) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop hα).comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  simp [leightonWeight_apply, max_eq_right hx]

/-- Integral convergence characterization: $\int_1^\infty \frac{\varphi_\alpha(t)}{t}\,dt <
\infty \iff 1 < \alpha$. -/
theorem leightonWeight_div_integrableOn_iff {α : ℝ} :
    IntegrableOn (fun t ↦ leightonWeight α t / t) (Set.Ioi 1) volume ↔ 1 < α := by
  have he1 := Real.one_le_exp zero_le_one; have he_pos := Real.exp_pos 1
  have h_nonneg : ∀ {β : ℝ}, 0 ≤ β →
      (IntegrableOn (fun t ↦ leightonWeight β t / t) (Set.Ioi 1) volume ↔ 1 < β) :=
    fun {β} hβ ↦ by
      rw [antitone_integrableOn_div_iff_summable (leightonWeight_antitoneOn hβ)
        (fun x _ ↦ leightonWeight_nonneg β x) he1 (Real.one_lt_exp_iff.mpr zero_lt_one)]
      simp_rw [fun j : ℕ ↦ show leightonWeight β (Real.exp 1 * Real.exp 1 ^ j) =
          (((j + 1 : ℕ) : ℝ) ^ β)⁻¹ by
        rw [leightonWeight_eq_inv_log_rpow (le_mul_of_one_le_right he_pos.le (one_le_pow₀ he1)),
          Real.log_mul he_pos.ne' (pow_ne_zero j he_pos.ne'), Real.log_pow, Real.log_exp]
        push_cast; ring_nf]
      rw [summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ β)⁻¹) 1, Real.summable_nat_rpow_inv]
  rcases le_or_gt 0 α with hα | hα
  · exact h_nonneg hα
  · refine ⟨fun hint ↦ ?_, fun h1 ↦ by linarith⟩
    have h_meas : AEStronglyMeasurable (fun t : ℝ ↦ leightonWeight 0 t / t)
        (volume.restrict (Set.Ioi 1)) :=
      ((continuousOn_const (c := (1 : ℝ))).div (continuousOn_id' (Set.Ioi 1)) fun t
        (ht : 1 < t) ↦ (zero_lt_one.trans ht).ne').aestronglyMeasurable measurableSet_Ioi |>.congr
        (Eventually.of_forall fun t ↦ by simp [leightonWeight_apply])
    refine absurd (hint.mono' h_meas ?_)
      (by change ¬ IntegrableOn (fun t ↦ leightonWeight 0 t / t) (Set.Ioi 1) volume
          rw [h_nonneg le_rfl]; norm_num)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    simp only [leightonWeight_apply, neg_zero, Real.rpow_zero, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg zero_le_one (zero_lt_one.trans ht).le)]
    exact div_le_div_of_nonneg_right (Real.one_le_rpow (by
      simpa [Real.log_exp] using Real.log_le_log he_pos (le_max_left (Real.exp 1) t))
      (neg_nonneg.mpr hα.le)) (zero_lt_one.trans ht).le

/-- Leighton's sufficiency theorem (`1 < α`): perturbations of size $O(x / \log^\alpha x)$
preserve the Akra–Bazzi $\Theta$ asymptotic. -/
theorem leighton_log_rpow_sufficient {α : ℝ} (hα : 1 < α)
    {μ : Measure ℝ} {m M m₀ M₀ x_g x₀ : ℝ} {T g : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    [IsFiniteMeasure μ] (hm₀ : 1 < m₀) (hm₀m : m₀ ≤ m) (hmM : m ≤ M) (hMM₀ : M ≤ M₀)
    (hμ_supp : μ (Set.Icc m M)ᶜ = 0) (hμ_ge : 1 ≤ (μ Set.univ).toReal)
    (hx₀ : max M₀ (M₀ * x_g) < x₀)
    (hg_or : Asymptotics.IsORegularOn g x_g) (hg_meas : Measurable g)
    (hlam_bd : ∀ x ≥ x₀, 1 / M₀ ≤ 1 / M - leightonWeight α x)
    (hmu_bd : ∀ x ≥ x₀, 1 / m + leightonWeight α x ≤ 1 / m₀)
    (hh : h ∈ PerturbationClass m M x₀ (leightonWeight α) (leightonWeight α))
    (hT_bd : ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (m₀ * x₀), a₀ ≤ T x ∧ T x ≤ a₁)
    (hInt : ∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc m M) μ)
    (hrec : ∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t + h x t) ∂μ) + g x) :
    T =Θ[atTop] (fun x : ℝ ↦ x ^ abExponent μ m M *
      (1 + ∫ t in x₀..x, t ^ (-abExponent μ m M - 1) * g t)) :=
  have hint := leightonWeight_div_integrableOn_iff.mpr hα
  akra_bazzi_perturbation_sufficient hm₀ hm₀m hmM hMM₀ hμ_supp hμ_ge hx₀ hg_or hg_meas
    (leightonWeight_antitoneOn (zero_le_one.trans hα.le)) (fun x _ ↦ leightonWeight_nonneg α x)
    hint (leightonWeight_antitoneOn (zero_le_one.trans hα.le))
    (fun x _ ↦ leightonWeight_nonneg α x) hint hlam_bd hmu_bd hh hT_bd hInt hrec

/-- Leighton's counterexample at $\alpha = 1$ ($a = 2$, $b = 3$, $g \equiv 0$):
$h(x, 3) = x / \log x$ on $[\mathrm{e}, \infty)$ violates $\Theta(x^{\log_3 2})$. -/
theorem leighton_log_one_counterexample :
    let μ : Measure ℝ := (2 : ENNReal) • Measure.dirac (3 : ℝ)
    ∃ (x₀ : ℝ) (T : ℝ → ℝ) (h : ℝ → ℝ → ℝ),
      max 4 (Real.exp 1) < x₀ ∧
      (∀ x ≥ x₀, 1 / 4 ≤ 1 / 3 - leightonWeight 1 x ∧ 1 / 3 + leightonWeight 1 x ≤ 1 / 2) ∧
      h ∈ PerturbationClass 3 3 x₀ (leightonWeight 1) (leightonWeight 1) ∧
      (∀ x ≥ Real.exp 1, h x 3 = x / Real.log x ∧ |h x 3| ≤ x / Real.log x) ∧
      Measurable T ∧
      (∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (2 * x₀), a₀ ≤ T x ∧ T x ≤ a₁) ∧
      (∀ x ≥ x₀, T x = 2 * T (x / 3 + h x 3)) ∧
      (∀ x ≥ x₀, T x = ∫ t in Set.Icc 3 3, T (x / t + h x t) ∂μ) ∧
      ¬ (T =Θ[atTop] fun x : ℝ ↦ x ^ Real.logb 3 2) := by
  obtain ⟨x₀, T, h, hx4, hbd, hh, hh3, hTm, hTbd, hrec2, hrecμ, hnot⟩ :=
    necessity_mu_concrete_a_gt_1_b_3 (a := 2) (by norm_num)
      (fun x _ ↦ leightonWeight_nonneg 1 x) (leightonWeight_tendsto_zero zero_lt_one)
      (leightonWeight_antitoneOn zero_le_one) (fun x _ ↦ leightonWeight_nonneg 1 x)
      (leightonWeight_tendsto_zero zero_lt_one)
      (by rw [leightonWeight_div_integrableOn_iff]; exact lt_irrefl 1)
  have hxe : Real.exp 1 < x₀ := by_contra fun hle ↦ by
    have h1 := (hbd x₀ le_rfl).1
    rw [leightonWeight_apply, max_eq_left (not_lt.mp hle), Real.log_exp] at h1; norm_num at h1
  refine ⟨x₀, T, h, max_lt hx4 hxe, hbd, hh, fun x hx ↦ ?_, hTm, hTbd, hrec2,
    fun x hx ↦ (by simp : (2 : ENNReal) = ENNReal.ofReal 2) ▸ hrecμ x hx, hnot⟩
  have hval : h x 3 = x / Real.log x := by
    rw [hh3 x, leightonWeight_eq_inv_log_rpow hx, Real.rpow_one, div_eq_mul_inv]
  exact ⟨hval, by rw [hval, abs_of_nonneg (div_nonneg ((Real.exp_pos 1).trans_le hx).le
    (Real.log_nonneg ((Real.one_le_exp zero_le_one).trans hx)))]⟩

/-- Fixed-measure boundary sharpness for $\|\mu\| = 1$ ($p = 0$): for $\mu = \delta_3$ and
$\lambda(x) = \mu_{\text{pert}}(x) = \frac{1}{24}\varphi_1(x)$, all hypotheses except
$\|\mu\| > 1$ hold, both $\lambda(t)/t$ and $\mu_{\text{pert}}(t)/t$ diverge, yet every
admissible solution satisfies the Akra–Bazzi $\Theta$ asymptotic. -/
theorem fixed_prob_measure_necessity_counterexample :
    let μ : Measure ℝ := Measure.dirac (3 : ℝ)
    let lam : ℝ → ℝ := fun x ↦ (1 / 24) * leightonWeight 1 x
    let mu_pert : ℝ → ℝ := fun x ↦ (1 / 24) * leightonWeight 1 x
    abExponent μ 3 3 = 0 ∧ (μ Set.univ).toReal = 1 ∧ μ (Set.Icc 3 3)ᶜ = 0 ∧
      AntitoneOn lam (Set.Ici 1) ∧ (∀ x ≥ 1, 0 ≤ lam x) ∧ Tendsto lam atTop (𝓝 0) ∧
      AntitoneOn mu_pert (Set.Ici 1) ∧ (∀ x ≥ 1, 0 ≤ mu_pert x) ∧
      Tendsto mu_pert atTop (𝓝 0) ∧
      ¬ IntegrableOn (fun t ↦ lam t / t) (Set.Ioi 1) volume ∧
      ¬ IntegrableOn (fun t ↦ mu_pert t / t) (Set.Ioi 1) volume ∧
      (∀ x : ℝ, 1 / 4 ≤ 1 / 3 - lam x ∧ 1 / 3 + mu_pert x ≤ 1 / 2) ∧
      ∀ (m₀ M₀ x_g x₀ : ℝ) (T g : ℝ → ℝ) (h : ℝ → ℝ → ℝ),
        1 < m₀ → m₀ ≤ 3 → 3 ≤ M₀ → max M₀ (M₀ * x_g) < x₀ →
        Asymptotics.IsORegularOn g x_g → Measurable g →
        (∀ x ≥ x₀, 1 / M₀ ≤ 1 / 3 - lam x) → (∀ x ≥ x₀, 1 / 3 + mu_pert x ≤ 1 / m₀) →
        h ∈ PerturbationClass 3 3 x₀ lam mu_pert →
        (∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₀ ≤ a₁ ∧ ∀ x ∈ Set.Icc 1 (m₀ * x₀), a₀ ≤ T x ∧ T x ≤ a₁) →
        (∀ x ≥ x₀, IntegrableOn (fun t ↦ T (x / t + h x t)) (Set.Icc 3 3) μ) →
        (∀ x ≥ x₀, T x = (∫ t in Set.Icc 3 3, T (x / t + h x t) ∂μ) + g x) →
        T =Θ[atTop] (fun x : ℝ ↦ x ^ abExponent μ 3 3 *
          (1 + ∫ t in x₀..x, t ^ (-abExponent μ 3 3 - 1) * g t)) := by
  intro μ lam mu_pert
  obtain ⟨hfin, hsupp, huniv, hp⟩ := dirac3_smul_props (a := 1) le_rfl
  rw [show (ENNReal.ofReal 1) • Measure.dirac (3 : ℝ) = μ by simp [μ]] at hfin hsupp huniv hp
  have : IsFiniteMeasure μ := hfin
  have hanti : AntitoneOn lam (Set.Ici 1) := fun x hx y hy hxy ↦
    mul_le_mul_of_nonneg_left (leightonWeight_antitoneOn zero_le_one hx hy hxy) (by norm_num)
  have hnn : ∀ x ≥ 1, 0 ≤ lam x := fun x _ ↦ mul_nonneg (by norm_num) (leightonWeight_nonneg 1 x)
  have hni : ¬ IntegrableOn (fun t ↦ lam t / t) (Set.Ioi 1) volume := fun hint ↦
    absurd (leightonWeight_div_integrableOn_iff.mp ((show (fun t : ℝ ↦ leightonWeight 1 t / t) =
      fun t : ℝ ↦ (24 : ℝ) * (lam t / t) by ext t; dsimp [lam]; ring) ▸ hint.const_mul 24))
      (lt_irrefl 1)
  have hle1 : ∀ x : ℝ, leightonWeight 1 x ≤ 1 := fun x ↦ by
    rw [leightonWeight_apply, Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ (by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (le_max_left (Real.exp 1) x))
  have hlim : Tendsto lam atTop (𝓝 0) := by
    simpa [lam, one_div] using (leightonWeight_tendsto_zero zero_lt_one).const_mul (1 / 24 : ℝ)
  exact ⟨by simpa using hp, huniv, hsupp, hanti, hnn, hlim, hanti, hnn, hlim, hni, hni,
    fun x ↦ ⟨by dsimp [lam]; linarith [hle1 x], by dsimp [mu_pert]; linarith [hle1 x]⟩,
    fun m₀ M₀ x_g x₀ T g h hm₀ hm₀m hMM₀ hx₀ hg_or hg_meas hlam_bd hmu_bd hh hT_bd hInt hrec ↦
      akra_bazzi_perturbation_sufficient_of_p_zero hm₀ hm₀m le_rfl hMM₀ hsupp
        (by rw [huniv]) (by simpa using hp) hx₀ hg_or hg_meas hnn hnn hlam_bd hmu_bd hh hT_bd
        hInt hrec⟩

end Papers.arxiv_2507_16064
