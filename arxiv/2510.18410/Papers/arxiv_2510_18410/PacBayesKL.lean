module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Safder, Bum Jun Kim, "MAGDrop:
   Momentum Adaptive Gradient Dropout With Provable Generalization Guarantees", arXiv:2510.18410
   (v3), https://arxiv.org/abs/2510.18410. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18410.Defs
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.Probability.PacBayes.MaurerBinomial
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Bernoulli.Measurability
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PAC-Bayes-kl Generalization Bound and Pinsker Tightness

This module formalizes the binary-KL PAC-Bayes generalization machinery of Section 3.2 of Adeel
Safder and Bum Jun Kim, *"MAGDrop: Momentum Adaptive Gradient Dropout With Provable Generalization
Guarantees"* (`arXiv:2510.18410v3`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.18410».binaryKL_integral_le`: Jensen inequality for `binaryKL` via Markov
  kernel mixture contraction.
* `Papers.«arxiv-2510.18410».lintegral_exp_mul_binaryKL_le_two_sqrt`: Maurer's $2\sqrt{n}$
  exponential moment bound via `ProbabilityTheory.integral_exp_mul_binaryKL_pi_le_two_sqrt`.
* `Papers.«arxiv-2510.18410».pacBayes_binaryKL_uniform_ennreal`,
  `Papers.«arxiv-2510.18410».pacBayes_binaryKL_uniform`,
  `Papers.«arxiv-2510.18410».pacBayes_binaryKL_uniform_of_eight_le`: Langford–Seeger–Maurer
  PAC-Bayes-$\mathrm{kl}$ inequalities (`eq:kl_bound`).
* `Papers.«arxiv-2510.18410».pacBayes_klInv_uniform`: PAC-Bayes-$\mathrm{kl}$ inverse bound
  (`eq:kl_inv`) via `InformationTheory.binaryKLUpperInv`.
* `Papers.«arxiv-2510.18410».klInv_le_min_add_sqrt_div_two`,
  `Papers.«arxiv-2510.18410».pacBayes_sqrt_of_binaryKL`: Proposition 1 (`prop:tight`) and
  `eq:bound_opt`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_18410

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Interval Helpers, Measurability, and Binary KL Jensen Inequality -/

/-- If `f` takes values in `[0, 1]` everywhere and is measurable, its expectation under a
probability measure lies in `[0, 1]`. -/
theorem integral_mem_Icc {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_meas : Measurable f)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x, f x ∂μ) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun x ↦ (hf x).1, ?_⟩
  calc ∫ x, f x ∂μ
      ≤ ∫ _ : α, (1 : ℝ) ∂μ :=
        integral_mono (Integrable.of_mem_Icc 0 1 hf_meas.aemeasurable (ae_of_all _ hf))
          (integrable_const 1) fun x ↦ (hf x).2
    _ = 1 := by simp

/-- The empirical average of `n > 0` values in `[0, 1]` lies in `[0, 1]`. -/
theorem mean_fin_mem_Icc {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦ (hx i).1), ?_⟩
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, x i
      ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hx i).2) (inv_nonneg.mpr hn_pos.le)
    _ = 1 := by simp [inv_mul_cancel₀ hn_pos.ne']

/-- Empirical Gibbs risk for a `[0, 1]`-bounded sample lies in `[0, 1]`. -/
theorem empRisk_mem_Icc {Ω ℋ : Type*} [MeasurableSpace ℋ] (Q : Measure ℋ)
    [IsProbabilityMeasure Q] {n : ℕ} (hn : 0 < n) (ω : Ω) (lossSample : Fin n → Ω → ℋ → ℝ)
    (hloss_meas : ∀ i, Measurable (fun h ↦ lossSample i ω h))
    (hbnd : ∀ i h, lossSample i ω h ∈ Set.Icc (0 : ℝ) 1) :
    (∫ h, ((n : ℝ)⁻¹ * ∑ i : Fin n, lossSample i ω h) ∂Q) ∈ Set.Icc (0 : ℝ) 1 :=
  integral_mem_Icc Q ((Finset.measurable_sum _ fun i _ ↦ hloss_meas i).const_mul _)
    fun h ↦ mean_fin_mem_Icc hn fun i ↦ hbnd i h

/-- True risk `R h = ∫ ω, lossSample i ω h ∂μ` integrated against `Q` lies in `[0, 1]`. -/
theorem trueRisk_mem_Icc {Ω ℋ : Type*} [MeasurableSpace Ω] [MeasurableSpace ℋ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Q : Measure ℋ) [IsProbabilityMeasure Q]
    {n : ℕ} (hn : 0 < n) (R : ℋ → ℝ) (lossSample : Fin n → Ω → ℋ → ℝ)
    (hR_meas : Measurable R) (hloss_meas : ∀ i, Measurable (Function.uncurry (lossSample i)))
    (hbnd : ∀ i ω h, lossSample i ω h ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i h, ∫ ω, lossSample i ω h ∂μ = R h) :
    (∫ h, R h ∂Q) ∈ Set.Icc (0 : ℝ) 1 :=
  integral_mem_Icc Q hR_meas fun h ↦ by
    rw [← hmean ⟨0, hn⟩ h]
    exact integral_mem_Icc μ
      ((hloss_meas ⟨0, hn⟩).comp (measurable_id.prodMk measurable_const))
      fun ω ↦ hbnd ⟨0, hn⟩ ω h

private lemma integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha := hf a (Finset.mem_insert_self a t)
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω := by
      ext ω; exact Finset.sum_insert hat
    rw [hsum, Finset.sum_insert hat]
    exact ⟨ha.add ht_int, by rw [integral_add ha ht_int, ht_eq]⟩

/-- Swap between the `Q`-expectation of the sample average and the average of `Q`-expectations. -/
theorem integral_mean_fin_eq {ℋ : Type*} [MeasurableSpace ℋ] (Q : Measure ℋ)
    [IsProbabilityMeasure Q] {n : ℕ} {f : Fin n → ℋ → ℝ}
    (hf_meas : ∀ i, Measurable (f i)) (hf_bnd : ∀ i h, f i h ∈ Set.Icc (0 : ℝ) 1) :
    ∫ h, ((n : ℝ)⁻¹ * ∑ i : Fin n, f i h) ∂Q = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ h, f i h ∂Q := by
  rw [integral_const_mul, (integrable_and_integral_finset_sum Finset.univ fun i _ ↦
    Integrable.of_mem_Icc 0 1 (hf_meas i).aemeasurable (ae_of_all _ (hf_bnd i))).2]

private lemma measurable_binaryKL {α : Type*} [MeasurableSpace α] {p q : α → unitInterval}
    (hp : Measurable p) (hq : Measurable q) :
    Measurable fun x ↦ binaryKL (p x) (q x) := by
  have hpR : Measurable fun x ↦ (p x : ℝ) := measurable_subtype_coe.comp hp
  have hqR : Measurable fun x ↦ (q x : ℝ) := measurable_subtype_coe.comp hq
  have hval : (fun x ↦ binaryKL (p x) (q x)) = fun x ↦
      if (q x : ℝ) = 0 then (if (p x : ℝ) = 0 then 0 else ⊤)
      else if (q x : ℝ) = 1 then (if (p x : ℝ) = 1 then 0 else ⊤)
      else ENNReal.ofReal ((p x : ℝ) * Real.log ((p x : ℝ) / q x) +
        (1 - (p x : ℝ)) * Real.log ((1 - (p x : ℝ)) / (1 - q x))) := by
    ext x
    by_cases hq0 : (q x : ℝ) = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hq0 h, show q x = 0 from Subtype.ext hq0,
        binaryKL_zero_right]
      by_cases hp0 : (p x : ℝ) = 0
      · have hpx : p x = 0 := Subtype.ext hp0
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hpx h, ite_eq_left_iff.mpr fun h ↦ absurd hp0 h]
      · have hpx : p x ≠ 0 := fun h ↦ hp0 (congrArg Subtype.val h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpx, ite_eq_right_iff.mpr fun h ↦ absurd h hp0]
    · by_cases hq1 : (q x : ℝ) = 1
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq0, ite_eq_left_iff.mpr fun h ↦ absurd hq1 h,
          show q x = 1 from Subtype.ext hq1, binaryKL_one_right]
        by_cases hp1 : (p x : ℝ) = 1
        · have hpx : p x = 1 := Subtype.ext hp1
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hpx h, ite_eq_left_iff.mpr fun h ↦ absurd hp1 h]
        · have hpx : p x ≠ 1 := fun h ↦ hp1 (congrArg Subtype.val h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpx, ite_eq_right_iff.mpr fun h ↦ absurd h hp1]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq0, ite_eq_right_iff.mpr fun h ↦ absurd h hq1]
        exact binaryKL_of_pos_of_lt_one (p x) (lt_of_le_of_ne (q x).2.1 (Ne.symm hq0))
          (lt_of_le_of_ne (q x).2.2 hq1)
  rw [hval]
  refine Measurable.ite (measurableSet_eq_fun hqR measurable_const)
    (Measurable.ite (measurableSet_eq_fun hpR measurable_const) measurable_const measurable_const)
    (Measurable.ite (measurableSet_eq_fun hqR measurable_const)
      (Measurable.ite (measurableSet_eq_fun hpR measurable_const) measurable_const measurable_const)
      (by fun_prop))

private lemma unitInterval_toNNReal_coe {x : unitInterval} :
    ((unitInterval.toNNReal x : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (x : ℝ) := by
  rw [ENNReal.ofReal_eq_coe_nnreal x.2.1]; rfl

private lemma comp_bernoulliMeasure_eq {ℋ : Type*} [MeasurableSpace ℋ] (Q : Measure ℋ)
    [IsProbabilityMeasure Q] {p : ℋ → ℝ} (hp_meas : Measurable p)
    (hp : ∀ h, p h ∈ Set.Icc (0 : ℝ) 1) :
    let κ : Kernel ℋ Bool := Kernel.mk (fun h ↦ bernoulliMeasure true false ⟨p h, hp h⟩)
      (Measurable.bernoulliMeasure measurable_const measurable_const hp_meas.subtype_mk)
    κ ∘ₘ Q = bernoulliMeasure true false ⟨∫ h, p h ∂Q, integral_mem_Icc Q hp_meas hp⟩ := by
  intro κ
  have hp_int : Integrable p Q :=
    Integrable.of_mem_Icc 0 1 hp_meas.aemeasurable (ae_of_all _ hp)
  have h1p_int : Integrable (fun h ↦ 1 - p h) Q := (integrable_const 1).sub hp_int
  refine eq_bernoulliMeasure ?_ ?_ ?_ ?_
  · intro s hs ht hf
    rw [Measure.bind_apply hs κ.aemeasurable,
      show (fun h ↦ κ h s) = fun _ ↦ (1 : ℝ≥0∞) from funext fun h ↦ by
        rw [Kernel.coe_mk]; exact bernoulliMeasure_apply_of_mem_of_mem _ hs ht hf,
      lintegral_const, measure_univ, mul_one]
  · intro s hs ht hf
    rw [Measure.bind_apply hs κ.aemeasurable,
      show (fun h ↦ κ h s) = fun h ↦ ENNReal.ofReal (p h) from funext fun h ↦ by
        rw [Kernel.coe_mk, bernoulliMeasure_apply_of_mem_of_notMem _ hs ht hf,
          unitInterval_toNNReal_coe],
      ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ fun h ↦ (hp h).1)]
    exact (unitInterval_toNNReal_coe
      (x := ⟨∫ h, p h ∂Q, integral_mem_Icc Q hp_meas hp⟩)).symm
  · intro s hs ht hf
    rw [Measure.bind_apply hs κ.aemeasurable,
      show (fun h ↦ κ h s) = fun h ↦ ENNReal.ofReal (1 - p h) from funext fun h ↦ by
        rw [Kernel.coe_mk, bernoulliMeasure_apply_of_notMem_of_mem _ hs ht hf,
          unitInterval_toNNReal_coe, unitInterval.coe_symm_eq],
      ← ofReal_integral_eq_lintegral_ofReal h1p_int (ae_of_all _ fun h ↦ sub_nonneg.mpr (hp h).2),
      integral_sub (integrable_const 1) hp_int, integral_const, probReal_univ, one_smul]
    simpa [unitInterval.coe_symm_eq] using (unitInterval_toNNReal_coe
      (x := unitInterval.symm ⟨∫ h, p h ∂Q, integral_mem_Icc Q hp_meas hp⟩)).symm
  · intro s hs ht hf
    rw [Measure.bind_apply hs κ.aemeasurable,
      show (fun h ↦ κ h s) = fun _ ↦ (0 : ℝ≥0∞) from funext fun h ↦ by
        rw [Kernel.coe_mk]; exact bernoulliMeasure_apply_of_notMem_of_notMem _ hs ht hf,
      lintegral_zero]

/-- **Binary KL Jensen inequality**: for any probability measure `Q` and measurable `[0, 1]`-valued
functions `p, q : ℋ → ℝ`, `binaryKL (∫ p dQ) (∫ q dQ) ≤ ∫⁻ h, binaryKL (p h) (q h) ∂Q`. -/
theorem binaryKL_integral_le {ℋ : Type*} [MeasurableSpace ℋ] (Q : Measure ℋ)
    [IsProbabilityMeasure Q] {p q : ℋ → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp : ∀ h, p h ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ h, q h ∈ Set.Icc (0 : ℝ) 1) :
    binaryKL ⟨∫ h, p h ∂Q, integral_mem_Icc Q hp_meas hp⟩
      ⟨∫ h, q h ∂Q, integral_mem_Icc Q hq_meas hq⟩ ≤
      ∫⁻ h, binaryKL ⟨p h, hp h⟩ ⟨q h, hq h⟩ ∂Q := by
  let κ : Kernel ℋ Bool := Kernel.mk (fun h ↦ bernoulliMeasure true false ⟨p h, hp h⟩)
    (Measurable.bernoulliMeasure measurable_const measurable_const hp_meas.subtype_mk)
  let η : Kernel ℋ Bool := Kernel.mk (fun h ↦ bernoulliMeasure true false ⟨q h, hq h⟩)
    (Measurable.bernoulliMeasure measurable_const measurable_const hq_meas.subtype_mk)
  have _ : IsMarkovKernel κ := ⟨fun h ↦ by rw [Kernel.coe_mk]; infer_instance⟩
  have _ : IsMarkovKernel η := ⟨fun h ↦ by rw [Kernel.coe_mk]; infer_instance⟩
  rw [binaryKL_def, ← comp_bernoulliMeasure_eq Q hp_meas hp,
    ← comp_bernoulliMeasure_eq Q hq_meas hq]
  simpa [binaryKL_def, κ, η] using klDiv_comp_same_le_lintegral (μ := Q) (κ := κ) (η := η)

/-! ### 2. Maurer's Exponential Moment Bound -/

/-- **Maurer's exponential moment bound**: for `n > 0` and i.i.d. `[0, 1]`-bounded random
variables `Y : Fin n → Ω → ℝ` with common mean `p`,
`∫⁻ ω, exp (n * kl(emp ω || p)) ∂μ ≤ 2 * √n` (in `ℝ≥0∞`, taking value `⊤` when `kl = ⊤`). -/
theorem lintegral_exp_mul_binaryKL_le_two_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {Y : Fin n → Ω → ℝ} {p : ℝ}
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y μ)
    (hY_iid : ∀ i, μ.map (Y i) = μ.map (Y ⟨0, hn⟩))
    (hY_bnd : ∀ i ω, Y i ω ∈ Set.Icc (0 : ℝ) 1) (hY_mean : ∀ i, ∫ ω, Y i ω ∂μ = p) :
    let hp : p ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← hY_mean ⟨0, hn⟩]; exact integral_mem_Icc μ (hY_meas ⟨0, hn⟩) (hY_bnd ⟨0, hn⟩)
    ∫⁻ ω, (let kl := binaryKL ⟨(n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω,
        mean_fin_mem_Icc hn fun i ↦ hY_bnd i ω⟩ ⟨p, hp⟩
      if kl = ⊤ then ⊤ else ENNReal.ofReal (Real.exp ((n : ℝ) * kl.toReal))) ∂μ ≤
      ENNReal.ofReal (2 * Real.sqrt (n : ℝ)) := by
  intro hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_of_ae (hae_emp : ∀ᵐ ω ∂μ, (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω = p) :
      ∫⁻ ω, (let kl := binaryKL ⟨(n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω,
          mean_fin_mem_Icc hn fun i ↦ hY_bnd i ω⟩ ⟨p, hp⟩
        if kl = ⊤ then ⊤ else ENNReal.ofReal (Real.exp ((n : ℝ) * kl.toReal))) ∂μ ≤
        ENNReal.ofReal (2 * Real.sqrt (n : ℝ)) := by
    have h1 : (1 : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hn_pos.le]; norm_num; exact_mod_cast hn
      linarith
    have hae : ∀ᵐ ω ∂μ, (let kl := binaryKL ⟨(n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω,
          mean_fin_mem_Icc hn fun i ↦ hY_bnd i ω⟩ ⟨p, hp⟩
        if kl = ⊤ then ⊤ else ENNReal.ofReal (Real.exp ((n : ℝ) * kl.toReal))) = 1 := by
      filter_upwards [hae_emp] with ω hω
      have hkl0 : binaryKL ⟨(n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω,
          mean_fin_mem_Icc hn fun i ↦ hY_bnd i ω⟩ ⟨p, hp⟩ = 0 := by
        rw [show (⟨(n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω, _⟩ : unitInterval) = ⟨p, hp⟩ from
          Subtype.ext hω, binaryKL_self]
      simp [hkl0]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h1
  rcases eq_or_lt_of_le hp.1 with hp0_eq | hp0
  · refine h_of_ae ((ae_all_iff.mpr fun i ↦
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω ↦ (hY_bnd i ω).1)
        (Integrable.of_mem_Icc 0 1 (hY_meas i).aemeasurable
          (ae_of_all _ (hY_bnd i)))).mp (by rw [hY_mean i, ← hp0_eq])).mono fun ω hω ↦ by
        simp [show ∀ i, Y i ω = 0 from hω, ← hp0_eq])
  rcases eq_or_lt_of_le hp.2 with hp1_eq | hp1
  · refine h_of_ae ((ae_all_iff.mpr fun i ↦
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω ↦ sub_nonneg.mpr (hY_bnd i ω).2)
        ((integrable_const 1).sub (Integrable.of_mem_Icc 0 1 (hY_meas i).aemeasurable
          (ae_of_all _ (hY_bnd i))))).mp (by
            rw [integral_sub (integrable_const 1)
              (Integrable.of_mem_Icc 0 1 (hY_meas i).aemeasurable (ae_of_all _ (hY_bnd i))),
              integral_const, probReal_univ, one_smul, hY_mean i, hp1_eq, sub_self])).mono
      fun ω hω ↦ by
        have h1 : ∀ i, Y i ω = 1 := fun i ↦ by linarith [show 1 - Y i ω = 0 from hω i]
        simp [h1, inv_mul_cancel₀ hn_pos.ne', hp1_eq])
  let ν : Measure ℝ := μ.map (Y ⟨0, hn⟩)
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hY_meas ⟨0, hn⟩).aemeasurable).mpr inferInstance
  have hν_mem : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_iff (hY_meas ⟨0, hn⟩).aemeasurable measurableSet_Icc).mpr
      (ae_of_all μ fun ω ↦ hY_bnd ⟨0, hn⟩ ω)
  let r : unitInterval := ⟨p, hp⟩
  have hν_mean : (⟨∫ t, t ∂ν, integral_id_mem_unitInterval hν_mem⟩ : unitInterval) = r :=
    Subtype.ext ((integral_map (hY_meas ⟨0, hn⟩).aemeasurable aestronglyMeasurable_id).trans
      (hY_mean ⟨0, hn⟩))
  let Y' : Ω → Fin n → ℝ := fun ω i ↦ Y i ω
  have hY'_meas : Measurable Y' := Measurable.of_eval hY_meas
  have hmap : μ.map Y' = Measure.pi fun _ : Fin n ↦ ν :=
    ((iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hY_meas i).aemeasurable).mp hY_indep).trans
      (by congr 1; exact funext hY_iid)
  let φ : (Fin n → ℝ) → ℝ := fun x ↦ Real.exp ((n : ℝ) *
    (binaryKL (Set.projIcc (0 : ℝ) 1 zero_le_one ((n : ℝ)⁻¹ * ∑ i, x i)) r).toReal)
  have hφ_meas : Measurable φ := by
    have hq_meas : Measurable fun x : Fin n → ℝ ↦
        Set.projIcc (0 : ℝ) 1 zero_le_one ((n : ℝ)⁻¹ * ∑ i, x i) :=
      continuous_projIcc.measurable.comp
        ((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).const_mul _)
    have hkl_meas : Measurable fun q : unitInterval ↦ (binaryKL q r).toReal := by
      rw [show (fun q : unitInterval ↦ (binaryKL q r).toReal) = fun q : unitInterval ↦
          (ENNReal.ofReal ((q : ℝ) * Real.log ((q : ℝ) / p) +
            (1 - (q : ℝ)) * Real.log ((1 - (q : ℝ)) / (1 - p)))).toReal from
          funext fun q ↦ congrArg ENNReal.toReal (binaryKL_of_pos_of_lt_one q (q := r) hp0 hp1)]
      fun_prop
    exact ((hkl_meas.comp hq_meas).const_mul (n : ℝ)).exp
  let B : ℝ := max (-Real.log (1 - p)) (-Real.log p)
  have hB_nn : 0 ≤ B := le_max_of_le_right (neg_nonneg.mpr (Real.log_nonpos hp0.le hp1.le))
  have hφY_int : Integrable (fun ω ↦ φ (Y' ω)) μ := by
    refine Integrable.of_mem_Icc 0 (Real.exp ((n : ℝ) * B))
      (hφ_meas.comp hY'_meas).aemeasurable (ae_of_all μ fun ω ↦ ⟨(Real.exp_pos _).le,
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hB_nn ?_)
          hn_pos.le)⟩)
    set q := Set.projIcc (0 : ℝ) 1 zero_le_one ((n : ℝ)⁻¹ * ∑ i, Y' ω i)
    rcases le_total q r with hqr | hrq
    · exact (binaryKL_anti_left_of_le q.2.1 hqr).trans
        ((binaryKL_zero_left hp1).le.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    · exact (binaryKL_mono_left_of_le hrq q.2.2).trans
        ((binaryKL_one_left hp0).le.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  have hF_eq (ω : Ω) :
      (let kl := binaryKL ⟨(n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω,
          mean_fin_mem_Icc hn fun i ↦ hY_bnd i ω⟩ r
        if kl = ⊤ then ⊤ else ENNReal.ofReal (Real.exp ((n : ℝ) * kl.toReal))) =
        ENNReal.ofReal (φ (Y' ω)) := by
    have hx := mean_fin_mem_Icc hn fun i ↦ hY_bnd i ω
    have hne := binaryKL_ne_top_of_pos_of_lt_one ⟨(n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω, hx⟩
      (q := r) hp0 hp1
    have hproj : (⟨(n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω, hx⟩ : unitInterval) =
        Set.projIcc (0 : ℝ) 1 zero_le_one ((n : ℝ)⁻¹ * ∑ i, Y' ω i) :=
      (Set.projIcc_of_mem zero_le_one hx).symm
    dsimp only [φ]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hproj]
  calc ∫⁻ ω, (let kl := binaryKL ⟨(n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω,
          mean_fin_mem_Icc hn fun i ↦ hY_bnd i ω⟩ r
        if kl = ⊤ then ⊤ else ENNReal.ofReal (Real.exp ((n : ℝ) * kl.toReal))) ∂μ
      = ∫⁻ ω, ENNReal.ofReal (φ (Y' ω)) ∂μ := lintegral_congr hF_eq
    _ = ENNReal.ofReal (∫ ω, φ (Y' ω) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hφY_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
    _ = ENNReal.ofReal (∫ x, φ x ∂(μ.map Y')) := by
        rw [integral_map hY'_meas.aemeasurable hφ_meas.aestronglyMeasurable]
    _ ≤ ENNReal.ofReal (2 * Real.sqrt (n : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [φ]
        rw [hmap, ← hν_mean]
        exact ProbabilityTheory.integral_exp_mul_binaryKL_pi_le_two_sqrt hn hν_mem

/-! ### 3. Langford–Seeger–Maurer PAC-Bayes-kl Inequality (`eq:kl_bound`) -/

private lemma log_two_sqrt_div_nonneg {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ Real.log (2 * Real.sqrt (n : ℝ) / δ) := by
  apply Real.log_nonneg
  have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]; norm_num; exact_mod_cast hn
  rw [one_le_div hδ0]; linarith

/-- **Langford–Seeger–Maurer PAC-Bayes-kl inequality (`ℝ≥0∞` form)**: for an independent sample
of size `n > 0`, `[0, 1]`-bounded loss, data-independent prior `P`, and `δ > 0`, with
probability at least `1 - δ`, simultaneously for EVERY posterior probability measure `Q`:
`binaryKL (empRisk Q) (trueRisk Q) ≤ (klDiv Q P + log (2√n / δ)) / n`. -/
theorem pacBayes_binaryKL_uniform_ennreal {Ω ℋ : Type*} [MeasurableSpace Ω] [MeasurableSpace ℋ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure ℋ) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ)
    (R : ℋ → ℝ) (lossSample : Fin n → Ω → ℋ → ℝ)
    (hR_meas : Measurable R)
    (hloss_meas : ∀ i, Measurable (Function.uncurry (lossSample i)))
    (hindep : ∀ h, iIndepFun (fun i ω ↦ lossSample i ω h) μ)
    (h_iid : ∀ h i, μ.map (fun ω ↦ lossSample i ω h) = μ.map (fun ω ↦ lossSample ⟨0, hn⟩ ω h))
    (hbnd : ∀ i ω h, lossSample i ω h ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i h, ∫ ω, lossSample i ω h ∂μ = R h) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q],
        binaryKL ⟨∫ h, ((n : ℝ)⁻¹ * ∑ i : Fin n, lossSample i ω h) ∂Q,
            empRisk_mem_Icc Q hn ω lossSample
              (fun i ↦ (hloss_meas i).comp (measurable_const.prodMk measurable_id))
              (fun i h ↦ hbnd i ω h)⟩
          ⟨∫ h, R h ∂Q, trueRisk_mem_Icc μ Q hn R lossSample hR_meas hloss_meas hbnd hmean⟩ ≤
          (klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt (n : ℝ) / δ))) / n := by
  by_cases hδ1 : 1 < δ
  · exact ⟨∅, MeasurableSet.empty, by simp only [measureReal_empty]; linarith, fun _ h ↦ h.elim⟩
  push Not at hδ1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR_bnd (h : ℋ) : R h ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hmean ⟨0, hn⟩ h]
    exact integral_mem_Icc μ ((hloss_meas ⟨0, hn⟩).comp (measurable_id.prodMk measurable_const))
      fun ω ↦ hbnd ⟨0, hn⟩ ω h
  let emp : Ω → ℋ → ℝ := fun ω h ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, lossSample i ω h
  have hemp_meas : Measurable (Function.uncurry emp) := by
    change Measurable fun p : Ω × ℋ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, lossSample i p.1 p.2
    fun_prop
  have hemp_mem (ω : Ω) (h : ℋ) : emp ω h ∈ Set.Icc (0 : ℝ) 1 :=
    mean_fin_mem_Icc hn fun i ↦ hbnd i ω h
  let klFn : Ω × ℋ → ℝ≥0∞ := fun p ↦ binaryKL ⟨emp p.1 p.2, hemp_mem p.1 p.2⟩ ⟨R p.2, hR_bnd p.2⟩
  have hklFn_meas : Measurable klFn :=
    measurable_binaryKL hemp_meas.subtype_mk (hR_meas.comp measurable_snd).subtype_mk
  let F : Ω → ℋ → ℝ≥0∞ := fun ω h ↦
    if klFn (ω, h) = ⊤ then ⊤ else ENNReal.ofReal (Real.exp ((n : ℝ) * (klFn (ω, h)).toReal))
  have hF_meas : Measurable (Function.uncurry F) := by
    change Measurable fun p : Ω × ℋ ↦
      if klFn p = ⊤ then ⊤ else ENNReal.ofReal (Real.exp ((n : ℝ) * (klFn p).toReal))
    exact Measurable.ite (measurableSet_eq_fun hklFn_meas measurable_const) measurable_const
      (by fun_prop)
  let Z : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ h, F ω h ∂P
  have hZ_meas : Measurable Z := hF_meas.lintegral_prod_right
  have hEZ_le : ∫⁻ ω, Z ω ∂μ ≤ ENNReal.ofReal (2 * Real.sqrt (n : ℝ)) := by
    calc ∫⁻ ω, Z ω ∂μ
        = ∫⁻ h, (∫⁻ ω, F ω h ∂μ) ∂P := lintegral_lintegral_swap hF_meas.aemeasurable
      _ ≤ ∫⁻ _ : ℋ, ENNReal.ofReal (2 * Real.sqrt (n : ℝ)) ∂P := lintegral_mono fun h ↦
          lintegral_exp_mul_binaryKL_le_two_sqrt hn (Y := fun i ω ↦ lossSample i ω h) (p := R h)
            (fun i ↦ (hloss_meas i).comp (measurable_id.prodMk measurable_const))
            (hindep h) (h_iid h) (fun i ω ↦ hbnd i ω h) (fun i ↦ hmean i h)
      _ = ENNReal.ofReal (2 * Real.sqrt (n : ℝ)) := by simp
  let T : ℝ≥0∞ := ENNReal.ofReal (2 * Real.sqrt (n : ℝ) / δ)
  have hT_pos : 0 < 2 * Real.sqrt (n : ℝ) / δ := by positivity
  have hT0 : T ≠ 0 := (ENNReal.ofReal_pos.mpr hT_pos).ne'
  have hTtop : T ≠ ⊤ := ENNReal.ofReal_ne_top
  let E : Set Ω := {ω | Z ω < T}
  have hE_meas : MeasurableSet E := measurableSet_lt hZ_meas measurable_const
  have hE_prob : 1 - δ ≤ μ.real E := by
    have hmul : T * μ Eᶜ ≤ T * ENNReal.ofReal δ := by
      rw [show Eᶜ = {ω | T ≤ Z ω} by ext ω; simp [E],
        ← ENNReal.ofReal_mul hT_pos.le, div_mul_cancel₀ _ hδ0.ne']
      exact (mul_meas_ge_le_lintegral hZ_meas T).trans hEZ_le
    have hEc_real : μ.real Eᶜ ≤ δ :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((ENNReal.mul_le_mul_iff_right hT0 hTtop).mp hmul)).trans_eq
        (ENNReal.toReal_ofReal hδ0.le)
    rw [measureReal_compl hE_meas, probReal_univ] at hEc_real; linarith
  refine ⟨E, hE_meas, hE_prob, fun ω hω Q _ ↦ ?_⟩
  by_cases hklQP : klDiv Q P = ⊤
  · rw [hklQP, top_add, ENNReal.div_eq_top.mpr (Or.inr ⟨rfl, ENNReal.natCast_ne_top n⟩)]
    exact le_top
  have hQP : Q ≪ P := (klDiv_ne_top_iff.mp hklQP).1
  have hFω_ae_P : ∀ᵐ h ∂P, F ω h < ⊤ :=
    ae_lt_top (hF_meas.comp (measurable_const.prodMk measurable_id)) (lt_of_lt_of_le hω le_top).ne
  have hFω_ae_Q : ∀ᵐ h ∂Q, F ω h < ⊤ := hQP.ae_le hFω_ae_P
  have hkl_ae_Q : ∀ᵐ h ∂Q, klFn (ω, h) ≠ ⊤ :=
    hFω_ae_Q.mono fun h hh heq ↦ by simp [F, heq] at hh
  let g : ℋ → ℝ := fun h ↦ (n : ℝ) * (klFn (ω, h)).toReal
  have hg_meas : Measurable g :=
    (hklFn_meas.comp (measurable_const.prodMk measurable_id)).ennreal_toReal.const_mul (n : ℝ)
  have hlog_nonneg := log_two_sqrt_div_nonneg hn hδ0 hδ1
  have htrunc_le (M : ℕ) : ∫⁻ h, ENNReal.ofReal (min (M : ℝ) (g h)) ∂Q ≤
      klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt (n : ℝ) / δ)) := by
    let gM : ℋ → ℝ := fun h ↦ min (M : ℝ) (g h)
    have hgM_mem (h : ℋ) : gM h ∈ Set.Icc (0 : ℝ) (M : ℝ) :=
      ⟨le_min (Nat.cast_nonneg M) (mul_nonneg hn_pos.le ENNReal.toReal_nonneg), min_le_left _ _⟩
    have hgM_intQ : Integrable gM Q :=
      Integrable.of_mem_Icc 0 M (measurable_const.min hg_meas).aemeasurable (ae_of_all _ hgM_mem)
    have hexp_intP : Integrable (fun h ↦ Real.exp (gM h)) P := Integrable.of_mem_Icc 1 (Real.exp M)
      (measurable_const.min hg_meas).exp.aemeasurable
      (ae_of_all _ fun h ↦ ⟨Real.one_le_exp (hgM_mem h).1, Real.exp_le_exp.mpr (hgM_mem h).2⟩)
    have hexp_ae_P : ∀ᵐ h ∂P, ENNReal.ofReal (Real.exp (gM h)) ≤ F ω h := by
      filter_upwards [hFω_ae_P] with h hh
      have hne : klFn (ω, h) ≠ ⊤ := fun heq ↦ by simp [F, heq] at hh
      rw [show F ω h = ENNReal.ofReal (Real.exp (g h)) by
        simp [F, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne, g]]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (min_le_right _ _))
    have hexp_P_le : ∫ h, Real.exp (gM h) ∂P ≤ 2 * Real.sqrt (n : ℝ) / δ := by
      have hof : ENNReal.ofReal (∫ h, Real.exp (gM h) ∂P) ≤ T := by
        rw [ofReal_integral_eq_lintegral_ofReal hexp_intP (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
        exact (lintegral_mono_ae hexp_ae_P).trans hω.le
      have hint_nn : 0 ≤ ∫ h, Real.exp (gM h) ∂P := integral_nonneg fun _ ↦ (Real.exp_pos _).le
      simpa [T, ENNReal.ofReal_le_ofReal_iff hT_pos.le] using hof
    have hexp_P_ge : 1 ≤ ∫ h, Real.exp (gM h) ∂P :=
      calc (1 : ℝ) = ∫ _ : ℋ, (1 : ℝ) ∂P := by simp
        _ ≤ ∫ h, Real.exp (gM h) ∂P :=
            integral_mono (integrable_const 1) hexp_intP fun h ↦ Real.one_le_exp (hgM_mem h).1
    have hdv_real := (ENNReal.ofReal_le_iff_le_toReal hklQP).mp
      (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hgM_intQ hexp_intP)
    have hlog_le := Real.log_le_log (zero_lt_one.trans_le hexp_P_ge) hexp_P_le
    rw [← ofReal_integral_eq_lintegral_ofReal hgM_intQ (ae_of_all _ fun h ↦ (hgM_mem h).1)]
    calc ENNReal.ofReal (∫ h, gM h ∂Q)
        ≤ ENNReal.ofReal ((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt (n : ℝ) / δ)) := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hlog_nonneg, ENNReal.ofReal_toReal hklQP]
  have hiSup_ae : (fun h ↦ (n : ℝ≥0∞) * klFn (ω, h)) =ᵐ[Q]
      fun h ↦ ⨆ M : ℕ, ENNReal.ofReal (min (M : ℝ) (g h)) := by
    filter_upwards [hkl_ae_Q] with h hne
    rw [show (n : ℝ≥0∞) * klFn (ω, h) = ENNReal.ofReal (g h) by
      rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_natCast n,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]]
    exact le_antisymm (le_iSup_of_le (Nat.ceil (g h))
      (ENNReal.ofReal_le_ofReal (le_min (Nat.le_ceil _) le_rfl)))
      (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have hbound_mul : (n : ℝ≥0∞) * ∫⁻ h, klFn (ω, h) ∂Q ≤
      klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt (n : ℝ) / δ)) :=
    calc (n : ℝ≥0∞) * ∫⁻ h, klFn (ω, h) ∂Q
        = ∫⁻ h, (n : ℝ≥0∞) * klFn (ω, h) ∂Q :=
          (lintegral_const_mul' (n : ℝ≥0∞) _ (ENNReal.natCast_ne_top n)).symm
      _ = ∫⁻ h, ⨆ M : ℕ, ENNReal.ofReal (min (M : ℝ) (g h)) ∂Q := lintegral_congr_ae hiSup_ae
      _ = ⨆ M : ℕ, ∫⁻ h, ENNReal.ofReal (min (M : ℝ) (g h)) ∂Q := lintegral_iSup
          (fun M ↦ ENNReal.measurable_ofReal.comp (measurable_const.min hg_meas))
          (fun _ _ hM h ↦ ENNReal.ofReal_le_ofReal (min_le_min (Nat.cast_le.mpr hM) le_rfl))
      _ ≤ klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt (n : ℝ) / δ)) := iSup_le htrunc_le
  have hjensen := binaryKL_integral_le Q
    ((Finset.measurable_sum _ fun i _ ↦
      (hloss_meas i).comp (measurable_const.prodMk measurable_id)).const_mul _)
    hR_meas (fun h ↦ hemp_mem ω h) hR_bnd
  refine (ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hn.ne'))
    (Or.inl (ENNReal.natCast_ne_top n))).mpr ?_
  calc binaryKL _ _ * n = (n : ℝ≥0∞) * binaryKL _ _ := mul_comm _ _
    _ ≤ (n : ℝ≥0∞) * ∫⁻ h, klFn (ω, h) ∂Q := by gcongr; exact hjensen
    _ ≤ klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt (n : ℝ) / δ)) := hbound_mul

/-- **Langford–Seeger–Maurer PAC-Bayes-kl inequality (real-valued form)**: for `n > 0` and
`δ > 0`, with probability at least `1 - δ`, for every posterior `Q` with `klDiv Q P ≠ ⊤`,
`(binaryKL (empRisk Q) (trueRisk Q)).toReal ≤ ((klDiv Q P).toReal + log (2√n / δ)) / n`. -/
theorem pacBayes_binaryKL_uniform {Ω ℋ : Type*} [MeasurableSpace Ω] [MeasurableSpace ℋ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure ℋ) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ)
    (R : ℋ → ℝ) (lossSample : Fin n → Ω → ℋ → ℝ)
    (hR_meas : Measurable R)
    (hloss_meas : ∀ i, Measurable (Function.uncurry (lossSample i)))
    (hindep : ∀ h, iIndepFun (fun i ω ↦ lossSample i ω h) μ)
    (h_iid : ∀ h i, μ.map (fun ω ↦ lossSample i ω h) = μ.map (fun ω ↦ lossSample ⟨0, hn⟩ ω h))
    (hbnd : ∀ i ω h, lossSample i ω h ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i h, ∫ ω, lossSample i ω h ∂μ = R h) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ⊤ →
        (binaryKL ⟨∫ h, ((n : ℝ)⁻¹ * ∑ i : Fin n, lossSample i ω h) ∂Q,
            empRisk_mem_Icc Q hn ω lossSample
              (fun i ↦ (hloss_meas i).comp (measurable_const.prodMk measurable_id))
              (fun i h ↦ hbnd i ω h)⟩
          ⟨∫ h, R h ∂Q,
            trueRisk_mem_Icc μ Q hn R lossSample hR_meas hloss_meas hbnd hmean⟩).toReal ≤
          ((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ) := by
  by_cases hδ1 : 1 < δ
  · exact ⟨∅, MeasurableSet.empty, by simp only [measureReal_empty]; linarith, fun _ h ↦ h.elim⟩
  push Not at hδ1
  obtain ⟨E, hE_meas, hE_prob, hbound⟩ := pacBayes_binaryKL_uniform_ennreal μ P hn hδ0 R lossSample
    hR_meas hloss_meas hindep h_iid hbnd hmean
  refine ⟨E, hE_meas, hE_prob, fun ω hω Q _ hklQP ↦ ?_⟩
  have hle := ENNReal.toReal_mono (ENNReal.div_ne_top
    (ENNReal.add_ne_top.mpr ⟨hklQP, ENNReal.ofReal_ne_top⟩) (Nat.cast_ne_zero.mpr hn.ne'))
    (hbound ω hω Q)
  rwa [ENNReal.toReal_div, ENNReal.toReal_add hklQP ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (log_two_sqrt_div_nonneg hn hδ0 hδ1), ← ENNReal.ofReal_natCast n,
    ENNReal.toReal_ofReal (Nat.cast_nonneg n)] at hle

/-- Specialized Langford–Seeger–Maurer PAC-Bayes-kl inequality for sample size `8 ≤ n`
(Eq. `eq:kl_bound`, line 989). -/
theorem pacBayes_binaryKL_uniform_of_eight_le {Ω ℋ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ℋ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure ℋ) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 8 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (R : ℋ → ℝ) (lossSample : Fin n → Ω → ℋ → ℝ)
    (hR_meas : Measurable R)
    (hloss_meas : ∀ i, Measurable (Function.uncurry (lossSample i)))
    (hindep : ∀ h, iIndepFun (fun i ω ↦ lossSample i ω h) μ)
    (h_iid : ∀ h i,
      μ.map (fun ω ↦ lossSample i ω h) = μ.map (fun ω ↦ lossSample ⟨0, by omega⟩ ω h))
    (hbnd : ∀ i ω h, lossSample i ω h ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i h, ∫ ω, lossSample i ω h ∂μ = R h) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ⊤ →
        (binaryKL ⟨∫ h, ((n : ℝ)⁻¹ * ∑ i : Fin n, lossSample i ω h) ∂Q,
            empRisk_mem_Icc Q (by omega) ω lossSample
              (fun i ↦ (hloss_meas i).comp (measurable_const.prodMk measurable_id))
              (fun i h ↦ hbnd i ω h)⟩
          ⟨∫ h, R h ∂Q,
            trueRisk_mem_Icc μ Q (by omega) R lossSample hR_meas hloss_meas hbnd hmean⟩).toReal ≤
          ((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ) :=
  pacBayes_binaryKL_uniform μ P (by omega) hδ0 R lossSample hR_meas hloss_meas hindep h_iid hbnd
    hmean

/-! ### 4. PAC-Bayes-kl Inversion (`eq:kl_inv`) -/

/-- **PAC-Bayes-kl inverse generalization bound (`eq:kl_inv`)**: for `n > 0` and `δ > 0`, with
probability at least `1 - δ`, simultaneously for EVERY posterior `Q` with `klDiv Q P ≠ ⊤`:
`trueRisk Q ≤ klInv (empRisk Q) (((klDiv Q P).toReal + log (2√n / δ)) / n)`. -/
theorem pacBayes_klInv_uniform {Ω ℋ : Type*} [MeasurableSpace Ω] [MeasurableSpace ℋ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure ℋ) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ)
    (R : ℋ → ℝ) (lossSample : Fin n → Ω → ℋ → ℝ)
    (hR_meas : Measurable R)
    (hloss_meas : ∀ i, Measurable (Function.uncurry (lossSample i)))
    (hindep : ∀ h, iIndepFun (fun i ω ↦ lossSample i ω h) μ)
    (h_iid : ∀ h i, μ.map (fun ω ↦ lossSample i ω h) = μ.map (fun ω ↦ lossSample ⟨0, hn⟩ ω h))
    (hbnd : ∀ i ω h, lossSample i ω h ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i h, ∫ ω, lossSample i ω h ∂μ = R h) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ⊤ →
        ∫ h, R h ∂Q ≤
          klInv ⟨∫ h, ((n : ℝ)⁻¹ * ∑ i : Fin n, lossSample i ω h) ∂Q,
              empRisk_mem_Icc Q hn ω lossSample
                (fun i ↦ (hloss_meas i).comp (measurable_const.prodMk measurable_id))
                (fun i h ↦ hbnd i ω h)⟩
            (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ)) := by
  by_cases hδ1 : 1 < δ
  · exact ⟨∅, MeasurableSet.empty, by simp only [measureReal_empty]; linarith, fun _ h ↦ h.elim⟩
  push Not at hδ1
  obtain ⟨E, hE_meas, hE_prob, hbound⟩ := pacBayes_binaryKL_uniform_ennreal μ P hn hδ0 R lossSample
    hR_meas hloss_meas hindep h_iid hbnd hmean
  refine ⟨E, hE_meas, hE_prob, fun ω hω Q _ hklQP ↦ ?_⟩
  set ε : ℝ := ((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ)
  have hε_eq : (klDiv Q P + ENNReal.ofReal (Real.log (2 * Real.sqrt (n : ℝ) / δ))) / n =
      ENNReal.ofReal ε := by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn),
      ENNReal.ofReal_add ENNReal.toReal_nonneg (log_two_sqrt_div_nonneg hn hδ0 hδ1),
      ENNReal.ofReal_toReal hklQP, ENNReal.ofReal_natCast n]
  set pHat : unitInterval := ⟨∫ h, ((n : ℝ)⁻¹ * ∑ i : Fin n, lossSample i ω h) ∂Q,
    empRisk_mem_Icc Q hn ω lossSample
      (fun i ↦ (hloss_meas i).comp (measurable_const.prodMk measurable_id))
      (fun i h ↦ hbnd i ω h)⟩
  set q : unitInterval := ⟨∫ h, R h ∂Q,
    trueRisk_mem_Icc μ Q hn R lossSample hR_meas hloss_meas hbnd hmean⟩
  rcases le_or_gt (q : ℝ) (pHat : ℝ) with hqp | hpq
  · exact hqp.trans (le_binaryKLUpperInv pHat (ENNReal.ofReal ε))
  · exact (le_binaryKLUpperInv_iff (p := pHat) (q := q) hpq.le (ENNReal.ofReal ε)).mpr
      ((hbound ω hω Q).trans_eq hε_eq)

/-! ### 5. Pinsker Tightness (`prop:tight`) and Square-Root Bound (`eq:bound_opt`) -/

/-- **Proposition 1 (`prop:tight`)**: for every `pHat : unitInterval` and `ε ≥ 0`,
`klInv pHat ε ≤ min 1 ((pHat : ℝ) + √(ε / 2))`. -/
theorem klInv_le_min_add_sqrt_div_two (pHat : unitInterval) {ε : ℝ} (hε : 0 ≤ ε) :
    klInv pHat ε ≤ min 1 ((pHat : ℝ) + Real.sqrt (ε / 2)) := by
  refine le_min (binaryKLUpperInv_le_one pHat (ENNReal.ofReal ε)) ?_
  have h := binaryKLUpperInv_le_add_sqrt pHat (C := ENNReal.ofReal ε) ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hε] at h

/-- **Square-root PAC-Bayes bound (`eq:bound_opt`)** derived directly from `pacBayes_klInv_uniform`
and Proposition 1 (`klInv_le_min_add_sqrt_div_two`). -/
theorem pacBayes_sqrt_of_binaryKL {Ω ℋ : Type*} [MeasurableSpace Ω] [MeasurableSpace ℋ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure ℋ) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ)
    (R : ℋ → ℝ) (lossSample : Fin n → Ω → ℋ → ℝ)
    (hR_meas : Measurable R)
    (hloss_meas : ∀ i, Measurable (Function.uncurry (lossSample i)))
    (hindep : ∀ h, iIndepFun (fun i ω ↦ lossSample i ω h) μ)
    (h_iid : ∀ h i, μ.map (fun ω ↦ lossSample i ω h) = μ.map (fun ω ↦ lossSample ⟨0, hn⟩ ω h))
    (hbnd : ∀ i ω h, lossSample i ω h ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i h, ∫ ω, lossSample i ω h ∂μ = R h) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (Q : Measure ℋ) [IsProbabilityMeasure Q], klDiv Q P ≠ ⊤ →
        ∫ h, R h ∂Q ≤
          (∫ h, ((n : ℝ)⁻¹ * ∑ i : Fin n, lossSample i ω h) ∂Q) +
            Real.sqrt (((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) /
              (2 * (n : ℝ))) := by
  by_cases hδ1 : 1 < δ
  · exact ⟨∅, MeasurableSet.empty, by simp only [measureReal_empty]; linarith, fun _ h ↦ h.elim⟩
  push Not at hδ1
  obtain ⟨E, hE_meas, hE_prob, hbound⟩ := pacBayes_klInv_uniform μ P hn hδ0 R lossSample
    hR_meas hloss_meas hindep h_iid hbnd hmean
  refine ⟨E, hE_meas, hE_prob, fun ω hω Q _ hklQP ↦ ?_⟩
  set ε : ℝ := ((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (n : ℝ)
  have hε_nn : 0 ≤ ε :=
    div_nonneg (add_nonneg ENNReal.toReal_nonneg (log_two_sqrt_div_nonneg hn hδ0 hδ1))
      (Nat.cast_nonneg n)
  have h2 := (klInv_le_min_add_sqrt_div_two
    ⟨∫ h, ((n : ℝ)⁻¹ * ∑ i : Fin n, lossSample i ω h) ∂Q,
      empRisk_mem_Icc Q hn ω lossSample
        (fun i ↦ (hloss_meas i).comp (measurable_const.prodMk measurable_id))
        (fun i h ↦ hbnd i ω h)⟩ hε_nn).trans (min_le_right _ _)
  have hdiv : ε / 2 =
      ((klDiv Q P).toReal + Real.log (2 * Real.sqrt (n : ℝ) / δ)) / (2 * (n : ℝ)) := by
    simp only [ε, div_div]; ring_nf
  exact (hbound ω hω Q hklQP).trans (h2.trans_eq (by rw [hdiv]))

end Papers.arxiv_2510_18410
