module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nada Cvetković, Han Cheng Lie, "Upper and
   lower bounds for local Lipschitz stability of Bayesian posteriors", arXiv:2505.23541,
   https://arxiv.org/abs/2505.23541. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23541.KullbackLeibler
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Source Statement Discrepancies and Counterexamples (`arXiv:2505.23541`, Section 5)

Formalized counterexamples demonstrating mathematical discrepancies in Section 5 of the compiled
LaTeX source `main.tex` (`arXiv:2505.23541`), constructed on
concrete probability spaces satisfying all standing and local assumptions of the corresponding
statements. See `Errata.lean`, `ErrataHellinger.lean`, and `ErrataContinuity.lean` for Sections
2, 3, 4, and 7.

## Main declarations

* `erratum_prop5_1_i_denominator`: counterexample to the denominator `Z_{Φ₁,μ₂} ⊓ Z_{Φ₂,μ₂}`
  in Proposition 5.1(i) (`L799`).
* `erratum_prop5_1_ii_and_two_regime_kl_lower`: counterexample to the intermediate bound (`L806`)
  and two-regime KL lower bound (`L855`).
* `erratum_kl_misfit_two_regime_upper_missing_nonneg`,
  `erratum_kl_prior_two_regime_upper_missing_inv_Z`: counterexamples to the two-regime KL upper
  bounds (`L857`, `L864`).

## Source correspondence

* `main.tex` (`arXiv:2505.23541`): Section 5 (`L799`, `L806`,
  `L855–864`).
-/

public section

namespace Papers.arxiv_2505_23541

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

/-! ### Finite-space measure helpers -/

section FiniteMeasureHelpers

private noncomputable def fintypeProb {α : Type*} [MeasurableSpace α]
    (w : α → ℝ) : Measure α :=
  Measure.sum fun x : α ↦ ENNReal.ofReal (w x) • Measure.dirac x

private lemma fintypeProb_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (y : α) :
    fintypeProb w {y} = ENNReal.ofReal (w y) := by
  rw [fintypeProb, Measure.sum_apply _ (measurableSet_singleton y), tsum_eq_single y]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton y)]
  · intro x hxy
    simp [Measure.dirac_apply' _ (measurableSet_singleton y), hxy]

private lemma fintypeProb_real_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (y : α) :
    (fintypeProb w).real {y} = w y := by
  rw [measureReal_def, fintypeProb_singleton, ENNReal.toReal_ofReal (hw y)]

private lemma isProbabilityMeasure_fintypeProb {α : Type*} [Fintype α] [MeasurableSpace α]
    {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) :
    IsProbabilityMeasure (fintypeProb w) := ⟨by
  rw [fintypeProb, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hw x), hsum, ENNReal.ofReal_one]⟩

private lemma ac_of_singleton_ne_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {ν : Measure α} (hν : ∀ x, ν {x} ≠ 0) : μ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  have hemp : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hν x (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hx)).trans hs.le) bot_le)
  rw [hemp, measure_empty]

private lemma ae_iff_forall_of_singleton_ne_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hμ : ∀ x, μ {x} ≠ 0) {P : α → Prop} :
    (∀ᵐ x ∂μ, P x) ↔ ∀ x, P x := by
  refine ⟨fun hae x ↦ ?_, fun h ↦ ae_of_all _ h⟩
  by_contra hx
  exact hμ x (measure_mono_null (Set.singleton_subset_iff.mpr hx) (ae_iff.mp hae))

private lemma essInf_eq_zero_of_nonneg_of_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hμ : ∀ x, μ {x} ≠ 0) {f : α → ℝ} (hnn : ∀ x, 0 ≤ f x)
    {x₀ : α} (hx₀ : f x₀ = 0) :
    essInf f μ = 0 := by
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hμ x₀ (by simp [h0])
  have hcob : IsCoboundedUnder (· ≥ ·) (ae μ) f := by
    by_contra h
    simp only [IsCoboundedUnder, IsCobounded, eventually_map, not_exists, not_forall, not_le] at h
    have hall : ∀ n : ℤ, ∀ᵐ θ ∂μ, (n : ℝ) ≤ f θ := fun n ↦ by
      obtain ⟨a, ha, hna⟩ := h (n : ℝ)
      exact ha.mono fun θ hθ ↦ hna.le.trans hθ
    have hfalse : ∀ᵐ θ ∂μ, False := (ae_all_iff.mpr hall).mono fun θ hθ ↦ by
      obtain ⟨n, hn⟩ := exists_int_gt (f θ)
      exact (hθ n).not_gt hn
    have : (ae μ).NeBot := ae_neBot.mpr hμ_ne
    exact hfalse.exists.choose_spec
  have hbdd : IsBoundedUnder (· ≥ ·) (ae μ) f := ⟨(0 : ℝ), ae_of_all _ hnn⟩
  refine le_antisymm ?_ (le_essInf_of_ae_le (0 : ℝ) (ae_of_all _ hnn) hcob)
  exact ((ae_iff_forall_of_singleton_ne_zero hμ).mp (ae_essInf_le hbdd) x₀).trans_eq hx₀

private lemma lpNorm_one_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    lpNorm f 1 μ = ∑ x : α, μ.real {x} * |f x| := by
  rw [lpNorm_one_eq_integral_abs Integrable.of_finite, integral_fintype Integrable.of_finite]
  rfl

private lemma gibbsPartition_fintypeProb {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (Φ : α → ℝ) :
    gibbsPartition (fintypeProb w) Φ = ∑ x : α, w x * Real.exp (-Φ x) := by
  have hfin : IsFiniteMeasure (fintypeProb w) := ⟨by
    rw [fintypeProb, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp⟩
  let _ : IsFiniteMeasure (fintypeProb w) := hfin
  rw [gibbsPartition_eq_integral, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [fintypeProb_real_singleton hw x, smul_eq_mul]

private lemma isProbabilityMeasure_gibbsPosterior_fintype {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [Finite α] [MeasurableSingletonClass α] (hμ : IsProbabilityMeasure μ)
    (Φ : α → ℝ) :
    IsProbabilityMeasure (gibbsPosterior μ Φ) := by
  let _ : IsProbabilityMeasure μ := hμ
  exact isProbabilityMeasure_gibbsPosterior Integrable.of_finite

private lemma gibbsPosterior_const_eq_self {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ) :
    gibbsPosterior μ (fun _ ↦ c) = μ := by
  have hZ : gibbsPartition μ (fun _ ↦ c) = Real.exp (-c) := by
    rw [gibbsPartition_eq_integral, show (fun _ : α ↦ Real.exp (-c)) = fun _ ↦ Real.exp (-c) from
      rfl, integral_const, probReal_univ, one_smul]
  ext s hs
  rw [gibbsPosterior_apply μ (fun _ ↦ c) hs]
  have hd : ∀ θ, gibbsDensity μ (fun _ ↦ c) θ = 1 := fun θ ↦ by
    rw [gibbsDensity_apply, hZ, inv_mul_cancel₀ (Real.exp_ne_zero (-c))]
  simp_rw [hd, ENNReal.ofReal_one, setLIntegral_one]

private lemma sum_measureReal_singleton_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ x : α, μ.real {x} = 1 := by
  have h := integral_fintype (μ := μ) (f := fun _ : α ↦ (1 : ℝ)) Integrable.of_finite
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  exact h.symm

private lemma toReal_klDiv_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (h₁ : ∀ x : α, 0 < μ₁.real {x})
    (h₂ : ∀ x : α, 0 < μ₂.real {x}) :
    klDiv μ₁ μ₂ ≠ ∞ ∧
      (klDiv μ₁ μ₂).toReal = ∑ x : α, μ₁.real {x} * Real.log (μ₁.real {x} / μ₂.real {x}) := by
  have h₂_ne : ∀ x : α, μ₂ {x} ≠ 0 := fun x hx ↦ (h₂ x).ne' (by simp [measureReal_def, hx])
  have hkl_nn : 0 ≤ ∑ x : α, μ₁.real {x} * Real.log (μ₁.real {x} / μ₂.real {x}) := by
    have hpt : ∀ x : α, μ₁.real {x} - μ₂.real {x} ≤
        μ₁.real {x} * Real.log (μ₁.real {x} / μ₂.real {x}) := fun x ↦ by
      have hlog := Real.one_sub_inv_le_log_of_pos (div_pos (h₁ x) (h₂ x))
      rw [inv_div] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (h₁ x).le
      rwa [mul_sub, mul_one, mul_div_cancel₀ _ (h₁ x).ne'] at hmul
    calc (0 : ℝ) = ∑ x : α, μ₁.real {x} - ∑ x : α, μ₂.real {x} := by
          rw [sum_measureReal_singleton_eq_one, sum_measureReal_singleton_eq_one, sub_self]
      _ = ∑ x : α, (μ₁.real {x} - μ₂.real {x}) := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ x : α, μ₁.real {x} * Real.log (μ₁.real {x} / μ₂.real {x}) :=
          Finset.sum_le_sum fun x _ ↦ hpt x
  have hkl := TauCeti.klDiv_eq_ofReal_sum_log_singleton (μ := μ₁) (ν := μ₂) h₂_ne
  rw [probReal_univ, probReal_univ, add_sub_cancel_right] at hkl
  rw [hkl]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hkl_nn⟩

private def bool_ber_weights (p : ℝ) : Bool → ℝ
  | true => p
  | false => 1 - p

private lemma bool_ber_weights_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) :
    0 < bool_ber_weights p b := by
  cases b <;> dsimp [bool_ber_weights] <;> linarith

private lemma bool_ber_weights_sum (p : ℝ) : ∑ b : Bool, bool_ber_weights p b = 1 := by
  rw [Fintype.sum_bool]
  dsimp [bool_ber_weights]
  ring

private lemma gibbsPosterior_fintypeProb_real_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (Φ : α → ℝ) (x : α) :
    (gibbsPosterior (fintypeProb w) Φ).real {x} =
      gibbsDensity (fintypeProb w) Φ x * w x := by
  rw [measureReal_def, gibbsPosterior_apply (fintypeProb w) Φ (measurableSet_singleton x),
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac x, smul_eq_mul,
    ENNReal.toReal_mul, fintypeProb_singleton, ENNReal.toReal_ofReal (gibbsDensity_nonneg _ _ _),
    ENNReal.toReal_ofReal (hw x), mul_comm]

private lemma exp_ten_gt_thousand : (1000 : ℝ) < Real.exp 10 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
    pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  linarith

end FiniteMeasureHelpers

/-! ### Section 5 errata: Kullback–Leibler bounds (`L799`, `L806`, `L855`, `L857`, `L864`) -/

section Section5Errata

/-- Counterexample to the denominator `Z_{Φ₁, μ₂} ⊓ Z_{Φ₂, μ₂}` in Proposition 5.1(i) (`L799`):
with `μ₁ = Ber(1 / 1000)`, `μ₂ = Ber(1 / 2)` on `Bool`, and `Φ₁ = Φ₂ = (0 on true, 10 on false)`,
all hypotheses hold, yet
`√(2 * (klDiv μ₁ μ₂).toReal) / Z_{Φ₁, μ₂} < |log (Z_{Φ₂, μ₂} / Z_{Φ₁, μ₁})|`. -/
theorem erratum_prop5_1_i_denominator :
    ∃ (μ₁ μ₂ : Measure Bool) (Φ₁ Φ₂ : Bool → ℝ),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
        IsProbabilityMeasure (gibbsPosterior μ₁ Φ₁) ∧
        IsProbabilityMeasure (gibbsPosterior μ₂ Φ₂) ∧
        μ₁ ≪ μ₂ ∧ klDiv μ₁ μ₂ ≠ ∞ ∧
        essInf Φ₁ μ₁ = 0 ∧ essInf Φ₁ μ₂ = 0 ∧ essInf Φ₂ μ₂ = 0 ∧
        Integrable Φ₁ μ₁ ∧ Integrable Φ₂ μ₁ ∧
        lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ₂ / (gibbsPartition μ₂ Φ₁ ⊓ gibbsPartition μ₂ Φ₂) +
          √(2 * (klDiv μ₁ μ₂).toReal) / (gibbsPartition μ₂ Φ₁ ⊓ gibbsPartition μ₂ Φ₂) <
          |Real.log (gibbsPartition μ₂ Φ₂ / gibbsPartition μ₁ Φ₁)| := by
  let μ₁ := fintypeProb (bool_ber_weights (1 / 1000))
  let μ₂ := fintypeProb (bool_ber_weights (1 / 2))
  let Φ : Bool → ℝ := fun b ↦ if b then 0 else 10
  have hw1 : ∀ b, 0 < bool_ber_weights (1 / 1000) b :=
    bool_ber_weights_pos (by norm_num) (by norm_num)
  have hw2 : ∀ b, 0 < bool_ber_weights (1 / 2) b :=
    bool_ber_weights_pos (by norm_num) (by norm_num)
  have hμ1 := isProbabilityMeasure_fintypeProb (fun b ↦ (hw1 b).le) (bool_ber_weights_sum _)
  have hμ2 := isProbabilityMeasure_fintypeProb (fun b ↦ (hw2 b).le) (bool_ber_weights_sum _)
  have hs1 : ∀ b, μ₁ {b} ≠ 0 := fun b ↦ by
    rw [fintypeProb_singleton]; exact ENNReal.ofReal_ne_zero_iff.mpr (hw1 b)
  have hs2 : ∀ b, μ₂ {b} ≠ 0 := fun b ↦ by
    rw [fintypeProb_singleton]; exact ENNReal.ofReal_ne_zero_iff.mpr (hw2 b)
  have hZ1 : gibbsPartition μ₁ Φ = 1 / 1000 + (999 / 1000) * Real.exp (-10) := by
    rw [gibbsPartition_fintypeProb (fun b ↦ (hw1 b).le), Fintype.sum_bool]
    simp [bool_ber_weights, Φ]; ring
  have hZ2 : gibbsPartition μ₂ Φ = (1 + Real.exp (-10)) / 2 := by
    rw [gibbsPartition_fintypeProb (fun b ↦ (hw2 b).le), Fintype.sum_bool]
    simp [bool_ber_weights, Φ]; ring
  have hZ1_pos : 0 < gibbsPartition μ₁ Φ := by rw [hZ1]; positivity
  have hZ2_pos : 0 < gibbsPartition μ₂ Φ := by rw [hZ2]; positivity
  have hZ1_lt : gibbsPartition μ₁ Φ < 2 / 1000 := by
    have hexp_lt : Real.exp (-10) < 1 / 1000 := by
      rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 10)]
      linarith [exp_ten_gt_thousand]
    rw [hZ1]; linarith
  have hZ2_gt : 1 / 2 < gibbsPartition μ₂ Φ := by rw [hZ2]; linarith [Real.exp_pos (-10)]
  have hdiv_gt : Real.exp 5 < gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ := by
    have he5 : Real.exp 5 < 250 := by
      have hp : (Real.exp 1) ^ 5 < 3 ^ 5 :=
        pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos _).le (by norm_num)
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
    have hq : (250 : ℝ) < gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ := by
      rw [lt_div_iff₀ hZ1_pos]; linarith
    exact he5.trans hq
  have hlog_gt : 5 < |Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ)| := by
    have hlt := Real.log_lt_log (Real.exp_pos 5) hdiv_gt
    rw [Real.log_exp] at hlt
    exact hlt.trans_le (le_abs_self _)
  obtain ⟨hkl_ne_top, hkl_eq⟩ := toReal_klDiv_fintype μ₁ μ₂
    (fun b ↦ by rw [fintypeProb_real_singleton (fun b ↦ (hw1 b).le)]; exact hw1 b)
    (fun b ↦ by rw [fintypeProb_real_singleton (fun b ↦ (hw2 b).le)]; exact hw2 b)
  have hkl_lt : (klDiv μ₁ μ₂).toReal < 1 := by
    rw [hkl_eq, Fintype.sum_bool, fintypeProb_real_singleton (fun b ↦ (hw1 b).le),
      fintypeProb_real_singleton (fun b ↦ (hw2 b).le),
      fintypeProb_real_singleton (fun b ↦ (hw1 b).le),
      fintypeProb_real_singleton (fun b ↦ (hw2 b).le)]
    simp only [bool_ber_weights]
    have hlog_t : Real.log ((1 / 1000 : ℝ) / (1 / 2)) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    have hlog_f : Real.log ((1 - 1 / 1000 : ℝ) / (1 - 1 / 2)) < 1 := by
      have hlt2 : Real.log ((1 - 1 / 1000 : ℝ) / (1 - 1 / 2)) < Real.log 2 :=
        Real.log_lt_log (by norm_num) (by norm_num)
      have h2e : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
      exact hlt2.trans h2e
    nlinarith
  have hsqrt_lt : √(2 * (klDiv μ₁ μ₂).toReal) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  refine ⟨μ₁, μ₂, Φ, Φ, hμ1, hμ2,
    isProbabilityMeasure_gibbsPosterior_fintype hμ1 Φ,
    isProbabilityMeasure_gibbsPosterior_fintype hμ2 Φ,
    ac_of_singleton_ne_zero μ₁ hs2, hkl_ne_top,
    essInf_eq_zero_of_nonneg_of_eq_zero hs1 (fun b ↦ by cases b <;> norm_num [Φ]) (x₀ := true) rfl,
    essInf_eq_zero_of_nonneg_of_eq_zero hs2 (fun b ↦ by cases b <;> norm_num [Φ]) (x₀ := true) rfl,
    essInf_eq_zero_of_nonneg_of_eq_zero hs2 (fun b ↦ by cases b <;> norm_num [Φ]) (x₀ := true) rfl,
    Integrable.of_finite, Integrable.of_finite, ?_⟩
  rw [show (fun θ : Bool ↦ Φ θ - Φ θ) = 0 from funext fun _ ↦ sub_self _, lpNorm_zero, min_self,
    zero_div, zero_add]
  have hdiv_lt : √(2 * (klDiv μ₁ μ₂).toReal) / gibbsPartition μ₂ Φ < 4 := by
    rw [div_lt_iff₀ hZ2_pos]; linarith
  linarith

/-- Counterexample to the intermediate bound in Proposition 5.1(ii) (`L806`) and the two-regime
misfit lower bound (`L855`): on `Unit` with `dirac ()`, `Φ₁ ≡ 0`, `Φ₂ ≡ 1`, `μ₁ = μ₂ = μ`,
all hypotheses hold and `d_KL((μ)_Φ₁ ‖ (μ)_Φ₂) = 0`, yet the intermediate term at `L806` equals `2`
and the lower bound at `L855` equals `1 / 2 > 0`. -/
theorem erratum_prop5_1_ii_and_two_regime_kl_lower :
    let μ : Measure Unit := Measure.dirac ()
    let Φ₁ : Unit → ℝ := fun _ ↦ 0
    let Φ₂ : Unit → ℝ := fun _ ↦ 1
    let d := (klDiv (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal
    let γ : ℝ := if d < 2 then 2 else 1
    IsProbabilityMeasure μ ∧
      IsProbabilityMeasure (gibbsPosterior μ Φ₁) ∧
      IsProbabilityMeasure (gibbsPosterior μ Φ₂) ∧
      gibbsPosterior μ Φ₁ ≪ gibbsPosterior μ Φ₂ ∧
      MemLp Φ₁ ∞ μ ∧ MemLp Φ₂ ∞ μ ∧ essInf Φ₁ μ = 0 ∧ (0 ≤ᵐ[μ] Φ₁) ∧
      d = 0 ∧
      d + √(2 * d) < Real.exp (-lpNorm Φ₁ ∞ μ) / gibbsPartition μ Φ₁ *
        (∫ θ, |Φ₂ θ - Φ₁ θ| ∂μ + |Real.log (gibbsPartition μ Φ₂ / gibbsPartition μ Φ₁)| +
          ∫ θ, |llr μ μ θ| ∂μ) ∧
      d < (1 / 8 : ℝ) * (Real.exp (-lpNorm Φ₁ ∞ μ) / gibbsPartition μ Φ₁ *
        (lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ +
          |Real.log (gibbsPartition μ Φ₂ / gibbsPartition μ Φ₁)|)) ^ γ := by
  intro μ Φ₁ Φ₂ d γ
  have hp1 : IsProbabilityMeasure (gibbsPosterior μ Φ₁) := by
    rw [gibbsPosterior_const_eq_self]; infer_instance
  have hp2 : IsProbabilityMeasure (gibbsPosterior μ Φ₂) := by
    rw [gibbsPosterior_const_eq_self]; infer_instance
  have hd : d = 0 := by
    change (klDiv (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal = 0
    rw [gibbsPosterior_const_eq_self, gibbsPosterior_const_eq_self, klDiv_self, ENNReal.toReal_zero]
  have hγ : γ = 2 := by dsimp [γ]; rw [hd]; norm_num
  have hZ1 : gibbsPartition μ Φ₁ = 1 := by
    rw [gibbsPartition_eq_integral, integral_dirac, show Φ₁ () = 0 from rfl, neg_zero,
      Real.exp_zero]
  have hZ2 : gibbsPartition μ Φ₂ = Real.exp (-1) := by
    rw [gibbsPartition_eq_integral, integral_dirac]
  have hlinf : lpNorm Φ₁ ∞ μ = 0 := lpNorm_fun_zero ∞ μ
  have hl1 : lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ = 1 := by
    rw [lpNorm_one_eq_integral_abs Integrable.of_finite, integral_dirac]
    simp [Φ₁, Φ₂]
  have hint_abs : ∫ θ, |Φ₂ θ - Φ₁ θ| ∂μ = 1 := by
    rw [integral_dirac]; simp [Φ₁, Φ₂]
  have hllr_zero : ∫ θ, |llr μ μ θ| ∂μ = 0 := by
    have hae : (fun θ ↦ |llr μ μ θ|) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [llr_self (μ := μ)] with θ hθ
      simp [hθ]
    rw [integral_congr_ae hae, integral_zero]
  have hess : essInf Φ₁ μ = 0 :=
    essInf_eq_zero_of_nonneg_of_eq_zero (fun () ↦ by simp [μ]) (fun _ ↦ le_rfl) (x₀ := ()) rfl
  refine ⟨inferInstance, hp1, hp2, ?_, memLp_const 0, memLp_const 1, hess,
    ae_of_all _ (fun _ ↦ le_rfl), hd, ?_, ?_⟩
  · rw [gibbsPosterior_const_eq_self, gibbsPosterior_const_eq_self]
  · rw [hd, mul_zero, Real.sqrt_zero, add_zero, hlinf, hZ1, hZ2, hint_abs, hllr_zero,
      neg_zero, Real.exp_zero, div_one, one_mul, div_one, Real.log_exp, abs_neg, abs_one, add_zero]
    norm_num
  · rw [hd, hγ, hlinf, hZ1, hZ2, hl1, neg_zero, Real.exp_zero, div_one, one_mul, div_one,
      Real.log_exp, abs_neg, abs_one]
    norm_num

/-- Counterexample to the two-regime misfit-to-posterior KL upper bound (`L857`) when
nonnegativity (`0 ≤ᵐ[μ] Φ₁` / `essInf Φ₁ μ = 0`) is omitted: on `Bool` with uniform prior and
misfits `(-11, -10)` and `(-10, -11)`, `Z₁ = Z₂ > 500`, `‖Φ₂ - Φ₁‖₁ = 1`, yet
`d_KL(μ_{Φ₁} ‖ μ_{Φ₂}) = (e - 1) / (e + 1) > 1 / 3 > 1 / 500`. -/
theorem erratum_kl_misfit_two_regime_upper_missing_nonneg :
    ∃ (μ : Measure Bool) (Φ₁ Φ₂ : Bool → ℝ),
      IsProbabilityMeasure μ ∧ MemLp Φ₁ ∞ μ ∧ MemLp Φ₂ ∞ μ ∧
        IsProbabilityMeasure (gibbsPosterior μ Φ₁) ∧
        IsProbabilityMeasure (gibbsPosterior μ Φ₂) ∧
        klDiv (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ≠ ∞ ∧
        (gibbsPartition μ Φ₁)⁻¹ * lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ +
            |Real.log (gibbsPartition μ Φ₂ / gibbsPartition μ Φ₁)| <
          (klDiv (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal := by
  let μ := fintypeProb (bool_ber_weights (1 / 2))
  let Φ₁ : Bool → ℝ := fun b ↦ if b then -11 else -10
  let Φ₂ : Bool → ℝ := fun b ↦ if b then -10 else -11
  have hw_pos : ∀ b, 0 < bool_ber_weights (1 / 2) b :=
    bool_ber_weights_pos (by norm_num) (by norm_num)
  have hw_nn : ∀ b, 0 ≤ bool_ber_weights (1 / 2) b := fun b ↦ (hw_pos b).le
  have hμ := isProbabilityMeasure_fintypeProb hw_nn (bool_ber_weights_sum _)
  have hZ₁ : gibbsPartition μ Φ₁ = (Real.exp 11 + Real.exp 10) / 2 := by
    rw [gibbsPartition_fintypeProb hw_nn, Fintype.sum_bool]
    simp [bool_ber_weights, Φ₁]; ring
  have hZ₂ : gibbsPartition μ Φ₂ = (Real.exp 11 + Real.exp 10) / 2 := by
    rw [gibbsPartition_fintypeProb hw_nn, Fintype.sum_bool]
    simp [bool_ber_weights, Φ₂]; ring
  have hZeq : gibbsPartition μ Φ₁ = gibbsPartition μ Φ₂ := hZ₁.trans hZ₂.symm
  have hZbig : (500 : ℝ) < gibbsPartition μ Φ₁ := by
    rw [hZ₁]; linarith [exp_ten_gt_thousand, Real.exp_pos 11]
  have h11 : Real.exp 11 = Real.exp 1 * Real.exp 10 := by
    rw [← Real.exp_add]; congr 1; norm_num
  have he10 : 0 < Real.exp 10 := Real.exp_pos 10
  have hden0 : 0 < Real.exp 1 + 1 := add_pos (Real.exp_pos 1) zero_lt_one
  have ha_eq : (Real.exp 11 + Real.exp 10) / 2 = (Real.exp 1 + 1) * Real.exp 10 / 2 := by
    rw [h11]; ring
  have hp1t : (gibbsPosterior μ Φ₁).real {true} = Real.exp 1 / (Real.exp 1 + 1) := by
    rw [gibbsPosterior_fintypeProb_real_singleton hw_nn, gibbsDensity_apply, hZ₁, ha_eq]
    simp only [Φ₁, ↓reduceIte, neg_neg, bool_ber_weights]
    rw [h11]; field_simp [he10.ne', hden0.ne']
  have hp1f : (gibbsPosterior μ Φ₁).real {false} = 1 / (Real.exp 1 + 1) := by
    rw [gibbsPosterior_fintypeProb_real_singleton hw_nn, gibbsDensity_apply, hZ₁, ha_eq]
    simp only [Φ₁, Bool.false_eq_true, ↓reduceIte, neg_neg, bool_ber_weights]
    field_simp [he10.ne', hden0.ne']; ring
  have hp2t : (gibbsPosterior μ Φ₂).real {true} = 1 / (Real.exp 1 + 1) := by
    rw [gibbsPosterior_fintypeProb_real_singleton hw_nn, gibbsDensity_apply, hZ₂, ha_eq]
    simp only [Φ₂, ↓reduceIte, neg_neg, bool_ber_weights]
    field_simp [he10.ne', hden0.ne']
  have hp2f : (gibbsPosterior μ Φ₂).real {false} = Real.exp 1 / (Real.exp 1 + 1) := by
    rw [gibbsPosterior_fintypeProb_real_singleton hw_nn, gibbsDensity_apply, hZ₂, ha_eq]
    simp only [Φ₂, Bool.false_eq_true, ↓reduceIte, neg_neg, bool_ber_weights]
    rw [h11]; field_simp [he10.ne', hden0.ne']; ring
  have hL1 : lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ = 1 := by
    rw [lpNorm_one_fintype, Fintype.sum_bool, fintypeProb_real_singleton hw_nn,
      fintypeProb_real_singleton hw_nn]
    norm_num [bool_ber_weights, Φ₁, Φ₂]
  have hp1 := isProbabilityMeasure_gibbsPosterior_fintype hμ Φ₁
  have hp2 := isProbabilityMeasure_gibbsPosterior_fintype hμ Φ₂
  have hp_pos1 : ∀ b, 0 < (gibbsPosterior μ Φ₁).real {b} := fun b ↦ by
    cases b <;> [rw [hp1f]; rw [hp1t]] <;> positivity
  have hp_pos2 : ∀ b, 0 < (gibbsPosterior μ Φ₂).real {b} := fun b ↦ by
    cases b <;> [rw [hp2f]; rw [hp2t]] <;> positivity
  obtain ⟨hkl_ne_top, hkl_eq⟩ := toReal_klDiv_fintype
    (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) hp_pos1 hp_pos2
  have hkl_gt : (1 / 3 : ℝ) < (klDiv (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal := by
    rw [hkl_eq, Fintype.sum_bool, hp1t, hp1f, hp2t, hp2f]
    have hqt : (Real.exp 1 / (Real.exp 1 + 1)) / (1 / (Real.exp 1 + 1)) = Real.exp 1 := by
      field_simp [hden0.ne']
    have hqf : (1 / (Real.exp 1 + 1)) / (Real.exp 1 / (Real.exp 1 + 1)) = (Real.exp 1)⁻¹ := by
      field_simp [hden0.ne']
    rw [hqt, hqf, Real.log_inv, Real.log_exp]
    have heq : Real.exp 1 / (Real.exp 1 + 1) * 1 + 1 / (Real.exp 1 + 1) * -1 =
        (Real.exp 1 - 1) / (Real.exp 1 + 1) := by ring
    rw [heq, lt_div_iff₀ hden0]
    linarith [Real.exp_one_gt_d9]
  have hL1_sym : lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ = 1 := by
    have h := lpNorm_sub_comm Φ₂ Φ₁ 1 μ
    change lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ = lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ at h
    exact h.trans hL1
  have hZ_pos : 0 < gibbsPartition μ Φ₁ := by rw [hZ₁]; positivity
  have hrhs : (gibbsPartition μ Φ₁)⁻¹ * lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ +
      |Real.log (gibbsPartition μ Φ₂ / gibbsPartition μ Φ₁)| < 1 / 500 := by
    rw [← hZeq, div_self hZ_pos.ne', Real.log_one, abs_zero, add_zero, hL1_sym, mul_one,
      inv_lt_iff_one_lt_mul₀ hZ_pos]
    linarith
  exact ⟨μ, Φ₁, Φ₂, hμ,
    memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable 11
      (ae_of_all _ fun b ↦ by cases b <;> norm_num [Φ₁]),
    memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable 11
      (ae_of_all _ fun b ↦ by cases b <;> norm_num [Φ₂]),
    hp1, hp2, hkl_ne_top, by linarith [hrhs, hkl_gt]⟩

/-- Counterexample to the two-regime prior-to-posterior KL upper bound (`L864`) when the factor
`(gibbsPartition μ₁ Φ)⁻¹` is omitted: on `Fin 3` with weights `(99/100, 9/1000, 1/1000)`,
`(99/100, 1/1000, 9/1000)` and `Φ = (20, 0, 0)`, `0 ≤ Φ` and `essInf Φ μᵢ = 0`, `Z₁ = Z₂ < 11/1000`,
`(klDiv μ₁ μ₂).toReal < 2` (`ξ = 1/2`), yet the omitted-factor bound is
`< 1/2 < d_KL((μ₁)_Φ ‖ (μ₂)_Φ)`. -/
theorem erratum_kl_prior_two_regime_upper_missing_inv_Z :
    ∃ (μ₁ μ₂ : Measure (Fin 3)) (Φ : Fin 3 → ℝ),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
        μ₁ ≪ μ₂ ∧ klDiv μ₁ μ₂ ≠ ∞ ∧
        MemLp Φ ∞ μ₁ ∧ MemLp Φ ∞ μ₂ ∧
        (∀ θ, 0 ≤ Φ θ) ∧ essInf Φ μ₁ = 0 ∧ essInf Φ μ₂ = 0 ∧
        IsProbabilityMeasure (gibbsPosterior μ₁ Φ) ∧
        IsProbabilityMeasure (gibbsPosterior μ₂ Φ) ∧
        klDiv (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ≠ ∞ ∧
        (let ξ : ℝ := if 2 ≤ (klDiv μ₁ μ₂).toReal then 1 else 1 / 2
        |Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ)| +
            2 * √2 * (klDiv μ₁ μ₂).toReal ^ ξ <
          (klDiv (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)).toReal) := by
  let w₁ : Fin 3 → ℝ := ![99 / 100, 9 / 1000, 1 / 1000]
  let w₂ : Fin 3 → ℝ := ![99 / 100, 1 / 1000, 9 / 1000]
  let Φ : Fin 3 → ℝ := ![20, 0, 0]
  let μ₁ := fintypeProb w₁
  let μ₂ := fintypeProb w₂
  have hw1_pos : ∀ i : Fin 3, 0 < w₁ i := fun i ↦ by fin_cases i <;> norm_num [w₁]
  have hw2_pos : ∀ i : Fin 3, 0 < w₂ i := fun i ↦ by fin_cases i <;> norm_num [w₂]
  have hw1_sum : ∑ i : Fin 3, w₁ i = 1 := by simp [Fin.sum_univ_three, w₁]; norm_num
  have hw2_sum : ∑ i : Fin 3, w₂ i = 1 := by simp [Fin.sum_univ_three, w₂]; norm_num
  have hμ1 := isProbabilityMeasure_fintypeProb (fun i ↦ (hw1_pos i).le) hw1_sum
  have hμ2 := isProbabilityMeasure_fintypeProb (fun i ↦ (hw2_pos i).le) hw2_sum
  have hs1 : ∀ i : Fin 3, μ₁ {i} ≠ 0 := fun i ↦ by
    rw [fintypeProb_singleton]; exact ENNReal.ofReal_ne_zero_iff.mpr (hw1_pos i)
  have hs2 : ∀ i : Fin 3, μ₂ {i} ≠ 0 := fun i ↦ by
    rw [fintypeProb_singleton]; exact ENNReal.ofReal_ne_zero_iff.mpr (hw2_pos i)
  have hZ1 : gibbsPartition μ₁ Φ = (99 / 100 : ℝ) * Real.exp (-20) + 1 / 100 := by
    rw [gibbsPartition_fintypeProb (fun i ↦ (hw1_pos i).le), Fin.sum_univ_three]
    simp [w₁, Φ]; ring
  have hZ2 : gibbsPartition μ₂ Φ = (99 / 100 : ℝ) * Real.exp (-20) + 1 / 100 := by
    rw [gibbsPartition_fintypeProb (fun i ↦ (hw2_pos i).le), Fin.sum_univ_three]
    simp [w₂, Φ]; ring
  have hZ_eq : gibbsPartition μ₁ Φ = gibbsPartition μ₂ Φ := hZ1.trans hZ2.symm
  have hZ_pos : 0 < gibbsPartition μ₁ Φ := by rw [hZ1]; positivity
  have hZ_lt : gibbsPartition μ₁ Φ < 11 / 1000 := by
    have he20 : (1000 : ℝ) < Real.exp 20 := by
      have hsq : Real.exp 20 = Real.exp 10 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith [exp_ten_gt_thousand]
    have hexp_lt : Real.exp (-20) < 1 / 1000 := by
      rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 20)]
      linarith
    rw [hZ1]; linarith
  have hlog9_gt : (2 : ℝ) < Real.log 9 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  have hlog9_lt : Real.log 9 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he3 : (2.5 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.5 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ he3 (by positivity) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  obtain ⟨hkl_ne_top, hkl_eq⟩ := toReal_klDiv_fintype μ₁ μ₂
    (fun i ↦ by rw [fintypeProb_real_singleton (fun i ↦ (hw1_pos i).le)]; exact hw1_pos i)
    (fun i ↦ by rw [fintypeProb_real_singleton (fun i ↦ (hw2_pos i).le)]; exact hw2_pos i)
  have hkl_val : (klDiv μ₁ μ₂).toReal = (8 / 1000 : ℝ) * Real.log 9 := by
    rw [hkl_eq, Fin.sum_univ_three]
    dsimp only [μ₁, μ₂]
    simp only [fintypeProb_real_singleton (fun i ↦ (hw1_pos i).le),
      fintypeProb_real_singleton (fun i ↦ (hw2_pos i).le)]
    simp only [w₁, w₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
    ring
  have hkl_lt_2 : (klDiv μ₁ μ₂).toReal < 2 := by rw [hkl_val]; linarith
  have hξ : (if 2 ≤ (klDiv μ₁ μ₂).toReal then (1 : ℝ) else 1 / 2) = 1 / 2 := by
    simp only [hkl_lt_2.not_ge, ↓reduceIte]
  have hp1 := isProbabilityMeasure_gibbsPosterior_fintype hμ1 Φ
  have hp2 := isProbabilityMeasure_gibbsPosterior_fintype hμ2 Φ
  have hp1_pos : ∀ i : Fin 3, 0 < (gibbsPosterior μ₁ Φ).real {i} := fun i ↦ by
    rw [gibbsPosterior_fintypeProb_real_singleton (fun i ↦ (hw1_pos i).le), gibbsDensity_apply]
    exact mul_pos (mul_pos (inv_pos.mpr hZ_pos) (Real.exp_pos _)) (hw1_pos i)
  have hp2_pos : ∀ i : Fin 3, 0 < (gibbsPosterior μ₂ Φ).real {i} := fun i ↦ by
    rw [gibbsPosterior_fintypeProb_real_singleton (fun i ↦ (hw2_pos i).le), gibbsDensity_apply]
    rw [← hZ_eq]
    exact mul_pos (mul_pos (inv_pos.mpr hZ_pos) (Real.exp_pos _)) (hw2_pos i)
  obtain ⟨hklp_ne_top, hklp_eq⟩ := toReal_klDiv_fintype
    (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) hp1_pos hp2_pos
  have hklp_val : (klDiv (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)).toReal =
      (8 / 1000 : ℝ) / gibbsPartition μ₁ Φ * Real.log 9 := by
    have hp1_i : ∀ i : Fin 3,
        (gibbsPosterior μ₁ Φ).real {i} = (gibbsPartition μ₁ Φ)⁻¹ * Real.exp (-Φ i) * w₁ i :=
      fun i ↦ by
        rw [gibbsPosterior_fintypeProb_real_singleton (fun j ↦ (hw1_pos j).le), gibbsDensity_apply]
    have hp2_i : ∀ i : Fin 3,
        (gibbsPosterior μ₂ Φ).real {i} = (gibbsPartition μ₁ Φ)⁻¹ * Real.exp (-Φ i) * w₂ i :=
      fun i ↦ by
        rw [gibbsPosterior_fintypeProb_real_singleton (fun j ↦ (hw2_pos j).le), gibbsDensity_apply,
          ← hZ_eq]
    rw [hklp_eq, Fin.sum_univ_three, hp1_i 0, hp1_i 1, hp1_i 2, hp2_i 0, hp2_i 1, hp2_i 2]
    have hw10 : w₁ 0 = 99 / 100 := rfl
    have hw11 : w₁ 1 = 9 / 1000 := rfl
    have hw12 : w₁ 2 = 1 / 1000 := rfl
    have hw20 : w₂ 0 = 99 / 100 := rfl
    have hw21 : w₂ 1 = 1 / 1000 := rfl
    have hw22 : w₂ 2 = 9 / 1000 := rfl
    have hΦ0 : Φ 0 = 20 := rfl
    have hΦ1 : Φ 1 = 0 := rfl
    have hΦ2 : Φ 2 = 0 := rfl
    rw [hw10, hw11, hw12, hw20, hw21, hw22, hΦ0, hΦ1, hΦ2, neg_zero, Real.exp_zero, mul_one]
    have hdiv0 : (gibbsPartition μ₁ Φ)⁻¹ * Real.exp (-20) * (99 / 100) /
        ((gibbsPartition μ₁ Φ)⁻¹ * Real.exp (-20) * (99 / 100)) = 1 :=
      div_self (mul_ne_zero (mul_ne_zero (inv_ne_zero hZ_pos.ne') (Real.exp_ne_zero _))
        (by norm_num))
    have hdiv1 : (gibbsPartition μ₁ Φ)⁻¹ * (9 / 1000) / ((gibbsPartition μ₁ Φ)⁻¹ * (1 / 1000)) =
        9 := by
      field_simp [hZ_pos.ne']
    have hdiv2 : (gibbsPartition μ₁ Φ)⁻¹ * (1 / 1000) / ((gibbsPartition μ₁ Φ)⁻¹ * (9 / 1000)) =
        (9 : ℝ)⁻¹ := by
      field_simp [hZ_pos.ne']
    rw [hdiv0, Real.log_one, mul_zero, zero_add, hdiv1, hdiv2, Real.log_inv]
    ring
  have hklp_gt_1 : 1 < (klDiv (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)).toReal := by
    rw [hklp_val]
    have hq : 8 / 11 < (8 / 1000 : ℝ) / gibbsPartition μ₁ Φ := by
      rw [lt_div_iff₀ hZ_pos]; linarith
    nlinarith
  have hrhs_lt : 2 * √2 * (klDiv μ₁ μ₂).toReal ^ (1 / 2 : ℝ) < 1 := by
    rw [← Real.sqrt_eq_rpow,
      show 2 * √2 * √(klDiv μ₁ μ₂).toReal = 2 * √(2 * (klDiv μ₁ μ₂).toReal) by
        rw [Real.sqrt_mul (by norm_num), mul_assoc]]
    have hkl_lt_half : 2 * (klDiv μ₁ μ₂).toReal < 1 / 4 := by
      rw [hkl_val]; linarith
    have hsq : √(2 * (klDiv μ₁ μ₂).toReal) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    linarith
  refine ⟨μ₁, μ₂, Φ, hμ1, hμ2, ac_of_singleton_ne_zero μ₁ hs2, hkl_ne_top,
    memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable 20
      (ae_of_all _ fun i ↦ by fin_cases i <;> norm_num [Φ]),
    memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable 20
      (ae_of_all _ fun i ↦ by fin_cases i <;> norm_num [Φ]),
    (fun i ↦ by fin_cases i <;> norm_num [Φ]),
    essInf_eq_zero_of_nonneg_of_eq_zero hs1 (fun i ↦ by fin_cases i <;> norm_num [Φ]) (x₀ := 1)
      rfl,
    essInf_eq_zero_of_nonneg_of_eq_zero hs2 (fun i ↦ by fin_cases i <;> norm_num [Φ]) (x₀ := 1)
      rfl,
    hp1, hp2, hklp_ne_top, ?_⟩
  dsimp only
  rw [hξ, ← hZ_eq, div_self hZ_pos.ne', Real.log_one, abs_zero, zero_add]
  linarith

end Section5Errata

end Papers.arxiv_2505_23541
