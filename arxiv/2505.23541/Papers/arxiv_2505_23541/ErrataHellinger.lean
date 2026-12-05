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

public import Papers.arxiv_2505_23541.Hellinger
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum

/-!
# Source Statement Discrepancies and Counterexamples (`arXiv:2505.23541`, Section 4)

Formalized counterexamples demonstrating mathematical discrepancies in Section 4 of the compiled
LaTeX source `main.tex` (`arXiv:2505.23541`), constructed on
concrete probability spaces satisfying all standing and local assumptions of the corresponding
statements. See `Errata.lean`, `ErrataKL.lean`, and `ErrataContinuity.lean` for Sections 2, 3,
5, and 7.

## Main declarations

* `erratum_le_cam_hellinger_sq_le_tv_fails`,
  `erratum_le_cam_lt_one_impl_fails`: counterexamples to the normalization-mismatched Le Cam
  inequalities (`L657`, `L660`).
* `erratum_prop4_1_log_ratio_sign`: counterexample to the sign of
  `+ log(Z_{Φ₂,μ} / Z_{Φ₁,μ})` in Proposition 4.1 (`L678`, `L685`, `L688`).
* `erratum_prop4_2_equality_iff_fails`: counterexample to the `Φ₁ =ᵐ[μ] Φ₂` equality claim in
  Proposition 4.2 (`L698`).
* `erratum_prop4_3_equality_iff_fails`: counterexample to the `μ₁ = μ₂` equality claims in
  Proposition 4.3 (`L730` for `L726`, and `L737`).
* `erratum_hellinger_misfit_level_set_missing_nonneg`,
  `erratum_hellinger_prior_level_set_missing_nonneg`: counterexamples showing omitted
  nonnegativity invalidates the Hellinger level-set upper bounds (`L756–758`, `L761–763`).

## Source correspondence

* `main.tex` (`arXiv:2505.23541`): Section 4 (`L657`, `L660`,
  `L678–688`, `L698`, `L730`, `L737`, `L756–763`).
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

private lemma toReal_rnDeriv_apply_of_singleton_ne_zero {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : ∀ x, ν {x} ≠ 0) (x : α) :
    (μ.rnDeriv ν x).toReal = μ.real {x} / ν.real {x} := by
  have h := Measure.setLIntegral_rnDeriv (ac_of_singleton_ne_zero μ hν) {x}
  rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac x, smul_eq_mul,
    mul_comm] at h
  have htr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul] at htr
  have hνr : ν.real {x} ≠ 0 := (ENNReal.toReal_pos (hν x) (measure_ne_top ν {x})).ne'
  exact eq_div_of_mul_eq hνr htr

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

private lemma tvDist_fintype_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₁ μ₂ : Measure α) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    (1 / 2 : ℝ) * tvDist μ₁ μ₂ = (1 / 2 : ℝ) * ∑ x : α, |μ₁.real {x} - μ₂.real {x}| := by
  let ν : Measure α := Measure.count
  have hν_pos : ∀ x : α, ν {x} ≠ 0 := fun x ↦ by simp [ν]
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  rw [half_tvDist_eq_integral_abs_sub_rnDeriv (ac_of_singleton_ne_zero μ₁ hν_pos)
    (ac_of_singleton_ne_zero μ₂ hν_pos), integral_fintype Integrable.of_finite]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hνr : ν.real {x} = 1 := by simp [ν, measureReal_def]
  rw [toReal_rnDeriv_apply_of_singleton_ne_zero μ₁ ν hν_pos x,
    toReal_rnDeriv_apply_of_singleton_ne_zero μ₂ ν hν_pos x, hνr, div_one, div_one,
    smul_eq_mul, one_mul]

private lemma hellingerSq_fintype_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₁ μ₂ : Measure α) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    hellingerSq μ₁ μ₂ = ∑ x : α, (√(μ₁.real {x}) - √(μ₂.real {x})) ^ 2 := by
  let ν : Measure α := Measure.count
  have hν_pos : ∀ x : α, ν {x} ≠ 0 := fun x ↦ by simp [ν]
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  rw [hellingerSq_eq_integral_of_ac (ac_of_singleton_ne_zero μ₁ hν_pos)
    (ac_of_singleton_ne_zero μ₂ hν_pos), integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hνr : ν.real {x} = 1 := by simp [ν, measureReal_def]
  rw [toReal_rnDeriv_apply_of_singleton_ne_zero μ₁ ν hν_pos x,
    toReal_rnDeriv_apply_of_singleton_ne_zero μ₂ ν hν_pos x, hνr, div_one, div_one,
    smul_eq_mul, one_mul]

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

/-! ### Section 4 errata: Le Cam (`L657`, `L660`), Prop 4.1–4.3, and level sets (`L756–763`) -/

section Section4Errata

/-- Counterexample to `d_H² ≤ d_TV` (`L657`) under the paper's `[0, √2]`-normalized Hellinger
(`L650`) and `[0, 1]`-normalized total variation (`L435`): `dirac true` and `dirac false` on `Bool`
have `(1 / 2) * tvDist μ₁ μ₂ = 1 < 2 = hellingerDist μ₁ μ₂ ^ 2`. -/
theorem erratum_le_cam_hellinger_sq_le_tv_fails :
    let μ₁ : Measure Bool := Measure.dirac true
    let μ₂ : Measure Bool := Measure.dirac false
    IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      (1 / 2 : ℝ) * tvDist μ₁ μ₂ < hellingerDist μ₁ μ₂ ^ 2 := by
  intro μ₁ μ₂
  have htv : (1 / 2 : ℝ) * tvDist μ₁ μ₂ = 1 := by
    rw [tvDist_fintype_eq, Fintype.sum_bool]
    simp only [μ₁, μ₂, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _)]
    norm_num
  have hh : hellingerDist μ₁ μ₂ ^ 2 = 2 := by
    rw [sq_hellingerDist, hellingerSq_fintype_eq, Fintype.sum_bool]
    simp only [μ₁, μ₂, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _)]
    norm_num
  exact ⟨inferInstance, inferInstance, by rw [htv, hh]; norm_num⟩

/-- Counterexample to `d_TV < 1 → d_H < 1` (`L660`) under the paper's `[0, √2]`-normalized
Hellinger and `[0, 1]`-normalized total variation: `dirac true` vs
`(15 / 16) dirac false + (1 / 16) dirac true` satisfies `(1 / 2) * tvDist μ₁ μ₂ = 15 / 16 < 1`,
yet `hellingerDist μ₁ μ₂ = √(3 / 2) > 1`. -/
theorem erratum_le_cam_lt_one_impl_fails :
    ∃ μ₁ μ₂ : Measure Bool,
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
        (1 / 2 : ℝ) * tvDist μ₁ μ₂ < 1 ∧ 1 < hellingerDist μ₁ μ₂ := by
  let μ₁ := fintypeProb (bool_ber_weights 1)
  let μ₂ := fintypeProb (bool_ber_weights (1 / 16))
  have hw1 : ∀ b, 0 ≤ bool_ber_weights 1 b := fun b ↦ by cases b <;> norm_num [bool_ber_weights]
  have hw2 : ∀ b, 0 ≤ bool_ber_weights (1 / 16) b :=
    fun b ↦ (bool_ber_weights_pos (by norm_num) (by norm_num) b).le
  have hμ1 := isProbabilityMeasure_fintypeProb hw1 (bool_ber_weights_sum _)
  have hμ2 := isProbabilityMeasure_fintypeProb hw2 (bool_ber_weights_sum _)
  have htv : (1 / 2 : ℝ) * tvDist μ₁ μ₂ = 15 / 16 := by
    rw [tvDist_fintype_eq, Fintype.sum_bool, fintypeProb_real_singleton hw1,
      fintypeProb_real_singleton hw2, fintypeProb_real_singleton hw1,
      fintypeProb_real_singleton hw2]
    norm_num [bool_ber_weights]
  have hsq : hellingerDist μ₁ μ₂ ^ 2 = 3 / 2 := by
    rw [sq_hellingerDist, hellingerSq_fintype_eq, Fintype.sum_bool,
      fintypeProb_real_singleton hw1, fintypeProb_real_singleton hw2,
      fintypeProb_real_singleton hw1, fintypeProb_real_singleton hw2]
    simp only [bool_ber_weights]
    have hs16 : √(1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [hs16, div_pow]
  refine ⟨μ₁, μ₂, hμ1, hμ2, by rw [htv]; norm_num, ?_⟩
  rw [hellingerDist_def, Real.lt_sqrt (by norm_num), ← sq_hellingerDist, hsq]
  norm_num

/-- Counterexample to the sign error `+ log (Z_{Φ₂,μ} / Z_{Φ₁,μ})` in Proposition 4.1 (`L678`,
`L685`, `L688`): on `Unit` with `dirac ()`, `Φ₁ ≡ 1`, `Φ₂ ≡ 0`, all hypotheses hold (`Φ₁ - Φ₂` is
constant and `d_H = 0`), yet the paper's lower bound (`L685`) evaluates to `1 > 0` (invalidating
the lower inequality), and the RHS of `L678` is strictly positive (invalidating the `L688` equality
characterization for both `L678` and `L685`). -/
theorem erratum_prop4_1_log_ratio_sign :
    let μ : Measure Unit := Measure.dirac ()
    let Φ₁ : Unit → ℝ := fun _ ↦ 1
    let Φ₂ : Unit → ℝ := fun _ ↦ 0
    let wrongTerm := lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ +
      Real.log (gibbsPartition μ Φ₂ / gibbsPartition μ Φ₁)) 2 μ
    IsProbabilityMeasure μ ∧
      IsProbabilityMeasure (gibbsPosterior μ Φ₁) ∧
      IsProbabilityMeasure (gibbsPosterior μ Φ₂) ∧
      (∀ θ, 0 ≤ Φ₁ θ) ∧ (∀ θ, 0 ≤ Φ₂ θ) ∧
      hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) = 0 ∧
      (1 / 2 : ℝ) * ((Real.exp (-(1 / 2 : ℝ) * lpNorm Φ₁ ∞ μ) / √(gibbsPartition μ Φ₁)) ⊓
          (Real.exp (-(1 / 2 : ℝ) * lpNorm Φ₂ ∞ μ) / √(gibbsPartition μ Φ₂))) * wrongTerm = 1 ∧
      hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) <
        (1 / 2 : ℝ) * ((Real.exp (-(1 / 2 : ℝ) * lpNorm Φ₁ ∞ μ) / √(gibbsPartition μ Φ₁)) ⊓
          (Real.exp (-(1 / 2 : ℝ) * lpNorm Φ₂ ∞ μ) / √(gibbsPartition μ Φ₂))) * wrongTerm ∧
      hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) <
        (1 / 2 : ℝ) * (√(gibbsPartition μ Φ₁) ⊓ √(gibbsPartition μ Φ₂))⁻¹ * wrongTerm := by
  intro μ Φ₁ Φ₂ wrongTerm
  have hZ1 : gibbsPartition μ Φ₁ = Real.exp (-1) := by
    rw [gibbsPartition_eq_integral, integral_dirac]
  have hZ2 : gibbsPartition μ Φ₂ = 1 := by
    rw [gibbsPartition_eq_integral, integral_dirac]; simp [Φ₂]
  have hh : hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) = 0 := by
    rw [gibbsPosterior_const_eq_self, gibbsPosterior_const_eq_self, hellingerDist_self]
  have hwrong : wrongTerm = 2 := by
    have hm : MemLp (fun θ ↦ Φ₁ θ - Φ₂ θ +
        Real.log (gibbsPartition μ Φ₂ / gibbsPartition μ Φ₁)) 2 μ :=
      (memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable 2
        (ae_of_all _ fun _ ↦ by
          dsimp only [Φ₁, Φ₂]
          rw [hZ1, hZ2, sub_zero, div_eq_mul_inv, one_mul, Real.log_inv, Real.log_exp]
          norm_num)).mono_exponent le_top
    change lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ +
      Real.log (gibbsPartition μ Φ₂ / gibbsPartition μ Φ₁)) 2 μ = 2
    rw [lpNorm_two_eq_sqrt_integral_sq hm, integral_dirac]
    dsimp only [Φ₁, Φ₂]
    rw [hZ1, hZ2, sub_zero, div_eq_mul_inv, one_mul, Real.log_inv, Real.log_exp, neg_neg,
      show (1 : ℝ) + 1 = 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : lpNorm Φ₁ ∞ μ = 1 := by
    rw [show Φ₁ = fun _ ↦ (1 : ℝ) from rfl, lpNorm_const ENNReal.top_ne_zero (NeZero.ne μ)]
    norm_num
  have h2 : lpNorm Φ₂ ∞ μ = 0 := lpNorm_fun_zero ∞ μ
  have hfac : Real.exp (-(1 / 2 : ℝ) * 1) / √(Real.exp (-1)) = 1 := by
    have hs : √(Real.exp (-1)) = Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_nonneg _) (Real.exp_nonneg _), sq, ← Real.exp_add]
      congr 1; ring
    rw [mul_one, hs, div_self (Real.exp_ne_zero _)]
  have hp1 : IsProbabilityMeasure (gibbsPosterior μ Φ₁) := by
    rw [gibbsPosterior_const_eq_self]; infer_instance
  have hp2 : IsProbabilityMeasure (gibbsPosterior μ Φ₂) := by
    rw [gibbsPosterior_const_eq_self]; infer_instance
  refine ⟨inferInstance, hp1, hp2, fun _ ↦ zero_le_one, fun _ ↦ le_rfl, hh, ?_, ?_, ?_⟩
  · rw [hwrong, hZ1, hZ2, h1, h2, mul_zero, Real.exp_zero, Real.sqrt_one, div_one, hfac, min_self]
    norm_num
  · rw [hh, hwrong, hZ1, hZ2, h1, h2, mul_zero, Real.exp_zero, Real.sqrt_one, div_one, hfac,
      min_self]
    norm_num
  · rw [hh, hwrong]
    positivity [Real.sqrt_pos.mpr (gibbsPartition_pos_of_isProbabilityMeasure hp1),
      Real.sqrt_pos.mpr (gibbsPartition_pos_of_isProbabilityMeasure hp2)]

/-- Counterexample to the equality iff characterization in Proposition 4.2 (`L698`): on `Bool`
with uniform prior, `Φ₁ = (0, 1)` and `Φ₂ = (1, 0)` satisfy `Z_{Φ₁, μ} = Z_{Φ₂, μ}` and achieve
equality in `L696`, yet `¬ (Φ₁ =ᵐ[μ] Φ₂)`. -/
theorem erratum_prop4_2_equality_iff_fails :
    ∃ (μ : Measure Bool) (Φ₁ Φ₂ : Bool → ℝ),
      IsProbabilityMeasure μ ∧ MemLp Φ₁ 2 μ ∧ MemLp Φ₂ 2 μ ∧
        IsProbabilityMeasure (gibbsPosterior μ Φ₁) ∧
        IsProbabilityMeasure (gibbsPosterior μ Φ₂) ∧
        hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) =
          (√(gibbsPartition μ Φ₁) ⊔ √(gibbsPartition μ Φ₂))⁻¹ *
            (lpNorm (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ +
              |√(gibbsPartition μ Φ₂) - √(gibbsPartition μ Φ₁)|) ∧
        ¬ (Φ₁ =ᵐ[μ] Φ₂) := by
  let μ := fintypeProb (bool_ber_weights (1 / 2))
  let Φ₁ : Bool → ℝ := fun b ↦ if b then 0 else 1
  let Φ₂ : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hw_pos : ∀ b, 0 < bool_ber_weights (1 / 2) b :=
    bool_ber_weights_pos (by norm_num) (by norm_num)
  have hw_nn : ∀ b, 0 ≤ bool_ber_weights (1 / 2) b := fun b ↦ (hw_pos b).le
  have hμ := isProbabilityMeasure_fintypeProb hw_nn (bool_ber_weights_sum _)
  have hs : ∀ b, μ {b} ≠ 0 := fun b ↦ by
    rw [fintypeProb_singleton]; exact ENNReal.ofReal_ne_zero_iff.mpr (hw_pos b)
  have hZ1 : gibbsPartition μ Φ₁ = (1 + Real.exp (-1)) / 2 := by
    rw [gibbsPartition_fintypeProb hw_nn, Fintype.sum_bool]
    simp [bool_ber_weights, Φ₁]; ring
  have hZ2 : gibbsPartition μ Φ₂ = (1 + Real.exp (-1)) / 2 := by
    rw [gibbsPartition_fintypeProb hw_nn, Fintype.sum_bool]
    simp [bool_ber_weights, Φ₂]; ring
  have hZ2_pos : 0 < gibbsPartition μ Φ₂ := by rw [hZ2]; positivity
  have hp1 := isProbabilityMeasure_gibbsPosterior_fintype hμ Φ₁
  have hp2 := isProbabilityMeasure_gibbsPosterior_fintype hμ Φ₂
  have hZ_eq : gibbsPartition μ Φ₁ = gibbsPartition μ Φ₂ := hZ1.trans hZ2.symm
  have heq : hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) =
      (√(gibbsPartition μ Φ₁) ⊔ √(gibbsPartition μ Φ₂))⁻¹ *
        (lpNorm (fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) 2 μ +
          |√(gibbsPartition μ Φ₂) - √(gibbsPartition μ Φ₁)|) := by
    rw [hellingerDist_gibbsPosterior_eq_lpNorm hp1 hp2, hZ_eq, sub_self, abs_zero, add_zero,
      max_self]
    have hsqrt : ∀ θ, √(gibbsDensity μ Φ₁ θ) - √(gibbsDensity μ Φ₂ θ) =
        (√(gibbsPartition μ Φ₂))⁻¹ * (Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2)) := fun θ ↦ by
      rw [gibbsDensity_apply, gibbsDensity_apply, hZ_eq, Real.sqrt_mul (inv_nonneg.mpr hZ2_pos.le),
        Real.sqrt_mul (inv_nonneg.mpr hZ2_pos.le), Real.sqrt_inv,
        ← Real.sqrt_sq (Real.exp_nonneg (-Φ₁ θ / 2)), ← Real.sqrt_sq (Real.exp_nonneg (-Φ₂ θ / 2)),
        show Real.exp (-Φ₁ θ / 2) ^ 2 = Real.exp (-Φ₁ θ) by rw [sq, ← Real.exp_add]; congr 1; ring,
        show Real.exp (-Φ₂ θ / 2) ^ 2 = Real.exp (-Φ₂ θ) by rw [sq, ← Real.exp_add]; congr 1; ring]
      ring
    rw [show (fun θ ↦ √(gibbsDensity μ Φ₁ θ) - √(gibbsDensity μ Φ₂ θ)) =
      (√(gibbsPartition μ Φ₂))⁻¹ •
        fun θ ↦ Real.exp (-Φ₁ θ / 2) - Real.exp (-Φ₂ θ / 2) from funext hsqrt,
      lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  refine ⟨μ, Φ₁, Φ₂, hμ,
    (memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun b ↦ by cases b <;> norm_num [Φ₁])).mono_exponent le_top,
    (memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun b ↦ by cases b <;> norm_num [Φ₂])).mono_exponent le_top,
    hp1, hp2, heq, fun hae ↦ ?_⟩
  have htrue := (ae_iff_forall_of_singleton_ne_zero hs).mp hae true
  norm_num [Φ₁, Φ₂] at htrue

/-- Counterexample to the `μ₁ = μ₂` equality claims in Proposition 4.3 (`L730` applied to `L726`,
and `L737`): for `Φ ≡ 0`, `μ₁ = Ber(1/4)`, and `μ₂ = Ber(3/4)` on `Bool`, equality holds in both
`L726` and `L735` while `μ₁ ≠ μ₂`. -/
theorem erratum_prop4_3_equality_iff_fails :
    ∃ (μ₁ μ₂ : Measure Bool) (Φ : Bool → ℝ),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
        IsProbabilityMeasure (gibbsPosterior μ₁ Φ) ∧
        IsProbabilityMeasure (gibbsPosterior μ₂ Φ) ∧
        (∀ᵐ θ ∂μ₁, 0 ≤ Φ θ) ∧ (∀ᵐ θ ∂μ₂, 0 ≤ Φ θ) ∧
        essInf Φ μ₁ = 0 ∧ essInf Φ μ₂ = 0 ∧
        MemLp Φ ∞ μ₁ ∧ MemLp Φ ∞ μ₂ ∧
        hellingerDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) =
          (hellingerDist μ₁ μ₂ + |√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)|) /
            (√(gibbsPartition μ₁ Φ) ⊔ √(gibbsPartition μ₂ Φ)) ∧
        hellingerDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) =
          (Real.exp (-(1 / 2 : ℝ) * lpNorm Φ ∞ μ₁) ⊓
              Real.exp (-(1 / 2 : ℝ) * lpNorm Φ ∞ μ₂)) / √(gibbsPartition μ₁ Φ) *
            |hellingerDist μ₁ μ₂ -
              |√(gibbsPartition μ₂ Φ) - √(gibbsPartition μ₁ Φ)| / √(gibbsPartition μ₂ Φ)| ∧
        μ₁ ≠ μ₂ := by
  let μ₁ := fintypeProb (bool_ber_weights (1 / 4))
  let μ₂ := fintypeProb (bool_ber_weights (3 / 4))
  let Φ : Bool → ℝ := fun _ ↦ 0
  have hw1 : ∀ b, 0 < bool_ber_weights (1 / 4) b := bool_ber_weights_pos (by norm_num) (by norm_num)
  have hw2 : ∀ b, 0 < bool_ber_weights (3 / 4) b := bool_ber_weights_pos (by norm_num) (by norm_num)
  have hμ1 := isProbabilityMeasure_fintypeProb (fun b ↦ (hw1 b).le) (bool_ber_weights_sum _)
  have hμ2 := isProbabilityMeasure_fintypeProb (fun b ↦ (hw2 b).le) (bool_ber_weights_sum _)
  have hs1 : ∀ b, μ₁ {b} ≠ 0 := fun b ↦ by
    rw [fintypeProb_singleton]; exact ENNReal.ofReal_ne_zero_iff.mpr (hw1 b)
  have hs2 : ∀ b, μ₂ {b} ≠ 0 := fun b ↦ by
    rw [fintypeProb_singleton]; exact ENNReal.ofReal_ne_zero_iff.mpr (hw2 b)
  have hZ1 : gibbsPartition μ₁ Φ = 1 := by
    rw [gibbsPartition_fintypeProb (fun b ↦ (hw1 b).le), Fintype.sum_bool]
    simp [bool_ber_weights, Φ]
  have hZ2 : gibbsPartition μ₂ Φ = 1 := by
    rw [gibbsPartition_fintypeProb (fun b ↦ (hw2 b).le), Fintype.sum_bool]
    simp [bool_ber_weights, Φ]
  refine ⟨μ₁, μ₂, Φ, hμ1, hμ2, isProbabilityMeasure_gibbsPosterior_fintype hμ1 Φ,
    isProbabilityMeasure_gibbsPosterior_fintype hμ2 Φ,
    ae_of_all _ (fun _ ↦ le_rfl), ae_of_all _ (fun _ ↦ le_rfl),
    essInf_eq_zero_of_nonneg_of_eq_zero hs1 (fun _ ↦ le_rfl) (x₀ := true) rfl,
    essInf_eq_zero_of_nonneg_of_eq_zero hs2 (fun _ ↦ le_rfl) (x₀ := true) rfl,
    memLp_const 0, memLp_const 0, ?_, ?_, ?_⟩
  · rw [gibbsPosterior_const_eq_self, gibbsPosterior_const_eq_self, hZ1, hZ2, Real.sqrt_one,
      sub_self, abs_zero, add_zero, max_self, div_one]
  · rw [gibbsPosterior_const_eq_self, gibbsPosterior_const_eq_self, hZ1, hZ2,
      show lpNorm Φ ∞ μ₁ = 0 from lpNorm_fun_zero ∞ μ₁,
      show lpNorm Φ ∞ μ₂ = 0 from lpNorm_fun_zero ∞ μ₂, mul_zero, Real.exp_zero,
      min_self, Real.sqrt_one, div_one, one_mul, sub_self, abs_zero, zero_div, sub_zero,
      abs_of_nonneg (hellingerDist_nonneg μ₁ μ₂)]
  · intro h
    have ht := congrArg (fun m : Measure Bool ↦ m.real {true}) h
    rw [fintypeProb_real_singleton (fun b ↦ (hw1 b).le),
      fintypeProb_real_singleton (fun b ↦ (hw2 b).le)] at ht
    norm_num [bool_ber_weights] at ht

/-- Counterexample to the Hellinger misfit level-set upper bound (`L756–758`) when nonnegativity on
`Φᵢ` is omitted: on `Bool` with uniform prior and misfits `(-11, -10)` and `(-10, -11)`,
`lpNorm (Φ₁ - Φ₂) 2 μ / √(gibbsPartition μ Φ₁) < 2 * hellingerDist (μ_{Φ₁}) (μ_{Φ₂})`. -/
theorem erratum_hellinger_misfit_level_set_missing_nonneg :
    ∃ (μ : Measure Bool) (Φ₁ Φ₂ : Bool → ℝ),
      IsProbabilityMeasure μ ∧ MemLp Φ₁ ∞ μ ∧ MemLp Φ₂ ∞ μ ∧
        IsProbabilityMeasure (gibbsPosterior μ Φ₁) ∧
        IsProbabilityMeasure (gibbsPosterior μ Φ₂) ∧
        gibbsPartition μ Φ₁ = gibbsPartition μ Φ₂ ∧
        lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 2 μ / √(gibbsPartition μ Φ₁) <
          2 * hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) := by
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
  have hZbig : (500 : ℝ) < gibbsPartition μ Φ₁ := by
    rw [hZ₁]; linarith [exp_ten_gt_thousand, Real.exp_pos 11]
  have h11 : Real.exp 11 = Real.exp 1 * Real.exp 10 := by
    rw [← Real.exp_add]; congr 1; norm_num
  have he10 : 0 < Real.exp 10 := Real.exp_pos 10
  have hden : 0 < Real.exp 1 + 1 := add_pos (Real.exp_pos 1) zero_lt_one
  have ha_eq : (Real.exp 11 + Real.exp 10) / 2 = (Real.exp 1 + 1) * Real.exp 10 / 2 := by
    rw [h11]; ring
  have hp1t : (gibbsPosterior μ Φ₁).real {true} = Real.exp 1 / (Real.exp 1 + 1) := by
    rw [gibbsPosterior_fintypeProb_real_singleton hw_nn, gibbsDensity_apply, hZ₁, ha_eq]
    simp only [Φ₁, ↓reduceIte, neg_neg, bool_ber_weights]
    rw [h11]; field_simp [he10.ne', hden.ne']
  have hp1f : (gibbsPosterior μ Φ₁).real {false} = 1 / (Real.exp 1 + 1) := by
    rw [gibbsPosterior_fintypeProb_real_singleton hw_nn, gibbsDensity_apply, hZ₁, ha_eq]
    simp only [Φ₁, Bool.false_eq_true, ↓reduceIte, neg_neg, bool_ber_weights]
    field_simp [he10.ne', hden.ne']; ring
  have hp2t : (gibbsPosterior μ Φ₂).real {true} = 1 / (Real.exp 1 + 1) := by
    rw [gibbsPosterior_fintypeProb_real_singleton hw_nn, gibbsDensity_apply, hZ₂, ha_eq]
    simp only [Φ₂, ↓reduceIte, neg_neg, bool_ber_weights]
    field_simp [he10.ne', hden.ne']
  have hp2f : (gibbsPosterior μ Φ₂).real {false} = Real.exp 1 / (Real.exp 1 + 1) := by
    rw [gibbsPosterior_fintypeProb_real_singleton hw_nn, gibbsDensity_apply, hZ₂, ha_eq]
    simp only [Φ₂, Bool.false_eq_true, ↓reduceIte, neg_neg, bool_ber_weights]
    rw [h11]; field_simp [he10.ne', hden.ne']; ring
  have hm_top : MemLp (fun θ ↦ Φ₁ θ - Φ₂ θ) ∞ μ :=
    memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun b ↦ by cases b <;> norm_num [Φ₁, Φ₂])
  have hL2 : lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 2 μ = 1 := by
    rw [lpNorm_two_eq_sqrt_integral_sq (hm_top.mono_exponent le_top),
      integral_fintype Integrable.of_finite, Fintype.sum_bool,
      fintypeProb_real_singleton hw_nn, fintypeProb_real_singleton hw_nn]
    norm_num [bool_ber_weights, Φ₁, Φ₂]
  have hp1 := isProbabilityMeasure_gibbsPosterior_fintype hμ Φ₁
  have hp2 := isProbabilityMeasure_gibbsPosterior_fintype hμ Φ₂
  have hsq : hellingerSq (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) > 1 / 8 := by
    rw [hellingerSq_fintype_eq, Fintype.sum_bool, hp1t, hp1f, hp2t, hp2f]
    have hdiff : √(Real.exp 1 / (Real.exp 1 + 1)) - √(1 / (Real.exp 1 + 1)) =
        (√(Real.exp 1) - 1) / √(Real.exp 1 + 1) := by
      rw [Real.sqrt_div (Real.exp_pos _).le, Real.sqrt_div zero_le_one, Real.sqrt_one, sub_div]
    have hsq_eq : (√(Real.exp 1 / (Real.exp 1 + 1)) - √(1 / (Real.exp 1 + 1))) ^ 2 +
        (√(1 / (Real.exp 1 + 1)) - √(Real.exp 1 / (Real.exp 1 + 1))) ^ 2 =
        2 * (√(Real.exp 1) - 1) ^ 2 / (Real.exp 1 + 1) := by
      rw [show √(1 / (Real.exp 1 + 1)) - √(Real.exp 1 / (Real.exp 1 + 1)) =
        -(√(Real.exp 1 / (Real.exp 1 + 1)) - √(1 / (Real.exp 1 + 1))) by ring, neg_sq, hdiff,
        div_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hsq_eq]
    have he25 : (2.5 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hsqe : √(Real.exp 1) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hmul : (√(Real.exp 1) - 1) * (√(Real.exp 1) + 1) = Real.exp 1 - 1 := by
      rw [show (√(Real.exp 1) - 1) * (√(Real.exp 1) + 1) = (√(Real.exp 1)) ^ 2 - 1 by ring,
        Real.sq_sqrt (Real.exp_pos _).le]
    have hsqrt_gt : 1 / 2 < √(Real.exp 1) - 1 := by
      have hpos_s : 0 ≤ √(Real.exp 1) - 1 := sub_nonneg.mpr (Real.one_le_sqrt.mpr (by linarith))
      nlinarith
    have hnum : (1 / 2 : ℝ) < 2 * (√(Real.exp 1) - 1) ^ 2 := by nlinarith
    calc (1 / 8 : ℝ) = (1 / 2) / 4 := by norm_num
      _ < (1 / 2) / (Real.exp 1 + 1) :=
          div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
      _ < 2 * (√(Real.exp 1) - 1) ^ 2 / (Real.exp 1 + 1) :=
          div_lt_div_of_pos_right hnum (by positivity)
  have hdist_gt : (1 / 3 : ℝ) < hellingerDist (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) := by
    rw [hellingerDist_def, Real.lt_sqrt (by norm_num)]; linarith
  have hsqrtZ_gt : (10 : ℝ) < √(gibbsPartition μ Φ₁) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hleft : lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 2 μ / √(gibbsPartition μ Φ₁) < 1 / 10 := by
    rw [hL2, div_lt_iff₀ (by linarith)]; linarith
  refine ⟨μ, Φ₁, Φ₂, hμ,
    memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable 11
      (ae_of_all _ fun b ↦ by cases b <;> norm_num [Φ₁]),
    memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable 11
      (ae_of_all _ fun b ↦ by cases b <;> norm_num [Φ₂]),
    hp1, hp2, hZ₁.trans hZ₂.symm, by linarith⟩

/-- Counterexample to the Hellinger prior level-set upper bound (`L761–763`) when nonnegativity on
`Φ` is omitted: with `Φ ≡ -10`, `Z_{Φ,μ₁} = Z_{Φ,μ₂} = e^{10} > 1`, so
`hellingerDist μ₁ μ₂ / √(gibbsPartition μ₁ Φ) < hellingerDist ((μ₁)_Φ) ((μ₂)_Φ)`. -/
theorem erratum_hellinger_prior_level_set_missing_nonneg :
    ∃ (μ₁ μ₂ : Measure Bool) (Φ : Bool → ℝ),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
        MemLp Φ ∞ μ₁ ∧ MemLp Φ ∞ μ₂ ∧
        IsProbabilityMeasure (gibbsPosterior μ₁ Φ) ∧
        IsProbabilityMeasure (gibbsPosterior μ₂ Φ) ∧
        gibbsPartition μ₁ Φ = gibbsPartition μ₂ Φ ∧
        hellingerDist μ₁ μ₂ / √(gibbsPartition μ₁ Φ) <
          hellingerDist (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) := by
  let μ₁ := fintypeProb (bool_ber_weights (1 / 4))
  let μ₂ := fintypeProb (bool_ber_weights (3 / 4))
  let Φ : Bool → ℝ := fun _ ↦ -10
  have hw1 : ∀ b, 0 < bool_ber_weights (1 / 4) b := bool_ber_weights_pos (by norm_num) (by norm_num)
  have hw2 : ∀ b, 0 < bool_ber_weights (3 / 4) b := bool_ber_weights_pos (by norm_num) (by norm_num)
  have hμ1 := isProbabilityMeasure_fintypeProb (fun b ↦ (hw1 b).le) (bool_ber_weights_sum _)
  have hμ2 := isProbabilityMeasure_fintypeProb (fun b ↦ (hw2 b).le) (bool_ber_weights_sum _)
  have hZ1 : gibbsPartition μ₁ Φ = Real.exp 10 := by
    rw [gibbsPartition_fintypeProb (fun b ↦ (hw1 b).le), Fintype.sum_bool]
    simp [bool_ber_weights, Φ]; ring
  have hZ2 : gibbsPartition μ₂ Φ = Real.exp 10 := by
    rw [gibbsPartition_fintypeProb (fun b ↦ (hw2 b).le), Fintype.sum_bool]
    simp [bool_ber_weights, Φ]; ring
  have hne : μ₁ ≠ μ₂ := fun h ↦ by
    have ht := congrArg (fun m : Measure Bool ↦ m.real {true}) h
    rw [fintypeProb_real_singleton (fun b ↦ (hw1 b).le),
      fintypeProb_real_singleton (fun b ↦ (hw2 b).le)] at ht
    norm_num [bool_ber_weights] at ht
  have hd_pos : 0 < hellingerDist μ₁ μ₂ :=
    lt_of_le_of_ne (hellingerDist_nonneg _ _) (fun h ↦ hne (hellingerDist_eq_zero_iff.mp h.symm))
  have hs_gt : 1 < √(gibbsPartition μ₁ Φ) := by
    rw [hZ1, Real.lt_sqrt (by norm_num)]; linarith [exp_ten_gt_thousand]
  refine ⟨μ₁, μ₂, Φ, hμ1, hμ2, memLp_const (-10), memLp_const (-10),
    isProbabilityMeasure_gibbsPosterior_fintype hμ1 Φ,
    isProbabilityMeasure_gibbsPosterior_fintype hμ2 Φ, hZ1.trans hZ2.symm, ?_⟩
  rw [gibbsPosterior_const_eq_self, gibbsPosterior_const_eq_self]
  exact div_lt_self hd_pos hs_gt

end Section4Errata

end Papers.arxiv_2505_23541
