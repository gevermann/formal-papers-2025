module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Kivva, Sina Akbari, Saber
   Salehkaleybar, Negar Kiyavash, "Causal Effect Identification in Heterogeneous Environments
   from Higher-Order Moments", arXiv:2506.11756 (v1), https://arxiv.org/abs/2506.11756. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Cumulant
public import Papers.arxiv_2506_11756.Defs
public import TauCeti.Probability.Moments.Determinacy

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Moment Determinacy, Cumulant Identities, and Cross-Moment Ratio Extraction

This module establishes the shared analytic, independence, cumulant, and cross-moment toolkit
supporting Theorems 3.1–3.5 and Algorithms 1–4 of Kivva, Akbari, Salehkaleybar, and Kiyavash,
*Causal Effect Identification in Heterogeneous Environments from Higher-Order Moments*
(`arXiv:2506.11756v1`).

## Main declarations

- `Papers.arxiv_2506_11756.zero_mem_interior_integrableExpSet_of_analyticMomentSeries`:
  Assumption 4 (`HasAnalyticMomentSeries`) implies finite exponential moments around `0`.
- `Papers.arxiv_2506_11756.identDistrib_of_forall_moment_eq` and
  `Papers.arxiv_2506_11756.exists_two_le_moment_ne_of_not_identDistrib`: moment determinacy on
  probability spaces under Assumption 4.
- `Papers.arxiv_2506_11756.cumulant_eq_gaussianDefect` and
  `Papers.arxiv_2506_11756.hasNonGaussianMoment_iff_exists_cumulant_ne_zero`: equivalence between
  Gaussian moment-recursion violation at minimal order and nonzero cumulants of order `≥ 3`.
- `Papers.arxiv_2506_11756.crossMoment_two_sub_eq_cumulant` and
  `Papers.arxiv_2506_11756.crossMoment_two_add_noise_sub_eq_cumulant`: unifying MGF-derivative
  formulas for higher-order cross-moments with vanishing lower cumulants (used in Cases 3 and 4).
- `Papers.arxiv_2506_11756.crossRatio` and `Papers.arxiv_2506_11756.crossRatio_eq_div`:
  purely observational functional implementing `GetRatio` (`kivva2024cross` Theorem 1) and direct
  proof under standard Lean axioms.

## Source correspondence

- `uai2025.tex`: Section 2 (`ass:finite moments`,
  `ass:distribution via moments`), Section 3.2 (`GetRatio`), and Appendix A.
- `PaperLib/Probability/Moments/Cumulant.lean` and
  `TauCeti/Probability/Moments/Determinacy.lean`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal Topology

namespace Papers.arxiv_2506_11756

universe u v

/-! ### Assumption 4 (`HasAnalyticMomentSeries`) and moment determinacy -/

section MomentDeterminacy

/-- Assumption 4 (`HasAnalyticMomentSeries`) yields exponential moment integrability
`Integrable (fun ω ↦ Real.exp (a * |X ω|)) P` for some `a > 0`. -/
theorem exists_integrable_exp_abs_of_analyticMomentSeries {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} (hXm : Measurable X)
    (hfin : HasFiniteMoments X P) (hana : HasAnalyticMomentSeries X P) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun ω ↦ Real.exp (a * |X ω|)) P := by
  rw [hasFiniteMoments_iff] at hfin
  rw [hasAnalyticMomentSeries_iff] at hana
  obtain ⟨s, hs, hsum⟩ := hana
  set r : ℝ := s / 2
  have hr_pos : 0 < r := half_pos hs
  have hr_lt : r < s := half_lt_self hs
  have hsumm := hsum r hr_pos hr_lt
  set f : ℕ → ℝ := fun k ↦ (∫ ω, X ω ^ k ∂P) * r ^ k / (k.factorial : ℝ)
  have htend : Tendsto f atTop (𝓝 0) := hsumm.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  set C₀ : ℝ := max 1 (∑ j ∈ Finset.range N, |f j|)
  have hbound : ∀ k : ℕ, f k ≤ C₀ := fun k ↦ by
    refine (le_abs_self (f k)).trans ?_
    rcases lt_or_ge k N with hk | hk
    · exact (Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j))
        (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
    · have hlt : |f k| < 1 := by
        have hd := hN k hk
        rwa [Real.dist_eq, sub_zero] at hd
      exact hlt.le.trans (le_max_left _ _)
  set a : ℝ := r / 2
  have ha_pos : 0 < a := half_pos hr_pos
  refine ⟨a, ha_pos, ?_⟩
  have hexp_meas : Measurable (fun ω ↦ Real.exp (a * |X ω|)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).measurable.comp hXm
  have hle_cosh : ∀ ω : Ω,
      Real.exp (a * |X ω|) ≤ 2 * Real.cosh (a * X ω) := fun ω ↦ by
    rw [Real.cosh_eq]
    have h2 : 2 * ((Real.exp (a * X ω) + Real.exp (-(a * X ω))) / 2) =
        Real.exp (a * X ω) + Real.exp (-(a * X ω)) := by ring
    rw [h2]
    rcases le_or_gt 0 (X ω) with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_neg hx, mul_neg]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hterm_nn : ∀ ω : Ω, ∀ m : ℕ,
      0 ≤ (a * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ) := fun ω m ↦ by
    rw [pow_mul]
    positivity
  have hint_term : ∀ m : ℕ,
      Integrable (fun ω ↦ (a * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ)) P := fun m ↦ by
    have hpow : (fun ω ↦ (a * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ)) =
        fun ω ↦ (a ^ (2 * m) / ((2 * m).factorial : ℝ)) * X ω ^ (2 * m) := by
      ext ω; rw [mul_pow]; ring
    rw [hpow]
    exact (hfin (2 * m)).const_mul _
  have hlint_term : ∀ m : ℕ,
      ∫⁻ ω, ENNReal.ofReal ((a * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ)) ∂P ≤
        ENNReal.ofReal (C₀ * (1 / 4 : ℝ) ^ m) := fun m ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_term m)
      (ae_of_all P fun ω ↦ hterm_nn ω m)]
    apply ENNReal.ofReal_le_ofReal
    have hpow : (fun ω ↦ (a * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ)) =
        fun ω ↦ (a ^ (2 * m) / ((2 * m).factorial : ℝ)) * X ω ^ (2 * m) := by
      ext ω; rw [mul_pow]; ring
    rw [hpow, integral_const_mul]
    have hratio : a ^ (2 * m) / ((2 * m).factorial : ℝ) * (∫ ω, X ω ^ (2 * m) ∂P) =
        ((∫ ω, X ω ^ (2 * m) ∂P) * r ^ (2 * m) / ((2 * m).factorial : ℝ)) *
          (1 / 4 : ℝ) ^ m := by
      have ha_r : a = r / 2 := rfl
      rw [ha_r, div_pow, pow_mul, pow_mul]
      have hr0 : r ≠ 0 := hr_pos.ne'
      field_simp [hr0]
      norm_num
      rw [mul_right_comm (4 ^ m : ℝ), ← mul_pow, show (4 : ℝ) * (1 / 4) = 1 by norm_num,
        one_pow, one_mul]
    rw [hratio]
    exact mul_le_mul_of_nonneg_right (hbound (2 * m)) (by positivity)
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (a * |X ω|)) ∂P ≤
      2 * ∑' m : ℕ, ENNReal.ofReal (C₀ * (1 / 4 : ℝ) ^ m) := by
    have hpt : ∀ ω : Ω, ENNReal.ofReal (Real.exp (a * |X ω|)) ≤
        2 * ∑' m : ℕ, ENNReal.ofReal ((a * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
      intro ω
      calc ENNReal.ofReal (Real.exp (a * |X ω|))
          ≤ ENNReal.ofReal (2 * Real.cosh (a * X ω)) := ENNReal.ofReal_le_ofReal (hle_cosh ω)
        _ = ENNReal.ofReal 2 * ENNReal.ofReal (Real.cosh (a * X ω)) := by
            rw [ENNReal.ofReal_mul (by norm_num)]
        _ = 2 * ENNReal.ofReal (∑' m : ℕ, (a * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
            norm_num [Real.cosh_eq_tsum]
        _ = 2 * ∑' m : ℕ, ENNReal.ofReal ((a * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (hterm_nn ω) (a * X ω).hasSum_cosh.summable]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    have hm_aem : ∀ m : ℕ,
        AEMeasurable (fun ω ↦ ENNReal.ofReal ((a * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ)))
          P := fun m ↦
      ((measurable_const.mul hXm).pow_const _ |>.div_const _).ennreal_ofReal.aemeasurable
    rw [lintegral_tsum hm_aem]
    gcongr with m
    exact hlint_term m
  have hgeom_summ : Summable (fun m : ℕ ↦ C₀ * (1 / 4 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C₀
  have hsum_top : ∑' m : ℕ, ENNReal.ofReal (C₀ * (1 / 4 : ℝ) ^ m) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hgeom_summ]
    exact ENNReal.ofReal_lt_top
  have hfin_int : HasFiniteIntegral (fun ω ↦ Real.exp (a * |X ω|)) P := by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all P fun ω ↦ (Real.exp_pos _).le)]
    exact lt_of_le_of_lt hlint_le (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hsum_top)
  exact ⟨hexp_meas.aestronglyMeasurable, hfin_int⟩

/-- Assumption 4 (`HasAnalyticMomentSeries`) places `0` in the interior of
`integrableExpSet X P`. -/
theorem zero_mem_interior_integrableExpSet_of_analyticMomentSeries {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} (hXm : Measurable X)
    (hfin : HasFiniteMoments X P) (hana : HasAnalyticMomentSeries X P) :
    (0 : ℝ) ∈ interior (integrableExpSet X P) := by
  obtain ⟨a, ha, hint⟩ := exists_integrable_exp_abs_of_analyticMomentSeries hXm hfin hana
  refine mem_interior.mpr ⟨Set.Ioo (-a) a, ?_, isOpen_Ioo, Set.mem_Ioo.mpr ⟨neg_lt_zero.mpr ha, ha⟩⟩
  intro t ht
  simp only [integrableExpSet, Set.mem_ofPred_eq]
  refine hint.mono' ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
    hXm).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  calc t * X ω ≤ |t * X ω| := le_abs_self _
    _ = |t| * |X ω| := abs_mul t (X ω)
    _ ≤ a * |X ω| := mul_le_mul_of_nonneg_right (abs_lt.mpr ht).le (abs_nonneg _)

/-- Pushing `0 ∈ interior (integrableExpSet X P)` forward preserves interior membership for `id`
under `P.map X`. -/
theorem zero_mem_interior_integrableExpSet_id_map {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} (hXm : Measurable X)
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X P)) :
    (0 : ℝ) ∈ interior (integrableExpSet id (P.map X)) := by
  have heq : integrableExpSet id (P.map X) = integrableExpSet X P := by
    ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
    exact integrable_map_measure
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      hXm.aemeasurable
  rwa [heq]

/-- **Moment determinacy under exponential moments near 0**: if `0 ∈ interior (integrableExpSet)`
for both `X` and `Y` and all moments `∫ X^n ∂P = ∫ Y^n ∂Q` agree, then `X` and `Y` are
identically distributed. -/
theorem identDistrib_of_forall_moment_eq {Ω₁ : Type u} {Ω₂ : Type v}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}
    {P : Measure Ω₁} {Q : Measure Ω₂} (hXm : Measurable X) (hYm : Measurable Y)
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X P))
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y Q))
    (hmom : ∀ n : ℕ, ∫ ω, X ω ^ n ∂P = ∫ ω', Y ω' ^ n ∂Q) :
    IdentDistrib X Y P Q := by
  refine ⟨hXm.aemeasurable, hYm.aemeasurable, ?_⟩
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq
    (zero_mem_interior_integrableExpSet_id_map hXm hX)
    (zero_mem_interior_integrableExpSet_id_map hYm hY) ?_
  intro n
  rw [integral_map hXm.aemeasurable (continuous_pow n).aestronglyMeasurable,
    integral_map hYm.aemeasurable (continuous_pow n).aestronglyMeasurable]
  exact hmom n

/-- If `¬ IdentDistrib X Y P Q` on probability spaces with finite exponential moments near `0` and
zero mean, there exists a minimal order `k ≥ 2` at which the `k`-th moments differ. -/
theorem exists_two_le_moment_ne_of_not_identDistrib {Ω₁ : Type u} {Ω₂ : Type v}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}
    {P : Measure Ω₁} {Q : Measure Ω₂} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hXm : Measurable X) (hYm : Measurable Y)
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X P))
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y Q))
    (hmeanX : ∫ ω, X ω ∂P = 0) (hmeanY : ∫ ω', Y ω' ∂Q = 0)
    (hne : ¬ IdentDistrib X Y P Q) :
    ∃ k : ℕ, 2 ≤ k ∧
      (∀ j : ℕ, j < k → ∫ ω, X ω ^ j ∂P = ∫ ω', Y ω' ^ j ∂Q) ∧
      ∫ ω, X ω ^ k ∂P ≠ ∫ ω', Y ω' ^ k ∂Q := by
  classical
  have hex : ∃ k : ℕ, ∫ ω, X ω ^ k ∂P ≠ ∫ ω', Y ω' ^ k ∂Q := by
    by_contra h
    push Not at h
    exact hne (identDistrib_of_forall_moment_eq hXm hYm hX hY h)
  let k : ℕ := Nat.find hex
  have hk_ne : ∫ ω, X ω ^ k ∂P ≠ ∫ ω', Y ω' ^ k ∂Q := Nat.find_spec hex
  have hk_min : ∀ j < k, ∫ ω, X ω ^ j ∂P = ∫ ω', Y ω' ^ j ∂Q := fun j hj ↦ by
    by_contra hne_j
    exact Nat.find_min hex hj hne_j
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have hkcases : k = 0 ∨ k = 1 := by omega
    rcases hkcases with h0 | h1
    · apply hk_ne
      simp [h0]
    · apply hk_ne
      simp [h1, hmeanX, hmeanY]
  exact ⟨k, hk2, hk_min, hk_ne⟩

end MomentDeterminacy

/-! ### Independence, binomial moments, and expectations for `ConfLinearSCM` -/

section ConfLinearSCMAPI

lemma iIndepFun_scale3 {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ X₁ X₂ : Ω → ℝ} (hindep : iIndepFun ![X₀, X₁, X₂] P) (c₀ c₁ c₂ : ℝ) :
    iIndepFun ![fun ω ↦ c₀ * X₀ ω, fun ω ↦ c₁ * X₁ ω, fun ω ↦ c₂ * X₂ ω] P := by
  have hcomp := hindep.comp (fun (i : Fin 3) x ↦ ![c₀, c₁, c₂] i * x)
    (fun i ↦ measurable_const.mul measurable_id)
  have heq : (fun i : Fin 3 ↦ (fun x ↦ ![c₀, c₁, c₂] i * x) ∘ ![X₀, X₁, X₂] i) =
      ![fun ω ↦ c₀ * X₀ ω, fun ω ↦ c₁ * X₁ ω, fun ω ↦ c₂ * X₂ ω] := by
    ext i ω
    fin_cases i <;> rfl
  rwa [heq] at hcomp

lemma indepFun_scale_left_add_right {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ X₁ X₂ : Ω → ℝ} (hm₀ : Measurable X₀) (hm₁ : Measurable X₁) (hm₂ : Measurable X₂)
    (hindep : iIndepFun ![X₀, X₁, X₂] P) (c₀ c₁ c₂ : ℝ) :
    (fun ω ↦ c₀ * X₀ ω) ⟂ᵢ[P] (fun ω ↦ c₁ * X₁ ω + c₂ * X₂ ω) := by
  have hs := iIndepFun_scale3 hindep c₀ c₁ c₂
  have hmeas : ∀ i : Fin 3,
      Measurable (![fun ω ↦ c₀ * X₀ ω, fun ω ↦ c₁ * X₁ ω, fun ω ↦ c₂ * X₂ ω] i) := by
    intro i; fin_cases i
    · exact measurable_const.mul hm₀
    · exact measurable_const.mul hm₁
    · exact measurable_const.mul hm₂
  have h := hs.indepFun_add_right hmeas 0 1 2 (by decide) (by decide)
  exact h

lemma zero_mem_interior_integrableExpSet_of_linear3 {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ X₁ X₂ : Ω → ℝ}
    (hm₀ : Measurable X₀) (hm₁ : Measurable X₁) (hm₂ : Measurable X₂)
    (hindep : iIndepFun ![X₀, X₁, X₂] P)
    (h₀ : (0 : ℝ) ∈ interior (integrableExpSet X₀ P))
    (h₁ : (0 : ℝ) ∈ interior (integrableExpSet X₁ P))
    (h₂ : (0 : ℝ) ∈ interior (integrableExpSet X₂ P))
    (c₀ c₁ c₂ : ℝ) :
    (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ c₀ * X₀ ω + c₁ * X₁ ω + c₂ * X₂ ω) P) := by
  have hs := iIndepFun_scale3 hindep c₀ c₁ c₂
  have hc0 : (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ c₀ * X₀ ω) P) :=
    zero_mem_interior_integrableExpSet_const_mul h₀ c₀
  have hc1 : (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ c₁ * X₁ ω) P) :=
    zero_mem_interior_integrableExpSet_const_mul h₁ c₁
  have hc2 : (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ c₂ * X₂ ω) P) :=
    zero_mem_interior_integrableExpSet_const_mul h₂ c₂
  have hind12 : (fun ω ↦ c₁ * X₁ ω) ⟂ᵢ[P] (fun ω ↦ c₂ * X₂ ω) :=
    hs.indepFun (i := 1) (j := 2) (by decide)
  have h12 : (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ c₁ * X₁ ω + c₂ * X₂ ω) P) :=
    hind12.zero_mem_interior_integrableExpSet_add hc1 hc2
  have hind0_12 : (fun ω ↦ c₀ * X₀ ω) ⟂ᵢ[P] (fun ω ↦ c₁ * X₁ ω + c₂ * X₂ ω) :=
    indepFun_scale_left_add_right hm₀ hm₁ hm₂ hindep c₀ c₁ c₂
  have heq : (fun ω ↦ c₀ * X₀ ω + c₁ * X₁ ω + c₂ * X₂ ω) =
      (fun ω ↦ c₀ * X₀ ω) + (fun ω ↦ c₁ * X₁ ω + c₂ * X₂ ω) := by
    ext ω; dsimp; ring
  rw [heq]
  exact hind0_12.zero_mem_interior_integrableExpSet_add hc0 h12

/-- Binomial expansion for the `k`-th moment of `(A + B)` when `A` and `B` are independent
with finite moments. -/
theorem integral_add_pow_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℝ} (hAm : Measurable A) (hBm : Measurable B) (hind : A ⟂ᵢ[P] B)
    (hAfin : HasFiniteMoments A P) (hBfin : HasFiniteMoments B P) (k : ℕ) :
    ∫ ω, (A ω + B ω) ^ k ∂P =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (∫ ω, A ω ^ j ∂P) * (∫ ω, B ω ^ (k - j) ∂P) := by
  rw [hasFiniteMoments_iff] at hAfin hBfin
  have heq : (fun ω ↦ (A ω + B ω) ^ k) =
      fun ω ↦ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (A ω ^ j * B ω ^ (k - j)) := by
    ext ω
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint : ∀ j ∈ Finset.range (k + 1),
      Integrable (fun ω ↦ (k.choose j : ℝ) * (A ω ^ j * B ω ^ (k - j))) P := fun j _ ↦ by
    have hAmj : MemLp (fun ω ↦ A ω ^ j) 2 P :=
      (memLp_two_iff_integrable_sq (hAm.pow_const j).aestronglyMeasurable).mpr
        (by simpa [pow_mul] using hAfin (j * 2))
    have hBmj : MemLp (fun ω ↦ B ω ^ (k - j)) 2 P :=
      (memLp_two_iff_integrable_sq (hBm.pow_const (k - j)).aestronglyMeasurable).mpr
        (by simpa [pow_mul] using hBfin ((k - j) * 2))
    exact (hAmj.integrable_mul hBmj).const_mul _
  rw [heq, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  have hind_p : (fun ω ↦ A ω ^ j) ⟂ᵢ[P] (fun ω ↦ B ω ^ (k - j)) :=
    hind.comp (measurable_id.pow_const j) (measurable_id.pow_const (k - j))
  rw [hind_p.integral_fun_mul_eq_mul_integral (hAm.pow_const j).aestronglyMeasurable
    (hBm.pow_const (k - j)).aestronglyMeasurable]
  ring

/-- Binomial expansion for `∫ (a * A + b * B) * (A + B)^m` under independence. -/
theorem integral_linear_mul_add_pow_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℝ} (hAm : Measurable A) (hBm : Measurable B) (hind : A ⟂ᵢ[P] B)
    (hAfin : HasFiniteMoments A P) (hBfin : HasFiniteMoments B P) (a b : ℝ) (m : ℕ) :
    ∫ ω, (a * A ω + b * B ω) * (A ω + B ω) ^ m ∂P =
      a * ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * (∫ ω, A ω ^ (j + 1) ∂P) * (∫ ω, B ω ^ (m - j) ∂P) +
        b * ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * (∫ ω, A ω ^ j ∂P) * (∫ ω, B ω ^ (m - j + 1) ∂P) := by
  rw [hasFiniteMoments_iff] at hAfin hBfin
  have hint_prod : ∀ p q : ℕ, Integrable (fun ω ↦ A ω ^ p * B ω ^ q) P := fun p q ↦
    ((memLp_two_iff_integrable_sq (hAm.pow_const p).aestronglyMeasurable).mpr
      (by simpa [pow_mul] using hAfin (p * 2))).integrable_mul
      ((memLp_two_iff_integrable_sq (hBm.pow_const q).aestronglyMeasurable).mpr
        (by simpa [pow_mul] using hBfin (q * 2)))
  have heqA : (fun ω ↦ A ω * (A ω + B ω) ^ m) =
      fun ω ↦ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (A ω ^ (j + 1) * B ω ^ (m - j)) := by
    ext ω
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
    ring
  have heqB : (fun ω ↦ B ω * (A ω + B ω) ^ m) =
      fun ω ↦ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (A ω ^ j * B ω ^ (m - j + 1)) := by
    ext ω
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
    ring
  have hintA : Integrable (fun ω ↦ A ω * (A ω + B ω) ^ m) P := by
    rw [heqA]
    exact integrable_finsetSum _ fun j _ ↦ (hint_prod (j + 1) (m - j)).const_mul _
  have hintB : Integrable (fun ω ↦ B ω * (A ω + B ω) ^ m) P := by
    rw [heqB]
    exact integrable_finsetSum _ fun j _ ↦ (hint_prod j (m - j + 1)).const_mul _
  have hsplit : (fun ω ↦ (a * A ω + b * B ω) * (A ω + B ω) ^ m) =
      fun ω ↦ a * (A ω * (A ω + B ω) ^ m) + b * (B ω * (A ω + B ω) ^ m) := by
    ext ω; ring
  rw [hsplit, integral_add (hintA.const_mul a) (hintB.const_mul b), integral_const_mul,
    integral_const_mul]
  congr 1
  · congr 1
    rw [heqA, integral_finsetSum _ fun j _ ↦ (hint_prod (j + 1) (m - j)).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    have hind_p : (fun ω ↦ A ω ^ (j + 1)) ⟂ᵢ[P] (fun ω ↦ B ω ^ (m - j)) :=
      hind.comp (measurable_id.pow_const (j + 1)) (measurable_id.pow_const (m - j))
    rw [hind_p.integral_fun_mul_eq_mul_integral (hAm.pow_const (j + 1)).aestronglyMeasurable
      (hBm.pow_const (m - j)).aestronglyMeasurable]
    ring
  · congr 1
    rw [heqB, integral_finsetSum _ fun j _ ↦ (hint_prod j (m - j + 1)).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    have hind_p : (fun ω ↦ A ω ^ j) ⟂ᵢ[P] (fun ω ↦ B ω ^ (m - j + 1)) :=
      hind.comp (measurable_id.pow_const j) (measurable_id.pow_const (m - j + 1))
    rw [hind_p.integral_fun_mul_eq_mul_integral (hAm.pow_const j).aestronglyMeasurable
      (hBm.pow_const (m - j + 1)).aestronglyMeasurable]
    ring

namespace ConfLinearSCM

/-- Interior exponential-integrability for `εu`. -/
theorem zero_mem_interior_integrableExpSet_εu (M : ConfLinearSCM.{u}) :
    (0 : ℝ) ∈ interior (integrableExpSet M.εu M.P) :=
  zero_mem_interior_integrableExpSet_of_analyticMomentSeries M.meas_εu M.finiteMoments_εu
    M.analytic_εu

/-- Interior exponential-integrability for `εt`. -/
theorem zero_mem_interior_integrableExpSet_εt (M : ConfLinearSCM.{u}) :
    (0 : ℝ) ∈ interior (integrableExpSet M.εt M.P) :=
  zero_mem_interior_integrableExpSet_of_analyticMomentSeries M.meas_εt M.finiteMoments_εt
    M.analytic_εt

/-- Interior exponential-integrability for `εy`. -/
theorem zero_mem_interior_integrableExpSet_εy (M : ConfLinearSCM.{u}) :
    (0 : ℝ) ∈ interior (integrableExpSet M.εy M.P) :=
  zero_mem_interior_integrableExpSet_of_analyticMomentSeries M.meas_εy M.finiteMoments_εy
    M.analytic_εy

/-- Interior exponential-integrability for any linear combination `cU * εu + cT * εt + cY * εy`. -/
theorem zero_mem_interior_integrableExpSet_linear3 (M : ConfLinearSCM.{u}) (cU cT cY : ℝ) :
    (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ cU * M.εu ω + cT * M.εt ω + cY * M.εy ω) M.P) :=
  zero_mem_interior_integrableExpSet_of_linear3 M.meas_εu M.meas_εt M.meas_εy M.indep
    M.zero_mem_interior_integrableExpSet_εu M.zero_mem_interior_integrableExpSet_εt
    M.zero_mem_interior_integrableExpSet_εy cU cT cY

/-- Interior exponential-integrability for `T`. -/
theorem zero_mem_interior_integrableExpSet_T (M : ConfLinearSCM.{u}) :
    (0 : ℝ) ∈ interior (integrableExpSet M.T M.P) := by
  have heq : M.T = fun ω ↦ M.α * M.εu ω + 1 * M.εt ω + 0 * M.εy ω := by
    ext ω; simp [T_apply]
  rw [heq]
  exact M.zero_mem_interior_integrableExpSet_linear3 M.α 1 0

/-- Interior exponential-integrability for `Y`. -/
theorem zero_mem_interior_integrableExpSet_Y (M : ConfLinearSCM.{u}) :
    (0 : ℝ) ∈ interior (integrableExpSet M.Y M.P) := by
  have heq : M.Y = fun ω ↦ (M.α * M.β + M.γ) * M.εu ω + M.β * M.εt ω + 1 * M.εy ω := by
    ext ω; rw [Y_eq_noise]; ring
  rw [heq]
  exact M.zero_mem_interior_integrableExpSet_linear3 (M.α * M.β + M.γ) M.β 1

/-- Any natural power of a linear combination `cU * εu + cT * εt + cY * εy` is integrable. -/
theorem integrable_pow_linear3 (M : ConfLinearSCM.{u}) (cU cT cY : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ (cU * M.εu ω + cT * M.εt ω + cY * M.εy ω) ^ n) M.P :=
  integrable_pow_of_zero_mem_interior_integrableExpSet
    (M.zero_mem_interior_integrableExpSet_linear3 cU cT cY) n

/-- Finite moments for any linear combination `cU * εu + cT * εt + cY * εy`. -/
theorem hasFiniteMoments_linear3 (M : ConfLinearSCM.{u}) (cU cT cY : ℝ) :
    HasFiniteMoments (fun ω ↦ cU * M.εu ω + cT * M.εt ω + cY * M.εy ω) M.P := by
  rw [hasFiniteMoments_iff]
  exact fun n ↦ M.integrable_pow_linear3 cU cT cY n

/-- Any product `(c₁ T + d₁ Y)^a * (c₂ T + d₂ Y)^b` is integrable. -/
theorem integrable_pow_mul_pow_obs (M : ConfLinearSCM.{u}) (c₁ d₁ c₂ d₂ : ℝ) (a b : ℕ) :
    Integrable (fun ω ↦ (c₁ * M.T ω + d₁ * M.Y ω) ^ a * (c₂ * M.T ω + d₂ * M.Y ω) ^ b) M.P := by
  have hL_eq : ∀ ω, c₁ * M.T ω + d₁ * M.Y ω =
      (c₁ * M.α + d₁ * (M.α * M.β + M.γ)) * M.εu ω +
        (c₁ + d₁ * M.β) * M.εt ω + d₁ * M.εy ω := fun ω ↦ by
    rw [T_apply, Y_eq_noise]; ring
  have hR_eq : ∀ ω, c₂ * M.T ω + d₂ * M.Y ω =
      (c₂ * M.α + d₂ * (M.α * M.β + M.γ)) * M.εu ω +
        (c₂ + d₂ * M.β) * M.εt ω + d₂ * M.εy ω := fun ω ↦ by
    rw [T_apply, Y_eq_noise]; ring
  have hLm : MemLp (fun ω ↦ (c₁ * M.T ω + d₁ * M.Y ω) ^ a) 2 M.P := by
    refine (memLp_two_iff_integrable_sq ?_).mpr ?_
    · exact (((measurable_const.mul M.measurable_T).add
        (measurable_const.mul M.measurable_Y)).pow_const a).aestronglyMeasurable
    · have hsq : (fun ω ↦ ((c₁ * M.T ω + d₁ * M.Y ω) ^ a) ^ 2) =
          fun ω ↦ ((c₁ * M.α + d₁ * (M.α * M.β + M.γ)) * M.εu ω +
            (c₁ + d₁ * M.β) * M.εt ω + d₁ * M.εy ω) ^ (a * 2) := by
        ext ω; rw [← pow_mul, hL_eq]
      rw [hsq]
      exact M.integrable_pow_linear3 _ _ _ (a * 2)
  have hRm : MemLp (fun ω ↦ (c₂ * M.T ω + d₂ * M.Y ω) ^ b) 2 M.P := by
    refine (memLp_two_iff_integrable_sq ?_).mpr ?_
    · exact (((measurable_const.mul M.measurable_T).add
        (measurable_const.mul M.measurable_Y)).pow_const b).aestronglyMeasurable
    · have hsq : (fun ω ↦ ((c₂ * M.T ω + d₂ * M.Y ω) ^ b) ^ 2) =
          fun ω ↦ ((c₂ * M.α + d₂ * (M.α * M.β + M.γ)) * M.εu ω +
            (c₂ + d₂ * M.β) * M.εt ω + d₂ * M.εy ω) ^ (b * 2) := by
        ext ω; rw [← pow_mul, hR_eq]
      rw [hsq]
      exact M.integrable_pow_linear3 _ _ _ (b * 2)
  exact hLm.integrable_mul hRm

/-- Pairwise independence of `εu`, `εt`, and `εy`. -/
theorem indep_εu_εt (M : ConfLinearSCM.{u}) : M.εu ⟂ᵢ[M.P] M.εt :=
  M.indep.indepFun (i := 0) (j := 1) (by decide)

theorem indep_εu_εy (M : ConfLinearSCM.{u}) : M.εu ⟂ᵢ[M.P] M.εy :=
  M.indep.indepFun (i := 0) (j := 2) (by decide)

theorem indep_εt_εy (M : ConfLinearSCM.{u}) : M.εt ⟂ᵢ[M.P] M.εy :=
  M.indep.indepFun (i := 1) (j := 2) (by decide)

/-- Independence of `εy` from `(cU * εu + cT * εt)`. -/
theorem indep_εy_linear_εu_εt (M : ConfLinearSCM.{u}) (cU cT : ℝ) :
    M.εy ⟂ᵢ[M.P] (fun ω ↦ cU * M.εu ω + cT * M.εt ω) := by
  have hs := iIndepFun_scale3 M.indep cU cT 1
  have hmeas : ∀ i : Fin 3,
      Measurable (![fun ω ↦ cU * M.εu ω, fun ω ↦ cT * M.εt ω, fun ω ↦ 1 * M.εy ω] i) := by
    intro i; fin_cases i
    · exact measurable_const.mul M.meas_εu
    · exact measurable_const.mul M.meas_εt
    · exact measurable_const.mul M.meas_εy
  have h := (hs.indepFun_add_left hmeas 0 1 2 (by decide) (by decide)).symm
  convert h using 1
  · ext ω; simp
  · ext ω; simp

/-- Zero mean of `T`. -/
theorem mean_T (M : ConfLinearSCM.{u}) : ∫ ω, M.T ω ∂M.P = 0 := by
  have heq : M.T = fun ω ↦ M.α * M.εu ω + M.εt ω := T_def M
  rw [heq, integral_add (M.integrable_εu.const_mul M.α) M.integrable_εt, integral_const_mul,
    M.mean_εu, M.mean_εt]
  ring

/-- Zero mean of `Y`. -/
theorem mean_Y (M : ConfLinearSCM.{u}) : ∫ ω, M.Y ω ∂M.P = 0 := by
  have heq : ∀ ω, M.Y ω = (M.α * M.β + M.γ) * M.εu ω + (M.β * M.εt ω + M.εy ω) := fun ω ↦ by
    rw [Y_eq_noise]; ring
  simp_rw [heq]
  rw [integral_add, integral_add, integral_const_mul, integral_const_mul, M.mean_εu,
    M.mean_εt, M.mean_εy]
  · ring
  · exact M.integrable_εt.const_mul _
  · exact M.integrable_εy
  · exact M.integrable_εu.const_mul _
  · exact (M.integrable_εt.const_mul _).add M.integrable_εy

/-- Second moment of a general linear combination `(cU * εu + cT * εt + cY * εy)`. -/
theorem moment_sq_linear3 (M : ConfLinearSCM.{u}) (cU cT cY : ℝ) :
    ∫ ω, (cU * M.εu ω + cT * M.εt ω + cY * M.εy ω) ^ 2 ∂M.P =
      cU ^ 2 * (∫ ω, M.εu ω ^ 2 ∂M.P) + cT ^ 2 * (∫ ω, M.εt ω ^ 2 ∂M.P) +
        cY ^ 2 * (∫ ω, M.εy ω ^ 2 ∂M.P) := by
  have h1 : Integrable (fun ω ↦ M.εu ω ^ 2) M.P :=
    (hasFiniteMoments_iff _ _).mp M.finiteMoments_εu 2
  have h2 : Integrable (fun ω ↦ M.εt ω ^ 2) M.P :=
    (hasFiniteMoments_iff _ _).mp M.finiteMoments_εt 2
  have h3 : Integrable (fun ω ↦ M.εy ω ^ 2) M.P :=
    (hasFiniteMoments_iff _ _).mp M.finiteMoments_εy 2
  have h12 : ∫ ω, M.εu ω * M.εt ω ∂M.P = 0 := by
    rw [M.indep_εu_εt.integral_fun_mul_eq_mul_integral M.meas_εu.aestronglyMeasurable
      M.meas_εt.aestronglyMeasurable, M.mean_εu, zero_mul]
  have h13 : ∫ ω, M.εu ω * M.εy ω ∂M.P = 0 := by
    rw [M.indep_εu_εy.integral_fun_mul_eq_mul_integral M.meas_εu.aestronglyMeasurable
      M.meas_εy.aestronglyMeasurable, M.mean_εu, zero_mul]
  have h23 : ∫ ω, M.εt ω * M.εy ω ∂M.P = 0 := by
    rw [M.indep_εt_εy.integral_fun_mul_eq_mul_integral M.meas_εt.aestronglyMeasurable
      M.meas_εy.aestronglyMeasurable, M.mean_εt, zero_mul]
  have hp12 : Integrable (fun ω ↦ M.εu ω * M.εt ω) M.P :=
    M.memLp_εu.integrable_mul M.memLp_εt
  have hp13 : Integrable (fun ω ↦ M.εu ω * M.εy ω) M.P :=
    M.memLp_εu.integrable_mul M.memLp_εy
  have hp23 : Integrable (fun ω ↦ M.εt ω * M.εy ω) M.P :=
    M.memLp_εt.integrable_mul M.memLp_εy
  have hexp : ∀ ω, (cU * M.εu ω + cT * M.εt ω + cY * M.εy ω) ^ 2 =
      (cU ^ 2 * M.εu ω ^ 2 + cT ^ 2 * M.εt ω ^ 2 + cY ^ 2 * M.εy ω ^ 2) +
        (2 * cU * cT * (M.εu ω * M.εt ω) + 2 * cU * cY * (M.εu ω * M.εy ω) +
          2 * cT * cY * (M.εt ω * M.εy ω)) := fun ω ↦ by
    ring
  have hsq_sum : ∫ ω, (cU ^ 2 * M.εu ω ^ 2 + cT ^ 2 * M.εt ω ^ 2 + cY ^ 2 * M.εy ω ^ 2) ∂M.P =
      cU ^ 2 * (∫ ω, M.εu ω ^ 2 ∂M.P) + cT ^ 2 * (∫ ω, M.εt ω ^ 2 ∂M.P) +
        cY ^ 2 * (∫ ω, M.εy ω ^ 2 ∂M.P) := by
    rw [integral_add _ (h3.const_mul (cY ^ 2)),
      integral_add (h1.const_mul (cU ^ 2)) (h2.const_mul (cT ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul]
    exact (h1.const_mul (cU ^ 2)).add (h2.const_mul (cT ^ 2))
  have hp_sum : ∫ ω, (2 * cU * cT * (M.εu ω * M.εt ω) + 2 * cU * cY * (M.εu ω * M.εy ω) +
      2 * cT * cY * (M.εt ω * M.εy ω)) ∂M.P = 0 := by
    rw [integral_add _ (hp23.const_mul _),
      integral_add (hp12.const_mul _) (hp13.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, h12, h13, h23]
    · ring
    · exact (hp12.const_mul _).add (hp13.const_mul _)
  simp_rw [hexp]
  rw [integral_add]
  · rw [hsq_sum, hp_sum, add_zero]
  · exact ((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)
  · exact ((hp12.const_mul _).add (hp13.const_mul _)).add (hp23.const_mul _)

/-- Product expectation of two linear combinations `(cU * εu + cT * εt + cY * εy)` and
`(dU * εu + dT * εt + dY * εy)`. -/
theorem integral_mul_linear3 (M : ConfLinearSCM.{u}) (cU cT cY dU dT dY : ℝ) :
    ∫ ω, (cU * M.εu ω + cT * M.εt ω + cY * M.εy ω) *
        (dU * M.εu ω + dT * M.εt ω + dY * M.εy ω) ∂M.P =
      cU * dU * (∫ ω, M.εu ω ^ 2 ∂M.P) + cT * dT * (∫ ω, M.εt ω ^ 2 ∂M.P) +
        cY * dY * (∫ ω, M.εy ω ^ 2 ∂M.P) := by
  have h1 : Integrable (fun ω ↦ M.εu ω ^ 2) M.P :=
    (hasFiniteMoments_iff _ _).mp M.finiteMoments_εu 2
  have h2 : Integrable (fun ω ↦ M.εt ω ^ 2) M.P :=
    (hasFiniteMoments_iff _ _).mp M.finiteMoments_εt 2
  have h3 : Integrable (fun ω ↦ M.εy ω ^ 2) M.P :=
    (hasFiniteMoments_iff _ _).mp M.finiteMoments_εy 2
  have h12 : ∫ ω, M.εu ω * M.εt ω ∂M.P = 0 := by
    rw [M.indep_εu_εt.integral_fun_mul_eq_mul_integral M.meas_εu.aestronglyMeasurable
      M.meas_εt.aestronglyMeasurable, M.mean_εu, zero_mul]
  have h13 : ∫ ω, M.εu ω * M.εy ω ∂M.P = 0 := by
    rw [M.indep_εu_εy.integral_fun_mul_eq_mul_integral M.meas_εu.aestronglyMeasurable
      M.meas_εy.aestronglyMeasurable, M.mean_εu, zero_mul]
  have h23 : ∫ ω, M.εt ω * M.εy ω ∂M.P = 0 := by
    rw [M.indep_εt_εy.integral_fun_mul_eq_mul_integral M.meas_εt.aestronglyMeasurable
      M.meas_εy.aestronglyMeasurable, M.mean_εt, zero_mul]
  have hp12 : Integrable (fun ω ↦ M.εu ω * M.εt ω) M.P :=
    M.memLp_εu.integrable_mul M.memLp_εt
  have hp13 : Integrable (fun ω ↦ M.εu ω * M.εy ω) M.P :=
    M.memLp_εu.integrable_mul M.memLp_εy
  have hp23 : Integrable (fun ω ↦ M.εt ω * M.εy ω) M.P :=
    M.memLp_εt.integrable_mul M.memLp_εy
  have hexp : ∀ ω, (cU * M.εu ω + cT * M.εt ω + cY * M.εy ω) *
        (dU * M.εu ω + dT * M.εt ω + dY * M.εy ω) =
      (cU * dU * M.εu ω ^ 2 + cT * dT * M.εt ω ^ 2 + cY * dY * M.εy ω ^ 2) +
        ((cU * dT + cT * dU) * (M.εu ω * M.εt ω) + (cU * dY + cY * dU) * (M.εu ω * M.εy ω) +
          (cT * dY + cY * dT) * (M.εt ω * M.εy ω)) := fun ω ↦ by
    ring
  have hsq_sum : ∫ ω, (cU * dU * M.εu ω ^ 2 + cT * dT * M.εt ω ^ 2 +
        cY * dY * M.εy ω ^ 2) ∂M.P =
      cU * dU * (∫ ω, M.εu ω ^ 2 ∂M.P) + cT * dT * (∫ ω, M.εt ω ^ 2 ∂M.P) +
        cY * dY * (∫ ω, M.εy ω ^ 2 ∂M.P) := by
    rw [integral_add _ (h3.const_mul (cY * dY)),
      integral_add (h1.const_mul (cU * dU)) (h2.const_mul (cT * dT)),
      integral_const_mul, integral_const_mul, integral_const_mul]
    exact (h1.const_mul (cU * dU)).add (h2.const_mul (cT * dT))
  have hp_sum : ∫ ω, ((cU * dT + cT * dU) * (M.εu ω * M.εt ω) +
        (cU * dY + cY * dU) * (M.εu ω * M.εy ω) +
        (cT * dY + cY * dT) * (M.εt ω * M.εy ω)) ∂M.P = 0 := by
    rw [integral_add _ (hp23.const_mul _),
      integral_add (hp12.const_mul _) (hp13.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, h12, h13, h23]
    · ring
    · exact (hp12.const_mul _).add (hp13.const_mul _)
  simp_rw [hexp]
  rw [integral_add]
  · rw [hsq_sum, hp_sum, add_zero]
  · exact ((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)
  · exact ((hp12.const_mul _).add (hp13.const_mul _)).add (hp23.const_mul _)

/-- Explicit formula for `E[T^2]`. -/
theorem moment_sq_T (M : ConfLinearSCM.{u}) :
    ∫ ω, M.T ω ^ 2 ∂M.P = M.α ^ 2 * (∫ ω, M.εu ω ^ 2 ∂M.P) + ∫ ω, M.εt ω ^ 2 ∂M.P := by
  have heq : (fun ω ↦ M.T ω ^ 2) = fun ω ↦ (M.α * M.εu ω + 1 * M.εt ω + 0 * M.εy ω) ^ 2 := by
    ext ω; simp [T_apply]
  rw [heq, M.moment_sq_linear3 M.α 1 0]
  ring

/-- Explicit formula for `E[T * Y]`. -/
theorem moment_mul_T_Y (M : ConfLinearSCM.{u}) :
    ∫ ω, M.T ω * M.Y ω ∂M.P =
      M.α * (M.α * M.β + M.γ) * (∫ ω, M.εu ω ^ 2 ∂M.P) + M.β * (∫ ω, M.εt ω ^ 2 ∂M.P) := by
  have heq : (fun ω ↦ M.T ω * M.Y ω) =
      fun ω ↦ (M.α * M.εu ω + 1 * M.εt ω + 0 * M.εy ω) *
        ((M.α * M.β + M.γ) * M.εu ω + M.β * M.εt ω + 1 * M.εy ω) := by
    ext ω; rw [T_apply, Y_eq_noise]; ring
  rw [heq, M.integral_mul_linear3 M.α 1 0 (M.α * M.β + M.γ) M.β 1]
  ring

/-- Explicit formula for `E[Y^2]`. -/
theorem moment_sq_Y (M : ConfLinearSCM.{u}) :
    ∫ ω, M.Y ω ^ 2 ∂M.P =
      (M.α * M.β + M.γ) ^ 2 * (∫ ω, M.εu ω ^ 2 ∂M.P) +
        M.β ^ 2 * (∫ ω, M.εt ω ^ 2 ∂M.P) + ∫ ω, M.εy ω ^ 2 ∂M.P := by
  have heq : (fun ω ↦ M.Y ω ^ 2) =
      fun ω ↦ ((M.α * M.β + M.γ) * M.εu ω + M.β * M.εt ω + 1 * M.εy ω) ^ 2 := by
    ext ω; rw [Y_eq_noise]; ring
  rw [heq, M.moment_sq_linear3 (M.α * M.β + M.γ) M.β 1]
  ring

/-- Expressing expectations of functions of `(T, Y)` directly via `M.obsDist`. -/
theorem integral_obsDist_eq (M : ConfLinearSCM.{u}) {f : ℝ × ℝ → ℝ}
    (hf : AEStronglyMeasurable f M.obsDist) :
    ∫ p : ℝ × ℝ, f p ∂M.obsDist = ∫ ω, f (M.T ω, M.Y ω) ∂M.P := by
  rw [obsDist_def] at hf ⊢
  exact integral_map (M.measurable_T.prodMk M.measurable_Y).aemeasurable hf

theorem moment_T_eq_obsDist (M : ConfLinearSCM.{u}) (k : ℕ) :
    ∫ p : ℝ × ℝ, p.1 ^ k ∂M.obsDist = ∫ ω, M.T ω ^ k ∂M.P :=
  M.integral_obsDist_eq ((measurable_fst.pow_const k).aestronglyMeasurable)

theorem moment_Y_eq_obsDist (M : ConfLinearSCM.{u}) (k : ℕ) :
    ∫ p : ℝ × ℝ, p.2 ^ k ∂M.obsDist = ∫ ω, M.Y ω ^ k ∂M.P :=
  M.integral_obsDist_eq ((measurable_snd.pow_const k).aestronglyMeasurable)

theorem integral_mul_pow_eq_obsDist (M : ConfLinearSCM.{u}) (a b : ℕ) :
    ∫ p : ℝ × ℝ, p.1 ^ a * p.2 ^ b ∂M.obsDist = ∫ ω, M.T ω ^ a * M.Y ω ^ b ∂M.P :=
  M.integral_obsDist_eq (((measurable_fst.pow_const a).mul
    (measurable_snd.pow_const b)).aestronglyMeasurable)

theorem integral_linear_pow_mul_obsDist (M : ConfLinearSCM.{u}) (c₁ d₁ c₂ d₂ : ℝ) (a b : ℕ) :
    ∫ p : ℝ × ℝ, (c₁ * p.1 + d₁ * p.2) ^ a * (c₂ * p.1 + d₂ * p.2) ^ b ∂M.obsDist =
      ∫ ω, (c₁ * M.T ω + d₁ * M.Y ω) ^ a * (c₂ * M.T ω + d₂ * M.Y ω) ^ b ∂M.P :=
  M.integral_obsDist_eq
    (((((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)).pow_const
      a).mul
      (((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)).pow_const
        b)).aestronglyMeasurable)

theorem cumulant_obsDist_linear (M : ConfLinearSCM.{u}) (c d : ℝ) (n : ℕ) :
    cumulant (fun p : ℝ × ℝ ↦ c * p.1 + d * p.2) n M.obsDist =
      cumulant (fun ω ↦ c * M.T ω + d * M.Y ω) n M.P := by
  rw [obsDist_def]
  have hm : Measurable (fun ω ↦ (M.T ω, M.Y ω)) := M.measurable_T.prodMk M.measurable_Y
  have hcgf : cgf (fun p : ℝ × ℝ ↦ c * p.1 + d * p.2) (M.P.map fun ω ↦ (M.T ω, M.Y ω)) =
      cgf (fun ω ↦ c * M.T ω + d * M.Y ω) M.P := by
    ext t
    simp only [cgf]
    congr 1
    rw [mgf, mgf, integral_map hm.aemeasurable]
    exact ((Real.continuous_exp.comp (continuous_const.mul
        ((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd))))).aestronglyMeasurable
  rw [cumulant_def, cumulant_def, hcgf]

/-- If `M₁.α = M₂.α`, `εu` and `εt` have identical distributions, then `T` is identically
distributed across the two environments. -/
theorem identDistrib_T_of_invariant (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hα : M₁.α = M₂.α) (hU : IdentDistrib M₁.εu M₂.εu M₁.P M₂.P)
    (hT : IdentDistrib M₁.εt M₂.εt M₁.P M₂.P) :
    IdentDistrib M₁.T M₂.T M₁.P M₂.P := by
  refine ⟨M₁.measurable_T.aemeasurable, M₂.measurable_T.aemeasurable, ?_⟩
  refine TauCeti.Measure.ext_of_mgf
    (zero_mem_interior_integrableExpSet_id_map M₁.measurable_T
      M₁.zero_mem_interior_integrableExpSet_T) ?_
  filter_upwards with t
  rw [mgf_id_map M₁.measurable_T.aemeasurable, mgf_id_map M₂.measurable_T.aemeasurable]
  have hind₁ : (fun ω ↦ M₁.α * M₁.εu ω) ⟂ᵢ[M₁.P] M₁.εt :=
    M₁.indep_εu_εt.comp (measurable_const.mul measurable_id) measurable_id
  have hind₂ : (fun ω ↦ M₂.α * M₂.εu ω) ⟂ᵢ[M₂.P] M₂.εt :=
    M₂.indep_εu_εt.comp (measurable_const.mul measurable_id) measurable_id
  have hT₁ : M₁.T = (fun ω ↦ M₁.α * M₁.εu ω) + M₁.εt := by ext ω; simp [T_apply]
  have hT₂ : M₂.T = (fun ω ↦ M₂.α * M₂.εu ω) + M₂.εt := by ext ω; simp [T_apply]
  rw [hT₁, hT₂, hind₁.mgf_add' (measurable_const.mul M₁.meas_εu).aestronglyMeasurable
      M₁.meas_εt.aestronglyMeasurable,
    hind₂.mgf_add' (measurable_const.mul M₂.meas_εu).aestronglyMeasurable
      M₂.meas_εt.aestronglyMeasurable,
    mgf_const_mul, mgf_const_mul, hα]
  congr 1
  · rw [← mgf_id_map M₁.meas_εu.aemeasurable, ← mgf_id_map M₂.meas_εu.aemeasurable, hU.map_eq]
  · rw [← mgf_id_map M₁.meas_εt.aemeasurable, ← mgf_id_map M₂.meas_εt.aemeasurable, hT.map_eq]

end ConfLinearSCM

end ConfLinearSCMAPI

/-! ### Non-Gaussianity, cumulant vanishing, and unifying cross-moment formulas -/

section CumulantCrossMoments

/-- Under zero mean and vanishing cumulants of orders `3 ≤ j < n`, the `n`-th cumulant equals
the Gaussian moment-recursion defect `E[X^n] - (n - 1) * E[X^(n - 2)] * E[X^2]`. -/
theorem cumulant_eq_gaussianDefect {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : (0 : ℝ) ∈ interior (integrableExpSet X P))
    (hmean : ∫ ω, X ω ∂P = 0) {n : ℕ} (hn : 3 ≤ n)
    (hvan : ∀ j : ℕ, 3 ≤ j → j < n → cumulant X j P = 0) :
    cumulant X n P =
      ∫ ω, X ω ^ n ∂P - ((n : ℝ) - 1) * (∫ ω, X ω ^ (n - 2) ∂P) * (∫ ω, X ω ^ 2 ∂P) := by
  have hrec := moment_succ_eq_sum_moment_mul_cumulant hX (n - 1)
  have hnsucc : n - 1 + 1 = n := by omega
  rw [Finset.sum_range_succ, hnsucc] at hrec
  have hm0 : moment X 0 P = 1 := by simp [moment_def]
  have hn1sub : n - 1 - (n - 1) = 0 := Nat.sub_self (n - 1)
  rw [Nat.choose_self, Nat.cast_one, one_mul, hn1sub, hm0, one_mul] at hrec
  have hk1 : cumulant X 1 P = 0 := by rw [cumulant_one_eq_integral hX, hmean]
  have hk2 : cumulant X 2 P = ∫ ω, X ω ^ 2 ∂P := by
    rw [cumulant_two_eq_moment hX, moment_def, moment_one, hmean, zero_pow (by decide), sub_zero]
    rfl
  have hsum : ∑ k ∈ Finset.range (n - 1),
      ((n - 1).choose k : ℝ) * moment X (n - 1 - k) P * cumulant X (k + 1) P =
      ((n : ℝ) - 1) * (∫ ω, X ω ^ (n - 2) ∂P) * (∫ ω, X ω ^ 2 ∂P) := by
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
    · have hc1 : ((n - 1).choose 1 : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.choose_one_right, Nat.cast_sub (by omega), Nat.cast_one]
      have hn2 : n - 1 - 1 = n - 2 := by omega
      rw [hc1, hn2, hk2]
      rfl
    · intro k hk hkne
      rw [Finset.mem_range] at hk
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [hk1]
      · have hk3 : 3 ≤ k + 1 := by omega
        have hklt : k + 1 < n := by omega
        rw [hvan (k + 1) hk3 hklt, mul_zero]
  rw [hsum] at hrec
  have hmdef : moment X n P = ∫ ω, X ω ^ n ∂P := rfl
  linarith

/-- For a mean-zero random variable with finite exponential moments near `0`, non-Gaussianity via
moments is equivalent to having at least one nonzero cumulant of order `n ≥ 3`. -/
theorem hasNonGaussianMoment_iff_exists_cumulant_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X P)) (hmean : ∫ ω, X ω ∂P = 0) :
    HasNonGaussianMoment X P ↔ ∃ n : ℕ, 3 ≤ n ∧ cumulant X n P ≠ 0 := by
  classical
  simp only [hasNonGaussianMoment_iff, hasNonGaussianMomentAt_iff]
  constructor
  · rintro ⟨n, hn3, hne⟩
    have hex : ∃ m : ℕ, 3 ≤ m ∧
        ∫ ω, X ω ^ m ∂P ≠ ((m : ℝ) - 1) * (∫ ω, X ω ^ (m - 2) ∂P) * (∫ ω, X ω ^ 2 ∂P) :=
      ⟨n, hn3, hne⟩
    let m : ℕ := Nat.find hex
    have hm_spec : 3 ≤ m ∧
        ∫ ω, X ω ^ m ∂P ≠ ((m : ℝ) - 1) * (∫ ω, X ω ^ (m - 2) ∂P) * (∫ ω, X ω ^ 2 ∂P) :=
      Nat.find_spec hex
    have hm_min : ∀ j : ℕ, 3 ≤ j → j < m →
        ∫ ω, X ω ^ j ∂P = ((j : ℝ) - 1) * (∫ ω, X ω ^ (j - 2) ∂P) * (∫ ω, X ω ^ 2 ∂P) := by
      intro j hj3 hjm
      by_contra hcon
      exact Nat.find_min hex hjm ⟨hj3, hcon⟩
    have hvan : ∀ j : ℕ, j < m → 3 ≤ j → cumulant X j P = 0 := by
      intro j hjm
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hj3
        rw [cumulant_eq_gaussianDefect hX hmean hj3 (fun i hi3 hij ↦ ih i hij (hij.trans hjm) hi3),
          hm_min j hj3 hjm, sub_self]
    refine ⟨m, hm_spec.1, ?_⟩
    rw [cumulant_eq_gaussianDefect hX hmean hm_spec.1 (fun j hj3 hjm ↦ hvan j hjm hj3)]
    exact sub_ne_zero.mpr hm_spec.2
  · rintro ⟨n, hn3, hne⟩
    let hex : ∃ m : ℕ, 3 ≤ m ∧ cumulant X m P ≠ 0 := ⟨n, hn3, hne⟩
    let m : ℕ := Nat.find hex
    have hm_spec : 3 ≤ m ∧ cumulant X m P ≠ 0 := Nat.find_spec hex
    have hm_van : ∀ j : ℕ, 3 ≤ j → j < m → cumulant X j P = 0 := fun j hj3 hjm ↦ by
      by_contra hcon
      exact Nat.find_min hex hjm ⟨hj3, hcon⟩
    refine ⟨m, hm_spec.1, ?_⟩
    rw [← sub_ne_zero, ← cumulant_eq_gaussianDefect hX hmean hm_spec.1 hm_van]
    exact hm_spec.2

/-- If `X` is mean-zero and all cumulants of order `3 ≤ j ≤ m` vanish, then every odd moment
`∫ X^m` vanishes. -/
theorem integral_pow_eq_zero_of_odd_of_forall_cumulant_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X P)) (hmean : ∫ ω, X ω ∂P = 0)
    {m : ℕ} (hm_odd : Odd m) (hvan : ∀ j : ℕ, 3 ≤ j → j ≤ m → cumulant X j P = 0) :
    ∫ ω, X ω ^ m ∂P = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases lt_or_ge m 3 with hlt | hm3
    · have hm1 : m = 1 := by
        obtain ⟨k, rfl⟩ := hm_odd
        omega
      simpa [hm1] using hmean
    · have hdef := cumulant_eq_gaussianDefect hX hmean hm3 (fun j hj3 hjm ↦ hvan j hj3 hjm.le)
      rw [hvan m hm3 le_rfl] at hdef
      have hm2_odd : Odd (m - 2) := by
        obtain ⟨k, rfl⟩ := hm_odd
        refine ⟨k - 1, ?_⟩
        omega
      have ih_val := ih (m - 2) (by omega) hm2_odd (fun j hj3 hjm ↦ hvan j hj3 (by omega))
      rw [ih_val, mul_zero, zero_mul, sub_zero] at hdef
      exact hdef.symm

/-- Analytic composition with scaling for `iteratedDeriv`. -/
lemma iteratedDeriv_comp_const_mul_of_analyticOnNhd {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f U) (a : ℝ) (n : ℕ) {t : ℝ} (ht : a * t ∈ U) :
    iteratedDeriv n (fun s ↦ f (a * s)) t = a ^ n * iteratedDeriv n f (a * t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hev : iteratedDeriv n (fun s ↦ f (a * s)) =ᶠ[𝓝 t]
        fun s ↦ a ^ n * iteratedDeriv n f (a * s) := by
      have hmem : ∀ᶠ s in 𝓝 t, a * s ∈ U :=
        (continuous_const_mul a).continuousAt.eventually (hU.mem_nhds ht)
      filter_upwards [hmem] with s hs using ih hs
    have hdiff : DifferentiableAt ℝ (iteratedDeriv n f) (a * t) := by
      rw [iteratedDeriv_eq_iterate]
      exact (hf.iterated_deriv n (a * t) ht).differentiableAt
    rw [iteratedDeriv_succ, hev.deriv_eq, deriv_const_mul_field,
      ← Function.comp_def (iteratedDeriv n f) (fun s ↦ a * s),
      deriv_comp t hdiff (differentiableAt_id.const_mul a),
      deriv_const_mul_field, deriv_id'', mul_one, ← iteratedDeriv_succ]
    ring

/-- Unifying one-factor MGF differentiation formula: if `Z = cU * U + Y₀` with `U ⟂ᵢ Y₀`,
`∫ U = 0`, `3 ≤ n`, and `cumulant U j P = 0` for `3 ≤ j < n`, then
`∫ Z^(n-1) * U - (n - 1) * cU * ∫ U^2 * ∫ Z^(n-2) = cU^(n-1) * cumulant U n P`. -/
theorem crossMoment_single_sub_eq_cumulant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U Y₀ : Ω → ℝ} (hUm : Measurable U) (hY₀m : Measurable Y₀)
    (hind : U ⟂ᵢ[P] Y₀) (hU : (0 : ℝ) ∈ interior (integrableExpSet U P))
    (hY₀ : (0 : ℝ) ∈ interior (integrableExpSet Y₀ P)) (hmeanU : ∫ ω, U ω ∂P = 0)
    (cU : ℝ) {n : ℕ} (hn : 3 ≤ n) (hvan : ∀ j : ℕ, 3 ≤ j → j < n → cumulant U j P = 0) :
    (∫ ω, (cU * U ω + Y₀ ω) ^ (n - 1) * U ω ∂P) -
        ((n : ℝ) - 1) * cU * (∫ ω, U ω ^ 2 ∂P) * (∫ ω, (cU * U ω + Y₀ ω) ^ (n - 2) ∂P) =
      cU ^ (n - 1) * cumulant U n P := by
  let Z : Ω → ℝ := fun ω ↦ cU * U ω + Y₀ ω
  have hindc : (fun ω ↦ cU * U ω) ⟂ᵢ[P] Y₀ :=
    hind.comp (measurable_const.mul measurable_id) measurable_id
  have hZ : (0 : ℝ) ∈ interior (integrableExpSet Z P) :=
    hindc.zero_mem_interior_integrableExpSet_add
      (zero_mem_interior_integrableExpSet_const_mul hU cU) hY₀
  have hUfin : ∀ k : ℕ, Integrable (fun ω ↦ U ω ^ k) P := fun k ↦
    integrable_pow_of_zero_mem_interior_integrableExpSet hU k
  have hY₀fin : ∀ k : ℕ, Integrable (fun ω ↦ Y₀ ω ^ k) P := fun k ↦
    integrable_pow_of_zero_mem_interior_integrableExpSet hY₀ k
  let g : ℝ → ℝ := fun s ↦ deriv (mgf U P) (cU * s) * mgf Y₀ P s
  have hmgfU_an : AnalyticOnNhd ℝ (deriv (mgf U P)) (interior (integrableExpSet U P)) :=
    (analyticOnNhd_mgf (X := U) (μ := P)).deriv
  have hcgfU_an : AnalyticOnNhd ℝ (deriv (cgf U P)) (interior (integrableExpSet U P)) :=
    (analyticOnNhd_cgf (X := U) (μ := P)).deriv
  have hLHS_id : iteratedDeriv (n - 1) g 0 = ∫ ω, Z ω ^ (n - 1) * U ω ∂P := by
    have hA : ContDiffAt ℝ (n - 1) (fun s ↦ deriv (mgf U P) (cU * s)) 0 := by
      have h0 : AnalyticAt ℝ (fun s ↦ deriv (mgf U P) (cU * s)) 0 :=
        (hmgfU_an (cU * 0) (by simpa using hU)).comp (analyticAt_const.mul analyticAt_id)
      exact h0.contDiffAt
    have hB : ContDiffAt ℝ (n - 1) (mgf Y₀ P) 0 := contDiffAt_mgf_of_mem_interior hY₀
    have hmul := iteratedDeriv_fun_mul hA hB
    have hn_succ : n - 1 + 1 = n := by omega
    have hderiv_comp : ∀ j : ℕ,
        iteratedDeriv j (fun s ↦ deriv (mgf U P) (cU * s)) 0 =
          cU ^ j * ∫ ω, U ω ^ (j + 1) ∂P := fun j ↦ by
      rw [iteratedDeriv_comp_const_mul_of_analyticOnNhd isOpen_interior hmgfU_an cU j
        (by simpa using hU), mul_zero, ← iteratedDeriv_succ',
        iteratedDeriv_mgf_zero_eq_moment hU (j + 1), moment_def]
      simp only [Pi.pow_apply]
    have hderiv_Y : ∀ j : ℕ,
        iteratedDeriv (n - 1 - j) (mgf Y₀ P) 0 = ∫ ω, Y₀ ω ^ (n - 1 - j) ∂P := fun j ↦ by
      rw [iteratedDeriv_mgf_zero_eq_moment hY₀ (n - 1 - j), moment_def]
      simp only [Pi.pow_apply]
    change iteratedDeriv (n - 1) (fun s ↦ deriv (mgf U P) (cU * s) * mgf Y₀ P s) 0 = _
    rw [hmul, hn_succ]
    simp_rw [hderiv_comp, hderiv_Y]
    have hbin : (fun ω ↦ Z ω ^ (n - 1) * U ω) =
        fun ω ↦ ∑ j ∈ Finset.range n,
          ((n - 1).choose j : ℝ) * cU ^ j * (U ω ^ (j + 1) * Y₀ ω ^ (n - 1 - j)) := by
      ext ω
      simp only [Z]
      rw [add_pow, hn_succ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, pow_succ]
      ring
    have hint : ∀ j ∈ Finset.range n,
        Integrable (fun ω ↦ ((n - 1).choose j : ℝ) * cU ^ j *
          (U ω ^ (j + 1) * Y₀ ω ^ (n - 1 - j))) P := fun j _ ↦ by
      have hmU : MemLp (fun ω ↦ U ω ^ (j + 1)) 2 P :=
        (memLp_two_iff_integrable_sq (hUm.pow_const (j + 1)).aestronglyMeasurable).mpr
          (by simpa [pow_mul] using hUfin ((j + 1) * 2))
      have hmY : MemLp (fun ω ↦ Y₀ ω ^ (n - 1 - j)) 2 P :=
        (memLp_two_iff_integrable_sq (hY₀m.pow_const (n - 1 - j)).aestronglyMeasurable).mpr
          (by simpa [pow_mul] using hY₀fin ((n - 1 - j) * 2))
      exact (hmU.integrable_mul hmY).const_mul _
    rw [hbin, integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    have hind_p : (fun ω ↦ U ω ^ (j + 1)) ⟂ᵢ[P] (fun ω ↦ Y₀ ω ^ (n - 1 - j)) :=
      hind.comp (measurable_id.pow_const (j + 1)) (measurable_id.pow_const (n - 1 - j))
    rw [hind_p.integral_fun_mul_eq_mul_integral (hUm.pow_const (j + 1)).aestronglyMeasurable
      (hY₀m.pow_const (n - 1 - j)).aestronglyMeasurable]
    ring
  have hev : g =ᶠ[𝓝 0] fun s ↦ mgf Z P s * deriv (cgf U P) (cU * s) := by
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), cU * s ∈ interior (integrableExpSet U P) :=
      (continuous_const_mul cU).continuousAt.eventually
        (isOpen_interior.eventually_mem (by simpa using hU))
    filter_upwards [hmem] with s hs
    simp only [g]
    rw [deriv_mgf_eq_mgf_mul_deriv_cgf hs, mul_assoc,
      mul_comm (deriv (cgf U P) (cU * s)) (mgf Y₀ P s), ← mul_assoc, ← mgf_const_mul]
    congr 1
    exact (hindc.mgf_add' (measurable_const.mul hUm).aestronglyMeasurable
      hY₀m.aestronglyMeasurable).symm
  have hRHS_id : iteratedDeriv (n - 1) g 0 =
      ((n : ℝ) - 1) * cU * (∫ ω, U ω ^ 2 ∂P) * (∫ ω, Z ω ^ (n - 2) ∂P) +
        cU ^ (n - 1) * cumulant U n P := by
    have hMZ : ContDiffAt ℝ (n - 1) (mgf Z P) 0 := contDiffAt_mgf_of_mem_interior hZ
    have hK' : ContDiffAt ℝ (n - 1) (fun s ↦ deriv (cgf U P) (cU * s)) 0 := by
      have h0 : AnalyticAt ℝ (fun s ↦ deriv (cgf U P) (cU * s)) 0 :=
        (hcgfU_an (cU * 0) (by simpa using hU)).comp (analyticAt_const.mul analyticAt_id)
      exact h0.contDiffAt
    rw [hev.iteratedDeriv_eq (n - 1), iteratedDeriv_fun_mul hMZ hK', ← Finset.sum_range_reflect,
      Finset.sum_range_succ]
    have hn_succ : n - 1 + 1 = n := by omega
    have hn1 : n - 1 + 1 - 1 = n - 1 := by omega
    simp_rw [hn1]
    have hlast : (((n - 1).choose (n - 1 - (n - 1)) : ℝ) *
        iteratedDeriv (n - 1 - (n - 1)) (mgf Z P) 0 *
          iteratedDeriv (n - 1 - (n - 1 - (n - 1))) (fun s ↦ deriv (cgf U P) (cU * s)) 0) =
        cU ^ (n - 1) * cumulant U n P := by
      rw [Nat.sub_self, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
        iteratedDeriv_mgf_zero_eq_moment hZ 0, show moment Z 0 P = 1 by simp [moment_def],
        one_mul, iteratedDeriv_comp_const_mul_of_analyticOnNhd isOpen_interior hcgfU_an cU (n - 1)
          (by simpa using hU), mul_zero, ← iteratedDeriv_succ', hn_succ, cumulant_def]
    rw [hlast]
    congr 1
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
    · have hc1 : ((n - 1).choose (n - 1 - 1) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.choose_symm (by omega : 1 ≤ n - 1), Nat.choose_one_right,
          Nat.cast_sub (by omega), Nat.cast_one]
      have hsub1 : n - 1 - 1 = n - 2 := by omega
      have hsub2 : n - 1 - (n - 2) = 1 := by omega
      rw [hc1, hsub1, hsub2, iteratedDeriv_mgf_zero_eq_moment hZ (n - 2), moment_def,
        iteratedDeriv_comp_const_mul_of_analyticOnNhd isOpen_interior hcgfU_an cU 1
          (by simpa using hU), mul_zero, pow_one, ← iteratedDeriv_succ', ← cumulant_def,
        cumulant_two_eq_moment hU, moment_def, moment_one, hmeanU, zero_pow (by decide), sub_zero]
      change ((n : ℝ) - 1) * (∫ ω, Z ω ^ (n - 2) ∂P) * (cU * ∫ ω, U ω ^ 2 ∂P) = _
      ring
    · intro k hk hkne
      rw [Finset.mem_range] at hk
      have hsubk : n - 1 - (n - 1 - k) = k := Nat.sub_sub_self (by omega)
      rw [hsubk, iteratedDeriv_comp_const_mul_of_analyticOnNhd isOpen_interior hcgfU_an cU k
        (by simpa using hU), mul_zero, ← iteratedDeriv_succ', ← cumulant_def]
      rcases eq_or_ne k 0 with rfl | hk0
      · have hk1 : cumulant U 1 P = 0 := by rw [cumulant_one_eq_integral hU, hmeanU]
        simp [hk1]
      · have hk3 : 3 ≤ k + 1 := by omega
        have hklt : k + 1 < n := by omega
        simp [hvan (k + 1) hk3 hklt]
  linarith

/-- Two-factor cross-moment subtraction identity for `Z = cU * U + cV * V + cW * W` and
`R = dU * U + dV * V`:
`E[Z^(n-1) R] - (n - 1) * E[Z R] * E[Z^(n-2)] = dU * cU^(n-1) * κ_n(U) + dV * cV^(n-1) * κ_n(V)`. -/
theorem crossMoment_two_sub_eq_cumulant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V W : Ω → ℝ} (hUm : Measurable U) (hVm : Measurable V)
    (hWm : Measurable W) (hindep : iIndepFun ![U, V, W] P)
    (hU : (0 : ℝ) ∈ interior (integrableExpSet U P))
    (hV : (0 : ℝ) ∈ interior (integrableExpSet V P))
    (hW : (0 : ℝ) ∈ interior (integrableExpSet W P))
    (hmeanU : ∫ ω, U ω ∂P = 0) (hmeanV : ∫ ω, V ω ∂P = 0)
    (cU cV cW dU dV : ℝ) {n : ℕ} (hn : 3 ≤ n)
    (hvanU : ∀ j : ℕ, 3 ≤ j → j < n → cumulant U j P = 0)
    (hvanV : ∀ j : ℕ, 3 ≤ j → j < n → cumulant V j P = 0) :
    (∫ ω, (cU * U ω + cV * V ω + cW * W ω) ^ (n - 1) * (dU * U ω + dV * V ω) ∂P) -
        ((n : ℝ) - 1) *
          (∫ ω, (cU * U ω + cV * V ω + cW * W ω) * (dU * U ω + dV * V ω) ∂P) *
          (∫ ω, (cU * U ω + cV * V ω + cW * W ω) ^ (n - 2) ∂P) =
      dU * cU ^ (n - 1) * cumulant U n P + dV * cV ^ (n - 1) * cumulant V n P := by
  let Z : Ω → ℝ := fun ω ↦ cU * U ω + cV * V ω + cW * W ω
  let Y_V : Ω → ℝ := fun ω ↦ cV * V ω + cW * W ω
  let Y_U : Ω → ℝ := fun ω ↦ cU * U ω + cW * W ω
  have hmZ : Measurable Z :=
    ((measurable_const.mul hUm).add (measurable_const.mul hVm)).add (measurable_const.mul hWm)
  have hmYV : Measurable Y_V := (measurable_const.mul hVm).add (measurable_const.mul hWm)
  have hmYU : Measurable Y_U := (measurable_const.mul hUm).add (measurable_const.mul hWm)
  have hindU : U ⟂ᵢ[P] Y_V := by
    have h := indepFun_scale_left_add_right hUm hVm hWm hindep 1 cV cW
    simpa [Y_V] using h
  have hindV : V ⟂ᵢ[P] Y_U := by
    have hind2 : iIndepFun ![V, U, W] P := by
      have h := hindep.precomp (g := ![1, 0, 2]) (by decide)
      convert h using 1
      ext i ω; fin_cases i <;> rfl
    have h := indepFun_scale_left_add_right hVm hUm hWm hind2 1 cU cW
    simpa [Y_U] using h
  have hYV_int : (0 : ℝ) ∈ interior (integrableExpSet Y_V P) := by
    have hs := iIndepFun_scale3 hindep cU cV cW
    have h := (hs.indepFun (i := 1) (j := 2) (by decide)).zero_mem_interior_integrableExpSet_add
      (zero_mem_interior_integrableExpSet_const_mul hV cV)
      (zero_mem_interior_integrableExpSet_const_mul hW cW)
    have heq : Y_V = ![fun ω ↦ cU * U ω, fun ω ↦ cV * V ω, fun ω ↦ cW * W ω] 1 +
        ![fun ω ↦ cU * U ω, fun ω ↦ cV * V ω, fun ω ↦ cW * W ω] 2 := by
      ext ω; simp [Y_V]
    rwa [heq]
  have hYU_int : (0 : ℝ) ∈ interior (integrableExpSet Y_U P) := by
    have hs := iIndepFun_scale3 hindep cU cV cW
    have h := (hs.indepFun (i := 0) (j := 2) (by decide)).zero_mem_interior_integrableExpSet_add
      (zero_mem_interior_integrableExpSet_const_mul hU cU)
      (zero_mem_interior_integrableExpSet_const_mul hW cW)
    have heq : Y_U = ![fun ω ↦ cU * U ω, fun ω ↦ cV * V ω, fun ω ↦ cW * W ω] 0 +
        ![fun ω ↦ cU * U ω, fun ω ↦ cV * V ω, fun ω ↦ cW * W ω] 2 := by
      ext ω; simp [Y_U]
    rwa [heq]
  have hZ_int : (0 : ℝ) ∈ interior (integrableExpSet Z P) :=
    zero_mem_interior_integrableExpSet_of_linear3 hUm hVm hWm hindep hU hV hW cU cV cW
  have hZfin : ∀ k : ℕ, Integrable (fun ω ↦ Z ω ^ k) P := fun k ↦
    integrable_pow_of_zero_mem_interior_integrableExpSet hZ_int k
  have hUfin : ∀ k : ℕ, Integrable (fun ω ↦ U ω ^ k) P := fun k ↦
    integrable_pow_of_zero_mem_interior_integrableExpSet hU k
  have hVfin : ∀ k : ℕ, Integrable (fun ω ↦ V ω ^ k) P := fun k ↦
    integrable_pow_of_zero_mem_interior_integrableExpSet hV k
  have hWfin : ∀ k : ℕ, Integrable (fun ω ↦ W ω ^ k) P := fun k ↦
    integrable_pow_of_zero_mem_interior_integrableExpSet hW k
  have hZU_int : Integrable (fun ω ↦ Z ω ^ (n - 1) * U ω) P :=
    ((memLp_two_iff_integrable_sq (hmZ.pow_const (n - 1)).aestronglyMeasurable).mpr
      (by simpa [pow_mul] using hZfin ((n - 1) * 2))).integrable_mul
      ((memLp_two_iff_integrable_sq hUm.aestronglyMeasurable).mpr (by simpa using hUfin 2))
  have hZV_int : Integrable (fun ω ↦ Z ω ^ (n - 1) * V ω) P :=
    ((memLp_two_iff_integrable_sq (hmZ.pow_const (n - 1)).aestronglyMeasurable).mpr
      (by simpa [pow_mul] using hZfin ((n - 1) * 2))).integrable_mul
      ((memLp_two_iff_integrable_sq hVm.aestronglyMeasurable).mpr (by simpa using hVfin 2))
  have hZ1U_int : Integrable (fun ω ↦ Z ω * U ω) P :=
    ((memLp_two_iff_integrable_sq hmZ.aestronglyMeasurable).mpr
      (by simpa using hZfin 2)).integrable_mul
      ((memLp_two_iff_integrable_sq hUm.aestronglyMeasurable).mpr (by simpa using hUfin 2))
  have hZ1V_int : Integrable (fun ω ↦ Z ω * V ω) P :=
    ((memLp_two_iff_integrable_sq hmZ.aestronglyMeasurable).mpr
      (by simpa using hZfin 2)).integrable_mul
      ((memLp_two_iff_integrable_sq hVm.aestronglyMeasurable).mpr (by simpa using hVfin 2))
  have hsubU := crossMoment_single_sub_eq_cumulant hUm hmYV hindU hU hYV_int hmeanU cU hn hvanU
  have hsubV := crossMoment_single_sub_eq_cumulant hVm hmYU hindV hV hYU_int hmeanV cV hn hvanV
  have hZ_eqU : ∀ ω, cU * U ω + Y_V ω = Z ω := fun ω ↦ by simp [Z, Y_V, add_assoc]
  have hZ_eqV : ∀ ω, cV * V ω + Y_U ω = Z ω := fun ω ↦ by simp [Z, Y_U]; ring
  simp_rw [hZ_eqU] at hsubU
  simp_rw [hZ_eqV] at hsubV
  have hZU2 : ∫ ω, Z ω * U ω ∂P = cU * ∫ ω, U ω ^ 2 ∂P := by
    have heq : (fun ω ↦ Z ω * U ω) = fun ω ↦ cU * U ω ^ 2 + Y_V ω * U ω := by
      ext ω; simp [Z, Y_V]; ring
    have hYVU : ∫ ω, Y_V ω * U ω ∂P = 0 := by
      rw [hindU.symm.integral_fun_mul_eq_mul_integral hmYV.aestronglyMeasurable
        hUm.aestronglyMeasurable, hmeanU, mul_zero]
    have hp1 : Integrable (fun ω ↦ Y_V ω * U ω) P :=
      ((memLp_two_iff_integrable_sq hmYV.aestronglyMeasurable).mpr
        (by simpa using
          integrable_pow_of_zero_mem_interior_integrableExpSet hYV_int 2)).integrable_mul
        ((memLp_two_iff_integrable_sq hUm.aestronglyMeasurable).mpr (by simpa using hUfin 2))
    rw [heq, integral_add ((hUfin 2).const_mul cU) hp1, integral_const_mul, hYVU, add_zero]
  have hZV2 : ∫ ω, Z ω * V ω ∂P = cV * ∫ ω, V ω ^ 2 ∂P := by
    have heq : (fun ω ↦ Z ω * V ω) = fun ω ↦ cV * V ω ^ 2 + Y_U ω * V ω := by
      ext ω; simp [Z, Y_U]; ring
    have hYUV : ∫ ω, Y_U ω * V ω ∂P = 0 := by
      rw [hindV.symm.integral_fun_mul_eq_mul_integral hmYU.aestronglyMeasurable
        hVm.aestronglyMeasurable, hmeanV, mul_zero]
    have hp1 : Integrable (fun ω ↦ Y_U ω * V ω) P :=
      ((memLp_two_iff_integrable_sq hmYU.aestronglyMeasurable).mpr
        (by simpa using
          integrable_pow_of_zero_mem_interior_integrableExpSet hYU_int 2)).integrable_mul
        ((memLp_two_iff_integrable_sq hVm.aestronglyMeasurable).mpr (by simpa using hVfin 2))
    rw [heq, integral_add ((hVfin 2).const_mul cV) hp1, integral_const_mul, hYUV, add_zero]
  have hZR_lhs : ∫ ω, Z ω ^ (n - 1) * (dU * U ω + dV * V ω) ∂P =
      dU * (∫ ω, Z ω ^ (n - 1) * U ω ∂P) + dV * (∫ ω, Z ω ^ (n - 1) * V ω ∂P) := by
    have heq : (fun ω ↦ Z ω ^ (n - 1) * (dU * U ω + dV * V ω)) =
        fun ω ↦ dU * (Z ω ^ (n - 1) * U ω) + dV * (Z ω ^ (n - 1) * V ω) := by
      ext ω; ring
    rw [heq, integral_add (hZU_int.const_mul dU) (hZV_int.const_mul dV),
      integral_const_mul, integral_const_mul]
  have hZR_2 : ∫ ω, Z ω * (dU * U ω + dV * V ω) ∂P =
      dU * (cU * ∫ ω, U ω ^ 2 ∂P) + dV * (cV * ∫ ω, V ω ^ 2 ∂P) := by
    have heq : (fun ω ↦ Z ω * (dU * U ω + dV * V ω)) =
        fun ω ↦ dU * (Z ω * U ω) + dV * (Z ω * V ω) := by
      ext ω; ring
    rw [heq, integral_add (hZ1U_int.const_mul dU) (hZ1V_int.const_mul dV),
      integral_const_mul, integral_const_mul, hZU2, hZV2]
  change (∫ ω, Z ω ^ (n - 1) * (dU * U ω + dV * V ω) ∂P) -
      ((n : ℝ) - 1) * (∫ ω, Z ω * (dU * U ω + dV * V ω) ∂P) * (∫ ω, Z ω ^ (n - 2) ∂P) = _
  rw [hZR_lhs, hZR_2]
  calc
    dU * (∫ ω, Z ω ^ (n - 1) * U ω ∂P) + dV * (∫ ω, Z ω ^ (n - 1) * V ω ∂P) -
        ((n : ℝ) - 1) * (dU * (cU * ∫ ω, U ω ^ 2 ∂P) + dV * (cV * ∫ ω, V ω ^ 2 ∂P)) *
          (∫ ω, Z ω ^ (n - 2) ∂P)
      = dU * (∫ ω, Z ω ^ (n - 1) * U ω ∂P -
          ((n : ℝ) - 1) * cU * (∫ ω, U ω ^ 2 ∂P) * (∫ ω, Z ω ^ (n - 2) ∂P)) +
        dV * (∫ ω, Z ω ^ (n - 1) * V ω ∂P -
          ((n : ℝ) - 1) * cV * (∫ ω, V ω ^ 2 ∂P) * (∫ ω, Z ω ^ (n - 2) ∂P)) := by ring
    _ = dU * (cU ^ (n - 1) * cumulant U n P) + dV * (cV ^ (n - 1) * cumulant V n P) := by
        rw [hsubU, hsubV]
    _ = dU * cU ^ (n - 1) * cumulant U n P + dV * cV ^ (n - 1) * cumulant V n P := by ring

/-- Same cross-moment identity when an independent mean-zero noise `dW * W` is added to `R` while
`Z = cU * U + cV * V` does not involve `W` (Case 3 Step 3 `ϕ_n`). -/
theorem crossMoment_two_add_noise_sub_eq_cumulant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V W : Ω → ℝ} (hUm : Measurable U) (hVm : Measurable V)
    (hWm : Measurable W) (hindep : iIndepFun ![U, V, W] P)
    (hU : (0 : ℝ) ∈ interior (integrableExpSet U P))
    (hV : (0 : ℝ) ∈ interior (integrableExpSet V P))
    (hW : (0 : ℝ) ∈ interior (integrableExpSet W P))
    (hmeanU : ∫ ω, U ω ∂P = 0) (hmeanV : ∫ ω, V ω ∂P = 0) (hmeanW : ∫ ω, W ω ∂P = 0)
    (cU cV dU dV dW : ℝ) {n : ℕ} (hn : 3 ≤ n)
    (hvanU : ∀ j : ℕ, 3 ≤ j → j < n → cumulant U j P = 0)
    (hvanV : ∀ j : ℕ, 3 ≤ j → j < n → cumulant V j P = 0) :
    (∫ ω, (cU * U ω + cV * V ω) ^ (n - 1) * (dU * U ω + dV * V ω + dW * W ω) ∂P) -
        ((n : ℝ) - 1) *
          (∫ ω, (cU * U ω + cV * V ω) * (dU * U ω + dV * V ω + dW * W ω) ∂P) *
          (∫ ω, (cU * U ω + cV * V ω) ^ (n - 2) ∂P) =
      dU * cU ^ (n - 1) * cumulant U n P + dV * cV ^ (n - 1) * cumulant V n P := by
  let Z : Ω → ℝ := fun ω ↦ cU * U ω + cV * V ω
  have hmZ : Measurable Z := (measurable_const.mul hUm).add (measurable_const.mul hVm)
  have hW_ind_Z : W ⟂ᵢ[P] Z := by
    have hind2 : iIndepFun ![W, U, V] P := by
      have h := hindep.precomp (g := ![2, 0, 1]) (by decide)
      convert h using 1
      ext i ω; fin_cases i <;> rfl
    have h := indepFun_scale_left_add_right hWm hUm hVm hind2 1 cU cV
    simpa [Z] using h
  have hZ_int : (0 : ℝ) ∈ interior (integrableExpSet Z P) := by
    simpa [Z] using zero_mem_interior_integrableExpSet_of_linear3 hUm hVm hWm hindep hU hV hW
      cU cV 0
  have hZfin : ∀ k : ℕ, Integrable (fun ω ↦ Z ω ^ k) P := fun k ↦
    integrable_pow_of_zero_mem_interior_integrableExpSet hZ_int k
  have hWfin : ∀ k : ℕ, Integrable (fun ω ↦ W ω ^ k) P := fun k ↦
    integrable_pow_of_zero_mem_interior_integrableExpSet hW k
  have hZW1 : ∫ ω, Z ω ^ (n - 1) * W ω ∂P = 0 := by
    have hind_p : (fun ω ↦ Z ω ^ (n - 1)) ⟂ᵢ[P] W :=
      hW_ind_Z.symm.comp (measurable_id.pow_const (n - 1)) measurable_id
    rw [hind_p.integral_fun_mul_eq_mul_integral (hmZ.pow_const (n - 1)).aestronglyMeasurable
      hWm.aestronglyMeasurable, hmeanW, mul_zero]
  have hZW2 : ∫ ω, Z ω * W ω ∂P = 0 := by
    rw [hW_ind_Z.symm.integral_fun_mul_eq_mul_integral hmZ.aestronglyMeasurable
      hWm.aestronglyMeasurable, hmeanW, mul_zero]
  have hZ1_int : Integrable (fun ω ↦ Z ω ^ (n - 1) * (dU * U ω + dV * V ω)) P := by
    have hZ_m : MemLp (fun ω ↦ Z ω ^ (n - 1)) 2 P :=
      (memLp_two_iff_integrable_sq (hmZ.pow_const (n - 1)).aestronglyMeasurable).mpr
        (by simpa [pow_mul] using hZfin ((n - 1) * 2))
    have hR_m : MemLp (fun ω ↦ dU * U ω + dV * V ω) 2 P :=
      ((memLp_two_iff_integrable_sq hUm.aestronglyMeasurable).mpr
        (by simpa using
          integrable_pow_of_zero_mem_interior_integrableExpSet hU 2)).const_mul dU |>.add
        (((memLp_two_iff_integrable_sq hVm.aestronglyMeasurable).mpr
          (by simpa using integrable_pow_of_zero_mem_interior_integrableExpSet hV 2)).const_mul dV)
    exact hZ_m.integrable_mul hR_m
  have hZW1_int : Integrable (fun ω ↦ dW * (Z ω ^ (n - 1) * W ω)) P :=
    (((memLp_two_iff_integrable_sq (hmZ.pow_const (n - 1)).aestronglyMeasurable).mpr
      (by simpa [pow_mul] using hZfin ((n - 1) * 2))).integrable_mul
      ((memLp_two_iff_integrable_sq hWm.aestronglyMeasurable).mpr
        (by simpa using hWfin 2))).const_mul dW
  have hZ2_int : Integrable (fun ω ↦ Z ω * (dU * U ω + dV * V ω)) P := by
    have hZ_m : MemLp Z 2 P :=
      (memLp_two_iff_integrable_sq hmZ.aestronglyMeasurable).mpr (by simpa using hZfin 2)
    have hR_m : MemLp (fun ω ↦ dU * U ω + dV * V ω) 2 P :=
      ((memLp_two_iff_integrable_sq hUm.aestronglyMeasurable).mpr
        (by simpa using
          integrable_pow_of_zero_mem_interior_integrableExpSet hU 2)).const_mul dU |>.add
        (((memLp_two_iff_integrable_sq hVm.aestronglyMeasurable).mpr
          (by simpa using integrable_pow_of_zero_mem_interior_integrableExpSet hV 2)).const_mul dV)
    exact hZ_m.integrable_mul hR_m
  have hZW2_int : Integrable (fun ω ↦ dW * (Z ω * W ω)) P :=
    (((memLp_two_iff_integrable_sq hmZ.aestronglyMeasurable).mpr
      (by simpa using hZfin 2)).integrable_mul
      ((memLp_two_iff_integrable_sq hWm.aestronglyMeasurable).mpr
        (by simpa using hWfin 2))).const_mul dW
  have hsplit1 : (fun ω ↦ Z ω ^ (n - 1) * (dU * U ω + dV * V ω + dW * W ω)) =
      fun ω ↦ Z ω ^ (n - 1) * (dU * U ω + dV * V ω) + dW * (Z ω ^ (n - 1) * W ω) := by
    ext ω; ring
  have hsplit2 : (fun ω ↦ Z ω * (dU * U ω + dV * V ω + dW * W ω)) =
      fun ω ↦ Z ω * (dU * U ω + dV * V ω) + dW * (Z ω * W ω) := by
    ext ω; ring
  have hred1 : ∫ ω, Z ω ^ (n - 1) * (dU * U ω + dV * V ω + dW * W ω) ∂P =
      ∫ ω, Z ω ^ (n - 1) * (dU * U ω + dV * V ω) ∂P := by
    rw [hsplit1, integral_add hZ1_int hZW1_int, integral_const_mul, hZW1, mul_zero, add_zero]
  have hred2 : ∫ ω, Z ω * (dU * U ω + dV * V ω + dW * W ω) ∂P =
      ∫ ω, Z ω * (dU * U ω + dV * V ω) ∂P := by
    rw [hsplit2, integral_add hZ2_int hZW2_int, integral_const_mul, hZW2, mul_zero, add_zero]
  change (∫ ω, Z ω ^ (n - 1) * (dU * U ω + dV * V ω + dW * W ω) ∂P) -
      ((n : ℝ) - 1) * (∫ ω, Z ω * (dU * U ω + dV * V ω + dW * W ω) ∂P) *
        (∫ ω, Z ω ^ (n - 2) ∂P) = _
  rw [hred1, hred2]
  simpa [Z] using crossMoment_two_sub_eq_cumulant hUm hVm hWm hindep hU hV hW hmeanU hmeanV
    cU cV 0 dU dV hn hvanU hvanV

end CumulantCrossMoments

/-! ### Constructive `GetRatio` (`crossRatio`) functional and Theorem 1 of Kivva et al. (2024) -/

section GetRatio

/-- Auxiliary family of order-`m` directional cumulants `t ↦ κ_m(p₁ + t * p₂; μ)` on a joint
measure `μ` on `ℝ × ℝ`. -/
noncomputable def crossCumulantCurve (μ : Measure (ℝ × ℝ)) (m : ℕ) (t : ℝ) : ℝ :=
  cumulant (fun p : ℝ × ℝ ↦ p.1 + t * p.2) m μ

/-- Observational cross-moment ratio functional implementing `GetRatio(X₁, X₂)` from
Kivva et al. (2024, Theorem 1) (`uai2025.tex`, Section 3.2): searches for the smallest order
`m ≥ 3` with nonzero `(m - 1)`-th derivative of `t ↦ κ_m(X₁ + t * X₂)` at `0`, and returns
`2 * κ_m^{(m-2)}(0) / κ_m^{(m-1)}(0)`. -/
noncomputable def crossRatio (μ : Measure (ℝ × ℝ)) : ℝ := by
  classical
  exact if h : ∃ m : ℕ, 3 ≤ m ∧ iteratedDeriv (m - 1) (crossCumulantCurve μ m) 0 ≠ 0 then
    let m := Nat.find h
    2 * iteratedDeriv (m - 2) (crossCumulantCurve μ m) 0 /
      iteratedDeriv (m - 1) (crossCumulantCurve μ m) 0
  else 0

lemma iteratedDeriv_linear_binom_zero (a b : ℝ) (k m : ℕ) (hkm : k ≤ m) :
    iteratedDeriv k (fun t : ℝ ↦ (a + t * b) ^ m) 0 =
      (m.choose k : ℝ) * (k.factorial : ℝ) * a ^ (m - k) * b ^ k := by
  have heq : (fun t : ℝ ↦ (a + t * b) ^ m) =
      fun t : ℝ ↦ ∑ i ∈ Finset.range (m + 1),
        ((m.choose i : ℝ) * a ^ (m - i) * b ^ i) * t ^ i := by
    ext t
    rw [add_comm a (t * b), add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow]
    ring
  rw [heq, iteratedDeriv_fun_sum (fun i _ ↦ by fun_prop)]
  simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · simp only [↓reduceIte]; ring
  · intro i _ hne
    simp [hne.symm]

/-- Explicit derivative of the `m`-th directional cumulant curve for `X₁ = a * ε + ε₁`,
`X₂ = b * ε + ε₂` with mutually independent `(ε, ε₁, ε₂)` at orders `1 ≤ k < m`. -/
theorem iteratedDeriv_crossCumulantCurve_linear {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε ε₁ ε₂ : Ω → ℝ} (hmε : Measurable ε) (hm₁ : Measurable ε₁)
    (hm₂ : Measurable ε₂) (hindep : iIndepFun ![ε, ε₁, ε₂] P)
    (hε : (0 : ℝ) ∈ interior (integrableExpSet ε P))
    (h₁ : (0 : ℝ) ∈ interior (integrableExpSet ε₁ P))
    (h₂ : (0 : ℝ) ∈ interior (integrableExpSet ε₂ P))
    (a b : ℝ) {k m : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    iteratedDeriv k
        (crossCumulantCurve (P.map fun ω ↦ (a * ε ω + ε₁ ω, b * ε ω + ε₂ ω)) m) 0 =
      (m.choose k : ℝ) * (k.factorial : ℝ) * a ^ (m - k) * b ^ k * cumulant ε m P := by
  let μ := P.map (fun ω ↦ (a * ε ω + ε₁ ω, b * ε ω + ε₂ ω))
  have hm_pair : Measurable (fun ω ↦ (a * ε ω + ε₁ ω, b * ε ω + ε₂ ω)) :=
    ((measurable_const.mul hmε).add hm₁).prodMk ((measurable_const.mul hmε).add hm₂)
  have hcurve : crossCumulantCurve μ m =
      fun t : ℝ ↦ (a + t * b) ^ m * cumulant ε m P + cumulant ε₁ m P + t ^ m * cumulant ε₂ m P := by
    ext t
    rw [crossCumulantCurve]
    have hcgf : cgf (fun p : ℝ × ℝ ↦ p.1 + t * p.2) μ =
        cgf (fun ω ↦ (a + t * b) * ε ω + 1 * ε₁ ω + t * ε₂ ω) P := by
      ext s
      simp only [cgf]
      congr 1
      rw [mgf, mgf, integral_map hm_pair.aemeasurable]
      · congr 1; ext ω; congr 1; ring
      · exact (Real.continuous_exp.comp (continuous_const.mul
          (continuous_fst.add (continuous_const.mul continuous_snd)))).aestronglyMeasurable
    rw [cumulant_def, hcgf, ← cumulant_def]
    have hs := iIndepFun_scale3 hindep (a + t * b) 1 t
    have hsum : (fun ω ↦ (a + t * b) * ε ω + 1 * ε₁ ω + t * ε₂ ω) =
        ∑ i : Fin 3, ![fun ω ↦ (a + t * b) * ε ω, fun ω ↦ 1 * ε₁ ω, fun ω ↦ t * ε₂ ω] i := by
      ext ω; simp [Fin.sum_univ_three]
    have hint_f : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        (0 : ℝ) ∈ interior
          (integrableExpSet (![fun ω ↦ (a + t * b) * ε ω, fun ω ↦ 1 * ε₁ ω, fun ω ↦ t * ε₂ ω] i)
            P) := by
      intro i _; fin_cases i
      · exact zero_mem_interior_integrableExpSet_const_mul hε _
      · exact zero_mem_interior_integrableExpSet_const_mul h₁ _
      · exact zero_mem_interior_integrableExpSet_const_mul h₂ _
    rw [hsum, hs.cumulant_sum hint_f m, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, one_mul]
    rw [cumulant_const_mul hε (a + t * b) m, cumulant_const_mul h₂ t m]
  rw [hcurve, iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_mul_const_field, iteratedDeriv_linear_binom_zero a b k m hkm.le,
    iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero, ite_eq_right hkm.ne]
  have hk0 : k ≠ 0 := by omega
  have hc0 : iteratedDeriv k (fun _ : ℝ ↦ cumulant ε₁ m P) 0 = 0 := by
    rw [iteratedDeriv_const]
    simp [hk0]
  rw [hc0]
  ring

/-- **Direct formalization of `GetRatio` (`kivva2024cross`, Theorem 1)**: if `X₁ = a * ε + ε₁`
and `X₂ = b * ε + ε₂` with jointly independent zero-mean finite-exponential-moment components,
`b ≠ 0`, and non-Gaussian `ε`, then `crossRatio (P.map (fun ω ↦ (X₁ ω, X₂ ω))) = a / b`. -/
theorem crossRatio_eq_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε ε₁ ε₂ : Ω → ℝ} (hmε : Measurable ε) (hm₁ : Measurable ε₁) (hm₂ : Measurable ε₂)
    (hindep : iIndepFun ![ε, ε₁, ε₂] P)
    (hε : (0 : ℝ) ∈ interior (integrableExpSet ε P))
    (h₁ : (0 : ℝ) ∈ interior (integrableExpSet ε₁ P))
    (h₂ : (0 : ℝ) ∈ interior (integrableExpSet ε₂ P))
    (hmean : ∫ ω, ε ω ∂P = 0) (hng : HasNonGaussianMoment ε P) {a b : ℝ} (hb : b ≠ 0) :
    crossRatio (P.map fun ω ↦ (a * ε ω + ε₁ ω, b * ε ω + ε₂ ω)) = a / b := by
  classical
  let μ := P.map (fun ω ↦ (a * ε ω + ε₁ ω, b * ε ω + ε₂ ω))
  obtain ⟨n, hn3, hκn⟩ := (hasNonGaussianMoment_iff_exists_cumulant_ne_zero hε hmean).mp hng
  by_cases ha : a = 0
  · have hno : ¬ ∃ m : ℕ, 3 ≤ m ∧ iteratedDeriv (m - 1) (crossCumulantCurve μ m) 0 ≠ 0 := by
      rintro ⟨m, hm3, hne⟩
      apply hne
      rw [iteratedDeriv_crossCumulantCurve_linear hmε hm₁ hm₂ hindep hε h₁ h₂ a b
        (by omega) (by omega), ha, zero_pow (by omega)]
      ring
    rw [crossRatio]
    split_ifs
    · exfalso; exact hno ‹_›
    · rw [ha, zero_div]
  · have hex : ∃ m : ℕ, 3 ≤ m ∧ iteratedDeriv (m - 1) (crossCumulantCurve μ m) 0 ≠ 0 := by
      refine ⟨n, hn3, ?_⟩
      rw [iteratedDeriv_crossCumulantCurve_linear hmε hm₁ hm₂ hindep hε h₁ h₂ a b
        (by omega) (by omega)]
      have hch : (n.choose (n - 1) : ℝ) ≠ 0 := by
        norm_cast
        exact (Nat.choose_pos (by omega)).ne'
      have hfac : ((n - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      have ha1 : a ^ (n - (n - 1)) ≠ 0 := by simp [show n - (n - 1) = 1 by omega, ha]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hch hfac) ha1)
        (pow_ne_zero _ hb)) hκn
    rw [crossRatio]
    split_ifs with h_ex
    · let m := Nat.find h_ex
      have hm_spec : 3 ≤ m ∧ iteratedDeriv (m - 1) (crossCumulantCurve μ m) 0 ≠ 0 :=
        Nat.find_spec h_ex
      have hm3 : 3 ≤ m := hm_spec.1
      have hd1 : iteratedDeriv (m - 1) (crossCumulantCurve μ m) 0 =
          (m.choose (m - 1) : ℝ) * ((m - 1).factorial : ℝ) * a ^ 1 * b ^ (m - 1) *
            cumulant ε m P := by
        simpa [show m - (m - 1) = 1 by omega] using
          iteratedDeriv_crossCumulantCurve_linear hmε hm₁ hm₂ hindep hε h₁ h₂ a b
            (by omega : 1 ≤ m - 1) (by omega : m - 1 < m)
      have hd2 : iteratedDeriv (m - 2) (crossCumulantCurve μ m) 0 =
          (m.choose (m - 2) : ℝ) * ((m - 2).factorial : ℝ) * a ^ 2 * b ^ (m - 2) *
            cumulant ε m P := by
        simpa [show m - (m - 2) = 2 by omega] using
          iteratedDeriv_crossCumulantCurve_linear hmε hm₁ hm₂ hindep hε h₁ h₂ a b
            (by omega : 1 ≤ m - 2) (by omega : m - 2 < m)
      have hκm : cumulant ε m P ≠ 0 := by
        intro h0
        apply hm_spec.2
        rw [hd1, h0, mul_zero]
      have hfac1 : (m.choose (m - 1) : ℝ) * ((m - 1).factorial : ℝ) = (m.factorial : ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : 1 ≤ m)
        rw [Nat.choose_symm (by omega : 1 ≤ m)]
        norm_cast at hnat ⊢
        simpa using hnat
      have hfac2 :
          2 * ((m.choose (m - 2) : ℝ) * ((m - 2).factorial : ℝ)) = (m.factorial : ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ m)
        rw [Nat.choose_symm (by omega : 2 ≤ m)]
        have hf2 : Nat.factorial 2 = 2 := by decide
        rw [hf2] at hnat
        norm_cast at hnat ⊢
        linarith
      have hm_fac : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
      dsimp only
      change 2 * iteratedDeriv (m - 2) (crossCumulantCurve μ m) 0 /
          iteratedDeriv (m - 1) (crossCumulantCurve μ m) 0 = a / b
      rw [hd2, hd1]
      have hnum : 2 * ((m.choose (m - 2) : ℝ) * ((m - 2).factorial : ℝ) * a ^ 2 * b ^ (m - 2) *
          cumulant ε m P) =
          (m.factorial : ℝ) * a ^ 2 * b ^ (m - 2) * cumulant ε m P := by
        calc 2 * ((m.choose (m - 2) : ℝ) * ((m - 2).factorial : ℝ) * a ^ 2 * b ^ (m - 2) *
                cumulant ε m P)
            = (2 * ((m.choose (m - 2) : ℝ) * ((m - 2).factorial : ℝ))) * a ^ 2 * b ^ (m - 2) *
                cumulant ε m P := by ring
          _ = (m.factorial : ℝ) * a ^ 2 * b ^ (m - 2) * cumulant ε m P := by rw [hfac2]
      have hden : (m.choose (m - 1) : ℝ) * ((m - 1).factorial : ℝ) * a ^ 1 * b ^ (m - 1) *
          cumulant ε m P =
          (m.factorial : ℝ) * a ^ 1 * b ^ (m - 1) * cumulant ε m P := by
        calc (m.choose (m - 1) : ℝ) * ((m - 1).factorial : ℝ) * a ^ 1 * b ^ (m - 1) *
              cumulant ε m P
            = ((m.choose (m - 1) : ℝ) * ((m - 1).factorial : ℝ)) * a ^ 1 * b ^ (m - 1) *
                cumulant ε m P := by ring
          _ = (m.factorial : ℝ) * a ^ 1 * b ^ (m - 1) * cumulant ε m P := by rw [hfac1]
      rw [hnum, hden]
      have hm1_eq : b ^ (m - 1) = b * b ^ (m - 2) := by
        rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
      rw [hm1_eq]
      have hbm2 : b ^ (m - 2) ≠ 0 := pow_ne_zero _ hb
      field_simp [hm_fac, ha, hb, hbm2, hκm]
    · exact absurd hex h_ex

/-- Convenience wrapper applying `crossRatio` to a linear observable pair
`(c₁ * T + d₁ * Y, c₂ * T + d₂ * Y)` expressed solely in terms of `M.obsDist`. -/
theorem crossRatio_obsDist_map_eq_div (M : ConfLinearSCM.{u}) (c₁ d₁ c₂ d₂ : ℝ)
    {ε ε₁ ε₂ : M.Ω → ℝ} (hmε : Measurable ε) (hm₁ : Measurable ε₁) (hm₂ : Measurable ε₂)
    (hindep : iIndepFun ![ε, ε₁, ε₂] M.P)
    (hε : (0 : ℝ) ∈ interior (integrableExpSet ε M.P))
    (h₁ : (0 : ℝ) ∈ interior (integrableExpSet ε₁ M.P))
    (h₂ : (0 : ℝ) ∈ interior (integrableExpSet ε₂ M.P))
    (hmean : ∫ ω, ε ω ∂M.P = 0) (hng : HasNonGaussianMoment ε M.P) {a b : ℝ} (hb : b ≠ 0)
    (hX₁ : ∀ ω, c₁ * M.T ω + d₁ * M.Y ω = a * ε ω + ε₁ ω)
    (hX₂ : ∀ ω, c₂ * M.T ω + d₂ * M.Y ω = b * ε ω + ε₂ ω) :
    crossRatio (M.obsDist.map fun p : ℝ × ℝ ↦ (c₁ * p.1 + d₁ * p.2, c₂ * p.1 + d₂ * p.2)) =
      a / b := by
  have hm_lin : Measurable (fun p : ℝ × ℝ ↦ (c₁ * p.1 + d₁ * p.2, c₂ * p.1 + d₂ * p.2)) :=
    ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)).prodMk
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
  have hm_TY : Measurable (fun ω ↦ (M.T ω, M.Y ω)) := M.measurable_T.prodMk M.measurable_Y
  rw [M.obsDist_def, Measure.map_map hm_lin hm_TY]
  have hcomp : (fun p : ℝ × ℝ ↦ (c₁ * p.1 + d₁ * p.2, c₂ * p.1 + d₂ * p.2)) ∘
      (fun ω ↦ (M.T ω, M.Y ω)) = fun ω ↦ (a * ε ω + ε₁ ω, b * ε ω + ε₂ ω) := by
    funext ω
    exact Prod.ext (hX₁ ω) (hX₂ ω)
  rw [hcomp]
  exact crossRatio_eq_div hmε hm₁ hm₂ hindep hε h₁ h₂ hmean hng hb

end GetRatio

end Papers.arxiv_2506_11756
