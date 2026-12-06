module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urmisha Chatterjee, Karissa Huang,
   Ritabrata Karmakar, B. R. Vinay Kumar, Gábor Lugosi, Nandan Malhotra, Anirban Mandal, Maruf
   Alam Tarafdar, "Detecting weighted hidden cliques", arXiv:2506.21543v2 (draft 2026-05-28),
   https://arxiv.org/abs/2506.21543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2506_21543.Model

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Rat.Encodable
import Papers.arxiv_2506_21543.RiskAndLikelihood
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Counterexamples for Statement Discrepancies

This module proves compiling Lean counterexamples on genuine probability measures on `ℝ` for every
statement discrepancy recorded in `README.md#formalization-notes`.

## Main declarations

- **Discrepancy counterexamples**:
  `erratum_thm34b_counterexample`, `erratum_unknownNonAC_separating_interval`,
  `erratum_perm_counting_counterexample`, `erratum_binomial_lower_tail_counterexample`,
  `erratum_chisq_defn_discrepancy`.

## Source correspondence

From `arxiv_draft_May28_2026.tex` (`arXiv:2506.21543v2`,
draft 2026-05-28):

- Section 3.1 (Theorem 3.4(b)) and Section 4.4 (`arxiv_draft_May28_2026.tex:235-242,418`):
  `erratum_thm34b_counterexample`.
- Section 4.6 (proof of Theorem 3.7, `arxiv_draft_May28_2026.tex:436-494`):
  `erratum_unknownNonAC_separating_interval`, `erratum_perm_counting_counterexample`,
  `erratum_binomial_lower_tail_counterexample`.
- Appendix A.2 (Definition A.1, `arxiv_draft_May28_2026.tex:635`): `erratum_chisq_defn_discrepancy`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical context and repaired statements.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators Nat

namespace Papers.arxiv_2506_21543

/-! ### Private Helpers for Discrete Measures and Combinatorics -/

private noncomputable def twoPtMeasure (p₀ p₁ : ℝ) : Measure ℝ :=
  ENNReal.ofReal p₀ • Measure.dirac 0 + ENNReal.ofReal p₁ • Measure.dirac 1

private lemma isProbabilityMeasure_twoPtMeasure {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hsum : p₀ + p₁ = 1) : IsProbabilityMeasure (twoPtMeasure p₀ p₁) := by
  refine ⟨?_⟩
  simp [twoPtMeasure, ← ENNReal.ofReal_add hp₀ hp₁, hsum]

private lemma integral_twoPtMeasure {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (g : ℝ → ℝ) :
    ∫ x, g x ∂(twoPtMeasure p₀ p₁) = p₀ * g 0 + p₁ * g 1 := by
  have hi₀ : Integrable g (ENNReal.ofReal p₀ • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hi₁ : Integrable g (ENNReal.ofReal p₁ • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [twoPtMeasure, integral_add_measure hi₀ hi₁, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal hp₁,
    smul_eq_mul, smul_eq_mul]

private lemma lintegral_twoPtMeasure (p₀ p₁ : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂(twoPtMeasure p₀ p₁) = ENNReal.ofReal p₀ * f 0 + ENNReal.ofReal p₁ * f 1 := by
  rw [twoPtMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]

private lemma twoPtMeasure_withDensity_eq {p₀ p₁ q₀ q₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) :
    twoPtMeasure q₀ q₁ =
      (twoPtMeasure p₀ p₁).withDensity fun x ↦
        ENNReal.ofReal (if x = 0 then q₀ / p₀ else if x = 1 then q₁ / p₁ else 0) := by
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_twoPtMeasure]
  simp only [twoPtMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs]
  by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s <;>
    simp [h0, h1, ← ENNReal.ofReal_mul hp₀.le, ← ENNReal.ofReal_mul hp₁.le,
      mul_div_cancel₀ _ hp₀.ne', mul_div_cancel₀ _ hp₁.ne']

private lemma chiSqDiv_twoPtMeasure {p₀ p₁ q₀ q₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hq₀ : 0 ≤ q₀) (hq₁ : 0 ≤ q₁) :
    chiSqDiv (twoPtMeasure q₀ q₁) (twoPtMeasure p₀ p₁) =
      ENNReal.ofReal (p₀ * (q₀ / p₀ - 1) ^ 2 + p₁ * (q₁ / p₁ - 1) ^ 2) := by
  have hwd := twoPtMeasure_withDensity_eq hp₀ hp₁ (q₀ := q₀) (q₁ := q₁)
  let f : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (if x = 0 then q₀ / p₀ else if x = 1 then q₁ / p₁ else 0)
  have hf_meas : Measurable f :=
    (Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const)).ennreal_ofReal
  have hfin : IsFiniteMeasure (twoPtMeasure p₀ p₁) := ⟨by simp [twoPtMeasure]⟩
  have hac : twoPtMeasure q₀ q₁ ≪ twoPtMeasure p₀ p₁ := by
    rw [hwd]; exact withDensity_absolutelyContinuous _ _
  have hrn : (twoPtMeasure q₀ q₁).rnDeriv (twoPtMeasure p₀ p₁) =ᵐ[twoPtMeasure p₀ p₁] f := by
    rw [hwd]; exact Measure.rnDeriv_withDensity _ hf_meas
  rw [chiSqDiv_of_ac hac]
  have hcongr : ∫⁻ x, ENNReal.ofReal
        ((((twoPtMeasure q₀ q₁).rnDeriv (twoPtMeasure p₀ p₁) x).toReal - 1) ^ 2)
        ∂(twoPtMeasure p₀ p₁) =
      ∫⁻ x, ENNReal.ofReal (((f x).toReal - 1) ^ 2) ∂(twoPtMeasure p₀ p₁) :=
    lintegral_congr_ae (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hcongr, lintegral_twoPtMeasure]
  have h0 : (f 0).toReal = q₀ / p₀ := by
    dsimp [f]; rw [ite_eq_left rfl, ENNReal.toReal_ofReal (div_nonneg hq₀ hp₀.le)]
  have h1 : (f 1).toReal = q₁ / p₁ := by
    dsimp [f]
    rw [ite_eq_right (by norm_num), ite_eq_left rfl, ENNReal.toReal_ofReal (div_nonneg hq₁ hp₁.le)]
  rw [h0, h1, ← ENNReal.ofReal_mul hp₀.le, ← ENNReal.ofReal_mul hp₁.le,
    ← ENNReal.ofReal_add (mul_nonneg hp₀.le (sq_nonneg _)) (mul_nonneg hp₁.le (sq_nonneg _))]

/-! ### Erratum 1: Converse Threshold Constant in Theorem 3.4(b) When 1 < ρ < 2 -/

section ErratumThm34b

private lemma measurable_cliqueOnesTest (n k : ℕ) :
    Measurable (fun x : Edge n → ℝ ↦ by
      classical exact decide (∃ S ∈ cliqueSubsets n k, ∀ e ∈ cliqueEdges S, x e = 1)) := by
  classical
  let T : (Edge n → ℝ) → Bool := fun x ↦
    decide (∃ S ∈ cliqueSubsets n k, ∀ e ∈ cliqueEdges S, x e = 1)
  have hset : {x : Edge n → ℝ | T x = true} =
      ⋃ S ∈ cliqueSubsets n k, ⋂ e ∈ cliqueEdges S, {x : Edge n → ℝ | x e = 1} := by
    ext x; simp [T]
  have hT_meas : MeasurableSet {x : Edge n → ℝ | T x = true} := by
    rw [hset]
    refine Finset.measurableSet_biUnion _ fun S _ ↦ Finset.measurableSet_biInter _ fun e _ ↦ ?_
    exact (measurable_pi_apply e) (measurableSet_singleton 1)
  intro s _
  have hpre : T ⁻¹' s = (if true ∈ s then {x : Edge n → ℝ | T x = true} else ∅) ∪
      (if false ∈ s then {x : Edge n → ℝ | T x = true}ᶜ else ∅) := by
    ext x; cases hfx : T x <;> simp [hfx]
  rw [hpre]
  exact MeasurableSet.union (by split_ifs <;> simp [hT_meas])
    (by split_ifs <;> simp [hT_meas.compl])

private lemma choose_le_exp_div_pow {n k : ℕ} (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hchoose_nat : n.choose k * k ! ≤ n ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  have hchoose_r : (n.choose k : ℝ) * (k ! : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hchoose_nat
  have hexp_taylor : (k : ℝ) ^ k / (k ! : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp k (Nat.cast_nonneg k) k
  have hexp_eq : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  have hfact_ge : ((k : ℝ) / Real.exp 1) ^ k ≤ (k ! : ℝ) := by
    have h1 : (k : ℝ) ^ k / Real.exp 1 ^ k ≤ (k ! : ℝ) := by
      rw [div_le_iff₀ (pow_pos he_pos k)]
      have h2 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
        (hexp_taylor.trans_eq hexp_eq)
      linarith
    simpa [div_pow] using h1
  have hpos_base : (0 : ℝ) < ((k : ℝ) / Real.exp 1) ^ k := by positivity
  calc (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k ! : ℝ) :=
        (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mpr hchoose_r
    _ ≤ (n : ℝ) ^ k / ((k : ℝ) / Real.exp 1) ^ k :=
        div_le_div_of_nonneg_left (by positivity) hpos_base hfact_ge
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        rw [div_pow, div_div_eq_mul_div, mul_comm ((n : ℝ) ^ k), ← mul_pow, ← div_pow]

/-- Counterexample to the literal converse threshold (`- 1` instead of `+ 1 - 2 * log_ρ 2`) when
`1 < ρ < 2`: there exist probability measures `P, Q` on `ℝ` with `Q ≪ P`, `chiSqDiv Q P ≠ ∞`,
`P ≠ Q`, `1 + (chiSqDiv Q P).toReal = 4 / 3`, `ε = 1 / 2 > 0`, and a sequence `k : ℕ → ℕ`
eventually satisfying `1 ≤ k n`, `k n ≤ n`, and
`(k n : ℤ) ≤ ⌊2 * log_ρ n - 2 * log_ρ log_ρ n - 1 + 2 * log_ρ e - ε⌋`, for which the optimal
detection risk converges to `0` (and therefore does not converge to `1`). -/
theorem erratum_thm34b_counterexample :
    ∃ (P Q : Measure ℝ) (ε : ℝ) (k : ℕ → ℕ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ Q ≪ P ∧ chiSqDiv Q P ≠ ∞ ∧ P ≠ Q ∧
        1 + (chiSqDiv Q P).toReal = 4 / 3 ∧ 0 < ε ∧
        (∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n) ∧
        (∀ᶠ n in atTop,
          (k n : ℤ) ≤
            ⌊2 * Real.logb (1 + (chiSqDiv Q P).toReal) n -
              2 * Real.logb (1 + (chiSqDiv Q P).toReal)
                (Real.logb (1 + (chiSqDiv Q P).toReal) n) -
              1 + 2 * Real.logb (1 + (chiSqDiv Q P).toReal) (Real.exp 1) - ε⌋) ∧
        Tendsto (fun n ↦ testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
          (optimalTest (nullMeasure n P) (altMeasure n (k n) P Q))) atTop (nhds 0) ∧
        ¬ Tendsto (fun n ↦ testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
          (optimalTest (nullMeasure n P) (altMeasure n (k n) P Q))) atTop (nhds 1) := by
  classical
  let P : Measure ℝ := twoPtMeasure (1 / 4) (3 / 4)
  let Q : Measure ℝ := twoPtMeasure 0 1
  have hP_prob : IsProbabilityMeasure P :=
    isProbabilityMeasure_twoPtMeasure (by norm_num) (by norm_num) (by norm_num)
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_twoPtMeasure (by norm_num) (by norm_num) (by norm_num)
  have hQ_dirac : Q = Measure.dirac (1 : ℝ) := by simp [Q, twoPtMeasure]
  have hwd := twoPtMeasure_withDensity_eq (p₀ := 1 / 4) (p₁ := 3 / 4) (q₀ := 0) (q₁ := 1)
    (by norm_num) (by norm_num)
  have hQP : Q ≪ P := by
    rw [show Q = twoPtMeasure 0 1 from rfl, hwd]
    exact withDensity_absolutelyContinuous _ _
  have hχ_val : chiSqDiv Q P = ENNReal.ofReal (1 / 3) := by
    have hcalc := chiSqDiv_twoPtMeasure (p₀ := 1 / 4) (p₁ := 3 / 4) (q₀ := 0) (q₁ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine hcalc.trans ?_; congr 1; norm_num
  have hχ_fin : chiSqDiv Q P ≠ ∞ := by rw [hχ_val]; exact ENNReal.ofReal_ne_top
  have hPQ : P ≠ Q := by
    intro heq
    have h0 := congrArg (fun μ : Measure ℝ ↦ μ {0}) heq
    simp [P, Q, twoPtMeasure] at h0
  have hρ_eq : 1 + (chiSqDiv Q P).toReal = 4 / 3 := by
    rw [hχ_val, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  let ρ : ℝ := 4 / 3
  have hρ : 1 < ρ := by dsimp [ρ]; norm_num
  have hρ_pos : 0 < ρ := by positivity
  let ε : ℝ := 1 / 2
  let ω' : ℕ → ℝ := fun n ↦
    2 * Real.logb ρ n - 2 * Real.logb ρ (Real.logb ρ n) - 1 + 2 * Real.logb ρ (Real.exp 1) - ε
  let k : ℕ → ℕ := fun n ↦ Int.toNat ⌊ω' n⌋
  have hlog_tend : Tendsto (fun n : ℕ ↦ Real.logb ρ n) atTop atTop :=
    (Real.tendsto_logb_atTop hρ).comp tendsto_natCast_atTop_atTop
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.logb ρ (Real.logb ρ n) / Real.logb ρ n)
      atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_logb_div_mul_add_atTop (b := ρ) 1 0 1 one_ne_zero
    simpa [Function.comp_def] using h1.comp hlog_tend
  have hlog_div_nat : Tendsto (fun n : ℕ ↦ 2 * Real.logb ρ n / (n : ℝ)) atTop (nhds 0) := by
    have h1 := (Real.tendsto_pow_logb_div_mul_add_atTop (b := ρ) 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [mul_div_assoc] using h1.const_mul 2
  have hlog_e : Real.logb ρ (Real.exp 1) < 4 := by
    rw [Real.logb_lt_iff_lt_rpow hρ (Real.exp_pos 1)]
    have h3_lt : (3 : ℝ) < ρ ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp [ρ]; norm_num
    exact Real.exp_one_lt_three.trans h3_lt
  have hlog_e_nn : 0 ≤ Real.logb ρ (Real.exp 1) :=
    Real.logb_nonneg hρ (by linarith [Real.exp_one_gt_two])
  have hω_ge_log : ∀ᶠ (n : ℕ) in atTop, (7 / 4 : ℝ) * Real.logb ρ n + 1 ≤ ω' n := by
    have hconst : |-1 + 2 * Real.logb ρ (Real.exp 1) - ε - 1| ≤ (1 / 8 : ℝ) * 64 := by
      rw [abs_le]; constructor <;> dsimp [ε] <;> linarith
    filter_upwards [hlog_tend.eventually_ge_atTop 64,
      hlog_div.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 16)] with n hn64 hdiv
    have hn_log_pos : 0 < Real.logb ρ n := by linarith
    have hll_le : Real.logb ρ (Real.logb ρ n) ≤ (1 / 16 : ℝ) * Real.logb ρ n :=
      (div_le_iff₀ hn_log_pos).mp hdiv
    have hconst_le : |(-1 + 2 * Real.logb ρ (Real.exp 1) - ε - 1 : ℝ)| ≤
        (1 / 8 : ℝ) * Real.logb ρ n := hconst.trans (by linarith)
    have hneg_const := (abs_le.mp hconst_le).1
    dsimp [ω']; linarith
  have hk_props : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n ∧ (k n : ℤ) ≤ ⌊ω' n⌋ ∧
      (7 / 4 : ℝ) * Real.logb ρ n < k n ∧ ω' n - 1 < k n := by
    filter_upwards [hω_ge_log, hlog_tend.eventually_ge_atTop 1,
      hlog_div_nat.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_ge_atTop 16] with n hω_lo hlog1 hdiv_nat hn16
    have hn_pos : (0 : ℝ) < n := by positivity
    have hloglog_nn : 0 ≤ Real.logb ρ (Real.logb ρ n) := Real.logb_nonneg hρ hlog1
    have hfloor_pos : 0 < ⌊ω' n⌋ := Int.floor_pos.mpr (by linarith)
    have hk_eq : (k n : ℤ) = ⌊ω' n⌋ := Int.toNat_of_nonneg hfloor_pos.le
    have hk_real_eq : (k n : ℝ) = (⌊ω' n⌋ : ℝ) := by exact_mod_cast hk_eq
    have hk_gt_ω : ω' n - 1 < k n := by rw [hk_real_eq]; exact Int.sub_one_lt_floor (ω' n)
    have hk_gt : (7 / 4 : ℝ) * Real.logb ρ n < k n := by linarith
    have hk_le_2log : (k n : ℝ) ≤ 2 * Real.logb ρ n + 2 * Real.logb ρ (Real.exp 1) := by
      rw [hk_real_eq]
      refine (Int.floor_le (ω' n)).trans ?_
      dsimp [ω', ε]; linarith
    have h2log_le : 2 * Real.logb ρ n ≤ (n : ℝ) / 2 :=
      ((div_le_iff₀ hn_pos).mp hdiv_nat).trans_eq (by ring)
    have hn16_r : (16 : ℝ) ≤ n := by exact_mod_cast hn16
    have hk_le_n_r : (k n : ℝ) ≤ n := by linarith
    have hk_le_n : k n ≤ n := by exact_mod_cast hk_le_n_r
    exact ⟨by omega, hk_le_n, hk_eq.le, hk_gt, hk_gt_ω⟩
  let r : ℝ := ρ ^ (7 / 4 : ℝ) / (7 / 4 : ℝ)
  have hr_pos : 0 < r := by positivity
  have hr_lt_one : r < 1 := by
    rw [div_lt_one (by norm_num)]
    have hpow4 : (ρ ^ (7 / 4 : ℝ)) ^ (4 : ℕ) < (7 / 4 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast (ρ ^ (7 / 4 : ℝ)) 4, ← Real.rpow_mul hρ_pos.le,
        show (7 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp [ρ]; norm_num
    exact (pow_lt_pow_iff_left₀ (Real.rpow_nonneg hρ_pos.le _) (by norm_num) (by norm_num)).mp hpow4
  have hk_tend : Tendsto k atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun M ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hk_props.and (hlog_tend.eventually_ge_atTop M))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨⟨_, _, _, hk_gt, _⟩, hM⟩ := hN n hn
    exact_mod_cast (by linarith : (M : ℝ) ≤ k n)
  have hr_tend : Tendsto (fun n ↦ r ^ (k n)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one).comp hk_tend
  have hrisk_tend : Tendsto (fun n ↦ testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
      (optimalTest (nullMeasure n P) (altMeasure n (k n) P Q))) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr_tend
      (Eventually.of_forall fun _ ↦ testRisk_nonneg _ _ _) ?_
    filter_upwards [hk_props, hlog_tend.eventually_gt_atTop 1] with n hk_p hlog1
    rcases hk_p with ⟨hk1, hkn, _, hk_gt, hk_gt_ω⟩
    have : IsProbabilityMeasure (altMeasure n (k n) P Q) := isProbabilityMeasure_altMeasure hkn P Q
    let T : (Edge n → ℝ) → Bool := fun x ↦
      decide (∃ S ∈ cliqueSubsets n (k n), ∀ e ∈ cliqueEdges S, x e = 1)
    have hT_meas : Measurable T := measurable_cliqueOnesTest n (k n)
    have hopt_le := testRisk_optimalTest_le (nullMeasure n P) (altMeasure n (k n) P Q) hT_meas
    have htype2 : (altMeasure n (k n) P Q).real {x | T x = false} = 0 := by
      rw [altMeasure_real_apply]
      have hS0 : ∀ S ∈ cliqueSubsets n (k n),
          (plantedMeasureGiven P Q S).real {x | T x = false} = 0 := fun S hS ↦ by
        let μS := plantedMeasureGiven P Q S
        have hsub : {x : Edge n → ℝ | T x = false} ⊆
            ⋃ e ∈ cliqueEdges S, {x : Edge n → ℝ | x e ≠ 1} := fun x hx ↦ by
          by_contra hnot
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists, not_and,
            not_not] at hnot
          have htrue : T x = true := decide_eq_true ⟨S, hS, hnot⟩
          rw [Set.mem_ofPred_eq] at hx
          exact Bool.false_ne_true (hx.symm.trans htrue)
        have hnull : μS (⋃ e ∈ cliqueEdges S, {x : Edge n → ℝ | x e ≠ 1}) = 0 := by
          rw [show (⋃ e ∈ cliqueEdges S, {x : Edge n → ℝ | x e ≠ 1}) =
              ⋃ e : {e : Edge n // e ∈ cliqueEdges S}, {x | x e.1 ≠ 1} by ext x; simp]
          refine measure_iUnion_null fun ⟨e, he⟩ ↦ ?_
          rw [show {x : Edge n → ℝ | x e ≠ 1} = (fun x ↦ x e) ⁻¹' ({(1 : ℝ)}ᶜ) by ext x; simp,
            ← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton 1).compl,
            (hasLaw_eval_plantedMeasureGiven_of_mem P Q he).map_eq, hQ_dirac]
          simp [Measure.dirac_apply']
        have h0 : μS {x | T x = false} = 0 := measure_mono_null hsub hnull
        rw [measureReal_def, h0, ENNReal.toReal_zero]
      rw [Finset.sum_eq_zero hS0, mul_zero]
    have hP1 : P.real {1} = (3 / 4 : ℝ) := by
      rw [measureReal_def]
      simp [P, twoPtMeasure]
      norm_num
    have htype1 : (nullMeasure n P).real {x | T x = true} ≤ r ^ (k n) := by
      have hset : {x : Edge n → ℝ | T x = true} =
          ⋃ S ∈ cliqueSubsets n (k n), {x : Edge n → ℝ | ∀ e ∈ cliqueEdges S, x e = 1} := by
        ext x; simp [T]
      have hS_val : ∀ S ∈ cliqueSubsets n (k n),
          (nullMeasure n P).real {x : Edge n → ℝ | ∀ e ∈ cliqueEdges S, x e = 1} =
            (3 / 4 : ℝ) ^ ((k n).choose 2) := fun S hS ↦ by
        have hpi_eq : {x : Edge n → ℝ | ∀ e ∈ cliqueEdges S, x e = 1} =
            Set.pi Set.univ (fun e ↦ if e ∈ cliqueEdges S then ({1} : Set ℝ) else Set.univ) := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
          constructor <;> intro hx e
          · split_ifs with he
            · exact hx e he
            · trivial
          · intro he; simpa [he] using hx e
        rw [hpi_eq, nullMeasure_real_pi_univ, ← Finset.prod_mul_prod_compl (cliqueEdges S)]
        have h1 : (∏ e ∈ cliqueEdges S,
              P.real (if e ∈ cliqueEdges S then ({1} : Set ℝ) else Set.univ)) =
            (3 / 4 : ℝ) ^ ((k n).choose 2) := by
          calc (∏ e ∈ cliqueEdges S,
                  P.real (if e ∈ cliqueEdges S then ({1} : Set ℝ) else Set.univ))
              = ∏ _e ∈ cliqueEdges S, (3 / 4 : ℝ) :=
                Finset.prod_congr rfl fun e he ↦ by simp [he, hP1]
            _ = (3 / 4 : ℝ) ^ ((k n).choose 2) := by
                rw [Finset.prod_const, card_cliqueEdges, mem_cliqueSubsets.mp hS]
        have h2 : (∏ e ∈ (cliqueEdges S)ᶜ,
              P.real (if e ∈ cliqueEdges S then ({1} : Set ℝ) else Set.univ)) = 1 :=
          Finset.prod_eq_one fun e he ↦ by
            simp only [Finset.mem_compl.mp he, ↓reduceIte, probReal_univ]
        rw [h1, h2, mul_one]
      have hunion_le : (nullMeasure n P).real {x | T x = true} ≤
          (n.choose (k n) : ℝ) * (3 / 4 : ℝ) ^ ((k n).choose 2) := by
        rw [hset]
        have hm := ENNReal.toReal_mono
          (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top (nullMeasure n P) _)
          (measure_biUnion_finset_le (cliqueSubsets n (k n))
            fun S ↦ {x : Edge n → ℝ | ∀ e ∈ cliqueEdges S, x e = 1})
        rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top (nullMeasure n P) _)] at hm
        refine (measureReal_def _ _ ▸ hm).trans_eq ?_
        simp_rw [← measureReal_def, Finset.sum_congr rfl hS_val, Finset.sum_const,
          card_cliqueSubsets, nsmul_eq_mul]
      have hchoose_rpow : (3 / 4 : ℝ) ^ ((k n).choose 2) =
          (ρ ^ (-(((k n : ℝ) - 1) / 2))) ^ (k n) := by
        have h2c : (2 : ℕ) * (k n).choose 2 = k n * (k n - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (k n)).two_dvd]
        have h2cz : (2 : ℤ) * ((k n).choose 2 : ℤ) = (k n : ℤ) * ((k n : ℤ) - 1) := by
          zify [hk1] at h2c; exact h2c
        have hcr : (((k n).choose 2 : ℕ) : ℝ) = (k n : ℝ) * (((k n : ℝ) - 1) / 2) := by
          have : (2 : ℝ) * ((k n).choose 2 : ℝ) = (k n : ℝ) * ((k n : ℝ) - 1) := by
            exact_mod_cast h2cz
          linarith
        rw [show (3 / 4 : ℝ) = ρ⁻¹ by dsimp [ρ]; norm_num, inv_pow, ← Real.rpow_natCast ρ,
          ← Real.rpow_neg hρ_pos.le, hcr, show -((k n : ℝ) * (((k n : ℝ) - 1) / 2)) =
            (-(((k n : ℝ) - 1) / 2)) * (k n : ℝ) by ring,
          Real.rpow_mul hρ_pos.le, Real.rpow_natCast]
      let B : ℝ := Real.exp 1 * (n : ℝ) / (k n : ℝ) * ρ ^ (-(((k n : ℝ) - 1) / 2))
      have hk_pos_r : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
      have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
      have hB_pos : 0 < B := by positivity
      have hlogB_eq : Real.logb ρ B =
          Real.logb ρ (Real.exp 1) + Real.logb ρ n - Real.logb ρ (k n) -
            ((k n : ℝ) - 1) / 2 := by
        dsimp [B]
        rw [Real.logb_mul (by positivity) (by positivity),
          Real.logb_div (by positivity) hk_pos_r.ne',
          Real.logb_mul (Real.exp_pos 1).ne' hn_pos_r.ne', Real.logb_rpow hρ_pos hρ.ne']
        ring
      have hlogk_ge :
          Real.logb ρ (7 / 4 : ℝ) + Real.logb ρ (Real.logb ρ n) ≤ Real.logb ρ (k n) := by
        rw [← Real.logb_mul (by norm_num) (by linarith)]
        exact Real.logb_le_logb_of_le hρ (by positivity) hk_gt.le
      have hlogB_le : Real.logb ρ B ≤ Real.logb ρ r := by
        have hlogr : Real.logb ρ r = 7 / 4 - Real.logb ρ (7 / 4 : ℝ) := by
          dsimp [r]
          rw [Real.logb_div (by positivity) (by norm_num), Real.logb_rpow hρ_pos hρ.ne']
        dsimp [ω', ε] at hk_gt_ω
        linarith
      have hB_le_r : B ≤ r := (Real.logb_le_logb hρ hB_pos hr_pos).mp hlogB_le
      calc (nullMeasure n P).real {x | T x = true}
          ≤ (n.choose (k n) : ℝ) * (3 / 4 : ℝ) ^ ((k n).choose 2) := hunion_le
        _ ≤ (Real.exp 1 * (n : ℝ) / (k n : ℝ)) ^ (k n) *
              (ρ ^ (-(((k n : ℝ) - 1) / 2))) ^ (k n) := by
            rw [hchoose_rpow]
            exact mul_le_mul_of_nonneg_right (choose_le_exp_div_pow hk1) (by positivity)
        _ = B ^ (k n) := by rw [← mul_pow]
        _ ≤ r ^ (k n) := pow_le_pow_left₀ hB_pos.le hB_le_r (k n)
    have hT_le : testRisk (nullMeasure n P) (altMeasure n (k n) P Q) T ≤ r ^ (k n) := by
      rw [testRisk_def, htype2, add_zero]; exact htype1
    exact hopt_le.trans hT_le
  refine ⟨P, Q, ε, k, hP_prob, hQ_prob, hQP, hχ_fin, hPQ, hρ_eq, by dsimp [ε]; norm_num,
    hk_props.mono fun _ ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, ?_, hrisk_tend, fun h1 ↦ ?_⟩
  · filter_upwards [hk_props] with n ⟨_, _, hk_le, _⟩
    simpa only [hρ_eq] using hk_le
  · have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hrisk_tend h1
    norm_num at h01

end ErratumThm34b

/-! ### Erratum 2: Separating Interval, Permutation Counting, and Binomial Tail in Theorem 3.7 -/

section ErratumThm37

/-- Counterexample to the separating-interval existence claim for non-absolutely-continuous
distributions: there exist probability measures `P, Q` on `ℝ` with `¬ Q ≪ P`, yet every
order-connected set (interval) `I` with `P I = 0` also satisfies `Q I = 0` and `Q.real I = 0`. -/
theorem erratum_unknownNonAC_separating_interval :
    ∃ P Q : Measure ℝ, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ ¬ Q ≪ P ∧
      ∀ I : Set ℝ, I.OrdConnected → P I = 0 → Q I = 0 ∧ Q.real I = 0 := by
  let f : ℕ → ℚ := fun m ↦ (Encodable.decode (α := ℚ) m).getD 0
  let P : Measure ℝ := Measure.sum fun m : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) • Measure.dirac (f m : ℝ)
  let Q : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    dsimp [P]
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one, ENNReal.tsum_geometric_add_one]
    rw [ENNReal.one_sub_inv_two, ENNReal.mul_inv_cancel (by simp) (by simp)]
  have hQ_prob : IsProbabilityMeasure Q :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  let ratRange : Set ℝ := Set.range (fun q : ℚ ↦ (q : ℝ))
  have hrat_count : ratRange.Countable := Set.countable_range _
  have hrat_meas : MeasurableSet ratRange := hrat_count.measurableSet
  have hQ_rat : Q ratRange = 0 := by
    rw [show Q = TauCeti.Probability.uniformMeasure 0 1 from rfl,
      TauCeti.Probability.uniformMeasure_apply,
      (hrat_count.mono Set.inter_subset_left).measure_zero volume, mul_zero]
  have hnot_ac : ¬ Q ≪ P := by
    intro hac
    have hP_null : P ratRangeᶜ = 0 := by
      dsimp [P]
      rw [Measure.sum_apply _ hrat_meas.compl]
      refine tsum_eq_zero_iff.mpr fun m ↦ ?_
      have hnot : (f m : ℝ) ∉ ratRangeᶜ := fun h ↦ h ⟨f m, rfl⟩
      simp [Measure.dirac_apply' _ hrat_meas.compl, hnot]
    have hQ_null := hac hP_null
    have hQ1 : Q Set.univ = 0 := by
      rw [← Set.union_compl_self ratRange]
      exact measure_union_null hQ_rat hQ_null
    rw [measure_univ] at hQ1
    exact one_ne_zero hQ1
  refine ⟨P, Q, hP_prob, hQ_prob, hnot_ac, fun I hI hPI ↦ ?_⟩
  have hQI : Q I = 0 := by
    by_cases hsub : I.Subsingleton
    · rw [show Q = TauCeti.Probability.uniformMeasure 0 1 from rfl,
        TauCeti.Probability.uniformMeasure_apply,
        (hsub.countable.mono Set.inter_subset_left).measure_zero volume, mul_zero]
    · exfalso
      rw [Set.not_subsingleton_iff] at hsub
      rcases hsub with ⟨a, ha, b, hb, hab⟩
      have hex_rat : ∃ r : ℚ, (r : ℝ) ∈ I := by
        rcases lt_or_gt_of_ne hab with hlt | hlt
        · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
          exact ⟨r, hI.out ha hb ⟨hr1.le, hr2.le⟩⟩
        · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
          exact ⟨r, hI.out hb ha ⟨hr1.le, hr2.le⟩⟩
      rcases hex_rat with ⟨r, hrI⟩
      let m : ℕ := Encodable.encode r
      have hm_mem : (f m : ℝ) ∈ I := by simpa [f, m, Encodable.encodek] using hrI
      dsimp [P] at hPI
      rw [Measure.sum_apply _ hI.measurableSet] at hPI
      have hterm :=
        (le_tsum (fun j ↦ ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) * Measure.dirac (f j : ℝ) I) m).trans_eq hPI
      have hne0 : ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) * Measure.dirac (f m : ℝ) I ≠ 0 := by
        rw [Measure.dirac_apply' _ hI.measurableSet, Set.indicator_of_mem hm_mem, Pi.one_apply,
          mul_one]
        exact pow_ne_zero _ (by simp)
      exact hne0 (le_antisymm hterm bot_le)
  exact ⟨hQI, by rw [measureReal_def, hQI, ENNReal.toReal_zero]⟩

private lemma card_perm_preimage_subset_eq {α : Type*} [Fintype α] [DecidableEq α]
    (C M : Finset α) {m : ℕ} (hM : M.card = m) :
    (Finset.univ.filter (fun π : Equiv.Perm α ↦ ∀ e, π e ∈ M → e ∈ C)).card =
      C.card.choose m * (m ! * (Fintype.card α - m)!) := by
  classical
  let preM : Equiv.Perm α → Finset α := fun π ↦ Finset.univ.filter (fun e ↦ π e ∈ M)
  have hpreM_card : ∀ π : Equiv.Perm α, (preM π).card = m := fun π ↦ by
    have hbij : (preM π).card = M.card :=
      Finset.card_bij (fun e _ ↦ π e) (fun _ he ↦ (Finset.mem_filter.mp he).2)
        (fun _ _ _ _ h ↦ π.injective h)
        (fun y hy ↦ ⟨π.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩,
          π.apply_symm_apply y⟩)
    exact hbij.trans hM
  have hfilter_eq : Finset.univ.filter (fun π : Equiv.Perm α ↦ ∀ e, π e ∈ M → e ∈ C) =
      (C.powersetCard m).biUnion
        fun A ↦ Finset.univ.filter (fun π : Equiv.Perm α ↦ preM π = A) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, preM]
    constructor
    · intro h
      refine ⟨Finset.univ.filter (fun e ↦ π e ∈ M), ⟨fun e he ↦ h e (Finset.mem_filter.mp he).2,
        hpreM_card π⟩, rfl⟩
    · rintro ⟨A, ⟨hAC, _⟩, hAeq⟩ e he
      have heA : e ∈ A := by
        rw [← hAeq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      exact hAC heA
  have hdisj : (C.powersetCard m : Set (Finset α)).PairwiseDisjoint
      (fun A ↦ Finset.univ.filter (fun π : Equiv.Perm α ↦ preM π = A)) := fun A _ B _ hAB ↦
    Finset.disjoint_left.mpr fun π hA hB ↦ hAB (by
      have h1 := (Finset.mem_filter.mp hA).2
      have h2 := (Finset.mem_filter.mp hB).2
      exact h1.symm.trans h2)
  have hfiber : ∀ A ∈ C.powersetCard m,
      (Finset.univ.filter (fun π : Equiv.Perm α ↦ preM π = A)).card =
        m ! * (Fintype.card α - m)! := fun A hA ↦ by
    have hAc : A.card = m := (Finset.mem_powersetCard.mp hA).2
    let ePerm : {π : Equiv.Perm α // preM π = A} ≃
        (↥A ≃ ↥M) × (↥(Aᶜ : Finset α) ≃ ↥(Mᶜ : Finset α)) :=
      { toFun := fun ⟨π, hπ⟩ ↦
          let hiff : ∀ x : α, x ∈ A ↔ π x ∈ M := fun x ↦ by
            rw [← hπ]; simp [preM]
          ({ toFun := fun a ↦ ⟨π a.1, (hiff a.1).mp a.2⟩
             invFun := fun y ↦ ⟨π.symm y.1, (hiff (π.symm y.1)).mpr (by simp)⟩
             left_inv := fun a ↦ Subtype.ext (π.symm_apply_apply a.1)
             right_inv := fun y ↦ Subtype.ext (π.apply_symm_apply y.1) },
           { toFun := fun a ↦ ⟨π a.1, Finset.mem_compl.mpr fun hy ↦
               Finset.mem_compl.mp a.2 ((hiff a.1).mpr hy)⟩
             invFun := fun y ↦ ⟨π.symm y.1, Finset.mem_compl.mpr fun hx ↦
               Finset.mem_compl.mp y.2 (by simpa using (hiff (π.symm y.1)).mp hx)⟩
             left_inv := fun a ↦ Subtype.ext (π.symm_apply_apply a.1)
             right_inv := fun y ↦ Subtype.ext (π.apply_symm_apply y.1) })
        invFun := fun ⟨σ₁, σ₂⟩ ↦
          let f : α → α := fun x ↦ if hx : x ∈ A then (σ₁ ⟨x, hx⟩).1 else
            (σ₂ ⟨x, Finset.mem_compl.mpr hx⟩).1
          let g : α → α := fun y ↦ if hy : y ∈ M then (σ₁.symm ⟨y, hy⟩).1 else
            (σ₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
          have hleft : Function.LeftInverse g f := fun x ↦ by
            by_cases hx : x ∈ A
            · have hy : f x ∈ M := by dsimp [f]; rw [dite_eq_left hx]; exact (σ₁ ⟨x, hx⟩).2
              dsimp [g]; rw [dite_eq_left hy]
              have hval : (⟨f x, hy⟩ : ↥M) = σ₁ ⟨x, hx⟩ :=
                Subtype.ext (by dsimp [f]; rw [dite_eq_left hx])
              rw [hval, σ₁.symm_apply_apply]
            · have hy : f x ∉ M := by
                dsimp [f]; rw [dite_eq_right hx]
                exact Finset.mem_compl.mp (σ₂ ⟨x, Finset.mem_compl.mpr hx⟩).2
              dsimp [g]; rw [dite_eq_right hy]
              have hval : (⟨f x, Finset.mem_compl.mpr hy⟩ : ↥(Mᶜ : Finset α)) =
                  σ₂ ⟨x, Finset.mem_compl.mpr hx⟩ :=
                Subtype.ext (by dsimp [f]; rw [dite_eq_right hx])
              rw [hval, σ₂.symm_apply_apply]
          have hright : Function.RightInverse g f := fun y ↦ by
            by_cases hy : y ∈ M
            · have hx : g y ∈ A := by dsimp [g]; rw [dite_eq_left hy]; exact (σ₁.symm ⟨y, hy⟩).2
              dsimp [f]; rw [dite_eq_left hx]
              have hval : (⟨g y, hx⟩ : ↥A) = σ₁.symm ⟨y, hy⟩ :=
                Subtype.ext (by dsimp [g]; rw [dite_eq_left hy])
              rw [hval, σ₁.apply_symm_apply]
            · have hx : g y ∉ A := by
                dsimp [g]; rw [dite_eq_right hy]
                exact Finset.mem_compl.mp (σ₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
              dsimp [f]; rw [dite_eq_right hx]
              have hval : (⟨g y, Finset.mem_compl.mpr hx⟩ : ↥(Aᶜ : Finset α)) =
                  σ₂.symm ⟨y, Finset.mem_compl.mpr hy⟩ :=
                Subtype.ext (by dsimp [g]; rw [dite_eq_right hy])
              rw [hval, σ₂.apply_symm_apply]
          ⟨⟨f, g, hleft, hright⟩, by
            ext x
            simp only [preM, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk, f]
            by_cases hx : x ∈ A
            · simp [hx, (σ₁ ⟨x, hx⟩).2]
            · simp [hx, Finset.mem_compl.mp (σ₂ ⟨x, Finset.mem_compl.mpr hx⟩).2]⟩
        left_inv := fun ⟨π, hπ⟩ ↦ by
          refine Subtype.ext (Equiv.ext fun x ↦ ?_)
          by_cases hx : x ∈ A <;> simp
        right_inv := fun ⟨σ₁, σ₂⟩ ↦ by
          refine Prod.ext (Equiv.ext fun a ↦ Subtype.ext ?_) (Equiv.ext fun a ↦ Subtype.ext ?_)
          · simp
          · simp [Finset.mem_compl.mp a.2] }
    have he1 : Fintype.card (↥A ≃ ↥M) = m ! := by
      have heq : ↥A ≃ ↥M := Fintype.equivOfCardEq (by simp [hAc, hM])
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl ↥A) heq.symm), Fintype.card_perm]
      simp [hAc]
    have he2 : Fintype.card (↥(Aᶜ : Finset α) ≃ ↥(Mᶜ : Finset α)) = (Fintype.card α - m)! := by
      have hcA : Fintype.card (↥(Aᶜ : Finset α)) = Fintype.card α - m := by
        rw [Fintype.card_coe, Finset.card_compl, hAc]
      have hcM : Fintype.card (↥(Mᶜ : Finset α)) = Fintype.card α - m := by
        rw [Fintype.card_coe, Finset.card_compl, hM]
      have heq : ↥(Aᶜ : Finset α) ≃ ↥(Mᶜ : Finset α) := Fintype.equivOfCardEq (hcA.trans hcM.symm)
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) heq.symm), Fintype.card_perm, hcA]
    have hsub : {π : Equiv.Perm α // π ∈ Finset.univ.filter fun π : Equiv.Perm α ↦ preM π = A} ≃
        {π : Equiv.Perm α // preM π = A} :=
      Equiv.subtypeEquivRight fun _ ↦ by simp
    rw [← Fintype.card_coe, Fintype.card_congr (hsub.trans ePerm), Fintype.card_prod, he1, he2]
  rw [hfilter_eq, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfiber, Finset.sum_const,
    Finset.card_powersetCard, smul_eq_mul]

/-- Counterexample showing that the un-weighted permutation-counting formula omits the factor
`(k.choose 2).choose m` counting `m`-edge subsets of `cliqueEdges S`: at `n = 6`, `k = 4`, `m = 4`,
the exact proportion of permutations `π` of `Edge 6` mapping a `4`-edge set `M` into
`cliqueEdges S` is `15 / 1365 = 1 / 91`, strictly exceeding `((15 - 4)! * 4!) / 15! = 1 / 1365`. -/
theorem erratum_perm_counting_counterexample :
    ∃ (S : Finset (Fin 6)) (M : Finset (Edge 6)),
      S ∈ cliqueSubsets 6 4 ∧ M.card = 4 ∧
      ((Finset.univ.filter (fun π : Equiv.Perm (Edge 6) ↦
          4 ≤ ((cliqueEdges S).filter (fun e ↦ π e ∈ M)).card ∧
          ∀ e ∉ cliqueEdges S, π e ∉ M)).card : ℝ) /
        (Fintype.card (Equiv.Perm (Edge 6)) : ℝ) = (15 : ℝ) / 1365 ∧
      ((15 - 4)! * 4! : ℝ) / (15! : ℝ) <
        ((Finset.univ.filter (fun π : Equiv.Perm (Edge 6) ↦
          4 ≤ ((cliqueEdges S).filter (fun e ↦ π e ∈ M)).card ∧
          ∀ e ∉ cliqueEdges S, π e ∉ M)).card : ℝ) /
        (Fintype.card (Equiv.Perm (Edge 6)) : ℝ) := by
  let S : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 ↦ i.val < 4)
  have hS_card : S.card = 4 := by decide
  have hS_mem : S ∈ cliqueSubsets 6 4 := mem_cliqueSubsets.mpr hS_card
  have h4_le_edge : 4 ≤ (Finset.univ : Finset (Edge 6)).card := by
    rw [Finset.card_univ, card_edge]; decide
  obtain ⟨M, _, hM_card⟩ := Finset.exists_subset_card_eq h4_le_edge
  have hC_card : (cliqueEdges S).card = 6 := by
    rw [card_cliqueEdges, hS_card]; decide
  have hfilter_eq : Finset.univ.filter (fun π : Equiv.Perm (Edge 6) ↦
        4 ≤ ((cliqueEdges S).filter (fun e ↦ π e ∈ M)).card ∧ ∀ e ∉ cliqueEdges S, π e ∉ M) =
      Finset.univ.filter (fun π : Equiv.Perm (Edge 6) ↦ ∀ e, π e ∈ M → e ∈ cliqueEdges S) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨_, hout⟩ e heM
      by_contra heC
      exact hout e heC heM
    · intro h
      refine ⟨?_, fun e heC heM ↦ heC (h e heM)⟩
      have heq_f : (cliqueEdges S).filter (fun e ↦ π e ∈ M) =
          Finset.univ.filter (fun e ↦ π e ∈ M) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨h e hm, hm⟩⟩
      have hcard_f : (Finset.univ.filter (fun e ↦ π e ∈ M)).card = M.card :=
        Finset.card_bij (fun e _ ↦ π e) (fun _ he ↦ (Finset.mem_filter.mp he).2)
          (fun _ _ _ _ heq ↦ π.injective heq)
          (fun y hy ↦ ⟨π.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩,
            π.apply_symm_apply y⟩)
      rw [heq_f, hcard_f, hM_card]
  have hcount := card_perm_preimage_subset_eq (cliqueEdges S) M hM_card
  have hcard_perm : Fintype.card (Equiv.Perm (Edge 6)) = 15! := by
    rw [Fintype.card_perm, card_edge]; simp [Nat.choose]
  have hnum_eq : (Finset.univ.filter (fun π : Equiv.Perm (Edge 6) ↦
      ∀ e, π e ∈ M → e ∈ cliqueEdges S)).card = 15 * (4! * (15 - 4)!) := by
    rw [hcount, hC_card, card_edge]
    norm_num [Nat.choose]
  have h15_nat : 15! = 1365 * (4! * (15 - 4)!) := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show 4 ≤ 15 by norm_num)
    have hch : Nat.choose 15 4 = 1365 := by decide
    rw [hch] at hc; linarith
  have hratio : ((Finset.univ.filter (fun π : Equiv.Perm (Edge 6) ↦
        4 ≤ ((cliqueEdges S).filter (fun e ↦ π e ∈ M)).card ∧
        ∀ e ∉ cliqueEdges S, π e ∉ M)).card : ℝ) /
      (Fintype.card (Equiv.Perm (Edge 6)) : ℝ) = (15 : ℝ) / 1365 := by
    rw [hfilter_eq, hnum_eq, hcard_perm]
    have h15 : (15! : ℝ) = (1365 : ℝ) * ((4! * (15 - 4)! : ℕ) : ℝ) := by exact_mod_cast h15_nat
    have hpos : ((4! * (15 - 4)! : ℕ) : ℝ) ≠ 0 := by positivity
    rw [h15]
    push_cast
    field_simp
  have hlt : ((15 - 4)! * 4! : ℝ) / (15! : ℝ) < (15 : ℝ) / 1365 := by
    have h15_nat' : 15! = 1365 * ((15 - 4)! * 4!) := by linarith [h15_nat]
    have h15 : (15! : ℝ) = (1365 : ℝ) * (((15 - 4)! * 4! : ℕ) : ℝ) := by exact_mod_cast h15_nat'
    have hpos : (((15 - 4)! * 4! : ℕ) : ℝ) ≠ 0 := by positivity
    have hlhs_cast : (((15 - 4)! * 4! : ℕ) : ℝ) / (15! : ℝ) = (1 : ℝ) / 1365 := by
      rw [h15, mul_comm (1365 : ℝ), ← div_div, div_self hpos]
    have hlhs : ((15 - 4)! * 4! : ℝ) / (15! : ℝ) = (1 : ℝ) / 1365 := by
      simpa only [Nat.cast_mul] using hlhs_cast
    rw [hlhs]; norm_num
  exact ⟨S, M, hS_mem, hM_card, hratio, (by rw [hratio]; exact hlt)⟩

/-- Counterexample to the `Bin(k.choose 2, 1 / k) < k` Chernoff lower-tail bound:
for `k = 4`, `(binomial 6 (1/4)).real {m | m < 4} = 1971 / 2048 > exp(-3/4 * (1 - 8/3)^2)`,
and for every `k ≥ 1`, `(binomial (k.choose 2) (1/k)).real {m | m < k} > 1 / 2`, converging to
`1` rather than `0` as `k → ∞`. -/
theorem erratum_binomial_lower_tail_counterexample :
    (binomial (Nat.choose 4 2) ⟨4⁻¹, by norm_num, by norm_num⟩).real {m : ℕ | m < 4} =
        (1971 : ℝ) / 2048 ∧
      Real.exp (-(((4 : ℝ) - 1) / 4) * (1 - 2 * 4 / ((4 : ℝ) - 1)) ^ 2) <
        (binomial (Nat.choose 4 2) ⟨4⁻¹, by norm_num, by norm_num⟩).real {m : ℕ | m < 4} ∧
      (∀ (k : ℕ) (hk : 1 ≤ k),
        (1 / 2 : ℝ) <
          (binomial (k.choose 2)
            ⟨(k : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg k),
              inv_le_one_of_one_le₀ (by exact_mod_cast hk)⟩).real {m : ℕ | m < k}) ∧
      Tendsto (fun k : ℕ ↦
        (binomial (k.choose 2)
          ⟨(k : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg k),
            if hk : 1 ≤ k then inv_le_one_of_one_le₀ (by exact_mod_cast hk)
            else by simp [show k = 0 by omega]⟩).real {m : ℕ | m < k}) atTop (nhds 1) := by
  let p4 : unitInterval := ⟨4⁻¹, by norm_num, by norm_num⟩
  have hk4_val : (binomial (Nat.choose 4 2) p4).real {m : ℕ | m < 4} = (1971 : ℝ) / 2048 := by
    have h_eq : ({m : ℕ | m < 4} : Set ℕ) = ⋃ m ∈ Finset.range 4, ({m} : Set ℕ) := by
      ext m; simp
    have hdisj : (Finset.range 4 : Set ℕ).PairwiseDisjoint fun m ↦ ({m} : Set ℕ) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
    have hsum_meas : (binomial 6 p4).real ({m : ℕ | m < 4} : Set ℕ) =
        ∑ m ∈ Finset.range 4, (binomial 6 p4).real {m} := by
      rw [h_eq, measureReal_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _]
    rw [show Nat.choose 4 2 = 6 by decide, hsum_meas]
    simp_rw [binomial_real_singleton]
    norm_num [p4, Finset.sum_range_succ, Nat.choose]
  have hk4_gt :
      Real.exp (-(((4 : ℝ) - 1) / 4) * (1 - 2 * 4 / ((4 : ℝ) - 1)) ^ 2) < (1971 : ℝ) / 2048 := by
    have hexp_le : Real.exp (-(((4 : ℝ) - 1) / 4) * (1 - 2 * 4 / ((4 : ℝ) - 1)) ^ 2) <
        Real.exp (-1) := by
      apply Real.exp_lt_exp.mpr
      norm_num
    exact hexp_le.trans (Real.exp_neg_one_lt_half.trans (by norm_num))
  have hge_half : ∀ (k : ℕ) (hk : 1 ≤ k),
      (1 / 2 : ℝ) <
        (binomial (k.choose 2)
          ⟨(k : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg k),
            inv_le_one_of_one_le₀ (by exact_mod_cast hk)⟩).real {m : ℕ | m < k} := by
    intro k hk
    let pk : unitInterval := ⟨(k : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg k),
      inv_le_one_of_one_le₀ (by exact_mod_cast hk)⟩
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [show (1 : ℕ).choose 2 = 0 by decide, binomial_zero]
      simp [measureReal_def, Measure.dirac_apply']
      norm_num
    · have hk_pos : (0 : ℝ) < k := by positivity
      have hcast_law : HasLaw (id : ℝ → ℝ) Bin(ℝ, k.choose 2, pk) Bin(ℝ, k.choose 2, pk) :=
        HasLaw.id
      have hmean : ∫ x : ℝ, id x ∂Bin(ℝ, k.choose 2, pk) = ((k : ℝ) - 1) / 2 := by
        rw [integral_of_hasLaw_binomial hcast_law]
        have h2c : (2 : ℕ) * k.choose 2 = k * (k - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
        have h2cz : (2 : ℤ) * (k.choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
          zify [hk] at h2c; exact h2c
        have hcr : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
          have : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by exact_mod_cast h2cz
          linarith
        change (pk : ℝ) * (k.choose 2 : ℝ) = ((k : ℝ) - 1) / 2
        rw [hcr]
        dsimp [pk]
        field_simp [hk_pos.ne']
      have hnonneg : ∀ᵐ x : ℝ ∂Bin(ℝ, k.choose 2, pk), 0 ≤ id x := by
        change ∀ᵐ x : ℝ ∂Measure.map (Nat.cast : ℕ → ℝ) (binomial (k.choose 2) pk), 0 ≤ x
        rw [ae_map_iff measurable_from_top.aemeasurable measurableSet_Ici]
        exact Eventually.of_forall fun m ↦ Nat.cast_nonneg m
      have hmarkov := mul_meas_ge_le_integral_of_nonneg hnonneg
        (integrable_map_cast_binomial (id : ℝ → ℝ)) (k : ℝ)
      rw [hmean] at hmarkov
      have hlt_half : Bin(ℝ, k.choose 2, pk).real {x : ℝ | (k : ℝ) ≤ id x} < 1 / 2 := by
        rw [← mul_lt_mul_iff_right₀ hk_pos]
        exact hmarkov.trans_lt (by linarith)
      have hcompl_eq : {m : ℕ | k ≤ m} =
          (Nat.cast : ℕ → ℝ) ⁻¹' {x : ℝ | (k : ℝ) ≤ x} := by ext m; simp
      have hge_real_eq : Bin(k.choose 2, pk).real {m : ℕ | k ≤ m} =
          Bin(ℝ, k.choose 2, pk).real {x : ℝ | (k : ℝ) ≤ id x} := by
        have hs_meas : MeasurableSet {x : ℝ | (k : ℝ) ≤ x} := measurableSet_Ici
        change Bin(k.choose 2, pk).real {m : ℕ | k ≤ m} =
          (Measure.map (Nat.cast : ℕ → ℝ) (binomial (k.choose 2) pk)).real {x : ℝ | (k : ℝ) ≤ x}
        rw [map_measureReal_apply measurable_from_top hs_meas, hcompl_eq]
      have hcompl_set : ({m : ℕ | m < k} : Set ℕ) = ({m : ℕ | k ≤ m} : Set ℕ)ᶜ := by
        ext m; simp
      rw [hcompl_set, probReal_compl_eq_one_sub (by measurability), hge_real_eq]
      linarith
  have htend_one : Tendsto (fun k : ℕ ↦
      (binomial (k.choose 2)
        ⟨(k : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg k),
          if hk : 1 ≤ k then inv_le_one_of_one_le₀ (by exact_mod_cast hk)
          else by simp [show k = 0 by omega]⟩).real {m : ℕ | m < k}) atTop (nhds 1) := by
    have hbound_tend : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 2 / (k : ℝ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbound_tend tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    filter_upwards [eventually_ge_atTop 2] with k hk2
    have hk1 : 1 ≤ k := by omega
    let pk : unitInterval := ⟨(k : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg k),
      if hk : 1 ≤ k then inv_le_one_of_one_le₀ (by exact_mod_cast hk)
      else by simp [show k = 0 by omega]⟩
    have hk_pos : (0 : ℝ) < k := by positivity
    have h2c : (2 : ℕ) * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    have h2cz : (2 : ℤ) * (k.choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
      zify [hk1] at h2c; exact h2c
    have hcr : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      have : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by exact_mod_cast h2cz
      linarith
    have hmean : ∫ x : ℝ, x ∂Bin(ℝ, k.choose 2, pk) = ((k : ℝ) - 1) / 2 := by
      rw [show (fun x : ℝ ↦ x) = id from rfl,
        integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, k.choose 2, pk)))]
      rw [hcr]; dsimp [pk]; field_simp [hk_pos.ne']
    have hvar : Var[id; Bin(ℝ, k.choose 2, pk)] ≤ (k : ℝ) / 2 := by
      rw [TauCeti.Probability.variance_id_map_cast_binomial]
      rw [hcr]; dsimp [pk]
      have h1_sub_le : 1 - (k : ℝ)⁻¹ ≤ 1 := by linarith [inv_nonneg.mpr hk_pos.le]
      have hk_sub_nn : 0 ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        linarith
      have hmul : (k : ℝ)⁻¹ * (1 - (k : ℝ)⁻¹) * ((k : ℝ) * ((k : ℝ) - 1) / 2) ≤
          (k : ℝ)⁻¹ * 1 * ((k : ℝ) * (k : ℝ) / 2) := by
        gcongr
        linarith
      refine hmul.trans_eq ?_
      field_simp [hk_pos.ne']
    have hmem2 : MemLp (id : ℝ → ℝ) 2 Bin(ℝ, k.choose 2, pk) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (integrable_map_cast_binomial _)
    let εk : ℝ := ((k : ℝ) + 1) / 2
    have hεk_pos : 0 < εk := by positivity
    have hcheb := meas_ge_le_variance_div_sq hmem2 hεk_pos
    have hcheb_real : Bin(ℝ, k.choose 2, pk).real
        {x : ℝ | εk ≤ |x - ∫ y, y ∂Bin(ℝ, k.choose 2, pk)|} ≤
        Var[id; Bin(ℝ, k.choose 2, pk)] / εk ^ 2 := by
      rw [measureReal_def]
      have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hm
    have hsub_ge : {x : ℝ | (k : ℝ) ≤ x} ⊆
        {x : ℝ | εk ≤ |x - ∫ y, y ∂Bin(ℝ, k.choose 2, pk)|} := fun x hx ↦ by
      rw [Set.mem_ofPred_eq] at hx ⊢
      rw [hmean]
      exact (by dsimp [εk]; linarith : εk ≤ x - ((k : ℝ) - 1) / 2).trans (le_abs_self _)
    have hvar_div : Var[id; Bin(ℝ, k.choose 2, pk)] / εk ^ 2 ≤ 2 / (k : ℝ) := by
      calc Var[id; Bin(ℝ, k.choose 2, pk)] / εk ^ 2
          ≤ ((k : ℝ) / 2) / (((k : ℝ) + 1) / 2) ^ 2 := by gcongr
        _ = 2 * (k : ℝ) / ((k : ℝ) + 1) ^ 2 := by field_simp
        _ ≤ 2 * (k : ℝ) / (k : ℝ) ^ 2 := by gcongr; linarith
        _ = 2 / (k : ℝ) := by rw [sq]; field_simp [hk_pos.ne']
    have hge_le : Bin(k.choose 2, pk).real {m : ℕ | k ≤ m} ≤ 2 / (k : ℝ) := by
      have hcompl_eq : {m : ℕ | k ≤ m} = (Nat.cast : ℕ → ℝ) ⁻¹' {x : ℝ | (k : ℝ) ≤ x} := by
        ext m; simp
      have hs_meas : MeasurableSet {x : ℝ | (k : ℝ) ≤ x} := measurableSet_Ici
      rw [hcompl_eq, ← map_measureReal_apply measurable_from_top hs_meas]
      exact (measureReal_mono hsub_ge).trans (hcheb_real.trans hvar_div)
    have hcompl_set : ({m : ℕ | m < k} : Set ℕ) = ({m : ℕ | k ≤ m} : Set ℕ)ᶜ := by ext m; simp
    rw [hcompl_set, probReal_compl_eq_one_sub (by measurability)]
    linarith
  exact ⟨hk4_val, hk4_val ▸ hk4_gt, hge_half, htend_one⟩

end ErratumThm37

/-! ### Erratum 3: Missing Density Factor in Appendix A.2 Chi-Squared Definition -/

section ErratumAppendixA2

/-- Counterexample showing that the un-weighted integral `∫ (q x / p x - 1)^2 ∂μ` (omitting the
density factor `p x`) depends on the dominating measure `μ`, disagrees with the canonical Pearson
`χ²`-divergence `chiSqDiv Q P`, and violates `klDiv Q P ≤ log (1 + χ²(Q‖P)) ≤ χ²(Q‖P)`:
for `P = (1/2) δ₀ + (1/2) δ₁`, `Q = (1/4) δ₀ + (3/4) δ₁`, dominating measure
`μ = (1/10)(δ₀ + δ₁)`, and densities `p, q` with respect to `μ`, the un-weighted integral equals
`1 / 20`, whereas `(chiSqDiv Q P).toReal = 1 / 4` and `1 / 20 < (klDiv Q P).toReal`. -/
theorem erratum_chisq_defn_discrepancy :
    ∃ (P Q μ : Measure ℝ) (p q : ℝ → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ IsFiniteMeasure μ ∧ Q ≪ P ∧
        Measurable p ∧ Measurable q ∧ (∀ x, 0 ≤ p x) ∧ (∀ x, 0 ≤ q x) ∧
        P = μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) ∧
        Q = μ.withDensity (fun x ↦ ENNReal.ofReal (q x)) ∧
        (∫ x, (q x / p x - 1) ^ 2 ∂μ) = (1 : ℝ) / 20 ∧
        chiSqDiv Q P ≠ ∞ ∧ (chiSqDiv Q P).toReal = (1 : ℝ) / 4 ∧
        klDiv Q P ≠ ∞ ∧ (1 : ℝ) / 20 < (klDiv Q P).toReal := by
  let P : Measure ℝ := twoPtMeasure (1 / 2) (1 / 2)
  let Q : Measure ℝ := twoPtMeasure (1 / 4) (3 / 4)
  let μ : Measure ℝ := twoPtMeasure (1 / 10) (1 / 10)
  let p : ℝ → ℝ := fun x ↦ if x = 0 then 5 else if x = 1 then 5 else 0
  let q : ℝ → ℝ := fun x ↦ if x = 0 then 5 / 2 else if x = 1 then 15 / 2 else 0
  have hP_prob : IsProbabilityMeasure P :=
    isProbabilityMeasure_twoPtMeasure (by norm_num) (by norm_num) (by norm_num)
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_twoPtMeasure (by norm_num) (by norm_num) (by norm_num)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, twoPtMeasure]⟩
  have hp_meas : Measurable p :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const)
  have hq_meas : Measurable q :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const)
  have hp_nn : ∀ x, 0 ≤ p x := fun x ↦ by dsimp [p]; split_ifs <;> norm_num
  have hq_nn : ∀ x, 0 ≤ q x := fun x ↦ by dsimp [q]; split_ifs <;> norm_num
  have hP_wd : P = μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
    have h := twoPtMeasure_withDensity_eq (p₀ := 1 / 10) (p₁ := 1 / 10) (q₀ := 1 / 2) (q₁ := 1 / 2)
      (by norm_num) (by norm_num)
    refine h.trans ?_
    congr 1; funext x; dsimp [p]
    split_ifs <;> norm_num
  have hQ_wd : Q = μ.withDensity (fun x ↦ ENNReal.ofReal (q x)) := by
    have h := twoPtMeasure_withDensity_eq (p₀ := 1 / 10) (p₁ := 1 / 10) (q₀ := 1 / 4) (q₁ := 3 / 4)
      (by norm_num) (by norm_num)
    refine h.trans ?_
    congr 1; funext x; dsimp [q]
    split_ifs <;> norm_num
  have hwd_QP := twoPtMeasure_withDensity_eq (p₀ := 1 / 2) (p₁ := 1 / 2) (q₀ := 1 / 4) (q₁ := 3 / 4)
    (by norm_num) (by norm_num)
  have hQP : Q ≪ P := by
    rw [show Q = twoPtMeasure (1 / 4) (3 / 4) from rfl, hwd_QP]
    exact withDensity_absolutelyContinuous _ _
  have hbad_int : (∫ x, (q x / p x - 1) ^ 2 ∂μ) = (1 : ℝ) / 20 := by
    rw [show μ = twoPtMeasure (1 / 10) (1 / 10) from rfl,
      integral_twoPtMeasure (by norm_num) (by norm_num)]
    dsimp [p, q]
    norm_num
  have hχ_eq : chiSqDiv Q P = ENNReal.ofReal (1 / 4) := by
    have hcalc := chiSqDiv_twoPtMeasure (p₀ := 1 / 2) (p₁ := 1 / 2) (q₀ := 1 / 4) (q₁ := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine hcalc.trans ?_; congr 1; norm_num
  have hχ_fin : chiSqDiv Q P ≠ ∞ := by rw [hχ_eq]; exact ENNReal.ofReal_ne_top
  have hχ_real : (chiSqDiv Q P).toReal = (1 : ℝ) / 4 := by
    rw [hχ_eq, ENNReal.toReal_ofReal (by norm_num)]
  have hkl_fin : klDiv Q P ≠ ∞ := ne_top_of_le_ne_top hχ_fin (klDiv_le_chiSqDiv Q P)
  have hkl_val : (klDiv Q P).toReal = (3 * Real.log 3 - 4 * Real.log 2) / 4 := by
    let f : ℝ → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (if x = 0 then (1 / 4 : ℝ) / (1 / 2)
        else if x = 1 then (3 / 4 : ℝ) / (1 / 2) else 0)
    have hf_meas : Measurable f :=
      (Measurable.ite (measurableSet_singleton 0) measurable_const
        (Measurable.ite (measurableSet_singleton 1) measurable_const
          measurable_const)).ennreal_ofReal
    have hrnP : Q.rnDeriv P =ᵐ[P] f := by
      change (twoPtMeasure (1 / 4) (3 / 4)).rnDeriv P =ᵐ[P] f
      rw [hwd_QP]
      exact Measure.rnDeriv_withDensity P hf_meas
    have hrnQ : Q.rnDeriv P =ᵐ[Q] f := hQP hrnP
    rw [toReal_klDiv_of_measure_eq hQP (by simp [measure_univ])]
    have hcongr : (fun x ↦ llr Q P x) =ᵐ[Q] fun x ↦ Real.log (f x).toReal :=
      hrnQ.mono fun x hx ↦ by simp [llr_def, hx]
    rw [integral_congr_ae hcongr, show Q = twoPtMeasure (1 / 4) (3 / 4) from rfl,
      integral_twoPtMeasure (by norm_num) (by norm_num)]
    have hf0 : (f 0).toReal = 1 / 2 := by
      dsimp [f]; rw [ite_eq_left rfl, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    have hf1 : (f 1).toReal = 3 / 2 := by
      dsimp [f]
      rw [ite_eq_right (by norm_num), ite_eq_left rfl, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [hf0, hf1, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub,
      Real.log_div (by norm_num) two_ne_zero]
    ring
  have hkl_gt : (1 : ℝ) / 20 < (klDiv Q P).toReal := by
    rw [hkl_val]
    linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]
  exact ⟨P, Q, μ, p, q, hP_prob, hQ_prob, hμ_fin, hQP, hp_meas, hq_meas, hp_nn, hq_nn,
    hP_wd, hQ_wd, hbad_int, hχ_fin, hχ_real, hkl_fin, hkl_gt⟩

end ErratumAppendixA2

end Papers.arxiv_2506_21543
