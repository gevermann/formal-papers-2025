module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Noarov, Riccardo Fogliato, Martin
   Bertran, Aaron Roth, "Stronger Neyman Regret Guarantees for Adaptive Experimental Design",
   arXiv:2502.17427 (v1), https://arxiv.org/abs/2502.17427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17427.AdaptiveDesigns

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conservative Variance Upper Bound and IPW Second-Moment Estimation

Defines the conservative variance bound $\mathrm{VB}_T$ and the Dai et al. (2023) variance
estimator $\widehat{V}_T$ from Section 3.3 and Appendix B of *Stronger Neyman Regret Guarantees
for Adaptive Experimental Design*
(`arXiv:2502.17427v1`), and proves unbiasedness, bias, and MSE bounds for $\widehat{A}_T(1)$ and
$\widehat{A}_T(0)$ under general $h$-clipped adaptive designs.
-/

public section

namespace Papers.arxiv_2502_17427

open MeasureTheory ProbabilityTheory

section VarianceEstimation

/-- Conservative variance upper bound
$\mathrm{VB}_T = \frac{4}{T} \sqrt{S_T(\mathrm{true})^2 \, S_T(\mathrm{false})^2}$. -/
noncomputable def varianceUpperBound (y : ℕ → Bool → ℝ) (T : ℕ) : ℝ :=
  (4 / (T : ℝ)) * Real.sqrt (secondRawMoment y true T * secondRawMoment y false T)

/-- Definitional unfolding of `varianceUpperBound`. -/
lemma varianceUpperBound_def (y : ℕ → Bool → ℝ) (T : ℕ) : varianceUpperBound y T =
    (4 / (T : ℝ)) * Real.sqrt (secondRawMoment y true T * secondRawMoment y false T) := by rfl

/-- Nonnegativity of `varianceUpperBound`. -/
lemma varianceUpperBound_nonneg (y : ℕ → Bool → ℝ) (T : ℕ) : 0 ≤ varianceUpperBound y T := by
  rw [varianceUpperBound_def]; exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

/-- Upper and lower bounds on `varianceUpperBound` under `OutcomeBounds`. -/
lemma varianceUpperBound_bounds {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    {T : ℕ} (hT : 0 < T) : 4 * c ^ 2 / (T : ℝ) ≤ varianceUpperBound y T ∧
      varianceUpperBound y T ≤ 4 * C ^ 2 / (T : ℝ) := by
  rw [varianceUpperBound_def]
  have hlo : c ^ 2 ≤ Real.sqrt (secondRawMoment y true T * secondRawMoment y false T) := by
    have hmul := mul_le_mul (hB.avg_sq_ge T true hT) (hB.avg_sq_ge T false hT) (sq_nonneg c)
      (secondRawMoment_nonneg y true T)
    simpa [Real.sqrt_sq (sq_nonneg c)] using
      Real.sqrt_le_sqrt (show (c ^ 2) ^ 2 ≤ _ by nlinarith)
  have hhi : Real.sqrt (secondRawMoment y true T * secondRawMoment y false T) ≤ C ^ 2 := by
    have hmul := mul_le_mul (hB.secondRawMoment_le true T) (hB.secondRawMoment_le false T)
      (secondRawMoment_nonneg y false T) (sq_nonneg C)
    simpa [Real.sqrt_sq (sq_nonneg C)] using
      Real.sqrt_le_sqrt (show _ ≤ (C ^ 2) ^ 2 by nlinarith)
  have h4T : 0 ≤ 4 / (T : ℝ) := by positivity
  exact ⟨(mul_le_mul_of_nonneg_left hlo h4T).trans_eq' (by ring),
    (mul_le_mul_of_nonneg_left hhi h4T).trans_eq (by ring)⟩

/-- Empirical second-moment estimator for treatment:
$\widehat{A}_T(1) = \frac{1}{T} \sum_{t = 0}^{T - 1} y_t(\mathrm{true})^2 \frac{Z_t}{p_t}$. -/
noncomputable def estSecondRawMomentTrue (y : ℕ → Bool → ℝ) (p : ℕ → ℝ) (Z : ℕ → Bool)
    (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (if Z t then y t true ^ 2 / p t else 0)

/-- Definitional unfolding of `estSecondRawMomentTrue`. -/
lemma estSecondRawMomentTrue_def (y : ℕ → Bool → ℝ) (p : ℕ → ℝ) (Z : ℕ → Bool) (T : ℕ) :
    estSecondRawMomentTrue y p Z T =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (if Z t then y t true ^ 2 / p t else 0) := by rfl

/-- Nonnegativity of `estSecondRawMomentTrue` when probabilities are nonnegative. -/
lemma estSecondRawMomentTrue_nonneg {y : ℕ → Bool → ℝ} {p : ℕ → ℝ} {Z : ℕ → Bool} {T : ℕ}
    (hp : ∀ t, 0 ≤ p t) : 0 ≤ estSecondRawMomentTrue y p Z T := by
  rw [estSecondRawMomentTrue_def]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦
    by split_ifs <;> [exact div_nonneg (sq_nonneg _) (hp t); exact le_rfl])

/-- Empirical second-moment estimator for control:
$\widehat{A}_T(0) = \frac{1}{T} \sum_{t = 0}^{T - 1}
  y_t(\mathrm{false})^2 \frac{1 - Z_t}{1 - p_t}$. -/
noncomputable def estSecondRawMomentFalse (y : ℕ → Bool → ℝ) (p : ℕ → ℝ) (Z : ℕ → Bool)
    (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (if Z t then 0 else y t false ^ 2 / (1 - p t))

/-- Definitional unfolding of `estSecondRawMomentFalse`. -/
lemma estSecondRawMomentFalse_def (y : ℕ → Bool → ℝ) (p : ℕ → ℝ) (Z : ℕ → Bool) (T : ℕ) :
    estSecondRawMomentFalse y p Z T = (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, (if Z t then 0 else y t false ^ 2 / (1 - p t)) := by rfl

/-- Nonnegativity of `estSecondRawMomentFalse` when probabilities are at most `1`. -/
lemma estSecondRawMomentFalse_nonneg {y : ℕ → Bool → ℝ} {p : ℕ → ℝ} {Z : ℕ → Bool} {T : ℕ}
    (hp : ∀ t, p t ≤ 1) : 0 ≤ estSecondRawMomentFalse y p Z T := by
  rw [estSecondRawMomentFalse_def]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦
    by split_ifs <;> [exact le_rfl; exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hp t))])

/-- Variance estimator of Dai et al. (2023):
$\widehat{V}_T = \frac{4}{T} \sqrt{\widehat{A}_T(1) \, \widehat{A}_T(0)}$. -/
noncomputable def ipwVarianceEstimator (y : ℕ → Bool → ℝ) (p : ℕ → ℝ) (Z : ℕ → Bool)
    (T : ℕ) : ℝ :=
  (4 / (T : ℝ)) *
    Real.sqrt (estSecondRawMomentTrue y p Z T * estSecondRawMomentFalse y p Z T)

/-- Definitional unfolding of `ipwVarianceEstimator`. -/
lemma ipwVarianceEstimator_def (y : ℕ → Bool → ℝ) (p : ℕ → ℝ) (Z : ℕ → Bool) (T : ℕ) :
    ipwVarianceEstimator y p Z T = (4 / (T : ℝ)) *
      Real.sqrt (estSecondRawMomentTrue y p Z T * estSecondRawMomentFalse y p Z T) := by rfl

/-- Nonnegativity of `ipwVarianceEstimator`. -/
lemma ipwVarianceEstimator_nonneg (y : ℕ → Bool → ℝ) (p : ℕ → ℝ) (Z : ℕ → Bool) (T : ℕ) :
    0 ≤ ipwVarianceEstimator y p Z T := by
  rw [ipwVarianceEstimator_def]; exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

section PrivateHelpers

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {P : Measure Ω}

private lemma integrable_add_fun {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun ω ↦ f ω + g ω) P := hf.add hg
private lemma integrable_sq_of_bdd [IsProbabilityMeasure P] {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P p Z) {t : ℕ} {f : Ω → ℝ} {M : ℝ}
    (hfm : StronglyMeasurable[ℱ t] f) (hfb : ∀ ω, |f ω| ≤ M) :
    Integrable (fun ω ↦ f ω ^ 2) P := hD.integrable_of_bounded (hfm.pow 2) (B := M ^ 2) fun ω ↦
  (abs_pow _ 2).trans_le (pow_le_pow_left₀ (abs_nonneg _) (hfb ω) 2)
private lemma sq_sq_le {a C : ℝ} (ha0 : 0 ≤ a) (haC : a ≤ C ^ 2) : a ^ 2 ≤ C ^ 4 := by
  have := pow_le_pow_left₀ ha0 haC 2; linarith [show (C ^ 2) ^ 2 = C ^ 4 by ring]
private lemma sum_y_sq_le {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    (b : Bool) (k : ℕ) : ∑ t ∈ Finset.range k, y t b ^ 2 ≤ (k : ℝ) * C ^ 2 :=
  (Finset.sum_le_sum (g := fun _ ↦ C ^ 2) fun t _ ↦ hB.sq_le t b).trans_eq (by simp)
private lemma abs_div_le {a p B H : ℝ} (hp : 0 < p) (ha0 : 0 ≤ a) (haB : a ≤ B)
    (hinv : 1 / p ≤ H) : |a / p| ≤ B * H := by
  rw [abs_div, abs_of_nonneg ha0, abs_of_pos hp, div_eq_mul_inv, ← one_div]
  exact mul_le_mul haB hinv (one_div_nonneg.mpr hp.le) (ha0.trans haB)
private lemma abs_div_mul_le {a p s B H M : ℝ} (hp : 0 < p) (ha0 : 0 ≤ a) (haB : a ≤ B)
    (hinv : 1 / p ≤ H) (hs : |s| ≤ M) : |a * (1 / p) * s| ≤ B * H * M := by
  rw [abs_mul, ← div_eq_mul_one_div]; exact mul_le_mul (abs_div_le hp ha0 haB hinv) hs
    (abs_nonneg _) (mul_nonneg (ha0.trans haB) (le_trans (one_div_nonneg.mpr hp.le) hinv))
private lemma abs_add_sub_sq_le {d t c Md Mt : ℝ} (hd : |d| ≤ Md) (ht : |t| ≤ Mt) :
    |(d + t - c) ^ 2| ≤ (Md + Mt + |c|) ^ 2 :=
  (abs_pow _ 2).trans_le (pow_le_pow_left₀ (abs_nonneg _)
    (by linarith [abs_sub (d + t) c, abs_add_le d t]) 2)
private noncomputable def armProb (p : ℕ → Ω → ℝ) (b : Bool) (t : ℕ) (ω : Ω) : ℝ :=
  if b then p t ω else 1 - p t ω
private lemma armProb_bounds {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool} (hD : IsAdaptiveDesign ℱ P p Z)
    {h : ℝ → ℝ} (hclip : IsClippedDesign h p) (hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1))
    (b : Bool) (t : ℕ) (ω : Ω) :
    0 < armProb p b t ω ∧ 0 ≤ 1 - armProb p b t ω ∧ 1 / armProb p b t ω ≤ h ((t : ℝ) + 1) := by
  cases b <;> [exact ⟨hD.one_sub_prob_pos t ω, by simp [armProb, (hD.prob_pos t ω).le],
      (hD.inv_le_of_clipped hclip hh_pos t ω).2⟩;
    exact ⟨hD.prob_pos t ω, (hD.one_sub_prob_pos t ω).le,
      (hD.inv_le_of_clipped hclip hh_pos t ω).1⟩]
private lemma armProb_sm {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool} (hD : IsAdaptiveDesign ℱ P p Z)
    (b : Bool) (t : ℕ) : StronglyMeasurable[ℱ t] (armProb p b t) := by
  cases b <;> [exact stronglyMeasurable_const.sub (hD.prob_stronglyMeasurable t);
    exact hD.prob_stronglyMeasurable t]
private lemma integrable_armProb_mix [IsProbabilityMeasure P] {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P p Z) (b : Bool) {n : ℕ} {a c : Ω → ℝ} {Ba Bc : ℝ}
    (ha_m : StronglyMeasurable[ℱ n] a) (hc_m : StronglyMeasurable[ℱ n] c)
    (ha_b : ∀ ω, |a ω| ≤ Ba) (hc_b : ∀ ω, |c ω| ≤ Bc) :
    Integrable (fun ω ↦ armProb p b n ω * a ω + (1 - armProb p b n ω) * c ω) P := by
  have hI : ∀ ω, armProb p b n ω ∈ Set.Ioo 0 1 := fun ω ↦ by cases b <;>
    [exact ⟨hD.one_sub_prob_pos n ω, sub_lt_self 1 (hD.prob_pos n ω)⟩; exact hD.prob_mem_Ioo n ω]
  have ha_m' : StronglyMeasurable[ℱ n] (fun ω ↦ armProb p b n ω * a ω) :=
    (armProb_sm hD b n).mul ha_m
  have hc_m' : StronglyMeasurable[ℱ n] (fun ω ↦ (1 - armProb p b n ω) * c ω) :=
    ((stronglyMeasurable_const (b := (1 : ℝ))).sub (armProb_sm hD b n)).mul hc_m
  exact integrable_add_fun
    (hD.integrable_of_bounded ha_m' (B := Ba) fun ω ↦ by
      rw [abs_mul, abs_of_pos (hI ω).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hI ω).2.le).trans (ha_b ω))
    (hD.integrable_of_bounded hc_m' (B := Bc) fun ω ↦ by
      rw [abs_mul, abs_of_pos (sub_pos.mpr (hI ω).2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hI ω).1])).trans (hc_b ω))
private lemma integral_ite_bool [IsProbabilityMeasure P] {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P p Z) {t : ℕ} (b : Bool) {a c : Ω → ℝ}
    (ha : StronglyMeasurable[ℱ t] a) (hc : StronglyMeasurable[ℱ t] c)
    {Ba Bc : ℝ} (ha_b : ∀ ω, |a ω| ≤ Ba) (hc_b : ∀ ω, |c ω| ≤ Bc) :
    ∫ ω, (if Z t ω = b then a ω else c ω) ∂P =
      ∫ ω, (armProb p b t ω * a ω + (1 - armProb p b t ω) * c ω) ∂P := by
  cases b
  · rw [show (fun ω ↦ if Z t ω = false then a ω else c ω) = fun ω ↦ if Z t ω then c ω else a ω
      by ext ω; cases Z t ω <;> simp, hD.integral_ite_treatment hc ha hc_b ha_b]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [armProb]; ring)
  · rw [show (fun ω ↦ if Z t ω = true then a ω else c ω) = fun ω ↦ if Z t ω then a ω else c ω
      by ext ω; cases Z t ω <;> simp, hD.integral_ite_treatment ha hc ha_b hc_b]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [armProb])
private noncomputable def partialSum (y : ℕ → Bool → ℝ) (p : ℕ → Ω → ℝ)
    (Z : ℕ → Ω → Bool) (b : Bool) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ Finset.range k, (if Z t ω = b then y t b ^ 2 / armProb p b t ω else 0)
private lemma estTrue_eq_partialSum (y : ℕ → Bool → ℝ) (p : ℕ → Ω → ℝ) (Z : ℕ → Ω → Bool)
    (T : ℕ) (ω : Ω) : estSecondRawMomentTrue y (fun t ↦ p t ω) (fun t ↦ Z t ω) T =
      (1 / (T : ℝ)) * partialSum y p Z true T ω := by
  simp [estSecondRawMomentTrue_def, partialSum, armProb]
private lemma estFalse_eq_partialSum (y : ℕ → Bool → ℝ) (p : ℕ → Ω → ℝ) (Z : ℕ → Ω → Bool)
    (T : ℕ) (ω : Ω) : estSecondRawMomentFalse y (fun t ↦ p t ω) (fun t ↦ Z t ω) T =
      (1 / (T : ℝ)) * partialSum y p Z false T ω := by
  simp only [estSecondRawMomentFalse_def, partialSum, armProb]
  congr 1; exact Finset.sum_congr rfl fun t _ ↦ by cases Z t ω <;> simp
private lemma partialSum_sm {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool} (hD : IsAdaptiveDesign ℱ P p Z)
    (y : ℕ → Bool → ℝ) (b : Bool) (k : ℕ) : StronglyMeasurable[ℱ k] (partialSum y p Z b k) := by
  induction k with
  | zero =>
      rw [show partialSum y p Z b 0 = fun _ ↦ 0 by ext ω; simp [partialSum]]
      exact stronglyMeasurable_const
  | succ n ih =>
      rw [show partialSum y p Z b (n + 1) = fun ω ↦ partialSum y p Z b n ω +
          (if Z n ω = b then y n b ^ 2 / armProb p b n ω else 0) by
        ext ω; simp [partialSum, Finset.sum_range_succ]]
      let _ : MeasurableSpace Ω := ℱ (n + 1)
      exact (ih.mono (ℱ.mono (Nat.le_succ n))).add (StronglyMeasurable.ite
        (hD.treatment_measurable n (measurableSet_singleton b)) (stronglyMeasurable_const.div
          ((armProb_sm hD b n).mono (ℱ.mono (Nat.le_succ n)))) stronglyMeasurable_const)
private lemma partialSum_bdd (y : ℕ → Bool → ℝ) {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P p Z) {h : ℝ → ℝ} (hclip : IsClippedDesign h p)
    (hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1)) (b : Bool) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, |partialSum y p Z b k ω| ≤ M := by
  refine ⟨∑ t ∈ Finset.range k, y t b ^ 2 * h ((t : ℝ) + 1),
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (sq_nonneg _) (hh_pos t).le, fun ω ↦ ?_⟩
  rw [abs_of_nonneg (Finset.sum_nonneg fun t _ ↦ by
    split_ifs <;> [exact div_nonneg (sq_nonneg _)
      (armProb_bounds hD hclip hh_pos b t ω).1.le; exact le_rfl])]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hb := armProb_bounds hD hclip hh_pos b t ω; have := hh_pos t
  split_ifs
  · exact (le_abs_self _).trans (abs_div_le hb.1 (sq_nonneg _) le_rfl hb.2.2)
  · positivity
private lemma partialSum_integral [IsProbabilityMeasure P] {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
    (hD : IsAdaptiveDesign ℱ P p Z) {h : ℝ → ℝ} (hclip : IsClippedDesign h p)
    (hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1)) (y : ℕ → Bool → ℝ) (b : Bool) (k : ℕ) :
    ∫ ω, partialSum y p Z b k ω ∂P = ∑ t ∈ Finset.range k, y t b ^ 2 := by
  induction k with
  | zero => simp [partialSum]
  | succ n ih =>
      obtain ⟨M, _, hM⟩ := partialSum_bdd y hD hclip hh_pos b n
      have hSm := partialSum_sm hD y b n
      have ha_m : StronglyMeasurable[ℱ n]
          (fun ω ↦ partialSum y p Z b n ω + y n b ^ 2 / armProb p b n ω) :=
        hSm.add ((stronglyMeasurable_const (b := y n b ^ 2)).div (armProb_sm hD b n))
      have ha_b : ∀ ω, |partialSum y p Z b n ω + y n b ^ 2 / armProb p b n ω| ≤
          M + y n b ^ 2 * h ((n : ℝ) + 1) := fun ω ↦ by
        have hb := armProb_bounds hD hclip hh_pos b n ω
        exact (abs_add_le _ _).trans
          (add_le_add (hM ω) (abs_div_le hb.1 (sq_nonneg _) le_rfl hb.2.2))
      have hstep : ∀ ω, partialSum y p Z b (n + 1) ω = if Z n ω = b then
          partialSum y p Z b n ω + y n b ^ 2 / armProb p b n ω else partialSum y p Z b n ω := by
        intro ω; simp only [partialSum, Finset.sum_range_succ]; split_ifs <;> ring
      simp_rw [hstep]
      rw [integral_ite_bool hD b ha_m hSm ha_b hM,
        show (fun ω ↦ armProb p b n ω * (partialSum y p Z b n ω + y n b ^ 2 / armProb p b n ω) +
          (1 - armProb p b n ω) * partialSum y p Z b n ω) = fun ω ↦
            partialSum y p Z b n ω + y n b ^ 2 by
          ext ω; field_simp [ne_of_gt (armProb_bounds hD hclip hh_pos b n ω).1]; ring,
        integral_add (hD.integrable_of_bounded hSm hM) (integrable_const _), integral_const,
        probReal_univ, one_smul, ih, Finset.sum_range_succ]

end PrivateHelpers

/-- Unbiasedness of $\widehat{A}_T(1)$ and $\widehat{A}_T(0)$ under any $h$-clipped adaptive
design (Appendix B). -/
theorem estSecondRawMoment_unbiased {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool} (hD : IsAdaptiveDesign ℱ P p Z)
    {h : ℝ → ℝ} (hclip : IsClippedDesign h p)
    (hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1)) (y : ℕ → Bool → ℝ) (T : ℕ) :
    (∫ ω, estSecondRawMomentTrue y (fun t ↦ p t ω) (fun t ↦ Z t ω) T ∂P =
      secondRawMoment y true T) ∧
    (∫ ω, estSecondRawMomentFalse y (fun t ↦ p t ω) (fun t ↦ Z t ω) T ∂P =
      secondRawMoment y false T) := by
  simp_rw [estTrue_eq_partialSum, estFalse_eq_partialSum, integral_const_mul, secondRawMoment_def]
  exact ⟨by rw [partialSum_integral hD hclip hh_pos y true T],
    by rw [partialSum_integral hD hclip hh_pos y false T]⟩

private lemma partialSumProd_integral {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool} (hD : IsAdaptiveDesign ℱ P p Z)
    {h : ℝ → ℝ} (hclip : IsClippedDesign h p)
    (hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1)) (k : ℕ) :
    ∫ ω, partialSum y p Z true k ω * partialSum y p Z false k ω ∂P =
      (∑ t ∈ Finset.range k, y t true ^ 2) * (∑ t ∈ Finset.range k, y t false ^ 2) -
        ∑ t ∈ Finset.range k, y t true ^ 2 * y t false ^ 2 := by
  have hinv := hD.inv_le_of_clipped hclip hh_pos
  induction k with
  | zero => simp [partialSum]
  | succ n ih =>
      obtain ⟨M1, hM1, h1⟩ := partialSum_bdd y hD hclip hh_pos true n
      obtain ⟨M0, _, h0⟩ := partialSum_bdd y hD hclip hh_pos false n
      set S1 := partialSum y p Z true n; set S0 := partialSum y p Z false n
      set a1 := y n true ^ 2; set a0 := y n false ^ 2
      have hS1_m := partialSum_sm hD y true n; have hS0_m := partialSum_sm hD y false n
      have hpm := hD.prob_stronglyMeasurable n
      have hprod : Integrable (fun ω ↦ S1 ω * S0 ω) P := hD.integrable_of_bounded
        (hS1_m.mul hS0_m) (B := M1 * M0) fun ω ↦ (abs_mul _ _).trans_le (mul_le_mul (h1 ω)
          (h0 ω) (abs_nonneg _) hM1)
      have ha_m : StronglyMeasurable[ℱ n] (fun ω ↦ (S1 ω + a1 / p n ω) * S0 ω) :=
        (hS1_m.add ((stronglyMeasurable_const (b := a1)).div hpm)).mul hS0_m
      have hb_m : StronglyMeasurable[ℱ n] (fun ω ↦ S1 ω * (S0 ω + a0 / (1 - p n ω))) :=
        hS1_m.mul (hS0_m.add ((stronglyMeasurable_const (b := a0)).div
          ((stronglyMeasurable_const (b := (1 : ℝ))).sub hpm)))
      have ha_b : ∀ ω, |(S1 ω + a1 / p n ω) * S0 ω| ≤
          (M1 + C ^ 2 * h ((n : ℝ) + 1)) * M0 := fun ω ↦
        (abs_mul _ _).trans_le (mul_le_mul ((abs_add_le _ _).trans (add_le_add (h1 ω)
          (abs_div_le (hD.prob_pos n ω) (sq_nonneg _) (hB.sq_le n true) (hinv n ω).1)))
          (h0 ω) (abs_nonneg _) (by have := hh_pos n; positivity))
      have hb_b : ∀ ω, |S1 ω * (S0 ω + a0 / (1 - p n ω))| ≤
          M1 * (M0 + C ^ 2 * h ((n : ℝ) + 1)) := fun ω ↦
        (abs_mul _ _).trans_le (mul_le_mul (h1 ω) ((abs_add_le _ _).trans (add_le_add
          (h0 ω) (abs_div_le (hD.one_sub_prob_pos n ω) (sq_nonneg _) (hB.sq_le n false)
            (hinv n ω).2))) (abs_nonneg _) hM1)
      have hstep : ∀ ω, partialSum y p Z true (n + 1) ω * partialSum y p Z false (n + 1) ω =
          if Z n ω then (S1 ω + a1 / p n ω) * S0 ω else
            S1 ω * (S0 ω + a0 / (1 - p n ω)) := by
        intro ω; simp only [partialSum, armProb, Finset.sum_range_succ, S1, S0, a1, a0]
        cases Z n ω <;> simp
      simp_rw [hstep]
      rw [hD.integral_ite_treatment ha_m hb_m ha_b hb_b,
        show (fun ω ↦ p n ω * ((S1 ω + a1 / p n ω) * S0 ω) + (1 - p n ω) *
            (S1 ω * (S0 ω + a0 / (1 - p n ω)))) = fun ω ↦
          (S1 ω * S0 ω + a1 * S0 ω) + a0 * S1 ω by
          ext ω; field_simp [ne_of_gt (hD.prob_pos n ω), ne_of_gt (hD.one_sub_prob_pos n ω)]
          ring,
        integral_add (integrable_add_fun hprod ((hD.integrable_of_bounded hS0_m h0).const_mul a1))
          ((hD.integrable_of_bounded hS1_m h1).const_mul a0),
        integral_add hprod ((hD.integrable_of_bounded hS0_m h0).const_mul a1),
        integral_const_mul, integral_const_mul, ih, partialSum_integral hD hclip hh_pos y true n,
        partialSum_integral hD hclip hh_pos y false n, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ]; ring

/-- Appendix B (Proposition D.1 of Dai et al., 2023):
$\left|\mathbb{E}\bigl[\widehat{A}_T(1) \widehat{A}_T(0)\bigr] - S_T(\mathrm{true})^2
  S_T(\mathrm{false})^2\right| \le C^4 / T$. -/
theorem estSecondMomentProd_bias_bound {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool} (hD : IsAdaptiveDesign ℱ P p Z)
    {h : ℝ → ℝ} (hclip : IsClippedDesign h p)
    (hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1)) {T : ℕ} (hT : 0 < T) :
    |∫ ω, estSecondRawMomentTrue y (fun t ↦ p t ω) (fun t ↦ Z t ω) T *
        estSecondRawMomentFalse y (fun t ↦ p t ω) (fun t ↦ Z t ω) T ∂P -
      secondRawMoment y true T * secondRawMoment y false T| ≤ C ^ 4 / (T : ℝ) := by
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [show (fun ω ↦ estSecondRawMomentTrue y (fun t ↦ p t ω) (fun t ↦ Z t ω) T *
      estSecondRawMomentFalse y (fun t ↦ p t ω) (fun t ↦ Z t ω) T) = fun ω ↦ (1 / (T : ℝ) ^ 2) *
        (partialSum y p Z true T ω * partialSum y p Z false T ω) by
      ext ω; rw [estTrue_eq_partialSum, estFalse_eq_partialSum]; ring,
    secondRawMoment_def, secondRawMoment_def, integral_const_mul,
    partialSumProd_integral hB hD hclip hh_pos T,
    show (1 / (T : ℝ) ^ 2) * ((∑ t ∈ Finset.range T, y t true ^ 2) *
      (∑ t ∈ Finset.range T, y t false ^ 2) - ∑ t ∈ Finset.range T, y t true ^ 2 *
      y t false ^ 2) - ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, y t true ^ 2) *
      ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, y t false ^ 2) = -((1 / (T : ℝ) ^ 2) *
        ∑ t ∈ Finset.range T, y t true ^ 2 * y t false ^ 2) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
  have hsum_le : ∑ t ∈ Finset.range T, y t true ^ 2 * y t false ^ 2 ≤ (T : ℝ) * C ^ 4 :=
    (Finset.sum_le_sum (g := fun _ ↦ C ^ 4) fun t _ ↦ by
      linarith [mul_le_mul (hB.sq_le t true) (hB.sq_le t false) (sq_nonneg _) (sq_nonneg C),
        show C ^ 2 * C ^ 2 = C ^ 4 by ring]).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp)

section MSEHelpers

private lemma sum_nat_cast_le (T : ℕ) : 2 * ∑ j ∈ Finset.range T, (j : ℝ) ≤ (T : ℝ) ^ 2 := by
  induction T with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add]; push_cast; linarith
private lemma sum_poly_le (T : ℕ) :
    3 * ∑ j ∈ Finset.range T, (12 * (j : ℝ) ^ 2 + 8 * (j : ℝ) + 2) ≤ 12 * (T : ℝ) ^ 3 := by
  induction T with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
private lemma bernoulli_growth_lt_two {T : ℕ} (hT : 0 < T) : (1 + 1 / (2 * (T : ℝ))) ^ T < 2 := by
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hden : 0 < 2 * (T : ℝ) + 1 := by positivity
  have hbern := one_add_mul_le_pow (by linarith [(div_le_one hden).mpr (by
    linarith : (1 : ℝ) ≤ 2 * (T : ℝ) + 1)] : -(2 : ℝ) ≤ -(1 / (2 * (T : ℝ) + 1))) T
  have hlow : (1 : ℝ) / 2 < 1 + (T : ℝ) * (-(1 / (2 * (T : ℝ) + 1))) := by
    rw [← sub_pos, show 1 + (T : ℝ) * (-(1 / (2 * (T : ℝ) + 1))) - 1 / 2 =
      1 / (2 * (2 * (T : ℝ) + 1)) by field_simp; ring]; positivity
  rw [← (show (1 + -(1 / (2 * (T : ℝ) + 1)))⁻¹ = 1 + 1 / (2 * (T : ℝ)) by field_simp; ring),
    inv_pow]
  exact (inv_lt_iff_one_lt_mul₀ (by linarith)).mpr (by linarith)
private lemma two_mul_bound {D z B t : ℝ} (ht : 0 < t) (hz : z ^ 2 ≤ B) :
    2 * D * z ≤ (1 / t) * D ^ 2 + t * B := by
  have hid : (1 / t) * D ^ 2 + t * z ^ 2 - 2 * D * z = (D - t * z) ^ 2 / t := by
    field_simp [ne_of_gt ht]; ring
  linarith [div_nonneg (sq_nonneg (D - t * z)) ht.le, mul_le_mul_of_nonneg_left hz ht.le]
private lemma step_arm_sq_le {u a q H C : ℝ} (hq0 : 0 < q) (hq1 : 0 ≤ 1 - q)
    (hinv : 1 / q ≤ H) (ha0 : 0 ≤ a) (haC : a ≤ C ^ 2) (hC0 : 0 ≤ C) :
    q * (u + a * (1 / q - 1)) ^ 2 + (1 - q) * (u - a) ^ 2 ≤ u ^ 2 + C ^ 4 * H := by
  have hid : q * (u + a * (1 / q - 1)) ^ 2 + (1 - q) * (u - a) ^ 2 =
      u ^ 2 + a ^ 2 * ((1 - q) / q) := by field_simp [ne_of_gt hq0]; ring
  linarith [mul_le_mul (sq_sq_le ha0 haC) ((div_le_div_of_nonneg_right (by linarith)
    hq0.le).trans hinv) (div_nonneg hq1 hq0.le) (pow_nonneg hC0 4)]
private lemma step_D_quad {q a S cn H C : ℝ} (hq0 : 0 < q) (h1q : 1 / q ≤ H)
    (ha2 : a ^ 2 ≤ C ^ 4) (hC0 : 0 ≤ C) :
    q * (a * (1 / q) * S - cn) ^ 2 ≤ (2 * C ^ 4 * H) * S ^ 2 + 2 * q * cn ^ 2 := by
  have hmul := mul_le_mul_of_nonneg_left (show (a * (1 / q) * S - cn) ^ 2 ≤
    2 * (a * (1 / q) * S) ^ 2 + 2 * cn ^ 2 by linarith [sq_nonneg (a * (1 / q) * S + cn)]) hq0.le
  linarith [show q * (2 * (a * (1 / q) * S) ^ 2) = 2 * (a ^ 2 * (1 / q)) * S ^ 2 by
      field_simp [ne_of_gt hq0], mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul ha2 h1q (one_div_nonneg.mpr hq0.le) (pow_nonneg hC0 4))
      (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg S)]
private lemma step_D_pointwise {D S1 S0 B1 B0 a1 a0 p T H C : ℝ}
    (hT : 0 < T) (hp0 : 0 < p) (hp1 : 0 < 1 - p) (h1p : 1 / p ≤ H) (h1q : 1 / (1 - p) ≤ H)
    (hH1 : 1 ≤ H) (ha1_0 : 0 ≤ a1) (ha1_C : a1 ≤ C ^ 2) (ha0_0 : 0 ≤ a0)
    (ha0_C : a0 ≤ C ^ 2) (hC0 : 0 ≤ C) :
    let cn := a1 * B0 + B1 * a0 + a1 * a0
    p * (D + a1 * (1 / p) * S0 - cn) ^ 2 + (1 - p) * (D + a0 * (1 / (1 - p)) * S1 - cn) ^ 2 ≤
      (1 + 1 / (2 * T)) * D ^ 2 + (8 * T * C ^ 4) * ((S0 - B0) ^ 2 + (S1 - B1) ^ 2) +
        (2 * C ^ 4 * H) * (S0 ^ 2 + S1 ^ 2) + (4 * T * C ^ 8 * H + 2 * cn ^ 2) := by
  intro cn
  have hid : p * (D + a1 * (1 / p) * S0 - cn) ^ 2 +
      (1 - p) * (D + a0 * (1 / (1 - p)) * S1 - cn) ^ 2 = D ^ 2 + 2 * D * (a1 * (S0 - B0)) +
      2 * D * (a0 * (S1 - B1)) + 2 * D * (-(a1 * a0)) + p * (a1 * (1 / p) * S0 - cn) ^ 2 +
      (1 - p) * (a0 * (1 / (1 - p)) * S1 - cn) ^ 2 := by
    simp only [cn]; field_simp [ne_of_gt hp0, ne_of_gt hp1]; ring
  have ha1_sq := sq_sq_le ha1_0 ha1_C; have ha0_sq := sq_sq_le ha0_0 ha0_C
  have hms : ∀ {a S : ℝ}, a ^ 2 ≤ C ^ 4 → (a * S) ^ 2 ≤ C ^ 4 * S ^ 2 := fun h ↦ by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  linarith [two_mul_bound (D := D) (by positivity : 0 < 8 * T) (hms (S := S0 - B0) ha1_sq),
    two_mul_bound (D := D) (by positivity : 0 < 8 * T) (hms (S := S1 - B1) ha0_sq),
    two_mul_bound (D := D) (by positivity : 0 < 4 * T) (show (-(a1 * a0)) ^ 2 ≤ C ^ 8 * H by
      rw [neg_sq, mul_pow]; exact ((mul_le_mul ha1_sq ha0_sq (sq_nonneg _)
        (pow_nonneg hC0 4)).trans_eq (by ring)).trans
          (le_mul_of_one_le_right (by positivity) hH1)),
    step_D_quad (S := S0) (cn := cn) hp0 h1p ha1_sq hC0,
    step_D_quad (S := S1) (cn := cn) hp1 h1q ha0_sq hC0,
    show D ^ 2 + (1 / (8 * T)) * D ^ 2 + (1 / (8 * T)) * D ^ 2 + (1 / (4 * T)) * D ^ 2 =
      (1 + 1 / (2 * T)) * D ^ 2 by field_simp [ne_of_gt hT]; ring,
    show 2 * p * cn ^ 2 + 2 * (1 - p) * cn ^ 2 = 2 * cn ^ 2 by ring]

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {P : Measure Ω}
  [IsProbabilityMeasure P] {y : ℕ → Bool → ℝ} {c C : ℝ} {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool}
  {h : ℝ → ℝ}

omit [IsProbabilityMeasure P] in
private lemma partialSub_sm_bdd (hD : IsAdaptiveDesign ℱ P p Z) (hclip : IsClippedDesign h p)
    (hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1)) (b : Bool) (k : ℕ) :
    ∃ M, StronglyMeasurable[ℱ k] (fun ω ↦ partialSum y p Z b k ω -
      ∑ t ∈ Finset.range k, y t b ^ 2) ∧ ∀ ω, |partialSum y p Z b k ω -
      ∑ t ∈ Finset.range k, y t b ^ 2| ≤ M := by
  obtain ⟨M, _, hM⟩ := partialSum_bdd y hD hclip hh_pos b k
  exact ⟨M + ∑ t ∈ Finset.range k, y t b ^ 2,
    (partialSum_sm hD y b k).sub stronglyMeasurable_const, fun ω ↦ (abs_sub _ _).trans
      (add_le_add (hM ω) (by rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]))⟩
private lemma partialSub_sq_integral (hB : OutcomeBounds y c C)
    (hD : IsAdaptiveDesign ℱ P p Z) (hclip : IsClippedDesign h p)
    (hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1))
    (hh_mono : ∀ {s T : ℕ}, s < T → h ((s : ℝ) + 1) ≤ h (T : ℝ)) (b : Bool) {T k : ℕ}
    (hk : k ≤ T) :
    ∫ ω, (partialSum y p Z b k ω - ∑ t ∈ Finset.range k, y t b ^ 2) ^ 2 ∂P ≤
      (k : ℝ) * C ^ 4 * h (T : ℝ) := by
  induction k with
  | zero => simp [partialSum]
  | succ n ih =>
      have hn_lt : n < T := Nat.lt_of_succ_le hk; have ihn := ih hn_lt.le
      obtain ⟨Mu, hU_m, hU_b⟩ := partialSub_sm_bdd hD hclip hh_pos b n
      set S := partialSum y p Z b; set B := ∑ t ∈ Finset.range n, y t b ^ 2; set a := y n b ^ 2
      have ha_m : StronglyMeasurable[ℱ n] (fun ω ↦ (S n ω - B +
          a * (1 / armProb p b n ω - 1)) ^ 2) := (hU_m.add (stronglyMeasurable_const.mul
        ((stronglyMeasurable_const.div (armProb_sm hD b n)).sub stronglyMeasurable_const))).pow 2
      have hc_m : StronglyMeasurable[ℱ n] (fun ω ↦ (S n ω - B - a) ^ 2) :=
        (hU_m.sub stronglyMeasurable_const).pow 2
      have ha_b : ∀ ω, |(S n ω - B + a * (1 / armProb p b n ω - 1)) ^ 2| ≤
          (Mu + a * h ((n : ℝ) + 1) + |a|) ^ 2 := fun ω ↦ by
        have hb := armProb_bounds hD hclip hh_pos b n ω
        rw [show S n ω - B + a * (1 / armProb p b n ω - 1) =
          (S n ω - B) + a / armProb p b n ω - a by ring]
        exact abs_add_sub_sq_le (hU_b ω) (abs_div_le hb.1 (sq_nonneg _) le_rfl hb.2.2)
      have hc_b : ∀ ω, |(S n ω - B - a) ^ 2| ≤ (Mu + a) ^ 2 := fun ω ↦ (abs_pow _ 2).trans_le
        (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hU_b ω)
          (by rw [abs_of_nonneg (sq_nonneg _)]))) 2)
      rw [show (fun ω ↦ (S (n + 1) ω - ∑ t ∈ Finset.range (n + 1), y t b ^ 2) ^ 2) = fun ω ↦
          if Z n ω = b then (S n ω - B + a * (1 / armProb p b n ω - 1)) ^ 2
            else (S n ω - B - a) ^ 2 by
          ext ω; simp only [S, partialSum, B, a, Finset.sum_range_succ]; split_ifs <;> ring,
        integral_ite_bool hD b ha_m hc_m ha_b hc_b]
      have hint_U2 := integrable_sq_of_bdd hD hU_m hU_b
      have hmono := integral_mono (integrable_armProb_mix hD b ha_m hc_m ha_b hc_b)
        (integrable_add_fun hint_U2 (integrable_const (C ^ 4 * h (T : ℝ)))) fun ω ↦
          let hb := armProb_bounds hD hclip hh_pos b n ω
          step_arm_sq_le hb.1 hb.2.1 (hb.2.2.trans (hh_mono hn_lt)) (sq_nonneg _)
            (hB.sq_le n b) hB.C_pos.le
      rw [integral_add hint_U2 (integrable_const _), integral_const, probReal_univ, one_smul]
        at hmono; push_cast; linarith
private lemma partialSum_sq_integral (hB : OutcomeBounds y c C)
    (hD : IsAdaptiveDesign ℱ P p Z) (hclip : IsClippedDesign h p)
    (hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1))
    (hh_mono : ∀ {s T : ℕ}, s < T → h ((s : ℝ) + 1) ≤ h (T : ℝ)) (b : Bool) {T k : ℕ}
    (hk : k ≤ T) :
    ∫ ω, partialSum y p Z b k ω ^ 2 ∂P ≤ (k : ℝ) * C ^ 4 * h (T : ℝ) + (k : ℝ) ^ 2 * C ^ 4 := by
  obtain ⟨M, _, hM⟩ := partialSum_bdd y hD hclip hh_pos b k
  obtain ⟨_, hU_m, hU_b⟩ := partialSub_sm_bdd hD hclip hh_pos b k
  set S := partialSum y p Z b k; set B := ∑ t ∈ Finset.range k, y t b ^ 2
  have hU2 := integrable_sq_of_bdd hD hU_m hU_b
  have h2B := (hD.integrable_of_bounded hU_m hU_b).const_mul (2 * B)
  have hUm : ∫ ω, (S ω - B) ∂P = 0 := by
    rw [integral_sub (hD.integrable_of_bounded (partialSum_sm hD y b k) hM) (integrable_const B),
      partialSum_integral hD hclip hh_pos y b k, integral_const, probReal_univ, one_smul,
      sub_self]
  have hB_sq : B ^ 2 ≤ (k : ℝ) ^ 2 * C ^ 4 := (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sum_y_sq_le hB b k) 2).trans_eq (by ring)
  rw [show (fun ω ↦ S ω ^ 2) = fun ω ↦ ((S ω - B) ^ 2 + (2 * B) * (S ω - B)) + B ^ 2 by
      ext; ring, integral_add (integrable_add_fun hU2 h2B) (integrable_const _),
    integral_add hU2 h2B, integral_const_mul, integral_const, probReal_univ, one_smul, hUm,
    mul_zero, add_zero]
  linarith [partialSub_sq_integral hB hD hclip hh_pos hh_mono b hk]
private lemma partialProdDev_sq_step (hB : OutcomeBounds y c C)
    (hD : IsAdaptiveDesign ℱ P p Z) (hclip : IsClippedDesign h p)
    (hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1))
    (hh_mono : ∀ {s T : ℕ}, s < T → h ((s : ℝ) + 1) ≤ h (T : ℝ))
    {T n : ℕ} (hT : 0 < T) (hh_gt_one : 1 ≤ h (T : ℝ)) (hn : n < T) :
    ∫ ω, (partialSum y p Z true (n + 1) ω * partialSum y p Z false (n + 1) ω -
        (∑ t ∈ Finset.range (n + 1), y t true ^ 2) *
          (∑ t ∈ Finset.range (n + 1), y t false ^ 2)) ^ 2 ∂P ≤
      (1 + 1 / (2 * (T : ℝ))) * ∫ ω, (partialSum y p Z true n ω * partialSum y p Z false n ω -
          (∑ t ∈ Finset.range n, y t true ^ 2) * (∑ t ∈ Finset.range n, y t false ^ 2)) ^ 2 ∂P +
        (C ^ 8 * h (T : ℝ) * (16 * (T : ℝ) * (n : ℝ) + 4 * (T : ℝ) +
          (12 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 2)) + 4 * C ^ 8 * h (T : ℝ) ^ 2 * (n : ℝ)) := by
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT; have hinv := hD.inv_le_of_clipped hclip hh_pos
  obtain ⟨M1, hM1, h1⟩ := partialSum_bdd y hD hclip hh_pos true n
  obtain ⟨M0, _, h0⟩ := partialSum_bdd y hD hclip hh_pos false n
  obtain ⟨_, hU1_m, hU1_b⟩ := partialSub_sm_bdd hD hclip hh_pos true n
  obtain ⟨_, hU0_m, hU0_b⟩ := partialSub_sm_bdd hD hclip hh_pos false n
  set S1 := partialSum y p Z true n; set S0 := partialSum y p Z false n
  set B1 := ∑ t ∈ Finset.range n, y t true ^ 2; set B0 := ∑ t ∈ Finset.range n, y t false ^ 2
  set D_n : Ω → ℝ := fun ω ↦ S1 ω * S0 ω - B1 * B0
  set a1 := y n true ^ 2; set a0 := y n false ^ 2; set cn := a1 * B0 + B1 * a0 + a1 * a0
  have hS1_m := partialSum_sm hD y true n; have hS0_m := partialSum_sm hD y false n
  have hpm := hD.prob_stronglyMeasurable n
  have hB1_nn : 0 ≤ B1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB0_nn : 0 ≤ B0 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD_m : StronglyMeasurable[ℱ n] D_n := (hS1_m.mul hS0_m).sub stronglyMeasurable_const
  have hD_bdd : ∀ ω, |D_n ω| ≤ M1 * M0 + B1 * B0 := fun ω ↦ (abs_sub _ _).trans (add_le_add
    ((abs_mul _ _).trans_le (mul_le_mul (h1 ω) (h0 ω) (abs_nonneg _) hM1))
    (by rw [abs_of_nonneg (mul_nonneg hB1_nn hB0_nn)]))
  have ha_m : StronglyMeasurable[ℱ n] (fun ω ↦ (D_n ω + a1 * (1 / p n ω) * S0 ω - cn) ^ 2) :=
    ((hD_m.add ((stronglyMeasurable_const.mul (stronglyMeasurable_const.div hpm)).mul
      hS0_m)).sub stronglyMeasurable_const).pow 2
  have hb_m : StronglyMeasurable[ℱ n]
      (fun ω ↦ (D_n ω + a0 * (1 / (1 - p n ω)) * S1 ω - cn) ^ 2) := ((hD_m.add
    ((stronglyMeasurable_const.mul (stronglyMeasurable_const.div
      (stronglyMeasurable_const.sub hpm))).mul hS1_m)).sub stronglyMeasurable_const).pow 2
  have ha_b : ∀ ω, |(D_n ω + a1 * (1 / p n ω) * S0 ω - cn) ^ 2| ≤
      (M1 * M0 + B1 * B0 + C ^ 2 * h ((n : ℝ) + 1) * M0 + |cn|) ^ 2 := fun ω ↦
    abs_add_sub_sq_le (hD_bdd ω) (abs_div_mul_le (hD.prob_pos n ω) (sq_nonneg _)
      (hB.sq_le n true) (hinv n ω).1 (h0 ω))
  have hb_b : ∀ ω, |(D_n ω + a0 * (1 / (1 - p n ω)) * S1 ω - cn) ^ 2| ≤
      (M1 * M0 + B1 * B0 + C ^ 2 * h ((n : ℝ) + 1) * M1 + |cn|) ^ 2 := fun ω ↦
    abs_add_sub_sq_le (hD_bdd ω) (abs_div_mul_le (hD.one_sub_prob_pos n ω) (sq_nonneg _)
      (hB.sq_le n false) (hinv n ω).2 (h1 ω))
  rw [show (fun ω ↦ (partialSum y p Z true (n + 1) ω * partialSum y p Z false (n + 1) ω -
      (∑ t ∈ Finset.range (n + 1), y t true ^ 2) *
        (∑ t ∈ Finset.range (n + 1), y t false ^ 2)) ^ 2) = fun ω ↦ if Z n ω then
          (D_n ω + a1 * (1 / p n ω) * S0 ω - cn) ^ 2
        else (D_n ω + a0 * (1 / (1 - p n ω)) * S1 ω - cn) ^ 2 by
      ext ω; simp only [partialSum, armProb, Finset.sum_range_succ, D_n, S1, S0, B1, B0, a1, a0,
        cn]; cases Z n ω <;> simp <;> ring, hD.integral_ite_treatment ha_m hb_m ha_b hb_b]
  have hU0 := integrable_sq_of_bdd hD hU0_m hU0_b; have hU1 := integrable_sq_of_bdd hD hU1_m hU1_b
  have hS0 := integrable_sq_of_bdd hD hS0_m h0; have hS1 := integrable_sq_of_bdd hD hS1_m h1
  have ht1 := (integrable_sq_of_bdd hD hD_m hD_bdd).const_mul (1 + 1 / (2 * (T : ℝ)))
  have ht2 := (integrable_add_fun hU0 hU1).const_mul (8 * (T : ℝ) * C ^ 4)
  have ht3 := (integrable_add_fun hS0 hS1).const_mul (2 * C ^ 4 * h (T : ℝ))
  have hmono := integral_mono (integrable_armProb_mix hD true ha_m hb_m ha_b hb_b)
    (integrable_add_fun (integrable_add_fun (integrable_add_fun ht1 ht2) ht3)
      (integrable_const (4 * (T : ℝ) * C ^ 8 * h (T : ℝ) + 2 * cn ^ 2))) fun ω ↦
        step_D_pointwise hT_pos (hD.prob_pos n ω) (hD.one_sub_prob_pos n ω)
          ((hinv n ω).1.trans (hh_mono hn)) ((hinv n ω).2.trans (hh_mono hn)) hh_gt_one
          (sq_nonneg _) (hB.sq_le n true) (sq_nonneg _) (hB.sq_le n false) hB.C_pos.le
  simp only [armProb, ↓reduceIte] at hmono
  rw [integral_add (integrable_add_fun (integrable_add_fun ht1 ht2) ht3) (integrable_const _),
    integral_add (integrable_add_fun ht1 ht2) ht3, integral_add ht1 ht2, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_add hU0 hU1, integral_add hS0 hS1,
    integral_const, probReal_univ, one_smul] at hmono
  have hH_pos : 0 < h (T : ℝ) := lt_of_lt_of_le zero_lt_one hh_gt_one
  have hcn_le : cn ≤ (2 * (n : ℝ) + 1) * C ^ 4 := by
    nlinarith [hB.sq_le n true, hB.sq_le n false, sum_y_sq_le hB true n, sum_y_sq_le hB false n,
      sq_nonneg (y n true), sq_nonneg (y n false), hB1_nn, hB0_nn]
  linarith [(mul_le_mul_of_nonneg_left (add_le_add
      (partialSub_sq_integral hB hD hclip hh_pos hh_mono false hn.le)
      (partialSub_sq_integral hB hD hclip hh_pos hh_mono true hn.le))
      (by positivity : 0 ≤ 8 * (T : ℝ) * C ^ 4)).trans_eq
      (by ring : _ = 16 * C ^ 8 * h (T : ℝ) * (T : ℝ) * (n : ℝ)),
    (mul_le_mul_of_nonneg_left (add_le_add
      (partialSum_sq_integral hB hD hclip hh_pos hh_mono false hn.le)
      (partialSum_sq_integral hB hD hclip hh_pos hh_mono true hn.le))
      (by positivity : 0 ≤ 2 * C ^ 4 * h (T : ℝ))).trans_eq
      (by ring : _ = 4 * C ^ 8 * h (T : ℝ) * (n : ℝ) ^ 2 + 4 * C ^ 8 * h (T : ℝ) ^ 2 * (n : ℝ)),
    (pow_le_pow_left₀ (by positivity) hcn_le 2).trans_eq
      (by ring : ((2 * (n : ℝ) + 1) * C ^ 4) ^ 2 = (2 * (n : ℝ) + 1) ^ 2 * C ^ 8),
    le_mul_of_one_le_right (by positivity : 0 ≤ (2 * (n : ℝ) + 1) ^ 2 * C ^ 8) hh_gt_one]

end MSEHelpers

/-- Appendix B (Proposition D.2 of Dai et al., 2023): for any $h$-clipped adaptive design with
$h(t + 1) \le h(T)$ for $t < T$ and $1 \le h(T)$ under `OutcomeBounds y c C` and $T \ge 1$,
$\mathbb{E}\bigl[(\widehat{A}_T(1)\widehat{A}_T(0) - S_T(\mathrm{true})^2
  S_T(\mathrm{false})^2)^2\bigr]
\le 40 \left(C^8 h(T)/T + C^8 h(T)^2/T^2\right)$. -/
theorem estSecondMomentProd_mse_bound {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    {p : ℕ → Ω → ℝ} {Z : ℕ → Ω → Bool} (hD : IsAdaptiveDesign ℱ P p Z)
    {h : ℝ → ℝ} (hclip : IsClippedDesign h p) (hh_pos : ∀ s : ℕ, 0 < h ((s : ℝ) + 1))
    (hh_mono : ∀ {s T : ℕ}, s < T → h ((s : ℝ) + 1) ≤ h (T : ℝ))
    {T : ℕ} (hT : 0 < T) (hh_gt_one : 1 ≤ h (T : ℝ)) :
    ∫ ω, (estSecondRawMomentTrue y (fun t ↦ p t ω) (fun t ↦ Z t ω) T *
        estSecondRawMomentFalse y (fun t ↦ p t ω) (fun t ↦ Z t ω) T -
      secondRawMoment y true T * secondRawMoment y false T) ^ 2 ∂P ≤
      40 * (C ^ 8 * h (T : ℝ) / (T : ℝ) + C ^ 8 * h (T : ℝ) ^ 2 / (T : ℝ) ^ 2) := by
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  set H := h (T : ℝ); have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hh_gt_one
  set r := 1 + 1 / (2 * (T : ℝ))
  set K : ℕ → ℝ := fun n ↦ C ^ 8 * H * (16 * (T : ℝ) * (n : ℝ) + 4 * (T : ℝ) +
    (12 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 2)) + 4 * C ^ 8 * H ^ 2 * (n : ℝ)
  have hK_nn : ∀ n : ℕ, 0 ≤ K n := fun n ↦ by positivity
  have hD_rec : ∀ k ≤ T, ∫ ω, (partialSum y p Z true k ω * partialSum y p Z false k ω -
      (∑ t ∈ Finset.range k, y t true ^ 2) * (∑ t ∈ Finset.range k, y t false ^ 2)) ^ 2 ∂P ≤
      r ^ k * ∑ j ∈ Finset.range k, K j := by
    intro k hk; induction k with
    | zero => simp [partialSum]
    | succ n ih =>
        have hn := Nat.lt_of_succ_le hk; conv_rhs => rw [Finset.sum_range_succ, mul_add]
        linarith [partialProdDev_sq_step hB hD hclip hh_pos hh_mono hT hh_gt_one hn,
          mul_le_mul_of_nonneg_left (ih hn.le) (by positivity : 0 ≤ r),
          le_mul_of_one_le_left (hK_nn n) (one_le_pow₀ (n := n + 1)
            (le_add_of_nonneg_right (by positivity) : 1 ≤ r)),
          show r * (r ^ n * ∑ j ∈ Finset.range n, K j) =
            r ^ (n + 1) * ∑ j ∈ Finset.range n, K j by ring]
  have hK_sum : ∑ j ∈ Finset.range T, K j ≤
      16 * C ^ 8 * (T : ℝ) ^ 3 * H + 2 * C ^ 8 * (T : ℝ) ^ 2 * H ^ 2 := by
    rw [show ∑ j ∈ Finset.range T, K j = C ^ 8 * H * (16 * (T : ℝ) *
        ∑ j ∈ Finset.range T, (j : ℝ) + 4 * (T : ℝ) * (T : ℝ) +
        ∑ j ∈ Finset.range T, (12 * (j : ℝ) ^ 2 + 8 * (j : ℝ) + 2)) +
        4 * C ^ 8 * H ^ 2 * ∑ j ∈ Finset.range T, (j : ℝ) by
      simp only [K, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]; ring]
    linarith [mul_le_mul_of_nonneg_left (sum_nat_cast_le T)
        (by positivity : 0 ≤ 8 * (T : ℝ) * C ^ 8 * H),
      mul_le_mul_of_nonneg_left (show (T : ℝ) ^ 2 ≤ (T : ℝ) ^ 3 by
        nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hT, sq_nonneg (T : ℝ)])
        (by positivity : 0 ≤ 4 * C ^ 8 * H),
      mul_le_mul_of_nonneg_left (sum_poly_le T) (by positivity : 0 ≤ (1 / 3) * C ^ 8 * H),
      mul_le_mul_of_nonneg_left (sum_nat_cast_le T) (by positivity : 0 ≤ 2 * C ^ 8 * H ^ 2)]
  have hDT_le := (hD_rec T le_rfl).trans ((mul_le_mul (bernoulli_growth_lt_two hT).le hK_sum
    (Finset.sum_nonneg fun j _ ↦ hK_nn j) (by norm_num)).trans_eq (by ring :
      2 * (16 * C ^ 8 * (T : ℝ) ^ 3 * H + 2 * C ^ 8 * (T : ℝ) ^ 2 * H ^ 2) =
      32 * C ^ 8 * (T : ℝ) ^ 3 * H + 4 * C ^ 8 * (T : ℝ) ^ 2 * H ^ 2))
  rw [show (fun ω ↦ (estSecondRawMomentTrue y (fun t ↦ p t ω) (fun t ↦ Z t ω) T *
      estSecondRawMomentFalse y (fun t ↦ p t ω) (fun t ↦ Z t ω) T -
      secondRawMoment y true T * secondRawMoment y false T) ^ 2) = fun ω ↦ (1 / (T : ℝ) ^ 4) *
        (partialSum y p Z true T ω * partialSum y p Z false T ω -
          (∑ t ∈ Finset.range T, y t true ^ 2) * (∑ t ∈ Finset.range T, y t false ^ 2)) ^ 2 by
      ext ω; rw [estTrue_eq_partialSum, estFalse_eq_partialSum, secondRawMoment_def,
        secondRawMoment_def]; ring, integral_const_mul]
  have h1 : 0 ≤ C ^ 8 * H / (T : ℝ) := by positivity
  have h2 : 0 ≤ C ^ 8 * H ^ 2 / (T : ℝ) ^ 2 := by positivity
  linarith [(mul_le_mul_of_nonneg_left hDT_le (by positivity : 0 ≤ 1 / (T : ℝ) ^ 4)).trans_eq
    (show (1 / (T : ℝ) ^ 4) * (32 * C ^ 8 * (T : ℝ) ^ 3 * H + 4 * C ^ 8 * (T : ℝ) ^ 2 * H ^ 2) =
      32 * (C ^ 8 * H / (T : ℝ)) + 4 * (C ^ 8 * H ^ 2 / (T : ℝ) ^ 2) by field_simp)]

end VarianceEstimation

end Papers.arxiv_2502_17427
