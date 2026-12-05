module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Baheri, Marzieh Amiri Shahbazi,
   "Multi-Scale Conformal Prediction: A Theoretical Framework with Coverage Guarantees",
   arXiv:2502.05565, https://arxiv.org/abs/2502.05565. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05565.Basic
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Multi-Scale Conformal Prediction: Asymptotic Optimality

This module formalizes Section 4, Theorem 5 ("Asymptotic Optimality of Multi-Scale Conformal
Prediction", lines 728–876) of Baheri and Shahbazi (`arXiv:2502.05565`).

## Main declarations

- `Papers.«arxiv-2502.05565».asymptoticPValue`: Population upper-tail conformity $p$-value
  $$p(y) = \mathbb{P}(s(X, Y) \ge s(x, y))$$
  together with bounds (`asymptoticPValue_nonneg`, `asymptoticPValue_le_one`), score
  antitonicity (`asymptoticPValue_anti_score`), and the negative conditional probability
  representation (`asymptoticPValue_neg_condProb`, Eq. 829).
- `Papers.«arxiv-2502.05565».one_sub_empiricalCdfOfFintype_eq_card_div`,
  `Papers.«arxiv-2502.05565».multiScalePValue_sandwich_of_score_bound`,
  `Papers.«arxiv-2502.05565».tendsto_multiScalePValue_of_tendsto`,
  `Papers.«arxiv-2502.05565».tendsto_multiScalePValue_ae`: Connection between empirical survival
  functions (`ProbabilityTheory.empiricalCdfOfFintype`) and finite-sample conformal $p$-values,
  yielding deterministic and almost-sure convergence of scale-specific $p$-values under uniform
  score convergence (Steps 1–3).
- `Papers.«arxiv-2502.05565».asymptoticScalePredSet`,
  `Papers.«arxiv-2502.05565».asymptoticMultiScalePredSet`,
  `Papers.«arxiv-2502.05565».asymptoticMultiScalePredSet_eq_gt_sup'`,
  `Papers.«arxiv-2502.05565».eventually_multiScalePredSet_eq_asymptotic`: Asymptotic scale-specific
  and multi-scale prediction sets, max-threshold characterization $p(y) > \max_k \alpha_k$
  (Eq. 841), and eventual set stabilization on finite label spaces (Step 4).
- `Papers.«arxiv-2502.05565».oracleTopProbSet`,
  `Papers.«arxiv-2502.05565».asymptoticMultiScalePredSet_top_prob`,
  `Papers.«arxiv-2502.05565».card_strict_superlevel_succ_le_of_mass_ge`,
  `Papers.«arxiv-2502.05565».ncard_oracleTopProbSet_le_of_mass_ge`,
  `Papers.«arxiv-2502.05565».asymptoticMultiScalePredSet_coverage_ge`: Minimal-cardinality
  top-probability prediction sets and conditional coverage guarantees (Steps 6–7).

## Source correspondence

From `main.tex` (`arXiv:2502.05565`):
- Section 4, Theorem 5, Steps 1–3 (lines 802–830): `asymptoticPValue`,
  `asymptoticPValue_neg_condProb`, `multiScalePValue_sandwich_of_score_bound`,
  `tendsto_multiScalePValue_of_tendsto`, `tendsto_multiScalePValue_ae`.
- Section 4, Theorem 5, Step 4 (lines 832–845): `asymptoticScalePredSet`,
  `asymptoticMultiScalePredSet`, `asymptoticMultiScalePredSet_eq_gt_sup'`,
  `eventually_multiScalePredSet_eq_asymptotic`,
  `eventually_multiScalePredSet_eq_asymptotic_ae`.
- Section 4, Theorem 5, Steps 6–7 (lines 790–799, 846–875): `oracleTopProbSet`,
  `asymptoticMultiScalePredSet_top_prob`, `asymptoticMultiScalePredSet_eq_oracleTopProbSet`,
  `card_strict_superlevel_succ_le_of_mass_ge`, `ncard_oracleTopProbSet_le_of_mass_ge`,
  `asymptoticMultiScalePredSet_coverage_ge`.

## Formalization notes

In `ncard_oracleTopProbSet_le_of_mass_ge`, boundary tie uniqueness (`card {y | q y = t*} ≤ 1`) is
made explicit so that the superlevel set `{y | t* ≤ q y}` has no excess tied elements beyond the
threshold mass. See `README.md#formalization-notes` for additional regularity and conditional-CDF
hypotheses (`hCont`, shared `p_inf`, `hp_def`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2502_05565

/-! ### Asymptotic Conformal $p$-Values -/

section AsymptoticPValue

variable {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]

/-- Population upper-tail conformity $p$-value of candidate label `y : 𝒴` at test feature `x : 𝒳`
under limit conformity score `s : 𝒳 → 𝒴 → ℝ` and joint law `μ`:
$$p(y) = \mu(\{\omega : s(x, y) \le s(X(\omega), Y(\omega))\}).$$ -/
noncomputable def asymptoticPValue (μ : Measure Ω) (s : 𝒳 → 𝒴 → ℝ)
    (X : Ω → 𝒳) (Y : Ω → 𝒴) (x : 𝒳) (y : 𝒴) : ℝ :=
  μ.real {ω | s x y ≤ s (X ω) (Y ω)}

/-- Definitional unfolding of `asymptoticPValue`. -/
theorem asymptoticPValue_def (μ : Measure Ω) (s : 𝒳 → 𝒴 → ℝ)
    (X : Ω → 𝒳) (Y : Ω → 𝒴) (x : 𝒳) (y : 𝒴) :
    asymptoticPValue μ s X Y x y = μ.real {ω | s x y ≤ s (X ω) (Y ω)} :=
  rfl

/-- Every asymptotic conformal $p$-value is nonnegative. -/
theorem asymptoticPValue_nonneg (μ : Measure Ω) (s : 𝒳 → 𝒴 → ℝ)
    (X : Ω → 𝒳) (Y : Ω → 𝒴) (x : 𝒳) (y : 𝒴) :
    0 ≤ asymptoticPValue μ s X Y x y :=
  measureReal_nonneg

/-- Under a probability measure `μ`, every asymptotic conformal $p$-value is at most `1`. -/
theorem asymptoticPValue_le_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : 𝒳 → 𝒴 → ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒴) (x : 𝒳) (y : 𝒴) :
    asymptoticPValue μ s X Y x y ≤ 1 := by
  rw [asymptoticPValue_def, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- Lower limit conformity scores yield weakly larger asymptotic conformal $p$-values. -/
theorem asymptoticPValue_anti_score (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : 𝒳 → 𝒴 → ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒴) (x : 𝒳) {y₁ y₂ : 𝒴}
    (h : s x y₁ ≤ s x y₂) :
    asymptoticPValue μ s X Y x y₂ ≤ asymptoticPValue μ s X Y x y₁ := by
  refine measureReal_mono fun ω hω ↦ ?_
  exact h.trans hω

/-- When the limit conformity score is the negated conditional probability `s x y = -q x y`, the
asymptotic conformal $p$-value equals the lower-tail conditional probability
`μ.real {ω | q (X ω) (Y ω) ≤ q x y}`. -/
theorem asymptoticPValue_neg_condProb (μ : Measure Ω) (s q : 𝒳 → 𝒴 → ℝ)
    (hs : ∀ x' y', s x' y' = -q x' y') (X : Ω → 𝒳) (Y : Ω → 𝒴) (x : 𝒳) (y : 𝒴) :
    asymptoticPValue μ s X Y x y = μ.real {ω | q (X ω) (Y ω) ≤ q x y} := by
  rw [asymptoticPValue_def]
  congr 1 with ω
  simp only [Set.mem_ofPred_eq, hs, neg_le_neg_iff]

end AsymptoticPValue

/-! ### Empirical Survival Functions and Convergence of $p$-Values -/

section EmpiricalSurvivalConvergence

variable {ι 𝒳 𝒴 : Type*}

/-- Empirical upper-tail survival `1 - empiricalCdfOfFintype z t` expressed as the normalized
count of sample values strictly exceeding `t`. -/
theorem one_sub_empiricalCdfOfFintype_eq_card_div {n : ℕ} [NeZero n]
    (z : Fin n → ℝ) (t : ℝ) :
    1 - ProbabilityTheory.empiricalCdfOfFintype z t =
      ((@Finset.filter _ (fun i : Fin n ↦ t < z i)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h1 : (1 : ℝ) = ((n : ℝ))⁻¹ * ∑ _ : Fin n, (1 : ℝ) := by
    simp [inv_mul_cancel₀ (ne_of_gt hn_pos)]
  rw [ProbabilityTheory.empiricalCdfOfFintype_apply, Fintype.card_fin, h1, ← mul_sub,
    ← Finset.sum_sub_distrib, div_eq_inv_mul]
  congr 1
  have hterm : ∀ i : Fin n,
      (1 : ℝ) - (Set.Iic t).indicator (1 : ℝ → ℝ) (z i) =
        if t < z i then (1 : ℝ) else 0 := by
    intro i
    by_cases hle : z i ≤ t
    · have hnot : ¬ t < z i := not_lt.mpr hle
      simp [Set.indicator_of_mem (Set.mem_Iic.mpr hle), hnot]
    · have hgt : t < z i := lt_of_not_ge hle
      simp [hgt]
  simp_rw [hterm, Finset.sum_boole]

/-- Upper bound on `conformalPValue` in terms of the empirical upper-tail survival of calibration
scores at any threshold `t < A x y`. -/
theorem conformalPValue_le_one_sub_empiricalCdfOfFintype_add_inv {n : ℕ} [NeZero n]
    (A : 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴) {x : 𝒳} {y : 𝒴} {t : ℝ}
    (ht : t < A x y) :
    conformalPValue A X Y x y ≤
      (1 - ProbabilityTheory.empiricalCdfOfFintype (fun i : Fin n ↦ A (X i) (Y i)) t) +
        1 / ((n : ℝ) + 1) := by
  classical
  rw [conformalPValue_eq_card_div, one_sub_empiricalCdfOfFintype_eq_card_div]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hcard :
      ((Finset.univ.filter fun i : Fin n ↦ A x y ≤ A (X i) (Y i)).card : ℝ) ≤
        ((Finset.univ.filter fun i : Fin n ↦ t < A (X i) (Y i)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lt_of_lt_of_le ht hi
  set c₁ : ℝ := ((Finset.univ.filter fun i : Fin n ↦ A x y ≤ A (X i) (Y i)).card : ℝ)
  have hc₁_nonneg : 0 ≤ c₁ := Nat.cast_nonneg _
  have hdiv1 : (c₁ + 1) / ((n : ℝ) + 1) ≤ c₁ / (n : ℝ) + 1 / ((n : ℝ) + 1) := by
    rw [add_div]
    gcongr
    linarith
  refine hdiv1.trans ?_
  gcongr

/-- Lower bound on `conformalPValue` in terms of the empirical upper-tail survival of calibration
scores at any threshold `t ≥ A x y`. -/
theorem one_sub_empiricalCdfOfFintype_sub_inv_le_conformalPValue {n : ℕ} [NeZero n]
    (A : 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴) {x : 𝒳} {y : 𝒴} {t : ℝ}
    (ht : A x y ≤ t) :
    (1 - ProbabilityTheory.empiricalCdfOfFintype (fun i : Fin n ↦ A (X i) (Y i)) t) -
        1 / ((n : ℝ) + 1) ≤
      conformalPValue A X Y x y := by
  classical
  rw [conformalPValue_eq_card_div, one_sub_empiricalCdfOfFintype_eq_card_div]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hcard :
      ((Finset.univ.filter fun i : Fin n ↦ t < A (X i) (Y i)).card : ℝ) ≤
        ((Finset.univ.filter fun i : Fin n ↦ A x y ≤ A (X i) (Y i)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact le_of_lt (lt_of_le_of_lt ht hi)
  set c₁ : ℝ := ((Finset.univ.filter fun i : Fin n ↦ t < A (X i) (Y i)).card : ℝ)
  have hc₁_le_n : c₁ ≤ (n : ℝ) := by
    have hle : (Finset.univ.filter fun i : Fin n ↦ t < A (X i) (Y i)).card ≤ n := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ t < A (X i) (Y i))
    exact Nat.cast_le.mpr hle
  have hstep : c₁ / (n : ℝ) - 1 / ((n : ℝ) + 1) ≤ (c₁ + 1) / ((n : ℝ) + 1) := by
    rw [sub_le_iff_le_add]
    have h1 : (c₁ + 1) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) = (c₁ + 2) / ((n : ℝ) + 1) := by
      ring
    rw [h1, div_le_div_iff₀ hn_pos (by positivity)]
    nlinarith
  refine hstep.trans ?_
  gcongr

/-- Finite-sample sandwich bounding `multiScalePValue A X Y k x y` between the empirical upper-tail
survival functions of the limit score `s` evaluated at `s x y ± ε` whenever the estimated scores at
the test point and calibration sample lie within `ε / 2` of `s`. -/
theorem multiScalePValue_sandwich_of_score_bound {n : ℕ} [NeZero n]
    (A : ι → 𝒳 → 𝒴 → ℝ) (s : 𝒳 → 𝒴 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → 𝒴)
    (k : ι) (x : 𝒳) (y : 𝒴) {ε : ℝ}
    (hx : |A k x y - s x y| < ε / 2)
    (hcal : ∀ i : Fin n, |A k (X i) (Y i) - s (X i) (Y i)| < ε / 2) :
    (1 - ProbabilityTheory.empiricalCdfOfFintype (fun i : Fin n ↦ s (X i) (Y i)) (s x y + ε)) -
        1 / ((n : ℝ) + 1) ≤
      multiScalePValue A X Y k x y ∧
    multiScalePValue A X Y k x y ≤
      (1 - ProbabilityTheory.empiricalCdfOfFintype (fun i : Fin n ↦ s (X i) (Y i)) (s x y - ε)) +
        1 / ((n : ℝ) + 1) := by
  classical
  have hx_bounds := abs_lt.mp hx
  have hcal_bounds : ∀ i : Fin n,
      -(ε / 2) < A k (X i) (Y i) - s (X i) (Y i) ∧
        A k (X i) (Y i) - s (X i) (Y i) < ε / 2 :=
    fun i ↦ abs_lt.mp (hcal i)
  have hup_est := conformalPValue_le_one_sub_empiricalCdfOfFintype_add_inv (A k) X Y
    (x := x) (y := y) (t := s x y - ε / 2) (by linarith)
  have hlo_est := one_sub_empiricalCdfOfFintype_sub_inv_le_conformalPValue (A k) X Y
    (x := x) (y := y) (t := s x y + ε / 2) (by linarith)
  have hsurv_up :
      1 - ProbabilityTheory.empiricalCdfOfFintype (fun i : Fin n ↦ A k (X i) (Y i))
            (s x y - ε / 2) ≤
        1 - ProbabilityTheory.empiricalCdfOfFintype
              (fun i : Fin n ↦ s (X i) (Y i)) (s x y - ε) := by
    rw [one_sub_empiricalCdfOfFintype_eq_card_div, one_sub_empiricalCdfOfFintype_eq_card_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      linarith [(hcal_bounds i).2]
  have hsurv_lo :
      1 - ProbabilityTheory.empiricalCdfOfFintype (fun i : Fin n ↦ s (X i) (Y i)) (s x y + ε) ≤
        1 - ProbabilityTheory.empiricalCdfOfFintype (fun i : Fin n ↦ A k (X i) (Y i))
            (s x y + ε / 2) := by
    rw [one_sub_empiricalCdfOfFintype_eq_card_div, one_sub_empiricalCdfOfFintype_eq_card_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      linarith [(hcal_bounds i).1]
  rw [multiScalePValue_def]
  exact ⟨by linarith, by linarith⟩

/-- Convergence of multi-scale $p$-values under uniform score perturbation and empirical
upper-tail survival convergence along harmonic shifts around `s x y`. -/
theorem tendsto_multiScalePValue_of_tendsto_grid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : ℕ → ℕ} [∀ n, NeZero (m n)] (hm : Tendsto m atTop atTop)
    (A_seq : ℕ → ι → 𝒳 → 𝒴 → ℝ) (s : 𝒳 → 𝒴 → ℝ)
    (X_seq : (n : ℕ) → Fin (m n) → 𝒳) (Y_seq : (n : ℕ) → Fin (m n) → 𝒴)
    (X : Ω → 𝒳) (Y : Ω → 𝒴) (k : ι) (x : 𝒳) (y : 𝒴)
    (hA : ∀ ε, 0 < ε → ∀ᶠ n in atTop,
      (∀ y', |A_seq n k x y' - s x y'| < ε) ∧
        (∀ i : Fin (m n), |A_seq n k (X_seq n i) (Y_seq n i) - s (X_seq n i) (Y_seq n i)| < ε))
    (hSurv : ∀ r : ℕ,
      (Tendsto (fun n ↦ 1 - ProbabilityTheory.empiricalCdfOfFintype
          (fun i : Fin (m n) ↦ s (X_seq n i) (Y_seq n i)) (s x y + 1 / ((r : ℝ) + 1)))
        atTop (nhds (μ.real {ω | s x y + 1 / ((r : ℝ) + 1) ≤ s (X ω) (Y ω)}))) ∧
      (Tendsto (fun n ↦ 1 - ProbabilityTheory.empiricalCdfOfFintype
          (fun i : Fin (m n) ↦ s (X_seq n i) (Y_seq n i)) (s x y - 1 / ((r : ℝ) + 1)))
        atTop (nhds (μ.real {ω | s x y - 1 / ((r : ℝ) + 1) ≤ s (X ω) (Y ω)}))))
    (hCont : ContinuousAt (fun t : ℝ ↦ μ.real {ω | t ≤ s (X ω) (Y ω)}) (s x y)) :
    Tendsto (fun n ↦ multiScalePValue (A_seq n) (X_seq n) (Y_seq n) k x y)
      atTop (nhds (asymptoticPValue μ s X Y x y)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hCont (η / 3) (by linarith)
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hδ_pos
  set ε : ℝ := 1 / ((r : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < δ := hr
  have hA_ev := hA (ε / 2) (by positivity)
  have hSurv_lo_ev : ∀ᶠ n in atTop,
      dist (1 - ProbabilityTheory.empiricalCdfOfFintype
          (fun i : Fin (m n) ↦ s (X_seq n i) (Y_seq n i)) (s x y + ε))
        (μ.real {ω | s x y + ε ≤ s (X ω) (Y ω)}) < η / 3 :=
    eventually_atTop.mpr (Metric.tendsto_atTop.mp (hSurv r).1 (η / 3) (by linarith))
  have hSurv_hi_ev : ∀ᶠ n in atTop,
      dist (1 - ProbabilityTheory.empiricalCdfOfFintype
          (fun i : Fin (m n) ↦ s (X_seq n i) (Y_seq n i)) (s x y - ε))
        (μ.real {ω | s x y - ε ≤ s (X ω) (Y ω)}) < η / 3 :=
    eventually_atTop.mpr (Metric.tendsto_atTop.mp (hSurv r).2 (η / 3) (by linarith))
  have hm_ev : ∀ᶠ n in atTop, 3 / η < (m n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hm).eventually_gt_atTop (3 / η)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hA_ev.and (hSurv_lo_ev.and (hSurv_hi_ev.and hm_ev)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨⟨hAx, hAcal⟩, hlo, hhi, hm_gt⟩
  have hsand := multiScalePValue_sandwich_of_score_bound (A_seq n) s (X_seq n) (Y_seq n) k x y
    (hAx y) hAcal
  have hcont_plus :
      |μ.real {ω | s x y + ε ≤ s (X ω) (Y ω)} - asymptoticPValue μ s X Y x y| < η / 3 := by
    rw [asymptoticPValue_def]
    refine hδ ?_
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
    exact hε_lt
  have hcont_minus :
      |μ.real {ω | s x y - ε ≤ s (X ω) (Y ω)} - asymptoticPValue μ s X Y x y| < η / 3 := by
    rw [asymptoticPValue_def]
    refine hδ ?_
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]
    exact hε_lt
  have hinv_lt : 1 / ((m n : ℝ) + 1) < η / 3 := by
    have hm_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr (NeZero.pos (m n))
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul : 3 < η * (m n : ℝ) := by
      have hdiv := (div_lt_iff₀ hη).mp hm_gt
      linarith
    nlinarith
  rw [Real.dist_eq, abs_lt]
  have hlo_abs := abs_lt.mp (Real.dist_eq _ _ ▸ hlo)
  have hhi_abs := abs_lt.mp (Real.dist_eq _ _ ▸ hhi)
  have hcp_abs := abs_lt.mp hcont_plus
  have hcm_abs := abs_lt.mp hcont_minus
  constructor <;> linarith [hsand.1, hsand.2]

/-- **Deterministic convergence of multi-scale $p$-values**: if the estimated conformity scores at
scale `k` converge to `s` on the test candidate `(x, y)` and uniformly across the growing
calibration sample `(X_seq n, Y_seq n)`, the empirical upper-tail survival function of the limit
scores converges pointwise to `t ↦ μ.real {ω | t ≤ s (X ω) (Y ω)}`, and the population survival
function is continuous at `s x y`, then `multiScalePValue` converges to
`asymptoticPValue μ s X Y x y`. -/
theorem tendsto_multiScalePValue_of_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : ℕ → ℕ} [∀ n, NeZero (m n)] (hm : Tendsto m atTop atTop)
    (A_seq : ℕ → ι → 𝒳 → 𝒴 → ℝ) (s : 𝒳 → 𝒴 → ℝ)
    (X_seq : (n : ℕ) → Fin (m n) → 𝒳) (Y_seq : (n : ℕ) → Fin (m n) → 𝒴)
    (X : Ω → 𝒳) (Y : Ω → 𝒴) (k : ι) (x : 𝒳) (y : 𝒴)
    (hA : ∀ ε, 0 < ε → ∀ᶠ n in atTop,
      (∀ y', |A_seq n k x y' - s x y'| < ε) ∧
        (∀ i : Fin (m n), |A_seq n k (X_seq n i) (Y_seq n i) - s (X_seq n i) (Y_seq n i)| < ε))
    (hSurv : ∀ t : ℝ,
      Tendsto (fun n ↦ 1 - ProbabilityTheory.empiricalCdfOfFintype
          (fun i : Fin (m n) ↦ s (X_seq n i) (Y_seq n i)) t)
        atTop (nhds (μ.real {ω | t ≤ s (X ω) (Y ω)})))
    (hCont : ContinuousAt (fun t : ℝ ↦ μ.real {ω | t ≤ s (X ω) (Y ω)}) (s x y)) :
    Tendsto (fun n ↦ multiScalePValue (A_seq n) (X_seq n) (Y_seq n) k x y)
      atTop (nhds (asymptoticPValue μ s X Y x y)) :=
  tendsto_multiScalePValue_of_tendsto_grid μ hm A_seq s X_seq Y_seq X Y k x y hA
    (fun _ ↦ ⟨hSurv _, hSurv _⟩) hCont

/-- Specialization of `tendsto_multiScalePValue_of_tendsto` when the conformity scores `A_seq n k`
converge to `s` uniformly across all feature-label pairs `(x', y')`. -/
theorem tendsto_multiScalePValue_of_uniform_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : ℕ → ℕ} [∀ n, NeZero (m n)] (hm : Tendsto m atTop atTop)
    (A_seq : ℕ → ι → 𝒳 → 𝒴 → ℝ) (s : 𝒳 → 𝒴 → ℝ)
    (X_seq : (n : ℕ) → Fin (m n) → 𝒳) (Y_seq : (n : ℕ) → Fin (m n) → 𝒴)
    (X : Ω → 𝒳) (Y : Ω → 𝒴) (k : ι) (x : 𝒳) (y : 𝒴)
    (hA_unif : ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ (x' : 𝒳) (y' : 𝒴), |A_seq n k x' y' - s x' y'| < ε)
    (hSurv : ∀ t : ℝ,
      Tendsto (fun n ↦ 1 - ProbabilityTheory.empiricalCdfOfFintype
          (fun i : Fin (m n) ↦ s (X_seq n i) (Y_seq n i)) t)
        atTop (nhds (μ.real {ω | t ≤ s (X ω) (Y ω)})))
    (hCont : ContinuousAt (fun t : ℝ ↦ μ.real {ω | t ≤ s (X ω) (Y ω)}) (s x y)) :
    Tendsto (fun n ↦ multiScalePValue (A_seq n) (X_seq n) (Y_seq n) k x y)
      atTop (nhds (asymptoticPValue μ s X Y x y)) := by
  refine tendsto_multiScalePValue_of_tendsto μ hm A_seq s X_seq Y_seq X Y k x y ?_ hSurv hCont
  intro ε hε
  filter_upwards [hA_unif ε hε] with n hn
  exact ⟨fun y' ↦ hn x y', fun i ↦ hn (X_seq n i) (Y_seq n i)⟩

/-- **Almost-sure convergence of multi-scale $p$-values**: when uniform score convergence and
empirical upper-tail survival convergence hold almost surely under `ℙ` and the population survival
function is continuous at `s x y`, `multiScalePValue` converges `ℙ`-almost surely to
`asymptoticPValue μ s X Y x y`. -/
theorem tendsto_multiScalePValue_ae {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    (ℙ : Measure Ω₀) (μ : Measure Ω)
    {m : ℕ → ℕ} [∀ n, NeZero (m n)] (hm : Tendsto m atTop atTop)
    (A_seq : Ω₀ → ℕ → ι → 𝒳 → 𝒴 → ℝ) (s : 𝒳 → 𝒴 → ℝ)
    (X_seq : Ω₀ → (n : ℕ) → Fin (m n) → 𝒳) (Y_seq : Ω₀ → (n : ℕ) → Fin (m n) → 𝒴)
    (X : Ω → 𝒳) (Y : Ω → 𝒴) (k : ι) (x : 𝒳) (y : 𝒴)
    (hA_ae : ∀ᵐ ω₀ ∂ℙ, ∀ ε, 0 < ε → ∀ᶠ n in atTop,
      (∀ y', |A_seq ω₀ n k x y' - s x y'| < ε) ∧
        (∀ i : Fin (m n), |A_seq ω₀ n k (X_seq ω₀ n i) (Y_seq ω₀ n i) -
          s (X_seq ω₀ n i) (Y_seq ω₀ n i)| < ε))
    (hSurv_ae : ∀ t : ℝ, ∀ᵐ ω₀ ∂ℙ,
      Tendsto (fun n ↦ 1 - ProbabilityTheory.empiricalCdfOfFintype
          (fun i : Fin (m n) ↦ s (X_seq ω₀ n i) (Y_seq ω₀ n i)) t)
        atTop (nhds (μ.real {ω | t ≤ s (X ω) (Y ω)})))
    (hCont : ContinuousAt (fun t : ℝ ↦ μ.real {ω | t ≤ s (X ω) (Y ω)}) (s x y)) :
    ∀ᵐ ω₀ ∂ℙ,
      Tendsto (fun n ↦ multiScalePValue (A_seq ω₀ n) (X_seq ω₀ n) (Y_seq ω₀ n) k x y)
        atTop (nhds (asymptoticPValue μ s X Y x y)) := by
  have hgrid_ae : ∀ᵐ ω₀ ∂ℙ, ∀ r : ℕ,
      (Tendsto (fun n ↦ 1 - ProbabilityTheory.empiricalCdfOfFintype
          (fun i : Fin (m n) ↦ s (X_seq ω₀ n i) (Y_seq ω₀ n i)) (s x y + 1 / ((r : ℝ) + 1)))
        atTop (nhds (μ.real {ω | s x y + 1 / ((r : ℝ) + 1) ≤ s (X ω) (Y ω)}))) ∧
      (Tendsto (fun n ↦ 1 - ProbabilityTheory.empiricalCdfOfFintype
          (fun i : Fin (m n) ↦ s (X_seq ω₀ n i) (Y_seq ω₀ n i)) (s x y - 1 / ((r : ℝ) + 1)))
        atTop (nhds (μ.real {ω | s x y - 1 / ((r : ℝ) + 1) ≤ s (X ω) (Y ω)}))) :=
    ae_all_iff.mpr fun r ↦ (hSurv_ae _).and (hSurv_ae _)
  filter_upwards [hA_ae, hgrid_ae] with ω₀ hAω hSurvω
  exact tendsto_multiScalePValue_of_tendsto_grid μ hm (A_seq ω₀) s (X_seq ω₀) (Y_seq ω₀)
    X Y k x y hAω hSurvω hCont

end EmpiricalSurvivalConvergence

/-! ### Asymptotic Prediction Sets and Stabilization -/

section AsymptoticPredictionSets

variable {ι 𝒳 𝒴 : Type*}

/-- Asymptotic scale-specific prediction set at scale `k : ι` for limiting $p$-values `p_inf`
and miscoverage thresholds `α : ι → ℝ`:
$$C^{(k)}(x) = \{y \in \mathcal{Y} : p(y) > \alpha_k\}.$$ -/
def asymptoticScalePredSet (p_inf : 𝒴 → ℝ) (α : ι → ℝ) (k : ι) : Set 𝒴 :=
  {y : 𝒴 | α k < p_inf y}

/-- Definitional unfolding of `asymptoticScalePredSet`. -/
theorem asymptoticScalePredSet_def (p_inf : 𝒴 → ℝ) (α : ι → ℝ) (k : ι) :
    asymptoticScalePredSet p_inf α k = {y : 𝒴 | α k < p_inf y} :=
  rfl

/-- Membership characterization for `asymptoticScalePredSet`. -/
@[simp, grind =]
theorem mem_asymptoticScalePredSet_iff (p_inf : 𝒴 → ℝ) (α : ι → ℝ) (k : ι) (y : 𝒴) :
    y ∈ asymptoticScalePredSet p_inf α k ↔ α k < p_inf y :=
  Iff.rfl

/-- Asymptotic multi-scale prediction set obtained by intersecting all asymptotic scale-specific
prediction sets:
$$C(x) = \bigcap_{k \in \iota} C^{(k)}(x).$$ -/
def asymptoticMultiScalePredSet (p_inf : 𝒴 → ℝ) (α : ι → ℝ) : Set 𝒴 :=
  ⋂ k : ι, asymptoticScalePredSet p_inf α k

/-- Definitional unfolding of `asymptoticMultiScalePredSet`. -/
theorem asymptoticMultiScalePredSet_def (p_inf : 𝒴 → ℝ) (α : ι → ℝ) :
    asymptoticMultiScalePredSet p_inf α = ⋂ k : ι, asymptoticScalePredSet p_inf α k :=
  rfl

/-- Membership characterization for `asymptoticMultiScalePredSet`. -/
@[simp, grind =]
theorem mem_asymptoticMultiScalePredSet_iff (p_inf : 𝒴 → ℝ) (α : ι → ℝ) (y : 𝒴) :
    y ∈ asymptoticMultiScalePredSet p_inf α ↔ ∀ k : ι, y ∈ asymptoticScalePredSet p_inf α k :=
  Set.mem_iInter

/-- The asymptotic multi-scale prediction set is a subset of every asymptotic scale-specific
prediction set. -/
theorem asymptoticMultiScalePredSet_subset_asymptoticScalePredSet
    (p_inf : 𝒴 → ℝ) (α : ι → ℝ) (k : ι) :
    asymptoticMultiScalePredSet p_inf α ⊆ asymptoticScalePredSet p_inf α k :=
  Set.iInter_subset (fun j ↦ asymptoticScalePredSet p_inf α j) k

/-- **Max-threshold characterization**: on a nonempty finite index set of scales, the asymptotic
multi-scale prediction set consists precisely of those labels whose limiting $p$-value strictly
exceeds `max_k α_k`. -/
theorem asymptoticMultiScalePredSet_eq_gt_sup' [Fintype ι] [Nonempty ι]
    (p_inf : 𝒴 → ℝ) (α : ι → ℝ) :
    asymptoticMultiScalePredSet p_inf α =
      {y : 𝒴 | Finset.univ.sup' Finset.univ_nonempty α < p_inf y} := by
  ext y
  simp only [mem_asymptoticMultiScalePredSet_iff, mem_asymptoticScalePredSet_iff,
    Set.mem_ofPred_eq, Finset.sup'_lt_iff, Finset.mem_univ, forall_true_left]

/-- **Eventual set stabilization**: on finite scale and label spaces, if `multiScalePValue`
converges to `p_inf y` for every `(k, y)` and no threshold `α k` equals `p_inf y`, then
`multiScalePredSet` equals `asymptoticMultiScalePredSet p_inf α` for all sufficiently large `n`.
-/
theorem eventually_multiScalePredSet_eq_asymptotic [Finite ι] [Finite 𝒴]
    {m : ℕ → ℕ} (A_seq : ℕ → ι → 𝒳 → 𝒴 → ℝ)
    (X_seq : (n : ℕ) → Fin (m n) → 𝒳) (Y_seq : (n : ℕ) → Fin (m n) → 𝒴)
    (α : ι → ℝ) (x : 𝒳) (p_inf : 𝒴 → ℝ)
    (hp : ∀ (k : ι) (y : 𝒴),
      Tendsto (fun n ↦ multiScalePValue (A_seq n) (X_seq n) (Y_seq n) k x y)
        atTop (nhds (p_inf y)))
    (hnb : ∀ (k : ι) (y : 𝒴), p_inf y ≠ α k) :
    ∀ᶠ n in atTop,
      multiScalePredSet (A_seq n) (X_seq n) (Y_seq n) α x =
        asymptoticMultiScalePredSet p_inf α := by
  have hpoint : ∀ (k : ι) (y : 𝒴), ∀ᶠ n in atTop,
      (α k < multiScalePValue (A_seq n) (X_seq n) (Y_seq n) k x y ↔ α k < p_inf y) := by
    intro k y
    rcases lt_or_gt_of_ne (hnb k y).symm with hlt | hgt
    · filter_upwards [(hp k y).eventually_const_lt hlt] with n hn
      exact ⟨fun _ ↦ hlt, fun _ ↦ hn⟩
    · filter_upwards [(hp k y).eventually_lt_const hgt] with n hn
      exact ⟨fun h ↦ absurd h (not_lt.mpr (le_of_lt hn)),
        fun h ↦ absurd h (not_lt.mpr (le_of_lt hgt))⟩
  have hall : ∀ᶠ n in atTop, ∀ (k : ι) (y : 𝒴),
      (α k < multiScalePValue (A_seq n) (X_seq n) (Y_seq n) k x y ↔ α k < p_inf y) :=
    eventually_all.mpr fun k ↦ eventually_all.mpr fun y ↦ hpoint k y
  filter_upwards [hall] with n hn
  ext y
  simp only [mem_multiScalePredSet_iff, mem_scalePredSet_iff,
    mem_asymptoticMultiScalePredSet_iff, mem_asymptoticScalePredSet_iff]
  exact forall_congr' fun k ↦ hn k y

/-- **Almost-sure eventual set stabilization**: on finite scale and label spaces, if
`multiScalePValue` converges `ℙ`-almost surely to `p_inf y` for every `(k, y)` and `p_inf y ≠ α k`
for all `(k, y)`, then `ℙ`-almost surely `multiScalePredSet` equals
`asymptoticMultiScalePredSet p_inf α` for all sufficiently large `n`. -/
theorem eventually_multiScalePredSet_eq_asymptotic_ae {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ℙ : Measure Ω₀) [Finite ι] [Finite 𝒴]
    {m : ℕ → ℕ} (A_seq : Ω₀ → ℕ → ι → 𝒳 → 𝒴 → ℝ)
    (X_seq : Ω₀ → (n : ℕ) → Fin (m n) → 𝒳) (Y_seq : Ω₀ → (n : ℕ) → Fin (m n) → 𝒴)
    (α : ι → ℝ) (x : 𝒳) (p_inf : 𝒴 → ℝ)
    (hp_ae : ∀ (k : ι) (y : 𝒴), ∀ᵐ ω₀ ∂ℙ,
      Tendsto (fun n ↦ multiScalePValue (A_seq ω₀ n) (X_seq ω₀ n) (Y_seq ω₀ n) k x y)
        atTop (nhds (p_inf y)))
    (hnb : ∀ (k : ι) (y : 𝒴), p_inf y ≠ α k) :
    ∀ᵐ ω₀ ∂ℙ, ∀ᶠ n in atTop,
      multiScalePredSet (A_seq ω₀ n) (X_seq ω₀ n) (Y_seq ω₀ n) α x =
        asymptoticMultiScalePredSet p_inf α := by
  have hall_ae : ∀ᵐ ω₀ ∂ℙ, ∀ (k : ι) (y : 𝒴),
      Tendsto (fun n ↦ multiScalePValue (A_seq ω₀ n) (X_seq ω₀ n) (Y_seq ω₀ n) k x y)
        atTop (nhds (p_inf y)) :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun y ↦ hp_ae k y
  filter_upwards [hall_ae] with ω₀ hω₀
  exact eventually_multiScalePredSet_eq_asymptotic
    (A_seq ω₀) (X_seq ω₀) (Y_seq ω₀) α x p_inf hω₀ hnb

end AsymptoticPredictionSets

/-! ### Oracle Top-Probability Sets, Minimal Cardinality, and Conditional Coverage -/

section OracleOptimality

variable {ι 𝒳 𝒴 : Type*}

/-- Top-probability level set of a mass/density function `q : 𝒴 → ℝ` at threshold `t : ℝ`:
$$C^*(x) = \{y \in \mathcal{Y} : q(y) \ge t\}.$$ -/
def oracleTopProbSet (q : 𝒴 → ℝ) (t : ℝ) : Set 𝒴 :=
  {y : 𝒴 | t ≤ q y}

/-- Definitional unfolding of `oracleTopProbSet`. -/
theorem oracleTopProbSet_def (q : 𝒴 → ℝ) (t : ℝ) :
    oracleTopProbSet q t = {y : 𝒴 | t ≤ q y} :=
  rfl

/-- Membership characterization for `oracleTopProbSet`. -/
@[simp, grind =]
theorem mem_oracleTopProbSet_iff (q : 𝒴 → ℝ) (t : ℝ) (y : 𝒴) :
    y ∈ oracleTopProbSet q t ↔ t ≤ q y :=
  Iff.rfl

/-- Raising the probability threshold shrinks `oracleTopProbSet`. -/
theorem oracleTopProbSet_anti (q : 𝒴 → ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    oracleTopProbSet q t₂ ⊆ oracleTopProbSet q t₁ :=
  fun _ hy ↦ ht.trans hy

/-- **Upward-closedness in conditional probability**: when the limit conformity score is
`s x y = -q x y`, the asymptotic multi-scale prediction set is upward-closed with respect to
`q x`: if `y₁ ∈ asymptoticMultiScalePredSet (asymptoticPValue μ s X Y x) α` and `q x y₁ ≤ q x y₂`,
then `y₂ ∈ asymptoticMultiScalePredSet (asymptoticPValue μ s X Y x) α`. -/
theorem asymptoticMultiScalePredSet_top_prob {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s q : 𝒳 → 𝒴 → ℝ)
    (hs : ∀ x' y', s x' y' = -q x' y') (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (α : ι → ℝ) (x : 𝒳) {y₁ y₂ : 𝒴}
    (hy₁ : y₁ ∈ asymptoticMultiScalePredSet (asymptoticPValue μ s X Y x) α)
    (hq : q x y₁ ≤ q x y₂) :
    y₂ ∈ asymptoticMultiScalePredSet (asymptoticPValue μ s X Y x) α := by
  simp only [mem_asymptoticMultiScalePredSet_iff, mem_asymptoticScalePredSet_iff] at hy₁ ⊢
  intro k
  have hs_le : s x y₂ ≤ s x y₁ := by
    rw [hs, hs]
    exact neg_le_neg hq
  exact lt_of_lt_of_le (hy₁ k) (asymptoticPValue_anti_score μ s X Y x hs_le)

/-- On a finite label space, any nonempty asymptotic multi-scale prediction set under negated
conditional probability scores `s x y = -q x y` coincides with a top-probability set
`oracleTopProbSet (q x) t`. -/
theorem asymptoticMultiScalePredSet_eq_oracleTopProbSet {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [Finite 𝒴] (s q : 𝒳 → 𝒴 → ℝ)
    (hs : ∀ x' y', s x' y' = -q x' y') (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (α : ι → ℝ) (x : 𝒳)
    (hne : (asymptoticMultiScalePredSet (asymptoticPValue μ s X Y x) α).Nonempty) :
    ∃ t : ℝ, asymptoticMultiScalePredSet (asymptoticPValue μ s X Y x) α =
      oracleTopProbSet (q x) t := by
  classical
  let : Fintype 𝒴 := Fintype.ofFinite 𝒴
  set U := asymptoticMultiScalePredSet (asymptoticPValue μ s X Y x) α
  let Ufin : Finset 𝒴 := Finset.univ.filter (· ∈ U)
  have hUfin : Ufin.Nonempty := by
    rcases hne with ⟨y₀, hy₀⟩
    exact ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀⟩⟩
  refine ⟨Ufin.inf' hUfin (q x), ?_⟩
  ext y
  rw [mem_oracleTopProbSet_iff]
  constructor
  · intro hy
    exact Finset.inf'_le (q x) (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
  · intro ht
    obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := Finset.exists_mem_eq_inf' hUfin (q x)
    have hy₀ : y₀ ∈ U := (Finset.mem_filter.mp hy₀_mem).2
    exact asymptoticMultiScalePredSet_top_prob μ s q hs X Y α x hy₀ (hy₀_eq.symm.trans_le ht)

/-- **Strict-superlevel cardinality bound (Neyman–Pearson step)**: on a finite label space, if
the superlevel set `{y | t* ≤ q y}` has total `q`-mass at least `1 - α`, and the strict
superlevel set `{y | t* < q y}` has total `q`-mass strictly less than `1 - α`, then every subset
`S : Finset 𝒴` of `q`-mass at least `1 - α` has cardinality at least `|{y | t* < q y}| + 1`. -/
theorem card_strict_superlevel_succ_le_of_mass_ge [Fintype 𝒴]
    (q : 𝒴 → ℝ) (α t_star : ℝ)
    (hge : 1 - α ≤ ∑ y ∈ @Finset.filter _ (fun y : 𝒴 ↦ t_star ≤ q y)
      (fun _ ↦ Classical.propDecidable _) Finset.univ, q y)
    (hlt : ∑ y ∈ @Finset.filter _ (fun y : 𝒴 ↦ t_star < q y)
      (fun _ ↦ Classical.propDecidable _) Finset.univ, q y < 1 - α)
    (S : Finset 𝒴) (hS : 1 - α ≤ ∑ y ∈ S, q y) :
    (@Finset.filter _ (fun y : 𝒴 ↦ t_star < q y)
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card + 1 ≤ S.card := by
  classical
  let A : Finset 𝒴 := Finset.univ.filter (fun y ↦ t_star < q y)
  let B : Finset 𝒴 := Finset.univ.filter (fun y ↦ q y = t_star)
  let C : Finset 𝒴 := Finset.univ.filter (fun y ↦ t_star ≤ q y)
  have hC_eq : C = A ∪ B := by
    ext y
    simp only [A, B, C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hyA hyB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hyA hyB
    linarith
  have hB_sum : ∑ y ∈ B, q y = (B.card : ℝ) * t_star := by
    have hcongr : ∑ y ∈ B, q y = ∑ _y ∈ B, t_star :=
      Finset.sum_congr rfl fun y hy ↦ (Finset.mem_filter.mp hy).2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hC_sum : ∑ y ∈ C, q y = ∑ y ∈ A, q y + (B.card : ℝ) * t_star := by
    rw [hC_eq, Finset.sum_union hAB_disj, hB_sum]
  have ht_pos : 0 < t_star := by
    have hmul_pos : 0 < (B.card : ℝ) * t_star := by linarith
    by_contra hle
    push Not at hle
    have hmul_nonpos : (B.card : ℝ) * t_star ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle
    linarith
  have hS_split : S = (S ∩ A) ∪ ((S ∩ B) ∪ (S \ C)) := by
    ext y
    simp only [A, B, C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hyS
      rcases lt_trichotomy t_star (q y) with h1 | h2 | h3
      · exact Or.inl ⟨hyS, h1⟩
      · exact Or.inr (Or.inl ⟨hyS, h2.symm⟩)
      · exact Or.inr (Or.inr ⟨hyS, not_le.mpr h3⟩)
    · rintro (⟨hyS, _⟩ | ⟨hyS, _⟩ | ⟨hyS, _⟩) <;> exact hyS
  have h_disj1 : Disjoint (S ∩ A) ((S ∩ B) ∪ (S \ C)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [A, B, C, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
    rcases hy2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [hy1.2]
  have h_disj2 : Disjoint (S ∩ B) (S \ C) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [B, C, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
    exact hy2.2 (le_of_eq hy1.2.symm)
  have hS_card : S.card = (S ∩ A).card + (S ∩ B).card + (S \ C).card := by
    conv_lhs => rw [hS_split]
    rw [Finset.card_union_of_disjoint h_disj1,
      Finset.card_union_of_disjoint h_disj2, Nat.add_assoc]
  have hS_sum : ∑ y ∈ S, q y =
      ∑ y ∈ S ∩ A, q y + ∑ y ∈ S ∩ B, q y + ∑ y ∈ S \ C, q y := by
    conv_lhs => rw [hS_split]
    rw [Finset.sum_union h_disj1, Finset.sum_union h_disj2, add_assoc]
  have hSB_sum : ∑ y ∈ S ∩ B, q y = ((S ∩ B).card : ℝ) * t_star := by
    have hcongr : ∑ y ∈ S ∩ B, q y = ∑ _y ∈ S ∩ B, t_star := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hSC_sum : ∑ y ∈ S \ C, q y ≤ ((S \ C).card : ℝ) * t_star := by
    calc
      ∑ y ∈ S \ C, q y ≤ ∑ _y ∈ S \ C, t_star := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        have hnotC : ¬ t_star ≤ q y := by
          simpa [C] using (Finset.mem_sdiff.mp hy).2
        exact le_of_lt (lt_of_not_ge hnotC)
      _ = ((S \ C).card : ℝ) * t_star := by rw [Finset.sum_const, nsmul_eq_mul]
  have hA_split : A = (S ∩ A) ∪ (A \ S) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hA_disj : Disjoint (S ∩ A) (A \ S) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact (Finset.mem_sdiff.mp hy2).2 (Finset.mem_inter.mp hy1).1
  have hA_card : A.card = (S ∩ A).card + (A \ S).card := by
    conv_lhs => rw [hA_split]
    rw [Finset.card_union_of_disjoint hA_disj]
  have hAS_sum : ((A \ S).card : ℝ) * t_star ≤ ∑ y ∈ A \ S, q y := by
    calc
      ((A \ S).card : ℝ) * t_star = ∑ _y ∈ A \ S, t_star := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ A \ S, q y := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        have hyA : t_star < q y := by
          simpa [A] using (Finset.mem_sdiff.mp hy).1
        exact le_of_lt hyA
  have hA_sum : ∑ y ∈ A, q y = ∑ y ∈ S ∩ A, q y + ∑ y ∈ A \ S, q y := by
    conv_lhs => rw [hA_split]
    rw [Finset.sum_union hA_disj]
  have hdiff_pos :
      0 < (((S ∩ B).card : ℝ) + ((S \ C).card : ℝ) - ((A \ S).card : ℝ)) * t_star := by
    linarith
  have hreal_lt : ((A \ S).card : ℝ) < ((S ∩ B).card : ℝ) + ((S \ C).card : ℝ) := by
    by_contra hle
    push Not at hle
    have hnonpos :
        (((S ∩ B).card : ℝ) + ((S \ C).card : ℝ) - ((A \ S).card : ℝ)) * t_star ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le
    linarith
  have hnat_lt : (A \ S).card < (S ∩ B).card + (S \ C).card := by
    exact_mod_cast hreal_lt
  change A.card + 1 ≤ S.card
  omega

/-- **Minimal cardinality of the oracle top-probability prediction set**: on a finite label space,
suppose `t* : ℝ` satisfies `1 - α ≤ ∑_{q(y) ≥ t*} q(y)` while `∑_{q(y) > t*} q(y) < 1 - α`,
and the boundary tie set `{y | q y = t*}` has cardinality at most `1`. Then
`oracleTopProbSet q t*` has minimal cardinality among all subsets `S : Finset 𝒴` of `q`-mass at
least `1 - α`. -/
theorem ncard_oracleTopProbSet_le_of_mass_ge [Fintype 𝒴]
    (q : 𝒴 → ℝ) (α t_star : ℝ)
    (hge : 1 - α ≤ ∑ y ∈ @Finset.filter _ (fun y : 𝒴 ↦ t_star ≤ q y)
      (fun _ ↦ Classical.propDecidable _) Finset.univ, q y)
    (hlt : ∑ y ∈ @Finset.filter _ (fun y : 𝒴 ↦ t_star < q y)
      (fun _ ↦ Classical.propDecidable _) Finset.univ, q y < 1 - α)
    (htie : (@Finset.filter _ (fun y : 𝒴 ↦ q y = t_star)
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card ≤ 1)
    (S : Finset 𝒴) (hS : 1 - α ≤ ∑ y ∈ S, q y) :
    (oracleTopProbSet q t_star).ncard ≤ S.card := by
  classical
  let A : Finset 𝒴 := Finset.univ.filter (fun y ↦ t_star < q y)
  let B : Finset 𝒴 := Finset.univ.filter (fun y ↦ q y = t_star)
  let C : Finset 𝒴 := Finset.univ.filter (fun y ↦ t_star ≤ q y)
  have hset : oracleTopProbSet q t_star = (C : Set 𝒴) := by
    ext y
    simp [oracleTopProbSet_def, C]
  have hC_eq : C = A ∪ B := by
    ext y
    simp only [A, B, C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hyA hyB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hyA hyB
    linarith
  have hC_card : C.card = A.card + B.card := by
    rw [hC_eq, Finset.card_union_of_disjoint hAB_disj]
  have hA_succ := card_strict_superlevel_succ_le_of_mass_ge q α t_star hge hlt S hS
  rw [hset, Set.ncard_coe_finset]
  change C.card ≤ S.card
  change A.card + 1 ≤ S.card at hA_succ
  change B.card ≤ 1 at htie
  omega

/-- Corollary of `ncard_oracleTopProbSet_le_of_mass_ge` when `q` is injective on `𝒴`. -/
theorem ncard_oracleTopProbSet_le_of_injective [Fintype 𝒴]
    (q : 𝒴 → ℝ) (hq_inj : Function.Injective q)
    (α t_star : ℝ)
    (hge : 1 - α ≤ ∑ y ∈ @Finset.filter _ (fun y : 𝒴 ↦ t_star ≤ q y)
      (fun _ ↦ Classical.propDecidable _) Finset.univ, q y)
    (hlt : ∑ y ∈ @Finset.filter _ (fun y : 𝒴 ↦ t_star < q y)
      (fun _ ↦ Classical.propDecidable _) Finset.univ, q y < 1 - α)
    (S : Finset 𝒴) (hS : 1 - α ≤ ∑ y ∈ S, q y) :
    (oracleTopProbSet q t_star).ncard ≤ S.card := by
  refine ncard_oracleTopProbSet_le_of_mass_ge q α t_star hge hlt ?_ S hS
  rw [Finset.card_le_one]
  intro y₁ hy₁ y₂ hy₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
  exact hq_inj (hy₁.trans hy₂.symm)

/-- **Conditional coverage of `asymptoticMultiScalePredSet`**: when `q : 𝒴 → ℝ` is a probability
mass function on a finite label space, `α : ι → ℝ` has nonnegative thresholds on a nonempty
finite scale index set, and `p_inf y = ∑_{q(y') ≤ q(y)} q(y')` is the conditional lower-tail
distribution function, the `q`-mass of `asymptoticMultiScalePredSet p_inf α` is at least
`1 - max_k α_k`. -/
theorem asymptoticMultiScalePredSet_coverage_ge [Fintype ι] [Nonempty ι] [Fintype 𝒴]
    (q : 𝒴 → ℝ) (hq_nonneg : ∀ y : 𝒴, 0 ≤ q y) (hq_sum : ∑ y : 𝒴, q y = 1)
    (α : ι → ℝ) (hα_nonneg : ∀ k : ι, 0 ≤ α k)
    (p_inf : 𝒴 → ℝ)
    (hp_def : ∀ y : 𝒴, p_inf y = ∑ y' ∈ @Finset.filter _ (fun y' : 𝒴 ↦ q y' ≤ q y)
      (fun _ ↦ Classical.propDecidable _) Finset.univ, q y') :
    1 - Finset.univ.sup' Finset.univ_nonempty α ≤
      ∑ y ∈ @Finset.filter _ (· ∈ asymptoticMultiScalePredSet p_inf α)
        (fun _ ↦ Classical.propDecidable _) Finset.univ, q y := by
  classical
  set β : ℝ := Finset.univ.sup' Finset.univ_nonempty α
  set P : Finset 𝒴 := Finset.univ.filter (· ∈ asymptoticMultiScalePredSet p_inf α)
  set E : Finset 𝒴 := Finset.univ.filter (· ∉ asymptoticMultiScalePredSet p_inf α)
  have hpart : ∑ y ∈ P, q y + ∑ y ∈ E, q y = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, hq_sum]
  have hE_le : ∑ y ∈ E, q y ≤ β := by
    by_cases hE : E.Nonempty
    · obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := Finset.exists_max_image E q hE
      have hy₀_not : y₀ ∉ asymptoticMultiScalePredSet p_inf α :=
        (Finset.mem_filter.mp hy₀_mem).2
      rw [asymptoticMultiScalePredSet_eq_gt_sup', Set.mem_ofPred_eq, not_lt] at hy₀_not
      have hsub : E ⊆ Finset.univ.filter (fun y' : 𝒴 ↦ q y' ≤ q y₀) := by
        intro y hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy₀_max y hy⟩
      have hsum_le : ∑ y ∈ E, q y ≤ p_inf y₀ := by
        rw [hp_def y₀]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ hq_nonneg y
      exact hsum_le.trans hy₀_not
    · rw [Finset.not_nonempty_iff_eq_empty] at hE
      rw [hE, Finset.sum_empty]
      obtain ⟨k₀⟩ := ‹Nonempty ι›
      exact (hα_nonneg k₀).trans (Finset.le_sup' α (Finset.mem_univ k₀))
  linarith

/-- Corollary of `asymptoticMultiScalePredSet_coverage_ge` under a valid miscoverage split
`IsValidMiscoverageSplit α α_tot`: the conditional coverage of `asymptoticMultiScalePredSet` is
at least `1 - α_tot`. -/
theorem asymptoticMultiScalePredSet_coverage_ge_one_sub_tot [Fintype ι] [Nonempty ι] [Fintype 𝒴]
    (q : 𝒴 → ℝ) (hq_nonneg : ∀ y : 𝒴, 0 ≤ q y) (hq_sum : ∑ y : 𝒴, q y = 1)
    (α : ι → ℝ) (α_tot : ℝ) (hsplit : IsValidMiscoverageSplit α α_tot)
    (p_inf : 𝒴 → ℝ)
    (hp_def : ∀ y : 𝒴, p_inf y = ∑ y' ∈ @Finset.filter _ (fun y' : 𝒴 ↦ q y' ≤ q y)
      (fun _ ↦ Classical.propDecidable _) Finset.univ, q y') :
    1 - α_tot ≤
      ∑ y ∈ @Finset.filter _ (· ∈ asymptoticMultiScalePredSet p_inf α)
        (fun _ ↦ Classical.propDecidable _) Finset.univ, q y := by
  rcases isValidMiscoverageSplit_iff.mp hsplit with ⟨_, _, hpos, hsum⟩
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty α ≤ α_tot := by
    rw [Finset.sup'_le_iff]
    intro k _
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ le_of_lt (hpos j)) (Finset.mem_univ k)
  have hcov := asymptoticMultiScalePredSet_coverage_ge q hq_nonneg hq_sum α
    (fun k ↦ le_of_lt (hpos k)) p_inf hp_def
  linarith

end OracleOptimality

end Papers.arxiv_2502_05565
