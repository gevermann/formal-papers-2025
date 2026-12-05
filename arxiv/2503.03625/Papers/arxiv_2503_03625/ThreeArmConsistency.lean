module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasia Georgiou, Daniel Jungen, Luise
   Kaven, Verena Hunstig, Constantine Frangakis, Ioannis Kevrekidis, Alexander Mitsos,
   "Deterministic Global Optimization of the Acquisition Function in Bayesian Optimization: To
   Do or Not To Do?", arXiv:2503.03625, https://arxiv.org/abs/2503.03625. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.MEstimator
public import Papers.arxiv_2503_03625.ThreeArmLogistic

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.StrongLaw

/-!
# Three-Arm cMLE Consistency and Misspecified Two-Stratum Witness

This module completes Appendix S6 (`sec:stats_proof`, Result 1) for three-arm comparisons
(`MAiNGO`, `ILS`, `IMS`) by proving uniform empirical score convergence, asymptotic consistency in
probability of the three-arm cMLE under arbitrary misspecified strata satisfying marginal equality,
and a concrete finite two-stratum probability-space witness (`result1_misspecified_witness`).

## Main declarations

- `Papers.arxiv_2503_03625.empThreeArmCondScore`,
  `Papers.arxiv_2503_03625.tendsto_measureReal_sup_empThreeArmCondScore_sub_popThreeArmCondScore`,
  `Papers.arxiv_2503_03625.result1_threeArm_cMLE_consistent`,
  `Papers.arxiv_2503_03625.result1_threeArm_cMLE_consistent_maingo_ils_ims`: empirical three-arm
  conditional score, uniform convergence over `[-R, R] × [-R, R]` via `strong_law_ae_real`, and
  consistency in probability of approximate cMLEs to `(0, 0)`.
- `Papers.arxiv_2503_03625.ΩMisspec`,
  `Papers.arxiv_2503_03625.misspecMeasure`,
  `Papers.arxiv_2503_03625.isProbabilityMeasure_misspecMeasure`,
  `Papers.arxiv_2503_03625.misspecY₀`,
  `Papers.arxiv_2503_03625.misspecY₁`,
  `Papers.arxiv_2503_03625.misspecY₂`,
  `Papers.arxiv_2503_03625.result1_misspecified_witness`: explicit two-stratum probability space
  with differing stratum odds ratios (`1 / 9 ≠ 9` and `1 / 3 ≠ 3`) and equal marginal convergence
  probabilities `1 / 2`, jointly inhabiting both two-arm and three-arm Result 1 theorems.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_03625

/-! ### 1. Empirical Three-Arm Score, Uniform SLLN, and cMLE Consistency -/

/-- Empirical average three-arm conditional logistic score across `n` i.i.d. datasets. -/
noncomputable def empThreeArmCondScore {Ω : Type*} (n₀ n₁ n₂ : ℕ) (y₁ y₂ T : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) (α β : ℝ) : ℝ × ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, threeArmCondScore n₀ n₁ n₂ α β (y₁ i ω) (y₂ i ω) (T i ω)

/-- Unfolding lemma for `empThreeArmCondScore`. -/
lemma empThreeArmCondScore_def {Ω : Type*} (n₀ n₁ n₂ : ℕ) (y₁ y₂ T : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) (α β : ℝ) :
    empThreeArmCondScore n₀ n₁ n₂ y₁ y₂ T n ω α β =
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        threeArmCondScore n₀ n₁ n₂ α β (y₁ i ω) (y₂ i ω) (T i ω) := by
  rfl

private noncomputable def threeArmScoreEnvelope {Ω : Type*} [MeasurableSpace Ω] (n₀ n₁ n₂ : ℕ)
    (P : Measure Ω) (y₁ y₂ T : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      (if 0 < T i ω ∧ T i ω < n₀ + n₁ + n₂ then (y₁ i ω : ℝ) else 0) -
    ∫ ω', (if 0 < T 0 ω' ∧ T 0 ω' < n₀ + n₁ + n₂ then (y₁ 0 ω' : ℝ) else 0) ∂P| +
  |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      (if 0 < T i ω ∧ T i ω < n₀ + n₁ + n₂ then (y₂ i ω : ℝ) else 0) -
    ∫ ω', (if 0 < T 0 ω' ∧ T 0 ω' < n₀ + n₁ + n₂ then (y₂ 0 ω' : ℝ) else 0) ∂P| +
  max (n₁ : ℝ) (n₂ : ℝ) * ∑ t ∈ Finset.Ioo 0 (n₀ + n₁ + n₂),
    |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (if T i ω = t then (1 : ℝ) else 0) -
      ∫ ω', (if T 0 ω' = t then (1 : ℝ) else 0) ∂P|

private lemma threeArmCondScore_expand (n₀ n₁ n₂ : ℕ) (α β : ℝ) (y₁ y₂ t : ℕ) :
    (threeArmCondScore n₀ n₁ n₂ α β y₁ y₂ t).1 =
      (if 0 < t ∧ t < n₀ + n₁ + n₂ then (y₁ : ℝ) else 0) -
        ∑ u ∈ Finset.Ioo 0 (n₀ + n₁ + n₂),
          (if t = u then (1 : ℝ) else 0) * threeArmCondMean1 n₀ n₁ n₂ u α β ∧
    (threeArmCondScore n₀ n₁ n₂ α β y₁ y₂ t).2 =
      (if 0 < t ∧ t < n₀ + n₁ + n₂ then (y₂ : ℝ) else 0) -
        ∑ u ∈ Finset.Ioo 0 (n₀ + n₁ + n₂),
          (if t = u then (1 : ℝ) else 0) * threeArmCondMean2 n₀ n₁ n₂ u α β := by
  by_cases ht : 0 < t ∧ t < n₀ + n₁ + n₂
  · have hmem : t ∈ Finset.Ioo 0 (n₀ + n₁ + n₂) := Finset.mem_Ioo.mpr ht
    have hsum1 :
        (∑ u ∈ Finset.Ioo 0 (n₀ + n₁ + n₂),
          (if t = u then (1 : ℝ) else 0) * threeArmCondMean1 n₀ n₁ n₂ u α β) =
        threeArmCondMean1 n₀ n₁ n₂ t α β := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro u _ hne; simp [Ne.symm hne]
      · intro hnot; exact False.elim (hnot hmem)
    have hsum2 :
        (∑ u ∈ Finset.Ioo 0 (n₀ + n₁ + n₂),
          (if t = u then (1 : ℝ) else 0) * threeArmCondMean2 n₀ n₁ n₂ u α β) =
        threeArmCondMean2 n₀ n₁ n₂ t α β := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro u _ hne; simp [Ne.symm hne]
      · intro hnot; exact False.elim (hnot hmem)
    simp only [threeArmCondScore_of_mem ht.1 ht.2 α β, ht, ↓reduceIte, hsum1, hsum2, and_self]
  · have hsum1 :
        (∑ u ∈ Finset.Ioo 0 (n₀ + n₁ + n₂),
          (if t = u then (1 : ℝ) else 0) * threeArmCondMean1 n₀ n₁ n₂ u α β) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        have hne : t ≠ u := fun h ↦ ht (h ▸ Finset.mem_Ioo.mp hu)
        simp [hne]
    have hsum2 :
        (∑ u ∈ Finset.Ioo 0 (n₀ + n₁ + n₂),
          (if t = u then (1 : ℝ) else 0) * threeArmCondMean2 n₀ n₁ n₂ u α β) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        have hne : t ≠ u := fun h ↦ ht (h ▸ Finset.mem_Ioo.mp hu)
        simp [hne]
    simp only [threeArmCondScore_of_not_mem ht α β, ht, ↓reduceIte, hsum1, hsum2, sub_zero,
      and_self]

private lemma integrable_if_count {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : ℕ) {y T : Ω → ℕ} (hyMeas : Measurable y) (hTMeas : Measurable T)
    (hyInt : Integrable (fun ω ↦ (y ω : ℝ)) P) :
    Integrable (fun ω ↦ if 0 < T ω ∧ T ω < N then (y ω : ℝ) else 0) P := by
  let f : ℕ × ℕ → ℝ := fun p ↦ if 0 < p.2 ∧ p.2 < N then (p.1 : ℝ) else 0
  have hm : Measurable (fun ω ↦ if 0 < T ω ∧ T ω < N then (y ω : ℝ) else 0) :=
    (Measurable.of_discrete (f := f)).comp (hyMeas.prodMk hTMeas)
  refine hyInt.norm.mono' hm.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  split_ifs <;> simp

private lemma integrable_if_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (t : ℕ) {T : Ω → ℕ} (hTMeas : Measurable T) :
    Integrable (fun ω ↦ if T ω = t then (1 : ℝ) else 0) P := by
  let f : ℕ → ℝ := fun k ↦ if k = t then (1 : ℝ) else 0
  have hm : Measurable (fun ω ↦ if T ω = t then (1 : ℝ) else 0) :=
    (Measurable.of_discrete (f := f)).comp hTMeas
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  split_ifs <;> norm_num

private lemma abs_sum_Ioo_mul_le {M : ℝ} {S : Finset ℕ} (a b : ℕ → ℝ)
    (hb0 : ∀ u ∈ S, 0 ≤ b u) (hbM : ∀ u ∈ S, b u ≤ M) :
    |∑ u ∈ S, a u * b u| ≤ M * ∑ u ∈ S, |a u| := by
  calc |∑ u ∈ S, a u * b u|
      ≤ ∑ u ∈ S, |a u * b u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ S, M * |a u| := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        rw [abs_mul, abs_of_nonneg (hb0 u hu), mul_comm]
        exact mul_le_mul_of_nonneg_right (hbM u hu) (abs_nonneg _)
    _ = M * ∑ u ∈ S, |a u| := (Finset.mul_sum _ _ _).symm

private lemma integrable_add_fun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun ω ↦ f ω + g ω) P :=
  (funext fun ω ↦ (Pi.add_apply f g ω).symm) ▸ hf.add hg

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun ω ↦ Finset.sum_insert ha]
    exact integrable_add_fun (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun ω ↦ Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma norm_empThreeArmCondScore_sub_pop_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (n₀ n₁ n₂ : ℕ) (y₁ y₂ T : ℕ → Ω → ℕ)
    (hy₁Meas : ∀ i, Measurable (y₁ i)) (hy₂Meas : ∀ i, Measurable (y₂ i))
    (hTMeas : ∀ i, Measurable (T i))
    (hy₁Int : Integrable (fun ω ↦ (y₁ 0 ω : ℝ)) P)
    (hy₂Int : Integrable (fun ω ↦ (y₂ 0 ω : ℝ)) P)
    (n : ℕ) (ω : Ω) (α β : ℝ) :
    ‖empThreeArmCondScore n₀ n₁ n₂ y₁ y₂ T n ω α β -
        popThreeArmCondScore n₀ n₁ n₂ P (y₁ 0) (y₂ 0) (T 0) α β‖ ≤
      threeArmScoreEnvelope n₀ n₁ n₂ P y₁ y₂ T n ω := by
  let N := n₀ + n₁ + n₂
  let g₁ : ℕ → ℕ → ℝ := fun y t ↦ if 0 < t ∧ t < N then (y : ℝ) else 0
  let indT : ℕ → ℕ → ℝ := fun u t ↦ if t = u then (1 : ℝ) else 0
  have hint_score := integrable_threeArmCondScore n₀ n₁ n₂ α β
    (hy₁Meas 0).aemeasurable (hy₂Meas 0).aemeasurable (hTMeas 0).aemeasurable hy₁Int hy₂Int
  have hg₁_int : Integrable (fun ω' ↦ g₁ (y₁ 0 ω') (T 0 ω')) P :=
    integrable_if_count N (hy₁Meas 0) (hTMeas 0) hy₁Int
  have hg₂_int : Integrable (fun ω' ↦ g₁ (y₂ 0 ω') (T 0 ω')) P :=
    integrable_if_count N (hy₂Meas 0) (hTMeas 0) hy₂Int
  have hind_int (u : ℕ) : Integrable (fun ω' ↦ indT u (T 0 ω')) P :=
    integrable_if_eq u (hTMeas 0)
  have heq_fst :
      (empThreeArmCondScore n₀ n₁ n₂ y₁ y₂ T n ω α β).1 -
          (popThreeArmCondScore n₀ n₁ n₂ P (y₁ 0) (y₂ 0) (T 0) α β).1 =
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g₁ (y₁ i ω) (T i ω) -
          ∫ ω', g₁ (y₁ 0 ω') (T 0 ω') ∂P) -
        ∑ u ∈ Finset.Ioo 0 N,
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, indT u (T i ω) - ∫ ω', indT u (T 0 ω') ∂P) *
            threeArmCondMean1 n₀ n₁ n₂ u α β := by
    have hemp1 : (empThreeArmCondScore n₀ n₁ n₂ y₁ y₂ T n ω α β).1 =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g₁ (y₁ i ω) (T i ω) -
        ∑ u ∈ Finset.Ioo 0 N,
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, indT u (T i ω)) *
            threeArmCondMean1 n₀ n₁ n₂ u α β := by
      rw [empThreeArmCondScore_def, Prod.smul_fst, smul_eq_mul, Prod.fst_sum]
      have hterm :
          (∑ i ∈ Finset.range n, (threeArmCondScore n₀ n₁ n₂ α β (y₁ i ω) (y₂ i ω) (T i ω)).1) =
            (∑ i ∈ Finset.range n, g₁ (y₁ i ω) (T i ω)) -
            ∑ u ∈ Finset.Ioo 0 N,
              (∑ i ∈ Finset.range n, indT u (T i ω)) * threeArmCondMean1 n₀ n₁ n₂ u α β := by
        calc ∑ i ∈ Finset.range n,
                (threeArmCondScore n₀ n₁ n₂ α β (y₁ i ω) (y₂ i ω) (T i ω)).1
            = ∑ i ∈ Finset.range n, (g₁ (y₁ i ω) (T i ω) -
                ∑ u ∈ Finset.Ioo 0 N, indT u (T i ω) * threeArmCondMean1 n₀ n₁ n₂ u α β) :=
              Finset.sum_congr rfl fun i _ ↦ (threeArmCondScore_expand n₀ n₁ n₂ α β _ _ _).1
          _ = (∑ i ∈ Finset.range n, g₁ (y₁ i ω) (T i ω)) -
                ∑ i ∈ Finset.range n, ∑ u ∈ Finset.Ioo 0 N,
                  indT u (T i ω) * threeArmCondMean1 n₀ n₁ n₂ u α β := Finset.sum_sub_distrib _ _
          _ = (∑ i ∈ Finset.range n, g₁ (y₁ i ω) (T i ω)) -
                ∑ u ∈ Finset.Ioo 0 N, ∑ i ∈ Finset.range n,
                  indT u (T i ω) * threeArmCondMean1 n₀ n₁ n₂ u α β := by
              congr 1; exact Finset.sum_comm
          _ = (∑ i ∈ Finset.range n, g₁ (y₁ i ω) (T i ω)) -
                ∑ u ∈ Finset.Ioo 0 N,
                  (∑ i ∈ Finset.range n, indT u (T i ω)) * threeArmCondMean1 n₀ n₁ n₂ u α β := by
              congr 1; exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
      rw [hterm, mul_sub]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    have hpop1 : (popThreeArmCondScore n₀ n₁ n₂ P (y₁ 0) (y₂ 0) (T 0) α β).1 =
        ∫ ω', g₁ (y₁ 0 ω') (T 0 ω') ∂P -
        ∑ u ∈ Finset.Ioo 0 N, (∫ ω', indT u (T 0 ω') ∂P) * threeArmCondMean1 n₀ n₁ n₂ u α β := by
      rw [popThreeArmCondScore_def, fst_integral hint_score]
      simp_rw [(threeArmCondScore_expand n₀ n₁ n₂ α β _ _ _).1]
      have hsum_int : Integrable (fun ω' ↦ ∑ u ∈ Finset.Ioo 0 N,
          indT u (T 0 ω') * threeArmCondMean1 n₀ n₁ n₂ u α β) P :=
        integrable_finset_sum_fun _ fun u _ ↦ (hind_int u).mul_const _
      rw [integral_sub hg₁_int hsum_int,
        integral_finset_sum_fun _ fun u _ ↦ (hind_int u).mul_const _]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      exact integral_mul_const _ _
    rw [hemp1, hpop1]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  have heq_snd :
      (empThreeArmCondScore n₀ n₁ n₂ y₁ y₂ T n ω α β).2 -
          (popThreeArmCondScore n₀ n₁ n₂ P (y₁ 0) (y₂ 0) (T 0) α β).2 =
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g₁ (y₂ i ω) (T i ω) -
          ∫ ω', g₁ (y₂ 0 ω') (T 0 ω') ∂P) -
        ∑ u ∈ Finset.Ioo 0 N,
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, indT u (T i ω) - ∫ ω', indT u (T 0 ω') ∂P) *
            threeArmCondMean2 n₀ n₁ n₂ u α β := by
    have hemp2 : (empThreeArmCondScore n₀ n₁ n₂ y₁ y₂ T n ω α β).2 =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g₁ (y₂ i ω) (T i ω) -
        ∑ u ∈ Finset.Ioo 0 N,
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, indT u (T i ω)) *
            threeArmCondMean2 n₀ n₁ n₂ u α β := by
      rw [empThreeArmCondScore_def, Prod.smul_snd, smul_eq_mul, Prod.snd_sum]
      have hterm :
          (∑ i ∈ Finset.range n, (threeArmCondScore n₀ n₁ n₂ α β (y₁ i ω) (y₂ i ω) (T i ω)).2) =
            (∑ i ∈ Finset.range n, g₁ (y₂ i ω) (T i ω)) -
            ∑ u ∈ Finset.Ioo 0 N,
              (∑ i ∈ Finset.range n, indT u (T i ω)) * threeArmCondMean2 n₀ n₁ n₂ u α β := by
        calc ∑ i ∈ Finset.range n,
                (threeArmCondScore n₀ n₁ n₂ α β (y₁ i ω) (y₂ i ω) (T i ω)).2
            = ∑ i ∈ Finset.range n, (g₁ (y₂ i ω) (T i ω) -
                ∑ u ∈ Finset.Ioo 0 N, indT u (T i ω) * threeArmCondMean2 n₀ n₁ n₂ u α β) :=
              Finset.sum_congr rfl fun i _ ↦ (threeArmCondScore_expand n₀ n₁ n₂ α β _ _ _).2
          _ = (∑ i ∈ Finset.range n, g₁ (y₂ i ω) (T i ω)) -
                ∑ i ∈ Finset.range n, ∑ u ∈ Finset.Ioo 0 N,
                  indT u (T i ω) * threeArmCondMean2 n₀ n₁ n₂ u α β := Finset.sum_sub_distrib _ _
          _ = (∑ i ∈ Finset.range n, g₁ (y₂ i ω) (T i ω)) -
                ∑ u ∈ Finset.Ioo 0 N, ∑ i ∈ Finset.range n,
                  indT u (T i ω) * threeArmCondMean2 n₀ n₁ n₂ u α β := by
              congr 1; exact Finset.sum_comm
          _ = (∑ i ∈ Finset.range n, g₁ (y₂ i ω) (T i ω)) -
                ∑ u ∈ Finset.Ioo 0 N,
                  (∑ i ∈ Finset.range n, indT u (T i ω)) * threeArmCondMean2 n₀ n₁ n₂ u α β := by
              congr 1; exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
      rw [hterm, mul_sub]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    have hpop2 : (popThreeArmCondScore n₀ n₁ n₂ P (y₁ 0) (y₂ 0) (T 0) α β).2 =
        ∫ ω', g₁ (y₂ 0 ω') (T 0 ω') ∂P -
        ∑ u ∈ Finset.Ioo 0 N, (∫ ω', indT u (T 0 ω') ∂P) * threeArmCondMean2 n₀ n₁ n₂ u α β := by
      rw [popThreeArmCondScore_def, snd_integral hint_score]
      simp_rw [(threeArmCondScore_expand n₀ n₁ n₂ α β _ _ _).2]
      have hsum_int : Integrable (fun ω' ↦ ∑ u ∈ Finset.Ioo 0 N,
          indT u (T 0 ω') * threeArmCondMean2 n₀ n₁ n₂ u α β) P :=
        integrable_finset_sum_fun _ fun u _ ↦ (hind_int u).mul_const _
      rw [integral_sub hg₂_int hsum_int,
        integral_finset_sum_fun _ fun u _ ↦ (hind_int u).mul_const _]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      exact integral_mul_const _ _
    rw [hemp2, hpop2]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  have hle1 :
      |(empThreeArmCondScore n₀ n₁ n₂ y₁ y₂ T n ω α β).1 -
          (popThreeArmCondScore n₀ n₁ n₂ P (y₁ 0) (y₂ 0) (T 0) α β).1| ≤
        threeArmScoreEnvelope n₀ n₁ n₂ P y₁ y₂ T n ω := by
    rw [heq_fst, threeArmScoreEnvelope]
    have hsum_le := abs_sum_Ioo_mul_le (M := max (n₁ : ℝ) (n₂ : ℝ)) (S := Finset.Ioo 0 N)
      (fun u ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, indT u (T i ω) - ∫ ω', indT u (T 0 ω') ∂P)
      (fun u ↦ threeArmCondMean1 n₀ n₁ n₂ u α β)
      (fun u _ ↦ threeArmCondMean1_nonneg n₀ n₁ n₂ u α β)
      (fun u _ ↦ (threeArmCondMean1_le n₀ n₁ n₂ u α β).trans (le_max_left _ _))
    have htri := abs_sub ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g₁ (y₁ i ω) (T i ω) -
        ∫ ω', g₁ (y₁ 0 ω') (T 0 ω') ∂P)
      (∑ u ∈ Finset.Ioo 0 N,
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, indT u (T i ω) - ∫ ω', indT u (T 0 ω') ∂P) *
          threeArmCondMean1 n₀ n₁ n₂ u α β)
    have hnn2 : 0 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g₁ (y₂ i ω) (T i ω) -
        ∫ ω', g₁ (y₂ 0 ω') (T 0 ω') ∂P| := abs_nonneg _
    linarith
  have hle2 :
      |(empThreeArmCondScore n₀ n₁ n₂ y₁ y₂ T n ω α β).2 -
          (popThreeArmCondScore n₀ n₁ n₂ P (y₁ 0) (y₂ 0) (T 0) α β).2| ≤
        threeArmScoreEnvelope n₀ n₁ n₂ P y₁ y₂ T n ω := by
    rw [heq_snd, threeArmScoreEnvelope]
    have hsum_le := abs_sum_Ioo_mul_le (M := max (n₁ : ℝ) (n₂ : ℝ)) (S := Finset.Ioo 0 N)
      (fun u ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, indT u (T i ω) - ∫ ω', indT u (T 0 ω') ∂P)
      (fun u ↦ threeArmCondMean2 n₀ n₁ n₂ u α β)
      (fun u _ ↦ threeArmCondMean2_nonneg n₀ n₁ n₂ u α β)
      (fun u _ ↦ (threeArmCondMean2_le n₀ n₁ n₂ u α β).trans (le_max_right _ _))
    have htri := abs_sub ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g₁ (y₂ i ω) (T i ω) -
        ∫ ω', g₁ (y₂ 0 ω') (T 0 ω') ∂P)
      (∑ u ∈ Finset.Ioo 0 N,
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, indT u (T i ω) - ∫ ω', indT u (T 0 ω') ∂P) *
          threeArmCondMean2 n₀ n₁ n₂ u α β)
    have hnn1 : 0 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g₁ (y₁ i ω) (T i ω) -
        ∫ ω', g₁ (y₁ 0 ω') (T 0 ω') ∂P| := abs_nonneg _
    linarith
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le hle1 hle2

private lemma tendsto_measureReal_threeArmScoreEnvelope {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (n₀ n₁ n₂ : ℕ) {y₁ y₂ T : ℕ → Ω → ℕ}
    (hy₁Meas : ∀ i, Measurable (y₁ i)) (hy₂Meas : ∀ i, Measurable (y₂ i))
    (hTMeas : ∀ i, Measurable (T i))
    (hy₁Int : Integrable (fun ω ↦ (y₁ 0 ω : ℝ)) P)
    (hy₂Int : Integrable (fun ω ↦ (y₂ 0 ω : ℝ)) P)
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun i ω ↦ (y₁ i ω, (y₂ i ω, T i ω))))
    (hident : ∀ i, IdentDistrib
      (fun ω ↦ (y₁ i ω, (y₂ i ω, T i ω))) (fun ω ↦ (y₁ 0 ω, (y₂ 0 ω, T 0 ω))) P P) :
    ∀ c : ℝ, 0 < c →
      Tendsto (fun n : ℕ ↦ P.real {ω | c ≤ threeArmScoreEnvelope n₀ n₁ n₂ P y₁ y₂ T n ω})
        atTop (𝓝 0) := by
  intro c hc
  let N := n₀ + n₁ + n₂
  let S := Finset.Ioo 0 N
  let K : ℝ := (S.card : ℝ) + 2
  let M : ℝ := max (max (n₁ : ℝ) (n₂ : ℝ)) 1
  have hK : 0 < K := by positivity
  have hM : 0 < M := by positivity
  have htend_count (y : ℕ → Ω → ℕ) (hyMeas : ∀ i, Measurable (y i))
      (hyInt : Integrable (fun ω ↦ (y 0 ω : ℝ)) P)
      (hind_y : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun i ω ↦ (y i ω, T i ω)))
      (hid_y : ∀ i, IdentDistrib (fun ω ↦ (y i ω, T i ω)) (fun ω ↦ (y 0 ω, T 0 ω)) P P)
      (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun k : ℕ ↦ P.real {ω | δ ≤ |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
          (if 0 < T i ω ∧ T i ω < N then (y i ω : ℝ) else 0) -
        ∫ ω', (if 0 < T 0 ω' ∧ T 0 ω' < N then (y 0 ω' : ℝ) else 0) ∂P|}) atTop (𝓝 0) := by
    let f : ℕ × ℕ → ℝ := fun p ↦ if 0 < p.2 ∧ p.2 < N then (p.1 : ℝ) else 0
    have hf : Measurable f := Measurable.of_discrete
    let X : ℕ → Ω → ℝ := fun i ω ↦ f (y i ω, T i ω)
    have hX : ∀ i, Measurable (X i) := fun i ↦ hf.comp ((hyMeas i).prodMk (hTMeas i))
    have hae := ProbabilityTheory.strong_law_ae_real X
      (integrable_if_count N (hyMeas 0) (hTMeas 0) hyInt)
      (fun i j hij ↦ (hind_y hij).comp hf hf) (fun i ↦ (hid_y i).comp hf)
    have hae' : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, X i ω)
        atTop (𝓝 (∫ ω', X 0 ω' ∂P)) := by
      filter_upwards [hae] with ω hω
      simpa [div_eq_inv_mul, mul_comm, X, f] using hω
    have hemp_meas (k : ℕ) : AEStronglyMeasurable
        (fun ω ↦ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, X i ω) P :=
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hX i)).aestronglyMeasurable
    have hm := tendstoInMeasure_of_tendsto_ae hemp_meas hae'
    rw [tendstoInMeasure_iff_measureReal_dist] at hm
    simpa only [Real.dist_eq, X, f] using hm δ hδ
  have htend_ind (t : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun k : ℕ ↦ P.real {ω | δ ≤ |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
          (if T i ω = t then (1 : ℝ) else 0) -
        ∫ ω', (if T 0 ω' = t then (1 : ℝ) else 0) ∂P|}) atTop (𝓝 0) := by
    let f : ℕ → ℝ := fun j ↦ if j = t then (1 : ℝ) else 0
    have hf : Measurable f := Measurable.of_discrete
    let g_proj : ℕ × (ℕ × ℕ) → ℕ := fun p ↦ p.2.2
    have hg_proj : Measurable g_proj := measurable_snd.comp measurable_snd
    let X : ℕ → Ω → ℝ := fun i ω ↦ f (T i ω)
    have hX : ∀ i, Measurable (X i) := fun i ↦ hf.comp (hTMeas i)
    have hae := ProbabilityTheory.strong_law_ae_real X
      (integrable_if_eq t (hTMeas 0))
      (fun i j hij ↦ (hindep hij).comp (hf.comp hg_proj) (hf.comp hg_proj))
      (fun i ↦ (hident i).comp (hf.comp hg_proj))
    have hae' : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, X i ω)
        atTop (𝓝 (∫ ω', X 0 ω' ∂P)) := by
      filter_upwards [hae] with ω hω
      simpa [div_eq_inv_mul, mul_comm, X, f] using hω
    have hemp_meas (k : ℕ) : AEStronglyMeasurable
        (fun ω ↦ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, X i ω) P :=
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hX i)).aestronglyMeasurable
    have hm := tendstoInMeasure_of_tendsto_ae hemp_meas hae'
    rw [tendstoInMeasure_iff_measureReal_dist] at hm
    simpa only [Real.dist_eq, X, f] using hm δ hδ
  have h1 := htend_count y₁ hy₁Meas hy₁Int
    (fun i j hij ↦ (hindep hij).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    (fun i ↦ (hident i).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    (c / K) (by positivity)
  have h2 := htend_count y₂ hy₂Meas hy₂Int
    (fun i j hij ↦ (hindep hij).comp measurable_snd measurable_snd)
    (fun i ↦ (hident i).comp measurable_snd)
    (c / K) (by positivity)
  have h3 : Tendsto (fun k : ℕ ↦ ∑ t ∈ S, P.real {ω | c / (K * M) ≤
      |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, (if T i ω = t then (1 : ℝ) else 0) -
        ∫ ω', (if T 0 ω' = t then (1 : ℝ) else 0) ∂P|}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum S fun t _ ↦ htend_ind t (c / (K * M)) (by positivity)
  have hsub (k : ℕ) :
      {ω | c ≤ threeArmScoreEnvelope n₀ n₁ n₂ P y₁ y₂ T k ω} ⊆
        ({ω | c / K ≤ |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
            (if 0 < T i ω ∧ T i ω < N then (y₁ i ω : ℝ) else 0) -
          ∫ ω', (if 0 < T 0 ω' ∧ T 0 ω' < N then (y₁ 0 ω' : ℝ) else 0) ∂P|} ∪
        {ω | c / K ≤ |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
            (if 0 < T i ω ∧ T i ω < N then (y₂ i ω : ℝ) else 0) -
          ∫ ω', (if 0 < T 0 ω' ∧ T 0 ω' < N then (y₂ 0 ω' : ℝ) else 0) ∂P|}) ∪
        ⋃ t ∈ S, {ω | c / (K * M) ≤ |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
            (if T i ω = t then (1 : ℝ) else 0) -
          ∫ ω', (if T 0 ω' = t then (1 : ℝ) else 0) ∂P|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_le]
      at hnot
    obtain ⟨⟨hlt1, hlt2⟩, hlt3⟩ := hnot
    have hsum_lt :
        max (n₁ : ℝ) (n₂ : ℝ) * ∑ t ∈ S,
          |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, (if T i ω = t then (1 : ℝ) else 0) -
            ∫ ω', (if T 0 ω' = t then (1 : ℝ) else 0) ∂P| ≤ (S.card : ℝ) * (c / K) := by
      have hterm_le : ∀ t ∈ S,
          |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, (if T i ω = t then (1 : ℝ) else 0) -
            ∫ ω', (if T 0 ω' = t then (1 : ℝ) else 0) ∂P| ≤ c / (K * M) :=
        fun t ht ↦ (hlt3 t ht).le
      have hsum_le := Finset.sum_le_sum hterm_le
      simp only [Finset.sum_const, nsmul_eq_mul] at hsum_le
      have hmax_le : max (n₁ : ℝ) (n₂ : ℝ) ≤ M := le_max_left _ _
      calc max (n₁ : ℝ) (n₂ : ℝ) * ∑ t ∈ S,
              |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, (if T i ω = t then (1 : ℝ) else 0) -
                ∫ ω', (if T 0 ω' = t then (1 : ℝ) else 0) ∂P|
          ≤ M * ((S.card : ℝ) * (c / (K * M))) :=
            mul_le_mul hmax_le hsum_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hM.le
        _ = (S.card : ℝ) * (c / K) := by field_simp [hM.ne']
    have hlt_all : threeArmScoreEnvelope n₀ n₁ n₂ P y₁ y₂ T k ω < c := by
      rw [threeArmScoreEnvelope]
      have hcomb : threeArmScoreEnvelope n₀ n₁ n₂ P y₁ y₂ T k ω <
          c / K + c / K + (S.card : ℝ) * (c / K) := by
        dsimp only [threeArmScoreEnvelope]
        linarith
      have heqK : c / K + c / K + (S.card : ℝ) * (c / K) = c := by
        dsimp only [K]
        field_simp [hK.ne']
        ring
      exact heqK ▸ (by rw [threeArmScoreEnvelope] at hcomb; exact hcomb)
    exact not_le_of_gt hlt_all hω
  have hsum_tend : Tendsto (fun k : ℕ ↦
      (P.real {ω | c / K ≤ |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
          (if 0 < T i ω ∧ T i ω < N then (y₁ i ω : ℝ) else 0) -
        ∫ ω', (if 0 < T 0 ω' ∧ T 0 ω' < N then (y₁ 0 ω' : ℝ) else 0) ∂P|} +
      P.real {ω | c / K ≤ |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
          (if 0 < T i ω ∧ T i ω < N then (y₂ i ω : ℝ) else 0) -
        ∫ ω', (if 0 < T 0 ω' ∧ T 0 ω' < N then (y₂ 0 ω' : ℝ) else 0) ∂P|}) +
      ∑ t ∈ S, P.real {ω | c / (K * M) ≤ |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
          (if T i ω = t then (1 : ℝ) else 0) -
        ∫ ω', (if T 0 ω' = t then (1 : ℝ) else 0) ∂P|}) atTop (𝓝 0) := by
    simpa only [add_zero] using (h1.add h2).add h3
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) hsum_tend
  calc P.real {ω | c ≤ threeArmScoreEnvelope n₀ n₁ n₂ P y₁ y₂ T k ω}
      ≤ P.real (({ω | c / K ≤ |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
            (if 0 < T i ω ∧ T i ω < N then (y₁ i ω : ℝ) else 0) -
          ∫ ω', (if 0 < T 0 ω' ∧ T 0 ω' < N then (y₁ 0 ω' : ℝ) else 0) ∂P|} ∪
          {ω | c / K ≤ |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
            (if 0 < T i ω ∧ T i ω < N then (y₂ i ω : ℝ) else 0) -
          ∫ ω', (if 0 < T 0 ω' ∧ T 0 ω' < N then (y₂ 0 ω' : ℝ) else 0) ∂P|}) ∪
          ⋃ t ∈ S, {ω | c / (K * M) ≤ |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
            (if T i ω = t then (1 : ℝ) else 0) -
          ∫ ω', (if T 0 ω' = t then (1 : ℝ) else 0) ∂P|}) :=
        measureReal_mono (hsub k)
    _ ≤ P.real ({ω | c / K ≤ |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
            (if 0 < T i ω ∧ T i ω < N then (y₁ i ω : ℝ) else 0) -
          ∫ ω', (if 0 < T 0 ω' ∧ T 0 ω' < N then (y₁ 0 ω' : ℝ) else 0) ∂P|} ∪
          {ω | c / K ≤ |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
            (if 0 < T i ω ∧ T i ω < N then (y₂ i ω : ℝ) else 0) -
          ∫ ω', (if 0 < T 0 ω' ∧ T 0 ω' < N then (y₂ 0 ω' : ℝ) else 0) ∂P|}) +
          P.real (⋃ t ∈ S, {ω | c / (K * M) ≤ |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
            (if T i ω = t then (1 : ℝ) else 0) -
          ∫ ω', (if T 0 ω' = t then (1 : ℝ) else 0) ∂P|}) :=
        measureReal_union_le _ _
    _ ≤ (P.real {ω | c / K ≤ |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
            (if 0 < T i ω ∧ T i ω < N then (y₁ i ω : ℝ) else 0) -
          ∫ ω', (if 0 < T 0 ω' ∧ T 0 ω' < N then (y₁ 0 ω' : ℝ) else 0) ∂P|} +
          P.real {ω | c / K ≤ |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
            (if 0 < T i ω ∧ T i ω < N then (y₂ i ω : ℝ) else 0) -
          ∫ ω', (if 0 < T 0 ω' ∧ T 0 ω' < N then (y₂ 0 ω' : ℝ) else 0) ∂P|}) +
          ∑ t ∈ S, P.real {ω | c / (K * M) ≤ |(k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
            (if T i ω = t then (1 : ℝ) else 0) -
          ∫ ω', (if T 0 ω' = t then (1 : ℝ) else 0) ∂P|} :=
        add_le_add (measureReal_union_le _ _) (measureReal_biUnion_finset_le S _)

/-- **Uniform convergence in probability on `[-R, R] × [-R, R]`**: expanding
`threeArmCondScore` over the finite informative total-count range `1 ≤ T < n₀ + n₁ + n₂` and
applying `ProbabilityTheory.strong_law_ae_real`, the supremum deviation between
`empThreeArmCondScore` and `popThreeArmCondScore` converges to `0` in probability. -/
theorem tendsto_measureReal_sup_empThreeArmCondScore_sub_popThreeArmCondScore
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n₀ n₁ n₂ : ℕ} {R : ℝ} (hR : 0 < R) {y₁ y₂ T : ℕ → Ω → ℕ}
    (hy₁Meas : ∀ i, Measurable (y₁ i)) (hy₂Meas : ∀ i, Measurable (y₂ i))
    (hTMeas : ∀ i, Measurable (T i))
    (hy₁Int : Integrable (fun ω ↦ (y₁ 0 ω : ℝ)) P)
    (hy₂Int : Integrable (fun ω ↦ (y₂ 0 ω : ℝ)) P)
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun i ω ↦ (y₁ i ω, (y₂ i ω, T i ω))))
    (hident : ∀ i, IdentDistrib
      (fun ω ↦ (y₁ i ω, (y₂ i ω, T i ω))) (fun ω ↦ (y₁ 0 ω, (y₂ 0 ω, T 0 ω))) P P) :
    ∀ c : ℝ, 0 < c →
      Tendsto (fun n ↦ P.real {ω | c ≤
        ⨆ θ : Set.Icc (-R) R × Set.Icc (-R) R,
          ‖empThreeArmCondScore n₀ n₁ n₂ y₁ y₂ T n ω θ.1.1 θ.2.1 -
            popThreeArmCondScore n₀ n₁ n₂ P (y₁ 0) (y₂ 0) (T 0) θ.1.1 θ.2.1‖})
        atTop (𝓝 0) := by
  intro c hc
  have : Nonempty (Set.Icc (-R) R × Set.Icc (-R) R) :=
    ⟨(⟨0, neg_nonpos.mpr hR.le, hR.le⟩, ⟨0, neg_nonpos.mpr hR.le, hR.le⟩)⟩
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (tendsto_measureReal_threeArmScoreEnvelope n₀ n₁ n₂ hy₁Meas hy₂Meas hTMeas hy₁Int hy₂Int
      hindep hident c hc)
  have hsup_le :
      (⨆ θ : Set.Icc (-R) R × Set.Icc (-R) R,
          ‖empThreeArmCondScore n₀ n₁ n₂ y₁ y₂ T n ω θ.1.1 θ.2.1 -
            popThreeArmCondScore n₀ n₁ n₂ P (y₁ 0) (y₂ 0) (T 0) θ.1.1 θ.2.1‖) ≤
        threeArmScoreEnvelope n₀ n₁ n₂ P y₁ y₂ T n ω :=
    ciSup_le fun θ ↦ norm_empThreeArmCondScore_sub_pop_le n₀ n₁ n₂ y₁ y₂ T hy₁Meas hy₂Meas
      hTMeas hy₁Int hy₂Int n ω θ.1.1 θ.2.1
  exact hω.trans hsup_le

/-- **Result 1 (three-arm cMLE asymptotic consistency, `sec:stats_proof`)**: under i.i.d.
datasets `(y₁_i, y₂_i, T_i)` with `0 < n₀, n₁, n₂`, vanishing population score at `(0, 0)`, and
positive informative-dataset probability, any approximate three-arm cMLE `(αHat n, βHat n)` on
`[-R, R] × [-R, R]` converges in probability to `(0, 0)`. -/
theorem result1_threeArm_cMLE_consistent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n₀ n₁ n₂ : ℕ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {R : ℝ} (hR : 0 < R)
    {y₁ y₂ T : ℕ → Ω → ℕ} {αHat βHat : ℕ → Ω → Set.Icc (-R) R}
    (hy₁Meas : ∀ i, Measurable (y₁ i)) (hy₂Meas : ∀ i, Measurable (y₂ i))
    (hTMeas : ∀ i, Measurable (T i))
    (hy₁Int : Integrable (fun ω ↦ (y₁ 0 ω : ℝ)) P)
    (hy₂Int : Integrable (fun ω ↦ (y₂ 0 ω : ℝ)) P)
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun i ω ↦ (y₁ i ω, (y₂ i ω, T i ω))))
    (hident : ∀ i, IdentDistrib
      (fun ω ↦ (y₁ i ω, (y₂ i ω, T i ω))) (fun ω ↦ (y₁ 0 ω, (y₂ 0 ω, T 0 ω))) P P)
    (hPos : 0 < P.real {ω | 0 < T 0 ω ∧ T 0 ω < n₀ + n₁ + n₂})
    (hZero : popThreeArmCondScore n₀ n₁ n₂ P (y₁ 0) (y₂ 0) (T 0) 0 0 = (0, 0))
    (hEst : ProbabilityTheory.IsApproxZEstimator atTop (fun _ ↦ P)
      (fun n ω (θ : Set.Icc (-R) R × Set.Icc (-R) R) ↦
        empThreeArmCondScore n₀ n₁ n₂ y₁ y₂ T n ω θ.1.1 θ.2.1)
      (fun n ω ↦ (αHat n ω, βHat n ω))) :
    let z₀ : Set.Icc (-R) R := ⟨0, neg_nonpos.mpr hR.le, hR.le⟩
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ dist (αHat n ω, βHat n ω) (z₀, z₀)}) atTop (𝓝 0) := by
  intro z₀ ε hε
  have hid := hasIdentifiableZero_popThreeArmCondScore_box hn₀ hn₁ hn₂ hR
    (hy₁Meas 0).aemeasurable (hy₂Meas 0).aemeasurable (hTMeas 0).aemeasurable
    hy₁Int hy₂Int hPos hZero
  exact ProbabilityTheory.tendsto_measureReal_dist_ge_of_isApproxZEstimator hid hEst
    (fun n ω θ ↦ norm_empThreeArmCondScore_sub_pop_le n₀ n₁ n₂ y₁ y₂ T hy₁Meas hy₂Meas hTMeas
      hy₁Int hy₂Int n ω θ.1.1 θ.2.1)
    (tendsto_measureReal_threeArmScoreEnvelope n₀ n₁ n₂ hy₁Meas hy₂Meas hTMeas hy₁Int hy₂Int
      hindep hident) hε

private theorem result1_threeArm_cMLE_consistent_arms {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {R : ℝ} (hR : 0 < R)
    {YMAiNGO : ℕ → Ω → ℕ} {YILS : ℕ → Fin m₁ → Ω → ℕ} {YIMS : ℕ → Fin m₂ → Ω → ℕ}
    {αHat βHat : ℕ → Ω → Set.Icc (-R) R}
    (hMA : ∀ i ω, YMAiNGO i ω ≤ 1) (hILS : ∀ i r ω, YILS i r ω ≤ 1)
    (hIMS : ∀ i r ω, YIMS i r ω ≤ 1)
    (hMAMeas : ∀ i, Measurable (YMAiNGO i))
    (hILSMeas : ∀ i r, Measurable (YILS i r)) (hIMSMeas : ∀ i r, Measurable (YIMS i r))
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun i ω ↦
      (YMAiNGO i ω, (fun r ↦ YILS i r ω, fun r ↦ YIMS i r ω))))
    (hident : ∀ i, IdentDistrib
      (fun ω ↦ (YMAiNGO i ω, (fun r ↦ YILS i r ω, fun r ↦ YIMS i r ω)))
      (fun ω ↦ (YMAiNGO 0 ω, (fun r ↦ YILS 0 r ω, fun r ↦ YIMS 0 r ω))) P P)
    (hEqILS : ∀ r : Fin m₁, ∫ ω, (YILS 0 r ω : ℝ) ∂P = ∫ ω, (YMAiNGO 0 ω : ℝ) ∂P)
    (hEqIMS : ∀ r : Fin m₂, ∫ ω, (YIMS 0 r ω : ℝ) ∂P = ∫ ω, (YMAiNGO 0 ω : ℝ) ∂P)
    (hPos : 0 < P.real {ω |
      0 < YMAiNGO 0 ω + (∑ r : Fin m₁, YILS 0 r ω) + (∑ r : Fin m₂, YIMS 0 r ω) ∧
      YMAiNGO 0 ω + (∑ r : Fin m₁, YILS 0 r ω) + (∑ r : Fin m₂, YIMS 0 r ω) < 1 + m₁ + m₂})
    (hEst : ProbabilityTheory.IsApproxZEstimator atTop (fun _ ↦ P)
      (fun n ω (θ : Set.Icc (-R) R × Set.Icc (-R) R) ↦
        empThreeArmCondScore 1 m₁ m₂
          (fun i ω' ↦ ∑ r : Fin m₁, YILS i r ω')
          (fun i ω' ↦ ∑ r : Fin m₂, YIMS i r ω')
          (fun i ω' ↦ YMAiNGO i ω' + (∑ r : Fin m₁, YILS i r ω') + (∑ r : Fin m₂, YIMS i r ω'))
          n ω θ.1.1 θ.2.1)
      (fun n ω ↦ (αHat n ω, βHat n ω))) :
    let z₀ : Set.Icc (-R) R := ⟨0, neg_nonpos.mpr hR.le, hR.le⟩
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ dist (αHat n ω, βHat n ω) (z₀, z₀)}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ dist (αHat n ω) z₀}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ dist (βHat n ω) z₀}) atTop (𝓝 0)) := by
  intro z₀
  let y₁ : ℕ → Ω → ℕ := fun i ω ↦ ∑ r : Fin m₁, YILS i r ω
  let y₂ : ℕ → Ω → ℕ := fun i ω ↦ ∑ r : Fin m₂, YIMS i r ω
  let T : ℕ → Ω → ℕ := fun i ω ↦ YMAiNGO i ω + y₁ i ω + y₂ i ω
  let f : ℕ × ((Fin m₁ → ℕ) × (Fin m₂ → ℕ)) → ℕ × (ℕ × ℕ) :=
    fun p ↦ (∑ r : Fin m₁, p.2.1 r, (∑ r : Fin m₂, p.2.2 r,
      p.1 + (∑ r : Fin m₁, p.2.1 r) + (∑ r : Fin m₂, p.2.2 r)))
  have hf : Measurable f :=
    (Finset.measurable_sum _ fun r _ ↦ (measurable_pi_apply r).comp measurable_snd.fst).prodMk
      ((Finset.measurable_sum _ fun r _ ↦ (measurable_pi_apply r).comp measurable_snd.snd).prodMk
        ((measurable_fst.add
          (Finset.measurable_sum _ fun r _ ↦ (measurable_pi_apply r).comp measurable_snd.fst)).add
          (Finset.measurable_sum _ fun r _ ↦ (measurable_pi_apply r).comp measurable_snd.snd)))
  have hy₁Meas (i : ℕ) : Measurable (y₁ i) := Finset.measurable_sum _ fun r _ ↦ hILSMeas i r
  have hy₂Meas (i : ℕ) : Measurable (y₂ i) := Finset.measurable_sum _ fun r _ ↦ hIMSMeas i r
  have hTMeas (i : ℕ) : Measurable (T i) := ((hMAMeas i).add (hy₁Meas i)).add (hy₂Meas i)
  have hMAInt : Integrable (fun ω ↦ (YMAiNGO 0 ω : ℝ)) P :=
    (integrable_const (1 : ℝ)).mono' (measurable_from_top.comp (hMAMeas 0)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hMA 0 ω)
  have hILSInt (r : Fin m₁) : Integrable (fun ω ↦ (YILS 0 r ω : ℝ)) P :=
    (integrable_const (1 : ℝ)).mono' (measurable_from_top.comp (hILSMeas 0 r)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hILS 0 r ω)
  have hIMSInt (r : Fin m₂) : Integrable (fun ω ↦ (YIMS 0 r ω : ℝ)) P :=
    (integrable_const (1 : ℝ)).mono' (measurable_from_top.comp (hIMSMeas 0 r)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hIMS 0 r ω)
  have hy₁Int : Integrable (fun ω ↦ (y₁ 0 ω : ℝ)) P :=
    (integrable_const (m₁ : ℝ)).mono' (measurable_from_top.comp (hy₁Meas 0)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (Finset.sum_le_sum (s := Finset.univ) fun r _ ↦ hILS 0 r ω).trans
          (by simp))
  have hy₂Int : Integrable (fun ω ↦ (y₂ 0 ω : ℝ)) P :=
    (integrable_const (m₂ : ℝ)).mono' (measurable_from_top.comp (hy₂Meas 0)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (Finset.sum_le_sum (s := Finset.univ) fun r _ ↦ hIMS 0 r ω).trans
          (by simp))
  have hZero : popThreeArmCondScore 1 m₁ m₂ P (y₁ 0) (y₂ 0) (T 0) 0 0 = (0, 0) := by
    let Y₀ : Fin 1 → Ω → ℕ := fun _ ↦ YMAiNGO 0
    have hTeq (ω : Ω) : T 0 ω = (∑ r : Fin 1, Y₀ r ω) + y₁ 0 ω + y₂ 0 ω := by simp [T, Y₀]
    rw [popThreeArmCondScore_def]
    simp_rw [hTeq]
    exact result1_threeArm_unconditional (n₀ := 1) (n₁ := m₁) (n₂ := m₂) (by omega)
      (fun _ ↦ hMA 0) (hILS 0) (hIMS 0) (fun _ ↦ hMAInt) hILSInt hIMSInt
      (fun _ ↦ rfl) hEqILS hEqIMS
  have hEst' : ProbabilityTheory.IsApproxZEstimator atTop (fun _ ↦ P)
      (fun n ω (θ : Set.Icc (-R) R × Set.Icc (-R) R) ↦
        empThreeArmCondScore 1 m₁ m₂ y₁ y₂ T n ω θ.1.1 θ.2.1)
      (fun n ω ↦ (αHat n ω, βHat n ω)) := hEst
  have hPos' : 0 < P.real {ω | 0 < T 0 ω ∧ T 0 ω < 1 + m₁ + m₂} := hPos
  have hjoint := result1_threeArm_cMLE_consistent (n₀ := 1) (n₁ := m₁) (n₂ := m₂)
    (by omega) hm₁ hm₂ hR (y₁ := y₁) (y₂ := y₂) (T := T)
    hy₁Meas hy₂Meas hTMeas hy₁Int hy₂Int
    (fun i j hij ↦ (hindep hij).comp hf hf) (fun i ↦ (hident i).comp hf) hPos' hZero hEst'
  refine ⟨hjoint, ?_, ?_⟩
  · intro ε hε
    exact squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono fun ω hω ↦ by
        rw [Set.mem_ofPred_eq] at hω ⊢
        rw [Prod.dist_eq]
        exact le_trans hω (le_max_left _ _))
      (hjoint ε hε)
  · intro ε hε
    exact squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono fun ω hω ↦ by
        rw [Set.mem_ofPred_eq] at hω ⊢
        rw [Prod.dist_eq]
        exact le_trans hω (le_max_right _ _))
      (hjoint ε hε)

/-- **Result 1 (three-arm cMLE consistency for `(MAiNGO, ILS, IMS)` with `(1, 31, 31)` runs)**
(`eq:constancya` + `eq:ormodel`): given i.i.d. datasets `(YMAiNGO_i, YILS_i, YIMS_i)` with
marginal equality `E[YILS_0 r] = E[YMAiNGO_0]` and `E[YIMS_0 r] = E[YMAiNGO_0]` and positive
informative-dataset probability, any approximate cMLE `(αHat n, βHat n)` on `[-R, R] × [-R, R]`
converges in probability to `(0, 0)`. -/
theorem result1_threeArm_cMLE_consistent_maingo_ils_ims {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : ℝ} (hR : 0 < R)
    {YMAiNGO : ℕ → Ω → ℕ} {YILS YIMS : ℕ → Fin 31 → Ω → ℕ}
    {αHat βHat : ℕ → Ω → Set.Icc (-R) R}
    (hMA : ∀ i ω, YMAiNGO i ω ≤ 1) (hILS : ∀ i r ω, YILS i r ω ≤ 1)
    (hIMS : ∀ i r ω, YIMS i r ω ≤ 1)
    (hMAMeas : ∀ i, Measurable (YMAiNGO i))
    (hILSMeas : ∀ i r, Measurable (YILS i r)) (hIMSMeas : ∀ i r, Measurable (YIMS i r))
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun i ω ↦
      (YMAiNGO i ω, (fun r ↦ YILS i r ω, fun r ↦ YIMS i r ω))))
    (hident : ∀ i, IdentDistrib
      (fun ω ↦ (YMAiNGO i ω, (fun r ↦ YILS i r ω, fun r ↦ YIMS i r ω)))
      (fun ω ↦ (YMAiNGO 0 ω, (fun r ↦ YILS 0 r ω, fun r ↦ YIMS 0 r ω))) P P)
    (hEqILS : ∀ r : Fin 31, ∫ ω, (YILS 0 r ω : ℝ) ∂P = ∫ ω, (YMAiNGO 0 ω : ℝ) ∂P)
    (hEqIMS : ∀ r : Fin 31, ∫ ω, (YIMS 0 r ω : ℝ) ∂P = ∫ ω, (YMAiNGO 0 ω : ℝ) ∂P)
    (hPos : 0 < P.real {ω |
      0 < YMAiNGO 0 ω + (∑ r : Fin 31, YILS 0 r ω) + (∑ r : Fin 31, YIMS 0 r ω) ∧
      YMAiNGO 0 ω + (∑ r : Fin 31, YILS 0 r ω) + (∑ r : Fin 31, YIMS 0 r ω) < 1 + 31 + 31})
    (hEst : ProbabilityTheory.IsApproxZEstimator atTop (fun _ ↦ P)
      (fun n ω (θ : Set.Icc (-R) R × Set.Icc (-R) R) ↦
        empThreeArmCondScore 1 31 31
          (fun i ω' ↦ ∑ r : Fin 31, YILS i r ω')
          (fun i ω' ↦ ∑ r : Fin 31, YIMS i r ω')
          (fun i ω' ↦ YMAiNGO i ω' + (∑ r : Fin 31, YILS i r ω') + (∑ r : Fin 31, YIMS i r ω'))
          n ω θ.1.1 θ.2.1)
      (fun n ω ↦ (αHat n ω, βHat n ω))) :
    let z₀ : Set.Icc (-R) R := ⟨0, neg_nonpos.mpr hR.le, hR.le⟩
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ dist (αHat n ω, βHat n ω) (z₀, z₀)}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ dist (αHat n ω) z₀}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ dist (βHat n ω) z₀}) atTop (𝓝 0)) :=
  result1_threeArm_cMLE_consistent_arms (m₁ := 31) (m₂ := 31) (by omega) (by omega) hR
    hMA hILS hIMS hMAMeas hILSMeas hIMSMeas hindep hident hEqILS hEqIMS hPos hEst

/-! ### 2. Non-Vacuity Witness Under Heterogeneity of Stratum Odds Ratios -/

/-- Finite sample space `(stratum, Y₀, Y₁, Y₂)` with two equally likely strata and one binary
trial per solver (`MAiNGO`, `ILS`, `IMS`). -/
abbrev ΩMisspec : Type := Fin 2 × Bool × Bool × Bool

private noncomputable def misspecNNWeight (ω : ΩMisspec) : ℝ≥0 :=
  if ω.1 = 0 then
    (1 / 2 : ℝ≥0) * (if ω.2.1 then 1 / 4 else 3 / 4) *
      (if ω.2.2.1 then 3 / 4 else 1 / 4) * (1 / 2 : ℝ≥0)
  else
    (1 / 2 : ℝ≥0) * (if ω.2.1 then 3 / 4 else 1 / 4) *
      (if ω.2.2.1 then 1 / 4 else 3 / 4) * (1 / 2 : ℝ≥0)

private lemma sum_misspecNNWeight_eq_one : (∑ ω : ΩMisspec, (misspecNNWeight ω : ℝ≥0∞)) = 1 := by
  have hreal : (∑ ω : ΩMisspec, (misspecNNWeight ω : ℝ)) = 1 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, misspecNNWeight]
    norm_num
  have hnn : (∑ ω : ΩMisspec, misspecNNWeight ω) = 1 := by
    apply NNReal.coe_injective
    push_cast
    exact hreal
  simpa using congrArg (ENNReal.ofNNReal) hnn

private noncomputable def misspecPMF : PMF ΩMisspec :=
  PMF.ofFintype (fun ω ↦ (misspecNNWeight ω : ℝ≥0∞)) sum_misspecNNWeight_eq_one

/-- Concrete probability measure on `ΩMisspec` exhibiting misspecification of homogeneous odds
ratios across strata together with marginal equality (`eq:constancya`). -/
noncomputable def misspecMeasure : Measure ΩMisspec :=
  misspecPMF.toMeasure

/-- `misspecMeasure` is a probability measure. -/
theorem isProbabilityMeasure_misspecMeasure : IsProbabilityMeasure misspecMeasure :=
  PMF.toMeasure.isProbabilityMeasure misspecPMF

/-- Binary indicator for arm 0 (`MAiNGO`) on `ΩMisspec`. -/
def misspecY₀ (ω : ΩMisspec) : ℕ := if ω.2.1 then 1 else 0

/-- Binary indicator for arm 1 (`ILS`) on `ΩMisspec`. -/
def misspecY₁ (ω : ΩMisspec) : ℕ := if ω.2.2.1 then 1 else 0

/-- Binary indicator for arm 2 (`IMS`) on `ΩMisspec`. -/
def misspecY₂ (ω : ΩMisspec) : ℕ := if ω.2.2.2 then 1 else 0

private lemma integral_misspecMeasure (f : ΩMisspec → ℝ) :
    ∫ ω, f ω ∂misspecMeasure = ∑ ω : ΩMisspec, (misspecNNWeight ω : ℝ) * f ω := by
  rw [misspecMeasure, PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hpmf : misspecPMF ω = (misspecNNWeight ω : ℝ≥0∞) := rfl
  rw [hpmf, ENNReal.coe_toReal, smul_eq_mul]

/-- **Concrete misspecified witness (`sec:stats_proof`, Result 1)**:
1. The stratum odds ratios differ across strata (`9 ≠ 1 / 9` and `3 ≠ 1 / 3`), so neither the
   two-arm nor the three-arm homogeneous odds-ratio model (`eq:ormodel`) holds on `ΩMisspec`;
2. Marginal convergence probabilities are equal (`1 / 2`) across all three arms (`eq:constancya`);
3. Informative totals have strictly positive probability in both the two-arm (`5 / 8 > 0`) and
   three-arm (`13 / 16 > 0`) designs;
4. Both conditional expected scores vanish at `0` / `(0, 0)`, and `(0)` / `(0, 0)` are the unique
   roots of the respective population score equations (`popCondScore` and `popThreeArmCondScore`).
-/
theorem result1_misspecified_witness :
    (∀ α : ℝ, ¬ (SatisfiesHomogeneousOddsRatio (3 / 4) (1 / 4) α ∧
        SatisfiesHomogeneousOddsRatio (1 / 4) (3 / 4) α)) ∧
    (∀ α β : ℝ, ¬ (SatisfiesThreeArmOddsRatio (3 / 4) (1 / 2) (1 / 4) α β ∧
        SatisfiesThreeArmOddsRatio (1 / 4) (1 / 2) (3 / 4) α β)) ∧
    (∫ ω, (misspecY₀ ω : ℝ) ∂misspecMeasure = 1 / 2) ∧
    (∫ ω, (misspecY₁ ω : ℝ) ∂misspecMeasure = 1 / 2) ∧
    (∫ ω, (misspecY₂ ω : ℝ) ∂misspecMeasure = 1 / 2) ∧
    (0 < misspecMeasure.real {ω | 0 < misspecY₀ ω + misspecY₁ ω ∧
        misspecY₀ ω + misspecY₁ ω < 2}) ∧
    (0 < misspecMeasure.real {ω | 0 < misspecY₀ ω + misspecY₁ ω + misspecY₂ ω ∧
        misspecY₀ ω + misspecY₁ ω + misspecY₂ ω < 3}) ∧
    (∀ α : ℝ, popCondScore 1 misspecMeasure misspecY₀ (fun ω ↦ misspecY₀ ω + misspecY₁ ω) α = 0 ↔
        α = 0) ∧
    (∀ α β : ℝ, popThreeArmCondScore 1 1 1 misspecMeasure misspecY₁ misspecY₂
        (fun ω ↦ misspecY₀ ω + misspecY₁ ω + misspecY₂ ω) α β = (0, 0) ↔ (α, β) = (0, 0)) := by
  have : IsProbabilityMeasure misspecMeasure := isProbabilityMeasure_misspecMeasure
  have hno2 : ∀ α : ℝ, ¬ (SatisfiesHomogeneousOddsRatio (3 / 4) (1 / 4) α ∧
      SatisfiesHomogeneousOddsRatio (1 / 4) (3 / 4) α) := by
    rintro α ⟨h1, h2⟩
    rw [satisfiesHomogeneousOddsRatio_iff, odds_def, odds_def] at h1 h2
    norm_num at h1 h2
    linarith [Real.exp_pos α]
  have hno3 : ∀ α β : ℝ, ¬ (SatisfiesThreeArmOddsRatio (3 / 4) (1 / 2) (1 / 4) α β ∧
      SatisfiesThreeArmOddsRatio (1 / 4) (1 / 2) (3 / 4) α β) := by
    rintro α β ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    rw [odds_def, odds_def] at h1 h2
    norm_num at h1 h2
    linarith [Real.exp_pos α]
  have hy₀ : ∫ ω, (misspecY₀ ω : ℝ) ∂misspecMeasure = 1 / 2 := by
    rw [integral_misspecMeasure]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool,
      misspecNNWeight, misspecY₀]
    norm_num
  have hy₁ : ∫ ω, (misspecY₁ ω : ℝ) ∂misspecMeasure = 1 / 2 := by
    rw [integral_misspecMeasure]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool,
      misspecNNWeight, misspecY₁]
    norm_num
  have hy₂ : ∫ ω, (misspecY₂ ω : ℝ) ∂misspecMeasure = 1 / 2 := by
    rw [integral_misspecMeasure]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool,
      misspecNNWeight, misspecY₂]
    norm_num
  have hpos2 :
      0 < misspecMeasure.real {ω | 0 < misspecY₀ ω + misspecY₁ ω ∧
        misspecY₀ ω + misspecY₁ ω < 2} := by
    let A2 : Set ΩMisspec := {ω | 0 < misspecY₀ ω + misspecY₁ ω ∧ misspecY₀ ω + misspecY₁ ω < 2}
    have hint_A2 :
        misspecMeasure.real A2 = ∫ ω, A2.indicator (fun _ ↦ (1 : ℝ)) ω ∂misspecMeasure := by
      simp [integral_indicator, MeasurableSet.of_discrete]
    rw [hint_A2, integral_misspecMeasure]
    simp only [Set.indicator_apply, A2, Set.mem_ofPred_eq]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool,
      misspecNNWeight, misspecY₀, misspecY₁]
    norm_num
  have hpos3 :
      0 < misspecMeasure.real {ω | 0 < misspecY₀ ω + misspecY₁ ω + misspecY₂ ω ∧
        misspecY₀ ω + misspecY₁ ω + misspecY₂ ω < 3} := by
    let A3 : Set ΩMisspec :=
      {ω | 0 < misspecY₀ ω + misspecY₁ ω + misspecY₂ ω ∧
        misspecY₀ ω + misspecY₁ ω + misspecY₂ ω < 3}
    have hint_A3 :
        misspecMeasure.real A3 = ∫ ω, A3.indicator (fun _ ↦ (1 : ℝ)) ω ∂misspecMeasure := by
      simp [integral_indicator, MeasurableSet.of_discrete]
    rw [hint_A3, integral_misspecMeasure]
    simp only [Set.indicator_apply, A3, Set.mem_ofPred_eq]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool,
      misspecNNWeight, misspecY₀, misspecY₁, misspecY₂]
    norm_num
  have hbound₀ : ∀ ω, misspecY₀ ω ≤ 1 := fun ω ↦ by rw [misspecY₀]; split_ifs <;> omega
  have hbound₁ : ∀ ω, misspecY₁ ω ≤ 1 := fun ω ↦ by rw [misspecY₁]; split_ifs <;> omega
  have hbound₂ : ∀ ω, misspecY₂ ω ≤ 1 := fun ω ↦ by rw [misspecY₂]; split_ifs <;> omega
  have hint₀ : Integrable (fun ω ↦ (misspecY₀ ω : ℝ)) misspecMeasure :=
    Integrable.of_finite
  have hint₁ : Integrable (fun ω ↦ (misspecY₁ ω : ℝ)) misspecMeasure :=
    Integrable.of_finite
  have hint₂ : Integrable (fun ω ↦ (misspecY₂ ω : ℝ)) misspecMeasure :=
    Integrable.of_finite
  have hpop2_zero :
      popCondScore 1 misspecMeasure misspecY₀ (fun ω ↦ misspecY₀ ω + misspecY₁ ω) 0 = 0 := by
    let YHat : Fin 1 → ΩMisspec → ℕ := fun _ ↦ misspecY₁
    have hEqScore :
        (fun ω ↦ condScore 1 0 (misspecY₀ ω) (misspecY₀ ω + misspecY₁ ω)) =
          fun ω ↦ condScore 1 0 (misspecY₀ ω) (misspecY₀ ω + ∑ r : Fin 1, YHat r ω) := by
      ext ω; simp [YHat]
    rw [popCondScore_def, hEqScore]
    exact result1_twoArm_unconditional hbound₀ (fun _ ↦ hbound₁) hint₀ (fun _ ↦ hint₁)
      fun _ ↦ hy₁.trans hy₀.symm
  have hpop3_zero :
      popThreeArmCondScore 1 1 1 misspecMeasure misspecY₁ misspecY₂
        (fun ω ↦ misspecY₀ ω + misspecY₁ ω + misspecY₂ ω) 0 0 = (0, 0) := by
    let Y₀ : Fin 1 → ΩMisspec → ℕ := fun _ ↦ misspecY₀
    let Y₁ : Fin 1 → ΩMisspec → ℕ := fun _ ↦ misspecY₁
    let Y₂ : Fin 1 → ΩMisspec → ℕ := fun _ ↦ misspecY₂
    have hEqScore :
        (fun ω ↦ threeArmCondScore 1 1 1 0 0 (misspecY₁ ω) (misspecY₂ ω)
            (misspecY₀ ω + misspecY₁ ω + misspecY₂ ω)) =
          fun ω ↦ threeArmCondScore 1 1 1 0 0 (∑ r : Fin 1, Y₁ r ω) (∑ r : Fin 1, Y₂ r ω)
            ((∑ r : Fin 1, Y₀ r ω) + (∑ r : Fin 1, Y₁ r ω) + (∑ r : Fin 1, Y₂ r ω)) := by
      ext ω <;> simp [Y₀, Y₁, Y₂]
    rw [popThreeArmCondScore_def, hEqScore]
    exact result1_threeArm_unconditional (n₀ := 1) (n₁ := 1) (n₂ := 1) (by omega)
      (fun _ ↦ hbound₀) (fun _ ↦ hbound₁) (fun _ ↦ hbound₂)
      (fun _ ↦ hint₀) (fun _ ↦ hint₁) (fun _ ↦ hint₂)
      (fun _ ↦ hy₀) (fun _ ↦ hy₁) (fun _ ↦ hy₂)
  refine ⟨hno2, hno3, hy₀, hy₁, hy₂, hpos2, hpos3, ?_, ?_⟩
  · intro α
    exact popCondScore_eq_zero_iff (Measurable.of_discrete).aemeasurable
      (Measurable.of_discrete).aemeasurable hint₀ hpos2 hpop2_zero α
  · intro α β
    exact popThreeArmCondScore_eq_zero_iff (n₀ := 1) (n₁ := 1) (n₂ := 1)
      (y₁ := misspecY₁) (y₂ := misspecY₂)
      (T := fun ω ↦ misspecY₀ ω + misspecY₁ ω + misspecY₂ ω)
      (by omega) (by omega) (by omega)
      (Measurable.of_discrete).aemeasurable (Measurable.of_discrete).aemeasurable
      (Measurable.of_discrete).aemeasurable hint₁ hint₂ hpos3 hpop3_zero α β

end Papers.arxiv_2503_03625
