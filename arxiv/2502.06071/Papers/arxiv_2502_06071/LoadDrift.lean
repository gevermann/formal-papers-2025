module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryokichi Tanaka, "Cutoff for congestion
   dynamics and related generalized exclusion processes", arXiv:2502.06071,
   https://arxiv.org/abs/2502.06071v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06071.ChainDefs
public import Papers.arxiv_2502_06071.ContractingDrift

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section 2 Drift, Variance, Typical-Set Stability, Burning-In, and Square-Root Bounds

Formalization of one-step drift equations, coordinate mean and variance
bounds, contracting-drift inequalities (`\label{Eq:load}`, squared contraction for
`\label{Lem:load_matrix_square_root}`),
typical-set stability, burning-in tail bounds,
and square-root fluctuation bounds for the load profile chain under
standard Lean axioms.

## Main declarations

* `load_one_step_mean`, `load_coord_step_abs_le_one`, `load_step_ae_pos`, `load_coord_condExp_eq`.
* `load_coord_mean_eq`, `load_stationary_coord_mean_eq`, `load_coord_var_le`,
  `load_stationary_coord_var_le`.
* `loadDelta_step_condExp_le`, `load_norm_sq_expectation_le`.
* `loadGoodSet_stay_bound`, `loadGoodSet_burningIn_bound`.
* `load_square_root_bound_of_law`, `load_square_root_bound`, `load_stationary_square_root_bound`.

## Source correspondence

`20250207congestion.tex` (`arXiv:2502.06071`):
`\label{Sec:load}` (lines 409–600), `\label{Thm:load_lower}` proof (lines 968–1045),
`\label{Lem:burning-in}` (lines 1142–1172), and `\label{Lem:load_matrix_square_root}`
(lines 1394–1404). Source discrepancies: None.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Finset TauCeti.Probability

namespace Papers.arxiv_2502_06071

/-! ### 0. Internal Bridge Helpers for `loadChainLaw` -/

private lemma isFiniteMeasure_loadChainLaw {Q n κ : ℕ} (ν : Measure (LoadSpace Q n κ))
    [IsFiniteMeasure ν] : IsFiniteMeasure (loadChainLaw Q n κ ν) := by
  rw [loadChainLaw_def]; infer_instance

private lemma integrable_eval_loadChainLaw {Q n κ : ℕ} (ν : Measure (LoadSpace Q n κ))
    [IsFiniteMeasure ν] (t : ℕ) (f : LoadSpace Q n κ → ℝ) :
    Integrable (fun ω : ℕ → LoadSpace Q n κ ↦ f (ω t)) (loadChainLaw Q n κ ν) := by
  rw [loadChainLaw_def]; exact integrable_eval_markovChainLaw (loadKernel Q n κ) ν t f

private lemma condExp_eval_succ_loadChainLaw {Q n κ : ℕ} (ν : Measure (LoadSpace Q n κ))
    [IsFiniteMeasure ν] (t : ℕ) (f : LoadSpace Q n κ → ℝ) :
    (loadChainLaw Q n κ ν)[fun ω ↦ f (ω (t + 1)) | Filtration.piLE t] =ᵐ[loadChainLaw Q n κ ν]
      fun ω ↦ ∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ (ω t) ξ' * f ξ' := by
  rw [loadChainLaw_def]
  exact condExp_eval_succ_markovChainLaw (isStochasticMatrix_loadMatrix Q n κ)
    (loadKernel_apply_singleton Q n κ) ν t f

private lemma loadChainLaw_dirac_eval_zero_ae {Q n κ : ℕ} (ξ₀ : LoadSpace Q n κ) :
    ∀ᵐ ω ∂(loadChainLaw Q n κ (Measure.dirac ξ₀)), ω 0 = ξ₀ := by
  have hmeas : (loadChainLaw Q n κ (Measure.dirac ξ₀)).real {ω | ω 0 = ξ₀} = 1 := by
    rw [loadChainLaw_def, markovChainLaw_dirac_eval_singleton
      (isStochasticMatrix_loadMatrix Q n κ) (loadKernel_apply_singleton Q n κ) ξ₀ 0 ξ₀]; simp
  have hset : MeasurableSet {ω : ℕ → LoadSpace Q n κ | ω 0 = ξ₀} := by
    change MeasurableSet ((fun ω : ℕ → LoadSpace Q n κ ↦ ω 0) ⁻¹' {ξ₀})
    exact measurable_pi_apply 0 (measurableSet_singleton ξ₀)
  rw [ae_iff]; change loadChainLaw Q n κ (Measure.dirac ξ₀) {ω | ω 0 = ξ₀}ᶜ = 0
  rw [measure_compl hset (measure_ne_top _ _), measure_univ,
    (ENNReal.toReal_eq_one_iff _).mp hmeas, tsub_self]

private lemma integral_eval_zero_dirac {Q n κ : ℕ} (ξ₀ : LoadSpace Q n κ)
    (f : LoadSpace Q n κ → ℝ) :
    ∫ ω, f (ω 0) ∂(loadChainLaw Q n κ (Measure.dirac ξ₀)) = f ξ₀ :=
  (integral_congr_ae (g := fun _ ↦ f ξ₀)
    ((loadChainLaw_dirac_eval_zero_ae ξ₀).mono fun _ hω ↦ congrArg f hω)).trans
    (by rw [integral_const, probReal_univ, one_smul])

/-! ### 1. Exact One-Step Drift, Step Size, and Path-Space Conditional Expectation -/

private def stepLoad {Q n κ : ℕ} (ξ : LoadSpace Q n κ) {a b : Fin Q} (hab : a ≠ b)
    (ha : 1 ≤ ξ.1 a) (hb : ξ.1 b + 1 ≤ κ) : LoadSpace Q n κ :=
  ⟨fun w ↦ if w = a then ξ.1 a - 1 else if w = b then ξ.1 b + 1 else ξ.1 w,
   ⟨fun w ↦ by dsimp only; split_ifs; exacts [(Nat.sub_le _ _).trans (ξ.2.1 a), hb, ξ.2.1 w],
    by
      have hsplit : ∀ f : Fin Q → ℕ, ∑ w : Fin Q, f w =
          f a + (f b + ∑ w ∈ (Finset.univ.erase a).erase b, f w) := fun f ↦ by
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
          ← Finset.add_sum_erase (Finset.univ.erase a) f
            (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩)]
      rw [hsplit]; have h1 := hsplit ξ.1; rw [ξ.2.2] at h1
      have hrest : (∑ w ∈ (Finset.univ.erase a).erase b,
          (if w = a then ξ.1 a - 1 else if w = b then ξ.1 b + 1 else ξ.1 w)) =
          ∑ w ∈ (Finset.univ.erase a).erase b, ξ.1 w :=
        Finset.sum_congr rfl fun w hw ↦ by
          simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1, (Finset.mem_erase.mp hw).1]
      simp only [↓reduceIte, hab.symm, hrest]; omega⟩⟩

private lemma isLoadStep_stepLoad {Q n κ : ℕ} (ξ : LoadSpace Q n κ) {a b : Fin Q} (hab : a ≠ b)
    (ha : 1 ≤ ξ.1 a) (hb : ξ.1 b + 1 ≤ κ) :
    IsLoadStep ξ.1 (stepLoad ξ hab ha hb).1 a b :=
  ⟨hab, by simp [stepLoad]; omega, by simp [stepLoad, hab.symm],
    fun w hwa hwb ↦ by simp [stepLoad, hwa, hwb]⟩

private lemma eq_stepLoad_of_isLoadStep {Q n κ : ℕ} {ξ ξ' : LoadSpace Q n κ} {a b : Fin Q}
    (hs : IsLoadStep ξ.1 ξ'.1 a b) :
    ξ' = stepLoad ξ hs.1 (by linarith [hs.2.1]) (by have := ξ'.2.1 b; linarith [hs.2.2.1]) := by
  refine LoadSpace.ext (funext fun w ↦ ?_)
  by_cases hwa : w = a
  · subst hwa; simp only [stepLoad, ↓reduceIte]; have := hs.2.1; omega
  · by_cases hwb : w = b
    · subst hwb; simp only [stepLoad, hwa, ↓reduceIte]; exact hs.2.2.1
    · simp only [stepLoad, hwa, hwb, ↓reduceIte]; exact hs.2.2.2 w hwa hwb

private lemma sum_sub_loadSpace_eq {Q n κ : ℕ} (ξ : LoadSpace Q n κ) :
    ∑ w : Fin Q, (κ - ξ.1 w) = κ * Q - n := by
  have hadd : (∑ w : Fin Q, (κ - ξ.1 w)) + ∑ w : Fin Q, ξ.1 w = κ * Q := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun w _ ↦ Nat.sub_add_cancel (ξ.2.1 w)]
    simp [Nat.mul_comm]
  rw [ξ.2.2] at hadd; omega

/-- Exact one-step conditional drift identity for coordinate `v` of the
load profile chain:
$\sum_{\xi'} P(\xi, \xi') (\xi'_v - \xi_v) = \frac{\kappa}{1 + N - n} -
\frac{N}{1 + N - n} \frac{\xi_v}{n}$. -/
theorem load_one_step_mean {Q n κ : ℕ} (hn : 0 < n) (ξ : LoadSpace Q n κ) (v : Fin Q) :
    ∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * ((ξ'.1 v : ℝ) - (ξ.1 v : ℝ)) =
      (κ : ℝ) / (1 + ((κ * Q - n : ℕ) : ℝ)) -
        ((κ * Q : ℕ) : ℝ) / (1 + ((κ * Q - n : ℕ) : ℝ)) * ((ξ.1 v : ℝ) / (n : ℝ)) := by
  classical
  have hle : n ≤ κ * Q := nonempty_loadSpace_iff.mp ⟨ξ⟩
  let D : ℝ := 1 + ((κ * Q - n : ℕ) : ℝ)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hden : 1 + (κ * Q : ℝ) - (n : ℝ) = D := by
    dsimp only [D]; rw [Nat.cast_sub hle]; push_cast; ring
  let Splus := Finset.univ.filter fun ξ' : LoadSpace Q n κ ↦ ∃ a : Fin Q, IsLoadStep ξ.1 ξ'.1 a v
  let Sminus := Finset.univ.filter fun ξ' : LoadSpace Q n κ ↦ ∃ b : Fin Q, IsLoadStep ξ.1 ξ'.1 v b
  have hdisj : Disjoint Splus Sminus :=
    Finset.disjoint_filter.mpr fun _ _ ⟨_, ha⟩ ⟨_, hb⟩ ↦ by
      have := ha.2.2.1; have := hb.2.1; omega
  have hsplit : ∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * ((ξ'.1 v : ℝ) - (ξ.1 v : ℝ)) =
      (∑ ξ' ∈ Splus, loadMatrix Q n κ ξ ξ') - ∑ ξ' ∈ Sminus, loadMatrix Q n κ ξ ξ' := by
    have hzero : ∀ ξ' ∈ (Finset.univ : Finset (LoadSpace Q n κ)),
        ξ' ∉ Splus ∪ Sminus → loadMatrix Q n κ ξ ξ' * ((ξ'.1 v : ℝ) - (ξ.1 v : ℝ)) = 0 := by
      intro ξ' _ hnot
      by_cases hEq : ξ = ξ'
      · subst hEq; simp
      · by_cases hex : ∃ a b : Fin Q, IsLoadStep ξ.1 ξ'.1 a b
        · obtain ⟨a, b, hs⟩ := hex
          have hva : v ≠ a := fun h ↦ hnot (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, h ▸ hs⟩))
          have hvb : v ≠ b := fun h ↦ hnot (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, h ▸ hs⟩))
          rw [hs.2.2.2 v hva hvb, sub_self, mul_zero]
        · push Not at hex; rw [loadMatrix_apply_of_not_isLoadStep hEq hex, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ (Splus ∪ Sminus)) hzero,
      Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun ξ' hξ' ↦ by
        obtain ⟨_, ha⟩ := (Finset.mem_filter.mp hξ').2
        rw [show (ξ'.1 v : ℝ) - (ξ.1 v : ℝ) = 1 by rw [ha.2.2.1]; push_cast; ring, mul_one]
    · exact Finset.sum_congr rfl fun ξ' hξ' ↦ by
        obtain ⟨_, hb⟩ := (Finset.mem_filter.mp hξ').2
        have h1 : (ξ'.1 v : ℝ) + 1 = (ξ.1 v : ℝ) := by exact_mod_cast hb.2.1
        rw [show (ξ'.1 v : ℝ) - (ξ.1 v : ℝ) = -1 by linarith]; ring
  have hplus_eq : ∑ ξ' ∈ Splus, loadMatrix Q n κ ξ ξ' =
      ∑ a ∈ Finset.univ.erase v, ((ξ.1 a : ℝ) / (n : ℝ)) * (((κ - ξ.1 v : ℕ) : ℝ) / D) := by
    rw [← Finset.sum_bij (s := (Finset.univ.erase v).filter fun a ↦ 1 ≤ ξ.1 a ∧ ξ.1 v + 1 ≤ κ)
      (fun a ha ↦ stepLoad ξ (Finset.ne_of_mem_erase (Finset.mem_filter.mp ha).1)
        (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp ha).2.2)
      (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, isLoadStep_stepLoad ξ _ _ _⟩)
      (fun _ _ _ _ heq ↦
        ((isLoadStep_stepLoad ξ _ _ _).unique (heq.symm ▸ isLoadStep_stepLoad ξ _ _ _)).1)
      (fun ξ' hξ' ↦ by
        obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hξ').2
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha.1, Finset.mem_univ a⟩,
          by linarith [ha.2.1], by have := ξ'.2.1 v; linarith [ha.2.2.1]⟩,
          (eq_stepLoad_of_isLoadStep ha).symm⟩)
      (fun _ _ ↦ by rw [loadMatrix_apply_of_isLoadStep (isLoadStep_stepLoad ξ _ _ _), hden])]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot ↦ ?_
    have : ¬ (1 ≤ ξ.1 a ∧ ξ.1 v + 1 ≤ κ) := fun h ↦ hnot (Finset.mem_filter.mpr ⟨ha, h⟩)
    by_cases h1 : ξ.1 a = 0
    · simp [h1]
    · simp [show κ - ξ.1 v = 0 by have := ξ.2.1 v; omega]
  have hminus_eq : ∑ ξ' ∈ Sminus, loadMatrix Q n κ ξ ξ' =
      ∑ b ∈ Finset.univ.erase v, ((ξ.1 v : ℝ) / (n : ℝ)) * (((κ - ξ.1 b : ℕ) : ℝ) / D) := by
    rw [← Finset.sum_bij (s := (Finset.univ.erase v).filter fun b ↦ 1 ≤ ξ.1 v ∧ ξ.1 b + 1 ≤ κ)
      (fun b hb ↦ stepLoad ξ (Finset.ne_of_mem_erase (Finset.mem_filter.mp hb).1).symm
        (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp hb).2.2)
      (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, isLoadStep_stepLoad ξ _ _ _⟩)
      (fun _ _ _ _ heq ↦
        ((isLoadStep_stepLoad ξ _ _ _).unique (heq.symm ▸ isLoadStep_stepLoad ξ _ _ _)).2)
      (fun ξ' hξ' ↦ by
        obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hξ').2
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb.1.symm, Finset.mem_univ b⟩,
          by linarith [hb.2.1], by have := ξ'.2.1 b; linarith [hb.2.2.1]⟩,
          (eq_stepLoad_of_isLoadStep hb).symm⟩)
      (fun _ _ ↦ by rw [loadMatrix_apply_of_isLoadStep (isLoadStep_stepLoad ξ _ _ _), hden])]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnot ↦ ?_
    have : ¬ (1 ≤ ξ.1 v ∧ ξ.1 b + 1 ≤ κ) := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hb, h⟩)
    by_cases h1 : ξ.1 v = 0
    · simp [h1]
    · simp [show κ - ξ.1 b = 0 by have := ξ.2.1 b; omega]
  have hsum_a : ∑ a ∈ Finset.univ.erase v, (ξ.1 a : ℝ) = (n : ℝ) - (ξ.1 v : ℝ) := by
    linarith [Finset.add_sum_erase Finset.univ (fun w : Fin Q ↦ (ξ.1 w : ℝ)) (Finset.mem_univ v),
      show ∑ w : Fin Q, (ξ.1 w : ℝ) = (n : ℝ) by exact_mod_cast ξ.2.2]
  have hsum_b : ∑ b ∈ Finset.univ.erase v, ((κ - ξ.1 b : ℕ) : ℝ) =
      ((κ * Q - n : ℕ) : ℝ) - ((κ - ξ.1 v : ℕ) : ℝ) := by
    linarith [Finset.add_sum_erase Finset.univ
      (fun w : Fin Q ↦ ((κ - ξ.1 w : ℕ) : ℝ)) (Finset.mem_univ v),
      show ∑ w : Fin Q, ((κ - ξ.1 w : ℕ) : ℝ) = ((κ * Q - n : ℕ) : ℝ) by
        exact_mod_cast sum_sub_loadSpace_eq ξ]
  rw [hsplit, hplus_eq, hminus_eq, ← Finset.sum_mul, ← Finset.sum_div, hsum_a,
    ← Finset.mul_sum, ← Finset.sum_div, hsum_b]
  change (((n : ℝ) - (ξ.1 v : ℝ)) / (n : ℝ)) * (((κ - ξ.1 v : ℕ) : ℝ) / D) -
      ((ξ.1 v : ℝ) / (n : ℝ)) * ((((κ * Q - n : ℕ) : ℝ) - ((κ - ξ.1 v : ℕ) : ℝ)) / D) =
    (κ : ℝ) / D - ((κ * Q : ℕ) : ℝ) / D * ((ξ.1 v : ℝ) / (n : ℝ))
  rw [Nat.cast_sub (ξ.2.1 v), Nat.cast_sub hle]
  field_simp [Nat.cast_ne_zero.mpr hn.ne', hD_pos.ne']; ring

/-- Every positive-probability one-step transition of `loadMatrix` changes each coordinate by at
most $1$. -/
theorem load_coord_step_abs_le_one {Q n κ : ℕ} {ξ ξ' : LoadSpace Q n κ}
    (hpos : 0 < loadMatrix Q n κ ξ ξ') (v : Fin Q) :
    |(ξ'.1 v : ℝ) - (ξ.1 v : ℝ)| ≤ 1 := by
  by_cases hEq : ξ = ξ'
  · subst hEq; simp
  · have hex : ∃ a b : Fin Q, IsLoadStep ξ.1 ξ'.1 a b := by
      by_contra hnot; push Not at hnot; linarith [loadMatrix_apply_of_not_isLoadStep hEq hnot]
    obtain ⟨a, b, hs⟩ := hex
    by_cases hva : v = a
    · subst hva
      have h1 : (ξ'.1 v : ℝ) + 1 = (ξ.1 v : ℝ) := by exact_mod_cast hs.2.1
      rw [show (ξ'.1 v : ℝ) - (ξ.1 v : ℝ) = -1 by linarith, abs_neg, abs_one]
    · by_cases hvb : v = b
      · subst hvb
        have h1 : (ξ'.1 v : ℝ) = (ξ.1 v : ℝ) + 1 := by exact_mod_cast hs.2.2.1
        rw [show (ξ'.1 v : ℝ) - (ξ.1 v : ℝ) = 1 by linarith, abs_one]
      · rw [hs.2.2.2 v hva hvb, sub_self, abs_zero]; exact zero_le_one

private lemma abs_load_one_step_mean_le_one {Q n κ : ℕ} (ξ : LoadSpace Q n κ) (v : Fin Q) :
    |∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * ((ξ'.1 v : ℝ) - (ξ.1 v : ℝ))| ≤ 1 := by
  have hst := isStochasticMatrix_loadMatrix Q n κ
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' := Finset.sum_le_sum fun ξ' _ ↦ by
        rw [abs_mul, abs_of_nonneg (hst.nonneg ξ ξ')]
        rcases eq_or_lt_of_le (hst.nonneg ξ ξ') with h0 | hpos
        · rw [← h0, zero_mul]
        · exact mul_le_of_le_one_right hpos.le (load_coord_step_abs_le_one hpos v)
    _ = 1 := hst.row_sum ξ

/-- Under `loadChainLaw`, every step $\omega(t) \to \omega(t + 1)$ almost surely has strictly
positive transition probability under `loadMatrix`. -/
theorem load_step_ae_pos {Q n κ : ℕ} (ν : Measure (LoadSpace Q n κ)) [IsFiniteMeasure ν] (t : ℕ) :
    ∀ᵐ ω ∂(loadChainLaw Q n κ ν), 0 < loadMatrix Q n κ (ω t) (ω (t + 1)) := by
  classical
  have : IsFiniteMeasure (loadChainLaw Q n κ ν) := isFiniteMeasure_loadChainLaw ν
  let ind : LoadSpace Q n κ → (ℕ → LoadSpace Q n κ) → ℝ := fun ξ ω ↦ if ω t = ξ then 1 else 0
  let zeroFn : LoadSpace Q n κ → LoadSpace Q n κ → ℝ := fun ξ η ↦
    if loadMatrix Q n κ ξ η = 0 then 1 else 0
  have hae_each : ∀ ξ : LoadSpace Q n κ,
      ∀ᵐ ω ∂(loadChainLaw Q n κ ν), ind ξ ω * zeroFn ξ (ω (t + 1)) = 0 := fun ξ ↦ by
    have hsm1 : StronglyMeasurable[Filtration.piLE t] (ind ξ) :=
      (Measurable.of_discrete (f := fun x : LoadSpace Q n κ ↦ if x = ξ then (1 : ℝ) else 0)
        ).stronglyMeasurable.comp_measurable (Filtration.adapted_piLE t)
    have hint2 := integrable_eval_loadChainLaw ν (t + 1) (zeroFn ξ)
    have hint12 : Integrable (fun ω ↦ ind ξ ω * zeroFn ξ (ω (t + 1))) (loadChainLaw Q n κ ν) :=
      hint2.bdd_mul (c := 1) (hsm1.mono (Filtration.piLE.le t)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by dsimp only [ind]; split_ifs <;> simp)
    have hae0 : (loadChainLaw Q n κ ν)[fun ω ↦ ind ξ ω * zeroFn ξ (ω (t + 1)) | Filtration.piLE t]
        =ᵐ[loadChainLaw Q n κ ν] fun _ ↦ (0 : ℝ) := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hsm1 hint12 hint2,
        condExp_eval_succ_loadChainLaw ν t (zeroFn ξ)] with ω h1 h2
      change (loadChainLaw Q n κ ν)[ind ξ * fun ω' ↦ zeroFn ξ (ω' (t + 1)) | Filtration.piLE t] ω
        = 0
      rw [h1, Pi.mul_apply, h2]
      by_cases hEq : ω t = ξ
      · subst hEq
        rw [Finset.sum_eq_zero fun η _ ↦ by dsimp only [zeroFn]; split_ifs with h0 <;> simp [h0],
          mul_zero]
      · simp [ind, hEq]
    exact (integral_eq_zero_iff_of_nonneg
      (fun ω ↦ by dsimp only [ind, zeroFn]; split_ifs <;> norm_num) hint12).mp
      (by rw [← integral_condExp (Filtration.piLE.le t), integral_congr_ae hae0, integral_zero])
  filter_upwards [ae_all_iff.mpr hae_each] with ω hω
  exact lt_of_le_of_ne ((isStochasticMatrix_loadMatrix Q n κ).nonneg _ _) (fun h0 ↦ by
    have h1 := hω (ω t); simp [ind, zeroFn, h0.symm] at h1)

/-- Path-space conditional drift equation under `loadChainLaw`. -/
theorem load_coord_condExp_eq {Q n κ : ℕ} (hn : 0 < n)
    (ν : Measure (LoadSpace Q n κ)) [IsFiniteMeasure ν] (t : ℕ) (v : Fin Q) :
    (loadChainLaw Q n κ ν)[fun ω ↦ ((ω (t + 1)).1 v : ℝ) - ((ω t).1 v : ℝ) | Filtration.piLE t]
      =ᵐ[loadChainLaw Q n κ ν]
        fun ω ↦ (κ : ℝ) / (1 + ((κ * Q - n : ℕ) : ℝ)) -
          ((κ * Q : ℕ) : ℝ) / (1 + ((κ * Q - n : ℕ) : ℝ)) * (((ω t).1 v : ℝ) / (n : ℝ)) := by
  rw [loadChainLaw_def]
  filter_upwards [condExp_diff_eval_markovChainLaw (isStochasticMatrix_loadMatrix Q n κ)
    (loadKernel_apply_singleton Q n κ) ν t (fun ξ ↦ (ξ.1 v : ℝ))] with ω hω
  rw [hω, load_one_step_mean hn (ω t) v]

/-! ### 2. Exact Coordinate Mean, Stationary Mean, and Variance Bounds (`Eq:load_var`) -/

/-- Exact closed-form recursion for the expected load at site `v` at time `t` started from `ξ₀`. -/
theorem load_coord_mean_eq {Q n κ : ℕ} (hn : 0 < n) (ξ₀ : LoadSpace Q n κ) (t : ℕ) (v : Fin Q) :
    (∫ ω, ((ω t).1 v : ℝ) ∂(loadChainLaw Q n κ (Measure.dirac ξ₀))) - (n : ℝ) / (Q : ℝ) =
      (1 - ((κ * Q : ℕ) : ℝ) / ((1 + ((κ * Q - n : ℕ) : ℝ)) * (n : ℝ))) ^ t *
        ((ξ₀.1 v : ℝ) - (n : ℝ) / (Q : ℝ)) := by
  let D : ℝ := 1 + ((κ * Q - n : ℕ) : ℝ)
  let r : ℝ := ((κ * Q : ℕ) : ℝ) / (D * (n : ℝ))
  have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos v).ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hD0 : D ≠ 0 := by dsimp only [D]; positivity
  have hκ_eq : (κ : ℝ) / D = r * ((n : ℝ) / (Q : ℝ)) := by
    dsimp only [r]; push_cast; field_simp [hQ0, hn0, hD0]
  induction t with
  | zero => rw [pow_zero, one_mul, integral_eval_zero_dirac ξ₀ (fun ξ ↦ (ξ.1 v : ℝ))]
  | succ t ih =>
    have hint0 := integrable_eval_loadChainLaw (Measure.dirac ξ₀) t (fun ξ ↦ (ξ.1 v : ℝ))
    have hstep_int : ∫ ω, (((ω (t + 1)).1 v : ℝ) - ((ω t).1 v : ℝ))
          ∂(loadChainLaw Q n κ (Measure.dirac ξ₀)) =
        ∫ ω, ((κ : ℝ) / D - r * ((ω t).1 v : ℝ)) ∂(loadChainLaw Q n κ (Measure.dirac ξ₀)) := by
      rw [← integral_condExp (Filtration.piLE.le t)]
      exact integral_congr_ae ((load_coord_condExp_eq hn (Measure.dirac ξ₀) t v).mono fun ω hω ↦ by
        rw [hω]; dsimp only [D, r]; field_simp [hD0, hn0])
    rw [integral_sub
      (integrable_eval_loadChainLaw (Measure.dirac ξ₀) (t + 1) (fun ξ ↦ (ξ.1 v : ℝ))) hint0,
      integral_sub (integrable_const _) (hint0.const_mul r), integral_const, probReal_univ,
      one_smul, integral_const_mul, hκ_eq] at hstep_int
    rw [show (∫ ω, ((ω (t + 1)).1 v : ℝ) ∂(loadChainLaw Q n κ (Measure.dirac ξ₀))) -
          (n : ℝ) / (Q : ℝ) = (1 - r) * ((∫ ω, ((ω t).1 v : ℝ)
            ∂(loadChainLaw Q n κ (Measure.dirac ξ₀))) - (n : ℝ) / (Q : ℝ)) by linarith,
      ih, pow_succ']; ring

/-- Under the stationary distribution `loadStationaryDist`, the expected load at every site `v`
equals $n / Q$. -/
theorem load_stationary_coord_mean_eq {Q n κ : ℕ} (h : n ≤ κ * Q) (v : Fin Q) :
    ∑ ξ : LoadSpace Q n κ, loadStationaryDist ξ * (ξ.1 v : ℝ) = (n : ℝ) / (Q : ℝ) := by
  have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos v).ne'
  have hsymm : ∀ u : Fin Q,
      ∑ ξ : LoadSpace Q n κ, loadStationaryDist ξ * (ξ.1 u : ℝ) =
        ∑ ξ : LoadSpace Q n κ, loadStationaryDist ξ * (ξ.1 v : ℝ) := fun u ↦ by
    let sw : Fin Q ≃ Fin Q := Equiv.swap u v
    let perm : LoadSpace Q n κ → LoadSpace Q n κ := fun ξ ↦
      ⟨fun w ↦ ξ.1 (sw w),
        ⟨fun w ↦ ξ.2.1 (sw w), (Fintype.sum_equiv sw _ _ fun _ ↦ rfl).trans ξ.2.2⟩⟩
    let e : LoadSpace Q n κ ≃ LoadSpace Q n κ :=
      ⟨perm, perm, fun _ ↦ LoadSpace.ext (funext fun _ ↦ by simp [perm, sw]),
        fun _ ↦ LoadSpace.ext (funext fun _ ↦ by simp [perm, sw])⟩
    refine (Fintype.sum_equiv e _ _ fun ξ ↦ ?_).symm
    have hpi : loadStationaryDist (e ξ) = loadStationaryDist ξ := by
      rw [loadStationaryDist_apply, loadStationaryDist_apply]
      congr 1; exact Fintype.prod_equiv sw _ _ fun _ ↦ rfl
    rw [hpi]; change loadStationaryDist ξ * (ξ.1 v : ℝ) = loadStationaryDist ξ * (ξ.1 (sw u) : ℝ)
    simp [sw]
  refine eq_div_of_mul_eq hQ0 (by rw [mul_comm]; calc
      (Q : ℝ) * ∑ ξ : LoadSpace Q n κ, loadStationaryDist ξ * (ξ.1 v : ℝ)
        = ∑ u : Fin Q, ∑ ξ : LoadSpace Q n κ, loadStationaryDist ξ * (ξ.1 u : ℝ) := by
          rw [Finset.sum_congr rfl fun u _ ↦ hsymm u, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ ξ : LoadSpace Q n κ, ∑ u : Fin Q, loadStationaryDist ξ * (ξ.1 u : ℝ) := Finset.sum_comm
      _ = ∑ ξ : LoadSpace Q n κ, loadStationaryDist ξ * (n : ℝ) := Finset.sum_congr rfl fun ξ _ ↦ by
          rw [← Finset.mul_sum]; congr 1; exact_mod_cast ξ.2.2
      _ = (n : ℝ) := by rw [← Finset.sum_mul, (isProbDist_loadStationaryDist h).2, one_mul])

/-- One-step variance inequality for the normalized coordinate $\xi_v(t) / N$ under any initial
probability measure $\nu$. -/
private lemma load_coord_var_step_le {Q n κ : ℕ} (hn : 0 < n) (hQ : 0 < Q) (hκ : 0 < κ)
    (ν : Measure (LoadSpace Q n κ)) [IsProbabilityMeasure ν] (t : ℕ) (v : Fin Q) :
    let μ := loadChainLaw Q n κ ν
    let N : ℝ := ((κ * Q : ℕ) : ℝ)
    let r : ℝ := N / ((1 + ((κ * Q - n : ℕ) : ℝ)) * (n : ℝ))
    let f : LoadSpace Q n κ → ℝ := fun ξ ↦ (ξ.1 v : ℝ) / N
    let m0 : ℝ := ∫ ω, f (ω t) ∂μ
    let m1 : ℝ := ∫ ω, f (ω (t + 1)) ∂μ
    ∫ ω, (f (ω (t + 1)) - m1) ^ 2 ∂μ ≤
      (1 - r) ^ 2 * (∫ ω, (f (ω t) - m0) ^ 2 ∂μ) + 4 / N ^ 2 := by
  intro μ N r f m0 m1
  have hNpos : 0 < N := by dsimp only [N]; positivity
  have hst := isStochasticMatrix_loadMatrix Q n κ
  let D : ℝ := 1 + ((κ * Q - n : ℕ) : ℝ)
  have hDpos : 0 < D := by dsimp only [D]; positivity
  let muStep : LoadSpace Q n κ → ℝ := fun ξ ↦ ∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * f ξ'
  have hmu_diff : ∀ ξ : LoadSpace Q n κ, muStep ξ - f ξ =
      (∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * ((ξ'.1 v : ℝ) - (ξ.1 v : ℝ))) / N :=
    fun ξ ↦ by
      dsimp only [muStep, f]
      rw [← mul_one ((ξ.1 v : ℝ) / N), ← hst.row_sum ξ, mul_comm ((ξ.1 v : ℝ) / N),
        Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmu_eq : ∀ ξ : LoadSpace Q n κ, muStep ξ = (1 - r) * f ξ + (κ : ℝ) / (D * N) := fun ξ ↦ by
    have h1 := hmu_diff ξ; rw [load_one_step_mean hn ξ v] at h1
    have halg : ((κ : ℝ) / D - N / D * ((ξ.1 v : ℝ) / (n : ℝ))) / N =
        (κ : ℝ) / (D * N) - r * f ξ := by
      dsimp only [r, f]; field_simp [hNpos.ne', hDpos.ne', Nat.cast_ne_zero.mpr hn.ne']; ring
    linarith
  have hm1_eq : m1 = (1 - r) * m0 + (κ : ℝ) / (D * N) := by
    have hint0 := integrable_eval_loadChainLaw ν t f
    calc m1 = ∫ ω, μ[fun ω' ↦ f (ω' (t + 1)) | Filtration.piLE t] ω ∂μ :=
          (integral_condExp (Filtration.piLE.le t)).symm
      _ = ∫ ω, muStep (ω t) ∂μ := integral_congr_ae (condExp_eval_succ_loadChainLaw ν t f)
      _ = ∫ ω, ((1 - r) * f (ω t) + (κ : ℝ) / (D * N)) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ hmu_eq (ω t))
      _ = (1 - r) * m0 + (κ : ℝ) / (D * N) := by
          rw [integral_add (hint0.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
  have hpt : ∀ ξ : LoadSpace Q n κ,
      ∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * (f ξ' - m1) ^ 2 ≤
        (1 - r) ^ 2 * (f ξ - m0) ^ 2 + 4 / N ^ 2 := fun ξ ↦ by
    have hcross : ∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * (f ξ' - muStep ξ) = 0 := by
      rw [show ∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * (f ξ' - muStep ξ) =
          muStep ξ - (∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ') * muStep ξ by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring, hst.row_sum ξ, one_mul, sub_self]
    have hexpand : ∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * (f ξ' - m1) ^ 2 =
        (muStep ξ - m1) ^ 2 +
          ∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * (f ξ' - muStep ξ) ^ 2 := by
      have hterm : ∀ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * (f ξ' - m1) ^ 2 =
          loadMatrix Q n κ ξ ξ' * (muStep ξ - m1) ^ 2 +
            2 * (muStep ξ - m1) * (loadMatrix Q n κ ξ ξ' * (f ξ' - muStep ξ)) +
            loadMatrix Q n κ ξ ξ' * (f ξ' - muStep ξ) ^ 2 := fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hst.row_sum ξ, one_mul, hcross, mul_zero, add_zero]
    have hvar_le : ∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * (f ξ' - muStep ξ) ^ 2 ≤
        4 / N ^ 2 := by
      calc _ ≤ ∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * (4 / N ^ 2) :=
            Finset.sum_le_sum fun ξ' _ ↦ by
              rcases eq_or_lt_of_le (hst.nonneg ξ ξ') with h0 | hpos
              · rw [← h0, zero_mul, zero_mul]
              · refine mul_le_mul_of_nonneg_left ?_ hpos.le
                have hdiff : f ξ' - muStep ξ = (((ξ'.1 v : ℝ) - (ξ.1 v : ℝ)) -
                    ∑ η : LoadSpace Q n κ,
                      loadMatrix Q n κ ξ η * ((η.1 v : ℝ) - (ξ.1 v : ℝ))) / N := by
                  rw [sub_div]; linarith [hmu_diff ξ, show f ξ' - f ξ =
                    ((ξ'.1 v : ℝ) - (ξ.1 v : ℝ)) / N by dsimp only [f]; ring]
                have habs : |f ξ' - muStep ξ| ≤ 2 / N := by
                  rw [hdiff, abs_div, abs_of_pos hNpos]
                  refine div_le_div_of_nonneg_right ?_ hNpos.le
                  linarith [abs_sub ((ξ'.1 v : ℝ) - (ξ.1 v : ℝ))
                    (∑ η : LoadSpace Q n κ, loadMatrix Q n κ ξ η * ((η.1 v : ℝ) - (ξ.1 v : ℝ))),
                    load_coord_step_abs_le_one hpos v, abs_load_one_step_mean_le_one ξ v]
                have hsq : |f ξ' - muStep ξ| ^ 2 ≤ (2 / N) ^ 2 :=
                  sq_le_sq' (by linarith [abs_nonneg (f ξ' - muStep ξ), div_pos two_pos hNpos]) habs
                rw [← sq_abs]; linarith [show (2 / N) ^ 2 = 4 / N ^ 2 by ring]
        _ = 4 / N ^ 2 := by rw [← Finset.sum_mul, hst.row_sum ξ, one_mul]
    rw [hexpand, show muStep ξ - m1 = (1 - r) * (f ξ - m0) by rw [hmu_eq ξ, hm1_eq]; ring,
      mul_pow]; linarith
  have hint_sq0 := integrable_eval_loadChainLaw ν t (fun ξ ↦ (f ξ - m0) ^ 2)
  calc ∫ ω, (f (ω (t + 1)) - m1) ^ 2 ∂μ
      = ∫ ω, (∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ (ω t) ξ' * (f ξ' - m1) ^ 2) ∂μ := by
        rw [← integral_condExp (Filtration.piLE.le t)]
        exact integral_congr_ae (condExp_eval_succ_loadChainLaw ν t (fun ξ ↦ (f ξ - m1) ^ 2))
    _ ≤ ∫ ω, ((1 - r) ^ 2 * (f (ω t) - m0) ^ 2 + 4 / N ^ 2) ∂μ :=
        integral_mono_ae (integrable_eval_loadChainLaw ν t
          (fun ξ ↦ ∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * (f ξ' - m1) ^ 2))
          ((hint_sq0.const_mul _).add (integrable_const _)) (Eventually.of_forall fun ω ↦ hpt (ω t))
    _ = (1 - r) ^ 2 * (∫ ω, (f (ω t) - m0) ^ 2 ∂μ) + 4 / N ^ 2 := by
        rw [integral_add (hint_sq0.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]

/-- Elementary threshold parameters for $N = \kappa Q \ge \lceil 8 \gamma^2 \rceil + 2$. -/
private lemma floor_param_bounds {Q κ : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hN : ⌈8 * (loadGamma ρ) ^ 2⌉₊ + 2 ≤ κ * Q) :
    let N : ℕ := κ * Q
    let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
    let γ : ℝ := loadGamma ρ
    let D : ℝ := 1 + ((N - n : ℕ) : ℝ)
    0 < n ∧ n < N ∧ 8 * γ ^ 2 ≤ (N : ℝ) ∧ 4 ≤ γ ∧
    (ρ / 2) * (N : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ ρ * (N : ℝ) ∧
    (1 - ρ) * (N : ℝ) < D ∧
    γ / (2 * (N : ℝ)) ≤ 1 - (1 - (N : ℝ) / (D * (n : ℝ))) ^ 2 := by
  intro N n γ D
  have hγ_def : γ = 1 / ((1 - ρ) * ρ) := loadGamma_def ρ
  have hγ_pos : 0 < γ := loadGamma_pos hρ0 hρ1
  have hγ_ge4 : 4 ≤ γ := by
    rw [hγ_def, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (ρ - 1 / 2)]
  have hN_ge : 8 * γ ^ 2 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 2) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have h2ρ : 2 / ρ ≤ (N : ℝ) := by
    have : 1 / ρ ≤ γ := by rw [hγ_def, div_le_div_iff₀ hρ0 (by positivity)]; nlinarith
    rw [show 2 / ρ = 2 * (1 / ρ) by ring]; nlinarith
  have h2m : 2 / (1 - ρ) ≤ (N : ℝ) := by
    have : 1 / (1 - ρ) ≤ γ := by
      rw [hγ_def, div_le_div_iff₀ (sub_pos.mpr hρ1) (by positivity)]; nlinarith
    rw [show 2 / (1 - ρ) = 2 * (1 / (1 - ρ)) by ring]; nlinarith
  have hn_le : (n : ℝ) ≤ ρ * (N : ℝ) := Nat.floor_le (by positivity)
  have hn_gt : ρ * (N : ℝ) - 1 < (n : ℝ) := by linarith [Nat.lt_floor_add_one (ρ * (N : ℝ))]
  have hn_ge_half : (ρ / 2) * (N : ℝ) ≤ (n : ℝ) := by linarith [(div_le_iff₀ hρ0).mp h2ρ]
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_ge_half
  have hn_pos : 0 < n := by exact_mod_cast hn_pos_real
  have hn_lt : n < N := by exact_mod_cast (lt_of_le_of_lt hn_le (by nlinarith) : (n : ℝ) < (N : ℝ))
  have hD_eq : D = 1 + (N : ℝ) - (n : ℝ) := by dsimp only [D]; rw [Nat.cast_sub hn_lt.le]; ring
  have hD_gt : (1 - ρ) * (N : ℝ) < D := by rw [hD_eq]; linarith
  have hD_le : D ≤ 2 * (1 - ρ) * (N : ℝ) := by
    have := (div_le_iff₀ (sub_pos.mpr hρ1)).mp h2m; rw [hD_eq]; linarith
  have hD_pos : 0 < D := lt_trans (by positivity) hD_gt
  have hr_ge : γ / (2 * (N : ℝ)) ≤ (N : ℝ) / (D * (n : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (mul_pos hD_pos hn_pos_real)]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul hD_le hn_le hn_pos_real.le (by positivity)) hγ_pos.le
    have hsimp : γ * ((2 * (1 - ρ) * (N : ℝ)) * (ρ * (N : ℝ))) = 2 * (N : ℝ) ^ 2 := by
      rw [hγ_def]; field_simp [hρ0.ne', (sub_pos.mpr hρ1).ne']
    nlinarith
  have hr_le : (N : ℝ) / (D * (n : ℝ)) ≤ 1 := by
    rw [div_le_one (mul_pos hD_pos hn_pos_real)]
    have hprod := mul_le_mul hD_gt.le hn_ge_half (by positivity) hD_pos.le
    have h3 : 2 / ((1 - ρ) * ρ) ≤ (N : ℝ) := by
      rw [show 2 / ((1 - ρ) * ρ) = 2 * γ by rw [hγ_def]; ring]; nlinarith
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < (1 - ρ) * ρ)).mp h3; nlinarith
  have h1mr2 : γ / (2 * (N : ℝ)) ≤ 1 - (1 - (N : ℝ) / (D * (n : ℝ))) ^ 2 := by
    let r := (N : ℝ) / (D * (n : ℝ))
    have : 1 - (1 - r) ^ 2 = r * (2 - r) := by ring
    nlinarith [lt_of_lt_of_le (by positivity : 0 < γ / (2 * (N : ℝ))) hr_ge]
  exact ⟨hn_pos, hn_lt, hN_ge, hγ_ge4, hn_ge_half, hn_le, hD_gt, h1mr2⟩

/-- Coordinatewise variance bound: for $N = \kappa Q \ge N_0$ and
$n = \lfloor \rho N \rfloor$, $\mathrm{Var}_{\xi_0}(\xi_v(t) / N) \le C / N$ uniformly in
$\xi_0, t, v$. -/
theorem load_coord_var_le {Q : ℕ} {ρ : ℝ} (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ κ : ℕ, N₀ ≤ κ * Q →
      let N : ℕ := κ * Q
      let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
      ∀ (ξ₀ : LoadSpace Q n κ) (t : ℕ) (v : Fin Q),
        let μ := loadChainLaw Q n κ (Measure.dirac ξ₀)
        ∫ ω, (((ω t).1 v : ℝ) / (N : ℝ) -
          ∫ ω', ((ω' t).1 v : ℝ) / (N : ℝ) ∂μ) ^ 2 ∂μ ≤ C / (N : ℝ) := by
  let γ := loadGamma ρ
  have hγ_pos : 0 < γ := loadGamma_pos hρ0 hρ1
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  refine ⟨8 / γ, by positivity, ⌈8 * γ ^ 2⌉₊ + 2, fun κ hN ↦ ?_⟩
  intro N n ξ₀ t v μ
  obtain ⟨hn_pos, _, hN_ge, _, _, _, _, hge_r⟩ := floor_param_bounds hρ0 hρ1 hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hκ_pos : 0 < κ := Nat.pos_of_mul_pos_right (by exact_mod_cast hNpos)
  let r : ℝ := (N : ℝ) / ((1 + ((N - n : ℕ) : ℝ)) * (n : ℝ))
  have hB_eq : (1 - r) ^ 2 * (8 / (γ * (N : ℝ))) + 4 / (N : ℝ) ^ 2 ≤ 8 / (γ * (N : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hge_r (show 0 ≤ 8 / (γ * (N : ℝ)) by positivity)
    rw [show (γ / (2 * (N : ℝ))) * (8 / (γ * (N : ℝ))) = 4 / (N : ℝ) ^ 2 by
      field_simp [hγ_pos.ne', hNpos.ne']; ring] at hmul; linarith
  rw [show (8 / γ) / (N : ℝ) = 8 / (γ * (N : ℝ)) by ring]
  induction t with
  | zero =>
    rw [integral_eval_zero_dirac ξ₀ (fun ξ ↦ (ξ.1 v : ℝ) / (N : ℝ)),
      integral_eval_zero_dirac ξ₀ (fun ξ ↦ ((ξ.1 v : ℝ) / (N : ℝ) - (ξ₀.1 v : ℝ) / (N : ℝ)) ^ 2),
      sub_self, sq, mul_zero]; positivity
  | succ t ih =>
    exact (load_coord_var_step_le hn_pos hQpos hκ_pos (Measure.dirac ξ₀) t v).trans
      (by linarith [mul_le_mul_of_nonneg_left ih (sq_nonneg (1 - r))])

/-- Stationary coordinatewise variance bound: under `loadStationaryDist`,
$\mathrm{Var}_{\pi_n}(\xi_v / N) \le C / N$ for $N = \kappa Q \ge N_0$. -/
theorem load_stationary_coord_var_le {Q : ℕ} {ρ : ℝ} (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ κ : ℕ, N₀ ≤ κ * Q →
      let N : ℕ := κ * Q
      let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
      ∀ (v : Fin Q),
        ∑ ξ : LoadSpace Q n κ, loadStationaryDist ξ *
          ((ξ.1 v : ℝ) / (N : ℝ) - (n : ℝ) / ((Q : ℝ) * (N : ℝ))) ^ 2 ≤ C / (N : ℝ) := by
  let γ := loadGamma ρ
  have hγ_pos : 0 < γ := loadGamma_pos hρ0 hρ1
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  refine ⟨8 / γ, by positivity, ⌈8 * γ ^ 2⌉₊ + 2, fun κ hN ↦ ?_⟩
  intro N n v
  obtain ⟨hn_pos, hn_lt, hN_ge, _, _, _, _, h1mr2⟩ := floor_param_bounds hρ0 hρ1 hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hκ_pos : 0 < κ := Nat.pos_of_mul_pos_right (by exact_mod_cast hNpos)
  let π := loadStationaryDist (Q := Q) (n := n) (κ := κ)
  let ν : Measure (LoadSpace Q n κ) := toFiniteMeasure π
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_toFiniteMeasure (isProbDist_loadStationaryDist hn_lt.le)
  have hpi_nn : ∀ ξ : LoadSpace Q n κ, 0 ≤ π ξ := fun ξ ↦ (loadStationaryDist_pos ξ).le
  have hint_t : ∀ (t : ℕ) (g : LoadSpace Q n κ → ℝ),
      ∫ ω, g (ω t) ∂(loadChainLaw Q n κ ν) = ∑ ξ : LoadSpace Q n κ, π ξ * g ξ := fun t g ↦ by
    rw [loadChainLaw_def, integral_eval_markovChainLaw (isStochasticMatrix_loadMatrix Q n κ)
      (loadKernel_apply_singleton Q n κ) hpi_nn t g,
      (isStationaryMeasure_loadMatrix_loadStationaryDist Q n κ).pow t]
  have hmean : ∀ t : ℕ, ∫ ω, ((ω t).1 v : ℝ) / (N : ℝ) ∂(loadChainLaw Q n κ ν) =
      (n : ℝ) / ((Q : ℝ) * (N : ℝ)) := fun t ↦ by
    rw [hint_t t (fun ξ ↦ (ξ.1 v : ℝ) / (N : ℝ)),
      show (∑ ξ : LoadSpace Q n κ, π ξ * ((ξ.1 v : ℝ) / (N : ℝ))) =
        (∑ ξ : LoadSpace Q n κ, π ξ * (ξ.1 v : ℝ)) / (N : ℝ) by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      load_stationary_coord_mean_eq hn_lt.le v, div_div]
  have hstep := load_coord_var_step_le hn_pos hQpos hκ_pos ν 0 v
  dsimp only at hstep
  rw [hmean 0, hmean 1,
    hint_t 0 (fun ξ ↦ ((ξ.1 v : ℝ) / (N : ℝ) - (n : ℝ) / ((Q : ℝ) * (N : ℝ))) ^ 2),
    hint_t 1 (fun ξ ↦ ((ξ.1 v : ℝ) / (N : ℝ) - (n : ℝ) / ((Q : ℝ) * (N : ℝ))) ^ 2)] at hstep
  let V := ∑ ξ, π ξ * ((ξ.1 v : ℝ) / (N : ℝ) - (n : ℝ) / ((Q : ℝ) * (N : ℝ))) ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun ξ _ ↦ mul_nonneg (hpi_nn ξ) (sq_nonneg _)
  have hmul : (γ / (2 * (N : ℝ))) * V ≤ 4 / (N : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right h1mr2 hV_nn).trans
      (by rw [sub_mul, one_mul]; exact sub_le_iff_le_add'.mpr hstep)
  have h1 := (le_div_iff₀' (by positivity : 0 < γ / (2 * (N : ℝ)))).mpr hmul
  rwa [show (4 / (N : ℝ) ^ 2) / (γ / (2 * (N : ℝ))) = (8 / γ) / (N : ℝ) by
    field_simp [hγ_pos.ne', hNpos.ne']; ring] at h1

/-! ### 3. Linearized Drift, Contracting-Drift Bounds (`Eq:load`), and Expectations -/

/-- Bounds on the linearized coordinate residual $\hat{m}_v(\xi, \xi')$ for
$N = \kappa Q \ge \lceil 8 \gamma^2 \rceil + 2$. -/
private lemma load_mhat_bounds {Q κ : ℕ} {ρ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hN : ⌈8 * (loadGamma ρ) ^ 2⌉₊ + 2 ≤ κ * Q) :
    let N : ℕ := κ * Q
    let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
    let γ : ℝ := loadGamma ρ
    let mhat : LoadSpace Q n κ → LoadSpace Q n κ → Fin Q → ℝ := fun ξ ξ' v ↦
      ((ξ'.1 v : ℝ) - (ξ.1 v : ℝ)) - (1 / ((1 - ρ) * (Q : ℝ)) - (γ / (N : ℝ)) * (ξ.1 v : ℝ))
    (∀ (ξ : LoadSpace Q n κ) (v : Fin Q),
      |∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * mhat ξ ξ' v| ≤ 8 * γ ^ 2 / (N : ℝ)) ∧
    (∀ (ξ ξ' : LoadSpace Q n κ) (v : Fin Q), 0 < loadMatrix Q n κ ξ ξ' → |mhat ξ ξ' v| ≤ 3) := by
  intro N n γ mhat
  obtain ⟨hn_pos, hn_lt, hN_ge, hγ_ge4, hn_ge_half, hn_le, hD_gt, _⟩ :=
    floor_param_bounds hρ0 hρ1 hN
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hQr : (0 : ℝ) < (Q : ℝ) := by positivity
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hγ_def : γ = 1 / ((1 - ρ) * ρ) := loadGamma_def ρ
  have hγ_pos : 0 < γ := loadGamma_pos hρ0 hρ1
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by nlinarith only [hN_ge, hγ_ge4]
  let D : ℝ := 1 + ((N - n : ℕ) : ℝ)
  have hD_pos : 0 < D := lt_trans (by positivity) hD_gt
  have hD_eq : D = 1 + (N : ℝ) - (n : ℝ) := by dsimp only [D]; rw [Nat.cast_sub hn_lt.le]; ring
  have hn_gt : ρ * (N : ℝ) - 1 < (n : ℝ) := by linarith [Nat.lt_floor_add_one (ρ * (N : ℝ))]
  have hst := isStochasticMatrix_loadMatrix Q n κ
  have hsum_mhat_raw : ∀ (ξ : LoadSpace Q n κ) (v : Fin Q),
      ∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * mhat ξ ξ' v =
        (∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * ((ξ'.1 v : ℝ) - (ξ.1 v : ℝ))) -
          (1 / ((1 - ρ) * (Q : ℝ)) - (γ / (N : ℝ)) * (ξ.1 v : ℝ)) := fun ξ v ↦ by
    rw [show ∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * mhat ξ ξ' v =
        (∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * ((ξ'.1 v : ℝ) - (ξ.1 v : ℝ))) -
          (∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ') *
            (1 / ((1 - ρ) * (Q : ℝ)) - (γ / (N : ℝ)) * (ξ.1 v : ℝ)) by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [mhat]; ring, hst.row_sum ξ, one_mul]
  have hsum_mhat : ∀ (ξ : LoadSpace Q n κ) (v : Fin Q),
      ∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * mhat ξ ξ' v =
        ((κ : ℝ) / D - 1 / ((1 - ρ) * (Q : ℝ))) -
          ((N : ℝ) / (D * (n : ℝ)) - γ / (N : ℝ)) * (ξ.1 v : ℝ) := fun ξ v ↦ by
    rw [hsum_mhat_raw ξ v, load_one_step_mean hn_pos ξ v]
    change (κ : ℝ) / D - (N : ℝ) / D * ((ξ.1 v : ℝ) / (n : ℝ)) -
        (1 / ((1 - ρ) * (Q : ℝ)) - γ / (N : ℝ) * (ξ.1 v : ℝ)) = _
    field_simp [hD_pos.ne', hn_pos_r.ne', hNpos.ne', h1mρ.ne', hQr.ne']; ring
  have hterm1 : |(κ : ℝ) / D - 1 / ((1 - ρ) * (Q : ℝ))| ≤ 2 * γ ^ 2 / (N : ℝ) := by
    have hκ_eq : (κ : ℝ) = (N : ℝ) / (Q : ℝ) := by
      rw [show (N : ℝ) = (κ : ℝ) * (Q : ℝ) by dsimp only [N]; push_cast; ring,
        mul_div_cancel_right₀ _ hQr.ne']
    rw [show (κ : ℝ) / D - 1 / ((1 - ρ) * (Q : ℝ)) =
        ((1 - ρ) * (N : ℝ) - D) / ((Q : ℝ) * D * (1 - ρ)) by
      rw [hκ_eq]; field_simp [hQr.ne', hD_pos.ne', h1mρ.ne'],
      abs_div, abs_of_pos (show 0 < (Q : ℝ) * D * (1 - ρ) by positivity)]
    have hnum : |(1 - ρ) * (N : ℝ) - D| ≤ 2 := by rw [abs_le, hD_eq]; constructor <;> linarith
    have hden_ge : (1 - ρ) ^ 2 * (N : ℝ) ≤ (Q : ℝ) * D * (1 - ρ) := by
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQpos
      have h1 : (1 - ρ) * (N : ℝ) ≤ (Q : ℝ) * D := by nlinarith only [hD_gt, hQ1, hD_pos]
      nlinarith only [h1, h1mρ]
    have hinv_le : 1 / (1 - ρ) ^ 2 ≤ γ ^ 2 := by
      have h1 : 1 / (1 - ρ) ≤ γ := by
        rw [hγ_def, div_le_div_iff₀ h1mρ (by positivity)]; nlinarith only [hρ0, hρ1, h1mρ]
      simpa [one_div, inv_pow] using sq_le_sq' (by linarith [div_pos one_pos h1mρ]) h1
    calc _ ≤ 2 / ((1 - ρ) ^ 2 * (N : ℝ)) := div_le_div₀ (by norm_num) hnum (by positivity) hden_ge
      _ = (2 * (1 / (1 - ρ) ^ 2)) / (N : ℝ) := by field_simp [h1mρ.ne', hNpos.ne']
      _ ≤ 2 * γ ^ 2 / (N : ℝ) := div_le_div_of_nonneg_right (by linarith) hNpos.le
  have hcoef : |(N : ℝ) / (D * (n : ℝ)) - γ / (N : ℝ)| ≤ 6 * γ ^ 2 / (N : ℝ) ^ 2 := by
    have hnum : |(1 - ρ) * ρ * (N : ℝ) ^ 2 - D * (n : ℝ)| ≤ 3 * (N : ℝ) := by
      let b : ℝ := ρ * (N : ℝ) - (n : ℝ)
      have hb0 : 0 ≤ b := by dsimp only [b]; linarith
      have hb1 : b ≤ 1 := by dsimp only [b]; linarith
      have hbb_le : (1 + b) * b ≤ 2 := by nlinarith only [hb0, hb1]
      have hmid_hi : ((1 + b) * ρ - b * (1 - ρ)) * (N : ℝ) ≤ 2 * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hb0, hb1, hρ0, hρ1]) hNpos.le
      have hmid_lo : -(N : ℝ) ≤ ((1 + b) * ρ - b * (1 - ρ)) * (N : ℝ) := by
        linarith [mul_le_mul_of_nonneg_right
          (by nlinarith only [hb0, hb1, hρ0, hρ1] : -1 ≤ (1 + b) * ρ - b * (1 - ρ)) hNpos.le]
      have hid : D * (n : ℝ) - (1 - ρ) * ρ * (N : ℝ) ^ 2 =
          ((1 + b) * ρ - b * (1 - ρ)) * (N : ℝ) - (1 + b) * b := by
        dsimp only [b]; rw [hD_eq]; ring
      rw [abs_le]; constructor <;> linarith [mul_nonneg (by linarith : 0 ≤ 1 + b) hb0]
    have hden_ge : (N : ℝ) ^ 3 / (2 * γ ^ 2) ≤ D * (n : ℝ) * ((1 - ρ) * ρ) * (N : ℝ) := by
      rw [show (N : ℝ) ^ 3 / (2 * γ ^ 2) =
          ((1 - ρ) * (N : ℝ)) * ((ρ / 2) * (N : ℝ)) * ((1 - ρ) * ρ) * (N : ℝ) by
        rw [hγ_def]; field_simp [hρ0.ne', h1mρ.ne']]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hD_gt.le hn_ge_half (by positivity) hD_pos.le) (by positivity)) hNpos.le
    rw [show (N : ℝ) / (D * (n : ℝ)) - γ / (N : ℝ) = ((1 - ρ) * ρ * (N : ℝ) ^ 2 - D * (n : ℝ)) /
        (D * (n : ℝ) * ((1 - ρ) * ρ) * (N : ℝ)) by
      rw [hγ_def]; field_simp [hD_pos.ne', hn_pos_r.ne', hNpos.ne', hρ0.ne', h1mρ.ne'],
      abs_div, abs_of_pos (show 0 < D * (n : ℝ) * ((1 - ρ) * ρ) * (N : ℝ) by positivity)]
    calc _ ≤ (3 * (N : ℝ)) / ((N : ℝ) ^ 3 / (2 * γ ^ 2)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden_ge
      _ = 6 * γ ^ 2 / (N : ℝ) ^ 2 := by field_simp [hNpos.ne', hγ_pos.ne']; ring
  have herr_le : ∀ (ξ : LoadSpace Q n κ) (v : Fin Q),
      |∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * mhat ξ ξ' v| ≤ 8 * γ ^ 2 / (N : ℝ) :=
    fun ξ v ↦ by
      rw [hsum_mhat ξ v]
      have hξ_le : (ξ.1 v : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (ξ.2.1 v).trans (by simpa using Nat.mul_le_mul_left κ hQpos)
      have hterm2 : |((N : ℝ) / (D * (n : ℝ)) - γ / (N : ℝ)) * (ξ.1 v : ℝ)| ≤
          6 * γ ^ 2 / (N : ℝ) := by
        rw [abs_mul, abs_of_nonneg (a := (ξ.1 v : ℝ)) (Nat.cast_nonneg _)]
        calc _ ≤ (6 * γ ^ 2 / (N : ℝ) ^ 2) * (N : ℝ) :=
              mul_le_mul hcoef hξ_le (Nat.cast_nonneg _) (by positivity)
          _ = 6 * γ ^ 2 / (N : ℝ) := by field_simp [hNpos.ne']
      exact (abs_sub _ _).trans (by
        linarith [hterm1, hterm2,
          show 2 * γ ^ 2 / (N : ℝ) + 6 * γ ^ 2 / (N : ℝ) = 8 * γ ^ 2 / (N : ℝ) by ring])
  refine ⟨herr_le, fun ξ ξ' v hpos ↦ ?_⟩
  have h8_le1 : 8 * γ ^ 2 / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hN_ge
  rw [show mhat ξ ξ' v = ((ξ'.1 v : ℝ) - (ξ.1 v : ℝ)) -
      (∑ η : LoadSpace Q n κ, loadMatrix Q n κ ξ η * ((η.1 v : ℝ) - (ξ.1 v : ℝ))) +
      (∑ η : LoadSpace Q n κ, loadMatrix Q n κ ξ η * mhat ξ η v) by
    rw [hsum_mhat_raw ξ v]; dsimp only [mhat]; ring]
  linarith [abs_add_le (((ξ'.1 v : ℝ) - (ξ.1 v : ℝ)) -
      ∑ η : LoadSpace Q n κ, loadMatrix Q n κ ξ η * ((η.1 v : ℝ) - (ξ.1 v : ℝ)))
    (∑ η : LoadSpace Q n κ, loadMatrix Q n κ ξ η * mhat ξ η v),
    abs_sub ((ξ'.1 v : ℝ) - (ξ.1 v : ℝ))
      (∑ η : LoadSpace Q n κ, loadMatrix Q n κ ξ η * ((η.1 v : ℝ) - (ξ.1 v : ℝ))),
    load_coord_step_abs_le_one hpos v, abs_load_one_step_mean_le_one ξ v, herr_le ξ v]

/-- Deterministic one-step increment and expected-drift bounds for `‖loadDelta‖²`. -/
private lemma loadDelta_matrix_drift_bounds {Q κ : ℕ} {ρ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hN : ⌈8 * (loadGamma ρ) ^ 2⌉₊ + 2 ≤ κ * Q) :
    let N : ℕ := κ * Q
    let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
    let γ : ℝ := loadGamma ρ
    let C : ℝ := 17 * γ ^ 2 + 15
    (∀ ξ ξ' : LoadSpace Q n κ, 0 < loadMatrix Q n κ ξ ξ' →
      |‖loadDelta Q n κ ρ ξ'‖ ^ 2 - (1 - 2 * γ / (N : ℝ)) * ‖loadDelta Q n κ ρ ξ‖ ^ 2| ≤
        C * (Q : ℝ) / (N : ℝ)) ∧
    (∀ ξ : LoadSpace Q n κ,
      |(∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * ‖loadDelta Q n κ ρ ξ'‖ ^ 2) -
        (1 - 2 * γ / (N : ℝ)) * ‖loadDelta Q n κ ρ ξ‖ ^ 2| ≤ C * (Q : ℝ) / (N : ℝ) ^ 2) ∧
    (∀ ξ : LoadSpace Q n κ,
      |(∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * ‖loadDelta Q n κ ρ ξ'‖ ^ 2) -
        (1 - γ / (N : ℝ)) ^ 2 * ‖loadDelta Q n κ ρ ξ‖ ^ 2| ≤ C * (Q : ℝ) / (N : ℝ) ^ 2) := by
  intro N n γ C
  obtain ⟨_, _, hN_ge, hγ_ge4, _, _, _, _⟩ := floor_param_bounds hρ0 hρ1 hN
  obtain ⟨herr_le, hmhat_le3⟩ := load_mhat_bounds hQ hρ0 hρ1 hN
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hQr : (0 : ℝ) < (Q : ℝ) := by positivity
  have hγ_def : γ = 1 / ((1 - ρ) * ρ) := loadGamma_def ρ
  have hγ_pos : 0 < γ := loadGamma_pos hρ0 hρ1
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by nlinarith only [hN_ge, hγ_ge4]
  have hst := isStochasticMatrix_loadMatrix Q n κ
  have h1mγ_nn : 0 ≤ 1 - γ / (N : ℝ) := by
    linarith [(div_le_one hNpos).mpr (by nlinarith only [hN_ge, hγ_ge4] : γ ≤ (N : ℝ))]
  have h1mγ_le : 1 - γ / (N : ℝ) ≤ 1 := by linarith [div_pos hγ_pos hNpos]
  let mhat : LoadSpace Q n κ → LoadSpace Q n κ → Fin Q → ℝ := fun ξ ξ' v ↦
    ((ξ'.1 v : ℝ) - (ξ.1 v : ℝ)) - (1 / ((1 - ρ) * (Q : ℝ)) - (γ / (N : ℝ)) * (ξ.1 v : ℝ))
  have hprod : ∀ (ξ : LoadSpace Q n κ) (v : Fin Q),
      2 * (1 - γ / (N : ℝ)) * |loadDelta Q n κ ρ ξ v| ≤ 2 := fun ξ v ↦ by
    have hΔ1 : |loadDelta Q n κ ρ ξ v| ≤ 1 := by
      rw [loadDelta_apply, abs_le]
      have h2 : (ξ.1 v : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by
        exact_mod_cast (ξ.2.1 v).trans (by simpa using Nat.mul_le_mul_left κ hQpos))
      have h4 : ρ / (Q : ℝ) ≤ 1 := (div_le_one hQr).mpr (by
        linarith [show (1 : ℝ) ≤ (Q : ℝ) by exact_mod_cast hQpos])
      constructor <;> linarith [show 0 ≤ (ξ.1 v : ℝ) / (N : ℝ) by positivity,
        show 0 ≤ ρ / (Q : ℝ) by positivity]
    nlinarith only [h1mγ_nn, h1mγ_le, hΔ1, abs_nonneg (loadDelta Q n κ ρ ξ v)]
  have hmhat_sq : ∀ (ξ ξ' : LoadSpace Q n κ) (v : Fin Q),
      0 < loadMatrix Q n κ ξ ξ' → (mhat ξ ξ' v) ^ 2 ≤ 9 := fun ξ ξ' v hpos ↦ by
    rw [← sq_abs]; nlinarith only [hmhat_le3 ξ ξ' v hpos, abs_nonneg (mhat ξ ξ' v)]
  have hsq_diff : ∀ ξ ξ' : LoadSpace Q n κ,
      ‖loadDelta Q n κ ρ ξ'‖ ^ 2 - (1 - γ / (N : ℝ)) ^ 2 * ‖loadDelta Q n κ ρ ξ‖ ^ 2 =
        ∑ v : Fin Q, (2 * (1 - γ / (N : ℝ)) * loadDelta Q n κ ρ ξ v * (mhat ξ ξ' v / (N : ℝ)) +
          (mhat ξ ξ' v) ^ 2 / (N : ℝ) ^ 2) := fun ξ ξ' ↦ by
    rw [norm_loadDelta_sq_eq, norm_loadDelta_sq_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [loadDelta_apply, show (ξ'.1 v : ℝ) / (N : ℝ) - ρ / (Q : ℝ) =
        (1 - γ / (N : ℝ)) * ((ξ.1 v : ℝ) / (N : ℝ) - ρ / (Q : ℝ)) + mhat ξ ξ' v / (N : ℝ) by
      dsimp only [mhat]; rw [hγ_def]
      field_simp [hNpos.ne', hQr.ne', hρ0.ne', (sub_pos.mpr hρ1).ne']; ring]; ring
  have hsq_bound : ∀ ξ : LoadSpace Q n κ,
      |(∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * ‖loadDelta Q n κ ρ ξ'‖ ^ 2) -
        (1 - γ / (N : ℝ)) ^ 2 * ‖loadDelta Q n κ ρ ξ‖ ^ 2| ≤
          (16 * γ ^ 2 + 9) * (Q : ℝ) / (N : ℝ) ^ 2 := fun ξ ↦ by
    rw [show (∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * ‖loadDelta Q n κ ρ ξ'‖ ^ 2) -
        (1 - γ / (N : ℝ)) ^ 2 * ‖loadDelta Q n κ ρ ξ‖ ^ 2 =
        ∑ v : Fin Q, (2 * (1 - γ / (N : ℝ)) * loadDelta Q n κ ρ ξ v / (N : ℝ) *
          (∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * mhat ξ ξ' v) +
          (∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * (mhat ξ ξ' v) ^ 2) / (N : ℝ) ^ 2) by
      calc _ = (∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * ‖loadDelta Q n κ ρ ξ'‖ ^ 2) -
              (∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ') *
                ((1 - γ / (N : ℝ)) ^ 2 * ‖loadDelta Q n κ ρ ξ‖ ^ 2) := by
            rw [hst.row_sum ξ, one_mul]
        _ = ∑ ξ' : LoadSpace Q n κ, ∑ v : Fin Q, loadMatrix Q n κ ξ ξ' *
              (2 * (1 - γ / (N : ℝ)) * loadDelta Q n κ ρ ξ v * (mhat ξ ξ' v / (N : ℝ)) +
                (mhat ξ ξ' v) ^ 2 / (N : ℝ) ^ 2) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun ξ' _ ↦ by rw [← mul_sub, hsq_diff ξ ξ', Finset.mul_sum]
        _ = _ := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ v : Fin Q, _ ≤ ∑ _v : Fin Q, (16 * γ ^ 2 + 9) / (N : ℝ) ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ by
            have h1 : |2 * (1 - γ / (N : ℝ)) * loadDelta Q n κ ρ ξ v / (N : ℝ) *
                (∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * mhat ξ ξ' v)| ≤
                16 * γ ^ 2 / (N : ℝ) ^ 2 := by
              rw [abs_mul, abs_div, abs_of_pos hNpos, abs_mul, abs_mul, abs_of_pos two_pos,
                abs_of_nonneg h1mγ_nn]
              exact (mul_le_mul (div_le_div_of_nonneg_right (hprod ξ v) hNpos.le) (herr_le ξ v)
                (abs_nonneg _) (by positivity)).trans_eq (by ring)
            have h2 : |(∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * (mhat ξ ξ' v) ^ 2) /
                (N : ℝ) ^ 2| ≤ 9 / (N : ℝ) ^ 2 := by
              rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun ξ' _ ↦
                mul_nonneg (hst.nonneg ξ ξ') (sq_nonneg _)) (sq_nonneg _))]
              refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
              calc _ ≤ ∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * 9 :=
                    Finset.sum_le_sum fun ξ' _ ↦ by
                      rcases eq_or_lt_of_le (hst.nonneg ξ ξ') with h0 | hpos
                      · rw [← h0, zero_mul, zero_mul]
                      · exact mul_le_mul_of_nonneg_left (hmhat_sq ξ ξ' v hpos) hpos.le
                _ = 9 := by rw [← Finset.sum_mul, hst.row_sum ξ, one_mul]
            exact (abs_add_le _ _).trans (by
              linarith [h1, h2, show 16 * γ ^ 2 / (N : ℝ) ^ 2 + 9 / (N : ℝ) ^ 2 =
                (16 * γ ^ 2 + 9) / (N : ℝ) ^ 2 by ring])
      _ = (16 * γ ^ 2 + 9) * (Q : ℝ) / (N : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hquad_le : ∀ ξ : LoadSpace Q n κ,
      |(γ ^ 2 / (N : ℝ) ^ 2) * ‖loadDelta Q n κ ρ ξ‖ ^ 2| ≤ γ ^ 2 * (Q : ℝ) / (N : ℝ) ^ 2 :=
    fun ξ ↦ by
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (norm_loadDelta_sq_le hρ0.le hρ1.le ξ)
        (by positivity)).trans_eq (by ring)
  refine ⟨fun ξ ξ' hpos ↦ ?_, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · rw [show ‖loadDelta Q n κ ρ ξ'‖ ^ 2 - (1 - 2 * γ / (N : ℝ)) * ‖loadDelta Q n κ ρ ξ‖ ^ 2 =
        (γ ^ 2 / (N : ℝ) ^ 2) * ‖loadDelta Q n κ ρ ξ‖ ^ 2 +
          (‖loadDelta Q n κ ρ ξ'‖ ^ 2 - (1 - γ / (N : ℝ)) ^ 2 * ‖loadDelta Q n κ ρ ξ‖ ^ 2) by ring,
      hsq_diff ξ ξ']
    have h1 : |(γ ^ 2 / (N : ℝ) ^ 2) * ‖loadDelta Q n κ ρ ξ‖ ^ 2| ≤ γ ^ 2 * (Q : ℝ) / (N : ℝ) :=
      (hquad_le ξ).trans (by
        rw [show γ ^ 2 * (Q : ℝ) / (N : ℝ) ^ 2 = (γ ^ 2 * (Q : ℝ) / (N : ℝ)) / (N : ℝ) by ring]
        exact div_le_self (by positivity) hN_ge1)
    have h2 : |∑ v : Fin Q, (2 * (1 - γ / (N : ℝ)) * loadDelta Q n κ ρ ξ v *
        (mhat ξ ξ' v / (N : ℝ)) + (mhat ξ ξ' v) ^ 2 / (N : ℝ) ^ 2)| ≤ 15 * (Q : ℝ) / (N : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ v : Fin Q, _ ≤ ∑ _v : Fin Q, 15 / (N : ℝ) := Finset.sum_le_sum fun v _ ↦ by
            have ha : |2 * (1 - γ / (N : ℝ)) * loadDelta Q n κ ρ ξ v * (mhat ξ ξ' v / (N : ℝ))| ≤
                6 / (N : ℝ) := by
              rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos two_pos, abs_of_nonneg h1mγ_nn,
                abs_of_pos hNpos]
              exact (mul_le_mul (hprod ξ v) (div_le_div_of_nonneg_right (hmhat_le3 ξ ξ' v hpos)
                hNpos.le) (by positivity) (by norm_num)).trans_eq (by ring)
            have hb : |(mhat ξ ξ' v) ^ 2 / (N : ℝ) ^ 2| ≤ 9 / (N : ℝ) := by
              rw [abs_of_nonneg (by positivity)]
              exact (div_le_div_of_nonneg_right (hmhat_sq ξ ξ' v hpos) (sq_nonneg _)).trans
                (by rw [show 9 / (N : ℝ) ^ 2 = (9 / (N : ℝ)) / (N : ℝ) by ring]
                    exact div_le_self (by positivity) hN_ge1)
            exact (abs_add_le _ _).trans (by
              linarith [ha, hb, show 6 / (N : ℝ) + 9 / (N : ℝ) = 15 / (N : ℝ) by ring])
        _ = 15 * (Q : ℝ) / (N : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      (by dsimp only [C]; linarith [show 0 ≤ γ ^ 2 * (Q : ℝ) by positivity]) hNpos.le
  · rw [show (∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * ‖loadDelta Q n κ ρ ξ'‖ ^ 2) -
        (1 - 2 * γ / (N : ℝ)) * ‖loadDelta Q n κ ρ ξ‖ ^ 2 =
        (γ ^ 2 / (N : ℝ) ^ 2) * ‖loadDelta Q n κ ρ ξ‖ ^ 2 +
          ((∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ ξ ξ' * ‖loadDelta Q n κ ρ ξ'‖ ^ 2) -
            (1 - γ / (N : ℝ)) ^ 2 * ‖loadDelta Q n κ ρ ξ‖ ^ 2) by ring]
    refine (abs_add_le _ _).trans ((add_le_add (hquad_le ξ) (hsq_bound ξ)).trans ?_)
    rw [← add_div]; exact div_le_div_of_nonneg_right (by dsimp only [C]; linarith) (sq_nonneg _)
  · exact (hsq_bound ξ).trans (div_le_div_of_nonneg_right
      (by dsimp only [C]; linarith [show 0 ≤ γ ^ 2 * (Q : ℝ) by positivity]) (sq_nonneg _))

/-- Explicit path-space drift bounds for `‖loadDelta‖²` at threshold
$N = \kappa Q \ge \lceil 8 \gamma^2 \rceil + 2$. -/
private lemma loadDelta_step_condExp_explicit {Q κ : ℕ} {ρ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hN : ⌈8 * (loadGamma ρ) ^ 2⌉₊ + 2 ≤ κ * Q)
    (ν : Measure (LoadSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ)) [IsProbabilityMeasure ν] (t : ℕ) :
    let N : ℕ := κ * Q
    let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
    let γ : ℝ := loadGamma ρ
    let C : ℝ := 17 * γ ^ 2 + 15
    let μ := loadChainLaw Q n κ ν
    let Mtilde : (ℕ → LoadSpace Q n κ) → ℝ := fun ω ↦
      ‖loadDelta Q n κ ρ (ω (t + 1))‖ ^ 2 -
        (1 - 2 * γ / (N : ℝ)) * ‖loadDelta Q n κ ρ (ω t)‖ ^ 2
    (∀ᵐ ω ∂μ, |Mtilde ω| ≤ C * (Q : ℝ) / (N : ℝ)) ∧
    (∀ᵐ ω ∂μ, |μ[Mtilde | Filtration.piLE t] ω| ≤ C * (Q : ℝ) / (N : ℝ) ^ 2) ∧
    (∀ᵐ ω ∂μ, μ[fun ω ↦ ‖loadDelta Q n κ ρ (ω (t + 1))‖ ^ 2 | Filtration.piLE t] ω ≤
      (1 - 2 * γ / (N : ℝ)) * ‖loadDelta Q n κ ρ (ω t)‖ ^ 2 + C * (Q : ℝ) / (N : ℝ) ^ 2) ∧
    (∀ᵐ ω ∂μ, μ[fun ω ↦ ‖loadDelta Q n κ ρ (ω (t + 1))‖ ^ 2 | Filtration.piLE t] ω ≤
      (1 - γ / (N : ℝ)) ^ 2 * ‖loadDelta Q n κ ρ (ω t)‖ ^ 2 + C * (Q : ℝ) / (N : ℝ) ^ 2) := by
  intro N n γ C μ Mtilde
  obtain ⟨hstep_det, hce_2γ_det, hce_sq_det⟩ := loadDelta_matrix_drift_bounds hQ hρ0 hρ1 hN
  have hint1 := integrable_eval_loadChainLaw ν (t + 1) (fun ξ ↦ ‖loadDelta Q n κ ρ ξ‖ ^ 2)
  have hint0 := integrable_eval_loadChainLaw ν t
    (fun ξ ↦ (1 - 2 * γ / (N : ℝ)) * ‖loadDelta Q n κ ρ ξ‖ ^ 2)
  have hsm0 : StronglyMeasurable[Filtration.piLE t] (fun ω : ℕ → LoadSpace Q n κ ↦
      (1 - 2 * γ / (N : ℝ)) * ‖loadDelta Q n κ ρ (ω t)‖ ^ 2) :=
    (Measurable.of_discrete (f := fun ξ : LoadSpace Q n κ ↦
      (1 - 2 * γ / (N : ℝ)) * ‖loadDelta Q n κ ρ ξ‖ ^ 2)).stronglyMeasurable.comp_measurable
      (Filtration.adapted_piLE t)
  have hce_succ := condExp_eval_succ_loadChainLaw ν t (fun ξ ↦ ‖loadDelta Q n κ ρ ξ‖ ^ 2)
  have hce_Mtilde : μ[Mtilde | Filtration.piLE t] =ᵐ[μ] fun ω ↦
      (∑ ξ' : LoadSpace Q n κ, loadMatrix Q n κ (ω t) ξ' * ‖loadDelta Q n κ ρ ξ'‖ ^ 2) -
        (1 - 2 * γ / (N : ℝ)) * ‖loadDelta Q n κ ρ (ω t)‖ ^ 2 := by
    have hself := condExp_of_stronglyMeasurable (μ := μ) (Filtration.piLE.le t) hsm0 hint0
    filter_upwards [condExp_sub hint1 hint0 (Filtration.piLE t), hce_succ] with ω hs h1
    change μ[(fun ω' ↦ ‖loadDelta Q n κ ρ (ω' (t + 1))‖ ^ 2) -
      (fun ω' ↦ (1 - 2 * γ / (N : ℝ)) * ‖loadDelta Q n κ ρ (ω' t)‖ ^ 2) | Filtration.piLE t] ω = _
    rw [hs, Pi.sub_apply, h1, congrFun hself ω]
  exact ⟨(load_step_ae_pos ν t).mono fun ω hpos ↦ hstep_det (ω t) (ω (t + 1)) hpos,
    hce_Mtilde.mono fun ω hω ↦ hω ▸ hce_2γ_det (ω t),
    hce_succ.mono fun ω hω ↦ by rw [hω]; linarith [(abs_le.mp (hce_2γ_det (ω t))).2],
    hce_succ.mono fun ω hω ↦ by rw [hω]; linarith [(abs_le.mp (hce_sq_det (ω t))).2]⟩

/-- Contracting-drift increment and conditional-expectation bounds (`\label{Eq:load}`, and the
squared contraction bound in `\label{Lem:load_matrix_square_root}`)
for `‖loadDelta‖²`. -/
theorem loadDelta_step_condExp_le {Q : ℕ} {ρ : ℝ} (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ κ : ℕ, N₀ ≤ κ * Q →
      let N : ℕ := κ * Q
      let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
      ∀ (ν : Measure (LoadSpace Q n κ)) [IsProbabilityMeasure ν] (t : ℕ),
        let μ := loadChainLaw Q n κ ν
        let Mtilde : (ℕ → LoadSpace Q n κ) → ℝ := fun ω ↦
          ‖loadDelta Q n κ ρ (ω (t + 1))‖ ^ 2 -
            (1 - 2 * loadGamma ρ / (N : ℝ)) * ‖loadDelta Q n κ ρ (ω t)‖ ^ 2
        (∀ᵐ ω ∂μ, |Mtilde ω| ≤ C * (Q : ℝ) / (N : ℝ)) ∧
        (∀ᵐ ω ∂μ, |μ[Mtilde | Filtration.piLE t] ω| ≤ C * (Q : ℝ) / (N : ℝ) ^ 2) ∧
        (∀ᵐ ω ∂μ, μ[fun ω ↦ ‖loadDelta Q n κ ρ (ω (t + 1))‖ ^ 2 | Filtration.piLE t] ω ≤
          (1 - 2 * loadGamma ρ / (N : ℝ)) * ‖loadDelta Q n κ ρ (ω t)‖ ^ 2 +
            C * (Q : ℝ) / (N : ℝ) ^ 2) ∧
        (∀ᵐ ω ∂μ, μ[fun ω ↦ ‖loadDelta Q n κ ρ (ω (t + 1))‖ ^ 2 | Filtration.piLE t] ω ≤
          (1 - loadGamma ρ / (N : ℝ)) ^ 2 * ‖loadDelta Q n κ ρ (ω t)‖ ^ 2 +
            C * (Q : ℝ) / (N : ℝ) ^ 2) := by
  let γ := loadGamma ρ; have hγ_pos : 0 < γ := loadGamma_pos hρ0 hρ1
  exact ⟨17 * γ ^ 2 + 15, by positivity, ⌈8 * γ ^ 2⌉₊ + 2,
    fun κ hN ν _ t ↦ loadDelta_step_condExp_explicit hQ hρ0 hρ1 hN ν t⟩

/-- Expected squared-norm contraction bound for `loadDelta`:
$\mathbb{E}[\|\Delta(t)\|^2] \le (1 - \gamma / N)^{2t} Q + C Q / N$ for all $N = \kappa Q \ge N_0$
and all initial probability laws $\nu$. -/
theorem load_norm_sq_expectation_le {Q : ℕ} {ρ : ℝ} (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ κ : ℕ, N₀ ≤ κ * Q →
      let N : ℕ := κ * Q
      let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
      ∀ (ν : Measure (LoadSpace Q n κ)) [IsProbabilityMeasure ν] (t : ℕ),
        ∫ ω, ‖loadDelta Q n κ ρ (ω t)‖ ^ 2 ∂(loadChainLaw Q n κ ν) ≤
          (1 - loadGamma ρ / (N : ℝ)) ^ (2 * t) * (Q : ℝ) + C * (Q : ℝ) / (N : ℝ) := by
  let γ := loadGamma ρ; have hγ_pos : 0 < γ := loadGamma_pos hρ0 hρ1
  let C₀ : ℝ := 17 * γ ^ 2 + 15
  refine ⟨C₀ / γ, by positivity, ⌈8 * γ ^ 2⌉₊ + 2, fun κ hN ↦ ?_⟩
  intro N n ν _ t
  obtain ⟨_, _, hN_ge, hγ_ge4, _, _, _, _⟩ := floor_param_bounds hρ0 hρ1 hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  let a : ℝ := (1 - γ / (N : ℝ)) ^ 2
  have hγ_le_N : γ / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by nlinarith only [hN_ge, hγ_ge4])
  have h1ma : γ / (N : ℝ) ≤ 1 - a := by
    rw [show 1 - a = (γ / (N : ℝ)) * (2 - γ / (N : ℝ)) by dsimp only [a]; ring]
    nlinarith only [div_pos hγ_pos hNpos, hγ_le_N]
  let B : ℝ := (C₀ / γ) * (Q : ℝ) / (N : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  have hB_step : a * B + C₀ * (Q : ℝ) / (N : ℝ) ^ 2 ≤ B := by
    rw [show C₀ * (Q : ℝ) / (N : ℝ) ^ 2 = (γ / (N : ℝ)) * B by
      dsimp only [B]; field_simp [hγ_pos.ne', hNpos.ne']]
    linarith [mul_le_mul_of_nonneg_right h1ma hB_nn]
  rw [show (1 - γ / (N : ℝ)) ^ (2 * t) = a ^ t by dsimp only [a]; rw [pow_mul]]
  induction t with
  | zero =>
    rw [pow_zero, one_mul]
    have hle := (integral_mono_ae
      (integrable_eval_loadChainLaw ν 0 fun ξ ↦ ‖loadDelta Q n κ ρ ξ‖ ^ 2) (integrable_const _)
      (Eventually.of_forall fun ω ↦ norm_loadDelta_sq_le hρ0.le hρ1.le (ω 0))).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    linarith
  | succ t ih =>
    have hint_t := integrable_eval_loadChainLaw ν t (fun ξ ↦ ‖loadDelta Q n κ ρ ξ‖ ^ 2)
    have hstep : ∫ ω, ‖loadDelta Q n κ ρ (ω (t + 1))‖ ^ 2 ∂(loadChainLaw Q n κ ν) ≤
        a * (∫ ω, ‖loadDelta Q n κ ρ (ω t)‖ ^ 2 ∂(loadChainLaw Q n κ ν)) +
          C₀ * (Q : ℝ) / (N : ℝ) ^ 2 := by
      rw [← integral_condExp (Filtration.piLE.le t)]
      exact (integral_mono_ae integrable_condExp ((hint_t.const_mul a).add (integrable_const _))
        (loadDelta_step_condExp_explicit hQ hρ0 hρ1 hN ν t).2.2.2).trans_eq
        (by simp only [Pi.add_apply]
            rw [integral_add (hint_t.const_mul a) (integrable_const _), integral_const_mul,
              integral_const, probReal_univ, one_smul])
    rw [pow_succ']; linarith [mul_le_mul_of_nonneg_left ih (sq_nonneg (1 - γ / (N : ℝ)))]

/-! ### 4. Typical-Set Stability (`Lem:load_good`) and Burning-In (`Lem:burning-in`) -/

private lemma le_mul_sqrt_of_div_sq_le {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h : (a / b) ^ 2 ≤ x) : a ≤ b * Real.sqrt x := by
  have h1 : a / b ≤ Real.sqrt x :=
    (Real.sqrt_sq (div_nonneg ha hb.le)) ▸ Real.sqrt_le_sqrt h
  have h2 := mul_le_mul_of_nonneg_left h1 hb.le
  rwa [mul_div_cancel₀ _ hb.ne'] at h2

private lemma one_sub_div_le_exp (a x : ℝ) : 1 - a / x ≤ Real.exp (-a / x) := by
  linarith [Real.add_one_le_exp (-a / x), neg_div x a]

/-- Direct application of `measureReal_ge_pow_mul_add_div_sqrt_le_exp` to
the squared Euclidean norm process $X_s = \|\Delta(\omega(s))\|^2$. -/
private lemma loadDelta_sq_tail_bound {Q κ : ℕ} {ρ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hN : ⌈8 * (loadGamma ρ) ^ 2⌉₊ + 2 ≤ κ * Q)
    (ν : Measure (LoadSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ)) [IsProbabilityMeasure ν] (t : ℕ)
    {R : ℝ} (hR : lemGeneralThreshold (2 * loadGamma ρ)
      ((17 * (loadGamma ρ) ^ 2 + 15) * (Q : ℝ)) ≤ R) :
    (loadChainLaw Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ν).real
      {ω | (1 - 2 * loadGamma ρ / ((κ * Q : ℕ) : ℝ)) ^ t *
          ‖loadDelta Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ (ω 0)‖ ^ 2 +
        R / Real.sqrt ((κ * Q : ℕ) : ℝ) ≤
        ‖loadDelta Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ (ω t)‖ ^ 2} ≤
      Real.exp (-lemGeneralRate (2 * loadGamma ρ)
        ((17 * (loadGamma ρ) ^ 2 + 15) * (Q : ℝ)) * R ^ 2) := by
  let N : ℕ := κ * Q; let n : ℕ := ⌊ρ * (N : ℝ)⌋₊; let lam : ℝ := 2 * loadGamma ρ
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hγ_pos : 0 < loadGamma ρ := loadGamma_pos hρ0 hρ1
  obtain ⟨_, _, hN_ge, hγ_ge4, _, _, _, _⟩ := floor_param_bounds hρ0 hρ1 hN
  let X : ℕ → (ℕ → LoadSpace Q n κ) → ℝ := fun s ω ↦ ‖loadDelta Q n κ ρ (ω s)‖ ^ 2
  let M : ℕ → (ℕ → LoadSpace Q n κ) → ℝ := fun s ω ↦
    if s = 0 then 0 else X s ω - (1 - lam / (N : ℝ)) * X (s - 1) ω
  have hX_adp : StronglyAdapted (Filtration.piLE : Filtration ℕ _) X := fun s ↦
    (Measurable.of_discrete (f := fun ξ : LoadSpace Q n κ ↦
      ‖loadDelta Q n κ ρ ξ‖ ^ 2)).stronglyMeasurable.comp_measurable (Filtration.adapted_piLE s)
  have hX_int : ∀ s, Integrable (X s) (loadChainLaw Q n κ ν) :=
    fun s ↦ integrable_eval_loadChainLaw ν s (fun ξ ↦ ‖loadDelta Q n κ ρ ξ‖ ^ 2)
  have hM_eq : ∀ s, M (s + 1) = fun ω ↦ X (s + 1) ω - (1 - lam / (N : ℝ)) * X s ω :=
    fun s ↦ by ext ω; simp [M]
  exact measureReal_ge_pow_mul_add_div_sqrt_le_exp (M := M) (by positivity) (by positivity)
    (by nlinarith only [hN_ge, hγ_ge4]) hX_adp hX_int
    (fun s ↦ by
      rw [hM_eq s]; exact (hX_adp (s + 1)).sub
        (((hX_adp s).mono (Filtration.mono _ (Nat.le_succ s))).const_mul _))
    (fun s ↦ by rw [hM_eq s]; exact (hX_int (s + 1)).sub ((hX_int s).const_mul _)) t
    (fun s _ ↦ Eventually.of_forall fun ω ↦ by rw [hM_eq s]; linarith)
    (fun s _ ↦ by rw [hM_eq s]; exact (loadDelta_step_condExp_explicit hQ hρ0 hρ1 hN ν s).1)
    (fun s _ ↦ by rw [hM_eq s]; exact (loadDelta_step_condExp_explicit hQ hρ0 hρ1 hN ν s).2.1) hR

/-- Typical-set stability: starting inside $\Xi(\delta)$, the load
profile chain remains inside $\Xi(2\delta)$ for all $0 \le t \le N^2$ with probability at least
$1 - e^{-c_\delta N}$ for all $N = \kappa Q \ge N_\delta$. -/
theorem loadGoodSet_stay_bound {Q : ℕ} {ρ δ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) :
    ∃ c_δ > 0, ∃ N_δ : ℕ, ∀ κ : ℕ, N_δ ≤ κ * Q →
      let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
      ∀ (ξ₀ : LoadSpace Q n κ), ξ₀ ∈ loadGoodSet Q n κ ρ δ →
        (loadChainLaw Q n κ (Measure.dirac ξ₀)).real
          (⋃ t ≤ (κ * Q) ^ 2, {ω | ω t ∉ loadGoodSet Q n κ ρ (2 * δ)}) ≤
            Real.exp (-c_δ * ((κ * Q : ℕ) : ℝ)) := by
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  let γ := loadGamma ρ; have hγ_pos : 0 < γ := loadGamma_pos hρ0 hρ1
  let lam : ℝ := 2 * γ; let C₁ : ℝ := (17 * γ ^ 2 + 15) * (Q : ℝ)
  let c : ℝ := lemGeneralRate lam C₁; let R₀ : ℝ := lemGeneralThreshold lam C₁
  have hc_pos : 0 < c := lemGeneralRate_pos (by positivity) (by positivity)
  have hR₀_pos : 0 < R₀ := lemGeneralThreshold_pos (by positivity) (by positivity)
  let c_δ : ℝ := c * δ ^ 4 / 2; have hcδ_pos : 0 < c_δ := by positivity
  let N₀ : ℕ := ⌈8 * γ ^ 2⌉₊ + 2
  refine ⟨c_δ, hcδ_pos, max N₀ (max ⌈(R₀ / δ ^ 2) ^ 2⌉₊ ⌈6 / c_δ ^ 3⌉₊), fun κ hN ↦ ?_⟩
  intro n ξ₀ hξ₀; let N : ℕ := κ * Q
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hNR : (R₀ / δ ^ 2) ^ 2 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hN)
  have hNexp : 6 / c_δ ^ 3 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  obtain ⟨_, _, hN_ge, hγ_ge4, _, _, _, _⟩ := floor_param_bounds hρ0 hρ1 hN0
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  let R : ℝ := δ ^ 2 * Real.sqrt (N : ℝ)
  have hR_ge : R₀ ≤ R := le_mul_sqrt_of_div_sq_le hR₀_pos.le (sq_pos_of_pos hδ) hNR
  have h1mlam_nn : 0 ≤ 1 - lam / (N : ℝ) := by
    linarith [(div_le_one hNpos).mpr (by dsimp only [lam]; nlinarith only [hN_ge, hγ_ge4] :
      lam ≤ (N : ℝ))]
  have h1mlam_le : 1 - lam / (N : ℝ) ≤ 1 := by linarith [div_pos (by positivity : 0 < lam) hNpos]
  have hsingle : ∀ t : ℕ, (loadChainLaw Q n κ (Measure.dirac ξ₀)).real
      {ω | ω t ∉ loadGoodSet Q n κ ρ (2 * δ)} ≤ Real.exp (-2 * c_δ * (N : ℝ)) := fun t ↦ by
    have htail := loadDelta_sq_tail_bound hQ hρ0 hρ1 hN0 (Measure.dirac ξ₀) t hR_ge
    change _ ≤ Real.exp (-c * R ^ 2) at htail
    rw [show -c * R ^ 2 = -2 * c_δ * (N : ℝ) by
      dsimp only [R, c_δ]; rw [mul_pow, Real.sq_sqrt hNpos.le]; ring] at htail
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans htail
    filter_upwards [loadChainLaw_dirac_eval_zero_ae ξ₀] with ω hω0 hnot
    change (1 - lam / (N : ℝ)) ^ t * ‖loadDelta Q n κ ρ (ω 0)‖ ^ 2 +
      R / Real.sqrt (N : ℝ) ≤ ‖loadDelta Q n κ ρ (ω t)‖ ^ 2
    have hgt : 2 * δ < ‖loadDelta Q n κ ρ (ω t)‖ :=
      not_le.mp fun h ↦ hnot (mem_loadGoodSet_iff.mpr h)
    have h0_le : ‖loadDelta Q n κ ρ (ω 0)‖ ^ 2 ≤ δ ^ 2 := by
      rw [hω0]; exact sq_le_sq' (by linarith [norm_nonneg (loadDelta Q n κ ρ ξ₀)])
        (mem_loadGoodSet_iff.mp hξ₀)
    have hterm0 : (1 - lam / (N : ℝ)) ^ t * ‖loadDelta Q n κ ρ (ω 0)‖ ^ 2 ≤ δ ^ 2 :=
      (mul_le_mul (pow_le_one₀ h1mlam_nn h1mlam_le) h0_le (sq_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    nlinarith only [hgt, hδ, hterm0,
      mul_div_cancel_right₀ (δ ^ 2) (Real.sqrt_pos.mpr hNpos).ne']
  have hunion_le : (loadChainLaw Q n κ (Measure.dirac ξ₀)).real
      (⋃ t ≤ N ^ 2, {ω | ω t ∉ loadGoodSet Q n κ ρ (2 * δ)}) ≤
      ((N ^ 2 + 1 : ℕ) : ℝ) * Real.exp (-2 * c_δ * (N : ℝ)) := by
    rw [show (⋃ t ≤ N ^ 2, {ω : ℕ → LoadSpace Q n κ | ω t ∉ loadGoodSet Q n κ ρ (2 * δ)}) =
      ⋃ t ∈ Finset.Iic (N ^ 2), {ω | ω t ∉ loadGoodSet Q n κ ρ (2 * δ)} by ext ω; simp]
    exact (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun t _ ↦ hsingle t).trans_eq
        (by rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul]))
  have hpoly_le_exp : ((N ^ 2 + 1 : ℕ) : ℝ) ≤ Real.exp (c_δ * (N : ℝ)) := by
    have htaylor := Real.sum_le_exp_of_nonneg (x := c_δ * (N : ℝ)) (by positivity) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at htaylor
    norm_num at htaylor
    have hcub : (N : ℝ) ^ 2 ≤ (c_δ * (N : ℝ)) ^ 3 / 6 := by
      have h1 := (div_le_iff₀ (by positivity : 0 < c_δ ^ 3)).mp hNexp
      nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (N : ℝ))]
    push_cast
    linarith [show 0 ≤ c_δ * (N : ℝ) by positivity, show 0 ≤ (c_δ * (N : ℝ)) ^ 2 / 2 by positivity]
  exact (hunion_le.trans (mul_le_mul_of_nonneg_right hpoly_le_exp (Real.exp_pos _).le)).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

/-- Burning-in bound (Section 3 `\label{Lem:burning-in}` on the load profile chain): from an
arbitrary initial load profile $\xi_0$, after $\lceil \alpha N \rceil$ steps with $\alpha \ge
\alpha_\delta$, the chain lies in $\Xi(\delta)$ except with probability at most $e^{-c_\delta N}$.
-/
theorem loadGoodSet_burningIn_bound {Q : ℕ} {ρ δ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) :
    ∃ c_δ > 0, ∃ α_δ > 0, ∃ N_δ : ℕ, ∀ α : ℝ, α_δ ≤ α → ∀ κ : ℕ, N_δ ≤ κ * Q →
      let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
      ∀ (ξ₀ : LoadSpace Q n κ),
        (loadChainLaw Q n κ (Measure.dirac ξ₀)).real
          {ω | ω ⌈α * ((κ * Q : ℕ) : ℝ)⌉₊ ∉ loadGoodSet Q n κ ρ δ} ≤
            Real.exp (-c_δ * ((κ * Q : ℕ) : ℝ)) := by
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  let γ := loadGamma ρ; have hγ_pos : 0 < γ := loadGamma_pos hρ0 hρ1
  let lam : ℝ := 2 * γ; let C₁ : ℝ := (17 * γ ^ 2 + 15) * (Q : ℝ)
  have hlam_pos : 0 < lam := by positivity
  let c : ℝ := lemGeneralRate lam C₁; let R₀ : ℝ := lemGeneralThreshold lam C₁
  have hc_pos : 0 < c := lemGeneralRate_pos hlam_pos (by positivity)
  have hR₀_pos : 0 < R₀ := lemGeneralThreshold_pos hlam_pos (by positivity)
  let c_δ : ℝ := c * δ ^ 4 / 4; let N₀ : ℕ := ⌈8 * γ ^ 2⌉₊ + 2
  refine ⟨c_δ, by positivity, max 1 (Real.log (2 * (Q : ℝ) / δ ^ 2) / lam + 1),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), max N₀ ⌈(R₀ / (δ ^ 2 / 2)) ^ 2⌉₊,
    fun α hα κ hN ↦ ?_⟩
  intro n ξ₀; let N : ℕ := κ * Q
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hNR : (R₀ / (δ ^ 2 / 2)) ^ 2 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  obtain ⟨_, _, hN_ge, hγ_ge4, _, _, _, _⟩ := floor_param_bounds hρ0 hρ1 hN0
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  let R : ℝ := (δ ^ 2 / 2) * Real.sqrt (N : ℝ)
  have hR_ge : R₀ ≤ R := le_mul_sqrt_of_div_sq_le hR₀_pos.le (by positivity) hNR
  let t : ℕ := ⌈α * (N : ℝ)⌉₊
  have h1mlam_nn : 0 ≤ 1 - lam / (N : ℝ) := by
    linarith [(div_le_one hNpos).mpr (by dsimp only [lam]; nlinarith only [hN_ge, hγ_ge4] :
      lam ≤ (N : ℝ))]
  have hdecay : (1 - lam / (N : ℝ)) ^ t * (Q : ℝ) ≤ δ ^ 2 / 2 := by
    have hpow_le : (1 - lam / (N : ℝ)) ^ t ≤ Real.exp (-(lam * α)) := by
      calc _ ≤ (Real.exp (-lam / (N : ℝ))) ^ t :=
            pow_le_pow_left₀ h1mlam_nn (one_sub_div_le_exp lam (N : ℝ)) t
        _ = Real.exp ((t : ℝ) * (-lam / (N : ℝ))) := (Real.exp_nat_mul _ t).symm
        _ ≤ Real.exp (-(lam * α)) := Real.exp_le_exp.mpr (by
            have hmul := mul_le_mul_of_nonneg_right (Nat.le_ceil (α * (N : ℝ)))
              (div_pos hlam_pos hNpos).le
            rw [show α * (N : ℝ) * (lam / (N : ℝ)) = lam * α by field_simp [hNpos.ne']] at hmul
            rw [show (t : ℝ) * (-lam / (N : ℝ)) = -((t : ℝ) * (lam / (N : ℝ))) by ring]; linarith)
    have hα_log : Real.log (2 * (Q : ℝ) / δ ^ 2) ≤ lam * α := by
      linarith [(div_le_iff₀ hlam_pos).mp
        (le_trans (by linarith) ((le_max_right _ _).trans hα) :
          Real.log (2 * (Q : ℝ) / δ ^ 2) / lam ≤ α)]
    have hexp_le : Real.exp (-(lam * α)) ≤ δ ^ 2 / (2 * (Q : ℝ)) :=
      (Real.exp_le_exp.mpr (by linarith : -(lam * α) ≤ -Real.log (2 * (Q : ℝ) / δ ^ 2))).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hQpos.ne', hδ.ne'])
    exact (mul_le_mul_of_nonneg_right (hpow_le.trans hexp_le) (Nat.cast_nonneg Q)).trans_eq
      (by field_simp [Nat.cast_ne_zero.mpr hQpos.ne'])
  have htail := loadDelta_sq_tail_bound hQ hρ0 hρ1 hN0 (Measure.dirac ξ₀) t hR_ge
  change _ ≤ Real.exp (-c * R ^ 2) at htail
  rw [show -c * R ^ 2 = -c_δ * (N : ℝ) by
    dsimp only [R, c_δ]; rw [mul_pow, Real.sq_sqrt hNpos.le]; ring] at htail
  refine (measureReal_mono fun ω hnot ↦ ?_).trans htail
  change (1 - lam / (N : ℝ)) ^ t * ‖loadDelta Q n κ ρ (ω 0)‖ ^ 2 +
    R / Real.sqrt (N : ℝ) ≤ ‖loadDelta Q n κ ρ (ω t)‖ ^ 2
  have hgt : δ < ‖loadDelta Q n κ ρ (ω t)‖ := not_le.mp fun h ↦ hnot (mem_loadGoodSet_iff.mpr h)
  have h0_le : (1 - lam / (N : ℝ)) ^ t * ‖loadDelta Q n κ ρ (ω 0)‖ ^ 2 ≤ δ ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_left (norm_loadDelta_sq_le hρ0.le hρ1.le (ω 0))
      (pow_nonneg h1mlam_nn t)).trans hdecay
  nlinarith only [hgt, hδ, h0_le,
    mul_div_cancel_right₀ (δ ^ 2 / 2) (Real.sqrt_pos.mpr hNpos).ne']

/-! ### 5. Square-Root Fluctuation Bounds (`Lem:square_root`) and Stationary Version -/

/-- Under the stationary initial law `toFiniteMeasure loadStationaryDist`, the marginal at any
time `t` equals `toFiniteMeasure loadStationaryDist`. -/
lemma loadChainLaw_stationary_eval_real {Q n κ : ℕ} (t : ℕ) (A : Set (LoadSpace Q n κ)) :
    (loadChainLaw Q n κ (toFiniteMeasure (loadStationaryDist (Q := Q) (n := n) (κ := κ)))).real
        {ω | ω t ∈ A} =
      (toFiniteMeasure (loadStationaryDist (Q := Q) (n := n) (κ := κ))).real A := by
  classical
  let π := loadStationaryDist (Q := Q) (n := n) (κ := κ)
  have hpi_nn : ∀ ξ : LoadSpace Q n κ, 0 ≤ π ξ := fun ξ ↦ (loadStationaryDist_pos ξ).le
  have hA : MeasurableSet A := trivial
  have hpre : MeasurableSet {ω : ℕ → LoadSpace Q n κ | ω t ∈ A} := measurable_pi_apply t hA
  have h1 : (loadChainLaw Q n κ (toFiniteMeasure π)).real {ω | ω t ∈ A} =
      ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) (ω t) ∂(loadChainLaw Q n κ (toFiniteMeasure π)) := by
    rw [show (fun ω : ℕ → LoadSpace Q n κ ↦ A.indicator (fun _ ↦ (1 : ℝ)) (ω t)) =
        {ω | ω t ∈ A}.indicator (fun _ ↦ (1 : ℝ)) by ext ω; by_cases hω : ω t ∈ A <;> simp [hω],
      integral_indicator_const (1 : ℝ) hpre, smul_eq_mul, mul_one]
  rw [h1, show (toFiniteMeasure π).real A =
      ∫ ξ, A.indicator (fun _ ↦ (1 : ℝ)) ξ ∂(toFiniteMeasure π) by
    rw [integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one], loadChainLaw_def,
    integral_eval_markovChainLaw (isStochasticMatrix_loadMatrix Q n κ)
      (loadKernel_apply_singleton Q n κ) hpi_nn t _,
    (isStationaryMeasure_loadMatrix_loadStationaryDist Q n κ).pow t,
    integral_toFiniteMeasure hpi_nn]

/-- Square-root fluctuation bound valid for every initial probability
law $\nu$, every $\kappa \ge 1$, and every $R > 0$. -/
theorem load_square_root_bound_of_law {Q : ℕ} {ρ : ℝ} (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∀ κ : ℕ, 0 < κ →
      let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
      ∀ (R : ℝ), 0 < R → ∀ (ν : Measure (LoadSpace Q n κ)) [IsProbabilityMeasure ν],
        (loadChainLaw Q n κ ν).real
          {ω | ω (loadCutoffTime Q κ ρ) ∉
            loadGoodSet Q n κ ρ (R / Real.sqrt ((κ * Q : ℕ) : ℝ))} ≤ C * (Q : ℝ) / R ^ 2 := by
  obtain ⟨C_exp, hC_exp, N₀, hExp⟩ := load_norm_sq_expectation_le hQ hρ0 hρ1
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  let γ := loadGamma ρ; have hγ_pos : 0 < γ := loadGamma_pos hρ0 hρ1
  let N₁ : ℕ := max N₀ (⌈γ⌉₊ + 2)
  refine ⟨max (1 + C_exp) (N₁ : ℝ), lt_of_lt_of_le (by linarith) (le_max_left _ _),
    fun κ hκ ↦ ?_⟩
  intro n R hR ν _; let N : ℕ := κ * Q
  have hNpos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  let tN : ℕ := loadCutoffTime Q κ ρ
  by_cases hlarge : N₁ ≤ N
  · have hN0 : N₀ ≤ N := (le_max_left _ _).trans hlarge
    have h1mγ_nn : 0 ≤ 1 - γ / (N : ℝ) := by
      rw [sub_nonneg, div_le_one hNpos]
      exact (Nat.le_ceil γ).trans
        (Nat.cast_le.mpr ((Nat.le_add_right _ 2).trans ((le_max_right _ _).trans hlarge)))
    have hexp_bound : (1 - γ / (N : ℝ)) ^ (2 * tN) ≤ 1 / (N : ℝ) := by
      have hmul_ge : Real.log (N : ℝ) ≤ (2 * (tN : ℝ)) * (γ / (N : ℝ)) := by
        have h2 := mul_le_mul_of_nonneg_right
          (show (1 / 2 : ℝ) * (1 - ρ) * ρ * (N : ℝ) * Real.log (N : ℝ) ≤ (tN : ℝ) by
            dsimp only [tN]; rw [loadCutoffTime_def]; exact Nat.le_ceil _)
          (by positivity : 0 ≤ 2 * (γ / (N : ℝ)))
        rw [show (1 / 2 : ℝ) * (1 - ρ) * ρ * (N : ℝ) * Real.log (N : ℝ) * (2 * (γ / (N : ℝ))) =
            Real.log (N : ℝ) by
          dsimp only [γ]; rw [loadGamma_def]
          field_simp [hNpos.ne', hρ0.ne', (sub_pos.mpr hρ1).ne']] at h2; linarith
      calc _ ≤ (Real.exp (-γ / (N : ℝ))) ^ (2 * tN) :=
            pow_le_pow_left₀ h1mγ_nn (one_sub_div_le_exp γ (N : ℝ)) (2 * tN)
        _ = Real.exp (((2 * tN : ℕ) : ℝ) * (-γ / (N : ℝ))) := (Real.exp_nat_mul _ (2 * tN)).symm
        _ ≤ Real.exp (-Real.log (N : ℝ)) := Real.exp_le_exp.mpr (by
            rw [show ((2 * tN : ℕ) : ℝ) * (-γ / (N : ℝ)) = -((2 * (tN : ℝ)) * (γ / (N : ℝ))) by
              push_cast; ring]; linarith)
        _ = 1 / (N : ℝ) := by rw [Real.exp_neg, Real.exp_log hNpos, one_div]
    have hE_le : ∫ ω, ‖loadDelta Q n κ ρ (ω tN)‖ ^ 2 ∂(loadChainLaw Q n κ ν) ≤
        (1 + C_exp) * (Q : ℝ) / (N : ℝ) := by
      linarith [hExp κ hN0 ν tN, mul_le_mul_of_nonneg_right hexp_bound (Nat.cast_nonneg Q),
        show (1 / (N : ℝ)) * (Q : ℝ) + C_exp * (Q : ℝ) / (N : ℝ) =
          (1 + C_exp) * (Q : ℝ) / (N : ℝ) by ring]
    let S : Set (ℕ → LoadSpace Q n κ) :=
      {ω | ω tN ∉ loadGoodSet Q n κ ρ (R / Real.sqrt (N : ℝ))}
    have hS_meas : MeasurableSet S := by
      change MeasurableSet ((fun ω : ℕ → LoadSpace Q n κ ↦ ω tN) ⁻¹'
        {ξ | ξ ∉ loadGoodSet Q n κ ρ (R / Real.sqrt (N : ℝ))})
      exact measurable_pi_apply tN trivial
    have hmarkov : (R ^ 2 / (N : ℝ)) * (loadChainLaw Q n κ ν).real S ≤
        ∫ ω, ‖loadDelta Q n κ ρ (ω tN)‖ ^ 2 ∂(loadChainLaw Q n κ ν) := by
      have h1 := integral_mono ((integrable_const _).indicator hS_meas)
        (integrable_eval_loadChainLaw ν tN fun ξ ↦ ‖loadDelta Q n κ ρ ξ‖ ^ 2) fun ω ↦ by
        by_cases hω : ω ∈ S
        · rw [Set.indicator_of_mem hω]
          have hgt : R / Real.sqrt (N : ℝ) < ‖loadDelta Q n κ ρ (ω tN)‖ :=
            not_le.mp fun h ↦ hω (mem_loadGoodSet_iff.mpr h)
          have hsq := sq_le_sq' (by linarith [div_pos hR hsqrtN_pos]) hgt.le
          rwa [div_pow, Real.sq_sqrt hNpos.le] at hsq
        · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _
      rwa [integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm] at h1
    have h1 := (le_div_iff₀' (by positivity : 0 < R ^ 2 / (N : ℝ))).mpr (hmarkov.trans hE_le)
    rw [show ((1 + C_exp) * (Q : ℝ) / (N : ℝ)) / (R ^ 2 / (N : ℝ)) =
      (1 + C_exp) * (Q : ℝ) / R ^ 2 by field_simp [hNpos.ne', hR.ne']] at h1
    exact h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg Q)) (sq_nonneg R))
  · push Not at hlarge
    by_cases hRbig : Real.sqrt ((Q : ℝ) * (N : ℝ)) ≤ R
    · rw [show {ω : ℕ → LoadSpace Q n κ |
          ω tN ∉ loadGoodSet Q n κ ρ (R / Real.sqrt (N : ℝ))} = ∅ by
        ext ω
        simp only [Set.mem_ofPred_eq, mem_loadGoodSet_iff, not_le, Set.mem_empty_iff_false,
          iff_false, not_lt]
        exact (norm_loadDelta_le hρ0.le hρ1.le (ω tN)).trans
          (by rw [le_div_iff₀ hsqrtN_pos, ← Real.sqrt_mul (Nat.cast_nonneg Q)]; exact hRbig),
        measureReal_empty]; positivity
    · push Not at hRbig
      have hR2_lt : R ^ 2 < (Q : ℝ) * (N : ℝ) :=
        (sq_lt_sq' (by linarith [Real.sqrt_nonneg ((Q : ℝ) * (N : ℝ))]) hRbig).trans_eq
          (Real.sq_sqrt (by positivity))
      have hN_le : (N : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hlarge.le
      have h1_le : 1 ≤ (N₁ : ℝ) * (Q : ℝ) / R ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hR)]
        nlinarith only [hR2_lt, hN_le, Nat.cast_nonneg (α := ℝ) Q]
      exact ((measureReal_mono (Set.subset_univ _)).trans probReal_univ.le).trans
        (h1_le.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg Q)) (sq_nonneg R)))

/-- Square-root fluctuation bound: from any initial load profile
$\xi_0 \in \Xi_{n,S,\kappa}$, at time $t_N = \lceil \frac{1}{2}(1 - \rho)\rho N \log N \rceil$,
$\mathbb{P}_{\xi_0}(\xi(t_N) \notin \Xi(R / \sqrt{N})) \le C Q / R^2$ for all $\kappa \ge 1$ and
all $R > 0$. -/
theorem load_square_root_bound {Q : ℕ} {ρ : ℝ} (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∀ κ : ℕ, 0 < κ →
      let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
      ∀ (R : ℝ), 0 < R → ∀ (ξ₀ : LoadSpace Q n κ),
        (loadChainLaw Q n κ (Measure.dirac ξ₀)).real
          {ω | ω (loadCutoffTime Q κ ρ) ∉
            loadGoodSet Q n κ ρ (R / Real.sqrt ((κ * Q : ℕ) : ℝ))} ≤ C * (Q : ℝ) / R ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := load_square_root_bound_of_law hQ hρ0 hρ1
  exact ⟨C, hC, fun κ hκ R hR ξ₀ ↦ hbound κ hκ R hR (Measure.dirac ξ₀)⟩

/-- Stationary square-root fluctuation bound: under `loadStationaryDist`,
$\pi_n(\Xi(R / \sqrt{N})^{\mathsf{c}}) \le C Q / R^2$ for all $\kappa \ge 1$ and all $R > 0$. -/
theorem load_stationary_square_root_bound {Q : ℕ} {ρ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∀ κ : ℕ, 0 < κ →
      let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
      ∀ (R : ℝ), 0 < R →
        (toFiniteMeasure (loadStationaryDist (Q := Q) (n := n) (κ := κ))).real
          {ξ | ξ ∉ loadGoodSet Q n κ ρ (R / Real.sqrt ((κ * Q : ℕ) : ℝ))} ≤
            C * (Q : ℝ) / R ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := load_square_root_bound_of_law hQ hρ0 hρ1
  refine ⟨C, hC, fun κ hκ R hR ↦ ?_⟩
  let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
  have hn_le : n ≤ κ * Q := Nat.floor_le_of_le
    ((mul_le_mul_of_nonneg_right hρ1.le (Nat.cast_nonneg _)).trans_eq (one_mul _))
  have : IsProbabilityMeasure
      (toFiniteMeasure (loadStationaryDist (Q := Q) (n := n) (κ := κ))) :=
    isProbabilityMeasure_toFiniteMeasure (isProbDist_loadStationaryDist hn_le)
  rw [← loadChainLaw_stationary_eval_real (loadCutoffTime Q κ ρ)]
  exact hbound κ hκ R hR (toFiniteMeasure (loadStationaryDist (Q := Q) (n := n) (κ := κ)))

end Papers.arxiv_2502_06071
