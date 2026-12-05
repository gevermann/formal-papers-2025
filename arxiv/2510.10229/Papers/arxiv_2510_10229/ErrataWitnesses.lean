module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina M. Gottschling, David Iagaru, Jakob
   Gawlikowski, Ioannis Sgouralis, "Average Kernel Sizes -- Computable Sharp Accuracy Bounds for
   Inverse Problems", arXiv:2510.10229, https://arxiv.org/abs/2510.10229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10229.EmpiricalErrorConvergence
public import Papers.arxiv_2510_10229.AccuracyBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
# Counterexamples for Source Discrepancies (`arXiv:2510.10229`)

Genuine-carrier counterexamples, proved under standard Lean axioms, for the four discrepancies
documented under `## Formalization Notes` in `Papers/arxiv_2510_10229/README.md`:

1. **Theorem `thm:lowerboundapprx` (`arxivedited.tex:457-472, 1741-1894`)**:
   - `erratum_thm1_requires_distinct_measurements`: without pairwise distinctness of `{y_k}`,
     `accuracyLimit A.dataset p ≤ averageKernelSize A p` fails even when each block `A.x k` has
     pairwise distinct signals.
   - `erratum_thm1_argmin_set_requires_singleton`: when the block `argmin` set is not a singleton,
     the literal full-set map `θ(y_k) = argmin_z ∑ n, dist (A.x k n) z ^ p` fails to attain
     `accuracyLimit` and violates the upper bound `≤ averageKernelSize A p`.
2. **Sample-complexity threshold below Theorem `thm:convavgalgnon`
   (`arxivedited.tex:1620-1626, 1990-1994`)**:
   - `erratum_sampleComplexity_missing_half`: replacing `⌊N(K)/2⌋` with `N(K)` makes the
     union-bound tail `c(K, δ)` strictly exceed `η` on a Section-5 setup with `K = 4, N₀ = 7`.
3. **Union-bound tail convergence in proof of `thm:convavgalgnon` (`arxivedited.tex:1965`)**:
   - `erratum_unionBound_requires_superlogarithmic_inner_samples`: for
     `N_slow K = 2 * Nat.sqrt (Nat.log 2 K)` (monotone and tending to `∞`), the literal
     union-bound tail `c̃(K, δ)` diverges to `+∞` for every `δ > 0, v > 0`.
-/

public section

namespace Papers.arxiv_2510_10229

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section Erratum1

private lemma abs_sum_four_ge_twenty (z : ℝ) :
    20 ≤ |0 - z| + |1 - z| + |10 - z| + |11 - z| := by
  have h1 : 11 ≤ |0 - z| + |11 - z| := by
    calc (11 : ℝ) = |(11 - z) - (0 - z)| := by norm_num
      _ ≤ |11 - z| + |0 - z| := abs_sub _ _
      _ = |0 - z| + |11 - z| := add_comm _ _
  have h2 : 9 ≤ |1 - z| + |10 - z| := by
    calc (9 : ℝ) = |(10 - z) - (1 - z)| := by norm_num
      _ ≤ |10 - z| + |1 - z| := abs_sub _ _
      _ = |1 - z| + |10 - z| := add_comm _ _
  linarith

/-- **Erratum 1a**: without pairwise distinctness of `{y_k}_{k=1}^K` (`Function.Injective A.y`),
Theorem `thm:lowerboundapprx` fails (`averageKernelSize A 1 = 1 < 5 ≤ accuracyLimit A.dataset 1`),
even when `A.x k` is injective within every block on a compact interval `M₁ = [0, 11]`. -/
theorem erratum_thm1_requires_distinct_measurements :
    let F : ℝ → ℝ → ℝ := additiveNoiseForward (fun _ ↦ 0)
    let M₁ : Set ℝ := Set.Icc (0 : ℝ) 11
    let E : Set ℝ := {0}
    ∃ A : FeasibleAllocation F M₁ E 2 (fun _ ↦ 2),
      NonInjectiveForward F M₁ E ∧
      ¬ Function.Injective A.y ∧
      (∀ k, Function.Injective (A.x k)) ∧
      averageKernelSize A 1 = 1 ∧
      5 ≤ accuracyLimit A.dataset 1 ∧
      averageKernelSize A 1 < accuracyLimit A.dataset 1 := by
  let F : ℝ → ℝ → ℝ := additiveNoiseForward (fun _ ↦ 0)
  let M₁ : Set ℝ := Set.Icc (0 : ℝ) 11
  let E : Set ℝ := {0}
  let xfn : Fin 2 → Fin 2 → ℝ := fun k n ↦ if k = 0 then (if n = 0 then 0 else 1)
    else (if n = 0 then 10 else 11)
  have hx_mem : ∀ k n : Fin 2, xfn k n ∈ M₁ := fun k n ↦ by
    fin_cases k <;> fin_cases n <;> simp [xfn, M₁]
    norm_num
  let A : FeasibleAllocation F M₁ E 2 (fun _ ↦ 2) :=
    ⟨fun _ ↦ 0, xfn, fun _ _ ↦ 0, hx_mem, fun _ _ ↦ Set.mem_singleton 0,
      fun _ _ ↦ by simp [F]⟩
  have hnoninj : NonInjectiveForward F M₁ E := (nonInjectiveForward_iff_exists F M₁ E).mpr
    ⟨0, ⟨by norm_num, by norm_num⟩, 0, Set.mem_singleton 0,
      1, ⟨by norm_num, by norm_num⟩, 0, Set.mem_singleton 0, by norm_num, by simp [F]⟩
  have hy_not_inj : ¬ Function.Injective A.y := fun h ↦ by
    have h01 : (0 : Fin 2) = 1 := h rfl
    exact absurd h01 (by decide)
  have hx_inj : ∀ k : Fin 2, Function.Injective (A.x k) := fun k i j hij ↦ by
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all [A, xfn]
  have hker : averageKernelSize A 1 = 1 := by
    have hpow := averageKernelSize_rpow_eq A (p := 1) one_pos
    have htot : (A.totalSamples : ℝ) = 4 := by simp [A, FeasibleAllocation.totalSamples_eq]
    have hfilt : Finset.univ.filter (fun q : Fin 2 × Fin 2 ↦ q.1 < q.2) = {(0, 1)} := by decide
    have hx0 : A.x 0 0 = 0 := rfl
    have hx1 : A.x 0 1 = 1 := rfl
    have hx2 : A.x 1 0 = 10 := rfl
    have hx3 : A.x 1 1 = 11 := rfl
    rw [Real.rpow_one] at hpow
    rw [hpow, htot, Fin.sum_univ_two, hfilt]
    simp only [Finset.sum_singleton, Real.rpow_one, Real.dist_eq, hx0, hx1, hx2, hx3]
    norm_num
  have hlim_ge : 5 ≤ accuracyLimit A.dataset 1 := by
    rw [accuracyLimit_apply]
    refine le_csInf ⟨_, fun _ ↦ {0}, fun _ ↦ ⟨Set.singleton_nonempty _,
        Bornology.isBounded_singleton⟩, rfl⟩ ?_
    rintro r ⟨φ, hφ, rfl⟩
    let m0 : Fin A.totalSamples := A.indexEquiv.symm ⟨0, 0⟩
    have hm0_y : (A.dataset m0).2 = 0 := by simp [m0, A]
    rcases hm0_y ▸ (hφ m0).1 with ⟨z, hz⟩
    have hbd : Bornology.IsBounded (φ 0) := hm0_y ▸ (hφ m0).2
    have hpow := empiricalReconError_reindexing A φ (p := 1) one_pos
    rw [Real.rpow_one] at hpow
    have htot : (A.totalSamples : ℝ) = 4 := by simp [A, FeasibleAllocation.totalSamples_eq]
    have hterm : ∀ k n : Fin 2, dist (A.x k n) z ≤
        Metric.hausdorffDist ({A.x k n} : Set ℝ) (φ (A.y k)) := fun k n ↦ by
      have hy0 : A.y k = 0 := rfl
      rw [hy0]; exact dist_le_hausdorffDist_of_mem hbd hz
    have hsum_ge : 20 ≤ ∑ k : Fin 2, ∑ n : Fin 2,
        (Metric.hausdorffDist ({A.x k n} : Set ℝ) (φ (A.y k))) ^ (1 : ℝ) := by
      have hsum_z : 20 ≤ ∑ k : Fin 2, ∑ n : Fin 2, dist (A.x k n) z := by
        have hx00 : A.x 0 0 = 0 := rfl
        have hx01 : A.x 0 1 = 1 := rfl
        have hx10 : A.x 1 0 = 10 := rfl
        have hx11 : A.x 1 1 = 11 := rfl
        simp only [Fin.sum_univ_two, Real.dist_eq, hx00, hx01, hx10, hx11]
        have hsum := abs_sum_four_ge_twenty z
        linarith
      refine hsum_z.trans (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun n _ ↦ ?_)
      simpa only [Real.rpow_one] using hterm k n
    rw [htot] at hpow
    linarith
  exact ⟨A, hnoninj, hy_not_inj, hx_inj, hker, hlim_ge, by linarith⟩

private lemma abs_sum_zero_one_three_four (z : ℝ) :
    6 ≤ |0 - z| + |1 - z| + |3 - z| + |4 - z| := by
  have h1 : 4 ≤ |0 - z| + |4 - z| := by
    calc (4 : ℝ) = |(4 - z) - (0 - z)| := by norm_num
      _ ≤ |4 - z| + |0 - z| := abs_sub _ _
      _ = |0 - z| + |4 - z| := add_comm _ _
  have h2 : 2 ≤ |1 - z| + |3 - z| := by
    calc (2 : ℝ) = |(3 - z) - (1 - z)| := by norm_num
      _ ≤ |3 - z| + |1 - z| := abs_sub _ _
      _ = |1 - z| + |3 - z| := add_comm _ _
  linarith

private lemma abs_sum_zero_one_three_four_eq_six_iff (z : ℝ) :
    |0 - z| + |1 - z| + |3 - z| + |4 - z| ≤ 6 ↔ z ∈ Set.Icc (1 : ℝ) 3 := by
  constructor
  · intro h
    by_contra hmem
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
    rcases hmem with hz1 | hz3
    · have h1 : 4 ≤ |0 - z| + |4 - z| := by
        calc (4 : ℝ) = |(4 - z) - (0 - z)| := by norm_num
          _ ≤ |4 - z| + |0 - z| := abs_sub _ _
          _ = |0 - z| + |4 - z| := add_comm _ _
      have h2 : 2 < |1 - z| + |3 - z| := by
        rw [abs_of_pos (by linarith : 0 < 1 - z), abs_of_pos (by linarith : 0 < 3 - z)]
        linarith
      linarith
    · have h1 : 4 ≤ |0 - z| + |4 - z| := by
        calc (4 : ℝ) = |(4 - z) - (0 - z)| := by norm_num
          _ ≤ |4 - z| + |0 - z| := abs_sub _ _
          _ = |0 - z| + |4 - z| := add_comm _ _
      have h2 : 2 < |1 - z| + |3 - z| := by
        rw [abs_of_neg (by linarith : 1 - z < 0), abs_of_neg (by linarith : 3 - z < 0)]
        linarith
      linarith
  · rintro ⟨hz1, hz3⟩
    rw [abs_of_nonpos (by linarith : 0 - z ≤ 0), abs_of_nonpos (by linarith : 1 - z ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ 3 - z), abs_of_nonneg (by linarith : 0 ≤ 4 - z)]
    linarith

private lemma hausdorffDist_singleton_Icc (x a b : ℝ) (hab : a ≤ b) :
    Metric.hausdorffDist ({x} : Set ℝ) (Set.Icc a b) = max |x - a| |x - b| := by
  have hle : Metric.hausdorffDist ({x} : Set ℝ) (Set.Icc a b) ≤ max |x - a| |x - b| := by
    change (Metric.hausdorffEDist ({x} : Set ℝ) (Set.Icc a b)).toReal ≤ max |x - a| |x - b|
    refine ENNReal.toReal_le_of_le_ofReal (le_trans (abs_nonneg _) (le_max_left _ _)) ?_
    rw [hausdorffEDist_singleton_left (⟨a, le_rfl, hab⟩ : (Set.Icc a b).Nonempty)]
    refine iSup₂_le fun z ⟨haz, hzb⟩ ↦ ?_
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_le]
    have h1 := neg_abs_le (x - b)
    have h2 := le_abs_self (x - a)
    constructor <;> linarith [le_max_left |x - a| |x - b|, le_max_right |x - a| |x - b|]
  have hge : max |x - a| |x - b| ≤ Metric.hausdorffDist ({x} : Set ℝ) (Set.Icc a b) := by
    refine max_le ?_ ?_
    · simpa [Real.dist_eq] using
        dist_le_hausdorffDist_of_mem (Metric.isBounded_Icc a b) (⟨le_rfl, hab⟩ : a ∈ Set.Icc a b)
    · simpa [Real.dist_eq] using
        dist_le_hausdorffDist_of_mem (Metric.isBounded_Icc a b) (⟨hab, le_rfl⟩ : b ∈ Set.Icc a b)
  exact le_antisymm hle hge

/-- **Erratum 1b**: when the block `argmin` set `{z | IsMinOn (fun w ↦ ∑ n, dist (A.x k n) w ^ p)
Set.univ z}` is not a singleton (`Set.Icc 1 3`), the literal full-set map `θ_set` from
`arxivedited.tex:469-471` strictly exceeds `accuracyLimit A.dataset 1` and even
`averageKernelSize A 1` (`3 / 2 < 7 / 3 < 5 / 2`). -/
theorem erratum_thm1_argmin_set_requires_singleton :
    let F : ℝ → ℝ → ℝ := additiveNoiseForward (fun _ ↦ 0)
    let M₁ : Set ℝ := Set.Icc (0 : ℝ) 4
    let E : Set ℝ := {0}
    ∃ A : FeasibleAllocation F M₁ E 1 (fun _ ↦ 4),
      NonInjectiveForward F M₁ E ∧
      Function.Injective A.y ∧
      Function.Injective (A.x 0) ∧
      let θ_set : ℝ → Set ℝ := fun y ↦
        if y = A.y 0 then
          {z : ℝ | IsMinOn (fun w ↦ ∑ n : Fin 4, (dist (A.x 0 n) w) ^ (1 : ℝ)) Set.univ z}
        else {0}
      θ_set (A.y 0) = Set.Icc (1 : ℝ) 3 ∧
      (θ_set (A.y 0)).Nonempty ∧ Bornology.IsBounded (θ_set (A.y 0)) ∧
      ¬ (θ_set (A.y 0)).Subsingleton ∧
      accuracyLimit A.dataset 1 = 3 / 2 ∧
      averageKernelSize A 1 = 7 / 3 ∧
      empiricalReconError A.dataset θ_set 1 = 5 / 2 ∧
      accuracyLimit A.dataset 1 < empiricalReconError A.dataset θ_set 1 ∧
      averageKernelSize A 1 < empiricalReconError A.dataset θ_set 1 := by
  let F : ℝ → ℝ → ℝ := additiveNoiseForward (fun _ ↦ 0)
  let M₁ : Set ℝ := Set.Icc (0 : ℝ) 4
  let E : Set ℝ := {0}
  let x0 : Fin 4 → ℝ := ![0, 1, 3, 4]
  have hx_mem : ∀ k : Fin 1, ∀ n : Fin 4, x0 n ∈ M₁ := fun _ n ↦ by
    fin_cases n <;> simp [x0, M₁]
    norm_num
  let A : FeasibleAllocation F M₁ E 1 (fun _ ↦ 4) :=
    ⟨fun _ ↦ 0, fun _ ↦ x0, fun _ _ ↦ 0, hx_mem, fun _ _ ↦ Set.mem_singleton 0,
      fun _ _ ↦ by simp [F]⟩
  have hnoninj : NonInjectiveForward F M₁ E := (nonInjectiveForward_iff_exists F M₁ E).mpr
    ⟨0, ⟨by norm_num, by norm_num⟩, 0, Set.mem_singleton 0,
      1, ⟨by norm_num, by norm_num⟩, 0, Set.mem_singleton 0, by norm_num; simp [F]⟩
  have hy_inj : Function.Injective A.y := fun i j _ ↦ Subsingleton.elim i j
  have hx_inj : Function.Injective (A.x 0) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [A, x0]
  let θ_set : ℝ → Set ℝ := fun y ↦
    if y = A.y 0 then
      {z : ℝ | IsMinOn (fun w ↦ ∑ n : Fin 4, (dist (A.x 0 n) w) ^ (1 : ℝ)) Set.univ z}
    else {0}
  have hobj_eq : ∀ w : ℝ, ∑ n : Fin 4, (dist (A.x 0 n) w) ^ (1 : ℝ) =
      |0 - w| + |1 - w| + |3 - w| + |4 - w| := fun w ↦ by
    simp only [Fin.sum_univ_four, A, x0, Real.rpow_one, Real.dist_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  have hθ_eq : θ_set (A.y 0) = Set.Icc (1 : ℝ) 3 := by
    simp only [θ_set, ↓reduceIte]; ext z
    simp only [Set.mem_ofPred_eq, isMinOn_univ_iff, hobj_eq]
    constructor
    · intro hz
      have h2 := hz 2
      have hval : |0 - (2 : ℝ)| + |1 - 2| + |3 - 2| + |4 - 2| = 6 := by norm_num
      exact (abs_sum_zero_one_three_four_eq_six_iff z).mp (h2.trans_eq hval)
    · intro hz w
      have hle : |0 - z| + |1 - z| + |3 - z| + |4 - z| ≤ 6 :=
        (abs_sum_zero_one_three_four_eq_six_iff z).mpr hz
      exact hle.trans (abs_sum_zero_one_three_four w)
  have hθ_ne : (θ_set (A.y 0)).Nonempty := by rw [hθ_eq]; exact ⟨1, by norm_num⟩
  have hθ_bd : Bornology.IsBounded (θ_set (A.y 0)) := by
    rw [hθ_eq]; exact Metric.isBounded_Icc 1 3
  have hθ_not_sub : ¬ (θ_set (A.y 0)).Subsingleton := by
    rw [hθ_eq]; intro h
    have h13 := h (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ Set.Icc 1 3)
      (⟨by norm_num, by norm_num⟩ : (3 : ℝ) ∈ Set.Icc 1 3)
    norm_num at h13
  have hlim : accuracyLimit A.dataset 1 = 3 / 2 := by
    let ψ : ℝ → ℝ := fun _ ↦ 2
    have hψ_err : empiricalReconError A.dataset (fun y ↦ {ψ y}) 1 = 3 / 2 := by
      have hpow := empiricalReconError_reindexing A (fun y ↦ {ψ y}) (p := 1) one_pos
      have htot : (A.totalSamples : ℝ) = 4 := by simp [A, FeasibleAllocation.totalSamples_eq]
      rw [Real.rpow_one] at hpow
      rw [hpow, htot, Fin.sum_univ_one]
      simp only [Metric.hausdorffDist_singleton, Real.rpow_one, Fin.sum_univ_four, A, x0, ψ,
        Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hle : accuracyLimit A.dataset 1 ≤ 3 / 2 :=
      hψ_err ▸ accuracyLimit_le_empiricalReconError A.dataset (fun y ↦ {ψ y}) 1
        (fun _ ↦ ⟨Set.singleton_nonempty _, Bornology.isBounded_singleton⟩)
    have hge : 3 / 2 ≤ accuracyLimit A.dataset 1 := by
      rw [accuracyLimit_apply]
      refine le_csInf ⟨_, fun _ ↦ {0}, fun _ ↦ ⟨Set.singleton_nonempty _,
          Bornology.isBounded_singleton⟩, rfl⟩ ?_
      rintro r ⟨φ, hφ, rfl⟩
      let m0 : Fin A.totalSamples := A.indexEquiv.symm ⟨0, 0⟩
      have hm0_y : (A.dataset m0).2 = A.y 0 := by simp [m0]
      rcases hm0_y ▸ (hφ m0).1 with ⟨z, hz⟩
      have hbd : Bornology.IsBounded (φ (A.y 0)) := hm0_y ▸ (hφ m0).2
      have hpow := empiricalReconError_reindexing A φ (p := 1) one_pos
      have htot : (A.totalSamples : ℝ) = 4 := by simp [A, FeasibleAllocation.totalSamples_eq]
      rw [Real.rpow_one] at hpow
      rw [hpow, htot, Fin.sum_univ_one]
      have hsum_ge : 6 ≤ ∑ n : Fin 4,
          (Metric.hausdorffDist ({A.x 0 n} : Set ℝ) (φ (A.y 0))) ^ (1 : ℝ) := by
        have h1 : 6 ≤ ∑ n : Fin 4, dist (A.x 0 n) z := by
          simp only [Fin.sum_univ_four, A, x0, Real.dist_eq, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          exact abs_sum_zero_one_three_four z
        exact h1.trans (Finset.sum_le_sum fun n _ ↦ by
          simpa only [Real.rpow_one] using dist_le_hausdorffDist_of_mem hbd hz)
      linarith
    exact le_antisymm hle hge
  have hker : averageKernelSize A 1 = 7 / 3 := by
    have hpow := averageKernelSize_rpow_eq A (p := 1) one_pos
    have htot : (A.totalSamples : ℝ) = 4 := by simp [A, FeasibleAllocation.totalSamples_eq]
    have hfilt : Finset.univ.filter (fun q : Fin 4 × Fin 4 ↦ q.1 < q.2) =
        {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
    have hx00 : A.x 0 0 = 0 := rfl
    have hx01 : A.x 0 1 = 1 := rfl
    have hx02 : A.x 0 2 = 3 := rfl
    have hx03 : A.x 0 3 = 4 := rfl
    rw [Real.rpow_one] at hpow
    rw [hpow, htot, Fin.sum_univ_one, hfilt]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Real.rpow_one, Real.dist_eq, hx00, hx01, hx02, hx03]
    norm_num
  have herr_set : empiricalReconError A.dataset θ_set 1 = 5 / 2 := by
    have hpow := empiricalReconError_reindexing A θ_set (p := 1) one_pos
    have htot : (A.totalSamples : ℝ) = 4 := by simp [A, FeasibleAllocation.totalSamples_eq]
    rw [Real.rpow_one] at hpow
    rw [hpow, htot, Fin.sum_univ_one]
    simp only [hθ_eq, Real.rpow_one, Fin.sum_univ_four, A, x0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val,
      hausdorffDist_singleton_Icc _ 1 3 (by norm_num : (1 : ℝ) ≤ 3)]
    norm_num
  exact ⟨A, hnoninj, hy_inj, hx_inj, hθ_eq, hθ_ne, hθ_bd, hθ_not_sub, hlim, hker,
    herr_set, by linarith, by linarith⟩

end Erratum1

section Erratum2

/-- **Erratum 2**: on a compact Section-5 setup (`M₁ = [0, 1]`, `E = {0}`, `F(x, e) = 0`,
`μ = (volume|_{[0,1]}) × δ_0`, `p = 2`, `v_max = 1`) with `K = 4`, `N₀ = 7`, `δ = 1`, and
`η = 4 e^{-2} ∈ (0, 1)`, BOTH literal sample-complexity inequalities at `arxivedited.tex:1622-1626`
hold, yet the paper's union-bound failure probability `c(K, δ)` strictly exceeds `η` (and
`⌊N₀/2⌋` fails the repaired threshold `arxivedited.tex:1990-1993`). -/
theorem erratum_sampleComplexity_missing_half :
    let M₁ : Set ℝ := Set.Icc (0 : ℝ) 1
    let E : Set ℝ := {0}
    let F : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let μ : Measure (ℝ × ℝ) := (volume.restrict M₁).prod (Measure.dirac 0)
    let p : ℝ := 2
    let v_max := maxFiberPairDistPow F M₁ E p
    let δ : ℝ := 1
    let η : ℝ := 4 * Real.exp (-2)
    let K : ℕ := 4
    let N₀ : ℕ := 7
    IsCompact M₁ ∧ MeasurableSet E ∧ Measurable ((M₁ ×ˢ E).domRestrict (Function.uncurry F)) ∧
      IsFiniteMeasure μ ∧ μ (M₁ ×ˢ E)ᶜ = 0 ∧ 0 < μ (M₁ ×ˢ E) ∧
      v_max = 1 ∧ 0 < δ ∧ 0 < η ∧ η < 1 ∧ 0 < K ∧ 2 ≤ N₀ ∧
      (2 * v_max ^ 2 / δ ^ 2) * Real.log (4 / η) ≤ (K : ℝ) ∧
      (2 * v_max ^ 2 / δ ^ 2) * Real.log (4 * (K : ℝ) / η) ≤ (N₀ : ℝ) ∧
      ((N₀ / 2 : ℕ) : ℝ) < (2 * v_max ^ 2 / δ ^ 2) * Real.log (4 * (K : ℝ) / η) ∧
      η < 2 * (K : ℝ) * Real.exp (-((N₀ / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * v_max ^ 2)) +
        2 * Real.exp (-(K : ℝ) * δ ^ 2 / (2 * v_max ^ 2)) := by
  intro M₁ E F μ p v_max δ η K N₀
  have hM₁ : IsCompact M₁ := isCompact_Icc
  have hE : MeasurableSet E := measurableSet_singleton 0
  have hF : Measurable ((M₁ ×ˢ E).domRestrict (Function.uncurry F)) := measurable_const
  have hvol1 : volume M₁ = 1 := by
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, hvol1, measure_univ,
      one_mul]
    exact ENNReal.one_lt_top
  have hsupp : μ (M₁ ×ˢ E)ᶜ = 0 := by
    have hc : (M₁ ×ˢ E)ᶜ = (M₁ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Eᶜ) := by
      ext ⟨x, z⟩; simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_union, Set.mem_univ,
        and_true, true_and, not_and_or]
    rw [hc, measure_union_null_iff, Measure.prod_prod, Measure.prod_prod]
    refine ⟨?_, ?_⟩
    · rw [Measure.restrict_apply hM₁.isClosed.measurableSet.compl, Set.compl_inter_self,
        measure_empty, zero_mul]
    · rw [Measure.dirac_apply' 0 hE.compl,
        Set.indicator_of_notMem (show (0 : ℝ) ∉ Eᶜ by simp [E]), mul_zero]
  have hpos : 0 < μ (M₁ ×ˢ E) := by
    rw [Measure.prod_prod, Measure.restrict_apply hM₁.isClosed.measurableSet, Set.inter_self,
      hvol1, Measure.dirac_apply_of_mem (Set.mem_singleton 0), one_mul]
    exact zero_lt_one
  have hvmax : v_max = 1 := by
    change maxFiberPairDistPow F M₁ E p = 1
    refine le_antisymm ?_ ?_
    · rw [maxFiberPairDistPow_def]
      refine Real.sSup_le ?_ ?_
      · rintro _ ⟨_, _, x₁, hx₁, x₂, hx₂, rfl⟩
        have h1 : x₁ ∈ M₁ := feasibleSet_subset F M₁ E _ hx₁
        have h2 : x₂ ∈ M₁ := feasibleSet_subset F M₁ E _ hx₂
        have hd : dist x₁ x₂ ≤ 1 := by
          rw [Real.dist_eq, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        calc (dist x₁ x₂) ^ (2 : ℝ) ≤ 1 ^ (2 : ℝ) := Real.rpow_le_rpow dist_nonneg hd (by norm_num)
          _ = 1 := by norm_num
      · exact zero_le_one
    · have hle := dist_rpow_le_maxFiberPairDistPow (F := F) hM₁ (by norm_num : (0 : ℝ) ≤ 2)
        (y := (0 : ℝ)) (mem_measurementImage_iff.mpr ⟨0, ⟨le_rfl, zero_le_one⟩, 0,
          Set.mem_singleton 0, rfl⟩)
        (mem_feasibleSet_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, 0, Set.mem_singleton 0, rfl⟩)
        (mem_feasibleSet_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, 0, Set.mem_singleton 0, rfl⟩)
      have hd1 : (dist (0 : ℝ) 1) ^ (2 : ℝ) = 1 := by simp [Real.dist_eq]
      exact hd1 ▸ hle
  have hη_pos : 0 < η := by positivity
  have hη_lt : η < 1 := by
    have h4lt : (4 : ℝ) < Real.exp 2 := by
      have h2gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ < Real.exp 1 * Real.exp 1 := mul_lt_mul' h2gt.le h2gt (by norm_num) (Real.exp_pos 1)
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have h4 : η = 4 / Real.exp 2 := by simp only [η, Real.exp_neg, div_eq_mul_inv]
    rw [h4, div_lt_one (Real.exp_pos 2)]; exact h4lt
  have hlogK : (2 * v_max ^ 2 / δ ^ 2) * Real.log (4 / η) ≤ (K : ℝ) := by
    rw [hvmax]
    have hdiv : 4 / η = Real.exp 2 := by
      dsimp only [η]; rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, neg_neg]; ring
    rw [hdiv, Real.log_exp]; norm_num [δ, K]
  have hlogN : (2 * v_max ^ 2 / δ ^ 2) * Real.log (4 * (K : ℝ) / η) ≤ (N₀ : ℝ) := by
    rw [hvmax]
    have hdiv : 4 * (K : ℝ) / η = Real.exp 2 * 4 := by
      dsimp only [η, K]; rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, neg_neg]; ring
    have hlog4 : Real.log 4 < 3 / 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9]
    rw [hdiv, Real.log_mul (Real.exp_pos 2).ne' (by norm_num), Real.log_exp]
    dsimp only [δ, N₀]; linarith
  have hlogN_fail : ((N₀ / 2 : ℕ) : ℝ) < (2 * v_max ^ 2 / δ ^ 2) * Real.log (4 * (K : ℝ) / η) := by
    rw [hvmax]
    have hdiv : 4 * (K : ℝ) / η = Real.exp 2 * 4 := by
      dsimp only [η, K]; rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, neg_neg]; ring
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    rw [hdiv, Real.log_mul (Real.exp_pos 2).ne' (by norm_num), Real.log_exp]
    dsimp only [δ, N₀]; norm_num; linarith
  have hη_fail : η < 2 * (K : ℝ) * Real.exp (-((N₀ / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * v_max ^ 2)) +
      2 * Real.exp (-(K : ℝ) * δ ^ 2 / (2 * v_max ^ 2)) := by
    rw [hvmax]
    have hexp_ge : Real.exp (-2 : ℝ) < Real.exp (-((7 / 2 : ℕ) : ℝ) * 1 ^ 2 / (2 * 1 ^ 2)) := by
      apply Real.exp_lt_exp.mpr; norm_num
    have hKterm : 0 < 2 * Real.exp (-(4 : ℝ) * 1 ^ 2 / (2 * 1 ^ 2)) := by positivity
    have h8lt :
        4 * Real.exp (-2) < 2 * 4 * Real.exp (-((7 / 2 : ℕ) : ℝ) * 1 ^ 2 / (2 * 1 ^ 2)) := by
      linarith
    dsimp only [η, K, N₀, δ]; linarith
  exact ⟨hM₁, hE, hF, hμ_fin, hsupp, hpos, hvmax, by norm_num, hη_pos, hη_lt, by norm_num,
    by norm_num, hlogK, hlogN, hlogN_fail, hη_fail⟩

end Erratum2

section Erratum3

/-- **Erratum 3**: choosing `N_slow K = 2 * Nat.sqrt (Nat.log 2 K)` yields a monotone sequence
tending to `∞` (satisfying `arxivedited.tex:1612, 1965`), yet the union-bound tail `c̃(K, δ)`
from `arxivedited.tex:1963` diverges to `+∞` for every `δ > 0, v > 0`, showing why `N(K)/log K → ∞`
is necessary for the union-bound argument (whereas block independence requires only `N(K) ≥ 2`). -/
theorem erratum_unionBound_requires_superlogarithmic_inner_samples :
    let N_slow : ℕ → ℕ := fun K ↦ 2 * Nat.sqrt (Nat.log 2 K)
    Monotone N_slow ∧
      Filter.Tendsto N_slow Filter.atTop Filter.atTop ∧
      ∀ {δ v : ℝ}, 0 < δ → 0 < v →
        Filter.Tendsto (fun K : ℕ ↦
          2 * (K : ℝ) * Real.exp (-((N_slow K / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * v ^ 2)) +
            2 * Real.exp (-(K : ℝ) * δ ^ 2 / (2 * v ^ 2)))
          Filter.atTop Filter.atTop := by
  intro N_slow
  refine ⟨fun a b hab ↦ Nat.mul_le_mul_left 2 (Nat.sqrt_le_sqrt (Nat.log_mono_right hab)),
    ?_, fun {δ v} hδ hv ↦ ?_⟩
  · rw [Filter.tendsto_atTop_atTop]; intro b
    refine ⟨2 ^ (b * b), fun K hK ↦ ?_⟩
    have hlog : b * b ≤ Nat.log 2 K := (Nat.le_log_iff_pow_le (by norm_num)
      (Nat.lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hK).ne').mpr hK
    have hsqrt : b ≤ Nat.sqrt (Nat.log 2 K) := by
      have := Nat.sqrt_le_sqrt hlog; rwa [Nat.sqrt_eq] at this
    dsimp only [N_slow]; omega
  · have h_log2 : ∀ᶠ K : ℕ in Filter.atTop, Real.log (2 : ℝ) * ((N_slow K / 2 : ℕ) ^ 2 : ℝ) ≤
        Real.log (K : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with K hK
      have hpow : (2 : ℝ) ^ (Nat.log 2 K) ≤ (K : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : K ≠ 0)
      have hsqrt_le : ((N_slow K / 2 : ℕ) ^ 2 : ℝ) ≤ (Nat.log 2 K : ℝ) := by
        have : (N_slow K / 2) ^ 2 ≤ Nat.log 2 K := by
          dsimp only [N_slow]; rw [Nat.mul_div_right _ (by norm_num)]; exact Nat.sqrt_le' _
        exact_mod_cast this
      calc Real.log 2 * ((N_slow K / 2 : ℕ) ^ 2 : ℝ)
          ≤ Real.log 2 * (Nat.log 2 K : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_le (Real.log_pos (by norm_num)).le
        _ = (Nat.log 2 K : ℝ) * Real.log 2 := mul_comm _ _
        _ = Real.log ((2 : ℝ) ^ (Nat.log 2 K)) := by rw [Real.log_pow]
        _ ≤ Real.log (K : ℝ) := Real.log_le_log (by positivity) hpow
    have hc_tend : Filter.Tendsto (fun K : ℕ ↦ (N_slow K / 2 : ℕ)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]; intro b
      refine ⟨2 ^ (b * b), fun K hK ↦ ?_⟩
      have hlog : b * b ≤ Nat.log 2 K := (Nat.le_log_iff_pow_le (by norm_num)
        (Nat.lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hK).ne').mpr hK
      have hsqrt : b ≤ Nat.sqrt (Nat.log 2 K) := by
        have := Nat.sqrt_le_sqrt hlog; rwa [Nat.sqrt_eq] at this
      dsimp only [N_slow]; omega
    let c := δ ^ 2 / (2 * v ^ 2); have hc_pos : 0 < c := by positivity
    have h_quad : Filter.Tendsto
        (fun n : ℕ ↦ 2 * Real.exp (Real.log 2 * (n : ℝ) ^ 2 - (n : ℝ) * c))
        Filter.atTop Filter.atTop := by
      have hlin : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.log 2 * (n : ℝ) - c))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
          ((tendsto_natCast_atTop_atTop.const_mul_atTop (Real.log_pos (by norm_num))).atTop_add
            tendsto_const_nhds)
      have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (Real.log 2 * (n : ℝ) ^ 2 - (n : ℝ) * c))
          Filter.atTop Filter.atTop :=
        Real.tendsto_exp_atTop.comp (hlin.congr fun n ↦ by ring)
      exact hexp.const_mul_atTop (by norm_num)
    have hmain : Filter.Tendsto (fun K : ℕ ↦
        2 * (K : ℝ) * Real.exp (-((N_slow K / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * v ^ 2)))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (h_quad.comp hc_tend)
      filter_upwards [Filter.eventually_ge_atTop 2, h_log2] with K hK hlogK
      have hK_pos : (0 : ℝ) < K := by positivity
      have hexp_K : Real.exp (Real.log 2 * ((N_slow K / 2 : ℕ) : ℝ) ^ 2) ≤ (K : ℝ) := by
        have : Real.exp (Real.log (K : ℝ)) = (K : ℝ) := Real.exp_log hK_pos
        exact this ▸ Real.exp_le_exp.mpr hlogK
      calc 2 * Real.exp (Real.log 2 * ((N_slow K / 2 : ℕ) : ℝ) ^ 2 -
              ((N_slow K / 2 : ℕ) : ℝ) * c)
          = 2 * (Real.exp (Real.log 2 * ((N_slow K / 2 : ℕ) : ℝ) ^ 2) *
              Real.exp (-((N_slow K / 2 : ℕ) : ℝ) * c)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ 2 * ((K : ℝ) * Real.exp (-((N_slow K / 2 : ℕ) : ℝ) * c)) := by
            gcongr
        _ = 2 * (K : ℝ) * Real.exp (-((N_slow K / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * v ^ 2)) := by
            dsimp only [c]; ring_nf
    exact Filter.tendsto_atTop_mono (fun K ↦ le_add_of_nonneg_right (by positivity)) hmain

end Erratum3

end Papers.arxiv_2510_10229
