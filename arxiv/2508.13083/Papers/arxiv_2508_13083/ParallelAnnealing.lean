module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Z. Sobel, "Congested Clique Counting
   for Local Gibbs Distributions", arXiv:2508.13083, https://arxiv.org/abs/2508.13083. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.StatisticalDistance.Product
public import Papers.arxiv_2508_13083.GibbsDefs
import CslibFrontier.Probability.PMF.Chebyshev
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product.Estimator
import CslibFrontier.Probability.StatisticalDistance.Coupling
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Adaptive Parallel Simulated Annealing (Counting from Sampling)

This module proves Theorem 3 (`simulatedAnnealingTheorem`, Section 2.4, lines 151–153) and the
sampling-precision coupling lemma (Section 3.1.1, line 229) of Joshua Z. Sobel,
*Congested Clique Counting for Local Gibbs Distributions* (`arXiv:2508.13083`), unconditionally
under standard Lean axioms.

Given a `GibbsModel` with state space `|𝒮| ≤ A ^ n` and integer Hamiltonian `H : 𝒮 → {0, ..., h}`,
and inverse temperatures `0 ≤ β₁ < β₂`, we construct a fully precomputable (non-adaptive) cooling
schedule `scheduleTemp n h A β₁ β₂ : Fin (scheduleLen n h A + 1) → ℝ` lying in `[β₁, β₂]` whose
length `L = scheduleLen n h A = O(n log A · log(h · n log A))` depends solely on `n, h, A`.
Using Huber's paired product estimator `(W̄, V̄)` averaged over `M = ⌈2048 / ε²⌉` independent trials
(consuming `2 · L · M = Õ(n / ε²)` samples and reading only their Hamiltonians `H(σ)`):

* Exact Gibbs samples estimate `Z(β₂) / Z(β₁)` within multiplicative error `ε` with probability
  at least `7 / 8`.
* Approximate samples within total-variation distance `δ ≤ 1 / (16 · L · M)` of the exact Gibbs
  distributions estimate `Z(β₂) / Z(β₁)` within multiplicative error `ε` with probability at least
  `3 / 4` (Section 3.1.1).

## Main definitions

* `Papers.arxiv_2508_13083.scheduleLen`, `Papers.arxiv_2508_13083.scheduleTemp`:
  non-adaptive geometric cooling schedule depending only on `n, h, A` (and clamped to `[β₁, β₂]`).
* `Papers.arxiv_2508_13083.annealingTrials`: number of independent paired-product repetitions
  `⌈2048 / ε²⌉`.
* `Papers.arxiv_2508_13083.pairedProductRatio`: estimator computed solely from sample
  Hamiltonians.

## Main results

* `Papers.arxiv_2508_13083.scheduleLen_le`: `L = O(n log A · log(h · n log A))` bound.
* `Papers.arxiv_2508_13083.simulatedAnnealingTheorem`: exact-sample `7 / 8`-probability
  `ε`-multiplicative approximation of `Z(β₂) / Z(β₁)`.
* `Papers.arxiv_2508_13083.simulatedAnnealingTheorem_approx`: approximate-sample `3 / 4`-
  probability `ε`-multiplicative approximation of `Z(β₂) / Z(β₁)` when each sample has
  statistical distance at most `1 / (16 · L · M)`.
-/

public section

open scoped ENNReal
open Cslib.Probability.PMF

namespace Papers.arxiv_2508_13083

/-! ### Non-Adaptive Geometric Cooling Schedule -/

/-- Upper scale `K = max(1, n · log(max(A, 2)))` bounding `log |𝒮|` when `|𝒮| ≤ A ^ n`. -/
noncomputable def logStateScale (n A : ℕ) : ℝ :=
  max 1 ((n : ℝ) * Real.log (max (A : ℝ) 2))

theorem one_le_logStateScale (n A : ℕ) : 1 ≤ logStateScale n A :=
  le_max_left _ _

theorem logStateScale_pos (n A : ℕ) : 0 < logStateScale n A :=
  lt_of_lt_of_le zero_lt_one (one_le_logStateScale n A)

/-- Lower temperature pivot `B_min = 1 / (2 · max(h, 1))`. -/
noncomputable def scheduleBMin (h : ℕ) : ℝ :=
  1 / (2 * (max h 1 : ℕ))

theorem scheduleBMin_pos (h : ℕ) : 0 < scheduleBMin h := by
  unfold scheduleBMin
  have h1 : (1 : ℝ) ≤ (max h 1 : ℕ) := by exact_mod_cast le_max_right h 1
  positivity

/-- Upper temperature pivot `B_max = max(B_min, log 2 + logStateScale n A)`. -/
noncomputable def scheduleBMax (n h A : ℕ) : ℝ :=
  max (scheduleBMin h) (Real.log 2 + logStateScale n A)

theorem scheduleBMin_le_scheduleBMax (n h A : ℕ) : scheduleBMin h ≤ scheduleBMax n h A :=
  le_max_left _ _

theorem scheduleBMax_pos (n h A : ℕ) : 0 < scheduleBMax n h A :=
  lt_of_lt_of_le (scheduleBMin_pos h) (scheduleBMin_le_scheduleBMax n h A)

/-- Geometric step ratio parameter `γ = 1 / (2 · logStateScale n A) ∈ (0, 1 / 2]`. -/
noncomputable def scheduleGamma (n A : ℕ) : ℝ :=
  1 / (2 * logStateScale n A)

theorem scheduleGamma_pos (n A : ℕ) : 0 < scheduleGamma n A := by
  unfold scheduleGamma
  have := logStateScale_pos n A
  positivity

theorem scheduleGamma_le_half (n A : ℕ) : scheduleGamma n A ≤ 1 / 2 := by
  unfold scheduleGamma
  have h1 : 1 ≤ logStateScale n A := one_le_logStateScale n A
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Number of geometric intermediate steps between `B_min` and `B_max`. -/
noncomputable def geomSteps (n h A : ℕ) : ℕ :=
  ⌈Real.log (scheduleBMax n h A / scheduleBMin h) / Real.log (1 + scheduleGamma n A)⌉₊

/-- Total number of cooling intervals `L = geomSteps n h A + 2`, depending only on `n, h, A`. -/
noncomputable def scheduleLen (n h A : ℕ) : ℕ :=
  geomSteps n h A + 2

/-- Clamped non-adaptive cooling temperatures `t_0 ≤ t_1 ≤ ... ≤ t_L` in `[β₁, β₂]`. -/
noncomputable def scheduleTemp (n h A : ℕ) (β₁ β₂ : ℝ) (i : Fin (scheduleLen n h A + 1)) : ℝ :=
  if i.1 = 0 then
    β₁
  else if i.1 = scheduleLen n h A then
    β₂
  else
    min β₂ (max β₁ (scheduleBMin h * (1 + scheduleGamma n A) ^ (i.1 - 1)))

/-- Midpoint temperature `(t_i + t_{i+1}) / 2` of interval `i`. -/
noncomputable def scheduleMid (n h A : ℕ) (β₁ β₂ : ℝ) (i : Fin (scheduleLen n h A)) : ℝ :=
  (scheduleTemp n h A β₁ β₂ i.castSucc + scheduleTemp n h A β₁ β₂ i.succ) / 2

/-- Number of independent paired-product estimator repetitions for multiplicative error `ε`. -/
noncomputable def annealingTrials (ε : ℝ) : ℕ :=
  ⌈2048 / ε ^ 2⌉₊

/-- Total number of Gibbs samples `2 · L · M` consumed by the parallel annealing estimator. -/
noncomputable def annealingSampleCount (n h A : ℕ) (ε : ℝ) : ℕ :=
  2 * scheduleLen n h A * annealingTrials ε

theorem scheduleTemp_zero (n h A : ℕ) (β₁ β₂ : ℝ) :
    scheduleTemp n h A β₁ β₂ 0 = β₁ := by
  simp [scheduleTemp]

theorem scheduleTemp_last (n h A : ℕ) (β₁ β₂ : ℝ) :
    scheduleTemp n h A β₁ β₂ (Fin.last (scheduleLen n h A)) = β₂ := by
  unfold scheduleTemp
  have hne : scheduleLen n h A ≠ 0 := by unfold scheduleLen; omega
  simp [hne]

theorem scheduleTemp_mem_Icc (n h A : ℕ) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (i : Fin (scheduleLen n h A + 1)) :
    scheduleTemp n h A β₁ β₂ i ∈ Set.Icc β₁ β₂ := by
  unfold scheduleTemp
  split_ifs
  · exact ⟨le_rfl, hβ⟩
  · exact ⟨hβ, le_rfl⟩
  · exact ⟨le_min hβ (le_max_left _ _), min_le_left _ _⟩

theorem scheduleTemp_mono (n h A : ℕ) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    Monotone (scheduleTemp n h A β₁ β₂) := by
  intro i j hij
  have hmemi := scheduleTemp_mem_Icc n h A hβ i
  have hmemj := scheduleTemp_mem_Icc n h A hβ j
  unfold scheduleTemp
  split_ifs with hi0 hiL hj0 hjL
  · exact le_rfl
  · exact hβ
  · exact le_min hβ (le_max_left _ _)
  · omega
  · exact le_rfl
  · exact absurd hjL (by omega)
  · omega
  · exact min_le_left _ _
  · have hpow : (1 + scheduleGamma n A) ^ (i.1 - 1) ≤ (1 + scheduleGamma n A) ^ (j.1 - 1) := by
      refine pow_le_pow_right₀ (by linarith [scheduleGamma_pos n A]) (by omega)
    have hmul : scheduleBMin h * (1 + scheduleGamma n A) ^ (i.1 - 1) ≤
        scheduleBMin h * (1 + scheduleGamma n A) ^ (j.1 - 1) :=
      mul_le_mul_of_nonneg_left hpow (scheduleBMin_pos h).le
    exact min_le_min_left β₂ (max_le_max_left β₁ hmul)

/-- Explicit polylogarithmic bound on the number of cooling schedule intervals `L`:
`L ≤ 3 + 4 · logStateScale n A · log(scheduleBMax n h A / scheduleBMin h)`. -/
theorem scheduleLen_le (n h A : ℕ) :
    (scheduleLen n h A : ℝ) ≤
      3 + 4 * logStateScale n A * Real.log (scheduleBMax n h A / scheduleBMin h) := by
  have hγpos : 0 < scheduleGamma n A := scheduleGamma_pos n A
  have hγhalf : scheduleGamma n A ≤ 1 / 2 := scheduleGamma_le_half n A
  have hlog_ge : scheduleGamma n A / 2 ≤ Real.log (1 + scheduleGamma n A) := by
    have h1 := Real.le_log_one_add_of_nonneg hγpos.le
    have h2 : scheduleGamma n A / 2 ≤ 2 * scheduleGamma n A / (scheduleGamma n A + 2) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    exact h2.trans h1
  have hlog_pos : 0 < Real.log (1 + scheduleGamma n A) := lt_of_lt_of_le (by positivity) hlog_ge
  have hnum_nonneg : 0 ≤ Real.log (scheduleBMax n h A / scheduleBMin h) := by
    refine Real.log_nonneg ?_
    rw [one_le_div (scheduleBMin_pos h)]
    exact scheduleBMin_le_scheduleBMax n h A
  have hceil :
      (geomSteps n h A : ℝ) ≤
        Real.log (scheduleBMax n h A / scheduleBMin h) / Real.log (1 + scheduleGamma n A) + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hnum_nonneg hlog_pos.le)).le
  have hdiv :
      Real.log (scheduleBMax n h A / scheduleBMin h) / Real.log (1 + scheduleGamma n A) ≤
        4 * logStateScale n A * Real.log (scheduleBMax n h A / scheduleBMin h) := by
    have hinv : (Real.log (1 + scheduleGamma n A))⁻¹ ≤ 4 * logStateScale n A := by
      rw [inv_le_iff_one_le_mul₀ hlog_pos]
      have hKpos := logStateScale_pos n A
      calc
        (1 : ℝ) = 4 * logStateScale n A * (scheduleGamma n A / 2) := by
          unfold scheduleGamma
          field_simp
          ring
        _ ≤ 4 * logStateScale n A * Real.log (1 + scheduleGamma n A) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    rw [div_eq_mul_inv, mul_comm (4 * logStateScale n A)]
    exact mul_le_mul_of_nonneg_left hinv hnum_nonneg
  unfold scheduleLen
  push_cast
  linarith

theorem two_le_scheduleLen (n h A : ℕ) : 2 ≤ scheduleLen n h A := by
  unfold scheduleLen
  omega

theorem one_le_annealingTrials {ε : ℝ} (hε : 0 < ε) : 1 ≤ annealingTrials ε := by
  unfold annealingTrials
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'

theorem annealingTrials_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (annealingTrials ε : ℝ) ≤ 2049 / ε ^ 2 := by
  unfold annealingTrials
  have h1 : (⌈2048 / ε ^ 2⌉₊ : ℝ) ≤ 2048 / ε ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hsq : ε ^ 2 ≤ 1 := by nlinarith
  have h2 : (1 : ℝ) ≤ 1 / ε ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hε)]; linarith
  have h3 : 2048 / ε ^ 2 + 1 / ε ^ 2 = 2049 / ε ^ 2 := by ring
  linarith

theorem annealingSampleCount_eq_mul (n h A : ℕ) (ε : ℝ) :
    annealingSampleCount n h A ε = 2 * scheduleLen n h A * annealingTrials ε := by
  rfl

theorem annealingSampleCount_pos (n h A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < annealingSampleCount n h A ε := by
  rw [annealingSampleCount_eq_mul]
  have hL : 2 ≤ scheduleLen n h A := two_le_scheduleLen n h A
  have hK : 1 ≤ annealingTrials ε := one_le_annealingTrials hε
  positivity

/-- Explicit polylogarithmic bound on the cooling schedule length `L` in terms of `n, h, A`:
`L ≤ 19 * n * (log (max n 2 * max h 1 * max A 2))^2` for all `n ≥ 1`. -/
theorem scheduleLen_le_log_sq {n : ℕ} (hn : 1 ≤ n) (h A : ℕ) :
    (scheduleLen n h A : ℝ) ≤
      19 * (n : ℝ) * (Real.log ((max n 2 : ℝ) * (max h 1 : ℝ) * (max A 2 : ℝ))) ^ 2 := by
  set M : ℝ := (max n 2 : ℝ) * (max h 1 : ℝ) * (max A 2 : ℝ)
  have hn2 : (2 : ℝ) ≤ (max n 2 : ℝ) := by exact_mod_cast le_max_right n 2
  have hh1 : (1 : ℝ) ≤ (max h 1 : ℝ) := by exact_mod_cast le_max_right h 1
  have hA2 : (2 : ℝ) ≤ (max A 2 : ℝ) := by exact_mod_cast le_max_right A 2
  have hnM : (n : ℝ) ≤ M := by
    have hnle : (n : ℝ) ≤ (max n 2 : ℝ) := by exact_mod_cast le_max_left n 2
    have h1 : (1 : ℝ) ≤ (max h 1 : ℝ) * (max A 2 : ℝ) := by nlinarith
    have hM_eq : M = (max n 2 : ℝ) * ((max h 1 : ℝ) * (max A 2 : ℝ)) := by ring
    nlinarith
  have hM4 : (4 : ℝ) ≤ M := by
    have h1 : (2 : ℝ) * 1 ≤ (max n 2 : ℝ) * (max h 1 : ℝ) := by nlinarith
    nlinarith
  have hMpos : 0 < M := by linarith
  have hlogM1 : 1 ≤ Real.log M := by
    have hexp : Real.exp 1 ≤ M := by linarith [Real.exp_one_lt_d9]
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos 1) hexp
  have hlogMleM : Real.log M ≤ M := (Real.log_le_sub_one_of_pos hMpos).trans (by linarith)
  have hA_le_M : max (A : ℝ) 2 ≤ M := by
    have hAeq : max (A : ℝ) 2 = (max A 2 : ℝ) := by exact_mod_cast rfl
    rw [hAeq]
    have h1 : (1 : ℝ) ≤ (max n 2 : ℝ) * (max h 1 : ℝ) := by nlinarith
    nlinarith
  have hscale : logStateScale n A ≤ (n : ℝ) * Real.log M := by
    unfold logStateScale
    refine max_le ?_ ?_
    · have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) hA_le_M) (Nat.cast_nonneg n)
  have hBmax_le : scheduleBMax n h A ≤ 2 * M ^ 2 := by
    unfold scheduleBMax
    refine max_le ?_ ?_
    · unfold scheduleBMin
      have hden : (1 : ℝ) ≤ 2 * (max h 1 : ℕ) := by
        have : (1 : ℝ) ≤ (max h 1 : ℕ) := by exact_mod_cast le_max_right h 1
        linarith
      have hle1 : 1 / (2 * ((max h 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      nlinarith
    · have hlog2 : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) this
          _ = 1 := Real.log_exp 1
      have h1 : (n : ℝ) * Real.log M ≤ M * M :=
        mul_le_mul hnM hlogMleM (by linarith) hMpos.le
      nlinarith
  have hratio : scheduleBMax n h A / scheduleBMin h ≤ M ^ 4 := by
    unfold scheduleBMin
    have hmaxh : ((max h 1 : ℕ) : ℝ) ≤ M := by
      have heq : ((max h 1 : ℕ) : ℝ) = (max h 1 : ℝ) := by
        by_cases hc : h ≤ 1
        · simp [max_eq_right hc, max_eq_right (show (h : ℝ) ≤ 1 by exact_mod_cast hc)]
        · have hc' : 1 ≤ h := by omega
          simp [max_eq_left hc', max_eq_left (show (1 : ℝ) ≤ (h : ℝ) by exact_mod_cast hc')]
      rw [heq]
      have h2 : (1 : ℝ) ≤ (max n 2 : ℝ) * (max A 2 : ℝ) := by nlinarith
      nlinarith
    have hdiv : scheduleBMax n h A / (1 / (2 * ((max h 1 : ℕ) : ℝ))) =
        scheduleBMax n h A * (2 * ((max h 1 : ℕ) : ℝ)) := by
      rw [div_div_eq_mul_div, div_one]
    rw [hdiv]
    calc
      scheduleBMax n h A * (2 * ((max h 1 : ℕ) : ℝ))
        ≤ (2 * M ^ 2) * (2 * M) :=
          mul_le_mul hBmax_le (by linarith) (by positivity) (by positivity)
      _ = 4 * M ^ 3 := by ring
      _ ≤ M * M ^ 3 := mul_le_mul_of_nonneg_right hM4 (by positivity)
      _ = M ^ 4 := by ring
  have hlog_ratio : Real.log (scheduleBMax n h A / scheduleBMin h) ≤ 4 * Real.log M := by
    calc
      Real.log (scheduleBMax n h A / scheduleBMin h)
        ≤ Real.log (M ^ 4) :=
          Real.log_le_log (div_pos (scheduleBMax_pos n h A) (scheduleBMin_pos h)) hratio
      _ = 4 * Real.log M := by rw [Real.log_pow]; norm_num
  have hbase := scheduleLen_le n h A
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul :
      logStateScale n A * Real.log (scheduleBMax n h A / scheduleBMin h) ≤
        ((n : ℝ) * Real.log M) * (4 * Real.log M) := by
    refine mul_le_mul hscale hlog_ratio ?_ (by positivity)
    exact Real.log_nonneg
      ((one_le_div (scheduleBMin_pos h)).mpr (scheduleBMin_le_scheduleBMax n h A))
  nlinarith

/-- Explicit bound on the total sample count `annealingSampleCount n h A ε` for `n ≥ 1`,
`0 < ε ≤ 1`. -/
theorem annealingSampleCount_le {n : ℕ} (hn : 1 ≤ n) (h A : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (annealingSampleCount n h A ε : ℝ) ≤
      77862 * (n : ℝ) * (Real.log ((max n 2 : ℝ) * (max h 1 : ℝ) * (max A 2 : ℝ))) ^ 2 /
        ε ^ 2 := by
  rw [annealingSampleCount_eq_mul]
  push_cast
  have hL := scheduleLen_le_log_sq hn h A
  have hK := annealingTrials_le hε hε1
  have hprod := mul_le_mul hL hK (Nat.cast_nonneg _) (by positivity)
  have hring :
      (2 : ℝ) * (19 * (n : ℝ) * (Real.log ((max n 2 : ℝ) * (max h 1 : ℝ) * (max A 2 : ℝ))) ^ 2 *
          (2049 / ε ^ 2)) =
        77862 * (n : ℝ) * (Real.log ((max n 2 : ℝ) * (max h 1 : ℝ) * (max A 2 : ℝ))) ^ 2 /
          ε ^ 2 := by
    ring
  linarith

/-! ### Shifted Partition Function and Convexity / Abel-Summation Variance Bound -/

section VarianceBound

variable {V 𝒜 : Type*} (M : GibbsModel V 𝒜)

/-- Minimum Hamiltonian energy `h_min` attained on `M.states`. -/
private noncomputable def minEnergy : ℕ :=
  M.states.inf' M.states_nonempty M.hamiltonian

private theorem minEnergy_le {σ : V → 𝒜} (hσ : σ ∈ M.states) : minEnergy M ≤ M.hamiltonian σ :=
  Finset.inf'_le _ hσ

private theorem exists_minEnergy : ∃ σ ∈ M.states, M.hamiltonian σ = minEnergy M := by
  rcases Finset.exists_mem_eq_inf' M.states_nonempty M.hamiltonian with ⟨σ, hσ, h⟩
  exact ⟨σ, hσ, h.symm⟩

/-- Shifted Hamiltonian `H̃(σ) = H(σ) - h_min ≥ 0`, attaining `0` on `M.states`. -/
private noncomputable def shiftedH (σ : V → 𝒜) : ℕ :=
  M.hamiltonian σ - minEnergy M

private theorem shiftedH_le {σ : V → 𝒜} (hσ : σ ∈ M.states) : shiftedH M σ ≤ M.maxEnergy :=
  (Nat.sub_le _ _).trans (M.hamiltonian_le σ hσ)

/-- Shifted partition function `Z̃(β) = ∑_{σ ∈ 𝒮} exp(-β H̃(σ)) = exp(β h_min) Z(β)`. -/
private noncomputable def shiftedZ (β : ℝ) : ℝ :=
  ∑ σ ∈ M.states, Real.exp (-β * (shiftedH M σ : ℝ))

private theorem shiftedZ_eq (β : ℝ) :
    shiftedZ M β = Real.exp (β * (minEnergy M : ℝ)) * M.partitionFunction β := by
  rw [shiftedZ, M.partitionFunction_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [← Real.exp_add]
  congr 1
  unfold shiftedH
  rw [Nat.cast_sub (minEnergy_le M hσ)]
  ring

private theorem shiftedZ_pos (β : ℝ) : 0 < shiftedZ M β := by
  rw [shiftedZ_eq]
  exact mul_pos (Real.exp_pos _) (M.partitionFunction_pos β)

private theorem one_le_shiftedZ (β : ℝ) : 1 ≤ shiftedZ M β := by
  rcases exists_minEnergy M with ⟨σ₀, hσ₀, hmin⟩
  unfold shiftedZ
  have hterm : Real.exp (-β * (shiftedH M σ₀ : ℝ)) = 1 := by
    simp [shiftedH, hmin]
  rw [← hterm]
  exact Finset.single_le_sum (f := fun σ ↦ Real.exp (-β * (shiftedH M σ : ℝ)))
    (fun _ _ ↦ (Real.exp_pos _).le) hσ₀

private theorem shiftedZ_le_card {β : ℝ} (hβ : 0 ≤ β) : shiftedZ M β ≤ (M.states.card : ℝ) := by
  unfold shiftedZ
  calc
    ∑ σ ∈ M.states, Real.exp (-β * (shiftedH M σ : ℝ))
      ≤ ∑ _σ ∈ M.states, (1 : ℝ) := by
        refine Finset.sum_le_sum fun σ _ ↦ Real.exp_le_one_iff.mpr ?_
        have hH : (0 : ℝ) ≤ (shiftedH M σ : ℝ) := Nat.cast_nonneg _
        nlinarith
    _ = (M.states.card : ℝ) := by simp

private theorem shiftedZ_anti : Antitone (shiftedZ M) := by
  intro a b hab
  refine Finset.sum_le_sum fun σ _ ↦ Real.exp_le_exp.mpr ?_
  have hH : (0 : ℝ) ≤ (shiftedH M σ : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Expected shifted Hamiltonian `d̃(β) = E_β[H̃] ≥ 0`. -/
private noncomputable def shiftedMean (β : ℝ) : ℝ :=
  (∑ σ ∈ M.states, (shiftedH M σ : ℝ) * Real.exp (-β * (shiftedH M σ : ℝ))) / shiftedZ M β

private theorem shiftedMean_nonneg (β : ℝ) : 0 ≤ shiftedMean M β := by
  unfold shiftedMean
  exact div_nonneg (Finset.sum_nonneg fun σ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    (shiftedZ_pos M β).le

/-- Core Jensen inequality for `log Z̃`: for all `a, b : ℝ`,
`log Z̃(a) - log Z̃(b) ≥ (b - a) · d̃(b)`. -/
private theorem mul_shiftedMean_le_log_div (a b : ℝ) :
    (b - a) * shiftedMean M b ≤ Real.log (shiftedZ M a) - Real.log (shiftedZ M b) := by
  have hZb := shiftedZ_pos M b
  have hZa := shiftedZ_pos M a
  rw [← Real.log_div hZa.ne' hZb.ne', ← Real.exp_le_exp, Real.exp_log (div_pos hZa hZb)]
  set μ := (b - a) * shiftedMean M b
  set w : (V → 𝒜) → ℝ := fun σ ↦ Real.exp (-b * (shiftedH M σ : ℝ)) / shiftedZ M b
  have hw0 : ∀ σ ∈ M.states, 0 ≤ w σ := fun σ _ ↦ div_nonneg (Real.exp_pos _).le hZb.le
  have hw1 : ∑ σ ∈ M.states, w σ = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hZb.ne'
  have hlhs : ∑ σ ∈ M.states, w σ * ((b - a) * (shiftedH M σ : ℝ)) = μ := by
    unfold μ shiftedMean
    rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [w]
    ring
  have hrhs :
      ∑ σ ∈ M.states, w σ * Real.exp ((b - a) * (shiftedH M σ : ℝ)) =
        shiftedZ M a / shiftedZ M b := by
    unfold shiftedZ
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [w]
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    ring
  have h1 : (1 : ℝ) ≤ ∑ σ ∈ M.states, w σ * Real.exp ((b - a) * (shiftedH M σ : ℝ) - μ) := by
    calc
      (1 : ℝ) = ∑ σ ∈ M.states, w σ * (1 + ((b - a) * (shiftedH M σ : ℝ) - μ)) := by
        have hstep : ∀ σ, w σ * (1 + ((b - a) * (shiftedH M σ : ℝ) - μ)) =
            w σ + w σ * ((b - a) * (shiftedH M σ : ℝ)) - μ * w σ := fun σ ↦ by ring
        simp_rw [hstep]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hlhs]
        ring
      _ ≤ ∑ σ ∈ M.states, w σ * Real.exp ((b - a) * (shiftedH M σ : ℝ) - μ) := by
        refine Finset.sum_le_sum fun σ hσ ↦
          mul_le_mul_of_nonneg_left ?_ (hw0 σ hσ)
        linarith [Real.add_one_le_exp ((b - a) * (shiftedH M σ : ℝ) - μ)]
  have h2 : ∑ σ ∈ M.states, w σ * Real.exp ((b - a) * (shiftedH M σ : ℝ) - μ) =
      Real.exp (-μ) * (shiftedZ M a / shiftedZ M b) := by
    rw [← hrhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  rw [h2, Real.exp_neg] at h1
  calc
    Real.exp μ = Real.exp μ * 1 := (mul_one _).symm
    _ ≤ Real.exp μ * ((Real.exp μ)⁻¹ * (shiftedZ M a / shiftedZ M b)) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos μ).le
    _ = shiftedZ M a / shiftedZ M b := by
      rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos μ).ne', one_mul]

private theorem shiftedMean_anti : Antitone (shiftedMean M) := by
  intro a b hab
  by_cases heq : a = b
  · subst heq; exact le_rfl
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have h1 := mul_shiftedMean_le_log_div M a b
    have h2 := mul_shiftedMean_le_log_div M b a
    have hsum : (b - a) * shiftedMean M b + (a - b) * shiftedMean M a ≤ 0 := by linarith
    have hsub : (b - a) * (shiftedMean M b - shiftedMean M a) ≤ 0 := by linarith
    nlinarith

private theorem log_second_diff_le (a b : ℝ) :
    Real.log (shiftedZ M a) + Real.log (shiftedZ M b) - 2 * Real.log (shiftedZ M ((a + b) / 2)) ≤
      (b - a) / 2 * (shiftedMean M a - shiftedMean M b) := by
  have h1 := mul_shiftedMean_le_log_div M ((a + b) / 2) a
  have h2 := mul_shiftedMean_le_log_div M ((a + b) / 2) b
  linarith

private theorem log_ratio_eq_shifted {a b : ℝ} :
    Real.log (M.partitionFunction a) + Real.log (M.partitionFunction b) -
        2 * Real.log (M.partitionFunction ((a + b) / 2)) =
      Real.log (shiftedZ M a) + Real.log (shiftedZ M b) -
        2 * Real.log (shiftedZ M ((a + b) / 2)) := by
  have hlog : ∀ β : ℝ,
      Real.log (shiftedZ M β) = β * (minEnergy M : ℝ) + Real.log (M.partitionFunction β) := by
    intro β
    rw [shiftedZ_eq, Real.log_mul (Real.exp_pos _).ne' (M.partitionFunction_pos β).ne',
      Real.log_exp]
  rw [hlog a, hlog b, hlog ((a + b) / 2)]
  ring

private theorem log_second_diff_le_diff {a b : ℝ} (hab : a ≤ b) :
    Real.log (shiftedZ M a) + Real.log (shiftedZ M b) - 2 * Real.log (shiftedZ M ((a + b) / 2)) ≤
      Real.log (shiftedZ M a) - Real.log (shiftedZ M b) := by
  have hmb : (a + b) / 2 ≤ b := by linarith
  have hle : shiftedZ M b ≤ shiftedZ M ((a + b) / 2) := shiftedZ_anti M hmb
  have hlog : Real.log (shiftedZ M b) ≤ Real.log (shiftedZ M ((a + b) / 2)) :=
    Real.log_le_log (shiftedZ_pos M b) hle
  linarith

private theorem log_shiftedZ_sub_le_maxEnergy {a b : ℝ} (hab : a ≤ b) :
    Real.log (shiftedZ M a) - Real.log (shiftedZ M b) ≤ (b - a) * (M.maxEnergy : ℝ) := by
  have hZb := shiftedZ_pos M b
  have hZa := shiftedZ_pos M a
  rw [← Real.log_div hZa.ne' hZb.ne', Real.log_le_iff_le_exp (div_pos hZa hZb),
    div_le_iff₀ hZb]
  unfold shiftedZ
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ hσ ↦ ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hH : (shiftedH M σ : ℝ) ≤ (M.maxEnergy : ℝ) := by exact_mod_cast shiftedH_le M hσ
  nlinarith

private theorem abel_sum_le_two_mul_K {K : ℝ} (hK : 0 ≤ K)
    (hlogCard : Real.log (M.states.card : ℝ) ≤ K) :
    ∀ (m : ℕ) (a : Fin (m + 1) → ℝ), (∀ j, 0 ≤ a j) →
      ∑ j : Fin m, a j.castSucc * (shiftedMean M (a j.castSucc) - shiftedMean M (a j.succ)) ≤
        2 * K := by
  intro m
  cases m with
  | zero => intro _ _; simp; linarith
  | succ m' =>
    intro a ha_nonneg
    let d : Fin (m' + 2) → ℝ := fun j ↦ shiftedMean M (a j)
    have habel :
        ∑ j : Fin (m' + 1), a j.castSucc * (d j.castSucc - d j.succ) =
          a 0 * d 0 - a (Fin.last m').castSucc * d (Fin.last (m' + 1)) +
            ∑ j : Fin m', (a j.succ.castSucc - a j.castSucc.castSucc) * d j.succ.castSucc := by
      have hid : ∀ k : ℕ, ∀ (A' D' : Fin (k + 2) → ℝ),
          ∑ j : Fin (k + 1), A' j.castSucc * (D' j.castSucc - D' j.succ) =
            A' 0 * D' 0 - A' (Fin.last k).castSucc * D' (Fin.last (k + 1)) +
              ∑ j : Fin k, (A' j.succ.castSucc - A' j.castSucc.castSucc) * D' j.succ.castSucc := by
        intro k
        induction k with
        | zero =>
          intro A' D'
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
          have h0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
          have hl : (Fin.last 0).castSucc = (0 : Fin 2) := rfl
          have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
          rw [h0, hl, h1]
          ring
        | succ k ih =>
          intro A' D'
          rw [Fin.sum_univ_castSucc]
          simp_rw [Fin.succ_castSucc]
          rw [ih (fun i ↦ A' i.castSucc) (fun i ↦ D' i.castSucc)]
          rw [Fin.sum_univ_castSucc]
          simp_rw [Fin.succ_castSucc]
          have hl : (Fin.last (k + 1)).succ = Fin.last (k + 1 + 1) := rfl
          have hlk : (Fin.last k).succ = Fin.last (k + 1) := rfl
          simp only [Fin.castSucc_zero, hl, hlk]
          ring
      exact hid m' a d
    change ∑ j : Fin (m' + 1), a j.castSucc * (d j.castSucc - d j.succ) ≤ 2 * K
    rw [habel]
    have hfirst : a 0 * d 0 ≤ K := by
      have h0 := mul_shiftedMean_le_log_div M 0 (a 0)
      have hZ0 : shiftedZ M 0 = (M.states.card : ℝ) := by simp [shiftedZ]
      have hZ1 : 0 ≤ Real.log (shiftedZ M (a 0)) := Real.log_nonneg (one_le_shiftedZ M _)
      rw [sub_zero, hZ0] at h0
      linarith
    have hlast : 0 ≤ a (Fin.last m').castSucc * d (Fin.last (m' + 1)) :=
      mul_nonneg (ha_nonneg _) (shiftedMean_nonneg M _)
    have hmid :
        ∑ j : Fin m', (a j.succ.castSucc - a j.castSucc.castSucc) * d j.succ.castSucc ≤ K := by
      have htele :
          ∑ j : Fin m', (a j.succ.castSucc - a j.castSucc.castSucc) * d j.succ.castSucc ≤
            ∑ j : Fin m',
              (Real.log (shiftedZ M (a j.castSucc.castSucc)) -
               Real.log (shiftedZ M (a j.succ.castSucc))) :=
        Finset.sum_le_sum fun j _ ↦
          mul_shiftedMean_le_log_div M (a j.castSucc.castSucc) (a j.succ.castSucc)
      have hsumTele :
          ∑ j : Fin m',
            (Real.log (shiftedZ M (a j.castSucc.castSucc)) -
             Real.log (shiftedZ M (a j.succ.castSucc))) =
            Real.log (shiftedZ M (a 0)) - Real.log (shiftedZ M (a (Fin.last m').castSucc)) := by
        have hgen : ∀ (k : ℕ) (f : Fin (k + 1) → ℝ),
            ∑ j : Fin k, (f j.castSucc - f j.succ) = f 0 - f (Fin.last k) := by
          intro k
          induction k with
          | zero => intro f; simp
          | succ k ih =>
            intro f
            rw [Fin.sum_univ_castSucc]
            simp_rw [Fin.succ_castSucc]
            rw [ih (fun i ↦ f i.castSucc)]
            have hl : (Fin.last k).succ = Fin.last (k + 1) := rfl
            simp only [Fin.castSucc_zero, hl]
            ring
        exact hgen m' (fun j ↦ Real.log (shiftedZ M (a j.castSucc)))
      rw [hsumTele] at htele
      have hlog_a0 : Real.log (shiftedZ M (a 0)) ≤ K :=
        (Real.log_le_log (shiftedZ_pos M _) (shiftedZ_le_card M (ha_nonneg 0))).trans hlogCard
      have hlog_last : 0 ≤ Real.log (shiftedZ M (a (Fin.last m').castSucc)) :=
        Real.log_nonneg (one_le_shiftedZ M _)
      linarith
    linarith

private theorem sum_fin_add_two (G : ℕ) (f : Fin (G + 2) → ℝ) :
    ∑ i : Fin (G + 2), f i =
      f ⟨0, by omega⟩ + (∑ j : Fin G, f ⟨j.1 + 1, by omega⟩) + f ⟨G + 1, by omega⟩ := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  congr 1

/-- Total log-relative-second-moment across the entire non-adaptive cooling schedule is at most
`3 / 2`, provided `|M.states| ≤ A ^ n` and `M.maxEnergy ≤ h`. -/
private theorem sum_schedule_log_second_diff_le {n h A : ℕ} {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂)
    (hcard : (M.states.card : ℝ) ≤ (max (A : ℝ) 2) ^ n)
    (hE : M.maxEnergy ≤ h) :
    ∑ i : Fin (scheduleLen n h A),
      (Real.log (M.partitionFunction (scheduleTemp n h A β₁ β₂ i.castSucc)) +
       Real.log (M.partitionFunction (scheduleTemp n h A β₁ β₂ i.succ)) -
       2 * Real.log (M.partitionFunction (scheduleMid n h A β₁ β₂ i))) ≤ 3 / 2 := by
  simp_rw [scheduleMid, log_ratio_eq_shifted]
  set G := geomSteps n h A
  set L := scheduleLen n h A
  set t := scheduleTemp n h A β₁ β₂
  set K := logStateScale n A
  have hlogCard : Real.log (M.states.card : ℝ) ≤ K := by
    have hpos : (0 : ℝ) < (M.states.card : ℝ) := by exact_mod_cast M.states_nonempty.card_pos
    calc
      Real.log (M.states.card : ℝ) ≤ Real.log ((max (A : ℝ) 2) ^ n) :=
        Real.log_le_log hpos hcard
      _ = (n : ℝ) * Real.log (max (A : ℝ) 2) := Real.log_pow _ _
      _ ≤ K := le_max_right _ _
  have hKpos : 0 < K := logStateScale_pos n A
  -- Split `∑ i : Fin (G + 2)` into `i = 0`, `1 ≤ i ≤ G`, and `i = G + 1`.
  let term (i : Fin L) : ℝ :=
    Real.log (shiftedZ M (t i.castSucc)) + Real.log (shiftedZ M (t i.succ)) -
      2 * Real.log (shiftedZ M ((t i.castSucc + t i.succ) / 2))
  change ∑ i : Fin L, term i ≤ 3 / 2
  have hL : L = G + 2 := rfl
  -- Bound index `0` (Region 1): `≤ 1 / 2`.
  have hterm0 : term ⟨0, by omega⟩ ≤ 1 / 2 := by
    have h0le : t ⟨0, by omega⟩ ≤ t ⟨1, by omega⟩ :=
      scheduleTemp_mono n h A hβ (Fin.mk_le_mk.mpr (by omega))
    have ht0 : t ⟨0, by omega⟩ = β₁ := by simp [t, scheduleTemp]
    have ht1 : t ⟨1, by omega⟩ = min β₂ (max β₁ (scheduleBMin h)) := by
      have h10 : (1 : ℕ) ≠ 0 := by omega
      have h1L : (1 : ℕ) ≠ scheduleLen n h A := by unfold scheduleLen; omega
      change (if (1 : ℕ) = 0 then β₁ else if (1 : ℕ) = scheduleLen n h A then β₂ else
        min β₂ (max β₁ (scheduleBMin h * (1 + scheduleGamma n A) ^ (1 - 1)))) = _
      rw [ite_eq_right h10, ite_eq_right h1L]
      simp
    by_cases hcase : β₁ ≤ scheduleBMin h
    · have hleB : t ⟨1, by omega⟩ ≤ scheduleBMin h := by
        rw [ht1]; exact (min_le_right _ _).trans (max_le hcase le_rfl)
      have hdiff : t ⟨1, by omega⟩ - t ⟨0, by omega⟩ ≤ scheduleBMin h := by linarith
      calc
        term ⟨0, by omega⟩
          ≤ Real.log (shiftedZ M (t ⟨0, by omega⟩)) - Real.log (shiftedZ M (t ⟨1, by omega⟩)) :=
            log_second_diff_le_diff M h0le
        _ ≤ (t ⟨1, by omega⟩ - t ⟨0, by omega⟩) * (M.maxEnergy : ℝ) :=
            log_shiftedZ_sub_le_maxEnergy M h0le
        _ ≤ scheduleBMin h * (max h 1 : ℕ) := by
            have hE' : (M.maxEnergy : ℝ) ≤ (max h 1 : ℕ) := by
              exact_mod_cast hE.trans (le_max_left h 1)
            exact mul_le_mul hdiff hE' (Nat.cast_nonneg _) (scheduleBMin_pos h).le
        _ = 1 / 2 := by
            unfold scheduleBMin
            have hpos : (0 : ℝ) < (max h 1 : ℕ) := by
              exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_right h 1)
            field_simp
    · have heq : t ⟨1, by omega⟩ = β₁ := by
        rw [ht1, max_eq_left (le_of_not_ge hcase), min_eq_right hβ]
      have h01 : t ⟨0, by omega⟩ = t ⟨1, by omega⟩ := by rw [ht0, heq]
      dsimp only [term]
      change Real.log (shiftedZ M (t ⟨0, by omega⟩)) + Real.log (shiftedZ M (t ⟨1, by omega⟩)) -
        2 * Real.log (shiftedZ M ((t ⟨0, by omega⟩ + t ⟨1, by omega⟩) / 2)) ≤ 1 / 2
      rw [h01]
      ring_nf
      norm_num
  -- Bound index `G + 1` (Region 3): `≤ 1 / 2`.
  have htermLast : term ⟨G + 1, by omega⟩ ≤ 1 / 2 := by
    have hle : t ⟨G + 1, by omega⟩ ≤ t ⟨G + 2, by omega⟩ :=
      scheduleTemp_mono n h A hβ (Fin.mk_le_mk.mpr (by omega))
    have htLast : t ⟨G + 2, by omega⟩ = β₂ := by
      have hne : G + 2 ≠ 0 := by omega
      have heq : G + 2 = scheduleLen n h A := rfl
      change (if G + 2 = 0 then β₁ else if G + 2 = scheduleLen n h A then β₂ else _) = β₂
      rw [ite_eq_right hne, ite_eq_left heq]
    have htPrev : t ⟨G + 1, by omega⟩ =
        min β₂ (max β₁ (scheduleBMin h * (1 + scheduleGamma n A) ^ G)) := by
      have h1 : G + 1 ≠ 0 := by omega
      have h2 : G + 1 ≠ scheduleLen n h A := by unfold scheduleLen; omega
      change (if G + 1 = 0 then β₁ else if G + 1 = scheduleLen n h A then β₂ else
        min β₂ (max β₁ (scheduleBMin h * (1 + scheduleGamma n A) ^ (G + 1 - 1)))) = _
      rw [ite_eq_right h1, ite_eq_right h2]
      simp
    have hpow_ge : scheduleBMax n h A ≤ scheduleBMin h * (1 + scheduleGamma n A) ^ G := by
      have hlog_pos : 0 < Real.log (1 + scheduleGamma n A) :=
        Real.log_pos (by linarith [scheduleGamma_pos n A])
      have hceil : Real.log (scheduleBMax n h A / scheduleBMin h) /
          Real.log (1 + scheduleGamma n A) ≤ (G : ℝ) := Nat.le_ceil _
      have hmul : Real.log (scheduleBMax n h A / scheduleBMin h) ≤
          (G : ℝ) * Real.log (1 + scheduleGamma n A) := (div_le_iff₀ hlog_pos).mp hceil
      rw [← Real.log_pow] at hmul
      have hexp := Real.exp_le_exp.mpr hmul
      rw [Real.exp_log (div_pos (scheduleBMax_pos n h A) (scheduleBMin_pos h)),
        Real.exp_log (pow_pos (by linarith [scheduleGamma_pos n A]) G)] at hexp
      exact (div_le_iff₀ (scheduleBMin_pos h)).mp hexp |>.trans_eq (mul_comm _ _)
    by_cases hcase : β₂ ≤ scheduleBMax n h A
    · have heq : t ⟨G + 1, by omega⟩ = β₂ := by
        rw [htPrev, min_eq_left (hcase.trans (hpow_ge.trans (le_max_right _ _)))]
      have hEq : t ⟨G + 1, by omega⟩ = t ⟨G + 2, by omega⟩ := by rw [heq, htLast]
      dsimp only [term]
      change Real.log (shiftedZ M (t ⟨G + 1, by omega⟩)) +
          Real.log (shiftedZ M (t ⟨G + 2, by omega⟩)) -
          2 * Real.log (shiftedZ M ((t ⟨G + 1, by omega⟩ + t ⟨G + 2, by omega⟩) / 2)) ≤ 1 / 2
      rw [hEq]; ring_nf; norm_num
    · have ha_ge : scheduleBMax n h A ≤ t ⟨G + 1, by omega⟩ := by
        rw [htPrev]
        exact le_min (le_of_not_ge hcase) (hpow_ge.trans (le_max_right _ _))
      have ha_ge_log : Real.log 2 + K ≤ t ⟨G + 1, by omega⟩ :=
        (le_max_right _ _).trans ha_ge
      -- For `a ≥ log 2 + K ≥ log(2 |𝒮|)`, `shiftedZ M a ≤ (3 / 2) * shiftedZ M b`.
      set a := t ⟨G + 1, by omega⟩
      set b := t ⟨G + 2, by omega⟩
      have ha0 : 0 ≤ a := le_trans (scheduleBMax_pos n h A).le ha_ge
      have hcardExp : (M.states.card : ℝ) * Real.exp (-a) ≤ 1 / 2 := by
        have hpos : (0 : ℝ) < (M.states.card : ℝ) := by exact_mod_cast M.states_nonempty.card_pos
        have hle1 : Real.log (M.states.card : ℝ) - a ≤ -Real.log 2 := by linarith
        have hexp := Real.exp_le_exp.mpr hle1
        rw [Real.exp_sub, Real.exp_log hpos, Real.exp_neg,
          Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
        simpa [div_eq_mul_inv, Real.exp_neg] using hexp
      have hZa_le : shiftedZ M a ≤ (3 / 2) * shiftedZ M b := by
        -- Split `shiftedZ M a` into `shiftedH = 0` and `shiftedH ≥ 1`.
        have hsplit : shiftedZ M a ≤
            ((M.states.filter fun σ ↦ shiftedH M σ = 0).card : ℝ) +
              (M.states.card : ℝ) * Real.exp (-a) := by
          unfold shiftedZ
          rw [← Finset.sum_filter_add_sum_filter_not M.states (fun σ ↦ shiftedH M σ = 0)]
          have h0 : ∑ σ ∈ M.states.filter (fun σ ↦ shiftedH M σ = 0),
              Real.exp (-a * (shiftedH M σ : ℝ)) =
              ((M.states.filter (fun σ ↦ shiftedH M σ = 0)).card : ℝ) := by
            have h1 : ∀ σ ∈ M.states.filter (fun σ ↦ shiftedH M σ = 0),
                Real.exp (-a * (shiftedH M σ : ℝ)) = 1 := fun σ hσ ↦ by
              simp [(Finset.mem_filter.mp hσ).2]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [h0]
          gcongr
          calc
            ∑ σ ∈ M.states.filter (fun σ ↦ ¬shiftedH M σ = 0),
                Real.exp (-a * (shiftedH M σ : ℝ))
              ≤ ∑ _σ ∈ M.states.filter (fun σ ↦ ¬shiftedH M σ = 0), Real.exp (-a) := by
                refine Finset.sum_le_sum fun σ hσ ↦ Real.exp_le_exp.mpr ?_
                have hpos : 1 ≤ shiftedH M σ := Nat.pos_of_ne_zero (Finset.mem_filter.mp hσ).2
                have hposR : (1 : ℝ) ≤ (shiftedH M σ : ℝ) := by exact_mod_cast hpos
                nlinarith
            _ = ((M.states.filter (fun σ ↦ ¬shiftedH M σ = 0)).card : ℝ) * Real.exp (-a) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (M.states.card : ℝ) * Real.exp (-a) :=
                mul_le_mul_of_nonneg_right
                  (by exact_mod_cast Finset.card_filter_le M.states _) (Real.exp_pos _).le
        have hground_le : ((M.states.filter fun σ ↦ shiftedH M σ = 0).card : ℝ) ≤ shiftedZ M b := by
          unfold shiftedZ
          have hc : ((M.states.filter fun σ ↦ shiftedH M σ = 0).card : ℝ) =
              ∑ _σ ∈ M.states.filter (fun σ ↦ shiftedH M σ = 0), (1 : ℝ) := by simp
          rw [hc]
          refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset (fun σ ↦ shiftedH M σ = 0) M.states)
            fun _ _ _ ↦ (Real.exp_pos _).le)
          refine Finset.sum_le_sum fun σ hσ ↦ ?_
          simp [(Finset.mem_filter.mp hσ).2]
        have hZb1 : 1 ≤ shiftedZ M b := one_le_shiftedZ M b
        linarith
      calc
        term ⟨G + 1, by omega⟩ ≤ Real.log (shiftedZ M a) - Real.log (shiftedZ M b) :=
          log_second_diff_le_diff M hle
        _ = Real.log (shiftedZ M a / shiftedZ M b) :=
          (Real.log_div (shiftedZ_pos M a).ne' (shiftedZ_pos M b).ne').symm
        _ ≤ Real.log (3 / 2) := by
          refine Real.log_le_log (div_pos (shiftedZ_pos M a) (shiftedZ_pos M b)) ?_
          exact (div_le_iff₀ (shiftedZ_pos M b)).mpr hZa_le
        _ ≤ 1 / 2 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
          linarith
  -- Bound middle geometric block `∑ j : Fin G, term ⟨j + 1, _⟩ ≤ 1 / 2` via Abel summation.
  have htermMid : ∑ j : Fin G, term ⟨j.1 + 1, by omega⟩ ≤ 1 / 2 := by
    let a : Fin (G + 1) → ℝ := fun j ↦ t ⟨j.1 + 1, by omega⟩
    let d : Fin (G + 1) → ℝ := fun j ↦ shiftedMean M (a j)
    have ha_nonneg : ∀ j, 0 ≤ a j := fun j ↦
      hβ₁.trans (scheduleTemp_mem_Icc n h A hβ ⟨j.1 + 1, by omega⟩).1
    have ha_mono : Monotone a := fun i j hij ↦
      scheduleTemp_mono n h A hβ (Fin.mk_le_mk.mpr (by omega))
    have ha_step : ∀ j : Fin G, a j.succ - a j.castSucc ≤ scheduleGamma n A * a j.castSucc := by
      intro j
      have h1 : j.1 + 1 ≠ 0 := by omega
      have h2 : j.1 + 1 ≠ scheduleLen n h A := by unfold scheduleLen; omega
      have h3 : j.1 + 2 ≠ 0 := by omega
      have h4 : j.1 + 2 ≠ scheduleLen n h A := by unfold scheduleLen; omega
      have haj : a j.castSucc =
          min β₂ (max β₁ (scheduleBMin h * (1 + scheduleGamma n A) ^ j.1)) := by
        change (if j.1 + 1 = 0 then β₁ else if j.1 + 1 = scheduleLen n h A then β₂ else
          min β₂ (max β₁ (scheduleBMin h * (1 + scheduleGamma n A) ^ (j.1 + 1 - 1)))) = _
        rw [ite_eq_right h1, ite_eq_right h2]
        simp
      have hajs : a j.succ =
          min β₂ (max β₁ (scheduleBMin h * (1 + scheduleGamma n A) ^ (j.1 + 1))) := by
        change (if j.1 + 1 + 1 = 0 then β₁ else if j.1 + 1 + 1 = scheduleLen n h A then β₂ else
          min β₂ (max β₁ (scheduleBMin h * (1 + scheduleGamma n A) ^ (j.1 + 1 + 1 - 1)))) = _
        rw [ite_eq_right h3, ite_eq_right h4]
        simp
      have hγ0 : 0 ≤ scheduleGamma n A := (scheduleGamma_pos n A).le
      have hle : a j.succ ≤ (1 + scheduleGamma n A) * a j.castSucc := by
        rw [haj, hajs]
        by_cases hm : max β₁ (scheduleBMin h * (1 + scheduleGamma n A) ^ j.1) ≤ β₂
        · rw [min_eq_right hm]
          refine (min_le_right _ _).trans ?_
          have hpowEq : scheduleBMin h * (1 + scheduleGamma n A) ^ (j.1 + 1) =
              (1 + scheduleGamma n A) * (scheduleBMin h * (1 + scheduleGamma n A) ^ j.1) := by
            rw [pow_succ]; ring
          rw [hpowEq]
          refine max_le ?_ ?_
          · calc β₁ ≤ (1 + scheduleGamma n A) * β₁ := by nlinarith
              _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
          · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
        · rw [min_eq_left (le_of_not_ge hm)]
          exact (min_le_left _ _).trans (by nlinarith)
      linarith
    have hstepBound : ∀ j : Fin G,
        term ⟨j.1 + 1, by omega⟩ ≤
          (scheduleGamma n A / 2) * (a j.castSucc * (d j.castSucc - d j.succ)) := by
      intro j
      have hd_nonneg : 0 ≤ d j.castSucc - d j.succ :=
        sub_nonneg.mpr (shiftedMean_anti M (ha_mono (Fin.castSucc_le_succ j)))
      have h1 : term ⟨j.1 + 1, by omega⟩ ≤
          (a j.succ - a j.castSucc) / 2 * (d j.castSucc - d j.succ) :=
        log_second_diff_le M (a j.castSucc) (a j.succ)
      have h2 : (a j.succ - a j.castSucc) / 2 * (d j.castSucc - d j.succ) ≤
          (scheduleGamma n A * a j.castSucc) / 2 * (d j.castSucc - d j.succ) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (ha_step j) (by norm_num)) hd_nonneg
      linarith
    calc
      ∑ j : Fin G, term ⟨j.1 + 1, by omega⟩
        ≤ ∑ j : Fin G, (scheduleGamma n A / 2) * (a j.castSucc * (d j.castSucc - d j.succ)) :=
          Finset.sum_le_sum fun j _ ↦ hstepBound j
      _ = (scheduleGamma n A / 2) * ∑ j : Fin G, a j.castSucc * (d j.castSucc - d j.succ) := by
          rw [← Finset.mul_sum]
      _ ≤ (scheduleGamma n A / 2) * (2 * K) :=
          mul_le_mul_of_nonneg_left (abel_sum_le_two_mul_K M hKpos.le hlogCard G a ha_nonneg)
            (by positivity [scheduleGamma_pos n A])
      _ = 1 / 2 := by
          have hscale : logStateScale n A ≠ 0 := hKpos.ne'
          dsimp only [K]
          unfold scheduleGamma
          field_simp
  have hsplitSum :
      ∑ i : Fin L, term i =
        term ⟨0, by omega⟩ + (∑ j : Fin G, term ⟨j.1 + 1, by omega⟩) + term ⟨G + 1, by omega⟩ :=
    sum_fin_add_two G term
  rw [hsplitSum]
  linarith

end VarianceBound

/-! ### Paired Product Estimator and Main Parallel Annealing Theorems -/

section Estimator

variable {V 𝒜 : Type*} [Fintype V] [DecidableEq V] [Fintype 𝒜]

/-- Single paired-product factor `W` computed from the Hamiltonians `hW : Fin L → ℕ` of one
sample per cooling temperature `t_0, ..., t_{L-1}`. -/
noncomputable def pairedW (n h A : ℕ) (β₁ β₂ : ℝ) (hW : Fin (scheduleLen n h A) → ℕ) : ℝ :=
  ∏ i : Fin (scheduleLen n h A),
    Real.exp (-(scheduleMid n h A β₁ β₂ i - scheduleTemp n h A β₁ β₂ i.castSucc) * (hW i : ℝ))

/-- Single paired-product factor `V` computed from the Hamiltonians `hV : Fin L → ℕ` of one
sample per cooling temperature `t_1, ..., t_L`. -/
noncomputable def pairedV (n h A : ℕ) (β₁ β₂ : ℝ) (hV : Fin (scheduleLen n h A) → ℕ) : ℝ :=
  ∏ i : Fin (scheduleLen n h A),
    Real.exp ((scheduleTemp n h A β₁ β₂ i.succ - scheduleMid n h A β₁ β₂ i) * (hV i : ℝ))

/-- The parallel paired-product ratio estimator `W̄ / V̄` for `Z(β₂) / Z(β₁)` computed solely
from the Hamiltonians of `M` independent `W`-trials and `M` independent `V`-trials. -/
noncomputable def pairedProductRatio (n h A : ℕ) (β₁ β₂ ε : ℝ)
    (hW hV : Fin (annealingTrials ε) → Fin (scheduleLen n h A) → ℕ) : ℝ :=
  ((∑ r : Fin (annealingTrials ε), pairedW n h A β₁ β₂ (hW r)) / (annealingTrials ε : ℝ)) /
    ((∑ r : Fin (annealingTrials ε), pairedV n h A β₁ β₂ (hV r)) / (annealingTrials ε : ℝ))

private theorem expect_gibbs_exp_mul (M : GibbsModel V 𝒜) (β δ : ℝ) :
    ∑ σ : V → 𝒜, (M.gibbsPMF β σ).toReal * Real.exp (δ * (M.hamiltonian σ : ℝ)) =
      M.partitionFunction (β - δ) / M.partitionFunction β := by
  classical
  simp_rw [M.gibbsPMF_toReal_apply, M.weight_eq_ite, div_mul_eq_mul_div, ite_mul, zero_mul,
    ← Finset.sum_div, Finset.sum_ite_mem, Finset.univ_inter]
  congr 1
  rw [M.partitionFunction_eq_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Real.exp_add]
  congr 1
  ring

private theorem expect_pairedW (M : GibbsModel V 𝒜) (n h A : ℕ) (β₁ β₂ : ℝ) :
    ∑ x : Fin (scheduleLen n h A) → (V → 𝒜),
      (pi (fun i : Fin (scheduleLen n h A) ↦
        M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.castSucc)) x).toReal *
      pairedW n h A β₁ β₂ (fun i ↦ M.hamiltonian (x i)) =
    ∏ i : Fin (scheduleLen n h A),
      M.partitionFunction (scheduleMid n h A β₁ β₂ i) /
        M.partitionFunction (scheduleTemp n h A β₁ β₂ i.castSucc) := by
  unfold pairedW
  rw [sum_pi_mul_prod (f := fun i σ ↦
    Real.exp (-(scheduleMid n h A β₁ β₂ i - scheduleTemp n h A β₁ β₂ i.castSucc) *
      (M.hamiltonian σ : ℝ)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [expect_gibbs_exp_mul]
  congr 2
  ring

private theorem expect_pairedW_sq (M : GibbsModel V 𝒜) (n h A : ℕ) (β₁ β₂ : ℝ) :
    ∑ x : Fin (scheduleLen n h A) → (V → 𝒜),
      (pi (fun i : Fin (scheduleLen n h A) ↦
        M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.castSucc)) x).toReal *
      (pairedW n h A β₁ β₂ (fun i ↦ M.hamiltonian (x i))) ^ 2 =
    ∏ i : Fin (scheduleLen n h A),
      M.partitionFunction (scheduleTemp n h A β₁ β₂ i.succ) /
        M.partitionFunction (scheduleTemp n h A β₁ β₂ i.castSucc) := by
  unfold pairedW
  simp_rw [← Finset.prod_pow]
  rw [sum_pi_mul_prod (f := fun i σ ↦
    Real.exp (-(scheduleMid n h A β₁ β₂ i - scheduleTemp n h A β₁ β₂ i.castSucc) *
      (M.hamiltonian σ : ℝ)) ^ 2)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsq : ∀ σ : V → 𝒜,
      Real.exp (-(scheduleMid n h A β₁ β₂ i - scheduleTemp n h A β₁ β₂ i.castSucc) *
        (M.hamiltonian σ : ℝ)) ^ 2 =
      Real.exp ((scheduleTemp n h A β₁ β₂ i.castSucc - scheduleTemp n h A β₁ β₂ i.succ) *
        (M.hamiltonian σ : ℝ)) := fun σ ↦ by
    rw [sq, ← Real.exp_add]
    congr 1
    unfold scheduleMid
    ring
  simp_rw [hsq]
  rw [expect_gibbs_exp_mul]
  congr 2
  ring

private theorem expect_pairedV (M : GibbsModel V 𝒜) (n h A : ℕ) (β₁ β₂ : ℝ) :
    ∑ x : Fin (scheduleLen n h A) → (V → 𝒜),
      (pi (fun i : Fin (scheduleLen n h A) ↦
        M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.succ)) x).toReal *
      pairedV n h A β₁ β₂ (fun i ↦ M.hamiltonian (x i)) =
    ∏ i : Fin (scheduleLen n h A),
      M.partitionFunction (scheduleMid n h A β₁ β₂ i) /
        M.partitionFunction (scheduleTemp n h A β₁ β₂ i.succ) := by
  unfold pairedV
  rw [sum_pi_mul_prod (f := fun i σ ↦
    Real.exp ((scheduleTemp n h A β₁ β₂ i.succ - scheduleMid n h A β₁ β₂ i) *
      (M.hamiltonian σ : ℝ)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [expect_gibbs_exp_mul]
  congr 2
  ring

private theorem expect_pairedV_sq (M : GibbsModel V 𝒜) (n h A : ℕ) (β₁ β₂ : ℝ) :
    ∑ x : Fin (scheduleLen n h A) → (V → 𝒜),
      (pi (fun i : Fin (scheduleLen n h A) ↦
        M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.succ)) x).toReal *
      (pairedV n h A β₁ β₂ (fun i ↦ M.hamiltonian (x i))) ^ 2 =
    ∏ i : Fin (scheduleLen n h A),
      M.partitionFunction (scheduleTemp n h A β₁ β₂ i.castSucc) /
        M.partitionFunction (scheduleTemp n h A β₁ β₂ i.succ) := by
  unfold pairedV
  simp_rw [← Finset.prod_pow]
  rw [sum_pi_mul_prod (f := fun i σ ↦
    Real.exp ((scheduleTemp n h A β₁ β₂ i.succ - scheduleMid n h A β₁ β₂ i) *
      (M.hamiltonian σ : ℝ)) ^ 2)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsq : ∀ σ : V → 𝒜,
      Real.exp ((scheduleTemp n h A β₁ β₂ i.succ - scheduleMid n h A β₁ β₂ i) *
        (M.hamiltonian σ : ℝ)) ^ 2 =
      Real.exp ((scheduleTemp n h A β₁ β₂ i.succ - scheduleTemp n h A β₁ β₂ i.castSucc) *
        (M.hamiltonian σ : ℝ)) := fun σ ↦ by
    rw [sq, ← Real.exp_add]
    congr 1
    unfold scheduleMid
    ring
  simp_rw [hsq]
  rw [expect_gibbs_exp_mul]
  congr 2
  ring

private theorem chebyshev_iid_avg {S : Type*} [Fintype S] (μ : PMF S) (g : S → ℝ)
    {m : ℝ} {K : ℕ} (hK : 0 < K) (hm : 0 < m)
    (hmean : ∑ x, (μ x).toReal * g x = m)
    (hsq : ∑ x, (μ x).toReal * g x ^ 2 ≤ 9 * m ^ 2)
    {ε : ℝ} (hε : 0 < ε) (hKM : 2048 / ε ^ 2 ≤ (K : ℝ)) :
    ((pi fun _ : Fin K ↦ μ).toOuterMeasure
      {xs | ε / 4 * m ≤ |(∑ r : Fin K, g (xs r)) / (K : ℝ) - m|}).toReal ≤ 1 / 16 := by
  classical
  set P := pi fun _ : Fin K ↦ μ
  set avg : (Fin K → S) → ℝ := fun xs ↦ (∑ r : Fin K, g (xs r)) / (K : ℝ)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hE1 : ∑ xs, (P xs).toReal * avg xs = m := by
    have hdiv : ∀ xs, (P xs).toReal * avg xs = ((P xs).toReal * ∑ r : Fin K, g (xs r)) / (K : ℝ) :=
      fun xs ↦ by simp only [avg, mul_div_assoc]
    simp_rw [hdiv, ← Finset.sum_div]
    rw [sum_pi_mul_sum (p := fun _ : Fin K ↦ μ) (score := fun _ ↦ g)]
    simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hE2 : ∑ xs, (P xs).toReal * avg xs ^ 2 ≤ m ^ 2 + 8 * m ^ 2 / (K : ℝ) := by
    have havgSq : ∀ xs, (P xs).toReal * avg xs ^ 2 =
        ((P xs).toReal * (∑ r : Fin K, g (xs r)) ^ 2) / (K : ℝ) ^ 2 := fun xs ↦ by
      simp only [avg, div_pow, mul_div_assoc]
    simp_rw [havgSq, ← Finset.sum_div]
    rw [sum_pi_mul_sum_sq, Fintype.card_fin, hmean]
    have hbound :
        (K : ℝ) * ∑ a, (μ a).toReal * g a ^ 2 + ((K : ℝ) * ((K : ℝ) - 1)) * m ^ 2 ≤
          (K : ℝ) * (9 * m ^ 2) + ((K : ℝ) * ((K : ℝ) - 1)) * m ^ 2 := by
      gcongr
    calc
      ((K : ℝ) * ∑ a, (μ a).toReal * g a ^ 2 + ((K : ℝ) * ((K : ℝ) - 1)) * m ^ 2) / (K : ℝ) ^ 2
        ≤ ((K : ℝ) * (9 * m ^ 2) + ((K : ℝ) * ((K : ℝ) - 1)) * m ^ 2) / (K : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hbound (by positivity)
      _ = m ^ 2 + 8 * m ^ 2 / (K : ℝ) := by field_simp; ring
  have hvar : ∑ xs, (P xs).toReal * (avg xs - m) ^ 2 ≤ 8 * m ^ 2 / (K : ℝ) := by
    have hexp : ∀ xs, (P xs).toReal * (avg xs - m) ^ 2 =
        (P xs).toReal * avg xs ^ 2 - 2 * m * ((P xs).toReal * avg xs) + m ^ 2 * (P xs).toReal :=
      fun xs ↦ by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_toReal, mul_one, hE1]
    linarith
  rw [toOuterMeasure_toReal_eq_sum_ite]
  have hc : 0 < ε / 4 * m := by positivity
  have hcheb := sum_mul_ite_le_sum_mul_sq_div P avg m hc
    (fun xs ↦ ε / 4 * m ≤ |avg xs - m|) (fun _ h ↦ h)
  refine hcheb.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have h128 : 128 ≤ (K : ℝ) * ε ^ 2 / 16 := by
    have hmul : 2048 ≤ (K : ℝ) * ε ^ 2 := (div_le_iff₀ (by positivity)).mp hKM
    linarith
  calc
    ∑ xs, (P xs).toReal * (avg xs - m) ^ 2 ≤ 8 * m ^ 2 / (K : ℝ) := hvar
    _ ≤ 1 / 16 * (ε / 4 * m) ^ 2 := by
      rw [div_le_iff₀ hKpos]
      have hmul : 2048 ≤ (K : ℝ) * ε ^ 2 := (div_le_iff₀ (by positivity)).mp hKM
      nlinarith [sq_nonneg m]

end Estimator

/-- **Theorem 3 (`simulatedAnnealingTheorem`, Section 2.4, lines 151–153)**:
For any `GibbsModel` `M` with `|𝒮| ≤ max(A, 2) ^ n` and `maxEnergy ≤ h`, and any inverse
temperatures `0 ≤ β₁ < β₂` and `0 < ε ≤ 1`, the non-adaptive paired-product estimator computed
solely from the Hamiltonians of `2 · L · M = Õ(n / ε²)` independent exact Gibbs samples at
precomputed temperatures in `[β₁, β₂]` approximates `Z(β₂) / Z(β₁)` within multiplicative error `ε`
with probability at least `7 / 8` (hence `≥ 3 / 4`). -/
theorem simulatedAnnealingTheorem {V 𝒜 : Type*} [Finite V] [Finite 𝒜]
    (M : GibbsModel V 𝒜) {n h A : ℕ} {β₁ β₂ ε : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hcard : (M.states.card : ℝ) ≤ (max (A : ℝ) 2) ^ n) (hE : M.maxEnergy ≤ h) :
    let L := scheduleLen n h A
    let K := annealingTrials ε
    let μW := pi (fun _ : Fin K ↦
      pi (fun i : Fin L ↦ M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.castSucc)))
    let μV := pi (fun _ : Fin K ↦
      pi (fun i : Fin L ↦ M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.succ)))
    let joint := μW.bind fun xW ↦ μV.map (xW, ·)
    (7 / 8 : ℝ) ≤ (joint.toOuterMeasure
      {p | let est := pairedProductRatio n h A β₁ β₂ ε
            (fun r i ↦ M.hamiltonian (p.1 r i)) (fun r i ↦ M.hamiltonian (p.2 r i))
           (1 - ε) * (M.partitionFunction β₂ / M.partitionFunction β₁) ≤ est ∧
           est ≤ (1 + ε) * (M.partitionFunction β₂ / M.partitionFunction β₁)}).toReal := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite 𝒜
  intro L K μW μV joint
  have hKpos : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hKge : 2048 / ε ^ 2 ≤ (K : ℝ) := Nat.le_ceil _
  set mW := ∏ i : Fin L, M.partitionFunction (scheduleMid n h A β₁ β₂ i) /
      M.partitionFunction (scheduleTemp n h A β₁ β₂ i.castSucc)
  set mV := ∏ i : Fin L, M.partitionFunction (scheduleMid n h A β₁ β₂ i) /
      M.partitionFunction (scheduleTemp n h A β₁ β₂ i.succ)
  have hmWpos : 0 < mW :=
    Finset.prod_pos fun i _ ↦ div_pos (M.partitionFunction_pos _) (M.partitionFunction_pos _)
  have hmVpos : 0 < mV :=
    Finset.prod_pos fun i _ ↦ div_pos (M.partitionFunction_pos _) (M.partitionFunction_pos _)
  have hratio : mW / mV = M.partitionFunction β₂ / M.partitionFunction β₁ := by
    have hprod :
        mW / mV = ∏ i : Fin L,
          M.partitionFunction (scheduleTemp n h A β₁ β₂ i.succ) /
            M.partitionFunction (scheduleTemp n h A β₁ β₂ i.castSucc) := by
      simp only [mW, mV, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have h1 := (M.partitionFunction_pos (scheduleMid n h A β₁ β₂ i)).ne'
      have h2 := (M.partitionFunction_pos (scheduleTemp n h A β₁ β₂ i.castSucc)).ne'
      have h3 := (M.partitionFunction_pos (scheduleTemp n h A β₁ β₂ i.succ)).ne'
      field_simp
    rw [hprod]
    have htele : ∀ (m : ℕ) (f : Fin (m + 1) → ℝ), (∀ i, f i ≠ 0) →
        ∏ i : Fin m, (f i.succ / f i.castSucc) = f (Fin.last m) / f 0 := by
      intro m
      induction m with
      | zero => intro f hf; simp [div_self (hf 0)]
      | succ m ih =>
        intro f hf
        rw [Fin.prod_univ_castSucc]
        have hstep : ∏ i : Fin m, (f i.castSucc.succ / f i.castSucc.castSucc) =
            f (Fin.last m).castSucc / f 0 := by
          simpa only [Fin.succ_castSucc, Fin.castSucc_zero] using
            ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)
        rw [hstep]
        have hlast := hf (Fin.last m).castSucc
        have h0 := hf 0
        have hs : (Fin.last m).succ = Fin.last (m + 1) := rfl
        rw [hs]
        field_simp
    rw [htele L (fun i ↦ M.partitionFunction (scheduleTemp n h A β₁ β₂ i))
      (fun i ↦ (M.partitionFunction_pos _).ne'), scheduleTemp_last, scheduleTemp_zero]
  -- Bound second moment ratios by `exp(3/2) ≤ 9`.
  have hrelSq :
      (∏ i : Fin L,
        M.partitionFunction (scheduleTemp n h A β₁ β₂ i.castSucc) *
          M.partitionFunction (scheduleTemp n h A β₁ β₂ i.succ) /
          M.partitionFunction (scheduleMid n h A β₁ β₂ i) ^ 2) ≤ 9 := by
    have hlogProd :
        Real.log (∏ i : Fin L,
          M.partitionFunction (scheduleTemp n h A β₁ β₂ i.castSucc) *
            M.partitionFunction (scheduleTemp n h A β₁ β₂ i.succ) /
            M.partitionFunction (scheduleMid n h A β₁ β₂ i) ^ 2) =
        ∑ i : Fin L,
          (Real.log (M.partitionFunction (scheduleTemp n h A β₁ β₂ i.castSucc)) +
           Real.log (M.partitionFunction (scheduleTemp n h A β₁ β₂ i.succ)) -
           2 * Real.log (M.partitionFunction (scheduleMid n h A β₁ β₂ i))) := by
      rw [Real.log_prod (fun i _ ↦ (div_pos (mul_pos (M.partitionFunction_pos _)
        (M.partitionFunction_pos _)) (pow_pos (M.partitionFunction_pos _) 2)).ne')]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.log_div (mul_pos (M.partitionFunction_pos _) (M.partitionFunction_pos _)).ne'
        (pow_pos (M.partitionFunction_pos _) 2).ne',
        Real.log_mul (M.partitionFunction_pos _).ne' (M.partitionFunction_pos _).ne',
        Real.log_pow]
      ring
    have hpos : 0 < ∏ i : Fin L,
        M.partitionFunction (scheduleTemp n h A β₁ β₂ i.castSucc) *
          M.partitionFunction (scheduleTemp n h A β₁ β₂ i.succ) /
          M.partitionFunction (scheduleMid n h A β₁ β₂ i) ^ 2 :=
      Finset.prod_pos fun i _ ↦ div_pos (mul_pos (M.partitionFunction_pos _)
        (M.partitionFunction_pos _)) (pow_pos (M.partitionFunction_pos _) 2)
    have hsumLe := sum_schedule_log_second_diff_le M hβ₁ hβ.le hcard hE
    have hexp : Real.exp (3 / 2 : ℝ) ≤ 9 := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc
        Real.exp (3 / 2 : ℝ) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
        _ = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 2
        _ = 9 := by norm_num
    calc
      _ = Real.exp (Real.log _) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (3 / 2) := Real.exp_le_exp.mpr (hlogProd ▸ hsumLe)
      _ ≤ 9 := hexp
  have hsqW :
      ∑ x : Fin L → (V → 𝒜),
        (pi (fun i : Fin L ↦ M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.castSucc)) x).toReal *
        (pairedW n h A β₁ β₂ (fun i ↦ M.hamiltonian (x i))) ^ 2 ≤ 9 * mW ^ 2 := by
    rw [expect_pairedW_sq]
    have hfac :
        ∏ i : Fin L, M.partitionFunction (scheduleTemp n h A β₁ β₂ i.succ) /
          M.partitionFunction (scheduleTemp n h A β₁ β₂ i.castSucc) =
        (∏ i : Fin L,
          M.partitionFunction (scheduleTemp n h A β₁ β₂ i.castSucc) *
            M.partitionFunction (scheduleTemp n h A β₁ β₂ i.succ) /
            M.partitionFunction (scheduleMid n h A β₁ β₂ i) ^ 2) * mW ^ 2 := by
      simp only [mW, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have h1 := (M.partitionFunction_pos (scheduleMid n h A β₁ β₂ i)).ne'
      have h2 := (M.partitionFunction_pos (scheduleTemp n h A β₁ β₂ i.castSucc)).ne'
      field_simp
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hrelSq (sq_nonneg mW)
  have hsqV :
      ∑ x : Fin L → (V → 𝒜),
        (pi (fun i : Fin L ↦ M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.succ)) x).toReal *
        (pairedV n h A β₁ β₂ (fun i ↦ M.hamiltonian (x i))) ^ 2 ≤ 9 * mV ^ 2 := by
    rw [expect_pairedV_sq]
    have hfac :
        ∏ i : Fin L, M.partitionFunction (scheduleTemp n h A β₁ β₂ i.castSucc) /
          M.partitionFunction (scheduleTemp n h A β₁ β₂ i.succ) =
        (∏ i : Fin L,
          M.partitionFunction (scheduleTemp n h A β₁ β₂ i.castSucc) *
            M.partitionFunction (scheduleTemp n h A β₁ β₂ i.succ) /
            M.partitionFunction (scheduleMid n h A β₁ β₂ i) ^ 2) * mV ^ 2 := by
      simp only [mV, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have h1 := (M.partitionFunction_pos (scheduleMid n h A β₁ β₂ i)).ne'
      have h2 := (M.partitionFunction_pos (scheduleTemp n h A β₁ β₂ i.succ)).ne'
      field_simp
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hrelSq (sq_nonneg mV)
  have hbadW := chebyshev_iid_avg
    (pi (fun i : Fin L ↦ M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.castSucc)))
    (fun x ↦ pairedW n h A β₁ β₂ (fun i ↦ M.hamiltonian (x i)))
    hKpos hmWpos (expect_pairedW M n h A β₁ β₂) hsqW hε hKge
  have hbadV := chebyshev_iid_avg
    (pi (fun i : Fin L ↦ M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.succ)))
    (fun x ↦ pairedV n h A β₁ β₂ (fun i ↦ M.hamiltonian (x i)))
    hKpos hmVpos (expect_pairedV M n h A β₁ β₂) hsqV hε hKge
  -- Combine good events for `W̄` and `V̄` via union bound!
  set goodSet : Set ((Fin K → Fin L → V → 𝒜) × (Fin K → Fin L → V → 𝒜)) :=
    {p | let est := pairedProductRatio n h A β₁ β₂ ε
          (fun r i ↦ M.hamiltonian (p.1 r i)) (fun r i ↦ M.hamiltonian (p.2 r i))
         (1 - ε) * (M.partitionFunction β₂ / M.partitionFunction β₁) ≤ est ∧
         est ≤ (1 + ε) * (M.partitionFunction β₂ / M.partitionFunction β₁)}
  set badW : Set (Fin K → Fin L → V → 𝒜) :=
    {xW | ε / 4 * mW ≤
      |(∑ r : Fin K, pairedW n h A β₁ β₂ (fun i ↦ M.hamiltonian (xW r i))) / (K : ℝ) - mW|}
  set badV : Set (Fin K → Fin L → V → 𝒜) :=
    {xV | ε / 4 * mV ≤
      |(∑ r : Fin K, pairedV n h A β₁ β₂ (fun i ↦ M.hamiltonian (xV r i))) / (K : ℝ) - mV|}
  have hsub : goodSetᶜ ⊆ (Prod.fst ⁻¹' badW) ∪ (Prod.snd ⁻¹' badV) := by
    intro ⟨xW, xV⟩ hnot
    by_contra hmem
    rw [Set.mem_union, not_or] at hmem
    have hWlt :
        |(∑ r : Fin K, pairedW n h A β₁ β₂ (fun i ↦ M.hamiltonian (xW r i))) / (K : ℝ) - mW| <
          ε / 4 * mW := lt_of_not_ge hmem.1
    have hVlt :
        |(∑ r : Fin K, pairedV n h A β₁ β₂ (fun i ↦ M.hamiltonian (xV r i))) / (K : ℝ) - mV| <
          ε / 4 * mV := lt_of_not_ge hmem.2
    rw [abs_lt] at hWlt hVlt
    set wBar := (∑ r : Fin K, pairedW n h A β₁ β₂ (fun i ↦ M.hamiltonian (xW r i))) / (K : ℝ)
    set vBar := (∑ r : Fin K, pairedV n h A β₁ β₂ (fun i ↦ M.hamiltonian (xV r i))) / (K : ℝ)
    have hvPos : 0 < vBar := by nlinarith
    apply hnot
    change (1 - ε) * (M.partitionFunction β₂ / M.partitionFunction β₁) ≤ wBar / vBar ∧
      wBar / vBar ≤ (1 + ε) * (M.partitionFunction β₂ / M.partitionFunction β₁)
    rw [← hratio]
    constructor
    · rw [le_div_iff₀ hvPos]
      have h1 : (1 - ε) * (1 + ε / 4) ≤ 1 - ε / 4 := by nlinarith
      have h2 : (1 - ε) * (mW / mV) * vBar ≤ (1 - ε) * (mW / mV) * ((1 + ε / 4) * mV) := by
        have : 0 ≤ (1 - ε) * (mW / mV) := mul_nonneg (by linarith) (div_pos hmWpos hmVpos).le
        nlinarith
      have h3 : (1 - ε) * (mW / mV) * ((1 + ε / 4) * mV) = (1 - ε) * (1 + ε / 4) * mW := by
        field_simp
      nlinarith
    · rw [div_le_iff₀ hvPos]
      have h1 : 1 + ε / 4 ≤ (1 + ε) * (1 - ε / 4) := by nlinarith
      have h2 : (1 + ε) * (mW / mV) * ((1 - ε / 4) * mV) ≤ (1 + ε) * (mW / mV) * vBar := by
        have : 0 ≤ (1 + ε) * (mW / mV) := mul_nonneg (by linarith) (div_pos hmWpos hmVpos).le
        nlinarith
      have h3 : (1 + ε) * (mW / mV) * ((1 - ε / 4) * mV) = (1 + ε) * (1 - ε / 4) * mW := by
        field_simp
      nlinarith
  have hbad_le : (joint.toOuterMeasure goodSetᶜ).toReal ≤ 1 / 8 := by
    have hmono : joint.toOuterMeasure goodSetᶜ ≤
        joint.toOuterMeasure (Prod.fst ⁻¹' badW) + joint.toOuterMeasure (Prod.snd ⁻¹' badV) :=
      calc
        joint.toOuterMeasure goodSetᶜ
          ≤ joint.toOuterMeasure ((Prod.fst ⁻¹' badW) ∪ (Prod.snd ⁻¹' badV)) :=
            joint.toOuterMeasure.mono hsub
        _ ≤ joint.toOuterMeasure (Prod.fst ⁻¹' badW) + joint.toOuterMeasure (Prod.snd ⁻¹' badV) :=
            MeasureTheory.measure_union_le _ _
    have hfst : joint.toOuterMeasure (Prod.fst ⁻¹' badW) = μW.toOuterMeasure badW := by
      have hmap : joint.map Prod.fst = μW := by
        simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
        have hconst : ∀ a : Fin K → Fin L → V → 𝒜, μV.map (fun _ ↦ a) = PMF.pure a :=
          fun a ↦ PMF.map_const μV a
        simp_rw [hconst, PMF.bind_pure]
      rw [← hmap, PMF.toOuterMeasure_map_apply]
    have hsnd : joint.toOuterMeasure (Prod.snd ⁻¹' badV) = μV.toOuterMeasure badV := by
      have hmap : joint.map Prod.snd = μV := by
        simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
        exact PMF.map_id μV
      rw [← hmap, PMF.toOuterMeasure_map_apply]
    rw [hfst, hsnd] at hmono
    have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩) hmono
    rw [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)] at htoReal
    linarith
  have hcompl := toOuterMeasure_toReal_add_compl joint goodSet
  linarith

section ApproxEstimator

variable {V 𝒜 : Type*} [Fintype V] [DecidableEq V] [Fintype 𝒜]

/-- **Approximate-sampling precision theorem (Section 2.4 + Section 3.1.1, line 229)**:
If each sample distribution `νW r i` (resp. `νV r i`) is within statistical distance `δ` of the
exact Gibbs distribution at `scheduleTemp n h A β₁ β₂ i.castSucc` (resp. `i.succ`), with
`annealingSampleCount n h A ε * δ ≤ 1 / 8`, then the paired-product ratio estimator achieves
multiplicative error `ε` with probability at least `3 / 4`. -/
theorem simulatedAnnealingTheorem_approx (M : GibbsModel V 𝒜) {n h A : ℕ} {β₁ β₂ ε δ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ)
    (hcard : (M.states.card : ℝ) ≤ (max (A : ℝ) 2) ^ n) (hE : M.maxEnergy ≤ h)
    (νW νV : Fin (annealingTrials ε) → Fin (scheduleLen n h A) → PMF (V → 𝒜))
    (hνW : ∀ r i, dist (νW r i) (M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.castSucc)) ≤ δ)
    (hνV : ∀ r i, dist (νV r i) (M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.succ)) ≤ δ)
    (hδk : (annealingSampleCount n h A ε : ℝ) * δ ≤ 1 / 8) :
    let jointApprox := (pi fun r ↦ pi (νW r)).bind fun xW ↦ (pi fun r ↦ pi (νV r)).map (xW, ·)
    (3 / 4 : ℝ) ≤ (jointApprox.toOuterMeasure
      {p | let est := pairedProductRatio n h A β₁ β₂ ε
            (fun r i ↦ M.hamiltonian (p.1 r i)) (fun r i ↦ M.hamiltonian (p.2 r i))
           (1 - ε) * (M.partitionFunction β₂ / M.partitionFunction β₁) ≤ est ∧
           est ≤ (1 + ε) * (M.partitionFunction β₂ / M.partitionFunction β₁)}).toReal := by
  classical
  intro jointApprox
  let L := scheduleLen n h A
  let K := annealingTrials ε
  let μW := pi (fun _ : Fin K ↦
    pi (fun i : Fin L ↦ M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.castSucc)))
  let μV := pi (fun _ : Fin K ↦
    pi (fun i : Fin L ↦ M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.succ)))
  let jointExact := μW.bind fun xW ↦ μV.map (xW, ·)
  let νWProd := pi fun r : Fin K ↦ pi (νW r)
  let νVProd := pi fun r : Fin K ↦ pi (νV r)
  let E : Set ((Fin K → Fin L → V → 𝒜) × (Fin K → Fin L → V → 𝒜)) :=
    {p | let est := pairedProductRatio n h A β₁ β₂ ε
          (fun r i ↦ M.hamiltonian (p.1 r i)) (fun r i ↦ M.hamiltonian (p.2 r i))
         (1 - ε) * (M.partitionFunction β₂ / M.partitionFunction β₁) ≤ est ∧
         est ≤ (1 + ε) * (M.partitionFunction β₂ / M.partitionFunction β₁)}
  have hdistW : dist νWProd μW ≤ (K : ℝ) * (L : ℝ) * δ := by
    calc
      dist νWProd μW ≤ ∑ r : Fin K, dist (pi (νW r))
          (pi (fun i : Fin L ↦ M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.castSucc))) :=
        dist_pi_le_sum _ _
      _ ≤ ∑ _r : Fin K, ((L : ℝ) * δ) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        calc
          dist (pi (νW r)) (pi (fun i : Fin L ↦ M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.castSucc)))
            ≤ ∑ i : Fin L, dist (νW r i) (M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.castSucc)) :=
              dist_pi_le_sum _ _
          _ ≤ ∑ _i : Fin L, δ := Finset.sum_le_sum fun i _ ↦ hνW r i
          _ = (L : ℝ) * δ := by simp
      _ = (K : ℝ) * (L : ℝ) * δ := by simp [mul_assoc]
  have hdistV : dist νVProd μV ≤ (K : ℝ) * (L : ℝ) * δ := by
    calc
      dist νVProd μV ≤ ∑ r : Fin K, dist (pi (νV r))
          (pi (fun i : Fin L ↦ M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.succ))) :=
        dist_pi_le_sum _ _
      _ ≤ ∑ _r : Fin K, ((L : ℝ) * δ) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        calc
          dist (pi (νV r)) (pi (fun i : Fin L ↦ M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.succ)))
            ≤ ∑ i : Fin L, dist (νV r i) (M.gibbsPMF (scheduleTemp n h A β₁ β₂ i.succ)) :=
              dist_pi_le_sum _ _
          _ ≤ ∑ _i : Fin L, δ := Finset.sum_le_sum fun i _ ↦ hνV r i
          _ = (L : ℝ) * δ := by simp
      _ = (K : ℝ) * (L : ℝ) * δ := by simp [mul_assoc]
  have hcW : CoupledWithin μW νWProd (ENNReal.ofReal ((K : ℝ) * (L : ℝ) * δ)) :=
    (Cslib.Probability.closeTo_of_dist_le_ofReal (dist_comm νWProd μW ▸ hdistW)).coupledWithin
  have hcV : CoupledWithin μV νVProd (ENNReal.ofReal ((K : ℝ) * (L : ℝ) * δ)) :=
    (Cslib.Probability.closeTo_of_dist_le_ofReal (dist_comm νVProd μV ▸ hdistV)).coupledWithin
  have hcJoint : CoupledWithin jointExact jointApprox
      (ENNReal.ofReal ((K : ℝ) * (L : ℝ) * δ) + ENNReal.ofReal ((K : ℝ) * (L : ℝ) * δ)) :=
    hcW.map₂ hcV Prod.mk
  have hle := hcJoint.toOuterMeasure_le E
  have htoReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _,
      ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩⟩) hle
  rw [ENNReal.toReal_add (toOuterMeasure_ne_top _ _)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at htoReal
  have hexact := simulatedAnnealingTheorem M hβ₁ hβ hε hε1 hcard hE
  have hcount : (annealingSampleCount n h A ε : ℝ) * δ = 2 * ((K : ℝ) * (L : ℝ) * δ) := by
    unfold annealingSampleCount
    push_cast
    ring
  linarith

end ApproxEstimator

/-- Bridge for estimating `Z(∞)` from a sufficiently large finite temperature
`β_inf ≥ log (4 * |𝒮| / ε)`: when `1 ≤ Z(∞)` and `0 < ε ≤ 1`, an `(ε / 3)`-multiplicative
approximation of `Z(β_inf)` is an `ε`-multiplicative approximation of `Z(∞)`. -/
theorem approx_partitionFunctionInfty_of_large_beta {V 𝒜 : Type*}
    (M : GibbsModel V 𝒜) {ε est : ℝ}
    (hZinf : 1 ≤ M.partitionFunctionInfty) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : Real.log (4 * (M.states.card : ℝ) / ε) ≤ β)
    (hlo : (1 - ε / 3) * M.partitionFunction β ≤ est)
    (hhi : est ≤ (1 + ε / 3) * M.partitionFunction β) :
    (1 - ε) * M.partitionFunctionInfty ≤ est ∧ est ≤ (1 + ε) * M.partitionFunctionInfty := by
  have hcardpos : (0 : ℝ) < (M.states.card : ℝ) := by exact_mod_cast M.states_nonempty.card_pos
  have hZlo : M.partitionFunctionInfty ≤ M.partitionFunction β :=
    M.partitionFunctionInfty_le_partitionFunction β
  have hZhi : M.partitionFunction β ≤ (1 + ε / 4) * M.partitionFunctionInfty := by
    have hexp : (M.states.card : ℝ) * Real.exp (-β) ≤ ε / 4 := by
      have h1 : Real.exp (Real.log (4 * (M.states.card : ℝ) / ε)) ≤ Real.exp β :=
        Real.exp_le_exp.mpr hβ
      rw [Real.exp_log (by positivity)] at h1
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos β)]
      have h2 := (div_le_iff₀ hε).mp h1
      linarith
    have hadd := M.partitionFunction_le_ground_add hβ0
    nlinarith
  constructor
  · nlinarith
  · calc
      est ≤ (1 + ε / 3) * ((1 + ε / 4) * M.partitionFunctionInfty) :=
        hhi.trans (mul_le_mul_of_nonneg_left hZhi (by positivity))
      _ ≤ (1 + ε) * M.partitionFunctionInfty := by nlinarith

end Papers.arxiv_2508_13083
