module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinki Pradhan, Sampriti Roy, "Distribution
   Testing Meets Sum Estimation", arXiv:2504.15153, https://arxiv.org/abs/2504.15153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Papers.arxiv_2504_15153.Defs
public import Papers.arxiv_2504_15153.Preliminaries

import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Hybrid-Model Support Size Estimation, Weight Covers, Refutation & Repair

Formalization of Section 4 (`Estimating support size of the universe using hybrid model`,
`main.tex:321-432`) of `arXiv:2504.15153`:

1. **Algorithm 3 (`alg:estimate_neigh`, `main.tex:352-371`) and Theorem 8 (`main.tex:372-384`)**:
   Estimates `|U_ε(i)| / n` to within `α = ε^3 / (log(n/ε) * log(log(n/ε)))` with probability at
   least `9/10` using `O(log^2(n/ε) * log^2(log(n/ε)) / ε^6)` uniform samples from `[n]`,
   proved unconditionally via Lemma 3 (`hoeffding_inequality`).

2. **Lemma 10 (`lem: weight_cover`, `main.tex:392-394`, citing [CRS15]) and Lemma 11
   (`lem: weightcover_new`, `main.tex:396-398`)**:
   Proves unconditionally under standard Lean axioms (via geometric probability bucketing and a
   union bound over heavy buckets) that `m = O((log(n/ε) / ε^2) * log(log(n/ε) / ε))` i.i.d.
   samples from `D` (or weighted samples from `w`) form an `(ε/c, ε/c)`-weight cover with
   probability at least `99/100`.

3. **Algorithm 4 (`alg:estimate_sup`, `main.tex:399-416`) and Theorem 12 (`main.tex:417-432`) —
   Case-2 Disproof (`SOURCE_REFUTED`)**:
   Algorithm 4 sums `n * f_hat_i` over `i ∈ R`, conflating `∑_{i ∈ R} |U_ε(i)|` with
   `|⋃_{i ∈ R} U_ε(i)|` (`main.tex:426`). On the uniform universe `w ≡ 1` (which satisfies
   `min_{x ∈ supp} w(x) = 1 = W/n` and has support size `k = n`), every `i ∈ R` has
   `U_ε(i) = Finset.univ` and `f_hat_i = 1` deterministically:
   - `not_alg4Multiset_spec`: over the multiset sample sequence `R` of any size `m ≥ 2`,
     Algorithm 4 outputs `m * n ≥ 2n > k + εn` with probability `1` (success probability `0`).
   - `not_alg4Dedup_spec`: even deduplicating `R` to a `Finset`, for any `n ≥ 2` and `m ≥ 3`,
     Algorithm 4 exceeds `k + εn` with probability `≥ 1 - n^(1 - m) ≥ 3/4` (success probability
     `≤ 1/4 < 2/3`).

4. **Repaired Union-Cover Hybrid Support Size Estimator (`estimateSupportSizeUnion_spec`)**:
   Replaces the double-counting sum `∑_{i ∈ R} n * f_hat_i` with a single uniform sample
   estimating `|⋃_{i ∈ R} U_ε(i)| / n` using `O(1/ε^2)` uniform samples and
   `weightCoverSampleCount n ε 1` weighted samples, proving `k - 2εn ≤ k_hat ≤ k + εn` with
   probability at least `98/100 ≥ 2/3`.
-/

public section

namespace Papers.arxiv_2504_15153

open scoped BigOperators ENNReal
open Cslib.Probability.PMF

/-! ### Algorithm 3 (`alg:estimate_neigh`) and Theorem 8 (`main.tex:352-384`) -/

/-- Additive accuracy parameter `α = ε^3 / (log(n/ε) * log(log(n/ε)))` in Algorithm 3
(`main.tex:355,373`). -/
public noncomputable def neighborhoodError (n : ℕ) (ε : ℝ) : ℝ :=
  ε ^ 3 / (Real.log ((n : ℝ) / ε) * Real.log (Real.log ((n : ℝ) / ε)))

/-- Sample count `⌈log 20 / (2 * α^2)⌉` for Algorithm 3 (`main.tex:373,378`). -/
public noncomputable def neighborhoodSampleCount (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log 20 / (2 * (neighborhoodError n ε) ^ 2))

/-- For `n ≥ 3` and `0 < ε < 1`, `n / ε > e`, so `neighborhoodError n ε > 0`. -/
public theorem neighborhoodError_pos {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < neighborhoodError n ε := by
  unfold neighborhoodError
  have hne : Real.exp 1 < (n : ℝ) / ε := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hdiv : (3 : ℝ) < (n : ℝ) / ε := by
      rw [lt_div_iff₀ hε0]
      nlinarith
    exact lt_trans hlt hdiv
  have hlog1 : 1 < Real.log ((n : ℝ) / ε) := by
    have h := Real.log_lt_log (Real.exp_pos 1) hne
    rwa [Real.log_exp] at h
  have hlog2 : 0 < Real.log (Real.log ((n : ℝ) / ε)) := Real.log_pos hlog1
  positivity

/-- Upper bound `S ≤ (log 20 / 2) * (log^2(n/ε) * log^2(log(n/ε)) / ε^6) + 1` matching
`O(log^2(n/ε) * log^2(log(n/ε)) / ε^6)` (`main.tex:373,378`). -/
public theorem neighborhoodSampleCount_le {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (neighborhoodSampleCount n ε : ℝ) ≤
      (Real.log 20 / 2) *
        ((Real.log ((n : ℝ) / ε)) ^ 2 * (Real.log (Real.log ((n : ℝ) / ε))) ^ 2 / ε ^ 6) + 1 := by
  have hα : 0 < neighborhoodError n ε := neighborhoodError_pos hn hε0 hε1
  have hlog20 : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
  have hnn : 0 ≤ Real.log 20 / (2 * (neighborhoodError n ε) ^ 2) := by positivity
  have hceil : (neighborhoodSampleCount n ε : ℝ) ≤
      Real.log 20 / (2 * (neighborhoodError n ε) ^ 2) + 1 :=
    (Nat.ceil_lt_add_one hnn).le
  have heq :
      Real.log 20 / (2 * (neighborhoodError n ε) ^ 2) =
      (Real.log 20 / 2) *
        ((Real.log ((n : ℝ) / ε)) ^ 2 * (Real.log (Real.log ((n : ℝ) / ε))) ^ 2 / ε ^ 6) := by
    unfold neighborhoodError
    have hεne : ε ≠ 0 := hε0.ne'
    have hne : Real.exp 1 < (n : ℝ) / ε := by
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hdiv : (3 : ℝ) < (n : ℝ) / ε := by rw [lt_div_iff₀ hε0]; nlinarith
      exact lt_trans hlt hdiv
    have hlog1 : 1 < Real.log ((n : ℝ) / ε) := by
      have h := Real.log_lt_log (Real.exp_pos 1) hne
      rwa [Real.log_exp] at h
    have hl1 : Real.log ((n : ℝ) / ε) ≠ 0 := by linarith
    have hl2 : Real.log (Real.log ((n : ℝ) / ε)) ≠ 0 := (Real.log_pos hlog1).ne'
    field_simp
  linarith

/-- Empirical fraction of `S` samples falling in `A ⊆ Fin n`. -/
public noncomputable def empiricalFrac {n S : ℕ} (A : Finset (Fin n)) (samples : Fin S → Fin n) :
    ℝ :=
  (∑ t : Fin S, if samples t ∈ A then (1 : ℝ) else 0) / (S : ℝ)

/-- Hoeffding concentration for empirical fraction of `S` i.i.d. uniform samples hitting any
subset `A ⊆ Fin n`. -/
public theorem uniform_empiricalFrac_hoeffding {n S : ℕ} (hn : 0 < n) (hS : 0 < S)
    (A : Finset (Fin n)) {α : ℝ} (hα : 0 ≤ α) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    ((iid (uniformOfFintype (Fin n)) S).toOuterMeasure
      {samples | α ≤ |empiricalFrac A samples - (A.card : ℝ) / (n : ℝ)|}).toReal ≤
      2 * Real.exp (-2 * (S : ℝ) * α ^ 2) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  let p : Fin S → PMF (Fin n) := fun _ => uniformOfFintype (Fin n)
  let X : Fin S → Fin n → ℝ := fun _ j => if j ∈ A then 1 else 0
  have hX : ∀ t j, X t j ∈ Set.Icc (0 : ℝ) 1 := by
    intro t j
    by_cases h : j ∈ A <;> simp [X, h]
  have hmean :
      ∑ y : Fin S → Fin n, ((pi p) y).toReal * ((∑ t : Fin S, X t (y t)) / (S : ℝ)) =
        (A.card : ℝ) / (n : ℝ) := by
    have hterm :
        ∀ t : Fin S,
          ∑ y : Fin S → Fin n, ((pi p) y).toReal * X t (y t) = (A.card : ℝ) / (n : ℝ) := by
      intro t
      have hmap : (pi p).map (fun y => y t) = uniformOfFintype (Fin n) := by
        simp [p]
      calc
        ∑ y : Fin S → Fin n, ((pi p) y).toReal * X t (y t)
          = ∑ j : Fin n, (((pi p).map (fun y => y t)) j).toReal * X t j := by
              rw [sum_map_mul]
        _ = ∑ j : Fin n, ((uniformOfFintype (Fin n)) j).toReal * X t j := by rw [hmap]
        _ = ∑ j : Fin n, if j ∈ A then (1 : ℝ) / (n : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
                ENNReal.toReal_natCast, X]
              by_cases hj : j ∈ A <;> simp [hj, one_div]
        _ = (A.card : ℝ) / (n : ℝ) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
                mul_one_div]
    calc
      ∑ y : Fin S → Fin n, ((pi p) y).toReal * ((∑ t : Fin S, X t (y t)) / (S : ℝ))
        = (∑ y : Fin S → Fin n, ∑ t : Fin S, ((pi p) y).toReal * X t (y t)) / (S : ℝ) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← mul_div_assoc, Finset.mul_sum]
      _ = (∑ t : Fin S, ∑ y : Fin S → Fin n, ((pi p) y).toReal * X t (y t)) / (S : ℝ) := by
            rw [Finset.sum_comm]
      _ = (∑ _t : Fin S, (A.card : ℝ) / (n : ℝ)) / (S : ℝ) := by
            congr 1
            exact Finset.sum_congr rfl fun t _ => hterm t
      _ = (A.card : ℝ) / (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_div_cancel_left₀ _ hS_pos.ne']
  have hhoeff := hoeffding_inequality hS p X (fun _ => 0) (fun _ => 1) hX hα
  rw [hmean] at hhoeff
  have hpi_eq : pi p = iid (uniformOfFintype (Fin n)) S := by
    ext v
    rw [pi_apply, ← piFin_const, piFin_apply]
  have hsum_sq : ∑ _t : Fin S, ((1 : ℝ) - 0) ^ 2 = (S : ℝ) := by
    simp
  rw [hpi_eq, hsum_sq] at hhoeff
  have hexp_eq : -2 * ((S : ℝ) * α) ^ 2 / (S : ℝ) = -2 * (S : ℝ) * α ^ 2 := by
    field_simp
  rw [hexp_eq] at hhoeff
  exact hhoeff

/-- Output distribution of Algorithm 3 (`Estimate Neighborhood Fraction`, `alg:estimate_neigh`,
`main.tex:352-371`). -/
public noncomputable def estimateNeighborhoodFracPMF {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (i : Fin n) (ε : ℝ) (S : ℕ) : PMF ℝ :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (iid (uniformOfFintype (Fin n)) S).map (empiricalFrac (neighborhood w ε i))

/-- **Theorem 8** (`main.tex:372-384`, Estimate Neighborhood Fraction): for `n ≥ 3`,
`0 < ε < 1`, and `S = neighborhoodSampleCount n ε = O(log^2(n/ε) log^2(log(n/ε)) / ε^6)`,
Algorithm 3 returns `f_hat` satisfying
`|U_ε(i)| / n - α ≤ f_hat ≤ |U_ε(i)| / n + α` with probability at least `9/10`, where
`α = ε^3 / (log(n/ε) * log(log(n/ε)))`. -/
public theorem estimate_neighborhood_fraction_theorem {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ)
    (i : Fin n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let hn0 : 0 < n := by omega
    let α := neighborhoodError n ε
    let S := neighborhoodSampleCount n ε
    ((S : ℝ) ≤
        (Real.log 20 / 2) *
          ((Real.log ((n : ℝ) / ε)) ^ 2 *
            (Real.log (Real.log ((n : ℝ) / ε))) ^ 2 / ε ^ 6) + 1) ∧
    (9 : ℝ) / 10 ≤
      ((estimateNeighborhoodFracPMF hn0 w i ε S).toOuterMeasure
        {f_hat | ((neighborhood w ε i).card : ℝ) / (n : ℝ) - α ≤ f_hat ∧
          f_hat ≤ ((neighborhood w ε i).card : ℝ) / (n : ℝ) + α}).toReal := by
  intro hn0 α S
  refine ⟨neighborhoodSampleCount_le hn hε0 hε1, ?_⟩
  have hα : 0 < α := neighborhoodError_pos hn hε0 hε1
  have hlog20 : 0 < Real.log 20 := Real.log_pos (by norm_num)
  have hS_ge : Real.log 20 / (2 * α ^ 2) ≤ (S : ℝ) := Nat.le_ceil _
  have hS_pos : 0 < S := by
    have hpos : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (by positivity) hS_ge
    exact_mod_cast hpos
  let _ : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  set μ := iid (uniformOfFintype (Fin n)) S
  set f := empiricalFrac (neighborhood w ε i)
  set Good : Set ℝ :=
    {f_hat | ((neighborhood w ε i).card : ℝ) / (n : ℝ) - α ≤ f_hat ∧
      f_hat ≤ ((neighborhood w ε i).card : ℝ) / (n : ℝ) + α}
  have hcompl_le : ((estimateNeighborhoodFracPMF hn0 w i ε S).toOuterMeasure Goodᶜ).toReal ≤
      1 / 10 := by
    have hpre :
        (estimateNeighborhoodFracPMF hn0 w i ε S).toOuterMeasure Goodᶜ =
          μ.toOuterMeasure (f ⁻¹' Goodᶜ) := by
      unfold estimateNeighborhoodFracPMF
      exact PMF.toOuterMeasure_map_apply f μ Goodᶜ
    have hsub :
        f ⁻¹' Goodᶜ ⊆
          {samples | α ≤ |f samples - ((neighborhood w ε i).card : ℝ) / (n : ℝ)|} := by
      intro samples hs
      rw [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq] at hs
      rw [Set.mem_ofPred_eq]
      by_contra hlt
      push Not at hlt
      rw [abs_lt] at hlt
      exact hs ⟨by linarith, by linarith⟩
    have hmono :
        (μ.toOuterMeasure (f ⁻¹' Goodᶜ)).toReal ≤
          (μ.toOuterMeasure
            {samples | α ≤ |f samples - ((neighborhood w ε i).card : ℝ) / (n : ℝ)|}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hsub)
    have hhoeff := uniform_empiricalFrac_hoeffding hn0 hS_pos (neighborhood w ε i) hα.le
    have hexp : 2 * Real.exp (-2 * (S : ℝ) * α ^ 2) ≤ 1 / 10 := by
      have hmul : Real.log 20 ≤ 2 * (S : ℝ) * α ^ 2 := by
        have h1 := (div_le_iff₀ (by positivity : 0 < 2 * α ^ 2)).mp hS_ge
        linarith
      calc
        2 * Real.exp (-2 * (S : ℝ) * α ^ 2)
          ≤ 2 * Real.exp (-Real.log 20) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
        _ = 1 / 10 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
    rw [hpre]
    exact le_trans hmono (le_trans hhoeff hexp)
  linarith [toOuterMeasure_toReal_add_compl (estimateNeighborhoodFracPMF hn0 w i ε S) Good]

/-! ### Lemma 10 (`lem: weight_cover`) and Lemma 11 (`lem: weightcover_new`, `main.tex:392-398`) -/

/-- Number of geometric probability buckets covering `(η / (2n), 1]`. -/
public noncomputable def weightCoverNumBuckets (n : ℕ) (η : ℝ) : ℕ :=
  max 1 (Nat.ceil (Real.log (2 * (n : ℝ) / η) / Real.log (1 + η)))

/-- Explicit sample count `m` for Lemma 10 (`lem: weight_cover`, `main.tex:393`):
`m = ⌈(2K / η) * log(100K)⌉` where `η = ε / c` and `K = weightCoverNumBuckets n η`
(matching `O((log(n/ε) / ε^2) * log(log(n/ε) / ε))`). -/
public noncomputable def weightCoverSampleCount (n : ℕ) (ε c : ℝ) : ℕ := by
  classical
  exact if 0 < ε / c ∧ ε / c < 1 then
    let η := ε / c
    let K := weightCoverNumBuckets n η
    Nat.ceil ((2 * (K : ℝ) / η) * Real.log (100 * (K : ℝ)))
  else 0

/-- Helper: `(1 - p)^m ≤ 1 / (100 * K)` when `η / (2K) ≤ p ≤ 1` and
`(2K / η) * log(100K) ≤ m`. -/
private lemma one_sub_pow_le_inv_hundred_K {p η : ℝ} {K m : ℕ} (hη : 0 < η) (hK : 0 < K)
    (hp : η / (2 * (K : ℝ)) ≤ p) (hp1 : p ≤ 1)
    (hm : (2 * (K : ℝ) / η) * Real.log (100 * (K : ℝ)) ≤ (m : ℝ)) :
    (1 - p) ^ m ≤ 1 / (100 * (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have h1 : 0 ≤ 1 - p := by linarith
  have h2 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  have hpow : (1 - p) ^ m ≤ Real.exp (-(m : ℝ) * p) := by
    calc
      (1 - p) ^ m ≤ (Real.exp (-p)) ^ m := pow_le_pow_left₀ h1 h2 m
      _ = Real.exp ((m : ℝ) * (-p)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(m : ℝ) * p) := by ring_nf
  have hlog_le : Real.log (100 * (K : ℝ)) ≤ (m : ℝ) * p := by
    have hmul : Real.log (100 * (K : ℝ)) ≤ (m : ℝ) * (η / (2 * (K : ℝ))) := by
      have hdiv : (2 * (K : ℝ)) * Real.log (100 * (K : ℝ)) / η ≤ (m : ℝ) := by
        rwa [← div_mul_eq_mul_div]
      have h3 := (div_le_iff₀ hη).mp hdiv
      have h4 : Real.log (100 * (K : ℝ)) * (2 * (K : ℝ)) ≤ (m : ℝ) * η := by linarith
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith
    exact le_trans hmul (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg m))
  calc
    (1 - p) ^ m ≤ Real.exp (-(m : ℝ) * p) := hpow
    _ ≤ Real.exp (-Real.log (100 * (K : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / (100 * (K : ℝ)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

/-- **Lemma 10** (`lem: weight_cover`, `main.tex:392-394`, [CRS15]): for any distribution `D`
over `Fin n` (`n ≥ 1`), any `ε ∈ (0, 1)`, and any fixed `c > 0`, an i.i.d. sample `R` of size
`m = weightCoverSampleCount n ε c = O((log(n/ε) / ε^2) * log(log(n/ε) / ε))` drawn from `D`
is an `(ε/c, ε/c)`-weight cover of `D` with probability at least `99/100`. -/
public theorem weight_cover_lemma {n : ℕ} (hn : 0 < n) (D : PMF (Fin n)) {ε c : ℝ}
    (hε0 : 0 < ε) (hc : 0 < c) :
    (99 : ℝ) / 100 ≤
      ((iid D (weightCoverSampleCount n ε c)).toOuterMeasure
        {r : Fin (weightCoverSampleCount n ε c) → Fin n |
          IsWeightCover D (ε / c) (ε / c) (Finset.univ.image r)}).toReal := by
  classical
  set η := ε / c
  have hη0 : 0 < η := div_pos hε0 hc
  by_cases hη1 : η < 1
  · -- Non-trivial case `0 < η < 1`: geometric bucketing over `(η / (2n), 1]`.
    have hm_eq : weightCoverSampleCount n ε c =
        Nat.ceil ((2 * (weightCoverNumBuckets n η : ℝ) / η) *
          Real.log (100 * (weightCoverNumBuckets n η : ℝ))) := by
      simp [weightCoverSampleCount, η, hη0, hη1]
    set K := weightCoverNumBuckets n η
    set m := weightCoverSampleCount n ε c
    have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)
    have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog1η : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
    have hpow_ge : 2 * (n : ℝ) / η ≤ (1 + η) ^ K := by
      have hK_nat : Nat.ceil (Real.log (2 * (n : ℝ) / η) / Real.log (1 + η)) ≤ K :=
        le_max_right 1 _
      have hK_ge : Real.log (2 * (n : ℝ) / η) / Real.log (1 + η) ≤ (K : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hK_nat)
      have hmul : Real.log (2 * (n : ℝ) / η) ≤ (K : ℝ) * Real.log (1 + η) :=
        (div_le_iff₀ hlog1η).mp hK_ge
      rw [← Real.log_pow] at hmul
      exact (Real.log_le_log_iff (by positivity) (pow_pos (by linarith) K)).mp hmul
    have hinv_le : 1 / (1 + η) ^ K ≤ η / (2 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (pow_pos (by linarith) K) (by positivity)]
      have h1 := (div_le_iff₀ hη0).mp hpow_ge
      linarith
    -- Define light elements and `K` geometric buckets.
    let Blight : Finset (Fin n) := Finset.univ.filter fun i => (D i).toReal ≤ η / (2 * (n : ℝ))
    let bucket : Fin K → Finset (Fin n) := fun k =>
      Finset.univ.filter fun i =>
        1 / (1 + η) ^ (k.1 + 1) < (D i).toReal ∧ (D i).toReal ≤ 1 / (1 + η) ^ k.1
    let Heavy : Finset (Fin K) :=
      Finset.univ.filter fun k => η / (2 * (K : ℝ)) ≤ ∑ i ∈ bucket k, (D i).toReal
    -- Every non-light element falls into some bucket `k : Fin K`.
    have hmem_bucket : ∀ i : Fin n, i ∉ Blight → ∃ k : Fin K, i ∈ bucket k := by
      intro i hi
      simp only [Blight, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
      have hex : ∃ k : ℕ, 1 / (1 + η) ^ (k + 1) < (D i).toReal :=
        ⟨K - 1, by
          have hsub : K - 1 + 1 = K := by omega
          rw [hsub]
          exact lt_of_le_of_lt hinv_le hi⟩
      let k := Nat.find hex
      have hk_spec : 1 / (1 + η) ^ (k + 1) < (D i).toReal := Nat.find_spec hex
      have hk_lt : k < K := by
        have hle : k ≤ K - 1 := Nat.find_min' hex (by
          have hsub : K - 1 + 1 = K := by omega
          rw [hsub]
          exact lt_of_le_of_lt hinv_le hi)
        omega
      have hk_ub : (D i).toReal ≤ 1 / (1 + η) ^ k := by
        cases hk0 : k with
        | zero =>
          simp only [pow_zero, div_one]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one D i)
        | succ k' =>
          have hnot := Nat.find_min hex (show k' < k by omega)
          exact le_of_not_gt hnot
      exact ⟨⟨k, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hk_spec, hk_ub⟩⟩
    -- Any two elements in the same bucket `η`-cover each other.
    have hbucket_cover : ∀ (k : Fin K) {r i : Fin n},
        r ∈ bucket k → i ∈ bucket k → i ∈ neighborhood (fun x => (D x).toReal) η r := by
      intro k r i hr hi
      simp only [bucket, Finset.mem_filter, Finset.mem_univ, true_and] at hr hi
      rw [mem_neighborhood_iff]
      have h1η : 0 < 1 + η := by linarith
      have hpow_succ : (1 + η) ^ (k.1 + 1) = (1 + η) ^ k.1 * (1 + η) := pow_succ (1 + η) k.1
      constructor
      · calc
          (D r).toReal / (1 + η) ≤ (1 / (1 + η) ^ k.1) / (1 + η) :=
              div_le_div_of_nonneg_right hr.2 h1η.le
          _ = 1 / (1 + η) ^ (k.1 + 1) := by rw [div_div, hpow_succ]
          _ ≤ (D i).toReal := hi.1.le
      · calc
          (D i).toReal ≤ 1 / (1 + η) ^ k.1 := hi.2
          _ = (1 + η) * (1 / (1 + η) ^ (k.1 + 1)) := by
              rw [hpow_succ]; field_simp
          _ ≤ (1 + η) * (D r).toReal := mul_le_mul_of_nonneg_left hr.1.le h1η.le
    -- If `r` hits every heavy bucket, then `image r` is an `(η, η)`-weight cover.
    let Good : Set (Fin m → Fin n) := {r | ∀ k ∈ Heavy, ∃ t : Fin m, r t ∈ bucket k}
    have hgood_cover : ∀ r ∈ Good, IsWeightCover D η η (Finset.univ.image r) := by
      intro r hr
      rw [isWeightCover_iff]
      set Uncov := Finset.univ \ weightCoverSet (fun i => (D i).toReal) η (Finset.univ.image r)
      have hsub : Uncov ⊆ Blight ∪ (Finset.univ \ Heavy).biUnion bucket := by
        intro i hi
        rw [Finset.mem_sdiff] at hi
        by_cases hbl : i ∈ Blight
        · exact Finset.mem_union_left _ hbl
        · apply Finset.mem_union_right
          rcases hmem_bucket i hbl with ⟨k, hik⟩
          refine Finset.mem_biUnion.mpr ⟨k, ?_, hik⟩
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ k, ?_⟩
          intro hkH
          rcases hr k hkH with ⟨t, hrt⟩
          have hcov : i ∈ weightCoverSet (fun x => (D x).toReal) η (Finset.univ.image r) := by
            rw [mem_weightCoverSet_iff]
            exact ⟨r t, Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩,
              hbucket_cover k hrt hik⟩
          exact hi.2 hcov
      have hlight_sum : ∑ i ∈ Blight, (D i).toReal ≤ η / 2 := by
        calc
          ∑ i ∈ Blight, (D i).toReal ≤ ∑ _i ∈ Blight, (η / (2 * (n : ℝ))) :=
              Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
          _ = (Blight.card : ℝ) * (η / (2 * (n : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (η / (2 * (n : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast (Finset.card_le_univ Blight).trans_eq (Fintype.card_fin n)
          _ = η / 2 := by field_simp
      have hsum_union_le : ∀ (A B : Finset (Fin n)),
          ∑ i ∈ A ∪ B, (D i).toReal ≤ (∑ i ∈ A, (D i).toReal) + ∑ i ∈ B, (D i).toReal := by
        intro A B
        have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun i => (D i).toReal)
        have hnn : 0 ≤ ∑ i ∈ A ∩ B, (D i).toReal :=
          Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
        linarith
      have hsum_biUnion_le : ∀ (S : Finset (Fin K)),
          ∑ i ∈ S.biUnion bucket, (D i).toReal ≤ ∑ k ∈ S, ∑ i ∈ bucket k, (D i).toReal := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          exact le_trans (hsum_union_le _ _) (add_le_add le_rfl ih)
      have hnonheavy_sum :
          ∑ i ∈ (Finset.univ \ Heavy).biUnion bucket, (D i).toReal ≤ η / 2 := by
        calc
          ∑ i ∈ (Finset.univ \ Heavy).biUnion bucket, (D i).toReal
            ≤ ∑ k ∈ Finset.univ \ Heavy, ∑ i ∈ bucket k, (D i).toReal :=
                hsum_biUnion_le (Finset.univ \ Heavy)
          _ ≤ ∑ _k ∈ Finset.univ \ Heavy, (η / (2 * (K : ℝ))) := by
                refine Finset.sum_le_sum fun k hk => ?_
                rw [Finset.mem_sdiff] at hk
                have hnot : ¬ (η / (2 * (K : ℝ)) ≤ ∑ i ∈ bucket k, (D i).toReal) := by
                  intro hge
                  exact hk.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hge⟩)
                exact le_of_not_ge hnot
          _ = ((Finset.univ \ Heavy).card : ℝ) * (η / (2 * (K : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (K : ℝ) * (η / (2 * (K : ℝ))) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin K)
          _ = η / 2 := by field_simp
      calc
        ∑ i ∈ Uncov, (D i).toReal
          ≤ ∑ i ∈ Blight ∪ (Finset.univ \ Heavy).biUnion bucket, (D i).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ENNReal.toReal_nonneg
        _ ≤ (∑ i ∈ Blight, (D i).toReal) +
              ∑ i ∈ (Finset.univ \ Heavy).biUnion bucket, (D i).toReal :=
              hsum_union_le _ _
        _ ≤ η / 2 + η / 2 := add_le_add hlight_sum hnonheavy_sum
        _ = η := by ring
    -- Union bound on `Goodᶜ = ⋃_{k ∈ Heavy} {r | ∀ t, r t ∉ bucket k}`.
    have hbad_le : ((iid D m).toOuterMeasure Goodᶜ).toReal ≤ 1 / 100 := by
      have hEq : Goodᶜ = ⋃ k ∈ (Heavy : Set (Fin K)),
          {r : Fin m → Fin n | ∀ t : Fin m, r t ∈ ((bucket k : Set (Fin n)))ᶜ} := by
        ext r
        simp [Good]
      have hmiss : ∀ k ∈ Heavy,
          ((iid D m).toOuterMeasure
            {r : Fin m → Fin n | ∀ t : Fin m, r t ∈ ((bucket k : Set (Fin n)))ᶜ}).toReal ≤
            1 / (100 * (K : ℝ)) := by
        intro k hk
        rw [toOuterMeasure_iid_forall, ENNReal.toReal_pow]
        have h1 : (D.toOuterMeasure ((bucket k : Set (Fin n)))ᶜ).toReal =
            1 - (D.toOuterMeasure (bucket k : Set (Fin n))).toReal := by
          linarith [toOuterMeasure_toReal_add_compl D (bucket k : Set (Fin n))]
        rw [h1, toOuterMeasure_finset_toReal]
        have hge : η / (2 * (K : ℝ)) ≤ ∑ i ∈ bucket k, (D i).toReal :=
          (Finset.mem_filter.mp hk).2
        have hle1 : ∑ i ∈ bucket k, (D i).toReal ≤ 1 := by
          calc
            ∑ i ∈ bucket k, (D i).toReal ≤ ∑ i : Fin n, (D i).toReal :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun _ _ _ => ENNReal.toReal_nonneg
            _ = 1 := sum_toReal D
        have hm_ge : (2 * (K : ℝ) / η) * Real.log (100 * (K : ℝ)) ≤ (m : ℝ) := by
          rw [show m = Nat.ceil ((2 * (K : ℝ) / η) * Real.log (100 * (K : ℝ))) from hm_eq]
          exact Nat.le_ceil _
        exact one_sub_pow_le_inv_hundred_K hη0 hK_pos hge hle1 hm_ge
      have hunion_enn :
          (iid D m).toOuterMeasure Goodᶜ ≤
            ∑ k ∈ Heavy, (iid D m).toOuterMeasure
              {r : Fin m → Fin n | ∀ t : Fin m, r t ∈ ((bucket k : Set (Fin n)))ᶜ} := by
        rw [hEq]
        exact MeasureTheory.measure_biUnion_finset_le Heavy _
      have hunion_real :
          ((iid D m).toOuterMeasure Goodᶜ).toReal ≤
            ∑ k ∈ Heavy, ((iid D m).toOuterMeasure
              {r : Fin m → Fin n | ∀ t : Fin m, r t ∈ ((bucket k : Set (Fin n)))ᶜ}).toReal := by
        have hne : ∀ k ∈ Heavy, (iid D m).toOuterMeasure
            {r : Fin m → Fin n | ∀ t : Fin m, r t ∈ ((bucket k : Set (Fin n)))ᶜ} ≠ ⊤ :=
          fun _ _ => toOuterMeasure_ne_top _ _
        have hsum_ne : (∑ k ∈ Heavy, (iid D m).toOuterMeasure
            {r : Fin m → Fin n | ∀ t : Fin m, r t ∈ ((bucket k : Set (Fin n)))ᶜ}) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr hne
        calc
          ((iid D m).toOuterMeasure Goodᶜ).toReal
            ≤ (∑ k ∈ Heavy, (iid D m).toOuterMeasure
                {r : Fin m → Fin n | ∀ t : Fin m, r t ∈ ((bucket k : Set (Fin n)))ᶜ}).toReal :=
                ENNReal.toReal_mono hsum_ne hunion_enn
          _ = ∑ k ∈ Heavy, ((iid D m).toOuterMeasure
                {r : Fin m → Fin n | ∀ t : Fin m, r t ∈ ((bucket k : Set (Fin n)))ᶜ}).toReal :=
                ENNReal.toReal_sum hne
      calc
        ((iid D m).toOuterMeasure Goodᶜ).toReal
          ≤ ∑ k ∈ Heavy, (1 / (100 * (K : ℝ))) :=
              le_trans hunion_real (Finset.sum_le_sum hmiss)
        _ = (Heavy.card : ℝ) * (1 / (100 * (K : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K : ℝ) * (1 / (100 * (K : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast (Finset.card_le_univ Heavy).trans_eq (Fintype.card_fin K)
        _ = 1 / 100 := by field_simp
    have hgood_ge : (99 : ℝ) / 100 ≤ ((iid D m).toOuterMeasure Good).toReal := by
      linarith [toOuterMeasure_toReal_add_compl (iid D m) Good]
    exact le_trans hgood_ge (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((iid D m).toOuterMeasure.mono hgood_cover))
  · -- Degenerate case `1 ≤ ε / c`: every `R` is trivially an `(ε/c, ε/c)`-weight cover.
    push Not at hη1
    have hall :
        {r : Fin (weightCoverSampleCount n ε c) → Fin n |
          IsWeightCover D η η (Finset.univ.image r)} = Set.univ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, isWeightCover_iff]
      calc
        ∑ i ∈ Finset.univ \ weightCoverSet (fun i => (D i).toReal) η (Finset.univ.image r),
            (D i).toReal
          ≤ ∑ i : Fin n, (D i).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ => ENNReal.toReal_nonneg
        _ = 1 := sum_toReal D
        _ ≤ η := hη1
    rw [hall]
    have h1 : ((iid D (weightCoverSampleCount n ε c)).toOuterMeasure Set.univ).toReal = 1 := by
      have hcompl := toOuterMeasure_toReal_add_compl (iid D (weightCoverSampleCount n ε c)) Set.univ
      simp only [Set.compl_univ] at hcompl
      have hempty : (iid D (weightCoverSampleCount n ε c)).toOuterMeasure ∅ = 0 := by simp
      rw [hempty, ENNReal.toReal_zero, add_zero] at hcompl
      exact hcompl
    rw [h1]
    norm_num

/-- **Lemma 11** (`lem: weightcover_new`, `main.tex:396-398`): weighted-universe analogue of
Lemma 10 — drawing `m = weightCoverSampleCount n ε c` i.i.d. proportional samples from
`weightPMF w` yields `W([n] \ U_{ε/c}(R)) ≤ (ε/c) * W` with probability at least `99/100`. -/
public theorem weight_cover_weight_lemma {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < totalWeight w) {ε c : ℝ} (hε0 : 0 < ε) (hc : 0 < c) :
    (99 : ℝ) / 100 ≤
      ((iid (weightPMF w hw hW) (weightCoverSampleCount n ε c)).toOuterMeasure
        {r : Fin (weightCoverSampleCount n ε c) → Fin n |
          IsWeightCoverWeight w (ε / c) (ε / c) (Finset.univ.image r)}).toReal := by
  have h := weight_cover_lemma hn (weightPMF w hw hW) hε0 hc
  have heq :
      {r : Fin (weightCoverSampleCount n ε c) → Fin n |
        IsWeightCover (weightPMF w hw hW) (ε / c) (ε / c) (Finset.univ.image r)} =
      {r : Fin (weightCoverSampleCount n ε c) → Fin n |
        IsWeightCoverWeight w (ε / c) (ε / c) (Finset.univ.image r)} := by
    ext r
    simp only [Set.mem_ofPred_eq, isWeightCover_weightPMF_iff hw hW]
  rwa [heq] at h

/-! ### Algorithm 4 (`alg:estimate_sup`, `main.tex:399-416`) & Case-2 Refutation -/

/-- Output distribution of Algorithm 4 (`Estimate Support Size`, `alg:estimate_sup`,
`main.tex:399-416`) summing `n * f_hat_i` over the multiset of `m` weighted samples `R`. -/
public noncomputable def alg4MultisetPMF {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < totalWeight w) (ε : ℝ) (m S : ℕ) : PMF ℝ :=
  (iid (weightPMF w hw hW) m).bind fun r =>
    (piFin fun t : Fin m => estimateNeighborhoodFracPMF hn w (r t) ε S).map fun fhat =>
      ∑ t : Fin m, (n : ℝ) * fhat t

/-- Deduplicated variant of Algorithm 4 (`alg:estimate_sup`) where the `for` loop iterates over
the deduplicated set `R = Finset.univ.image r` of distinct sampled elements. -/
public noncomputable def alg4DedupPMF {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < totalWeight w) (ε : ℝ) (m S : ℕ) : PMF ℝ :=
  (iid (weightPMF w hw hW) m).bind fun r =>
    (piFin fun i : Fin n => estimateNeighborhoodFracPMF hn w i ε S).map fun fhat =>
      ∑ i ∈ Finset.univ.image r, (n : ℝ) * fhat i

/-- On the uniform weight vector `w _ = 1`, `estimateNeighborhoodFracPMF` returns `1`
deterministically for every `i`, `ε ≥ 0`, and `S ≥ 1`. -/
private lemma estimateNeighborhoodFracPMF_const_one {n S : ℕ} (hn : 0 < n) (hS : 0 < S)
    (i : Fin n) {ε : ℝ} (hε : 0 ≤ ε) :
    estimateNeighborhoodFracPMF hn (fun _ => (1 : ℝ)) i ε S = PMF.pure 1 := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hneigh : neighborhood (fun _ : Fin n => (1 : ℝ)) ε i = Finset.univ := by
    ext j
    simp only [mem_neighborhood_iff, Finset.mem_univ, iff_true]
    constructor
    · rw [div_le_iff₀ (by linarith)]
      linarith
    · linarith
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold estimateNeighborhoodFracPMF
  rw [hneigh]
  have hconst :
      ∀ samples : Fin S → Fin n, empiricalFrac (Finset.univ : Finset (Fin n)) samples = 1 := by
    intro samples
    unfold empiricalFrac
    simp [div_self hS_pos.ne']
  rw [← PMF.map_const (iid (uniformOfFintype (Fin n)) S) (1 : ℝ)]
  exact map_congr_on_support _ _ _ fun samples _ => hconst samples

/-- **Case-2 Refutation of Theorem 12 (`main.tex:417-419`, multiset `R`)**:
On the uniform universe `w(i) = 1` on `Fin n` (`n ≥ 1`), which satisfies all standing and local
hypotheses (`0 ≤ w`, `W = n > 0`, `min_{x ∈ supp} w(x) = 1 = W/n`, support size `k = n`), for
EVERY `ε ∈ (0, 1)`, EVERY `m ≥ 2`, and EVERY `S ≥ 1`, Algorithm 4 (`alg4MultisetPMF`)
deterministically outputs `m * n ≥ 2n > k + εn`, so its probability of returning an estimate
in `[k - 2εn, k + εn]` is `0 < 2/3`. -/
public theorem not_alg4Multiset_spec {n m S : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (hS : 0 < S)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let w : Fin n → ℝ := fun _ => 1
    let hw : ∀ i, 0 ≤ w i := fun _ => zero_le_one
    let hW : 0 < totalWeight w := by
      have : totalWeight w = (n : ℝ) := by simp [w]
      rw [this]; exact_mod_cast hn
    (∀ i ∈ weightSupport w, totalWeight w / (n : ℝ) ≤ w i) ∧
    ((alg4MultisetPMF hn w hw hW ε m S).toOuterMeasure
      {k_hat | (supportSize w : ℝ) - 2 * ε * (n : ℝ) ≤ k_hat ∧
        k_hat ≤ (supportSize w : ℝ) + ε * (n : ℝ)}).toReal = 0 := by
  intro w hw hW
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hW_eq : totalWeight w = (n : ℝ) := by simp [w]
  have hsupp_eq : weightSupport w = Finset.univ := by
    ext i; simp [w, mem_weightSupport_iff]
  have hk_eq : supportSize w = n := by
    change (weightSupport w).card = n
    rw [hsupp_eq, Finset.card_univ, Fintype.card_fin]
  constructor
  · intro i _
    rw [hW_eq, div_self hn_pos.ne']
  · -- Show `alg4MultisetPMF` is `PMF.pure (m * n)`.
    have hpure : alg4MultisetPMF hn w hw hW ε m S = PMF.pure ((m : ℝ) * (n : ℝ)) := by
      unfold alg4MultisetPMF
      have hinner : ∀ r : Fin m → Fin n,
          (piFin fun t : Fin m => estimateNeighborhoodFracPMF hn w (r t) ε S).map
            (fun fhat => ∑ t : Fin m, (n : ℝ) * fhat t) = PMF.pure ((m : ℝ) * (n : ℝ)) := by
        intro r
        have hpi :
            (piFin fun t : Fin m => estimateNeighborhoodFracPMF hn w (r t) ε S) =
              PMF.pure (fun _ : Fin m => (1 : ℝ)) := by
          ext v
          rw [piFin_apply]
          have h1 : ∀ t : Fin m, estimateNeighborhoodFracPMF hn w (r t) ε S (v t) =
              PMF.pure (1 : ℝ) (v t) := fun t => by
            rw [estimateNeighborhoodFracPMF_const_one hn hS (r t) hε0.le]
          simp_rw [h1, PMF.pure_apply]
          by_cases hv : v = fun _ => (1 : ℝ)
          · subst hv; simp
          · have hex : ∃ t : Fin m, v t ≠ 1 := by
              by_contra hall
              push Not at hall
              exact hv (funext hall)
            rcases hex with ⟨t₀, ht₀⟩
            simp only [hv, ↓reduceIte]
            exact Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀])
        rw [hpi, PMF.pure_map]
        congr 1
        simp
      simp_rw [hinner]
      exact PMF.bind_const _ _
    rw [hpure]
    set Good : Set ℝ :=
      {k_hat | (supportSize w : ℝ) - 2 * ε * (n : ℝ) ≤ k_hat ∧
        k_hat ≤ (supportSize w : ℝ) + ε * (n : ℝ)}
    have hnot : (m : ℝ) * (n : ℝ) ∉ Good := by
      simp only [Good, Set.mem_ofPred_eq, hk_eq, not_and_or, not_le]
      right
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have hzero : (PMF.pure ((m : ℝ) * (n : ℝ))).toOuterMeasure Good = 0 := by
      rw [toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_eq_zero_iff.mpr fun x => ?_
      by_cases hx : x = (m : ℝ) * (n : ℝ)
      · subst hx
        simp [Set.indicator_of_notMem hnot]
      · simp [PMF.pure_apply, hx]
    rw [hzero, ENNReal.toReal_zero]

/-- **Case-2 Refutation of Theorem 12 (`main.tex:417-419`, deduplicated `R`)**:
Even if Algorithm 4 deduplicates the weighted sample sequence `R` into a `Finset`, on the
uniform universe `w(i) = 1` on `Fin n` (`n ≥ 2`), for EVERY `ε ∈ (0, 1)`, EVERY `m ≥ 3`, and
EVERY `S ≥ 1`, the deduplicated Algorithm 4 (`alg4DedupPMF`) outputs `|R| * n ≥ 2n > k + εn`
whenever at least two distinct elements are drawn, so its success probability is at most
`(1 / n)^(m - 1) ≤ 1/4 < 2/3`. -/
public theorem not_alg4Dedup_spec {n m S : ℕ} (hn : 2 ≤ n) (hm : 3 ≤ m) (hS : 0 < S)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let hn0 : 0 < n := by omega
    let w : Fin n → ℝ := fun _ => 1
    let hw : ∀ i, 0 ≤ w i := fun _ => zero_le_one
    let hW : 0 < totalWeight w := by
      have : totalWeight w = (n : ℝ) := by simp [w]
      rw [this]; exact_mod_cast hn0
    (∀ i ∈ weightSupport w, totalWeight w / (n : ℝ) ≤ w i) ∧
    ((alg4DedupPMF hn0 w hw hW ε m S).toOuterMeasure
      {k_hat | (supportSize w : ℝ) - 2 * ε * (n : ℝ) ≤ k_hat ∧
        k_hat ≤ (supportSize w : ℝ) + ε * (n : ℝ)}).toReal ≤ 1 / 4 := by
  intro hn0 w hw hW
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hW_eq : totalWeight w = (n : ℝ) := by simp [w]
  have hsupp_eq : weightSupport w = Finset.univ := by
    ext i; simp [w, mem_weightSupport_iff]
  have hk_eq : supportSize w = n := by
    change (weightSupport w).card = n
    rw [hsupp_eq, Finset.card_univ, Fintype.card_fin]
  constructor
  · intro i _
    rw [hW_eq, div_self hn_pos.ne']
  · -- Show `alg4DedupPMF` maps `r` to `|(image r).card| * n`.
    have hmap : alg4DedupPMF hn0 w hw hW ε m S =
        (iid (weightPMF w hw hW) m).map (fun r => ((Finset.univ.image r).card : ℝ) * (n : ℝ)) := by
      unfold alg4DedupPMF
      have hpi :
          (piFin fun i : Fin n => estimateNeighborhoodFracPMF hn0 w i ε S) =
            PMF.pure (fun _ : Fin n => (1 : ℝ)) := by
        ext v
        rw [piFin_apply]
        have h1 : ∀ i : Fin n, estimateNeighborhoodFracPMF hn0 w i ε S (v i) =
            PMF.pure (1 : ℝ) (v i) := fun i => by
          rw [estimateNeighborhoodFracPMF_const_one hn0 hS i hε0.le]
        simp_rw [h1, PMF.pure_apply]
        by_cases hv : v = fun _ => (1 : ℝ)
        · subst hv; simp
        · have hex : ∃ i : Fin n, v i ≠ 1 := by
            by_contra hall
            push Not at hall
            exact hv (funext hall)
          rcases hex with ⟨i₀, hi₀⟩
          simp only [hv, ↓reduceIte]
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      simp_rw [hpi, PMF.pure_map]
      rw [PMF.map]
      refine bind_congr_on_support _ _ _ fun r _ => ?_
      congr 1
      simp
    rw [hmap]
    set Good : Set ℝ :=
      {k_hat | (supportSize w : ℝ) - 2 * ε * (n : ℝ) ≤ k_hat ∧
        k_hat ≤ (supportSize w : ℝ) + ε * (n : ℝ)}
    rw [PMF.toOuterMeasure_map_apply]
    -- Every `r` in the preimage of `Good` must be constant (image card ≤ 1).
    let ConstSet : Set (Fin m → Fin n) := {r | ∃ c : Fin n, ∀ t : Fin m, r t = c}
    have hsub :
        (fun r : Fin m → Fin n => ((Finset.univ.image r).card : ℝ) * (n : ℝ)) ⁻¹' Good ⊆
          ConstSet := by
      intro r hr
      rw [Set.mem_preimage, Set.mem_ofPred_eq, hk_eq] at hr
      have hcard_lt : (Finset.univ.image r).card < 2 := by
        by_contra hge
        push Not at hge
        have h2 : (2 : ℝ) ≤ ((Finset.univ.image r).card : ℝ) := by exact_mod_cast hge
        nlinarith [hr.2]
      have hm_pos : 0 < m := by omega
      refine ⟨r ⟨0, hm_pos⟩, fun t => ?_⟩
      by_contra hne
      have h2le : 2 ≤ (Finset.univ.image r).card := by
        have hsub2 : ({r ⟨0, hm_pos⟩, r t} : Finset (Fin n)) ⊆ Finset.univ.image r := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_image.mpr ⟨⟨0, hm_pos⟩, Finset.mem_univ _, rfl⟩
          · exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
        have hcard2 : ({r ⟨0, hm_pos⟩, r t} : Finset (Fin n)).card = 2 :=
          Finset.card_pair (Ne.symm hne)
        linarith [Finset.card_le_card hsub2]
      omega
    -- Compute probability of `ConstSet` under `iid (weightPMF w) m`.
    have hconst_le :
        ((iid (weightPMF w hw hW) m).toOuterMeasure ConstSet).toReal ≤ 1 / 4 := by
      have hEq : ConstSet = ⋃ c ∈ (Finset.univ : Finset (Fin n)),
          {r : Fin m → Fin n | ∀ t : Fin m, r t ∈ ({c} : Set (Fin n))} := by
        ext r; simp [ConstSet]
      have hunion_enn :
          (iid (weightPMF w hw hW) m).toOuterMeasure ConstSet ≤
            ∑ c : Fin n, (iid (weightPMF w hw hW) m).toOuterMeasure
              {r : Fin m → Fin n | ∀ t : Fin m, r t ∈ ({c} : Set (Fin n))} := by
        rw [hEq]
        exact MeasureTheory.measure_biUnion_finset_le Finset.univ _
      have hne : ∀ c : Fin n, (iid (weightPMF w hw hW) m).toOuterMeasure
          {r : Fin m → Fin n | ∀ t : Fin m, r t ∈ ({c} : Set (Fin n))} ≠ ⊤ :=
        fun _ => toOuterMeasure_ne_top _ _
      have hunion_real :
          ((iid (weightPMF w hw hW) m).toOuterMeasure ConstSet).toReal ≤
            ∑ c : Fin n, ((iid (weightPMF w hw hW) m).toOuterMeasure
              {r : Fin m → Fin n | ∀ t : Fin m, r t ∈ ({c} : Set (Fin n))}).toReal := by
        calc
          ((iid (weightPMF w hw hW) m).toOuterMeasure ConstSet).toReal
            ≤ (∑ c : Fin n, (iid (weightPMF w hw hW) m).toOuterMeasure
                {r : Fin m → Fin n | ∀ t : Fin m, r t ∈ ({c} : Set (Fin n))}).toReal :=
                ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun c _ => hne c) hunion_enn
          _ = ∑ c : Fin n, ((iid (weightPMF w hw hW) m).toOuterMeasure
                {r : Fin m → Fin n | ∀ t : Fin m, r t ∈ ({c} : Set (Fin n))}).toReal :=
                ENNReal.toReal_sum fun c _ => hne c
      have hterm : ∀ c : Fin n,
          ((iid (weightPMF w hw hW) m).toOuterMeasure
            {r : Fin m → Fin n | ∀ t : Fin m, r t ∈ ({c} : Set (Fin n))}).toReal =
            ((1 : ℝ) / (n : ℝ)) ^ m := by
        intro c
        rw [toOuterMeasure_iid_forall, ENNReal.toReal_pow]
        congr 1
        have hs : ({c} : Set (Fin n)) = (({c} : Finset (Fin n)) : Set (Fin n)) := by simp
        rw [hs, toOuterMeasure_finset_toReal, Finset.sum_singleton,
          weightPMF_apply_toReal hw hW c, hW_eq]
      calc
        ((iid (weightPMF w hw hW) m).toOuterMeasure ConstSet).toReal
          ≤ ∑ _c : Fin n, ((1 : ℝ) / (n : ℝ)) ^ m := by
              refine le_trans hunion_real (le_of_eq (Finset.sum_congr rfl fun c _ => hterm c))
        _ = (n : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ m := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ((1 : ℝ) / (n : ℝ)) ^ (m - 1) := by
              have hm1 : m = (m - 1) + 1 := by omega
              conv_lhs => rw [hm1, pow_succ]
              field_simp
        _ ≤ ((1 : ℝ) / 2) ^ (m - 1) := by
              refine pow_le_pow_left₀ (by positivity) ?_ (m - 1)
              have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              exact one_div_le_one_div_of_le (by norm_num) hn2
        _ ≤ ((1 : ℝ) / 2) ^ 2 := by
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    exact le_trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((iid (weightPMF w hw hW) m).toOuterMeasure.mono hsub)) hconst_le

/-- Non-vacuity witness for Theorem 12 (`main.tex:417-419`): all standing and local hypotheses
are jointly inhabited on a non-uniform, partial-support universe (`n = 4`, `w = ![2, 1, 1, 0]`,
`W = 4`, `W/n = 1`, `supportSize = 3`). -/
public theorem supportSize_hypotheses_nonvacuous :
    ∃ (n : ℕ) (w : Fin n → ℝ),
      0 < n ∧
      (∀ i, 0 ≤ w i) ∧
      0 < totalWeight w ∧
      (∀ i ∈ weightSupport w, totalWeight w / (n : ℝ) ≤ w i) ∧
      0 < supportSize w ∧ supportSize w < n := by
  refine ⟨4, ![2, 1, 1, 0], by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · change 0 < ∑ i : Fin 4, (![2, 1, 1, 0] : Fin 4 → ℝ) i
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · intro i hi
    rw [mem_weightSupport_iff] at hi
    have hW : totalWeight (![2, 1, 1, 0] : Fin 4 → ℝ) = 4 := by
      change ∑ i : Fin 4, (![2, 1, 1, 0] : Fin 4 → ℝ) i = 4
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    rw [hW]
    fin_cases i <;> simp_all
  · have hmem : (0 : Fin 4) ∈ weightSupport (![2, 1, 1, 0] : Fin 4 → ℝ) := by
      rw [mem_weightSupport_iff]; norm_num
    exact Finset.card_pos.mpr ⟨0, hmem⟩
  · have hnot : (3 : Fin 4) ∉ weightSupport (![2, 1, 1, 0] : Fin 4 → ℝ) := by
      rw [mem_weightSupport_iff]; norm_num
    have hlt : (weightSupport (![2, 1, 1, 0] : Fin 4 → ℝ)).card <
        (Finset.univ : Finset (Fin 4)).card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h => by
        rw [h] at hnot; exact hnot (Finset.mem_univ _))
    simpa using hlt

/-! ### Repaired Union-Cover Hybrid Support Size Estimator -/

/-- Repaired hybrid support-size estimator: draws `m` weighted samples `R` from `weightPMF w`
and `S` uniform samples `u` from `Fin n`, estimating `n * |U_ε(R)| / n = |⋃_{r ∈ R} U_ε(r)|`
directly instead of summing `n * |U_ε(r)| / n` with overlap double-counting. -/
public noncomputable def estimateSupportSizeUnionPMF {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < totalWeight w) (ε : ℝ) (m S : ℕ) : PMF ℝ :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (iid (weightPMF w hw hW) m).bind fun r =>
    (iid (uniformOfFintype (Fin n)) S).map fun u =>
      (n : ℝ) * empiricalFrac (weightCoverSet w ε (Finset.univ.image r)) u

/-- Sample count `⌈log 200 / (2 * ε^2)⌉` of uniform samples for the repaired union-cover
estimator (`O(1 / ε^2)`). -/
public noncomputable def unionUniformSampleCount (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log 200 / (2 * ε ^ 2))

/-- **Repaired Support Size Estimation Theorem**: using `m = weightCoverSampleCount n ε 1`
weighted samples and `S = unionUniformSampleCount ε = O(1 / ε^2)` uniform samples, the repaired
union-cover hybrid estimator returns `k_hat` satisfying `k - 2εn ≤ k_hat ≤ k + εn` with
probability at least `98/100` (hence `≥ 2/3`). -/
public theorem estimateSupportSizeUnion_spec {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < totalWeight w)
    (hmin : ∀ i ∈ weightSupport w, totalWeight w / (n : ℝ) ≤ w i)
    {ε : ℝ} (hε0 : 0 < ε) :
    let m := weightCoverSampleCount n ε 1
    let S := unionUniformSampleCount ε
    (98 : ℝ) / 100 ≤
      ((estimateSupportSizeUnionPMF hn w hw hW ε m S).toOuterMeasure
        {k_hat | (supportSize w : ℝ) - 2 * ε * (n : ℝ) ≤ k_hat ∧
          k_hat ≤ (supportSize w : ℝ) + ε * (n : ℝ)}).toReal := by
  intro m S
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog200 : 0 < Real.log 200 := Real.log_pos (by norm_num)
  have hS_ge : Real.log 200 / (2 * ε ^ 2) ≤ (S : ℝ) := Nat.le_ceil _
  have hS_pos : 0 < S := by
    have hpos : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (by positivity) hS_ge
    exact_mod_cast hpos
  set GoodOut : Set ℝ :=
    {k_hat | (supportSize w : ℝ) - 2 * ε * (n : ℝ) ≤ k_hat ∧
      k_hat ≤ (supportSize w : ℝ) + ε * (n : ℝ)}
  set GoodR : Set (Fin m → Fin n) :=
    {r | IsWeightCoverWeight w ε ε (Finset.univ.image r) ∧
      ∀ t : Fin m, 0 < w (r t)}
  -- Step 1: For every `r ∈ GoodR`, `k - εn ≤ |U_ε(R)| ≤ k`, so Hoeffding gives conditional
  -- success probability `≥ 99/100`.
  have hcond : ∀ r ∈ GoodR,
      (99 : ℝ) / 100 ≤
        (((iid (uniformOfFintype (Fin n)) S).map fun u =>
          (n : ℝ) * empiricalFrac (weightCoverSet w ε (Finset.univ.image r)) u).toOuterMeasure
            GoodOut).toReal := by
    intro r hr
    set R := Finset.univ.image r
    set U := weightCoverSet w ε R
    have hRpos : ∀ x ∈ R, 0 < w x := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      exact hr.2 t
    have hU_sub : U ⊆ weightSupport w := weightCoverSet_subset_weightSupport hε0.le hRpos
    have hU_le_k : (U.card : ℝ) ≤ (supportSize w : ℝ) := by
      exact_mod_cast Finset.card_le_card hU_sub
    have hT_le : ((weightSupport w \ U).card : ℝ) ≤ ε * (n : ℝ) := by
      have hmul :
          ((weightSupport w \ U).card : ℝ) * (totalWeight w / (n : ℝ)) ≤
            subsetWeight w (weightSupport w \ U) := by
        calc
          ((weightSupport w \ U).card : ℝ) * (totalWeight w / (n : ℝ))
            = ∑ _i ∈ weightSupport w \ U, (totalWeight w / (n : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ weightSupport w \ U, w i :=
                Finset.sum_le_sum fun i hi => hmin i (Finset.mem_sdiff.mp hi).1
          _ = subsetWeight w (weightSupport w \ U) := rfl
      have hsub_wt :
          subsetWeight w (weightSupport w \ U) ≤ ε * totalWeight w :=
        le_trans (subsetWeight_mono hw (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl))
          hr.1
      have h1 : ((weightSupport w \ U).card : ℝ) * (totalWeight w / (n : ℝ)) ≤
          ε * totalWeight w := le_trans hmul hsub_wt
      have h2 : ((weightSupport w \ U).card : ℝ) * totalWeight w ≤
          ε * (n : ℝ) * totalWeight w := by
        have := mul_le_mul_of_nonneg_right h1 hn_pos.le
        have hl : ((weightSupport w \ U).card : ℝ) * (totalWeight w / (n : ℝ)) * (n : ℝ) =
            ((weightSupport w \ U).card : ℝ) * totalWeight w := by field_simp
        linarith
      exact le_of_mul_le_mul_right h2 hW
    have hk_sub_le : (supportSize w : ℝ) - ε * (n : ℝ) ≤ (U.card : ℝ) := by
      have hcard_eq : (weightSupport w \ U).card + U.card = (weightSupport w).card :=
        Finset.card_sdiff_add_card_eq_card hU_sub
      have hcast : ((weightSupport w \ U).card : ℝ) + (U.card : ℝ) = (supportSize w : ℝ) := by
        exact_mod_cast hcard_eq
      linarith
    -- Now bound failure probability via `uniform_empiricalFrac_hoeffding`.
    have hfail :
        (((iid (uniformOfFintype (Fin n)) S).map fun u =>
          (n : ℝ) * empiricalFrac U u).toOuterMeasure GoodOutᶜ).toReal ≤ 1 / 100 := by
      rw [PMF.toOuterMeasure_map_apply]
      have hsub :
          (fun u : Fin S → Fin n => (n : ℝ) * empiricalFrac U u) ⁻¹' GoodOutᶜ ⊆
            {u : Fin S → Fin n | ε ≤ |empiricalFrac U u - (U.card : ℝ) / (n : ℝ)|} := by
        intro u hu
        rw [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq] at hu
        rw [Set.mem_ofPred_eq]
        by_contra hlt
        push Not at hlt
        rw [abs_lt] at hlt
        have hmul1 : (U.card : ℝ) - ε * (n : ℝ) < (n : ℝ) * empiricalFrac U u := by
          have := mul_lt_mul_of_pos_left hlt.1 hn_pos
          have heq : (n : ℝ) * ((U.card : ℝ) / (n : ℝ)) = (U.card : ℝ) :=
            mul_div_cancel₀ _ hn_pos.ne'
          linarith
        have hmul2 : (n : ℝ) * empiricalFrac U u < (U.card : ℝ) + ε * (n : ℝ) := by
          have := mul_lt_mul_of_pos_left hlt.2 hn_pos
          have heq : (n : ℝ) * ((U.card : ℝ) / (n : ℝ)) = (U.card : ℝ) :=
            mul_div_cancel₀ _ hn_pos.ne'
          linarith
        exact hu ⟨by linarith, by linarith⟩
      have hhoeff := uniform_empiricalFrac_hoeffding hn hS_pos U hε0.le
      have hexp : 2 * Real.exp (-2 * (S : ℝ) * ε ^ 2) ≤ 1 / 100 := by
        have hmul : Real.log 200 ≤ 2 * (S : ℝ) * ε ^ 2 := by
          have h1 := (div_le_iff₀ (by positivity : 0 < 2 * ε ^ 2)).mp hS_ge
          linarith
        calc
          2 * Real.exp (-2 * (S : ℝ) * ε ^ 2)
            ≤ 2 * Real.exp (-Real.log 200) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
          _ = 1 / 100 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
      exact le_trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((iid (uniformOfFintype (Fin n)) S).toOuterMeasure.mono hsub))
        (le_trans hhoeff hexp)
    linarith [toOuterMeasure_toReal_add_compl
      ((iid (uniformOfFintype (Fin n)) S).map fun u => (n : ℝ) * empiricalFrac U u) GoodOut]
  -- Step 2: Show `Pr[r ∈ GoodR] ≥ 99/100` using Lemma 11 (`weight_cover_weight_lemma`).
  have hGoodR : (99 : ℝ) / 100 ≤ ((iid (weightPMF w hw hW) m).toOuterMeasure GoodR).toReal := by
    have hlem := weight_cover_weight_lemma hn hw hW hε0 (show (0 : ℝ) < 1 by norm_num)
    simp only [div_one] at hlem
    have heq_prob :
        (iid (weightPMF w hw hW) m).toOuterMeasure GoodR =
          (iid (weightPMF w hw hW) m).toOuterMeasure
            {r : Fin m → Fin n | IsWeightCoverWeight w ε ε (Finset.univ.image r)} := by
      rw [toOuterMeasure_eq_tsum_mul_indicator, toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_congr fun r => ?_
      by_cases hsupp : r ∈ (iid (weightPMF w hw hW) m).support
      · have hpos : ∀ t : Fin m, 0 < w (r t) := by
          intro t
          rw [← piFin_const, mem_support_piFin_iff] at hsupp
          exact (mem_support_weightPMF_iff hw hW (r t)).mp (hsupp t)
        have hiff : r ∈ GoodR ↔ IsWeightCoverWeight w ε ε (Finset.univ.image r) := by
          simp [GoodR, hpos]
        set S_cov : Set (Fin m → Fin n) :=
          {r : Fin m → Fin n | IsWeightCoverWeight w ε ε (Finset.univ.image r)}
        by_cases hcov : IsWeightCoverWeight w ε ε (Finset.univ.image r)
        · rw [Set.indicator_of_mem (hiff.mpr hcov),
            Set.indicator_of_mem (show r ∈ S_cov from hcov)]
        · rw [Set.indicator_of_notMem (show r ∉ GoodR by rwa [hiff]),
            Set.indicator_of_notMem (show r ∉ S_cov from hcov)]
      · have h0 : iid (weightPMF w hw hW) m r = 0 := by
          rwa [PMF.mem_support_iff, not_not] at hsupp
        simp [h0]
    rw [heq_prob]
    exact hlem
  -- Step 3: Combine via bind probability lower bound: `(99/100) * (99/100) ≥ 98/100`.
  have hbind :
      ((iid (weightPMF w hw hW) m).toOuterMeasure GoodR).toReal * ((99 : ℝ) / 100) ≤
        ((estimateSupportSizeUnionPMF hn w hw hW ε m S).toOuterMeasure GoodOut).toReal := by
    have hbind_eq :
        ((estimateSupportSizeUnionPMF hn w hw hW ε m S).toOuterMeasure GoodOut).toReal =
          ∑ r : Fin m → Fin n, ((iid (weightPMF w hw hW) m) r).toReal *
            (((iid (uniformOfFintype (Fin n)) S).map fun u =>
              (n : ℝ) * empiricalFrac (weightCoverSet w ε (Finset.univ.image r)) u).toOuterMeasure
                GoodOut).toReal := by
      unfold estimateSupportSizeUnionPMF
      have henn :
          (((iid (weightPMF w hw hW) m).bind fun r =>
              (iid (uniformOfFintype (Fin n)) S).map fun u =>
                (n : ℝ) * empiricalFrac (weightCoverSet w ε (Finset.univ.image r)) u).toOuterMeasure
            GoodOut) =
          ∑ r : Fin m → Fin n, (iid (weightPMF w hw hW) m) r *
            ((iid (uniformOfFintype (Fin n)) S).map fun u =>
              (n : ℝ) * empiricalFrac (weightCoverSet w ε (Finset.univ.image r)) u).toOuterMeasure
                GoodOut := by
        rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
      rw [henn, ENNReal.toReal_sum (fun r _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (toOuterMeasure_ne_top _ _))]
      refine Finset.sum_congr rfl fun r _ => ENNReal.toReal_mul
    rw [hbind_eq, toOuterMeasure_apply_toReal, Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hr : r ∈ GoodR
    · simp only [hr, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (hcond r hr) ENNReal.toReal_nonneg
    · simp only [hr, ↓reduceIte, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hnum : (98 : ℝ) / 100 ≤ ((99 : ℝ) / 100) * ((99 : ℝ) / 100) := by norm_num
  have hmul : ((99 : ℝ) / 100) * ((99 : ℝ) / 100) ≤
      ((iid (weightPMF w hw hW) m).toOuterMeasure GoodR).toReal * ((99 : ℝ) / 100) :=
    mul_le_mul_of_nonneg_right hGoodR (by norm_num)
  exact le_trans hnum (le_trans hmul hbind)

end Papers.arxiv_2504_15153
