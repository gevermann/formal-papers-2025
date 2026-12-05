module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savar D. Sinha, Yu Tong, "Improved
   Hamiltonian learning and sparsity testing through Bell sampling", arXiv:2509.07937,
   https://arxiv.org/abs/2509.07937. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07937.IdentityBounds
public import Papers.arxiv_2509_07937.KLDivergence
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hamiltonian Emptiness Testing (Intolerant and Tolerant)

This module formalizes Section 3 of S. D. Sinha and Y. Tong, *Improved Hamiltonian learning and
sparsity testing through Bell sampling* (`arXiv:2509.07937`, `main.tex:285-420`), covering:

* **Problem 1 / Algorithm 1 / Theorem 2 (`thm:intol_empt`)**: Intolerant emptiness testing via
  Bell sampling with query complexity `O(L² log(1/δ) / ε²)` and total evolution time
  `O(L log(1/δ) / ε²)`.
* **Problem 2 / Algorithm 2 / Theorem 3 (`thm:tol_empt`)**: Tolerant emptiness testing via
  Bell sampling and empirical non-identity frequency thresholding with query complexity
  `O(L² log(1/δ) / (ε₂² (1 - ε₁²/ε₂²)³))` and total evolution time
  `O(L log(1/δ) / (ε₂² (1 - ε₁²/ε₂²)^{5/2}))`.

## Main definitions

* `Papers.arxiv_2509_07937.intolEmptinessPMF`, `intolEmptinessQueries`,
  `intolEmptinessTotalTime`: concrete protocol implementing Algorithm 1 (`alg:intol_empt`).
* `Papers.arxiv_2509_07937.bellThresholdTestPMF`: general Bell-sampling empirical threshold
  test on an arbitrary `n`-qubit unitary (reused for Trotterized unitaries in Section 5).
* `Papers.arxiv_2509_07937.tolEmptinessPMF`, `tolEmptinessQueries`,
  `tolEmptinessTotalTime`: concrete protocol implementing Algorithm 2 (`alg:tol_empt`).

## Main results

* `Papers.arxiv_2509_07937.thm_intol_empt`: Theorem 2 (`thm:intol_empt`, `main.tex:299-304`).
* `Papers.arxiv_2509_07937.thm_tol_empt`: Theorem 3 (`thm:tol_empt`, `main.tex:351-356`).
-/

public section

namespace Papers.arxiv_2509_07937

open Matrix Finset Real Set

/-! ### Helper lemmas for PMF Bool events -/

/-- For a `PMF Bool`, the probability of `true` plus the probability of `false` equals `1`. -/
theorem pmf_bool_add_toReal (p : PMF Bool) :
    (p true).toReal + (p false).toReal = 1 := by
  have h := Cslib.Probability.PMF.sum_toReal p
  rw [Fintype.sum_bool] at h
  exact h

/-- For `p.map decidePred`, the probability of `true` equals the outer measure of `{ω | P ω}`. -/
theorem pmf_map_decide_true_toReal {α : Type*} [Finite α] (μ : PMF α) (P : α → Prop)
    [DecidablePred P] :
    ((μ.map fun a ↦ decide (P a)) true).toReal = (μ.toOuterMeasure {a | P a}).toReal := by
  let _ := Fintype.ofFinite α
  rw [PMF.map_apply, PMF.toOuterMeasure_apply_fintype, tsum_fintype]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : P a
  · simp [h]
  · simp [h]

/-- For `p.map decidePred`, the probability of `false` equals the outer measure of `{ω | ¬ P ω}`. -/
theorem pmf_map_decide_false_toReal {α : Type*} [Finite α] (μ : PMF α) (P : α → Prop)
    [DecidablePred P] :
    ((μ.map fun a ↦ decide (P a)) false).toReal = (μ.toOuterMeasure {a | ¬ P a}).toReal := by
  let _ := Fintype.ofFinite α
  rw [PMF.map_apply, PMF.toOuterMeasure_apply_fintype, tsum_fintype]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : P a
  · simp [h]
  · simp [h]

/-- The real expectation of the non-identity indicator under `bellSamplingPMF U hU` equals
`1 - Pr[I]`. -/
theorem sum_bellSampling_nonId_indicator {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    ∑ x : PauliIdx n, (bellSamplingPMF U hU x).toReal *
        (if decide (x ≠ 0) then (1 : ℝ) else 0) =
      1 - (bellSamplingPMF U hU 0).toReal := by
  have hsum : ∑ x : PauliIdx n, (bellSamplingPMF U hU x).toReal = 1 :=
    Cslib.Probability.PMF.sum_toReal (bellSamplingPMF U hU)
  have hterm (x : PauliIdx n) :
      (bellSamplingPMF U hU x).toReal * (if decide (x ≠ 0) then (1 : ℝ) else 0) =
        if x = 0 then 0 else (bellSamplingPMF U hU x).toReal := by
    by_cases hx : x = 0 <;> simp [hx]
  simp_rw [hterm]
  have hadd := Finset.add_sum_erase Finset.univ
    (fun x : PauliIdx n ↦ (bellSamplingPMF U hU x).toReal) (Finset.mem_univ (0 : PauliIdx n))
  have hsplit : ∑ x : PauliIdx n, (if x = 0 then (0 : ℝ) else (bellSamplingPMF U hU x).toReal) =
      ∑ x ∈ Finset.univ.erase (0 : PauliIdx n), (bellSamplingPMF U hU x).toReal := by
    have hadd2 := Finset.add_sum_erase Finset.univ
      (fun x : PauliIdx n ↦ if x = 0 then (0 : ℝ) else (bellSamplingPMF U hU x).toReal)
      (Finset.mem_univ (0 : PauliIdx n))
    simp only [↓reduceIte, zero_add] at hadd2
    rw [← hadd2]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hne : x ≠ 0 := (Finset.mem_erase.mp hx).1
    simp [hne]
  rw [hsplit]
  linarith

/-! ### Section 3.1: Intolerant Emptiness Testing (`alg:intol_empt`, `thm:intol_empt`) -/

/-- Per-query evolution time `t = π / (2 L)` for Algorithm 1 (matching `c = 2/π²`, `t*(c) = π`). -/
noncomputable def intolEmptinessTimeStep (L : ℝ) : ℝ :=
  Real.pi / (2 * L)

/-- Query count `N` for Algorithm 1 (`alg:intol_empt`, `main.tex:301, 327`). -/
noncomputable def intolEmptinessQueries (L ε δ : ℝ) : ℕ :=
  if ε ≤ L then Nat.ceil (L ^ 2 * Real.log (1 / δ) / ε ^ 2) else 0

/-- Total evolution time `T = N · t` for Algorithm 1 (`main.tex:303`). -/
noncomputable def intolEmptinessTotalTime (L ε δ : ℝ) : ℝ :=
  (intolEmptinessQueries L ε δ : ℝ) * intolEmptinessTimeStep L

/-- **Algorithm 1 (`alg:intol_empt`, `main.tex:322-337`)**: performs `N` independent Bell
samples on `U(t) = exp(-i H t)` and outputs `true` (`EMPTY`) iff every sample is the identity
Pauli `0`, and `false` (`NOT EMPTY`) otherwise. -/
noncomputable def intolEmptinessPMF {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : H.IsHermitian)
    (L ε δ : ℝ) : PMF Bool :=
  let t := intolEmptinessTimeStep L
  let N := intolEmptinessQueries L ε δ
  let U := timeEvol H t
  let hU := timeEvol_mem_unitaryGroup hH t
  (Cslib.Probability.PMF.pi (fun _ : Fin N ↦ bellSamplingPMF U hU)).map
    fun ω : Fin N → PauliIdx n ↦ decide (∀ i : Fin N, ω i = 0)

/-- Exact probability that `intolEmptinessPMF` outputs `true` (`EMPTY`) equals `(Pr[I])^N`. -/
theorem intolEmptinessPMF_true_toReal {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : H.IsHermitian)
    (L ε δ : ℝ) :
    (intolEmptinessPMF H hH L ε δ true).toReal =
      (bellSamplingPMF (timeEvol H (intolEmptinessTimeStep L))
        (timeEvol_mem_unitaryGroup hH (intolEmptinessTimeStep L)) 0).toReal ^
        intolEmptinessQueries L ε δ := by
  let t := intolEmptinessTimeStep L
  let N := intolEmptinessQueries L ε δ
  let μ := bellSamplingPMF (timeEvol H t) (timeEvol_mem_unitaryGroup hH t)
  change ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ μ)).map
    (fun ω : Fin N → PauliIdx n ↦ decide (∀ i : Fin N, ω i = 0)) true).toReal = (μ 0).toReal ^ N
  rw [pmf_map_decide_true_toReal]
  have hsing :
      {ω : Fin N → PauliIdx n | ∀ i : Fin N, ω i = 0} = {fun _ : Fin N ↦ (0 : PauliIdx n)} := by
    ext ω; simp [funext_iff]
  rw [hsing, PMF.toOuterMeasure_apply_singleton, Cslib.Probability.PMF.pi_apply]
  simp [ENNReal.toReal_pow]

/-- **Theorem 2** (`thm:intol_empt`, `main.tex:299-318`): Algorithm 1 (`intolEmptinessPMF`)
decides the Intolerant Emptiness Testing problem (`Problem 1`, `main.tex:293-295`) with success
probability `≥ 1 - δ`, query count `N ≤ 3 L² log(1/δ) / ε²`, and total evolution time
`T ≤ (3π / 2) L log(1/δ) / ε²`. -/
theorem thm_intol_empt {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (hTr : H.trace = 0)
    {L ε δ : ℝ} (hL : 0 < L) (hspec : specNorm H ≤ L)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (H = 0 → 1 - δ ≤ (intolEmptinessPMF H hH L ε δ true).toReal) ∧
    (ε ≤ normFrob H → 1 - δ ≤ (intolEmptinessPMF H hH L ε δ false).toReal) ∧
    (intolEmptinessQueries L ε δ : ℝ) ≤ 3 * (L ^ 2 * Real.log (1 / δ) / ε ^ 2) ∧
    intolEmptinessTotalTime L ε δ ≤ (3 * Real.pi / 2) * (L * Real.log (1 / δ) / ε ^ 2) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log (1 / δ) := by
    have h2le : (2 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]; linarith
    have hlog := Real.log_le_log zero_lt_two h2le
    linarith [Real.log_two_gt_d9]
  have hQ_bound : (intolEmptinessQueries L ε δ : ℝ) ≤ 3 * (L ^ 2 * Real.log (1 / δ) / ε ^ 2) := by
    unfold intolEmptinessQueries
    split_ifs with hεL
    · set x := L ^ 2 * Real.log (1 / δ) / ε ^ 2
      have hx_ge : (1 / 2 : ℝ) ≤ x := by
        have h1 : (1 : ℝ) ≤ L ^ 2 / ε ^ 2 := by
          rw [one_le_div (pow_pos hε 2)]
          exact pow_le_pow_left₀ hε.le hεL 2
        have hEq : x = (L ^ 2 / ε ^ 2) * Real.log (1 / δ) := by simp only [x]; ring
        rw [hEq]
        nlinarith
      have hceil : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    · simp only [Nat.cast_zero]
      have hlog_nn : 0 ≤ Real.log (1 / δ) := by linarith
      positivity
  have hT_bound :
      intolEmptinessTotalTime L ε δ ≤ (3 * Real.pi / 2) * (L * Real.log (1 / δ) / ε ^ 2) := by
    rw [intolEmptinessTotalTime, intolEmptinessTimeStep]
    have hstep_nn : 0 ≤ Real.pi / (2 * L) := by positivity
    calc (intolEmptinessQueries L ε δ : ℝ) * (Real.pi / (2 * L))
        ≤ (3 * (L ^ 2 * Real.log (1 / δ) / ε ^ 2)) * (Real.pi / (2 * L)) :=
          mul_le_mul_of_nonneg_right hQ_bound hstep_nn
      _ = (3 * Real.pi / 2) * (L * Real.log (1 / δ) / ε ^ 2) := by
          field_simp [hL.ne', hε.ne']
  refine ⟨?_, ?_, hQ_bound, hT_bound⟩
  · rintro rfl
    rw [intolEmptinessPMF_true_toReal]
    have h1 : (bellSamplingPMF (timeEvol (0 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        (intolEmptinessTimeStep L))
        (timeEvol_mem_unitaryGroup hH (intolEmptinessTimeStep L)) 0).toReal = 1 := by
      rw [bellSamplingPMF_toReal]
      simp [timeEvol_zero_ham, pauliCoeff_zero_idx, Matrix.trace_one, Fintype.card_pi,
        Fintype.card_bool]
    rw [h1, one_pow]
    linarith
  · intro hnorm
    have hεL : ε ≤ L := hnorm.trans ((normFrob_le_specNorm H).trans hspec)
    have hsum1 := pmf_bool_add_toReal (intolEmptinessPMF H hH L ε δ)
    suffices herr : (intolEmptinessPMF H hH L ε δ true).toReal ≤ δ by linarith
    rw [intolEmptinessPMF_true_toReal]
    set t := intolEmptinessTimeStep L
    set N := intolEmptinessQueries L ε δ
    have hc0 : 0 < 2 / Real.pi ^ 2 := by positivity
    have hcos_pi : Real.cos Real.pi = 1 - (2 / Real.pi ^ 2) * Real.pi ^ 2 := by
      rw [Real.cos_pi]
      have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
      field_simp [hpi]
      ring
    have ht_abs : |t| ≤ Real.pi / (2 * L) := by
      rw [abs_of_pos (by unfold t intolEmptinessTimeStep; positivity)]
      exact le_rfl
    have hup := thm_identity_bounds_upper hH hTr hL hspec Real.pi_pos (by linarith [Real.pi_pos])
      hcos_pi ht_abs
    have hprob_le :
        (bellSamplingPMF (timeEvol H t) (timeEvol_mem_unitaryGroup hH t) 0).toReal ≤
          1 - ε ^ 2 / L ^ 2 := by
      have hsimpl : 2 * (2 / Real.pi ^ 2) * normFrob H ^ 2 * t ^ 2 = normFrob H ^ 2 / L ^ 2 := by
        unfold t intolEmptinessTimeStep
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi, hL.ne']
      rw [hsimpl] at hup
      have hsq : ε ^ 2 / L ^ 2 ≤ normFrob H ^ 2 / L ^ 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hε.le hnorm 2) (sq_nonneg L)
      linarith
    have hprob_nn :
        0 ≤ (bellSamplingPMF (timeEvol H t) (timeEvol_mem_unitaryGroup hH t) 0).toReal :=
      ENNReal.toReal_nonneg
    have hexp_step : 1 - ε ^ 2 / L ^ 2 ≤ Real.exp (-(ε ^ 2 / L ^ 2)) := by
      linarith [Real.add_one_le_exp (-(ε ^ 2 / L ^ 2))]
    have hN_ge : L ^ 2 * Real.log (1 / δ) / ε ^ 2 ≤ (N : ℝ) := by
      simp only [N, intolEmptinessQueries, hεL, ↓reduceIte]
      exact Nat.le_ceil _
    calc (bellSamplingPMF (timeEvol H t) (timeEvol_mem_unitaryGroup hH t) 0).toReal ^ N
        ≤ (Real.exp (-(ε ^ 2 / L ^ 2))) ^ N :=
          pow_le_pow_left₀ hprob_nn (hprob_le.trans hexp_step) N
      _ = Real.exp (-((N : ℝ) * (ε ^ 2 / L ^ 2))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (1 / δ)) := by
          apply Real.exp_le_exp.mpr
          have hmul : Real.log (1 / δ) ≤ (N : ℝ) * (ε ^ 2 / L ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_right hN_ge (div_nonneg (sq_nonneg ε) (sq_nonneg L))
            have h2 : L ^ 2 * Real.log (1 / δ) / ε ^ 2 * (ε ^ 2 / L ^ 2) = Real.log (1 / δ) := by
              field_simp [hL.ne', hε.ne']
            linarith
          linarith
      _ = δ := by
          rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]

/-! ### General Bell-sampling empirical threshold test -/

/-- Performs `N` independent Bell samples of unitary `U` and returns `true` (`EMPTY`) iff
the fraction of non-identity samples is strictly less than `threshold` (`alg:tol_empt`). -/
noncomputable def bellThresholdTestPMF {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (N : ℕ) (threshold : ℝ) : PMF Bool :=
  (Cslib.Probability.PMF.pi (fun _ : Fin N ↦ bellSamplingPMF U hU)).map
    fun ω : Fin N → PauliIdx n ↦
      decide ((∑ i : Fin N, if decide (ω i ≠ 0) then (1 : ℝ) else 0) < (N : ℝ) * threshold)

/-- Upper-tail guarantee for `bellThresholdTestPMF`: if `Pr_U[¬I] ≤ p₁ < p₂ < 1`, then with
midpoint threshold `(p₁ + p₂) / 2`, the probability of falsely returning `false` (`NOT EMPTY`) is
at most `exp(-N (p₂ - p₁)² / (8 p₂))`. -/
theorem bellThresholdTestPMF_false_le {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (N : ℕ) {p₁ p₂ : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂1 : p₂ < 1)
    (hnonId : 1 - (bellSamplingPMF U hU 0).toReal ≤ p₁) :
    (bellThresholdTestPMF U hU N ((p₁ + p₂) / 2) false).toReal ≤
      Real.exp (-(N : ℝ) * ((p₂ - p₁) ^ 2 / (8 * p₂))) := by
  rw [bellThresholdTestPMF, pmf_map_decide_false_toReal]
  simp only [not_lt]
  refine bernoulli_threshold_test_upper_err N (bellSamplingPMF U hU) (fun x ↦ decide (x ≠ 0))
    hp₁0 hp₁₂ hp₂1 ?_
  rw [sum_bellSampling_nonId_indicator U hU]
  exact hnonId

/-- Lower-tail guarantee for `bellThresholdTestPMF`: if `0 ≤ p₁ < p₂ < 1` and `p₂ ≤ Pr_U[¬I]`,
then with midpoint threshold `(p₁ + p₂) / 2`, the probability of falsely returning `true` (`EMPTY`)
is at most `exp(-N (p₂ - p₁)² / (8 p₂))`. -/
theorem bellThresholdTestPMF_true_le {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (N : ℕ) {p₁ p₂ : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂1 : p₂ < 1)
    (hnonId : p₂ ≤ 1 - (bellSamplingPMF U hU 0).toReal) :
    (bellThresholdTestPMF U hU N ((p₁ + p₂) / 2) true).toReal ≤
      Real.exp (-(N : ℝ) * ((p₂ - p₁) ^ 2 / (8 * p₂))) := by
  rw [bellThresholdTestPMF, pmf_map_decide_true_toReal]
  refine bernoulli_threshold_test_lower_err N (bellSamplingPMF U hU) (fun x ↦ decide (x ≠ 0))
    hp₁0 hp₁₂ hp₂1 ?_
  rw [sum_bellSampling_nonId_indicator U hU]
  exact hnonId

/-! ### Section 3.2: Tolerant Emptiness Testing (`alg:tol_empt`, `thm:tol_empt`) -/

/-- Gap ratio `η = 1 - ε₁² / ε₂²` for tolerant emptiness testing (`main.tex:353`). -/
noncomputable def tolEta (ε₁ ε₂ : ℝ) : ℝ :=
  1 - ε₁ ^ 2 / ε₂ ^ 2

/-- Optimal parameter `c = (ε₁² + ε₂²) / (4 ε₂²)` (`main.tex:390`). -/
noncomputable def tolC (ε₁ ε₂ : ℝ) : ℝ :=
  (ε₁ ^ 2 + ε₂ ^ 2) / (4 * ε₂ ^ 2)

/-- Per-query evolution time `t = √((3 / 2) (1 - ε₁² / ε₂²)) / L` (`main.tex:392, 404`). -/
noncomputable def tolTimeStep (L ε₁ ε₂ : ℝ) : ℝ :=
  Real.sqrt ((3 / 2 : ℝ) * tolEta ε₁ ε₂) / L

/-- Decision threshold `p_{1/2} = (3 ε₁² + ε₂²) t² / 4` (`main.tex:397, 413`). -/
noncomputable def tolThreshold (L ε₁ ε₂ : ℝ) : ℝ :=
  (3 * ε₁ ^ 2 + ε₂ ^ 2) * tolTimeStep L ε₁ ε₂ ^ 2 / 4

/-- Query count `N` for Algorithm 2 (`alg:tol_empt`, `main.tex:353, 405`). -/
noncomputable def tolEmptinessQueries (L ε₁ ε₂ δ : ℝ) : ℕ :=
  if ε₂ ≤ L then
    Nat.ceil (64 * L ^ 2 * Real.log (1 / δ) / (3 * ε₂ ^ 2 * tolEta ε₁ ε₂ ^ 3))
  else 0

/-- Total evolution time `T = N · t` for Algorithm 2 (`main.tex:355`). -/
noncomputable def tolEmptinessTotalTime (L ε₁ ε₂ δ : ℝ) : ℝ :=
  (tolEmptinessQueries L ε₁ ε₂ δ : ℝ) * tolTimeStep L ε₁ ε₂

/-- **Algorithm 2 (`alg:tol_empt`, `main.tex:400-420`)**: performs `N` independent Bell
samples on `U(t) = exp(-i H t)` and returns `true` (`EMPTY`) iff the empirical non-identity
frequency is strictly below `p_{1/2} = (3 ε₁² + ε₂²) t² / 4`. -/
noncomputable def tolEmptinessPMF {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : H.IsHermitian)
    (L ε₁ ε₂ δ : ℝ) : PMF Bool :=
  if ε₂ ≤ L then
    let t := tolTimeStep L ε₁ ε₂
    let N := tolEmptinessQueries L ε₁ ε₂ δ
    bellThresholdTestPMF (timeEvol H t) (timeEvol_mem_unitaryGroup hH t) N
      (tolThreshold L ε₁ ε₂)
  else
    PMF.pure true

private theorem tol_empt_params_props {L ε₁ ε₂ δ : ℝ}
    (hL : 0 < L) (hε₁ : 0 ≤ ε₁) (hε₁₂ : ε₁ < ε₂) (hδ0 : 0 < δ) (hε₂L : ε₂ ≤ L) :
    let c := tolC ε₁ ε₂
    let t := tolTimeStep L ε₁ ε₂
    let N := tolEmptinessQueries L ε₁ ε₂ δ
    let p₁ := ε₁ ^ 2 * t ^ 2
    let p₂ := 2 * c * ε₂ ^ 2 * t ^ 2
    0 < c ∧ c < 1 / 2 ∧ 0 < t ∧ 0 ≤ p₁ ∧ p₁ < p₂ ∧ p₂ < 1 ∧
      (p₁ + p₂) / 2 = tolThreshold L ε₁ ε₂ ∧
      Real.exp (-(N : ℝ) * ((p₂ - p₁) ^ 2 / (8 * p₂))) ≤ δ := by
  have hε₂ : 0 < ε₂ := lt_of_le_of_lt hε₁ hε₁₂
  set η := tolEta ε₁ ε₂ with hη_def
  have hη0 : 0 < η := by
    rw [hη_def, tolEta, sub_pos, div_lt_one (pow_pos hε₂ 2)]
    exact pow_lt_pow_left₀ hε₁₂ hε₁ (by norm_num)
  have hη1 : η ≤ 1 := by
    rw [hη_def, tolEta]
    have : 0 ≤ ε₁ ^ 2 / ε₂ ^ 2 := by positivity
    linarith
  set c := tolC ε₁ ε₂ with hc_def
  set t := tolTimeStep L ε₁ ε₂ with ht_def
  set N := tolEmptinessQueries L ε₁ ε₂ δ with hN_def
  set p₁ := ε₁ ^ 2 * t ^ 2 with hp₁_def
  set p₂ := 2 * c * ε₂ ^ 2 * t ^ 2 with hp₂_def
  have ht_sq : t ^ 2 = (3 / 2 : ℝ) * η / L ^ 2 := by
    rw [ht_def, tolTimeStep, div_pow, Real.sq_sqrt (by positivity), ← hη_def]
  have ht_pos : 0 < t := by rw [ht_def, tolTimeStep, ← hη_def]; positivity
  have hc_eq : c = (2 - η) / 4 := by
    rw [hc_def, tolC, hη_def, tolEta]; field_simp [hε₂.ne']; ring
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 / 2 := by linarith
  have hp₁0 : 0 ≤ p₁ := by positivity
  have hp₁₂ : p₁ < p₂ := by
    rw [hp₁_def, hp₂_def, hc_def, tolC]
    have hdiff : 2 * ((ε₁ ^ 2 + ε₂ ^ 2) / (4 * ε₂ ^ 2)) * ε₂ ^ 2 - ε₁ ^ 2 =
        (ε₂ ^ 2 - ε₁ ^ 2) / 2 := by field_simp [hε₂.ne']; ring
    have hpos : 0 < (ε₂ ^ 2 - ε₁ ^ 2) / 2 := by
      have : ε₁ ^ 2 < ε₂ ^ 2 := pow_lt_pow_left₀ hε₁₂ hε₁ (by norm_num)
      linarith
    have hsub_eq : 2 * ((ε₁ ^ 2 + ε₂ ^ 2) / (4 * ε₂ ^ 2)) * ε₂ ^ 2 * t ^ 2 - ε₁ ^ 2 * t ^ 2 =
        ((ε₂ ^ 2 - ε₁ ^ 2) / 2) * t ^ 2 := by
      calc 2 * ((ε₁ ^ 2 + ε₂ ^ 2) / (4 * ε₂ ^ 2)) * ε₂ ^ 2 * t ^ 2 - ε₁ ^ 2 * t ^ 2
          = (2 * ((ε₁ ^ 2 + ε₂ ^ 2) / (4 * ε₂ ^ 2)) * ε₂ ^ 2 - ε₁ ^ 2) * t ^ 2 := by ring
        _ = ((ε₂ ^ 2 - ε₁ ^ 2) / 2) * t ^ 2 := by rw [hdiff]
    have hmul_pos : 0 < ((ε₂ ^ 2 - ε₁ ^ 2) / 2) * t ^ 2 := mul_pos hpos (pow_pos ht_pos 2)
    linarith
  have hp₂1 : p₂ < 1 := by
    rw [hp₂_def, hc_eq, ht_sq]
    have hηprod : η * (2 - η) ≤ 1 := by nlinarith
    have hεL2 : ε₂ ^ 2 / L ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hL 2)]
      exact pow_le_pow_left₀ hε₂.le hε₂L 2
    have hEq : 2 * ((2 - η) / 4) * ε₂ ^ 2 * (3 / 2 * η / L ^ 2) =
        (3 / 4) * (η * (2 - η)) * (ε₂ ^ 2 / L ^ 2) := by ring
    rw [hEq]
    have hnn : 0 ≤ η * (2 - η) := mul_nonneg hη0.le (by linarith)
    have h1 : (3 / 4 : ℝ) * (η * (2 - η)) ≤ 3 / 4 := by linarith
    have h2 : (3 / 4 : ℝ) * (η * (2 - η)) * (ε₂ ^ 2 / L ^ 2) ≤ 3 / 4 * 1 :=
      mul_le_mul h1 hεL2 (by positivity) (by norm_num)
    linarith
  have hmid : (p₁ + p₂) / 2 = tolThreshold L ε₁ ε₂ := by
    rw [hp₁_def, hp₂_def, hc_def, tolC, tolThreshold, ← ht_def]
    field_simp [hε₂.ne']
    ring
  have hrate : 3 * ε₂ ^ 2 * η ^ 3 / (64 * L ^ 2) ≤ (p₂ - p₁) ^ 2 / (8 * p₂) := by
    have hsub : p₂ - p₁ = η * ε₂ ^ 2 * t ^ 2 / 2 := by
      rw [hp₁_def, hp₂_def, hc_def, tolC, hη_def, tolEta]
      field_simp [hε₂.ne']; ring
    have hp₂_eq : p₂ = (2 - η) * ε₂ ^ 2 * t ^ 2 / 2 := by
      rw [hp₂_def, hc_eq]; ring
    rw [hsub, hp₂_eq, ht_sq]
    have h2η_pos : 0 < 2 - η := by linarith
    have hlhs : (η * ε₂ ^ 2 * (3 / 2 * η / L ^ 2) / 2) ^ 2 /
        (8 * ((2 - η) * ε₂ ^ 2 * (3 / 2 * η / L ^ 2) / 2)) =
        3 * ε₂ ^ 2 * η ^ 3 / (32 * (2 - η) * L ^ 2) := by
      field_simp [hL.ne', hε₂.ne', hη0.ne', h2η_pos.ne']; ring
    rw [hlhs]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg L)
  have hN_ge : 64 * L ^ 2 * Real.log (1 / δ) / (3 * ε₂ ^ 2 * η ^ 3) ≤ (N : ℝ) := by
    simp only [N, tolEmptinessQueries, hε₂L, ↓reduceIte, ← hη_def]
    exact Nat.le_ceil _
  have hexp_le : Real.exp (-(N : ℝ) * ((p₂ - p₁) ^ 2 / (8 * p₂))) ≤ δ := by
    calc Real.exp (-(N : ℝ) * ((p₂ - p₁) ^ 2 / (8 * p₂)))
        ≤ Real.exp (-(N : ℝ) * (3 * ε₂ ^ 2 * η ^ 3 / (64 * L ^ 2))) := by
          apply Real.exp_le_exp.mpr
          have hm := mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg (α := ℝ) N)
          linarith
      _ ≤ Real.exp (-Real.log (1 / δ)) := by
          apply Real.exp_le_exp.mpr
          have hmul := mul_le_mul_of_nonneg_right hN_ge
            (show 0 ≤ 3 * ε₂ ^ 2 * η ^ 3 / (64 * L ^ 2) by positivity)
          have hcancel :
              64 * L ^ 2 * Real.log (1 / δ) / (3 * ε₂ ^ 2 * η ^ 3) *
                (3 * ε₂ ^ 2 * η ^ 3 / (64 * L ^ 2)) = Real.log (1 / δ) := by
            field_simp [hL.ne', hε₂.ne', hη0.ne']
          linarith
      _ = δ := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  exact ⟨hc0, hc1, ht_pos, hp₁0, hp₁₂, hp₂1, hmid, hexp_le⟩

/-- **Theorem 3** (`thm:tol_empt`, `main.tex:351-394`): Algorithm 2 (`tolEmptinessPMF`) decides
the Tolerant Emptiness Testing problem (`Problem 2`, `main.tex:345-347`) with success probability
`≥ 1 - δ`, query count `N ≤ 23 L² log(1/δ) / (ε₂² (1 - ε₁²/ε₂²)³)`, and total evolution time
`T ≤ 29 L log(1/δ) / (ε₂² (1 - ε₁²/ε₂²)^{5/2})`. -/
theorem thm_tol_empt {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (hTr : H.trace = 0)
    {L ε₁ ε₂ δ : ℝ} (hL : 0 < L) (hspec : specNorm H ≤ L)
    (hε₁ : 0 ≤ ε₁) (hε₁₂ : ε₁ < ε₂) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (normFrob H ≤ ε₁ → 1 - δ ≤ (tolEmptinessPMF H hH L ε₁ ε₂ δ true).toReal) ∧
    (ε₂ ≤ normFrob H → 1 - δ ≤ (tolEmptinessPMF H hH L ε₁ ε₂ δ false).toReal) ∧
    (tolEmptinessQueries L ε₁ ε₂ δ : ℝ) ≤
      23 * (L ^ 2 * Real.log (1 / δ) / (ε₂ ^ 2 * (1 - ε₁ ^ 2 / ε₂ ^ 2) ^ 3)) ∧
    tolEmptinessTotalTime L ε₁ ε₂ δ ≤
      29 * (L * Real.log (1 / δ) / (ε₂ ^ 2 * (1 - ε₁ ^ 2 / ε₂ ^ 2) ^ (5 / 2 : ℝ))) := by
  have hε₂ : 0 < ε₂ := lt_of_le_of_lt hε₁ hε₁₂
  set η := tolEta ε₁ ε₂ with hη_def
  have hη0 : 0 < η := by
    rw [hη_def, tolEta, sub_pos, div_lt_one (pow_pos hε₂ 2)]
    exact pow_lt_pow_left₀ hε₁₂ hε₁ (by norm_num)
  have hη1 : η ≤ 1 := by
    rw [hη_def, tolEta]
    have : 0 ≤ ε₁ ^ 2 / ε₂ ^ 2 := by positivity
    linarith
  have hlog2 : (69 / 100 : ℝ) < Real.log (1 / δ) := by
    have h2le : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have hlog := Real.log_le_log zero_lt_two h2le
    linarith [Real.log_two_gt_d9]
  have hQ_bound :
      (tolEmptinessQueries L ε₁ ε₂ δ : ℝ) ≤
        23 * (L ^ 2 * Real.log (1 / δ) / (ε₂ ^ 2 * η ^ 3)) := by
    unfold tolEmptinessQueries
    split_ifs with hε₂L
    · set B := L ^ 2 * Real.log (1 / δ) / (ε₂ ^ 2 * η ^ 3)
      have hB_ge : (69 / 100 : ℝ) ≤ B := by
        have hη3 : η ^ 3 ≤ 1 := pow_le_one₀ hη0.le hη1
        have hle2 : ε₂ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hε₂.le hε₂L 2
        have h1 : (1 : ℝ) ≤ L ^ 2 / (ε₂ ^ 2 * η ^ 3) := by
          rw [one_le_div (mul_pos (pow_pos hε₂ 2) (pow_pos hη0 3))]
          have : ε₂ ^ 2 * η ^ 3 ≤ ε₂ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hη3 (sq_nonneg ε₂)
          linarith
        have hEq : B = (L ^ 2 / (ε₂ ^ 2 * η ^ 3)) * Real.log (1 / δ) := by
          simp only [B]; ring
        rw [hEq]
        have hm := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Real.log (1 / δ) by linarith)
        linarith
      have harg : 64 * L ^ 2 * Real.log (1 / δ) / (3 * ε₂ ^ 2 * η ^ 3) = (64 / 3) * B := by
        simp only [B]; ring
      rw [← hη_def, harg]
      have hceil : (Nat.ceil ((64 / 3 : ℝ) * B) : ℝ) < (64 / 3) * B + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      linarith
    · simp only [Nat.cast_zero]
      have hlog_nn : 0 ≤ Real.log (1 / δ) := by linarith
      positivity
  have hT_bound :
      tolEmptinessTotalTime L ε₁ ε₂ δ ≤
        29 * (L * Real.log (1 / δ) / (ε₂ ^ 2 * η ^ (5 / 2 : ℝ))) := by
    rw [tolEmptinessTotalTime, tolTimeStep, ← hη_def]
    have hstep_nn : 0 ≤ Real.sqrt ((3 / 2 : ℝ) * η) / L := by positivity
    have h23 : 23 * Real.sqrt (3 / 2 : ℝ) ≤ 29 := by
      rw [← sq_le_sq₀ (by positivity) (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hrpow : η ^ (5 / 2 : ℝ) * Real.sqrt η = η ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hη0]
      norm_num
    have hsqrt_mul : Real.sqrt ((3 / 2 : ℝ) * η) = Real.sqrt (3 / 2 : ℝ) * Real.sqrt η :=
      Real.sqrt_mul (by norm_num) η
    calc (tolEmptinessQueries L ε₁ ε₂ δ : ℝ) * (Real.sqrt ((3 / 2 : ℝ) * η) / L)
        ≤ (23 * (L ^ 2 * Real.log (1 / δ) / (ε₂ ^ 2 * η ^ 3))) *
            (Real.sqrt ((3 / 2 : ℝ) * η) / L) :=
          mul_le_mul_of_nonneg_right hQ_bound hstep_nn
      _ = (23 * Real.sqrt (3 / 2 : ℝ)) *
            (L * Real.log (1 / δ) / (ε₂ ^ 2 * η ^ (5 / 2 : ℝ))) := by
          rw [hsqrt_mul, ← hrpow]
          have hsqη : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη0).ne'
          have hr5 : η ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hη0 _).ne'
          field_simp [hL.ne', hε₂.ne', hsqη, hr5]
      _ ≤ 29 * (L * Real.log (1 / δ) / (ε₂ ^ 2 * η ^ (5 / 2 : ℝ))) := by
          have hfac : 0 ≤ L * Real.log (1 / δ) / (ε₂ ^ 2 * η ^ (5 / 2 : ℝ)) := by
            have : 0 ≤ Real.log (1 / δ) := by linarith
            have : 0 < η ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hη0 _
            positivity
          exact mul_le_mul_of_nonneg_right h23 hfac
  refine ⟨?_, ?_, hQ_bound, hT_bound⟩
  · -- Case 1: `‖H‖_F ≤ ε₁`
    intro hle
    unfold tolEmptinessPMF
    split_ifs with hε₂L
    · obtain ⟨_, _, _, hp₁0, hp₁₂, hp₂1, hmid, hexp_le⟩ :=
        tol_empt_params_props hL hε₁ hε₁₂ hδ0 hε₂L
      set t := tolTimeStep L ε₁ ε₂
      set N := tolEmptinessQueries L ε₁ ε₂ δ
      have hlow := (thm_identity_bounds_lower hH hTr t).2
      have hnonId :
          1 - (bellSamplingPMF (timeEvol H t) (timeEvol_mem_unitaryGroup hH t) 0).toReal ≤
            ε₁ ^ 2 * t ^ 2 := by
        have hsq : normFrob H ^ 2 ≤ ε₁ ^ 2 := pow_le_pow_left₀ (normFrob_nonneg H) hle 2
        have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg t)
        linarith
      have herr := bellThresholdTestPMF_false_le (timeEvol H t) (timeEvol_mem_unitaryGroup hH t) N
        hp₁0 hp₁₂ hp₂1 hnonId
      rw [hmid] at herr
      have hsum1 := pmf_bool_add_toReal
        (bellThresholdTestPMF (timeEvol H t) (timeEvol_mem_unitaryGroup hH t) N
          (tolThreshold L ε₁ ε₂))
      linarith
    · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]
      linarith
  · -- Case 2: `ε₂ ≤ ‖H‖_F`
    intro hge
    have hε₂L : ε₂ ≤ L := hge.trans ((normFrob_le_specNorm H).trans hspec)
    unfold tolEmptinessPMF
    simp only [hε₂L, ↓reduceIte]
    obtain ⟨hc0, hc1, ht_pos, hp₁0, hp₁₂, hp₂1, hmid, hexp_le⟩ :=
      tol_empt_params_props hL hε₁ hε₁₂ hδ0 hε₂L
    set c := tolC ε₁ ε₂ with hc_def
    set t := tolTimeStep L ε₁ ε₂ with ht_def
    set N := tolEmptinessQueries L ε₁ ε₂ δ
    have hc_eq : c = (2 - η) / 4 := by
      rw [hc_def, tolC, hη_def, tolEta]; field_simp [hε₂.ne']; ring
    have ht_le_tStar : |t| ≤ tStar c hc0 hc1 / (2 * L) := by
      rw [abs_of_pos ht_pos, le_div_iff₀ (by positivity)]
      have h2Lt : t * (2 * L) = Real.sqrt (24 * (1 / 2 - c)) := by
        rw [ht_def, tolTimeStep, ← hη_def, hc_eq]
        have harg : 24 * (1 / 2 - (2 - η) / 4) = 4 * ((3 / 2 : ℝ) * η) := by ring
        have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [harg, Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num), hsq4]
        field_simp [hL.ne']
      rw [h2Lt]
      exact sqrt_le_tStar hc0 hc1
    have hup := thm_identity_bounds_upper hH hTr hL hspec
      (tStar_mem_Ioo hc0 hc1).1 (tStar_mem_Ioo hc0 hc1).2 (cos_tStar hc0 hc1) ht_le_tStar
    have hnonId :
        2 * c * ε₂ ^ 2 * t ^ 2 ≤
          1 - (bellSamplingPMF (timeEvol H t) (timeEvol_mem_unitaryGroup hH t) 0).toReal := by
      have hsq : ε₂ ^ 2 ≤ normFrob H ^ 2 := pow_le_pow_left₀ hε₂.le hge 2
      have hm1 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * c by linarith)
      have hm2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg t)
      linarith
    have herr := bellThresholdTestPMF_true_le (timeEvol H t) (timeEvol_mem_unitaryGroup hH t) N
      hp₁0 hp₁₂ hp₂1 hnonId
    rw [hmid] at herr
    have hsum1 := pmf_bool_add_toReal
      (bellThresholdTestPMF (timeEvol H t) (timeEvol_mem_unitaryGroup hH t) N
        (tolThreshold L ε₁ ε₂))
    linarith

end Papers.arxiv_2509_07937
