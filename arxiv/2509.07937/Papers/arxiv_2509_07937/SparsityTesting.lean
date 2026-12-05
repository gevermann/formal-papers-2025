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

public import Papers.arxiv_2509_07937.SparsityLearning
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparsity Testing (`Section 5`: Algorithm 6, Theorem 5, and Multi-Qubit Non-Vacuity Witnesses)

This module formalizes Section 5 of S. D. Sinha and Y. Tong, *Improved Hamiltonian learning and
sparsity testing through Bell sampling* (`arXiv:2509.07937`, `main.tex:579-679`), combining
Algorithm 5 (`sparseLearnPMF`), Lemma 2 (`lem_trotter`), and the Bell-sampling empirical threshold
test (`bellThresholdTestPMF`) into Algorithm 6 (`intolSparseTestPMF`), together with concrete
multi-qubit (`n = 2`) joint non-vacuity witnesses for all headline theorems.

## Main definitions

* `Papers.arxiv_2509_07937.IsEpsFarFromMSparse`: `ε`-farness from `M`-sparse Hamiltonians in
  normalized Frobenius norm (`Problem 4`, `main.tex:581-583`).
* `Papers.arxiv_2509_07937.intolSparseTestPMF`, `intolSparseTestTotalTime`: Algorithm 6
  (`alg:intol_sparse_test`, `main.tex:664-679`), deciding intolerant `M`-sparsity testing via
  sparse learning plus Trotterized Bell-sampling emptiness testing.

## Main results

* `Papers.arxiv_2509_07937.thm_intol_sparse`: Theorem 5 (`thm:intol_sparse`, `main.tex:625-661`)
  for all `L > 0`, giving success probability `≥ 1 - δ` and total `H`-evolution time
  `O~(M^{3/2} / ε + L M / ε²)`.
* `Papers.arxiv_2509_07937.thm_intol_sparse_of_one_le`: immediate corollary for `L ≥ 1` matching
  the paper's stated bound `O~(L M^{3/2} / ε + L M / ε²)` (`main.tex:627`).
* `Papers.arxiv_2509_07937.witness_all_main_theorems`: joint non-vacuity witness instantiating
  Theorems 1–5 and Lemmas 1–2 on concrete non-degenerate 2-qubit Hamiltonians. -/

public section

namespace Papers.arxiv_2509_07937

open Matrix Finset Real Set

/-! ### Problem 4 (`main.tex:581-583`) and Algorithm 6 (`alg:intol_sparse_test`) -/

/-- `H` is `ε`-far from `M`-sparse in normalized Frobenius norm (`Problem 4`, `main.tex:582`):
every `M`-sparse operator `H'` satisfies `‖H - H'‖_F ≥ ε`. -/
def IsEpsFarFromMSparse {n : ℕ} (M : ℕ) (ε : ℝ)
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  ∀ H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, IsMSparse M H' → ε ≤ normFrob (H - H')

/-- Unfolding characterization of `IsEpsFarFromMSparse`. -/
theorem isEpsFarFromMSparse_iff {n : ℕ} {M : ℕ} {ε : ℝ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} :
    IsEpsFarFromMSparse M ε H ↔
      ∀ H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, IsMSparse M H' → ε ≤ normFrob (H - H') := by
  rw [IsEpsFarFromMSparse]

/-- Phase-2 per-query evolution time `t = √(9/8) / (L (M + 1))` (`main.tex:639, 668`). -/
noncomputable def intolSparseTestTimeStep (M : ℕ) (L : ℝ) : ℝ :=
  Real.sqrt (9 / 8 : ℝ) / (L * ((M : ℝ) + 1))

/-- Phase-2 Trotter step count `r = max 1 ⌈8 t L² √M / ε⌉` (`main.tex:648, 668`). -/
noncomputable def intolSparseTestTrotterSteps (M : ℕ) (L ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (8 * intolSparseTestTimeStep M L * L ^ 2 * Real.sqrt (M : ℝ) / ε))

/-- Phase-2 corrected Bell-sampling non-identity threshold
`(p₁' + p₂') / 2 = ((66 - 4 √10) / 128) ε² t²` (`main.tex:650-653`). -/
noncomputable def intolSparseTestThreshold (M : ℕ) (L ε : ℝ) : ℝ :=
  ((66 - 4 * Real.sqrt 10) / 128 : ℝ) * ε ^ 2 * intolSparseTestTimeStep M L ^ 2

/-- Phase-2 Bell-sampling query count `N₂` (`main.tex:658`). -/
noncomputable def intolSparseTestQueries (M : ℕ) (L ε δ : ℝ) : ℕ :=
  if ε ≤ L then
    Nat.ceil (2100 * L ^ 2 * ((M : ℝ) + 1) ^ 2 * Real.log (2 / δ) / ε ^ 2)
  else 0

/-- Helper: real scalar multiple of a Hermitian matrix is Hermitian. -/
private theorem isHermitian_ofReal_smul {n : ℕ} (r : ℝ)
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) :
    ((r : ℂ) • H).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hH.eq]

/-- **Algorithm 6 (`alg:intol_sparse_test`, `main.tex:664-679`)**:
1. Rescale `H` by `L⁻¹` and run Algorithm 5 (`sparseLearnPMF`) to precision `ε / (4 L √M)` and
   failure probability `δ / 2`, then rescale the learned `M`-sparse Hamiltonian back by `L` to
   obtain `Ĥ`.
2. Run a Trotterized Bell-sampling threshold test on `U' = (exp(i Ĥ t / r) exp(-i H t / r))^r`
   with corrected thresholds accounting for Trotter error `≤ ε t / 8`, returning `true`
   (`M`-SPARSE) iff the empirical non-identity rate is below `intolSparseTestThreshold`. -/
noncomputable def intolSparseTestPMF {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : H.IsHermitian)
    (M : ℕ) (L ε δ : ℝ) : PMF Bool :=
  if ε ≤ L then
    let H_scaled := ((L⁻¹ : ℝ) : ℂ) • H
    let hHs : H_scaled.IsHermitian := isHermitian_ofReal_smul L⁻¹ hH
    let ε₁ := ε / (4 * L * Real.sqrt (M : ℝ))
    (sparseLearnPMF H_scaled hHs M ε₁ (δ / 2)).bind fun Hhat₁ ↦
      let Hhat := ((L : ℝ) : ℂ) • Hhat₁
      if hHhat : Hhat.IsHermitian then
        let t := intolSparseTestTimeStep M L
        let r := intolSparseTestTrotterSteps M L ε
        let U' := trotterStep H Hhat (t / r) ^ r
        let hU' : U' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
          (Matrix.unitaryGroup _ ℂ).pow_mem (trotterStep_mem_unitaryGroup hH hHhat (t / r)) r
        bellThresholdTestPMF U' hU' (intolSparseTestQueries M L ε δ)
          (intolSparseTestThreshold M L ε)
      else
        PMF.pure true
  else
    PMF.pure true

/-- Deterministic (worst-case) total `H`-evolution time of Algorithm 6 (`main.tex:655-660`). -/
noncomputable def intolSparseTestTotalTime (M : ℕ) (L ε δ : ℝ) : ℝ :=
  if ε ≤ L then
    L⁻¹ * sparseLearnTotalTime M (ε / (4 * L * Real.sqrt (M : ℝ))) (δ / 2) +
      (intolSparseTestQueries M L ε δ : ℝ) * intolSparseTestTimeStep M L
  else 0

/-! ### Phase-2 parameter, Trotter perturbation, and total-time bounds -/

private theorem mul_sqrt_eq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx (by norm_num)]
    norm_num

/-- Phase-2 corrected threshold probabilities satisfy `0 ≤ p₁' < p₂' < 1`, midpoint equals
`intolSparseTestThreshold`, and the Chernoff-Hoeffding exponent satisfies
`exp(-N₂ (p₂' - p₁')² / (8 p₂')) ≤ δ / 2`. -/
private theorem intolSparseTest_phase2_params {M : ℕ} (hM : 0 < M)
    {L ε δ : ℝ} (hL : 0 < L) (hε0 : 0 < ε) (hεL : ε ≤ L) (hδ0 : 0 < δ) :
    let t := intolSparseTestTimeStep M L
    let p₁' := (25 / 64 : ℝ) * ε ^ 2 * t ^ 2
    let p₂' := ((41 - 4 * Real.sqrt 10) / 64 : ℝ) * ε ^ 2 * t ^ 2
    0 ≤ p₁' ∧ p₁' < p₂' ∧ p₂' < 1 ∧
      (p₁' + p₂') / 2 = intolSparseTestThreshold M L ε ∧
      Real.exp (-(intolSparseTestQueries M L ε δ : ℝ) * ((p₂' - p₁') ^ 2 / (8 * p₂'))) ≤
        δ / 2 := by
  intro t p₁' p₂'
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMplus : (2 : ℝ) ≤ (M : ℝ) + 1 := by linarith
  have ht_pos : 0 < t := by dsimp only [t, intolSparseTestTimeStep]; positivity
  have ht_sq : t ^ 2 = (9 / 8 : ℝ) / (L ^ 2 * ((M : ℝ) + 1) ^ 2) := by
    dsimp only [t, intolSparseTestTimeStep]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  have hsqrt10_lt : 4 * Real.sqrt 10 < 13 := by
    have h1 : Real.sqrt 10 < 13 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hsqrt10_nn : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  have hp₁0 : 0 ≤ p₁' := by dsimp only [p₁']; positivity
  have hgap_ge : (3 / 64 : ℝ) * ε ^ 2 * t ^ 2 ≤ p₂' - p₁' := by
    have hsub : p₂' - p₁' = ((16 - 4 * Real.sqrt 10) / 64 : ℝ) * ε ^ 2 * t ^ 2 := by
      dsimp only [p₁', p₂']; ring
    rw [hsub]
    have hcoeff : (3 / 64 : ℝ) ≤ (16 - 4 * Real.sqrt 10) / 64 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ ε ^ 2 * t ^ 2 by positivity)
    linarith
  have hp₁₂ : p₁' < p₂' := by
    have hpos : 0 < (3 / 64 : ℝ) * ε ^ 2 * t ^ 2 := by positivity
    linarith
  have hp₂_le : p₂' ≤ (41 / 64 : ℝ) * ε ^ 2 * t ^ 2 := by
    dsimp only [p₂']
    have hcoeff : (41 - 4 * Real.sqrt 10) / 64 ≤ 41 / 64 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ ε ^ 2 * t ^ 2 by positivity)
    linarith
  have hp₂1 : p₂' < 1 := by
    have hεL2 : ε ^ 2 / L ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hL 2)]
      exact pow_le_pow_left₀ hε0.le hεL 2
    have hM4 : (4 : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith
    have hprod : (41 / 64 : ℝ) * ε ^ 2 * t ^ 2 ≤ 369 / 2048 := by
      rw [ht_sq]
      have hEq : (41 / 64 : ℝ) * ε ^ 2 * ((9 / 8 : ℝ) / (L ^ 2 * ((M : ℝ) + 1) ^ 2)) =
          (369 / 512 : ℝ) * (ε ^ 2 / L ^ 2) * (1 / ((M : ℝ) + 1) ^ 2) := by
        field_simp [hL.ne', (show (M : ℝ) + 1 ≠ 0 by linarith)]; ring
      rw [hEq]
      have hinv : 1 / ((M : ℝ) + 1) ^ 2 ≤ 1 / 4 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) hM4
      have h1 : (369 / 512 : ℝ) * (ε ^ 2 / L ^ 2) ≤ 369 / 512 := by nlinarith
      have h2 := mul_le_mul h1 hinv (by positivity) (by norm_num)
      linarith
    linarith
  have hmid : (p₁' + p₂') / 2 = intolSparseTestThreshold M L ε := by
    dsimp only [p₁', p₂', t, intolSparseTestThreshold]
    ring
  have hrate : ε ^ 2 / (2100 * L ^ 2 * ((M : ℝ) + 1) ^ 2) ≤ (p₂' - p₁') ^ 2 / (8 * p₂') := by
    have hp₂_pos : 0 < p₂' := lt_of_le_of_lt hp₁0 hp₁₂
    have hnum : ((3 / 64 : ℝ) * ε ^ 2 * t ^ 2) ^ 2 ≤ (p₂' - p₁') ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgap_ge 2
    have hden : 8 * p₂' ≤ 8 * ((41 / 64 : ℝ) * ε ^ 2 * t ^ 2) := by linarith
    have h1 : ((3 / 64 : ℝ) * ε ^ 2 * t ^ 2) ^ 2 / (8 * ((41 / 64 : ℝ) * ε ^ 2 * t ^ 2)) ≤
        (p₂' - p₁') ^ 2 / (8 * p₂') :=
      div_le_div₀ (sq_nonneg _) hnum (by positivity) hden
    have h2 : ((3 / 64 : ℝ) * ε ^ 2 * t ^ 2) ^ 2 / (8 * ((41 / 64 : ℝ) * ε ^ 2 * t ^ 2)) =
        (9 / 20992 : ℝ) * ε ^ 2 * t ^ 2 := by
      have hεt : ε ^ 2 * t ^ 2 ≠ 0 := by positivity
      field_simp [hεt]; ring
    rw [h2, ht_sq] at h1
    refine le_trans ?_ h1
    rw [div_le_iff₀ (by positivity)]
    have hEq : (9 / 20992 : ℝ) * ε ^ 2 * ((9 / 8 : ℝ) / (L ^ 2 * ((M : ℝ) + 1) ^ 2)) *
        (2100 * L ^ 2 * ((M : ℝ) + 1) ^ 2) = (170100 / 167936 : ℝ) * ε ^ 2 := by
      field_simp [hL.ne', (show (M : ℝ) + 1 ≠ 0 by linarith)]; ring
    rw [hEq]
    have hge1 : (1 : ℝ) ≤ 170100 / 167936 := by norm_num
    nlinarith [sq_nonneg ε]
  have hN_ge : 2100 * L ^ 2 * ((M : ℝ) + 1) ^ 2 * Real.log (2 / δ) / ε ^ 2 ≤
      (intolSparseTestQueries M L ε δ : ℝ) := by
    simp only [intolSparseTestQueries, hεL, ↓reduceIte]
    exact Nat.le_ceil _
  have hexp_le :
      Real.exp (-(intolSparseTestQueries M L ε δ : ℝ) * ((p₂' - p₁') ^ 2 / (8 * p₂'))) ≤ δ / 2 := by
    have hmul_ge : Real.log (2 / δ) ≤
        (intolSparseTestQueries M L ε δ : ℝ) * ((p₂' - p₁') ^ 2 / (8 * p₂')) := by
      calc Real.log (2 / δ)
          = (2100 * L ^ 2 * ((M : ℝ) + 1) ^ 2 * Real.log (2 / δ) / ε ^ 2) *
              (ε ^ 2 / (2100 * L ^ 2 * ((M : ℝ) + 1) ^ 2)) := by
            field_simp [hL.ne', hε0.ne', (show (M : ℝ) + 1 ≠ 0 by linarith)]
        _ ≤ (intolSparseTestQueries M L ε δ : ℝ) *
              (ε ^ 2 / (2100 * L ^ 2 * ((M : ℝ) + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_right hN_ge (by positivity)
        _ ≤ (intolSparseTestQueries M L ε δ : ℝ) * ((p₂' - p₁') ^ 2 / (8 * p₂')) :=
            mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg _)
    calc Real.exp (-(intolSparseTestQueries M L ε δ : ℝ) * ((p₂' - p₁') ^ 2 / (8 * p₂')))
        ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (2 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / 2 := by field_simp [hδ0.ne']
  exact ⟨hp₁0, hp₁₂, hp₂1, hmid, hexp_le⟩

/-- Phase-2 Trotterized Bell-sampling non-identity probability separation (`main.tex:639-653`):
for any traceless Hermitian `Ĥ` with `‖Ĥ‖_F ≤ L √M` and `‖Ĥ‖₂ ≤ L M`, the Trotterized unitary
`U' = (exp(i Ĥ t / r) exp(-i H t / r))^r` has `Pr_{U'}[¬I] ≤ p₁'` whenever `‖H - Ĥ‖_F ≤ ε / 2`
and `Pr_{U'}[¬I] ≥ p₂'` whenever `‖H - Ĥ‖_F ≥ ε`. -/
private theorem intolSparseTest_trotter_probs {n : ℕ}
    {H Hhat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hH : H.IsHermitian) (hTr : H.trace = 0)
    (hHhat : Hhat.IsHermitian) (hTrHat : Hhat.trace = 0)
    {M : ℕ} (hM : 0 < M) {L ε : ℝ} (hL : 0 < L) (hε0 : 0 < ε)
    (hHspec : specNorm H ≤ L)
    (hHatFrob : normFrob Hhat ≤ L * Real.sqrt (M : ℝ))
    (hHatSpec : specNorm Hhat ≤ L * (M : ℝ)) :
    let t := intolSparseTestTimeStep M L
    let r := intolSparseTestTrotterSteps M L ε
    let U' := trotterStep H Hhat (t / r) ^ r
    let hU' : U' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
      (Matrix.unitaryGroup _ ℂ).pow_mem (trotterStep_mem_unitaryGroup hH hHhat (t / r)) r
    (normFrob (H - Hhat) ≤ ε / 2 →
        1 - (bellSamplingPMF U' hU' 0).toReal ≤ (25 / 64 : ℝ) * ε ^ 2 * t ^ 2) ∧
    (ε ≤ normFrob (H - Hhat) →
        ((41 - 4 * Real.sqrt 10) / 64 : ℝ) * ε ^ 2 * t ^ 2 ≤
          1 - (bellSamplingPMF U' hU' 0).toReal) := by
  intro t r U' hU'
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have ht_pos : 0 < t := by dsimp only [t, intolSparseTestTimeStep]; positivity
  have hr_pos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  -- Step 1: Trotter error `‖U' - timeEvol (H - Hhat) t‖_F ≤ ε t / 8`.
  have htrot : normFrob (U' - timeEvol (H - Hhat) t) ≤ ε * t / 8 := by
    have hlem := lem_trotter hH hHhat hr_pos t
    rw [fact_bell_norm, mul_div_cancel₀ _ (Nat.cast_pos.mpr hr_pos).ne'] at hlem
    have hr_ge : 8 * t * L ^ 2 * Real.sqrt (M : ℝ) / ε ≤ (r : ℝ) := by
      calc 8 * t * L ^ 2 * Real.sqrt (M : ℝ) / ε
          ≤ (Nat.ceil (8 * t * L ^ 2 * Real.sqrt (M : ℝ) / ε) : ℝ) := Nat.le_ceil _
        _ ≤ (r : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
    have hprod : normFrob Hhat * specNorm H ≤ L ^ 2 * Real.sqrt (M : ℝ) := by
      have h1 := mul_le_mul hHatFrob hHspec (specNorm_nonneg H) (by positivity)
      refine h1.trans_eq ?_; ring
    have hnum : t ^ 2 * normFrob Hhat * specNorm H ≤ t ^ 2 * (L ^ 2 * Real.sqrt (M : ℝ)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod (sq_nonneg t)
    refine hlem.trans ?_
    rw [div_le_iff₀ (Nat.cast_pos.mpr hr_pos)]
    have hmul := mul_le_mul_of_nonneg_left hr_ge (show 0 ≤ ε * t / 8 by positivity)
    have hEq : ε * t / 8 * (8 * t * L ^ 2 * Real.sqrt (M : ℝ) / ε) =
        t ^ 2 * (L ^ 2 * Real.sqrt (M : ℝ)) := by
      field_simp [hε0.ne']
    linarith
  -- Step 2: Theorem 1 bounds on ideal `timeEvol (H - Hhat) t` with `c = 5/16`, `L' = L (M + 1)`.
  have hDiffHerm : (H - Hhat).IsHermitian := hH.sub hHhat
  have hDiffTr : (H - Hhat).trace = 0 := by rw [trace_sub, hTr, hTrHat, sub_self]
  have hDiffSpec : specNorm (H - Hhat) ≤ L * ((M : ℝ) + 1) := by
    have h1 := specNorm_sub_le H Hhat
    linarith
  have hU_mem := timeEvol_mem_unitaryGroup hDiffHerm t
  have hpert := abs_sqrt_nonId_sub_le_normFrob hU_mem hU'
  have hnonId_nn : 0 ≤ 1 - (bellSamplingPMF U' hU' 0).toReal := by
    have hs := Cslib.Probability.PMF.sum_toReal (bellSamplingPMF U' hU')
    have hle := Finset.single_le_sum (f := fun x : PauliIdx n ↦ (bellSamplingPMF U' hU' x).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ (0 : PauliIdx n))
    linarith
  constructor
  · -- Sparse case: `‖H - Hhat‖_F ≤ ε / 2`.
    intro hle
    have hlow := (thm_identity_bounds_lower hDiffHerm hDiffTr t).2
    have hideal : 1 - (bellSamplingPMF (timeEvol (H - Hhat) t) hU_mem 0).toReal ≤
        (ε * t / 2) ^ 2 := by
      have hsq : normFrob (H - Hhat) ^ 2 ≤ (ε / 2) ^ 2 :=
        pow_le_pow_left₀ (normFrob_nonneg _) hle 2
      have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg t)
      have hEq : (ε / 2) ^ 2 * t ^ 2 = (ε * t / 2) ^ 2 := by ring
      linarith
    have hsqrt_id : Real.sqrt (1 - (bellSamplingPMF (timeEvol (H - Hhat) t) hU_mem 0).toReal) ≤
        ε * t / 2 := by
      calc Real.sqrt (1 - (bellSamplingPMF (timeEvol (H - Hhat) t) hU_mem 0).toReal)
          ≤ Real.sqrt ((ε * t / 2) ^ 2) := Real.sqrt_le_sqrt hideal
        _ = ε * t / 2 := Real.sqrt_sq (by positivity)
    have hab := (abs_le.mp (hpert.trans htrot)).2
    have hsqrt_u : Real.sqrt (1 - (bellSamplingPMF U' hU' 0).toReal) ≤ (5 / 8 : ℝ) * ε * t := by
      linarith
    calc 1 - (bellSamplingPMF U' hU' 0).toReal
        = (Real.sqrt (1 - (bellSamplingPMF U' hU' 0).toReal)) ^ 2 := (Real.sq_sqrt hnonId_nn).symm
      _ ≤ ((5 / 8 : ℝ) * ε * t) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_u 2
      _ = (25 / 64 : ℝ) * ε ^ 2 * t ^ 2 := by ring
  · -- Far case: `ε ≤ ‖H - Hhat‖_F`.
    intro hge
    have hc0 : (0 : ℝ) < 5 / 16 := by norm_num
    have hc1 : (5 / 16 : ℝ) < 1 / 2 := by norm_num
    have ht_abs : |t| ≤ tStar (5 / 16) hc0 hc1 / (2 * (L * ((M : ℝ) + 1))) := by
      rw [abs_of_pos ht_pos]
      have hsq : Real.sqrt (24 * (1 / 2 - (5 / 16 : ℝ))) ≤ tStar (5 / 16) hc0 hc1 :=
        sqrt_le_tStar hc0 hc1
      have h2t : 2 * Real.sqrt (9 / 8 : ℝ) = Real.sqrt (24 * (1 / 2 - (5 / 16 : ℝ))) := by
        have h4 : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc 2 * Real.sqrt (9 / 8 : ℝ)
            = Real.sqrt 4 * Real.sqrt (9 / 8 : ℝ) := by rw [← h4]
          _ = Real.sqrt (4 * (9 / 8 : ℝ)) := (Real.sqrt_mul (by norm_num) _).symm
          _ = Real.sqrt (24 * (1 / 2 - (5 / 16 : ℝ))) := by congr 1; norm_num
      dsimp only [t, intolSparseTestTimeStep]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hEq : Real.sqrt (9 / 8 : ℝ) * (2 * (L * ((M : ℝ) + 1))) =
          (2 * Real.sqrt (9 / 8 : ℝ)) * (L * ((M : ℝ) + 1)) := by ring
      rw [hEq, h2t]
      exact mul_le_mul_of_nonneg_right hsq (by positivity)
    have hup := (thm_identity_bounds hDiffHerm hDiffTr (by positivity) hDiffSpec
      (tStar_mem_Ioo hc0 hc1).1 (tStar_mem_Ioo hc0 hc1).2 (cos_tStar hc0 hc1) ht_abs).1.2.2
    have hideal : (5 / 8 : ℝ) * ε ^ 2 * t ^ 2 ≤
        1 - (bellSamplingPMF (timeEvol (H - Hhat) t) hU_mem 0).toReal := by
      have hsq : ε ^ 2 ≤ normFrob (H - Hhat) ^ 2 := pow_le_pow_left₀ hε0.le hge 2
      have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg t)
      linarith
    have hsqrt_id : Real.sqrt (5 / 8 : ℝ) * (ε * t) ≤
        Real.sqrt (1 - (bellSamplingPMF (timeEvol (H - Hhat) t) hU_mem 0).toReal) := by
      calc Real.sqrt (5 / 8 : ℝ) * (ε * t)
          = Real.sqrt (5 / 8 : ℝ) * Real.sqrt ((ε * t) ^ 2) := by rw [Real.sqrt_sq (by positivity)]
        _ = Real.sqrt ((5 / 8 : ℝ) * (ε * t) ^ 2) := (Real.sqrt_mul (by norm_num) _).symm
        _ = Real.sqrt ((5 / 8 : ℝ) * ε ^ 2 * t ^ 2) := by congr 1; ring
        _ ≤ Real.sqrt (1 - (bellSamplingPMF (timeEvol (H - Hhat) t) hU_mem 0).toReal) :=
            Real.sqrt_le_sqrt hideal
    have hab := (abs_le.mp (hpert.trans htrot)).1
    have hsqrt_u : (Real.sqrt (5 / 8 : ℝ) - 1 / 8) * (ε * t) ≤
        Real.sqrt (1 - (bellSamplingPMF U' hU' 0).toReal) := by linarith
    have hdiff_nn : 0 ≤ (Real.sqrt (5 / 8 : ℝ) - 1 / 8) * (ε * t) := by
      have hgt : (1 / 8 : ℝ) ≤ Real.sqrt (5 / 8 : ℝ) := by
        rw [show (1 / 8 : ℝ) = Real.sqrt (1 / 64 : ℝ) by
          rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact mul_nonneg (by linarith) (by positivity)
    have hsqrt58 : Real.sqrt (5 / 8 : ℝ) = Real.sqrt 10 / 4 := by
      have h1 : (5 / 8 : ℝ) = 10 / 16 := by norm_num
      rw [h1, Real.sqrt_div (by norm_num),
        show Real.sqrt (16 : ℝ) = 4 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hsq_coeff : (Real.sqrt (5 / 8 : ℝ) - 1 / 8) ^ 2 = (41 - 4 * Real.sqrt 10) / 64 := by
      rw [hsqrt58]
      have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
      nlinarith
    calc ((41 - 4 * Real.sqrt 10) / 64 : ℝ) * ε ^ 2 * t ^ 2
        = ((Real.sqrt (5 / 8 : ℝ) - 1 / 8) * (ε * t)) ^ 2 := by rw [mul_pow, hsq_coeff]; ring
      _ ≤ (Real.sqrt (1 - (bellSamplingPMF U' hU' 0).toReal)) ^ 2 :=
          pow_le_pow_left₀ hdiff_nn hsqrt_u 2
      _ = 1 - (bellSamplingPMF U' hU' 0).toReal := Real.sq_sqrt hnonId_nn

/-- Explicit `O~(M^{3/2} / ε + L M / ε²)` total `H`-evolution time bound for Algorithm 6. -/
theorem intolSparseTestTotalTime_le {M : ℕ} (hM : 0 < M)
    {L ε δ : ℝ} (hL : 0 < L) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    intolSparseTestTotalTime M L ε δ ≤
      48000000 * ((M : ℝ) ^ ((3 : ℝ) / 2) / ε) *
          Real.log (64 * max L ε * (M : ℝ) ^ ((3 : ℝ) / 2) / (ε * δ)) ^ 3 +
        6303 * (L * (M : ℝ) * Real.log (2 / δ) / ε ^ 2) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM32_eq : (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) ^ ((3 : ℝ) / 2) :=
    mul_sqrt_eq_rpow_three_halves hMpos.le
  have hM32_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [← hM32_eq]
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM1
    nlinarith
  have hlog2d_ge1 : (1 : ℝ) ≤ Real.log (2 / δ) := by
    have h4 : (4 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have h1 := Real.log_le_log (by norm_num) h4
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  by_cases hεL : ε ≤ L
  · simp only [intolSparseTestTotalTime, hεL, ↓reduceIte]
    have hmax : max L ε = L := max_eq_left hεL
    rw [hmax]
    -- Phase 1 time bound.
    set ε₁ := ε / (4 * L * Real.sqrt (M : ℝ)) with hε₁_def
    have hε₁0 : 0 < ε₁ := by rw [hε₁_def]; positivity
    have hε₁1 : ε₁ ≤ 1 := by
      rw [hε₁_def, div_le_one (by positivity)]
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM1
      nlinarith
    have hT1_raw := sparseLearnTotalTime_le hM hε₁0 hε₁1 (by positivity : 0 < δ / 2) (by linarith)
    have hT1 : L⁻¹ * sparseLearnTotalTime M ε₁ (δ / 2) ≤
        48000000 * ((M : ℝ) ^ ((3 : ℝ) / 2) / ε) *
          Real.log (64 * L * (M : ℝ) ^ ((3 : ℝ) / 2) / (ε * δ)) ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hT1_raw (inv_nonneg.mpr hL.le)
      refine h1.trans_eq ?_
      have harg : 8 * (M : ℝ) / (ε₁ * (δ / 2)) =
          64 * L * (M : ℝ) ^ ((3 : ℝ) / 2) / (ε * δ) := by
        rw [hε₁_def, ← hM32_eq]
        have hsq : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
        field_simp [hL.ne', hε0.ne', hδ0.ne', hsq]; ring
      rw [harg, hε₁_def, ← hM32_eq]
      have hsq : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
      field_simp [hL.ne', hε0.ne', hsq]; ring
    -- Phase 2 time bound.
    have hT2 : (intolSparseTestQueries M L ε δ : ℝ) * intolSparseTestTimeStep M L ≤
        6303 * (L * (M : ℝ) * Real.log (2 / δ) / ε ^ 2) := by
      set X := 2100 * L ^ 2 * ((M : ℝ) + 1) ^ 2 * Real.log (2 / δ) / ε ^ 2
      have hN_le : (intolSparseTestQueries M L ε δ : ℝ) ≤
          2101 * (L ^ 2 * ((M : ℝ) + 1) ^ 2 * Real.log (2 / δ) / ε ^ 2) := by
        simp only [intolSparseTestQueries, hεL, ↓reduceIte]
        have hceil := Nat.ceil_lt_add_one (show 0 ≤ X by positivity)
        have hbase_ge1 : (1 : ℝ) ≤ L ^ 2 * ((M : ℝ) + 1) ^ 2 * Real.log (2 / δ) / ε ^ 2 := by
          rw [one_le_div (pow_pos hε0 2)]
          have hε2 : ε ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hε0.le hεL 2
          have hM4 : (4 : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith
          have h1 : L ^ 2 * 1 ≤ L ^ 2 * ((M : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg L)
          have h2 := mul_le_mul h1 hlog2d_ge1 zero_le_one (by positivity)
          linarith
        have hXeq : X = 2100 * (L ^ 2 * ((M : ℝ) + 1) ^ 2 * Real.log (2 / δ) / ε ^ 2) := by
          dsimp only [X]; ring
        linarith
      have ht_le : intolSparseTestTimeStep M L ≤ (3 / 2 : ℝ) / (L * ((M : ℝ) + 1)) := by
        rw [intolSparseTestTimeStep]
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [show (3 / 2 : ℝ) = Real.sqrt (9 / 4 : ℝ) by
          rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hMplus_le : (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by linarith
      calc (intolSparseTestQueries M L ε δ : ℝ) * intolSparseTestTimeStep M L
          ≤ (2101 * (L ^ 2 * ((M : ℝ) + 1) ^ 2 * Real.log (2 / δ) / ε ^ 2)) *
              ((3 / 2 : ℝ) / (L * ((M : ℝ) + 1))) :=
            mul_le_mul hN_le ht_le (by rw [intolSparseTestTimeStep]; positivity) (by positivity)
        _ = (6303 / 2 : ℝ) * (L * ((M : ℝ) + 1) * Real.log (2 / δ) / ε ^ 2) := by
            field_simp [hL.ne', hε0.ne', (show (M : ℝ) + 1 ≠ 0 by linarith)]; ring
        _ ≤ (6303 / 2 : ℝ) * (L * (2 * (M : ℝ)) * Real.log (2 / δ) / ε ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply div_le_div_of_nonneg_right _ (sq_nonneg ε)
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            exact mul_le_mul_of_nonneg_left hMplus_le hL.le
        _ = 6303 * (L * (M : ℝ) * Real.log (2 / δ) / ε ^ 2) := by ring
    linarith
  · simp only [intolSparseTestTotalTime, hεL, ↓reduceIte]
    have harg_ge1 : (1 : ℝ) ≤ 64 * max L ε * (M : ℝ) ^ ((3 : ℝ) / 2) / (ε * δ) := by
      rw [one_le_div (mul_pos hε0 hδ0)]
      have hmax : ε ≤ max L ε := le_max_right L ε
      have h1 : ε * (1 : ℝ) ≤ max L ε * (M : ℝ) ^ ((3 : ℝ) / 2) :=
        mul_le_mul hmax hM32_ge1 zero_le_one (by positivity)
      have h2 : ε * δ ≤ ε * 1 := mul_le_mul_of_nonneg_left (by linarith) hε0.le
      nlinarith
    have hlog_nn : 0 ≤ Real.log (64 * max L ε * (M : ℝ) ^ ((3 : ℝ) / 2) / (ε * δ)) :=
      Real.log_nonneg harg_ge1
    positivity

/-! ### Theorem 5 (`thm:intol_sparse`, `main.tex:625-661`) -/

/-- **Theorem 5 (Intolerant Sparsity Testing)** (`thm:intol_sparse`, `main.tex:625-661`):
for any traceless Hermitian `n`-qubit Hamiltonian `H` with `‖H‖₂ ≤ L` (`L > 0`), sparsity
parameter `M ≥ 1`, threshold `ε > 0`, and error probability `0 < δ ≤ 1/2`, Algorithm 6
(`intolSparseTestPMF`) outputs `true` (`M`-SPARSE) with probability `≥ 1 - δ` if `H` is
`M`-sparse, outputs `false` (`NOT M-SPARSE`) with probability `≥ 1 - δ` if `H` is `ε`-far from
`M`-sparse, and uses deterministic total `H`-evolution time
`O~(M^{3/2} / ε + L M / ε²)`. -/
theorem thm_intol_sparse {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (hTr : H.trace = 0)
    {M : ℕ} (hM : 0 < M) {L ε δ : ℝ} (hL : 0 < L) (hspec : specNorm H ≤ L)
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (IsMSparse M H → 1 - δ ≤ (intolSparseTestPMF H hH M L ε δ true).toReal) ∧
    (IsEpsFarFromMSparse M ε H → 1 - δ ≤ (intolSparseTestPMF H hH M L ε δ false).toReal) ∧
    intolSparseTestTotalTime M L ε δ ≤
      48000000 * ((M : ℝ) ^ ((3 : ℝ) / 2) / ε) *
          Real.log (64 * max L ε * (M : ℝ) ^ ((3 : ℝ) / 2) / (ε * δ)) ^ 3 +
        6303 * (L * (M : ℝ) * Real.log (2 / δ) / ε ^ 2) := by
  refine ⟨?_, ?_, intolSparseTestTotalTime_le hM hL hε0 hδ0 hδ1⟩
  · -- Branch 1: `H` is `M`-sparse.
    intro hSp
    by_cases hεL : ε ≤ L
    · have hsum1 := pmf_bool_add_toReal (intolSparseTestPMF H hH M L ε δ)
      suffices herr : (intolSparseTestPMF H hH M L ε δ false).toReal ≤ δ by linarith
      set H_scaled := ((L⁻¹ : ℝ) : ℂ) • H
      have hHs : H_scaled.IsHermitian := isHermitian_ofReal_smul L⁻¹ hH
      have hHs_tr : H_scaled.trace = 0 := by
        dsimp only [H_scaled]; rw [trace_smul, hTr, smul_zero]
      have hHs_sp : IsMSparse M H_scaled := by
        rw [isMSparse_iff]
        have hsub : pauliSupport H_scaled ⊆ pauliSupport H := by
          intro x hx
          rw [mem_pauliSupport_iff] at hx ⊢
          dsimp only [H_scaled] at hx
          rw [pauliCoeff_smul] at hx
          exact right_ne_zero_of_mul hx
        exact (Finset.card_le_card hsub).trans (isMSparse_iff.mp hSp)
      have hHs_coeff : ∀ x : PauliIdx n, ‖pauliCoeff H_scaled x‖ ≤ 1 := by
        intro x
        calc ‖pauliCoeff H_scaled x‖ ≤ normFrob H_scaled := norm_pauliCoeff_le_normFrob _ x
          _ ≤ specNorm H_scaled := normFrob_le_specNorm _
          _ = L⁻¹ * specNorm H := by
              dsimp only [H_scaled]
              rw [specNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
          _ ≤ L⁻¹ * L := mul_le_mul_of_nonneg_left hspec (inv_nonneg.mpr hL.le)
          _ = 1 := inv_mul_cancel₀ hL.ne'
      set ε₁ := ε / (4 * L * Real.sqrt (M : ℝ)) with hε₁_def
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hε₁0 : 0 < ε₁ := by rw [hε₁_def]; positivity
      have hε₁1 : ε₁ ≤ 1 := by
        rw [hε₁_def, div_le_one (by positivity)]
        have hsq1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM1
        nlinarith
      have hlearn := (thm_intol_learn hHs hHs_tr hM hHs_sp hHs_coeff hε₁0 hε₁1
        (by positivity : 0 < δ / 2) (by linarith)).1
      let goodH1 : Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
        {Hhat₁ | Hhat₁.IsHermitian ∧ Hhat₁.trace = 0 ∧ IsMSparse M Hhat₁ ∧
          ∀ x : PauliIdx n, ‖pauliCoeff H_scaled x - pauliCoeff Hhat₁ x‖ ≤ ε₁}
      have hlearn_fail :
          ((sparseLearnPMF H_scaled hHs M ε₁ (δ / 2)).toOuterMeasure goodH1ᶜ).toReal ≤ δ / 2 := by
        have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
          (sparseLearnPMF H_scaled hHs M ε₁ (δ / 2)) goodH1
        linarith
      obtain ⟨hp₁0, hp₁₂, hp₂1, hmid, hexp_le⟩ :=
        intolSparseTest_phase2_params hM hL hε0 hεL hδ0
      have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        (sparseLearnPMF H_scaled hHs M ε₁ (δ / 2))
        (fun Hhat₁ ↦
          let Hhat := ((L : ℝ) : ℂ) • Hhat₁
          if hHhat : Hhat.IsHermitian then
            let t := intolSparseTestTimeStep M L
            let r := intolSparseTestTrotterSteps M L ε
            let U' := trotterStep H Hhat (t / r) ^ r
            let hU' : U' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
              (Matrix.unitaryGroup _ ℂ).pow_mem (trotterStep_mem_unitaryGroup hH hHhat (t / r)) r
            bellThresholdTestPMF U' hU' (intolSparseTestQueries M L ε δ)
              (intolSparseTestThreshold M L ε)
          else PMF.pure true)
        goodH1 ({false} : Set Bool) (by positivity : (0 : ℝ) ≤ δ / 2)
        fun Hhat₁ hsupp hgood ↦ by
          obtain ⟨hH1_herm, hH1_tr, hH1_sp, _, hH1_frob, hH1_spec⟩ :=
            sparseLearnPMF_support_props H_scaled hHs M ε₁ (δ / 2) hsupp
          set Hhat := ((L : ℝ) : ℂ) • Hhat₁
          have hHhat : Hhat.IsHermitian := isHermitian_ofReal_smul L hH1_herm
          have hTrHat : Hhat.trace = 0 := by dsimp only [Hhat]; rw [trace_smul, hH1_tr, smul_zero]
          have hHatFrob : normFrob Hhat ≤ L * Real.sqrt (M : ℝ) := by
            dsimp only [Hhat]
            rw [normFrob_smul, Complex.norm_real, Real.norm_of_nonneg hL.le]
            exact mul_le_mul_of_nonneg_left hH1_frob hL.le
          have hHatSpec : specNorm Hhat ≤ L * (M : ℝ) := by
            dsimp only [Hhat]
            rw [specNorm_smul, Complex.norm_real, Real.norm_of_nonneg hL.le]
            exact mul_le_mul_of_nonneg_left hH1_spec hL.le
          have hDiffFrob : normFrob (H - Hhat) ≤ ε / 2 := by
            have hDiff_sp : IsMSparse (2 * M) (H - Hhat) := by
              rw [isMSparse_iff]
              have hsub : pauliSupport (H - Hhat) ⊆ pauliSupport H ∪ pauliSupport Hhat := by
                intro x hx
                rw [mem_pauliSupport_iff, pauliCoeff_sub] at hx
                rw [Finset.mem_union, mem_pauliSupport_iff, mem_pauliSupport_iff]
                by_contra hnot
                push Not at hnot
                exact hx (by simp [hnot.1, hnot.2])
              have hHat_sp : IsMSparse M Hhat := by
                rw [isMSparse_iff]
                have hs : pauliSupport Hhat ⊆ pauliSupport Hhat₁ := by
                  intro x hx
                  rw [mem_pauliSupport_iff] at hx ⊢
                  dsimp only [Hhat] at hx; rw [pauliCoeff_smul] at hx
                  exact right_ne_zero_of_mul hx
                exact (Finset.card_le_card hs).trans (isMSparse_iff.mp hH1_sp)
              have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              have h1 := isMSparse_iff.mp hSp
              have h2 := isMSparse_iff.mp hHat_sp
              omega
            have hDiff_coeff : ∀ x : PauliIdx n, ‖pauliCoeff (H - Hhat) x‖ ≤ L * ε₁ := by
              intro x
              have hEq : pauliCoeff (H - Hhat) x =
                  (L : ℂ) * (pauliCoeff H_scaled x - pauliCoeff Hhat₁ x) := by
                dsimp only [Hhat, H_scaled]
                rw [pauliCoeff_sub, pauliCoeff_smul, pauliCoeff_smul, mul_sub, ← mul_assoc,
                  ← Complex.ofReal_mul, mul_inv_cancel₀ hL.ne', Complex.ofReal_one, one_mul]
              rw [hEq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]
              exact mul_le_mul_of_nonneg_left (hgood.2.2.2 x) hL.le
            have hb := (sparse_norm_bounds hDiff_sp (by positivity) hDiff_coeff).1
            refine hb.trans ?_
            have hsqrt2M : Real.sqrt ((2 * M : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt (M : ℝ) := by
              push_cast; exact Real.sqrt_mul (by norm_num) (M : ℝ)
            rw [hsqrt2M, hε₁_def]
            have hsimp : Real.sqrt 2 * Real.sqrt (M : ℝ) * (L * (ε / (4 * L * Real.sqrt (M : ℝ)))) =
                (Real.sqrt 2 / 4) * ε := by
              have hsq : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
              field_simp [hL.ne', hsq]
            rw [hsimp]
            have hsq2 : Real.sqrt 2 ≤ 2 := by
              rw [show (2 : ℝ) = Real.sqrt 4 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
              exact Real.sqrt_le_sqrt (by norm_num)
            nlinarith
          have hprob := (intolSparseTest_trotter_probs hH hTr hHhat hTrHat hM hL hε0
            hspec hHatFrob hHatSpec).1 hDiffFrob
          simp only [hHhat, ↓reduceDIte, PMF.toOuterMeasure_apply_singleton]
          rw [← hmid]
          exact (bellThresholdTestPMF_false_le _ _ _ hp₁0 hp₁₂ hp₂1 hprob).trans hexp_le
      have hsing : (intolSparseTestPMF H hH M L ε δ false).toReal =
          ((intolSparseTestPMF H hH M L ε δ).toOuterMeasure ({false} : Set Bool)).toReal := by
        rw [PMF.toOuterMeasure_apply_singleton]
      rw [hsing]
      simp only [intolSparseTestPMF, hεL, ↓reduceIte]
      linarith
    · simp only [intolSparseTestPMF, hεL, ↓reduceIte, PMF.pure_apply_self, ENNReal.toReal_one]
      linarith
  · -- Branch 2: `H` is `ε`-far from `M`-sparse.
    intro hFar
    have hεL : ε ≤ L := by
      have h0_sp : IsMSparse M (0 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
        rw [isMSparse_iff]
        have h0 : pauliSupport (0 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = ∅ := by
          ext x; simp [mem_pauliSupport_iff]
        rw [h0, Finset.card_empty]
        exact Nat.zero_le M
      have h1 := hFar 0 h0_sp
      rw [sub_zero] at h1
      exact h1.trans ((normFrob_le_specNorm H).trans hspec)
    have hsum1 := pmf_bool_add_toReal (intolSparseTestPMF H hH M L ε δ)
    suffices herr : (intolSparseTestPMF H hH M L ε δ true).toReal ≤ δ by linarith
    set H_scaled := ((L⁻¹ : ℝ) : ℂ) • H
    have hHs : H_scaled.IsHermitian := isHermitian_ofReal_smul L⁻¹ hH
    set ε₁ := ε / (4 * L * Real.sqrt (M : ℝ))
    obtain ⟨hp₁0, hp₁₂, hp₂1, hmid, hexp_le⟩ :=
      intolSparseTest_phase2_params hM hL hε0 hεL hδ0
    have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (sparseLearnPMF H_scaled hHs M ε₁ (δ / 2))
      (fun Hhat₁ ↦
        let Hhat := ((L : ℝ) : ℂ) • Hhat₁
        if hHhat : Hhat.IsHermitian then
          let t := intolSparseTestTimeStep M L
          let r := intolSparseTestTrotterSteps M L ε
          let U' := trotterStep H Hhat (t / r) ^ r
          let hU' : U' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
            (Matrix.unitaryGroup _ ℂ).pow_mem (trotterStep_mem_unitaryGroup hH hHhat (t / r)) r
          bellThresholdTestPMF U' hU' (intolSparseTestQueries M L ε δ)
            (intolSparseTestThreshold M L ε)
        else PMF.pure true)
      Set.univ ({true} : Set Bool) (by positivity : (0 : ℝ) ≤ δ / 2)
      fun Hhat₁ hsupp _ ↦ by
        obtain ⟨hH1_herm, hH1_tr, hH1_sp, _, hH1_frob, hH1_spec⟩ :=
          sparseLearnPMF_support_props H_scaled hHs M ε₁ (δ / 2) hsupp
        set Hhat := ((L : ℝ) : ℂ) • Hhat₁
        have hHhat : Hhat.IsHermitian := isHermitian_ofReal_smul L hH1_herm
        have hTrHat : Hhat.trace = 0 := by dsimp only [Hhat]; rw [trace_smul, hH1_tr, smul_zero]
        have hHat_sp : IsMSparse M Hhat := by
          rw [isMSparse_iff]
          have hs : pauliSupport Hhat ⊆ pauliSupport Hhat₁ := by
            intro x hx
            rw [mem_pauliSupport_iff] at hx ⊢
            dsimp only [Hhat] at hx; rw [pauliCoeff_smul] at hx
            exact right_ne_zero_of_mul hx
          exact (Finset.card_le_card hs).trans (isMSparse_iff.mp hH1_sp)
        have hHatFrob : normFrob Hhat ≤ L * Real.sqrt (M : ℝ) := by
          dsimp only [Hhat]
          rw [normFrob_smul, Complex.norm_real, Real.norm_of_nonneg hL.le]
          exact mul_le_mul_of_nonneg_left hH1_frob hL.le
        have hHatSpec : specNorm Hhat ≤ L * (M : ℝ) := by
          dsimp only [Hhat]
          rw [specNorm_smul, Complex.norm_real, Real.norm_of_nonneg hL.le]
          exact mul_le_mul_of_nonneg_left hH1_spec hL.le
        have hDiffFar : ε ≤ normFrob (H - Hhat) := hFar Hhat hHat_sp
        have hprob := (intolSparseTest_trotter_probs hH hTr hHhat hTrHat hM hL hε0
          hspec hHatFrob hHatSpec).2 hDiffFar
        simp only [hHhat, ↓reduceDIte, PMF.toOuterMeasure_apply_singleton]
        rw [← hmid]
        exact (bellThresholdTestPMF_true_le _ _ _ hp₁0 hp₁₂ hp₂1 hprob).trans hexp_le
    simp only [Set.compl_univ, MeasureTheory.measure_empty, ENNReal.toReal_zero, zero_add] at hbind
    have hsing : (intolSparseTestPMF H hH M L ε δ true).toReal =
        ((intolSparseTestPMF H hH M L ε δ).toOuterMeasure ({true} : Set Bool)).toReal := by
      rw [PMF.toOuterMeasure_apply_singleton]
    rw [hsing]
    simp only [intolSparseTestPMF, hεL, ↓reduceIte]
    exact hbind.trans (by linarith)

/-- Corollary of Theorem 5 matching `main.tex:627`'s stated scaling
`O~(L M^{3/2} / ε + L M / ε²)` whenever `1 ≤ L`. -/
theorem thm_intol_sparse_of_one_le {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (hTr : H.trace = 0)
    {M : ℕ} (hM : 0 < M) {L ε δ : ℝ} (hL1 : 1 ≤ L) (hspec : specNorm H ≤ L)
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (IsMSparse M H → 1 - δ ≤ (intolSparseTestPMF H hH M L ε δ true).toReal) ∧
    (IsEpsFarFromMSparse M ε H → 1 - δ ≤ (intolSparseTestPMF H hH M L ε δ false).toReal) ∧
    intolSparseTestTotalTime M L ε δ ≤
      48000000 * (L * (M : ℝ) ^ ((3 : ℝ) / 2) / ε) *
          Real.log (64 * max L ε * (M : ℝ) ^ ((3 : ℝ) / 2) / (ε * δ)) ^ 3 +
        6303 * (L * (M : ℝ) * Real.log (2 / δ) / ε ^ 2) := by
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  obtain ⟨h1, h2, hT⟩ := thm_intol_sparse hH hTr hM hL hspec hε0 hδ0 hδ1
  refine ⟨h1, h2, hT.trans ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM32_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [← mul_sqrt_eq_rpow_three_halves hMpos.le]
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM1
    nlinarith
  have harg_ge1 : (1 : ℝ) ≤ 64 * max L ε * (M : ℝ) ^ ((3 : ℝ) / 2) / (ε * δ) := by
    rw [one_le_div (mul_pos hε0 hδ0)]
    have hmax : ε ≤ max L ε := le_max_right L ε
    have h1a : ε * (1 : ℝ) ≤ max L ε * (M : ℝ) ^ ((3 : ℝ) / 2) :=
      mul_le_mul hmax hM32_ge1 zero_le_one (by positivity)
    have h2a : ε * δ ≤ ε * 1 := mul_le_mul_of_nonneg_left (by linarith) hε0.le
    nlinarith
  have hlog_nn : 0 ≤ Real.log (64 * max L ε * (M : ℝ) ^ ((3 : ℝ) / 2) / (ε * δ)) :=
    Real.log_nonneg harg_ge1
  have hLmul : (M : ℝ) ^ ((3 : ℝ) / 2) / ε ≤ L * (M : ℝ) ^ ((3 : ℝ) / 2) / ε := by
    apply div_le_div_of_nonneg_right _ hε0.le
    nlinarith [hM32_ge1]
  have hmul : 48000000 * ((M : ℝ) ^ ((3 : ℝ) / 2) / ε) *
      Real.log (64 * max L ε * (M : ℝ) ^ ((3 : ℝ) / 2) / (ε * δ)) ^ 3 ≤
      48000000 * (L * (M : ℝ) ^ ((3 : ℝ) / 2) / ε) *
      Real.log (64 * max L ε * (M : ℝ) ^ ((3 : ℝ) / 2) / (ε * δ)) ^ 3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLmul (by norm_num)) (by positivity)
  linarith

/-! ### Multi-qubit (`n = 2`) joint non-vacuity witnesses for all headline theorems -/

/-- Two-qubit Pauli index `X ⊗ I`. -/
def witnessPauliXI : PauliIdx 2 := (![true, false], ![false, false])

/-- Two-qubit Pauli index `I ⊗ Z`. -/
def witnessPauliIZ : PauliIdx 2 := (![false, false], ![false, true])

/-- Two-qubit Pauli index `Z ⊗ Z`. -/
def witnessPauliZZ : PauliIdx 2 := (![false, false], ![true, true])

/-- Mutual distinctness and non-identity of `witnessPauliXI`, `witnessPauliIZ`, `witnessPauliZZ`. -/
theorem witness_pauli_distinct :
    witnessPauliXI ≠ 0 ∧ witnessPauliIZ ≠ 0 ∧ witnessPauliZZ ≠ 0 ∧
      witnessPauliXI ≠ witnessPauliIZ ∧ witnessPauliXI ≠ witnessPauliZZ ∧
      witnessPauliIZ ≠ witnessPauliZZ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · have := congrFun (congrArg Prod.fst h) 0; simp [witnessPauliXI] at this
  · have := congrFun (congrArg Prod.snd h) 1; simp [witnessPauliIZ] at this
  · have := congrFun (congrArg Prod.snd h) 0; simp [witnessPauliZZ] at this
  · have := congrFun (congrArg Prod.fst h) 0; simp [witnessPauliXI, witnessPauliIZ] at this
  · have := congrFun (congrArg Prod.fst h) 0; simp [witnessPauliXI, witnessPauliZZ] at this
  · have := congrFun (congrArg Prod.snd h) 0; simp [witnessPauliIZ, witnessPauliZZ] at this

/-- Non-degenerate 2-qubit 2-sparse non-commuting traceless Hermitian Hamiltonian
`H₂ = (1/2) (X ⊗ I) + (1/2) (Z ⊗ Z)`. -/
noncomputable def witnessHam2Sparse : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  ofRealPauli fun x ↦ if x = witnessPauliXI then (1 / 2 : ℝ) else
    if x = witnessPauliZZ then (1 / 2 : ℝ) else 0

/-- Non-degenerate 2-qubit 3-term non-2-sparse traceless Hermitian Hamiltonian
`H₃ = (1/3) (X ⊗ I) + (1/3) (I ⊗ Z) + (1/3) (Z ⊗ Z)`. -/
noncomputable def witnessHam3Term : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  ofRealPauli fun x ↦ if x = witnessPauliXI then (1 / 3 : ℝ) else
    if x = witnessPauliIZ then (1 / 3 : ℝ) else
      if x = witnessPauliZZ then (1 / 3 : ℝ) else 0

theorem pauliCoeff_witnessHam3Term (x : PauliIdx 2) :
    pauliCoeff witnessHam3Term x =
      ((if x = witnessPauliXI then (1 / 3 : ℝ) else
        if x = witnessPauliIZ then (1 / 3 : ℝ) else
          if x = witnessPauliZZ then (1 / 3 : ℝ) else 0 : ℝ) : ℂ) := by
  rw [witnessHam3Term, pauliCoeff_ofRealPauli]

theorem witnessHam2Sparse_props :
    witnessHam2Sparse.IsHermitian ∧ witnessHam2Sparse.trace = 0 ∧
      IsMSparse 2 witnessHam2Sparse ∧
      (∀ x : PauliIdx 2, ‖pauliCoeff witnessHam2Sparse x‖ ≤ 1) ∧
      specNorm witnessHam2Sparse ≤ 1 ∧
      1 / 2 ≤ normFrob witnessHam2Sparse ∧ normFrob witnessHam2Sparse ≤ 1 := by
  obtain ⟨hXI0, _, hZZ0, _, hXIZZ, _⟩ := witness_pauli_distinct
  have hHerm : witnessHam2Sparse.IsHermitian := ofRealPauli_isHermitian _
  have hTr : witnessHam2Sparse.trace = 0 := by
    rw [witnessHam2Sparse, trace_ofRealPauli]
    simp [Ne.symm hXI0, Ne.symm hZZ0]
  have hsupp_sub : pauliSupport witnessHam2Sparse ⊆ {witnessPauliXI, witnessPauliZZ} := by
    intro x hx
    rw [mem_pauliSupport_iff, witnessHam2Sparse, pauliCoeff_ofRealPauli] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    simp [hnot.1, hnot.2] at hx
  have hSp : IsMSparse 2 witnessHam2Sparse := by
    rw [isMSparse_iff]
    exact (Finset.card_le_card hsupp_sub).trans (by
      rw [Finset.card_pair hXIZZ])
  have hcoeff_half : ∀ x : PauliIdx 2, ‖pauliCoeff witnessHam2Sparse x‖ ≤ 1 / 2 := by
    intro x
    rw [witnessHam2Sparse, pauliCoeff_ofRealPauli, Complex.norm_real]
    split_ifs <;> norm_num
  have hcoeff1 : ∀ x : PauliIdx 2, ‖pauliCoeff witnessHam2Sparse x‖ ≤ 1 :=
    fun x ↦ (hcoeff_half x).trans (by norm_num)
  have hspec : specNorm witnessHam2Sparse ≤ 1 := by
    have hb := (sparse_norm_bounds hSp (by norm_num : (0 : ℝ) ≤ 1 / 2) hcoeff_half).2.2.2
    norm_num at hb
    exact hb
  have hfrob_le : normFrob witnessHam2Sparse ≤ 1 :=
    (normFrob_le_specNorm witnessHam2Sparse).trans hspec
  have hfrob_ge : 1 / 2 ≤ normFrob witnessHam2Sparse := by
    have h1 := norm_pauliCoeff_le_normFrob witnessHam2Sparse witnessPauliXI
    have hval : ‖pauliCoeff witnessHam2Sparse witnessPauliXI‖ = 1 / 2 := by
      rw [witnessHam2Sparse, pauliCoeff_ofRealPauli, Complex.norm_real]
      simp
    linarith
  exact ⟨hHerm, hTr, hSp, hcoeff1, hspec, hfrob_ge, hfrob_le⟩

theorem witnessHam3Term_props :
    witnessHam3Term.IsHermitian ∧ witnessHam3Term.trace = 0 ∧
      specNorm witnessHam3Term ≤ 1 ∧ IsEpsFarFromMSparse 2 (1 / 3) witnessHam3Term := by
  obtain ⟨hXI0, hIZ0, hZZ0, hXIIZ, hXIZZ, hIZZZ⟩ := witness_pauli_distinct
  have hHerm : witnessHam3Term.IsHermitian := ofRealPauli_isHermitian _
  have hTr : witnessHam3Term.trace = 0 := by
    rw [witnessHam3Term, trace_ofRealPauli]
    simp [Ne.symm hXI0, Ne.symm hIZ0, Ne.symm hZZ0]
  have hsupp_sub :
      pauliSupport witnessHam3Term ⊆ {witnessPauliXI, witnessPauliIZ, witnessPauliZZ} := by
    intro x hx
    rw [mem_pauliSupport_iff, witnessHam3Term, pauliCoeff_ofRealPauli] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    simp [hnot.1, hnot.2.1, hnot.2.2] at hx
  have hSp3 : IsMSparse 3 witnessHam3Term := by
    rw [isMSparse_iff]
    refine (Finset.card_le_card hsupp_sub).trans ?_
    have hcard :
        ({witnessPauliXI, witnessPauliIZ, witnessPauliZZ} : Finset (PauliIdx 2)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hIZZZ]
      simp [hXIIZ, hXIZZ]
    omega
  have hcoeff_third : ∀ x : PauliIdx 2, ‖pauliCoeff witnessHam3Term x‖ ≤ 1 / 3 := by
    intro x
    rw [witnessHam3Term, pauliCoeff_ofRealPauli, Complex.norm_real]
    split_ifs <;> norm_num
  have hspec : specNorm witnessHam3Term ≤ 1 := by
    have hb := (sparse_norm_bounds hSp3 (by norm_num : (0 : ℝ) ≤ 1 / 3) hcoeff_third).2.2.2
    norm_num at hb
    exact hb
  have hFar : IsEpsFarFromMSparse 2 (1 / 3) witnessHam3Term := by
    intro H' hSp'
    let S : Finset (PauliIdx 2) := {witnessPauliXI, witnessPauliIZ, witnessPauliZZ}
    have hScard : S.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hIZZZ]
      simp [hXIIZ, hXIZZ]
    have hnot_sub : ¬ S ⊆ pauliSupport H' := by
      intro hsub
      have := (Finset.card_le_card hsub).trans (isMSparse_iff.mp hSp')
      omega
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨x, hxS, hxnot⟩ := hnot_sub
    rw [mem_pauliSupport_iff, not_not] at hxnot
    have hcoeff_eq : ‖pauliCoeff witnessHam3Term x‖ = 1 / 3 := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
      rw [witnessHam3Term, pauliCoeff_ofRealPauli, Complex.norm_real]
      rcases hxS with rfl | rfl | rfl
      · simp
      · simp [Ne.symm hXIIZ]
      · simp [Ne.symm hXIZZ, Ne.symm hIZZZ]
    have hle := norm_pauliCoeff_le_normFrob (witnessHam3Term - H') x
    rw [pauliCoeff_sub, hxnot, sub_zero, hcoeff_eq] at hle
    exact hle
  exact ⟨hHerm, hTr, hspec, hFar⟩

/-- Joint 2-qubit non-vacuity witness for Theorems 1–5 and Lemmas 1–2 on non-degenerate
2-qubit Hamiltonians `witnessHam2Sparse` (`2`-sparse, non-commuting) and `witnessHam3Term`
(`1/3`-far from `2`-sparse). -/
theorem witness_all_main_theorems :
    ∃ (h2H : witnessHam2Sparse.IsHermitian) (h3H : witnessHam3Term.IsHermitian),
    -- Theorem 1 (`thm_identity_bounds`) on `witnessHam2Sparse` at `c = 1/4, t = 1/2`
    (0 ≤ (bellSamplingPMF (timeEvol witnessHam2Sparse (1 / 2))
        (timeEvol_mem_unitaryGroup h2H (1 / 2)) 0).toReal ∧
      1 - normFrob witnessHam2Sparse ^ 2 * (1 / 2 : ℝ) ^ 2 ≤
        (bellSamplingPMF (timeEvol witnessHam2Sparse (1 / 2))
          (timeEvol_mem_unitaryGroup h2H (1 / 2)) 0).toReal ∧
      (bellSamplingPMF (timeEvol witnessHam2Sparse (1 / 2))
        (timeEvol_mem_unitaryGroup h2H (1 / 2)) 0).toReal ≤
        1 - 2 * (1 / 4 : ℝ) * normFrob witnessHam2Sparse ^ 2 * (1 / 2 : ℝ) ^ 2) ∧
    -- Theorem 2 (`thm_intol_empt`) on `witnessHam2Sparse` (`‖H₂‖_F ≥ 1/2`)
    (1 - (1 / 4 : ℝ) ≤ (intolEmptinessPMF witnessHam2Sparse h2H 1 (1 / 2) (1 / 4) false).toReal) ∧
    -- Theorem 3 (`thm_tol_empt`) on `witnessHam2Sparse` (`‖H₂‖_F ≥ 1/2 > 1/4`)
    (1 - (1 / 4 : ℝ) ≤
      (tolEmptinessPMF witnessHam2Sparse h2H 1 (1 / 4) (1 / 2) (1 / 4) false).toReal) ∧
    -- Lemma 1 (`lem_learning_sample`) on `witnessHam2Sparse` (`M = 2, N = 16, c_t = 1/4, α = 2`)
    (((Cslib.Probability.PMF.pi (fun _ : Fin 16 ↦
        bellSamplingPMF (timeEvol witnessHam2Sparse ((1 / 4 : ℝ) / 2))
          (timeEvol_mem_unitaryGroup h2H ((1 / 4 : ℝ) / 2)))).toOuterMeasure
      {ω : Fin 16 → PauliIdx 2 |
        2 * (16 * ((1 / 4 : ℝ) ^ 2 / 2)) ≤
          ∑ i : Fin 16, if decide (ω i ≠ 0) then (1 : ℝ) else 0}).toReal ≤
      Real.exp (-((2 - 1 : ℝ) ^ 2 * (16 * ((1 / 4 : ℝ) ^ 2 / 2)) / (1 + 2)))) ∧
    -- Lemma 2 (`lem_trotter`) on `(witnessHam3Term, witnessHam2Sparse)` at `r = 4, T = 1`
    (normFrob (trotterStep witnessHam3Term witnessHam2Sparse (1 / 4) ^ 4 -
        timeEvol (witnessHam3Term - witnessHam2Sparse) 1) ≤
      1 ^ 2 * normFrob witnessHam2Sparse * specNorm witnessHam3Term / 4) ∧
    -- Theorem 4 (`thm_intol_learn`) on `witnessHam2Sparse` (`M = 2, ε = 1/4, δ = 1/4`)
    (((sparseLearnPMF witnessHam2Sparse h2H 2 (1 / 4) (1 / 4)).toOuterMeasure
      {Hhat | Hhat.IsHermitian ∧ Hhat.trace = 0 ∧ IsMSparse 2 Hhat ∧
        ∀ x : PauliIdx 2, ‖pauliCoeff witnessHam2Sparse x - pauliCoeff Hhat x‖ ≤ 1 / 4}).toReal ≥
      1 - 1 / 4) ∧
    -- Theorem 5 (`thm_intol_sparse` / `thm_intol_sparse_of_one_le`) on both branches (`M = 2`)
    (1 - (1 / 4 : ℝ) ≤
      (intolSparseTestPMF witnessHam2Sparse h2H 2 1 (1 / 3) (1 / 4) true).toReal ∧
     1 - (1 / 4 : ℝ) ≤
      (intolSparseTestPMF witnessHam3Term h3H 2 1 (1 / 3) (1 / 4) false).toReal) := by
  have h2 := witnessHam2Sparse_props
  have h3 := witnessHam3Term_props
  refine ⟨h2.1, h3.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc0 : (0 : ℝ) < 1 / 4 := by norm_num
    have hc1 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
    have ht_le : |(1 / 2 : ℝ)| ≤ tStar (1 / 4) hc0 hc1 / (2 * 1) := by
      rw [abs_of_pos (by norm_num)]
      have hsq := sqrt_le_tStar hc0 hc1
      have h1 : (1 : ℝ) ≤ Real.sqrt (24 * (1 / 2 - 1 / 4 : ℝ)) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    exact (thm_identity_bounds h2.1 h2.2.1 zero_lt_one h2.2.2.2.2.1
      (tStar_mem_Ioo hc0 hc1).1 (tStar_mem_Ioo hc0 hc1).2 (cos_tStar hc0 hc1) ht_le).1
  · exact (thm_intol_empt h2.1 h2.2.1 zero_lt_one h2.2.2.2.2.1 (by norm_num)
      (by norm_num) (by norm_num)).2.1 h2.2.2.2.2.2.1
  · exact (thm_tol_empt h2.1 h2.2.1 zero_lt_one h2.2.2.2.2.1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2.1 h2.2.2.2.2.2.1
  · have hfrob_sqrt : normFrob witnessHam2Sparse ≤ Real.sqrt (2 : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (2 : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith [h2.2.2.2.2.2.2]
    simpa using lem_learning_sample h2.1 h2.2.1 (M := 2) (N := 16) (by norm_num) hfrob_sqrt
      (1 / 4 : ℝ) (α := 2) (by norm_num)
  · have hlem := lem_trotter h3.1 h2.1 (r := 4) (by norm_num) (1 : ℝ)
    rw [fact_bell_norm] at hlem
    simpa using hlem
  · exact (thm_intol_learn h2.1 h2.2.1 (by norm_num) h2.2.2.1 h2.2.2.2.1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).1
  · exact (thm_intol_sparse_of_one_le h2.1 h2.2.1 (by norm_num) le_rfl h2.2.2.2.2.1
      (by norm_num) (by norm_num) (by norm_num)).1 h2.2.2.1
  · exact (thm_intol_sparse_of_one_le h3.1 h3.2.1 (by norm_num) le_rfl h3.2.2.1
      (by norm_num) (by norm_num) (by norm_num)).2.1 h3.2.2.2

end Papers.arxiv_2509_07937
