module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadisetty Sai Yashwanth, "On the Structure
   of Floating-Point Noise in Batch-Invariant GPU Matrix Multiplication", arXiv:2511.00025,
   https://arxiv.org/abs/2511.00025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00025.FloatingPointNonAssoc
public import Papers.arxiv_2511_00025.GaussianFlipModel
public import Papers.arxiv_2511_00025.StructuredCovariance
public import Papers.arxiv_2511_00025.SoftmaxJSDivergence

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coherent Floating-Point Noise Synthesis and Hypothesis Separation

This module synthesizes the floating-point non-associativity, i.i.d. Gaussian flip-rate,
structured covariance, and softmax Jensen–Shannon divergence results for Tadisetty Sai Yashwanth's
preprint *"On the Structure of Floating-Point Noise in Batch-Invariant GPU Matrix Multiplication"*
(`arXiv:2511.00025`), proved under standard Lean axioms.

## Main declarations

* `hypothesis1_vs_hypothesis2_separation`: structural separation between the isotropic i.i.d.
  Gaussian noise model (`R_{\mathrm{off}}(\sigma^2 I) = 0`, positive analytical flip probability
  lower-bounding the true flip probability) and the structured Gaussian model
  `structuredGaussianNoise S` with `0 < offDiagRatio S`.
* `coherent_shift_summary`: complete characterization of per-trial coherent logit shifts,
  combining zero empirical flip rate, positive RMSE noise level, vanishing softmax
  Jensen–Shannon divergence, rank-one sample covariance, positive scalar sample variance, and
  explicit off-diagonal ratio `(K - 1) / K`.
* `near_coherent_noise_metrics`: stability and distributional divergence synthesis for near-coherent
  perturbations whose non-constant residual is strictly below half the logit margin.
* `exists_coherent_noise_regime` and `exists_coherent_noise_benchmark_regime`: joint intended-domain
  witnesses for all even `N ≥ 2` and `K ≥ 2`, instantiated at the benchmark dimensions
  `benchTrials = 10000` and `benchDout = 1024`.
* `higham_matmul_factor_float16_lt_bfloat16`, `offDiagRatio_equicorrelated_benchDout`,
  `offDiagRatio_coherent_shift_benchDout`, and `benchmark_matmul_non_invariance_both_precisions`:
  precision comparison and benchmark consistency theorems for `bfloat16` and `float16`.

## Source correspondence

* Section 2 and Higham forward error analysis: `higham_matmul_factor_float16_lt_bfloat16` and
  `benchmark_matmul_non_invariance_both_precisions`.
* Section 3.1 and Section 3.2: `hypothesis1_vs_hypothesis2_separation`,
  `offDiagRatio_equicorrelated_benchDout`, and `offDiagRatio_coherent_shift_benchDout`.
* Section 3.3, Section 4, and Appendix E: `coherent_shift_summary`, `near_coherent_noise_metrics`,
  `exists_coherent_noise_regime`, and `exists_coherent_noise_benchmark_regime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00025

/-! ### Hypothesis 1 vs. Hypothesis 2 Structural Separation -/

/-- Structural separation between the isotropic i.i.d. Gaussian noise hypothesis and the
structured covariance noise hypothesis: for `2 ≤ K`, `0 < σ`, logits `y : Fin K → ℝ`, and any
positive semidefinite covariance matrix `S` with `0 < offDiagRatio S`, the isotropic covariance
`(σ ^ 2) • 1` has zero off-diagonal ratio and strictly positive flip probability lower-bounding
the i.i.d. argmax flip probability, whereas `structuredGaussianNoise S` has covariance `S` and
`S ≠ (σ ^ 2) • 1`. -/
theorem hypothesis1_vs_hypothesis2_separation {K : ℕ} (hK : 2 ≤ K) {σ : ℝ} (hσ : 0 < σ)
    (y : Fin K → ℝ) {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosSemidef)
    (hOff : 0 < offDiagRatio S) :
    offDiagRatio ((σ ^ 2) • (1 : Matrix (Fin K) (Fin K) ℝ)) = 0 ∧
      0 < modelFlipProb (logitMargin hK y) σ ∧
      modelFlipProb (logitMargin hK y) σ ≤
        (iidGaussianNoise K σ).real
          {η | argmaxFin (by omega) (fun i ↦ y i + η i) ≠ argmaxFin (by omega) y} ∧
      TauCeti.covMatrix (structuredGaussianNoise S) = S ∧
      S ≠ (σ ^ 2) • (1 : Matrix (Fin K) (Fin K) ℝ) :=
  ⟨offDiagRatio_scalar_mul_one (σ ^ 2),
    modelFlipProb_pos (logitMargin hK y) σ,
    modelFlipProb_le_iidGaussianFlipProb hK hσ y,
    covMatrix_structuredGaussianNoise hS,
    ne_scalar_mul_one_of_offDiagRatio_pos hOff σ⟩

/-! ### Coherent-Shift Flip Suppression and Off-Diagonal Correlation -/

private lemma sampleScalarVar_pos_of_ne {N : ℕ} (hN : 1 < N) (c : Fin N → ℝ)
    (hc : ∃ i₁ i₂, c i₁ ≠ c i₂) :
    0 < sampleScalarVar c := by
  obtain ⟨i₁, i₂, hne⟩ := hc
  rw [sampleScalarVar_def]
  set μ : ℝ := (1 / (N : ℝ)) * ∑ i' : Fin N, c i'
  have hden : (0 : ℝ) < 1 / ((N : ℝ) - 1) := by
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hN)
    exact one_div_pos.mpr hN1
  have hterm_pos : ∃ i₀ : Fin N, 0 < (c i₀ - μ) ^ 2 := by
    by_cases h1 : c i₁ - μ = 0
    · refine ⟨i₂, sq_pos_of_ne_zero fun h2 ↦ hne ?_⟩
      linarith
    · exact ⟨i₁, sq_pos_of_ne_zero h1⟩
  obtain ⟨i₀, hi₀⟩ := hterm_pos
  have hle : (c i₀ - μ) ^ 2 ≤ ∑ i : Fin N, (c i - μ) ^ 2 :=
    Finset.single_le_sum (f := fun i ↦ (c i - μ) ^ 2)
      (fun i _ ↦ sq_nonneg (c i - μ)) (Finset.mem_univ i₀)
  exact mul_pos hden (lt_of_lt_of_le hi₀ hle)

/-- Coherent-shift synthesis: when `1 < N`, `2 ≤ K`, and `yTilde i j = y i j + c i` with `c`
non-constant across trials, the empirical flip rate and empirical softmax Jensen–Shannon
divergence vanish identically, the RMSE noise level and scalar sample variance are strictly
positive, the sample covariance is the rank-one matrix `sampleScalarVar c • Matrix.of 1`, and
the off-diagonal ratio equals `(K - 1) / K > 0`. -/
theorem coherent_shift_summary {N K : ℕ} (hN : 1 < N) (hK : 2 ≤ K)
    (y yTilde : Fin N → Fin K → ℝ) (c : Fin N → ℝ)
    (hshift : ∀ i j, yTilde i j = y i j + c i)
    (hc_nonconst : ∃ i₁ i₂, c i₁ ≠ c i₂) :
    empiricalFlipRate (by omega) y yTilde = 0 ∧
      0 < rmseNoiseLevel y yTilde ∧
      empiricalSoftmaxJSDiv (by omega) y yTilde = 0 ∧
      sampleCov (noiseVecs y yTilde) =
        sampleScalarVar c • Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ)) ∧
      0 < sampleScalarVar c ∧
      offDiagRatio (sampleCov (noiseVecs y yTilde)) = ((K : ℝ) - 1) / K ∧
      0 < offDiagRatio (sampleCov (noiseVecs y yTilde)) := by
  have hflip : empiricalFlipRate (by omega) y yTilde = 0 :=
    empiricalFlipRate_eq_zero_of_coherent_shift (by omega) y yTilde c hshift
  have hy_ne : yTilde ≠ y := by
    obtain ⟨i₁, i₂, hcne⟩ := hc_nonconst
    have hi₀ : ∃ i₀ : Fin N, c i₀ ≠ 0 := by
      by_cases h1 : c i₁ = 0
      · exact ⟨i₂, fun h2 ↦ hcne (h1.trans h2.symm)⟩
      · exact ⟨i₁, h1⟩
    obtain ⟨i₀, hci₀⟩ := hi₀
    intro heq
    have hij := congrFun (congrFun heq i₀) ⟨0, by omega⟩
    rw [hshift i₀ ⟨0, by omega⟩] at hij
    exact hci₀ (by linarith)
  have hrmse : 0 < rmseNoiseLevel y yTilde :=
    rmseNoiseLevel_pos_of_ne (by omega) (by omega) hy_ne
  have hjs : empiricalSoftmaxJSDiv (by omega) y yTilde = 0 :=
    (empiricalSoftmaxJSDiv_eq_zero_iff (by omega) (by omega) y yTilde).mpr
      fun i ↦ ⟨c i, hshift i⟩
  have hnoise : noiseVecs y yTilde = fun i (_ : Fin K) ↦ c i := by
    ext i j
    rw [noiseVecs_apply, hshift i j]
    ring
  have hcov : sampleCov (noiseVecs y yTilde) =
      sampleScalarVar c • Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ)) := by
    rw [hnoise, sampleCov_coherent_shift c]
  have hvar : 0 < sampleScalarVar c := sampleScalarVar_pos_of_ne hN c hc_nonconst
  have hoff_eq : offDiagRatio (sampleCov (noiseVecs y yTilde)) = ((K : ℝ) - 1) / K := by
    rw [hcov, offDiagRatio_coherent_shift (by omega) hvar.ne']
  have hoff_pos : 0 < offDiagRatio (sampleCov (noiseVecs y yTilde)) := by
    rw [hoff_eq]
    have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
      have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    positivity
  exact ⟨hflip, hrmse, hjs, hcov, hvar, hoff_eq, hoff_pos⟩

/-! ### Near-Coherent Perturbation Theorem -/

/-- Near-coherent perturbation synthesis: when `yTilde i j = y i j + c i + r i j` with `yTilde ≠ y`,
every trial has logit margin at least `Δ`, every coordinate residual satisfies `|r i j| < Δ / 2`,
and at least one trial has non-uniform residuals, the empirical flip rate vanishes (`0`), while
the RMSE noise level, analytical Gaussian flip probability, and empirical softmax
Jensen–Shannon divergence are all strictly positive (with divergence strictly below `Real.log 2`).
-/
theorem near_coherent_noise_metrics {N K : ℕ} (hN : 0 < N) (hK : 2 ≤ K)
    (y : Fin N → Fin K → ℝ) (c : Fin N → ℝ) (r : Fin N → Fin K → ℝ)
    (yTilde : Fin N → Fin K → ℝ) (hyTilde : yTilde = fun i j ↦ y i j + c i + r i j)
    (Δ : ℝ)
    (hmargin : ∀ i j, j ≠ argmaxFin (by omega) (y i) →
      y i j + Δ ≤ y i (argmaxFin (by omega) (y i)))
    (hr_small : ∀ i j, |r i j| < Δ / 2)
    (hr_nonuniform : ∃ i, ¬ ∃ a : ℝ, ∀ j, r i j = a)
    (hnoise_ne : yTilde ≠ y) :
    empiricalFlipRate (by omega) y yTilde = 0 ∧
      0 < rmseNoiseLevel y yTilde ∧
      0 < modelFlipProb Δ (rmseNoiseLevel y yTilde) ∧
      0 < empiricalSoftmaxJSDiv (by omega) y yTilde ∧
      empiricalSoftmaxJSDiv (by omega) y yTilde < Real.log 2 := by
  have hflip : empiricalFlipRate (by omega) y yTilde = 0 := by
    rw [empiricalFlipRate_eq_zero_iff hN (by omega)]
    intro i
    have hyi : yTilde i = fun j ↦ (y i j + r i j) + c i := by
      ext j
      rw [hyTilde]
      ring
    rw [hyi, argmaxFin_add_const]
    refine (no_flip_of_max_abs_dev_lt_half_margin (by omega) (y i) (fun j ↦ y i j + r i j)
      (hmargin i) fun j ↦ ?_).symm
    simpa only [add_sub_cancel_left] using hr_small i j
  have hrmse : 0 < rmseNoiseLevel y yTilde :=
    rmseNoiseLevel_pos_of_ne hN (by omega) hnoise_ne
  have hprob : 0 < modelFlipProb Δ (rmseNoiseLevel y yTilde) :=
    modelFlipProb_pos Δ (rmseNoiseLevel y yTilde)
  have hjs_pos : 0 < empiricalSoftmaxJSDiv (by omega) y yTilde := by
    refine empiricalSoftmaxJSDiv_pos_of_exists_nonuniform hN (by omega) y yTilde ?_
    obtain ⟨i, hi⟩ := hr_nonuniform
    refine ⟨i, fun ⟨a, ha⟩ ↦ hi ⟨a - c i, fun j ↦ ?_⟩⟩
    have hj := ha j
    rw [hyTilde] at hj
    linarith
  have hjs_lt : empiricalSoftmaxJSDiv (by omega) y yTilde < Real.log 2 :=
    empiricalSoftmaxJSDiv_lt_log_two hN (by omega) y yTilde
  exact ⟨hflip, hrmse, hprob, hjs_pos, hjs_lt⟩

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

private lemma sum_neg_one_pow_two_mul (m : ℕ) :
    ∑ i : Fin (2 * m), (-1 : ℝ) ^ i.val = 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private lemma sum_neg_one_pow_eq_zero_of_even {N : ℕ} (hNeven : Even N) :
    ∑ i : Fin N, (-1 : ℝ) ^ i.val = 0 := by
  obtain ⟨m, hm⟩ := even_iff_exists_two_mul.mp hNeven
  subst hm
  exact sum_neg_one_pow_two_mul m

/-- Joint intended-domain non-vacuity witness: for every even `N ≥ 2` and `K ≥ 2`, there exist
ideal logits `y` and near-coherently perturbed logits `yTilde` with unit logit margin `Δ = 1`,
zero empirical flip rate, strictly positive RMSE noise level, analytical Gaussian flip probability
in `(0, 1 / 2)`, empirical softmax Jensen–Shannon divergence in `(0, Real.log 2)`, positive
semidefinite sample covariance, off-diagonal correlation ratio in `(0, 1)`, and sample covariance
distinct from every isotropic scalar multiple `(σ ^ 2) • 1`. -/
theorem exists_coherent_noise_regime {N K : ℕ} (hN : 2 ≤ N) (hNeven : Even N) (hK : 2 ≤ K) :
    ∃ y yTilde : Fin N → Fin K → ℝ,
      (∀ i j, j ≠ argmaxFin (by omega) (y i) →
        y i j + 1 ≤ y i (argmaxFin (by omega) (y i))) ∧
      empiricalFlipRate (by omega) y yTilde = 0 ∧
      0 < rmseNoiseLevel y yTilde ∧
      0 < modelFlipProb 1 (rmseNoiseLevel y yTilde) ∧
      modelFlipProb 1 (rmseNoiseLevel y yTilde) < 1 / 2 ∧
      0 < empiricalSoftmaxJSDiv (by omega) y yTilde ∧
      empiricalSoftmaxJSDiv (by omega) y yTilde < Real.log 2 ∧
      (sampleCov (noiseVecs y yTilde)).PosSemidef ∧
      0 < offDiagRatio (sampleCov (noiseVecs y yTilde)) ∧
      offDiagRatio (sampleCov (noiseVecs y yTilde)) < 1 ∧
      ∀ σ : ℝ, sampleCov (noiseVecs y yTilde) ≠ (σ ^ 2) • (1 : Matrix (Fin K) (Fin K) ℝ) := by
  let y : Fin N → Fin K → ℝ := fun _ j ↦ if j.val = 0 then 1 else 0
  let c : Fin N → ℝ := fun i ↦ (-1 : ℝ) ^ i.val * (1 / 10)
  let r : Fin N → Fin K → ℝ := fun i j ↦ if j.val = 0 then (-1 : ℝ) ^ i.val * (1 / 100) else 0
  let yTilde : Fin N → Fin K → ℝ := fun i j ↦ y i j + c i + r i j
  have hargmax : ∀ i : Fin N, argmaxFin (by omega) (y i) = ⟨0, by omega⟩ := by
    intro i
    refine argmaxFin_eq_of_strict_max (by omega) (y i) fun j hj ↦ ?_
    have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [y, hj0]
  have hmargin : ∀ i j, j ≠ argmaxFin (by omega) (y i) →
      y i j + 1 ≤ y i (argmaxFin (by omega) (y i)) := by
    intro i j hj
    rw [hargmax i] at hj ⊢
    have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [y, hj0]
  have habs_neg1 : ∀ k : ℕ, |(-1 : ℝ) ^ k| = 1 := fun k ↦ by
    rw [abs_pow, abs_neg, abs_one, one_pow]
  have hr_small : ∀ i j, |r i j| < (1 : ℝ) / 2 := by
    intro i j
    dsimp [r]
    split_ifs
    · rw [abs_mul, habs_neg1, one_mul]
      norm_num
    · norm_num
  have hr_nonuniform : ∃ i : Fin N, ¬ ∃ a : ℝ, ∀ j : Fin K, r i j = a := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    rintro ⟨a, ha⟩
    have h0 := ha ⟨0, by omega⟩
    have h1 := ha ⟨1, by omega⟩
    simp [r] at h0 h1
    linarith
  have hnoise_ne : yTilde ≠ y := by
    intro heq
    have h01 := congrFun (congrFun heq ⟨0, by omega⟩) ⟨1, by omega⟩
    simp [yTilde, y, c, r] at h01
  obtain ⟨hflip, hrmse, hprob_pos, hjs_pos, hjs_lt⟩ :=
    near_coherent_noise_metrics (by omega) hK y c r yTilde rfl 1
      hmargin hr_small hr_nonuniform hnoise_ne
  have hprob_lt : modelFlipProb 1 (rmseNoiseLevel y yTilde) < 1 / 2 :=
    modelFlipProb_lt_half zero_lt_one hrmse
  have hpsd : (sampleCov (noiseVecs y yTilde)).PosSemidef :=
    posSemidef_sampleCov (by omega) (noiseVecs y yTilde)
  let w : Fin K → ℝ := fun j ↦ if j.val = 0 then 11 / 100 else 1 / 10
  have hnoise_prod : ∀ i j, noiseVecs y yTilde i j = (-1 : ℝ) ^ i.val * w j := by
    intro i j
    rw [noiseVecs_apply]
    dsimp [yTilde, y, c, r, w]
    split_ifs <;> ring
  have hmean_zero : ∀ j : Fin K, sampleMean (noiseVecs y yTilde) j = 0 := by
    intro j
    rw [sampleMean_apply]
    simp_rw [hnoise_prod]
    rw [← Finset.sum_mul, sum_neg_one_pow_eq_zero_of_even hNeven, zero_mul, mul_zero]
  have hcov_entry : ∀ j k : Fin K,
      sampleCov (noiseVecs y yTilde) j k = (1 / ((N : ℝ) - 1)) * ((N : ℝ) * (w j * w k)) := by
    intro j k
    rw [sampleCov_apply]
    congr 1
    have hterm : ∀ i : Fin N,
        (noiseVecs y yTilde i j - sampleMean (noiseVecs y yTilde) j) *
          (noiseVecs y yTilde i k - sampleMean (noiseVecs y yTilde) k) = w j * w k := by
      intro i
      rw [hmean_zero j, hmean_zero k, sub_zero, sub_zero, hnoise_prod i j, hnoise_prod i k]
      have hsq : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        ((-1 : ℝ) ^ i.val * w j) * ((-1 : ℝ) ^ i.val * w k)
          = ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val) * (w j * w k) := by ring
        _ = 1 * (w j * w k) := by rw [hsq]
        _ = w j * w k := one_mul _
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hscale_pos : (0 : ℝ) < (1 / ((N : ℝ) - 1)) * (N : ℝ) := by
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    positivity
  have hoff_pos : 0 < offDiagRatio (sampleCov (noiseVecs y yTilde)) := by
    refine offDiagRatio_pos_of_offDiag_ne_zero ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_⟩
    · intro h
      have hval : (0 : ℕ) = 1 := Fin.val_eq_of_eq h
      omega
    · rw [hcov_entry]
      have hw0 : w ⟨0, by omega⟩ = 11 / 100 := by simp [w]
      have hw1 : w ⟨1, by omega⟩ = 1 / 10 := by simp [w]
      rw [hw0, hw1, ← mul_assoc]
      positivity
  have hoff_lt : offDiagRatio (sampleCov (noiseVecs y yTilde)) < 1 := by
    refine offDiagRatio_lt_one_of_diag_ne_zero ⟨⟨0, by omega⟩, ?_⟩
    rw [hcov_entry]
    have hw0 : w ⟨0, by omega⟩ = 11 / 100 := by simp [w]
    rw [hw0, ← mul_assoc]
    positivity
  have hne_iso :
      ∀ σ : ℝ, sampleCov (noiseVecs y yTilde) ≠ (σ ^ 2) • (1 : Matrix (Fin K) (Fin K) ℝ) :=
    ne_scalar_mul_one_of_offDiagRatio_pos hoff_pos
  exact ⟨y, yTilde, hmargin, hflip, hrmse, hprob_pos, hprob_lt, hjs_pos, hjs_lt,
    hpsd, hoff_pos, hoff_lt, hne_iso⟩

/-- Benchmark instantiation of `exists_coherent_noise_regime` at `N = benchTrials` (`10000`) and
`K = benchDout` (`1024`). -/
theorem exists_coherent_noise_benchmark_regime :
    ∃ y yTilde : Fin benchTrials → Fin benchDout → ℝ,
      (∀ i j, j ≠ argmaxFin (by have := two_le_benchDout; omega) (y i) →
        y i j + 1 ≤ y i (argmaxFin (by have := two_le_benchDout; omega) (y i))) ∧
      empiricalFlipRate (by have := two_le_benchDout; omega) y yTilde = 0 ∧
      0 < rmseNoiseLevel y yTilde ∧
      0 < modelFlipProb 1 (rmseNoiseLevel y yTilde) ∧
      modelFlipProb 1 (rmseNoiseLevel y yTilde) < 1 / 2 ∧
      0 < empiricalSoftmaxJSDiv (by have := two_le_benchDout; omega) y yTilde ∧
      empiricalSoftmaxJSDiv (by have := two_le_benchDout; omega) y yTilde < Real.log 2 ∧
      (sampleCov (noiseVecs y yTilde)).PosSemidef ∧
      0 < offDiagRatio (sampleCov (noiseVecs y yTilde)) ∧
      offDiagRatio (sampleCov (noiseVecs y yTilde)) < 1 ∧
      ∀ σ : ℝ,
        sampleCov (noiseVecs y yTilde) ≠ (σ ^ 2) • (1 : Matrix (Fin benchDout) (Fin benchDout) ℝ) :=
  exists_coherent_noise_regime two_le_benchTrials ⟨5000, by rw [benchTrials_def]⟩ two_le_benchDout

/-! ### Precision Comparison and Benchmark Consistency -/

/-- The Higham forward error growth factor `2 * ((1 + u) ^ benchDin - 1)` is strictly smaller for
`float16` than for `bfloat16` at the benchmark input dimension `benchDin = 512`. -/
theorem higham_matmul_factor_float16_lt_bfloat16 :
    2 * ((1 + FloatingPoint.unitRoundoff float16Precision) ^ benchDin - 1) <
      2 * ((1 + FloatingPoint.unitRoundoff bfloat16Precision) ^ benchDin - 1) := by
  have hu16_pos : 0 < FloatingPoint.unitRoundoff float16Precision :=
    FloatingPoint.unitRoundoff_pos float16Precision
  have hu_lt : FloatingPoint.unitRoundoff float16Precision <
      FloatingPoint.unitRoundoff bfloat16Precision :=
    float16UnitRoundoff_lt_bfloat16UnitRoundoff
  have hbase_pos : 0 < 1 + FloatingPoint.unitRoundoff float16Precision := by positivity
  have hbase_lt : 1 + FloatingPoint.unitRoundoff float16Precision <
      1 + FloatingPoint.unitRoundoff bfloat16Precision := by
    linarith
  have hdin_ne : benchDin ≠ 0 := by
    have h3 := three_le_benchDin
    omega
  have hpow_lt : (1 + FloatingPoint.unitRoundoff float16Precision) ^ benchDin <
      (1 + FloatingPoint.unitRoundoff bfloat16Precision) ^ benchDin :=
    pow_lt_pow_left₀ hbase_lt hbase_pos.le hdin_ne
  linarith

/-- Explicit off-diagonal ratio `1023 * |ρ| / (1 + 1023 * |ρ|)` for an equicorrelated covariance
matrix at the benchmark output dimension `benchDout = 1024`. -/
theorem offDiagRatio_equicorrelated_benchDout {v : ℝ} (hv : 0 < v) (ρ : ℝ) :
    offDiagRatio (Matrix.of fun i j : Fin benchDout ↦ if i = j then v else ρ * v) =
      1023 * |ρ| / (1 + 1023 * |ρ|) := by
  rw [offDiagRatio_equicorrelated (by have := two_le_benchDout; omega) hv ρ, benchDout_def]
  norm_num

/-- Explicit off-diagonal ratio `1023 / 1024` for a nonzero rank-one coherent-shift covariance
matrix at the benchmark output dimension `benchDout = 1024`. -/
theorem offDiagRatio_coherent_shift_benchDout {v : ℝ} (hv : v ≠ 0) :
    offDiagRatio (v • Matrix.of (fun _ _ : Fin benchDout ↦ (1 : ℝ))) = 1023 / 1024 := by
  rw [offDiagRatio_coherent_shift (by have := two_le_benchDout; omega) hv, benchDout_def]
  norm_num

/-- Reduction-order divergence between single-vector and batched matrix multiplication on exact
binary float inputs holds for both `bfloat16` and `float16` at the benchmark dimensions. -/
theorem benchmark_matmul_non_invariance_both_precisions :
    (∃ (x : Fin benchDin → ℝ) (X : Matrix (Fin benchBatchSize) (Fin benchDin) ℝ)
      (W : Matrix (Fin benchDin) (Fin benchDout) ℝ),
      (∀ i, FloatingPoint.IsBinaryFloat bfloat16Precision (x i)) ∧
      (∀ b i, FloatingPoint.IsBinaryFloat bfloat16Precision (X b i)) ∧
      (∀ i j, FloatingPoint.IsBinaryFloat bfloat16Precision (W i j)) ∧
      X ⟨0, by have := two_le_benchBatchSize; omega⟩ = x ∧
      (∀ j, (∑ i : Fin benchDin, x i * W i j) =
        (X * W) ⟨0, by have := two_le_benchBatchSize; omega⟩ j) ∧
      rnSingleMatVec bfloat16Precision x W ≠
        rnBatchedMatMul bfloat16Precision X W ⟨0, by have := two_le_benchBatchSize; omega⟩) ∧
    (∃ (x : Fin benchDin → ℝ) (X : Matrix (Fin benchBatchSize) (Fin benchDin) ℝ)
      (W : Matrix (Fin benchDin) (Fin benchDout) ℝ),
      (∀ i, FloatingPoint.IsBinaryFloat float16Precision (x i)) ∧
      (∀ b i, FloatingPoint.IsBinaryFloat float16Precision (X b i)) ∧
      (∀ i j, FloatingPoint.IsBinaryFloat float16Precision (W i j)) ∧
      X ⟨0, by have := two_le_benchBatchSize; omega⟩ = x ∧
      (∀ j, (∑ i : Fin benchDin, x i * W i j) =
        (X * W) ⟨0, by have := two_le_benchBatchSize; omega⟩ j) ∧
      rnSingleMatVec float16Precision x W ≠
        rnBatchedMatMul float16Precision X W ⟨0, by have := two_le_benchBatchSize; omega⟩) :=
  ⟨exists_single_ne_batched_matmul_bfloat16, exists_single_ne_batched_matmul_float16⟩

end Papers.arxiv_2511_00025
