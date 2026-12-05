module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialing Han, Yu-Ning Li, "Approximate
   Factor Model with S-vine Copula Structure", arXiv:2508.11619 (v1),
   https://arxiv.org/abs/2508.11619v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11619.PCAHelpers

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Moment Bounds, Gram Decomposition, and Repaired `Lemma A.1` (`arxiv-2508.11619`)

This module proves the moment, stationarity, `β`-mixing, and sample Gram eigenvalue convergence
results under `Assumption 1`, building on `PCAHelpers` and feeding `Prop1Eq42` and
`Prop1Repaired`. Results targeting `Σ_F` directly also assume zero-mean latent factors
(`∀ t k, ∫ ω, M.F t ω k ∂μ = 0`), while the second-moment variants (`lemmaA1_secondMom`,
`deltaNT_sub_popGramMat_secondMom_isBigOProb`) require only `Assumption 1`:

- `eps_cov_rowSum_bound`: uniform `O(N)` row-sum bound for idiosyncratic error covariances.
- `factorMat_frobenius_isBigOProb`, `factorMat_max_vecNorm_isBigOProb`: Frobenius `O_P(T^{1/2})`
  and uniform sub-Gaussian `O_P((log T)^{1/2})` bounds for latent factors.
- `sampleFactorSecondMom_isBigOProb`, `sampleFactorCov_isBigOProb`: `O_P(T^{-1/2})` convergence of
  `T⁻¹ Fᵀ F` to `𝔼[F₁ F₁ᵀ]` unconditionally and to `Σ_F` when `𝔼[F_t] = 0`.
- `gram_sub_omega1_isBigOProb`: spectral-norm rate `O_P(T^{1/δ_ε} N^{-1/2} + T^{-1/2})` for
  `X Xᵀ / (NT) - Ω_1 / T`.
- `deltaNT_sub_popGramMat_secondMom_isBigOProb`, `deltaNT_sub_popGramMat_isBigOProb`:
  `O_P(N^{-1/2} + T^{-1/2})` convergence of `Bᵀ B` to `Σ_Λ^{1/2} 𝔼[F₁ F₁ᵀ] Σ_Λ^{1/2}` (and to
  `Σ_Λ^{1/2} Σ_F Σ_Λ^{1/2}` under `𝔼[F_t] = 0`).
- `lemmaA1_secondMom`, `lemmaA1_repaired`: uncentered second-moment eigenvalue convergence under
  `Assumption 1` alone, and repaired `Lemma A.1` (`eqA.2`, `MainScript-July.tex` L1173–1185).

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`.
-/

public section

noncomputable section

open scoped BigOperators Topology Matrix ENNReal
open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory

namespace Papers.arxiv_2508_11619

/-! ### 1. Moment, Stationarity, and Mixing Bounds from `Assumption 1` -/

section MixingAndMoments

open scoped Matrix.Norms.Frobenius

lemma geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ d ∈ Finset.range n, q ^ d ≤ (1 - q)⁻¹ := by
  rw [geom_sum_eq hq1.ne]; have hpos : 0 < 1 - q := sub_pos.mpr hq1
  rw [show (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) by
    rw [div_eq_div_iff (by linarith) hpos.ne']; ring, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 n]) hpos.le

lemma eLpNorm_ofReal_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ p) μ) :
    eLpNorm f (ENNReal.ofReal p) μ = ENNReal.ofReal ((∫ ω, |f ω| ^ p ∂μ) ^ (1 / p)) := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf_meas,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le]
  have hlin : (∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ) = ENNReal.ofReal (∫ ω, |f ω| ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall fun ω ↦
      Real.rpow_nonneg (abs_nonneg _) _)]
    exact lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [hlin, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _) (one_div_nonneg.mpr hp.le)]

lemma memLp_of_exp_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {c1 B p : ℝ} (hc1 : 0 < c1)
    (hp : 0 < p) (hint : Integrable (fun ω ↦ Real.exp (c1 * (f ω) ^ 2)) μ)
    (hbd : ∫ ω, Real.exp (c1 * (f ω) ^ 2) ∂μ ≤ B) :
    MemLp f (ENNReal.ofReal p) μ ∧
      (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤
        (1 + (Nat.factorial (Nat.ceil (p / 2)) / c1 ^ Nat.ceil (p / 2)) * max B 0) ^ (1 / p) := by
  let k : ℕ := Nat.ceil (p / 2); let A : ℝ := Nat.factorial k / c1 ^ k
  have hpk : p ≤ 2 * (k : ℝ) := by have := Nat.le_ceil (p / 2); linarith
  have hdom : ∀ ω, |f ω| ^ p ≤ 1 + A * Real.exp (c1 * (f ω) ^ 2) := fun ω ↦ by
    by_cases hx : |f ω| ≤ 1
    · exact le_add_of_le_of_nonneg (Real.rpow_le_one (abs_nonneg _) hx hp.le) (by positivity)
    · push Not at hx
      have hpow : |f ω| ^ p ≤ ((f ω) ^ 2) ^ k :=
        (Real.rpow_le_rpow_of_exponent_le hx.le hpk).trans_eq (by
          rw [show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by norm_cast, Real.rpow_natCast, pow_mul,
            sq_abs])
      have hexp := Real.pow_div_factorial_le_exp (c1 * (f ω) ^ 2) (by positivity) k
      have hmul : ((f ω) ^ 2) ^ k ≤ A * Real.exp (c1 * (f ω) ^ 2) := by
        calc ((f ω) ^ 2) ^ k = A * ((c1 * (f ω) ^ 2) ^ k / (Nat.factorial k : ℝ)) := by
              dsimp only [A]; rw [mul_pow]
              field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos k)).ne', (pow_pos hc1 k).ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
      linarith
  have hint_dom : Integrable (fun ω ↦ 1 + A * Real.exp (c1 * (f ω) ^ 2)) μ :=
    (integrable_const (1 : ℝ)).add (hint.const_mul A)
  have hrpow_int : Integrable (fun ω ↦ |f ω| ^ p) μ :=
    hint_dom.mono' ((continuous_abs.measurable.comp hf).pow_const p).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hdom ω)
  have hrpow_bd : ∫ ω, |f ω| ^ p ∂μ ≤ 1 + A * max B 0 :=
    calc ∫ ω, |f ω| ^ p ∂μ ≤ ∫ ω, (1 + A * Real.exp (c1 * (f ω) ^ 2)) ∂μ :=
          integral_mono hrpow_int hint_dom hdom
      _ = 1 + A * ∫ ω, Real.exp (c1 * (f ω) ^ 2) ∂μ := by
          rw [integral_add (integrable_const _) (hint.const_mul _), integral_const,
            probReal_univ, one_smul, integral_const_mul]
      _ ≤ 1 + A * max B 0 := by gcongr; exact hbd.trans (le_max_left _ _)
  have hnn : 0 ≤ ∫ ω, |f ω| ^ p ∂μ := integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _
  have heq := eLpNorm_ofReal_eq hp hf.aestronglyMeasurable hrpow_int
  refine ⟨by rw [MemLp, heq]; exact ENNReal.ofReal_lt_top, ?_⟩
  rw [heq, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _)]
  exact Real.rpow_le_rpow hnn hrpow_bd (one_div_nonneg.mpr hp.le)

lemma sq_integral_le_of_deltaEps_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {deltaEps c2 : ℝ} (hd : 2 < deltaEps) (hc2 : 0 ≤ c2)
    {N : ℕ} (hN : (0 : ℝ) < N) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ deltaEps) μ)
    (hf_bd : ∫ ω, |f ω| ^ deltaEps ∂μ ≤ c2 * (N : ℝ) ^ (deltaEps / 2)) :
    Integrable (fun ω ↦ (f ω) ^ 2) μ ∧ ∫ ω, (f ω) ^ 2 ∂μ ≤ c2 ^ (2 / deltaEps) * (N : ℝ) := by
  have hp_pos : 0 < deltaEps := lt_trans two_pos hd
  have hnn : 0 ≤ ∫ ω, |f ω| ^ deltaEps ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _
  have heq_p := eLpNorm_ofReal_eq hp_pos hf_meas hf_int
  have hf_p : MemLp f (ENNReal.ofReal deltaEps) μ := by
    rw [MemLp, heq_p]; exact ENNReal.ofReal_lt_top
  have h2p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal deltaEps := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hd.le
  have hsq_int : Integrable (fun ω ↦ (f ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hf_meas).mp (hf_p.mono_exponent h2p)
  refine ⟨hsq_int, ?_⟩
  have heq2 : eLpNorm f 2 μ = ENNReal.ofReal ((∫ ω, (f ω) ^ 2 ∂μ) ^ (1 / 2 : ℝ)) := by
    simpa [ENNReal.ofReal_ofNat, sq_abs] using
      eLpNorm_ofReal_eq two_pos hf_meas (by simpa [sq_abs] using hsq_int)
  have hB : 0 ≤ c2 * (N : ℝ) ^ (deltaEps / 2) := by positivity
  have hle_toReal : (eLpNorm f 2 μ).toReal ≤ (c2 * (N : ℝ) ^ (deltaEps / 2)) ^ (1 / deltaEps) :=
    (ENNReal.toReal_mono hf_p.eLpNorm_lt_top.ne (eLpNorm_le_eLpNorm_of_exponent_le h2p)).trans
      (by rw [heq_p, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _)]
          exact Real.rpow_le_rpow hnn hf_bd (one_div_nonneg.mpr hp_pos.le))
  have hsq_nn : 0 ≤ ∫ ω, (f ω) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  rw [heq2, ENNReal.toReal_ofReal (Real.rpow_nonneg hsq_nn _)] at hle_toReal
  have hsq_le := pow_le_pow_left₀ (Real.rpow_nonneg hsq_nn _) hle_toReal 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul hsq_nn, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
    Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hB,
    show (1 / deltaEps) * (2 : ℕ) = 2 / deltaEps by ring,
    Real.mul_rpow hc2 (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le,
    show (deltaEps / 2) * (2 / deltaEps) = 1 by field_simp [hp_pos.ne'], Real.rpow_one] at hsq_le
  exact hsq_le

lemma jointProcess_beta_cov_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps rho betaConst p Ma Mb : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (hrho0 : 0 < rho) (hbeta_nn : 0 ≤ betaConst)
    (hbeta : ∀ l : ℕ, natProcessBetaMixing
      (fun (n : ℕ) (ω : Ω) ↦ (M.F ((n : ℤ) + 1) ω, fun i : ℕ ↦ M.eps ((n : ℤ) + 1) i ω)) μ l ≤
        betaConst * rho ^ l)
    (hp : 2 < p) {a gap : ℕ} {f g : Ω → ℝ}
    (hf_past : StronglyMeasurable[natPastSigma (fun n ω ↦
      (M.F ((n : ℤ) + 1) ω, fun i : ℕ ↦ M.eps ((n : ℤ) + 1) i ω)) a] f)
    (hg_fut : StronglyMeasurable[natFutureSigma (fun n ω ↦
      (M.F ((n : ℤ) + 1) ω, fun i : ℕ ↦ M.eps ((n : ℤ) + 1) i ω)) (a + gap)] g)
    (hf_mem : MemLp f (ENNReal.ofReal p) μ) (hg_mem : MemLp g (ENNReal.ofReal p) μ)
    (hMa : (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤ Ma)
    (hMb : (eLpNorm g (ENNReal.ofReal p) μ).toReal ≤ Mb) :
    |cov[f, g; μ]| ≤
      (10 * betaConst ^ (1 - 2 / p) * Ma * Mb) * (rho ^ (1 - 2 / p)) ^ gap := by
  let Z := fun (n : ℕ) (ω : Ω) ↦ (M.F ((n : ℤ) + 1) ω, fun i : ℕ ↦ M.eps ((n : ℤ) + 1) i ω)
  have hZ_meas : ∀ n, Measurable (Z n) := fun n ↦
    (hA1.F_meas _).prodMk (measurable_pi_iff.mpr fun i ↦ hA1.eps_meas _ i)
  let θ : ℝ := 1 - 2 / p
  have hθ_pos : 0 < θ := sub_pos.mpr ((div_lt_one (by linarith)).mpr hp)
  have hα_le : alphaMixing (natPastSigma Z a) (natFutureSigma Z (a + gap)) μ ≤
      betaConst * rho ^ gap := by
    linarith [alphaMixing_natPastSigma_natFutureSigma_le Z μ a gap,
      natProcessAlphaMixing_le_natProcessBetaMixing (μ := μ) hZ_meas gap, hbeta gap]
  have hα_rpow : (alphaMixing (natPastSigma Z a) (natFutureSigma Z (a + gap)) μ) ^ θ ≤
      betaConst ^ θ * (rho ^ θ) ^ gap :=
    (Real.rpow_le_rpow (alphaMixing_nonneg _ _ μ) hα_le hθ_pos.le).trans_eq (by
      rw [Real.mul_rpow hbeta_nn (pow_nonneg hrho0.le _),
        ← Real.rpow_natCast rho gap, ← Real.rpow_mul hrho0.le, mul_comm (gap : ℝ) θ,
        Real.rpow_mul hrho0.le, Real.rpow_natCast])
  have hdav := abs_covariance_le_ten_mul_alphaMixing_rpow_self
    (natPastSigma_le hZ_meas a) (natFutureSigma_le hZ_meas (a + gap))
    hp hf_past hg_fut hf_mem hg_mem
  have hMa0 : 0 ≤ Ma := ENNReal.toReal_nonneg.trans hMa
  have hb0 : 0 ≤ betaConst ^ θ := Real.rpow_nonneg hbeta_nn _
  have hr0 : 0 ≤ (rho ^ θ) ^ gap := pow_nonneg (Real.rpow_nonneg hrho0.le _) _
  calc |cov[f, g; μ]|
      ≤ 10 * (alphaMixing (natPastSigma Z a) (natFutureSigma Z (a + gap)) μ) ^ θ *
          (eLpNorm f (ENNReal.ofReal p) μ).toReal * (eLpNorm g (ENNReal.ofReal p) μ).toReal := hdav
    _ ≤ 10 * (betaConst ^ θ * (rho ^ θ) ^ gap) * Ma * Mb := by gcongr
    _ = (10 * betaConst ^ θ * Ma * Mb) * (rho ^ θ) ^ gap := by ring

/-- Uniform `O(N)` row-sum bound for idiosyncratic error cross-covariances under
`Assumption 1`: `∃ C ≥ 0, ∀ N T s, ∑ t : Fin T, |∑ i : Fin N, E[ε_{s+1,i} ε_{t+1,i}]| ≤ C * N`. -/
theorem eps_cov_rowSum_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T : ℕ, ∀ s : Fin T,
      ∑ t : Fin T, |∑ i : Fin N,
        ∫ ω, M.eps ((s.1 : ℤ) + 1) i.1 ω * M.eps ((t.1 : ℤ) + 1) i.1 ω ∂μ| ≤
          C * (N : ℝ) := by
  obtain ⟨rho, betaConst, hrho0, hrho1, hbeta_nn, hbeta_bd⟩ := hA1.beta_mixing
  obtain ⟨c1, epsExpBound, hc1, _, heps_exp⟩ := hA1.subgauss_moments
  have hp_pos : 0 < deltaEps := lt_trans two_pos hA1.deltaEps_gt_two
  let M_eps : ℝ := (1 + (Nat.factorial (Nat.ceil (deltaEps / 2)) /
    c1 ^ Nat.ceil (deltaEps / 2)) * max epsExpBound 0) ^ (1 / deltaEps)
  have hM_bd : ∀ t i, MemLp (M.eps t i) (ENNReal.ofReal deltaEps) μ ∧
      (eLpNorm (M.eps t i) (ENNReal.ofReal deltaEps) μ).toReal ≤ M_eps := fun t i ↦
    memLp_of_exp_sq (hA1.eps_meas t i) hc1 hp_pos (heps_exp t i).1 (heps_exp t i).2
  let Z := fun (n : ℕ) (ω : Ω) ↦ (M.F ((n : ℤ) + 1) ω, fun i : ℕ ↦ M.eps ((n : ℤ) + 1) i ω)
  let θ : ℝ := 1 - 2 / deltaEps
  have hθ_pos : 0 < θ := sub_pos.mpr ((div_lt_one (by linarith)).mpr hA1.deltaEps_gt_two)
  let q : ℝ := rho ^ θ
  have hq0 : 0 < q := Real.rpow_pos_of_pos hrho0 θ
  have hq1 : q < 1 := Real.rpow_lt_one hrho0.le hrho1 hθ_pos
  let C_cov : ℝ := 10 * betaConst ^ θ * M_eps * M_eps
  have hpair : ∀ (a b i : ℕ), a ≤ b →
      |∫ ω, M.eps ((a : ℤ) + 1) i ω * M.eps ((b : ℤ) + 1) i ω ∂μ| ≤ C_cov * q ^ (b - a) := by
    intro a b i hab
    have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal deltaEps := by
      rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hA1.deltaEps_gt_two.le
    have ha := hM_bd ((a : ℤ) + 1) i; have hb := hM_bd ((b : ℤ) + 1) i
    have hcov_eq : ∫ ω, M.eps ((a : ℤ) + 1) i ω * M.eps ((b : ℤ) + 1) i ω ∂μ =
        cov[M.eps ((a : ℤ) + 1) i, M.eps ((b : ℤ) + 1) i; μ] := by
      rw [covariance_eq_sub (ha.1.mono_exponent h2le) (hb.1.mono_exponent h2le),
        hA1.eps_mean_zero _ i, hA1.eps_mean_zero _ i, zero_mul, sub_zero]; rfl
    rw [hcov_eq]
    exact jointProcess_beta_cov_le hA1 hrho0 hbeta_nn hbeta_bd hA1.deltaEps_gt_two
      (((measurable_pi_apply i).comp measurable_snd).comp
        (measurable_natPastSigma_self Z a)).stronglyMeasurable
      (by rw [Nat.add_sub_of_le hab]; exact (((measurable_pi_apply i).comp measurable_snd).comp
        (measurable_natFutureSigma_self Z b)).stronglyMeasurable) ha.1 hb.1 ha.2 hb.2
  let dnat : ℕ → ℕ → ℕ := fun a b ↦ Int.natAbs ((a : ℤ) - (b : ℤ))
  have hd_le : ∀ (s t i : ℕ),
      |∫ ω, M.eps ((s : ℤ) + 1) i ω * M.eps ((t : ℤ) + 1) i ω ∂μ| ≤ C_cov * q ^ (dnat s t) := by
    intro s t i; rcases le_total s t with hst | hts
    · rw [show dnat s t = t - s by dsimp [dnat]; omega]; exact hpair s t i hst
    · rw [show dnat s t = s - t by dsimp [dnat]; omega]
      simpa only [mul_comm] using hpair t s i hts
  refine ⟨2 * C_cov * (1 - q)⁻¹, by have : 0 < 1 - q := sub_pos.mpr hq1; positivity, fun N T s ↦ ?_⟩
  have hgeom_le : ∀ {S : Finset (Fin T)} {f : Fin T → ℕ} {B : ℕ},
      Set.InjOn f (S : Set (Fin T)) → (∀ t ∈ S, f t < B) → ∑ t ∈ S, q ^ (f t) ≤ (1 - q)⁻¹ := by
    intro S f B hinj hlt; rw [← Finset.sum_image hinj]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_)
      fun _ _ _ ↦ pow_nonneg hq0.le _).trans (geom_sum_le_inv_one_sub hq0.le hq1 B)
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd; exact Finset.mem_range.mpr (hlt t ht)
  have hsum_q : ∑ t : Fin T, q ^ (dnat s.1 t.1) ≤ 2 * (1 - q)⁻¹ := by
    have hsplit : ∑ t : Fin T, q ^ (dnat s.1 t.1) ≤
        (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 ≤ s.1), q ^ (s.1 - t.1)) +
          ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ s.1 ≤ t.1), q ^ (t.1 - s.1) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rcases le_total t.1 s.1 with hts | hst
      · rw [show dnat s.1 t.1 = s.1 - t.1 by dsimp [dnat]; omega,
          ite_eq_left_iff.mpr fun h ↦ absurd hts h]
        exact le_add_of_nonneg_right (by split_ifs <;> positivity)
      · rw [show dnat s.1 t.1 = t.1 - s.1 by dsimp [dnat]; omega,
          ite_eq_left_iff.mpr fun h ↦ absurd hst h]
        exact le_add_of_nonneg_left (by split_ifs <;> positivity)
    have hg1 := hgeom_le (S := Finset.univ.filter (fun t : Fin T ↦ t.1 ≤ s.1))
      (f := fun t ↦ s.1 - t.1) (B := s.1 + 1)
      (fun a ha b hb heq ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        dsimp only at heq; ext; omega)
      (fun t ht ↦ by simp only [Finset.mem_filter] at ht; omega)
    have hg2 := hgeom_le (S := Finset.univ.filter (fun t : Fin T ↦ s.1 ≤ t.1))
      (f := fun t ↦ t.1 - s.1) (B := T)
      (fun a ha b hb heq ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        dsimp only at heq; ext; omega)
      (fun t ht ↦ by simp only [Finset.mem_filter] at ht; omega)
    linarith
  calc ∑ t : Fin T, |∑ i : Fin N,
        ∫ ω, M.eps ((s.1 : ℤ) + 1) i.1 ω * M.eps ((t.1 : ℤ) + 1) i.1 ω ∂μ|
      ≤ ∑ t : Fin T, ∑ _i : Fin N, C_cov * q ^ (dnat s.1 t.1) := Finset.sum_le_sum fun t _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hd_le s.1 t.1 i.1)
    _ = (N : ℝ) * C_cov * ∑ t : Fin T, q ^ (dnat s.1 t.1) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        simp_rw [← mul_assoc]; rw [← Finset.mul_sum]
    _ ≤ (2 * C_cov * (1 - q)⁻¹) * (N : ℝ) :=
        (mul_le_mul_of_nonneg_left hsum_q (by positivity)).trans_eq (by ring)

lemma factor_exp_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) :
    ∃ (c1 M_exp : ℝ), 0 < c1 ∧ 0 ≤ M_exp ∧ ∀ n : ℕ,
      Integrable (fun ω ↦ Real.exp (c1 * vecSqNorm (M.F ((n : ℤ) + 1) ω))) μ ∧
        ∫ ω, Real.exp (c1 * vecSqNorm (M.F ((n : ℤ) + 1) ω)) ∂μ ≤ M_exp := by
  obtain ⟨c1, _, hc1, hF1_int, _⟩ := hA1.subgauss_moments
  let Z := fun (n : ℕ) (ω : Ω) ↦ (M.F ((n : ℤ) + 1) ω, fun i : ℕ ↦ M.eps ((n : ℤ) + 1) i ω)
  let φ : (Fin K → ℝ) × (ℕ → ℝ) → ℝ := fun p ↦ Real.exp (c1 * vecSqNorm p.1)
  have hφ_meas : Measurable φ := by
    dsimp only [φ]; simp_rw [vecSqNorm_apply]
    exact Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum Finset.univ
      fun k _ ↦ ((measurable_pi_apply (X := fun _ : Fin K ↦ ℝ) k).comp measurable_fst).pow_const 2))
  have hF_stat : IsStationaryProcess (fun n ω ↦ φ (Z n ω)) μ :=
    hA1.stationary.comp_measurable hφ_meas
  refine ⟨c1, max (∫ ω, Real.exp (c1 * vecSqNorm (M.F 1 ω)) ∂μ) 0, hc1, le_max_right _ _,
    fun n ↦ ?_⟩
  have h0 : (fun ω ↦ φ (Z 0 ω)) = fun ω ↦ Real.exp (c1 * vecSqNorm (M.F 1 ω)) := by
    ext ω; simp [φ, Z]
  have hn : (fun ω ↦ φ (Z n ω)) = fun ω ↦ Real.exp (c1 * vecSqNorm (M.F ((n : ℤ) + 1) ω)) := by
    ext ω; simp [φ, Z]
  exact ⟨by rw [← hn]; exact (hF_stat.integrable_iff n).mpr (by simpa [h0] using hF1_int),
    by rw [← hn, hF_stat.integral_eq n, h0]; exact le_max_left _ 0⟩

lemma factorMat_frobenius_isBigOProb {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : Filter ι} {T : ι → ℕ} (hT_lim : Tendsto T l atTop)
    {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) :
    IsBigOProb μ l (fun m ω ↦ ‖M.factorMat (T m) ω‖) (fun m ↦ Real.sqrt (T m : ℝ)) := by
  obtain ⟨c1, M_exp, hc1, _, hF_exp⟩ := factor_exp_bound hA1
  refine isBigOProb_of_second_moment (M := c1⁻¹ * M_exp) (by positivity)
    ((hT_lim.eventually_ge_atTop 1).mono fun m hmT ↦ ?_)
  have hT_pos : (0 : ℝ) < (T m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfn : (fun ω ↦ ‖M.factorMat (T m) ω‖ ^ 2) =
      fun ω ↦ ∑ t : Fin (T m), vecSqNorm (M.F ((t.1 : ℤ) + 1) ω) := by
    ext ω; rw [frobenius_norm_sq_eq]; simp [vecSqNorm_apply]
  have hdom : ∀ (t : Fin (T m)) (ω : Ω), vecSqNorm (M.F ((t.1 : ℤ) + 1) ω) ≤
      c1⁻¹ * Real.exp (c1 * vecSqNorm (M.F ((t.1 : ℤ) + 1) ω)) := fun t ω ↦ by
    have := Real.add_one_le_exp (c1 * vecSqNorm (M.F ((t.1 : ℤ) + 1) ω))
    rw [le_inv_mul_iff₀ hc1]; linarith
  have hterm_int : ∀ t : Fin (T m), Integrable (fun ω ↦ vecSqNorm (M.F ((t.1 : ℤ) + 1) ω)) μ :=
    fun t ↦ ((hF_exp t.1).1.const_mul c1⁻¹).mono' (by
      simp_rw [vecSqNorm_apply]
      exact (Finset.measurable_sum _ fun k _ ↦
        ((measurable_pi_apply k).comp (hA1.F_meas _)).pow_const 2).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by
          rw [vecSqNorm_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact hdom t ω)
  refine ⟨Real.sqrt_pos.mpr hT_pos, by rw [hfn]; exact integrable_finsetSum _ fun t _ ↦ hterm_int t,
    ?_⟩
  rw [hfn, integral_finsetSum _ fun t _ ↦ hterm_int t, Real.sq_sqrt hT_pos.le]
  exact (Finset.sum_le_sum fun t _ ↦ (integral_mono (hterm_int t) ((hF_exp t.1).1.const_mul c1⁻¹)
    (hdom t)).trans ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hF_exp t.1).2
    (by positivity)))).trans_eq (by simp [mul_comm])

/-- Sub-Gaussian maximal inequality for true latent factors:
`max_{1 ≤ t ≤ T} ‖F_t‖ = O_P((log T)^{1/2})`. -/
theorem factorMat_max_vecNorm_isBigOProb {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T : ι → ℕ) (hT_lim : Tendsto T l atTop)
    {K : ℕ} (M : ApproxFactorProcess Ω K)
    (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ) (gProj : (Fin K → ℝ) → ℝ → ℝ)
    (deltaEps : ℝ) (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) :
    IsBigOProb μ l
      (fun m ω ↦
        (Finset.univ : Finset (Fin (T m))).fold max 0 fun t ↦ vecNorm (M.F ((t.1 : ℤ) + 1) ω))
      (fun m ↦ Real.sqrt (Real.log (T m : ℝ))) := by
  obtain ⟨c1, M_exp, hc1, _, hF_exp⟩ := factor_exp_bound hA1
  rw [isBigOProb_def]; intro ε hε
  let C : ℝ := Real.sqrt (2 / c1)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (div_pos two_pos hc1)
  have hCsq : c1 * C ^ 2 = 2 := by
    rw [Real.sq_sqrt (div_nonneg zero_le_two hc1.le)]; field_simp [hc1.ne']
  have hM_ev : ∀ᶠ m in l, M_exp / (T m : ℝ) < ε :=
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hT_lim)).eventually
      (gt_mem_nhds hε)
  refine ⟨C, hC_pos, ((hT_lim.eventually_ge_atTop 2).and hM_ev).mono fun m ⟨hmT, hm_bd⟩ ↦ ?_⟩
  have hlog_pos : 0 < Real.log (T m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T m))
  have hsqrt_nn : 0 ≤ Real.sqrt (Real.log (T m : ℝ)) := Real.sqrt_nonneg _
  have hsub : {ω | C * |Real.sqrt (Real.log (T m : ℝ))| <
        |(Finset.univ : Finset (Fin (T m))).fold max 0
          (fun t ↦ vecNorm (M.F ((t.1 : ℤ) + 1) ω))|} ⊆
      ⋃ t : Fin (T m),
        {ω | (T m : ℝ) ^ 2 ≤ Real.exp (c1 * vecSqNorm (M.F ((t.1 : ℤ) + 1) ω))} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq, abs_of_nonneg hsqrt_nn, abs_of_nonneg (fold_max_zero_nonneg _ _)] at hω
    by_contra hn; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hn
    refine not_lt_of_ge ((Finset.fold_max_le _).mpr ⟨by positivity, fun t _ ↦ ?_⟩) hω
    have hlog_lt : c1 * vecSqNorm (M.F ((t.1 : ℤ) + 1) ω) < 2 * Real.log (T m : ℝ) := by
      rw [← Real.log_exp (c1 * vecSqNorm (M.F ((t.1 : ℤ) + 1) ω))]
      simpa [Real.log_pow] using Real.log_lt_log (Real.exp_pos _) (hn t)
    have hsq_lt : vecSqNorm (M.F ((t.1 : ℤ) + 1) ω) ≤ C ^ 2 * Real.log (T m : ℝ) :=
      le_of_mul_le_mul_left (by rw [← mul_assoc, hCsq]; exact hlog_lt.le) hc1
    rw [vecNorm_apply, ← Real.sqrt_sq (mul_nonneg hC_pos.le hsqrt_nn), mul_pow,
      Real.sq_sqrt hlog_pos.le]
    exact Real.sqrt_le_sqrt hsq_lt
  have hT0 : (T m : ℝ) ≠ 0 := by positivity
  have hterm : ∀ t : Fin (T m),
      μ.real {ω | (T m : ℝ) ^ 2 ≤ Real.exp (c1 * vecSqNorm (M.F ((t.1 : ℤ) + 1) ω))} ≤
        M_exp / (T m : ℝ) ^ 2 := fun t ↦ by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦ (Real.exp_pos _).le)
      (hF_exp t.1).1 ((T m : ℝ) ^ 2)).trans (hF_exp t.1).2
  have hunion : μ.real (⋃ t : Fin (T m),
      {ω | (T m : ℝ) ^ 2 ≤ Real.exp (c1 * vecSqNorm (M.F ((t.1 : ℤ) + 1) ω))}) ≤
      M_exp / (T m : ℝ) :=
    (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun t _ ↦ hterm t).trans_eq (by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hT0]))
  exact ((measureReal_mono hsub).trans hunion).trans_lt hm_bd

lemma factor_coord_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (n : ℕ) (k : Fin K) (p : ℝ) (hp : 0 < p) :
    MemLp (fun ω ↦ M.F ((n : ℤ) + 1) ω k) (ENNReal.ofReal p) μ := by
  obtain ⟨c1, M_exp, hc1, _, hF_exp⟩ := factor_exp_bound hA1
  have hmeas : Measurable (fun ω ↦ M.F ((n : ℤ) + 1) ω k) :=
    (measurable_pi_apply k).comp (hA1.F_meas ((n : ℤ) + 1))
  have hle : ∀ ω, Real.exp (c1 * (M.F ((n : ℤ) + 1) ω k) ^ 2) ≤
      Real.exp (c1 * vecSqNorm (M.F ((n : ℤ) + 1) ω)) := fun ω ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by
      rw [vecSqNorm_apply]; exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k))
      hc1.le)
  have hint : Integrable (fun ω ↦ Real.exp (c1 * (M.F ((n : ℤ) + 1) ω k) ^ 2)) μ :=
    (hF_exp n).1.mono'
      (Real.measurable_exp.comp (measurable_const.mul (hmeas.pow_const 2))).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]; exact hle ω)
  exact (memLp_of_exp_sq hmeas hc1 hp hint
    ((integral_mono hint (hF_exp n).1 hle).trans (hF_exp n).2)).1

/-- Population second-moment matrix `E[F_1 F_1ᵀ]` of latent factors. -/
def popFactorSecondMom {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K : ℕ}
    (M : ApproxFactorProcess Ω K) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun j k ↦ ∫ ω, M.F 1 ω j * M.F 1 ω k ∂μ

theorem popFactorSecondMom_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K : ℕ}
    (M : ApproxFactorProcess Ω K) :
    popFactorSecondMom μ M = Matrix.of fun j k ↦ ∫ ω, M.F 1 ω j * M.F 1 ω k ∂μ := (rfl)

lemma popFactorSecondMom_eq_add_outerProd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) :
    popFactorSecondMom μ M = SigmaF + outerProd (fun k ↦ ∫ ω, M.F 1 ω k ∂μ) := by
  ext j k
  have hj : MemLp (fun ω ↦ M.F 1 ω j) 2 μ := by
    simpa using factor_coord_memLp hA1 0 j 2 (by norm_num)
  have hk : MemLp (fun ω ↦ M.F 1 ω k) 2 μ := by
    simpa using factor_coord_memLp hA1 0 k 2 (by norm_num)
  have hcov := hA1.sigmaF_eq j k
  rw [covariance_eq_sub hj hk] at hcov
  simp only [Pi.mul_apply] at hcov
  simp only [popFactorSecondMom_def, Matrix.of_apply, Matrix.add_apply, outerProd_apply]
  linarith

lemma popFactorSecondMom_posDef {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) :
    (popFactorSecondMom μ M).PosDef := by
  rw [popFactorSecondMom_eq_add_outerProd hA1, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA1.sigmaF_posDef.isHermitian.add (by ext j k; simp [outerProd_apply, mul_comm]),
    fun x hx ↦ ?_⟩
  · rw [Matrix.add_mulVec, dotProduct_add]
    have h1 : 0 < star x ⬝ᵥ (SigmaF *ᵥ x) := hA1.sigmaF_posDef.dotProduct_mulVec_pos hx
    have h2 : star x ⬝ᵥ (outerProd (fun k ↦ ∫ ω, M.F 1 ω k ∂μ) *ᵥ x) =
        (∑ k : Fin K, x k * ∫ ω, M.F 1 ω k ∂μ) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, outerProd_apply, Finset.mul_sum, sq,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    linarith [sq_nonneg (∑ k : Fin K, x k * ∫ ω, M.F 1 ω k ∂μ)]

lemma popFactorSecondMom_eq_sigmaF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (hF_mean : ∀ t : ℤ, ∀ k : Fin K, ∫ ω, M.F t ω k ∂μ = 0) :
    popFactorSecondMom μ M = SigmaF := by
  rw [popFactorSecondMom_eq_add_outerProd hA1]
  ext j k; simp [outerProd_apply, hF_mean 1 j]

lemma sampleFactorSecondMom_isBigOProb {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : Filter ι} {T : ι → ℕ} (hT_lim : Tendsto T l atTop)
    {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) :
    IsBigOProb μ l
      (fun m ω ↦ ‖((T m : ℝ)⁻¹) • ((M.factorMat (T m) ω)ᵀ * M.factorMat (T m) ω) -
        popFactorSecondMom μ M‖)
      (fun m ↦ (T m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨rho, betaConst, hrho0, hrho1, hbeta_nn, hbeta_bd⟩ := hA1.beta_mixing
  let SigmaF2 : Matrix (Fin K) (Fin K) ℝ := popFactorSecondMom μ M
  let Z := fun (n : ℕ) (ω : Ω) ↦ (M.F ((n : ℤ) + 1) ω, fun i : ℕ ↦ M.eps ((n : ℤ) + 1) i ω)
  let q : ℝ := rho ^ (1 / 3 : ℝ)
  have hq0 : 0 < q := Real.rpow_pos_of_pos hrho0 _
  have hq1 : q < 1 := Real.rpow_lt_one hrho0.le hrho1 (by norm_num)
  have hentry_var : ∀ j k : Fin K, ∃ Cjk : ℝ, 0 ≤ Cjk ∧ ∀ T₀ : ℕ,
      Integrable (fun ω ↦ (∑ t : Fin T₀,
        (M.F ((t.1 : ℤ) + 1) ω j * M.F ((t.1 : ℤ) + 1) ω k - SigmaF2 j k)) ^ 2) μ ∧
      ∫ ω, (∑ t : Fin T₀,
        (M.F ((t.1 : ℤ) + 1) ω j * M.F ((t.1 : ℤ) + 1) ω k - SigmaF2 j k)) ^ 2 ∂μ ≤
        Cjk * (T₀ : ℝ) := by
    intro j k
    let φ : (Fin K → ℝ) × (ℕ → ℝ) → ℝ := fun p ↦ p.1 j * p.1 k
    let Y : ℕ → Ω → ℝ := fun n ω ↦ φ (Z n ω)
    have hφ_meas : Measurable φ :=
      ((measurable_pi_apply j).comp measurable_fst).mul
        ((measurable_pi_apply k).comp measurable_fst)
    have hY_stat : IsStationaryProcess Y μ := hA1.stationary.comp_measurable hφ_meas
    have : ENNReal.HolderTriple (ENNReal.ofReal 6) (ENNReal.ofReal 6) (ENNReal.ofReal 3) :=
      ⟨by rw [← ENNReal.ofReal_inv_of_pos (by norm_num),
          ← ENNReal.ofReal_inv_of_pos (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; congr 1; norm_num⟩
    have hY0_3 : MemLp (Y 0) (ENNReal.ofReal 3) μ :=
      (factor_coord_memLp hA1 0 j 6 (by norm_num)).fun_mul
        (factor_coord_memLp hA1 0 k 6 (by norm_num))
    have hY0_2 : MemLp (Y 0) 2 μ := hY0_3.mono_exponent
      (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (by norm_num))
    have hY_2 : ∀ n, MemLp (Y n) 2 μ := fun n ↦ (hY_stat.memLp_iff n 2).mpr hY0_2
    have hY_int : ∀ n, ∫ ω, Y n ω ∂μ = SigmaF2 j k := fun n ↦ by
      rw [hY_stat.integral_eq n]
      simp [SigmaF2, popFactorSecondMom_def, Y, φ, Z]
    let M3 : ℝ := (eLpNorm (Y 0) (ENNReal.ofReal 3) μ).toReal
    let C_cov : ℝ := 10 * betaConst ^ (1 / 3 : ℝ) * M3 * M3
    have hcov_bd : ∀ s : ℕ, |cov[Y 0, Y (s + 1); μ]| ≤ C_cov * q ^ (s + 1) := fun s ↦ by
      have hM3_eq : (eLpNorm (Y (s + 1)) (ENNReal.ofReal 3) μ).toReal = M3 :=
        congrArg ENNReal.toReal ((hY_stat.identDistrib_coord (s + 1)).eLpNorm_eq _)
      have hcov := jointProcess_beta_cov_le hA1 hrho0 hbeta_nn hbeta_bd (by norm_num : (2 : ℝ) < 3)
        (hφ_meas.comp (measurable_natPastSigma_self Z 0)).stronglyMeasurable
        (by rw [zero_add]
            exact (hφ_meas.comp (measurable_natFutureSigma_self Z (s + 1))).stronglyMeasurable)
        hY0_3 ((hY_stat.memLp_iff (s + 1) _).mpr hY0_3) le_rfl hM3_eq.le
      rwa [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] at hcov
    refine ⟨Var[Y 0; μ] + 2 * C_cov * (1 - q)⁻¹, add_nonneg (variance_nonneg _ _)
      (by have : 0 < 1 - q := sub_pos.mpr hq1; positivity), fun T₀ ↦ ?_⟩
    have hsum_mem : MemLp (fun ω ↦ ∑ t ∈ Finset.range T₀, Y t ω) 2 μ := by
      rw [show (fun ω ↦ ∑ t ∈ Finset.range T₀, Y t ω) = ∑ t ∈ Finset.range T₀, Y t by ext ω; simp]
      exact Finset.sum_induction Y (fun g ↦ MemLp g 2 μ) (fun _ _ ha hb ↦ ha.add hb)
        MemLp.zero fun t _ ↦ hY_2 t
    have hdiff_mem : MemLp (fun ω ↦ ∑ t : Fin T₀, (Y t.1 ω - SigmaF2 j k)) 2 μ := by
      rw [show (fun ω ↦ ∑ t : Fin T₀, (Y t.1 ω - SigmaF2 j k)) =
          fun ω ↦ (∑ t ∈ Finset.range T₀, Y t ω) - (T₀ : ℝ) * SigmaF2 j k by
        ext ω; rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun t ↦ Y t ω) T₀]; simp]
      exact hsum_mem.sub (memLp_const _)
    refine ⟨(memLp_two_iff_integrable_sq hdiff_mem.aestronglyMeasurable).mp hdiff_mem, ?_⟩
    have hmean_sum : ∫ ω, (∑ t ∈ Finset.range T₀, Y t ω) ∂μ = (T₀ : ℝ) * SigmaF2 j k := by
      rw [integral_finsetSum _ fun t _ ↦ (hY_2 t).integrable one_le_two]; simp [hY_int]
    have hvar_eq : ∫ ω, (∑ t : Fin T₀, (Y t.1 ω - SigmaF2 j k)) ^ 2 ∂μ =
        Var[fun ω ↦ ∑ t ∈ Finset.range T₀, Y t ω; μ] := by
      rw [variance_eq_integral hsum_mem.aemeasurable, hmean_sum]
      exact integral_congr_ae (.of_forall fun ω ↦ by
        simp [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun t ↦ Y t ω) T₀])
    rw [hvar_eq,
      PaperLib.ProbabilityTheory.IsStationaryProcess.variance_sum_range_eq hY_stat hY0_2 T₀]
    have hfejer_le : ∑ s ∈ Finset.range T₀, ((T₀ - (s + 1) : ℕ) : ℝ) * cov[Y 0, Y (s + 1); μ] ≤
        (T₀ : ℝ) * C_cov * (1 - q)⁻¹ :=
      calc ∑ s ∈ Finset.range T₀, ((T₀ - (s + 1) : ℕ) : ℝ) * cov[Y 0, Y (s + 1); μ]
          ≤ ∑ s ∈ Finset.range T₀, (T₀ : ℝ) * (C_cov * q ^ (s + 1)) :=
            Finset.sum_le_sum fun s _ ↦ (le_abs_self _).trans (by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _)) (hcov_bd s) (abs_nonneg _)
                (Nat.cast_nonneg _))
        _ ≤ (T₀ : ℝ) * C_cov * ∑ s ∈ Finset.range T₀, q ^ s := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by positivity)
            rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq0.le _) hq1.le
        _ ≤ (T₀ : ℝ) * C_cov * (1 - q)⁻¹ := by gcongr; exact geom_sum_le_inv_one_sub hq0.le hq1 T₀
    linarith
  choose Cmat hCmat_nn hCmat_bd using hentry_var
  let Ctot : ℝ := ∑ j : Fin K, ∑ k : Fin K, Cmat j k
  refine isBigOProb_of_second_moment (M := Ctot)
    (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hCmat_nn j k)
    ((hT_lim.eventually_ge_atTop 1).mono fun m hmT ↦ ?_)
  have hT_pos : (0 : ℝ) < (T m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm_eq : (fun ω ↦
      ‖((T m : ℝ)⁻¹) • ((M.factorMat (T m) ω)ᵀ * M.factorMat (T m) ω) - SigmaF2‖ ^ 2) =
      fun ω ↦ (T m : ℝ)⁻¹ ^ 2 * ∑ j : Fin K, ∑ k : Fin K,
        (∑ t : Fin (T m),
          (M.F ((t.1 : ℤ) + 1) ω j * M.F ((t.1 : ℤ) + 1) ω k - SigmaF2 j k)) ^ 2 := by
    ext ω; rw [frobenius_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hent : (((T m : ℝ)⁻¹) • ((M.factorMat (T m) ω)ᵀ * M.factorMat (T m) ω) - SigmaF2) j k =
        (T m : ℝ)⁻¹ * ∑ t : Fin (T m),
          (M.F ((t.1 : ℤ) + 1) ω j * M.F ((t.1 : ℤ) + 1) ω k - SigmaF2 j k) := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        ApproxFactorProcess.factorMat_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_sub]
      rw [← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul]
    rw [hent, mul_pow]
  have hsum_eq : (∫ ω, ∑ j : Fin K, ∑ k : Fin K,
      (∑ t : Fin (T m),
        (M.F ((t.1 : ℤ) + 1) ω j * M.F ((t.1 : ℤ) + 1) ω k - SigmaF2 j k)) ^ 2 ∂μ) =
      ∑ j : Fin K, ∑ k : Fin K, ∫ ω, (∑ t : Fin (T m),
        (M.F ((t.1 : ℤ) + 1) ω j * M.F ((t.1 : ℤ) + 1) ω k - SigmaF2 j k)) ^ 2 ∂μ := by
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ (hCmat_bd j k (T m)).1]
    exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ (hCmat_bd j k (T m)).1
  have hpow : ((T m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (T m : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast ((T m : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hT_pos.le]
    norm_num; exact Real.rpow_neg_one (T m : ℝ)
  refine ⟨Real.rpow_pos_of_pos hT_pos _,
    by rw [hnorm_eq]; exact (integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ (hCmat_bd j k (T m)).1).const_mul _, ?_⟩
  rw [hnorm_eq, integral_const_mul, hsum_eq, hpow]
  have hsum_bd : ∑ j : Fin K, ∑ k : Fin K, ∫ ω, (∑ t : Fin (T m),
      (M.F ((t.1 : ℤ) + 1) ω j * M.F ((t.1 : ℤ) + 1) ω k - SigmaF2 j k)) ^ 2 ∂μ ≤
      Ctot * (T m : ℝ) :=
    (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ (hCmat_bd j k (T m)).2).trans_eq
      (by simp only [Ctot, Finset.sum_mul])
  exact (mul_le_mul_of_nonneg_left hsum_bd (sq_nonneg _)).trans_eq (by field_simp [hT_pos.ne'])

lemma sampleFactorCov_isBigOProb {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : Filter ι} {T : ι → ℕ} (hT_lim : Tendsto T l atTop)
    {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (hF_mean : ∀ t : ℤ, ∀ k : Fin K, ∫ ω, M.F t ω k ∂μ = 0) :
    IsBigOProb μ l
      (fun m ω ↦ ‖((T m : ℝ)⁻¹) • ((M.factorMat (T m) ω)ᵀ * M.factorMat (T m) ω) - SigmaF‖)
      (fun m ↦ (T m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  simpa only [popFactorSecondMom_eq_sigmaF hA1 hF_mean] using
    sampleFactorSecondMom_isBigOProb hT_lim hA1

end MixingAndMoments

/-! ### 2. Gram Decomposition and Repaired Lemma A.1 (`lemmaA1_repaired`) -/

section LemmaA1

open scoped Matrix.Norms.Frobenius

/-- Sample loading matrix `Λ ∈ ℝ^{N × K}` with rows `loadings i`. -/
def loadingMat {K : ℕ} (loadings : ℕ → Fin K → ℝ) (N : ℕ) :
    Matrix (Fin N) (Fin K) ℝ := Matrix.of fun i k ↦ loadings i.1 k

theorem loadingMat_def {K : ℕ} (loadings : ℕ → Fin K → ℝ) (N : ℕ) :
    loadingMat loadings N = Matrix.of fun i k ↦ loadings i.1 k := (rfl)

@[simp]
lemma loadingMat_apply {K : ℕ} (loadings : ℕ → Fin K → ℝ) (N : ℕ) (i : Fin N) (k : Fin K) :
    loadingMat loadings N i k = loadings i.1 k := (rfl)

/-- Sample idiosyncratic error matrix `ε ∈ ℝ^{T × N}` with entries `ε_{t+1, i}`. -/
def epsMat {Ω : Type*} {K : ℕ} (M : ApproxFactorProcess Ω K) (N T : ℕ) (ω : Ω) :
    Matrix (Fin T) (Fin N) ℝ := Matrix.of fun t i ↦ M.eps ((t.1 : ℤ) + 1) i.1 ω

theorem epsMat_def {Ω : Type*} {K : ℕ} (M : ApproxFactorProcess Ω K) (N T : ℕ) (ω : Ω) :
    epsMat M N T ω = Matrix.of fun t i ↦ M.eps ((t.1 : ℤ) + 1) i.1 ω := (rfl)

@[simp]
lemma epsMat_apply {Ω : Type*} {K : ℕ} (M : ApproxFactorProcess Ω K) (N T : ℕ) (ω : Ω)
    (t : Fin T) (i : Fin N) :
    epsMat M N T ω t i = M.eps ((t.1 : ℤ) + 1) i.1 ω := (rfl)

/-- Population error cross-covariance matrix `E[ε εᵀ] ∈ ℝ^{T × T}`. -/
def epsCovMat {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K : ℕ}
    (M : ApproxFactorProcess Ω K) (N T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun s t ↦
    ∑ i : Fin N, ∫ ω, M.eps ((s.1 : ℤ) + 1) i.1 ω * M.eps ((t.1 : ℤ) + 1) i.1 ω ∂μ

theorem epsCovMat_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K : ℕ}
    (M : ApproxFactorProcess Ω K) (N T : ℕ) :
    epsCovMat μ M N T = Matrix.of fun s t ↦
      ∑ i : Fin N, ∫ ω, M.eps ((s.1 : ℤ) + 1) i.1 ω * M.eps ((t.1 : ℤ) + 1) i.1 ω ∂μ := (rfl)

@[simp]
lemma epsCovMat_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K : ℕ}
    (M : ApproxFactorProcess Ω K) (N T : ℕ) (s t : Fin T) :
    epsCovMat μ M N T s t =
      ∑ i : Fin N, ∫ ω, M.eps ((s.1 : ℤ) + 1) i.1 ω * M.eps ((t.1 : ℤ) + 1) i.1 ω ∂μ := (rfl)

/-- Signal Gram matrix `Ω_1 / T = T⁻¹ F Σ_{Λ,N} Fᵀ`. -/
def omega1Mat {Ω : Type*} {K : ℕ} (M : ApproxFactorProcess Ω K) (N T : ℕ) (ω : Ω) :
    Matrix (Fin T) (Fin T) ℝ :=
  ((T : ℝ)⁻¹) • (M.factorMat T ω * sampleLoadingsCov M.loadings N * (M.factorMat T ω)ᵀ)

theorem omega1Mat_def {Ω : Type*} {K : ℕ} (M : ApproxFactorProcess Ω K) (N T : ℕ) (ω : Ω) :
    omega1Mat M N T ω =
      ((T : ℝ)⁻¹) • (M.factorMat T ω * sampleLoadingsCov M.loadings N * (M.factorMat T ω)ᵀ) :=
  (rfl)

/-- Normalized factor-loading matrix `B = T^{-1/2} F Σ_{Λ,N}^{1/2} ∈ ℝ^{T × K}`. -/
def bNormMat {Ω : Type*} {K : ℕ} (M : ApproxFactorProcess Ω K) (N T : ℕ) (ω : Ω) :
    Matrix (Fin T) (Fin K) ℝ :=
  ((Real.sqrt (T : ℝ))⁻¹) •
    (M.factorMat T ω * Matrix.covSqrt (sampleLoadingsCov M.loadings N))

theorem bNormMat_def {Ω : Type*} {K : ℕ} (M : ApproxFactorProcess Ω K) (N T : ℕ) (ω : Ω) :
    bNormMat M N T ω =
      ((Real.sqrt (T : ℝ))⁻¹) •
        (M.factorMat T ω * Matrix.covSqrt (sampleLoadingsCov M.loadings N)) := (rfl)

lemma obs_eq_factorMat_mul_loadingMat_add_epsMat {Ω : Type*} {K : ℕ}
    (M : ApproxFactorProcess Ω K) (N T : ℕ) (ω : Ω) :
    M.obs N T ω = M.factorMat T ω * (loadingMat M.loadings N)ᵀ + epsMat M N T ω := by
  ext t i; simp [ApproxFactorProcess.obs_apply, Matrix.mul_apply, loadingMat, epsMat, mul_comm]

lemma loadingMat_transpose_mul_self {K : ℕ} (loadings : ℕ → Fin K → ℝ) (N : ℕ) :
    ((N : ℝ)⁻¹) • ((loadingMat loadings N)ᵀ * loadingMat loadings N) =
      sampleLoadingsCov loadings N := by
  ext j k; simp [sampleLoadingsCov_def, Matrix.mul_apply, Matrix.sum_apply, loadingMat]

lemma omega1Mat_eq_bNormMat_mul_transpose {Ω : Type*} {K : ℕ}
    (M : ApproxFactorProcess Ω K) (N T : ℕ) (ω : Ω) :
    omega1Mat M N T ω = bNormMat M N T ω * (bNormMat M N T ω)ᵀ := by
  have hsqrt : (Real.sqrt (T : ℝ))⁻¹ * (Real.sqrt (T : ℝ))⁻¹ = (T : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg T)]
  have hSt : (Matrix.covSqrt (sampleLoadingsCov M.loadings N))ᵀ =
      Matrix.covSqrt (sampleLoadingsCov M.loadings N) := (Matrix.isSymm_covSqrt _).eq
  have hSS := (posSemidef_sampleLoadingsCov M.loadings N).covSqrt_mul_self
  dsimp only [bNormMat, omega1Mat]
  rw [Matrix.transpose_smul, Matrix.transpose_mul, hSt, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hsqrt]
  congr 1; nth_rw 1 [← hSS]; simp only [Matrix.mul_assoc]

lemma omega1Mat_posSemidef {Ω : Type*} {K : ℕ}
    (M : ApproxFactorProcess Ω K) (N T : ℕ) (ω : Ω) : (omega1Mat M N T ω).PosSemidef := by
  rw [omega1Mat_eq_bNormMat_mul_transpose]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (bNormMat M N T ω)ᵀ

lemma bNormMat_transpose_mul_self {Ω : Type*} {K : ℕ}
    (M : ApproxFactorProcess Ω K) {N T : ℕ} (ω : Ω) :
    (bNormMat M N T ω)ᵀ * bNormMat M N T ω =
      Matrix.covSqrt (sampleLoadingsCov M.loadings N) *
        (((T : ℝ)⁻¹) • ((M.factorMat T ω)ᵀ * M.factorMat T ω)) *
        Matrix.covSqrt (sampleLoadingsCov M.loadings N) := by
  have hsqrt : (Real.sqrt (T : ℝ))⁻¹ * (Real.sqrt (T : ℝ))⁻¹ = (T : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg T)]
  have hSt : (Matrix.covSqrt (sampleLoadingsCov M.loadings N))ᵀ =
      Matrix.covSqrt (sampleLoadingsCov M.loadings N) := (Matrix.isSymm_covSqrt _).eq
  dsimp only [bNormMat]
  rw [Matrix.transpose_smul, Matrix.transpose_mul, hSt, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hsqrt, Matrix.mul_smul, Matrix.smul_mul]
  congr 1; simp only [Matrix.mul_assoc]

lemma pcaSampleGram_sub_omega1Mat_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K : ℕ} (M : ApproxFactorProcess Ω K) (N T : ℕ) (ω : Ω) :
    let F := M.factorMat T ω; let Λ := loadingMat M.loadings N; let E := epsMat M N T ω
    let Ω₂ := (((T : ℝ) * (N : ℝ))⁻¹) • (F * Λᵀ * Eᵀ)
    let Ω₄ := (((T : ℝ) * (N : ℝ))⁻¹) • (E * Eᵀ - epsCovMat μ M N T)
    let Ω₅ := (((T : ℝ) * (N : ℝ))⁻¹) • epsCovMat μ M N T
    pcaSampleGram (M.obs N T ω) - omega1Mat M N T ω = Ω₂ + Ω₂ᵀ + Ω₄ + Ω₅ := by
  intro F Λ E Ω₂ Ω₄ Ω₅
  have hΩ₁ : (((T : ℝ) * (N : ℝ))⁻¹) • (F * (Λᵀ * Λ) * Fᵀ) = omega1Mat M N T ω := by
    rw [mul_inv, ← smul_smul]; dsimp only [omega1Mat]; congr 1
    calc (N : ℝ)⁻¹ • (F * (Λᵀ * Λ) * Fᵀ) = F * ((N : ℝ)⁻¹ • (Λᵀ * Λ)) * Fᵀ := by
          simp only [Matrix.smul_mul, Matrix.mul_smul]
      _ = F * sampleLoadingsCov M.loadings N * Fᵀ := by rw [loadingMat_transpose_mul_self]
  have hΩ₃ : Ω₂ᵀ = (((T : ℝ) * (N : ℝ))⁻¹) • (E * Λ * Fᵀ) := by
    dsimp only [Ω₂]
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [pcaSampleGram_def, obs_eq_factorMat_mul_loadingMat_add_epsMat M N T ω,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have hexp : (F * Λᵀ * (Λ * Fᵀ) + F * Λᵀ * Eᵀ) + (E * (Λ * Fᵀ) + E * Eᵀ) =
      F * (Λᵀ * Λ) * Fᵀ + F * Λᵀ * Eᵀ + E * Λ * Fᵀ +
        ((E * Eᵀ - epsCovMat μ M N T) + epsCovMat μ M N T) := by
    simp only [Matrix.mul_assoc, sub_add_cancel]; abel
  rw [hexp, smul_add, smul_add, smul_add, smul_add, hΩ₁, ← hΩ₃]
  dsimp only [Ω₂, Ω₄, Ω₅]; abel

lemma lam_eps_frobenius_isBigOProb {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : Filter ι} {T N : ι → ℕ}
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop)
    {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) :
    IsBigOProb μ l
      (fun m ω ↦ ‖(loadingMat M.loadings (N m))ᵀ * (epsMat M (N m) (T m) ω)ᵀ‖)
      (fun m ↦ Real.sqrt ((T m : ℝ) * (N m : ℝ))) := by
  obtain ⟨c2, hc2, hlam_eps⟩ := hA1.lam_eps_moment
  refine isBigOProb_of_second_moment (M := c2 ^ (2 / deltaEps)) (by positivity)
    (((hT_lim.eventually_ge_atTop 1).and (hN_lim.eventually_ge_atTop 1)).mono
      fun m ⟨hmT, hmN⟩ ↦ ?_)
  have hT_pos : (0 : ℝ) < (T m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (by omega)
  let v : Fin (T m) → Ω → ℝ := fun t ω ↦ vecNorm fun k : Fin K ↦
    ∑ i : Fin (N m), M.loadings i.1 k * M.eps ((t.1 : ℤ) + 1) i.1 ω
  have hv_meas : ∀ t, Measurable (v t) := fun t ↦ by
    dsimp only [v]; simp_rw [vecNorm_apply, vecSqNorm_apply]
    exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun k _ ↦
      ((Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hA1.eps_meas _ _)).pow_const 2))
  have hv_sq : ∀ t : Fin (T m), Integrable (fun ω ↦ (v t ω) ^ 2) μ ∧
      ∫ ω, (v t ω) ^ 2 ∂μ ≤ c2 ^ (2 / deltaEps) * (N m : ℝ) := fun t ↦ by
    obtain ⟨hInt, hbd⟩ := hlam_eps (N m) (T m) t
    have heq : (fun ω ↦ |v t ω| ^ deltaEps) = fun ω ↦ (v t ω) ^ deltaEps := by
      ext ω; rw [abs_of_nonneg (vecNorm_nonneg _)]
    exact sq_integral_le_of_deltaEps_rpow hA1.deltaEps_gt_two hc2.le hN_pos
      (hv_meas t).aestronglyMeasurable (heq ▸ hInt) (by simpa only [heq] using hbd)
  have hnorm_eq : (fun ω ↦ ‖(loadingMat M.loadings (N m))ᵀ * (epsMat M (N m) (T m) ω)ᵀ‖ ^ 2) =
      fun ω ↦ ∑ t : Fin (T m), (v t ω) ^ 2 := by
    ext ω; rw [frobenius_norm_sq_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [v, vecNorm_apply, vecSqNorm_apply,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Matrix.mul_apply, loadingMat, epsMat]
  refine ⟨Real.sqrt_pos.mpr (mul_pos hT_pos hN_pos),
    by rw [hnorm_eq]; exact integrable_finsetSum _ fun t _ ↦ (hv_sq t).1, ?_⟩
  rw [hnorm_eq, integral_finsetSum _ fun t _ ↦ (hv_sq t).1,
    Real.sq_sqrt (mul_pos hT_pos hN_pos).le]
  exact (Finset.sum_le_sum fun t _ ↦ (hv_sq t).2).trans_eq (by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)

lemma omega2_frobenius_isBigOProb {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : Filter ι} {T N : ι → ℕ}
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop)
    {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) :
    IsBigOProb μ l
      (fun m ω ↦ ‖(((T m : ℝ) * (N m : ℝ))⁻¹) •
        (M.factorMat (T m) ω * (loadingMat M.loadings (N m))ᵀ * (epsMat M (N m) (T m) ω)ᵀ)‖)
      (fun m ↦ (N m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hprod := isBigOProb_mul_det (fun m ↦ ((T m : ℝ) * (N m : ℝ))⁻¹)
    (isBigOProb_mul (factorMat_frobenius_isBigOProb hT_lim hA1)
      (lam_eps_frobenius_isBigOProb hT_lim hN_lim hA1))
  refine isBigOProb_of_rate_nonneg_le one_pos ?_
    (isBigOProb_of_nonneg_le (.of_forall fun m ω ↦ ⟨norm_nonneg _, ?_⟩) hprod)
  · refine ((hT_lim.eventually_ge_atTop 1).and (hN_lim.eventually_ge_atTop 1)).mono
      fun m ⟨hmT, hmN⟩ ↦ ⟨by positivity, ?_⟩
    have hT_pos : (0 : ℝ) < (T m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [one_mul, Real.sqrt_mul hT_pos.le, Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow]
    have hT_sq : Real.sqrt (T m : ℝ) * Real.sqrt (T m : ℝ) = (T m : ℝ) :=
      Real.mul_self_sqrt hT_pos.le
    have hN_sq : Real.sqrt (N m : ℝ) * Real.sqrt (N m : ℝ) = (N m : ℝ) :=
      Real.mul_self_sqrt hN_pos.le
    refine (calc ((T m : ℝ) * (N m : ℝ))⁻¹ *
          (Real.sqrt (T m : ℝ) * (Real.sqrt (T m : ℝ) * Real.sqrt (N m : ℝ)))
        = (T m : ℝ)⁻¹ * (Real.sqrt (T m : ℝ) * Real.sqrt (T m : ℝ)) *
            ((N m : ℝ)⁻¹ * Real.sqrt (N m : ℝ)) := by rw [mul_inv]; ring
      _ = (N m : ℝ)⁻¹ * Real.sqrt (N m : ℝ) := by rw [hT_sq, inv_mul_cancel₀ hT_pos.ne', one_mul]
      _ = (Real.sqrt (N m : ℝ))⁻¹ := by
            nth_rw 1 [← hN_sq]; rw [mul_inv, mul_assoc,
              inv_mul_cancel₀ (Real.sqrt_pos.mpr hN_pos).ne', mul_one]).le
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), Matrix.mul_assoc]
    exact mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (by positivity)

lemma omega4_frobenius_isBigOProb {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : Filter ι} {T N : ι → ℕ}
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop)
    {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) :
    IsBigOProb μ l
      (fun m ω ↦ ‖(((T m : ℝ) * (N m : ℝ))⁻¹) •
        (epsMat M (N m) (T m) ω * (epsMat M (N m) (T m) ω)ᵀ - epsCovMat μ M (N m) (T m))‖)
      (fun m ↦ (N m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨c2, hc2, hquad⟩ := hA1.eps_quad_moment
  refine isBigOProb_of_second_moment (M := c2 ^ (2 / deltaEps)) (by positivity)
    (((hT_lim.eventually_ge_atTop 1).and (hN_lim.eventually_ge_atTop 1)).mono
      fun m ⟨hmT, hmN⟩ ↦ ?_)
  have hT_pos : (0 : ℝ) < (T m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (by omega)
  let f : Fin (T m) → Fin (T m) → Ω → ℝ := fun s t ω ↦
    ∑ i : Fin (N m), (M.eps ((s.1 : ℤ) + 1) i.1 ω * M.eps ((t.1 : ℤ) + 1) i.1 ω -
      ∫ ω', M.eps ((s.1 : ℤ) + 1) i.1 ω' * M.eps ((t.1 : ℤ) + 1) i.1 ω' ∂μ)
  have hf_meas : ∀ s t, Measurable (f s t) := fun s t ↦
    Finset.measurable_sum _ fun i _ ↦ ((hA1.eps_meas _ _).mul (hA1.eps_meas _ _)).sub_const _
  have hf_sq : ∀ s t : Fin (T m), Integrable (fun ω ↦ (f s t ω) ^ 2) μ ∧
      ∫ ω, (f s t ω) ^ 2 ∂μ ≤ c2 ^ (2 / deltaEps) * (N m : ℝ) := fun s t ↦
    sq_integral_le_of_deltaEps_rpow hA1.deltaEps_gt_two hc2.le hN_pos
      (hf_meas s t).aestronglyMeasurable (hquad (N m) (T m) s t).1 (hquad (N m) (T m) s t).2
  have hnorm_eq : (fun ω ↦ ‖(((T m : ℝ) * (N m : ℝ))⁻¹) •
      (epsMat M (N m) (T m) ω * (epsMat M (N m) (T m) ω)ᵀ - epsCovMat μ M (N m) (T m))‖ ^ 2) =
      fun ω ↦ ((T m : ℝ) * (N m : ℝ))⁻¹ ^ 2 * ∑ s : Fin (T m), ∑ t : Fin (T m),
        (f s t ω) ^ 2 := by
    ext ω; rw [frobenius_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [f, epsMat, epsCovMat, Matrix.mul_apply, Finset.sum_sub_distrib, mul_pow]
  have hpow : ((N m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (N m : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast ((N m : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hN_pos.le]
    norm_num; exact Real.rpow_neg_one (N m : ℝ)
  refine ⟨Real.rpow_pos_of_pos hN_pos _,
    by rw [hnorm_eq]; exact (integrable_finsetSum _ fun s _ ↦
      integrable_finsetSum _ fun t _ ↦ (hf_sq s t).1).const_mul _, ?_⟩
  rw [hnorm_eq, integral_const_mul,
    integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ (hf_sq s t).1, hpow]
  have hsum_bd : ∑ s : Fin (T m), ∫ ω, ∑ t : Fin (T m), (f s t ω) ^ 2 ∂μ ≤
      (T m : ℝ) ^ 2 * (c2 ^ (2 / deltaEps) * (N m : ℝ)) :=
    calc ∑ s : Fin (T m), ∫ ω, ∑ t : Fin (T m), (f s t ω) ^ 2 ∂μ
        = ∑ s : Fin (T m), ∑ t : Fin (T m), ∫ ω, (f s t ω) ^ 2 ∂μ :=
          Finset.sum_congr rfl fun s _ ↦ integral_finsetSum _ fun t _ ↦ (hf_sq s t).1
      _ ≤ ∑ _s : Fin (T m), ∑ _t : Fin (T m), c2 ^ (2 / deltaEps) * (N m : ℝ) :=
          Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ (hf_sq s t).2
      _ = (T m : ℝ) ^ 2 * (c2 ^ (2 / deltaEps) * (N m : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  exact (mul_le_mul_of_nonneg_left hsum_bd (sq_nonneg _)).trans_eq
    (by field_simp [hT_pos.ne', hN_pos.ne'])

lemma gram_sub_omega1_isBigOProb {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : Filter ι} {T N : ι → ℕ}
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop)
    {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) :
    IsBigOProb μ l
      (fun m ω ↦ Matrix.spectralNorm (pcaSampleGram (M.obs (N m) (T m) ω) -
        omega1Mat M (N m) (T m) ω))
      (fun m ↦ (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) +
        (T m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let rA1 : ι → ℝ := fun m ↦
    (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) + (T m : ℝ) ^ (-(1 / 2 : ℝ))
  have hd_pos : 0 < deltaEps := lt_trans two_pos hA1.deltaEps_gt_two
  have hrN_le : ∀ᶠ m in l, 0 ≤ (N m : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      (N m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 * rA1 m :=
    (hT_lim.eventually_ge_atTop 1).mono fun m hmT ↦ ⟨by positivity, by
      have hTr := Real.one_le_rpow (by exact_mod_cast hmT : (1 : ℝ) ≤ T m)
        (one_div_nonneg.mpr hd_pos.le)
      rw [one_mul]
      exact (le_mul_of_one_le_left (by positivity) hTr).trans
        (le_add_of_nonneg_right (by positivity))⟩
  have hrT_le : ∀ᶠ m in l, 0 ≤ (T m : ℝ)⁻¹ ∧ (T m : ℝ)⁻¹ ≤ 1 * rA1 m :=
    (hT_lim.eventually_ge_atTop 1).mono fun m hmT ↦ ⟨by positivity, by
      rw [one_mul, ← Real.rpow_neg_one]
      exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hmT) (by norm_num)).trans
        (le_add_of_nonneg_left (by positivity))⟩
  obtain ⟨C5, hC5_nn, hC5_bd⟩ := eps_cov_rowSum_bound hA1
  have h5_raw : IsBigOProb μ l
      (fun m _ ↦ Matrix.spectralNorm ((((T m : ℝ) * (N m : ℝ))⁻¹) • epsCovMat μ M (N m) (T m)))
      (fun m ↦ (T m : ℝ)⁻¹) :=
    isBigOProb_of_det_le hC5_nn (((hT_lim.eventually_ge_atTop 1).and
      (hN_lim.eventually_ge_atTop 1)).mono fun m ⟨hmT, hmN⟩ _ ↦ by
        have hT_pos : (0 : ℝ) < (T m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hN_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hnorm : Matrix.spectralNorm ((((T m : ℝ) * (N m : ℝ))⁻¹) •
            epsCovMat μ M (N m) (T m)) ≤ C5 * (T m : ℝ)⁻¹ := by
          refine schur_spectralNorm_le (by ext s t; simp [epsCovMat, mul_comm]) (by positivity)
            fun s ↦ ?_
          calc ∑ t : Fin (T m), |((((T m : ℝ) * (N m : ℝ))⁻¹) • epsCovMat μ M (N m) (T m)) s t|
              = ((T m : ℝ) * (N m : ℝ))⁻¹ * ∑ t : Fin (T m), |epsCovMat μ M (N m) (T m) s t| := by
                simp only [Matrix.smul_apply, smul_eq_mul, abs_mul,
                  abs_of_nonneg (by positivity : 0 ≤ ((T m : ℝ) * (N m : ℝ))⁻¹), Finset.mul_sum]
            _ ≤ ((T m : ℝ) * (N m : ℝ))⁻¹ * (C5 * (N m : ℝ)) :=
                mul_le_mul_of_nonneg_left (hC5_bd (N m) (T m) s) (by positivity)
            _ = C5 * (T m : ℝ)⁻¹ := by field_simp [hT_pos.ne', hN_pos.ne']
        rwa [abs_of_nonneg (Matrix.spectralNorm_nonneg _),
          abs_of_nonneg (inv_nonneg.mpr hT_pos.le)])
  have h2 := isBigOProb_of_rate_nonneg_le one_pos hrN_le (isBigOProb_const_mul 2
    (isBigOProb_of_nonneg_le (.of_forall fun _ _ ↦ ⟨Matrix.spectralNorm_nonneg _,
      Matrix.spectralNorm_le_frobenius_norm _⟩) (omega2_frobenius_isBigOProb hT_lim hN_lim hA1)))
  have h4 := isBigOProb_of_rate_nonneg_le one_pos hrN_le
    (isBigOProb_of_nonneg_le (.of_forall fun _ _ ↦ ⟨Matrix.spectralNorm_nonneg _,
      Matrix.spectralNorm_le_frobenius_norm _⟩) (omega4_frobenius_isBigOProb hT_lim hN_lim hA1))
  have h5 := isBigOProb_of_rate_nonneg_le one_pos hrT_le h5_raw
  refine isBigOProb_of_nonneg_le (.of_forall fun m ω ↦ ⟨Matrix.spectralNorm_nonneg _, ?_⟩)
    (isBigOProb_add_same (isBigOProb_add_same h2 h4) h5)
  let Ω₂ := (((T m : ℝ) * (N m : ℝ))⁻¹) •
    (M.factorMat (T m) ω * (loadingMat M.loadings (N m))ᵀ * (epsMat M (N m) (T m) ω)ᵀ)
  let Ω₄ := (((T m : ℝ) * (N m : ℝ))⁻¹) •
    (epsMat M (N m) (T m) ω * (epsMat M (N m) (T m) ω)ᵀ - epsCovMat μ M (N m) (T m))
  let Ω₅ := (((T m : ℝ) * (N m : ℝ))⁻¹) • epsCovMat μ M (N m) (T m)
  rw [pcaSampleGram_sub_omega1Mat_eq μ M (N m) (T m) ω]
  calc Matrix.spectralNorm (Ω₂ + Ω₂ᵀ + Ω₄ + Ω₅)
      ≤ Matrix.spectralNorm (Ω₂ + Ω₂ᵀ + Ω₄) + Matrix.spectralNorm Ω₅ :=
        Matrix.spectralNorm_add_le _ _
    _ ≤ (Matrix.spectralNorm (Ω₂ + Ω₂ᵀ) + Matrix.spectralNorm Ω₄) + Matrix.spectralNorm Ω₅ :=
        add_le_add (Matrix.spectralNorm_add_le _ _) le_rfl
    _ ≤ ((Matrix.spectralNorm Ω₂ + Matrix.spectralNorm Ω₂ᵀ) + Matrix.spectralNorm Ω₄) +
        Matrix.spectralNorm Ω₅ :=
        add_le_add (add_le_add (Matrix.spectralNorm_add_le _ _) le_rfl) le_rfl
    _ = 2 * Matrix.spectralNorm Ω₂ + Matrix.spectralNorm Ω₄ + Matrix.spectralNorm Ω₅ := by
        rw [Matrix.spectralNorm_transpose]; ring

lemma covSqrt_sampleLoadingsCov_sub_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) :
    ∃ C_S : ℝ, 0 ≤ C_S ∧ ∀ N₀ : ℕ, 1 ≤ N₀ →
      ‖Matrix.covSqrt (sampleLoadingsCov M.loadings N₀) - Matrix.covSqrt SigmaL‖ ≤
        C_S * (N₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨lamConst, _, hlam_bd⟩ := hA1.lam_rate
  obtain ⟨cDK, hcDK, hDK⟩ := dalekii_krein_covSqrt hA1.sigmaL_posDef
  refine ⟨cDK * Real.sqrt K * lamConst, by positivity, fun N₀ hN₀ ↦ ?_⟩
  calc ‖Matrix.covSqrt (sampleLoadingsCov M.loadings N₀) - Matrix.covSqrt SigmaL‖
      ≤ cDK * ‖sampleLoadingsCov M.loadings N₀ - SigmaL‖ :=
        hDK (posSemidef_sampleLoadingsCov M.loadings N₀)
    _ ≤ cDK * (Real.sqrt K * Matrix.spectralNorm (sampleLoadingsCov M.loadings N₀ - SigmaL)) :=
        mul_le_mul_of_nonneg_left (frobenius_norm_le_sqrt_card_mul_spectralNorm _) hcDK.le
    _ ≤ cDK * (Real.sqrt K * (lamConst * (N₀ : ℝ) ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlam_bd N₀ hN₀)
          (Real.sqrt_nonneg _)) hcDK.le
    _ = cDK * Real.sqrt K * lamConst * (N₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by ring

lemma deltaNT_sub_popGramMat_secondMom_isBigOProb {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : Filter ι} {T N : ι → ℕ}
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop)
    {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) :
    IsBigOProb μ l
      (fun m ω ↦ ‖(bNormMat M (N m) (T m) ω)ᵀ * bNormMat M (N m) (T m) ω -
        popGramMat SigmaL (popFactorSecondMom μ M)‖)
      (fun m ↦ (N m : ℝ) ^ (-(1 / 2 : ℝ)) + (T m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C_S, hC_S, hS_bd⟩ := covSqrt_sampleLoadingsCov_sub_bound hA1
  let SigmaF2 : Matrix (Fin K) (Fin K) ℝ := popFactorSecondMom μ M
  have hFcov := sampleFactorSecondMom_isBigOProb hT_lim hA1
  let S₀ := Matrix.covSqrt SigmaL
  let C_SN := C_S + ‖S₀‖
  have hSN_bd : ∀ N₀ : ℕ, 1 ≤ N₀ → ‖Matrix.covSqrt (sampleLoadingsCov M.loadings N₀)‖ ≤ C_SN :=
    fun N₀ hN₀ ↦ by
      have hN1 : (N₀ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (Nat.cast_nonneg _), inv_le_one_iff₀]
        right; exact Real.one_le_rpow (by exact_mod_cast hN₀) (by norm_num)
      calc ‖Matrix.covSqrt (sampleLoadingsCov M.loadings N₀)‖
          ≤ ‖Matrix.covSqrt (sampleLoadingsCov M.loadings N₀) - S₀‖ + ‖S₀‖ := by
            simpa using norm_add_le (Matrix.covSqrt (sampleLoadingsCov M.loadings N₀) - S₀) S₀
        _ ≤ C_S * 1 + ‖S₀‖ :=
            add_le_add ((hS_bd N₀ hN₀).trans (mul_le_mul_of_nonneg_left hN1 hC_S)) le_rfl
        _ = C_SN := by ring
  have hF_norm_bd : IsBigOProb μ l
      (fun m ω ↦ ‖((T m : ℝ)⁻¹) • ((M.factorMat (T m) ω)ᵀ * M.factorMat (T m) ω)‖)
      (fun _ ↦ (1 : ℝ)) :=
    isBigOProb_of_nonneg_le
      (.of_forall fun _ _ ↦ ⟨norm_nonneg _, by simpa using norm_add_le (_ - SigmaF2) SigmaF2⟩)
      (isBigOProb_add_same (isBigOProb_of_rate_nonneg_le one_pos
        ((hT_lim.eventually_ge_atTop 1).mono fun m hmT ↦ ⟨by positivity, by
          rw [one_mul, Real.rpow_neg (Nat.cast_nonneg _), inv_le_one_iff₀]
          right; exact Real.one_le_rpow (by exact_mod_cast hmT) (by norm_num)⟩) hFcov)
        (isBigOProb_const_bound (X := fun _ _ ↦ ‖SigmaF2‖) (M := ‖SigmaF2‖) (norm_nonneg SigmaF2)
          (.of_forall fun _ _ ↦ by rw [abs_of_nonneg (norm_nonneg SigmaF2)])))
  have hconst : IsBigOProb μ l
      (fun m ω ↦ C_S * C_SN *
        ‖((T m : ℝ)⁻¹) • ((M.factorMat (T m) ω)ᵀ * M.factorMat (T m) ω)‖ +
        C_S * ‖S₀‖ * ‖SigmaF2‖) (fun _ ↦ (1 : ℝ)) :=
    isBigOProb_add_same (isBigOProb_const_mul (C_S * C_SN) hF_norm_bd)
      (isBigOProb_const_bound (X := fun _ _ ↦ C_S * ‖S₀‖ * ‖SigmaF2‖)
        (M := C_S * ‖S₀‖ * ‖SigmaF2‖) (by positivity)
        (.of_forall fun _ _ ↦ by rw [abs_of_nonneg (by positivity)]))
  have hterm1 : IsBigOProb μ l
      (fun m ω ↦ (C_S * C_SN *
        ‖((T m : ℝ)⁻¹) • ((M.factorMat (T m) ω)ᵀ * M.factorMat (T m) ω)‖ +
        C_S * ‖S₀‖ * ‖SigmaF2‖) * (N m : ℝ) ^ (-(1 / 2 : ℝ)))
      (fun m ↦ (N m : ℝ) ^ (-(1 / 2 : ℝ))) := by
    simpa only [one_mul] using
      isBigOProb_mul hconst (isBigOProb_self l (fun m ↦ (N m : ℝ) ^ (-(1 / 2 : ℝ))))
  refine isBigOProb_of_nonneg_le
    ((hN_lim.eventually_ge_atTop 1).mono fun m hmN ω ↦ ⟨norm_nonneg _, ?_⟩)
    (isBigOProb_add (.of_forall fun _ ↦ by positivity) (.of_forall fun _ ↦ by positivity)
      hterm1 (isBigOProb_const_mul (‖S₀‖ * C_SN) hFcov))
  rw [bNormMat_transpose_mul_self, popGramMat_def]
  let S_N := Matrix.covSqrt (sampleLoadingsCov M.loadings (N m))
  let SigmaFT := ((T m : ℝ)⁻¹) • ((M.factorMat (T m) ω)ᵀ * M.factorMat (T m) ω)
  have hdecomp : S_N * SigmaFT * S_N - S₀ * SigmaF2 * S₀ =
      (S_N - S₀) * SigmaFT * S_N + S₀ * (SigmaFT - SigmaF2) * S_N +
        S₀ * SigmaF2 * (S_N - S₀) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have hmul3 : ∀ A B C : Matrix (Fin K) (Fin K) ℝ, ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ := fun A B C ↦
    (Matrix.frobenius_norm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
  have hS := hS_bd (N m) hmN
  have hSN := hSN_bd (N m) hmN
  rw [hdecomp]
  calc ‖(S_N - S₀) * SigmaFT * S_N + S₀ * (SigmaFT - SigmaF2) * S_N +
          S₀ * SigmaF2 * (S_N - S₀)‖
      ≤ ‖(S_N - S₀) * SigmaFT * S_N‖ + ‖S₀ * (SigmaFT - SigmaF2) * S_N‖ +
          ‖S₀ * SigmaF2 * (S_N - S₀)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖S_N - S₀‖ * ‖SigmaFT‖ * ‖S_N‖ + ‖S₀‖ * ‖SigmaFT - SigmaF2‖ * ‖S_N‖ +
          ‖S₀‖ * ‖SigmaF2‖ * ‖S_N - S₀‖ :=
        add_le_add (add_le_add (hmul3 _ _ _) (hmul3 _ _ _)) (hmul3 _ _ _)
    _ ≤ (C_S * (N m : ℝ) ^ (-(1 / 2 : ℝ))) * ‖SigmaFT‖ * C_SN +
          ‖S₀‖ * ‖SigmaFT - SigmaF2‖ * C_SN +
          ‖S₀‖ * ‖SigmaF2‖ * (C_S * (N m : ℝ) ^ (-(1 / 2 : ℝ))) := by gcongr
    _ = (C_S * C_SN * ‖SigmaFT‖ + C_S * ‖S₀‖ * ‖SigmaF2‖) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) +
          ‖S₀‖ * C_SN * ‖SigmaFT - SigmaF2‖ := by ring

lemma deltaNT_sub_popGramMat_isBigOProb {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l : Filter ι} {T N : ι → ℕ}
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop)
    {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (hF_mean : ∀ t : ℤ, ∀ k : Fin K, ∫ ω, M.F t ω k ∂μ = 0) :
    IsBigOProb μ l
      (fun m ω ↦ ‖(bNormMat M (N m) (T m) ω)ᵀ * bNormMat M (N m) (T m) ω -
        popGramMat SigmaL SigmaF‖)
      (fun m ↦ (N m : ℝ) ^ (-(1 / 2 : ℝ)) + (T m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  simpa only [popFactorSecondMom_eq_sigmaF hA1 hF_mean] using
    deltaNT_sub_popGramMat_secondMom_isBigOProb hT_lim hN_lim hA1

/-- Uncentered `Lemma A.1` for `popGramMat SigmaL (popFactorSecondMom μ M)`: holds under
`Assumption 1` alone (without `E[F_t] = 0`). -/
theorem lemmaA1_secondMom {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T N : ι → ℕ)
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop)
    {K : ℕ} (M : ApproxFactorProcess Ω K)
    (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ) (gProj : (Fin K → ℝ) → ℝ → ℝ)
    (deltaEps : ℝ) (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (hHerm : (popGramMat SigmaL (popFactorSecondMom μ M)).IsHermitian) :
    let v0 : Fin K → ℝ := fun k ↦ hHerm.eigenvalues₀ (finCongr (Fintype.card_fin K).symm k)
    let rA1 : ι → ℝ := fun m ↦
      (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) + (T m : ℝ) ^ (-(1 / 2 : ℝ))
    (∀ k : Fin K,
      IsBigOProb μ l
        (fun m ω ↦
          if hKT : K ≤ T m then
            sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k
          else 0)
        rA1) ∧
    IsBigOProb μ l
      (fun m ω ↦
        (Finset.univ : Finset (Fin (T m))).fold max 0 fun t ↦
          if K ≤ t.1 then |sampleGramEig (M.obs (N m) (T m) ω) t| else 0)
      rA1 := by
  intro v0 rA1
  have hd_pos : 0 < deltaEps := lt_trans two_pos hA1.deltaEps_gt_two
  have hgram := gram_sub_omega1_isBigOProb hT_lim hN_lim hA1
  have hdelta : IsBigOProb μ l
      (fun m ω ↦ ‖(bNormMat M (N m) (T m) ω)ᵀ * bNormMat M (N m) (T m) ω -
        popGramMat SigmaL (popFactorSecondMom μ M)‖) rA1 :=
    isBigOProb_of_rate_nonneg_le one_pos ((hT_lim.eventually_ge_atTop 1).mono fun m hmT ↦
      ⟨by positivity, by
        have hTr := Real.one_le_rpow (by exact_mod_cast hmT : (1 : ℝ) ≤ T m)
          (one_div_nonneg.mpr hd_pos.le)
        rw [one_mul]; exact add_le_add (le_mul_of_one_le_left (by positivity) hTr) le_rfl⟩)
      (deltaNT_sub_popGramMat_secondMom_isBigOProb hT_lim hN_lim hA1)
  refine ⟨fun k ↦ isBigOProb_of_abs_le
      ((hT_lim.eventually_ge_atTop K).mono fun m hKT ω ↦ ?_)
      (isBigOProb_add_same hgram hdelta),
    isBigOProb_of_abs_le (.of_forall fun m ω ↦ ?_) hgram⟩
  · have hΩ₁_psd := omega1Mat_posSemidef M (N m) (T m) ω
    have hΔ_psd : ((bNormMat M (N m) (T m) ω)ᵀ * bNormMat M (N m) (T m) ω).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self (bNormMat M (N m) (T m) ω)
    have hΩ₁ := hΩ₁_psd.isHermitian; have hΔ := hΔ_psd.isHermitian
    rw [omega1Mat_eq_bNormMat_mul_transpose] at hΩ₁
    have heig_eq := eigenvalues₀_mul_transpose_eq_transpose_mul
      (bNormMat M (N m) (T m) ω) hKT hΩ₁ hΔ k
    have hfinT : finCongr (Fintype.card_fin (T m)).symm (Fin.castLE hKT k) =
        ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp [hKT])⟩ := by ext; rfl
    have hfinK : finCongr (Fintype.card_fin K).symm k = ⟨k.1, by simp⟩ := by ext; rfl
    have hw1 : |sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) -
        hΩ₁.eigenvalues₀ ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp [hKT])⟩| ≤
        Matrix.spectralNorm (pcaSampleGram (M.obs (N m) (T m) ω) - omega1Mat M (N m) (T m) ω) := by
      rw [sampleGramEig_def, hfinT, omega1Mat_eq_bNormMat_mul_transpose]
      exact abs_eigenvalues₀_sub_le_spectralNorm (isHermitian_pcaSampleGram _) hΩ₁ _
    have hw2 : |hΔ.eigenvalues₀ ⟨k.1, by simp⟩ - v0 k| ≤
        ‖(bNormMat M (N m) (T m) ω)ᵀ * bNormMat M (N m) (T m) ω -
          popGramMat SigmaL (popFactorSecondMom μ M)‖ := by
      dsimp only [v0]; rw [hfinK]
      exact (abs_eigenvalues₀_sub_le_spectralNorm hΔ hHerm _).trans
        (Matrix.spectralNorm_le_frobenius_norm _)
    simp only [hKT, ↓reduceDIte, abs_of_nonneg (add_nonneg (Matrix.spectralNorm_nonneg _)
      (norm_nonneg _))]
    calc |sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k|
        ≤ |sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) -
            hΩ₁.eigenvalues₀ ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp [hKT])⟩| +
          |hΔ.eigenvalues₀ ⟨k.1, by simp⟩ - v0 k| := by rw [heig_eq]; exact abs_sub_le _ _ _
      _ ≤ _ := add_le_add hw1 hw2
  · have hΩ₁_psd := omega1Mat_posSemidef M (N m) (T m) ω
    have hΩ₁_rank : (omega1Mat M (N m) (T m) ω).rank ≤ K := by
      rw [omega1Mat_eq_bNormMat_mul_transpose]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
    rw [abs_of_nonneg (fold_max_zero_nonneg _ _), abs_of_nonneg (Matrix.spectralNorm_nonneg _),
      Finset.fold_max_le]
    refine ⟨Matrix.spectralNorm_nonneg _, fun t _ ↦ ?_⟩
    split_ifs with ht
    · have hzero := hΩ₁_psd.eigenvalues₀_eq_zero_of_rank_le hΩ₁_rank
        (finCongr (Fintype.card_fin (T m)).symm t) (by simpa using ht)
      have hw := abs_eigenvalues₀_sub_le_spectralNorm
        (isHermitian_pcaSampleGram (M.obs (N m) (T m) ω)) hΩ₁_psd.isHermitian
        (finCongr (Fintype.card_fin (T m)).symm t)
      simpa only [sampleGramEig_def, hzero, sub_zero] using hw
    · exact Matrix.spectralNorm_nonneg _

/-- Repaired `Lemma A.1` (`eqA.2`, `MainScript-July.tex` L1173–1185): under `Assumption 1` and
zero-mean factors, the sample Gram eigenvalues `ṽ_k` converge to `v_{k,0}` for `k < K` and to
`0` for `K ≤ t < T` uniformly at rate `T^{1/δ_ε} N^{-1/2} + T^{-1/2}`. -/
theorem lemmaA1_repaired {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T N : ι → ℕ)
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop)
    {K : ℕ} (M : ApproxFactorProcess Ω K)
    (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ) (gProj : (Fin K → ℝ) → ℝ → ℝ)
    (deltaEps : ℝ) (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (hF_mean : ∀ t : ℤ, ∀ k : Fin K, ∫ ω, M.F t ω k ∂μ = 0)
    (hHerm : (popGramMat SigmaL SigmaF).IsHermitian) :
    let v0 : Fin K → ℝ := fun k ↦ hHerm.eigenvalues₀ (finCongr (Fintype.card_fin K).symm k)
    let rA1 : ι → ℝ := fun m ↦
      (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) + (T m : ℝ) ^ (-(1 / 2 : ℝ))
    (∀ k : Fin K,
      IsBigOProb μ l
        (fun m ω ↦
          if hKT : K ≤ T m then
            sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k
          else 0)
        rA1) ∧
    IsBigOProb μ l
      (fun m ω ↦
        (Finset.univ : Finset (Fin (T m))).fold max 0 fun t ↦
          if K ≤ t.1 then |sampleGramEig (M.obs (N m) (T m) ω) t| else 0)
      rA1 := by
  have hEq : popFactorSecondMom μ M = SigmaF := popFactorSecondMom_eq_sigmaF hA1 hF_mean
  have hHerm2 : (popGramMat SigmaL (popFactorSecondMom μ M)).IsHermitian := hEq ▸ hHerm
  have hres := lemmaA1_secondMom μ l T N hT_lim hN_lim M SigmaL SigmaF gProj deltaEps hA1 hHerm2
  convert hres using 1
  simp only [hEq]

end LemmaA1

end Papers.arxiv_2508_11619
