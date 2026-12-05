module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mykhailo Moklyachuk, "Robust
   Forecasting of Sequences with Periodically Stationary Long Memory Multiplicative Seasonal
   Increments Observed with Noise and Cointegrated Sequences", arXiv:2511.04905,
   https://arxiv.org/abs/2511.04905v1, DOI: https://doi.org/10.19139/soic-2310-5070-1408. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04905.MinimaxClassesD0Coint

import Mathlib.Analysis.Matrix.PosDef

/-!
# Intended-Domain Non-Vacuity Witnesses ($T = 1$ and $T = 2$)

Concrete intended-domain non-vacuity witnesses for `arXiv:2511.04905` at $T = 1$ and $T = 2$
with GM(1,1,1) parameters $d = s = \mu = ![1]$ jointly realizing `IsOptimalSpectralChar`,
PSD-cone KKT (`IsKktDf0_2`, `IsKktDVgU_2`), `TauCeti.subdifferential`, `IsSaddlePoint`, and
`IsMinimaxRobust` (with strict PSD-cone slack at $T = 2$).
-/

public section

open ComplexConjugate Filter MeasureTheory Matrix ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2511_04905

section NonVacuityWitnesses

/-- GM(1,1,1) order parameter $d = s = \mu = ![1]$. -/
def gm1 : Fin 1 → ℕ := ![1]
/-- Definitional unfolding of `gm1`. -/
lemma gm1_def : gm1 = ![1] := by rfl
private def witnessE0 {T : ℕ} (hT : 0 < T) : Fin T → ℂ := Pi.single ⟨0, hT⟩ 1
private def witnessP0 {T : ℕ} (hT : 0 < T) : Matrix (Fin T) (Fin T) ℂ :=
  Matrix.vecMulVec (witnessE0 hT) (witnessE0 hT)
/-- One-step-ahead forecasting coefficient sequence $a(0) = e_0$, $a(k) = 0$ ($k \ge 1$). -/
def witnessA {T : ℕ} (hT : 0 < T) (k : ℕ) : Fin T → ℂ := if k = 0 then witnessE0 hT else 0
/-- Definitional unfolding of `witnessA`. -/
lemma witnessA_def {T : ℕ} (hT : 0 < T) :
    witnessA hT = fun k ↦ if k = 0 then Pi.single ⟨0, hT⟩ 1 else 0 := by rfl
/-- Constant identity canonical factor $\psi_0(0) = \theta_0(0) = I_T$, $0$ for $k \ge 1$. -/
def witnessIdFactor (T : ℕ) (k : ℕ) : Matrix (Fin T) (Fin T) ℂ := if k = 0 then 1 else 0
/-- Definitional unfolding of `witnessIdFactor`. -/
lemma witnessIdFactor_def (T : ℕ) :
    witnessIdFactor T = fun k ↦ if k = 0 then (1 : Matrix (Fin T) (Fin T) ℂ) else 0 := by rfl
/-- Constant noise factor $\varphi_0(0) = \sqrt{1/8}\,I_T$, $0$ for $k \ge 1$. -/
noncomputable def witnessNoiseFactor (T : ℕ) (k : ℕ) : Matrix (Fin T) (Fin T) ℂ :=
  if k = 0 then ((Real.sqrt (1 / 8) : ℝ) : ℂ) • 1 else 0
/-- Definitional unfolding of `witnessNoiseFactor`. -/
lemma witnessNoiseFactor_def (T : ℕ) : witnessNoiseFactor T = fun k ↦
    if k = 0 then ((Real.sqrt (1 / 8) : ℝ) : ℂ) • (1 : Matrix (Fin T) (Fin T) ℂ) else 0 := by rfl
/-- Concrete signal spectral density $f^0(\lambda) = w(\lambda)^{-1}(1 - |\chi|^2/8)E_0$. -/
noncomputable def witnessF0 {T : ℕ} (hT : 0 < T) (lam : ℝ) : Matrix (Fin T) (Fin T) ℂ :=
  (((gmSpectralWeight gm1 gm1 (fun j ↦ (gm1 j : ℤ)) lam)⁻¹ *
    (1 - ‖gmFreqChar gm1 gm1 (fun j ↦ (gm1 j : ℤ)) lam‖ ^ 2 / 8) : ℝ) : ℂ) • witnessP0 hT
/-- Definitional unfolding of `witnessF0`. -/
lemma witnessF0_def {T : ℕ} (hT : 0 < T) (lam : ℝ) : witnessF0 hT lam =
    (((gmSpectralWeight gm1 gm1 (fun j ↦ (gm1 j : ℤ)) lam)⁻¹ *
      (1 - ‖gmFreqChar gm1 gm1 (fun j ↦ (gm1 j : ℤ)) lam‖ ^ 2 / 8) : ℝ) : ℂ) •
      Matrix.vecMulVec (Pi.single ⟨0, hT⟩ 1) (Pi.single ⟨0, hT⟩ 1) := by rfl
/-- Concrete white-noise spectral density $g^0(\lambda) = \frac{1}{8} E_0$. -/
noncomputable def witnessG0 {T : ℕ} (hT : 0 < T) (_ : ℝ) : Matrix (Fin T) (Fin T) ℂ :=
  ((1 / 8 : ℝ) : ℂ) • witnessP0 hT
/-- Definitional unfolding of `witnessG0`. -/
lemma witnessG0_def {T : ℕ} (hT : 0 < T) (lam : ℝ) : witnessG0 hT lam =
    ((1 / 8 : ℝ) : ℂ) • Matrix.vecMulVec (Pi.single ⟨0, hT⟩ 1) (Pi.single ⟨0, hT⟩ 1) := by rfl
/-- Concrete strip lower bound $V(\lambda) = \frac{1}{16} E_0$. -/
noncomputable def witnessV {T : ℕ} (hT : 0 < T) (_ : ℝ) : Matrix (Fin T) (Fin T) ℂ :=
  ((1 / 16 : ℝ) : ℂ) • witnessP0 hT
/-- Definitional unfolding of `witnessV`. -/
lemma witnessV_def {T : ℕ} (hT : 0 < T) (lam : ℝ) : witnessV hT lam =
    ((1 / 16 : ℝ) : ℂ) • Matrix.vecMulVec (Pi.single ⟨0, hT⟩ 1) (Pi.single ⟨0, hT⟩ 1) := by rfl
/-- Concrete strip upper bound $U(\lambda) = \frac{1}{4} E_0$. -/
noncomputable def witnessU {T : ℕ} (hT : 0 < T) (_ : ℝ) : Matrix (Fin T) (Fin T) ℂ :=
  ((1 / 4 : ℝ) : ℂ) • witnessP0 hT
/-- Definitional unfolding of `witnessU`. -/
lemma witnessU_def {T : ℕ} (hT : 0 < T) (lam : ℝ) : witnessU hT lam =
    ((1 / 4 : ℝ) : ℂ) • Matrix.vecMulVec (Pi.single ⟨0, hT⟩ 1) (Pi.single ⟨0, hT⟩ 1) := by rfl

section WitnessHelpers
local notation "χ1" => gmFreqChar gm1 gm1 (fun j ↦ (gm1 j : ℤ))
local notation "β1" => gmBeta gm1 gm1
local notation "w1" => gmSpectralWeight gm1 gm1 (fun j ↦ (gm1 j : ℤ))

private lemma intervalIntegrable_re_wit {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun x ↦ (f x).re) volume a b :=
  ⟨Complex.reCLM.integrable_comp hf.1, Complex.reCLM.integrable_comp hf.2⟩
private lemma gm1_beta (lam : ℝ) : β1 lam = Complex.I * (lam : ℂ) := by simp [gmBeta_def, gm1_def]
private lemma gm1_freqChar (lam : ℝ) : χ1 lam = 1 - Complex.exp (-Complex.I * (lam : ℂ)) := by
  simp [gmFreqChar_def, gm1_def]
private lemma gm1_freqChar_norm_sq (lam : ℝ) : ‖χ1 lam‖ ^ 2 = 2 - 2 * Real.cos lam := by
  rw [gm1_freqChar, ← Complex.normSq_eq_norm_sq,
    show -Complex.I * (lam : ℂ) = ((-lam : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  nlinarith [Real.sin_sq_add_cos_sq lam]
private lemma gm1_freqChar_norm_sq_le_four (lam : ℝ) : ‖χ1 lam‖ ^ 2 ≤ 4 := by
  rw [gm1_freqChar_norm_sq]; linarith [Real.neg_one_le_cos lam]
private lemma gm1_weight_ae_pos :
    ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      χ1 lam ≠ 0 ∧ β1 lam ≠ 0 ∧ 0 < w1 lam := by
  have hne : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), lam ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with lam ⟨hlo, hhi⟩ h0
  have hβ : β1 lam ≠ 0 := by
    rw [gm1_beta]; exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h0)
  have hχ : χ1 lam ≠ 0 := by
    rw [gm1_freqChar]; intro heq
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp heq).symm
    have hnR : -lam = (n : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hn; simp [mul_assoc] at this; linarith
    have hn_lt : |(n : ℝ)| < 1 := by
      have : |(n : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
        rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← abs_mul, ← hnR, abs_neg,
          abs_le]; exact ⟨hlo, hhi⟩
      nlinarith [Real.pi_pos]
    have ⟨h1, h2⟩ := abs_lt.mp (by exact_mod_cast hn_lt : |(n : ℤ)| < 1)
    have hn0 : n = 0 := by omega
    subst hn0; simp only [Int.cast_zero, zero_mul, neg_eq_zero] at hnR; exact h0 hnR
  exact ⟨hχ, hβ, (by
    rw [gmSpectralWeight_def]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hχ)) (sq_pos_of_pos (norm_pos_iff.mpr hβ)))⟩
private lemma gm1_weight_measurable : Measurable w1 := by
  rw [show w1 = fun lam ↦ ‖χ1 lam‖ ^ 2 / ‖β1 lam‖ ^ 2 from funext fun _ ↦ gmSpectralWeight_def ..]
  exact ((continuous_gmFreqChar gm1 gm1 _).measurable.norm.pow_const 2).div
    ((continuous_gmBeta gm1 gm1).measurable.norm.pow_const 2)
private lemma witnessP0_transpose {T : ℕ} (hT : 0 < T) : (witnessP0 hT)ᵀ = witnessP0 hT := by
  ext i j; simp [witnessP0, witnessE0, Matrix.vecMulVec_apply, mul_comm]
private lemma witnessP0_mulVec {T : ℕ} (hT : 0 < T) (v : Fin T → ℂ) (i : Fin T) :
    (witnessP0 hT *ᵥ v) i = if i = ⟨0, hT⟩ then v ⟨0, hT⟩ else 0 := by
  simp [witnessP0, witnessE0, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply]
private lemma witnessP0_posSemidef {T : ℕ} (hT : 0 < T) : (witnessP0 hT).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp only [Matrix.conjTranspose_apply, witnessP0, witnessE0,
    Matrix.vecMulVec_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]; split_ifs <;> simp,
    fun x ↦ ?_⟩
  rw [show star x ⬝ᵥ (witnessP0 hT *ᵥ x) = star (x ⟨0, hT⟩) * x ⟨0, hT⟩ by
    simp [dotProduct, witnessP0_mulVec], mul_comm, Complex.star_def, Complex.mul_conj]
  exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)
private lemma witnessP0_one_sub_posSemidef {T : ℕ} (hT : 0 < T) :
    ((1 : Matrix (Fin T) (Fin T) ℂ) - witnessP0 hT).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.sub (witnessP0_posSemidef hT).1, fun x ↦ ?_⟩
  rw [show star x ⬝ᵥ (((1 : Matrix (Fin T) (Fin T) ℂ) - witnessP0 hT) *ᵥ x) =
      ((∑ i ∈ Finset.univ.erase ⟨0, hT⟩, Complex.normSq (x i) : ℝ) : ℂ) by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.ofReal_sum,
      show star x ⬝ᵥ x = ∑ i : Fin T, ((Complex.normSq (x i) : ℝ) : ℂ) from
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [Pi.star_apply]; rw [mul_comm, Complex.star_def, Complex.mul_conj],
      show star x ⬝ᵥ (witnessP0 hT *ᵥ x) = ((Complex.normSq (x ⟨0, hT⟩) : ℝ) : ℂ) by
        simp only [dotProduct, witnessP0_mulVec, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Pi.star_apply]
        rw [mul_comm, Complex.star_def, Complex.mul_conj],
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hT⟩)]; ring]
  exact Complex.zero_le_real.mpr (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
private lemma witnessP0_mul_self {T : ℕ} (hT : 0 < T) : witnessP0 hT * witnessP0 hT =
    witnessP0 hT :=
  by ext i j; simp [witnessP0, witnessE0, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply]
private lemma witnessP0_trace {T : ℕ} (hT : 0 < T) : (witnessP0 hT).trace = 1 := by
  simp [witnessP0, witnessE0, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.single_apply]
private lemma witnessP0_mul_trace {T : ℕ} (hT : 0 < T) (M : Matrix (Fin T) (Fin T) ℂ) :
    (witnessP0 hT * M).trace = M ⟨0, hT⟩ ⟨0, hT⟩ := by
  simp [witnessP0, witnessE0, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.single_apply]
private lemma witnessP0_eq_one_of_one : witnessP0 (T := 1) (by omega) = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [witnessP0, witnessE0, Matrix.vecMulVec_apply]
private lemma witness_gmCoeffTransform {T : ℕ} (hT : 0 < T) (k : ℕ) :
    gmCoeffTransform gm1 gm1 gm1 (witnessA hT) k = witnessA hT k := by
  ext p; rw [gmCoeffTransform_def, tsum_eq_single 0]
  · have h1 : gmCoeff gm1 gm1 gm1 0 * gmInvCoeff gm1 gm1 gm1 0 = 1 := by
      simpa using sum_gmCoeff_mul_gmInvCoeff (d := gm1) (s := gm1) (μ := gm1)
        (fun j ↦ by fin_cases j; simp [gm1_def]) 0
    rw [gmCoeff_zero (d := gm1) (s := gm1) (μ := gm1) (fun j ↦ by fin_cases j; simp [gm1_def]),
      one_mul] at h1; simp [witnessA, h1]
  · intro m hm; simp [witnessA, hm]
private lemma witness_rMuCoeff {T : ℕ} (hT : 0 < T) (m : ℕ) :
    rMuCoeff (witnessIdFactor T) gm1 gm1 gm1 (witnessA hT) m = witnessA hT m := by
  rw [rMuCoeff_def, tsum_eq_single 0]; · simp [witnessIdFactor_def, witness_gmCoeffTransform]
  · intro p hp; simp [witnessIdFactor_def, hp]
private lemma witness_cMu1Coeff_succ {T : ℕ} (hT : 0 < T) (m : ℕ) :
    cMu1Coeff (witnessIdFactor T) gm1 gm1 gm1 (witnessA hT) (m + 1) = 0 := by
  rw [cMu1Coeff_def, show (fun p ↦ (witnessIdFactor T (m + 1 + p))ᵀ *ᵥ
      gmCoeffTransform gm1 gm1 gm1 (witnessA hT) p) = fun _ ↦ 0 from
    funext fun _ ↦ by simp [witnessIdFactor_def], tsum_zero]
private lemma witness_cMuGCoeff_succ {T : ℕ} (hT : 0 < T) (m : ℕ) :
    cMuGCoeff (witnessIdFactor T) (witnessNoiseFactor T) gm1 gm1 gm1 (witnessA hT) (m + 1) = 0 := by
  have hz : ∀ k l : ℕ, noiseAutocovCoeff (witnessNoiseFactor T) ((k + (m + 1) + l : ℕ) : ℤ) = 0 :=
    fun k l ↦ by
      rw [noiseAutocovCoeff_def, show (fun j : ℕ ↦ if 0 ≤ (j : ℤ) + ((k + (m + 1) + l : ℕ) : ℤ)
          then witnessNoiseFactor T j *
            (witnessNoiseFactor T ((j : ℤ) + ((k + (m + 1) + l : ℕ) : ℤ)).toNat)ᴴ else 0) =
          fun _ ↦ 0 from funext fun j ↦ by
        have hpos : 0 ≤ (j : ℤ) + ((k + (m + 1) + l : ℕ) : ℤ) := by positivity
        have hne : ((j : ℤ) + ((k + (m + 1) + l : ℕ) : ℤ)).toNat ≠ 0 := by omega
        simp only [hpos, ↓reduceIte, witnessNoiseFactor_def, hne, Matrix.conjTranspose_zero,
          Matrix.mul_zero], tsum_zero]
  rw [cMuGCoeff_def, show (fun k : ℕ ↦ (witnessIdFactor T k).map star *ᵥ
      ∑' l : ℕ, (noiseAutocovCoeff (witnessNoiseFactor T) ((k + (m + 1) + l : ℕ) : ℤ)).map star *ᵥ
        gmFilteredCoeff gm1 gm1 gm1 (witnessA hT) l) = fun _ ↦ 0 from funext fun k ↦ by
    have hi : (fun l : ℕ ↦ (noiseAutocovCoeff (witnessNoiseFactor T)
        ((k + (m + 1) + l : ℕ) : ℤ)).map star *ᵥ gmFilteredCoeff gm1 gm1 gm1 (witnessA hT) l) =
        fun _ ↦ 0 := funext fun l ↦ by rw [hz k l]; simp
    simp only [hi, tsum_zero, Matrix.mulVec_zero], tsum_zero]
private lemma witness_causal_id (T : ℕ) (lam : ℝ) :
    causalMatrixSeries (witnessIdFactor T) lam = 1 := by
  rw [causalMatrixSeries_def]; dsimp only; rw [tsum_eq_single 0]
  · simp [witnessIdFactor_def]
  · intro k hk; simp [witnessIdFactor_def, hk]
private lemma witness_antiCausal_A {T : ℕ} (hT : 0 < T) (lam : ℝ) :
    antiCausalVecSeries (witnessA hT) lam = witnessE0 hT := by
  rw [antiCausalVecSeries_apply, tsum_eq_single 0]; · simp [witnessA]
  · intro k hk; simp [witnessA, hk]
private lemma witness_vecRf0 {T : ℕ} (hT : 0 < T) (lam : ℝ) :
    vecRf0 gm1 gm1 gm1 (witnessIdFactor T) (witnessIdFactor T) (witnessNoiseFactor T)
      (witnessA hT) lam = witnessE0 hT := by
  rw [vecRf0_def, show rMuCoeff (witnessIdFactor T) gm1 gm1 gm1 (witnessA hT) = witnessA hT from
      funext (witness_rMuCoeff hT), witness_antiCausal_A, strictCausalVecSeries_apply,
    show (fun k : ℕ ↦ Complex.exp (-Complex.I * (lam : ℂ) * ((k + 1 : ℕ) : ℂ)) •
      cMuGCoeff (witnessIdFactor T) (witnessNoiseFactor T) gm1 gm1 gm1 (witnessA hT) (k + 1)) =
      fun _ ↦ 0 from funext fun _ ↦ by rw [witness_cMuGCoeff_succ, smul_zero], tsum_zero, add_zero]
private lemma witness_vecRg0 {T : ℕ} (hT : 0 < T) (lam : ℝ) :
    vecRg0 gm1 gm1 gm1 (witnessIdFactor T) (witnessIdFactor T) (witnessNoiseFactor T)
      (witnessA hT) lam = (-Complex.exp (-Complex.I * (lam : ℂ))) • witnessE0 hT := by
  rw [vecRg0_def, witness_vecRf0, witness_causal_id, Matrix.transpose_one, Matrix.one_mulVec,
    witness_antiCausal_A, gm1_freqChar]
  ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma witness_factorizedSpectralChar {T : ℕ} (hT : 0 < T) :
    factorizedSpectralChar gm1 gm1 gm1 (witnessIdFactor T) (witnessIdFactor T)
      (witnessNoiseFactor T) (witnessA hT) = 0 := funext fun lam ↦ by
  rw [factorizedSpectralChar_def, strictCausalVecSeries_apply, strictCausalVecSeries_apply,
    show (fun k : ℕ ↦ Complex.exp (-Complex.I * (lam : ℂ) * ((k + 1 : ℕ) : ℂ)) •
      cMu1Coeff (witnessIdFactor T) gm1 gm1 gm1 (witnessA hT) (k + 1)) = fun _ ↦ 0 from
      funext fun _ ↦ by rw [witness_cMu1Coeff_succ, smul_zero],
    show (fun k : ℕ ↦ Complex.exp (-Complex.I * (lam : ℂ) * ((k + 1 : ℕ) : ℂ)) •
      cMuGCoeff (witnessIdFactor T) (witnessNoiseFactor T) gm1 gm1 gm1 (witnessA hT) (k + 1)) =
      fun _ ↦ 0 from funext fun _ ↦ by rw [witness_cMuGCoeff_succ, smul_zero],
    tsum_zero, sub_self, Matrix.mulVec_zero, smul_zero]; rfl
private lemma witness_weightMatFFact {T : ℕ} (hT : 0 < T) (lam : ℝ) :
    weightMatFFact gm1 gm1 gm1 (witnessIdFactor T) (witnessIdFactor T) (witnessNoiseFactor T)
      (witnessA hT) lam = (w1 lam : ℂ) • witnessP0 hT := by
  rw [weightMatFFact_def]; dsimp only
  rw [witness_vecRf0, witness_causal_id, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    witnessP0, show star (witnessE0 hT) = witnessE0 hT by
      ext i; simp only [Pi.star_apply, witnessE0, Pi.single_apply]; split_ifs <;> simp]
private lemma witness_weightMatGFact {T : ℕ} (hT : 0 < T) (lam : ℝ) :
    weightMatGFact gm1 gm1 gm1 (witnessIdFactor T) (witnessIdFactor T) (witnessNoiseFactor T)
      (witnessA hT) lam = witnessP0 hT := by
  rw [weightMatGFact_def]; dsimp only
  rw [witness_vecRg0, witness_causal_id, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  ext i j; simp only [Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_smul,
    star_neg, witnessP0]
  have h1 : star (Complex.exp (-Complex.I * (lam : ℂ))) *
      Complex.exp (-Complex.I * (lam : ℂ)) = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show -Complex.I * (lam : ℂ) = ((-lam : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]; simp
  rw [show star (witnessE0 hT i) = witnessE0 hT i by
    simp only [witnessE0, Pi.single_apply]; split_ifs <;> simp]
  linear_combination (witnessE0 hT i * witnessE0 hT j) * h1
private lemma witness_sqrtApply_eq {T : ℕ} (hT : 0 < T) {lam : ℝ} (hχ : χ1 lam ≠ 0)
    (hβ : β1 lam ≠ 0) (hw : 0 < w1 lam) (v : ℝ → Fin T → ℂ) :
    spectralSqrtApply (combinedSpectralDensity gm1 gm1 (witnessF0 hT) (witnessG0 hT)) v lam =
      WithLp.toLp 2 fun i ↦ if i = ⟨0, hT⟩ then
        ((Real.sqrt (w1 lam))⁻¹ : ℂ) * v lam ⟨0, hT⟩ else 0 := by
  have hcomb : combinedSpectralDensity gm1 gm1 (witnessF0 hT) (witnessG0 hT) lam =
      ((w1 lam)⁻¹ : ℂ) • witnessP0 hT := by
    unfold witnessF0 witnessG0
    rw [combinedSpectralDensity_apply, smul_smul, ← add_smul]
    congr 1; rw [gmSpectralWeight_def]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hχ)),
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hβ))]; ring
  have hc : 0 ≤ (w1 lam)⁻¹ := inv_nonneg.mpr hw.le
  have hsqrt : CFC.sqrt ((((w1 lam)⁻¹ : ℝ) : ℂ) • witnessP0 hT) =
      ((Real.sqrt (w1 lam)⁻¹ : ℝ) : ℂ) • witnessP0 hT :=
    (CFC.sqrt_eq_iff _ _ (Matrix.nonneg_iff_posSemidef.mpr <| by
        rw [Complex.coe_smul]; exact (witnessP0_posSemidef hT).smul hc)
      (Matrix.nonneg_iff_posSemidef.mpr <| by
        rw [Complex.coe_smul]; exact (witnessP0_posSemidef hT).smul (Real.sqrt_nonneg _))).mpr <| by
      rw [Matrix.smul_mul, Matrix.mul_smul, witnessP0_mul_self, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hc]
  ext i; rw [spectralSqrtApply_def, hcomb, ← Complex.ofReal_inv, hsqrt, Matrix.transpose_smul,
    witnessP0_transpose, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, witnessP0_mulVec, Real.sqrt_inv, Complex.ofReal_inv]
  split_ifs <;> simp
private lemma integral_exp_neg_I_succ (n : ℕ) :
    ∫ lam in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (lam : ℂ) * ((n + 1 : ℕ) : ℂ)) = 0 := by
  have hc : -Complex.I * ((n + 1 : ℕ) : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  rw [show (fun lam : ℝ ↦ Complex.exp (-Complex.I * (lam : ℂ) * ((n + 1 : ℕ) : ℂ))) =
      fun lam : ℝ ↦ Complex.exp ((-Complex.I * ((n + 1 : ℕ) : ℂ)) * (lam : ℂ)) from
    funext fun _ ↦ by congr 1; ring, integral_exp_mul_complex hc,
    show Complex.exp ((-Complex.I * ((n + 1 : ℕ) : ℂ)) * (Real.pi : ℂ)) =
        Complex.exp ((-Complex.I * ((n + 1 : ℕ) : ℂ)) * ((-Real.pi : ℝ) : ℂ)) by
      rw [show (-Complex.I * ((n + 1 : ℕ) : ℂ)) * (Real.pi : ℂ) =
          ((-(n + 1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
            (-Complex.I * ((n + 1 : ℕ) : ℂ)) * ((-Real.pi : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul], sub_self, zero_div]
private lemma dotProduct_P0_mulVec_star {T : ℕ} (hT : 0 < T) (c : ℝ) (v : Fin T → ℂ) :
    (v ⬝ᵥ (((c : ℂ) • witnessP0 hT) *ᵥ star v)).re = c * Complex.normSq (v ⟨0, hT⟩) := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    show v ⬝ᵥ (witnessP0 hT *ᵥ star v) = v ⟨0, hT⟩ * star (v ⟨0, hT⟩) by
      simp [dotProduct, witnessP0_mulVec],
    Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
private lemma normSq_sub_eq (a b : ℂ) :
    Complex.normSq (a - b) = Complex.normSq a + Complex.normSq b - 2 * (star a * b).re := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma witness_isOptimalSpectralChar {T : ℕ} (hT : 0 < T) :
    IsOptimalSpectralChar gm1 gm1 gm1 (witnessA hT) (witnessF0 hT) (witnessG0 hT) 0 := by
  rw [isOptimalSpectralChar_iff]
  refine ⟨inPastSpectralSubspace_zero gm1 gm1 gm1 (witnessF0 hT) (witnessG0 hT), fun h hh ↦ ?_⟩
  obtain ⟨hmem, hcl⟩ := (inPastSpectralSubspace_iff ..).mp hh
  let p := combinedSpectralDensity gm1 gm1 (witnessF0 hT) (witnessG0 hT)
  have : IsFiniteMeasure spectralBaseMeasure := by
    rw [spectralBaseMeasure_def]; exact ⟨by simp [Real.volume_Icc, ENNReal.mul_lt_top]⟩
  have hpos_sb : ∀ᵐ lam ∂spectralBaseMeasure, χ1 lam ≠ 0 ∧ β1 lam ≠ 0 ∧ 0 < w1 lam := by
    rw [spectralBaseMeasure_def, ae_iff, smul_apply, smul_eq_mul, ae_iff.mp gm1_weight_ae_pos,
      mul_zero]
  let zFun : ℝ → EuclideanSpace ℂ (Fin T) := fun lam ↦ WithLp.toLp 2 fun i ↦ if i = ⟨0, hT⟩ then
    (Real.sqrt (w1 lam) : ℂ) * (star (β1 lam / χ1 lam) - ((1 / 8 : ℝ) : ℂ) * star (β1 lam)) else 0
  have hz_meas : AEStronglyMeasurable zFun spectralBaseMeasure := by
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin T ↦ ℂ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ ?_)).aestronglyMeasurable
    by_cases hi : i = ⟨0, hT⟩
    · subst hi; simp only [↓reduceIte]
      exact (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp gm1_weight_measurable)).mul
        ((continuous_star.measurable.comp ((continuous_gmBeta gm1 gm1).measurable.div
          (continuous_gmFreqChar gm1 gm1 _).measurable)).sub
          (measurable_const.mul (continuous_star.measurable.comp
            (continuous_gmBeta gm1 gm1).measurable)))
    · simp only [hi, ↓reduceIte]; exact measurable_const
  have hz_memLp : MemLp zFun 2 spectralBaseMeasure := MemLp.of_bound hz_meas 2 <| by
    filter_upwards [hpos_sb] with lam ⟨hχ, hβ, _⟩
    refine (show ‖zFun lam‖ ≤ ‖(zFun lam).ofLp ⟨0, hT⟩‖ by
      rw [EuclideanSpace.norm_eq, Finset.sum_eq_single ⟨0, hT⟩]
      · simp [Real.sqrt_sq (norm_nonneg _)]
      · intro _ _ hb; simp [zFun, hb]
      · intro h0; exact absurd (Finset.mem_univ _) h0).trans ?_
    simp only [zFun, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hfactor : star (β1 lam / χ1 lam) - ((1 / 8 : ℝ) : ℂ) * star (β1 lam) =
        star (β1 lam / χ1 lam) * (1 - ((1 / 8 : ℝ) : ℂ) * star (χ1 lam)) := by
      rw [mul_sub, mul_one, star_div₀]
      congr 1
      have hχs : star (χ1 lam) ≠ 0 := star_ne_zero.mpr hχ
      calc ((1 / 8 : ℝ) : ℂ) * star (β1 lam)
          = (((1 / 8 : ℝ) : ℂ) * star (β1 lam)) * (star (χ1 lam) / star (χ1 lam)) := by
              rw [div_self hχs, mul_one]
        _ = star (β1 lam) / star (χ1 lam) * (((1 / 8 : ℝ) : ℂ) * star (χ1 lam)) := by ring
    rw [hfactor, norm_mul, norm_star, norm_div, ← mul_assoc,
      show Real.sqrt (w1 lam) * (‖β1 lam‖ / ‖χ1 lam‖) = 1 by
        rw [gmSpectralWeight_def, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (norm_nonneg _)]
        field_simp [norm_ne_zero_iff.mpr hχ, norm_ne_zero_iff.mpr hβ], one_mul]
    have hχle : ‖χ1 lam‖ ≤ 2 := by
      nlinarith [gm1_freqChar_norm_sq_le_four lam, norm_nonneg (χ1 lam)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), norm_star]; linarith
  have hcross_zero : inner ℂ (hz_memLp.toLp zFun) (hmem.toLp (spectralSqrtApply p h)) = 0 := by
    refine (Submodule.topologicalClosure_minimal _
      (t := LinearMap.ker (innerSL ℂ (hz_memLp.toLp zFun)).toLinearMap) ?_
      (innerSL ℂ (hz_memLp.toLp zFun)).isClosed_ker) hcl
    rw [Submodule.span_le]; rintro _ ⟨k, l, hm, rfl⟩
    change inner ℂ (hz_memLp.toLp zFun) (hm.toLp _) = 0; rw [L2.inner_def]
    rw [integral_congr_ae (show ∀ᵐ lam ∂spectralBaseMeasure,
        inner ℂ ((hz_memLp.toLp zFun) lam) ((hm.toLp _) lam) = if l = ⟨0, hT⟩ then
          Complex.exp (-Complex.I * (lam : ℂ) * ((k + 1 : ℕ) : ℂ)) *
            (1 - ((1 / 8 : ℝ) : ℂ) * χ1 lam) else 0 by
      filter_upwards [hz_memLp.coeFn_toLp, hm.coeFn_toLp, hpos_sb] with lam hz1 hm1 ⟨hχ, hβ, hw_p⟩
      rw [hz1, hm1, witness_sqrtApply_eq hT hχ hβ hw_p, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Finset.sum_eq_single ⟨0, hT⟩]
      · simp only [Pi.star_apply, zFun, ↓reduceIte, pastSpectralGen_def, Pi.single_apply,
          star_mul, Complex.star_def, Complex.conj_ofReal, star_sub, starRingEnd_self_apply]
        by_cases hl : l = ⟨0, hT⟩
        · subst hl; simp only [↓reduceIte]
          field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw_p).ne', hχ, hβ]
        · simp [Ne.symm hl, hl]
      · intro _ _ hb; simp [zFun, hb]
      · intro h0; exact absurd (Finset.mem_univ _) h0)]
    by_cases hl : l = ⟨0, hT⟩
    · simp only [hl, ↓reduceIte, spectralBaseMeasure_def, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)),
        integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      rw [show (fun lam : ℝ ↦ Complex.exp (-Complex.I * (lam : ℂ) * ((k + 1 : ℕ) : ℂ)) *
          (1 - ((1 / 8 : ℝ) : ℂ) * χ1 lam)) = fun lam : ℝ ↦ ((7 / 8 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (lam : ℂ) * ((k + 1 : ℕ) : ℂ)) +
          ((1 / 8 : ℝ) : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * ((k + 2 : ℕ) : ℂ)) from
        funext fun lam ↦ by
          rw [gm1_freqChar]
          have hadd : Complex.exp (-Complex.I * (lam : ℂ) * ((k + 1 : ℕ) : ℂ)) *
              Complex.exp (-Complex.I * (lam : ℂ)) =
              Complex.exp (-Complex.I * (lam : ℂ) * ((k + 2 : ℕ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          set e1 := Complex.exp (-Complex.I * (lam : ℂ) * ((k + 1 : ℕ) : ℂ))
          set e0 := Complex.exp (-Complex.I * (lam : ℂ))
          set e2 := Complex.exp (-Complex.I * (lam : ℂ) * ((k + 2 : ℕ) : ℂ))
          push_cast; linear_combination (1 / 8 : ℂ) * hadd,
        intervalIntegral.integral_add
          ((Continuous.intervalIntegrable (by fun_prop) _ _).const_mul _)
          ((Continuous.intervalIntegrable (by fun_prop) _ _).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_exp_neg_I_succ k, integral_exp_neg_I_succ (k + 1)]; simp
    · simp [hl]
  have hpt : ∀ h' : ℝ → Fin T → ℂ, ∀ᵐ lam ∂spectralBaseMeasure,
      minimaxMSEIntegrand gm1 gm1 gm1 (witnessA hT) h' (witnessF0 hT) (witnessG0 hT) lam =
        (9 / 8 - ‖χ1 lam‖ ^ 2 / 8) + ‖spectralSqrtApply p h' lam‖ ^ 2 -
          2 * (inner ℂ (zFun lam) (spectralSqrtApply p h' lam)).re := fun h' ↦ by
    filter_upwards [hpos_sb] with lam ⟨hχ, hβ, hw_p⟩
    unfold witnessF0 witnessG0
    rw [minimaxMSEIntegrand_def, dotProduct_P0_mulVec_star, dotProduct_P0_mulVec_star]
    set χ := χ1 lam; set β := β1 lam; set w := w1 lam; set u₀ := h' lam ⟨0, hT⟩
    have hvF : vecResidF gm1 gm1 gm1 (witnessA hT) h' lam ⟨0, hT⟩ = χ / β - u₀ := by
      rw [vecResidF_apply, show gmCoeffTransform gm1 gm1 gm1 (witnessA hT) = witnessA hT from
        funext (witness_gmCoeffTransform hT), witness_antiCausal_A]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, witnessE0, Pi.single_eq_same, mul_one]
      rfl
    have hvG : vecResidG gm1 gm1 gm1 (witnessA hT) h' lam ⟨0, hT⟩ =
        -Complex.exp (-Complex.I * (lam : ℂ)) - β * u₀ := by
      rw [vecResidG_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvF, witness_antiCausal_A,
        witnessE0, Pi.single_eq_same, mul_sub, mul_div_cancel₀ _ hβ,
        show χ = 1 - Complex.exp (-Complex.I * (lam : ℂ)) from gm1_freqChar lam]; ring
    have hsq_u : ‖spectralSqrtApply p h' lam‖ ^ 2 = w⁻¹ * Complex.normSq u₀ := by
      dsimp only [p]; rw [witness_sqrtApply_eq hT hχ hβ hw_p, EuclideanSpace.norm_sq_eq,
        Finset.sum_eq_single ⟨0, hT⟩]
      · simp only [↓reduceIte, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, mul_pow,
          inv_pow, sq_abs, Complex.normSq_eq_norm_sq]
        change ((Real.sqrt w) ^ 2)⁻¹ * ‖u₀‖ ^ 2 = w⁻¹ * ‖u₀‖ ^ 2; rw [Real.sq_sqrt hw_p.le]
      · intro _ _ hb; simp [hb]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hinn : inner ℂ (zFun lam) (spectralSqrtApply p h' lam) =
        (β / χ - ((1 / 8 : ℝ) : ℂ) * β) * u₀ := by
      dsimp only [p]; rw [witness_sqrtApply_eq hT hχ hβ hw_p,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single ⟨0, hT⟩]
      · simp only [Pi.star_apply, zFun, ↓reduceIte, star_mul, Complex.star_def,
          Complex.conj_ofReal, star_sub, starRingEnd_self_apply]
        change ((Real.sqrt w : ℂ)⁻¹ * u₀) *
          ((β / χ - β * ((1 / 8 : ℝ) : ℂ)) * (Real.sqrt w : ℂ)) = _
        field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw_p).ne']
      · intro _ _ hb; simp [zFun, hb]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hw_def : w = Complex.normSq χ / Complex.normSq β := by
      simp only [w, χ, β, gmSpectralWeight_def, Complex.normSq_eq_norm_sq]
    have hχ2 : Complex.normSq χ ≠ 0 := (Complex.normSq_pos.mpr hχ).ne'
    have hβ2 : Complex.normSq β ≠ 0 := (Complex.normSq_pos.mpr hβ).ne'
    have hexp1 : Complex.normSq (-Complex.exp (-Complex.I * (lam : ℂ))) = 1 := by
      rw [Complex.normSq_neg, Complex.normSq_eq_norm_sq,
        show -Complex.I * (lam : ℂ) = ((-lam : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]; simp
    have hcross_c : (((w⁻¹ * (1 - ‖χ‖ ^ 2 / 8) : ℝ) : ℂ) * star (χ / β) +
        ((1 / 8 : ℝ) : ℂ) * (star (-Complex.exp (-Complex.I * (lam : ℂ))) * β)) =
        β / χ - ((1 / 8 : ℝ) : ℂ) * β := by
      have hχs : (Complex.normSq χ : ℂ) = χ * star χ := by rw [Complex.star_def, Complex.mul_conj]
      have hβs : (Complex.normSq β : ℂ) = β * star β := by rw [Complex.star_def, Complex.mul_conj]
      rw [show star (-Complex.exp (-Complex.I * (lam : ℂ))) = star χ - 1 by
          rw [show χ = 1 - Complex.exp (-Complex.I * (lam : ℂ)) from gm1_freqChar lam, star_sub,
            star_one, star_neg]; ring,
        star_div₀, hw_def, ← Complex.normSq_eq_norm_sq]; push_cast; rw [hχs, hβs]
      field_simp [hχ, hβ, star_ne_zero.mpr hχ, star_ne_zero.mpr hβ]; ring
    have hcross_re : w⁻¹ * (1 - Complex.normSq χ / 8) * (star (χ / β) * u₀).re +
        (1 / 8 : ℝ) * (star (-Complex.exp (-Complex.I * (lam : ℂ))) * (β * u₀)).re =
        ((β / χ - ((1 / 8 : ℝ) : ℂ) * β) * u₀).re := by
      rw [← hcross_c, add_mul, Complex.add_re, mul_assoc (((w⁻¹ * (1 - ‖χ‖ ^ 2 / 8) : ℝ) : ℂ)),
        Complex.re_ofReal_mul, mul_assoc (((1 / 8 : ℝ) : ℂ)), Complex.re_ofReal_mul,
        mul_assoc (star _), Complex.normSq_eq_norm_sq χ]
    rw [hvF, hvG, normSq_sub_eq, normSq_sub_eq, hexp1, map_div₀, map_mul, hsq_u, hinn,
      ← Complex.normSq_eq_norm_sq χ]
    have hconst : w⁻¹ * (1 - Complex.normSq χ / 8) * (Complex.normSq χ / Complex.normSq β) +
        1 / 8 = 9 / 8 - Complex.normSq χ / 8 := by rw [hw_def]; field_simp [hχ2, hβ2]; ring
    have hquad : w⁻¹ * (1 - Complex.normSq χ / 8) * Complex.normSq u₀ +
        1 / 8 * (Complex.normSq β * Complex.normSq u₀) = w⁻¹ * Complex.normSq u₀ := by
      rw [hw_def]; field_simp [hχ2, hβ2]; ring
    linarith
  have hsb_int : ∀ φ : ℝ → ℝ, (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, φ lam =
      ∫ lam, φ lam ∂spectralBaseMeasure := fun φ ↦ by
    rw [spectralBaseMeasure_def, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)), smul_eq_mul,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Icc_eq_integral_Ioc]
  rw [minimaxMSE_def, minimaxMSE_def, hsb_int, hsb_int]
  have h0_ae : ∀ᵐ lam ∂spectralBaseMeasure,
      minimaxMSEIntegrand gm1 gm1 gm1 (witnessA hT) 0 (witnessF0 hT) (witnessG0 hT) lam =
        9 / 8 - ‖χ1 lam‖ ^ 2 / 8 := (hpt 0).mono fun _ hlam ↦ by
    rw [hlam, show spectralSqrtApply p 0 _ = 0 by ext i; simp [spectralSqrtApply_def]]; simp
  have hi0 : Integrable (fun lam ↦ 9 / 8 - ‖χ1 lam‖ ^ 2 / 8) spectralBaseMeasure := by
    rw [spectralBaseMeasure_def]
    exact (continuous_const.sub (((continuous_gmFreqChar gm1 gm1 _).norm.pow 2).div_const
      8)).integrableOn_Icc.smul_measure ENNReal.ofReal_ne_top
  have hi1 : Integrable (fun lam ↦ ‖spectralSqrtApply p h lam‖ ^ 2) spectralBaseMeasure :=
    hmem.norm.integrable_sq
  have hi_inn : Integrable (fun lam ↦ inner ℂ (zFun lam) (spectralSqrtApply p h lam))
      spectralBaseMeasure :=
    (L2.integrable_inner (hz_memLp.toLp zFun) (hmem.toLp (spectralSqrtApply p h))).congr <| by
      filter_upwards [hz_memLp.coeFn_toLp, hmem.coeFn_toLp] with lam h1 h2; rw [h1, h2]
  have hi2 : Integrable (fun lam ↦ 2 * (inner ℂ (zFun lam) (spectralSqrtApply p h lam)).re)
      spectralBaseMeasure := (Complex.reCLM.integrable_comp hi_inn).const_mul 2
  have hint2 : ∫ lam, 2 * (inner ℂ (zFun lam) (spectralSqrtApply p h lam)).re
      ∂spectralBaseMeasure = 0 := by
    rw [integral_const_mul,
      show (fun lam ↦ (inner ℂ (zFun lam) (spectralSqrtApply p h lam)).re) =
        fun lam ↦ Complex.reCLM (inner ℂ (zFun lam) (spectralSqrtApply p h lam)) from rfl,
      Complex.reCLM.integral_comp_comm hi_inn,
      show ∫ lam, inner ℂ (zFun lam) (spectralSqrtApply p h lam) ∂spectralBaseMeasure =
          inner ℂ (hz_memLp.toLp zFun) (hmem.toLp (spectralSqrtApply p h)) by
        rw [L2.inner_def]; exact integral_congr_ae <| by
          filter_upwards [hz_memLp.coeFn_toLp, hmem.coeFn_toLp] with lam h1 h2; rw [h1, h2],
      hcross_zero]; simp
  have hsub_int := integral_sub (hi0.add hi1) hi2; have hadd_int := integral_add hi0 hi1
  simp only [Pi.add_apply] at hsub_int hadd_int
  rw [integral_congr_ae h0_ae, integral_congr_ae (hpt h), hsub_int, hadd_int, hint2, sub_zero]
  have hnn : 0 ≤ ∫ lam, ‖spectralSqrtApply p h lam‖ ^ 2 ∂spectralBaseMeasure :=
    integral_nonneg fun lam ↦ sq_nonneg ‖spectralSqrtApply p h lam‖
  linarith

private lemma witness_core {T : ℕ} (hT : 0 < T) :
    let Df := ClassDf0_2 (T := T) gm1 gm1 gm1 (3 / 4)
    let Dg := ClassDVgU_2 (witnessV hT) (witnessU hT) (1 / 8)
    let h₀ := factorizedSpectralChar gm1 gm1 gm1 (witnessIdFactor T) (witnessIdFactor T)
      (witnessNoiseFactor T) (witnessA hT)
    witnessF0 hT ∈ Df ∧ witnessG0 hT ∈ Dg ∧
    IsKktDf0_2 gm1 gm1 gm1 (weightMatFFact gm1 gm1 gm1 (witnessIdFactor T) (witnessIdFactor T)
      (witnessNoiseFactor T) (witnessA hT)) (witnessF0 hT) 1 ∧
    IsKktDVgU_2 (witnessV hT) (witnessU hT) (weightMatGFact gm1 gm1 gm1 (witnessIdFactor T)
      (witnessIdFactor T) (witnessNoiseFactor T) (witnessA hT)) (witnessG0 hT) 1 0 0 ∧
    IsOptimalSpectralChar gm1 gm1 gm1 (witnessA hT) (witnessF0 hT) (witnessG0 hT) h₀ ∧
    (0 : Module.Dual ℝ _) ∈ TauCeti.subdifferential (densityDualPairing T)
      (constrainedObj (Df ×ˢ Dg) (fun fg ↦ -minimaxMSE gm1 gm1 gm1 (witnessA hT) h₀ fg.1 fg.2))
      (witnessF0 hT, witnessG0 hT) ∧
    IsSaddlePoint gm1 gm1 gm1 (witnessA hT) Df Dg h₀ (witnessF0 hT) (witnessG0 hT) ∧
    IsMinimaxRobust gm1 gm1 gm1 (witnessA hT) Df Dg h₀ ∧
    IsSaddlePoint gm1 gm1 gm1 (witnessA hT) Df {witnessG0 hT} h₀ (witnessF0 hT) (witnessG0 hT) ∧
    IsMinimaxRobust gm1 gm1 gm1 (witnessA hT) Df {witnessG0 hT} h₀ := by
  intro Df Dg h₀
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hpi0 : (2 * Real.pi) ≠ 0 := by positivity
  have hf₀_mem : witnessF0 hT ∈ Df := by
    rw [mem_classDf0_2_iff]
    have hae_uIoc : ∀ᵐ lam ∂volume.restrict (Set.uIoc (-Real.pi) Real.pi), 0 < w1 lam := by
      rw [Set.uIoc_of_le hpi]
      exact ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self
        (gm1_weight_ae_pos.mono fun _ h ↦ h.2.2)
    refine ⟨isSpectralDensityOnIcc_iff.mpr ⟨gm1_weight_ae_pos.mono fun lam ⟨_, _, hw_p⟩ ↦ by
        unfold witnessF0; rw [Complex.coe_smul]
        exact (witnessP0_posSemidef hT).smul <|
          mul_nonneg (inv_nonneg.mpr hw_p.le) (by linarith [gm1_freqChar_norm_sq_le_four lam]),
      fun _ _ ↦ ((Complex.continuous_ofReal.measurable.comp (gm1_weight_measurable.inv.mul
        (measurable_const.sub (((continuous_gmFreqChar gm1 gm1 _).measurable.norm.pow_const
          2).div_const 8)))).mul measurable_const).aemeasurable⟩,
      hasWeightedMomentIntegrable_iff.mpr fun _ _ ↦ (((Complex.continuous_ofReal.comp
        (continuous_const.sub (((continuous_gmFreqChar gm1 gm1 _).norm.pow 2).div_const 8))).mul
        continuous_const).intervalIntegrable _ _).congr_ae <| hae_uIoc.mono fun lam hw_p ↦ by
        simp only [witnessF0_def, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
          ← Complex.ofReal_mul]; rw [mul_inv_cancel₀ hw_p.ne', one_mul]; rfl, ?_⟩
    rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp <|
        hae_uIoc.mono fun lam hw_p ↦ by
          change w1 lam * (witnessF0 hT lam).trace.re = (3 / 4 : ℝ) + (1 / 4 : ℝ) * Real.cos lam
          simp only [witnessF0, Matrix.trace_smul, witnessP0_trace, smul_eq_mul, mul_one,
            Complex.ofReal_re]; rw [mul_inv_cancel_left₀ hw_p.ne', gm1_freqChar_norm_sq]; ring),
      intervalIntegral.integral_add intervalIntegrable_const
        ((Real.continuous_cos.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_cos,
      Real.sin_pi, Real.sin_neg, Real.sin_pi]
    simp only [smul_eq_mul]; field_simp [hpi0]; ring
  have hg₀_mem : witnessG0 hT ∈ Dg := by
    rw [mem_classDVgU_2_iff]
    refine ⟨isSpectralDensityOnIcc_iff.mpr ⟨Eventually.of_forall fun _ ↦ by
        unfold witnessG0; rw [Complex.coe_smul]; exact (witnessP0_posSemidef hT).smul (by norm_num),
      fun _ _ ↦ aemeasurable_const⟩,
      hasMomentIntegrable_iff.mpr fun _ _ ↦ intervalIntegrable_const,
      Eventually.of_forall fun _ ↦ by
        simp only [witnessV, witnessG0, witnessU, Matrix.trace_smul, witnessP0_trace, smul_eq_mul,
          mul_one, Complex.ofReal_re]; norm_num, ?_⟩
    simp only [witnessG0, Matrix.trace_smul, witnessP0_trace, smul_eq_mul, mul_one,
      Complex.ofReal_re, intervalIntegral.integral_const, smul_eq_mul]; field_simp [hpi0]; ring
  have hkktF : IsKktDf0_2 gm1 gm1 gm1 (weightMatFFact gm1 gm1 gm1 (witnessIdFactor T)
      (witnessIdFactor T) (witnessNoiseFactor T) (witnessA hT)) (witnessF0 hT) 1 :=
    (isKktDf0_2_iff ..).mpr <| (isKktDf0_1_iff ..).mpr
      ⟨Eventually.of_forall fun lam ↦ by
        rw [witness_weightMatFFact, Complex.ofReal_one, one_smul, ← smul_sub, Complex.coe_smul]
        exact (witnessP0_one_sub_posSemidef hT).smul (gmSpectralWeight_nonneg gm1 gm1 _ lam),
      Eventually.of_forall fun lam ↦ by
        unfold witnessF0
        rw [witness_weightMatFFact, Complex.ofReal_one, one_smul, ← smul_sub,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, witnessP0_mul_self,
          sub_self]; simp⟩
  have hkktG : IsKktDVgU_2 (witnessV hT) (witnessU hT) (weightMatGFact gm1 gm1 gm1
      (witnessIdFactor T) (witnessIdFactor T) (witnessNoiseFactor T) (witnessA hT))
      (witnessG0 hT) 1 0 0 := (isKktDVgU_2_iff ..).mpr <| Eventually.of_forall fun _ ↦
    ⟨by simp only [Pi.zero_apply, add_zero, Complex.ofReal_one, one_smul, witness_weightMatGFact]
        exact witnessP0_one_sub_posSemidef hT,
     by simp only [Pi.zero_apply, add_zero, Complex.ofReal_one, one_smul, witness_weightMatGFact,
          witnessG0, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, witnessP0_mul_self, sub_self,
          smul_zero, Matrix.trace_zero, Complex.zero_re], le_rfl, le_rfl, by simp, by simp⟩
  have h0_eq : h₀ = 0 := witness_factorizedSpectralChar hT
  have hopt0 : IsOptimalSpectralChar gm1 gm1 gm1 (witnessA hT) (witnessF0 hT) (witnessG0 hT) h₀ :=
    h0_eq ▸ witness_isOptimalSpectralChar hT
  have hadm : h₀ ∈ AdmissibleSpectralChars gm1 gm1 gm1 Df Dg :=
    (mem_admissibleSpectralChars_iff ..).mpr fun _ _ _ _ ↦ h0_eq ▸ inPastSpectralSubspace_zero ..
  have hiF : ∀ f ∈ Df, IntervalIntegrable (fun lam ↦ (weightMatFFact gm1 gm1 gm1
      (witnessIdFactor T) (witnessIdFactor T) (witnessNoiseFactor T) (witnessA hT) lam *
      f lam).trace.re) volume (-Real.pi) Real.pi := fun f hf ↦
    (intervalIntegrable_re_wit <| hasWeightedMomentIntegrable_iff.mp
      ((mem_classDf0_2_iff gm1 gm1 gm1 _ f).mp hf).2.1 ⟨0, hT⟩ ⟨0, hT⟩).congr fun _ _ ↦ by
      rw [witness_weightMatFFact, Matrix.smul_mul, Matrix.trace_smul, witnessP0_mul_trace,
        smul_eq_mul]
  have hiG : ∀ g ∈ Dg, IntervalIntegrable (fun lam ↦ (weightMatGFact gm1 gm1 gm1
      (witnessIdFactor T) (witnessIdFactor T) (witnessNoiseFactor T) (witnessA hT) lam *
      g lam).trace.re) volume (-Real.pi) Real.pi := fun g hg ↦
    (intervalIntegrable_re_wit <| hasMomentIntegrable_iff.mp
      ((mem_classDVgU_2_iff _ _ _ g).mp hg).2.1 ⟨0, hT⟩ ⟨0, hT⟩).congr fun _ _ ↦ by
      rw [witness_weightMatGFact, witnessP0_mul_trace]
  obtain ⟨q_d, hq_eq, hsub_q⟩ := exists_dual_zero_mem_subdifferential_of_trace_max hf₀_mem hg₀_mem
    hiF hiG (fun f hf ↦ traceIntegral_le_of_kktDf0_2 hf₀_mem hf hkktF (hiF f hf) (hiF _ hf₀_mem))
    (fun g hg ↦ traceIntegral_le_of_kktDVgU_2 hg₀_mem hg hkktG (hiG g hg) (hiG _ hg₀_mem))
  have hsub : (0 : Module.Dual ℝ _) ∈ TauCeti.subdifferential (densityDualPairing T)
      (constrainedObj (Df ×ˢ Dg) (fun fg ↦ -minimaxMSE gm1 gm1 gm1 (witnessA hT) h₀ fg.1 fg.2))
      (witnessF0 hT, witnessG0 hT) :=
    zero_mem_subdifferential_congr_on (densityDualPairing T) (fun fg hfg ↦ by
      rw [hq_eq fg.1 hfg.1 fg.2 hfg.2,
        minimaxMSE_factorized_eq_linearizedFact gm1 gm1 gm1 (witnessIdFactor T) (witnessIdFactor T)
          (witnessNoiseFactor T) fg.1 fg.2
          (isSummableMatrixSeq_iff.mpr <| summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
            simp [witnessIdFactor_def, Finset.mem_singleton.not.mp hk])
          ((isTwoSidedInverseFactor_iff ..).mpr ⟨(isLeftInverseFactor_iff ..).mpr fun _ ↦ by
            rw [witness_causal_id, mul_one], fun _ ↦ by rw [witness_causal_id, mul_one]⟩)
          (fun _ ↦ summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
            rw [witness_gmCoeffTransform]; simp [witnessA, Finset.mem_singleton.not.mp hk])
          (gm1_weight_ae_pos.mono fun _ h ↦ h.2.1),
        linearizedMSEFact_eq_trace_integral, traceIntegral_def, traceIntegral_def, ← mul_add,
        ← intervalIntegral.integral_add (hiF fg.1 hfg.1) (hiG fg.2 hfg.2)]) hsub_q
  have hsad := isSaddlePoint_of_zero_mem_subdifferential (densityDualPairing T) hadm hopt0 hsub
  have hrob : ∀ {Dg' : Set (ℝ → Matrix (Fin T) (Fin T) ℂ)},
      IsSaddlePoint gm1 gm1 gm1 (witnessA hT) Df Dg' h₀ (witnessF0 hT) (witnessG0 hT) →
      IsMinimaxRobust gm1 gm1 gm1 (witnessA hT) Df Dg' h₀ := fun hs ↦ by
    obtain ⟨ha', hf', hg', hmin', hmax'⟩ := (isSaddlePoint_iff ..).mp hs
    refine (isMinimaxRobust_iff ..).mpr ⟨ha', ⟨_, fun _ ⟨f, hf, g, hg, hx⟩ ↦ hx ▸ hmax' f hf g hg⟩,
      fun h hh M hM ↦ ?_⟩
    rw [worstCaseMSE_def]
    refine (csSup_le ⟨_, Set.mem_ofPred.mpr ⟨_, hf', _, hg', rfl⟩⟩ fun _ hm ↦ ?_).trans
      ((hmin' h hh).trans (hM _ hf' _ hg'))
    rcases Set.mem_ofPred.mp hm with ⟨f, hf, g, hg, rfl⟩; exact hmax' f hf g hg
  have hsad_known : IsSaddlePoint gm1 gm1 gm1 (witnessA hT) Df {witnessG0 hT} h₀
      (witnessF0 hT) (witnessG0 hT) := by
    obtain ⟨_, hf', hg', _, hmax'⟩ := (isSaddlePoint_iff ..).mp hsad
    exact (isSaddlePoint_iff ..).mpr ⟨(mem_admissibleSpectralChars_iff ..).mpr fun _ _ _ _ ↦
        h0_eq ▸ inPastSpectralSubspace_zero .., hf', Set.mem_singleton _,
      fun h hh ↦ ((isOptimalSpectralChar_iff ..).mp hopt0).2 h
        ((mem_admissibleSpectralChars_iff ..).mp hh _ hf' _ (Set.mem_singleton _)),
      fun f hf g hg ↦ by rw [Set.mem_singleton_iff.mp hg]; exact hmax' f hf _ hg'⟩
  exact ⟨hf₀_mem, hg₀_mem, hkktF, hkktG, hopt0, hsub, hsad, hrob hsad, hsad_known, hrob hsad_known⟩
end WitnessHelpers

/-- **Intended-domain non-vacuity at $T = 1$** for Theorems 4.2 and 4.3 with GM(1,1,1) parameters
$d = s = \mu = ![1]$: strictly positive-definite $f^0, g^0$ a.e. jointly realize `ClassDf0_2`,
`ClassDVgU_2`, `IsKktDf0_2`, `IsKktDVgU_2`, `IsOptimalSpectralChar`, `TauCeti.subdifferential`,
`IsSaddlePoint`, and `IsMinimaxRobust` (for both unknown-noise and known-noise problems). -/
theorem nonvacuity_T1_thm_4_2_and_4_3 :
    let hT : 0 < 1 := by omega
    let Df := ClassDf0_2 (T := 1) gm1 gm1 gm1 (3 / 4)
    let Dg := ClassDVgU_2 (witnessV hT) (witnessU hT) (1 / 8)
    let h₀ := factorizedSpectralChar gm1 gm1 gm1 (witnessIdFactor 1) (witnessIdFactor 1)
      (witnessNoiseFactor 1) (witnessA hT)
    (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (witnessF0 hT lam).PosDef ∧ (witnessG0 hT lam).PosDef) ∧
    witnessF0 hT ∈ Df ∧ witnessG0 hT ∈ Dg ∧
    IsKktDf0_2 gm1 gm1 gm1 (weightMatFFact gm1 gm1 gm1 (witnessIdFactor 1) (witnessIdFactor 1)
      (witnessNoiseFactor 1) (witnessA hT)) (witnessF0 hT) 1 ∧
    IsKktDVgU_2 (witnessV hT) (witnessU hT) (weightMatGFact gm1 gm1 gm1 (witnessIdFactor 1)
      (witnessIdFactor 1) (witnessNoiseFactor 1) (witnessA hT)) (witnessG0 hT) 1 0 0 ∧
    IsOptimalSpectralChar gm1 gm1 gm1 (witnessA hT) (witnessF0 hT) (witnessG0 hT) h₀ ∧
    (0 : Module.Dual ℝ _) ∈ TauCeti.subdifferential (densityDualPairing 1)
      (constrainedObj (Df ×ˢ Dg) (fun fg ↦ -minimaxMSE gm1 gm1 gm1 (witnessA hT) h₀ fg.1 fg.2))
      (witnessF0 hT, witnessG0 hT) ∧
    IsSaddlePoint gm1 gm1 gm1 (witnessA hT) Df Dg h₀ (witnessF0 hT) (witnessG0 hT) ∧
    IsMinimaxRobust gm1 gm1 gm1 (witnessA hT) Df Dg h₀ ∧
    IsSaddlePoint gm1 gm1 gm1 (witnessA hT) Df {witnessG0 hT} h₀ (witnessF0 hT) (witnessG0 hT) ∧
    IsMinimaxRobust gm1 gm1 gm1 (witnessA hT) Df {witnessG0 hT} h₀ := by
  dsimp only
  refine ⟨gm1_weight_ae_pos.mono fun lam ⟨_, _, hw_p⟩ ↦ ⟨?_, ?_⟩, witness_core (T := 1) (by omega)⟩
  · unfold witnessF0; rw [witnessP0_eq_one_of_one, Complex.coe_smul]
    exact Matrix.PosDef.one.smul <| mul_pos (inv_pos.mpr hw_p)
      (by linarith [gm1_freqChar_norm_sq_le_four lam])
  · unfold witnessG0; rw [witnessP0_eq_one_of_one, Complex.coe_smul]
    exact Matrix.PosDef.one.smul (by norm_num)

/-- **Intended-domain non-vacuity at $T = 2$** for the PSD-cone KKT formulation with GM(1,1,1)
parameters $d = s = \mu = ![1]$: jointly realizes `ClassDf0_2`, `ClassDVgU_2`, `IsKktDf0_2`,
`IsKktDVgU_2`, `IsOptimalSpectralChar`, `TauCeti.subdifferential`, `IsSaddlePoint`, and
`IsMinimaxRobust` WITH strictly nonzero PSD-cone slack a.e. (where Erratum 3 proves matrix
equality has no solution). -/
theorem nonvacuity_T2_psd_kkt_saddlePoint :
    let hT : 0 < 2 := by omega
    let Df := ClassDf0_2 (T := 2) gm1 gm1 gm1 (3 / 4)
    let Dg := ClassDVgU_2 (witnessV hT) (witnessU hT) (1 / 8)
    let h₀ := factorizedSpectralChar gm1 gm1 gm1 (witnessIdFactor 2) (witnessIdFactor 2)
      (witnessNoiseFactor 2) (witnessA hT)
    (∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (gmSpectralWeight gm1 gm1 (fun j ↦ (gm1 j : ℤ)) lam : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        weightMatFFact gm1 gm1 gm1 (witnessIdFactor 2) (witnessIdFactor 2)
          (witnessNoiseFactor 2) (witnessA hT) lam ≠ 0 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ) - weightMatGFact gm1 gm1 gm1 (witnessIdFactor 2)
          (witnessIdFactor 2) (witnessNoiseFactor 2) (witnessA hT) lam ≠ 0) ∧
    witnessF0 hT ∈ Df ∧ witnessG0 hT ∈ Dg ∧
    IsKktDf0_2 gm1 gm1 gm1 (weightMatFFact gm1 gm1 gm1 (witnessIdFactor 2) (witnessIdFactor 2)
      (witnessNoiseFactor 2) (witnessA hT)) (witnessF0 hT) 1 ∧
    IsKktDVgU_2 (witnessV hT) (witnessU hT) (weightMatGFact gm1 gm1 gm1 (witnessIdFactor 2)
      (witnessIdFactor 2) (witnessNoiseFactor 2) (witnessA hT)) (witnessG0 hT) 1 0 0 ∧
    IsOptimalSpectralChar gm1 gm1 gm1 (witnessA hT) (witnessF0 hT) (witnessG0 hT) h₀ ∧
    (0 : Module.Dual ℝ _) ∈ TauCeti.subdifferential (densityDualPairing 2)
      (constrainedObj (Df ×ˢ Dg) (fun fg ↦ -minimaxMSE gm1 gm1 gm1 (witnessA hT) h₀ fg.1 fg.2))
      (witnessF0 hT, witnessG0 hT) ∧
    IsSaddlePoint gm1 gm1 gm1 (witnessA hT) Df Dg h₀ (witnessF0 hT) (witnessG0 hT) ∧
    IsMinimaxRobust gm1 gm1 gm1 (witnessA hT) Df Dg h₀ := by
  dsimp only
  have hc := witness_core (T := 2) (by omega)
  refine ⟨gm1_weight_ae_pos.mono fun lam ⟨_, _, hw_p⟩ ↦ ⟨?_, ?_⟩, hc.1, hc.2.1, hc.2.2.1,
    hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1⟩
  · rw [witness_weightMatFFact]; intro h0
    have h11 : (gmSpectralWeight gm1 gm1 (fun j ↦ (gm1 j : ℤ)) lam : ℂ) = 0 := by
      simpa [witnessP0, witnessE0, Matrix.vecMulVec_apply] using congrFun (congrFun h0 1) 1
    exact hw_p.ne' (Complex.ofReal_eq_zero.mp h11)
  · rw [witness_weightMatGFact]; intro h0
    have := congrFun (congrFun h0 1) 1; simp [witnessP0, witnessE0, Matrix.vecMulVec_apply] at this

end NonVacuityWitnesses

end Papers.arxiv_2511_04905
