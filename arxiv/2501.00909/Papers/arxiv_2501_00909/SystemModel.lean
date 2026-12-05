module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongnan Xia, Cunhua Pan, Hong Ren, Zhiyuan
   Yu, Yasheng Jin, Jiangzhou Wang, "RIS-Aided Integrated Sensing and Communication Systems
   under Dual-polarized Channels", arXiv:2501.00909 (v1), https://arxiv.org/abs/2501.00909.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00909.Defs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Dual-Polarized RIS-Aided ISAC System Model

Formalizes Sections II–III of the paper under standard Lean axioms, establishing the probabilistic
and structural foundations behind problem `(P1)`.

## Main declarations

* `transmitSignal`, `transmitPower_eq_integral_properComplexGaussian`: dual-polarized transmit
  signal `x = ∑_k F_k s_k` and derivation of `E[‖x‖²] = ∑_k tr(F_k F_kᴴ)` under
  `s ~ CN(0, I_{2K})` (Eq. (2), line 198).
* `dpDirectChannelCov`, `dpDirectChannelCov_posSemidef`, `dpDirectChannel_coPol_variance`,
  `dpDirectChannel_crossPol_variance`, `dpDirectChannel_xpd_eq`, `dpDirectChannel_xpc_eq_zero`:
  covariance model for the i.i.d. NLoS direct channel `H_{d,k}` and proofs of the XPD ratio and
  vanishing XPC identities (Eqs. (4)–(7), label `XPD`, lines 212–241).
* `ricianDpChannelG_block`, `ricianDpChannelHr_block`, `ricianDpChannelG_xpd_energy`,
  `dpBlockOfMatrix_dpRisMatrix`, `dpRisMatrix_mul_eq_block`,
  `dpBlockOfMatrix_mul_dpRisMatrix_mul`, `effectiveChannel_apply`: block decomposition of the
  Rician DP channels and cascaded RIS link `H_{r,k} Φ G` (Eqs. (3), (9), (11), (12),
  labels `dpchannel`, `Gchannel`, `hchannel`, lines 205–302).
* `vertSelect_mulVec`, `horizSelect_mulVec`, `literalHorizSelectMat`,
  `literalHorizSelect_dim_mismatch`, `literalHorizSelectMat_counterexample`: vector extraction
  identities and counterexamples for the `E₂ = [0_{N_t}, 1_{N_t}]` typo in Eq. (17)
  (label `EvEh`, line 339).
* `norm_sq_steeringVec`, `frobenius_norm_sq_targetResponse`, `radarRayleigh_le`,
  `radarRayleigh_opt_eq`, `radarSnr₁_eq_integral_properComplexGaussian`,
  `radarSnr₂_eq_integral_properComplexGaussian`: ULA steering norm, point-target Frobenius norm,
  MVDR Rayleigh quotient optimality, and Gaussian expectation derivation of `γ₁, γ₂`
  (Eqs. (18)–(23), label `steervector`, lines 342–376).
* `exists_p1_feasible_nontrivial`: explicit nontrivial joint feasibility and strictly positive
  sum-rate witness for `(P1)` with `K = 2, N_t = 2, N_r = 2, L = 2` (Eqs. (24a)–(24e),
  label `optimization_problem`, lines 381–389).

## Source correspondence

* `isac_polarization.tex` (`arXiv:2501.00909v1`), Sections II–III (Eqs. (1)–(24e), lines 174–393).

## Formalization notes

* Eq. (17) (label `EvEh`, `\mathbf{E}_2 = [\mathbf{0}_{N_t}\ \mathbf{1}_{N_t}]`, line 339): by the
  Notation section (line 164), `1_{N_t}` is an `N_t × 1` vector, giving `N_t + 1 ≠ 2 * N_t` columns
  for `N_t ≥ 2` (`literalHorizSelect_dim_mismatch`); even if read as the `N_t × N_t` all-ones matrix
  (`literalHorizSelectMat`), it fails `E₂ E₂ᴴ = I` and `E₁ᴴ E₁ + E₂ᴴ E₂ = I` for `N_t ≥ 2`
  (`literalHorizSelectMat_counterexample`), requiring `horizSelect = [0_{N_t}, I_{N_t}]`.
* Eq. (15) (label `sumrate`, lines 322–324) states the sum rate "in nat/s/Hz" while writing
  `\log_2`; these are related by `sumRateBit_eq_sumRateNat_div_log_two` in `Defs.lean`.
* Eq. (22) (lines 366–367) writes `\sigma_1^2` for `\sigma_r^2` and `x₁ᴴ V₁ᴴ V₁ x` for
  `x₁ᴴ V₁ᴴ V₁ x₁` in step (a).
-/

public section

namespace Papers.arxiv_2501_00909

open Complex Matrix MeasureTheory
open scoped Matrix ComplexOrder

section TransmitSignalPower

open scoped Matrix.Norms.Frobenius

/-- Transmitted dual-polarized signal vector `x(s) = ∑_k F_k s_k` from data symbols `s`. -/
def transmitSignal {K N_t : ℕ} (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (s : Fin K × Fin 2 → ℂ) : Fin 2 × Fin N_t → ℂ :=
  ∑ k, (F k) *ᵥ (fun a ↦ s (k, a))

lemma transmitSignal_def {K N_t : ℕ} (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (s : Fin K × Fin 2 → ℂ) :
    transmitSignal F s = ∑ k, (F k) *ᵥ (fun a ↦ s (k, a)) := by
  rfl

@[simp]
lemma transmitSignal_apply {K N_t : ℕ} (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (s : Fin K × Fin 2 → ℂ) (i : Fin 2 × Fin N_t) :
    transmitSignal F s i = ∑ k, ((F k) *ᵥ (fun a ↦ s (k, a))) i := by
  rw [transmitSignal_def, Finset.sum_apply]

private lemma integral_sum_norm_sq_linear_properComplexGaussian {ι : Type*} [Fintype ι] {K : ℕ}
    (A : Fin K → Matrix ι (Fin 2) ℂ) :
    ∫ s, ∑ i : ι, ‖∑ k : Fin K, ((A k) *ᵥ (fun a ↦ s (k, a))) i‖ ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K × Fin 2 → ℂ) 1 =
      ∑ k : Fin K, ‖A k‖ ^ 2 := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K × Fin 2 → ℂ) 1
  have hI : (1 : Matrix (Fin K × Fin 2) (Fin K × Fin 2) ℂ).PosSemidef :=
    Matrix.PosDef.one.posSemidef
  have hint : ∀ p q : Fin K × Fin 2, Integrable (fun s ↦ s p * star (s q)) μ := fun p q ↦ by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure
        (0 : Fin K × Fin 2 → ℂ) 1 p q
  have hmom : ∀ p q : Fin K × Fin 2,
      ∫ s, s p * star (s q) ∂μ = (1 : Matrix (Fin K × Fin 2) (Fin K × Fin 2) ℂ) p q :=
    fun p q ↦ by
      simpa only [Pi.zero_apply, sub_zero] using
        TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
          (0 : Fin K × Fin 2 → ℂ) hI p q
  let f : ι → (Fin K × Fin 2 → ℂ) → ℂ := fun i s ↦
    ∑ p : Fin K × Fin 2, ∑ q : Fin K × Fin 2,
      (A p.1 i p.2 * star (A q.1 i q.2)) * (s p * star (s q))
  have hf_int : ∀ i : ι, Integrable (f i) μ := fun i ↦
    integrable_finsetSum _ fun p _ ↦
      integrable_finsetSum _ fun q _ ↦ (hint p q).const_mul _
  have hf_re : ∀ i : ι, Integrable (fun s ↦ (f i s).re) μ := fun i ↦ by
    simpa only [RCLike.re_eq_complex_re] using (hf_int i).re
  have hpoint : ∀ (i : ι) (s : Fin K × Fin 2 → ℂ),
      ‖∑ k : Fin K, ((A k) *ᵥ (fun a ↦ s (k, a))) i‖ ^ 2 = (f i s).re := fun i s ↦ by
    have hsum : ∑ k : Fin K, ((A k) *ᵥ (fun a ↦ s (k, a))) i =
        ∑ p : Fin K × Fin 2, A p.1 i p.2 * s p := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun k _ ↦ rfl
    have hmul : (∑ p : Fin K × Fin 2, A p.1 i p.2 * s p) *
        star (∑ p : Fin K × Fin 2, A p.1 i p.2 * s p) = f i s := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [star_mul']
      ring
    rw [hsum, ← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, ← Complex.star_def, hmul]
  have hint_i : ∀ i : ι, ∫ s, (f i s).re ∂μ = ∑ p : Fin K × Fin 2,
      Complex.normSq (A p.1 i p.2) := fun i ↦ by
    have hre : ∫ s, (f i s).re ∂μ = (∫ s, f i s ∂μ).re := by
      simpa only [RCLike.re_eq_complex_re] using integral_re (hf_int i)
    have hf_val : ∫ s, f i s ∂μ = ∑ p : Fin K × Fin 2,
        (Complex.normSq (A p.1 i p.2) : ℂ) := by
      simp only [f]
      rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ (hint p q).const_mul _]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [integral_finsetSum _ fun q _ ↦ (hint p q).const_mul _]
      rw [Finset.sum_eq_single p
        (fun q _ hne ↦ by
          rw [integral_const_mul, hmom p q, Matrix.one_apply_ne hne.symm, mul_zero])
        (fun hp ↦ absurd (Finset.mem_univ p) hp)]
      rw [integral_const_mul, hmom p p, Matrix.one_apply_eq p, mul_one,
        Complex.star_def, Complex.mul_conj]
    rw [hre, hf_val, ← Complex.ofReal_sum, Complex.ofReal_re]
  simp_rw [hpoint]
  rw [integral_finsetSum _ fun i _ ↦ hf_re i]
  simp_rw [hint_i]
  rw [Finset.sum_comm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]

theorem transmitPower_eq_integral_properComplexGaussian {K N_t : ℕ}
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) :
    ∫ s, ∑ i : Fin 2 × Fin N_t, ‖transmitSignal F s i‖ ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K × Fin 2 → ℂ) 1 =
      totalTransmitPower F := by
  simp only [transmitSignal_apply]
  rw [integral_sum_norm_sq_linear_properComplexGaussian F, totalTransmitPower_def]

end TransmitSignalPower

section DirectChannelXpdXpc

/-- Diagonal covariance matrix of the zero-mean i.i.d. NLoS direct channel with XPD parameter
`β₁`. -/
def dpDirectChannelCov (N_t : ℕ) (β₁ : ℝ) :
    Matrix ((Fin 2 × Fin 2) × Fin N_t) ((Fin 2 × Fin 2) × Fin N_t) ℂ :=
  Matrix.diagonal fun x ↦ if x.1.1 = x.1.2 then ((1 - β₁ : ℝ) : ℂ) else (β₁ : ℂ)

lemma dpDirectChannelCov_def (N_t : ℕ) (β₁ : ℝ) :
    dpDirectChannelCov N_t β₁ =
      Matrix.diagonal fun x ↦ if x.1.1 = x.1.2 then ((1 - β₁ : ℝ) : ℂ) else (β₁ : ℂ) := by
  rfl

@[simp]
lemma dpDirectChannelCov_apply (N_t : ℕ) (β₁ : ℝ) (p₁ q₁ p₂ q₂ : Fin 2) (n₁ n₂ : Fin N_t) :
    dpDirectChannelCov N_t β₁ ((p₁, q₁), n₁) ((p₂, q₂), n₂) =
      if ((p₁, q₁), n₁) = ((p₂, q₂), n₂) then
        (if p₁ = q₁ then ((1 - β₁ : ℝ) : ℂ) else (β₁ : ℂ))
      else 0 := by
  rw [dpDirectChannelCov_def, Matrix.diagonal_apply]

theorem dpDirectChannelCov_posSemidef (N_t : ℕ) {β₁ : ℝ} (hβ₀ : 0 ≤ β₁) (hβ₁ : β₁ ≤ 1) :
    (dpDirectChannelCov N_t β₁).PosSemidef := by
  rw [dpDirectChannelCov_def, Matrix.posSemidef_diagonal_iff]
  rintro ⟨⟨p, q⟩, n⟩
  dsimp only
  split_ifs
  · exact RCLike.nonneg_iff.mpr ⟨by simp; linarith, by simp⟩
  · exact RCLike.nonneg_iff.mpr ⟨by simp [hβ₀], by simp⟩

theorem dpDirectChannel_coPol_variance {N_t : ℕ} {β₁ : ℝ} (hβ₀ : 0 ≤ β₁) (hβ₁ : β₁ ≤ 1)
    (p : Fin 2) (n : Fin N_t) :
    ∫ h, ‖h ((p, p), n)‖ ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 (dpDirectChannelCov N_t β₁) =
      1 - β₁ := by
  simpa only [Pi.zero_apply, sub_zero, dpDirectChannelCov_apply, ↓reduceIte,
    Complex.ofReal_re] using
    TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0
      (dpDirectChannelCov_posSemidef N_t hβ₀ hβ₁) ((p, p), n)

theorem dpDirectChannel_crossPol_variance {N_t : ℕ} {β₁ : ℝ} (hβ₀ : 0 ≤ β₁) (hβ₁ : β₁ ≤ 1)
    {p q : Fin 2} (hpq : p ≠ q) (n : Fin N_t) :
    ∫ h, ‖h ((p, q), n)‖ ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 (dpDirectChannelCov N_t β₁) = β₁ := by
  simpa only [Pi.zero_apply, sub_zero, dpDirectChannelCov_apply, ↓reduceIte, hpq,
    Complex.ofReal_re] using
    TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0
      (dpDirectChannelCov_posSemidef N_t hβ₀ hβ₁) ((p, q), n)

theorem dpDirectChannel_xpd_eq {N_t : ℕ} {β₁ : ℝ} (hN : 0 < N_t) (hβ₀ : 0 < β₁) (hβ₁ : β₁ ≤ 1)
    (p : Fin 2) {p' q' : Fin 2} (hpq : p' ≠ q') :
    (∫ h, ∑ n : Fin N_t, ‖h ((p, p), n)‖ ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 (dpDirectChannelCov N_t β₁)) /
    (∫ h, ∑ n : Fin N_t, ‖h ((p', q'), n)‖ ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 (dpDirectChannelCov N_t β₁)) =
    (1 - β₁) / β₁ := by
  have hint : ∀ r s : Fin 2, ∀ n : Fin N_t,
      Integrable (fun h ↦ ‖h ((r, s), n)‖ ^ 2)
        (TauCeti.Probability.properComplexGaussianMeasure 0 (dpDirectChannelCov N_t β₁)) :=
    fun r s n ↦ by
      simpa only [Pi.zero_apply, sub_zero] using
        TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0
          (dpDirectChannelCov N_t β₁) ((r, s), n)
  rw [integral_finsetSum _ fun n _ ↦ hint p p n,
    integral_finsetSum _ fun n _ ↦ hint p' q' n]
  simp_rw [dpDirectChannel_coPol_variance hβ₀.le hβ₁ p,
    dpDirectChannel_crossPol_variance hβ₀.le hβ₁ hpq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hN.ne')

theorem dpDirectChannel_xpc_eq_zero {N_t : ℕ} {β₁ : ℝ} (hβ₀ : 0 ≤ β₁) (hβ₁ : β₁ ≤ 1)
    {p₁ q₁ p₂ q₂ : Fin 2} (hne : (p₁, q₁) ≠ (p₂, q₂)) (n : Fin N_t) :
    ∫ h, h ((p₁, q₁), n) * star (h ((p₂, q₂), n))
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 (dpDirectChannelCov N_t β₁) = 0 := by
  have hidx : ((p₁, q₁), n) ≠ ((p₂, q₂), n) := fun h ↦ hne (Prod.mk.inj h).1
  simpa only [Pi.zero_apply, sub_zero, dpDirectChannelCov_apply, hidx, ↓reduceIte] using
    TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0
      (dpDirectChannelCov_posSemidef N_t hβ₀ hβ₁) ((p₁, q₁), n) ((p₂, q₂), n)

end DirectChannelXpdXpc

section RicianAndCascadedChannels

open scoped Matrix.Norms.Frobenius

theorem ricianDpChannelG_block {L N_t : ℕ} (ω β_LoS β_NLoS : ℝ)
    (G_LoS G_NLoS : Matrix (Fin L) (Fin N_t) ℂ) (p q : Fin 2) :
    dpBlockOfMatrix (ricianDpChannelG ω β_LoS β_NLoS G_LoS G_NLoS) p q =
      let cL := if p = q then Real.sqrt (1 - β_LoS) else Real.sqrt β_LoS
      let cN := if p = q then Real.sqrt (1 - β_NLoS) else Real.sqrt β_NLoS
      ((ricianLosWeight ω * cL : ℝ) : ℂ) • G_LoS +
        ((ricianNlosWeight ω * cN : ℝ) : ℂ) • G_NLoS := by
  rw [ricianDpChannelG_def, dpBlockOfMatrix_dpBlockMatrix]

theorem ricianDpChannelHr_block {L : ℕ} (ω β_LoS β_NLoS : ℝ) (h_LoS h_NLoS : Fin L → ℂ)
    (p q : Fin 2) (l : Fin L) :
    ricianDpChannelHr ω β_LoS β_NLoS h_LoS h_NLoS p (q, l) =
      let cL := if p = q then Real.sqrt (1 - β_LoS) else Real.sqrt β_LoS
      let cN := if p = q then Real.sqrt (1 - β_NLoS) else Real.sqrt β_NLoS
      ((ricianLosWeight ω * cL : ℝ) : ℂ) * h_LoS l +
        ((ricianNlosWeight ω * cN : ℝ) : ℂ) * h_NLoS l := by
  rw [ricianDpChannelHr_def, dpRowBlock_apply]

theorem ricianDpChannelG_xpd_energy {L N_t : ℕ} {ω β_LoS : ℝ} (β_NLoS : ℝ)
    (hω : 0 < ω) (hβ₀ : 0 < β_LoS) (hβ₁ : β_LoS ≤ 1)
    {G_LoS : Matrix (Fin L) (Fin N_t) ℂ} (hG : G_LoS ≠ 0)
    (p : Fin 2) {p' q' : Fin 2} (hpq : p' ≠ q') :
    ‖dpBlockOfMatrix (ricianDpChannelG ω β_LoS β_NLoS G_LoS 0) p p‖ ^ 2 /
      ‖dpBlockOfMatrix (ricianDpChannelG ω β_LoS β_NLoS G_LoS 0) p' q'‖ ^ 2 =
      (1 - β_LoS) / β_LoS := by
  rw [ricianDpChannelG_block, ricianDpChannelG_block]
  simp only [↓reduceIte, hpq, smul_zero, add_zero, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  have hlos : 0 < ricianLosWeight ω := by
    rw [ricianLosWeight_def]
    exact Real.sqrt_pos.mpr (div_pos hω (by linarith))
  have hF : 0 < ‖G_LoS‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hG)
  rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hβ₀.le]
  field_simp [hlos.ne', hF.ne']

lemma dpBlockOfMatrix_dpRisMatrix {L : ℕ} (φ : (Fin 2 × Fin 2) × Fin L → ℂ) (p q : Fin 2) :
    dpBlockOfMatrix (dpRisMatrix φ) p q = Matrix.diagonal fun l ↦ φ ((p, q), l) := by
  ext l₁ l₂
  rw [dpBlockOfMatrix_apply, dpRisMatrix_apply, Matrix.diagonal_apply]

theorem dpRisMatrix_mul_eq_block {L N_t : ℕ} (H_r : Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (φ : (Fin 2 × Fin 2) × Fin L → ℂ) (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ)
    (p q : Fin 2) (j : Fin N_t) :
    (H_r * dpRisMatrix φ * G) p (q, j) =
      ∑ r : Fin 2, ∑ s : Fin 2, ∑ l : Fin L,
        H_r p (r, l) * φ ((r, s), l) * dpBlockOfMatrix G s q l j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ (s : Fin 2) (l : Fin L),
      (H_r * dpRisMatrix φ) p (s, l) * G (s, l) (q, j) =
        ∑ r : Fin 2, H_r p (r, l) * φ ((r, s), l) * dpBlockOfMatrix G s q l j := fun s l ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single l
      (fun l' _ hne ↦ by rw [dpRisMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        mul_zero])
      (fun hl ↦ absurd (Finset.mem_univ l) hl)]
    rw [dpRisMatrix_apply_same, dpBlockOfMatrix_apply]
  simp_rw [hinner]
  have hswap : ∀ s : Fin 2,
      (∑ l : Fin L, ∑ r : Fin 2, H_r p (r, l) * φ ((r, s), l) * dpBlockOfMatrix G s q l j) =
        ∑ r : Fin 2, ∑ l : Fin L,
          H_r p (r, l) * φ ((r, s), l) * dpBlockOfMatrix G s q l j :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap]
  exact Finset.sum_comm

theorem dpBlockOfMatrix_mul_dpRisMatrix_mul {m : Type*} {L : ℕ} {n : Type*}
    (A : Matrix (Fin 2 × m) (Fin 2 × Fin L) ℂ)
    (φ : (Fin 2 × Fin 2) × Fin L → ℂ) (G : Matrix (Fin 2 × Fin L) (Fin 2 × n) ℂ)
    (p q : Fin 2) :
    dpBlockOfMatrix (A * dpRisMatrix φ * G) p q =
      ∑ r : Fin 2, ∑ s : Fin 2,
        dpBlockOfMatrix A p r * Matrix.diagonal (fun l ↦ φ ((r, s), l)) *
          dpBlockOfMatrix G s q := by
  calc
    dpBlockOfMatrix (A * dpRisMatrix φ * G) p q
        = dpBlockOfMatrix (dpBlockMatrix (dpBlockOfMatrix A) *
            dpBlockMatrix (dpBlockOfMatrix (dpRisMatrix φ)) *
            dpBlockMatrix (dpBlockOfMatrix G)) p q := by
          rw [dpBlockMatrix_dpBlockOfMatrix, dpBlockMatrix_dpBlockOfMatrix,
            dpBlockMatrix_dpBlockOfMatrix]
    _ = ∑ s : Fin 2,
          (∑ r : Fin 2, dpBlockOfMatrix A p r * dpBlockOfMatrix (dpRisMatrix φ) r s) *
            dpBlockOfMatrix G s q := by
          rw [dpBlockMatrix_mul, dpBlockMatrix_mul, dpBlockOfMatrix_dpBlockMatrix]
    _ = ∑ s : Fin 2, ∑ r : Fin 2,
          dpBlockOfMatrix A p r * Matrix.diagonal (fun l ↦ φ ((r, s), l)) *
            dpBlockOfMatrix G s q := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Matrix.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [dpBlockOfMatrix_dpRisMatrix]
    _ = ∑ r : Fin 2, ∑ s : Fin 2,
          dpBlockOfMatrix A p r * Matrix.diagonal (fun l ↦ φ ((r, s), l)) *
            dpBlockOfMatrix G s q := Finset.sum_comm

theorem effectiveChannel_apply {N_t L : ℕ} (H_d : Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (H_r : Matrix (Fin 2) (Fin 2 × Fin L) ℂ) (φ : (Fin 2 × Fin 2) × Fin L → ℂ)
    (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ) (p q : Fin 2) (j : Fin N_t) :
    effectiveChannel H_d H_r (dpRisMatrix φ) G p (q, j) =
      H_d p (q, j) + ∑ r : Fin 2, ∑ s : Fin 2, ∑ l : Fin L,
        H_r p (r, l) * φ ((r, s), l) * dpBlockOfMatrix G s q l j := by
  rw [effectiveChannel_def, Matrix.add_apply, dpRisMatrix_mul_eq_block]

end RicianAndCascadedChannels

section SelectionMatricesAndRepairs

lemma vertSelect_mulVec (N_t : ℕ) (x : Fin 2 × Fin N_t → ℂ) (i : Fin N_t) :
    (vertSelect N_t *ᵥ x) i = x (0, i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [vertSelect_apply]

lemma horizSelect_mulVec (N_t : ℕ) (x : Fin 2 × Fin N_t → ℂ) (i : Fin N_t) :
    (horizSelect N_t *ᵥ x) i = x (1, i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [horizSelect_apply]

/-- Literal `N_t × 2 N_t` matrix `[0_{N_t}, 1_{N_t × N_t}]` obtained when interpreting `1_{N_t}`
in Eq. (17) (label `EvEh`, line 339) as a square all-ones matrix rather than `I_{N_t}`. -/
def literalHorizSelectMat (N_t : ℕ) : Matrix (Fin N_t) (Fin 2 × Fin N_t) ℂ :=
  Matrix.of fun _ (p, _) ↦ if p = 1 then 1 else 0

lemma literalHorizSelectMat_def (N_t : ℕ) :
    literalHorizSelectMat N_t = Matrix.of fun _ (p, _) ↦ if p = 1 then 1 else 0 := by
  rfl

@[simp]
lemma literalHorizSelectMat_apply (N_t : ℕ) (i : Fin N_t) (p : Fin 2) (j : Fin N_t) :
    literalHorizSelectMat N_t i (p, j) = if p = 1 then 1 else 0 := by
  rfl

theorem literalHorizSelect_dim_mismatch {N_t : ℕ} (hN : 2 ≤ N_t) : N_t + 1 ≠ 2 * N_t := by
  omega

theorem literalHorizSelectMat_counterexample {N_t : ℕ} (hN : 2 ≤ N_t) :
    literalHorizSelectMat N_t * (literalHorizSelectMat N_t)ᴴ ≠ 1 ∧
      (vertSelect N_t)ᴴ * vertSelect N_t +
        (literalHorizSelectMat N_t)ᴴ * literalHorizSelectMat N_t ≠ 1 := by
  let i₀ : Fin N_t := ⟨0, by omega⟩
  constructor
  · intro h
    have h0 := congrArg (fun M : Matrix (Fin N_t) (Fin N_t) ℂ ↦ M i₀ i₀) h
    have hlhs : (literalHorizSelectMat N_t * (literalHorizSelectMat N_t)ᴴ) i₀ i₀ = (N_t : ℂ) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [Matrix.conjTranspose_apply, literalHorizSelectMat_apply]
    have hrhs : (1 : Matrix (Fin N_t) (Fin N_t) ℂ) i₀ i₀ = 1 := Matrix.one_apply_eq i₀
    rw [hlhs, hrhs] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.natCast_re, Complex.one_re] at hre
    norm_cast at hre
    omega
  · intro h
    have h0 := congrArg
      (fun M : Matrix (Fin 2 × Fin N_t) (Fin 2 × Fin N_t) ℂ ↦ M (1, i₀) (1, i₀)) h
    have hv : ((vertSelect N_t)ᴴ * vertSelect N_t) (1, i₀) (1, i₀) = 0 := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, vertSelect_apply]
    have hl : ((literalHorizSelectMat N_t)ᴴ * literalHorizSelectMat N_t) (1, i₀) (1, i₀) =
        (N_t : ℂ) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, literalHorizSelectMat_apply]
    have hrhs : (1 : Matrix (Fin 2 × Fin N_t) (Fin 2 × Fin N_t) ℂ) (1, i₀) (1, i₀) = 1 :=
      Matrix.one_apply_eq (1, i₀)
    rw [Matrix.add_apply, hv, hl, zero_add, hrhs] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.natCast_re, Complex.one_re] at hre
    norm_cast at hre
    omega

end SelectionMatricesAndRepairs

section SensingMvdrAndRadarSnr

open scoped Matrix.Norms.Frobenius

theorem norm_sq_steeringVec (N : ℕ) (d lam θ : ℝ) :
    ∑ n : Fin N, Complex.normSq (steeringVec N d lam θ n) = N := by
  have h : ∀ n : Fin N, Complex.normSq (steeringVec N d lam θ n) = 1 := fun n ↦ by
    rw [Complex.normSq_eq_norm_sq, norm_steeringVec_apply, one_pow]
  simp_rw [h]
  simp

theorem frobenius_norm_sq_targetResponse (N_r N_t : ℕ) (d lam θ : ℝ) :
    ‖targetResponse N_r N_t d lam θ‖ ^ 2 = (N_r : ℝ) * N_t := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  have h : ∀ (i : Fin N_r) (j : Fin N_t),
      Complex.normSq (targetResponse N_r N_t d lam θ i j) = 1 := fun i j ↦ by
    rw [targetResponse_apply, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      norm_steeringVec_apply, norm_steeringVec_apply, one_pow, mul_one]
  simp_rw [h]
  simp

private lemma star_dotProduct_self_eq_sum_normSq {n : Type*} [Fintype n] (u : n → ℂ) :
    star u ⬝ᵥ u = ((∑ i, Complex.normSq (u i) : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]

private lemma re_star_dotProduct_self_pos {n : Type*} [Fintype n] {u : n → ℂ} (hu : u ≠ 0) :
    0 < (star u ⬝ᵥ u).re := by
  rw [star_dotProduct_self_eq_sum_normSq, Complex.ofReal_re]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  exact Finset.sum_pos' (fun j _ ↦ Complex.normSq_nonneg (u j))
    ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

theorem radarRayleigh_le {N_r : ℕ} {w : Fin N_r → ℂ} (hw : w ≠ 0) (v : Fin N_r → ℂ) :
    Complex.normSq (star w ⬝ᵥ v) / (star w ⬝ᵥ w).re ≤ (star v ⬝ᵥ v).re := by
  set a : ℝ := (star w ⬝ᵥ w).re
  set b : ℂ := star w ⬝ᵥ v
  have ha : 0 < a := re_star_dotProduct_self_pos hw
  set u : Fin N_r → ℂ := b • w - (a : ℂ) • v
  have hu_nonneg : 0 ≤ (star u ⬝ᵥ u).re := by
    rw [star_dotProduct_self_eq_sum_normSq, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _
  have hww : star w ⬝ᵥ w = (a : ℂ) := by
    have h := star_dotProduct_self_eq_sum_normSq w
    have hre : ∑ i, Complex.normSq (w i) = a := by dsimp only [a]; rw [h, Complex.ofReal_re]
    exact h.trans (congrArg Complex.ofReal hre)
  have hvw : star v ⬝ᵥ w = star b := by
    simp only [b, dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hexp : star u ⬝ᵥ u =
      (a : ℂ) ^ 2 * (star v ⬝ᵥ v) - (a : ℂ) * (Complex.normSq b : ℂ) := by
    have hbc : star b * b = (Complex.normSq b : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have h1 : star u = star b • star w - (a : ℂ) • star v := by
      simp only [u, star_sub, star_smul, Complex.star_def, Complex.conj_ofReal]
    rw [h1]
    dsimp only [u]
    have hwb : star w ⬝ᵥ v = b := rfl
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hww, hvw, hwb]
    rw [← hbc]
    ring
  have hre : 0 ≤ a ^ 2 * (star v ⬝ᵥ v).re - a * Complex.normSq b := by
    have hre_eq : (star u ⬝ᵥ u).re = a ^ 2 * (star v ⬝ᵥ v).re - a * Complex.normSq b := by
      rw [hexp, Complex.sub_re]
      have hsq : ((a : ℂ) ^ 2 * (star v ⬝ᵥ v)).re = a ^ 2 * (star v ⬝ᵥ v).re := by
        rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
      have hnm : ((a : ℂ) * (Complex.normSq b : ℂ)).re = a * Complex.normSq b := by
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hsq, hnm]
    linarith
  have hsub : 0 ≤ a * (star v ⬝ᵥ v).re - Complex.normSq b :=
    nonneg_of_mul_nonneg_right (by linarith) ha
  rw [div_le_iff₀ ha]
  linarith

theorem radarRayleigh_opt_eq {N_r : ℕ} {v : Fin N_r → ℂ} (hv : v ≠ 0) {β : ℂ} (hβ : β ≠ 0) :
    β • v ≠ 0 ∧
      Complex.normSq (star (β • v) ⬝ᵥ v) / (star (β • v) ⬝ᵥ (β • v)).re =
        (star v ⬝ᵥ v).re := by
  refine ⟨smul_ne_zero hβ hv, ?_⟩
  have hvv : star v ⬝ᵥ v = ((star v ⬝ᵥ v).re : ℂ) := by
    have h := star_dotProduct_self_eq_sum_normSq v
    have hre : ∑ i, Complex.normSq (v i) = (star v ⬝ᵥ v).re := by rw [h, Complex.ofReal_re]
    exact h.trans (congrArg Complex.ofReal hre)
  have hv_pos : 0 < (star v ⬝ᵥ v).re := re_star_dotProduct_self_pos hv
  have hβ_pos : 0 < Complex.normSq β := Complex.normSq_pos.mpr hβ
  have hnum : Complex.normSq (star (β • v) ⬝ᵥ v) =
      Complex.normSq β * ((star v ⬝ᵥ v).re) ^ 2 := by
    rw [star_smul, smul_dotProduct, smul_eq_mul, hvv]
    simp only [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, Complex.normSq_ofReal,
      Complex.ofReal_re, sq]
  have hden : (star (β • v) ⬝ᵥ (β • v)).re = Complex.normSq β * (star v ⬝ᵥ v).re := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hvv,
      ← mul_assoc, Complex.star_def, mul_comm _ β, Complex.mul_conj,
      ← Complex.ofReal_mul]
    simp only [Complex.ofReal_re]
  rw [hnum, hden]
  field_simp [hβ_pos.ne', hv_pos.ne']

private lemma integral_quad_select_eq_sum_norm_sq {K N_t N_r : ℕ}
    (V : Matrix (Fin N_r) (Fin N_t) ℂ) (E : Matrix (Fin N_t) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) :
    ∫ s, (star (E *ᵥ transmitSignal F s) ⬝ᵥ
        ((Vᴴ * V) *ᵥ (E *ᵥ transmitSignal F s))).re
      ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K × Fin 2 → ℂ) 1 =
      ∑ k : Fin K, ‖V * E * F k‖ ^ 2 := by
  have hquad : ∀ s : Fin K × Fin 2 → ℂ,
      (star (E *ᵥ transmitSignal F s) ⬝ᵥ
          ((Vᴴ * V) *ᵥ (E *ᵥ transmitSignal F s))).re =
        ∑ i : Fin N_r, ‖∑ k : Fin K, ((V * E * F k) *ᵥ (fun a ↦ s (k, a))) i‖ ^ 2 := fun s ↦ by
    have hdot : star (E *ᵥ transmitSignal F s) ⬝ᵥ ((Vᴴ * V) *ᵥ (E *ᵥ transmitSignal F s)) =
        star (V *ᵥ (E *ᵥ transmitSignal F s)) ⬝ᵥ (V *ᵥ (E *ᵥ transmitSignal F s)) := by
      have h1 : (Vᴴ * V) *ᵥ (E *ᵥ transmitSignal F s) =
          Vᴴ *ᵥ (V *ᵥ (E *ᵥ transmitSignal F s)) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    have hvec : V *ᵥ (E *ᵥ transmitSignal F s) =
        ∑ k : Fin K, (V * E * F k) *ᵥ (fun a ↦ s (k, a)) := by
      rw [Matrix.mulVec_mulVec, transmitSignal_def, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hdot, hvec, star_dotProduct_self_eq_sum_normSq, Complex.ofReal_re]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.normSq_eq_norm_sq, Finset.sum_apply]
  simp_rw [hquad]
  exact integral_sum_norm_sq_linear_properComplexGaussian (fun k ↦ V * E * F k)

theorem radarSnr₁_eq_integral_properComplexGaussian {K N_t N_r : ℕ}
    (V₁ : Matrix (Fin N_r) (Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ_r : ℝ) :
    (∫ s, (star (vertSelect N_t *ᵥ transmitSignal F s) ⬝ᵥ
        ((V₁ᴴ * V₁) *ᵥ (vertSelect N_t *ᵥ transmitSignal F s))).re
      ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K × Fin 2 → ℂ) 1) / σ_r ^ 2 =
      radarSnr₁ V₁ F σ_r := by
  rw [integral_quad_select_eq_sum_norm_sq V₁ (vertSelect N_t) F,
    radarSnr₁_eq_sum_norm_sq]

theorem radarSnr₂_eq_integral_properComplexGaussian {K N_t N_r : ℕ}
    (V₂ : Matrix (Fin N_r) (Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) (σ_r : ℝ) :
    (∫ s, (star (horizSelect N_t *ᵥ transmitSignal F s) ⬝ᵥ
        ((V₂ᴴ * V₂) *ᵥ (horizSelect N_t *ᵥ transmitSignal F s))).re
      ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K × Fin 2 → ℂ) 1) / σ_r ^ 2 =
      radarSnr₂ V₂ F σ_r := by
  rw [integral_quad_select_eq_sum_norm_sq V₂ (horizSelect N_t) F,
    radarSnr₂_eq_sum_norm_sq]

end SensingMvdrAndRadarSnr

section NonVacuity

open scoped Matrix.Norms.Frobenius

theorem exists_p1_feasible_nontrivial :
    ∃ (V₁ V₂ : Matrix (Fin 2) (Fin 2) ℂ) (σ_r P₀ γ₁_th γ₂_th : ℝ)
      (F : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2) ℂ)
      (φ : (Fin 2 × Fin 2) × Fin 2 → ℂ)
      (H : Fin 2 → Matrix (Fin 2) (Fin 2 × Fin 2) ℂ)
      (σ : Fin 2 → ℝ),
      V₁ ≠ 0 ∧ V₂ ≠ 0 ∧ 0 < σ_r ∧ 0 < P₀ ∧ 0 < γ₁_th ∧ 0 < γ₂_th ∧
        (∀ k, F k ≠ 0) ∧ (∀ k, 0 < σ k) ∧
        IsP1Feasible 2 V₁ V₂ σ_r P₀ γ₁_th γ₂_th F φ ∧
        0 < sumRateNat H F σ := by
  let V₁ : Matrix (Fin 2) (Fin 2) ℂ := targetResponse 2 2 1 2 0
  let V₂ : Matrix (Fin 2) (Fin 2) ℂ := targetResponse 2 2 1 2 1
  let F : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := fun k ↦
    Matrix.of fun (p, n) a ↦ if p = a ∧ n = k then 1 else 0
  let φ : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun _ ↦ 1
  let H : Fin 2 → Matrix (Fin 2) (Fin 2 × Fin 2) ℂ := fun k ↦
    Matrix.of fun r (p, n) ↦ if r = p ∧ n = k then 1 else 0
  let σ : Fin 2 → ℝ := fun _ ↦ 1
  refine ⟨V₁, V₂, 1, 4, 4, 4, F, φ, H, σ, ?_⟩
  have hV_ne : ∀ θ : ℝ, targetResponse 2 2 1 2 θ ≠ 0 := fun θ h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    have hst : steeringVec 2 1 2 θ 0 = 1 := by simp [steeringVec_apply]
    rw [targetResponse_apply, hst, star_one, mul_one, Matrix.zero_apply] at h00
    exact one_ne_zero h00
  have hF_ne : ∀ k : Fin 2, F k ≠ 0 := fun k h ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ ↦ M (0, k) 0) h
    simp [F] at h0
  have hF_norm : ∀ k : Fin 2, ‖F k‖ ^ 2 = 2 := fun k ↦ by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp_rw [Fin.sum_univ_two]
    fin_cases k <;> simp [F] <;> norm_num
  have hpow : totalTransmitPower F ≤ 4 := by
    rw [totalTransmitPower_def, Fin.sum_univ_two, hF_norm 0, hF_norm 1]
    norm_num
  have hφ : IsUnitModulus φ := by
    rw [isUnitModulus_iff]
    intro _
    simp [φ]
  have hsnr1 : 4 ≤ radarSnr₁ V₁ F 1 := by
    rw [radarSnr₁_eq_sum_norm_sq]
    have hterm : ∀ k : Fin 2, ‖V₁ * vertSelect 2 * F k‖ ^ 2 = 2 := fun k ↦ by
      have hm : V₁ * vertSelect 2 * F k = Matrix.of fun i a ↦ if a = 0 then V₁ i k else 0 := by
        ext i a
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        have hve : ∀ (n b : Fin 2),
            (vertSelect 2 * F k) n b = if b = 0 ∧ n = k then 1 else 0 := fun n b ↦ by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          fin_cases n <;> fin_cases b <;> fin_cases k <;> simp [vertSelect_apply, F]
        simp_rw [hve, Fin.sum_univ_two]
        fin_cases a <;> fin_cases k <;> simp
      rw [hm, Matrix.frobenius_norm_sq_eq_sum_normSq]
      simp only [Matrix.of_apply, Fin.sum_univ_two, ↓reduceIte, one_ne_zero, map_zero, add_zero]
      have hnorm : ∀ i : Fin 2, Complex.normSq (V₁ i k) = 1 := fun i ↦ by
        dsimp only [V₁]
        rw [targetResponse_apply, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj,
          Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
          norm_steeringVec_apply, norm_steeringVec_apply, one_pow, mul_one]
      simp_rw [hnorm]
      norm_num
    rw [Fin.sum_univ_two, hterm 0, hterm 1]
    norm_num
  have hsnr2 : 4 ≤ radarSnr₂ V₂ F 1 := by
    rw [radarSnr₂_eq_sum_norm_sq]
    have hterm : ∀ k : Fin 2, ‖V₂ * horizSelect 2 * F k‖ ^ 2 = 2 := fun k ↦ by
      have hm : V₂ * horizSelect 2 * F k = Matrix.of fun i a ↦ if a = 1 then V₂ i k else 0 := by
        ext i a
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        have hhe : ∀ (n b : Fin 2),
            (horizSelect 2 * F k) n b = if b = 1 ∧ n = k then 1 else 0 := fun n b ↦ by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          fin_cases n <;> fin_cases b <;> fin_cases k <;> simp [horizSelect_apply, F]
        simp_rw [hhe, Fin.sum_univ_two]
        fin_cases a <;> fin_cases k <;> simp
      rw [hm, Matrix.frobenius_norm_sq_eq_sum_normSq]
      simp only [Matrix.of_apply, Fin.sum_univ_two, zero_ne_one, ↓reduceIte, map_zero, zero_add]
      have hnorm : ∀ i : Fin 2, Complex.normSq (V₂ i k) = 1 := fun i ↦ by
        dsimp only [V₂]
        rw [targetResponse_apply, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj,
          Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
          norm_steeringVec_apply, norm_steeringVec_apply, one_pow, mul_one]
      simp_rw [hnorm]
      norm_num
    rw [Fin.sum_univ_two, hterm 0, hterm 1]
    norm_num
  have hHF_same : ∀ k : Fin 2, H k * F k = 1 := fun k ↦ by
    ext r a
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    fin_cases k <;> fin_cases r <;> fin_cases a <;> simp [H, F, Fin.sum_univ_two]
  have hHF_ne : ∀ {k i : Fin 2}, i ≠ k → H k * F i = 0 := fun {k i} hik ↦ by
    ext r a
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    fin_cases k <;> fin_cases i <;> simp_all [H, F]
  have hrate : ∀ k : Fin 2, userRateNat H F σ k = Real.log 4 := fun k ↦ by
    have hJ : interferenceNoiseCov H F σ k = 1 := by
      rw [interferenceNoiseCov_def]
      have hsum0 : ∑ i ∈ Finset.univ.erase k, (H k * F i) * (H k * F i)ᴴ = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [hHF_ne (Finset.ne_of_mem_erase hi), Matrix.zero_mul]
      rw [hsum0]
      simp [σ]
    have h1inv : (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 :=
      Matrix.inv_eq_left_inv (Matrix.mul_one 1)
    rw [userRateNat_def, hJ, hHF_same k, h1inv, Matrix.conjTranspose_one,
      Matrix.mul_one, Matrix.mul_one,
      show (1 + 1 : Matrix (Fin 2) (Fin 2) ℂ) = (2 : ℂ) • 1 from by
        ext i j; simp [two_mul],
      Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    norm_num
  refine ⟨hV_ne 0, hV_ne 1, by norm_num, by norm_num, by norm_num, by norm_num,
    hF_ne, fun _ ↦ by norm_num, ?_, ?_⟩
  · rw [isP1Feasible_iff]
    exact ⟨hsnr1, hsnr2, hpow, hφ⟩
  · rw [sumRateNat_def, Fin.sum_univ_two, hrate 0, hrate 1]
    exact add_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

end NonVacuity

end Papers.arxiv_2501_00909
