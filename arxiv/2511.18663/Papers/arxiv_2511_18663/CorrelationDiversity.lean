module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Vega-Sánchez, V. H. Garzón Pacheco,
   N. V. Orozco Garzón, H. R. Carvajal Mora, F. J. López-Martínez, "Understanding the Role of
   Phase and Position Design in Fluid Reconfigurable Intelligent Surfaces", arXiv:2511.18663
   (v1), https://arxiv.org/abs/2511.18663. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.18663/README.md.
-/

public import Papers.arxiv_2511_18663.ComparativeBenchmark

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Spatial Correlation and Diversity Advantage Over Compact RIS

Formalization of the spatial correlation and diversity-order benchmark findings (Abstract item (iii)
and Section 5) of J. D. Vega-Sánchez, V. H. Garzón Pacheco, N. V. Orozco Garzón,
H. R. Carvajal Mora, and F. J. López-Martínez, *Understanding the Role of Phase and Position
Design in Fluid Reconfigurable Intelligent Surfaces* (`main.tex`,
`arXiv:2511.18663v1`), proved under standard Lean axioms, together with a joint intended-domain
non-vacuity witness spanning Sections 2–5.

## Main declarations

* **Finding (iii) — Spatial Correlation & Diversity Advantage Over Compact RIS**:
  `allOnesMatrix`, `jakesCorrMatrixComplex_compactRisConfig_zero`,
  `tendsto_jakesCorrMatrixComplex_compactRisConfig_allOnes`,
  `frisUserChannelLaw_allOnes_eq_map_const`, `coherentChannelMag_const_finOne`,
  `variance_coherentChannelMag_correlated`, `variance_correlated_eq_mul_variance_uncorrelated`,
  `variance_uncorrelated_lt_variance_correlated`, `uncorrelated_outage_le_pow`,
  `correlated_outage_eq_scaled`, `uncorrelated_outageProb_le_pow`,
  `correlated_outageProb_eq_scaled_snr`.
* **Joint Intended-Domain Non-Vacuity Witness**: `joint_intended_domain_witness`.

## Source correspondence

* `main.tex` (`arXiv:2511.18663v1`):
  - Abstract (iii) & Section 5 (Fig. 2c):
    `jakesCorrMatrixComplex_compactRisConfig_zero`,
    `tendsto_jakesCorrMatrixComplex_compactRisConfig_allOnes`,
    `frisUserChannelLaw_allOnes_eq_map_const`,
    `variance_correlated_eq_mul_variance_uncorrelated`,
    `variance_uncorrelated_lt_variance_correlated`, `uncorrelated_outage_le_pow`,
    `correlated_outage_eq_scaled`, `uncorrelated_outageProb_le_pow`,
    `correlated_outageProb_eq_scaled_snr`.

## Formalization notes

* None in Section 5; the repaired Proposition 1 formula (`proposition1_repaired`) used in
  `joint_intended_domain_witness` is documented in
  `Papers/arxiv-2511.18663/PerformanceAnalysis.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_18663

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

/-! ### 1. Finding (iii): Spatial Correlation & Diversity Advantage Over Compact RIS -/

/-- `M × M` all-ones correlation matrix representing full spatial correlation (`ρ = 1`). -/
@[expose] def allOnesMatrix (M : ℕ) : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `allOnesMatrix`. -/
lemma allOnesMatrix_def (M : ℕ) : allOnesMatrix M = Matrix.of fun _ _ ↦ 1 := rfl

/-- Entry evaluation of `allOnesMatrix`. -/
@[simp, grind =]
lemma allOnesMatrix_apply (M : ℕ) (a b : Fin M) : allOnesMatrix M a b = 1 := rfl

/-- At zero element spacing `dComp = 0`, the Compact RIS Jakes' correlation matrix degenerates
to the all-ones matrix `allOnesMatrix (Mh * Mv)`. -/
theorem jakesCorrMatrixComplex_compactRisConfig_zero (Mh Mv : ℕ) (lam : ℝ) :
    jakesCorrMatrixComplex lam (compactRisConfig Mh Mv 0) = allOnesMatrix (Mh * Mv) := by
  ext a b
  have hdist : dist (compactRisConfig Mh Mv 0 a) (compactRisConfig Mh Mv 0 b) = 0 := by
    have hle := dist_compactRisConfig_le_mul (Mh := Mh) (Mv := Mv) le_rfl a b
    rw [mul_zero] at hle; exact le_antisymm hle dist_nonneg
  simp [jakesCorrMatrixComplex_apply, jakesCorrMatrix_apply, hdist, Real.besselJ_zero]

/-- As the Compact RIS element spacing `d → 0`, every entry of `jakesCorrMatrixComplex` converges
to the corresponding entry of `allOnesMatrix (Mh * Mv)`. -/
theorem tendsto_jakesCorrMatrixComplex_compactRisConfig_allOnes (Mh Mv : ℕ) (lam : ℝ)
    (a b : Fin (Mh * Mv)) :
    Filter.Tendsto (fun d ↦ jakesCorrMatrixComplex lam (compactRisConfig Mh Mv d) a b)
      (nhds 0) (nhds (allOnesMatrix (Mh * Mv) a b)) := by
  rw [allOnesMatrix_apply]; exact tendsto_jakesCorrMatrixComplex_compactRisConfig Mh Mv lam a b

/-- Under full spatial correlation `allOnesMatrix M`, the proper complex Gaussian channel law
collapses to the pushforward of a single scalar proper complex Gaussian along the constant vector
embedding `c ↦ (fun _ ↦ c 0)`. -/
theorem frisUserChannelLaw_allOnes_eq_map_const (M : ℕ) {A β₂ : ℝ} (hA : 0 ≤ A) (hβ₂ : 0 ≤ β₂) :
    TauCeti.Probability.properComplexGaussianMeasure 0 ((A * β₂ : ℂ) • allOnesMatrix M) =
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.of fun _ _ : Fin 1 ↦ ((A * β₂ : ℝ) : ℂ))).map (fun c _ ↦ c 0) := by
  let C₁ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((A * β₂ : ℝ) : ℂ)
  have hC₁ : C₁.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; simp [C₁], fun x ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, C₁, Matrix.of_apply]
    have hstar : star (x 0) * x 0 = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hterm : star (x 0) * (((A * β₂ : ℝ) : ℂ) * x 0) = (((A * β₂) * ‖x 0‖ ^ 2 : ℝ) : ℂ) := by
      calc star (x 0) * (((A * β₂ : ℝ) : ℂ) * x 0)
            = ((A * β₂ : ℝ) : ℂ) * (star (x 0) * x 0) := by ring
        _ = (((A * β₂) * ‖x 0‖ ^ 2 : ℝ) : ℂ) := by rw [hstar, ← Complex.ofReal_mul (A * β₂)]
    rw [hterm]
    exact RCLike.ofReal_nonneg.mpr (mul_nonneg (mul_nonneg hA hβ₂) (sq_nonneg _))
  let L_rep : Matrix (Fin M) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  have hcov : L_rep * C₁ * L_repᴴ = (A * β₂ : ℂ) • allOnesMatrix M := by
    ext i j; simp [L_rep, C₁, allOnesMatrix, Matrix.mul_apply]
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : Fin 1 → ℂ) hC₁
    L_rep 0
  rw [show (fun c : Fin 1 → ℂ ↦ L_rep *ᵥ c + 0) = fun c : Fin 1 → ℂ ↦ fun _ : Fin M ↦ c 0 by
      ext c m; simp [L_rep, Matrix.mulVec, dotProduct],
    Matrix.mulVec_zero, add_zero, hcov] at haff
  exact haff.symm

/-- In the fully correlated Compact RIS limit (`h_m = h_0, g_m = g_0` for all `m`),
`coherentChannelMag` equals `M * (‖h_0‖ * ‖g_0‖)`. -/
theorem coherentChannelMag_const_finOne (M : ℕ) (h₀ g₀ : ℂ) :
    coherentChannelMag (fun _ : Fin M ↦ h₀)
      (Matrix.of fun (_ : Fin M) (_ : Fin 1) ↦ g₀) (fun _ ↦ 1) = (M : ℝ) * (‖h₀‖ * ‖g₀‖) := by
  rw [coherentChannelMag_finOne]; simp [Matrix.of_apply]

/-- Variance of `coherentChannelMag` for $L = 1$ in the fully correlated Compact RIS limit
(`h_corr ω m = h₀ ω`, `G_corr ω m 0 = g₀ ω`). -/
theorem variance_coherentChannelMag_correlated {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ} {A β₁ β₂ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) {h_corr : Ω → Fin M → ℂ} {G_corr : Ω → Matrix (Fin M) (Fin 1) ℂ}
    {h₀ g₀ : Ω → ℂ} (h_eq : ∀ ω m, h_corr ω m = h₀ ω) (g_eq : ∀ ω m, G_corr ω m 0 = g₀ ω)
    (h0_indep : (fun ω ↦ ‖h₀ ω‖) ⟂ᵢ[P] (fun ω ↦ ‖g₀ ω‖))
    (hh0_law : HasLaw (fun ω ↦ ‖h₀ ω‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P)
    (hg0_law : HasLaw (fun ω ↦ ‖g₀ ω‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P) :
    variance (fun ω ↦ coherentChannelMag (h_corr ω) (G_corr ω) (fun _ ↦ 1)) P =
      (M : ℝ) ^ 2 * (A * β₁ * (A * β₂) * (1 - Real.pi ^ 2 / 16)) := by
  have hmag : (fun ω ↦ coherentChannelMag (h_corr ω) (G_corr ω) (fun _ ↦ 1)) =
      fun ω ↦ (M : ℝ) * (‖h₀ ω‖ * ‖g₀ ω‖) := by
    ext ω; rw [coherentChannelMag_finOne]
    simp_rw [h_eq, g_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hmag, variance_const_mul, variance_prod_nakagami_one P hA hβ₁ hβ₂ h0_indep hh0_law hg0_law]

/-- Variance inflation under full spatial correlation: the variance of `coherentChannelMag` in
the fully correlated Compact RIS limit equals `M` times the variance in the uncorrelated regime. -/
theorem variance_correlated_eq_mul_variance_uncorrelated {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ} {A β₁ β₂ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin 1) ℂ}
    (h_indep_G : IndepFun h G P) (hh_indep : iIndepFun (fun m ω ↦ h ω m) P)
    (hG_indep : iIndepFun (fun m ω ↦ G ω m 0) P)
    (hh_meas : ∀ m : Fin M, AEMeasurable (fun ω ↦ h ω m) P)
    (hG_meas : ∀ m : Fin M, AEMeasurable (fun ω ↦ G ω m 0) P)
    (hh_law : ∀ m : Fin M,
      HasLaw (fun ω ↦ ‖h ω m‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P)
    (hG_law : ∀ m : Fin M,
      HasLaw (fun ω ↦ ‖G ω m 0‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P)
    {h_corr : Ω → Fin M → ℂ} {G_corr : Ω → Matrix (Fin M) (Fin 1) ℂ} {h₀ g₀ : Ω → ℂ}
    (h_eq : ∀ ω m, h_corr ω m = h₀ ω) (g_eq : ∀ ω m, G_corr ω m 0 = g₀ ω)
    (h0_indep : (fun ω ↦ ‖h₀ ω‖) ⟂ᵢ[P] (fun ω ↦ ‖g₀ ω‖))
    (hh0_law : HasLaw (fun ω ↦ ‖h₀ ω‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P)
    (hg0_law : HasLaw (fun ω ↦ ‖g₀ ω‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P) :
    variance (fun ω ↦ coherentChannelMag (h_corr ω) (G_corr ω) (fun _ ↦ 1)) P =
      (M : ℝ) * variance (fun ω ↦ coherentChannelMag (h ω) (G ω) (fun _ ↦ 1)) P := by
  rw [variance_coherentChannelMag_correlated P hA hβ₁ hβ₂ h_eq g_eq h0_indep hh0_law hg0_law,
    variance_coherentChannelMag_uncorrelated P hA hβ₁ hβ₂ h_indep_G hh_indep hG_indep
      hh_meas hG_meas hh_law hG_law]; ring

/-- For `M ≥ 2`, the variance of `coherentChannelMag` in the fully correlated Compact RIS limit is
strictly larger than in the uncorrelated regime. -/
theorem variance_uncorrelated_lt_variance_correlated {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ} (hM : 2 ≤ M) {A β₁ β₂ : ℝ} (hA : 0 < A)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin 1) ℂ}
    (h_indep_G : IndepFun h G P) (hh_indep : iIndepFun (fun m ω ↦ h ω m) P)
    (hG_indep : iIndepFun (fun m ω ↦ G ω m 0) P)
    (hh_meas : ∀ m : Fin M, AEMeasurable (fun ω ↦ h ω m) P)
    (hG_meas : ∀ m : Fin M, AEMeasurable (fun ω ↦ G ω m 0) P)
    (hh_law : ∀ m : Fin M,
      HasLaw (fun ω ↦ ‖h ω m‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P)
    (hG_law : ∀ m : Fin M,
      HasLaw (fun ω ↦ ‖G ω m 0‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P)
    {h_corr : Ω → Fin M → ℂ} {G_corr : Ω → Matrix (Fin M) (Fin 1) ℂ} {h₀ g₀ : Ω → ℂ}
    (h_eq : ∀ ω m, h_corr ω m = h₀ ω) (g_eq : ∀ ω m, G_corr ω m 0 = g₀ ω)
    (h0_indep : (fun ω ↦ ‖h₀ ω‖) ⟂ᵢ[P] (fun ω ↦ ‖g₀ ω‖))
    (hh0_law : HasLaw (fun ω ↦ ‖h₀ ω‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P)
    (hg0_law : HasLaw (fun ω ↦ ‖g₀ ω‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P) :
    variance (fun ω ↦ coherentChannelMag (h ω) (G ω) (fun _ ↦ 1)) P <
      variance (fun ω ↦ coherentChannelMag (h_corr ω) (G_corr ω) (fun _ ↦ 1)) P := by
  rw [variance_correlated_eq_mul_variance_uncorrelated P hA hβ₁ hβ₂ h_indep_G hh_indep hG_indep
      hh_meas hG_meas hh_law hG_law h_eq g_eq h0_indep hh0_law hg0_law,
    variance_coherentChannelMag_uncorrelated P hA hβ₁ hβ₂ h_indep_G hh_indep hG_indep
      hh_meas hG_meas hh_law hG_law]
  have hpi4 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hvar_pos : 0 < (M : ℝ) * (A * β₁ * (A * β₂) * (1 - Real.pi ^ 2 / 16)) := by
    have hM1 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hsub : 0 < 1 - Real.pi ^ 2 / 16 := by linarith
    positivity
  have hM_gt : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  nlinarith

/-- Diversity order $M$ in the uncorrelated regime: for $L = 1$ and $M$ independent element pairs
`(h_m, g_m)` with identical single-element outage probability
`p = P.real {ω | ‖h₀ ω‖ * ‖g₀ ω‖ < τ}`, the coherent channel magnitude outage probability is
bounded above by `p ^ M`. -/
theorem uncorrelated_outage_le_pow {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ}
    {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin 1) ℂ} {h₀ g₀ : Ω → ℂ} (τ : ℝ)
    (h_indep : iIndepFun (fun m ω ↦ ‖h ω m‖ * ‖G ω m 0‖) P)
    (h_ident : ∀ m : Fin M,
      IdentDistrib (fun ω ↦ ‖h ω m‖ * ‖G ω m 0‖) (fun ω ↦ ‖h₀ ω‖ * ‖g₀ ω‖) P P) :
    P.real {ω | coherentChannelMag (h ω) (G ω) (fun _ ↦ 1) < τ} ≤
      (P.real {ω | ‖h₀ ω‖ * ‖g₀ ω‖ < τ}) ^ M := by
  have hsub : {ω | coherentChannelMag (h ω) (G ω) (fun _ ↦ 1) < τ} ⊆
      ⋂ m ∈ (Finset.univ : Finset (Fin M)), (fun ω ↦ ‖h ω m‖ * ‖G ω m 0‖) ⁻¹' Set.Iio τ := by
    intro ω hω; rw [Set.mem_ofPred_eq, coherentChannelMag_finOne] at hω
    simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_preimage, Set.mem_Iio]
    exact fun m ↦ (Finset.single_le_sum (f := fun k ↦ ‖h ω k‖ * ‖G ω k 0‖)
      (fun k _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ m)).trans_lt hω
  have hprod_id : ∏ m ∈ (Finset.univ : Finset (Fin M)),
        P.real ((fun ω ↦ ‖h ω m‖ * ‖G ω m 0‖) ⁻¹' Set.Iio τ) =
      ∏ _m ∈ (Finset.univ : Finset (Fin M)), P.real {ω | ‖h₀ ω‖ * ‖g₀ ω‖ < τ} := by
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [measureReal_def, (h_ident m).measure_mem_eq measurableSet_Iio, ← measureReal_def]; rfl
  calc P.real {ω | coherentChannelMag (h ω) (G ω) (fun _ ↦ 1) < τ}
      ≤ P.real (⋂ m ∈ (Finset.univ : Finset (Fin M)),
          (fun ω ↦ ‖h ω m‖ * ‖G ω m 0‖) ⁻¹' Set.Iio τ) := measureReal_mono hsub
    _ = ∏ m ∈ (Finset.univ : Finset (Fin M)),
          P.real ((fun ω ↦ ‖h ω m‖ * ‖G ω m 0‖) ⁻¹' Set.Iio τ) := by
        rw [measureReal_def,
          h_indep.measure_inter_preimage_eq_mul Finset.univ (fun _ _ ↦ measurableSet_Iio),
          ENNReal.toReal_prod]; rfl
    _ = (P.real {ω | ‖h₀ ω‖ * ‖g₀ ω‖ < τ}) ^ M := by
        rw [hprod_id, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Diversity order $1$ in the fully correlated Compact RIS limit: when `h_corr ω m = h₀ ω` and
`G_corr ω m 0 = g₀ ω` for all `m`, the coherent channel magnitude outage event at threshold `τ`
equals the single-element outage event at scaled threshold `τ / M`. -/
theorem correlated_outage_eq_scaled {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {M : ℕ} (hM : 0 < M)
    {h_corr : Ω → Fin M → ℂ} {G_corr : Ω → Matrix (Fin M) (Fin 1) ℂ}
    {h₀ g₀ : Ω → ℂ} (τ : ℝ) (h_eq : ∀ ω m, h_corr ω m = h₀ ω)
    (g_eq : ∀ ω m, G_corr ω m 0 = g₀ ω) :
    P.real {ω | coherentChannelMag (h_corr ω) (G_corr ω) (fun _ ↦ 1) < τ} =
      P.real {ω | ‖h₀ ω‖ * ‖g₀ ω‖ < τ / (M : ℝ)} := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM; congr 1; ext ω
  simp only [Set.mem_ofPred_eq, coherentChannelMag_finOne, h_eq, g_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ⟨fun h ↦ (lt_div_iff₀' hM_pos).mpr h, fun h ↦ (lt_div_iff₀' hM_pos).mp h⟩

/-- Rate-based `outageProb` diversity order $M$ in the uncorrelated regime (`L = 1`). -/
theorem uncorrelated_outageProb_le_pow {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ} {γBar R : ℝ} (hγ : 0 < γBar)
    {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin 1) ℂ} {h₀ g₀ : Ω → ℂ}
    (h_indep : iIndepFun (fun m ω ↦ ‖h ω m‖ * ‖G ω m 0‖) P)
    (h_ident : ∀ m : Fin M,
      IdentDistrib (fun ω ↦ ‖h ω m‖ * ‖G ω m 0‖) (fun ω ↦ ‖h₀ ω‖ * ‖g₀ ω‖) P P) :
    outageProb P (fun ω ↦ coherentChannelMag (h ω) (G ω) (fun _ ↦ 1)) γBar R ≤
      (outageProb P (fun ω ↦ ‖h₀ ω‖ * ‖g₀ ω‖) γBar R) ^ M := by
  rw [outageProb_eq_measureReal_Iio P (Filter.Eventually.of_forall fun _ ↦
      coherentChannelMag_nonneg _ _ _) hγ,
    outageProb_eq_measureReal_Iio P (Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (norm_nonneg _) (norm_nonneg _)) hγ]
  exact uncorrelated_outage_le_pow P (outageThreshold R γBar) h_indep h_ident

/-- Rate-based `outageProb` diversity order $1$ in the fully correlated Compact RIS limit:
increasing `M` acts solely as an `M^2` SNR power scaling `γBar ↦ γBar * M^2` on a single-element
product link. -/
theorem correlated_outageProb_eq_scaled_snr {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {M : ℕ} (hM : 0 < M) {γBar R : ℝ} (hγ : 0 < γBar)
    {h_corr : Ω → Fin M → ℂ} {G_corr : Ω → Matrix (Fin M) (Fin 1) ℂ} {h₀ g₀ : Ω → ℂ}
    (h_eq : ∀ ω m, h_corr ω m = h₀ ω) (g_eq : ∀ ω m, G_corr ω m 0 = g₀ ω) :
    outageProb P (fun ω ↦ coherentChannelMag (h_corr ω) (G_corr ω) (fun _ ↦ 1)) γBar R =
      outageProb P (fun ω ↦ ‖h₀ ω‖ * ‖g₀ ω‖) (γBar * (M : ℝ) ^ 2) R := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [outageProb_eq_measureReal_Iio P (Filter.Eventually.of_forall fun _ ↦
      coherentChannelMag_nonneg _ _ _) hγ,
    outageProb_eq_measureReal_Iio P (Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity : 0 < γBar * (M : ℝ) ^ 2),
    correlated_outage_eq_scaled P hM (outageThreshold R γBar) h_eq g_eq]
  congr 2; ext ω
  simp only [outageThreshold_def, div_mul_eq_div_div, Real.sqrt_div' _ (sq_nonneg (M : ℝ)),
    Real.sqrt_sq hM_pos.le]

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness (`M = 4` elements in `2 × 2` subareas on a `4 × 4`
grid, `L = 2` BS antennas, `Q = 2` mixture components, `A = 1 > 0`, `β₁ = 1 > 0`, `β₂ = 1 > 0`,
`lam = 3 > 0`, `γBar = 10 > 0`, `R = 1 > 0`): simultaneously inhabits `IsFeasiblePositionConfig`
for Conventional RIS and a distinct FRIS configuration, `IsProbabilityMeasure` for
`frisUserChannelLaw`, `bsFrisColumnLaw`, and `nakagamiMixtureMeasure 2 uniformSimplexTwo`, and
`proposition1_repaired` with `0 < outageProb < 1`. -/
theorem joint_intended_domain_witness :
    ∃ (A β₁ β₂ lam γBar R : ℝ) (p_conv p_fris : Fin (2 * 2) → EuclideanSpace ℝ (Fin 2))
      (m Ω : Fin 2 → ℝ) (P : Measure ((Fin (4 * 4) → ℂ) × (Fin 2 → Fin (4 * 4) → ℂ) × ℝ))
      (h_grid : (Fin (4 * 4) → ℂ) × (Fin 2 → Fin (4 * 4) → ℂ) × ℝ → Fin (4 * 4) → ℂ)
      (G_grid : (Fin (4 * 4) → ℂ) × (Fin 2 → Fin (4 * 4) → ℂ) × ℝ →
        Matrix (Fin (4 * 4)) (Fin 2) ℂ)
      (Z : (Fin (4 * 4) → ℂ) × (Fin 2 → Fin (4 * 4) → ℂ) × ℝ → ℝ),
      0 < A ∧ 0 < β₁ ∧ 0 < β₂ ∧ 0 < lam ∧ 0 < γBar ∧ 0 < R ∧ A = elementArea 1 1 ∧
      IsFeasiblePositionConfig (subareaByIndex 2 2 2 2 1 1) 1 p_conv ∧
      IsFeasiblePositionConfig (subareaByIndex 2 2 2 2 1 1) 1 p_fris ∧
      p_fris ≠ p_conv ∧ IsProbabilityMeasure P ∧
      HasLaw h_grid (frisUserChannelLaw A β₂ lam (gridPointByIndex 4 4 1 1)) P ∧
      (∀ l : Fin 2, HasLaw (fun ω n ↦ G_grid ω n l)
        (bsFrisColumnLaw A β₁ lam (gridPointByIndex 4 4 1 1)) P) ∧
      IsProbabilityMeasure (frisUserChannelLaw A β₂ lam p_conv) ∧
      IsProbabilityMeasure (frisUserChannelLaw A β₂ lam p_fris) ∧
      IsProbabilityMeasure (bsFrisColumnLaw A β₁ lam p_conv) ∧
      IsProbabilityMeasure (bsFrisColumnLaw A β₁ lam p_fris) ∧
      IsProbabilityMeasure (nakagamiMixtureMeasure 2 uniformSimplexTwo m Ω) ∧
      (∀ i : Fin 2, 0 < m i ∧ 0 < Ω i) ∧
      HasLaw Z (nakagamiMixtureMeasure 2 uniformSimplexTwo m Ω) P ∧
      outageProb P Z γBar R =
        repairedOutageProbExpr 2 (fun i ↦ (uniformSimplexTwo.weights i : ℝ)) m Ω R γBar ∧
      0 < outageProb P Z γBar R ∧ outageProb P Z γBar R < 1 := by
  let A : ℝ := elementArea 1 1; let p_conv := conventionalRisConfig 2 2 2 2 1 1
  let p_fris : Fin (2 * 2) → EuclideanSpace ℝ (Fin 2) :=
    fun m ↦ gridPoint2D 1 1 (((m : ℕ) / 2) * 2) (((m : ℕ) % 2) * 2)
  let m : Fin 2 → ℝ := fun _ ↦ 1; let Ω : Fin 2 → ℝ := ![1, 2]
  let μ_h := frisUserChannelLaw A 1 3 (gridPointByIndex 4 4 1 1)
  let μ_g := bsFrisColumnLaw A 1 3 (gridPointByIndex 4 4 1 1)
  let μ_z := nakagamiMixtureMeasure 2 uniformSimplexTwo m Ω
  have hmΩ : ∀ i : Fin 2, 0 < m i ∧ 0 < Ω i := fun i ↦ by fin_cases i <;> simp [m, Ω]
  let _ : IsProbabilityMeasure μ_z :=
    isProbabilityMeasure_nakagamiMixtureMeasure 2 uniformSimplexTwo m Ω hmΩ
  let P := μ_h.prod ((Measure.pi fun _ : Fin 2 ↦ μ_g).prod μ_z)
  let h_grid : (Fin (4 * 4) → ℂ) × (Fin 2 → Fin (4 * 4) → ℂ) × ℝ → Fin (4 * 4) → ℂ := fun ω ↦ ω.1
  let G_grid : (Fin (4 * 4) → ℂ) × (Fin 2 → Fin (4 * 4) → ℂ) × ℝ →
      Matrix (Fin (4 * 4)) (Fin 2) ℂ := fun ω ↦ Matrix.of fun n l ↦ ω.2.1 l n
  let Z : (Fin (4 * 4) → ℂ) × (Fin 2 → Fin (4 * 4) → ℂ) × ℝ → ℝ := fun ω ↦ ω.2.2
  have hh_law : HasLaw h_grid μ_h P :=
    ⟨measurable_fst.aemeasurable, by simp [h_grid, P, Measure.map_fst_prod]⟩
  have hG_law : ∀ l : Fin 2, HasLaw (fun ω n ↦ G_grid ω n l) μ_g P := fun l ↦ by
    refine ⟨((measurable_pi_apply l).comp (measurable_fst.comp measurable_snd)).aemeasurable, ?_⟩
    rw [show (fun ω : (Fin (4 * 4) → ℂ) × (Fin 2 → Fin (4 * 4) → ℂ) × ℝ ↦
        fun n ↦ G_grid ω n l) = (fun cols : Fin 2 → Fin (4 * 4) → ℂ ↦ cols l) ∘
          (Prod.fst ∘ Prod.snd) from rfl,
      ← Measure.map_map (measurable_pi_apply l) (measurable_fst.comp measurable_snd),
      ← Measure.map_map measurable_fst measurable_snd]
    simp [P, Measure.map_snd_prod, Measure.map_fst_prod,
      (measurePreserving_eval (fun _ : Fin 2 ↦ μ_g) l).map_eq]
  have hZ_law : HasLaw Z μ_z P := ⟨(measurable_snd.comp measurable_snd).aemeasurable, by
    rw [show Z = Prod.snd ∘ Prod.snd from rfl, ← Measure.map_map measurable_snd measurable_snd]
    simp [P, Measure.map_snd_prod]⟩
  have hop_eq : outageProb P Z 10 1 =
      repairedOutageProbExpr 2 (fun i ↦ (uniformSimplexTwo.weights i : ℝ)) m Ω 1 10 :=
    proposition1_repaired zero_le_one (by norm_num) hmΩ hZ_law
  have hop_eval : repairedOutageProbExpr 2 (fun i ↦ (uniformSimplexTwo.weights i : ℝ)) m Ω 1 10 =
      1 - ((1 / 2) * Real.exp (-(1 / 10)) + (1 / 2) * Real.exp (-(1 / 20))) := by
    rw [repairedOutageProbExpr_def, Fin.sum_univ_two,
      show m 0 * ((2 : ℝ) ^ (1 : ℝ) - 1) / (Ω 0 * 10) = 1 / 10 by
        simp only [m, Ω, Matrix.cons_val_zero, Real.rpow_one]; norm_num,
      show m 1 * ((2 : ℝ) ^ (1 : ℝ) - 1) / (Ω 1 * 10) = 1 / 20 by
        simp only [m, Ω, Matrix.cons_val_one, Matrix.cons_val_zero, Real.rpow_one]; norm_num]
    dsimp only [m]; rw [Real.upperIncompleteGamma_one_left (by norm_num),
      Real.upperIncompleteGamma_one_left (by norm_num),
      Real.Gamma_one, uniformSimplexTwo_apply 0, uniformSimplexTwo_apply 1]; ring
  refine ⟨A, 1, 1, 3, 10, 1, p_conv, p_fris, m, Ω, P, h_grid, G_grid, Z,
    by simp [A, elementArea_def], zero_lt_one, zero_lt_one, by norm_num, by norm_num, zero_lt_one,
    rfl, isFeasiblePositionConfig_conventionalRis_witness, isFeasiblePositionConfig_fris_witness,
    fris_witness_ne_conventionalRis_witness, inferInstance, hh_law, hG_law,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hmΩ, hZ_law, hop_eq, ?_, ?_⟩
  · rw [hop_eq, hop_eval]; linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 10 : ℝ) < 0),
      Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 20 : ℝ) < 0)]
  · rw [hop_eq, hop_eval]; linarith [Real.exp_pos (-(1 / 10 : ℝ)), Real.exp_pos (-(1 / 20 : ℝ))]

end Papers.arxiv_2511_18663

end
