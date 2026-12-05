module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Giulia Bertaglia, Elisa Iacomini, and
Alex Viguerie, "Ensemble-Based Estimation of Alzheimer's Disease Incidence from Dynamic
Population Reconstructions", arXiv:2507.20179 (v1), https://arxiv.org/abs/2507.20179v1.
Original paper copyright (c) 2025 Giulia Bertaglia, Elisa Iacomini, and Alex Viguerie,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2507_20179.EnsembleKalman
public import PaperLib.Probability.Filtering.KalmanRecursion

/-!
# Ensemble Mean Evolution, Affine Kalman Equivalence, and Subspace Invariance of EKI

This module establishes the structural filter properties of the Ensemble Kalman Inversion (EKI)
algorithm (`ekiStep`, `ekiTrajectory`, `ekiPosterior`) in Section 2.1 of Giulia Bertaglia, Elisa
Iacomini, and Alex Viguerie, *Ensemble-Based Estimation of Alzheimer's Disease Incidence from
Dynamic Population Reconstructions* (`arXiv:2507.20179v1`):

1. **Ensemble mean and anomaly updates**: exact empirical mean evolution `ensembleMean_ekiStep` and
   anomaly-matrix propagation `ensembleAnomalyMatrix_ekiStep`.
2. **Exact affine Kalman reduction**: under affine forward maps $x \mapsto H x + c$, exact
   reduction of `ekiCrossCov`, `ekiInnovCov`, `ekiGain`, and `ensembleCovarianceMatrix` on
   `ekiStep` to `kalmanInnovCov`, `kalmanFilterGain`, and `kalmanMeasUpdateCov` via the Joseph
3. **Iglesias–Law–Stuart prior subspace invariance**: universal invariance of the prior affine hull
   `affineSpan ℝ (Set.range μ₀)` and centered anomaly span across arbitrary nonlinear $J$-step EKI
   trajectories, together with a coupled two-step nonlinear witness on $N_e = 3$, $n = m =
   \mathrm{Fin}\,2$.

## Main declarations

* `Papers.arxiv_2507_20179.ensembleMean_ekiStep`,
  `Papers.arxiv_2507_20179.ensembleMean_ekiStep_of_centered`,
  `Papers.arxiv_2507_20179.ensembleAnomalyMatrix_ekiStep`.
* `Papers.arxiv_2507_20179.ensembleAnomalyMatrix_affine`,
  `Papers.arxiv_2507_20179.ekiCrossCov_affine`, `Papers.arxiv_2507_20179.ekiInnovCov_affine`,
  `Papers.arxiv_2507_20179.ekiGain_affine_eq_kalmanFilterGain`,
  `Papers.arxiv_2507_20179.ensembleCovarianceMatrix_ekiStep_affine_eq_kalmanMeasUpdateCov`.
* `Papers.arxiv_2507_20179.ensembleMean_mem_affineSpan_range`,
  `Papers.arxiv_2507_20179.vectorSpan_range_eq_span_sub_ensembleMean`,
  `Papers.arxiv_2507_20179.ekiStep_mem_affineSpan`,
  `Papers.arxiv_2507_20179.ekiTrajectory_mem_affineSpan_prior`,
  `Papers.arxiv_2507_20179.ekiPosterior_mem_affineSpan_prior`,
  `Papers.arxiv_2507_20179.ekiTrajectory_sub_ensembleMean_mem_span_prior`,
  `Papers.arxiv_2507_20179.ekiPosterior_sub_ensembleMean_mem_span_prior`,
  `Papers.arxiv_2507_20179.exists_nontrivial_ekiTrajectory_fin_three_fin_two`.

## Source correspondence

* `templateArxiv.tex` (`arXiv:2507.20179v1`), Subsection 2.1,
  Algorithm 1 (*EKI for Mortality Estimation*, lines 148–169).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_20179

open ProbabilityTheory
open scoped Matrix

/-! ### Ensemble mean update and exact affine forward-operator Kalman reduction -/
section MeanUpdateAndAffineReduction

private lemma ensembleMean_add {Ne : ℕ} {ι : Type*} (z₁ z₂ : Fin Ne → ι → ℝ) :
    ensembleMean (fun i ↦ z₁ i + z₂ i) = ensembleMean z₁ + ensembleMean z₂ := by
  ext a
  simp only [ensembleMean_apply, Pi.add_apply, Finset.sum_add_distrib, mul_add]

private lemma ensembleMean_sub {Ne : ℕ} {ι : Type*} (z₁ z₂ : Fin Ne → ι → ℝ) :
    ensembleMean (fun i ↦ z₁ i - z₂ i) = ensembleMean z₁ - ensembleMean z₂ := by
  ext a
  simp only [ensembleMean_apply, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

private lemma ensembleMean_const {Ne : ℕ} {ι : Type*} (hNe : 0 < Ne) (c : ι → ℝ) :
    ensembleMean (fun _ : Fin Ne ↦ c) = c := by
  have hNeZero : (Ne : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNe.ne'
  ext a
  simp only [ensembleMean_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hNeZero, one_mul]

private lemma ensembleMean_mulVec {Ne : ℕ} {n m : Type*} [Fintype m] (A : Matrix n m ℝ)
    (z : Fin Ne → m → ℝ) :
    ensembleMean (fun i ↦ A *ᵥ z i) = A *ᵥ ensembleMean z := by
  ext a
  simp only [ensembleMean_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

section GeneralMeanAndAnomalyUpdate

variable {Ne : ℕ} {n m : Type*} [Fintype m] [DecidableEq m]

/-- Empirical ensemble mean update across a single EKI step for $N_e \ge 1$:
$\overline{\mu^+} = \bar{\mu} + K(y^{\mathrm{obs}} + \bar{\epsilon} - \overline{\mathcal{H}(\mu)})$.
-/
theorem ensembleMean_ekiStep (hNe : 0 < Ne) (H : (n → ℝ) → (m → ℝ)) (yObs : m → ℝ)
    (R : Matrix m m ℝ) (μ : Fin Ne → n → ℝ) (ε : Fin Ne → m → ℝ) :
    ensembleMean (ekiStep H yObs R μ ε) =
      ensembleMean μ + ekiGain μ (fun l ↦ H (μ l)) R *ᵥ
        (yObs + ensembleMean ε - ensembleMean (fun l ↦ H (μ l))) := by
  rw [ekiStep_def, ensembleMean_add, ensembleMean_mulVec, ensembleMean_sub, ensembleMean_add,
    ensembleMean_const hNe]

/-- Centered-perturbation ensemble mean update ($\bar{\epsilon} = 0$, $N_e \ge 1$):
$\overline{\mu^+} = \bar{\mu} + K(y^{\mathrm{obs}} - \overline{\mathcal{H}(\mu)})$. -/
theorem ensembleMean_ekiStep_of_centered (hNe : 0 < Ne) (H : (n → ℝ) → (m → ℝ)) (yObs : m → ℝ)
    (R : Matrix m m ℝ) (μ : Fin Ne → n → ℝ) {ε : Fin Ne → m → ℝ} (hε : ensembleMean ε = 0) :
    ensembleMean (ekiStep H yObs R μ ε) =
      ensembleMean μ + ekiGain μ (fun l ↦ H (μ l)) R *ᵥ
        (yObs - ensembleMean (fun l ↦ H (μ l))) := by
  rw [ensembleMean_ekiStep hNe H yObs R μ ε, hε, add_zero]

/-- Empirical anomaly matrix update across a single EKI step ($N_e \ge 1$): the deterministic
observation vector $y^{\mathrm{obs}}$ cancels, leaving
$A(\mu^+) = A(\mu) + K(A(\epsilon) - A(\mathcal{H}(\mu)))$. -/
theorem ensembleAnomalyMatrix_ekiStep (hNe : 0 < Ne) (H : (n → ℝ) → (m → ℝ)) (yObs : m → ℝ)
    (R : Matrix m m ℝ) (μ : Fin Ne → n → ℝ) (ε : Fin Ne → m → ℝ) :
    ensembleAnomalyMatrix (ekiStep H yObs R μ ε) =
      ensembleAnomalyMatrix μ + ekiGain μ (fun l ↦ H (μ l)) R *
        (ensembleAnomalyMatrix ε - ensembleAnomalyMatrix (fun l ↦ H (μ l))) := by
  ext a i
  rw [ensembleAnomalyMatrix_apply, ensembleMean_ekiStep hNe H yObs R μ ε, ekiStep_apply]
  set K := ekiGain μ (fun l ↦ H (μ l)) R
  have hDiff : yObs + ε i - H (μ i) - (yObs + ensembleMean ε - ensembleMean (fun l ↦ H (μ l))) =
      (ε i - ensembleMean ε) - (H (μ i) - ensembleMean (fun l ↦ H (μ l))) := by abel
  have hVec : (μ i + K *ᵥ (yObs + ε i - H (μ i))) -
      (ensembleMean μ + K *ᵥ (yObs + ensembleMean ε - ensembleMean (fun l ↦ H (μ l)))) =
      (μ i - ensembleMean μ) +
        K *ᵥ ((ε i - ensembleMean ε) - (H (μ i) - ensembleMean (fun l ↦ H (μ l)))) := by
    rw [add_sub_add_comm, ← Matrix.mulVec_sub, hDiff]
  have hSub := congr_fun hVec a
  simp only [Pi.sub_apply, Pi.add_apply] at hSub ⊢
  rw [hSub, Matrix.add_apply, ensembleAnomalyMatrix_apply, Matrix.mul_apply]
  simp [Matrix.mulVec, dotProduct, Pi.sub_apply]

end GeneralMeanAndAnomalyUpdate

section AffineOperatorMoments

variable {Ne : ℕ} {n m : Type*} [Fintype n]

/-- Under an affine forward operator $x \mapsto H x + c$ and $N_e \ge 1$, the constant offset $c$
cancels from the predicted observation anomalies: $A(H \mu + c) = H A(\mu)$. -/
theorem ensembleAnomalyMatrix_affine (hNe : 0 < Ne) (H : Matrix m n ℝ) (c : m → ℝ)
    (μ : Fin Ne → n → ℝ) :
    ensembleAnomalyMatrix (fun l ↦ H *ᵥ μ l + c) = H * ensembleAnomalyMatrix μ := by
  ext b i
  rw [ensembleAnomalyMatrix_apply, ensembleMean_add, ensembleMean_mulVec, ensembleMean_const hNe]
  simp only [Pi.add_apply, add_sub_add_right_eq_sub, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    ensembleAnomalyMatrix_apply, ← Finset.sum_sub_distrib, mul_sub]

/-- Exact affine cross-covariance reduction $C_{\mu, H\mu + c} = C_{\mu\mu} H^\top$ for
$N_e \ge 1$. -/
theorem ekiCrossCov_affine (hNe : 0 < Ne) (H : Matrix m n ℝ) (c : m → ℝ) (μ : Fin Ne → n → ℝ) :
    ekiCrossCov μ (fun l ↦ H *ᵥ μ l + c) = ensembleCovarianceMatrix μ * Hᵀ := by
  rw [ekiCrossCov_def, ensembleAnomalyMatrix_affine hNe H c μ, Matrix.transpose_mul,
    ← Matrix.mul_assoc, ← Matrix.smul_mul, ← ensembleCovarianceMatrix_def]

/-- Exact affine innovation-covariance reduction
$C_{H\mu + c, H\mu + c} + R = H C_{\mu\mu} H^\top + R = R_e(H, R, C_{\mu\mu})$ for $N_e \ge 1$. -/
theorem ekiInnovCov_affine (hNe : 0 < Ne) (H : Matrix m n ℝ) (c : m → ℝ) (R : Matrix m m ℝ)
    (μ : Fin Ne → n → ℝ) :
    ekiInnovCov (fun l ↦ H *ᵥ μ l + c) R = kalmanInnovCov H R (ensembleCovarianceMatrix μ) := by
  rw [ekiInnovCov_def, kalmanInnovCov_def, ensembleCovarianceMatrix_def,
    ensembleAnomalyMatrix_affine hNe H c μ, Matrix.transpose_mul, ensembleCovarianceMatrix_def]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

end AffineOperatorMoments

section AffineGainAndCovarianceUpdate

/-- Under an affine forward operator $x \mapsto H x + c$ and $N_e \ge 1$, the empirical EKI gain
coincides with the classical Kalman filter gain `kalmanFilterGain H R (ensembleCovarianceMatrix μ)`.
-/
theorem ekiGain_affine_eq_kalmanFilterGain {Ne : ℕ} {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (hNe : 0 < Ne) (H : Matrix m n ℝ) (c : m → ℝ) (R : Matrix m m ℝ)
    (μ : Fin Ne → n → ℝ) :
    ekiGain μ (fun l ↦ H *ᵥ μ l + c) R = kalmanFilterGain H R (ensembleCovarianceMatrix μ) := by
  rw [ekiGain_def, ekiCrossCov_affine hNe H c μ, ekiInnovCov_affine hNe H c R μ,
    kalmanFilterGain_eq_mul_inv_kalmanInnovCov]

/-- Affine ensemble mean update ($N_e \ge 1$):
$\overline{\mu^+} = \bar{\mu} + K^*(H, R, C_{\mu\mu})(y^{\mathrm{obs}} + \bar{\epsilon} -
(H\bar{\mu} + c))$. -/
theorem ensembleMean_ekiStep_affine {Ne : ℕ} {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (hNe : 0 < Ne) (H : Matrix m n ℝ) (c yObs : m → ℝ) (R : Matrix m m ℝ) (μ : Fin Ne → n → ℝ)
    (ε : Fin Ne → m → ℝ) :
    ensembleMean (ekiStep (fun x ↦ H *ᵥ x + c) yObs R μ ε) =
      ensembleMean μ + kalmanFilterGain H R (ensembleCovarianceMatrix μ) *ᵥ
        (yObs + ensembleMean ε - (H *ᵥ ensembleMean μ + c)) := by
  rw [ensembleMean_ekiStep hNe (fun x ↦ H *ᵥ x + c) yObs R μ ε,
    ekiGain_affine_eq_kalmanFilterGain hNe H c R μ, ensembleMean_add, ensembleMean_mulVec,
    ensembleMean_const hNe]

/-- Affine ensemble anomaly update ($N_e \ge 1$):
$A(\mu^+) = (I - K^* H) A(\mu) + K^* A(\epsilon)$. -/
theorem ensembleAnomalyMatrix_ekiStep_affine {Ne : ℕ} {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (hNe : 0 < Ne) (H : Matrix m n ℝ) (c yObs : m → ℝ)
    (R : Matrix m m ℝ) (μ : Fin Ne → n → ℝ) (ε : Fin Ne → m → ℝ) :
    ensembleAnomalyMatrix (ekiStep (fun x ↦ H *ᵥ x + c) yObs R μ ε) =
      (1 - kalmanFilterGain H R (ensembleCovarianceMatrix μ) * H) * ensembleAnomalyMatrix μ +
        kalmanFilterGain H R (ensembleCovarianceMatrix μ) * ensembleAnomalyMatrix ε := by
  rw [ensembleAnomalyMatrix_ekiStep hNe (fun x ↦ H *ᵥ x + c) yObs R μ ε,
    ekiGain_affine_eq_kalmanFilterGain hNe H c R μ, ensembleAnomalyMatrix_affine hNe H c μ]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  abel

/-- Sample-covariance Joseph formula for an affine EKI step ($N_e \ge 1$) when parameter and
perturbation anomalies are empirically orthogonal ($A(\mu) A(\epsilon)^\top = 0$):
$C_{\mu^+\mu^+} = (I - K^* H) C_{\mu\mu} (I - K^* H)^\top + K^* C_{\epsilon\epsilon} (K^*)^\top$.
-/
theorem ensembleCovarianceMatrix_ekiStep_affine_of_uncorrelated {Ne : ℕ} {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (hNe : 0 < Ne)
    (H : Matrix m n ℝ) (c yObs : m → ℝ) (R : Matrix m m ℝ) (μ : Fin Ne → n → ℝ)
    {ε : Fin Ne → m → ℝ} (hUncorr : ensembleAnomalyMatrix μ * (ensembleAnomalyMatrix ε)ᵀ = 0) :
    ensembleCovarianceMatrix (ekiStep (fun x ↦ H *ᵥ x + c) yObs R μ ε) =
      (1 - kalmanFilterGain H R (ensembleCovarianceMatrix μ) * H) *
        ensembleCovarianceMatrix μ *
        (1 - kalmanFilterGain H R (ensembleCovarianceMatrix μ) * H)ᵀ +
      kalmanFilterGain H R (ensembleCovarianceMatrix μ) *
        ensembleCovarianceMatrix ε *
        (kalmanFilterGain H R (ensembleCovarianceMatrix μ))ᵀ := by
  set K := kalmanFilterGain H R (ensembleCovarianceMatrix μ)
  set Aμ := ensembleAnomalyMatrix μ
  set Aε := ensembleAnomalyMatrix ε
  have hUncorrT : Aε * Aμᵀ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congr_arg Matrix.transpose hUncorr
  rw [ensembleCovarianceMatrix_def, ensembleAnomalyMatrix_ekiStep_affine hNe H c yObs R μ ε]
  have hExpand : ((1 - K * H) * Aμ + K * Aε) * ((1 - K * H) * Aμ + K * Aε)ᵀ =
      (1 - K * H) * (Aμ * Aμᵀ) * (1 - K * H)ᵀ + K * (Aε * Aεᵀ) * Kᵀ := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add]
    have hCross₁ : (1 - K * H) * Aμ * (Aεᵀ * Kᵀ) = 0 := by
      calc (1 - K * H) * Aμ * (Aεᵀ * Kᵀ)
          = (1 - K * H) * (Aμ * Aεᵀ) * Kᵀ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hUncorr, Matrix.mul_zero, Matrix.zero_mul]
    have hCross₂ : K * Aε * (Aμᵀ * (1 - K * H)ᵀ) = 0 := by
      calc K * Aε * (Aμᵀ * (1 - K * H)ᵀ)
          = K * (Aε * Aμᵀ) * (1 - K * H)ᵀ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hUncorrT, Matrix.mul_zero, Matrix.zero_mul]
    rw [hCross₁, hCross₂, add_zero, zero_add]
    simp only [Matrix.mul_assoc]
  rw [hExpand, smul_add, ensembleCovarianceMatrix_def, ensembleCovarianceMatrix_def]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rfl

/-- Exact affine covariance reduction to the classical Kalman measurement-update covariance:
when $N_e \ge 2$, $R \succ 0$, $A(\mu) A(\epsilon)^\top = 0$, and $C_{\epsilon\epsilon} = R$,
`ensembleCovarianceMatrix (ekiStep (fun x ↦ H *ᵥ x + c) yObs R μ ε)` equals
`kalmanMeasUpdateCov H R (ensembleCovarianceMatrix μ)`. -/
theorem ensembleCovarianceMatrix_ekiStep_affine_eq_kalmanMeasUpdateCov {Ne : ℕ} {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (hNe : 2 ≤ Ne)
    (H : Matrix m n ℝ) (c yObs : m → ℝ) {R : Matrix m m ℝ} (hR : R.PosDef)
    (μ : Fin Ne → n → ℝ) {ε : Fin Ne → m → ℝ}
    (hUncorr : ensembleAnomalyMatrix μ * (ensembleAnomalyMatrix ε)ᵀ = 0)
    (hCovε : ensembleCovarianceMatrix ε = R) :
    ensembleCovarianceMatrix (ekiStep (fun x ↦ H *ᵥ x + c) yObs R μ ε) =
      kalmanMeasUpdateCov H R (ensembleCovarianceMatrix μ) := by
  rw [ensembleCovarianceMatrix_ekiStep_affine_of_uncorrelated (by omega : 0 < Ne) H c yObs R μ
    hUncorr, hCovε,
    ← kalmanMeasUpdateCov_eq_joseph H (posSemidef_ensembleCovarianceMatrix hNe μ) hR]

end AffineGainAndCovarianceUpdate

end MeanUpdateAndAffineReduction

/-! ### Iglesias–Law–Stuart prior-ensemble affine and linear subspace invariance -/
section PriorSubspaceProperty

section EnsembleAffineGeometry

variable {Ne : ℕ} {n : Type*}

private lemma sub_ensembleMean_eq_sum_smul_vsub (hNe : 0 < Ne) (μ : Fin Ne → n → ℝ) (p : n → ℝ) :
    p - ensembleMean μ = ∑ k : Fin Ne, (Ne : ℝ)⁻¹ • (p -ᵥ μ k) := by
  have hNeZero : (Ne : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNe.ne'
  ext a
  simp only [Pi.sub_apply, ensembleMean_apply, Finset.sum_apply, Pi.smul_apply, vsub_eq_sub,
    smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hNeZero, one_mul]

/-- For any nonempty ensemble ($N_e \ge 1$), `ensembleMean μ` lies in the affine hull
`affineSpan ℝ (Set.range μ)`. -/
theorem ensembleMean_mem_affineSpan_range (hNe : 0 < Ne) (μ : Fin Ne → n → ℝ) :
    ensembleMean μ ∈ affineSpan ℝ (Set.range μ) := by
  let i₀ : Fin Ne := ⟨0, hNe⟩
  have hDir : ensembleMean μ -ᵥ μ i₀ ∈ (affineSpan ℝ (Set.range μ)).direction := by
    rw [direction_affineSpan]
    have hEq : ensembleMean μ -ᵥ μ i₀ = -∑ k : Fin Ne, (Ne : ℝ)⁻¹ • (μ i₀ -ᵥ μ k) := by
      rw [vsub_eq_sub, ← neg_sub, sub_ensembleMean_eq_sum_smul_vsub hNe μ (μ i₀)]
    rw [hEq]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (Set.mem_range_self i₀) (Set.mem_range_self k)))
  simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hDir
    (subset_affineSpan ℝ (Set.range μ) (Set.mem_range_self i₀))

/-- Equality between the affine direction `vectorSpan ℝ (Set.range μ)` and the linear span of the
centered ensemble anomalies `μ l - ensembleMean μ`. -/
theorem vectorSpan_range_eq_span_sub_ensembleMean (μ : Fin Ne → n → ℝ) :
    vectorSpan ℝ (Set.range μ) =
      Submodule.span ℝ (Set.range fun l : Fin Ne ↦ μ l - ensembleMean μ) := by
  rcases Nat.eq_zero_or_pos Ne with rfl | hNe
  · simp [Set.range_eq_empty]
  · apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨p₁, ⟨l, rfl⟩, p₂, ⟨k, rfl⟩, rfl⟩
      have hDiff : μ l -ᵥ μ k = (μ l - ensembleMean μ) - (μ k - ensembleMean μ) := by
        rw [vsub_eq_sub]; abel
      rw [SetLike.mem_coe]
      change μ l -ᵥ μ k ∈ Submodule.span ℝ (Set.range fun l ↦ μ l - ensembleMean μ)
      rw [hDiff]
      exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self l))
        (Submodule.subset_span (Set.mem_range_self k))
    · rw [Submodule.span_le]
      rintro v ⟨l, rfl⟩
      rw [SetLike.mem_coe]
      change μ l - ensembleMean μ ∈ vectorSpan ℝ (Set.range μ)
      rw [sub_ensembleMean_eq_sum_smul_vsub hNe μ (μ l)]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
        (vsub_mem_vectorSpan ℝ (Set.mem_range_self l) (Set.mem_range_self k))

private lemma anomaly_mulVec_mem_vectorSpan (μ : Fin Ne → n → ℝ) (w : Fin Ne → ℝ) :
    ensembleAnomalyMatrix μ *ᵥ w ∈ vectorSpan ℝ (Set.range μ) := by
  have hExpand : ensembleAnomalyMatrix μ *ᵥ w = ∑ l : Fin Ne, w l • (μ l - ensembleMean μ) := by
    ext a
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hExpand, vectorSpan_range_eq_span_sub_ensembleMean μ]
  exact Submodule.sum_mem _ fun l _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l))

end EnsembleAffineGeometry

section SubspacePropagation

variable {Ne : ℕ} {n m : Type*} [Fintype m] [DecidableEq m]

/-- Single-step Iglesias–Law–Stuart subspace property: for every (possibly nonlinear) forward map
$H$, observation $y^{\mathrm{obs}}$, covariance $R$, and perturbation $\epsilon$, every updated
member `ekiStep H yObs R μ ε i` belongs to `affineSpan ℝ (Set.range μ)`. -/
theorem ekiStep_mem_affineSpan (H : (n → ℝ) → (m → ℝ)) (yObs : m → ℝ) (R : Matrix m m ℝ)
    (μ : Fin Ne → n → ℝ) (ε : Fin Ne → m → ℝ) (i : Fin Ne) :
    ekiStep H yObs R μ ε i ∈ affineSpan ℝ (Set.range μ) := by
  set y : Fin Ne → m → ℝ := fun l ↦ H (μ l)
  set δ : m → ℝ := yObs + ε i - H (μ i)
  let w : Fin Ne → ℝ :=
    ((Ne : ℝ) - 1)⁻¹ • ((ensembleAnomalyMatrix y)ᵀ *ᵥ ((ekiInnovCov y R)⁻¹ *ᵥ δ))
  have hGainVec : ekiGain μ y R *ᵥ δ = ensembleAnomalyMatrix μ *ᵥ w := by
    dsimp only [w]
    rw [ekiGain_def, ekiCrossCov_def, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hDir : ekiGain μ y R *ᵥ δ ∈ (affineSpan ℝ (Set.range μ)).direction := by
    rw [direction_affineSpan, hGainVec]
    exact anomaly_mulVec_mem_vectorSpan μ w
  have hMem := AffineSubspace.vadd_mem_of_mem_direction hDir
    (subset_affineSpan ℝ (Set.range μ) (Set.mem_range_self i))
  simpa only [vadd_eq_add, add_comm, ekiStep_apply] using hMem

/-- Multi-step Iglesias–Law–Stuart prior-subspace invariance: along any $J$-step EKI trajectory
with arbitrary (possibly nonlinear) forward operators $H_j$, observations $y^{\mathrm{obs}}_j$,
covariances $R_j$, and perturbations $\epsilon_j$, every ensemble member
`ekiTrajectory J H yObs R μ₀ ε j i` remains in `affineSpan ℝ (Set.range μ₀)`. -/
theorem ekiTrajectory_mem_affineSpan_prior (J : ℕ) (H : Fin J → (n → ℝ) → (m → ℝ))
    (yObs : Fin J → m → ℝ) (R : Fin J → Matrix m m ℝ) (μ₀ : Fin Ne → n → ℝ)
    (ε : Fin J → Fin Ne → m → ℝ) (j : Fin (J + 1)) (i : Fin Ne) :
    ekiTrajectory J H yObs R μ₀ ε j i ∈ affineSpan ℝ (Set.range μ₀) := by
  revert i
  refine Fin.induction (fun i ↦ ?_) (fun k ih i ↦ ?_) j
  · rw [ekiTrajectory_zero]
    exact subset_affineSpan ℝ (Set.range μ₀) (Set.mem_range_self i)
  · rw [ekiTrajectory_succ]
    have hLe : affineSpan ℝ (Set.range (ekiTrajectory J H yObs R μ₀ ε k.castSucc)) ≤
        affineSpan ℝ (Set.range μ₀) :=
      affineSpan_le.mpr (Set.range_subset_iff.mpr ih)
    exact hLe (ekiStep_mem_affineSpan (H k) (yObs k) (R k)
      (ekiTrajectory J H yObs R μ₀ ε k.castSucc) (ε k) i)

/-- Terminal Iglesias–Law–Stuart prior-subspace invariance: every posterior ensemble member
`ekiPosterior J H yObs R μ₀ ε i` belongs to `affineSpan ℝ (Set.range μ₀)`. -/
theorem ekiPosterior_mem_affineSpan_prior (J : ℕ) (H : Fin J → (n → ℝ) → (m → ℝ))
    (yObs : Fin J → m → ℝ) (R : Fin J → Matrix m m ℝ) (μ₀ : Fin Ne → n → ℝ)
    (ε : Fin J → Fin Ne → m → ℝ) (i : Fin Ne) :
    ekiPosterior J H yObs R μ₀ ε i ∈ affineSpan ℝ (Set.range μ₀) :=
  ekiTrajectory_mem_affineSpan_prior J H yObs R μ₀ ε (Fin.last J) i

/-- Single-step centered prior-anomaly subspace property: `ekiStep H yObs R μ ε i - ensembleMean μ`
lies in the linear span of the centered anomalies `μ l - ensembleMean μ`. -/
theorem ekiStep_sub_ensembleMean_mem_span (H : (n → ℝ) → (m → ℝ)) (yObs : m → ℝ)
    (R : Matrix m m ℝ) (μ : Fin Ne → n → ℝ) (ε : Fin Ne → m → ℝ) (i : Fin Ne) :
    ekiStep H yObs R μ ε i - ensembleMean μ ∈
      Submodule.span ℝ (Set.range fun l : Fin Ne ↦ μ l - ensembleMean μ) := by
  rw [← vectorSpan_range_eq_span_sub_ensembleMean μ, ← direction_affineSpan, ← vsub_eq_sub]
  exact AffineSubspace.vsub_mem_direction (ekiStep_mem_affineSpan H yObs R μ ε i)
    (ensembleMean_mem_affineSpan_range i.pos μ)

/-- Multi-step centered prior-anomaly subspace invariance: for every step $j$ and member $i$,
the displacement `ekiTrajectory J H yObs R μ₀ ε j i - ensembleMean μ₀` lies in
`Submodule.span ℝ (Set.range fun l ↦ μ₀ l - ensembleMean μ₀)`. -/
theorem ekiTrajectory_sub_ensembleMean_mem_span_prior (J : ℕ) (H : Fin J → (n → ℝ) → (m → ℝ))
    (yObs : Fin J → m → ℝ) (R : Fin J → Matrix m m ℝ) (μ₀ : Fin Ne → n → ℝ)
    (ε : Fin J → Fin Ne → m → ℝ) (j : Fin (J + 1)) (i : Fin Ne) :
    ekiTrajectory J H yObs R μ₀ ε j i - ensembleMean μ₀ ∈
      Submodule.span ℝ (Set.range fun l : Fin Ne ↦ μ₀ l - ensembleMean μ₀) := by
  rw [← vectorSpan_range_eq_span_sub_ensembleMean μ₀, ← direction_affineSpan, ← vsub_eq_sub]
  exact AffineSubspace.vsub_mem_direction (ekiTrajectory_mem_affineSpan_prior J H yObs R μ₀ ε j i)
    (ensembleMean_mem_affineSpan_range i.pos μ₀)

/-- Terminal centered prior-anomaly subspace invariance: every posterior displacement
`ekiPosterior J H yObs R μ₀ ε i - ensembleMean μ₀` lies in
`Submodule.span ℝ (Set.range fun l ↦ μ₀ l - ensembleMean μ₀)`. -/
theorem ekiPosterior_sub_ensembleMean_mem_span_prior (J : ℕ) (H : Fin J → (n → ℝ) → (m → ℝ))
    (yObs : Fin J → m → ℝ) (R : Fin J → Matrix m m ℝ) (μ₀ : Fin Ne → n → ℝ)
    (ε : Fin J → Fin Ne → m → ℝ) (i : Fin Ne) :
    ekiPosterior J H yObs R μ₀ ε i - ensembleMean μ₀ ∈
      Submodule.span ℝ (Set.range fun l : Fin Ne ↦ μ₀ l - ensembleMean μ₀) :=
  ekiTrajectory_sub_ensembleMean_mem_span_prior J H yObs R μ₀ ε (Fin.last J) i

end SubspacePropagation

end PriorSubspaceProperty

/-! ### Non-degenerate multi-step nonlinear EKI witness on `Ne = 3`, `n = Fin 2`, `m = Fin 2` -/
section MultiStepWitness

private def witnessNoiseCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b : Fin 2 ↦ if a = b then (4 : ℝ) else 2

private lemma posDef_witnessNoiseCov : witnessNoiseCov.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext a b; fin_cases a <;> fin_cases b <;> simp [witnessNoiseCov], fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h
    exact hx (funext fun a ↦ by fin_cases a <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ witnessNoiseCov *ᵥ x =
      2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * (x 0 + x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, witnessNoiseCov,
      Matrix.of_apply, Fin.isValue]
    norm_num
    ring
  rw [hquad]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]

private def witnessPrior : Fin 3 → Fin 2 → ℝ
  | 0 => ![2, 0]
  | 1 => ![-2, 2]
  | 2 => ![0, -2]

private def witnessForward : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)
  | 0 => fun x ↦ x
  | 1 => fun x ↦ ![x 0, 3 * (x 1 - 1) ^ 2 + x 1]

private def witnessObs : Fin 2 → Fin 2 → ℝ
  | 0 => ![4, 4]
  | 1 => ![5, 7]

private def witnessPert : Fin 2 → Fin 3 → Fin 2 → ℝ
  | 0, 0 => ![2, 0]
  | 0, 1 => ![2, 2]
  | 0, 2 => ![-4, -2]
  | 1, 0 => ![0, 0]
  | 1, 1 => ![0, 0]
  | 1, 2 => ![0, 0]

private lemma inv_eight_smul_one :
    ((8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (8⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (by norm_num : (8 : ℝ) ≠ 0),
    one_smul, Matrix.mul_one]

/-- Concrete coupled two-step ($J = 2$) nonlinear EKI witness on ensemble size $N_e = 3$ and
dimensions $n = m = \mathrm{Fin}\,2$ exhibiting non-diagonal positive-definite noise and innovation
covariances, a genuinely nonlinear second-step forward map, distinct ensemble states across prior,
intermediate, and terminal posterior steps, and prior affine subspace invariance. -/
theorem exists_nontrivial_ekiTrajectory_fin_three_fin_two :
    ∃ (H : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (yObs : Fin 2 → Fin 2 → ℝ)
      (R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (μ₀ : Fin 3 → Fin 2 → ℝ)
      (ε : Fin 2 → Fin 3 → Fin 2 → ℝ),
      (∀ j : Fin 2, (R j).PosDef ∧ R j 0 1 ≠ 0) ∧
      ensembleCovarianceMatrix μ₀ 0 1 ≠ 0 ∧
      (H 1 (![1, 2] + ![1, 2]) ≠ H 1 ![1, 2] + H 1 ![1, 2]) ∧
      (∀ j : Fin 2,
        (ekiInnovCov
          (fun l ↦ H j (ekiTrajectory 2 H yObs R μ₀ ε j.castSucc l)) (R j)).PosDef) ∧
      ekiTrajectory 2 H yObs R μ₀ ε 1 ≠ μ₀ ∧
      ekiPosterior 2 H yObs R μ₀ ε ≠ ekiTrajectory 2 H yObs R μ₀ ε 1 ∧
      ekiPosterior 2 H yObs R μ₀ ε ≠ μ₀ ∧
      (∀ j : Fin 3, ∀ i : Fin 3,
        ekiTrajectory 2 H yObs R μ₀ ε j i ∈ affineSpan ℝ (Set.range μ₀)) := by
  let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ witnessNoiseCov
  let μ₁ : Fin 3 → Fin 2 → ℝ := fun | 0 => ![3, 1] | 1 => ![1, 2] | 2 => ![-1, 0]
  have hInnov₀ : ekiInnovCov (fun l ↦ witnessForward 0 (witnessPrior l)) (R 0) =
      (8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [ekiInnovCov_apply, ensembleCovarianceMatrix_apply, Fin.sum_univ_three,
        witnessForward, witnessPrior, R, witnessNoiseCov] <;> norm_num
  have hStep₁ : ekiTrajectory 2 witnessForward witnessObs R witnessPrior witnessPert 1 = μ₁ := by
    have hSucc : ekiTrajectory 2 witnessForward witnessObs R witnessPrior witnessPert 1 =
        ekiStep (witnessForward 0) (witnessObs 0) (R 0) witnessPrior (witnessPert 0) := by
      simpa using ekiTrajectory_succ 2 witnessForward witnessObs R witnessPrior witnessPert 0
    rw [hSucc]
    ext i a; fin_cases i <;> fin_cases a <;>
      (rw [ekiStep_apply, Pi.add_apply, ekiGain_def, hInnov₀, inv_eight_smul_one];
       simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, ekiCrossCov_apply,
         Fin.sum_univ_two, Fin.sum_univ_three, witnessForward, witnessPrior, witnessObs,
         witnessPert, μ₁];
       norm_num)
  have hInnov₁ : ekiInnovCov (fun l ↦ witnessForward 1 (μ₁ l)) (R 1) =
      (8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [ekiInnovCov_apply, ensembleCovarianceMatrix_apply, Fin.sum_univ_three,
        witnessForward, μ₁, R, witnessNoiseCov] <;> norm_num
  have hPost : ekiPosterior 2 witnessForward witnessObs R witnessPrior witnessPert =
      ekiStep (witnessForward 1) (witnessObs 1) (R 1) μ₁ (witnessPert 1) := by
    rw [ekiPosterior_def, show Fin.last 2 = (1 : Fin 2).succ from rfl, ekiTrajectory_succ]
    change ekiStep (witnessForward 1) (witnessObs 1) (R 1)
      (ekiTrajectory 2 witnessForward witnessObs R witnessPrior witnessPert 1) (witnessPert 1) = _
    rw [hStep₁]
  refine ⟨witnessForward, witnessObs, R, witnessPrior, witnessPert,
    fun _ ↦ ⟨posDef_witnessNoiseCov, by simp [R, witnessNoiseCov]⟩, ?_, ?_,
    fun j ↦ posDef_ekiInnovCov (by decide : 2 ≤ 3) _ posDef_witnessNoiseCov, ?_, ?_, ?_,
    fun j i ↦ ekiTrajectory_mem_affineSpan_prior 2 witnessForward witnessObs R witnessPrior
      witnessPert j i⟩
  · simp [ensembleCovarianceMatrix_apply, Fin.sum_univ_three, witnessPrior]
    norm_num
  · intro hLin
    have h1 := congr_fun hLin 1
    simp [witnessForward] at h1
    norm_num at h1
  · intro hEq₁
    have h00 := congr_fun (congr_fun (hStep₁.symm.trans hEq₁) 0) 0
    simp [μ₁, witnessPrior] at h00
  · intro hEq₂
    have h00 := congr_fun (congr_fun hEq₂ 0) 0
    rw [hPost, hStep₁, ekiStep_apply, Pi.add_apply, ekiGain_def, hInnov₁,
      inv_eight_smul_one] at h00
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, ekiCrossCov_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, witnessForward, μ₁, witnessObs, witnessPert] at h00
    norm_num at h00
  · intro hEq₀
    have h00 := congr_fun (congr_fun hEq₀ 0) 0
    rw [hPost, ekiStep_apply, Pi.add_apply, ekiGain_def, hInnov₁, inv_eight_smul_one] at h00
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, ekiCrossCov_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, witnessForward, μ₁, witnessPrior, witnessObs, witnessPert] at h00
    norm_num at h00

end MultiStepWitness

end Papers.arxiv_2507_20179
