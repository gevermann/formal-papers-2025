module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicol\'as A. Barnafi, Massimiliano Lupo
   Pasini, "Two-Level Sketching Alternating Anderson acceleration for Complex Physics
   Applications", arXiv:2505.08587 (v2), https://arxiv.org/abs/2505.08587. Original paper
   copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Papers.arxiv_2505_08587.SketchingStability

import Mathlib.Analysis.PSeries

/-!
# Adaptive Second-Level Sketching Thresholds, Spectral/Lipschitz Estimators, and Step Selection

Formalization of Subsections 4.1 and 4.3, Algorithm 4 (`\label{alg:adaptive step}`), and Section
5.1.2 of Nicolás A. Barnafi and Massimiliano Lupo Pasini, *Two-Level Sketching Alternating Anderson
Acceleration for Complex Physics Applications* (`main.tex`):

1. **Stability thresholds** (`colEpsilonLHS`, `windowEpsilonLHS`, `epsilonRHS`): columnwise and
   window-minimum admissible perturbation bounds, equivalence with guarded stability under unit
   complement norms, and unconditional `‖δf‖ = ε_RHS * ‖f‖`.
2. **Spectral and Lipschitz estimators** (`gramMinSingularEst`, `invPowerStep`, `invPowerIter`,
   `secantLipschitzRatio`, `runningLipschitzStep`, `runningLipschitzSeq`): Rayleigh upper bounds on
   `Matrix.minSingularValue`, monotone inverse-power improvement, and running secant bounds on `L`.
3. **Root-mean-square (`RMS`) scaling, adaptivity weights, and step selection** (`rmsNorm`,
   `scaledColEpsilonLHS`, `scaledWindowEpsilonLHS`, `invPowerAdaptWeight`,
   `printedPowerAdaptWeight`, `constAdaptWeight`, `AdaptivityStrategy`,
   `AdaptivityStrategy.weightSeq`, `AdaptivityStrategy.selectProjector`, `adaptiveProjectorStep`):
   derivation of `N = Fintype.card n` from `rmsNorm`, `p`-series summability versus divergence,
   strategy-dispatched weight sequences and projector selection across all five strategies, and
   end-to-end RHS, finite-window LHS, and infinite-horizon `tsum` backward-stability soundness.
4. **Counterexample and `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`**: refutation of
   `\max_j` in `\label{alg:adaptive step}`, active acceptance versus fallback witnesses for
   `adaptiveProjectorStep`, and strict inverse-power improvement on `diag(1, 2)`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2505_08587`: `colEpsilonLHS`, `windowEpsilonLHS`,
`windowEpsilonLHS_le_colEpsilonLHS`, `le_windowEpsilonLHS_iff`,
`active_restrictionProj_stability_iff_le_windowEpsilonLHS`, `epsilonRHS`,
`norm_residualPerturbationVec_eq_epsilonRHS_mul`, `epsilonRHS_restrictionProj_le_one`,
`gramMinSingularEst`, `gramMinSingularEst_smul`, `gramMinSingularEst_mul_norm`,
`gramMinSingularEst_eq_div_norm`, `minSingularValue_le_gramMinSingularEst`, `invPowerStep`,
`invPowerIter`, `invPowerStep_ne_zero`, `gramMinSingularEst_invPowerStep_le`,
`antitone_gramMinSingularEst_invPowerIter`, `minSingularValue_le_gramMinSingularEst_invPowerIter`,
`secantLipschitzRatio`, `runningLipschitzStep`, `runningLipschitzSeq`,
`monotone_runningLipschitzSeq`, `norm_le_runningLipschitzSeq_mul`,
`norm_apply_sub_le_runningLipschitzSeq_mul`, `runningLipschitzSeq_le_of_lipschitz`, `rmsNorm`,
`rmsNorm_sq`, `norm_eq_sqrt_card_mul_rmsNorm`, `rmsNorm_div_rmsNorm_eq_epsilonRHS`,
`scaledColEpsilonLHS`, `scaledColEpsilonLHS_card_eq_rms`, `scaledWindowEpsilonLHS`,
`invPowerAdaptWeight`, `summable_invPowerAdaptWeight_iff`,
`summable_invPowerAdaptWeight_eleven_tenths`, `printedPowerAdaptWeight`,
`not_summable_printedPowerAdaptWeight`, `constAdaptWeight`, `not_summable_constAdaptWeight`,
`AdaptivityStrategy`, `card_adaptivityStrategy`, `AdaptivityStrategy.weightSeq`,
`AdaptivityStrategy.weightSeq_pos`, `AdaptivityStrategy.weightSeq_nonneg`,
`AdaptivityStrategy.summable_weightSeq_iff`, `adaptiveProjectorStep`,
`norm_residualPerturbationVec_adaptiveProjectorStep_le`,
`norm_one_sub_adaptiveProjectorStep_le_one`, `lhsPerturbationNorm_adaptiveProjectorStep_le`,
`lhsPerturbationNorm_adaptiveProjectorStep_scaled_le`, `AdaptivityStrategy.selectProjector`,
`AdaptivityStrategy.selectProjector_eq_or_eq_one`,
`AdaptivityStrategy.norm_residualPerturbationVec_selectProjector_le`,
`AdaptivityStrategy.lhsPerturbationNorm_selectProjector_le`,
`AdaptivityStrategy.lhsPerturbationNorm_selectProjector_le_tsum`,
`exists_sup_colEpsilonLHS_violates_stability_fin_two`,
`exists_adaptiveProjectorStep_accept_and_reject_fin_two`,
`exists_gramMinSingularEst_invPowerStep_strict_lt_fin_two`.

## Source correspondence

Anchored to `main.tex`:
- Subsection 4.1 (`\label{eq:restriction epsilon intermediate}`, `\label{eq:epsilon bound}`,
  `\label{eq:L estimate}`, `\label{eq:erhs definition}`, lines 297–322): `colEpsilonLHS`,
  `windowEpsilonLHS`, `le_windowEpsilonLHS_iff`,
  `active_restrictionProj_stability_iff_le_windowEpsilonLHS`, `epsilonRHS`,
  `norm_residualPerturbationVec_eq_epsilonRHS_mul`, `gramMinSingularEst`, `invPowerStep`,
  `invPowerIter`, `gramMinSingularEst_invPowerStep_le`, `runningLipschitzSeq`,
  `runningLipschitzSeq_le_of_lipschitz`.
- Subsection 4.3 & Algorithm 4 (`\label{section:adaptive step}`, `\label{alg:adaptive step}`,
  lines 437–476) and Section 5.1.2 (lines 542–550): `rmsNorm`, `rmsNorm_sq`, `scaledColEpsilonLHS`,
  `scaledColEpsilonLHS_card_eq_rms`, `scaledWindowEpsilonLHS`, `invPowerAdaptWeight`,
  `summable_invPowerAdaptWeight_eleven_tenths`, `constAdaptWeight`, `not_summable_constAdaptWeight`,
  `AdaptivityStrategy`, `AdaptivityStrategy.weightSeq`, `AdaptivityStrategy.summable_weightSeq_iff`,
  `adaptiveProjectorStep`, `lhsPerturbationNorm_adaptiveProjectorStep_le`,
  `lhsPerturbationNorm_adaptiveProjectorStep_scaled_le`, `AdaptivityStrategy.selectProjector`,
  `AdaptivityStrategy.norm_residualPerturbationVec_selectProjector_le`,
  `AdaptivityStrategy.lhsPerturbationNorm_selectProjector_le`,
  `AdaptivityStrategy.lhsPerturbationNorm_selectProjector_le_tsum`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2505_08587

/-! ### 1. Left-Hand and Right-Hand Sketching Stability Thresholds -/

section StabilityThresholds
variable {n ι : Type*} [Fintype n]

/-- Single-column left-hand sketching threshold `η_j * σ / (L * ‖f‖ * ‖Δx_j‖) - 1`. -/
noncomputable def colEpsilonLHS (η_j σ L : ℝ) (f Δx_j : EuclideanSpace ℝ n) : ℝ :=
  η_j * σ / (L * ‖f‖ * ‖Δx_j‖) - 1
/-- Definitional formula for `Papers.arxiv_2505_08587.colEpsilonLHS`. -/
theorem colEpsilonLHS_def (η_j σ L : ℝ) (f Δx_j : EuclideanSpace ℝ n) :
    colEpsilonLHS η_j σ L f Δx_j = η_j * σ / (L * ‖f‖ * ‖Δx_j‖) - 1 := rfl
/-- Window-minimum left-hand sketching threshold `inf'_j (colEpsilonLHS (η j) σ L f (Δx j))`. -/
noncomputable def windowEpsilonLHS [Fintype ι] [Nonempty ι] (η : ι → ℝ) (σ L : ℝ)
    (f : EuclideanSpace ℝ n) (Δx : ι → EuclideanSpace ℝ n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ colEpsilonLHS (η j) σ L f (Δx j)
/-- Definitional formula for `Papers.arxiv_2505_08587.windowEpsilonLHS`. -/
theorem windowEpsilonLHS_def [Fintype ι] [Nonempty ι] (η : ι → ℝ) (σ L : ℝ)
    (f : EuclideanSpace ℝ n) (Δx : ι → EuclideanSpace ℝ n) :
    windowEpsilonLHS η σ L f Δx =
      Finset.univ.inf' Finset.univ_nonempty fun j ↦ colEpsilonLHS (η j) σ L f (Δx j) := rfl
/-- `windowEpsilonLHS` bounds below every individual column threshold `colEpsilonLHS`. -/
theorem windowEpsilonLHS_le_colEpsilonLHS [Fintype ι] [Nonempty ι] (η : ι → ℝ) (σ L : ℝ)
    (f : EuclideanSpace ℝ n) (Δx : ι → EuclideanSpace ℝ n) (j : ι) :
    windowEpsilonLHS η σ L f Δx ≤ colEpsilonLHS (η j) σ L f (Δx j) :=
  Finset.inf'_le _ (Finset.mem_univ j)
/-- Universal lower-bound characterization of `windowEpsilonLHS`. -/
theorem le_windowEpsilonLHS_iff_forall [Fintype ι] [Nonempty ι] {c : ℝ} {η : ι → ℝ} {σ L : ℝ}
    {f : EuclideanSpace ℝ n} {Δx : ι → EuclideanSpace ℝ n} :
    c ≤ windowEpsilonLHS η σ L f Δx ↔ ∀ j : ι, c ≤ colEpsilonLHS (η j) σ L f (Δx j) := by
  rw [windowEpsilonLHS_def, Finset.le_inf'_iff]
  exact ⟨fun h j ↦ h j (Finset.mem_univ j), fun h j _ ↦ h j⟩

/-- **Exact stability threshold equivalence:** under `0 < L`, `-1 < ε`, `f ≠ 0`, and
`∀ j, Δx j ≠ 0`, `ε ≤ windowEpsilonLHS η σ L f Δx` holds iff every `j : ι` satisfies
`1 ≤ η j * (σ / (L * ‖f‖ * ‖Δx j‖ * (1 + ε)))`. -/
theorem le_windowEpsilonLHS_iff [Fintype ι] [Nonempty ι] {η : ι → ℝ} {σ L ε : ℝ}
    {f : EuclideanSpace ℝ n} {Δx : ι → EuclideanSpace ℝ n} (hL : 0 < L) (hε : -1 < ε)
    (hf : f ≠ 0) (hΔx : ∀ j : ι, Δx j ≠ 0) :
    ε ≤ windowEpsilonLHS η σ L f Δx ↔
      ∀ j : ι, 1 ≤ η j * (σ / (L * ‖f‖ * ‖Δx j‖ * (1 + ε))) := by
  rw [le_windowEpsilonLHS_iff_forall]; refine forall_congr' fun j ↦ ?_
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hΔx_pos : 0 < ‖Δx j‖ := norm_pos_iff.mpr (hΔx j); have hε1_pos : 0 < 1 + ε := by linarith
  have hD_pos : 0 < L * ‖f‖ * ‖Δx j‖ := by positivity
  rw [colEpsilonLHS_def, le_sub_iff_add_le', le_div_iff₀ hD_pos, mul_comm (1 + ε),
    ← mul_div_assoc, le_div_iff₀ (mul_pos hD_pos hε1_pos), one_mul]

/-- **Active restriction-projector stability equivalence:** when `(M j)ᵀ.IsUnitaryCols` and
`restrictionProj (M j) ≠ 1` for every `j : ι`, the columnwise operator-norm stability bound holds
iff `ε ≤ windowEpsilonLHS η σ L f Δx`. -/
theorem active_restrictionProj_stability_iff_le_windowEpsilonLHS {ℓ : Type*} [DecidableEq n]
    [Fintype ℓ] [DecidableEq ℓ] [Fintype ι] [Nonempty ι] {M : ι → Matrix ℓ n ℝ}
    (hM : ∀ j : ι, (M j)ᵀ.IsUnitaryCols) (hne : ∀ j : ι, restrictionProj (M j) ≠ 1)
    {η : ι → ℝ} {σ L ε : ℝ} {f : EuclideanSpace ℝ n} {Δx : ι → EuclideanSpace ℝ n}
    (hL : 0 < L) (hε : -1 < ε) (hf : f ≠ 0) (hΔx : ∀ j : ι, Δx j ≠ 0) :
    (∀ j : ι, ‖(1 - restrictionProj (M j)).toEuclideanLin.toContinuousLinearMap‖ ≤
        η j * (σ / (L * ‖f‖ * ‖Δx j‖ * (1 + ε)))) ↔
      ε ≤ windowEpsilonLHS η σ L f Δx := by
  have hnorm : ∀ j : ι,
      ‖(1 - restrictionProj (M j)).toEuclideanLin.toContinuousLinearMap‖ = 1 :=
    fun j ↦ norm_one_sub_restrictionProj_eq_one_of_ne_one (hM j) (hne j)
  simp_rw [hnorm]; exact (le_windowEpsilonLHS_iff hL hε hf hΔx).symm
end StabilityThresholds

section EpsilonRHS
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Relative right-hand residual perturbation ratio `‖residualPerturbationVec P f‖ / ‖f‖`. -/
noncomputable def epsilonRHS (P : Matrix n n ℝ) (f : EuclideanSpace ℝ n) : ℝ :=
  ‖residualPerturbationVec P f‖ / ‖f‖
/-- Definitional formula for `Papers.arxiv_2505_08587.epsilonRHS`. -/
theorem epsilonRHS_def (P : Matrix n n ℝ) (f : EuclideanSpace ℝ n) :
    epsilonRHS P f = ‖residualPerturbationVec P f‖ / ‖f‖ := rfl
/-- `epsilonRHS P f` is unconditionally nonnegative. -/
theorem epsilonRHS_nonneg (P : Matrix n n ℝ) (f : EuclideanSpace ℝ n) : 0 ≤ epsilonRHS P f :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)
@[simp, grind =] theorem epsilonRHS_one (f : EuclideanSpace ℝ n) :
    epsilonRHS (1 : Matrix n n ℝ) f = 0 := by simp [epsilonRHS_def]
@[simp, grind =] theorem epsilonRHS_zero_right (P : Matrix n n ℝ) : epsilonRHS P 0 = 0 := by
  simp [epsilonRHS_def]
/-- **Unconditional right-hand residual perturbation factorization:**
`‖residualPerturbationVec P f‖ = epsilonRHS P f * ‖f‖` for every `f : EuclideanSpace ℝ n`. -/
theorem norm_residualPerturbationVec_eq_epsilonRHS_mul (P : Matrix n n ℝ)
    (f : EuclideanSpace ℝ n) : ‖residualPerturbationVec P f‖ = epsilonRHS P f * ‖f‖ := by
  by_cases hf : f = 0 <;> [simp [hf]; skip]
  rw [epsilonRHS_def, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hf)]
/-- Under row-orthonormality `Mᵀ.IsUnitaryCols`, `epsilonRHS (restrictionProj M) f ≤ 1`. -/
theorem epsilonRHS_restrictionProj_le_one {ℓ : Type*} [Fintype ℓ] [DecidableEq ℓ]
    {M : Matrix ℓ n ℝ} (hM : Mᵀ.IsUnitaryCols) (f : EuclideanSpace ℝ n) :
    epsilonRHS (restrictionProj M) f ≤ 1 := by
  by_cases hf : f = 0 <;> [simp [hf]; skip]
  rw [epsilonRHS_def, residualPerturbationVec_def, norm_neg, div_le_one (norm_pos_iff.mpr hf)]
  exact norm_one_sub_restrictionProj_toEuclideanLin_le hM f
end EpsilonRHS

/-! ### 2. Inverse Power Singular-Value Estimator and Running Secant Lipschitz Estimator -/

section InversePowerEstimator
private lemma toEuclideanLin_mul_apply {n r p : Type*} [Fintype r] [DecidableEq r] [Fintype p]
    [DecidableEq p] (A : Matrix n r ℝ) (B : Matrix r p ℝ) (x : EuclideanSpace ℝ p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])
private lemma toEuclideanLin_transpose_eq_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) : Rᵀ.toEuclideanLin = LinearMap.adjoint R.toEuclideanLin := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

/-- Square-root Gram Rayleigh-quotient singular-value estimator
`√(rayleighQuotient (Rᵀ * R) v)` at test vector `v : EuclideanSpace ℝ ι`. -/
noncomputable def gramMinSingularEst {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) : ℝ := Real.sqrt (Matrix.rayleighQuotient (Rᵀ * R) v.ofLp)
/-- Definitional formula for `Papers.arxiv_2505_08587.gramMinSingularEst`. -/
theorem gramMinSingularEst_def {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    gramMinSingularEst R v = Real.sqrt (Matrix.rayleighQuotient (Rᵀ * R) v.ofLp) := rfl
/-- `gramMinSingularEst R v` is unconditionally nonnegative. -/
theorem gramMinSingularEst_nonneg {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) : 0 ≤ gramMinSingularEst R v := Real.sqrt_nonneg _
@[simp, grind =] theorem gramMinSingularEst_zero_right {ι : Type*} [Fintype ι]
    (R : Matrix ι ι ℝ) : gramMinSingularEst R 0 = 0 := by simp [gramMinSingularEst_def]
/-- `gramMinSingularEst` is invariant under nonzero scalar rescaling of the test vector `v`. -/
theorem gramMinSingularEst_smul {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) {c : ℝ} (hc : c ≠ 0)
    (v : EuclideanSpace ℝ ι) : gramMinSingularEst R (c • v) = gramMinSingularEst R v := by
  rw [gramMinSingularEst_def, gramMinSingularEst_def, WithLp.ofLp_smul,
    Matrix.rayleighQuotient_smul (Rᵀ * R) hc v.ofLp]
private lemma inner_transpose_mul_self_eq_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪(Rᵀ * R).toEuclideanLin v, v⟫_ℝ = ‖R.toEuclideanLin v‖ ^ 2 := by
  rw [toEuclideanLin_mul_apply, toEuclideanLin_transpose_eq_adjoint R,
    LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- Cleared-denominator identity `gramMinSingularEst R v * ‖v‖ = ‖R.toEuclideanLin v‖` valid for
every `v : EuclideanSpace ℝ ι`. -/
theorem gramMinSingularEst_mul_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) : gramMinSingularEst R v * ‖v‖ = ‖R.toEuclideanLin v‖ := by
  by_cases hv : v = 0 <;> [simp [hv]; skip]
  refine (sq_eq_sq₀ (mul_nonneg (gramMinSingularEst_nonneg R v) (norm_nonneg v))
    (norm_nonneg _)).mp ?_
  have hv_sq_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hray : Matrix.rayleighQuotient (Rᵀ * R) v.ofLp = ‖R.toEuclideanLin v‖ ^ 2 / ‖v‖ ^ 2 := by
    rw [Matrix.rayleighQuotient_eq_re_inner_div_sq_norm, inner_transpose_mul_self_eq_norm_sq,
      RCLike.re_to_real]
  rw [mul_pow, gramMinSingularEst_def, hray,
    Real.sq_sqrt (div_nonneg (sq_nonneg _) (sq_nonneg _)), div_mul_cancel₀ _ hv_sq_ne]
/-- For any nonzero vector `v ≠ 0`, `gramMinSingularEst R v = ‖R.toEuclideanLin v‖ / ‖v‖`. -/
theorem gramMinSingularEst_eq_div_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    gramMinSingularEst R v = ‖R.toEuclideanLin v‖ / ‖v‖ :=
  eq_div_of_mul_eq (norm_ne_zero_iff.mpr hv) (gramMinSingularEst_mul_norm R v)
/-- **Rayleigh upper bound on `minSingularValue`:** for `v ≠ 0`,
`R.minSingularValue ≤ gramMinSingularEst R v`. -/
theorem minSingularValue_le_gramMinSingularEst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    R.minSingularValue ≤ gramMinSingularEst R v := by
  rw [gramMinSingularEst_eq_div_norm R hv, le_div_iff₀ (norm_pos_iff.mpr hv)]
  exact R.minSingularValue_mul_norm_le v

/-- Single unnormalized inverse-power step `v ↦ (Rᵀ * R)⁻¹ v` on the Gram matrix `Rᵀ * R`. -/
noncomputable def invPowerStep {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := (Rᵀ * R)⁻¹.toEuclideanLin v
/-- Definitional formula for `Papers.arxiv_2505_08587.invPowerStep`. -/
theorem invPowerStep_def {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) : invPowerStep R v = (Rᵀ * R)⁻¹.toEuclideanLin v := rfl
@[simp, grind =] theorem invPowerStep_zero_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) : invPowerStep R 0 = 0 := by simp [invPowerStep_def]
/-- `k`-fold inverse-power iterate `(invPowerStep R)^[k] v₀` starting from `v₀`. -/
noncomputable def invPowerIter {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ)
    (k : ℕ) (v₀ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := (invPowerStep R)^[k] v₀
/-- Definitional formula for `Papers.arxiv_2505_08587.invPowerIter`. -/
theorem invPowerIter_def {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ)
    (k : ℕ) (v₀ : EuclideanSpace ℝ ι) : invPowerIter R k v₀ = (invPowerStep R)^[k] v₀ := rfl
@[simp, grind =] theorem invPowerIter_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (v₀ : EuclideanSpace ℝ ι) : invPowerIter R 0 v₀ = v₀ := rfl
@[simp, grind =] theorem invPowerIter_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (k : ℕ) (v₀ : EuclideanSpace ℝ ι) :
    invPowerIter R (k + 1) v₀ = invPowerStep R (invPowerIter R k v₀) :=
  Function.iterate_succ_apply' (invPowerStep R) k v₀

private lemma gram_mul_invPowerStep {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Matrix ι ι ℝ}
    (hR : IsUnit R) (v : EuclideanSpace ℝ ι) :
    (Rᵀ * R).toEuclideanLin (invPowerStep R v) = v := by
  have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  rw [invPowerStep_def, ← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv (Rᵀ * R)
    (by rw [Matrix.det_mul, Matrix.det_transpose]; exact hdetR.mul hdetR)]
  simp [Matrix.toEuclideanLin]
/-- For nonsingular `R` (`IsUnit R`), `invPowerStep R` preserves nonzeroness of vectors. -/
theorem invPowerStep_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Matrix ι ι ℝ}
    (hR : IsUnit R) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    invPowerStep R v ≠ 0 := fun h0 ↦ hv (by simpa [h0] using (gram_mul_invPowerStep hR v).symm)

/-- **Monotone improvement of `gramMinSingularEst` under `invPowerStep`:** for `IsUnit R` and
`v ≠ 0`, `gramMinSingularEst R (invPowerStep R v) ≤ gramMinSingularEst R v`. -/
theorem gramMinSingularEst_invPowerStep_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℝ} (hR : IsUnit R) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    gramMinSingularEst R (invPowerStep R v) ≤ gramMinSingularEst R v := by
  set w := invPowerStep R v; set u := R.toEuclideanLin w
  have hw : w ≠ 0 := invPowerStep_ne_zero hR hv
  have hGw : Rᵀ.toEuclideanLin u = v := by
    simpa only [u, toEuclideanLin_mul_apply] using gram_mul_invPowerStep hR v
  have hu : u ≠ 0 := fun hu0 ↦ hv (by simpa [hu0] using hGw.symm)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw; have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hcs₁ : ‖u‖ * ‖u‖ ≤ ‖v‖ * ‖w‖ := by
    calc ‖u‖ * ‖u‖ = ‖u‖ ^ 2 := (sq ‖u‖).symm
      _ = ⟪(Rᵀ * R).toEuclideanLin w, w⟫_ℝ := (inner_transpose_mul_self_eq_norm_sq R w).symm
      _ = ⟪v, w⟫_ℝ := by rw [gram_mul_invPowerStep hR v]
      _ ≤ ‖v‖ * ‖w‖ := real_inner_le_norm v w
  have hcs₂ : ‖v‖ * ‖v‖ ≤ ‖R.toEuclideanLin v‖ * ‖u‖ := by
    calc ‖v‖ * ‖v‖ = ⟪v, v⟫_ℝ := by rw [real_inner_self_eq_norm_sq, sq]
      _ = ⟪Rᵀ.toEuclideanLin u, v⟫_ℝ := by rw [hGw]
      _ = ⟪u, R.toEuclideanLin v⟫_ℝ := by
          rw [toEuclideanLin_transpose_eq_adjoint R, LinearMap.adjoint_inner_left]
      _ ≤ ‖u‖ * ‖R.toEuclideanLin v‖ := real_inner_le_norm u (R.toEuclideanLin v)
      _ = ‖R.toEuclideanLin v‖ * ‖u‖ := mul_comm _ _
  rw [gramMinSingularEst_eq_div_norm R hw, gramMinSingularEst_eq_div_norm R hv]
  exact ((div_le_div_iff₀ hw_pos hu_pos).mpr hcs₁).trans ((div_le_div_iff₀ hu_pos hv_pos).mpr hcs₂)

/-- Every inverse-power iterate `invPowerIter R k v₀` remains nonzero when `IsUnit R` and
`v₀ ≠ 0`. -/
theorem invPowerIter_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Matrix ι ι ℝ}
    (hR : IsUnit R) {v₀ : EuclideanSpace ℝ ι} (hv₀ : v₀ ≠ 0) : ∀ k : ℕ, invPowerIter R k v₀ ≠ 0
  | 0 => hv₀
  | k + 1 => invPowerIter_succ R k v₀ ▸ invPowerStep_ne_zero hR (invPowerIter_ne_zero hR hv₀ k)
/-- **Antitonicity of inverse-power singular-value estimates** for `IsUnit R` and `v₀ ≠ 0`. -/
theorem antitone_gramMinSingularEst_invPowerIter {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℝ} (hR : IsUnit R) {v₀ : EuclideanSpace ℝ ι} (hv₀ : v₀ ≠ 0) :
    Antitone (fun k ↦ gramMinSingularEst R (invPowerIter R k v₀)) :=
  antitone_nat_of_succ_le fun k ↦ invPowerIter_succ R k v₀ ▸
    gramMinSingularEst_invPowerStep_le hR (invPowerIter_ne_zero hR hv₀ k)
/-- **Soundness of inverse-power upper bounds at every iterate** for `IsUnit R` and `v₀ ≠ 0`. -/
theorem minSingularValue_le_gramMinSingularEst_invPowerIter {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℝ} (hR : IsUnit R) {v₀ : EuclideanSpace ℝ ι} (hv₀ : v₀ ≠ 0) (k : ℕ) :
    R.minSingularValue ≤ gramMinSingularEst R (invPowerIter R k v₀) :=
  minSingularValue_le_gramMinSingularEst R (invPowerIter_ne_zero hR hv₀ k)
end InversePowerEstimator

section RunningLipschitzEstimator
variable {n : Type*} [Fintype n]

/-- Secant increment ratio `‖Δf‖ / ‖Δx‖` on `EuclideanSpace ℝ n`. -/
noncomputable def secantLipschitzRatio (Δf Δx : EuclideanSpace ℝ n) : ℝ := ‖Δf‖ / ‖Δx‖
/-- Definitional formula for `Papers.arxiv_2505_08587.secantLipschitzRatio`. -/
theorem secantLipschitzRatio_def (Δf Δx : EuclideanSpace ℝ n) :
    secantLipschitzRatio Δf Δx = ‖Δf‖ / ‖Δx‖ := rfl
/-- `secantLipschitzRatio Δf Δx` is unconditionally nonnegative. -/
theorem secantLipschitzRatio_nonneg (Δf Δx : EuclideanSpace ℝ n) :
    0 ≤ secantLipschitzRatio Δf Δx := div_nonneg (norm_nonneg _) (norm_nonneg _)
@[simp, grind =] theorem secantLipschitzRatio_zero_left (Δx : EuclideanSpace ℝ n) :
    secantLipschitzRatio (0 : EuclideanSpace ℝ n) Δx = 0 := by simp [secantLipschitzRatio_def]
@[simp, grind =] theorem secantLipschitzRatio_zero_right (Δf : EuclideanSpace ℝ n) :
    secantLipschitzRatio Δf (0 : EuclideanSpace ℝ n) = 0 := by simp [secantLipschitzRatio_def]
/-- Single update `max L_prev (‖Δf‖ / ‖Δx‖)` of the running Lipschitz constant estimator. -/
noncomputable def runningLipschitzStep (L_prev : ℝ) (Δf Δx : EuclideanSpace ℝ n) : ℝ :=
  max L_prev (secantLipschitzRatio Δf Δx)
/-- Definitional formula for `Papers.arxiv_2505_08587.runningLipschitzStep`. -/
theorem runningLipschitzStep_def (L_prev : ℝ) (Δf Δx : EuclideanSpace ℝ n) :
    runningLipschitzStep L_prev Δf Δx = max L_prev (secantLipschitzRatio Δf Δx) := rfl
/-- Running secant Lipschitz sequence `L_0 = L₀`, `L_{k+1} = max(L_k, ‖Δf k‖ / ‖Δx k‖)`. -/
noncomputable def runningLipschitzSeq (L₀ : ℝ) (Δf Δx : ℕ → EuclideanSpace ℝ n) : ℕ → ℝ
  | 0 => L₀
  | k + 1 => runningLipschitzStep (runningLipschitzSeq L₀ Δf Δx k) (Δf k) (Δx k)
@[simp, grind =] theorem runningLipschitzSeq_zero (L₀ : ℝ) (Δf Δx : ℕ → EuclideanSpace ℝ n) :
    runningLipschitzSeq L₀ Δf Δx 0 = L₀ := rfl
@[simp, grind =] theorem runningLipschitzSeq_succ (L₀ : ℝ) (Δf Δx : ℕ → EuclideanSpace ℝ n)
    (k : ℕ) : runningLipschitzSeq L₀ Δf Δx (k + 1) =
      runningLipschitzStep (runningLipschitzSeq L₀ Δf Δx k) (Δf k) (Δx k) := rfl
/-- `runningLipschitzSeq L₀ Δf Δx` is monotone nondecreasing in `k : ℕ`. -/
theorem monotone_runningLipschitzSeq (L₀ : ℝ) (Δf Δx : ℕ → EuclideanSpace ℝ n) :
    Monotone (runningLipschitzSeq L₀ Δf Δx) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [runningLipschitzSeq_succ, runningLipschitzStep_def]; exact le_max_left _ _
/-- When `0 ≤ L₀`, every term `runningLipschitzSeq L₀ Δf Δx k` is nonnegative. -/
theorem runningLipschitzSeq_nonneg {L₀ : ℝ} (hL₀ : 0 ≤ L₀)
    (Δf Δx : ℕ → EuclideanSpace ℝ n) (k : ℕ) : 0 ≤ runningLipschitzSeq L₀ Δf Δx k :=
  hL₀.trans (monotone_runningLipschitzSeq L₀ Δf Δx (Nat.zero_le k))
/-- Every prior secant ratio `secantLipschitzRatio (Δf j) (Δx j)` (`j < k`) is bounded above by
`runningLipschitzSeq L₀ Δf Δx k`. -/
theorem secantLipschitzRatio_le_runningLipschitzSeq (L₀ : ℝ) (Δf Δx : ℕ → EuclideanSpace ℝ n)
    {j k : ℕ} (hj : j < k) :
    secantLipschitzRatio (Δf j) (Δx j) ≤ runningLipschitzSeq L₀ Δf Δx k :=
  (le_max_right _ _).trans (monotone_runningLipschitzSeq L₀ Δf Δx (Nat.succ_le_of_lt hj))
/-- For `j < k` with `Δx j = 0 → Δf j = 0`, `‖Δf j‖ ≤ runningLipschitzSeq L₀ Δf Δx k * ‖Δx j‖`. -/
theorem norm_le_runningLipschitzSeq_mul (L₀ : ℝ) {Δf Δx : ℕ → EuclideanSpace ℝ n} {j k : ℕ}
    (hj : j < k) (hzero : Δx j = 0 → Δf j = 0) :
    ‖Δf j‖ ≤ runningLipschitzSeq L₀ Δf Δx k * ‖Δx j‖ := by
  by_cases hΔx : Δx j = 0 <;> [rw [hzero hΔx, hΔx, norm_zero, mul_zero]; skip]
  exact (div_le_iff₀ (norm_pos_iff.mpr hΔx)).mp
    (secantLipschitzRatio_le_runningLipschitzSeq L₀ Δf Δx hj)
/-- **Observed secant Lipschitz bound:** for any operator `T` and paired iterates `x_next, x_curr`,
every prior step `j < k` satisfies
`‖T (x_next j) - T (x_curr j)‖ ≤ runningLipschitzSeq L₀ Δf Δx k * ‖x_next j - x_curr j‖`. -/
theorem norm_apply_sub_le_runningLipschitzSeq_mul (L₀ : ℝ)
    (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (x_next x_curr : ℕ → EuclideanSpace ℝ n)
    {j k : ℕ} (hj : j < k) :
    ‖T (x_next j) - T (x_curr j)‖ ≤
      runningLipschitzSeq L₀ (fun i ↦ T (x_next i) - T (x_curr i))
        (fun i ↦ x_next i - x_curr i) k * ‖x_next j - x_curr j‖ :=
  norm_le_runningLipschitzSeq_mul (Δf := fun i ↦ T (x_next i) - T (x_curr i))
    (Δx := fun i ↦ x_next i - x_curr i) L₀ hj fun h0 ↦ by rw [sub_eq_zero.mp h0, sub_self]
/-- **Upper bound by the true Lipschitz constant:** if `0 ≤ L`, `L₀ ≤ L`, and `T` is `L`-Lipschitz,
then `runningLipschitzSeq L₀ Δf Δx k ≤ L` for all `k : ℕ`. -/
theorem runningLipschitzSeq_le_of_lipschitz {L₀ L : ℝ} (hL0 : 0 ≤ L) (hL₀ : L₀ ≤ L)
    {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n} (hL : ∀ x₁ x₂, ‖T x₁ - T x₂‖ ≤ L * ‖x₁ - x₂‖)
    (x_next x_curr : ℕ → EuclideanSpace ℝ n) :
    ∀ k : ℕ, runningLipschitzSeq L₀ (fun j ↦ T (x_next j) - T (x_curr j))
      (fun j ↦ x_next j - x_curr j) k ≤ L
  | 0 => hL₀
  | k + 1 => by
    rw [runningLipschitzSeq_succ, runningLipschitzStep_def]
    refine max_le (runningLipschitzSeq_le_of_lipschitz hL0 hL₀ hL x_next x_curr k) ?_
    by_cases hΔx : x_next k - x_curr k = 0 <;> [simpa [hΔx] using hL0; skip]
    rw [secantLipschitzRatio_def, div_le_iff₀ (norm_pos_iff.mpr hΔx)]
    exact hL (x_next k) (x_curr k)
end RunningLipschitzEstimator

/-! ### 3. RMS Vector Norm, Dimension-Scaled Thresholds, Weight Sequences & Step Selection -/

section RmsNormAndScaling
variable {n ι : Type*} [Fintype n]

/-- Root-mean-square (`RMS`) norm `‖v‖ / √(Fintype.card n)` on `EuclideanSpace ℝ n`. -/
noncomputable def rmsNorm (v : EuclideanSpace ℝ n) : ℝ := ‖v‖ / Real.sqrt (Fintype.card n)
/-- Definitional formula for `Papers.arxiv_2505_08587.rmsNorm`. -/
theorem rmsNorm_def (v : EuclideanSpace ℝ n) :
    rmsNorm v = ‖v‖ / Real.sqrt (Fintype.card n) := rfl
/-- `rmsNorm v` is unconditionally nonnegative. -/
theorem rmsNorm_nonneg (v : EuclideanSpace ℝ n) : 0 ≤ rmsNorm v :=
  div_nonneg (norm_nonneg v) (Real.sqrt_nonneg _)
@[simp, grind =] theorem rmsNorm_zero : rmsNorm (0 : EuclideanSpace ℝ n) = 0 := by
  simp [rmsNorm_def]
/-- On a nonempty index type `n`, `rmsNorm v = 0` if and only if `v = 0`. -/
theorem rmsNorm_eq_zero_iff [Nonempty n] {v : EuclideanSpace ℝ n} : rmsNorm v = 0 ↔ v = 0 := by
  have hs : Real.sqrt (Fintype.card n) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [rmsNorm_def, div_eq_zero_iff, or_iff_left hs, norm_eq_zero]
/-- **Mean-square coordinate formula:** on nonempty `n`,
`rmsNorm v ^ 2 = (∑ i : n, ‖v i‖ ^ 2) / Fintype.card n`. -/
theorem rmsNorm_sq [Nonempty n] (v : EuclideanSpace ℝ n) :
    rmsNorm v ^ 2 = (∑ i : n, ‖v i‖ ^ 2) / Fintype.card n := by
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  rw [eq_div_iff hcard.ne', rmsNorm_def, div_pow, Real.sq_sqrt hcard.le,
    div_mul_cancel₀ _ hcard.ne', EuclideanSpace.norm_sq_eq]
/-- Recovery of the Euclidean norm from `rmsNorm`: `‖v‖ = √(Fintype.card n) * rmsNorm v`. -/
theorem norm_eq_sqrt_card_mul_rmsNorm (v : EuclideanSpace ℝ n) :
    ‖v‖ = Real.sqrt (Fintype.card n) * rmsNorm v := by
  rcases isEmpty_or_nonempty n with _ | _
  · have hv : v = 0 := Subsingleton.elim v 0; subst hv; simp
  · rw [rmsNorm_def,
      mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos))]
/-- **Scale invariance of `epsilonRHS` under `rmsNorm`** on a nonempty index type `n`. -/
theorem rmsNorm_div_rmsNorm_eq_epsilonRHS [DecidableEq n] [Nonempty n] (P : Matrix n n ℝ)
    (f : EuclideanSpace ℝ n) :
    rmsNorm (residualPerturbationVec P f) / rmsNorm f = epsilonRHS P f := by
  rw [rmsNorm_def, rmsNorm_def, epsilonRHS_def,
    div_div_div_cancel_right₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos))]

/-- Dimension-scaled single-column left-hand sketching threshold
`(N : ℝ) * η_j * σ / (L * ‖f‖ * ‖Δx_j‖) - 1`. -/
noncomputable def scaledColEpsilonLHS (N : ℕ) (η_j σ L : ℝ)
    (f Δx_j : EuclideanSpace ℝ n) : ℝ := (N : ℝ) * η_j * σ / (L * ‖f‖ * ‖Δx_j‖) - 1
/-- Definitional formula for `Papers.arxiv_2505_08587.scaledColEpsilonLHS`. -/
theorem scaledColEpsilonLHS_def (N : ℕ) (η_j σ L : ℝ) (f Δx_j : EuclideanSpace ℝ n) :
    scaledColEpsilonLHS N η_j σ L f Δx_j = (N : ℝ) * η_j * σ / (L * ‖f‖ * ‖Δx_j‖) - 1 := rfl
/-- `scaledColEpsilonLHS N η_j` equals `colEpsilonLHS` with rescaled weight `(N : ℝ) * η_j`. -/
theorem scaledColEpsilonLHS_eq_colEpsilonLHS_mul (N : ℕ) (η_j σ L : ℝ)
    (f Δx_j : EuclideanSpace ℝ n) :
    scaledColEpsilonLHS N η_j σ L f Δx_j = colEpsilonLHS ((N : ℝ) * η_j) σ L f Δx_j := rfl
@[simp, grind =] theorem scaledColEpsilonLHS_one (η_j σ L : ℝ) (f Δx_j : EuclideanSpace ℝ n) :
    scaledColEpsilonLHS 1 η_j σ L f Δx_j = colEpsilonLHS η_j σ L f Δx_j := by
  simp [scaledColEpsilonLHS_def, colEpsilonLHS_def]
/-- **Exact `RMS` derivation of the dimension factor `N = Fintype.card n`** on nonempty `n`:
`scaledColEpsilonLHS (Fintype.card n) η_j σ L f Δx_j` equals the `rmsNorm` threshold. -/
theorem scaledColEpsilonLHS_card_eq_rms [Nonempty n] (η_j σ L : ℝ)
    (f Δx_j : EuclideanSpace ℝ n) :
    scaledColEpsilonLHS (Fintype.card n) η_j σ L f Δx_j =
      η_j * σ / (L * rmsNorm f * rmsNorm Δx_j) - 1 := by
  set s := Real.sqrt (Fintype.card n)
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hs : s ≠ 0 := Real.sqrt_ne_zero'.mpr hcard
  rw [scaledColEpsilonLHS_def, (Real.mul_self_sqrt hcard.le).symm,
    norm_eq_sqrt_card_mul_rmsNorm f, norm_eq_sqrt_card_mul_rmsNorm Δx_j]
  have hnum : s * s * η_j * σ = (s * s) * (η_j * σ) := by ring
  have hden : L * (s * rmsNorm f) * (s * rmsNorm Δx_j) =
      (s * s) * (L * rmsNorm f * rmsNorm Δx_j) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hs hs)]

/-- Window-minimum dimension-scaled left-hand sketching threshold across `ι`. -/
noncomputable def scaledWindowEpsilonLHS [Fintype ι] [Nonempty ι] (N : ℕ) (η : ι → ℝ) (σ L : ℝ)
    (f : EuclideanSpace ℝ n) (Δx : ι → EuclideanSpace ℝ n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ scaledColEpsilonLHS N (η j) σ L f (Δx j)
/-- Definitional formula for `Papers.arxiv_2505_08587.scaledWindowEpsilonLHS`. -/
theorem scaledWindowEpsilonLHS_def [Fintype ι] [Nonempty ι] (N : ℕ) (η : ι → ℝ) (σ L : ℝ)
    (f : EuclideanSpace ℝ n) (Δx : ι → EuclideanSpace ℝ n) :
    scaledWindowEpsilonLHS N η σ L f Δx =
      Finset.univ.inf' Finset.univ_nonempty fun j ↦ scaledColEpsilonLHS N (η j) σ L f (Δx j) := rfl
/-- `scaledWindowEpsilonLHS N η` coincides with `windowEpsilonLHS` for `fun j ↦ (N : ℝ) * η j`. -/
theorem scaledWindowEpsilonLHS_eq_windowEpsilonLHS_mul [Fintype ι] [Nonempty ι] (N : ℕ)
    (η : ι → ℝ) (σ L : ℝ) (f : EuclideanSpace ℝ n) (Δx : ι → EuclideanSpace ℝ n) :
    scaledWindowEpsilonLHS N η σ L f Δx =
      windowEpsilonLHS (fun j ↦ (N : ℝ) * η j) σ L f Δx := rfl
/-- `scaledWindowEpsilonLHS` bounds below every column's `scaledColEpsilonLHS`. -/
theorem scaledWindowEpsilonLHS_le_scaledColEpsilonLHS [Fintype ι] [Nonempty ι] (N : ℕ)
    (η : ι → ℝ) (σ L : ℝ) (f : EuclideanSpace ℝ n) (Δx : ι → EuclideanSpace ℝ n) (j : ι) :
    scaledWindowEpsilonLHS N η σ L f Δx ≤ scaledColEpsilonLHS N (η j) σ L f (Δx j) :=
  Finset.inf'_le _ (Finset.mem_univ j)
end RmsNormAndScaling

section AdaptivityWeightsAndStrategies
/-- Shifted inverse-power adaptivity weight sequence `j ↦ (j + 1)^{-q}` (`0`-indexed). -/
noncomputable def invPowerAdaptWeight (q : ℝ) (j : ℕ) : ℝ := (j + 1 : ℝ) ^ (-q)
/-- Definitional formula for `Papers.arxiv_2505_08587.invPowerAdaptWeight`. -/
theorem invPowerAdaptWeight_def (q : ℝ) (j : ℕ) :
    invPowerAdaptWeight q j = (j + 1 : ℝ) ^ (-q) := rfl
/-- Every term `invPowerAdaptWeight q j` is strictly positive. -/
theorem invPowerAdaptWeight_pos (q : ℝ) (j : ℕ) : 0 < invPowerAdaptWeight q j :=
  Real.rpow_pos_of_pos (by positivity) (-q)
/-- Every term `invPowerAdaptWeight q j` is nonnegative. -/
theorem invPowerAdaptWeight_nonneg (q : ℝ) (j : ℕ) : 0 ≤ invPowerAdaptWeight q j :=
  (invPowerAdaptWeight_pos q j).le
/-- **Exact `p`-series summability criterion:** `Summable (invPowerAdaptWeight q) ↔ 1 < q`. -/
theorem summable_invPowerAdaptWeight_iff {q : ℝ} :
    Summable (invPowerAdaptWeight q) ↔ 1 < q := by
  let g : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-q)
  have heq : invPowerAdaptWeight q = fun j ↦ g (j + 1) := by ext; simp [g, invPowerAdaptWeight_def]
  rw [heq, summable_nat_add_iff 1]; dsimp only [g]; rw [Real.summable_nat_rpow, neg_lt_neg_iff]
/-- At exponent `q = 11 / 10 = 1.1`, `invPowerAdaptWeight (11 / 10)` is summable. -/
theorem summable_invPowerAdaptWeight_eleven_tenths : Summable (invPowerAdaptWeight (11 / 10)) :=
  summable_invPowerAdaptWeight_iff.mpr (by norm_num)

/-- Positive-exponent sequence `j ↦ (j + 1)^{11 / 10}`, contrasting with the convergent
power-adaptivity sequence `η_j = j^{-1.1}` (`(j + 1)^{-1.1}` in `0`-based indexing). -/
noncomputable def printedPowerAdaptWeight (j : ℕ) : ℝ := (j + 1 : ℝ) ^ (11 / 10 : ℝ)
/-- Definitional formula for `printedPowerAdaptWeight`. -/
theorem printedPowerAdaptWeight_def (j : ℕ) :
    printedPowerAdaptWeight j = (j + 1 : ℝ) ^ (11 / 10 : ℝ) := rfl
/-- The positive-exponent sequence `printedPowerAdaptWeight` (`(j + 1)^{1.1}`) is not summable
over `ℕ`. -/
theorem not_summable_printedPowerAdaptWeight : ¬ Summable printedPowerAdaptWeight := by
  have heq : printedPowerAdaptWeight = invPowerAdaptWeight (-11 / 10) := by
    ext j; rw [printedPowerAdaptWeight_def, invPowerAdaptWeight_def]; norm_num
  rw [heq, summable_invPowerAdaptWeight_iff]; norm_num

/-- Constant adaptivity weight sequence `j ↦ 1`. -/
def constAdaptWeight : ℕ → ℝ := Function.const ℕ 1
/-- Definitional formula for `Papers.arxiv_2505_08587.constAdaptWeight`. -/
theorem constAdaptWeight_def : constAdaptWeight = Function.const ℕ 1 := rfl
@[simp, grind =] theorem constAdaptWeight_apply (j : ℕ) : constAdaptWeight j = 1 := rfl
/-- The constant adaptivity sequence `constAdaptWeight` (`η_j = 1`) is not summable over `ℕ`. -/
theorem not_summable_constAdaptWeight : ¬ Summable constAdaptWeight := by
  change ¬ Summable fun _ : ℕ ↦ (1 : ℝ); rw [summable_const_iff]; exact one_ne_zero

/-- Enumeration of the five second-level sketching adaptivity strategies: no second-level sketching,
deterministic residual subselection with power or constant weights, and randomized index selection
with power or constant weights. -/
inductive AdaptivityStrategy : Type
  | noAdaptivity | subselectPower | subselectConstant | randomizedPower | randomizedConstant
  deriving DecidableEq, Repr
/-- Explicit `Fintype` instance enumerating all five constructors of `AdaptivityStrategy`. -/
instance instFintypeAdaptivityStrategy : Fintype AdaptivityStrategy where
  elems := {.noAdaptivity, .subselectPower, .subselectConstant, .randomizedPower,
    .randomizedConstant}
  complete s := by cases s <;> simp
/-- `AdaptivityStrategy` has five constructors. -/
@[simp] theorem card_adaptivityStrategy : Fintype.card AdaptivityStrategy = 5 := rfl

namespace AdaptivityStrategy
/-- Adaptivity weight sequence `η : ℕ → ℝ`: `invPowerAdaptWeight (11 / 10)` for power strategies
and `constAdaptWeight` otherwise. -/
noncomputable def weightSeq : AdaptivityStrategy → ℕ → ℝ
  | .subselectPower | .randomizedPower => invPowerAdaptWeight (11 / 10)
  | .noAdaptivity | .subselectConstant | .randomizedConstant => constAdaptWeight
/-- Definitional formula for `Papers.arxiv_2505_08587.AdaptivityStrategy.weightSeq`. -/
theorem weightSeq_def (s : AdaptivityStrategy) : s.weightSeq = match s with
    | .subselectPower | .randomizedPower => invPowerAdaptWeight (11 / 10)
    | .noAdaptivity | .subselectConstant | .randomizedConstant => constAdaptWeight := by
  cases s <;> rfl
@[simp, grind =] theorem weightSeq_noAdaptivity : noAdaptivity.weightSeq = constAdaptWeight := rfl
@[simp, grind =] theorem weightSeq_subselectPower :
    subselectPower.weightSeq = invPowerAdaptWeight (11 / 10) := rfl
@[simp, grind =] theorem weightSeq_subselectConstant :
    subselectConstant.weightSeq = constAdaptWeight := rfl
@[simp, grind =] theorem weightSeq_randomizedPower :
    randomizedPower.weightSeq = invPowerAdaptWeight (11 / 10) := rfl
@[simp, grind =] theorem weightSeq_randomizedConstant :
    randomizedConstant.weightSeq = constAdaptWeight := rfl
/-- Every term `s.weightSeq j` is strictly positive across all five `AdaptivityStrategy` choices. -/
theorem weightSeq_pos (s : AdaptivityStrategy) (j : ℕ) : 0 < s.weightSeq j := by
  cases s <;> simp [invPowerAdaptWeight_pos]
/-- Every term `s.weightSeq j` is nonnegative across all five `AdaptivityStrategy` choices. -/
theorem weightSeq_nonneg (s : AdaptivityStrategy) (j : ℕ) : 0 ≤ s.weightSeq j :=
  (s.weightSeq_pos j).le
/-- **Exact summability criterion:** `s.weightSeq` is summable iff `s` is `.subselectPower` or
`.randomizedPower`. -/
theorem summable_weightSeq_iff {s : AdaptivityStrategy} :
    Summable s.weightSeq ↔ s = .subselectPower ∨ s = .randomizedPower := by
  cases s <;> simp [not_summable_constAdaptWeight, summable_invPowerAdaptWeight_eleven_tenths]
end AdaptivityStrategy
end AdaptivityWeightsAndStrategies

section AdaptiveProjectorSelection
variable {n ℓ ι : Type*} [Fintype n] [DecidableEq n]

/-- Adaptive second-level ambient projector selection: accepts `P_cand` when `0 ≤ ε_LHS`,
`0 < epsilonRHS P_cand f`, and `epsilonRHS P_cand f ≤ ε_LHS`, and otherwise falls back to `1`. -/
noncomputable def adaptiveProjectorStep (ε_LHS : ℝ) (P_cand : Matrix n n ℝ)
    (f : EuclideanSpace ℝ n) : Matrix n n ℝ :=
  if 0 ≤ ε_LHS ∧ 0 < epsilonRHS P_cand f ∧ epsilonRHS P_cand f ≤ ε_LHS then P_cand else 1
/-- Definitional formula for `Papers.arxiv_2505_08587.adaptiveProjectorStep`. -/
theorem adaptiveProjectorStep_def (ε_LHS : ℝ) (P_cand : Matrix n n ℝ) (f : EuclideanSpace ℝ n) :
    adaptiveProjectorStep ε_LHS P_cand f =
      if 0 ≤ ε_LHS ∧ 0 < epsilonRHS P_cand f ∧ epsilonRHS P_cand f ≤ ε_LHS then P_cand else 1 := rfl
/-- `adaptiveProjectorStep` always returns either `P_cand` or `1`. -/
theorem adaptiveProjectorStep_eq_or_eq_one (ε_LHS : ℝ) (P_cand : Matrix n n ℝ)
    (f : EuclideanSpace ℝ n) :
    adaptiveProjectorStep ε_LHS P_cand f = P_cand ∨ adaptiveProjectorStep ε_LHS P_cand f = 1 := by
  rw [adaptiveProjectorStep_def]; split_ifs <;> simp
/-- When `ε_LHS < 0`, `adaptiveProjectorStep` aborts sketching and returns `1`. -/
theorem adaptiveProjectorStep_of_lt_zero {ε_LHS : ℝ} (hlt : ε_LHS < 0) (P_cand : Matrix n n ℝ)
    (f : EuclideanSpace ℝ n) : adaptiveProjectorStep ε_LHS P_cand f = 1 := by
  rw [adaptiveProjectorStep_def]; split_ifs with hacc <;> [linarith [hacc.1]; rfl]
/-- When `0 < epsilonRHS P_cand f` and `epsilonRHS P_cand f ≤ ε_LHS`, `adaptiveProjectorStep`
accepts `P_cand`. -/
theorem adaptiveProjectorStep_of_accept {ε_LHS : ℝ} {P_cand : Matrix n n ℝ}
    {f : EuclideanSpace ℝ n} (hpos : 0 < epsilonRHS P_cand f) (hle : epsilonRHS P_cand f ≤ ε_LHS) :
    adaptiveProjectorStep ε_LHS P_cand f = P_cand := by
  rw [adaptiveProjectorStep_def]
  split_ifs with hacc <;> [rfl; exact False.elim (hacc ⟨hpos.le.trans hle, hpos, hle⟩)]
/-- When `ε_LHS < epsilonRHS P_cand f`, `adaptiveProjectorStep` rejects `P_cand` and returns `1`. -/
theorem adaptiveProjectorStep_of_gt {ε_LHS : ℝ} {P_cand : Matrix n n ℝ} {f : EuclideanSpace ℝ n}
    (hgt : ε_LHS < epsilonRHS P_cand f) : adaptiveProjectorStep ε_LHS P_cand f = 1 := by
  rw [adaptiveProjectorStep_def]; split_ifs with hacc <;> [linarith [hacc.2.2]; rfl]
@[simp, grind =] theorem adaptiveProjectorStep_one (ε_LHS : ℝ) (f : EuclideanSpace ℝ n) :
    adaptiveProjectorStep ε_LHS (1 : Matrix n n ℝ) f = 1 := by
  rw [adaptiveProjectorStep_def]; split_ifs <;> rfl
@[simp, grind =] theorem adaptiveProjectorStep_zero_residual (ε_LHS : ℝ) (P_cand : Matrix n n ℝ) :
    adaptiveProjectorStep ε_LHS P_cand 0 = 1 := by simp [adaptiveProjectorStep_def]

/-- **Unconditional right-hand stability of `adaptiveProjectorStep`:** whenever `0 ≤ ε_LHS`,
`‖residualPerturbationVec (adaptiveProjectorStep ε_LHS P_cand f) f‖ ≤ ε_LHS * ‖f‖`. -/
theorem norm_residualPerturbationVec_adaptiveProjectorStep_le {ε_LHS : ℝ} (hε : 0 ≤ ε_LHS)
    (P_cand : Matrix n n ℝ) (f : EuclideanSpace ℝ n) :
    ‖residualPerturbationVec (adaptiveProjectorStep ε_LHS P_cand f) f‖ ≤ ε_LHS * ‖f‖ := by
  rw [adaptiveProjectorStep_def]; split_ifs with hacc
  · rw [norm_residualPerturbationVec_eq_epsilonRHS_mul]
    exact mul_le_mul_of_nonneg_right hacc.2.2 (norm_nonneg f)
  · rw [residualPerturbationVec_one, norm_zero]; exact mul_nonneg hε (norm_nonneg f)
/-- Under `Mᵀ.IsUnitaryCols`, the complement of `adaptiveProjectorStep ε_LHS (restrictionProj M) f`
has Euclidean operator norm at most `1`. -/
theorem norm_one_sub_adaptiveProjectorStep_le_one [Fintype ℓ] [DecidableEq ℓ] {M : Matrix ℓ n ℝ}
    (hM : Mᵀ.IsUnitaryCols) (ε_LHS : ℝ) (f : EuclideanSpace ℝ n) :
    ‖(1 - adaptiveProjectorStep ε_LHS (restrictionProj M) f).toEuclideanLin.toContinuousLinearMap‖ ≤
      1 := by
  rcases adaptiveProjectorStep_eq_or_eq_one ε_LHS (restrictionProj M) f with hP | hP
  · rw [hP, norm_one_sub_restrictionProj_toContinuousLinearMap hM]; split_ifs <;> norm_num
  · rw [hP, sub_self]; simp

/-- **End-to-end left-hand perturbation stability of `adaptiveProjectorStep`:** under `0 < L`,
`∑ j : ι, η j = C`, `L`-Lipschitz `T`, nonsingular thin QR `F_hat = Q_hat * R_hat`, `f ≠ 0`,
`∀ j, x_next j ≠ x_curr j`, `Mᵀ.IsUnitaryCols`, and `0 < windowEpsilonLHS ...`, selecting
`P_out := adaptiveProjectorStep ε_LHS (restrictionProj M) f` bounds `lhsPerturbationNorm` by `C`
across both acceptance and fallback branches. -/
theorem lhsPerturbationNorm_adaptiveProjectorStep_le [Fintype ℓ] [DecidableEq ℓ] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {L C : ℝ}
    {η : ι → ℝ} (hL_pos : 0 < L) (hC : ∑ j : ι, η j = C)
    (hL : ∀ x₁ x₂, ‖T x₁ - T x₂‖ ≤ L * ‖x₁ - x₂‖) {F_hat Q_hat : Matrix n ι ℝ}
    {R_hat : Matrix ι ι ℝ} (hF : F_hat = Q_hat * R_hat) (hQ : Q_hat.IsUnitaryCols)
    (hR : IsUnit R_hat) {f : EuclideanSpace ℝ n} (hf : f ≠ 0)
    (x_next x_curr : ι → EuclideanSpace ℝ n) (hΔx : ∀ j : ι, x_next j ≠ x_curr j)
    {M : Matrix ℓ n ℝ} (hM : Mᵀ.IsUnitaryCols)
    (hε_pos : 0 < windowEpsilonLHS η R_hat.minSingularValue L f (fun j ↦ x_next j - x_curr j)) :
    let ε_LHS := windowEpsilonLHS η R_hat.minSingularValue L f (fun j ↦ x_next j - x_curr j)
    let P_out := adaptiveProjectorStep ε_LHS (restrictionProj M) f
    lhsPerturbationNorm (fun _ ↦ P_out) (fun j ↦ T (x_next j) - T (x_curr j))
      (andersonWeights F_hat (projectedResidualVec P_out f)) ≤ C := by
  intro ε_LHS P_out; rw [← add_residualPerturbationVec P_out f]
  have h1_le : ∀ j : ι, 1 ≤
      η j * (R_hat.minSingularValue / (L * ‖f‖ * ‖x_next j - x_curr j‖ * (1 + ε_LHS))) :=
    (le_windowEpsilonLHS_iff hL_pos (by linarith : -1 < ε_LHS) hf
      fun j ↦ sub_ne_zero.mpr (hΔx j)).mp le_rfl
  exact lhsPerturbationNorm_le_of_qr_div hL_pos hε_pos hC hL hF hQ hR hf
    (norm_residualPerturbationVec_adaptiveProjectorStep_le hε_pos.le (restrictionProj M) f)
    (fun _ ↦ P_out) x_next x_curr hΔx fun j ↦
      (norm_one_sub_adaptiveProjectorStep_le_one hM ε_LHS f).trans (h1_le j)

/-- **Dimension-scaled left-hand perturbation stability of `adaptiveProjectorStep`:** when
`0 < scaledWindowEpsilonLHS (Fintype.card n) η R_hat.minSingularValue L f Δx`, selecting `P_out`
bounds `lhsPerturbationNorm` by `(Fintype.card n : ℝ) * C`. -/
theorem lhsPerturbationNorm_adaptiveProjectorStep_scaled_le [Fintype ℓ] [DecidableEq ℓ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {L C : ℝ} {η : ι → ℝ} (hL_pos : 0 < L) (hC : ∑ j : ι, η j = C)
    (hL : ∀ x₁ x₂, ‖T x₁ - T x₂‖ ≤ L * ‖x₁ - x₂‖) {F_hat Q_hat : Matrix n ι ℝ}
    {R_hat : Matrix ι ι ℝ} (hF : F_hat = Q_hat * R_hat) (hQ : Q_hat.IsUnitaryCols)
    (hR : IsUnit R_hat) {f : EuclideanSpace ℝ n} (hf : f ≠ 0)
    (x_next x_curr : ι → EuclideanSpace ℝ n) (hΔx : ∀ j : ι, x_next j ≠ x_curr j)
    {M : Matrix ℓ n ℝ} (hM : Mᵀ.IsUnitaryCols)
    (hε_pos : 0 < scaledWindowEpsilonLHS (Fintype.card n) η R_hat.minSingularValue L f
      (fun j ↦ x_next j - x_curr j)) :
    let ε_LHS := scaledWindowEpsilonLHS (Fintype.card n) η R_hat.minSingularValue L f
      (fun j ↦ x_next j - x_curr j)
    let P_out := adaptiveProjectorStep ε_LHS (restrictionProj M) f
    lhsPerturbationNorm (fun _ ↦ P_out) (fun j ↦ T (x_next j) - T (x_curr j))
      (andersonWeights F_hat (projectedResidualVec P_out f)) ≤ (Fintype.card n : ℝ) * C := by
  exact lhsPerturbationNorm_adaptiveProjectorStep_le hL_pos (by rw [← Finset.mul_sum, hC]) hL hF
    hQ hR hf x_next x_curr hΔx hM hε_pos

namespace AdaptivityStrategy
/-- Strategy-dispatched second-level projector selection: returns `1` for `.noAdaptivity` (`Π₂ = I`)
and `adaptiveProjectorStep ε_LHS P_cand f` for all four adaptive strategies. -/
noncomputable def selectProjector (s : AdaptivityStrategy) (ε_LHS : ℝ) (P_cand : Matrix n n ℝ)
    (f : EuclideanSpace ℝ n) : Matrix n n ℝ :=
  match s with
  | .noAdaptivity => 1
  | .subselectPower | .subselectConstant | .randomizedPower | .randomizedConstant =>
    adaptiveProjectorStep ε_LHS P_cand f
/-- Definitional formula for `Papers.arxiv_2505_08587.AdaptivityStrategy.selectProjector`. -/
theorem selectProjector_def (s : AdaptivityStrategy) (ε_LHS : ℝ) (P_cand : Matrix n n ℝ)
    (f : EuclideanSpace ℝ n) : s.selectProjector ε_LHS P_cand f = match s with
      | .noAdaptivity => 1
      | .subselectPower | .subselectConstant | .randomizedPower | .randomizedConstant =>
        adaptiveProjectorStep ε_LHS P_cand f := by cases s <;> rfl
section
variable (ε_LHS : ℝ) (P_cand : Matrix n n ℝ) (f : EuclideanSpace ℝ n)
@[simp, grind =] theorem selectProjector_noAdaptivity :
    noAdaptivity.selectProjector ε_LHS P_cand f = 1 := rfl
@[simp, grind =] theorem selectProjector_subselectPower :
    subselectPower.selectProjector ε_LHS P_cand f = adaptiveProjectorStep ε_LHS P_cand f := rfl
@[simp, grind =] theorem selectProjector_subselectConstant :
    subselectConstant.selectProjector ε_LHS P_cand f = adaptiveProjectorStep ε_LHS P_cand f := rfl
@[simp, grind =] theorem selectProjector_randomizedPower :
    randomizedPower.selectProjector ε_LHS P_cand f = adaptiveProjectorStep ε_LHS P_cand f := rfl
@[simp, grind =] theorem selectProjector_randomizedConstant :
    randomizedConstant.selectProjector ε_LHS P_cand f = adaptiveProjectorStep ε_LHS P_cand f := rfl
end
@[simp, grind =] theorem selectProjector_one (s : AdaptivityStrategy) (ε_LHS : ℝ)
    (f : EuclideanSpace ℝ n) : s.selectProjector ε_LHS 1 f = 1 := by cases s <;> simp
@[simp, grind =] theorem selectProjector_zero_residual (s : AdaptivityStrategy) (ε_LHS : ℝ)
    (P_cand : Matrix n n ℝ) : s.selectProjector ε_LHS P_cand 0 = 1 := by cases s <;> simp
/-- `AdaptivityStrategy.selectProjector` always returns either `P_cand` or `1`. -/
theorem selectProjector_eq_or_eq_one (s : AdaptivityStrategy) (ε_LHS : ℝ) (P_cand : Matrix n n ℝ)
    (f : EuclideanSpace ℝ n) :
    s.selectProjector ε_LHS P_cand f = P_cand ∨ s.selectProjector ε_LHS P_cand f = 1 := by
  cases s <;> first | exact Or.inr rfl | exact adaptiveProjectorStep_eq_or_eq_one ε_LHS P_cand f
/-- **Unconditional right-hand stability across all five `AdaptivityStrategy` choices:** whenever
`0 ≤ ε_LHS`, `‖residualPerturbationVec (s.selectProjector ε_LHS P_cand f) f‖ ≤ ε_LHS * ‖f‖`. -/
theorem norm_residualPerturbationVec_selectProjector_le (s : AdaptivityStrategy) {ε_LHS : ℝ}
    (hε : 0 ≤ ε_LHS) (P_cand : Matrix n n ℝ) (f : EuclideanSpace ℝ n) :
    ‖residualPerturbationVec (s.selectProjector ε_LHS P_cand f) f‖ ≤ ε_LHS * ‖f‖ := by
  cases s <;> first
    | simpa using mul_nonneg hε (norm_nonneg f)
    | exact norm_residualPerturbationVec_adaptiveProjectorStep_le hε P_cand f
/-- **End-to-end finite-window left-hand stability across all five strategies:** under the
hypotheses of `lhsPerturbationNorm_adaptiveProjectorStep_le`, `P_out := s.selectProjector ...`
satisfies `lhsPerturbationNorm ... ≤ C` for every `s : AdaptivityStrategy`. -/
theorem lhsPerturbationNorm_selectProjector_le [Fintype ℓ] [DecidableEq ℓ] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (s : AdaptivityStrategy)
    {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {L C : ℝ} {η : ι → ℝ} (hL_pos : 0 < L)
    (hC : ∑ j : ι, η j = C) (hL : ∀ x₁ x₂, ‖T x₁ - T x₂‖ ≤ L * ‖x₁ - x₂‖)
    {F_hat Q_hat : Matrix n ι ℝ} {R_hat : Matrix ι ι ℝ} (hF : F_hat = Q_hat * R_hat)
    (hQ : Q_hat.IsUnitaryCols) (hR : IsUnit R_hat) {f : EuclideanSpace ℝ n} (hf : f ≠ 0)
    (x_next x_curr : ι → EuclideanSpace ℝ n) (hΔx : ∀ j : ι, x_next j ≠ x_curr j)
    {M : Matrix ℓ n ℝ} (hM : Mᵀ.IsUnitaryCols)
    (hε_pos : 0 < windowEpsilonLHS η R_hat.minSingularValue L f (fun j ↦ x_next j - x_curr j)) :
    let ε_LHS := windowEpsilonLHS η R_hat.minSingularValue L f (fun j ↦ x_next j - x_curr j)
    let P_out := s.selectProjector ε_LHS (restrictionProj M) f
    lhsPerturbationNorm (fun _ ↦ P_out) (fun j ↦ T (x_next j) - T (x_curr j))
      (andersonWeights F_hat (projectedResidualVec P_out f)) ≤ C := by
  cases s
  · dsimp only; rw [selectProjector_noAdaptivity]
    change lhsPerturbationNorm (1 : ι → Matrix n n ℝ) _ _ ≤ C
    rw [lhsPerturbationNorm_one, ← hC]; refine Finset.sum_nonneg fun j _ ↦ ?_
    have hcol := hε_pos.trans_le (windowEpsilonLHS_le_colEpsilonLHS _ _ _ _ _ j)
    rw [colEpsilonLHS_def, sub_pos] at hcol
    have hD : 0 < L * ‖f‖ * ‖x_next j - x_curr j‖ := mul_pos
      (mul_pos hL_pos (norm_pos_iff.mpr hf)) (norm_pos_iff.mpr (sub_ne_zero.mpr (hΔx j)))
    exact ((mul_pos_iff_of_pos_right (minSingularValue_pos_of_isUnit hR)).mp
      ((div_pos_iff_of_pos_right hD).mp (zero_lt_one.trans hcol))).le
  all_goals
    exact lhsPerturbationNorm_adaptiveProjectorStep_le hL_pos hC hL hF hQ hR hf x_next x_curr
      hΔx hM hε_pos
/-- **Uniform infinite-horizon `tsum` left-hand stability for power strategies:** for
`s = .subselectPower ∨ s = .randomizedPower` and `idx : ι ↪ ℕ`, `lhsPerturbationNorm` with
`η := fun j ↦ s.weightSeq (idx j)` is bounded by `∑' k, s.weightSeq k`. -/
theorem lhsPerturbationNorm_selectProjector_le_tsum [Fintype ℓ] [DecidableEq ℓ] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {s : AdaptivityStrategy}
    (hs : s = .subselectPower ∨ s = .randomizedPower) (idx : ι ↪ ℕ)
    {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {L : ℝ} (hL_pos : 0 < L)
    (hL : ∀ x₁ x₂, ‖T x₁ - T x₂‖ ≤ L * ‖x₁ - x₂‖) {F_hat Q_hat : Matrix n ι ℝ}
    {R_hat : Matrix ι ι ℝ} (hF : F_hat = Q_hat * R_hat) (hQ : Q_hat.IsUnitaryCols)
    (hR : IsUnit R_hat) {f : EuclideanSpace ℝ n} (hf : f ≠ 0)
    (x_next x_curr : ι → EuclideanSpace ℝ n) (hΔx : ∀ j : ι, x_next j ≠ x_curr j)
    {M : Matrix ℓ n ℝ} (hM : Mᵀ.IsUnitaryCols)
    (hε_pos : 0 < windowEpsilonLHS (fun j ↦ s.weightSeq (idx j)) R_hat.minSingularValue L f
      (fun j ↦ x_next j - x_curr j)) :
    let ε_LHS := windowEpsilonLHS (fun j ↦ s.weightSeq (idx j)) R_hat.minSingularValue L f
      (fun j ↦ x_next j - x_curr j)
    let P_out := s.selectProjector ε_LHS (restrictionProj M) f
    lhsPerturbationNorm (fun _ ↦ P_out) (fun j ↦ T (x_next j) - T (x_curr j))
      (andersonWeights F_hat (projectedResidualVec P_out f)) ≤ ∑' k, s.weightSeq k := by
  refine (s.lhsPerturbationNorm_selectProjector_le hL_pos rfl hL hF hQ hR hf x_next x_curr hΔx hM
    hε_pos).trans (Finset.sum_map Finset.univ idx s.weightSeq ▸
      (summable_weightSeq_iff.mpr hs).sum_le_tsum _ fun k _ ↦ s.weightSeq_nonneg k)
end AdaptivityStrategy
end AdaptiveProjectorSelection

/-! ### 4. Window-Maximum Counterexample and Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section FinTwoWitnesses
private lemma norm_vec_fin_two_eq {a b c : ℝ} (hc : 0 ≤ c) (h : a ^ 2 + b ^ 2 = c ^ 2) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = c := by
  refine (sq_eq_sq₀ (norm_nonneg _) hc).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simpa [Real.norm_eq_abs, sq_abs] using h
private lemma opNorm_one_sub_rowBlockProj_singleton_fin_two (k : Fin 2) :
    ‖(1 - Matrix.rowBlockProj (Fin 2) {k}).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
  have heq : restrictionProj (coordRestriction (Fin 2) (Matrix.singleRowEmbed k)) =
      Matrix.rowBlockProj (Fin 2) {k} := by
    rw [restrictionProj_coordRestriction, Matrix.map_univ_singleRowEmbed]
  have hU := isUnitaryCols_coordRestriction_transpose (n := Fin 2) (Matrix.singleRowEmbed k)
  have hne : Matrix.rowBlockProj (Fin 2) {k} ≠ 1 := by
    fin_cases k <;> intro h
    · have h11 := congr_fun (congr_fun h 1) 1; simp [Matrix.rowBlockProj_apply] at h11
    · have h00 := congr_fun (congr_fun h 0) 0; simp [Matrix.rowBlockProj_apply] at h00
  rw [← heq]; exact norm_one_sub_restrictionProj_eq_one_of_ne_one hU (heq.symm ▸ hne)
open scoped Matrix.Norms.L2Operator in
private lemma minSingularValue_one_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).minSingularValue = 1 := by
  have hinv := Matrix.l2_opNorm_inv_eq_inv_singularValues_pred
    (isUnit_one : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ))
  rw [inv_one, norm_one] at hinv
  exact inv_eq_one.mp (by simpa [Matrix.minSingularValue_def] using hinv.symm)

/-- **Counterexample to replacing `windowEpsilonLHS` (`inf'`) by `sup'` (`\max_j`) on
`EuclideanSpace ℝ (Fin 2)` (`ι = Fin 2`):** there exist `T = id` (`L = 1`), `η > 0`, active
coordinate projectors `P` (`‖1 - P j‖ = 1`), thin QR `F_hat = Q_hat * R_hat` of
`projectedColMatrix P Δf`, `f ≠ 0`, `δf = residualPerturbationVec (P 1) f`, `x_next j ≠ x_curr j`,
and `0 < ε` satisfying `‖δf‖ ≤ ε * ‖f‖` and `ε ≤ sup'_j colEpsilonLHS`, yet violating columnwise
stability at `j = 1` with `∑ j, η j < lhsPerturbationNorm ...`. -/
theorem exists_sup_colEpsilonLHS_violates_stability_fin_two :
    ∃ (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (L ε : ℝ) (η : Fin 2 → ℝ)
      (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (x_next x_curr : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (F_hat Q_hat R_hat : Matrix (Fin 2) (Fin 2) ℝ) (f δf : EuclideanSpace ℝ (Fin 2)),
      T = id ∧ L = 1 ∧ 0 < ε ∧ (∀ j, 0 < η j) ∧
      (∀ j, ‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ = 1) ∧
      F_hat = projectedColMatrix P (fun j ↦ T (x_next j) - T (x_curr j)) ∧
      F_hat = Q_hat * R_hat ∧ Q_hat.IsUnitaryCols ∧ IsUnit R_hat ∧ f ≠ 0 ∧
      (∀ j, x_next j ≠ x_curr j) ∧ δf = residualPerturbationVec (P 1) f ∧ ‖δf‖ ≤ ε * ‖f‖ ∧
      ε ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ colEpsilonLHS (η j) R_hat.minSingularValue L f (x_next j - x_curr j)) ∧
      (∃ j : Fin 2, ¬ (‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ ≤
        η j * (R_hat.minSingularValue / (L * ‖f‖ * ‖x_next j - x_curr j‖ * (1 + ε))))) ∧
      ∑ j : Fin 2, η j < lhsPerturbationNorm P (fun j ↦ T (x_next j) - T (x_curr j))
        (andersonWeights F_hat (f + δf)) := by
  let η : Fin 2 → ℝ := ![9, 1]; let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun j ↦ Matrix.rowBlockProj (Fin 2) {j}
  let x_next : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![24 / 7, 1]]
  let x_curr : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 3]
  let δf : EuclideanSpace ℝ (Fin 2) := residualPerturbationVec (P 1) f
  have hf_norm : ‖f‖ = 5 := norm_vec_fin_two_eq (by norm_num) (by norm_num)
  have hf_ne : f ≠ 0 := norm_ne_zero_iff.mp (by rw [hf_norm]; norm_num)
  have hΔx0 : ‖x_next 0 - x_curr 0‖ = 1 := by
    simpa [x_next, x_curr] using norm_vec_fin_two_eq (a := 1) (b := 0) (by norm_num) (by norm_num)
  have hΔx1 : ‖x_next 1 - x_curr 1‖ = 25 / 7 := by
    simpa [x_next, x_curr] using
      norm_vec_fin_two_eq (a := 24 / 7) (b := 1) (by norm_num) (by norm_num)
  have hΔx_ne : ∀ j : Fin 2, x_next j ≠ x_curr j := by
    intro j h0; fin_cases j <;> have h := congrArg (fun v ↦ v 0) h0 <;> simp [x_next, x_curr] at h
  have hP1_f : (P 1).toEuclideanLin f = WithLp.toLp 2 ![0, 3] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [P, f, Matrix.rowBlockProj_def, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hδf_norm : ‖δf‖ = 4 := by
    have hδf_eq : δf = WithLp.toLp 2 ![-4, 0] := by
      rw [show δf = -(1 - P 1).toEuclideanLin f from residualPerturbationVec_def (P 1) f,
        map_sub, LinearMap.sub_apply, hP1_f]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [f, Matrix.toEuclideanLin]
    rw [hδf_eq]; exact norm_vec_fin_two_eq (by norm_num) (by norm_num)
  have hF : (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      projectedColMatrix P (fun j ↦ id (x_next j) - id (x_curr j)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [projectedColMatrix_apply, P, x_next, x_curr,
      Matrix.rowBlockProj_def, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hU1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsUnitaryCols := by rw [Matrix.isUnitaryCols_iff]; simp
  have hsup : (4 / 5 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin 2 ↦ colEpsilonLHS (η j) (1 : Matrix (Fin 2) (Fin 2) ℝ).minSingularValue
        1 f (x_next j - x_curr j)) := by
    refine le_trans ?_ (Finset.le_sup'
      (f := fun j : Fin 2 ↦ colEpsilonLHS (η j) (1 : Matrix (Fin 2) (Fin 2) ℝ).minSingularValue
        1 f (x_next j - x_curr j)) (Finset.mem_univ (0 : Fin 2)))
    rw [colEpsilonLHS_def, minSingularValue_one_fin_two, hf_norm, hΔx0]; norm_num [η]
  have hviol : ¬ (‖(1 - P 1).toEuclideanLin.toContinuousLinearMap‖ ≤
      η 1 * ((1 : Matrix (Fin 2) (Fin 2) ℝ).minSingularValue /
        (1 * ‖f‖ * ‖x_next 1 - x_curr 1‖ * (1 + 4 / 5)))) := by
    rw [opNorm_one_sub_rowBlockProj_singleton_fin_two 1, minSingularValue_one_fin_two, hf_norm,
      hΔx1]; norm_num [η]
  have hlhs : lhsPerturbationNorm P (fun j ↦ id (x_next j) - id (x_curr j))
      (andersonWeights (1 : Matrix (Fin 2) (Fin 2) ℝ) (f + δf)) = 72 / 7 := by
    have hw : andersonWeights (1 : Matrix (Fin 2) (Fin 2) ℝ) (f + δf) =
        WithLp.toLp 2 ![(0 : ℝ), 3] := by
      rw [add_residualPerturbationVec, projectedResidualVec_def, hP1_f, andersonWeights_def]
      simp [Matrix.toEuclideanLin]
    have hvec : (colMatrix fun j ↦ (1 - P j).toEuclideanLin
        (id (x_next j) - id (x_curr j))).toEuclideanLin (WithLp.toLp 2 ![(0 : ℝ), 3]) =
        WithLp.toLp 2 ![(72 / 7 : ℝ), 0] := by
      rw [colMatrix_toEuclideanLin_apply, Fin.sum_univ_two]; apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp [P, x_next, x_curr, Matrix.rowBlockProj_def, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal]; norm_num
    rw [hw, lhsPerturbationNorm_eq_norm_colMatrix, hvec]
    exact norm_vec_fin_two_eq (by norm_num) (by norm_num)
  refine ⟨id, 1, 4 / 5, η, P, x_next, x_curr, 1, 1, 1, f, δf, rfl, rfl, by norm_num,
    fun j ↦ by fin_cases j <;> norm_num [η], opNorm_one_sub_rowBlockProj_singleton_fin_two,
    hF, (Matrix.mul_one 1).symm, hU1, isUnit_one, hf_ne, hΔx_ne, rfl,
    by rw [hδf_norm, hf_norm]; norm_num, hsup, ⟨1, hviol⟩, ?_⟩
  rw [hlhs, Fin.sum_univ_two]; norm_num [η]

/-- **Active acceptance and fallback witness for `adaptiveProjectorStep` on
`EuclideanSpace ℝ (Fin 2)`:** for `P_cand = Matrix.rowBlockProj (Fin 2) {0} ≠ 1` and `f = (3, 4)`,
`adaptiveProjectorStep` accepts `P_cand` at `ε₁ = 1` and falls back to `1` at `ε₂ = 1 / 2`. -/
theorem exists_adaptiveProjectorStep_accept_and_reject_fin_two :
    ∃ (P_cand : Matrix (Fin 2) (Fin 2) ℝ) (f : EuclideanSpace ℝ (Fin 2)) (ε₁ ε₂ : ℝ),
      P_cand = Matrix.rowBlockProj (Fin 2) {0} ∧ P_cand ≠ 1 ∧ f ≠ 0 ∧
      0 < ε₂ ∧ ε₂ < epsilonRHS P_cand f ∧ epsilonRHS P_cand f ≤ ε₁ ∧
      adaptiveProjectorStep ε₁ P_cand f = P_cand ∧ adaptiveProjectorStep ε₂ P_cand f = 1 := by
  let P_cand : Matrix (Fin 2) (Fin 2) ℝ := Matrix.rowBlockProj (Fin 2) {0}
  let f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
  have hP_ne : P_cand ≠ 1 := fun h ↦ by
    have h11 := congr_fun (congr_fun h 1) 1; simp [P_cand, Matrix.rowBlockProj_apply] at h11
  have hf_norm : ‖f‖ = 5 := norm_vec_fin_two_eq (by norm_num) (by norm_num)
  have hf_ne : f ≠ 0 := norm_ne_zero_iff.mp (by rw [hf_norm]; norm_num)
  have hδf_eq : residualPerturbationVec P_cand f = WithLp.toLp 2 ![0, -4] := by
    rw [residualPerturbationVec_def]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [P_cand, f, Matrix.rowBlockProj_def, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have heps : epsilonRHS P_cand f = 4 / 5 := by
    rw [epsilonRHS_def, hδf_eq, hf_norm, norm_vec_fin_two_eq (a := 0) (b := -4) (c := 4)
      (by norm_num) (by norm_num)]
  exact ⟨P_cand, f, 1, 1 / 2, rfl, hP_ne, hf_ne, by norm_num, by rw [heps]; norm_num,
    by rw [heps]; norm_num, adaptiveProjectorStep_of_accept (by rw [heps]; norm_num)
      (by rw [heps]; norm_num), adaptiveProjectorStep_of_gt (by rw [heps]; norm_num)⟩

/-- **Strict inverse-power improvement witness on `EuclideanSpace ℝ (Fin 2)`:** on `R = diag(1, 2)`
and `v = (1, 1)`, one `invPowerStep` strictly reduces `gramMinSingularEst R` from `√(5 / 2)` to
`√(20 / 17)`. -/
theorem exists_gramMinSingularEst_invPowerStep_strict_lt_fin_two :
    ∃ (R : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      IsUnit R ∧ v ≠ 0 ∧ gramMinSingularEst R (invPowerStep R v) < gramMinSingularEst R v := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 2]]
  let Rinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1 / 2]]
  let Ginv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1 / 4]]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hmul : R * Rinv = 1 ∧ Rinv * R = 1 := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [R, Rinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hR : IsUnit R := ⟨⟨R, Rinv, hmul.1, hmul.2⟩, rfl⟩
  have hv_norm : ‖v‖ = Real.sqrt 2 :=
    norm_vec_fin_two_eq (Real.sqrt_nonneg 2) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; exact Real.sqrt_ne_zero'.mpr two_pos)
  have hGinv : (Rᵀ * R)⁻¹ = Ginv := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, Ginv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
  have hw_eq : invPowerStep R v = WithLp.toLp 2 ![1, 1 / 4] := by
    rw [invPowerStep_def, hGinv]; apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [Ginv, v, Matrix.toLpLin_apply]
  have hRv : R.toEuclideanLin v = WithLp.toLp 2 ![1, 2] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [R, v, Matrix.toLpLin_apply]
  have hRw : R.toEuclideanLin (WithLp.toLp 2 ![1, 1 / 4]) = WithLp.toLp 2 ![1, 1 / 2] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [R, Matrix.toLpLin_apply]; norm_num
  have hw : invPowerStep R v ≠ 0 := invPowerStep_ne_zero hR hv_ne
  have hest_v : gramMinSingularEst R v ^ 2 = 5 / 2 := by
    rw [gramMinSingularEst_eq_div_norm R hv_ne, hRv, hv_norm, div_pow,
      Real.sq_sqrt (Nat.ofNat_nonneg 2), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hest_w : gramMinSingularEst R (invPowerStep R v) ^ 2 = 20 / 17 := by
    rw [gramMinSingularEst_eq_div_norm R hw, hw_eq, hRw, div_pow, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  exact ⟨R, v, hR, hv_ne, lt_of_pow_lt_pow_left₀ 2 (gramMinSingularEst_nonneg R v)
    (by rw [hest_w, hest_v]; norm_num)⟩
end FinTwoWitnesses

end Papers.arxiv_2505_08587
