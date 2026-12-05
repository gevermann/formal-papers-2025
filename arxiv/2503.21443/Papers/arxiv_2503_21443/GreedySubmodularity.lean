module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Terhag, Philipp Knechtges, Achim
   Basermann, Anja Bach, Darius Gerlach, Jens Tank, Raúl Tempone, "Sparse Bayesian Learning for
   Label Efficiency in Cardiac Real-Time MRI", arXiv:2503.21443 (v1),
   https://arxiv.org/abs/2503.21443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21443.Model
public import PaperLib.Optimization.SubmodularityRatio.WeakSubmodularity
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Frame Selection, Spread Measures, and Weak Submodularity in SBL

Formalization of subset-projected Bayesian posteriors, predictive posterior spread measures,
combinatorial and greedy frame selection, Sherman–Morrison marginal-gain positivity, weak
submodularity, and the `(1 - exp (-1 / c_f))` greedy approximation guarantee from Section 2.3 and
Section 2.4 of Terhag, Knechtges, Basermann, Bach, Gerlach, Tank, and Tempone,
"Sparse Bayesian Learning for Label Efficiency in Cardiac Real-Time MRI" (`arXiv:2503.21443v1`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.21443».projMatrix`, `projMatrix_def`, `projMatrix_apply`, `projMatrix_empty`,
  `projMatrix_univ`, `projMatrix_transpose`, `projMatrix_mul_self`, `projMatrix_posSemidef`,
  `projMatrix_insert_eq`: diagonal frame-selection projection matrix `P_J` and rank-one insertion.
* `Papers.«arxiv-2503.21443».subsetPostPrecision`, `subsetPostCov`, `subsetPostMean`,
  `predPostMean`, `predPostCov`, `posDef_subsetPostPrecision`, `posDef_subsetPostCov`,
  `posDef_predPostCov`, `subsetPostCov_empty`, `predPostCov_empty`,
  `subsetPostMean_eq_woodbury`: subset-projected posterior and full predictive posterior.
* `Papers.«arxiv-2503.21443».traceSpread`, `detSpread`, `detSpread_eq_prod_eigenvalues`,
  `maxEigSpread`: trace, normalized determinant, and largest-eigenvalue covariance spread measures.
* `Papers.«arxiv-2503.21443».IsOptimalLabelSet`, `isOptimalLabelSet_iff`, `sblObjective`,
  `sblObjective_def`, `sblObjective_empty`, `marginalReturn_sblObjective_eq`,
  `isOptimalLabelSet_iff_max_sblObjective`: combinatorial `k`-frame selection and objective `f(J)`.
* `Papers.«arxiv-2503.21443».subsetPostPrecision_insert_eq`,
  `marginalReturn_sblObjective_eq_sm`, `marginalReturn_sblObjective_pos`,
  `marginalReturn_sblObjective_transferMatrix_pos`: Sherman–Morrison marginal gain formula and
  strict positivity of marginal gains.
* `Papers.«arxiv-2503.21443».sblObjective_monotone`, `sblObjective_transferMatrix_monotone`,
  `sblObjective_isWeaklySubmodular`, `sblObjective_transferMatrix_isWeaklySubmodular`,
  `weakSubmodularityConstant_sblObjective_le`,
  `weakSubmodularityConstant_sblObjective_transferMatrix_le`: monotonicity, weak submodularity,
  and explicit `1 ≤ c_f ≤ cmax / cmin` bound.
* `Papers.«arxiv-2503.21443».greedyLabelSet`, `greedyLabelSet_eq_greedyPoolSet`,
  `greedyLabelSet_approx`, `greedyLabelSet_transferMatrix_approx`,
  `greedyLabelSet_approx_of_isOptimalLabelSet`, `exists_nontrivial_sblObjective_witness`: greedy
  frame selection, `(1 - exp (-1 / c_f))` approximation guarantee, and `[Nontrivial]` witness.

## Source correspondence

* Section 2.3 (`\label{ssec:min_label}` of `arXiv:2503.21443v1`):
  - Subset projection `P_J` and subset posterior `(\mu_x^{(J)}, \Sigma_x^{(J)})`: `projMatrix`,
    `subsetPostPrecision`, `subsetPostCov`, `subsetPostMean`, `subsetPostMean_eq_woodbury`.
  - Predictive posterior `\eqref{eq:post_y_J}`: `predPostMean`, `predPostCov`.
  - Spread measures `\eqref{eq:spread_measure}`: `traceSpread`, `detSpread`,
    `detSpread_eq_prod_eigenvalues`, `maxEigSpread`.
  - Combinatorial & greedy selection `\eqref{eq:opt_problem}`, `\eqref{eq:greedy_optimum}`, and
    Algorithm `\label{alg:label_efficiency}`: `IsOptimalLabelSet`, `greedyLabelSet`.
* Section 2.4 (`\label{ssec:optimality_greedy}` of `arXiv:2503.21443v1`):
  - Objective function `\eqref{eq:obj_mono_nondec}`: `sblObjective`, `sblObjective_empty`,
    `marginalReturn_sblObjective_eq`.
  - Weak-submodularity constant `\label{defi:wsc}`: `Optimization.weakSubmodularityConstant`
    (from `PaperLib.Optimization.SubmodularityRatio.WeakSubmodularity`).
  - Lemma 5 (`\label{lem:proof}`) and Sherman–Morrison identity `\eqref{eq:lemma_proof}`:
    `subsetPostPrecision_insert_eq`, `marginalReturn_sblObjective_eq_sm`,
    `marginalReturn_sblObjective_pos`, `marginalReturn_sblObjective_transferMatrix_pos`.
  - Main Theorem (Section 2.4): `sblObjective_monotone`, `sblObjective_transferMatrix_monotone`,
    `sblObjective_isWeaklySubmodular`, `sblObjective_transferMatrix_isWeaklySubmodular`,
    `weakSubmodularityConstant_sblObjective_le`,
    `weakSubmodularityConstant_sblObjective_transferMatrix_le`.
  - `(1 - e^{-1/c_f})` greedy approximation guarantee: `greedyLabelSet_eq_greedyPoolSet`,
    `greedyLabelSet_approx`, `greedyLabelSet_transferMatrix_approx`,
    `greedyLabelSet_approx_of_isOptimalLabelSet`.

See `README.md#formalization-notes` for indexing and notation conventions in Sections 2.3–2.4.
-/

@[expose] public section

open scoped Matrix
open Real

namespace Papers.arxiv_2503_21443

section ProjectionMatrix

/-- Diagonal frame-selection projection matrix `P_J ∈ ℝ^{N × N}` with `1` on diagonal entries
`i ∈ J` and `0` elsewhere. -/
def projMatrix {N : ℕ} (J : Finset (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i ↦ if i ∈ J then 1 else 0)

/-- Defining formula for `projMatrix`. -/
theorem projMatrix_def {N : ℕ} (J : Finset (Fin N)) :
    projMatrix J = Matrix.diagonal (fun i ↦ if i ∈ J then 1 else 0) :=
  rfl

@[simp]
theorem projMatrix_apply {N : ℕ} (J : Finset (Fin N)) (i j : Fin N) :
    projMatrix J i j = if i = j then (if i ∈ J then 1 else 0) else 0 := by
  rw [projMatrix_def, Matrix.diagonal_apply]

@[simp]
theorem projMatrix_empty {N : ℕ} : projMatrix (∅ : Finset (Fin N)) = 0 := by
  ext i j
  simp

@[simp]
theorem projMatrix_univ {N : ℕ} : projMatrix (Finset.univ : Finset (Fin N)) = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- `projMatrix J` is symmetric. -/
theorem projMatrix_transpose {N : ℕ} (J : Finset (Fin N)) :
    (projMatrix J)ᵀ = projMatrix J := by
  rw [projMatrix_def, Matrix.diagonal_transpose]

/-- `projMatrix J` is idempotent (`P_J * P_J = P_J`). -/
theorem projMatrix_mul_self {N : ℕ} (J : Finset (Fin N)) :
    projMatrix J * projMatrix J = projMatrix J := by
  rw [projMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

/-- `projMatrix J` is positive semidefinite. -/
theorem projMatrix_posSemidef {N : ℕ} (J : Finset (Fin N)) :
    (projMatrix J).PosSemidef := by
  rw [projMatrix_def]
  exact Matrix.PosSemidef.diagonal fun i ↦ by split_ifs <;> norm_num

/-- Inserting an index `i ∉ J` adds the rank-one projector `e_i e_iᵀ` to `projMatrix J`. -/
theorem projMatrix_insert_eq {N : ℕ} {J : Finset (Fin N)} {i : Fin N} (hi : i ∉ J) :
    projMatrix (insert i J) =
      projMatrix J + Matrix.vecMulVec (Pi.single i 1) (Pi.single i 1) := by
  ext r c
  simp only [projMatrix_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.single_apply]
  by_cases hrc : r = c
  · subst hrc
    by_cases hri : r = i <;> simp [hi, hri]
  · by_cases hri : r = i
    · have hci : c ≠ i := fun h ↦ hrc (hri.trans h.symm)
      simp [hri, hci.symm, hci]
    · simp [hri]

end ProjectionMatrix

section SubsetAndPredictivePosterior

/-- Subset-projected posterior precision matrix `(1 / σ²) * Aᵀ * P_J * A + Γ⁻¹`. -/
noncomputable def subsetPostPrecision {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) (J : Finset (Fin N)) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ :=
  (1 / σ ^ 2) • (Aᵀ * projMatrix J * A) + (priorCov α)⁻¹

/-- Subset-projected posterior covariance matrix `Σ_x^{(J)} = ((1 / σ²) * Aᵀ * P_J * A + Γ⁻¹)⁻¹`. -/
noncomputable def subsetPostCov {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) (J : Finset (Fin N)) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ :=
  (subsetPostPrecision A σ α J)⁻¹

/-- Subset-projected posterior mean `μ_x^{(J)} = (1 / σ²) * Σ_x^{(J)} * Aᵀ * P_J * Y`. -/
noncomputable def subsetPostMean {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) (J : Finset (Fin N)) (Y : Matrix (Fin N) (Fin L) ℝ) :
    Matrix (Fin (2 * M + 1)) (Fin L) ℝ :=
  (1 / σ ^ 2) • (subsetPostCov A σ α J * Aᵀ * projMatrix J * Y)

/-- Predictive posterior mean `μ_{post_y}^{(J)} = A * μ_x^{(J)}` over all `N` frames. -/
noncomputable def predPostMean {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) (J : Finset (Fin N)) (Y : Matrix (Fin N) (Fin L) ℝ) :
    Matrix (Fin N) (Fin L) ℝ :=
  A * subsetPostMean A σ α J Y

/-- Predictive posterior covariance `Σ_{post_y}^{(J)} = σ² I_N + A * Σ_x^{(J)} * Aᵀ`. -/
noncomputable def predPostCov {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) (J : Finset (Fin N)) :
    Matrix (Fin N) (Fin N) ℝ :=
  (σ ^ 2) • 1 + A * subsetPostCov A σ α J * Aᵀ

/-- For `σ ≠ 0` and positive hyperparameters `α`, `subsetPostPrecision A σ α J` is positive
definite. -/
theorem posDef_subsetPostPrecision {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m)
    (J : Finset (Fin N)) :
    (subsetPostPrecision A σ α J).PosDef := by
  rw [subsetPostPrecision]
  have hprior : (priorCov α)⁻¹.PosDef := (posDef_priorCov hα).inv
  have hquad : ((1 / σ ^ 2) • (Aᵀ * projMatrix J * A)).PosSemidef := by
    have hconj : (Aᵀ * projMatrix J * A).PosSemidef := by
      simpa using (projMatrix_posSemidef J).conjTranspose_mul_mul_same A
    exact hconj.smul (one_div_pos.mpr (sq_pos_of_ne_zero hσ)).le
  exact Matrix.PosDef.posSemidef_add hquad hprior

/-- For `σ ≠ 0` and positive hyperparameters `α`, `subsetPostCov A σ α J` is positive
definite. -/
theorem posDef_subsetPostCov {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m)
    (J : Finset (Fin N)) :
    (subsetPostCov A σ α J).PosDef := by
  rw [subsetPostCov]
  exact (posDef_subsetPostPrecision A hσ hα J).inv

/-- For `σ ≠ 0` and positive hyperparameters `α`, `predPostCov A σ α J` is positive definite. -/
theorem posDef_predPostCov {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m)
    (J : Finset (Fin N)) :
    (predPostCov A σ α J).PosDef := by
  rw [predPostCov]
  have hnoise : ((σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)
  have hquad : (A * subsetPostCov A σ α J * Aᵀ).PosSemidef := by
    simpa using (posDef_subsetPostCov A hσ hα J).posSemidef.mul_mul_conjTranspose_same A
  exact hnoise.add_posSemidef hquad

/-- With no labeled frames (`J = ∅`) and positive hyperparameters `α`, `subsetPostCov` reduces
to the prior covariance `Γ`. -/
theorem subsetPostCov_empty {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m) :
    subsetPostCov A σ α ∅ = priorCov α := by
  rw [subsetPostCov, subsetPostPrecision, projMatrix_empty, Matrix.mul_zero,
    Matrix.zero_mul, smul_zero, zero_add]
  let _ := (posDef_priorCov hα).isUnit.invertible
  exact Matrix.inv_inv_of_invertible (priorCov α)

/-- With no labeled frames (`J = ∅`) and positive hyperparameters `α`, `predPostCov` reduces
to the marginal data covariance `σ² I_N + A * Γ * Aᵀ`. -/
theorem predPostCov_empty {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m) :
    predPostCov A σ α ∅ = (σ ^ 2) • 1 + A * priorCov α * Aᵀ := by
  rw [predPostCov, subsetPostCov_empty A σ hα]

/-- Woodbury push-through equivalence between `subsetPostMean` and the data-space projected
posterior mean `Γ * Aᵀ * P_Jᵀ * (σ² I_N + P_J * A * Γ * (P_J * A)ᵀ)⁻¹ * (P_J * Y)`. -/
theorem subsetPostMean_eq_woodbury {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m)
    (J : Finset (Fin N)) (Y : Matrix (Fin N) (Fin L) ℝ) :
    subsetPostMean A σ α J Y =
      priorCov α * Aᵀ * (projMatrix J)ᵀ *
        ((σ ^ 2) • 1 + projMatrix J * A * priorCov α * (projMatrix J * A)ᵀ)⁻¹ *
        (projMatrix J * Y) := by
  let P := projMatrix J
  let Γ := priorCov α
  let D := subsetPostPrecision A σ α J
  let dataCovJ := (σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) + P * A * Γ * (P * A)ᵀ
  have hΓ : Γ.PosDef := posDef_priorCov hα
  have hD : D.PosDef := posDef_subsetPostPrecision A hσ hα J
  have hdata : dataCovJ.PosDef :=
    (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)).add_posSemidef
      (by simpa using hΓ.posSemidef.mul_mul_conjTranspose_same (P * A))
  have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have hdata_det : IsUnit dataCovJ.det := (Matrix.isUnit_iff_isUnit_det dataCovJ).mp hdata.isUnit
  have hΓ_det : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ.isUnit
  have hP2 : P * P = P := projMatrix_mul_self J
  have hPA : (P * A)ᵀ = Aᵀ * P := by rw [Matrix.transpose_mul, projMatrix_transpose]
  have hcore : (1 / σ ^ 2) • (D⁻¹ * Aᵀ * P) = Γ * Aᵀ * P * dataCovJ⁻¹ := by
    have hL : (1 / σ ^ 2) • (Aᵀ * P * dataCovJ) =
        Aᵀ * P + (1 / σ ^ 2) • (Aᵀ * P * A * Γ * Aᵀ * P) := by
      dsimp [dataCovJ]
      rw [Matrix.mul_add, smul_add, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        one_div_mul_cancel (pow_ne_zero 2 hσ), one_smul, hPA]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P, hP2]
    have hR : D * (Γ * Aᵀ * P) = Aᵀ * P + (1 / σ ^ 2) • (Aᵀ * P * A * Γ * Aᵀ * P) := by
      dsimp [D, P, Γ]
      rw [subsetPostPrecision, Matrix.add_mul]
      have hinvG :
          (priorCov α)⁻¹ * (priorCov α * Aᵀ * projMatrix J) = Aᵀ * projMatrix J := by
        simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (priorCov α) hΓ_det,
          Matrix.one_mul]
      rw [hinvG, add_comm _ (Aᵀ * projMatrix J)]
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    calc
      (1 / σ ^ 2) • (D⁻¹ * Aᵀ * P)
          = (1 / σ ^ 2) • (D⁻¹ * Aᵀ * P) * (dataCovJ * dataCovJ⁻¹) := by
            rw [Matrix.mul_nonsing_inv dataCovJ hdata_det, Matrix.mul_one]
      _ = D⁻¹ * ((1 / σ ^ 2) • (Aᵀ * P * dataCovJ)) * dataCovJ⁻¹ := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = D⁻¹ * (D * (Γ * Aᵀ * P)) * dataCovJ⁻¹ := by rw [hL, hR]
      _ = Γ * Aᵀ * P * dataCovJ⁻¹ := by
            rw [← Matrix.mul_assoc D⁻¹ D, Matrix.nonsing_inv_mul D hD_det, Matrix.one_mul]
  have hPdata : P * dataCovJ = dataCovJ * P := by
    dsimp [dataCovJ]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hPA]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P, hP2]
  have hPdatainv : P * dataCovJ⁻¹ = dataCovJ⁻¹ * P := by
    calc
      P * dataCovJ⁻¹ = dataCovJ⁻¹ * (dataCovJ * P) * dataCovJ⁻¹ := by
        rw [← Matrix.mul_assoc dataCovJ⁻¹ dataCovJ, Matrix.nonsing_inv_mul dataCovJ hdata_det,
          Matrix.one_mul]
      _ = dataCovJ⁻¹ * P * (dataCovJ * dataCovJ⁻¹) := by
          rw [← hPdata]; simp only [Matrix.mul_assoc]
      _ = dataCovJ⁻¹ * P := by rw [Matrix.mul_nonsing_inv dataCovJ hdata_det, Matrix.mul_one]
  rw [subsetPostMean, subsetPostCov, projMatrix_transpose]
  change (1 / σ ^ 2) • (D⁻¹ * Aᵀ * P * Y) = Γ * Aᵀ * P * dataCovJ⁻¹ * (P * Y)
  calc
    (1 / σ ^ 2) • (D⁻¹ * Aᵀ * P * Y)
        = ((1 / σ ^ 2) • (D⁻¹ * Aᵀ * P)) * Y := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = Γ * Aᵀ * (P * P) * dataCovJ⁻¹ * Y := by rw [hcore, hP2]
    _ = Γ * Aᵀ * P * (P * dataCovJ⁻¹ * Y) := by simp only [Matrix.mul_assoc]
    _ = Γ * Aᵀ * P * (dataCovJ⁻¹ * P * Y) := by rw [hPdatainv]
    _ = Γ * Aᵀ * P * dataCovJ⁻¹ * (P * Y) := by simp only [Matrix.mul_assoc]

end SubsetAndPredictivePosterior

section SpreadMeasures

/-- Trace spread measure `S(M) = tr(M)` for an `N × N` covariance matrix. -/
def traceSpread {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  M.trace

/-- Normalized determinant spread measure `S(M) = det(M)^(1 / N)` for an `N × N` covariance
matrix. -/
noncomputable def detSpread {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (M.det) ^ ((1 : ℝ) / N)

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- For `0 < N` and any positive-definite real matrix `M`, `detSpread M` factors as the product of
the `N`-th roots `λ_i(M)^(1 / N)` of its eigenvalues. -/
theorem detSpread_eq_prod_eigenvalues {N : ℕ} (hN : 0 < N) {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.PosDef) :
    detSpread M = ∏ i : Fin N, (hM.isHermitian.eigenvalues i) ^ ((1 : ℝ) / N) := by
  have _ : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
  rw [detSpread, hM.isHermitian.det_eq_prod_eigenvalues]
  refine finset_prod_rpow Finset.univ hM.isHermitian.eigenvalues (fun i _ ↦ ?_) _
  have heig :
      hM.isHermitian.eigenvalues i =
        star ⇑(hM.isHermitian.eigenvectorBasis i) ⬝ᵥ
          (M *ᵥ ⇑(hM.isHermitian.eigenvectorBasis i)) := by
    simpa [RCLike.re_to_real] using hM.isHermitian.eigenvalues_eq i
  rw [heig]
  have hv : (⇑(hM.isHermitian.eigenvectorBasis i) : Fin N → ℝ) ≠ 0 := by
    simpa [WithLp.ofLp_eq_zero] using hM.isHermitian.eigenvectorBasis.orthonormal.ne_zero i
  exact (hM.dotProduct_mulVec_pos hv).le

/-- Largest-eigenvalue spread measure `S(M) = λ_1(M)` for a nonempty Hermitian `N × N` matrix. -/
noncomputable def maxEigSpread {N : ℕ} [NeZero N] (M : Matrix (Fin N) (Fin N) ℝ)
    (hM : M.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues

end SpreadMeasures

section CombinatorialAndObjective

/-- Combinatorial optimal `k`-frame selection predicate: `J_star` has cardinality `k` and
minimizes the predictive posterior trace spread `traceSpread (predPostCov A σ α J)` among all
`k`-element subsets `J`. -/
def IsOptimalLabelSet {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) (k : ℕ) (J_star : Finset (Fin N)) : Prop :=
  J_star.card = k ∧
    ∀ J : Finset (Fin N), J.card = k →
      traceSpread (predPostCov A σ α J_star) ≤ traceSpread (predPostCov A σ α J)

@[simp, grind =]
theorem isOptimalLabelSet_iff {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) (k : ℕ) (J_star : Finset (Fin N)) :
    IsOptimalLabelSet A σ α k J_star ↔
      J_star.card = k ∧
        ∀ J : Finset (Fin N), J.card = k →
          traceSpread (predPostCov A σ α J_star) ≤ traceSpread (predPostCov A σ α J) :=
  Iff.rfl

/-- Normalized trace-reduction set objective `f(J) = tr(Σ_{post_y}^{(∅)}) - tr(Σ_{post_y}^{(J)})`
for greedy label selection. -/
noncomputable def sblObjective {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) (J : Finset (Fin N)) : ℝ :=
  traceSpread (predPostCov A σ α ∅) - traceSpread (predPostCov A σ α J)

/-- Defining formula for `sblObjective`. -/
theorem sblObjective_def {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) (J : Finset (Fin N)) :
    sblObjective A σ α J =
      traceSpread (predPostCov A σ α ∅) - traceSpread (predPostCov A σ α J) :=
  rfl

@[simp]
theorem sblObjective_empty {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) :
    sblObjective A σ α ∅ = 0 := by
  simp [sblObjective_def]

/-- Marginal gain of adjoining frame `i` to `J` under `sblObjective`:
`f_i(J) = tr(Σ_{post_y}^{(J)}) - tr(Σ_{post_y}^{(J ∪ {i})})`. -/
theorem marginalReturn_sblObjective_eq {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) (i : Fin N) (J : Finset (Fin N)) :
    marginalReturn (sblObjective A σ α) i J =
      traceSpread (predPostCov A σ α J) - traceSpread (predPostCov A σ α (insert i J)) := by
  rw [marginalReturn_def, sblObjective_def, sblObjective_def]
  ring

/-- Minimizing predictive posterior trace spread over `k`-element subsets is equivalent to
maximizing `sblObjective`. -/
theorem isOptimalLabelSet_iff_max_sblObjective {N M : ℕ}
    (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ) (α : Fin (M + 1) → ℝ)
    (k : ℕ) (J_star : Finset (Fin N)) :
    IsOptimalLabelSet A σ α k J_star ↔
      J_star.card = k ∧
        ∀ J : Finset (Fin N), J.card = k →
          sblObjective A σ α J ≤ sblObjective A σ α J_star := by
  simp only [isOptimalLabelSet_iff, sblObjective_def]
  constructor <;> rintro ⟨hcard, hopt⟩ <;> refine ⟨hcard, fun J hJ ↦ ?_⟩ <;> linarith [hopt J hJ]

end CombinatorialAndObjective

section ShermanMorrisonAndWeakSubmodularity

/-- Rank-one update identity for `subsetPostPrecision` when inserting `i ∉ J`:
`subsetPostPrecision A σ α (insert i J) = D + ((1 / σ) • u) ⊗ ((1 / σ) • u)` where
`D = subsetPostPrecision A σ α J` and `u = Aᵀ *ᵥ Pi.single i 1`. -/
theorem subsetPostPrecision_insert_eq {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) {J : Finset (Fin N)} {i : Fin N} (hi : i ∉ J) :
    subsetPostPrecision A σ α (insert i J) =
      subsetPostPrecision A σ α J +
        Matrix.vecMulVec
          ((1 / σ) • (Aᵀ *ᵥ Pi.single i 1)) ((1 / σ) • (Aᵀ *ᵥ Pi.single i 1)) := by
  have hterm :
      Aᵀ * Matrix.vecMulVec (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) * A =
        Matrix.vecMulVec (Aᵀ *ᵥ Pi.single i 1) (Aᵀ *ᵥ Pi.single i 1) := by
    ext r c
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply]
  rw [subsetPostPrecision, subsetPostPrecision, projMatrix_insert_eq hi,
    Matrix.mul_add, Matrix.add_mul, hterm, smul_add, add_right_comm]
  congr 1
  ext r c
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Sherman–Morrison closed form for the marginal gain of `sblObjective`: for `σ ≠ 0`,
`∀ m, 0 < α m`, and `i ∉ J`, setting `D = subsetPostPrecision A σ α J` and
`u = Aᵀ *ᵥ Pi.single i 1`, `marginalReturn (sblObjective A σ α) i J` equals
`((1 / σ²) * ∑ r, (A *ᵥ (D⁻¹ *ᵥ u)) r ^ 2) / (1 + (1 / σ²) * (u ⬝ᵥ (D⁻¹ *ᵥ u)))`. -/
theorem marginalReturn_sblObjective_eq_sm {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m)
    {J : Finset (Fin N)} {i : Fin N} (hi : i ∉ J) :
    let D := subsetPostPrecision A σ α J
    let u := Aᵀ *ᵥ Pi.single i (1 : ℝ)
    marginalReturn (sblObjective A σ α) i J =
      ((1 / σ ^ 2) * ∑ r : Fin N, (A *ᵥ (D⁻¹ *ᵥ u)) r ^ 2) /
        (1 + (1 / σ ^ 2) * (u ⬝ᵥ (D⁻¹ *ᵥ u))) := by
  dsimp only
  set D := subsetPostPrecision A σ α J
  set u := Aᵀ *ᵥ Pi.single i (1 : ℝ)
  set w := (1 / σ) • u
  have hD : D.PosDef := posDef_subsetPostPrecision A hσ hα J
  have hDinv_symm : (D⁻¹)ᵀ = D⁻¹ := by simpa [Matrix.IsHermitian] using hD.inv.isHermitian
  have hw_star : star w = w := rfl
  have hsm :
      (subsetPostPrecision A σ α (insert i J))⁻¹ =
        D⁻¹ - (1 + w ⬝ᵥ (D⁻¹ *ᵥ w))⁻¹ • Matrix.vecMulVec (D⁻¹ *ᵥ w) (w ᵥ* D⁻¹) := by
    have hsm0 := hD.inv_add_vecMulVec_self_star w
    rw [hw_star] at hsm0
    rw [subsetPostPrecision_insert_eq A σ α hi]
    exact hsm0
  have hdiff :
      D⁻¹ - (subsetPostPrecision A σ α (insert i J))⁻¹ =
        ((1 + (1 / σ ^ 2) * (u ⬝ᵥ (D⁻¹ *ᵥ u)))⁻¹ * (1 / σ ^ 2)) •
          Matrix.vecMulVec (D⁻¹ *ᵥ u) (D⁻¹ *ᵥ u) := by
    rw [hsm, sub_sub_cancel]
    have hw_mul : D⁻¹ *ᵥ w = (1 / σ) • (D⁻¹ *ᵥ u) := Matrix.mulVec_smul D⁻¹ (1 / σ) u
    have hw_vec : w ᵥ* D⁻¹ = (1 / σ) • (D⁻¹ *ᵥ u) := by
      rw [← Matrix.mulVec_transpose, hDinv_symm, hw_mul]
    have hw_dot : w ⬝ᵥ (D⁻¹ *ᵥ w) = (1 / σ ^ 2) * (u ⬝ᵥ (D⁻¹ *ᵥ u)) := by
      rw [hw_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hw_dot, hw_mul, hw_vec]
    ext r c
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have htr_quad :
      (A * Matrix.vecMulVec (D⁻¹ *ᵥ u) (D⁻¹ *ᵥ u) * Aᵀ).trace =
        ∑ r : Fin N, (A *ᵥ (D⁻¹ *ᵥ u)) r ^ 2 := by
    set v := D⁻¹ *ᵥ u
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply]
    have hAv : (A *ᵥ v) r = ∑ x : Fin (2 * M + 1), A r x * v x := rfl
    rw [hAv, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
    ring
  rw [marginalReturn_sblObjective_eq, traceSpread, traceSpread, predPostCov,
    predPostCov, subsetPostCov, subsetPostCov, ← Matrix.trace_sub]
  have hsub_mat :
      ((σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) + A * D⁻¹ * Aᵀ) -
          ((σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) +
            A * (subsetPostPrecision A σ α (insert i J))⁻¹ * Aᵀ) =
        A * (D⁻¹ - (subsetPostPrecision A σ α (insert i J))⁻¹) * Aᵀ := by
    rw [add_sub_add_left_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [hsub_mat, hdiff, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr_quad]
  ring

/-- **Lemma 5 (`\label{lem:proof}`)**: for `σ ≠ 0`, `∀ m, 0 < α m`, `i ∉ J`, and nonzero row `i`
of `A`, the marginal gain `marginalReturn (sblObjective A σ α) i J` is strictly positive. -/
theorem marginalReturn_sblObjective_pos {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m)
    {J : Finset (Fin N)} {i : Fin N} (hi : i ∉ J)
    (hrow : (fun j ↦ A i j) ≠ 0) :
    0 < marginalReturn (sblObjective A σ α) i J := by
  rw [marginalReturn_sblObjective_eq_sm A hσ hα hi]
  set D := subsetPostPrecision A σ α J
  set u := Aᵀ *ᵥ Pi.single i (1 : ℝ)
  have hu_eq : u = fun j ↦ A i j := by
    ext j
    simp [u]
  have hu_ne : u ≠ 0 := hu_eq ▸ hrow
  have hDinv : D⁻¹.PosDef := (posDef_subsetPostPrecision A hσ hα J).inv
  have hquad_pos : 0 < u ⬝ᵥ (D⁻¹ *ᵥ u) := by simpa using hDinv.dotProduct_mulVec_pos hu_ne
  have hσ2_pos : 0 < 1 / σ ^ 2 := by positivity
  have hden_pos : 0 < 1 + (1 / σ ^ 2) * (u ⬝ᵥ (D⁻¹ *ᵥ u)) := by positivity
  have hi_eq : (A *ᵥ (D⁻¹ *ᵥ u)) i = u ⬝ᵥ (D⁻¹ *ᵥ u) := by
    simp only [Matrix.mulVec, dotProduct, hu_eq]
  have hterm_pos : 0 < (A *ᵥ (D⁻¹ *ᵥ u)) i ^ 2 := by
    rw [hi_eq]
    exact sq_pos_of_pos hquad_pos
  have hsum_pos : 0 < ∑ r : Fin N, (A *ᵥ (D⁻¹ *ᵥ u)) r ^ 2 :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun r _ ↦ sq_nonneg ((A *ᵥ (D⁻¹ *ᵥ u)) r)) (Finset.mem_univ i))
  exact div_pos (mul_pos hσ2_pos hsum_pos) hden_pos

/-- **Lemma 5 for the Fourier transfer matrix**: for `A = transferMatrix t f`, `σ ≠ 0`,
`∀ m, 0 < α m`, and `i ∉ J`, the marginal gain `marginalReturn (sblObjective A σ α) i J` is
strictly positive without any extra row assumption. -/
theorem marginalReturn_sblObjective_transferMatrix_pos {N M : ℕ}
    (t : Fin N → ℝ) (f : Fin M → ℝ) {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ}
    (hα : ∀ m, 0 < α m) {J : Finset (Fin N)} {i : Fin N} (hi : i ∉ J) :
    0 < marginalReturn (sblObjective (transferMatrix t f) σ α) i J :=
  marginalReturn_sblObjective_pos (transferMatrix t f) hσ hα hi (transferMatrix_row_ne_zero t f i)

/-- **Main Theorem (Monotonicity)**: for `σ ≠ 0`, `∀ m, 0 < α m`, and nonzero rows of `A`,
`sblObjective A σ α` is monotone nondecreasing under subset inclusion. -/
theorem sblObjective_monotone {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m)
    (hA : ∀ i : Fin N, (fun j ↦ A i j) ≠ 0) :
    Monotone (sblObjective A σ α) :=
  monotone_iff_marginalReturn_nonneg.mpr
    fun _ i hi ↦ (marginalReturn_sblObjective_pos A hσ hα hi (hA i)).le

/-- **Main Theorem (Monotonicity for `transferMatrix`)**: `sblObjective (transferMatrix t f) σ α`
is monotone nondecreasing whenever `σ ≠ 0` and `∀ m, 0 < α m`. -/
theorem sblObjective_transferMatrix_monotone {N M : ℕ} (t : Fin N → ℝ) (f : Fin M → ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m) :
    Monotone (sblObjective (transferMatrix t f) σ α) :=
  sblObjective_monotone (transferMatrix t f) hσ hα (transferMatrix_row_ne_zero t f)

/-- **Main Theorem (Weak Submodularity)**: for `σ ≠ 0`, `∀ m, 0 < α m`, and nonzero rows of `A`,
`sblObjective A σ α` is a weakly submodular set function. -/
theorem sblObjective_isWeaklySubmodular {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m)
    (hA : ∀ i : Fin N, (fun j ↦ A i j) ≠ 0) :
    Optimization.IsWeaklySubmodular (sblObjective A σ α) :=
  Optimization.isWeaklySubmodular_of_pos_marginalReturn
    fun _ _ i hi ↦ marginalReturn_sblObjective_pos A hσ hα hi (hA i)

/-- **Main Theorem (Weak Submodularity for `transferMatrix`)**:
`sblObjective (transferMatrix t f) σ α` is weakly submodular whenever `σ ≠ 0` and
`∀ m, 0 < α m`. -/
theorem sblObjective_transferMatrix_isWeaklySubmodular {N M : ℕ}
    (t : Fin N → ℝ) (f : Fin M → ℝ) {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ}
    (hα : ∀ m, 0 < α m) :
    Optimization.IsWeaklySubmodular (sblObjective (transferMatrix t f) σ α) :=
  sblObjective_isWeaklySubmodular (transferMatrix t f) hσ hα (transferMatrix_row_ne_zero t f)

/-- **Main Theorem (Explicit Weak-Submodularity Constant Bounds)**: for `[NeZero N]`, `σ ≠ 0`,
`∀ m, 0 < α m`, and nonzero rows of `A`, the minimum and maximum proper-subset marginal gains
`cmin` and `cmax` satisfy `0 < cmin ≤ cmax` and
`1 ≤ Optimization.weakSubmodularityConstant (sblObjective A σ α) Finset.univ ≤ cmax / cmin`. -/
theorem weakSubmodularityConstant_sblObjective_le {N M : ℕ} [NeZero N]
    (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m)
    (hA : ∀ i : Fin N, (fun j ↦ A i j) ≠ 0) :
    let pairs :=
      ((Finset.univ : Finset (Fin N)).powerset ×ˢ (Finset.univ : Finset (Fin N))).filter
        (fun p ↦ p.1 ≠ Finset.univ ∧ p.2 ∉ p.1)
    have hp : pairs.Nonempty := ⟨(∅, 0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.mem_univ 0⟩,
      fun h ↦ by
        have h0 : (0 : Fin N) ∈ (∅, (0 : Fin N)).1 := h ▸ Finset.mem_univ 0
        exact Finset.notMem_empty 0 h0,
      Finset.notMem_empty 0⟩⟩
    let cmin := pairs.inf' hp (fun p ↦ marginalReturn (sblObjective A σ α) p.2 p.1)
    let cmax := pairs.sup' hp (fun p ↦ marginalReturn (sblObjective A σ α) p.2 p.1)
    0 < cmin ∧ cmin ≤ cmax ∧
      1 ≤ Optimization.weakSubmodularityConstant (sblObjective A σ α) Finset.univ ∧
      Optimization.weakSubmodularityConstant (sblObjective A σ α) Finset.univ ≤ cmax / cmin := by
  intro pairs hp cmin cmax
  obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ :=
    Finset.exists_mem_eq_inf' hp (fun p ↦ marginalReturn (sblObjective A σ α) p.2 p.1)
  have hp₀_notMem : p₀.2 ∉ p₀.1 := (Finset.mem_filter.mp hp₀_mem).2.2
  have hcmin_pos : 0 < cmin := by
    change 0 < pairs.inf' hp (fun p ↦ marginalReturn (sblObjective A σ α) p.2 p.1)
    rw [hp₀_eq]
    exact marginalReturn_sblObjective_pos A hσ hα hp₀_notMem (hA p₀.2)
  have hcmin_le_cmax : cmin ≤ cmax :=
    (Finset.inf'_le
      (fun p : Finset (Fin N) × Fin N ↦ marginalReturn (sblObjective A σ α) p.2 p.1)
      hp₀_mem).trans
      (Finset.le_sup'
        (fun p : Finset (Fin N) × Fin N ↦ marginalReturn (sblObjective A σ α) p.2 p.1)
        hp₀_mem)
  have hposU :
      ∀ X ⊂ (Finset.univ : Finset (Fin N)),
        ∀ i ∈ (Finset.univ : Finset (Fin N)) \ X,
          0 < marginalReturn (sblObjective A σ α) i X :=
    fun X _ i hi ↦ marginalReturn_sblObjective_pos A hσ hα (Finset.mem_sdiff.mp hi).2 (hA i)
  have hone_le :
      1 ≤ Optimization.weakSubmodularityConstant (sblObjective A σ α) Finset.univ :=
    Optimization.one_le_weakSubmodularityConstant (sblObjective A σ α) hposU
  have hle_div :
      Optimization.weakSubmodularityConstant (sblObjective A σ α) Finset.univ ≤ cmax / cmin := by
    refine Optimization.weakSubmodularityConstant_le_div_of_bounds
      (sblObjective A σ α) hcmin_pos hcmin_le_cmax fun X hXU i hi ↦ ?_
    have hiX : i ∉ X := (Finset.mem_sdiff.mp hi).2
    have hXne : X ≠ Finset.univ := (Finset.ssubset_iff_subset_ne.mp hXU).2
    have hmem : (X, i) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ X), Finset.mem_univ i⟩, hXne, hiX⟩
    exact ⟨Finset.inf'_le
        (fun p : Finset (Fin N) × Fin N ↦ marginalReturn (sblObjective A σ α) p.2 p.1) hmem,
      Finset.le_sup'
        (fun p : Finset (Fin N) × Fin N ↦ marginalReturn (sblObjective A σ α) p.2 p.1) hmem⟩
  exact ⟨hcmin_pos, hcmin_le_cmax, hone_le, hle_div⟩

/-- **Main Theorem (Explicit Weak-Submodularity Constant Bounds for `transferMatrix`)**:
specialization of `weakSubmodularityConstant_sblObjective_le` to `A = transferMatrix t f`. -/
theorem weakSubmodularityConstant_sblObjective_transferMatrix_le {N M : ℕ} [NeZero N]
    (t : Fin N → ℝ) (f : Fin M → ℝ) {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ}
    (hα : ∀ m, 0 < α m) :
    let pairs :=
      ((Finset.univ : Finset (Fin N)).powerset ×ˢ (Finset.univ : Finset (Fin N))).filter
        (fun p ↦ p.1 ≠ Finset.univ ∧ p.2 ∉ p.1)
    have hp : pairs.Nonempty := ⟨(∅, 0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.mem_univ 0⟩,
      fun h ↦ by
        have h0 : (0 : Fin N) ∈ (∅, (0 : Fin N)).1 := h ▸ Finset.mem_univ 0
        exact Finset.notMem_empty 0 h0,
      Finset.notMem_empty 0⟩⟩
    let cmin :=
      pairs.inf' hp (fun p ↦ marginalReturn (sblObjective (transferMatrix t f) σ α) p.2 p.1)
    let cmax :=
      pairs.sup' hp (fun p ↦ marginalReturn (sblObjective (transferMatrix t f) σ α) p.2 p.1)
    0 < cmin ∧ cmin ≤ cmax ∧
      1 ≤ Optimization.weakSubmodularityConstant (sblObjective (transferMatrix t f) σ α)
        Finset.univ ∧
      Optimization.weakSubmodularityConstant (sblObjective (transferMatrix t f) σ α)
        Finset.univ ≤ cmax / cmin :=
  weakSubmodularityConstant_sblObjective_le (transferMatrix t f) hσ hα
    (transferMatrix_row_ne_zero t f)

end ShermanMorrisonAndWeakSubmodularity

section GreedySelection

/-- Greedy frame-selection procedure (`\eqref{eq:greedy_optimum}`, Algorithm
`\label{alg:label_efficiency}`): starting from `∅`, iteratively adjoin a frame `j ∈ Finset.univ`
minimizing `traceSpread (predPostCov A σ α (insert j J))` for `k` steps. -/
noncomputable def greedyLabelSet {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) (k : ℕ) : Finset (Fin N) :=
  greedyPoolSet (fun j J ↦ -traceSpread (predPostCov A σ α (insert j J))) Finset.univ k

@[simp, grind =]
theorem greedyLabelSet_zero {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) :
    greedyLabelSet A σ α 0 = ∅ :=
  greedyPoolSet_zero _ _

/-- `greedyLabelSet A σ α` is monotone in the number of selected frames `k`. -/
theorem greedyLabelSet_mono {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) :
    Monotone (greedyLabelSet A σ α) :=
  greedyPoolSet_mono _ _

/-- After `k` greedy iterations, `greedyLabelSet A σ α k` selects at most `k` frames. -/
theorem card_greedyLabelSet_le {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) (k : ℕ) :
    (greedyLabelSet A σ α k).card ≤ k :=
  card_greedyPoolSet_le _ _ _

private lemma greedyPoolStep_eq_of_const_shift {E : Type*} [DecidableEq E]
    (score₁ score₂ : E → Finset E → ℝ) (D S : Finset E)
    (hshift : ∃ c : ℝ, ∀ x ∈ D, score₂ x S = score₁ x S + c) :
    greedyPoolStep score₁ D S = greedyPoolStep score₂ D S := by
  by_cases hD : D.Nonempty
  · obtain ⟨c, hc⟩ := hshift
    have hpred :
        (fun x ↦ x ∈ D ∧ ∀ y ∈ D, score₁ y S ≤ score₁ x S) =
          (fun x ↦ x ∈ D ∧ ∀ y ∈ D, score₂ y S ≤ score₂ x S) := by
      funext x
      apply propext
      constructor <;> rintro ⟨hxD, hmax⟩ <;> refine ⟨hxD, fun y hyD ↦ ?_⟩
      · rw [hc y hyD, hc x hxD]
        linarith [hmax y hyD]
      · have hle := hmax y hyD
        rw [hc y hyD, hc x hxD] at hle
        linarith
    have hchoose :
        ∀ {P₁ P₂ : E → Prop}, P₁ = P₂ →
          ∀ (h1 : Exists P₁) (h2 : Exists P₂),
            insert (Classical.choose h1) S = insert (Classical.choose h2) S := by
      rintro P₁ P₂ rfl h1 h2
      rfl
    change (if h : D.Nonempty then
        insert (Classical.choose (Finset.exists_max_image D (fun x ↦ score₁ x S) h)) S else S) =
      (if h : D.Nonempty then
        insert (Classical.choose (Finset.exists_max_image D (fun x ↦ score₂ x S) h)) S else S)
    rw [dite_eq_left hD, dite_eq_left hD]
    exact hchoose hpred _ _
  · rw [Finset.not_nonempty_iff_eq_empty] at hD
    subst hD
    rw [greedyPoolStep_of_empty, greedyPoolStep_of_empty]

/-- Minimizing `-traceSpread (predPostCov A σ α (insert j J))` at each greedy step produces the
exact same subset sequence as maximizing `sblObjective A σ α (insert j J)`. -/
theorem greedyLabelSet_eq_greedyPoolSet {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) (k : ℕ) :
    greedyLabelSet A σ α k =
      greedyPoolSet (fun j J ↦ sblObjective A σ α (insert j J)) Finset.univ k := by
  rw [greedyLabelSet, greedyPoolSet_def, greedyPoolSet_def]
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [greedyPoolSeq_succ, greedyPoolSeq_succ, ih]
    refine greedyPoolStep_eq_of_const_shift _ _ Finset.univ _
      ⟨traceSpread (predPostCov A σ α ∅), fun j _ ↦ ?_⟩
    rw [sblObjective_def]
    ring

/-- **`(1 - exp (-1 / c_f))` Greedy Approximation Guarantee**: for `σ ≠ 0`, `∀ m, 0 < α m`,
nonzero rows of `A`, and `1 ≤ k`, `k` iterations of `greedyLabelSet` achieve at least
`(1 - Real.exp (- (1 / c_f))) * sblObjective A σ α J_star` where
`c_f = Optimization.weakSubmodularityConstant (sblObjective A σ α) Finset.univ`, for every
`J_star : Finset (Fin N)` with `J_star.card ≤ k` (including any optimal `k`-frame set). -/
theorem greedyLabelSet_approx {N M : ℕ}
    (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m)
    (hA : ∀ i : Fin N, (fun j ↦ A i j) ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (J_star : Finset (Fin N)) (hJ_card : J_star.card ≤ k) :
    (1 - Real.exp
        (- (1 / Optimization.weakSubmodularityConstant (sblObjective A σ α) Finset.univ))) *
        sblObjective A σ α J_star ≤
      sblObjective A σ α (greedyLabelSet A σ α k) := by
  rw [greedyLabelSet_eq_greedyPoolSet]
  refine Optimization.greedy_approx_of_weakSubmodularityConstant
    (sblObjective A σ α) (sblObjective_empty A σ α) (sblObjective_monotone A hσ hα hA)
    Finset.univ ?_ hk (Finset.subset_univ J_star) hJ_card
  intro X _ i hi
  exact marginalReturn_sblObjective_pos A hσ hα (Finset.mem_sdiff.mp hi).2 (hA i)

/-- **`(1 - exp (-1 / c_f))` Greedy Approximation Guarantee for `transferMatrix`**:
specialization of `greedyLabelSet_approx` to `A = transferMatrix t f` without any
row-nonvanishing hypothesis. -/
theorem greedyLabelSet_transferMatrix_approx {N M : ℕ}
    (t : Fin N → ℝ) (f : Fin M → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m)
    {k : ℕ} (hk : 1 ≤ k) (J_star : Finset (Fin N)) (hJ_card : J_star.card ≤ k) :
    (1 - Real.exp
        (- (1 / Optimization.weakSubmodularityConstant
          (sblObjective (transferMatrix t f) σ α) Finset.univ))) *
        sblObjective (transferMatrix t f) σ α J_star ≤
      sblObjective (transferMatrix t f) σ α (greedyLabelSet (transferMatrix t f) σ α k) :=
  greedyLabelSet_approx (transferMatrix t f) hσ hα
    (transferMatrix_row_ne_zero t f) hk J_star hJ_card

/-- For any optimal `k`-frame label set `J_star` (`IsOptimalLabelSet A σ α k J_star`) with
`1 ≤ k`, `k` iterations of `greedyLabelSet` achieve the `(1 - exp (-1 / c_f))` bound relative
to `sblObjective A σ α J_star`. -/
theorem greedyLabelSet_approx_of_isOptimalLabelSet {N M : ℕ}
    (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m)
    (hA : ∀ i : Fin N, (fun j ↦ A i j) ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) {J_star : Finset (Fin N)}
    (hopt : IsOptimalLabelSet A σ α k J_star) :
    (1 - Real.exp
        (- (1 / Optimization.weakSubmodularityConstant (sblObjective A σ α) Finset.univ))) *
        sblObjective A σ α J_star ≤
      sblObjective A σ α (greedyLabelSet A σ α k) :=
  greedyLabelSet_approx A hσ hα hA hk J_star hopt.1.le

/-- Concrete `[Nontrivial]` intended-domain witness on `N = 2` frames and `M = 1` harmonic
frequency: for `A = transferMatrix (timeGrid 2 0 1) (freqGrid 1 (1 / 4))`, `σ = 1`, and
`α = fun _ ↦ 1`, all hypotheses of the weak-submodularity and greedy approximation theorems hold
jointly, with strictly positive initial marginal gain and greedy approximation guarantee. -/
theorem exists_nontrivial_sblObjective_witness :
    Nontrivial (Fin 2) ∧
      let A := transferMatrix (timeGrid 2 0 1) (freqGrid 1 (1 / 4))
      let σ : ℝ := 1
      let α : Fin 2 → ℝ := fun _ ↦ 1
      σ ≠ 0 ∧ (∀ m, 0 < α m) ∧ (∀ i : Fin 2, (fun j ↦ A i j) ≠ 0) ∧
        0 < marginalReturn (sblObjective A σ α) 0 ∅ ∧
        Optimization.IsWeaklySubmodular (sblObjective A σ α) ∧
        ∀ J_star : Finset (Fin 2), J_star.card ≤ 1 →
          (1 - Real.exp (- (1 / Optimization.weakSubmodularityConstant
              (sblObjective A σ α) Finset.univ))) *
              sblObjective A σ α J_star ≤
            sblObjective A σ α (greedyLabelSet A σ α 1) := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  dsimp only
  have hσ : (1 : ℝ) ≠ 0 := one_ne_zero
  have hα : ∀ m : Fin 2, (0 : ℝ) < (fun _ : Fin 2 ↦ (1 : ℝ)) m := fun _ ↦ zero_lt_one
  refine ⟨hσ, hα, transferMatrix_row_ne_zero _ _, ?_, ?_, ?_⟩
  · exact marginalReturn_sblObjective_transferMatrix_pos _ _ hσ hα (Finset.notMem_empty 0)
  · exact sblObjective_transferMatrix_isWeaklySubmodular _ _ hσ hα
  · intro J_star hJ
    exact greedyLabelSet_transferMatrix_approx _ _ hσ hα le_rfl J_star hJ

end GreedySelection

end Papers.arxiv_2503_21443
