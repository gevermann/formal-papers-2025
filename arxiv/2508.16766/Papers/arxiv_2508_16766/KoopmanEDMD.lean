module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Matthias Ehrhardt, Moulay
   Rchid Sidi Ammi, "A Koopman Operator Framework for Nonlinear Epidemic Dynamics: Application
   to an SIRSD Model", arXiv:2508.16766 (v1), https://arxiv.org/abs/2508.16766, DOI:
   https://doi.org/10.1016/j.nls.2025.100095. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
public import Papers.arxiv_2508_16766.KoopmanDictionaries
public import Papers.arxiv_2508_16766.NSFDScheme

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Snapshot Matrices, EDMD Approximation, Jacobian, and Koopman Generator for SIRSD

Formalization of finite-dimensional Extended Dynamic Mode Decomposition (EDMD), the SIRSD Jacobian
and infinitesimal Koopman generator, and Section 6 epidemic and equilibrium witnesses:

1. **Snapshot matrices and EDMD (`Y' * Y.pinv`)**: time-sampled continuous snapshot matrices
   `snapshotY`, `snapshotY'` along `flowMap`, NSFD synthetic snapshot matrices `nsfdSnapshotY`,
   `nsfdSnapshotY'` along `nsfdTrajectory`, Frobenius least-squares optimality and normal
   equations of `edmdMatrix`, Pythagorean minimum-norm uniqueness, full-row-rank uniqueness,
   sketched EDMD residual bounds, multi-step forecast error bounds, spectral left-eigenvector
   Koopman mode evolution, and $L^2(\mu)$ Koopman invariance-residual stability.
2. **SIRSD Jacobian and Koopman generator**: `normalizedJacobian` and its zero column-sum
   conservation law, exact `HasFDerivAt` / `fderiv` of `normalizedField` on `normalizedDomain`,
   disease-free linearization `normalizedJacobian_diseaseFreeState`, the directional generator
   `koopmanGeneratorOp`, `HasKoopmanGenerator` for all observables `psi1`–`psi12`, `dict1`, and
   `dict2`, and non-invariance of the minimal dictionary span
   (`koopmanGeneratorOp_psi8_not_mem_span_dict1`).
3. **Table 1 and equilibrium witnesses**: continuous and NSFD-synthetic Koopman/EDMD witnesses on
   `standardNormInit` across COVID-19, Seasonal Influenza, Ebola, and Measles regimes, plus
   stationarity and exact rank-1 EDMD on `diseaseFreeState`.

## Main declarations

- `snapshotY`, `snapshotY'`, `snapshotY'_col_eq_koopman`, `snapshotY'_eq_mul_of_invariant`,
  `dict2_snapshotY_vecMul_not_injective`.
- `nsfdSnapshotY`, `nsfdSnapshotY'`, `nsfdSnapshotY'_col_eq_discreteKoopman`,
  `nsfdSnapshotY'_eq_mul_of_invariant`, `dict2_nsfdSnapshotY_vecMul_not_injective`.
- `edmdMatrix`, `edmdMatrix_frobenius_le`, `edmdMatrix_normal_eq`,
  `edmd_leastSquares_iff_normal_eq`, `edmdMatrix_min_norm_pythagorean`,
  `existsUnique_edmdMatrix_min_norm`, `existsUnique_edmdMatrix_of_vecMul_injective`,
  `frobenius_norm_sketched_edmd_le`, `edmd_snapshot_residual_sq_eq`,
  `nsfd_edmd_snapshot_residual_sq_eq`, `edmd_multistep_error_le`,
  `nsfd_edmd_multistep_error_le`, `edmd_left_eigenvector_koopman_mode`,
  `edmd_eLpNorm_koopman_residual_le`, `nsfd_edmd_eLpNorm_koopman_residual_le`.
- `normalizedJacobian`, `normalizedJacobian_col_sum`, `hasFDerivAt_normalizedField`,
  `fderiv_normalizedField`, `koopmanGeneratorOp`, `hasKoopmanGenerator_flowOnSimplex`,
  `hasKoopmanGenerator_flowOnSimplex_dict1`, `hasKoopmanGenerator_flowOnSimplex_dict2`,
  `koopmanGeneratorOp_psi8_not_mem_span_dict1`.
- `diseaseFreeState`, `normalizedJacobian_diseaseFreeState`,
  `nsfdCoupledStep_diseaseFreeState`, `nsfdTrajectory_diseaseFreeState`,
  `covid19_flow_and_koopman_witness`, `covid19_edmd_witness`, `nsfd_edmd_regime_witness`,
  `nsfd_edmd_tab1_witness`, `diseaseFree_flow_and_generator_witness`, `diseaseFree_edmd_witness`,
  `nsfd_diseaseFree_edmd_witness`.

## Source correspondence

- Source file: `paper.tex` (`arXiv:2508.16766v1`).
- Sections 3.2–3.4 (`\label{S3.2}`–`\label{S3.4}`, `\eqref{E3.2}`, lines 417–488): `snapshotY`,
  `snapshotY'`, `edmdMatrix`, Frobenius optimality, normal equations, minimum-norm uniqueness,
  sketching, spectral eigenmode evolution, and forecast/residual bounds.
- Section 4.2 (`\label{E4.2}`, lines 546–566): `normalizedJacobian`,
  `hasFDerivAt_normalizedField`, `koopmanGeneratorOp`, `hasKoopmanGenerator_flowOnSimplex`,
  `koopmanGeneratorOp_psi8_not_mem_span_dict1`.
- Sections 5 & 6 (`\label{S5}`, lines 578, 652–718): `nsfdSnapshotY`,
  `nsfdSnapshotY'`, `covid19_flow_and_koopman_witness`, `covid19_edmd_witness`,
  `nsfd_edmd_regime_witness`, `nsfd_edmd_tab1_witness`,
  `diseaseFree_flow_and_generator_witness`, `diseaseFree_edmd_witness`,
  `nsfd_diseaseFree_edmd_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_16766

open Dynamics.Semigroup Filter Matrix Metric Real Set
open scoped Topology

/-! ## Section 3: Time-Sampled Snapshot Matrices and EDMD Matrix Estimation -/

section SnapshotAndEDMD

open scoped Matrix.Norms.Frobenius

private lemma euclid4_ext {x y : EuclideanSpace ℝ (Fin 4)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) : x = y := by
  ext j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3

private lemma frobenius_norm_sq_eq_sum_col_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ j : n, ‖WithLp.toLp 2 (A.col j)‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]; simp [Matrix.col_apply]

private lemma seq_snapshot_mul_of_col {N M : ℕ} (Y Y' : Matrix (Fin N) (Fin M) ℝ)
    (K : Matrix (Fin N) (Fin N) ℝ)
    (hcol : ∀ k : Fin M,
      WithLp.toLp 2 (Y'.col k) = K.toEuclideanLin (WithLp.toLp 2 (Y.col k))) :
    Y' = K * Y := by
  ext i k
  have h : WithLp.toLp 2 (Y'.col k) = WithLp.toLp 2 ((K * Y).col k) := by
    rw [hcol k]
    exact WithLp.ofLp_injective 2 (col_mul_eq_mulVec_col (M := K) (N := Y) (i := k)).symm
  simpa [Matrix.col_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) h

private lemma seq_dict2_vecMul_not_injective {M : ℕ}
    (seq : ℕ → EuclideanSpace ℝ (Fin 4)) (hmem : ∀ n : ℕ, seq n ∈ epidemicSimplex)
    (Y : Matrix (Fin 12) (Fin M) ℝ)
    (hcol : ∀ (i : Fin 12) (k : Fin M), Y i k = dict2 (seq (k : ℕ)) i) :
    dict2SimplexAnnihilator ᵥ* Y = 0 ∧ ¬ Function.Injective Y.vecMul := by
  have hvec : dict2SimplexAnnihilator ᵥ* Y = 0 := by
    ext k; simp only [vecMul, dotProduct, hcol, Pi.zero_apply]
    exact dict2_simplex_relation (hmem (k : ℕ))
  exact ⟨hvec, fun hinj ↦ dict2SimplexAnnihilator_ne_zero (hinj (hvec.trans (zero_vecMul _).symm))⟩

private lemma seq_snapshot_residual_sq_eq {N M : ℕ}
    (seq : ℕ → EuclideanSpace ℝ (Fin 4))
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N))
    (Y Y' : Matrix (Fin N) (Fin M) ℝ)
    (hY : ∀ k : Fin M, WithLp.toLp 2 (Y.col k) = ψ (seq (k : ℕ)))
    (hY' : ∀ k : Fin M, WithLp.toLp 2 (Y'.col k) = ψ (seq ((k : ℕ) + 1)))
    (K : Matrix (Fin N) (Fin N) ℝ) :
    ‖Y' - K * Y‖ ^ 2 = ∑ k : Fin M, ‖ψ (seq ((k : ℕ) + 1)) - K.toEuclideanLin (ψ (seq k))‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_col_norm_sq]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcol : WithLp.toLp 2 ((Y' - K * Y).col k) =
      ψ (seq ((k : ℕ) + 1)) - K.toEuclideanLin (ψ (seq k)) := by
    rw [← hY' k, ← hY k]
    exact WithLp.ofLp_injective 2
      (by ext i; simp [toLpLin_apply, ← col_mul_eq_mulVec_col, Matrix.col_apply])
  rw [hcol]

private lemma multistep_telescope_error_le {N : ℕ}
    (seq : ℕ → EuclideanSpace ℝ (Fin 4))
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N))
    (K : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) :
    ‖ψ (seq m) - (K ^ m).toEuclideanLin (ψ (seq 0))‖ ≤
      ∑ j ∈ Finset.range m,
        ‖K.toEuclideanLin.toContinuousLinearMap‖ ^ (m - 1 - j) *
          ‖ψ (seq (j + 1)) - K.toEuclideanLin (ψ (seq j))‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    let Kclm := K.toEuclideanLin.toContinuousLinearMap
    let err (k : ℕ) := ψ (seq k) - (K ^ k).toEuclideanLin (ψ (seq 0))
    let res (j : ℕ) := ‖ψ (seq (j + 1)) - K.toEuclideanLin (ψ (seq j))‖
    have hsplit :
        err (m + 1) = (ψ (seq (m + 1)) - K.toEuclideanLin (ψ (seq m))) + Kclm (err m) := by
      dsimp only [err, Kclm, LinearMap.coe_toContinuousLinearMap']
      rw [pow_succ', map_sub, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
      abel
    have h1 : ‖err (m + 1)‖ ≤ res m + ‖Kclm (err m)‖ := hsplit ▸ norm_add_le _ _
    have h2 : ‖err (m + 1)‖ ≤ res m + ‖Kclm‖ * ‖err m‖ :=
      h1.trans (add_le_add le_rfl (Kclm.le_opNorm (err m)))
    have h3 : ‖err (m + 1)‖ ≤ res m + ‖Kclm‖ * ∑ j ∈ Finset.range m, ‖Kclm‖ ^ (m - 1 - j) * res j :=
      h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (norm_nonneg Kclm)))
    have hsum_eq : ∑ j ∈ Finset.range m, ‖Kclm‖ * (‖Kclm‖ ^ (m - 1 - j) * res j) =
        ∑ j ∈ Finset.range m, ‖Kclm‖ ^ (m + 1 - 1 - j) * res j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have : m + 1 - 1 - j = (m - 1 - j) + 1 := by have := Finset.mem_range.mp hj; omega
        rw [this, pow_succ', mul_assoc]
    refine h3.trans_eq ?_
    rw [Finset.mul_sum, hsum_eq, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_mul, add_comm]

/-- Time-sampled snapshot matrix `Y = [ψ(F^{0·Δt}(x₀)), …, ψ(F^{(M-1)·Δt}(x₀))]`. -/
noncomputable def snapshotY (β γ μ ω : ℝ) {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (Δt : ℝ) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun (i : Fin N) (k : Fin M) ↦ ψ (flowMap β γ μ ω (((k : ℕ) : ℝ) * Δt) x₀) i

/-- Defining equality for `snapshotY`. -/
lemma snapshotY_def (β γ μ ω : ℝ) {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (Δt : ℝ) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) :
    snapshotY β γ μ ω ψ Δt M x₀ = Matrix.of fun (i : Fin N) (k : Fin M) ↦
      ψ (flowMap β γ μ ω (((k : ℕ) : ℝ) * Δt) x₀) i := rfl

/-- Entry evaluation for `snapshotY`. -/
@[simp, grind =] lemma snapshotY_apply (β γ μ ω : ℝ) {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (Δt : ℝ) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (i : Fin N) (k : Fin M) :
    snapshotY β γ μ ω ψ Δt M x₀ i k = ψ (flowMap β γ μ ω (((k : ℕ) : ℝ) * Δt) x₀) i := rfl

/-- Column `k` of `snapshotY` as a vector in `EuclideanSpace ℝ (Fin N)`. -/
lemma snapshotY_col (β γ μ ω : ℝ) {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (Δt : ℝ) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (k : Fin M) :
    WithLp.toLp 2 ((snapshotY β γ μ ω ψ Δt M x₀).col k) =
      ψ (flowMap β γ μ ω (((k : ℕ) : ℝ) * Δt) x₀) :=
  WithLp.ofLp_injective 2 (by ext i; simp [Matrix.col_apply])

/-- One-step shifted snapshot matrix `Y' = [ψ(F^{1·Δt}(x₀)), …, ψ(F^{M·Δt}(x₀))]`. -/
noncomputable def snapshotY' (β γ μ ω : ℝ) {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (Δt : ℝ) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun (i : Fin N) (k : Fin M) ↦ ψ (flowMap β γ μ ω ((((k : ℕ) : ℝ) + 1) * Δt) x₀) i

/-- Defining equality for `snapshotY'`. -/
lemma snapshotY'_def (β γ μ ω : ℝ) {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (Δt : ℝ) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) :
    snapshotY' β γ μ ω ψ Δt M x₀ = Matrix.of fun (i : Fin N) (k : Fin M) ↦
      ψ (flowMap β γ μ ω ((((k : ℕ) : ℝ) + 1) * Δt) x₀) i := rfl

/-- Entry evaluation for `snapshotY'`. -/
@[simp, grind =] lemma snapshotY'_apply (β γ μ ω : ℝ) {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (Δt : ℝ) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (i : Fin N) (k : Fin M) :
    snapshotY' β γ μ ω ψ Δt M x₀ i k =
      ψ (flowMap β γ μ ω ((((k : ℕ) : ℝ) + 1) * Δt) x₀) i := rfl

/-- Column `k` of `snapshotY'` as a vector in `EuclideanSpace ℝ (Fin N)`. -/
lemma snapshotY'_col (β γ μ ω : ℝ) {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (Δt : ℝ) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (k : Fin M) :
    WithLp.toLp 2 ((snapshotY' β γ μ ω ψ Δt M x₀).col k) =
      ψ (flowMap β γ μ ω ((((k : ℕ) : ℝ) + 1) * Δt) x₀) :=
  WithLp.ofLp_injective 2 (by ext i; simp [Matrix.col_apply])

/-- Column `k` of `snapshotY'` is the discrete-time Koopman image of column `k` of
`snapshotY`. -/
theorem snapshotY'_col_eq_koopman {β γ μ ω Δt : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (hΔt : 0 ≤ Δt)
    {N : ℕ} (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (k : Fin M) :
    WithLp.toLp 2 ((snapshotY' β γ μ ω ψ Δt M x₀).col k) =
      discreteKoopmanOp (flowMap β γ μ ω Δt) ψ (flowMap β γ μ ω (((k : ℕ) : ℝ) * Δt) x₀) := by
  rw [snapshotY'_col, discreteKoopmanOp_apply,
    show (((k : ℕ) : ℝ) + 1) * Δt = Δt + ((k : ℕ) : ℝ) * Δt by ring,
    flowMap_add hβ hγ hμ hω hΔt (mul_nonneg (Nat.cast_nonneg k) hΔt) x₀]

/-- If `ψ` spans a Koopman-invariant subspace on `epidemicSimplex` with discrete operator
`K`, then `snapshotY' = K * snapshotY`. -/
theorem snapshotY'_eq_mul_of_invariant {β γ μ ω Δt : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (hΔt : 0 ≤ Δt)
    {N : ℕ} (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (M : ℕ)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ epidemicSimplex) {K : Matrix (Fin N) (Fin N) ℝ}
    (hinv : ∀ x ∈ epidemicSimplex, ψ (flowMap β γ μ ω Δt x) = K.toEuclideanLin (ψ x)) :
    snapshotY' β γ μ ω ψ Δt M x₀ = K * snapshotY β γ μ ω ψ Δt M x₀ :=
  seq_snapshot_mul_of_col _ _ K fun k ↦ by
    rw [snapshotY'_col_eq_koopman hβ hγ hμ hω hΔt ψ M x₀ k, discreteKoopmanOp_apply,
      hinv _ (flowMap_mem_epidemicSimplex β γ μ ω (((k : ℕ) : ℝ) * Δt) hx₀),
      ← snapshotY_col β γ μ ω ψ Δt M x₀ k]

/-- Along any continuous simplex trajectory, `dict2SimplexAnnihilator` lies in the left
kernel of `snapshotY ... dict2`, so `Y.vecMul` is never injective. -/
theorem dict2_snapshotY_vecMul_not_injective (β γ μ ω Δt : ℝ) (M : ℕ)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ epidemicSimplex) :
    dict2SimplexAnnihilator ᵥ* snapshotY β γ μ ω dict2 Δt M x₀ = 0 ∧
      ¬ Function.Injective (snapshotY β γ μ ω dict2 Δt M x₀).vecMul :=
  seq_dict2_vecMul_not_injective (fun n ↦ flowMap β γ μ ω ((n : ℝ) * Δt) x₀)
    (fun n ↦ flowMap_mem_epidemicSimplex β γ μ ω ((n : ℝ) * Δt) hx₀)
    (snapshotY β γ μ ω dict2 Δt M x₀) fun _ _ ↦ rfl

/-- Synthetic NSFD snapshot matrix `Y = [ψ(y_0), …, ψ(y_{M-1})]` generated by iterating
`nsfdTrajectory`. -/
noncomputable def nsfdSnapshotY (β γ μ ω φ : ℝ) {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun (i : Fin N) (k : Fin M) ↦ ψ (nsfdTrajectory β γ μ ω φ x₀ k) i

/-- Defining equality for `nsfdSnapshotY`. -/
lemma nsfdSnapshotY_def (β γ μ ω φ : ℝ) {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) :
    nsfdSnapshotY β γ μ ω φ ψ M x₀ =
      Matrix.of fun (i : Fin N) (k : Fin M) ↦ ψ (nsfdTrajectory β γ μ ω φ x₀ k) i := rfl

/-- Entry evaluation for `nsfdSnapshotY`. -/
@[simp, grind =] lemma nsfdSnapshotY_apply (β γ μ ω φ : ℝ) {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (i : Fin N) (k : Fin M) :
    nsfdSnapshotY β γ μ ω φ ψ M x₀ i k = ψ (nsfdTrajectory β γ μ ω φ x₀ k) i := rfl

/-- Column `k` of `nsfdSnapshotY` as a vector in `EuclideanSpace ℝ (Fin N)`. -/
lemma nsfdSnapshotY_col (β γ μ ω φ : ℝ) {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (k : Fin M) :
    WithLp.toLp 2 ((nsfdSnapshotY β γ μ ω φ ψ M x₀).col k) = ψ (nsfdTrajectory β γ μ ω φ x₀ k) :=
  WithLp.ofLp_injective 2 (by ext i; simp [Matrix.col_apply])

/-- One-step shifted synthetic NSFD snapshot matrix `Y' = [ψ(y_1), …, ψ(y_M)]`. -/
noncomputable def nsfdSnapshotY' (β γ μ ω φ : ℝ) {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun (i : Fin N) (k : Fin M) ↦ ψ (nsfdTrajectory β γ μ ω φ x₀ ((k : ℕ) + 1)) i

/-- Defining equality for `nsfdSnapshotY'`. -/
lemma nsfdSnapshotY'_def (β γ μ ω φ : ℝ) {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) :
    nsfdSnapshotY' β γ μ ω φ ψ M x₀ =
      Matrix.of fun (i : Fin N) (k : Fin M) ↦ ψ (nsfdTrajectory β γ μ ω φ x₀ ((k : ℕ) + 1)) i := rfl

/-- Entry evaluation for `nsfdSnapshotY'`. -/
@[simp, grind =] lemma nsfdSnapshotY'_apply (β γ μ ω φ : ℝ) {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (i : Fin N) (k : Fin M) :
    nsfdSnapshotY' β γ μ ω φ ψ M x₀ i k = ψ (nsfdTrajectory β γ μ ω φ x₀ ((k : ℕ) + 1)) i := rfl

/-- Column `k` of `nsfdSnapshotY'` as a vector in `EuclideanSpace ℝ (Fin N)`. -/
lemma nsfdSnapshotY'_col (β γ μ ω φ : ℝ) {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (k : Fin M) :
    WithLp.toLp 2 ((nsfdSnapshotY' β γ μ ω φ ψ M x₀).col k) =
      ψ (nsfdTrajectory β γ μ ω φ x₀ ((k : ℕ) + 1)) :=
  WithLp.ofLp_injective 2 (by ext i; simp [Matrix.col_apply])

/-- Column `k` of `nsfdSnapshotY'` is the discrete-time Koopman image under
`nsfdCoupledStep` of column `k` of `nsfdSnapshotY`. -/
theorem nsfdSnapshotY'_col_eq_discreteKoopman (β γ μ ω φ : ℝ) {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (k : Fin M) :
    WithLp.toLp 2 ((nsfdSnapshotY' β γ μ ω φ ψ M x₀).col k) =
      discreteKoopmanOp (nsfdCoupledStep β γ μ ω φ) ψ (nsfdTrajectory β γ μ ω φ x₀ k) := by
  rw [nsfdSnapshotY'_col, discreteKoopmanOp_apply, nsfdTrajectory_succ]

/-- If `ψ` spans a Koopman-invariant subspace for `nsfdCoupledStep` on `epidemicSimplex`
with discrete operator `K`, then `nsfdSnapshotY' = K * nsfdSnapshotY`. -/
theorem nsfdSnapshotY'_eq_mul_of_invariant {β γ μ ω φ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    {N : ℕ} (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (M : ℕ)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ epidemicSimplex) {K : Matrix (Fin N) (Fin N) ℝ}
    (hinv : ∀ x ∈ epidemicSimplex, ψ (nsfdCoupledStep β γ μ ω φ x) = K.toEuclideanLin (ψ x)) :
    nsfdSnapshotY' β γ μ ω φ ψ M x₀ = K * nsfdSnapshotY β γ μ ω φ ψ M x₀ :=
  seq_snapshot_mul_of_col _ _ K fun k ↦ by
    rw [nsfdSnapshotY'_col_eq_discreteKoopman β γ μ ω φ ψ M x₀ k, discreteKoopmanOp_apply,
      hinv _ (nsfdTrajectory_mem_epidemicSimplex hβ hγ hμ hω hφ hx₀ k),
      ← nsfdSnapshotY_col β γ μ ω φ ψ M x₀ k]

/-- Along any NSFD trajectory in `epidemicSimplex`, `dict2SimplexAnnihilator` lies in
the left kernel of `nsfdSnapshotY ... dict2`, so `Y.vecMul` is never injective. -/
theorem dict2_nsfdSnapshotY_vecMul_not_injective {β γ μ ω φ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ) (M : ℕ)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ epidemicSimplex) :
    dict2SimplexAnnihilator ᵥ* nsfdSnapshotY β γ μ ω φ dict2 M x₀ = 0 ∧
      ¬ Function.Injective (nsfdSnapshotY β γ μ ω φ dict2 M x₀).vecMul :=
  seq_dict2_vecMul_not_injective (nsfdTrajectory β γ μ ω φ x₀)
    (nsfdTrajectory_mem_epidemicSimplex hβ hγ hμ hω hφ hx₀)
    (nsfdSnapshotY β γ μ ω φ dict2 M x₀) fun _ _ ↦ rfl

/-- Closed-form EDMD Koopman matrix estimator `K = Y' * Y⁺`. -/
noncomputable def edmdMatrix {n m : Type*} [Fintype n] [Fintype m]
    (Y Y' : Matrix n m ℝ) : Matrix n n ℝ := Y' * Y.pinv

/-- Defining equality for `edmdMatrix`. -/
lemma edmdMatrix_def {n m : Type*} [Fintype n] [Fintype m] (Y Y' : Matrix n m ℝ) :
    edmdMatrix Y Y' = Y' * Y.pinv := rfl

/-- Transpose relation `(edmdMatrix Y Y')ᵀ = Yᵀ.pinv * Y'ᵀ`. -/
theorem edmdMatrix_transpose {n m : Type*} [Fintype n] [Fintype m] (Y Y' : Matrix n m ℝ) :
    (edmdMatrix Y Y')ᵀ = Yᵀ.pinv * Y'ᵀ := by
  rw [edmdMatrix_def, transpose_mul, ← conjTranspose_eq_transpose_of_trivial Y.pinv,
    ← pinv_conjTranspose, conjTranspose_eq_transpose_of_trivial]

/-- Transpose identity `‖Y' - K * Y‖_F = ‖Yᵀ * Kᵀ - Y'ᵀ‖_F`. -/
theorem frobenius_norm_sub_mul_eq_transpose {n m : Type*} [Fintype n] [Fintype m]
    (Y Y' : Matrix n m ℝ) (K : Matrix n n ℝ) : ‖Y' - K * Y‖ = ‖Yᵀ * Kᵀ - Y'ᵀ‖ := by
  calc ‖Y' - K * Y‖ = ‖(Y' - K * Y)ᴴ‖ := (frobenius_norm_conjTranspose _).symm
    _ = ‖-(Yᵀ * Kᵀ - Y'ᵀ)‖ := by
        rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_mul, neg_sub]
    _ = ‖Yᵀ * Kᵀ - Y'ᵀ‖ := norm_neg _

/-- `(edmdMatrix Y Y')ᵀ` is a Frobenius matrix least-squares minimizer for `(Yᵀ, Y'ᵀ)`. -/
theorem isMatrixLeastSquaresSol_transpose_edmdMatrix {n m : Type*} [Fintype n] [Fintype m]
    (Y Y' : Matrix n m ℝ) : Yᵀ.IsMatrixLeastSquaresSol Y'ᵀ (edmdMatrix Y Y')ᵀ := by
  rw [edmdMatrix_transpose]; exact isMatrixLeastSquaresSol_pinv_mul Yᵀ Y'ᵀ

/-- **Frobenius optimality of `edmdMatrix`**: `K = Y' * Y⁺` minimizes `‖Y' - K * Y‖_F`. -/
theorem edmdMatrix_frobenius_le {n m : Type*} [Fintype n] [Fintype m]
    (Y Y' : Matrix n m ℝ) (K : Matrix n n ℝ) : ‖Y' - edmdMatrix Y Y' * Y‖ ≤ ‖Y' - K * Y‖ := by
  rw [frobenius_norm_sub_mul_eq_transpose Y Y' (edmdMatrix Y Y'),
    frobenius_norm_sub_mul_eq_transpose Y Y' K]
  exact isMatrixLeastSquaresSol_transpose_edmdMatrix Y Y' Kᵀ

/-- **Normal equations for `edmdMatrix`**: `edmdMatrix Y Y' * (Y * Yᵀ) = Y' * Yᵀ`. -/
theorem edmdMatrix_normal_eq {n m : Type*} [Fintype n] [Fintype m] (Y Y' : Matrix n m ℝ) :
    edmdMatrix Y Y' * (Y * Yᵀ) = Y' * Yᵀ := by
  have h := isMatrixLeastSquaresSol_iff_conjTranspose_mul_eq.mp
    (isMatrixLeastSquaresSol_transpose_edmdMatrix Y Y')
  simp only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at h
  simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using congrArg transpose h

/-- **Normal-equations characterization of EDMD Frobenius minimizers**: `K` minimizes
`‖Y' - K * Y‖_F` if and only if `K * (Y * Yᵀ) = Y' * Yᵀ`. -/
theorem edmd_leastSquares_iff_normal_eq {n m : Type*} [Fintype n] [Fintype m]
    (Y Y' : Matrix n m ℝ) (K : Matrix n n ℝ) :
    (∀ K' : Matrix n n ℝ, ‖Y' - K * Y‖ ≤ ‖Y' - K' * Y‖) ↔ K * (Y * Yᵀ) = Y' * Yᵀ := by
  have heq : (∀ K' : Matrix n n ℝ, ‖Y' - K * Y‖ ≤ ‖Y' - K' * Y‖) ↔
      Yᵀ.IsMatrixLeastSquaresSol Y'ᵀ Kᵀ := by
    rw [isMatrixLeastSquaresSol_iff]; refine ⟨fun h N ↦ ?_, fun h K' ↦ ?_⟩
    · rw [← frobenius_norm_sub_mul_eq_transpose Y Y' K, ← transpose_transpose N,
        ← frobenius_norm_sub_mul_eq_transpose Y Y' Nᵀ]; exact h Nᵀ
    · rw [frobenius_norm_sub_mul_eq_transpose Y Y' K,
        frobenius_norm_sub_mul_eq_transpose Y Y' K']; exact h K'ᵀ
  rw [heq, isMatrixLeastSquaresSol_iff_conjTranspose_mul_eq]
  simp only [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using congrArg transpose h

/-- **Pythagorean minimum-Frobenius-norm decomposition of EDMD**: every least-squares minimizer `K`
satisfies `‖K‖_F ^ 2 = ‖edmdMatrix Y Y'‖_F ^ 2 + ‖K - edmdMatrix Y Y'‖_F ^ 2`. -/
theorem edmdMatrix_min_norm_pythagorean {n m : Type*} [Fintype n] [Fintype m]
    {Y Y' : Matrix n m ℝ} {K : Matrix n n ℝ}
    (hK : ∀ K' : Matrix n n ℝ, ‖Y' - K * Y‖ ≤ ‖Y' - K' * Y‖) :
    ‖K‖ ^ 2 = ‖edmdMatrix Y Y'‖ ^ 2 + ‖K - edmdMatrix Y Y'‖ ^ 2 := by
  classical
  have hcol := isMatrixLeastSquaresSol_iff_forall_col.mp fun N ↦ by
    rw [← frobenius_norm_sub_mul_eq_transpose Y Y' K, ← transpose_transpose N,
      ← frobenius_norm_sub_mul_eq_transpose Y Y' Nᵀ]; exact hK Nᵀ
  have hpinv_col (j : n) : Yᵀ.pinv.toEuclideanLin (WithLp.toLp 2 (Y'ᵀ.col j)) =
      WithLp.toLp 2 ((edmdMatrix Y Y')ᵀ.col j) := by
    rw [edmdMatrix_transpose]
    exact WithLp.ofLp_injective 2 (col_mul_eq_mulVec_col (M := Yᵀ.pinv) (N := Y'ᵀ) (i := j)).symm
  have hsub_col (j : n) :
      WithLp.toLp 2 (Kᵀ.col j) - Yᵀ.pinv.toEuclideanLin (WithLp.toLp 2 (Y'ᵀ.col j)) =
        WithLp.toLp 2 ((K - edmdMatrix Y Y')ᵀ.col j) := by
    rw [hpinv_col j]; exact WithLp.ofLp_injective 2 (by ext i; simp [Matrix.col_apply,
      transpose_sub])
  have hnorm_t (A : Matrix n n ℝ) : ‖A‖ ^ 2 = ‖Aᵀ‖ ^ 2 := by
    rw [← conjTranspose_eq_transpose_of_trivial, frobenius_norm_conjTranspose]
  rw [hnorm_t K, hnorm_t (edmdMatrix Y Y'), hnorm_t (K - edmdMatrix Y Y'),
    frobenius_norm_sq_eq_sum_col_norm_sq, frobenius_norm_sq_eq_sum_col_norm_sq,
    frobenius_norm_sq_eq_sum_col_norm_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpyth := norm_sq_eq_norm_pinv_sq_add_norm_sub_sq (hcol j)
  rw [hsub_col j, hpinv_col j] at hpyth; exact hpyth

/-- `edmdMatrix Y Y'` has minimal Frobenius norm among all minimizers of `‖Y' - K * Y‖_F`. -/
theorem edmdMatrix_frobenius_norm_le {n m : Type*} [Fintype n] [Fintype m]
    {Y Y' : Matrix n m ℝ} {K : Matrix n n ℝ}
    (hK : ∀ K' : Matrix n n ℝ, ‖Y' - K * Y‖ ≤ ‖Y' - K' * Y‖) :
    ‖edmdMatrix Y Y'‖ ≤ ‖K‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [edmdMatrix_min_norm_pythagorean hK]; exact le_add_of_nonneg_right (sq_nonneg _)

/-- Unique existence of the minimum-Frobenius-norm EDMD least-squares minimizer `Y' * Y.pinv`. -/
theorem existsUnique_edmdMatrix_min_norm {n m : Type*} [Fintype n] [Fintype m]
    (Y Y' : Matrix n m ℝ) :
    ∃! K : Matrix n n ℝ, (∀ K' : Matrix n n ℝ, ‖Y' - K * Y‖ ≤ ‖Y' - K' * Y‖) ∧
      ∀ K' : Matrix n n ℝ, (∀ K'' : Matrix n n ℝ, ‖Y' - K' * Y‖ ≤ ‖Y' - K'' * Y‖) →
        ‖K‖ ≤ ‖K'‖ := by
  refine ⟨edmdMatrix Y Y', ⟨edmdMatrix_frobenius_le Y Y', fun _ hK' ↦
    edmdMatrix_frobenius_norm_le hK'⟩, fun K ⟨hK_ls, hK_min⟩ ↦ ?_⟩
  have hnorm : ‖K‖ = ‖edmdMatrix Y Y'‖ := le_antisymm
    (hK_min (edmdMatrix Y Y') (edmdMatrix_frobenius_le Y Y')) (edmdMatrix_frobenius_norm_le hK_ls)
  have hpyth := edmdMatrix_min_norm_pythagorean hK_ls; rw [hnorm] at hpyth
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

/-- When `Y.vecMul` is injective, `K` minimizes `‖Y' - K * Y‖_F` iff `K = edmdMatrix Y Y'`. -/
theorem edmdMatrix_eq_of_vecMul_injective {n m : Type*} [Fintype n] [Fintype m]
    {Y : Matrix n m ℝ} (hY : Function.Injective Y.vecMul) (Y' : Matrix n m ℝ) (K : Matrix n n ℝ) :
    (∀ K' : Matrix n n ℝ, ‖Y' - K * Y‖ ≤ ‖Y' - K' * Y‖) ↔ K = edmdMatrix Y Y' := by
  have hYt : Function.Injective Yᵀ.mulVec := fun u v huv ↦ hY <| by
    simpa only [← mulVec_transpose] using huv
  refine ⟨fun hK ↦ ?_, fun hK ↦ hK ▸ edmdMatrix_frobenius_le Y Y'⟩
  have hKt := (isMatrixLeastSquaresSol_iff_eq_pinv_mul_of_mulVec_injective hYt).mp fun N ↦ by
    rw [← frobenius_norm_sub_mul_eq_transpose Y Y' K, ← transpose_transpose N,
      ← frobenius_norm_sub_mul_eq_transpose Y Y' Nᵀ]; exact hK Nᵀ
  rw [← edmdMatrix_transpose] at hKt; exact transpose_inj.mp hKt

/-- Unique existence of the EDMD least-squares minimizer under full row rank
(`Function.Injective Y.vecMul`). -/
theorem existsUnique_edmdMatrix_of_vecMul_injective {n m : Type*} [Fintype n] [Fintype m]
    {Y : Matrix n m ℝ} (hY : Function.Injective Y.vecMul) (Y' : Matrix n m ℝ) :
    ∃! K : Matrix n n ℝ, ∀ K' : Matrix n n ℝ, ‖Y' - K * Y‖ ≤ ‖Y' - K' * Y‖ :=
  ⟨edmdMatrix Y Y', edmdMatrix_frobenius_le Y Y',
    fun _ hK ↦ (edmdMatrix_eq_of_vecMul_injective hY Y' _).mp hK⟩

/-- Closed-form normal-equation inverse expression `edmdMatrix Y Y' = Y' * Yᵀ * (Y * Yᵀ)⁻¹` when
`Y.vecMul` is injective. -/
theorem edmdMatrix_eq_mul_transpose_inv_of_vecMul_injective {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] {Y : Matrix n m ℝ} (hY : Function.Injective Y.vecMul) (Y' : Matrix n m ℝ) :
    edmdMatrix Y Y' = Y' * Yᵀ * (Y * Yᵀ)⁻¹ := by
  rw [edmdMatrix_def, pinv_eq_of_vecMul_injective hY, conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_assoc]

/-- **Sketched EDMD residual bound**: compressing columns on the right by `R : Matrix m s ℝ`. -/
theorem frobenius_norm_sketched_edmd_le {n m s : Type*} [Fintype n] [Fintype m] [Fintype s]
    [DecidableEq n] [DecidableEq m] {Y Y' : Matrix n m ℝ} {U : Matrix m n ℝ} {H : Matrix n n ℝ}
    (hU : U.IsUnitaryCols) (hH : IsUnit H) (hYUH : Yᵀ = U * H)
    (R : Matrix m s ℝ) (hσ : 0 < (Rᵀ * U).minSingularValue) {K_hat : Matrix n n ℝ}
    (hK_hat : ∀ K : Matrix n n ℝ, ‖Y' * R - K_hat * (Y * R)‖ ≤ ‖Y' * R - K * (Y * R)‖) :
    ‖Y' - K_hat * Y‖ ≤
      (‖Rᵀ.toEuclideanLin.toContinuousLinearMap‖ / (Rᵀ * U).minSingularValue) *
        ‖Y' - edmdMatrix Y Y' * Y‖ := by
  have hnorm_rw (A : Matrix n n ℝ) :
      ‖(Rᵀ * Yᵀ) * Aᵀ - Rᵀ * Y'ᵀ‖ = ‖Y' * R - A * (Y * R)‖ := by
    calc ‖(Rᵀ * Yᵀ) * Aᵀ - Rᵀ * Y'ᵀ‖
        = ‖(A * (Y * R) - Y' * R)ᵀ‖ := by
            rw [transpose_sub, transpose_mul, transpose_mul, transpose_mul, Matrix.mul_assoc]
      _ = ‖(A * (Y * R) - Y' * R)ᴴ‖ := by rw [conjTranspose_eq_transpose_of_trivial]
      _ = ‖Y' * R - A * (Y * R)‖ := by rw [frobenius_norm_conjTranspose, norm_sub_rev]
  have hK_sk : (Rᵀ * Yᵀ).IsMatrixLeastSquaresSol (Rᵀ * Y'ᵀ) K_hatᵀ := fun N ↦ by
    have hN := hnorm_rw Nᵀ; rw [transpose_transpose] at hN; rw [hnorm_rw K_hat, hN]; exact hK_hat Nᵀ
  have hbound := frobenius_norm_sketchedMatrixLeastSquares_sub_le_div_minSingularValue
    hU hH hYUH Rᵀ Y'ᵀ hσ (isMatrixLeastSquaresSol_transpose_edmdMatrix Y Y') hK_sk
  simpa only [← frobenius_norm_sub_mul_eq_transpose] using hbound

/-- Squared Frobenius residual identity connecting `‖snapshotY' - K * snapshotY‖_F ^ 2` to
one-step continuous flow defects. -/
theorem edmd_snapshot_residual_sq_eq (β γ μ ω : ℝ) {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (Δt : ℝ) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (K : Matrix (Fin N) (Fin N) ℝ) :
    ‖snapshotY' β γ μ ω ψ Δt M x₀ - K * snapshotY β γ μ ω ψ Δt M x₀‖ ^ 2 =
      ∑ k : Fin M,
        ‖ψ (flowMap β γ μ ω ((((k : ℕ) : ℝ) + 1) * Δt) x₀) -
          K.toEuclideanLin (ψ (flowMap β γ μ ω (((k : ℕ) : ℝ) * Δt) x₀))‖ ^ 2 := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    seq_snapshot_residual_sq_eq (fun n ↦ flowMap β γ μ ω ((n : ℝ) * Δt) x₀) ψ
      (snapshotY β γ μ ω ψ Δt M x₀) (snapshotY' β γ μ ω ψ Δt M x₀)
      (snapshotY_col β γ μ ω ψ Δt M x₀)
      (fun k ↦ by simpa only [Nat.cast_add, Nat.cast_one] using snapshotY'_col β γ μ ω ψ Δt M x₀ k)
      K

/-- Squared Frobenius residual identity connecting `‖nsfdSnapshotY' - K * nsfdSnapshotY‖_F ^ 2` to
one-step NSFD defects. -/
theorem nsfd_edmd_snapshot_residual_sq_eq (β γ μ ω φ : ℝ) {N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) (M : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (K : Matrix (Fin N) (Fin N) ℝ) :
    ‖nsfdSnapshotY' β γ μ ω φ ψ M x₀ - K * nsfdSnapshotY β γ μ ω φ ψ M x₀‖ ^ 2 =
      ∑ k : Fin M,
        ‖ψ (nsfdTrajectory β γ μ ω φ x₀ ((k : ℕ) + 1)) -
          K.toEuclideanLin (ψ (nsfdTrajectory β γ μ ω φ x₀ k))‖ ^ 2 :=
  seq_snapshot_residual_sq_eq (nsfdTrajectory β γ μ ω φ x₀) ψ
    (nsfdSnapshotY β γ μ ω φ ψ M x₀) (nsfdSnapshotY' β γ μ ω φ ψ M x₀)
    (nsfdSnapshotY_col β γ μ ω φ ψ M x₀) (nsfdSnapshotY'_col β γ μ ω φ ψ M x₀) K

/-- **Multi-step EDMD forecast error bound** along the continuous SIRSD flow. -/
theorem edmd_multistep_error_le (β γ μ ω Δt : ℝ)
    {N : ℕ} (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin 4)) (K : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) :
    ‖ψ (flowMap β γ μ ω ((m : ℝ) * Δt) x₀) - (K ^ m).toEuclideanLin (ψ x₀)‖ ≤
      ∑ j ∈ Finset.range m,
        ‖K.toEuclideanLin.toContinuousLinearMap‖ ^ (m - 1 - j) *
          ‖ψ (flowMap β γ μ ω (((j : ℝ) + 1) * Δt) x₀) -
            K.toEuclideanLin (ψ (flowMap β γ μ ω ((j : ℝ) * Δt) x₀))‖ := by
  simpa only [Nat.cast_zero, zero_mul, flowMap_zero, Nat.cast_add, Nat.cast_one] using
    multistep_telescope_error_le (fun k ↦ flowMap β γ μ ω ((k : ℝ) * Δt) x₀) ψ K m

/-- **Multi-step NSFD-EDMD forecast error bound** along `nsfdTrajectory`. -/
theorem nsfd_edmd_multistep_error_le (β γ μ ω φ : ℝ)
    {N : ℕ} (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin 4)) (K : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) :
    ‖ψ (nsfdTrajectory β γ μ ω φ x₀ m) - (K ^ m).toEuclideanLin (ψ x₀)‖ ≤
      ∑ j ∈ Finset.range m,
        ‖K.toEuclideanLin.toContinuousLinearMap‖ ^ (m - 1 - j) *
          ‖ψ (nsfdTrajectory β γ μ ω φ x₀ (j + 1)) -
            K.toEuclideanLin (ψ (nsfdTrajectory β γ μ ω φ x₀ j))‖ := by
  simpa only [nsfdTrajectory_zero] using
    multistep_telescope_error_le (nsfdTrajectory β γ μ ω φ x₀) ψ K m

/-- **Spectral Koopman eigenmode evolution**: if `ψ` spans a Koopman-invariant subspace on
`epidemicSimplex` with discrete Koopman matrix `K`, and `w` is a left eigenvector of `K` with
eigenvalue `c` (`w ᵥ* K = c • w`), then the linear observable `x ↦ dotProduct w (ψ x)` evolves
geometrically along sampled simplex trajectories as `c ^ m * dotProduct w (ψ x₀)`. -/
theorem edmd_left_eigenvector_koopman_mode {β γ μ ω Δt c : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (hΔt : 0 ≤ Δt)
    {N : ℕ} (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N))
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ epidemicSimplex)
    {K : Matrix (Fin N) (Fin N) ℝ} {w : Fin N → ℝ}
    (hinv : ∀ x ∈ epidemicSimplex, ψ (flowMap β γ μ ω Δt x) = K.toEuclideanLin (ψ x))
    (heig : w ᵥ* K = c • w) (m : ℕ) :
    dotProduct w (ψ (flowMap β γ μ ω ((m : ℝ) * Δt) x₀)) = c ^ m * dotProduct w (ψ x₀) := by
  induction m with
  | zero => simp [flowMap_zero]
  | succ m ih =>
    have htime : (((m + 1 : ℕ) : ℝ) * Δt) = Δt + (m : ℝ) * Δt := by push_cast; ring
    rw [htime, flowMap_add hβ hγ hμ hω hΔt (mul_nonneg (Nat.cast_nonneg m) hΔt) x₀,
      hinv _ (flowMap_mem_epidemicSimplex β γ μ ω ((m : ℝ) * Δt) hx₀)]
    have hdot :
        dotProduct w ⇑(K.toEuclideanLin (ψ (flowMap β γ μ ω ((m : ℝ) * Δt) x₀))) =
          c * dotProduct w (ψ (flowMap β γ μ ω ((m : ℝ) * Δt) x₀)) := by
      rw [toLpLin_apply, Matrix.dotProduct_mulVec, heig, smul_dotProduct, smul_eq_mul]
    rw [hdot, ih, pow_succ', mul_assoc]

/-- **$L^2(\mu)$ Koopman invariance-residual stability on `epidemicSimplex`** along the
continuous flow `flowOnSimplex`. -/
theorem edmd_eLpNorm_koopman_residual_le {N : ℕ}
    {μ_meas : MeasureTheory.Measure epidemicSimplex} {β γ μ ω Δt C : ℝ}
    (hpb : HasBoundedKoopmanPullback μ_meas (flowOnSimplex β γ μ ω Δt) C)
    (K : Matrix (Fin N) (Fin N) ℝ) (g φ : epidemicSimplex → EuclideanSpace ℝ (Fin N)) :
    MeasureTheory.eLpNorm
        (fun x ↦ g (flowOnSimplex β γ μ ω Δt x) - K.toEuclideanLin (g x)) 2 μ_meas ≤
      (ENNReal.ofReal C + ENNReal.ofReal ‖K.toEuclideanLin.toContinuousLinearMap‖) *
        MeasureTheory.eLpNorm (g - φ) 2 μ_meas +
      MeasureTheory.eLpNorm
        (fun x ↦ φ (flowOnSimplex β γ μ ω Δt x) - K.toEuclideanLin (φ x)) 2 μ_meas :=
  hpb.eLpNorm_koopman_residual_le K.toEuclideanLin.toContinuousLinearMap g φ

/-- **$L^2(\mu)$ Koopman invariance-residual stability** along the coupled NSFD step
`nsfdCoupledStep`. -/
theorem nsfd_edmd_eLpNorm_koopman_residual_le {N : ℕ}
    {μ_meas : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 4))} {β γ μ ω φ C : ℝ}
    (hpb : HasBoundedKoopmanPullback μ_meas (nsfdCoupledStep β γ μ ω φ) C)
    (K : Matrix (Fin N) (Fin N) ℝ)
    (g ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin N)) :
    MeasureTheory.eLpNorm
        (fun x ↦ g (nsfdCoupledStep β γ μ ω φ x) - K.toEuclideanLin (g x)) 2 μ_meas ≤
      (ENNReal.ofReal C + ENNReal.ofReal ‖K.toEuclideanLin.toContinuousLinearMap‖) *
        MeasureTheory.eLpNorm (g - ψ) 2 μ_meas +
      MeasureTheory.eLpNorm
        (fun x ↦ ψ (nsfdCoupledStep β γ μ ω φ x) - K.toEuclideanLin (ψ x)) 2 μ_meas :=
  hpb.eLpNorm_koopman_residual_le K.toEuclideanLin.toContinuousLinearMap g ψ

end SnapshotAndEDMD

/-! ## Section 4: SIRSD Jacobian, Infinitesimal Koopman Generator, and Section 6 Witnesses -/

section JacobianAndGenerator

open scoped Matrix.Norms.Frobenius

private lemma euclid4_eq_sum_single (v : EuclideanSpace ℝ (Fin 4)) :
    v = ∑ i : Fin 4, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext k; simp [Finset.sum_apply, Pi.single_apply]

/-- Explicit `4 × 4` Jacobian matrix `J(x)` of `normalizedField` at `x`. -/
noncomputable def normalizedJacobian (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -β * (x 1 / (1 - x 3)) | 0, 1 => -β * (x 0 / (1 - x 3))
    | 0, 2 => ω | 0, 3 => -β * (x 0 * x 1 / (1 - x 3) ^ 2)
    | 1, 0 => β * (x 1 / (1 - x 3)) | 1, 1 => β * (x 0 / (1 - x 3)) - (γ + μ)
    | 1, 2 => 0 | 1, 3 => β * (x 0 * x 1 / (1 - x 3) ^ 2)
    | 2, 0 => 0 | 2, 1 => γ | 2, 2 => -ω | 2, 3 => 0
    | 3, 0 => 0 | 3, 1 => μ | 3, 2 => 0 | 3, 3 => 0

/-- Defining equality for `normalizedJacobian`. -/
lemma normalizedJacobian_def (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    normalizedJacobian β γ μ ω x = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -β * (x 1 / (1 - x 3)) | 0, 1 => -β * (x 0 / (1 - x 3))
      | 0, 2 => ω | 0, 3 => -β * (x 0 * x 1 / (1 - x 3) ^ 2)
      | 1, 0 => β * (x 1 / (1 - x 3)) | 1, 1 => β * (x 0 / (1 - x 3)) - (γ + μ)
      | 1, 2 => 0 | 1, 3 => β * (x 0 * x 1 / (1 - x 3) ^ 2)
      | 2, 0 => 0 | 2, 1 => γ | 2, 2 => -ω | 2, 3 => 0
      | 3, 0 => 0 | 3, 1 => μ | 3, 2 => 0 | 3, 3 => 0 := rfl

/-- Entry evaluation for `normalizedJacobian`. -/
@[simp, grind =]
lemma normalizedJacobian_apply (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) :
    normalizedJacobian β γ μ ω x i j = match i, j with
      | 0, 0 => -β * (x 1 / (1 - x 3)) | 0, 1 => -β * (x 0 / (1 - x 3))
      | 0, 2 => ω | 0, 3 => -β * (x 0 * x 1 / (1 - x 3) ^ 2)
      | 1, 0 => β * (x 1 / (1 - x 3)) | 1, 1 => β * (x 0 / (1 - x 3)) - (γ + μ)
      | 1, 2 => 0 | 1, 3 => β * (x 0 * x 1 / (1 - x 3) ^ 2)
      | 2, 0 => 0 | 2, 1 => γ | 2, 2 => -ω | 2, 3 => 0
      | 3, 0 => 0 | 3, 1 => μ | 3, 2 => 0 | 3, 3 => 0 := rfl

/-- Every column of `normalizedJacobian` sums to zero (`∑ i, J(x)_{i,j} = 0`). -/
theorem normalizedJacobian_col_sum (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (j : Fin 4) :
    ∑ i : Fin 4, normalizedJacobian β γ μ ω x i j = 0 := by
  rw [Fin.sum_univ_four]; fin_cases j <;> simp [normalizedJacobian_apply]; ring

private lemma hasFDerivAt_coord4 (j : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt

private lemma hasFDerivAt_psi8 {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ normalizedDomain) :
    HasFDerivAt psi8
      ((x 1 / (1 - x 3)) • (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) +
       (x 0 / (1 - x 3)) • (EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) +
       (x 0 * x 1 / (1 - x 3) ^ 2) •
         (EuclideanSpace.proj (3 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) x := by
  have hden : 1 - x 3 ≠ 0 := sub_ne_zero.mpr (mem_normalizedDomain_iff.mp hx).ne'
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ 1 - y 3)
      (-(EuclideanSpace.proj (3 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) x :=
    ((hasFDerivAt_const (1 : ℝ) x).sub (hasFDerivAt_coord4 3 x)).congr_fderiv (by ext h; simp)
  have hmul := ((hasFDerivAt_coord4 0 x).mul (hasFDerivAt_coord4 1 x)).mul
    ((hasFDerivAt_inv' hden).comp x h3)
  change HasFDerivAt psi8 _ x at hmul
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  change (x 0 * x 1) • ((-ContinuousLinearMap.mulLeftRight ℝ ℝ (1 - x 3)⁻¹ (1 - x 3)⁻¹) (-h 3)) +
      (1 - x 3)⁻¹ • (x 0 * h 1 + x 1 * h 0) =
    x 1 / (1 - x 3) * h 0 + x 0 / (1 - x 3) * h 1 + x 0 * x 1 / (1 - x 3) ^ 2 * h 3
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul]
  field_simp [hden]; ring

/-- **Fréchet derivative of `normalizedField`**: on `normalizedDomain`,
`normalizedField β γ μ ω` has Fréchet derivative
`(normalizedJacobian β γ μ ω x).toEuclideanLin.toContinuousLinearMap`. -/
theorem hasFDerivAt_normalizedField (β γ μ ω : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ normalizedDomain) :
    HasFDerivAt (normalizedField β γ μ ω)
      (normalizedJacobian β γ μ ω x).toEuclideanLin.toContinuousLinearMap x := by
  let e : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.toContinuousLinearMap
  let p0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 2
  let p3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 3
  let l8 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (x 1 / (1 - x 3)) • p0 + (x 0 / (1 - x 3)) • p1 + (x 0 * x 1 / (1 - x 3) ^ 2) • p3
  let f : EuclideanSpace ℝ (Fin 4) → Fin 4 → ℝ := fun y j ↦ match j with
    | 0 => -β * psi8 y + ω * y 2 | 1 => β * psi8 y - (γ + μ) * y 1
    | 2 => γ * y 1 - ω * y 2 | 3 => μ * y 1
  have hfun : normalizedField β γ μ ω = e ∘ f := funext fun y ↦ by
    apply euclid4_ext <;>
      simp [e, f, normalizedField_apply_zero, normalizedField_apply_one,
        normalizedField_apply_two, normalizedField_apply_three, psi8_apply]
  have hf : HasFDerivAt f (ContinuousLinearMap.pi fun j : Fin 4 ↦ match j with
      | 0 => (-β) • l8 + ω • p2 | 1 => β • l8 - (γ + μ) • p1
      | 2 => γ • p1 - ω • p2 | 3 => μ • p1) x := by
    refine hasFDerivAt_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact ((hasFDerivAt_psi8 hx).const_smul (-β)).add ((hasFDerivAt_coord4 2 x).const_smul ω)
    · exact ((hasFDerivAt_psi8 hx).const_smul β).sub ((hasFDerivAt_coord4 1 x).const_smul (γ + μ))
    · exact ((hasFDerivAt_coord4 1 x).const_smul γ).sub ((hasFDerivAt_coord4 2 x).const_smul ω)
    · exact (hasFDerivAt_coord4 1 x).const_smul μ
  rw [hfun]; refine (e.hasFDerivAt.comp x hf).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun h ↦ euclid4_ext ?_ ?_ ?_ ?_ <;>
    simp [e, l8, p0, p1, p2, p3, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four,
      normalizedJacobian_apply] <;> ring

/-- Explicit `fderiv` evaluation for `normalizedField` on `normalizedDomain`. -/
theorem fderiv_normalizedField (β γ μ ω : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ normalizedDomain) :
    fderiv ℝ (normalizedField β γ μ ω) x =
      (normalizedJacobian β γ μ ω x).toEuclideanLin.toContinuousLinearMap :=
  (hasFDerivAt_normalizedField β γ μ ω hx).fderiv

/-- Directional Koopman generator `(L g)(x) = Df(x) (normalizedField β γ μ ω x)`. -/
noncomputable def koopmanGeneratorOp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (β γ μ ω : ℝ) (g : EuclideanSpace ℝ (Fin 4) → F) (x : EuclideanSpace ℝ (Fin 4)) : F :=
  fderiv ℝ g x (normalizedField β γ μ ω x)

/-- Defining equality for `koopmanGeneratorOp`. -/
lemma koopmanGeneratorOp_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (β γ μ ω : ℝ) (g : EuclideanSpace ℝ (Fin 4) → F) (x : EuclideanSpace ℝ (Fin 4)) :
    koopmanGeneratorOp β γ μ ω g x = fderiv ℝ g x (normalizedField β γ μ ω x) := rfl

/-- Coordinate basis expansion of `koopmanGeneratorOp`. -/
theorem koopmanGeneratorOp_eq_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (β γ μ ω : ℝ) (g : EuclideanSpace ℝ (Fin 4) → F) (x : EuclideanSpace ℝ (Fin 4)) :
    koopmanGeneratorOp β γ μ ω g x =
      ∑ i : Fin 4,
        normalizedField β γ μ ω x i • fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) := by
  rw [koopmanGeneratorOp_def]; conv_lhs => rw [euclid4_eq_sum_single (normalizedField β γ μ ω x)]
  simp only [map_sum, map_smul]

/-- Scalar partial-derivative expansion of `koopmanGeneratorOp`. -/
theorem koopmanGeneratorOp_eq_sum_real (β γ μ ω : ℝ) (g : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    koopmanGeneratorOp β γ μ ω g x =
      ∑ i : Fin 4,
        fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) * normalizedField β γ μ ω x i := by
  rw [koopmanGeneratorOp_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Additivity of `koopmanGeneratorOp` at differentiable points. -/
theorem koopmanGeneratorOp_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (β γ μ ω : ℝ) {f g : EuclideanSpace ℝ (Fin 4) → F} {x : EuclideanSpace ℝ (Fin 4)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    koopmanGeneratorOp β γ μ ω (f + g) x =
      koopmanGeneratorOp β γ μ ω f x + koopmanGeneratorOp β γ μ ω g x := by
  simp only [koopmanGeneratorOp_def, fderiv_add hf hg, add_apply]

/-- Homogeneous scaling of `koopmanGeneratorOp` at differentiable points. -/
theorem koopmanGeneratorOp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (β γ μ ω c : ℝ) {g : EuclideanSpace ℝ (Fin 4) → F} {x : EuclideanSpace ℝ (Fin 4)}
    (hg : DifferentiableAt ℝ g x) :
    koopmanGeneratorOp β γ μ ω (c • g) x = c • koopmanGeneratorOp β γ μ ω g x := by
  simp only [koopmanGeneratorOp_def, fderiv_const_smul hg, smul_apply]

/-- Leibniz rule for `koopmanGeneratorOp` on scalar observables. -/
theorem koopmanGeneratorOp_mul (β γ μ ω : ℝ) {f g : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    koopmanGeneratorOp β γ μ ω (f * g) x =
      koopmanGeneratorOp β γ μ ω f x * g x + f x * koopmanGeneratorOp β γ μ ω g x := by
  simp only [koopmanGeneratorOp_def, fderiv_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

/-- **Infinitesimal Koopman generator along `flowOnSimplex`** for every observable
differentiable on `epidemicSimplex`. -/
theorem hasKoopmanGenerator_flowOnSimplex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {β γ μ ω : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω)
    {g : EuclideanSpace ℝ (Fin 4) → F} (hg : ∀ x ∈ epidemicSimplex, DifferentiableAt ℝ g x) :
    HasKoopmanGenerator (flowOnSimplex β γ μ ω)
      (fun x : epidemicSimplex ↦ g x.1)
      (fun x : epidemicSimplex ↦ koopmanGeneratorOp β γ μ ω g x.1) := by
  rw [hasKoopmanGenerator_iff]; intro x
  have hflow : HasDerivWithinAt (fun t : ℝ ↦ flowMap β γ μ ω t x.1)
      (normalizedField β γ μ ω x.1) (Ici (0 : ℝ)) 0 := by
    simpa only [flowMap_zero] using hasDerivWithinAt_flowMap hβ hγ hμ hω le_rfl x.2
  have hg' : HasFDerivAt g (fderiv ℝ g x.1) (flowMap β γ μ ω 0 x.1) := by
    rw [flowMap_zero]; exact (hg x.1 x.2).hasFDerivAt
  simpa only [coe_flowOnSimplex, flowMap_zero, koopmanGeneratorOp_def, Function.comp_def] using
    hg'.comp_hasDerivWithinAt (0 : ℝ) hflow

/-- Infinitesimal Koopman generator along `flowOnSimplex` for `C^∞` observables on
`normalizedDomain`. -/
theorem hasKoopmanGenerator_flowOnSimplex_of_contDiffOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {β γ μ ω : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω)
    {g : EuclideanSpace ℝ (Fin 4) → F} (hg : ContDiffOn ℝ ⊤ g normalizedDomain) :
    HasKoopmanGenerator (flowOnSimplex β γ μ ω)
      (fun x : epidemicSimplex ↦ g x.1)
      (fun x : epidemicSimplex ↦ koopmanGeneratorOp β γ μ ω g x.1) :=
  hasKoopmanGenerator_flowOnSimplex hβ hγ hμ hω fun _ hx ↦
    (hg.contDiffAt (isOpen_normalizedDomain.mem_nhds
      (epidemicSimplex_subset_normalizedDomain hx))).differentiableAt (by simp)

private lemma koopmanGeneratorOp_coord (β γ μ ω : ℝ) (j : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) :
    koopmanGeneratorOp β γ μ ω (fun y ↦ y j) x = normalizedField β γ μ ω x j := by
  rw [koopmanGeneratorOp_def, (hasFDerivAt_coord4 j x).fderiv]; rfl

/-- Explicit generator action on `psi1`. -/
theorem koopmanGeneratorOp_psi1 (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    koopmanGeneratorOp β γ μ ω psi1 x = -β * psi8 x + ω * psi3 x := by
  change koopmanGeneratorOp β γ μ ω (fun y ↦ y 0) x = _
  rw [koopmanGeneratorOp_coord, normalizedField_apply_zero]; rfl

/-- Explicit generator action on `psi2`. -/
theorem koopmanGeneratorOp_psi2 (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    koopmanGeneratorOp β γ μ ω psi2 x = β * psi8 x - (γ + μ) * psi2 x := by
  change koopmanGeneratorOp β γ μ ω (fun y ↦ y 1) x = _
  rw [koopmanGeneratorOp_coord, normalizedField_apply_one]; rfl

/-- Explicit generator action on `psi3`. -/
theorem koopmanGeneratorOp_psi3 (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    koopmanGeneratorOp β γ μ ω psi3 x = γ * psi2 x - ω * psi3 x := by
  change koopmanGeneratorOp β γ μ ω (fun y ↦ y 2) x = _
  rw [koopmanGeneratorOp_coord, normalizedField_apply_two]; rfl

/-- Explicit generator action on `psi4`. -/
theorem koopmanGeneratorOp_psi4 (β γ μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    koopmanGeneratorOp β γ μ ω psi4 x = μ * psi2 x := by
  change koopmanGeneratorOp β γ μ ω (fun y ↦ y 3) x = _
  rw [koopmanGeneratorOp_coord, normalizedField_apply_three]; rfl

/-- Explicit quotient-rule generator action on `psi8` on `normalizedDomain`. -/
theorem koopmanGeneratorOp_psi8 (β γ μ ω : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ normalizedDomain) :
    koopmanGeneratorOp β γ μ ω psi8 x =
      (normalizedField β γ μ ω x 0 * x 1 + x 0 * normalizedField β γ μ ω x 1) / (1 - x 3) +
        x 0 * x 1 * normalizedField β γ μ ω x 3 / (1 - x 3) ^ 2 := by
  have hden : 1 - x 3 ≠ 0 := sub_ne_zero.mpr (mem_normalizedDomain_iff.mp hx).ne'
  rw [koopmanGeneratorOp_def, (hasFDerivAt_psi8 hx).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change x 1 / (1 - x 3) * (normalizedField β γ μ ω x) 0 +
      x 0 / (1 - x 3) * (normalizedField β γ μ ω x) 1 +
      x 0 * x 1 / (1 - x 3) ^ 2 * (normalizedField β γ μ ω x) 3 = _
  field_simp [hden]

private lemma hasKoopmanGenerator_coord {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (j : Fin 4) :
    HasKoopmanGenerator (flowOnSimplex β γ μ ω)
      (fun x : epidemicSimplex ↦ x.1 j)
      (fun x : epidemicSimplex ↦ normalizedField β γ μ ω x.1 j) := by
  simpa only [koopmanGeneratorOp_coord] using
    hasKoopmanGenerator_flowOnSimplex hβ hγ hμ hω fun x _ ↦
      (hasFDerivAt_coord4 j x).differentiableAt

private lemma hasKoopmanGenerator_sq {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω)
    {g L : epidemicSimplex → ℝ} (hg : HasKoopmanGenerator (flowOnSimplex β γ μ ω) g L) :
    HasKoopmanGenerator (flowOnSimplex β γ μ ω) (fun x ↦ g x ^ 2) (fun x ↦ 2 * g x * L x) := by
  have hmul := hg.mul (isSemiflow_flowOnSimplex hβ hγ hμ hω) hg
  have hfun : g * g = fun x ↦ g x ^ 2 := funext fun x ↦ (sq (g x)).symm
  have hgen : L * g + g * L = fun x ↦ 2 * g x * L x := by
    ext x; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rwa [hfun, hgen] at hmul

/-- Infinitesimal generator relation for `psi1` along `flowOnSimplex`. -/
theorem hasKoopmanGenerator_flowOnSimplex_psi1 {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) :
    HasKoopmanGenerator (flowOnSimplex β γ μ ω) (fun x : epidemicSimplex ↦ psi1 x.1)
      (fun x : epidemicSimplex ↦ -β * psi8 x.1 + ω * psi3 x.1) :=
  hasKoopmanGenerator_coord hβ hγ hμ hω 0

/-- Infinitesimal generator relation for `psi2` along `flowOnSimplex`. -/
theorem hasKoopmanGenerator_flowOnSimplex_psi2 {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) :
    HasKoopmanGenerator (flowOnSimplex β γ μ ω) (fun x : epidemicSimplex ↦ psi2 x.1)
      (fun x : epidemicSimplex ↦ β * psi8 x.1 - (γ + μ) * psi2 x.1) :=
  hasKoopmanGenerator_coord hβ hγ hμ hω 1

/-- Infinitesimal generator relation for `psi3` along `flowOnSimplex`. -/
theorem hasKoopmanGenerator_flowOnSimplex_psi3 {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) :
    HasKoopmanGenerator (flowOnSimplex β γ μ ω) (fun x : epidemicSimplex ↦ psi3 x.1)
      (fun x : epidemicSimplex ↦ γ * psi2 x.1 - ω * psi3 x.1) :=
  hasKoopmanGenerator_coord hβ hγ hμ hω 2

/-- Infinitesimal generator relation for `psi4` along `flowOnSimplex`. -/
theorem hasKoopmanGenerator_flowOnSimplex_psi4 {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) :
    HasKoopmanGenerator (flowOnSimplex β γ μ ω) (fun x : epidemicSimplex ↦ psi4 x.1)
      (fun x : epidemicSimplex ↦ μ * psi2 x.1) :=
  hasKoopmanGenerator_coord hβ hγ hμ hω 3

/-- Infinitesimal generator relation for `psi8` along `flowOnSimplex`. -/
theorem hasKoopmanGenerator_flowOnSimplex_psi8 {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) :
    HasKoopmanGenerator (flowOnSimplex β γ μ ω) (fun x : epidemicSimplex ↦ psi8 x.1)
      (fun x : epidemicSimplex ↦ koopmanGeneratorOp β γ μ ω psi8 x.1) :=
  hasKoopmanGenerator_flowOnSimplex_of_contDiffOn hβ hγ hμ hω contDiffOn_psi8

/-- Infinitesimal generator relation for `psi5` along `flowOnSimplex`. -/
theorem hasKoopmanGenerator_flowOnSimplex_psi5 {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) :
    HasKoopmanGenerator (flowOnSimplex β γ μ ω) (fun x : epidemicSimplex ↦ psi5 x.1)
      (fun x : epidemicSimplex ↦ (-β * psi8 x.1 + ω * psi3 x.1) * psi2 x.1 +
        psi1 x.1 * (β * psi8 x.1 - (γ + μ) * psi2 x.1)) :=
  (hasKoopmanGenerator_flowOnSimplex_psi1 hβ hγ hμ hω).mul (isSemiflow_flowOnSimplex hβ hγ hμ hω)
    (hasKoopmanGenerator_flowOnSimplex_psi2 hβ hγ hμ hω)

/-- Infinitesimal generator relation for `psi6` along `flowOnSimplex`. -/
theorem hasKoopmanGenerator_flowOnSimplex_psi6 {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) :
    HasKoopmanGenerator (flowOnSimplex β γ μ ω) (fun x : epidemicSimplex ↦ psi6 x.1)
      (fun x : epidemicSimplex ↦ (-β * psi8 x.1 + ω * psi3 x.1) * psi3 x.1 +
        psi1 x.1 * (γ * psi2 x.1 - ω * psi3 x.1)) :=
  (hasKoopmanGenerator_flowOnSimplex_psi1 hβ hγ hμ hω).mul (isSemiflow_flowOnSimplex hβ hγ hμ hω)
    (hasKoopmanGenerator_flowOnSimplex_psi3 hβ hγ hμ hω)

/-- Infinitesimal generator relation for `psi7` along `flowOnSimplex`. -/
theorem hasKoopmanGenerator_flowOnSimplex_psi7 {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) :
    HasKoopmanGenerator (flowOnSimplex β γ μ ω) (fun x : epidemicSimplex ↦ psi7 x.1)
      (fun x : epidemicSimplex ↦ (β * psi8 x.1 - (γ + μ) * psi2 x.1) * psi3 x.1 +
        psi2 x.1 * (γ * psi2 x.1 - ω * psi3 x.1)) :=
  (hasKoopmanGenerator_flowOnSimplex_psi2 hβ hγ hμ hω).mul (isSemiflow_flowOnSimplex hβ hγ hμ hω)
    (hasKoopmanGenerator_flowOnSimplex_psi3 hβ hγ hμ hω)

/-- Infinitesimal generator relation for `psi9` along `flowOnSimplex`. -/
theorem hasKoopmanGenerator_flowOnSimplex_psi9 {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) :
    HasKoopmanGenerator (flowOnSimplex β γ μ ω) (fun x : epidemicSimplex ↦ psi9 x.1)
      (fun x : epidemicSimplex ↦ 2 * psi1 x.1 * (-β * psi8 x.1 + ω * psi3 x.1)) :=
  hasKoopmanGenerator_sq hβ hγ hμ hω (hasKoopmanGenerator_flowOnSimplex_psi1 hβ hγ hμ hω)

/-- Infinitesimal generator relation for `psi10` along `flowOnSimplex`. -/
theorem hasKoopmanGenerator_flowOnSimplex_psi10 {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) :
    HasKoopmanGenerator (flowOnSimplex β γ μ ω) (fun x : epidemicSimplex ↦ psi10 x.1)
      (fun x : epidemicSimplex ↦ 2 * psi2 x.1 * (β * psi8 x.1 - (γ + μ) * psi2 x.1)) :=
  hasKoopmanGenerator_sq hβ hγ hμ hω (hasKoopmanGenerator_flowOnSimplex_psi2 hβ hγ hμ hω)

/-- Infinitesimal generator relation for `psi11` along `flowOnSimplex`. -/
theorem hasKoopmanGenerator_flowOnSimplex_psi11 {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) :
    HasKoopmanGenerator (flowOnSimplex β γ μ ω) (fun x : epidemicSimplex ↦ psi11 x.1)
      (fun x : epidemicSimplex ↦ 2 * psi3 x.1 * (γ * psi2 x.1 - ω * psi3 x.1)) :=
  hasKoopmanGenerator_sq hβ hγ hμ hω (hasKoopmanGenerator_flowOnSimplex_psi3 hβ hγ hμ hω)

/-- Infinitesimal generator relation for `psi12` along `flowOnSimplex`. -/
theorem hasKoopmanGenerator_flowOnSimplex_psi12 {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) :
    HasKoopmanGenerator (flowOnSimplex β γ μ ω) (fun x : epidemicSimplex ↦ psi12 x.1)
      (fun x : epidemicSimplex ↦ 2 * psi4 x.1 * (μ * psi2 x.1)) :=
  hasKoopmanGenerator_sq hβ hγ hμ hω (hasKoopmanGenerator_flowOnSimplex_psi4 hβ hγ hμ hω)

/-- Infinitesimal generator relation for `dict1` along `flowOnSimplex`. -/
theorem hasKoopmanGenerator_flowOnSimplex_dict1 {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) :
    HasKoopmanGenerator (flowOnSimplex β γ μ ω) (fun x : epidemicSimplex ↦ dict1 x.1)
      (fun x : epidemicSimplex ↦ koopmanGeneratorOp β γ μ ω dict1 x.1) :=
  hasKoopmanGenerator_flowOnSimplex_of_contDiffOn hβ hγ hμ hω contDiffOn_dict1

/-- Infinitesimal generator relation for `dict2` along `flowOnSimplex`. -/
theorem hasKoopmanGenerator_flowOnSimplex_dict2 {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) :
    HasKoopmanGenerator (flowOnSimplex β γ μ ω) (fun x : epidemicSimplex ↦ dict2 x.1)
      (fun x : epidemicSimplex ↦ koopmanGeneratorOp β γ μ ω dict2 x.1) :=
  hasKoopmanGenerator_flowOnSimplex_of_contDiffOn hβ hγ hμ hω contDiffOn_dict2

/-- **Non-invariance of `D₁` under the Koopman generator**: whenever `β ≠ 0`, `L(ψ₈)` on
`epidemicSimplex` does not lie in `span {ψ₁, ψ₂, ψ₃, ψ₄, ψ₈}`. -/
theorem koopmanGeneratorOp_psi8_not_mem_span_dict1 {β : ℝ} (hβ : β ≠ 0) (γ μ ω : ℝ) :
    (fun x : epidemicSimplex ↦ koopmanGeneratorOp β γ μ ω psi8 x.1) ∉
      Submodule.span ℝ (Set.range fun j : Fin 5 ↦ fun x : epidemicSimplex ↦ dict1 x.1 j) := by
  intro hmem
  let p0 : epidemicSimplex := ⟨simplexPoint 1 0 0 0,
    simplexPoint_mem_epidemicSimplex (by norm_num) le_rfl le_rfl le_rfl (by norm_num) (by norm_num)⟩
  let p1 : epidemicSimplex := ⟨simplexPoint 0 1 0 0,
    simplexPoint_mem_epidemicSimplex le_rfl (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)⟩
  let p2 : epidemicSimplex := ⟨simplexPoint 0 0 1 0,
    simplexPoint_mem_epidemicSimplex le_rfl le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)⟩
  let p3 : epidemicSimplex := ⟨simplexPoint 0 0 (1 / 2) (1 / 2),
    simplexPoint_mem_epidemicSimplex le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩
  let p4 : epidemicSimplex := ⟨simplexPoint (1 / 2) (1 / 2) 0 0,
    simplexPoint_mem_epidemicSimplex (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)
      (by norm_num)⟩
  have eval_pt (a b c d : ℝ) (hd1 : d < 1) :
      koopmanGeneratorOp β γ μ ω psi8 (simplexPoint a b c d) =
        ((-β * (a * b / (1 - d)) + ω * c) * b +
          a * (β * (a * b / (1 - d)) - (γ + μ) * b)) / (1 - d) +
          a * b * (μ * b) / (1 - d) ^ 2 := by
    rw [koopmanGeneratorOp_psi8 β γ μ ω (simplexPoint_mem_normalizedDomain hd1)]
    simp [normalizedField_apply_zero, normalizedField_apply_one, normalizedField_apply_three]
  have hq (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hd1 : d < 1)
      (hs : a + b + c + d = 1) :=
    @dict1_span_eval_eq _ hmem p0 p1 p2 p3 p4 rfl rfl rfl rfl rfl
      ⟨simplexPoint a b c d, simplexPoint_mem_epidemicSimplex ha hb hc hd hd1 hs⟩
  have hq1 := hq (1 / 2) (1 / 4) (1 / 4) 0 (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num)
  have hq2 := hq (1 / 4) (1 / 4) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num)
  have hq4 := hq (1 / 4) (3 / 4) 0 0 (by norm_num) (by norm_num) le_rfl le_rfl
    (by norm_num) (by norm_num)
  have h0 : koopmanGeneratorOp β γ μ ω psi8 p0.1 = 0 := by
    change koopmanGeneratorOp β γ μ ω psi8 (simplexPoint 1 0 0 0) = 0
    rw [eval_pt 1 0 0 0 (by norm_num)]; norm_num
  have h1 : koopmanGeneratorOp β γ μ ω psi8 p1.1 = 0 := by
    change koopmanGeneratorOp β γ μ ω psi8 (simplexPoint 0 1 0 0) = 0
    rw [eval_pt 0 1 0 0 (by norm_num)]; norm_num
  have h2 : koopmanGeneratorOp β γ μ ω psi8 p2.1 = 0 := by
    change koopmanGeneratorOp β γ μ ω psi8 (simplexPoint 0 0 1 0) = 0
    rw [eval_pt 0 0 1 0 (by norm_num)]; norm_num
  have h3 : koopmanGeneratorOp β γ μ ω psi8 p3.1 = 0 := by
    change koopmanGeneratorOp β γ μ ω psi8 (simplexPoint 0 0 (1 / 2) (1 / 2)) = 0
    rw [eval_pt 0 0 (1 / 2) (1 / 2) (by norm_num)]; norm_num
  have h4 : koopmanGeneratorOp β γ μ ω psi8 p4.1 = -(2 * γ + μ) / 8 := by
    change koopmanGeneratorOp β γ μ ω psi8 (simplexPoint (1 / 2) (1 / 2) 0 0) = -(2 * γ + μ) / 8
    rw [eval_pt (1 / 2) (1 / 2) 0 0 (by norm_num)]; ring
  rw [h0, h1, h2, h3, h4, eval_pt (1 / 2) (1 / 4) (1 / 4) 0 (by norm_num)] at hq1
  rw [h0, h1, h2, h3, h4, eval_pt (1 / 4) (1 / 4) (1 / 2) 0 (by norm_num)] at hq2
  rw [h0, h1, h2, h3, h4, eval_pt (1 / 4) (3 / 4) 0 0 (by norm_num)] at hq4
  simp only [dict1_apply_zero, dict1_apply_one, dict1_apply_two, dict1_apply_three,
    dict1_apply_four, psi1_apply, psi2_apply, psi3_apply, psi4_apply, psi8_apply,
    simplexPoint_apply_zero, simplexPoint_apply_one, simplexPoint_apply_two,
    simplexPoint_apply_three] at hq1 hq2 hq4
  norm_num at hq1 hq2 hq4; exact hβ (by linarith)

/-! ### Non-Vacuity Witnesses (Table 1 Regimes and Disease-Free Equilibrium) -/

/-- Disease-free equilibrium state `(1, 0, 0, 0)` in `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def diseaseFreeState : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun j : Fin 4 ↦ match j with | 0 => 1 | _ => 0

/-- Defining equality for `diseaseFreeState`. -/
lemma diseaseFreeState_def :
    diseaseFreeState = WithLp.toLp 2 fun j : Fin 4 ↦ match j with | 0 => (1 : ℝ) | _ => 0 := rfl

@[simp, grind =] lemma diseaseFreeState_apply_zero : diseaseFreeState 0 = 1 := rfl
@[simp, grind =] lemma diseaseFreeState_apply_one : diseaseFreeState 1 = 0 := rfl
@[simp, grind =] lemma diseaseFreeState_apply_two : diseaseFreeState 2 = 0 := rfl
@[simp, grind =] lemma diseaseFreeState_apply_three : diseaseFreeState 3 = 0 := rfl

/-- `diseaseFreeState` belongs to `epidemicSimplex`. -/
lemma diseaseFreeState_mem_epidemicSimplex : diseaseFreeState ∈ epidemicSimplex :=
  diseaseFreeInit_mem_epidemicSimplex

/-- Disease-free equilibrium bundled as an inhabitant of `epidemicSimplex`. -/
noncomputable def diseaseFreeSimplexState : epidemicSimplex :=
  ⟨diseaseFreeState, diseaseFreeState_mem_epidemicSimplex⟩

/-- `normalizedField` vanishes at `diseaseFreeState`. -/
theorem normalizedField_diseaseFreeState (β γ μ ω : ℝ) :
    normalizedField β γ μ ω diseaseFreeState = 0 := by
  apply euclid4_ext
  · rw [normalizedField_apply_zero]; simp
  · rw [normalizedField_apply_one]; simp
  · rw [normalizedField_apply_two]; simp
  · rw [normalizedField_apply_three]; simp

/-- Exact Jacobian linearization matrix at the disease-free equilibrium `(1, 0, 0, 0)`, displaying
the threshold growth entry `β - (γ + μ)` and waning-immunity rate `-ω`. -/
theorem normalizedJacobian_diseaseFreeState (β γ μ ω : ℝ) :
    normalizedJacobian β γ μ ω diseaseFreeState =
      Matrix.of fun i j ↦ match i, j with
        | 0, 1 => -β | 0, 2 => ω
        | 1, 1 => β - (γ + μ)
        | 2, 1 => γ | 2, 2 => -ω
        | 3, 1 => μ
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [normalizedJacobian_apply]

/-- `diseaseFreeState` is fixed by the continuous semiflow `flowMap` for every
`t : ℝ`. -/
theorem diseaseFreeState_flowMap {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (t : ℝ) :
    flowMap β γ μ ω t diseaseFreeState = diseaseFreeState := by
  by_cases ht : 0 ≤ t
  · exact ((eqOn_flowMap_of_sol hβ hγ hμ hω diseaseFreeState_mem_epidemicSimplex rfl
      fun s _ ↦ ⟨epidemicSimplex_subset_normalizedDomain diseaseFreeState_mem_epidemicSimplex,
        (normalizedField_diseaseFreeState β γ μ ω ▸
          hasDerivAt_const s diseaseFreeState).hasDerivWithinAt⟩) ht).symm
  · exact flowMap_of_not fun h ↦ ht h.2.2.2.2.1

/-- `diseaseFreeState` is fixed by `nsfdCoupledStep` for all nonnegative parameters
and step weights `0 ≤ φ`. -/
theorem nsfdCoupledStep_diseaseFreeState (β : ℝ) {γ μ ω φ : ℝ}
    (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ) :
    nsfdCoupledStep β γ μ ω φ diseaseFreeState = diseaseFreeState := by
  have hA : 0 < 1 + φ * (γ + μ) := by linarith [mul_nonneg hφ (add_nonneg hγ hμ)]
  have hB : 0 < 1 + φ * ω := by linarith [mul_nonneg hφ hω]
  have hdet : nsfdCoupledDet β γ μ ω φ diseaseFreeState =
      (1 + φ * (γ + μ)) * (1 + φ * ω) := by
    rw [nsfdCoupledDet_def]
    simp
  have hAB : (1 + φ * (γ + μ)) * (1 + φ * ω) ≠ 0 := mul_ne_zero hA.ne' hB.ne'
  apply euclid4_ext
  · rw [nsfdCoupledStep_apply_zero, hdet]
    simp only [diseaseFreeState_apply_zero, diseaseFreeState_apply_one, diseaseFreeState_apply_two,
      mul_one, mul_zero, add_zero]
    exact div_self hAB
  · rw [nsfdCoupledStep_apply_one]
    simp
  · rw [nsfdCoupledStep_apply_two]
    simp
  · rw [nsfdCoupledStep_apply_three, nsfdCoupledStep_apply_zero, nsfdCoupledStep_apply_one,
      nsfdCoupledStep_apply_two, hdet]
    simp only [diseaseFreeState_apply_zero, diseaseFreeState_apply_one, diseaseFreeState_apply_two,
      mul_one, mul_zero, add_zero, zero_mul, div_self hAB, sub_self, zero_div]
    norm_num

/-- Global discrete stationarity of `diseaseFreeState` along `nsfdTrajectory`. -/
theorem nsfdTrajectory_diseaseFreeState (β : ℝ) {γ μ ω φ : ℝ}
    (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ) (n : ℕ) :
    nsfdTrajectory β γ μ ω φ diseaseFreeState n = diseaseFreeState := by
  induction n with
  | zero => exact nsfdTrajectory_zero β γ μ ω φ diseaseFreeState
  | succ n ih =>
    rw [nsfdTrajectory_succ, ih]
    exact nsfdCoupledStep_diseaseFreeState β hγ hμ hω hφ

/-- **COVID-19 flow, Koopman, and dictionary witness** from `standardNormInit`. -/
theorem covid19_flow_and_koopman_witness :
    IsSemiflow (flowMap (1 / 2) (2 / 25) (1 / 100) (1 / 200)) ∧
    IsSemiflow (flowOnSimplex (1 / 2) (2 / 25) (1 / 100) (1 / 200)) ∧
    HasContinuousKoopmanOrbit (flowOnSimplex (1 / 2) (2 / 25) (1 / 100) (1 / 200))
      (fun x : epidemicSimplex ↦ dict1 x.1) ∧
    HasContinuousKoopmanOrbit (flowOnSimplex (1 / 2) (2 / 25) (1 / 100) (1 / 200))
      (fun x : epidemicSimplex ↦ dict2 x.1) ∧
    HasKoopmanGenerator (flowOnSimplex (1 / 2) (2 / 25) (1 / 100) (1 / 200))
      (fun x : epidemicSimplex ↦ dict1 x.1)
      (fun x : epidemicSimplex ↦
        koopmanGeneratorOp (1 / 2) (2 / 25) (1 / 100) (1 / 200) dict1 x.1) ∧
    HasKoopmanGenerator (flowOnSimplex (1 / 2) (2 / 25) (1 / 100) (1 / 200))
      (fun x : epidemicSimplex ↦ dict2 x.1)
      (fun x : epidemicSimplex ↦
        koopmanGeneratorOp (1 / 2) (2 / 25) (1 / 100) (1 / 200) dict2 x.1) ∧
    ∀ t ∈ Ici (0 : ℝ),
      Real.exp (-(1 / 100) * t) ≤
        1 - flowMap (1 / 2) (2 / 25) (1 / 100) (1 / 200) t standardNormInit 3 ∧
      0 < flowMap (1 / 2) (2 / 25) (1 / 100) (1 / 200) t standardNormInit 0 ∧
      0 < flowMap (1 / 2) (2 / 25) (1 / 100) (1 / 200) t standardNormInit 1 ∧
      (∀ j : Fin 5,
        0 ≤ dict1 (flowMap (1 / 2) (2 / 25) (1 / 100) (1 / 200) t standardNormInit) j ∧
        dict1 (flowMap (1 / 2) (2 / 25) (1 / 100) (1 / 200) t standardNormInit) j ≤ 1) ∧
      ∀ j : Fin 12,
        0 ≤ dict2 (flowMap (1 / 2) (2 / 25) (1 / 100) (1 / 200) t standardNormInit) j ∧
        dict2 (flowMap (1 / 2) (2 / 25) (1 / 100) (1 / 200) t standardNormInit) j ≤ 1 := by
  have ⟨hβ, hγ, hμ, hω⟩ :
      (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 2 / 25 ∧ (0 : ℝ) < 1 / 100 ∧ (0 : ℝ) ≤ 1 / 200 := by norm_num
  refine ⟨isSemiflow_flowMap hβ hγ hμ hω, isSemiflow_flowOnSimplex hβ hγ hμ hω,
    hasContinuousKoopmanOrbit_flowOnSimplex_of_continuousOn _ _ _ _ contDiffOn_dict1.continuousOn,
    hasContinuousKoopmanOrbit_flowOnSimplex_of_continuousOn _ _ _ _ contDiffOn_dict2.continuousOn,
    hasKoopmanGenerator_flowOnSimplex_dict1 hβ hγ hμ hω,
    hasKoopmanGenerator_flowOnSimplex_dict2 hβ hγ hμ hω, fun t ht ↦ ?_⟩
  have hexp := one_sub_deceased_ge_exp_flowMap hβ hγ hμ hω ht standardNormInit_mem_epidemicSimplex
  rw [standardNormInit_apply_three, sub_zero, one_mul] at hexp
  have hpos := flowMap_pos_of_pos hβ hγ hμ hω ht standardNormInit_mem_epidemicSimplex
    ⟨by norm_num [standardNormInit_apply_zero], by norm_num [standardNormInit_apply_one]⟩
  have hsim := flowMap_mem_epidemicSimplex (1 / 2) (2 / 25) (1 / 100) (1 / 200) t
    standardNormInit_mem_epidemicSimplex
  exact ⟨hexp, hpos.1, hpos.2.1, dict1_coord_mem_Icc hsim, dict2_coord_mem_Icc hsim⟩

/-- **COVID-19 continuous EDMD witness**: Frobenius optimality, normal equations, and annihilator
kernel degeneracy for continuous snapshots at `M` steps. -/
theorem covid19_edmd_witness (M : ℕ) :
    let Y1 := snapshotY (1 / 2) (2 / 25) (1 / 100) (1 / 200) dict1 (1 / 10) M standardNormInit
    let Y1' := snapshotY' (1 / 2) (2 / 25) (1 / 100) (1 / 200) dict1 (1 / 10) M standardNormInit
    let Y2 := snapshotY (1 / 2) (2 / 25) (1 / 100) (1 / 200) dict2 (1 / 10) M standardNormInit
    let Y2' := snapshotY' (1 / 2) (2 / 25) (1 / 100) (1 / 200) dict2 (1 / 10) M standardNormInit
    (∀ K : Matrix (Fin 5) (Fin 5) ℝ, ‖Y1' - edmdMatrix Y1 Y1' * Y1‖ ≤ ‖Y1' - K * Y1‖) ∧
    (∀ K : Matrix (Fin 12) (Fin 12) ℝ, ‖Y2' - edmdMatrix Y2 Y2' * Y2‖ ≤ ‖Y2' - K * Y2‖) ∧
    edmdMatrix Y2 Y2' * (Y2 * Y2ᵀ) = Y2' * Y2ᵀ ∧
    dict2SimplexAnnihilator ᵥ* Y2 = 0 ∧ ¬ Function.Injective Y2.vecMul := by
  intro Y1 Y1' Y2 Y2'
  have hker := dict2_snapshotY_vecMul_not_injective (1 / 2) (2 / 25) (1 / 100) (1 / 200)
    (1 / 10) M standardNormInit_mem_epidemicSimplex
  exact ⟨edmdMatrix_frobenius_le Y1 Y1', edmdMatrix_frobenius_le Y2 Y2',
    edmdMatrix_normal_eq Y2 Y2', hker.1, hker.2⟩

/-- **General NSFD synthetic EDMD witness**: for admissible parameters and any initial simplex
state, synthetic NSFD snapshots remain bounded on `epidemicSimplex`, achieve exact Frobenius
EDMD optimality for both dictionaries, satisfy normal equations, and exhibit `dict2` rank
deficiency. -/
theorem nsfd_edmd_regime_witness {β γ μ ω φ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ epidemicSimplex) (M : ℕ) :
    let Y1 := nsfdSnapshotY β γ μ ω φ dict1 M x₀
    let Y1' := nsfdSnapshotY' β γ μ ω φ dict1 M x₀
    let Y2 := nsfdSnapshotY β γ μ ω φ dict2 M x₀
    let Y2' := nsfdSnapshotY' β γ μ ω φ dict2 M x₀
    (∀ n : ℕ, nsfdTrajectory β γ μ ω φ x₀ n ∈ epidemicSimplex ∧
      ‖dict1 (nsfdTrajectory β γ μ ω φ x₀ n)‖ ≤ Real.sqrt 5 ∧
      ‖dict2 (nsfdTrajectory β γ μ ω φ x₀ n)‖ ≤ Real.sqrt 12) ∧
    (∀ K : Matrix (Fin 5) (Fin 5) ℝ, ‖Y1' - edmdMatrix Y1 Y1' * Y1‖ ≤ ‖Y1' - K * Y1‖) ∧
    (∀ K : Matrix (Fin 12) (Fin 12) ℝ, ‖Y2' - edmdMatrix Y2 Y2' * Y2‖ ≤ ‖Y2' - K * Y2‖) ∧
    edmdMatrix Y2 Y2' * (Y2 * Y2ᵀ) = Y2' * Y2ᵀ ∧
    dict2SimplexAnnihilator ᵥ* Y2 = 0 ∧ ¬ Function.Injective Y2.vecMul := by
  intro Y1 Y1' Y2 Y2'
  have htraj : ∀ n : ℕ, nsfdTrajectory β γ μ ω φ x₀ n ∈ epidemicSimplex :=
    nsfdTrajectory_mem_epidemicSimplex hβ hγ hμ hω hφ hx₀
  have hker := dict2_nsfdSnapshotY_vecMul_not_injective hβ hγ hμ hω hφ M hx₀
  exact ⟨fun n ↦ ⟨htraj n, norm_dict1_le (htraj n), norm_dict2_le (htraj n)⟩,
    edmdMatrix_frobenius_le Y1 Y1', edmdMatrix_frobenius_le Y2 Y2',
    edmdMatrix_normal_eq Y2 Y2', hker.1, hker.2⟩

/-- **Representative epidemic regimes NSFD-EDMD witness**: instantiates
`nsfd_edmd_regime_witness` across all four benchmark parameter tuples (COVID-19, Seasonal
Influenza, Ebola, and Measles) at `φ = phiExp 0 (1 / 10)` from `standardNormInit`. -/
theorem nsfd_edmd_tab1_witness (M : ℕ) :
    let φ := phiExp 0 (1 / 10)
    let regimes : List (ℝ × ℝ × ℝ × ℝ) :=
      [(1 / 2, 2 / 25, 1 / 100, 1 / 200),
       (2 / 5, 1 / 5, 1 / 1000, 3 / 20),
       (1 / 4, 1 / 10, 7 / 20, 0),
       (3 / 2, 3 / 25, 1 / 1000, 0)]
    ∀ p ∈ regimes,
      let Y1 := nsfdSnapshotY p.1 p.2.1 p.2.2.1 p.2.2.2 φ dict1 M standardNormInit
      let Y1' := nsfdSnapshotY' p.1 p.2.1 p.2.2.1 p.2.2.2 φ dict1 M standardNormInit
      let Y2 := nsfdSnapshotY p.1 p.2.1 p.2.2.1 p.2.2.2 φ dict2 M standardNormInit
      let Y2' := nsfdSnapshotY' p.1 p.2.1 p.2.2.1 p.2.2.2 φ dict2 M standardNormInit
      (∀ n : ℕ, nsfdTrajectory p.1 p.2.1 p.2.2.1 p.2.2.2 φ standardNormInit n ∈ epidemicSimplex ∧
        ‖dict1 (nsfdTrajectory p.1 p.2.1 p.2.2.1 p.2.2.2 φ standardNormInit n)‖ ≤ Real.sqrt 5 ∧
        ‖dict2 (nsfdTrajectory p.1 p.2.1 p.2.2.1 p.2.2.2 φ standardNormInit n)‖ ≤ Real.sqrt 12) ∧
      (∀ K : Matrix (Fin 5) (Fin 5) ℝ, ‖Y1' - edmdMatrix Y1 Y1' * Y1‖ ≤ ‖Y1' - K * Y1‖) ∧
      (∀ K : Matrix (Fin 12) (Fin 12) ℝ, ‖Y2' - edmdMatrix Y2 Y2' * Y2‖ ≤ ‖Y2' - K * Y2‖) ∧
      edmdMatrix Y2 Y2' * (Y2 * Y2ᵀ) = Y2' * Y2ᵀ ∧
      dict2SimplexAnnihilator ᵥ* Y2 = 0 ∧ ¬ Function.Injective Y2.vecMul := by
  intro φ regimes p hp
  have hφ : 0 ≤ φ := by simp only [φ, phiExp_zero]; norm_num
  simp only [regimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact nsfd_edmd_regime_witness (by norm_num) (by norm_num) (by norm_num) (by norm_num) hφ
      standardNormInit_mem_epidemicSimplex M
  · exact nsfd_edmd_regime_witness (by norm_num) (by norm_num) (by norm_num) (by norm_num) hφ
      standardNormInit_mem_epidemicSimplex M
  · exact nsfd_edmd_regime_witness (by norm_num) (by norm_num) (by norm_num) le_rfl hφ
      standardNormInit_mem_epidemicSimplex M
  · exact nsfd_edmd_regime_witness (by norm_num) (by norm_num) (by norm_num) le_rfl hφ
      standardNormInit_mem_epidemicSimplex M

/-- **Disease-free equilibrium stationarity witness**: invariance under both `flowMap` and
`nsfdTrajectory`, vanishing vector field and Koopman generator, invariant Dirac $L^2$
pullback for all times `t : ℝ`, and arbitrary-measure bounded pullback at `t = 0`. -/
theorem diseaseFree_flow_and_generator_witness {β γ μ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) (t : ℝ) :
    flowMap β γ μ ω t diseaseFreeState = diseaseFreeState ∧
    flowOnSimplex β γ μ ω t diseaseFreeSimplexState = diseaseFreeSimplexState ∧
    normalizedField β γ μ ω diseaseFreeState = 0 ∧
    (∀ φ : ℝ, 0 ≤ φ → ∀ n : ℕ, nsfdTrajectory β γ μ ω φ diseaseFreeState n = diseaseFreeState) ∧
    (∀ {F : Type} (g : EuclideanSpace ℝ (Fin 4) → F),
      koopmanOp (flowMap β γ μ ω) t g diseaseFreeState = g diseaseFreeState) ∧
    (∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (g : EuclideanSpace ℝ (Fin 4) → F), koopmanGeneratorOp β γ μ ω g diseaseFreeState = 0) ∧
    HasBoundedKoopmanPullback
      (MeasureTheory.Measure.dirac diseaseFreeSimplexState) (flowOnSimplex β γ μ ω t) 1 ∧
    (∀ μ_meas : MeasureTheory.Measure epidemicSimplex,
      HasBoundedKoopmanPullback μ_meas (flowOnSimplex β γ μ ω 0) 1) := by
  have hfl := diseaseFreeState_flowMap hβ hγ hμ hω t
  have hfl_sub : flowOnSimplex β γ μ ω t diseaseFreeSimplexState = diseaseFreeSimplexState :=
    Subtype.ext hfl
  have hvf := normalizedField_diseaseFreeState β γ μ ω
  have hdirac : HasBoundedKoopmanPullback
      (MeasureTheory.Measure.dirac diseaseFreeSimplexState) (flowOnSimplex β γ μ ω t) 1 := by
    refine hasBoundedKoopmanPullback_of_map_le zero_le_one (measurable_flowOnSimplex β γ μ ω t) ?_
    rw [MeasureTheory.Measure.map_dirac' (measurable_flowOnSimplex β γ μ ω t), hfl_sub]
    simp
  refine ⟨hfl, hfl_sub, hvf, fun _ hφ n ↦ nsfdTrajectory_diseaseFreeState β hγ.le hμ.le hω hφ n,
    fun g ↦ by rw [koopmanOp_apply, hfl], fun g ↦ by rw [koopmanGeneratorOp_def, hvf, map_zero],
    hdirac, fun μ_meas ↦ ?_⟩
  have hid : flowOnSimplex β γ μ ω 0 = id := funext (flowOnSimplex_zero β γ μ ω)
  rw [hid]; exact (MeasureTheory.MeasurePreserving.id μ_meas).hasBoundedKoopmanPullback

private lemma constant_dict1_edmd_eq {M : ℕ} (hM : 1 ≤ M)
    (Y Y' : Matrix (Fin 5) (Fin M) ℝ)
    (hY : Y = Matrix.of fun (i : Fin 5) (_ : Fin M) ↦ if i = 0 then (1 : ℝ) else 0)
    (hY' : Y' = Matrix.of fun (i : Fin 5) (_ : Fin M) ↦ if i = 0 then (1 : ℝ) else 0) :
    edmdMatrix Y Y' = (Matrix.of fun i j : Fin 5 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0) ∧
    Y' - edmdMatrix Y Y' * Y = 0 := by
  let G : Matrix (Fin M) (Fin 5) ℝ :=
    Matrix.of fun (_ : Fin M) (j : Fin 5) ↦ if j = 0 then ((M : ℝ)⁻¹) else 0
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hYG : Y * G = Matrix.of fun i j : Fin 5 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0 := by
    ext i j; rw [hY]; fin_cases i <;> fin_cases j <;>
      simp [G, Matrix.mul_apply, Finset.sum_const, nsmul_eq_mul, hM_ne]
  have hGY : G * Y = Matrix.of fun _ _ : Fin M ↦ (M : ℝ)⁻¹ := by
    ext i j; rw [hY]; simp [G, Matrix.mul_apply]
  have hpinv : Y.pinv = G := by
    rw [pinv_eq_iff_isMoorePenroseInverse, isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hYG, hY]; ext i k; fin_cases i <;> simp [Matrix.mul_apply]
    · rw [hGY]; ext i j; fin_cases j <;>
        simp [G, Matrix.mul_apply, Finset.sum_const, nsmul_eq_mul, hM_ne]
    · rw [hYG]; exact IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
    · rw [hGY]; exact IsHermitian.ext fun i j ↦ by simp
  refine ⟨?_, ?_⟩
  · rw [edmdMatrix_def, hpinv, hY']; ext i j; fin_cases i <;> fin_cases j <;>
      simp [G, Matrix.mul_apply, Finset.sum_const, nsmul_eq_mul, hM_ne]
  · rw [edmdMatrix_def, hpinv, hY', hY]; ext i k
    fin_cases i <;> simp [G, Matrix.mul_apply, Finset.sum_const, nsmul_eq_mul, hM_ne]

private lemma dict1_diseaseFreeState_eq :
    dict1 diseaseFreeState = WithLp.toLp 2 fun j : Fin 5 ↦ if j = 0 then (1 : ℝ) else 0 := by
  ext j; fin_cases j <;> simp

/-- **Disease-free equilibrium continuous EDMD exactness witness**: rank-1 exact EDMD recovery
`e₁ e₁ᵀ` along the continuous flow at `diseaseFreeState`. -/
theorem diseaseFree_edmd_witness {β γ μ ω Δt : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hω : 0 ≤ ω) {M : ℕ} (hM : 1 ≤ M) :
    let Y := snapshotY β γ μ ω dict1 Δt M diseaseFreeState
    let Y' := snapshotY' β γ μ ω dict1 Δt M diseaseFreeState
    edmdMatrix Y Y' = (Matrix.of fun i j : Fin 5 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0) ∧
    Y' - edmdMatrix Y Y' * Y = 0 := by
  intro Y Y'
  refine constant_dict1_edmd_eq hM Y Y' ?_ ?_
  · ext i k
    simp [Y, snapshotY_apply, diseaseFreeState_flowMap hβ hγ hμ hω, dict1_diseaseFreeState_eq]
  · ext i k
    simp [Y', snapshotY'_apply, diseaseFreeState_flowMap hβ hγ hμ hω, dict1_diseaseFreeState_eq]

/-- **Disease-free equilibrium NSFD-EDMD exactness witness**: rank-1 exact EDMD recovery
`e₁ e₁ᵀ` along the discrete NSFD trajectory at `diseaseFreeState`. -/
theorem nsfd_diseaseFree_edmd_witness (β : ℝ) {γ μ ω φ : ℝ}
    (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hω : 0 ≤ ω) (hφ : 0 ≤ φ) {M : ℕ} (hM : 1 ≤ M) :
    let Y := nsfdSnapshotY β γ μ ω φ dict1 M diseaseFreeState
    let Y' := nsfdSnapshotY' β γ μ ω φ dict1 M diseaseFreeState
    edmdMatrix Y Y' = (Matrix.of fun i j : Fin 5 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0) ∧
    Y' - edmdMatrix Y Y' * Y = 0 := by
  intro Y Y'
  refine constant_dict1_edmd_eq hM Y Y' ?_ ?_
  · ext i k
    simp [Y, nsfdSnapshotY_apply, nsfdTrajectory_diseaseFreeState β hγ hμ hω hφ,
      dict1_diseaseFreeState_eq]
  · ext i k
    simp only [Y', nsfdSnapshotY'_apply, nsfdTrajectory_succ,
      nsfdTrajectory_diseaseFreeState β hγ hμ hω hφ,
      nsfdCoupledStep_diseaseFreeState β hγ hμ hω hφ, dict1_diseaseFreeState_eq, Matrix.of_apply]

end JacobianAndGenerator

end Papers.arxiv_2508_16766
