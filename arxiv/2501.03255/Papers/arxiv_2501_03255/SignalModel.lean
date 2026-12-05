module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Mian Li, Jian-Yi Chen, Bing-Zhao Li, "A
   novel STAP algorithm via volume cross-correlation function on the Grassmann manifold",
   arXiv:2501.03255 (v1), https://arxiv.org/abs/2501.03255. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# STAP Signal Model and MVDR Space-Time Filter

This module formalizes the airborne pulse-Doppler uniform linear array (ULA) space-time adaptive
processing (STAP) signal model, sample covariance matrix (SCM), and minimum-variance
distortionless-response (MVDR / Capon) optimal space-time filter from Section 2.1 (and final
filtering stage of Algorithm 1) of `arXiv:2501.03255v1`, all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_03255.dopplerSteeringVec`,
  `Papers.arxiv_2501_03255.spatialSteeringVec`,
  `Papers.arxiv_2501_03255.spaceTimeSteeringVec`: temporal, spatial, and Kronecker-product
  space-time steering vectors, together with unit-modulus entry identities, inner-product norm
  `star v ⬝ᵥ v = M * N`, non-vanishing for `0 < M` and `0 < N`, and column-matrix Kronecker
  factorization via `Matrix.kroneckerMap` and `Matrix.replicateCol`.
* `Papers.arxiv_2501_03255.clutterSnapshot`,
  `Papers.arxiv_2501_03255.targetSnapshot`,
  `Papers.arxiv_2501_03255.snapshotH0`,
  `Papers.arxiv_2501_03255.snapshotH1`: clutter patch superposition, target echo snapshot, and
  binary hypothesis testing observations.
* `Papers.arxiv_2501_03255.sampleCovMatrix`: sample covariance matrix of `L` training snapshots,
  proved Hermitian, positive semidefinite, quadratic-form exact, and of rank at most `L`
  (establishing rank deficiency whenever `L < K`).
* `Papers.arxiv_2501_03255.stapFilterOutput`,
  `Papers.arxiv_2501_03255.filterOutputPower`,
  `Papers.arxiv_2501_03255.stapOptWeight`: STAP linear filter output, interference output power,
  and MVDR / Capon optimal weight vector, with strict denominator positivity, distortionless unit
  gain, target amplitude preservation, closed-form minimum output power, exact Pythagorean excess
  power decomposition, and unique global optimality over all distortionless weights.

## Source correspondence

* `arXiv:2501.03255v1`, Section 2.1, Eq. (1): `snapshotH0`, `snapshotH1`,
  `snapshotH1_sub_snapshotH0`.
* `arXiv:2501.03255v1`, Section 2.1, Eq. (2): `clutterSnapshot`.
* `arXiv:2501.03255v1`, Section 2.1, Eq. (3): `dopplerSteeringVec`,
  `spatialSteeringVec`, `spaceTimeSteeringVec`, `kronecker_col_doppler_spatial_eq`,
  `dotProduct_star_spaceTimeSteeringVec_self`.
* `arXiv:2501.03255v1`, Section 2.1, Eq. (4): `targetSnapshot`.
* `arXiv:2501.03255v1`, Section 2.1, Eqs. (5)–(6) and Algorithm 1 Step 8:
  `filterOutputPower`, `stapOptWeight`, `stapOptWeight_constraint`,
  `filterOutputPower_stapOptWeight`, `filterOutputPower_eq_stapOptWeight_add_excess`,
  `stapOptWeight_le_of_constraint`, `stapOptWeight_lt_of_constraint_of_ne`,
  `isUniqueGlobalMin_stapOptWeight`.
* `arXiv:2501.03255v1`, Section 2.1, Eq. (7): `sampleCovMatrix`, `isHermitian_sampleCovMatrix`,
  `posSemidef_sampleCovMatrix`, `dotProduct_sampleCovMatrix_mulVec`, `rank_sampleCovMatrix_le`,
  `rank_sampleCovMatrix_lt_of_lt`.
* `arXiv:2501.03255v1`, Section 2.1, Eq. (8) and Algorithm 1 Step 9: `stapFilterOutput`,
  `stapFilterOutput_targetSnapshot`, `stapFilterOutput_snapshotH1_sub_snapshotH0`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_03255

open Matrix
open scoped BigOperators ComplexOrder

/-! ### Steering vectors and Kronecker structure -/

/-- Temporal (Doppler) steering vector of length `M` at normalized frequency `fd`, with `m`-th
entry $\exp(i 2\pi m f_d)$. -/
def dopplerSteeringVec (M : ℕ) (fd : ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * fd))

theorem dopplerSteeringVec_def (M : ℕ) (fd : ℝ) :
    dopplerSteeringVec M fd =
      fun m : Fin M ↦ Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * fd)) :=
  rfl

@[simp, grind =]
theorem dopplerSteeringVec_apply (M : ℕ) (fd : ℝ) (m : Fin M) :
    dopplerSteeringVec M fd m = Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) * fd)) :=
  rfl

/-- Spatial steering vector of length `N` at normalized spatial frequency `fs`, with `n`-th entry
$\exp(i 2\pi n f_s)$. -/
def spatialSteeringVec (N : ℕ) (fs : ℝ) : Fin N → ℂ :=
  fun n ↦ Complex.exp (Complex.I * (2 * Real.pi * (n : ℝ) * fs))

theorem spatialSteeringVec_def (N : ℕ) (fs : ℝ) :
    spatialSteeringVec N fs =
      fun n : Fin N ↦ Complex.exp (Complex.I * (2 * Real.pi * (n : ℝ) * fs)) :=
  rfl

@[simp, grind =]
theorem spatialSteeringVec_apply (N : ℕ) (fs : ℝ) (n : Fin N) :
    spatialSteeringVec N fs n = Complex.exp (Complex.I * (2 * Real.pi * (n : ℝ) * fs)) :=
  rfl

/-- Space-time steering vector in $\mathbb{C}^{MN}$ formed by the Kronecker product of
`dopplerSteeringVec M fd` and `spatialSteeringVec N fs` along `finProdFinEquiv`. -/
def spaceTimeSteeringVec (M N : ℕ) (fd fs : ℝ) : Fin (M * N) → ℂ :=
  fun k ↦
    dopplerSteeringVec M fd (finProdFinEquiv.symm k).1 *
      spatialSteeringVec N fs (finProdFinEquiv.symm k).2

theorem spaceTimeSteeringVec_def (M N : ℕ) (fd fs : ℝ) :
    spaceTimeSteeringVec M N fd fs = fun k ↦
      dopplerSteeringVec M fd (finProdFinEquiv.symm k).1 *
        spatialSteeringVec N fs (finProdFinEquiv.symm k).2 :=
  rfl

@[simp, grind =]
theorem spaceTimeSteeringVec_apply (M N : ℕ) (fd fs : ℝ) (k : Fin (M * N)) :
    spaceTimeSteeringVec M N fd fs k =
      dopplerSteeringVec M fd (finProdFinEquiv.symm k).1 *
        spatialSteeringVec N fs (finProdFinEquiv.symm k).2 :=
  rfl

/-- Evaluation of `spaceTimeSteeringVec` on a pair index `finProdFinEquiv (m, n)`. -/
theorem spaceTimeSteeringVec_finProdFinEquiv (M N : ℕ) (fd fs : ℝ) (m : Fin M) (n : Fin N) :
    spaceTimeSteeringVec M N fd fs (finProdFinEquiv (m, n)) =
      dopplerSteeringVec M fd m * spatialSteeringVec N fs n := by
  simp [spaceTimeSteeringVec]

/-- The initial entry of `dopplerSteeringVec` equals `1`. -/
theorem dopplerSteeringVec_zero {M : ℕ} [NeZero M] (fd : ℝ) :
    dopplerSteeringVec M fd 0 = 1 := by
  simp [dopplerSteeringVec]

/-- The initial entry of `dopplerSteeringVec` for positive length `M` equals `1`. -/
theorem dopplerSteeringVec_zero_of_pos {M : ℕ} (hM : 0 < M) (fd : ℝ) :
    dopplerSteeringVec M fd ⟨0, hM⟩ = 1 := by
  simp [dopplerSteeringVec]

/-- The initial entry of `spatialSteeringVec` equals `1`. -/
theorem spatialSteeringVec_zero {N : ℕ} [NeZero N] (fs : ℝ) :
    spatialSteeringVec N fs 0 = 1 := by
  simp [spatialSteeringVec]

/-- The initial entry of `spatialSteeringVec` for positive length `N` equals `1`. -/
theorem spatialSteeringVec_zero_of_pos {N : ℕ} (hN : 0 < N) (fs : ℝ) :
    spatialSteeringVec N fs ⟨0, hN⟩ = 1 := by
  simp [spatialSteeringVec]

/-- The initial entry of `spaceTimeSteeringVec` for positive `M` and `N` equals `1`. -/
theorem spaceTimeSteeringVec_zero_of_pos {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (fd fs : ℝ) :
    spaceTimeSteeringVec M N fd fs ⟨0, Nat.mul_pos hM hN⟩ = 1 := by
  have hsymm :
      finProdFinEquiv.symm (⟨0, Nat.mul_pos hM hN⟩ : Fin (M * N)) = (⟨0, hM⟩, ⟨0, hN⟩) := by
    apply finProdFinEquiv.injective
    simp [finProdFinEquiv]
  rw [spaceTimeSteeringVec_apply, hsymm]
  simp [dopplerSteeringVec, spatialSteeringVec]

/-- The initial entry of `spaceTimeSteeringVec` equals `1`. -/
theorem spaceTimeSteeringVec_zero {M N : ℕ} [NeZero M] [NeZero N] (fd fs : ℝ) :
    spaceTimeSteeringVec M N fd fs 0 = 1 :=
  spaceTimeSteeringVec_zero_of_pos (NeZero.pos M) (NeZero.pos N) fd fs

private lemma norm_cexp_I_mul_real (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  have h : Complex.exp (Complex.I * (t : ℂ)) = (Circle.exp t : ℂ) := by
    rw [Circle.coe_exp, mul_comm]
  rw [h, Circle.norm_coe]

/-- Every entry of `dopplerSteeringVec` has unit complex modulus. -/
theorem norm_dopplerSteeringVec_apply (M : ℕ) (fd : ℝ) (m : Fin M) :
    ‖dopplerSteeringVec M fd m‖ = 1 := by
  rw [dopplerSteeringVec_apply]
  exact_mod_cast norm_cexp_I_mul_real (2 * Real.pi * (m : ℝ) * fd)

/-- Every entry of `spatialSteeringVec` has unit complex modulus. -/
theorem norm_spatialSteeringVec_apply (N : ℕ) (fs : ℝ) (n : Fin N) :
    ‖spatialSteeringVec N fs n‖ = 1 := by
  rw [spatialSteeringVec_apply]
  exact_mod_cast norm_cexp_I_mul_real (2 * Real.pi * (n : ℝ) * fs)

/-- Every entry of `spaceTimeSteeringVec` has unit complex modulus. -/
theorem norm_spaceTimeSteeringVec_apply (M N : ℕ) (fd fs : ℝ) (k : Fin (M * N)) :
    ‖spaceTimeSteeringVec M N fd fs k‖ = 1 := by
  rw [spaceTimeSteeringVec_apply, norm_mul, norm_dopplerSteeringVec_apply,
    norm_spatialSteeringVec_apply, mul_one]

private lemma star_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
    Complex.ofReal_one]

@[simp]
theorem dotProduct_star_dopplerSteeringVec_self (M : ℕ) (fd : ℝ) :
    star (dopplerSteeringVec M fd) ⬝ᵥ dopplerSteeringVec M fd = (M : ℂ) := by
  have h1 : ∀ m : Fin M, star (dopplerSteeringVec M fd m) * dopplerSteeringVec M fd m = 1 :=
    fun m ↦ star_mul_self_of_norm_eq_one (norm_dopplerSteeringVec_apply M fd m)
  calc
    star (dopplerSteeringVec M fd) ⬝ᵥ dopplerSteeringVec M fd
        = ∑ m : Fin M, star (dopplerSteeringVec M fd m) * dopplerSteeringVec M fd m := rfl
    _ = ∑ _m : Fin M, (1 : ℂ) := Finset.sum_congr rfl fun m _ ↦ h1 m
    _ = (M : ℂ) := by simp

@[simp]
theorem dotProduct_star_spatialSteeringVec_self (N : ℕ) (fs : ℝ) :
    star (spatialSteeringVec N fs) ⬝ᵥ spatialSteeringVec N fs = (N : ℂ) := by
  have h1 : ∀ n : Fin N, star (spatialSteeringVec N fs n) * spatialSteeringVec N fs n = 1 :=
    fun n ↦ star_mul_self_of_norm_eq_one (norm_spatialSteeringVec_apply N fs n)
  calc
    star (spatialSteeringVec N fs) ⬝ᵥ spatialSteeringVec N fs
        = ∑ n : Fin N, star (spatialSteeringVec N fs n) * spatialSteeringVec N fs n := rfl
    _ = ∑ _n : Fin N, (1 : ℂ) := Finset.sum_congr rfl fun n _ ↦ h1 n
    _ = (N : ℂ) := by simp

/-- Squared Euclidean norm of the space-time steering vector equals $M N$. -/
@[simp]
theorem dotProduct_star_spaceTimeSteeringVec_self (M N : ℕ) (fd fs : ℝ) :
    star (spaceTimeSteeringVec M N fd fs) ⬝ᵥ spaceTimeSteeringVec M N fd fs = (M * N : ℂ) := by
  have h1 : ∀ k : Fin (M * N),
      star (spaceTimeSteeringVec M N fd fs k) * spaceTimeSteeringVec M N fd fs k = 1 :=
    fun k ↦ star_mul_self_of_norm_eq_one (norm_spaceTimeSteeringVec_apply M N fd fs k)
  calc
    star (spaceTimeSteeringVec M N fd fs) ⬝ᵥ spaceTimeSteeringVec M N fd fs
        = ∑ k : Fin (M * N),
            star (spaceTimeSteeringVec M N fd fs k) * spaceTimeSteeringVec M N fd fs k := rfl
    _ = ∑ _k : Fin (M * N), (1 : ℂ) := Finset.sum_congr rfl fun k _ ↦ h1 k
    _ = (M * N : ℂ) := by simp

/-- When both array size `M` and pulse count `N` are positive, the space-time steering vector is
nonzero. -/
theorem spaceTimeSteeringVec_ne_zero {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (fd fs : ℝ) :
    spaceTimeSteeringVec M N fd fs ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, Nat.mul_pos hM hN⟩
  rw [spaceTimeSteeringVec_zero_of_pos hM hN] at h0
  exact one_ne_zero h0

/-- Explicit Kronecker-product factorization of the space-time steering column matrix: viewing
vectors as single-column matrices via `Matrix.replicateCol (Fin 1)`, the Kronecker product of the
Doppler and spatial steering column matrices reindexed by `finProdFinEquiv.symm` equals the
space-time steering column matrix. -/
theorem kronecker_replicateCol_doppler_spatial_eq (M N : ℕ) (fd fs : ℝ) :
    (Matrix.kroneckerMap (· * ·)
        (Matrix.replicateCol (Fin 1) (dopplerSteeringVec M fd))
        (Matrix.replicateCol (Fin 1) (spatialSteeringVec N fs))).submatrix
      finProdFinEquiv.symm (fun i : Fin 1 ↦ (i, i)) =
      Matrix.replicateCol (Fin 1) (spaceTimeSteeringVec M N fd fs) := by
  ext k j
  simp [spaceTimeSteeringVec]

/-- Equivalent Kronecker-product column-vector identity indexed by `Unit`: reindexing rows by
`finProdFinEquiv.symm` and the unique column by `fun u : Unit ↦ (u, u)` recovers the space-time
steering column matrix. -/
theorem kronecker_col_doppler_spatial_eq (M N : ℕ) (fd fs : ℝ) :
    (Matrix.kroneckerMap (· * ·)
        (Matrix.replicateCol Unit (dopplerSteeringVec M fd))
        (Matrix.replicateCol Unit (spatialSteeringVec N fs))).submatrix
      finProdFinEquiv.symm (fun u : Unit ↦ (u, u)) =
      Matrix.replicateCol Unit (spaceTimeSteeringVec M N fd fs) := by
  ext k u
  simp [spaceTimeSteeringVec]

/-- Vector-level Kronecker entry identity via `Matrix.kroneckerMap` on single-column matrices. -/
theorem kroneckerMap_doppler_spatial_submatrix_col (M N : ℕ) (fd fs : ℝ) :
    Matrix.col
      ((Matrix.kroneckerMap (· * ·)
          (Matrix.replicateCol Unit (dopplerSteeringVec M fd))
          (Matrix.replicateCol Unit (spatialSteeringVec N fs))).submatrix
        finProdFinEquiv.symm (fun u : Unit ↦ (u, u))) () =
      spaceTimeSteeringVec M N fd fs := by
  ext k
  simp [spaceTimeSteeringVec]

/-! ### Clutter superposition, target echo, and binary hypothesis snapshots -/

/-- Clutter space-time snapshot formed by superposing `Na` range ambiguities and `Nc` clutter
patches per ambiguity with complex scattering amplitudes `amp` and normalized frequencies
`fd`, `fs`. -/
def clutterSnapshot (M N Na Nc : ℕ) (amp : Fin Na → Fin Nc → ℂ)
    (fd fs : Fin Na → Fin Nc → ℝ) : Fin (M * N) → ℂ :=
  ∑ j : Fin Na, ∑ i : Fin Nc, amp j i • spaceTimeSteeringVec M N (fd j i) (fs j i)

theorem clutterSnapshot_def (M N Na Nc : ℕ) (amp : Fin Na → Fin Nc → ℂ)
    (fd fs : Fin Na → Fin Nc → ℝ) :
    clutterSnapshot M N Na Nc amp fd fs =
      ∑ j : Fin Na, ∑ i : Fin Nc, amp j i • spaceTimeSteeringVec M N (fd j i) (fs j i) :=
  rfl

@[simp, grind =]
theorem clutterSnapshot_apply (M N Na Nc : ℕ) (amp : Fin Na → Fin Nc → ℂ)
    (fd fs : Fin Na → Fin Nc → ℝ) (k : Fin (M * N)) :
    clutterSnapshot M N Na Nc amp fd fs k =
      ∑ j : Fin Na, ∑ i : Fin Nc, amp j i * spaceTimeSteeringVec M N (fd j i) (fs j i) k := by
  simp [clutterSnapshot]

/-- Target space-time echo snapshot with complex reflection amplitude `at_` and normalized target
Doppler and spatial frequencies `fdt`, `fst`. -/
def targetSnapshot (M N : ℕ) (at_ : ℂ) (fdt fst : ℝ) : Fin (M * N) → ℂ :=
  at_ • spaceTimeSteeringVec M N fdt fst

theorem targetSnapshot_def (M N : ℕ) (at_ : ℂ) (fdt fst : ℝ) :
    targetSnapshot M N at_ fdt fst = at_ • spaceTimeSteeringVec M N fdt fst :=
  rfl

@[simp, grind =]
theorem targetSnapshot_apply (M N : ℕ) (at_ : ℂ) (fdt fst : ℝ) (k : Fin (M * N)) :
    targetSnapshot M N at_ fdt fst k = at_ * spaceTimeSteeringVec M N fdt fst k :=
  rfl

/-- Null-hypothesis ($H_0$) received space-time snapshot consisting of clutter `c` plus noise
`n`. -/
def snapshotH0 {K : ℕ} (c n : Fin K → ℂ) : Fin K → ℂ :=
  c + n

theorem snapshotH0_def {K : ℕ} (c n : Fin K → ℂ) :
    snapshotH0 c n = c + n :=
  rfl

@[simp, grind =]
theorem snapshotH0_apply {K : ℕ} (c n : Fin K → ℂ) (k : Fin K) :
    snapshotH0 c n k = c k + n k :=
  rfl

/-- Alternative-hypothesis ($H_1$) received space-time snapshot consisting of target signal `s`,
clutter `c`, and noise `n`. -/
def snapshotH1 {K : ℕ} (s c n : Fin K → ℂ) : Fin K → ℂ :=
  s + c + n

theorem snapshotH1_def {K : ℕ} (s c n : Fin K → ℂ) :
    snapshotH1 s c n = s + c + n :=
  rfl

@[simp, grind =]
theorem snapshotH1_apply {K : ℕ} (s c n : Fin K → ℂ) (k : Fin K) :
    snapshotH1 s c n k = s k + c k + n k :=
  rfl

/-- Subtracting the $H_0$ clutter-plus-noise snapshot from the $H_1$ snapshot isolates the target
component `s`. -/
@[simp]
theorem snapshotH1_sub_snapshotH0 {K : ℕ} (s c n : Fin K → ℂ) :
    snapshotH1 s c n - snapshotH0 c n = s := by
  ext k
  simp [snapshotH0, snapshotH1]

/-! ### Sample covariance matrix (SCM) -/

/-- Sample covariance matrix (SCM) $\hat{\mathbf{R}} = \frac{1}{L} \sum_{l=0}^{L-1}
\mathbf{x}(l)\mathbf{x}(l)^H$ formed from `L` training snapshots `x : Fin L → Fin K → ℂ`. -/
def sampleCovMatrix {K : ℕ} (L : ℕ) (x : Fin L → Fin K → ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  ((L : ℂ)⁻¹) • ∑ l : Fin L, Matrix.vecMulVec (x l) (star (x l))

theorem sampleCovMatrix_def {K : ℕ} (L : ℕ) (x : Fin L → Fin K → ℂ) :
    sampleCovMatrix L x = ((L : ℂ)⁻¹) • ∑ l : Fin L, Matrix.vecMulVec (x l) (star (x l)) :=
  rfl

@[simp, grind =]
theorem sampleCovMatrix_apply {K : ℕ} (L : ℕ) (x : Fin L → Fin K → ℂ) (i j : Fin K) :
    sampleCovMatrix L x i j = ((L : ℂ)⁻¹) * ∑ l : Fin L, x l i * star (x l j) := by
  simp [sampleCovMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply]

@[simp]
theorem sampleCovMatrix_zero {K : ℕ} (x : Fin 0 → Fin K → ℂ) :
    sampleCovMatrix 0 x = 0 := by
  simp [sampleCovMatrix]

private lemma sampleCovMatrix_eq_real_smul {K : ℕ} (L : ℕ) (x : Fin L → Fin K → ℂ) :
    sampleCovMatrix L x = ((L : ℝ)⁻¹ : ℝ) • ∑ l : Fin L, Matrix.vecMulVec (x l) (star (x l)) := by
  ext i j
  simp [sampleCovMatrix, Complex.real_smul]

/-- The sample covariance matrix is always positive semidefinite. -/
theorem posSemidef_sampleCovMatrix {K : ℕ} (L : ℕ) (x : Fin L → Fin K → ℂ) :
    (sampleCovMatrix L x).PosSemidef := by
  rw [sampleCovMatrix_eq_real_smul]
  exact (posSemidef_sum Finset.univ fun l _ ↦ posSemidef_vecMulVec_self_star (x l)).smul
    (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) L))

/-- The sample covariance matrix is always Hermitian. -/
theorem isHermitian_sampleCovMatrix {K : ℕ} (L : ℕ) (x : Fin L → Fin K → ℂ) :
    (sampleCovMatrix L x).IsHermitian :=
  (posSemidef_sampleCovMatrix L x).isHermitian

/-- Quadratic form of the sample covariance matrix:
$\mathbf{w}^H \hat{\mathbf{R}} \mathbf{w} = \frac{1}{L} \sum_{l} |\mathbf{w}^H \mathbf{x}(l)|^2$. -/
theorem dotProduct_sampleCovMatrix_mulVec {K : ℕ} (L : ℕ) (x : Fin L → Fin K → ℂ)
    (w : Fin K → ℂ) :
    star w ⬝ᵥ (sampleCovMatrix L x *ᵥ w) =
      ((L : ℂ)⁻¹) * ∑ l : Fin L, ((‖star w ⬝ᵥ x l‖ ^ 2 : ℝ) : ℂ) := by
  rw [sampleCovMatrix, smul_mulVec, dotProduct_smul, smul_eq_mul, sum_mulVec, dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  have hstar : star (x l) ⬝ᵥ w = star (star w ⬝ᵥ x l) := by
    rw [star_dotProduct, dotProduct_comm]
  rw [hstar, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Matrix representation of the sum of outer products: $\sum_l \mathbf{x}(l)\mathbf{x}(l)^H =
X X^H$ where the columns of $X \in \mathbb{C}^{K \times L}$ are the snapshots $\mathbf{x}(l)$. -/
private lemma sum_vecMulVec_eq_mul_conjTranspose {K : ℕ} (L : ℕ) (x : Fin L → Fin K → ℂ) :
    (∑ l : Fin L, Matrix.vecMulVec (x l) (star (x l))) =
      Matrix.of (fun i l ↦ x l i) * (Matrix.of (fun i l ↦ x l i))ᴴ := by
  ext i j
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]

/-- Rank bound on the sample covariance matrix: $\mathrm{rank}(\hat{\mathbf{R}}) \le L$. -/
theorem rank_sampleCovMatrix_le {K : ℕ} (L : ℕ) (x : Fin L → Fin K → ℂ) :
    (sampleCovMatrix L x).rank ≤ L := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · rw [sampleCovMatrix, sum_vecMulVec_eq_mul_conjTranspose]
    have hinv : ((L : ℂ)⁻¹) ∈ nonZeroDivisors ℂ :=
      mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hL))
    rw [rank_smul_of_mem_nonZeroDivisors _ hinv]
    exact (rank_mul_le_left _ _).trans (rank_le_width _)

/-- Rank deficiency of the sample covariance matrix in sample-starved regimes ($L < K$):
when fewer than $K$ training snapshots are available, $\hat{\mathbf{R}}$ has rank strictly less
than $K$ and therefore cannot be invertible (nor positive definite). -/
theorem rank_sampleCovMatrix_lt_of_lt {K L : ℕ} (hLK : L < K) (x : Fin L → Fin K → ℂ) :
    (sampleCovMatrix L x).rank < K :=
  (rank_sampleCovMatrix_le L x).trans_lt hLK

/-- In the sample-starved regime $L < K$, the sample covariance matrix is singular
($\det \hat{\mathbf{R}} = 0$). -/
theorem det_sampleCovMatrix_eq_zero_of_lt {K L : ℕ} (hLK : L < K) (x : Fin L → Fin K → ℂ) :
    (sampleCovMatrix L x).det = 0 := by
  by_contra hdet
  have hrank : (sampleCovMatrix L x).rank = K := by
    simpa using rank_of_det_ne_zero hdet
  exact (rank_sampleCovMatrix_lt_of_lt hLK x).ne hrank

/-- In the sample-starved regime $L < K$, the sample covariance matrix is never positive
definite. -/
theorem not_posDef_sampleCovMatrix_of_lt {K L : ℕ} (hLK : L < K) (x : Fin L → Fin K → ℂ) :
    ¬ (sampleCovMatrix L x).PosDef := by
  intro hpd
  have hunit : IsUnit (sampleCovMatrix L x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  exact hunit.ne_zero (det_sampleCovMatrix_eq_zero_of_lt hLK x)

/-! ### MVDR / Capon STAP optimal weight vector and filter output -/

/-- Linear space-time filter output $y = \mathbf{w}^H \mathbf{x}$ on a snapshot `x` with weight
vector `w`. -/
def stapFilterOutput {K : ℕ} (w x : Fin K → ℂ) : ℂ :=
  star w ⬝ᵥ x

theorem stapFilterOutput_def {K : ℕ} (w x : Fin K → ℂ) :
    stapFilterOutput w x = star w ⬝ᵥ x :=
  rfl

@[simp, grind =]
theorem stapFilterOutput_apply {K : ℕ} (w x : Fin K → ℂ) :
    stapFilterOutput w x = star w ⬝ᵥ x :=
  rfl

/-- Output interference-plus-noise power $\mathrm{Re}(\mathbf{w}^H \mathbf{R} \mathbf{w})$ of
space-time weight vector `w` with covariance matrix `R`. (For Hermitian `R`, the quadratic form
$\mathbf{w}^H \mathbf{R} \mathbf{w}$ has zero imaginary part.) -/
def filterOutputPower {K : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) (w : Fin K → ℂ) : ℝ :=
  (star w ⬝ᵥ (R *ᵥ w)).re

theorem filterOutputPower_def {K : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) (w : Fin K → ℂ) :
    filterOutputPower R w = (star w ⬝ᵥ (R *ᵥ w)).re :=
  rfl

@[simp, grind =]
theorem filterOutputPower_zero_right {K : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) :
    filterOutputPower R 0 = 0 := by
  simp [filterOutputPower]

/-- For any Hermitian matrix `R`, the quadratic form $\mathbf{w}^H \mathbf{R} \mathbf{w}$ has
vanishing imaginary part. -/
theorem im_dotProduct_mulVec_eq_zero {K : ℕ} {R : Matrix (Fin K) (Fin K) ℂ}
    (hR : R.IsHermitian) (w : Fin K → ℂ) :
    (star w ⬝ᵥ (R *ᵥ w)).im = 0 := by
  have hself : star (star w ⬝ᵥ (R *ᵥ w)) = star w ⬝ᵥ (R *ᵥ w) :=
    hR.star_dotProduct_mulVec_comm w w
  rw [Complex.star_def, Complex.conj_eq_iff_im] at hself
  exact hself

/-- For any Hermitian matrix `R`, $\mathbf{w}^H \mathbf{R} \mathbf{w}$ equals the complex cast of
`filterOutputPower R w`. -/
theorem ofReal_filterOutputPower {K : ℕ} {R : Matrix (Fin K) (Fin K) ℂ}
    (hR : R.IsHermitian) (w : Fin K → ℂ) :
    (filterOutputPower R w : ℂ) = star w ⬝ᵥ (R *ᵥ w) := by
  apply Complex.ext
  · rfl
  · simp [im_dotProduct_mulVec_eq_zero hR w]

/-- Output power of the sample covariance matrix equals the empirical mean-square filter output
$\frac{1}{L} \sum_{l} |\mathbf{w}^H \mathbf{x}(l)|^2$. -/
theorem filterOutputPower_sampleCovMatrix {K : ℕ} (L : ℕ) (x : Fin L → Fin K → ℂ)
    (w : Fin K → ℂ) :
    filterOutputPower (sampleCovMatrix L x) w =
      ((L : ℝ)⁻¹) * ∑ l : Fin L, ‖stapFilterOutput w (x l)‖ ^ 2 := by
  rw [filterOutputPower, dotProduct_sampleCovMatrix_mulVec]
  have hcast :
      (((L : ℂ)⁻¹) * ∑ l : Fin L, ((‖star w ⬝ᵥ x l‖ ^ 2 : ℝ) : ℂ)) =
        ((((L : ℝ)⁻¹) * ∑ l : Fin L, ‖stapFilterOutput w (x l)‖ ^ 2 : ℝ) : ℂ) := by
    simp [stapFilterOutput]
  rw [hcast, Complex.ofReal_re]

/-- MVDR / Capon STAP optimal weight vector
$\mathbf{w}_{\mathrm{opt}} = \frac{\mathbf{R}^{-1}\bm{v}}{\bm{v}^H \mathbf{R}^{-1}\bm{v}}$ for
covariance matrix `R` and steering vector `v`. -/
def stapOptWeight {K : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) (v : Fin K → ℂ) : Fin K → ℂ :=
  (star v ⬝ᵥ (R⁻¹ *ᵥ v))⁻¹ • (R⁻¹ *ᵥ v)

theorem stapOptWeight_def {K : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) (v : Fin K → ℂ) :
    stapOptWeight R v = (star v ⬝ᵥ (R⁻¹ *ᵥ v))⁻¹ • (R⁻¹ *ᵥ v) :=
  rfl

@[simp, grind =]
theorem stapOptWeight_apply {K : ℕ} (R : Matrix (Fin K) (Fin K) ℂ) (v : Fin K → ℂ) (k : Fin K) :
    stapOptWeight R v k = (star v ⬝ᵥ (R⁻¹ *ᵥ v))⁻¹ * (R⁻¹ *ᵥ v) k :=
  rfl

/-- If `R` is positive definite, then its matrix inverse `R⁻¹` is also positive definite. -/
theorem posDef_inv_of_posDef {K : ℕ} {R : Matrix (Fin K) (Fin K) ℂ} (hR : R.PosDef) :
    R⁻¹.PosDef :=
  hR.inv

/-- For positive definite `R` and nonzero steering vector `v`, the MVDR denominator
$\bm{v}^H \mathbf{R}^{-1} \bm{v}$ has strictly positive real part. -/
theorem re_dotProduct_inv_mulVec_pos {K : ℕ} {R : Matrix (Fin K) (Fin K) ℂ}
    (hR : R.PosDef) {v : Fin K → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (R⁻¹ *ᵥ v)).re :=
  hR.inv.re_dotProduct_pos hv

/-- For positive definite `R`, the MVDR denominator $\bm{v}^H \mathbf{R}^{-1} \bm{v}$ has zero
imaginary part. -/
theorem im_dotProduct_inv_mulVec_eq_zero {K : ℕ} {R : Matrix (Fin K) (Fin K) ℂ}
    (hR : R.PosDef) (v : Fin K → ℂ) :
    (star v ⬝ᵥ (R⁻¹ *ᵥ v)).im = 0 :=
  im_dotProduct_mulVec_eq_zero hR.inv.isHermitian v

/-- For positive definite `R` and nonzero steering vector `v`, the MVDR denominator
$\bm{v}^H \mathbf{R}^{-1} \bm{v}$ is strictly nonzero (guarding totalized division/inversion). -/
theorem dotProduct_inv_mulVec_ne_zero {K : ℕ} {R : Matrix (Fin K) (Fin K) ℂ}
    (hR : R.PosDef) {v : Fin K → ℂ} (hv : v ≠ 0) :
    star v ⬝ᵥ (R⁻¹ *ᵥ v) ≠ 0 := by
  intro h
  have hre : (star v ⬝ᵥ (R⁻¹ *ᵥ v)).re = 0 := by simp [h]
  exact (re_dotProduct_inv_mulVec_pos hR hv).ne' hre

/-- Specialization of `dotProduct_inv_mulVec_ne_zero` to `spaceTimeSteeringVec M N fdt fst` for
positive `M` and `N`. -/
theorem dotProduct_inv_mulVec_spaceTimeSteeringVec_ne_zero {M N : ℕ}
    (hM : 0 < M) (hN : 0 < N) {R : Matrix (Fin (M * N)) (Fin (M * N)) ℂ} (hR : R.PosDef)
    (fdt fst : ℝ) :
    star (spaceTimeSteeringVec M N fdt fst) ⬝ᵥ (R⁻¹ *ᵥ spaceTimeSteeringVec M N fdt fst) ≠ 0 :=
  dotProduct_inv_mulVec_ne_zero hR (spaceTimeSteeringVec_ne_zero hM hN fdt fst)

private lemma star_dotProduct_inv_mulVec_self {K : ℕ} {R : Matrix (Fin K) (Fin K) ℂ}
    (hR : R.PosDef) (v : Fin K → ℂ) :
    star (star v ⬝ᵥ (R⁻¹ *ᵥ v)) = star v ⬝ᵥ (R⁻¹ *ᵥ v) :=
  hR.inv.isHermitian.star_dotProduct_mulVec_comm v v

private lemma mul_nonsing_inv_of_posDef {K : ℕ} {R : Matrix (Fin K) (Fin K) ℂ} (hR : R.PosDef) :
    R * R⁻¹ = 1 :=
  Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit)

/-- Distortionless unit-gain constraint: for positive definite `R` and nonzero `v`,
$\mathbf{w}_{\mathrm{opt}}^H \bm{v} = 1$. -/
theorem stapOptWeight_constraint {K : ℕ} {R : Matrix (Fin K) (Fin K) ℂ}
    (hR : R.PosDef) {v : Fin K → ℂ} (hv : v ≠ 0) :
    stapFilterOutput (stapOptWeight R v) v = 1 := by
  rw [stapFilterOutput, stapOptWeight, star_smul, smul_dotProduct, smul_eq_mul, star_inv₀,
    star_dotProduct_inv_mulVec_self hR v]
  have hsym : star (R⁻¹ *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ (R⁻¹ *ᵥ v) := by
    rw [star_mulVec, hR.inv.isHermitian.eq, ← dotProduct_mulVec]
  rw [hsym, inv_mul_cancel₀ (dotProduct_inv_mulVec_ne_zero hR hv)]

/-- Specialization of `stapOptWeight_constraint` to `spaceTimeSteeringVec M N fdt fst`. -/
theorem stapOptWeight_spaceTimeSteeringVec_constraint {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {R : Matrix (Fin (M * N)) (Fin (M * N)) ℂ} (hR : R.PosDef) (fdt fst : ℝ) :
    stapFilterOutput (stapOptWeight R (spaceTimeSteeringVec M N fdt fst))
      (spaceTimeSteeringVec M N fdt fst) = 1 :=
  stapOptWeight_constraint hR (spaceTimeSteeringVec_ne_zero hM hN fdt fst)

/-- Target amplitude preservation: applying the MVDR optimal filter to a scaled steering vector
`at_ • v` recovers `at_` without distortion. -/
theorem stapFilterOutput_stapOptWeight_smul {K : ℕ} {R : Matrix (Fin K) (Fin K) ℂ}
    (hR : R.PosDef) {v : Fin K → ℂ} (hv : v ≠ 0) (at_ : ℂ) :
    stapFilterOutput (stapOptWeight R v) (at_ • v) = at_ := by
  have hc : star (stapOptWeight R v) ⬝ᵥ v = 1 := stapOptWeight_constraint hR hv
  rw [stapFilterOutput_apply, dotProduct_smul, hc, smul_eq_mul, mul_one]

/-- Target echo amplitude preservation on `targetSnapshot`. -/
theorem stapFilterOutput_targetSnapshot {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {R : Matrix (Fin (M * N)) (Fin (M * N)) ℂ} (hR : R.PosDef) (at_ : ℂ) (fdt fst : ℝ) :
    stapFilterOutput (stapOptWeight R (spaceTimeSteeringVec M N fdt fst))
      (targetSnapshot M N at_ fdt fst) = at_ :=
  stapFilterOutput_stapOptWeight_smul hR (spaceTimeSteeringVec_ne_zero hM hN fdt fst) at_

/-- Difference between filtered outputs under $H_1$ and $H_0$ for target snapshot `at_ • v`
recovers the exact target reflection coefficient `at_`. -/
theorem stapFilterOutput_snapshotH1_sub_snapshotH0 {K : ℕ} {R : Matrix (Fin K) (Fin K) ℂ}
    (hR : R.PosDef) {v : Fin K → ℂ} (hv : v ≠ 0) (at_ : ℂ) (c n : Fin K → ℂ) :
    stapFilterOutput (stapOptWeight R v) (snapshotH1 (at_ • v) c n) -
      stapFilterOutput (stapOptWeight R v) (snapshotH0 c n) = at_ := by
  have hc : stapFilterOutput (stapOptWeight R v) (at_ • v) = at_ :=
    stapFilterOutput_stapOptWeight_smul hR hv at_
  rw [stapFilterOutput_apply, stapFilterOutput_apply, ← dotProduct_sub, snapshotH1_sub_snapshotH0]
  exact hc

private lemma mulVec_stapOptWeight {K : ℕ} {R : Matrix (Fin K) (Fin K) ℂ} (hR : R.PosDef)
    (v : Fin K → ℂ) :
    R *ᵥ stapOptWeight R v = (star v ⬝ᵥ (R⁻¹ *ᵥ v))⁻¹ • v := by
  rw [stapOptWeight, mulVec_smul, mulVec_mulVec, mul_nonsing_inv_of_posDef hR, one_mulVec]

/-- Complex quadratic form of `R` at `stapOptWeight R v` equals $(\bm{v}^H \mathbf{R}^{-1}
\bm{v})^{-1}$. -/
theorem dotProduct_stapOptWeight_mulVec {K : ℕ} {R : Matrix (Fin K) (Fin K) ℂ}
    (hR : R.PosDef) {v : Fin K → ℂ} (hv : v ≠ 0) :
    star (stapOptWeight R v) ⬝ᵥ (R *ᵥ stapOptWeight R v) = (star v ⬝ᵥ (R⁻¹ *ᵥ v))⁻¹ := by
  have hc : star (stapOptWeight R v) ⬝ᵥ v = 1 := stapOptWeight_constraint hR hv
  rw [mulVec_stapOptWeight hR v, dotProduct_smul, hc, smul_eq_mul, mul_one]

/-- Closed-form minimum output power of the MVDR optimal weight vector:
$\mathrm{Re}(\mathbf{w}_{\mathrm{opt}}^H \mathbf{R} \mathbf{w}_{\mathrm{opt}}) =
(\mathrm{Re}(\bm{v}^H \mathbf{R}^{-1}\bm{v}))^{-1}$. -/
theorem filterOutputPower_stapOptWeight {K : ℕ} {R : Matrix (Fin K) (Fin K) ℂ}
    (hR : R.PosDef) {v : Fin K → ℂ} (hv : v ≠ 0) :
    filterOutputPower R (stapOptWeight R v) = ((star v ⬝ᵥ (R⁻¹ *ᵥ v)).re)⁻¹ := by
  rw [filterOutputPower, dotProduct_stapOptWeight_mulVec hR hv]
  have hd : star v ⬝ᵥ (R⁻¹ *ᵥ v) = ((star v ⬝ᵥ (R⁻¹ *ᵥ v)).re : ℂ) :=
    (ofReal_filterOutputPower hR.inv.isHermitian v).symm
  conv_lhs => rw [hd]
  rw [← Complex.ofReal_inv, Complex.ofReal_re]

/-- Strict positivity of the optimal MVDR output power for positive definite `R` and nonzero `v`. -/
theorem filterOutputPower_stapOptWeight_pos {K : ℕ} {R : Matrix (Fin K) (Fin K) ℂ}
    (hR : R.PosDef) {v : Fin K → ℂ} (hv : v ≠ 0) :
    0 < filterOutputPower R (stapOptWeight R v) := by
  rw [filterOutputPower_stapOptWeight hR hv]
  exact inv_pos.mpr (re_dotProduct_inv_mulVec_pos hR hv)

/-- R-orthogonality of the excess weight `w - stapOptWeight R v` to `stapOptWeight R v` whenever
`w` satisfies the distortionless constraint `stapFilterOutput w v = 1`. -/
private lemma dotProduct_excess_mulVec_stapOptWeight_eq_zero {K : ℕ}
    {R : Matrix (Fin K) (Fin K) ℂ} (hR : R.PosDef) {v w : Fin K → ℂ} (hv : v ≠ 0)
    (hw : stapFilterOutput w v = 1) :
    star (w - stapOptWeight R v) ⬝ᵥ (R *ᵥ stapOptWeight R v) = 0 := by
  have h1 : star w ⬝ᵥ v = 1 := hw
  have h2 : star (stapOptWeight R v) ⬝ᵥ v = 1 := stapOptWeight_constraint hR hv
  rw [mulVec_stapOptWeight hR v, dotProduct_smul, star_sub, sub_dotProduct, h1, h2,
    sub_self, smul_zero]

/-- Exact Pythagorean output-power decomposition: for every distortionless weight `w` satisfying
$\mathbf{w}^H \bm{v} = 1$,
$\mathbf{w}^H \mathbf{R} \mathbf{w} = \mathbf{w}_{\mathrm{opt}}^H \mathbf{R}
\mathbf{w}_{\mathrm{opt}} + (\mathbf{w} - \mathbf{w}_{\mathrm{opt}})^H \mathbf{R}
(\mathbf{w} - \mathbf{w}_{\mathrm{opt}})$. -/
theorem filterOutputPower_eq_stapOptWeight_add_excess {K : ℕ}
    {R : Matrix (Fin K) (Fin K) ℂ} (hR : R.PosDef) {v w : Fin K → ℂ} (hv : v ≠ 0)
    (hw : stapFilterOutput w v = 1) :
    filterOutputPower R w =
      filterOutputPower R (stapOptWeight R v) + filterOutputPower R (w - stapOptWeight R v) := by
  set w₀ := stapOptWeight R v
  set e := w - w₀
  have hw_decomp : w = w₀ + e := by simp [e]
  have horth₁ : star e ⬝ᵥ (R *ᵥ w₀) = 0 :=
    dotProduct_excess_mulVec_stapOptWeight_eq_zero hR hv hw
  have horth₂ : star w₀ ⬝ᵥ (R *ᵥ e) = 0 := by
    rw [← hR.isHermitian.star_dotProduct_mulVec_comm e w₀, horth₁, star_zero]
  have hquad :
      star w ⬝ᵥ (R *ᵥ w) = star w₀ ⬝ᵥ (R *ᵥ w₀) + star e ⬝ᵥ (R *ᵥ e) := by
    rw [hw_decomp, star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      horth₁, horth₂, add_zero, zero_add]
  simp only [filterOutputPower]
  rw [hquad, Complex.add_re]

/-- Global optimality of `stapOptWeight R v`: every weight vector `w` satisfying the
distortionless constraint `stapFilterOutput w v = 1` has output power at least that of
`stapOptWeight R v`. -/
theorem stapOptWeight_le_of_constraint {K : ℕ} {R : Matrix (Fin K) (Fin K) ℂ}
    (hR : R.PosDef) {v w : Fin K → ℂ} (hv : v ≠ 0) (hw : stapFilterOutput w v = 1) :
    filterOutputPower R (stapOptWeight R v) ≤ filterOutputPower R w := by
  rw [filterOutputPower_eq_stapOptWeight_add_excess hR hv hw]
  have hnonneg : 0 ≤ filterOutputPower R (w - stapOptWeight R v) :=
    hR.posSemidef.re_dotProduct_nonneg (w - stapOptWeight R v)
  linarith

/-- Strict global optimality of `stapOptWeight R v`: every distortionless weight `w ≠
stapOptWeight R v` yields strictly greater output power than `stapOptWeight R v`. -/
theorem stapOptWeight_lt_of_constraint_of_ne {K : ℕ} {R : Matrix (Fin K) (Fin K) ℂ}
    (hR : R.PosDef) {v w : Fin K → ℂ} (hv : v ≠ 0) (hw : stapFilterOutput w v = 1)
    (hne : w ≠ stapOptWeight R v) :
    filterOutputPower R (stapOptWeight R v) < filterOutputPower R w := by
  rw [filterOutputPower_eq_stapOptWeight_add_excess hR hv hw]
  have hpos : 0 < filterOutputPower R (w - stapOptWeight R v) :=
    hR.re_dotProduct_pos (sub_ne_zero.mpr hne)
  linarith

/-- Unique global optimality characterization of the MVDR / Capon STAP weight vector: among all
distortionless weights `w` (`stapFilterOutput w v = 1`), `stapOptWeight R v` uniquely minimizes
`filterOutputPower R w`, with equality if and only if `w = stapOptWeight R v`. -/
theorem isUniqueGlobalMin_stapOptWeight {K : ℕ} {R : Matrix (Fin K) (Fin K) ℂ}
    (hR : R.PosDef) {v w : Fin K → ℂ} (hv : v ≠ 0) (hw : stapFilterOutput w v = 1) :
    filterOutputPower R (stapOptWeight R v) ≤ filterOutputPower R w ∧
      (filterOutputPower R w = filterOutputPower R (stapOptWeight R v) ↔
        w = stapOptWeight R v) := by
  refine ⟨stapOptWeight_le_of_constraint hR hv hw, ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  by_contra hne
  exact (stapOptWeight_lt_of_constraint_of_ne hR hv hw hne).ne' heq

/-- Specialization of unique global MVDR optimality to the space-time steering vector
`spaceTimeSteeringVec M N fdt fst` for positive `M` and `N`. -/
theorem isUniqueGlobalMin_stapOptWeight_spaceTimeSteeringVec {M N : ℕ}
    (hM : 0 < M) (hN : 0 < N) {R : Matrix (Fin (M * N)) (Fin (M * N)) ℂ} (hR : R.PosDef)
    (fdt fst : ℝ) {w : Fin (M * N) → ℂ}
    (hw : stapFilterOutput w (spaceTimeSteeringVec M N fdt fst) = 1) :
    filterOutputPower R (stapOptWeight R (spaceTimeSteeringVec M N fdt fst)) ≤
        filterOutputPower R w ∧
      (filterOutputPower R w =
          filterOutputPower R (stapOptWeight R (spaceTimeSteeringVec M N fdt fst)) ↔
        w = stapOptWeight R (spaceTimeSteeringVec M N fdt fst)) :=
  isUniqueGlobalMin_stapOptWeight hR (spaceTimeSteeringVec_ne_zero hM hN fdt fst) hw

end Papers.arxiv_2501_03255
