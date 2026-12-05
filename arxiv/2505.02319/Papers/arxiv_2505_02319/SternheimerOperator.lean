module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael F. Herbst, Bonan Sun, "Efficient
   Krylov Methods for Linear Response in Plane-Wave Electronic Structure Calculations",
   arXiv:2505.02319, https://arxiv.org/abs/2505.02319, DOI: https://doi.org/10.1137/25m1759033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Papers.arxiv_2505_02319.PlaneWaveDiscretization

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Kohn–Sham Quadrature, Minimal-Gauge Occupied Response, and Sternheimer Pseudoinverse

Formalizes the discretized Kohn–Sham electron density and real-space quadrature charge
normalization, divided-difference smearing and minimal-gauge occupied orbital responses, and the
projected Sternheimer operator together with its spectral Moore–Penrose pseudoinverse, uniqueness
in the unoccupied projector range, Krylov subspace invariance, and full-space gauge non-uniqueness
for Michael F. Herbst and Bonan Sun, *Efficient Krylov methods for linear response in plane-wave
electronic structure calculations* (`arXiv:2505.02319`, DOI: `10.1137/25m1759033`), under standard
Lean axioms.

## Main declarations

- **Discretized Kohn–Sham density & quadrature**: `discretizedDensity`,
  `discretizedDensity_nonneg`, `div_mul_sum_discretizedDensity`,
  `gridWeight_sq_mul_sum_discretizedDensity`.
- **Divided differences & minimal-gauge occupied response**: `occDividedDiff`,
  `occDividedDiff_same`, `occDividedDiff_of_ne`, `minimalGaugeWeight`,
  `minimalGaugeWeight_same_of_ne_zero`, `orbitalPertVec`, `orbitalPertInner`,
  `star_orbitalPertInner`, `orbitalEigenvalueShift`, `occupiedOrbitalResponse`,
  `smul_occupiedOrbitalResponse_inv_smul`, `occupiedProj_mulVec_occupiedOrbitalResponse`,
  `unoccupiedProj_mulVec_occupiedOrbitalResponse`.
- **Sternheimer operator, pseudoinverse, & subspace uniqueness**: `sternheimerMatrix`,
  `isHermitian_sternheimerMatrix`, `sternheimerRHS`, `occupiedSubmatrix`, `unoccupiedSubmatrix`,
  `occupiedEigenvalues`, `unoccupiedEigenvalues`, `unitaryEigenbasis_partition`,
  `sternheimerMatrix_eq_spectral`, `pinv_sternheimerMatrix_eq_spectral`,
  `sternheimerMatrix_mul_pinv`, `pinv_mul_sternheimerMatrix`,
  `l2_opNorm_pinv_sternheimerMatrix_le`, `l2_opNorm_pinv_sternheimerMatrix_eq`,
  `l2_opNorm_pinv_sternheimerMatrix_eq_of_smearingOccupation_lt`,
  `existsUnique_sternheimer_solution_in_range`, `krylovSubspace_sternheimerMatrix_le_range`,
  `sternheimerMatrix_mulVec_add_occupied`, `add_occupied_mulVec_ne_self`,
  `sternheimer_error_eq_pinv_residual`, `norm_sternheimer_error_le`,
  `sternheimer_exact_and_error_bound`, `sternheimer_fin_two_witness`.

## Source correspondence

- `maintext_arxiv.tex` (`arXiv:2505.02319`):
  - Section 2.2 (`eq:chi0`, `eq:delta_f`, `eq:fprime`, `eq:delta_phi_P`, `eq:sternheimer_equation`),
    lines 457–566.
  - Section 2.3 (`eq:discretised_KS`, `eq:sumstateschi`, `eq:dicretized_sternheimer_equation`),
    lines 730–786.
  - Section 3.2 (`eq:discretised_sternheimer`, `eq:z_bound`, `rmk:sternheimer_solution`),
    lines 1058–1118.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_02319

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

/-! ### 1. Discretized Kohn–Sham Density and Quadrature Normalization -/

section Density
variable {Ng Nb Nocc : ℕ} (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
  (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
/-- Discretized Kohn–Sham electron density `ρ_r = ∑_n f_n ‖(F⁻¹ Φ)_{r,n}‖²` on `Fin Ng`. -/
noncomputable def discretizedDensity (f : Fin Nocc → ℝ) (r : Fin Ng) : ℝ :=
  ∑ n : Fin Nocc, f n * ‖(planeWaveInverse Ωvol W Z * Φ) r n‖ ^ 2
theorem discretizedDensity_def (f : Fin Nocc → ℝ) (r : Fin Ng) : discretizedDensity Ωvol W Z Φ f r =
    ∑ n : Fin Nocc, f n * ‖(planeWaveInverse Ωvol W Z * Φ) r n‖ ^ 2 := by rfl
@[simp, grind =] theorem discretizedDensity_zero_occ (r : Fin Ng) :
    discretizedDensity Ωvol W Z Φ 0 r = 0 := by simp [discretizedDensity_def]
@[simp, grind =] theorem discretizedDensity_zero_orb (f : Fin Nocc → ℝ) (r : Fin Ng) :
    discretizedDensity Ωvol W Z (0 : Matrix (Fin Nb) (Fin Nocc) ℂ) f r = 0 := by
  simp [discretizedDensity_def]
/-- When all occupation numbers `f n` are nonnegative, `discretizedDensity` is nonnegative. -/
theorem discretizedDensity_nonneg {f : Fin Nocc → ℝ} (hf : ∀ n : Fin Nocc, 0 ≤ f n) (r : Fin Ng) :
    0 ≤ discretizedDensity Ωvol W Z Φ f r := Finset.sum_nonneg fun n _ ↦ mul_nonneg (hf n)
  (sq_nonneg _)
/-- Exact real-space quadrature total-charge identity `(Ωvol / Ng) * ∑_r ρ_r = ∑_n f_n`. -/
theorem div_mul_sum_discretizedDensity {Ωvol : ℝ} (hΩ : 0 < Ωvol) (hNg : 0 < Ng)
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    {Z : Matrix (Fin Ng) (Fin Nb) ℂ} (hZ : Z.IsUnitaryCols)
    {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols) (f : Fin Nocc → ℝ) :
    (Ωvol / (Ng : ℝ)) * ∑ r : Fin Ng, discretizedDensity Ωvol W Z Φ f r = ∑ n : Fin Nocc, f n := by
  have hgram := conjTranspose_planeWaveInverse_mul_self hΩ hW hZ hΦ
  have hcol (n : Fin Nocc) :
      ∑ r : Fin Ng, ‖(planeWaveInverse Ωvol W Z * Φ) r n‖ ^ 2 = (Ng : ℝ) / Ωvol := by
    have hnn := congr_arg Complex.re (congr_fun (congr_fun hgram n) n)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.re_sum,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at hnn; exact hnn
  have hsum : ∑ r : Fin Ng, discretizedDensity Ωvol W Z Φ f r =
      ((Ng : ℝ) / Ωvol) * ∑ n : Fin Nocc, f n := by
    simp_rw [discretizedDensity_def]; rw [Finset.sum_comm]
    calc ∑ n : Fin Nocc, ∑ r : Fin Ng, f n * ‖(planeWaveInverse Ωvol W Z * Φ) r n‖ ^ 2
        = ∑ n : Fin Nocc, f n * ((Ng : ℝ) / Ωvol) :=
          Finset.sum_congr rfl fun n _ ↦ by rw [← Finset.mul_sum, hcol n]
      _ = ((Ng : ℝ) / Ωvol) * ∑ n : Fin Nocc, f n := by rw [← Finset.sum_mul, mul_comm]
  rw [hsum, ← mul_assoc, div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hNg.ne'),
    div_self hΩ.ne', one_mul]
/-- Exact real-space quadrature total-charge identity in terms of `gridWeight Ωvol Ng ^ 2`. -/
theorem gridWeight_sq_mul_sum_discretizedDensity {Ωvol : ℝ} (hΩ : 0 < Ωvol) (hNg : 0 < Ng)
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    {Z : Matrix (Fin Ng) (Fin Nb) ℂ} (hZ : Z.IsUnitaryCols)
    {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols) (f : Fin Nocc → ℝ) :
    gridWeight Ωvol Ng ^ 2 * ∑ r : Fin Ng, discretizedDensity Ωvol W Z Φ f r =
      ∑ n : Fin Nocc, f n := by
  have hsq : gridWeight Ωvol Ng ^ 2 = Ωvol / (Ng : ℝ) := by
    rw [gridWeight_def, div_pow, Real.sq_sqrt hΩ.le, Real.sq_sqrt (Nat.cast_nonneg Ng)]
  rw [hsq, div_mul_sum_discretizedDensity hΩ hNg hW hZ hΦ f]

end Density

/-! ### 2. Divided-Difference Smearing, Minimal-Gauge Occupied Response, and Rescaling -/

section MinimalGauge
variable {Ng Nb Nocc : ℕ}

/-- Divided-difference occupation ratio `(f_n - f_m) / (ε_n - ε_m)` for `ε_n ≠ ε_m`, extended by
`fDeriv n` on degenerate pairs `ε_n = ε_m`. -/
noncomputable def occDividedDiff (f fDeriv ε : Fin Nocc → ℝ) (n m : Fin Nocc) : ℝ :=
  if ε n = ε m then fDeriv n else (f n - f m) / (ε n - ε m)
theorem occDividedDiff_def (f fDeriv ε : Fin Nocc → ℝ) (n m : Fin Nocc) :
    occDividedDiff f fDeriv ε n m =
      if ε n = ε m then fDeriv n else (f n - f m) / (ε n - ε m) := by rfl
@[simp, grind =] theorem occDividedDiff_same (f fDeriv ε : Fin Nocc → ℝ) (n : Fin Nocc) :
    occDividedDiff f fDeriv ε n n = fDeriv n := by simp [occDividedDiff_def]
/-- On degenerate orbital energies `ε n = ε m`, `occDividedDiff` evaluates to `fDeriv n`. -/
theorem occDividedDiff_of_eq (f fDeriv ε : Fin Nocc → ℝ) {n m : Fin Nocc} (h : ε n = ε m) :
    occDividedDiff f fDeriv ε n m = fDeriv n := by simp [occDividedDiff_def, h]
/-- On distinct orbital energies `ε n ≠ ε m`, `occDividedDiff` equals
`(f n - f m) / (ε n - ε m)`. -/
theorem occDividedDiff_of_ne (f fDeriv ε : Fin Nocc → ℝ) {n m : Fin Nocc} (h : ε n ≠ ε m) :
    occDividedDiff f fDeriv ε n m = (f n - f m) / (ε n - ε m) := by simp [occDividedDiff_def, h]
/-- Minimal-gauge coupling weight `(f_n² / (f_n² + f_m²)) * occDividedDiff f fDeriv ε n m`. -/
noncomputable def minimalGaugeWeight (f fDeriv ε : Fin Nocc → ℝ) (n m : Fin Nocc) : ℝ :=
  (f n ^ 2 / (f n ^ 2 + f m ^ 2)) * occDividedDiff f fDeriv ε n m
theorem minimalGaugeWeight_def (f fDeriv ε : Fin Nocc → ℝ) (n m : Fin Nocc) :
    minimalGaugeWeight f fDeriv ε n m =
      (f n ^ 2 / (f n ^ 2 + f m ^ 2)) * occDividedDiff f fDeriv ε n m := by rfl
@[simp, grind =] theorem minimalGaugeWeight_zero_occ (fDeriv ε : Fin Nocc → ℝ) (n m : Fin Nocc) :
    minimalGaugeWeight 0 fDeriv ε n m = 0 := by simp [minimalGaugeWeight_def]
/-- Along `m = n` with `f n ≠ 0`, `minimalGaugeWeight` equals `(1 / 2) * fDeriv n`. -/
theorem minimalGaugeWeight_same_of_ne_zero (f fDeriv ε : Fin Nocc → ℝ) {n : Fin Nocc}
    (hf : f n ≠ 0) : minimalGaugeWeight f fDeriv ε n n = (1 / 2) * fDeriv n := by
  have hsq : f n ^ 2 ≠ 0 := pow_ne_zero 2 hf
  rw [minimalGaugeWeight_def, occDividedDiff_same, ← two_mul,
    show f n ^ 2 / (2 * f n ^ 2) = 1 / 2 by field_simp [hsq]]

variable (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ) (Z : Matrix (Fin Ng) (Fin Nb) ℂ)

/-- Local-potential action `F (δV ⊙ (F⁻¹ φ))` in the spherical plane-wave basis. -/
noncomputable def orbitalPertVec (δV : Fin Ng → ℝ) (φ : Fin Nb → ℂ) : Fin Nb → ℂ :=
  planeWaveForward Ωvol W Z *ᵥ ((fun r ↦ (δV r : ℂ)) * (planeWaveInverse Ωvol W Z *ᵥ φ))
theorem orbitalPertVec_def (δV : Fin Ng → ℝ) (φ : Fin Nb → ℂ) : orbitalPertVec Ωvol W Z δV φ =
    planeWaveForward Ωvol W Z *ᵥ ((fun r ↦ (δV r : ℂ)) * (planeWaveInverse Ωvol W Z *ᵥ φ)) := by rfl
@[simp, grind =] theorem orbitalPertVec_zero_left (φ : Fin Nb → ℂ) :
    orbitalPertVec Ωvol W Z 0 φ = 0 := by
  rw [orbitalPertVec_def, show (fun r : Fin Ng ↦ ((0 : Fin Ng → ℝ) r : ℂ)) = 0 from
    funext fun _ ↦ Complex.ofReal_zero, zero_mul, Matrix.mulVec_zero]
@[simp, grind =] theorem orbitalPertVec_zero_right (δV : Fin Ng → ℝ) :
    orbitalPertVec Ωvol W Z δV 0 = 0 := by
  rw [orbitalPertVec_def, Matrix.mulVec_zero, mul_zero, Matrix.mulVec_zero]
/-- Additivity of `orbitalPertVec` in `δV`. -/
theorem orbitalPertVec_add_left (δV₁ δV₂ : Fin Ng → ℝ) (φ : Fin Nb → ℂ) :
    orbitalPertVec Ωvol W Z (δV₁ + δV₂) φ =
      orbitalPertVec Ωvol W Z δV₁ φ + orbitalPertVec Ωvol W Z δV₂ φ := by
  rw [orbitalPertVec_def, orbitalPertVec_def, orbitalPertVec_def, ← Matrix.mulVec_add]
  congr 1; ext r; simp [add_mul]
/-- Real-scalar homogeneity of `orbitalPertVec` in `δV`. -/
theorem orbitalPertVec_smul_left (c : ℝ) (δV : Fin Ng → ℝ) (φ : Fin Nb → ℂ) :
    orbitalPertVec Ωvol W Z (c • δV) φ = c • orbitalPertVec Ωvol W Z δV φ := by
  rw [orbitalPertVec_def, orbitalPertVec_def, ← Matrix.mulVec_smul]
  congr 1; ext r; simp [Complex.real_smul, mul_assoc]
/-- Plane-wave perturbation matrix element `⟨φ_m, F (δV ⊙ (F⁻¹ φ_n))⟩ = φ_mᴴ F (δV ⊙ (F⁻¹ φ_n))`. -/
noncomputable def orbitalPertInner (δV : Fin Ng → ℝ) (φ_m φ_n : Fin Nb → ℂ) : ℂ :=
  star φ_m ⬝ᵥ orbitalPertVec Ωvol W Z δV φ_n
theorem orbitalPertInner_def (δV : Fin Ng → ℝ) (φ_m φ_n : Fin Nb → ℂ) :
    orbitalPertInner Ωvol W Z δV φ_m φ_n = star φ_m ⬝ᵥ orbitalPertVec Ωvol W Z δV φ_n := by rfl
@[simp, grind =] theorem orbitalPertInner_zero_pot (φ_m φ_n : Fin Nb → ℂ) :
    orbitalPertInner Ωvol W Z 0 φ_m φ_n = 0 := by simp [orbitalPertInner_def]
/-- Additivity of `orbitalPertInner` in `δV`. -/
theorem orbitalPertInner_add_pot (δV₁ δV₂ : Fin Ng → ℝ) (φ_m φ_n : Fin Nb → ℂ) :
    orbitalPertInner Ωvol W Z (δV₁ + δV₂) φ_m φ_n =
      orbitalPertInner Ωvol W Z δV₁ φ_m φ_n + orbitalPertInner Ωvol W Z δV₂ φ_m φ_n := by
  rw [orbitalPertInner_def, orbitalPertInner_def, orbitalPertInner_def,
    orbitalPertVec_add_left, dotProduct_add]
/-- Real-scalar homogeneity of `orbitalPertInner` in `δV`. -/
theorem orbitalPertInner_smul_pot (c : ℝ) (δV : Fin Ng → ℝ) (φ_m φ_n : Fin Nb → ℂ) :
    orbitalPertInner Ωvol W Z (c • δV) φ_m φ_n =
      (c : ℂ) * orbitalPertInner Ωvol W Z δV φ_m φ_n := by
  rw [orbitalPertInner_def, orbitalPertInner_def, orbitalPertVec_smul_left,
    dotProduct_smul, Complex.real_smul]
/-- Hermitian symmetry `conj ⟨φ_m, F (δV ⊙ (F⁻¹ φ_n))⟩ = ⟨φ_n, F (δV ⊙ (F⁻¹ φ_m))⟩`. -/
theorem star_orbitalPertInner (δV : Fin Ng → ℝ) (φ_m φ_n : Fin Nb → ℂ) :
    star (orbitalPertInner Ωvol W Z δV φ_m φ_n) = orbitalPertInner Ωvol W Z δV φ_n φ_m := by
  let M : Matrix (Fin Ng) (Fin Nb) ℂ := Wᴴ * Z
  have hM : Zᴴ * W = Mᴴ := by simp [M, Matrix.conjTranspose_mul]
  have hadj (x : Fin Nb → ℂ) (y : Fin Ng → ℂ) : star x ⬝ᵥ (Mᴴ *ᵥ y) = star (M *ᵥ x) ⬝ᵥ y := by
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply, star_sum,
      star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by ring
  have hexpand (u v : Fin Nb → ℂ) :
      orbitalPertInner Ωvol W Z δV u v = ((gridWeight Ωvol Ng * (gridWeight Ωvol Ng)⁻¹ : ℝ) : ℂ) *
        ∑ r : Fin Ng, (δV r : ℂ) * (star ((M *ᵥ u) r) * (M *ᵥ v) r) := by
    rw [orbitalPertInner_def, orbitalPertVec_def, planeWaveForward_def, planeWaveInverse_def, hM,
      Matrix.smul_mulVec, Matrix.smul_mulVec, mul_smul_comm, Matrix.mulVec_smul, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, hadj]
    congr 1; rw [dotProduct]; exact Finset.sum_congr rfl fun r _ ↦ by
      simp only [Pi.star_apply, Pi.mul_apply]; ring
  rw [hexpand φ_m φ_n, hexpand φ_n φ_m, star_mul', RCLike.star_def, Complex.conj_ofReal]
  congr 1; rw [map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, map_mul, ← RCLike.star_def, star_star, RCLike.star_def]; ring
/-- Every diagonal plane-wave local-potential matrix element has zero imaginary part. -/
@[simp] theorem orbitalPertInner_self_im (δV : Fin Ng → ℝ) (φ : Fin Nb → ℂ) :
    (orbitalPertInner Ωvol W Z δV φ φ).im = 0 := by
  have h := congr_arg Complex.im (star_orbitalPertInner Ωvol W Z δV φ φ)
  rw [RCLike.star_def, Complex.conj_im] at h; linarith

variable (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)

/-- First-order Kohn–Sham orbital eigenvalue shift `δε_n = Re ⟨φ_n, F (δV ⊙ (F⁻¹ φ_n))⟩`. -/
noncomputable def orbitalEigenvalueShift (δV : Fin Ng → ℝ) (n : Fin Nocc) : ℝ :=
  (orbitalPertInner Ωvol W Z δV (fun i ↦ Φ i n) (fun i ↦ Φ i n)).re
theorem orbitalEigenvalueShift_def (δV : Fin Ng → ℝ) (n : Fin Nocc) :
    orbitalEigenvalueShift Ωvol W Z Φ δV n =
      (orbitalPertInner Ωvol W Z δV (fun i ↦ Φ i n) (fun i ↦ Φ i n)).re := by rfl
@[simp, grind =] theorem orbitalEigenvalueShift_zero : orbitalEigenvalueShift Ωvol W Z Φ 0 = 0 := by
  ext n; simp [orbitalEigenvalueShift_def]
/-- Additivity of `orbitalEigenvalueShift` in `δV`. -/
theorem orbitalEigenvalueShift_add (δV₁ δV₂ : Fin Ng → ℝ) :
    orbitalEigenvalueShift Ωvol W Z Φ (δV₁ + δV₂) =
      orbitalEigenvalueShift Ωvol W Z Φ δV₁ + orbitalEigenvalueShift Ωvol W Z Φ δV₂ := by
  ext n; simp [orbitalEigenvalueShift_def, orbitalPertInner_add_pot]
/-- Real-scalar homogeneity of `orbitalEigenvalueShift` in `δV`. -/
theorem orbitalEigenvalueShift_smul (c : ℝ) (δV : Fin Ng → ℝ) :
    orbitalEigenvalueShift Ωvol W Z Φ (c • δV) = c • orbitalEigenvalueShift Ωvol W Z Φ δV := by
  ext n; simp [orbitalEigenvalueShift_def, orbitalPertInner_smul_pot]
/-- Minimal-gauge occupied-subspace orbital variation `δφ^P_n` via sum over occupied states. -/
noncomputable def occupiedOrbitalResponse (f fDeriv ε : Fin Nocc → ℝ) (δV : Fin Ng → ℝ)
    (n : Fin Nocc) : Fin Nb → ℂ :=
  ∑ m : Fin Nocc, ((minimalGaugeWeight f fDeriv ε n m : ℂ) *
    orbitalPertInner Ωvol W Z δV (fun i ↦ Φ i m) (fun i ↦ Φ i n)) • (fun i ↦ Φ i m)
theorem occupiedOrbitalResponse_def (f fDeriv ε : Fin Nocc → ℝ) (δV : Fin Ng → ℝ) (n : Fin Nocc) :
    occupiedOrbitalResponse Ωvol W Z Φ f fDeriv ε δV n =
      ∑ m : Fin Nocc, ((minimalGaugeWeight f fDeriv ε n m : ℂ) *
        orbitalPertInner Ωvol W Z δV (fun i ↦ Φ i m) (fun i ↦ Φ i n)) • (fun i ↦ Φ i m) := by rfl
/-- Matrix-vector representation of `occupiedOrbitalResponse` as `Φ *ᵥ α`. -/
theorem occupiedOrbitalResponse_eq_mulVec (f fDeriv ε : Fin Nocc → ℝ) (δV : Fin Ng → ℝ)
    (n : Fin Nocc) : occupiedOrbitalResponse Ωvol W Z Φ f fDeriv ε δV n = Φ *ᵥ fun m ↦
      (minimalGaugeWeight f fDeriv ε n m : ℂ) *
        orbitalPertInner Ωvol W Z δV (fun i ↦ Φ i m) (fun i ↦ Φ i n) := by
  ext i; simp [occupiedOrbitalResponse_def, Matrix.mulVec, dotProduct, mul_comm]
@[simp, grind =] theorem occupiedOrbitalResponse_zero (f fDeriv ε : Fin Nocc → ℝ) (n : Fin Nocc) :
    occupiedOrbitalResponse Ωvol W Z Φ f fDeriv ε 0 n = 0 := by simp [occupiedOrbitalResponse_def]
/-- Additivity of `occupiedOrbitalResponse` in `δV`. -/
theorem occupiedOrbitalResponse_add (f fDeriv ε : Fin Nocc → ℝ) (δV₁ δV₂ : Fin Ng → ℝ)
    (n : Fin Nocc) :
    occupiedOrbitalResponse Ωvol W Z Φ f fDeriv ε (δV₁ + δV₂) n =
      occupiedOrbitalResponse Ωvol W Z Φ f fDeriv ε δV₁ n +
        occupiedOrbitalResponse Ωvol W Z Φ f fDeriv ε δV₂ n := by
  rw [occupiedOrbitalResponse_eq_mulVec, occupiedOrbitalResponse_eq_mulVec,
    occupiedOrbitalResponse_eq_mulVec, ← Matrix.mulVec_add]
  congr 1; ext m; rw [Pi.add_apply, orbitalPertInner_add_pot, mul_add]
/-- Real-scalar homogeneity of `occupiedOrbitalResponse` in `δV`. -/
theorem occupiedOrbitalResponse_smul (f fDeriv ε : Fin Nocc → ℝ) (c : ℝ) (δV : Fin Ng → ℝ)
    (n : Fin Nocc) :
    occupiedOrbitalResponse Ωvol W Z Φ f fDeriv ε (c • δV) n =
      c • occupiedOrbitalResponse Ωvol W Z Φ f fDeriv ε δV n := by
  rw [occupiedOrbitalResponse_eq_mulVec, occupiedOrbitalResponse_eq_mulVec, ← Matrix.mulVec_smul]
  congr 1; ext m; simp [orbitalPertInner_smul_pot, Complex.real_smul, mul_left_comm]
/-- Rescaling invariance `c • δφ^P_n(c⁻¹ • δV) = δφ^P_n(δV)` for any `c ≠ 0`. -/
theorem smul_occupiedOrbitalResponse_inv_smul (f fDeriv ε : Fin Nocc → ℝ) {c : ℝ} (hc : c ≠ 0)
    (δV : Fin Ng → ℝ) (n : Fin Nocc) :
    c • occupiedOrbitalResponse Ωvol W Z Φ f fDeriv ε (c⁻¹ • δV) n =
      occupiedOrbitalResponse Ωvol W Z Φ f fDeriv ε δV n := by
  rw [occupiedOrbitalResponse_smul, smul_inv_smul₀ hc]

variable {Φ} in
/-- For orthonormal `Φ`, `occupiedOrbitalResponse` lies in `range(occupiedProj Φ)`. -/
theorem occupiedProj_mulVec_occupiedOrbitalResponse (hΦ : Φ.IsUnitaryCols)
    (f fDeriv ε : Fin Nocc → ℝ) (δV : Fin Ng → ℝ) (n : Fin Nocc) :
    occupiedProj Φ *ᵥ occupiedOrbitalResponse Ωvol W Z Φ f fDeriv ε δV n =
      occupiedOrbitalResponse Ωvol W Z Φ f fDeriv ε δV n := by
  rw [occupiedOrbitalResponse_eq_mulVec, Matrix.mulVec_mulVec, occupiedProj_mul_self_right hΦ]

variable {Φ} in
/-- For orthonormal `Φ`, `unoccupiedProj Φ` annihilates `occupiedOrbitalResponse`. -/
theorem unoccupiedProj_mulVec_occupiedOrbitalResponse (hΦ : Φ.IsUnitaryCols)
    (f fDeriv ε : Fin Nocc → ℝ) (δV : Fin Ng → ℝ) (n : Fin Nocc) :
    unoccupiedProj Φ *ᵥ occupiedOrbitalResponse Ωvol W Z Φ f fDeriv ε δV n = 0 := by
  rw [occupiedOrbitalResponse_eq_mulVec, Matrix.mulVec_mulVec, unoccupiedProj_mul_occupied hΦ,
    Matrix.zero_mulVec]

end MinimalGauge

/-! ### 3. Sternheimer Operator, Spectral Pseudoinverse, and Subspace Uniqueness -/

section Sternheimer
variable {Ng Nb Nocc Nunocc : ℕ}

/-- Discretized Sternheimer operator `A_n = Q (H_ρ - ε_n I) Q` on `Fin Nb`. -/
noncomputable def sternheimerMatrix (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ) (εn : ℝ) : Matrix (Fin Nb) (Fin Nb) ℂ :=
  unoccupiedProj Φ * (Hρ - (εn : ℂ) • 1) * unoccupiedProj Φ
theorem sternheimerMatrix_def (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ) (εn : ℝ) :
    sternheimerMatrix Φ Hρ εn = unoccupiedProj Φ * (Hρ - (εn : ℂ) • 1) * unoccupiedProj Φ := by rfl
@[simp, grind =] theorem sternheimerMatrix_apply (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ) (εn : ℝ) (i j : Fin Nb) :
    sternheimerMatrix Φ Hρ εn i j =
      (unoccupiedProj Φ * (Hρ - (εn : ℂ) • 1) * unoccupiedProj Φ) i j := by rfl
/-- When `Hρ` is Hermitian, `sternheimerMatrix Φ Hρ εn` is Hermitian. -/
theorem isHermitian_sternheimerMatrix (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ} (hH : Hρ.IsHermitian) (εn : ℝ) :
    (sternheimerMatrix Φ Hρ εn).IsHermitian := by
  have hsub : (Hρ - (εn : ℂ) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul,
      RCLike.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one]
  rw [sternheimerMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, (isHermitian_unoccupiedProj Φ).eq, hsub.eq, Matrix.mul_assoc]
/-- Left invariance `Q * A_n = A_n` for orthonormal occupied orbitals `Φ`. -/
theorem unoccupiedProj_mul_sternheimerMatrix {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ}
    (hΦ : Φ.IsUnitaryCols) (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ) (εn : ℝ) :
    unoccupiedProj Φ * sternheimerMatrix Φ Hρ εn = sternheimerMatrix Φ Hρ εn := by
  rw [sternheimerMatrix_def]; simp only [← Matrix.mul_assoc]; rw [unoccupiedProj_mul_self hΦ]
/-- Right invariance `A_n * Q = A_n` for orthonormal occupied orbitals `Φ`. -/
theorem sternheimerMatrix_mul_unoccupiedProj {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ}
    (hΦ : Φ.IsUnitaryCols) (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ) (εn : ℝ) :
    sternheimerMatrix Φ Hρ εn * unoccupiedProj Φ = sternheimerMatrix Φ Hρ εn := by
  rw [sternheimerMatrix_def, Matrix.mul_assoc, unoccupiedProj_mul_self hΦ]
/-- Annihilation of occupied orbitals `A_n * Φ = 0` when `Φ` has orthonormal columns. -/
theorem sternheimerMatrix_mul_occupied {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ}
    (hΦ : Φ.IsUnitaryCols) (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ) (εn : ℝ) :
    sternheimerMatrix Φ Hρ εn * Φ = 0 := by
  rw [sternheimerMatrix_def, Matrix.mul_assoc, unoccupiedProj_mul_occupied hΦ, Matrix.mul_zero]
/-- Discretized Sternheimer right-hand side `-Q F (δV ⊙ (F⁻¹ φ_n))` for occupied orbital `n`. -/
noncomputable def sternheimerRHS (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    (δV : Fin Ng → ℝ) (n : Fin Nocc) : Fin Nb → ℂ :=
  -(unoccupiedProj Φ *ᵥ orbitalPertVec Ωvol W Z δV (fun i ↦ Φ i n))
theorem sternheimerRHS_def (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    (δV : Fin Ng → ℝ) (n : Fin Nocc) : sternheimerRHS Ωvol W Z Φ δV n =
      -(unoccupiedProj Φ *ᵥ orbitalPertVec Ωvol W Z δV (fun i ↦ Φ i n)) := by rfl
@[simp, grind =] theorem sternheimerRHS_zero (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) (n : Fin Nocc) :
    sternheimerRHS Ωvol W Z Φ 0 n = 0 := by simp [sternheimerRHS_def]
/-- Additivity of `sternheimerRHS` in `δV`. -/
theorem sternheimerRHS_add (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    (δV₁ δV₂ : Fin Ng → ℝ) (n : Fin Nocc) : sternheimerRHS Ωvol W Z Φ (δV₁ + δV₂) n =
      sternheimerRHS Ωvol W Z Φ δV₁ n + sternheimerRHS Ωvol W Z Φ δV₂ n := by
  rw [sternheimerRHS_def, sternheimerRHS_def, sternheimerRHS_def, orbitalPertVec_add_left,
    Matrix.mulVec_add, neg_add]
/-- Real-scalar homogeneity of `sternheimerRHS` in `δV`. -/
theorem sternheimerRHS_smul (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    (c : ℝ) (δV : Fin Ng → ℝ) (n : Fin Nocc) :
    sternheimerRHS Ωvol W Z Φ (c • δV) n = c • sternheimerRHS Ωvol W Z Φ δV n := by
  rw [sternheimerRHS_def, sternheimerRHS_def, orbitalPertVec_smul_left, Matrix.mulVec_smul,
    smul_neg]
/-- When `Φ` has orthonormal columns, `sternheimerRHS` lies in `range(unoccupiedProj Φ)`. -/
theorem unoccupiedProj_mulVec_sternheimerRHS (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols)
    (δV : Fin Ng → ℝ) (n : Fin Nocc) :
    unoccupiedProj Φ *ᵥ sternheimerRHS Ωvol W Z Φ δV n = sternheimerRHS Ωvol W Z Φ δV n := by
  rw [sternheimerRHS_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec, unoccupiedProj_mul_self hΦ]
/-- First `Nocc` occupied columns extracted from a full `Nb × Nb` eigenbasis matrix `Ψ`. -/
def occupiedSubmatrix (hNocc : Nocc ≤ Nb) (Ψ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    Matrix (Fin Nb) (Fin Nocc) ℂ := Ψ.submatrix id (Fin.castLE hNocc)
theorem occupiedSubmatrix_def (hNocc : Nocc ≤ Nb) (Ψ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    occupiedSubmatrix hNocc Ψ = Ψ.submatrix id (Fin.castLE hNocc) := by rfl
@[simp, grind =] theorem occupiedSubmatrix_apply (hNocc : Nocc ≤ Nb)
    (Ψ : Matrix (Fin Nb) (Fin Nb) ℂ) (i : Fin Nb) (n : Fin Nocc) :
    occupiedSubmatrix hNocc Ψ i n = Ψ i (Fin.castLE hNocc n) := by rfl
/-- Remaining `Nb - Nocc` unoccupied columns extracted from a full `Nb × Nb` eigenbasis `Ψ`. -/
def unoccupiedSubmatrix (hNocc : Nocc ≤ Nb) (Ψ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    Matrix (Fin Nb) (Fin (Nb - Nocc)) ℂ := Ψ.submatrix id (fun j ↦ ⟨Nocc + j.1, by omega⟩)
theorem unoccupiedSubmatrix_def (hNocc : Nocc ≤ Nb) (Ψ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    unoccupiedSubmatrix hNocc Ψ = Ψ.submatrix id (fun j ↦ ⟨Nocc + j.1, by omega⟩) := by rfl
@[simp, grind =] theorem unoccupiedSubmatrix_apply (hNocc : Nocc ≤ Nb)
    (Ψ : Matrix (Fin Nb) (Fin Nb) ℂ) (i : Fin Nb) (j : Fin (Nb - Nocc)) :
    unoccupiedSubmatrix hNocc Ψ i j = Ψ i ⟨Nocc + j.1, by omega⟩ := by rfl
/-- First `Nocc` occupied eigenvalues extracted from `ε : Fin Nb → ℝ`. -/
def occupiedEigenvalues (hNocc : Nocc ≤ Nb) (ε : Fin Nb → ℝ) : Fin Nocc → ℝ :=
  fun n ↦ ε (Fin.castLE hNocc n)
theorem occupiedEigenvalues_def (hNocc : Nocc ≤ Nb) (ε : Fin Nb → ℝ) :
    occupiedEigenvalues hNocc ε = fun n ↦ ε (Fin.castLE hNocc n) := by rfl
@[simp, grind =] theorem occupiedEigenvalues_apply (hNocc : Nocc ≤ Nb) (ε : Fin Nb → ℝ)
    (n : Fin Nocc) : occupiedEigenvalues hNocc ε n = ε (Fin.castLE hNocc n) := by rfl
/-- Remaining `Nb - Nocc` unoccupied eigenvalues extracted from `ε : Fin Nb → ℝ`. -/
def unoccupiedEigenvalues (hNocc : Nocc ≤ Nb) (ε : Fin Nb → ℝ) : Fin (Nb - Nocc) → ℝ :=
  fun j ↦ ε ⟨Nocc + j.1, by omega⟩
theorem unoccupiedEigenvalues_def (hNocc : Nocc ≤ Nb) (ε : Fin Nb → ℝ) :
    unoccupiedEigenvalues hNocc ε = fun j ↦ ε ⟨Nocc + j.1, by omega⟩ := by rfl
@[simp, grind =] theorem unoccupiedEigenvalues_apply (hNocc : Nocc ≤ Nb) (ε : Fin Nb → ℝ)
    (j : Fin (Nb - Nocc)) : unoccupiedEigenvalues hNocc ε j = ε ⟨Nocc + j.1, by omega⟩ := by rfl
private lemma isUnitaryCols_submatrix_of_mem_unitaryGroup {k : ℕ}
    {Ψ : Matrix (Fin Nb) (Fin Nb) ℂ} (hΨ : Ψ ∈ Matrix.unitaryGroup (Fin Nb) ℂ)
    {ι : Fin k → Fin Nb} (hι : Function.Injective ι) : (Ψ.submatrix id ι).IsUnitaryCols := by
  have hΨ' : Ψᴴ * Ψ = 1 := Matrix.mem_unitaryGroup_iff'.mp hΨ
  rw [Matrix.isUnitaryCols_iff]; ext a b
  have hab := congr_arg (fun M : Matrix (Fin Nb) (Fin Nb) ℂ ↦ M (ι a) (ι b)) hΨ'
  by_cases heq : a = b
  · subst heq; simpa [Matrix.mul_apply] using hab
  · simpa [Matrix.mul_apply, Matrix.one_apply_ne heq, Matrix.one_apply_ne (hι.ne heq)] using hab
private lemma mul_submatrix_eq_diagonal {k : ℕ} {Hρ Ψ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε : Fin Nb → ℝ} (hHΨ : Hρ * Ψ = Ψ * Matrix.diagonal (fun i ↦ (ε i : ℂ)))
    (ι : Fin k → Fin Nb) :
    Hρ * Ψ.submatrix id ι = Ψ.submatrix id ι * Matrix.diagonal (fun j ↦ (ε (ι j) : ℂ)) := by
  ext r j; have hrj := congr_arg (fun M : Matrix (Fin Nb) (Fin Nb) ℂ ↦ M r (ι j)) hHΨ
  rw [Matrix.mul_diagonal] at hrj ⊢; exact hrj
/-- Partition bridge from a full unitary eigenmatrix `Ψ ∈ Matrix.unitaryGroup (Fin Nb) ℂ` of `Hρ`
(`Hρ * Ψ = Ψ * diag(ε)`) and cutoff `Nocc ≤ Nb` to orthonormal occupied/unoccupied blocks. -/
theorem unitaryEigenbasis_partition (hNocc : Nocc ≤ Nb)
    {Hρ Ψ : Matrix (Fin Nb) (Fin Nb) ℂ} (hΨ : Ψ ∈ Matrix.unitaryGroup (Fin Nb) ℂ)
    {ε : Fin Nb → ℝ} (hHΨ : Hρ * Ψ = Ψ * Matrix.diagonal (fun i ↦ (ε i : ℂ))) :
    (occupiedSubmatrix hNocc Ψ).IsUnitaryCols ∧ (unoccupiedSubmatrix hNocc Ψ).IsUnitaryCols ∧
      occupiedProj (occupiedSubmatrix hNocc Ψ) + occupiedProj (unoccupiedSubmatrix hNocc Ψ) = 1 ∧
      Hρ * occupiedSubmatrix hNocc Ψ = occupiedSubmatrix hNocc Ψ *
        Matrix.diagonal (fun n ↦ (occupiedEigenvalues hNocc ε n : ℂ)) ∧
      Hρ * unoccupiedSubmatrix hNocc Ψ = unoccupiedSubmatrix hNocc Ψ *
        Matrix.diagonal (fun j ↦ (unoccupiedEigenvalues hNocc ε j : ℂ)) := by
  refine ⟨isUnitaryCols_submatrix_of_mem_unitaryGroup hΨ (Fin.castLE_injective hNocc),
    isUnitaryCols_submatrix_of_mem_unitaryGroup hΨ
      (fun _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h)),
    ?_, mul_submatrix_eq_diagonal hHΨ _, mul_submatrix_eq_diagonal hHΨ _⟩
  have hΨ_right : Ψ * Ψᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hΨ
  have heq : Nocc + (Nb - Nocc) = Nb := Nat.add_sub_of_le hNocc
  ext r s; have hrs := congr_arg (fun M : Matrix (Fin Nb) (Fin Nb) ℂ ↦ M r s) hΨ_right
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hrs
  simp only [Matrix.add_apply, occupiedProj_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    occupiedSubmatrix_apply, unoccupiedSubmatrix_apply, ← hrs]
  rw [← (Fin.castOrderIso heq).toEquiv.sum_comp (fun k : Fin Nb ↦ Ψ r k * star (Ψ s k)),
    Fin.sum_univ_add]; rfl
/-- Equivalence `occupiedProj Φ + occupiedProj Φ_perp = 1 ↔ unoccupiedProj Φ = Φ_perp * Φ_perpᴴ`. -/
theorem unoccupiedProj_eq_iff_occupiedProj_add_eq_one
    (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) (Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ) :
    occupiedProj Φ + occupiedProj Φ_perp = 1 ↔ unoccupiedProj Φ = Φ_perp * Φ_perpᴴ := by
  rw [unoccupiedProj_def, occupiedProj_def Φ_perp, eq_comm, sub_eq_iff_eq_add', eq_comm]
/-- Spectral representation `A_n = Φ_perp * diag(ε_unocc - ε_n) * Φ_perpᴴ`. -/
theorem sternheimerMatrix_eq_spectral (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ))) (εn : ℝ) :
    sternheimerMatrix Φ Hρ εn =
      Φ_perp * Matrix.diagonal (fun j ↦ ((ε_unocc j - εn : ℝ) : ℂ)) * Φ_perpᴴ := by
  have hQ : unoccupiedProj Φ = Φ_perp * Φ_perpᴴ :=
    (unoccupiedProj_eq_iff_occupiedProj_add_eq_one Φ Φ_perp).mp hpart
  have h1 : Φ_perpᴴ * Φ_perp = 1 := Matrix.isUnitaryCols_iff.mp hΦ_perp
  rw [sternheimerMatrix_def, hQ, Matrix.mul_sub, Matrix.sub_mul]
  have hHterm : (Φ_perp * Φ_perpᴴ) * Hρ * (Φ_perp * Φ_perpᴴ) =
      Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)) * Φ_perpᴴ := by
    calc (Φ_perp * Φ_perpᴴ) * Hρ * (Φ_perp * Φ_perpᴴ)
        = (Φ_perp * Φ_perpᴴ) * (Hρ * Φ_perp) * Φ_perpᴴ := by simp only [Matrix.mul_assoc]
      _ = Φ_perp * (Φ_perpᴴ * Φ_perp) * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)) * Φ_perpᴴ := by
          rw [hH_perp]; simp only [Matrix.mul_assoc]
      _ = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)) * Φ_perpᴴ := by rw [h1, Matrix.mul_one]
  have hEterm : (Φ_perp * Φ_perpᴴ) * ((εn : ℂ) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ)) *
      (Φ_perp * Φ_perpᴴ) = Φ_perp * Matrix.diagonal (fun _ ↦ (εn : ℂ)) * Φ_perpᴴ := by
    calc (Φ_perp * Φ_perpᴴ) * ((εn : ℂ) • (1 : Matrix (Fin Nb) (Fin Nb) ℂ)) * (Φ_perp * Φ_perpᴴ)
        = (εn : ℂ) • (Φ_perp * (Φ_perpᴴ * Φ_perp) * Φ_perpᴴ) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = Φ_perp * ((εn : ℂ) • (1 : Matrix (Fin Nunocc) (Fin Nunocc) ℂ)) * Φ_perpᴴ := by
            rw [h1, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = Φ_perp * Matrix.diagonal (fun _ ↦ (εn : ℂ)) * Φ_perpᴴ := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hHterm, hEterm, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
private lemma spectral_mul_conj_of_mul_eq_one {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ}
    (hΦ_perp : Φ_perp.IsUnitaryCols) {d₁ d₂ : Fin Nunocc → ℂ} (hd : ∀ j, d₁ j * d₂ j = 1) :
    (Φ_perp * Matrix.diagonal d₁ * Φ_perpᴴ) * (Φ_perp * Matrix.diagonal d₂ * Φ_perpᴴ) =
      Φ_perp * Φ_perpᴴ := by
  have h1 : Φ_perpᴴ * Φ_perp = 1 := Matrix.isUnitaryCols_iff.mp hΦ_perp
  calc (Φ_perp * Matrix.diagonal d₁ * Φ_perpᴴ) * (Φ_perp * Matrix.diagonal d₂ * Φ_perpᴴ)
      = Φ_perp * Matrix.diagonal d₁ * (Φ_perpᴴ * Φ_perp) * Matrix.diagonal d₂ * Φ_perpᴴ := by
          simp only [Matrix.mul_assoc]
    _ = Φ_perp * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Φ_perpᴴ := by
          rw [h1, Matrix.mul_one, Matrix.mul_assoc Φ_perp]
    _ = Φ_perp * Φ_perpᴴ := by
          rw [Matrix.diagonal_mul_diagonal, show (fun j ↦ d₁ j * d₂ j) = 1 from funext hd]; simp
/-- Closed-form Moore–Penrose pseudoinverse
`A_n.pinv = Φ_perp * diag((ε_unocc - ε_n)⁻¹) * Φ_perpᴴ` when `∀ j, εn ≠ ε_unocc j`. -/
theorem pinv_sternheimerMatrix_eq_spectral (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {εn : ℝ} (hne : ∀ j : Fin Nunocc, εn ≠ ε_unocc j) :
    (sternheimerMatrix Φ Hρ εn).pinv =
      Φ_perp * Matrix.diagonal (fun j ↦ (((ε_unocc j - εn)⁻¹ : ℝ) : ℂ)) * Φ_perpᴴ := by
  have hQ : unoccupiedProj Φ = Φ_perp * Φ_perpᴴ :=
    (unoccupiedProj_eq_iff_occupiedProj_add_eq_one Φ Φ_perp).mp hpart
  have h1 : Φ_perpᴴ * Φ_perp = 1 := Matrix.isUnitaryCols_iff.mp hΦ_perp
  let D := Matrix.diagonal (fun j ↦ ((ε_unocc j - εn : ℝ) : ℂ))
  let Dinv := Matrix.diagonal (fun j ↦ (((ε_unocc j - εn)⁻¹ : ℝ) : ℂ))
  have hAG : (Φ_perp * D * Φ_perpᴴ) * (Φ_perp * Dinv * Φ_perpᴴ) = Φ_perp * Φ_perpᴴ :=
    spectral_mul_conj_of_mul_eq_one hΦ_perp fun j ↦ by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (hne j).symm), Complex.ofReal_one]
  have hGA : (Φ_perp * Dinv * Φ_perpᴴ) * (Φ_perp * D * Φ_perpᴴ) = Φ_perp * Φ_perpᴴ :=
    spectral_mul_conj_of_mul_eq_one hΦ_perp fun j ↦ by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (hne j).symm), Complex.ofReal_one]
  have hproj (M : Matrix (Fin Nunocc) (Fin Nunocc) ℂ) :
      (Φ_perp * Φ_perpᴴ) * (Φ_perp * M * Φ_perpᴴ) = Φ_perp * M * Φ_perpᴴ := by
    calc (Φ_perp * Φ_perpᴴ) * (Φ_perp * M * Φ_perpᴴ)
        = (Φ_perp * (Φ_perpᴴ * Φ_perp)) * M * Φ_perpᴴ := by simp only [Matrix.mul_assoc]
      _ = Φ_perp * M * Φ_perpᴴ := by rw [h1, Matrix.mul_one]
  rw [sternheimerMatrix_eq_spectral Φ hΦ_perp hpart hH_perp εn,
    Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨by rw [hAG]; exact hproj D, by rw [hGA]; exact hproj Dinv,
    by rw [hAG, ← hQ]; exact isHermitian_unoccupiedProj Φ,
    by rw [hGA, ← hQ]; exact isHermitian_unoccupiedProj Φ⟩
/-- Right pseudoinverse projector identity `A_n * A_n.pinv = unoccupiedProj Φ`. -/
theorem sternheimerMatrix_mul_pinv (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {εn : ℝ} (hne : ∀ j : Fin Nunocc, εn ≠ ε_unocc j) :
    sternheimerMatrix Φ Hρ εn * (sternheimerMatrix Φ Hρ εn).pinv = unoccupiedProj Φ := by
  rw [pinv_sternheimerMatrix_eq_spectral Φ hΦ_perp hpart hH_perp hne,
    sternheimerMatrix_eq_spectral Φ hΦ_perp hpart hH_perp εn,
    (unoccupiedProj_eq_iff_occupiedProj_add_eq_one Φ Φ_perp).mp hpart]
  exact spectral_mul_conj_of_mul_eq_one hΦ_perp fun j ↦ by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (hne j).symm), Complex.ofReal_one]
/-- Left pseudoinverse projector identity `A_n.pinv * A_n = unoccupiedProj Φ`. -/
theorem pinv_mul_sternheimerMatrix (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {εn : ℝ} (hne : ∀ j : Fin Nunocc, εn ≠ ε_unocc j) :
    (sternheimerMatrix Φ Hρ εn).pinv * sternheimerMatrix Φ Hρ εn = unoccupiedProj Φ := by
  rw [pinv_sternheimerMatrix_eq_spectral Φ hΦ_perp hpart hH_perp hne,
    sternheimerMatrix_eq_spectral Φ hΦ_perp hpart hH_perp εn,
    (unoccupiedProj_eq_iff_occupiedProj_add_eq_one Φ Φ_perp).mp hpart]
  exact spectral_mul_conj_of_mul_eq_one hΦ_perp fun j ↦ by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (hne j).symm), Complex.ofReal_one]
private lemma unoccupiedProj_mul_pinv_sternheimerMatrix (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {εn : ℝ} (hne : ∀ j : Fin Nunocc, εn ≠ ε_unocc j) :
    unoccupiedProj Φ * (sternheimerMatrix Φ Hρ εn).pinv = (sternheimerMatrix Φ Hρ εn).pinv := by
  rw [← pinv_mul_sternheimerMatrix Φ hΦ_perp hpart hH_perp hne, Matrix.pinv_mul_self_mul_pinv]
private lemma norm_toEuclideanLin_le_l2_opNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) (y : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin y‖ ≤ ‖A‖ * ‖y‖ := A.l2_opNorm_mulVec y
/-- Operator-norm bound `‖A_n.pinv‖ ≤ (ε_next - ε_n)⁻¹` when `ε_n < ε_next ≤ ε_unocc j`. -/
theorem l2_opNorm_pinv_sternheimerMatrix_le (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {εn ε_next : ℝ} (hlt : εn < ε_next) (hle : ∀ j : Fin Nunocc, ε_next ≤ ε_unocc j) :
    ‖(sternheimerMatrix Φ Hρ εn).pinv‖ ≤ (ε_next - εn)⁻¹ := by
  have hne : ∀ j : Fin Nunocc, εn ≠ ε_unocc j := fun j ↦ (hlt.trans_le (hle j)).ne
  have hΦ_le : ‖Φ_perp‖ ≤ 1 := by
    have hsq : ‖Φ_perp‖ * ‖Φ_perp‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.isUnitaryCols_iff.mp hΦ_perp]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg Φ_perp]
  have hgap : 0 < ε_next - εn := sub_pos.mpr hlt
  let Dinv := Matrix.diagonal (fun j ↦ (((ε_unocc j - εn)⁻¹ : ℝ) : ℂ))
  have hD_le : ‖Dinv‖ ≤ (ε_next - εn)⁻¹ := by
    rw [Matrix.l2_opNorm_diagonal]; refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hgap.le)).mpr
      fun j ↦ ?_
    have hj_pos : 0 < ε_unocc j - εn := sub_pos.mpr (hlt.trans_le (hle j))
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hj_pos.le)]
    exact inv_anti₀ hgap (sub_le_sub_right (hle j) εn)
  rw [pinv_sternheimerMatrix_eq_spectral Φ hΦ_perp hpart hH_perp hne]
  calc ‖Φ_perp * Dinv * Φ_perpᴴ‖ ≤ (‖Φ_perp‖ * ‖Dinv‖) * ‖Φ_perpᴴ‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ = (‖Φ_perp‖ * ‖Dinv‖) * ‖Φ_perp‖ := by rw [Matrix.l2_opNorm_conjTranspose]
    _ ≤ (1 * (ε_next - εn)⁻¹) * 1 := mul_le_mul (mul_le_mul hΦ_le hD_le (norm_nonneg _)
        zero_le_one) hΦ_le (norm_nonneg _) (by positivity)
    _ = (ε_next - εn)⁻¹ := by ring

/-- Exact Euclidean operator norm `‖A_n.pinv‖ = (ε_unocc 0 - ε_n)⁻¹` when `[NeZero Nunocc]` and
`ε_unocc 0` is the smallest unoccupied eigenvalue above `ε_n`. -/
theorem l2_opNorm_pinv_sternheimerMatrix_eq [NeZero Nunocc]
    (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ}
    (hΦ_perp : Φ_perp.IsUnitaryCols) (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1)
    {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ} {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {εn : ℝ} (hlt : εn < ε_unocc 0) (hle : ∀ j : Fin Nunocc, ε_unocc 0 ≤ ε_unocc j) :
    ‖(sternheimerMatrix Φ Hρ εn).pinv‖ = (ε_unocc 0 - εn)⁻¹ := by
  refine le_antisymm (l2_opNorm_pinv_sternheimerMatrix_le Φ hΦ_perp hpart hH_perp hlt hle) ?_
  have hne : ∀ j : Fin Nunocc, εn ≠ ε_unocc j := fun j ↦ (hlt.trans_le (hle j)).ne
  let e₀ : EuclideanSpace ℂ (Fin Nunocc) := EuclideanSpace.single 0 1
  let u : EuclideanSpace ℂ (Fin Nb) := Φ_perp.toEuclideanLin e₀
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ((Φ_perpᴴ * Φ_perp) 0 0).re = 1 := by
        rw [Matrix.isUnitaryCols_iff.mp hΦ_perp, Matrix.one_apply_eq, Complex.one_re]
      rw [Matrix.mul_apply, Complex.re_sum] at h1; rw [← h1]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [u, e₀, EuclideanSpace.single, Matrix.toLpLin_apply, Matrix.mulVec_single,
          Complex.conj_mul', ← Complex.ofReal_pow]
    nlinarith [norm_nonneg u]
  have hact : (sternheimerMatrix Φ Hρ εn).pinv.toEuclideanLin u =
      (((ε_unocc 0 - εn)⁻¹ : ℝ) : ℂ) • u := by
    apply WithLp.ofLp_injective 2
    change (sternheimerMatrix Φ Hρ εn).pinv *ᵥ (Φ_perp *ᵥ e₀.ofLp) =
      (((ε_unocc 0 - εn)⁻¹ : ℝ) : ℂ) • (Φ_perp *ᵥ e₀.ofLp)
    rw [pinv_sternheimerMatrix_eq_spectral Φ hΦ_perp hpart hH_perp hne, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.isUnitaryCols_iff.mp hΦ_perp, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
    congr 1; ext j; by_cases hj : j = 0 <;>
      simp [e₀, EuclideanSpace.single, Matrix.mulVec_diagonal, hj]
  have hbd := norm_toEuclideanLin_le_l2_opNorm (sternheimerMatrix Φ Hρ εn).pinv u
  rw [hact, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hlt).le), hu_norm, mul_one, mul_one] at hbd
  exact hbd
/-- Smearing-induced HOMO–LUMO gap specialization of `l2_opNorm_pinv_sternheimerMatrix_eq`. -/
theorem l2_opNorm_pinv_sternheimerMatrix_eq_of_smearingOccupation_lt [NeZero Nunocc]
    (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ}
    (hΦ_perp : Φ_perp.IsUnitaryCols) (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1)
    {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ} {ε_unocc : Fin Nunocc → ℝ} (hmono : Monotone ε_unocc)
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {g : ℝ → ℝ} (hg : StrictAnti g) {T : ℝ} (hT : 0 < T) {εF εn : ℝ}
    (hocc : smearingOccupation g T εF (ε_unocc 0) < smearingOccupation g T εF εn) :
    ‖(sternheimerMatrix Φ Hρ εn).pinv‖ = (ε_unocc 0 - εn)⁻¹ :=
  l2_opNorm_pinv_sternheimerMatrix_eq Φ hΦ_perp hpart hH_perp
    (lt_of_smearingOccupation_lt hg hT hocc) (fun j ↦ hmono (Fin.zero_le j))
/-- For `b` in `range(unoccupiedProj Φ)`, `A_n.pinv *ᵥ b` lies in `range(unoccupiedProj Φ)` and
solves `A_n *ᵥ x = b`. -/
theorem sternheimerMatrix_pinv_mulVec_spec (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {εn : ℝ} (hne : ∀ j : Fin Nunocc, εn ≠ ε_unocc j)
    {b : Fin Nb → ℂ} (hb : unoccupiedProj Φ *ᵥ b = b) :
    unoccupiedProj Φ *ᵥ ((sternheimerMatrix Φ Hρ εn).pinv *ᵥ b) =
        (sternheimerMatrix Φ Hρ εn).pinv *ᵥ b ∧
      sternheimerMatrix Φ Hρ εn *ᵥ ((sternheimerMatrix Φ Hρ εn).pinv *ᵥ b) = b :=
  ⟨by rw [Matrix.mulVec_mulVec,
      unoccupiedProj_mul_pinv_sternheimerMatrix Φ hΦ_perp hpart hH_perp hne],
    by rw [Matrix.mulVec_mulVec, sternheimerMatrix_mul_pinv Φ hΦ_perp hpart hH_perp hne, hb]⟩
/-- Unique solvability of the discretized Sternheimer equation in `range(unoccupiedProj Φ)`. -/
theorem existsUnique_sternheimer_solution_in_range (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {εn : ℝ} (hne : ∀ j : Fin Nunocc, εn ≠ ε_unocc j)
    {b : Fin Nb → ℂ} (hb : unoccupiedProj Φ *ᵥ b = b) :
    ∃! x : Fin Nb → ℂ, unoccupiedProj Φ *ᵥ x = x ∧ sternheimerMatrix Φ Hρ εn *ᵥ x = b :=
  ⟨(sternheimerMatrix Φ Hρ εn).pinv *ᵥ b,
    sternheimerMatrix_pinv_mulVec_spec Φ hΦ_perp hpart hH_perp hne hb, fun _ ⟨hyQ, hyA⟩ ↦ by
      rw [← hyA, Matrix.mulVec_mulVec, pinv_mul_sternheimerMatrix Φ hΦ_perp hpart hH_perp hne, hyQ]⟩
/-- Krylov subspace invariance: when `Φ` has orthonormal columns and `b` lies in
`range(unoccupiedProj Φ)`, every order-`k` Krylov subspace of `sternheimerMatrix Φ Hρ εn` on `b`
is contained in `LinearMap.range (unoccupiedProj Φ).toEuclideanLin`. -/
theorem krylovSubspace_sternheimerMatrix_le_range {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ}
    (hΦ : Φ.IsUnitaryCols) (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ) (εn : ℝ)
    {b : EuclideanSpace ℂ (Fin Nb)} (hb : (unoccupiedProj Φ).toEuclideanLin b = b) (k : ℕ) :
    Module.End.krylovSubspace (sternheimerMatrix Φ Hρ εn).toEuclideanLin b k ≤
      LinearMap.range (unoccupiedProj Φ).toEuclideanLin := by
  rw [Module.End.krylovSubspace_def, Submodule.span_le]
  rintro _ ⟨j, -, rfl⟩; dsimp only
  rcases j with _ | m
  · rw [pow_zero, one_apply_eq_self]; exact ⟨b, hb⟩
  · rw [pow_succ', mul_apply_eq_comp]
    refine ⟨(sternheimerMatrix Φ Hρ εn).toEuclideanLin
      (((sternheimerMatrix Φ Hρ εn).toEuclideanLin ^ m) b), ?_⟩
    exact WithLp.ofLp_injective 2 (by
      change unoccupiedProj Φ *ᵥ (sternheimerMatrix Φ Hρ εn *ᵥ _) =
        sternheimerMatrix Φ Hρ εn *ᵥ _
      rw [Matrix.mulVec_mulVec, unoccupiedProj_mul_sternheimerMatrix hΦ])
/-- Adding any occupied-subspace linear combination `Φ *ᵥ α` preserves `A_n *ᵥ x`. -/
theorem sternheimerMatrix_mulVec_add_occupied {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ}
    (hΦ : Φ.IsUnitaryCols) (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ) (εn : ℝ)
    (x : Fin Nb → ℂ) (α : Fin Nocc → ℂ) :
    sternheimerMatrix Φ Hρ εn *ᵥ (x + Φ *ᵥ α) = sternheimerMatrix Φ Hρ εn *ᵥ x := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, sternheimerMatrix_mul_occupied hΦ,
    Matrix.zero_mulVec, add_zero]
/-- Full-space non-uniqueness: for `α ≠ 0` and orthonormal `Φ`, `x + Φ *ᵥ α ≠ x`. -/
theorem add_occupied_mulVec_ne_self {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols)
    (x : Fin Nb → ℂ) {α : Fin Nocc → ℂ} (hα : α ≠ 0) : x + Φ *ᵥ α ≠ x := fun heq ↦
  hα (hΦ.mulVec_injective ((add_eq_left.mp heq).trans (Matrix.mulVec_zero Φ).symm))
/-- Exact residual representation `A_n.pinv b - x_tilde = A_n.pinv (b - A_n x_tilde)` for any
approximate solution `x_tilde` in `range(unoccupiedProj Φ)`. -/
theorem sternheimer_error_eq_pinv_residual (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {εn : ℝ} (hne : ∀ j : Fin Nunocc, εn ≠ ε_unocc j) (b : EuclideanSpace ℂ (Fin Nb))
    {x_tilde : EuclideanSpace ℂ (Fin Nb)}
    (hx : (unoccupiedProj Φ).toEuclideanLin x_tilde = x_tilde) :
    (sternheimerMatrix Φ Hρ εn).pinv.toEuclideanLin b - x_tilde =
      (sternheimerMatrix Φ Hρ εn).pinv.toEuclideanLin
        (b - (sternheimerMatrix Φ Hρ εn).toEuclideanLin x_tilde) := by
  rw [map_sub]; congr 1
  have hcomp : (sternheimerMatrix Φ Hρ εn).pinv.toEuclideanLin
      ((sternheimerMatrix Φ Hρ εn).toEuclideanLin x_tilde) =
      (unoccupiedProj Φ).toEuclideanLin x_tilde := by
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      pinv_mul_sternheimerMatrix Φ hΦ_perp hpart hH_perp hne]
  rw [hcomp, hx]
/-- Euclidean error bound `‖A_n.pinv b - x_tilde‖ ≤ τcg / (ε_next - ε_n)` for an approximate
Sternheimer iterate `x_tilde` in `range(unoccupiedProj Φ)` with residual norm at most `τcg`. -/
theorem norm_sternheimer_error_le (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {εn ε_next τcg : ℝ} (hlt : εn < ε_next) (hle : ∀ j : Fin Nunocc, ε_next ≤ ε_unocc j)
    {b x_tilde : EuclideanSpace ℂ (Fin Nb)}
    (hx : (unoccupiedProj Φ).toEuclideanLin x_tilde = x_tilde)
    (hres : ‖b - (sternheimerMatrix Φ Hρ εn).toEuclideanLin x_tilde‖ ≤ τcg) :
    ‖(sternheimerMatrix Φ Hρ εn).pinv.toEuclideanLin b - x_tilde‖ ≤ τcg / (ε_next - εn) := by
  have hne : ∀ j : Fin Nunocc, εn ≠ ε_unocc j := fun j ↦ (hlt.trans_le (hle j)).ne
  rw [sternheimer_error_eq_pinv_residual Φ hΦ_perp hpart hH_perp hne b hx]
  calc ‖(sternheimerMatrix Φ Hρ εn).pinv.toEuclideanLin
          (b - (sternheimerMatrix Φ Hρ εn).toEuclideanLin x_tilde)‖
      ≤ ‖(sternheimerMatrix Φ Hρ εn).pinv‖ *
          ‖b - (sternheimerMatrix Φ Hρ εn).toEuclideanLin x_tilde‖ :=
        norm_toEuclideanLin_le_l2_opNorm (sternheimerMatrix Φ Hρ εn).pinv _
    _ ≤ (ε_next - εn)⁻¹ * τcg :=
        mul_le_mul (l2_opNorm_pinv_sternheimerMatrix_le Φ hΦ_perp hpart hH_perp hlt hle) hres
          (norm_nonneg _) (inv_nonneg.mpr (sub_pos.mpr hlt).le)
    _ = τcg / (ε_next - εn) := by rw [inv_mul_eq_div]
/-- Combined exact Sternheimer solvability and error bound for `b, x_tilde` in
`range(unoccupiedProj Φ)`. -/
theorem sternheimer_exact_and_error_bound (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {εn ε_next τcg : ℝ} (hlt : εn < ε_next) (hle : ∀ j : Fin Nunocc, ε_next ≤ ε_unocc j)
    {b x_tilde : EuclideanSpace ℂ (Fin Nb)} (hb : (unoccupiedProj Φ).toEuclideanLin b = b)
    (hx : (unoccupiedProj Φ).toEuclideanLin x_tilde = x_tilde)
    (hres : ‖b - (sternheimerMatrix Φ Hρ εn).toEuclideanLin x_tilde‖ ≤ τcg) :
    (sternheimerMatrix Φ Hρ εn).toEuclideanLin
        ((sternheimerMatrix Φ Hρ εn).pinv.toEuclideanLin b) = b ∧
      (sternheimerMatrix Φ Hρ εn).pinv.toEuclideanLin b - x_tilde =
        (sternheimerMatrix Φ Hρ εn).pinv.toEuclideanLin
          (b - (sternheimerMatrix Φ Hρ εn).toEuclideanLin x_tilde) ∧
      ‖(sternheimerMatrix Φ Hρ εn).pinv.toEuclideanLin b - x_tilde‖ ≤ τcg / (ε_next - εn) := by
  have hne : ∀ j : Fin Nunocc, εn ≠ ε_unocc j := fun j ↦ (hlt.trans_le (hle j)).ne
  exact ⟨WithLp.ofLp_injective 2 (sternheimerMatrix_pinv_mulVec_spec Φ hΦ_perp hpart hH_perp hne
      (congr_arg (WithLp.ofLp (p := 2)) hb)).2,
    sternheimer_error_eq_pinv_residual Φ hΦ_perp hpart hH_perp hne b hx,
    norm_sternheimer_error_le Φ hΦ_perp hpart hH_perp hlt hle hx hres⟩

end Sternheimer

/-! ### 4. Concrete `Fin 2` Subspace-Separation Witness -/
/-- Concrete `Fin 2` (`Nb = 2`, `Nocc = 1`, `Nunocc = 1`) Sternheimer witness verifying the exact
Moore–Penrose pseudoinverse, spectral norm, unique solvability in `range(unoccupiedProj Φ)`, and
strict non-uniqueness in the full space `ℂ²`. -/
theorem sternheimer_fin_two_witness :
    let Φ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![0]]
    let Φ_perp : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(0 : ℂ)], ![1]]
    let Hρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 3]
    let A := sternheimerMatrix Φ Hρ 1
    Φ.IsUnitaryCols ∧ Φ_perp.IsUnitaryCols ∧ occupiedProj Φ + occupiedProj Φ_perp = 1 ∧
      A = Matrix.of ![![(0 : ℂ), 0], ![0, 2]] ∧ A.det = 0 ∧
      A.pinv = Matrix.of ![![(0 : ℂ), 0], ![0, (2 : ℂ)⁻¹]] ∧ ‖A.pinv‖ = (2 : ℝ)⁻¹ ∧
      (∃! x : Fin 2 → ℂ, unoccupiedProj Φ *ᵥ x = x ∧ A *ᵥ x = ![(0 : ℂ), 2]) ∧
      (A *ᵥ ![(1 : ℂ), 1] = ![(0 : ℂ), 2] ∧ ![(1 : ℂ), 1] ≠ ![(0 : ℂ), 1] ∧
        unoccupiedProj Φ *ᵥ ![(1 : ℂ), 1] ≠ ![(1 : ℂ), 1]) := by
  dsimp only
  let Φ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![0]]
  let Φ_perp : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(0 : ℂ)], ![1]]
  let Hρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 3]
  have hΦ : Φ.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [Φ, Matrix.mul_apply, Fin.sum_univ_two]
  have hΦ_perp : Φ_perp.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [Φ_perp, Matrix.mul_apply, Fin.sum_univ_two]
  have hpart : occupiedProj Φ + occupiedProj Φ_perp = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ, Φ_perp, occupiedProj_apply, Matrix.mul_apply]
  have hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun _ : Fin 1 ↦ ((3 : ℝ) : ℂ)) := by
    ext i j; fin_cases j; fin_cases i <;> simp [Hρ, Φ_perp, Matrix.mul_apply, Fin.sum_univ_two]
  have hA : sternheimerMatrix Φ Hρ 1 = Matrix.of ![![(0 : ℂ), 0], ![0, 2]] := by
    rw [sternheimerMatrix_eq_spectral Φ hΦ_perp hpart hH_perp 1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ_perp, Matrix.mul_apply]; norm_num
  have hdet : (sternheimerMatrix Φ Hρ 1).det = 0 := by rw [hA]; simp [Matrix.det_fin_two]
  have hne : ∀ _ : Fin 1, (1 : ℝ) ≠ 3 := fun _ ↦ by norm_num
  have hpinv : (sternheimerMatrix Φ Hρ 1).pinv = Matrix.of ![![(0 : ℂ), 0], ![0, (2 : ℂ)⁻¹]] := by
    rw [pinv_sternheimerMatrix_eq_spectral Φ hΦ_perp hpart hH_perp hne]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ_perp, Matrix.mul_apply]; norm_num
  have hnorm : ‖(sternheimerMatrix Φ Hρ 1).pinv‖ = (2 : ℝ)⁻¹ :=
    (l2_opNorm_pinv_sternheimerMatrix_eq Φ hΦ_perp hpart hH_perp (by norm_num)
      (fun _ ↦ le_rfl)).trans (by norm_num)
  have hb : unoccupiedProj Φ *ᵥ ![(0 : ℂ), 2] = ![(0 : ℂ), 2] := by
    ext i; fin_cases i <;> simp [Φ, unoccupiedProj_apply, occupiedProj_apply, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hΦ, hΦ_perp, hpart, hA, hdet, hpinv, hnorm,
    existsUnique_sternheimer_solution_in_range Φ hΦ_perp hpart hH_perp hne hb,
    by rw [hA]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
    fun h ↦ by have h0 := congr_fun h 0; norm_num at h0,
    fun h ↦ by have h0 := congr_fun h 0; simp [unoccupiedProj_apply, occupiedProj_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0⟩

end Papers.arxiv_2505_02319
