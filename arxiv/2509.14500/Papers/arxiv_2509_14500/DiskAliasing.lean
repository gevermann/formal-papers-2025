module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Coyle, Nilima Nigam, "The whys and
   hows of conditioning of DG plane wave Trefftz methods: a single element", arXiv:2509.14500v1,
   https://arxiv.org/abs/2509.14500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselZero
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Papers.arxiv_2509_14500.DiskSpectra

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Circulant Conditioning, Multiplicity-3 Degeneracy, and Poisson Aliasing

Euclidean $\ell_2$ norms and condition numbers of circulant matrices, the accidental
multiplicity-3 degeneracy of the disk mass matrix at $p = 3$, exact Poisson aliasing and
supergeometric trapezoidal error bounds, and exact Bessel Fourier series for `diskMassGenFun`
(Section 3 of Joseph Coyle and Nilima Nigam, *"The whys and hows of conditioning of DG plane wave
Trefftz methods: a single element"*, `arXiv:2509.14500v1`), under standard Lean axioms.

## Main declarations

- **Circulant norms, condition numbers, and `p = 3` degeneracy**: `l2_opNorm_spectralCirculant`,
  `isUnit_spectralCirculant_iff`, `IsCirculantMatrix.l2_opNorm_eq_sup'`,
  `l2CondNumber_spectralCirculant`, `IsCirculantMatrix.l2CondNumber_eq_div`,
  `norm_circulantEig_div_le_l2CondNumber_diskMassMatrix`, `diskMassMatrix_fin3_triple_degeneracy`.
- **Poisson aliasing and trapezoidal error**: `poisson_aliasing_fourierSeries`,
  `fourierCoeff_eq_of_hasSum`, `trapezoidal_aliasing_error`,
  `norm_trapezoidal_aliasing_error_le_exp_strip`,
  `norm_trapezoidal_aliasing_error_zero_le_exp_strip`, `hasSum_besselJ_two_mul_sin_half`,
  `hasSum_diskMassGenFun`, `circulantEig_diskMassMatrix_eq_tsum_besselJ`,
  `norm_circulantEig_diskMassMatrix_sub_fourier_le_exp_strip`.

## Formalization Notes

- Lines 472 and Theorems 3.3–3.5 claim $\lambda_0$ and $\lambda_{p/2}$ are always simple and the
  remaining eigenvalues have multiplicity $2$; `diskMassMatrix_fin3_triple_degeneracy` refutes
  this at $p = 3$, $h = 1$, $\kappa = j_{0,1} / \sqrt{3}$.
- Line 580 writes the supergeometric trapezoidal bound denominator as $e^{a p - 1}$ instead of
  $e^{a p} - 1$ (`norm_trapezoidal_aliasing_error_zero_le_exp_strip`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14500

open Complex Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Spectral Norm and Condition Number of Circulant Matrices -/

private lemma norm_pi_fin_eq_sup' {p : ℕ} [NeZero p] (d : Fin p → ℂ) :
    ‖d‖ = Finset.univ.sup' Finset.univ_nonempty (fun q ↦ ‖d q‖) :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (Finset.le_sup'_of_le _ (Finset.mem_univ 0)
      (norm_nonneg (d 0)))).mpr fun q ↦ Finset.le_sup' (fun q ↦ ‖d q‖) (Finset.mem_univ q))
    (Finset.sup'_le _ _ fun q _ ↦ norm_le_pi_norm d q)

/-- Euclidean $\ell_2$ operator norm of `spectralCirculant d`:
$\|\mathtt{U} \, \mathrm{diag}(d) \, \mathtt{U}^*\|_2 = \max_q |d_q|$. -/
theorem l2_opNorm_spectralCirculant {p : ℕ} [NeZero p] (d : Fin p → ℂ) :
    ‖spectralCirculant d‖ = Finset.univ.sup' Finset.univ_nonempty (fun q ↦ ‖d q‖) := by
  let U : Matrix.unitaryGroup (Fin p) ℂ := ⟨unitaryDFT p, unitaryDFT_mem_unitaryGroup p⟩
  have hspec : spectralCirculant d = (U : Matrix (Fin p) (Fin p) ℂ) * (Matrix.diagonal d *
      ((star U : Matrix.unitaryGroup (Fin p) ℂ) : Matrix (Fin p) (Fin p) ℂ)) := by
    rw [spectralCirculant_def, Matrix.mul_assoc]; rfl
  rw [hspec, CStarRing.norm_coe_unitary_mul, CStarRing.norm_mul_coe_unitary,
    Matrix.l2_opNorm_diagonal, norm_pi_fin_eq_sup']

/-- A synthesized circulant matrix `spectralCirculant d` is nonsingular iff `∀ q, d q ≠ 0`. -/
theorem isUnit_spectralCirculant_iff {p : ℕ} [NeZero p] (d : Fin p → ℂ) :
    IsUnit (spectralCirculant d) ↔ ∀ q : Fin p, d q ≠ 0 := by
  let U : Matrix.unitaryGroup (Fin p) ℂ := ⟨unitaryDFT p, unitaryDFT_mem_unitaryGroup p⟩
  rw [Matrix.isUnit_iff_isUnit_det, spectralCirculant_def]
  change IsUnit ((U : Matrix (Fin p) (Fin p) ℂ) * Matrix.diagonal d *
      ((star U : Matrix.unitaryGroup (Fin p) ℂ) : Matrix (Fin p) (Fin p) ℂ)).det ↔ _
  rw [Matrix.det_mul, Matrix.det_mul, IsUnit.mul_iff, IsUnit.mul_iff, Matrix.det_diagonal,
    and_iff_left (Matrix.UnitaryGroup.det_isUnit (star U)),
    and_iff_right (Matrix.UnitaryGroup.det_isUnit U), isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp

/-- Euclidean $\ell_2$ operator norm of a circulant matrix `C` equals `max_q ‖circulantEig C q‖`. -/
theorem IsCirculantMatrix.l2_opNorm_eq_sup' {p : ℕ} [NeZero p]
    {C : Matrix (Fin p) (Fin p) ℂ} (hC : IsCirculantMatrix C) :
    ‖C‖ = Finset.univ.sup' Finset.univ_nonempty (fun q ↦ ‖circulantEig C q‖) := by
  conv_lhs => rw [hC.eq_spectralCirculant]
  exact l2_opNorm_spectralCirculant (circulantEig C)

/-- A circulant matrix `C` is nonsingular if and only if all `circulantEig C q` are nonzero. -/
theorem IsCirculantMatrix.isUnit_iff_circulantEig_ne_zero {p : ℕ} [NeZero p]
    {C : Matrix (Fin p) (Fin p) ℂ} (hC : IsCirculantMatrix C) :
    IsUnit C ↔ ∀ q : Fin p, circulantEig C q ≠ 0 := by
  conv_lhs => rw [hC.eq_spectralCirculant]
  exact isUnit_spectralCirculant_iff (circulantEig C)

/-- Exact Euclidean condition number of `spectralCirculant d` when `∀ q, d q ≠ 0`. -/
theorem l2CondNumber_spectralCirculant {p : ℕ} [NeZero p] {d : Fin p → ℂ}
    (hd : ∀ q : Fin p, d q ≠ 0) :
    (spectralCirculant d).l2CondNumber =
      (Finset.univ.sup' Finset.univ_nonempty (fun q ↦ ‖d q‖)) /
        (Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖d q‖)) := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖d q‖)
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun q _ ↦ norm_pos_iff.mpr (hd q)
  obtain ⟨q₀, -, hq₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun q ↦ ‖d q‖)
  have hinv_norm : ‖(spectralCirculant d)⁻¹‖ = m⁻¹ := by
    rw [inv_spectralCirculant hd, l2_opNorm_spectralCirculant]
    refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_) ?_
    · simpa [norm_inv] using inv_anti₀ hm_pos (Finset.inf'_le (fun q ↦ ‖d q‖) (Finset.mem_univ q))
    · have hle := Finset.le_sup' (fun q ↦ ‖d⁻¹ q‖) (Finset.mem_univ q₀)
      change ‖(d q₀)⁻¹‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun q ↦ ‖d⁻¹ q‖) at hle
      rwa [norm_inv, ← hq₀] at hle
  rw [Matrix.l2CondNumber_def, l2_opNorm_spectralCirculant, hinv_norm, div_eq_mul_inv]

/-- Every ratio `‖d q₁‖ / ‖d q₂‖` is bounded above by `(spectralCirculant d).l2CondNumber`. -/
theorem norm_div_norm_le_l2CondNumber_spectralCirculant {p : ℕ} [NeZero p] {d : Fin p → ℂ}
    (hd : ∀ q : Fin p, d q ≠ 0) (q₁ q₂ : Fin p) :
    ‖d q₁‖ / ‖d q₂‖ ≤ (spectralCirculant d).l2CondNumber := by
  rw [l2CondNumber_spectralCirculant hd]
  exact div_le_div₀ (Finset.le_sup'_of_le _ (Finset.mem_univ q₁) (norm_nonneg _))
    (Finset.le_sup' (fun q ↦ ‖d q‖) (Finset.mem_univ q₁))
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun q _ ↦ norm_pos_iff.mpr (hd q))
    (Finset.inf'_le (fun q ↦ ‖d q‖) (Finset.mem_univ q₂))

/-- Exact Euclidean condition number of any nonsingular circulant matrix `C`. -/
theorem IsCirculantMatrix.l2CondNumber_eq_div {p : ℕ} [NeZero p]
    {C : Matrix (Fin p) (Fin p) ℂ} (hC : IsCirculantMatrix C) (hunit : IsUnit C) :
    C.l2CondNumber =
      (Finset.univ.sup' Finset.univ_nonempty (fun q ↦ ‖circulantEig C q‖)) /
        (Finset.univ.inf' Finset.univ_nonempty (fun q ↦ ‖circulantEig C q‖)) := by
  have heig := hC.isUnit_iff_circulantEig_ne_zero.mp hunit
  conv_lhs => rw [hC.eq_spectralCirculant]
  exact l2CondNumber_spectralCirculant heig

/-- For any nonsingular circulant matrix `C`,
`‖circulantEig C q₁‖ / ‖circulantEig C q₂‖ ≤ C.l2CondNumber`. -/
theorem IsCirculantMatrix.norm_circulantEig_div_le_l2CondNumber {p : ℕ} [NeZero p]
    {C : Matrix (Fin p) (Fin p) ℂ} (hC : IsCirculantMatrix C) (hunit : IsUnit C)
    (q₁ q₂ : Fin p) : ‖circulantEig C q₁‖ / ‖circulantEig C q₂‖ ≤ C.l2CondNumber := by
  have heig := hC.isUnit_iff_circulantEig_ne_zero.mp hunit
  conv_rhs => rw [hC.eq_spectralCirculant]
  exact norm_div_norm_le_l2CondNumber_spectralCirculant heig q₁ q₂

/-- For any nonsingular circulant matrix `C` and mode `q`,
`‖C‖ / ‖circulantEig C q‖ ≤ C.l2CondNumber`. -/
theorem IsCirculantMatrix.l2_opNorm_div_norm_circulantEig_le_l2CondNumber {p : ℕ} [NeZero p]
    {C : Matrix (Fin p) (Fin p) ℂ} (hC : IsCirculantMatrix C) (hunit : IsUnit C) (q : Fin p) :
    ‖C‖ / ‖circulantEig C q‖ ≤ C.l2CondNumber := by
  rw [hC.l2_opNorm_eq_sup', hC.l2CondNumber_eq_div hunit]
  have heig := hC.isUnit_iff_circulantEig_ne_zero.mp hunit
  exact div_le_div₀ (Finset.le_sup'_of_le _ (Finset.mem_univ q) (norm_nonneg _)) le_rfl
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ norm_pos_iff.mpr (heig r))
    (Finset.inf'_le (fun r ↦ ‖circulantEig C r‖) (Finset.mem_univ q))

/-- Eigenvalue-ratio lower bound on `(diskMassMatrix κ h p).l2CondNumber` (`h > 0`, `κ ≠ 0`). -/
theorem norm_circulantEig_div_le_l2CondNumber_diskMassMatrix {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h)
    {p : ℕ} [NeZero p] (q₁ q₂ : Fin p) :
    ‖circulantEig (diskMassMatrix κ h p) q₁‖ / ‖circulantEig (diskMassMatrix κ h p) q₂‖ ≤
      (diskMassMatrix κ h p).l2CondNumber :=
  (isCirculantMatrix_diskMassMatrix hh p).norm_circulantEig_div_le_l2CondNumber
    (posDef_diskMassMatrix hκ hh p).isUnit q₁ q₂

/-- Eigenvalue-ratio lower bound on `(diskCrossMatrix κ h p).l2CondNumber` when nonsingular. -/
theorem norm_circulantEig_div_le_l2CondNumber_diskCrossMatrix {κ h : ℝ} (hh : 0 < h)
    {p : ℕ} [NeZero p] (hunit : IsUnit (diskCrossMatrix κ h p)) (q₁ q₂ : Fin p) :
    ‖circulantEig (diskCrossMatrix κ h p) q₁‖ / ‖circulantEig (diskCrossMatrix κ h p) q₂‖ ≤
      (diskCrossMatrix κ h p).l2CondNumber :=
  (isCirculantMatrix_diskCrossMatrix hh p).norm_circulantEig_div_le_l2CondNumber hunit q₁ q₂

/-- Eigenvalue-ratio lower bound on `(diskStiffnessMatrix κ h p).l2CondNumber` when nonsingular. -/
theorem norm_circulantEig_div_le_l2CondNumber_diskStiffnessMatrix {κ h : ℝ} (hh : 0 < h)
    {p : ℕ} [NeZero p] (hunit : IsUnit (diskStiffnessMatrix κ h p)) (q₁ q₂ : Fin p) :
    ‖circulantEig (diskStiffnessMatrix κ h p) q₁‖ /
        ‖circulantEig (diskStiffnessMatrix κ h p) q₂‖ ≤
      (diskStiffnessMatrix κ h p).l2CondNumber :=
  (isCirculantMatrix_diskStiffnessMatrix hh p).norm_circulantEig_div_le_l2CondNumber hunit q₁ q₂

/-- Eigenvalue-ratio lower bound on `(diskSystemMatrix κ h p).l2CondNumber` (`h > 0`, `κ ≠ 0`). -/
theorem norm_circulantEig_div_le_l2CondNumber_diskSystemMatrix {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h)
    {p : ℕ} [NeZero p] (q₁ q₂ : Fin p) :
    ‖circulantEig (diskSystemMatrix κ h p) q₁‖ / ‖circulantEig (diskSystemMatrix κ h p) q₂‖ ≤
      (diskSystemMatrix κ h p).l2CondNumber :=
  (isCirculantMatrix_diskSystemMatrix hh p).norm_circulantEig_div_le_l2CondNumber
    (posDef_diskSystemMatrix hκ hh p).isUnit q₁ q₂

/-- **Accidental multiplicity-3 degeneracy at `p = 3`**: choosing `κ = j_{0,1} / √3` on `h = 1`
makes `diskMassMatrix κ 1 3 = (2π) • I`, giving eigenvalue `2π` algebraic multiplicity `3`. -/
theorem diskMassMatrix_fin3_triple_degeneracy :
    let κ : ℝ := Real.besselJNatZero 0 1 / Real.sqrt 3
    0 < κ ∧
      diskMassMatrix κ 1 3 = (2 * Real.pi : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
      (∀ q : Fin 3, circulantEig (diskMassMatrix κ 1 3) q = (2 * Real.pi : ℂ)) ∧
      (diskMassMatrix κ 1 3).charpoly.roots.count (2 * Real.pi : ℂ) = 3 := by
  dsimp only
  set z₀ : ℝ := Real.besselJNatZero 0 1
  set κ : ℝ := z₀ / Real.sqrt 3
  have hz₀_pos : 0 < z₀ := Real.besselJNatZero_pos 0 (by omega)
  have hκ_pos : 0 < κ := div_pos hz₀_pos (Real.sqrt_pos.mpr (by norm_num))
  have hJ0_z₀ : Real.besselJ 0 z₀ = 0 := by simpa using Real.besselJ_besselJNatZero 0 (by omega)
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hgen0 : diskMassGenFun κ 1 (dirAngle 3 0) = 2 * Real.pi := by
    simp [diskMassGenFun_def, dirAngle_zero]
  have hgen1 : diskMassGenFun κ 1 (dirAngle 3 1) = 0 := by
    have hang : dirAngle 3 1 / 2 = Real.pi / 3 := by rw [dirAngle_def]; norm_num; ring
    have harg : 2 * κ * 1 * Real.sin (dirAngle 3 1 / 2) = z₀ := by
      rw [hang, Real.sin_pi_div_three]; dsimp [κ]; field_simp [hs]
    rw [diskMassGenFun_def, harg, hJ0_z₀, mul_zero]
  have hgen2 : diskMassGenFun κ 1 (dirAngle 3 2) = 0 := by
    have hang : dirAngle 3 2 / 2 = Real.pi - Real.pi / 3 := by rw [dirAngle_def]; norm_num; ring
    have harg : 2 * κ * 1 * Real.sin (dirAngle 3 2 / 2) = z₀ := by
      rw [hang, Real.sin_pi_sub, Real.sin_pi_div_three]; dsimp [κ]; field_simp [hs]
    rw [diskMassGenFun_def, harg, hJ0_z₀, mul_zero]
  have hrow : (fun j : Fin 3 ↦ (diskMassGenFun κ 1 (dirAngle 3 j.1) : ℂ)) =
      fun j : Fin 3 ↦ if j = 0 then (2 * Real.pi : ℂ) else 0 := funext fun j ↦ by
    fin_cases j
    · change (diskMassGenFun κ 1 (dirAngle 3 0) : ℂ) = _; rw [hgen0]; simp
    · change (diskMassGenFun κ 1 (dirAngle 3 1) : ℂ) = _; rw [hgen1]; simp
    · change (diskMassGenFun κ 1 (dirAngle 3 2) : ℂ) = _; rw [hgen2]; simp
  have hmat : diskMassMatrix κ 1 3 = (2 * Real.pi : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [diskMassMatrix_eq_rowCirculant one_pos 3, hrow]
    ext m ℓ; fin_cases m <;> fin_cases ℓ <;> simp [Matrix.rowCirculant_apply]
  have heig : ∀ q : Fin 3, circulantEig (diskMassMatrix κ 1 3) q = (2 * Real.pi : ℂ) := fun q ↦ by
    rw [circulantEig_diskMassMatrix one_pos q, Fin.sum_univ_three]
    change (diskMassGenFun κ 1 (dirAngle 3 0) : ℂ) * _ +
      (diskMassGenFun κ 1 (dirAngle 3 1) : ℂ) * _ +
      (diskMassGenFun κ 1 (dirAngle 3 2) : ℂ) * _ = _
    rw [hgen0, hgen1, hgen2]; simp
  have hcount : (diskMassMatrix κ 1 3).charpoly.roots.count (2 * Real.pi : ℂ) = 3 := by
    rw [roots_charpoly_eq_map_circulantEig (isCirculantMatrix_diskMassMatrix one_pos 3),
      show Finset.univ.val.map (circulantEig (diskMassMatrix κ 1 3)) =
        Finset.univ.val.map (fun _ : Fin 3 ↦ (2 * Real.pi : ℂ)) from
        Multiset.map_congr rfl fun q _ ↦ heig q,
      Multiset.map_const', Multiset.count_replicate]
    simp
  exact ⟨hκ_pos, hmat, heig, hcount⟩

/-! ### 2. Poisson Aliasing, Strip Decay, and Disk Bessel Fourier Series -/

private lemma sum_cexp_sub_dirAngle_eq_ite {p : ℕ} [NeZero p] (k L : ℤ) :
    ∑ j : Fin p, Complex.exp (Complex.I * ((k - L : ℤ) : ℂ) * (dirAngle p j.1 : ℂ)) =
      if (p : ℤ) ∣ (k - L) then (p : ℂ) else 0 := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  split_ifs with hdvd
  · rcases hdvd with ⟨m, hm⟩
    have hterm : ∀ j : Fin p,
        Complex.exp (Complex.I * ((k - L : ℤ) : ℂ) * (dirAngle p j.1 : ℂ)) = 1 := fun j ↦ by
      rw [show Complex.I * ((k - L : ℤ) : ℂ) * (dirAngle p j.1 : ℂ) =
          ((m * (j.1 : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          rw [hm, dirAngle_def]; push_cast; field_simp [hpC],
        Complex.exp_int_mul_two_pi_mul_I]
    calc ∑ j : Fin p, Complex.exp (Complex.I * ((k - L : ℤ) : ℂ) * (dirAngle p j.1 : ℂ))
        = ∑ _j : Fin p, (1 : ℂ) := Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = (p : ℂ) := by simp
  · let z : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k - L : ℤ) : ℂ) / (p : ℂ))
    have hz_pow : z ^ p = 1 := by
      rw [← Complex.exp_nat_mul, show (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((k - L : ℤ) : ℂ) /
          (p : ℂ)) = ((k - L : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by field_simp [hpC],
        Complex.exp_int_mul_two_pi_mul_I]
    have hz_ne_one : z ≠ 1 := fun hz1 ↦ by
      rcases Complex.exp_eq_one_iff.mp hz1 with ⟨m, hm⟩
      have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hpiC) Complex.I_ne_zero
      have hkm : ((k - L : ℤ) : ℂ) = ((m * (p : ℤ) : ℤ) : ℂ) := by
        apply mul_left_cancel₀ h2piI
        rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k - L : ℤ) : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I * ((k - L : ℤ) : ℂ) / (p : ℂ)) * (p : ℂ) by
            field_simp [hpC], hm]; push_cast; ring
      exact hdvd ⟨m, by rw [Int.cast_injective hkm, mul_comm]⟩
    have hterm : ∀ j : Fin p,
        Complex.exp (Complex.I * ((k - L : ℤ) : ℂ) * (dirAngle p j.1 : ℂ)) = z ^ j.1 := fun j ↦ by
      dsimp [z]; rw [← Complex.exp_nat_mul, dirAngle_def]; congr 1; push_cast; ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ z ^ j), geom_sum_eq hz_ne_one, hz_pow, sub_self,
      zero_div]

private lemma integral_cexp_int_two_pi (n : ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (n : ℂ) * x)) =
      if n = 0 then 2 * (Real.pi : ℂ) else 0 := by
  split_ifs with hn
  · subst hn; simp [Complex.real_smul]
  · have hIn : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    let F : ℝ → ℂ := fun x ↦ (Complex.I * (n : ℂ))⁻¹ * Complex.exp (Complex.I * (n : ℂ) * x)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (n : ℂ) * x)) x := fun x _ ↦ by
      have hd1 : HasDerivAt (fun y : ℝ ↦ Complex.I * (n : ℂ) * (y : ℂ))
          (Complex.I * (n : ℂ)) x := by
        simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (n : ℂ))
      refine (((Complex.hasDerivAt_exp _).comp x hd1).const_mul _).congr_deriv ?_
      field_simp [hIn]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    dsimp [F]
    rw [show Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- **Exact Poisson aliasing formula** for any Fourier series. -/
theorem poisson_aliasing_fourierSeries {p : ℕ} [NeZero p] {c : ℤ → ℂ} {f : ℝ → ℂ}
    (hf : ∀ x : ℝ, HasSum (fun k : ℤ ↦ c k * Complex.exp (Complex.I * (k : ℂ) * x)) (f x))
    (L : ℤ) :
    ∑ j : Fin p, f (dirAngle p j.1) *
        Complex.exp (-Complex.I * (L : ℂ) * (dirAngle p j.1 : ℂ)) =
      (p : ℂ) * ∑' m : ℤ, c (L + m * p) := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin p)),
      HasSum (fun k : ℤ ↦
        c k * Complex.exp (Complex.I * ((k - L : ℤ) : ℂ) * (dirAngle p j.1 : ℂ)))
        (f (dirAngle p j.1) * Complex.exp (-Complex.I * (L : ℂ) * (dirAngle p j.1 : ℂ))) := by
    intro j _
    refine ((hf (dirAngle p j.1)).mul_right _).congr_fun fun k ↦ ?_
    rw [mul_assoc (c k), ← Complex.exp_add]; congr 2; push_cast; ring
  have hreorg : HasSum (fun k : ℤ ↦ if (p : ℤ) ∣ (k - L) then (p : ℂ) * c k else 0)
      (∑ j : Fin p, f (dirAngle p j.1) *
        Complex.exp (-Complex.I * (L : ℂ) * (dirAngle p j.1 : ℂ))) := by
    refine (hasSum_sum hterm).congr_fun fun k ↦ ?_
    rw [← Finset.mul_sum, sum_cexp_sub_dirAngle_eq_ite]
    split_ifs <;> ring
  let e : ℤ → ℤ := fun m ↦ L + m * p
  have he_inj : Function.Injective e := fun _ _ h ↦
    mul_right_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne p)) (add_left_cancel h)
  have he_zero : ∀ k ∉ Set.range e, (if (p : ℤ) ∣ (k - L) then (p : ℂ) * c k else 0) = 0 := by
    intro k hk; refine ite_eq_right_iff.mpr fun ⟨m, hm⟩ ↦ False.elim (hk ⟨m, ?_⟩)
    dsimp [e]; linarith
  have hsub : HasSum (fun m : ℤ ↦ (p : ℂ) * c (L + m * p))
      (∑ j : Fin p, f (dirAngle p j.1) *
        Complex.exp (-Complex.I * (L : ℂ) * (dirAngle p j.1 : ℂ))) := by
    refine ((he_inj.hasSum_iff he_zero).mpr hreorg).congr_fun fun m ↦ ?_
    dsimp [Function.comp_def, e]
    simp only [show (p : ℤ) ∣ L + m * p - L from ⟨m, by ring⟩, ↓reduceIte]
  exact hsub.tsum_eq.symm.trans (tsum_mul_left (f := fun m : ℤ ↦ c (L + m * p)))

/-- Recovery of the `L`-th Fourier coefficient from an absolutely convergent Fourier series. -/
theorem fourierCoeff_eq_of_hasSum {c : ℤ → ℂ} (hc : Summable (fun k : ℤ ↦ ‖c k‖)) {f : ℝ → ℂ}
    (hf : ∀ x : ℝ, HasSum (fun k : ℤ ↦ c k * Complex.exp (Complex.I * (k : ℂ) * x)) (f x))
    (L : ℤ) :
    ((2 * (Real.pi : ℂ))⁻¹ *
        ∫ x in (0 : ℝ)..(2 * Real.pi), f x * Complex.exp (-Complex.I * (L : ℂ) * x)) =
      c L := by
  have hdom : HasSum (fun k : ℤ ↦ ∫ x in (0 : ℝ)..(2 * Real.pi),
        c k * Complex.exp (Complex.I * ((k - L : ℤ) : ℂ) * x))
      (∫ x in (0 : ℝ)..(2 * Real.pi), f x * Complex.exp (-Complex.I * (L : ℂ) * x)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ ‖c k‖) (fun k ↦ by fun_prop) (fun k ↦ ae_of_all _ fun x _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ hc) intervalIntegrable_const (ae_of_all _ fun x _ ↦ ?_)
    · rw [norm_mul, show Complex.I * ((k - L : ℤ) : ℂ) * (x : ℂ) =
          ((((k - L : ℤ) * x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · refine ((hf x).mul_right _).congr_fun fun k ↦ ?_
      rw [mul_assoc (c k), ← Complex.exp_add]; congr 2; push_cast; ring
  have heval : ∀ k : ℤ,
      (∫ x in (0 : ℝ)..(2 * Real.pi), c k * Complex.exp (Complex.I * ((k - L : ℤ) : ℂ) * x)) =
        if k = L then 2 * (Real.pi : ℂ) * c L else 0 := fun k ↦ by
    rw [intervalIntegral.integral_const_mul, integral_cexp_int_two_pi (k - L)]
    by_cases hk : k = L
    · subst hk; simp; ring
    · simp [hk, sub_ne_zero.mpr hk]
  simp_rw [heval] at hdom
  have hsingle := (hasSum_ite_eq L (2 * (Real.pi : ℂ) * c L)).unique hdom
  have h2pi : 2 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← hsingle, inv_mul_cancel_left₀ h2pi]

/-- **Exact trapezoidal quadrature error** $I_{L,p} - I_L = p \sum_{m \ne 0} c_{L + mp}$. -/
theorem trapezoidal_aliasing_error {p : ℕ} [NeZero p] {c : ℤ → ℂ}
    (hc : Summable (fun k : ℤ ↦ ‖c k‖)) {f : ℝ → ℂ}
    (hf : ∀ x : ℝ, HasSum (fun k : ℤ ↦ c k * Complex.exp (Complex.I * (k : ℂ) * x)) (f x))
    (L : ℤ) :
    (∑ j : Fin p, f (dirAngle p j.1) *
          Complex.exp (-Complex.I * (L : ℂ) * (dirAngle p j.1 : ℂ))) -
        ((p : ℂ) / (2 * (Real.pi : ℂ))) *
          ∫ x in (0 : ℝ)..(2 * Real.pi), f x * Complex.exp (-Complex.I * (L : ℂ) * x) =
      (p : ℂ) * ∑' m : ℤ, if m = 0 then 0 else c (L + m * p) := by
  have hI : ((p : ℂ) / (2 * (Real.pi : ℂ))) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), f x * Complex.exp (-Complex.I * (L : ℂ) * x) =
      (p : ℂ) * c L := by
    rw [div_eq_mul_inv, mul_assoc, fourierCoeff_eq_of_hasSum hc hf L]
  rw [poisson_aliasing_fourierSeries hf L, hI, ← mul_sub]
  congr 1
  have he_inj : Function.Injective (fun m : ℤ ↦ L + m * p) := fun _ _ h ↦
    mul_right_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne p)) (add_left_cancel h)
  have hs₁ := hc.of_norm.comp_injective he_inj
  have hs₂ := (hasSum_ite_eq (0 : ℤ) (c L)).summable
  have hsub := hs₁.tsum_sub hs₂
  dsimp only [Function.comp_def] at hsub
  rw [show c L = ∑' m : ℤ, (if m = 0 then c L else 0) from
    (hasSum_ite_eq (0 : ℤ) (c L)).tsum_eq.symm, ← hsub]
  refine tsum_congr fun m ↦ by by_cases hm : m = 0 <;> simp [hm]

private lemma summable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ ↦ Real.exp (-a * (|k| : ℝ))) := by
  have hlt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-a * (n : ℝ))) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _) hlt).congr
      fun n ↦ by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun n ↦ by simp, hnat.congr fun n ↦ by simp⟩

/-- **Supergeometric strip decay bound (Trefethen 2014 / Weideman)** for `0 ≤ L`. -/
theorem norm_trapezoidal_aliasing_error_le_exp_strip {p : ℕ} [NeZero p] {c : ℤ → ℂ} {f : ℝ → ℂ}
    {M a : ℝ} (hM : 0 ≤ M) (ha : 0 < a)
    (hc_bound : ∀ k : ℤ, ‖c k‖ ≤ M * Real.exp (-a * (|k| : ℝ)))
    (hf : ∀ x : ℝ, HasSum (fun k : ℤ ↦ c k * Complex.exp (Complex.I * (k : ℂ) * x)) (f x))
    {L : ℤ} (hL0 : 0 ≤ L) :
    ‖(∑ j : Fin p, f (dirAngle p j.1) *
          Complex.exp (-Complex.I * (L : ℂ) * (dirAngle p j.1 : ℂ))) -
        ((p : ℂ) / (2 * (Real.pi : ℂ))) *
          ∫ x in (0 : ℝ)..(2 * Real.pi), f x * Complex.exp (-Complex.I * (L : ℂ) * x)‖ ≤
      2 * (p : ℝ) * M * Real.exp (-a * ((p : ℝ) - L)) / (1 - Real.exp (-a * (p : ℝ))) := by
  have hc_sum : Summable (fun k : ℤ ↦ ‖c k‖) :=
    ((summable_exp_neg_mul_abs ha).mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hc_bound
  rw [trapezoidal_aliasing_error hc_sum hf L, norm_mul, Complex.norm_natCast]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  set r : ℝ := Real.exp (-a * (p : ℝ))
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have he_inj : Function.Injective (fun m : ℤ ↦ L + m * p) := fun _ _ h ↦
    mul_right_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne p)) (add_left_cancel h)
  have hnorm_sum : Summable (fun m : ℤ ↦ ‖if m = 0 then (0 : ℂ) else c (L + m * p)‖) :=
    (hc_sum.comp_injective he_inj).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
      dsimp [Function.comp_def]; split_ifs <;> simp
  let B : ℤ → ℝ := fun m ↦
    if m = 0 then 0 else M * Real.exp (-a * ((p : ℝ) - L)) * r ^ (m.natAbs - 1)
  have hB_pos : HasSum (fun n : ℕ ↦ M * Real.exp (-a * ((p : ℝ) - L)) * r ^ n)
      (M * Real.exp (-a * ((p : ℝ) - L)) / (1 - r)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one (Real.exp_nonneg _) hr_lt_one).mul_left
      (M * Real.exp (-a * ((p : ℝ) - L)))
  have hB_sum : HasSum B (2 * M * Real.exp (-a * ((p : ℝ) - L)) / (1 - r)) := by
    have h1 : HasSum (fun n : ℕ ↦ B ((n : ℤ) + 1))
        (M * Real.exp (-a * ((p : ℝ) - L)) / (1 - r)) :=
      hB_pos.congr_fun fun n ↦ by
        have hcast : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
        dsimp [B]
        simp only [hcast, show ((n + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte, Int.natAbs_natCast,
          Nat.add_sub_cancel]
    have h2 : HasSum (fun n : ℕ ↦ B (-((n : ℤ) + 1)))
        (M * Real.exp (-a * ((p : ℝ) - L)) / (1 - r)) :=
      hB_pos.congr_fun fun n ↦ by
        have hcast : -((n : ℤ) + 1) = -(((n + 1 : ℕ) : ℤ)) := by push_cast; ring
        dsimp [B]
        simp only [hcast, show -(((n + 1 : ℕ) : ℤ)) ≠ 0 by omega, ↓reduceIte, Int.natAbs_neg,
          Int.natAbs_natCast, Nat.add_sub_cancel]
    have hraw := h1.of_add_one_of_neg_add_one h2
    have hB0 : B 0 = 0 := by simp [B]
    have hsum_eq : M * Real.exp (-a * ((p : ℝ) - L)) / (1 - r) + B 0 +
          M * Real.exp (-a * ((p : ℝ) - L)) / (1 - r) =
        2 * M * Real.exp (-a * ((p : ℝ) - L)) / (1 - r) := by
      rw [hB0]; ring
    rwa [hsum_eq] at hraw
  have hle_B : ∀ m : ℤ, ‖if m = 0 then (0 : ℂ) else c (L + m * p)‖ ≤ B m := fun m ↦ by
    by_cases hm : m = 0
    · subst hm; simp [B]
    · simp only [hm, ↓reduceIte, B]
      refine (hc_bound (L + m * p)).trans ?_
      have habs_ge :
          ((p : ℝ) - L) + ((m.natAbs - 1 : ℕ) : ℝ) * (p : ℝ) ≤ (|L + m * (p : ℤ)| : ℝ) := by
        have hpos_m : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
        have hZ : (p : ℤ) - L + ((m.natAbs - 1 : ℕ) : ℤ) * (p : ℤ) ≤ |L + m * (p : ℤ)| := by
          rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
          · have hnat : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos hm_neg.le
            have hcast : ((m.natAbs - 1 : ℕ) : ℤ) = -m - 1 := by omega
            rw [hcast]
            have hle : (p : ℤ) - L + (-m - 1) * (p : ℤ) ≤ -(L + m * (p : ℤ)) := by
              have hmp : (p : ℤ) ≤ (-m) * (p : ℤ) :=
                le_mul_of_one_le_left (by positivity) (by omega)
              linarith
            exact hle.trans (neg_le_abs _)
          · have hnat : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_pos.le
            have hcast : ((m.natAbs - 1 : ℕ) : ℤ) = m - 1 := by omega
            rw [hcast]
            have hle : (p : ℤ) - L + (m - 1) * (p : ℤ) ≤ L + m * (p : ℤ) := by linarith
            exact hle.trans (le_abs_self _)
        exact_mod_cast hZ
      have hexp_le : Real.exp (-a * (|L + m * (p : ℤ)| : ℝ)) ≤
          Real.exp (-a * ((p : ℝ) - L)) * r ^ (m.natAbs - 1) := by
        have hmul_le : -a * (|L + m * (p : ℤ)| : ℝ) ≤
            -a * ((p : ℝ) - L) + ((m.natAbs - 1 : ℕ) : ℝ) * (-a * (p : ℝ)) := by
          have := mul_le_mul_of_nonpos_left habs_ge (neg_nonpos.mpr ha.le)
          linarith
        calc Real.exp (-a * (|L + m * (p : ℤ)| : ℝ))
            ≤ Real.exp (-a * ((p : ℝ) - L) + ((m.natAbs - 1 : ℕ) : ℝ) * (-a * (p : ℝ))) :=
              Real.exp_le_exp.mpr hmul_le
          _ = Real.exp (-a * ((p : ℝ) - L)) * r ^ (m.natAbs - 1) := by
              rw [Real.exp_add, Real.exp_nat_mul]
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      exact (mul_le_mul_of_nonneg_left hexp_le hM).trans_eq (mul_assoc _ _ _).symm
  have htsum_le : ‖∑' m : ℤ, if m = 0 then (0 : ℂ) else c (L + m * p)‖ ≤
      2 * M * Real.exp (-a * ((p : ℝ) - L)) / (1 - r) :=
    (norm_tsum_le_tsum_norm hnorm_sum).trans
      ((Summable.tsum_le_tsum hle_B hnorm_sum hB_sum.summable).trans hB_sum.tsum_eq.le)
  exact (mul_le_mul_of_nonneg_left htsum_le hp_pos.le).trans_eq (by ring)

/-- Repaired $L = 0$ supergeometric trapezoidal error bound (denominator $e^{a p} - 1$). -/
theorem norm_trapezoidal_aliasing_error_zero_le_exp_strip {p : ℕ} [NeZero p] {c : ℤ → ℂ}
    {f : ℝ → ℂ} {M a : ℝ} (hM : 0 ≤ M) (ha : 0 < a)
    (hc_bound : ∀ k : ℤ, ‖c k‖ ≤ M * Real.exp (-a * (|k| : ℝ)))
    (hf : ∀ x : ℝ, HasSum (fun k : ℤ ↦ c k * Complex.exp (Complex.I * (k : ℂ) * x)) (f x)) :
    ‖(∑ j : Fin p, f (dirAngle p j.1)) -
        ((p : ℂ) / (2 * (Real.pi : ℂ))) * ∫ x in (0 : ℝ)..(2 * Real.pi), f x‖ ≤
      2 * (p : ℝ) * M / (Real.exp (a * (p : ℝ)) - 1) := by
  have h0 := norm_trapezoidal_aliasing_error_le_exp_strip (p := p) hM ha hc_bound hf
    (L := 0) le_rfl
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, sub_zero] at h0
  refine h0.trans_eq ?_
  have hap : Real.exp (-a * (p : ℝ)) = (Real.exp (a * (p : ℝ)))⁻¹ := by rw [← Real.exp_neg, neg_mul]
  have hne1 : Real.exp (a * (p : ℝ)) - 1 ≠ 0 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
    linarith [Real.one_lt_exp_iff.mpr (mul_pos ha hp_pos)]
  rw [hap]; field_simp [hne1, Real.exp_ne_zero _]

private lemma integral_besselJ_odd_two_pi (B : ℝ) {n : ℤ} (hn : Odd n) (M : ℤ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ n (B * Real.sin t) : ℂ) *
          Complex.exp (-Complex.I * ((2 * M : ℤ) : ℂ) * t)) = 0 := by
  let g : ℝ → ℂ := fun t ↦
    (Real.besselJ n (B * Real.sin t) : ℂ) * Complex.exp (-Complex.I * ((2 * M : ℤ) : ℂ) * t)
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp ((Real.continuous_besselJ_int n).comp
      (by fun_prop))).mul (by fun_prop)
  have hg_pi : ∀ t : ℝ, g (t + Real.pi) = -g t := fun t ↦ by
    dsimp [g]
    rw [Real.sin_add_pi, mul_neg, Real.besselJ_int_neg, hn.neg_one_zpow, neg_one_mul,
      show -Complex.I * ((2 * M : ℤ) : ℂ) * ((t + Real.pi : ℝ) : ℂ) =
        -Complex.I * ((2 * M : ℤ) : ℂ) * (t : ℂ) +
          ((-M : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.ofReal_neg]; ring
  have hc := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := Real.pi)
  rw [zero_add, ← two_mul] at hc
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable 0 Real.pi) (hg_cont.intervalIntegrable Real.pi (2 * Real.pi)),
    ← hc, intervalIntegral.integral_congr fun t _ ↦ hg_pi t, intervalIntegral.integral_neg,
    add_neg_cancel]

/-- Summability of the Bessel factorial majorant `(|B| / 2)^|n| / |n|!` over `ℤ`. -/
theorem summable_besselJ_bound_int (B : ℝ) :
    Summable (fun n : ℤ ↦ (|B| / 2) ^ n.natAbs / (n.natAbs.factorial : ℝ)) := by
  have hnat := Real.summable_pow_div_factorial (|B| / 2)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun m ↦ by simp, hnat.congr fun m ↦ by simp⟩

/-- Pointwise Bessel factorial bound `|J_n(B sin t)| ≤ (|B| / 2)^|n| / |n|!`. -/
theorem abs_besselJ_int_sin_le (n : ℤ) (B t : ℝ) :
    |Real.besselJ n (B * Real.sin t)| ≤ (|B| / 2) ^ n.natAbs / (n.natAbs.factorial : ℝ) := by
  have hnat : |Real.besselJ n (B * Real.sin t)| = |Real.besselJ n.natAbs (B * Real.sin t)| := by
    rcases Int.natAbs_eq n with hn | hn
    · conv_lhs => rw [hn, Int.cast_natCast]
    · conv_lhs => rw [hn, Real.besselJ_neg_int, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
        one_mul, Int.cast_natCast]
  rw [hnat]
  have harg : |B * Real.sin t / 2| ≤ |B| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg B) (Real.abs_sin_le_one t))
      two_pos.le
  exact (abs_besselJ_nat_le_pow_div_factorial n.natAbs (B * Real.sin t)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) harg _) (by positivity))

/-- Integral Bessel factorial bound `|∫_0^{2π} J_n(2 u sin t) dt| ≤ 2π |u|^|n| / |n|!`. -/
theorem abs_integral_besselJ_sin_le (n : ℤ) (u : ℝ) :
    |∫ t in (0 : ℝ)..(2 * Real.pi), Real.besselJ n (2 * u * Real.sin t)| ≤
      2 * Real.pi * (|u| ^ n.natAbs / (n.natAbs.factorial : ℝ)) := by
  refine (intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans ?_
  have hconst : (∫ _ in (0 : ℝ)..(2 * Real.pi), |u| ^ n.natAbs / (n.natAbs.factorial : ℝ)) =
      2 * Real.pi * (|u| ^ n.natAbs / (n.natAbs.factorial : ℝ)) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [← hconst]
  have hcont : Continuous fun t : ℝ ↦ Real.besselJ n (2 * u * Real.sin t) :=
    (Real.continuous_besselJ_int n).comp (by fun_prop)
  refine intervalIntegral.integral_mono_on Real.two_pi_pos.le (hcont.abs.intervalIntegrable _ _)
    intervalIntegrable_const fun t _ ↦ ?_
  have hb := abs_besselJ_int_sin_le n (2 * u) t
  have hu : |2 * u| / 2 = |u| := by
    rw [abs_mul, abs_of_pos two_pos, mul_div_cancel_left₀ _ two_ne_zero]
  rwa [hu] at hb

/-- Symmetry of the DFT kernel `exp(-i j θ_q) = exp(-i q θ_j)`. -/
theorem exp_neg_I_mul_dirAngle_comm {p : ℕ} (j q : Fin p) :
    Complex.exp (-Complex.I * (j.1 : ℂ) * (dirAngle p q.1 : ℂ)) =
      Complex.exp (-Complex.I * (q.1 : ℂ) * (dirAngle p j.1 : ℂ)) := by
  congr 1; simp [dirAngle_def]; ring

/-- Pointwise Fourier series expansion of $J_{2M}(B \sin(x/2))$. -/
theorem hasSum_besselJ_two_mul_sin_half (B : ℝ) (M : ℤ) (x : ℝ) :
    HasSum (fun k : ℤ ↦
        (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          Real.besselJ (2 * k : ℤ) (B * Real.sin t) * Real.cos (2 * M * t) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * x))
      (Real.besselJ (2 * M : ℤ) (B * Real.sin (x / 2)) : ℂ) := by
  have hcont : ∀ n : ℤ, Continuous (fun t : ℝ ↦
      (Real.besselJ n (B * Real.sin t) : ℂ) * Complex.exp (Complex.I * (n : ℂ) * ((x : ℂ) / 2)) *
        Complex.exp (-Complex.I * ((2 * M : ℤ) : ℂ) * t)) := fun n ↦
    ((Complex.continuous_ofReal.comp ((Real.continuous_besselJ_int n).comp (by fun_prop))).mul
      (by fun_prop)).mul (by fun_prop)
  have hdom : HasSum (fun n : ℤ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ n (B * Real.sin t) : ℂ) * Complex.exp (Complex.I * (n : ℂ) * ((x : ℂ) / 2)) *
          Complex.exp (-Complex.I * ((2 * M : ℤ) : ℂ) * t))
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((B * Real.sin (x / 2) : ℝ) : ℂ) * Real.sin t -
          Complex.I * ((2 * M : ℤ) : ℂ) * t)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ (|B| / 2) ^ n.natAbs / (n.natAbs.factorial : ℝ))
      (fun n ↦ (hcont n).aestronglyMeasurable.restrict) (fun n ↦ ae_of_all _ fun t _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ summable_besselJ_bound_int B) intervalIntegrable_const
      (ae_of_all _ fun t _ ↦ ?_)
    · have h1 : ‖Complex.exp (Complex.I * (n : ℂ) * ((x : ℂ) / 2))‖ = 1 := by
        rw [show Complex.I * (n : ℂ) * ((x : ℂ) / 2) = (((n : ℝ) * (x / 2) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖Complex.exp (-Complex.I * ((2 * M : ℤ) : ℂ) * (t : ℂ))‖ = 1 := by
        rw [show -Complex.I * ((2 * M : ℤ) : ℂ) * (t : ℂ) =
          ((-((2 * M : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, h1, h2, mul_one, mul_one]
      exact abs_besselJ_int_sin_le n B t
    · convert (Complex.hasSum_jacobiAnger ((B * Real.sin t : ℝ) : ℂ) (x / 2)).mul_right
        (Complex.exp (-Complex.I * ((2 * M : ℤ) : ℂ) * t)) using 1
      · ext n; rw [← Real.ofReal_besselJ_intCast, Complex.ofReal_div, Complex.ofReal_ofNat]
      · rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsum_scaled := hdom.mul_left (2 * (Real.pi : ℂ))⁻¹
  rw [(besselJ_int_eq_integral_two_pi (2 * M) (B * Real.sin (x / 2))).symm] at hsum_scaled
  have heven : Function.Injective (fun k : ℤ ↦ 2 * k) := fun _ _ h ↦
    mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h
  have hodd_zero : ∀ n ∉ Set.range (fun k : ℤ ↦ 2 * k),
      (2 * (Real.pi : ℂ))⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ n (B * Real.sin t) : ℂ) * Complex.exp (Complex.I * (n : ℂ) * ((x : ℂ) / 2)) *
          Complex.exp (-Complex.I * ((2 * M : ℤ) : ℂ) * t) = 0 := by
    intro n hn
    have hodd : Odd n := Int.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ hn ⟨k, by linarith⟩
    have hreorder : (∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ n (B * Real.sin t) : ℂ) * Complex.exp (Complex.I * (n : ℂ) * ((x : ℂ) / 2)) *
          Complex.exp (-Complex.I * ((2 * M : ℤ) : ℂ) * t)) =
        Complex.exp (Complex.I * (n : ℂ) * ((x : ℂ) / 2)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
          (Real.besselJ n (B * Real.sin t) : ℂ) *
            Complex.exp (-Complex.I * ((2 * M : ℤ) : ℂ) * t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hreorder, integral_besselJ_odd_two_pi B hodd M, mul_zero, mul_zero]
  refine ((heven.hasSum_iff hodd_zero).mpr hsum_scaled).congr_fun fun k ↦ ?_
  dsimp [Function.comp_def]
  have hreorder : (∫ t in (0 : ℝ)..(2 * Real.pi),
      (Real.besselJ (2 * k : ℤ) (B * Real.sin t) : ℂ) *
        Complex.exp (Complex.I * ((2 * k : ℤ) : ℂ) * ((x : ℂ) / 2)) *
        Complex.exp (-Complex.I * ((2 * M : ℤ) : ℂ) * t)) =
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ (2 * k : ℤ) (B * Real.sin t) : ℂ) *
          Complex.exp (-Complex.I * ((2 * M : ℤ) : ℂ) * t)) *
        Complex.exp (Complex.I * (k : ℂ) * x) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show Complex.I * ((2 * k : ℤ) : ℂ) * ((x : ℂ) / 2) = Complex.I * (k : ℂ) * (x : ℂ) by
      push_cast; ring]; ring
  rw [hreorder, ← besselFourierCoeff_swap B M k, besselFourierCoeff_eq_cos_integral B M k]
  push_cast; ring

/-- Exact pointwise Bessel Fourier series of `diskMassGenFun κ h x`. -/
theorem hasSum_diskMassGenFun (κ h x : ℝ) :
    HasSum (fun k : ℤ ↦
        ((h * ∫ t in (0 : ℝ)..(2 * Real.pi),
          Real.besselJ (2 * k : ℤ) (2 * κ * h * Real.sin t) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * x))
      (diskMassGenFun κ h x : ℂ) := by
  have hb := (hasSum_besselJ_two_mul_sin_half (2 * κ * h) 0 x).mul_left ((2 * Real.pi * h : ℝ) : ℂ)
  have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  convert hb using 1
  · ext k; simp only [Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]; push_cast
    field_simp [hpiC]
  · rw [diskMassGenFun_def]; push_cast; ring

/-- **Exact Bessel aliasing formula for `diskMassMatrix`**. -/
theorem circulantEig_diskMassMatrix_eq_tsum_besselJ {κ h : ℝ} (hh : 0 < h) {p : ℕ} (q : Fin p) :
    circulantEig (diskMassMatrix κ h p) q =
      (h : ℂ) * (p : ℂ) * ∑' m : ℤ,
        ((∫ t in (0 : ℝ)..(2 * Real.pi),
          Real.besselJ (2 * ((q.1 : ℤ) + m * p) : ℤ) (2 * κ * h * Real.sin t) : ℝ) : ℂ) := by
  have : NeZero p := ⟨q.pos.ne'⟩
  rw [circulantEig_diskMassMatrix hh q]
  have hswap : (∑ j : Fin p, (diskMassGenFun κ h (dirAngle p j.1) : ℂ) *
        Complex.exp (-Complex.I * (j.1 : ℂ) * (dirAngle p q.1 : ℂ))) =
      ∑ j : Fin p, (diskMassGenFun κ h (dirAngle p j.1) : ℂ) *
        Complex.exp (-Complex.I * ((q.1 : ℤ) : ℂ) * (dirAngle p j.1 : ℂ)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [exp_neg_I_mul_dirAngle_comm j q, Int.cast_natCast]
  rw [hswap, poisson_aliasing_fourierSeries (p := p) (fun x ↦ hasSum_diskMassGenFun κ h x)
    (q.1 : ℤ)]
  simp only [Complex.ofReal_mul]
  rw [tsum_mul_left]; ring

/-- Supergeometric strip decay bound for the trapezoidal error of `diskMassGenFun κ h`. -/
theorem norm_circulantEig_diskMassMatrix_sub_fourier_le_exp_strip {κ h : ℝ} (hh : 0 < h)
    {p : ℕ} [NeZero p] {a : ℝ} (ha : 0 < a) {L : ℤ} (hL0 : 0 ≤ L) :
    let M : ℝ := 2 * Real.pi * h * Real.exp (Real.exp (a / 2) * |κ * h|)
    ‖(∑ j : Fin p, (diskMassGenFun κ h (dirAngle p j.1) : ℂ) *
          Complex.exp (-Complex.I * (L : ℂ) * (dirAngle p j.1 : ℂ))) -
        ((p : ℂ) / (2 * (Real.pi : ℂ))) *
          ∫ x in (0 : ℝ)..(2 * Real.pi),
            (diskMassGenFun κ h x : ℂ) * Complex.exp (-Complex.I * (L : ℂ) * x)‖ ≤
      2 * (p : ℝ) * M * Real.exp (-a * ((p : ℝ) - L)) / (1 - Real.exp (-a * (p : ℝ))) := by
  dsimp only
  let c : ℤ → ℂ := fun k ↦
    ((h * ∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.besselJ (2 * k : ℤ) (2 * κ * h * Real.sin t) : ℝ) : ℂ)
  let M : ℝ := 2 * Real.pi * h * Real.exp (Real.exp (a / 2) * |κ * h|)
  have hc_bound : ∀ k : ℤ, ‖c k‖ ≤ M * Real.exp (-a * (|k| : ℝ)) := fun k ↦ by
    have hint_le : |∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ (2 * k : ℤ) (2 * κ * h * Real.sin t)| ≤
        2 * Real.pi * (|κ * h| ^ (2 * k.natAbs) / ((2 * k.natAbs).factorial : ℝ)) := by
      simpa only [show 2 * (κ * h) = 2 * κ * h by ring, Int.natAbs_mul,
        show (2 : ℤ).natAbs = 2 from rfl] using abs_integral_besselJ_sin_le (2 * k) (κ * h)
    have hpow_le : |κ * h| ^ (2 * k.natAbs) / ((2 * k.natAbs).factorial : ℝ) ≤
        Real.exp (Real.exp (a / 2) * |κ * h|) * Real.exp (-a * (|k| : ℝ)) := by
      have hexp_mul := Real.pow_div_factorial_le_exp (Real.exp (a / 2) * |κ * h|)
        (by positivity) (2 * k.natAbs)
      have hk_eq : (k.natAbs : ℝ) * a = a * (|k| : ℝ) := by
        rw [mul_comm, Nat.cast_natAbs, Int.cast_abs]
      have hsplit : (Real.exp (a / 2) * |κ * h|) ^ (2 * k.natAbs) =
          Real.exp (a * (|k| : ℝ)) * |κ * h| ^ (2 * k.natAbs) := by
        rw [mul_pow, pow_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
          show ((2 : ℕ) : ℝ) * (a / 2) = a by ring, hk_eq]
      rw [hsplit, mul_div_assoc] at hexp_mul
      have hfac_expr :
          |κ * h| ^ (2 * k.natAbs) / ((2 * k.natAbs).factorial : ℝ) =
            Real.exp (-a * (|k| : ℝ)) * (Real.exp (a * (|k| : ℝ)) *
              (|κ * h| ^ (2 * k.natAbs) / ((2 * k.natAbs).factorial : ℝ))) := by
        rw [← mul_assoc, ← Real.exp_add, show -a * (|k| : ℝ) + a * (|k| : ℝ) = 0 by ring,
          Real.exp_zero, one_mul]
      calc |κ * h| ^ (2 * k.natAbs) / ((2 * k.natAbs).factorial : ℝ)
          = Real.exp (-a * (|k| : ℝ)) * (Real.exp (a * (|k| : ℝ)) *
              (|κ * h| ^ (2 * k.natAbs) / ((2 * k.natAbs).factorial : ℝ))) := hfac_expr
        _ ≤ Real.exp (-a * (|k| : ℝ)) * Real.exp (Real.exp (a / 2) * |κ * h|) :=
            mul_le_mul_of_nonneg_left hexp_mul (Real.exp_nonneg _)
        _ = _ := mul_comm _ _
    dsimp [c]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
    calc h * |∫ t in (0 : ℝ)..(2 * Real.pi), Real.besselJ (2 * k : ℤ) (2 * κ * h * Real.sin t)|
        ≤ h * (2 * Real.pi * (|κ * h| ^ (2 * k.natAbs) / ((2 * k.natAbs).factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hint_le hh.le
      _ ≤ h * (2 * Real.pi * (Real.exp (Real.exp (a / 2) * |κ * h|) * Real.exp (-a * (|k| : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le Real.two_pi_pos.le) hh.le
      _ = M * Real.exp (-a * (|k| : ℝ)) := by dsimp [M]; ring
  exact norm_trapezoidal_aliasing_error_le_exp_strip (by positivity) ha hc_bound
    (fun x ↦ hasSum_diskMassGenFun κ h x) hL0

end Papers.arxiv_2509_14500
