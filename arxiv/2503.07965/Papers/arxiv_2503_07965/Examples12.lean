module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Nicholas Bohlsen, Hong Qin,
   Nathaniel Fisch, "On Minimizing Phase Space Energies", arXiv:2503.07965 (v1),
   https://arxiv.org/abs/2503.07965v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07965.AppendixRestackingGrid
public import Papers.arxiv_2503_07965.GromovEnergy

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Examples 1 and 2: Area-Preserving vs. Symplectic Energy Minimization

This module formalizes Sections 2.3 and 2.4 of Updike, Bohlsen, Qin, and Fisch
(`arXiv:2503.07965v1`, *On Minimizing Phase Space Energies*) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_07965.example1Potential`: anisotropic two-degree-of-freedom harmonic
  potential `ℰ(x, y, p_x, p_y) = x² + ε² y² + p_x² + p_y²`.
* `Papers.arxiv_2503_07965.phaseSpaceBall2` and
  `Papers.arxiv_2503_07965.example1Dist`: open Euclidean ball `B(R)` in `PhaseSpace 2` and the
  rescaled indicator distribution `(6 / (R² |B(R)|)) χ_{B(R)}`.
* `Papers.arxiv_2503_07965.linearGardnerEnergy_example1Dist`,
  `Papers.arxiv_2503_07965.linearGromovEnergy_example1Dist`,
  `Papers.arxiv_2503_07965.example1MinimizerSL`,
  `Papers.arxiv_2503_07965.example1MinimizerSp`, and
  `Papers.arxiv_2503_07965.gardnerEnergy_example1Dist`: closed-form linear Gardner (`4 √ε`),
  linear Gromov (`2 (1 + ε)`), and nonlinear Gardner (`4 √ε`) energies, explicit optimal maps,
  inaccessible energy fractions, and asymptotic divergence as `ε → 0⁺` and `ε → ∞`.
* `Papers.arxiv_2503_07965.example1_erratum_particleNumber_ne_one`,
  `Papers.arxiv_2503_07965.example1_erratum_initialEnergy_ne`,
  `Papers.arxiv_2503_07965.example1_erratum_linearGardner_ne`,
  `Papers.arxiv_2503_07965.example1_erratum_linearGromov_ne`, and
  `Papers.arxiv_2503_07965.example1_erratum_pushed_prefactor_ne`: counterexamples verifying
  arithmetic and prefactor typos in the Section 2.3 presentation.
* `Papers.arxiv_2503_07965.example2Dist`,
  `Papers.arxiv_2503_07965.covarianceMatrix_example2Dist`,
  `Papers.arxiv_2503_07965.symplecticEigenvaluesDesc_example2Dist`,
  `Papers.arxiv_2503_07965.linearGardnerEnergy_example2Dist`,
  `Papers.arxiv_2503_07965.linearGromovEnergy_example2Dist_lt`,
  `Papers.arxiv_2503_07965.linearGromovEnergy_example2Dist_ge`, and
  `Papers.arxiv_2503_07965.not_differentiableAt_linearGromovEnergy_example2Dist_one`: Gaussian
  moments, symplectic eigenvalues `[2, 1]`, linear Gardner (`4 √(2ε)`) and piecewise-linear
  Gromov energies, tangency at `1/2` and `2`, and non-differentiability at `ε = 1`.

## Source correspondence

* Section 2.3 (`2nd_draft.tex`, lines 173–203): `example1Potential`, `phaseSpaceBall2`,
  `example1Dist`, `particleNumber_example1Dist`, `centerOfMass_example1Dist`,
  `covarianceMatrix_example1Dist`, `distributionEnergy_example1Dist`,
  `linearGardnerEnergy_example1Dist`, `inaccessibleFractionSL_example1Dist`,
  `example1MinimizerSL`, `symplecticEigenvaluesDesc_example1Potential`,
  `linearGromovEnergy_example1Dist`, `inaccessibleFractionSp_example1Dist`,
  `example1MinimizerSp`, `gardnerEnergy_example1Dist`, and the asymptotic divergence theorems.
* Section 2.4 (`2nd_draft.tex`, lines 204–226): `example2Dist`, Gaussian moments,
  `symplecticEigenvaluesDesc_example2Dist`, `linearGardnerEnergy_example2Dist`,
  `linearGromovEnergy_example2Dist_lt`, `linearGromovEnergy_example2Dist_ge`, tangency at `1/2`
  and `2`, and `not_differentiableAt_linearGromovEnergy_example2Dist_one`.

## Formalization Notes

* Section 2.3 (`2nd_draft.tex`, lines 175–187): for `example1Dist R` with `R > 0`, the exact total
  particle number is `6 / R²` (`≠ 1` when `R ≠ √6`), the initial energy is `3 + ε²` (`≠ 3 + ε`
  when `ε ≠ 1`), `E_{SL(4)} = 4 √ε` (`≠ √ε`, matching `F_{SL(4)} = 4 √ε / (3 + ε²)` on
  line 181), `E_{Sp(4)} = 2 (1 + ε)` (`≠ (1 + ε) / 2`, matching `F_{Sp(4)} = (2 + 2ε)/(3 + ε²)`
  on line 191), and the optimal `SL(4)` pushforward retains the factor `6 / R²` as in line 193.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped BigOperators NNReal ENNReal Topology Matrix.SpecialLinearGroup

namespace Papers.arxiv_2503_07965

/-! ### 1. Anisotropic Harmonic Potential and Symplectic Spectrum -/

/-- Two-degree-of-freedom anisotropic harmonic potential `ℰ(z) = x² + ε² y² + p_x² + p_y²` on
`PhaseSpace 2`. -/
def example1Potential (ε : ℝ) : CenteredQuadraticPotential 2 where
  V₀ := 0
  d := 0
  V := Matrix.diagonal (Sum.elim ![1, ε ^ 2] ![1, 1])
  V_symm := Matrix.isSymm_diagonal _

@[simp]
lemma example1Potential_V₀ (ε : ℝ) : (example1Potential ε).V₀ = 0 := by rfl

@[simp]
lemma example1Potential_d (ε : ℝ) : (example1Potential ε).d = 0 := by rfl

@[simp]
lemma example1Potential_V (ε : ℝ) :
    (example1Potential ε).V = Matrix.diagonal (Sum.elim ![1, ε ^ 2] ![1, 1]) := by rfl

lemma example1Potential_eval_def (ε : ℝ) :
    (example1Potential ε).eval = fun z ↦
      z (Sum.inl 0) ^ 2 + ε ^ 2 * z (Sum.inl 1) ^ 2 +
        z (Sum.inr 0) ^ 2 + z (Sum.inr 1) ^ 2 := by
  ext z
  rw [CenteredQuadraticPotential.eval_apply, example1Potential_V₀, example1Potential_d,
    example1Potential_V, sub_zero, zero_add]
  simp only [dotProduct, mulVec_diagonal, Fintype.sum_sum_type, Fin.sum_univ_two,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma example1Potential_eval_apply (ε : ℝ) (z : PhaseSpace 2) :
    (example1Potential ε).eval z =
      z (Sum.inl 0) ^ 2 + ε ^ 2 * z (Sum.inl 1) ^ 2 +
        z (Sum.inr 0) ^ 2 + z (Sum.inr 1) ^ 2 :=
  congrFun (example1Potential_eval_def ε) z

/-- The quadratic form matrix of `example1Potential ε` is positive definite for `0 < ε`. -/
theorem example1Potential_V_posDef {ε : ℝ} (hε : 0 < ε) : (example1Potential ε).V.PosDef := by
  rw [example1Potential_V, posDef_diagonal_iff]
  rintro (i | i) <;> fin_cases i <;> simp [hε]

/-- The determinant of `(example1Potential ε).V` equals `ε²`. -/
theorem example1Potential_V_det (ε : ℝ) : (example1Potential ε).V.det = ε ^ 2 := by
  rw [example1Potential_V, det_diagonal, Fintype.prod_sum_type, Fin.prod_univ_two,
    Fin.prod_univ_two]
  simp

private lemma example1SymplecticDiag_mem_sp {ε : ℝ} (hε : 0 < ε) :
    Matrix.diagonal (Sum.elim ![1, (Real.sqrt ε)⁻¹] ![1, Real.sqrt ε]) ∈
      Matrix.symplecticGroup (Fin 2) ℝ := by
  rw [mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul, diagonal_transpose,
    symplecticJ_def, ← fromBlocks_diagonal, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    add_zero, zero_add, neg_zero, diagonal_mul_diagonal]
  have h1 : (fun i : Fin 2 ↦ (![1, (Real.sqrt ε)⁻¹] : Fin 2 → ℝ) i *
      (![1, Real.sqrt ε] : Fin 2 → ℝ) i) = fun _ ↦ 1 := by
    ext i; fin_cases i <;> simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr hε).ne']
  have h2 : (fun i : Fin 2 ↦ (![1, Real.sqrt ε] : Fin 2 → ℝ) i *
      (![1, (Real.sqrt ε)⁻¹] : Fin 2 → ℝ) i) = fun _ ↦ 1 := by
    ext i; fin_cases i <;> simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne']
  rw [h1, h2, diagonal_one]

/-- Symplectic diagonalizer `diag(1, ε^{-1/2}, 1, ε^{1/2})` of `example1Potential ε` in `Sp(4)`. -/
noncomputable def example1MinimizerSp {ε : ℝ} (hε : 0 < ε) : Matrix.symplecticGroup (Fin 2) ℝ :=
  ⟨Matrix.diagonal (Sum.elim ![1, (Real.sqrt ε)⁻¹] ![1, Real.sqrt ε]),
    example1SymplecticDiag_mem_sp hε⟩

@[simp]
lemma coe_example1MinimizerSp {ε : ℝ} (hε : 0 < ε) :
    ((example1MinimizerSp hε : Matrix.symplecticGroup (Fin 2) ℝ) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      Matrix.diagonal (Sum.elim ![1, (Real.sqrt ε)⁻¹] ![1, Real.sqrt ε]) := by rfl

private lemma sq_mul_inv_sqrt_sq {ε : ℝ} (hε : 0 < ε) :
    ε ^ 2 * ((Real.sqrt ε)⁻¹) ^ 2 = ε := by
  rw [inv_pow, Real.sq_sqrt hε.le]
  field_simp [hε.ne']

/-- The descending symplectic eigenvalues of `(example1Potential ε).V` for `0 < ε` are
`max 1 ε ≥ min 1 ε`. -/
theorem symplecticEigenvaluesDesc_example1Potential {ε : ℝ} (hε : 0 < ε) :
    symplecticEigenvaluesDesc (example1Potential_V_posDef hε) =
      fun i ↦ if i = 0 then max 1 ε else min 1 ε := by
  let S := example1MinimizerSp hε
  have hconj :
      S.1ᵀ * (example1Potential ε).V * S.1 = Matrix.williamsonDiag ![1, ε] := by
    dsimp [S]
    rw [coe_example1MinimizerSp, example1Potential_V, diagonal_transpose, diagonal_mul_diagonal,
      diagonal_mul_diagonal, williamsonDiag_eq_diagonal_sumElim]
    congr 1
    ext (i | i) <;> fin_cases i
    · simp
    · calc (Real.sqrt ε)⁻¹ * ε ^ 2 * (Real.sqrt ε)⁻¹
          = ε ^ 2 * ((Real.sqrt ε)⁻¹) ^ 2 := by ring
        _ = ε := sq_mul_inv_sqrt_sq hε
    · simp
    · simpa using Real.mul_self_sqrt hε.le
  by_cases hle : ε ≤ 1
  · have hd_pos : ∀ i : Fin 2, (0 : ℝ) < (![1, ε] : Fin 2 → ℝ) i := by
      intro i; fin_cases i <;> [exact zero_lt_one; exact hε]
    have hd_anti : Antitone (![1, ε] : Fin 2 → ℝ) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact hle |
        exact absurd hij (by decide)
    rw [symplecticEigenvaluesDesc_eq_of_williamson (example1Potential_V_posDef hε)
      S.2 hd_pos hd_anti hconj]
    ext i; fin_cases i <;> simp [max_eq_left hle, min_eq_right hle]
  · push Not at hle
    let S' := S * ⟨symplecticRevPerm 2, symplecticRevPerm_mem_symplecticGroup 2⟩
    have hconj' :
        S'.1ᵀ * (example1Potential ε).V * S'.1 = Matrix.williamsonDiag ![ε, 1] := by
      change (S.1 * symplecticRevPerm 2)ᵀ * (example1Potential ε).V *
          (S.1 * symplecticRevPerm 2) = _
      rw [transpose_mul]
      calc (symplecticRevPerm 2)ᵀ * S.1ᵀ * (example1Potential ε).V *
            (S.1 * symplecticRevPerm 2)
          = (symplecticRevPerm 2)ᵀ * (S.1ᵀ * (example1Potential ε).V * S.1) *
              symplecticRevPerm 2 := by simp only [Matrix.mul_assoc]
        _ = (symplecticRevPerm 2)ᵀ * Matrix.williamsonDiag ![1, ε] *
              symplecticRevPerm 2 := by rw [hconj]
        _ = Matrix.williamsonDiag (fun i : Fin 2 ↦ (![1, ε] : Fin 2 → ℝ) i.rev) :=
              transpose_symplecticRevPerm_mul_williamsonDiag_mul _
        _ = Matrix.williamsonDiag ![ε, 1] := by
              congr 1; ext i; fin_cases i <;> simp [Fin.rev]
    have hd_pos : ∀ i : Fin 2, (0 : ℝ) < (![ε, 1] : Fin 2 → ℝ) i := by
      intro i; fin_cases i <;> [exact hε; exact zero_lt_one]
    have hd_anti : Antitone (![ε, 1] : Fin 2 → ℝ) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact hle.le |
        exact absurd hij (by decide)
    rw [symplecticEigenvaluesDesc_eq_of_williamson (example1Potential_V_posDef hε)
      S'.2 hd_pos hd_anti hconj']
    ext i; fin_cases i <;> simp [max_eq_right hle.le, min_eq_left hle.le]

/-! ### 2. Four-Dimensional Phase-Space Ball, Volume, and Second Moments -/

/-- Open Euclidean ball `B(R) = { z ∈ PhaseSpace 2 | ∑ i, z i ^ 2 < R ^ 2 }` in `ℝ⁴`. -/
def phaseSpaceBall2 (R : ℝ) : Set (PhaseSpace 2) :=
  { z | ∑ i, z i ^ 2 < R ^ 2 }

lemma phaseSpaceBall2_def (R : ℝ) :
    phaseSpaceBall2 R = { z : PhaseSpace 2 | ∑ i, z i ^ 2 < R ^ 2 } := by rfl

@[simp]
lemma mem_phaseSpaceBall2_iff (R : ℝ) (z : PhaseSpace 2) :
    z ∈ phaseSpaceBall2 R ↔ ∑ i, z i ^ 2 < R ^ 2 := Iff.rfl

/-- `phaseSpaceBall2 R` is open, hence measurable. -/
theorem isOpen_phaseSpaceBall2 (R : ℝ) : IsOpen (phaseSpaceBall2 R) := by
  rw [phaseSpaceBall2_def]
  exact isOpen_lt (by fun_prop) continuous_const

theorem measurableSet_phaseSpaceBall2 (R : ℝ) : MeasurableSet (phaseSpaceBall2 R) :=
  (isOpen_phaseSpaceBall2 R).measurableSet

private lemma toLp2_norm_sq (z : PhaseSpace 2) :
    ‖MeasurableEquiv.toLp 2 (Fin 2 ⊕ Fin 2 → ℝ) z‖ ^ 2 = ∑ i : Fin 2 ⊕ Fin 2, z i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

private lemma measurePreserving_toLp2 :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 ⊕ Fin 2 → ℝ))
      (volume : Measure (PhaseSpace 2))
      (volume : Measure (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2 ⊕ Fin 2)).symm

private lemma phaseSpaceBall2_eq_preimage_ball {R : ℝ} (hR : 0 ≤ R) :
    phaseSpaceBall2 R =
      (MeasurableEquiv.toLp 2 (Fin 2 ⊕ Fin 2 → ℝ)) ⁻¹'
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) R := by
  ext z
  simp only [mem_phaseSpaceBall2_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right,
    ← toLp2_norm_sq z]
  constructor
  · intro hz; nlinarith [norm_nonneg (MeasurableEquiv.toLp 2 (Fin 2 ⊕ Fin 2 → ℝ) z), hR]
  · intro hz; exact pow_lt_pow_left₀ hz (norm_nonneg _) (by decide)

/-- Volume of `phaseSpaceBall2 R` in `ℝ⁴` for `0 ≤ R`: `|B(R)| = (π² / 2) R⁴`. -/
theorem volume_phaseSpaceBall2 {R : ℝ} (hR : 0 ≤ R) :
    volume (phaseSpaceBall2 R) = ENNReal.ofReal (Real.pi ^ 2 / 2 * R ^ 4) := by
  rw [phaseSpaceBall2_eq_preimage_ball hR,
    measurePreserving_toLp2.measure_preimage (measurableSet_ball.nullMeasurableSet)]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) = 2 * 2 := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]
  rw [InnerProductSpace.volume_ball_of_dim_even hdim 0 R, hdim]
  simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.mul_one, Nat.cast_ofNat]
  rw [← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Real volume of `phaseSpaceBall2 R` for `0 ≤ R`:
`volume.real (phaseSpaceBall2 R) = (π² / 2) R⁴`. -/
theorem volume_real_phaseSpaceBall2 {R : ℝ} (hR : 0 ≤ R) :
    volume.real (phaseSpaceBall2 R) = Real.pi ^ 2 / 2 * R ^ 4 := by
  rw [Measure.real_def, volume_phaseSpaceBall2 hR, ENNReal.toReal_ofReal (by positivity)]

theorem volume_real_phaseSpaceBall2_pos {R : ℝ} (hR : 0 < R) :
    0 < volume.real (phaseSpaceBall2 R) := by
  rw [volume_real_phaseSpaceBall2 hR.le]
  exact mul_pos (div_pos (pow_pos Real.pi_pos 2) two_pos) (pow_pos hR 4)

private noncomputable def coordFlipMat (i : Fin 2 ⊕ Fin 2) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.diagonal (Function.update (fun _ : Fin 2 ⊕ Fin 2 ↦ (1 : ℝ)) i (-1))

private lemma coordFlipMat_abs_det (i : Fin 2 ⊕ Fin 2) : |(coordFlipMat i).det| = 1 := by
  rw [coordFlipMat, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp only [Finset.prod_const_one, mul_one, abs_neg, abs_one]

private lemma coordFlipMat_mem_ball_iff (R : ℝ) (i : Fin 2 ⊕ Fin 2) (z : PhaseSpace 2) :
    (coordFlipMat i *ᵥ z) ∈ phaseSpaceBall2 R ↔ z ∈ phaseSpaceBall2 R := by
  simp only [coordFlipMat, mem_phaseSpaceBall2_iff, mulVec_diagonal]
  have hsum : ∀ k, (Function.update (fun _ : Fin 2 ⊕ Fin 2 ↦ (1 : ℝ)) i (-1) k * z k) ^ 2 =
      z k ^ 2 := fun k ↦ by by_cases hk : k = i <;> simp [hk]
  rw [Finset.sum_congr rfl fun k _ ↦ hsum k]

private lemma setIntegral_phaseSpaceBall2_eq_zero_of_flip (R : ℝ) (i : Fin 2 ⊕ Fin 2)
    {f : PhaseSpace 2 → ℝ} (hf : ∀ z, f (coordFlipMat i *ᵥ z) = -f z) :
    (∫ z in phaseSpaceBall2 R, f z) = 0 := by
  have h1 : (∫ z, (phaseSpaceBall2 R).indicator f (coordFlipMat i *ᵥ z)) =
      ∫ z, (phaseSpaceBall2 R).indicator f z :=
    integral_comp_mulVec_of_abs_det_eq_one (coordFlipMat_abs_det i) _
  have h2 : (fun z : PhaseSpace 2 ↦ (phaseSpaceBall2 R).indicator f (coordFlipMat i *ᵥ z)) =
      fun z ↦ -(phaseSpaceBall2 R).indicator f z := by
    ext z
    by_cases hz : z ∈ phaseSpaceBall2 R
    · simp [hz, (coordFlipMat_mem_ball_iff R i z).mpr hz, hf]
    · simp [hz, (coordFlipMat_mem_ball_iff R i z).not.mpr hz]
  rw [← integral_indicator (measurableSet_phaseSpaceBall2 R)]
  rw [h2, integral_neg] at h1
  linarith

/-- Odd symmetry of `phaseSpaceBall2 R`: `∫_{B(R)} z_i = 0`. -/
theorem setIntegral_coord_phaseSpaceBall2_eq_zero (R : ℝ) (i : Fin 2 ⊕ Fin 2) :
    (∫ z in phaseSpaceBall2 R, z i) = 0 :=
  setIntegral_phaseSpaceBall2_eq_zero_of_flip R i fun z ↦ by
    simp [coordFlipMat, mulVec_diagonal]

/-- Reflection symmetry of `phaseSpaceBall2 R`: `∫_{B(R)} z_i z_j = 0` for `i ≠ j`. -/
theorem setIntegral_coord_mul_phaseSpaceBall2_eq_zero (R : ℝ) {i j : Fin 2 ⊕ Fin 2}
    (hij : i ≠ j) :
    (∫ z in phaseSpaceBall2 R, z i * z j) = 0 :=
  setIntegral_phaseSpaceBall2_eq_zero_of_flip R i fun z ↦ by
    simp [coordFlipMat, mulVec_diagonal, Function.update_of_ne hij.symm]

private def coordSwapMatrix (i j : Fin 2 ⊕ Fin 2) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.of fun a b ↦ if b = Equiv.swap i j a then 1 else 0

private lemma coordSwapMatrix_mulVec (i j : Fin 2 ⊕ Fin 2) (z : PhaseSpace 2)
    (a : Fin 2 ⊕ Fin 2) :
    (coordSwapMatrix i j *ᵥ z) a = z (Equiv.swap i j a) := by
  simp only [coordSwapMatrix, mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma coordSwapMatrix_abs_det (i j : Fin 2 ⊕ Fin 2) :
    |(coordSwapMatrix i j).det| = 1 := by
  have hmul : coordSwapMatrix i j * coordSwapMatrix i j = 1 := by
    ext a c
    simp only [coordSwapMatrix, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.swap_apply_self, Matrix.one_apply]
    by_cases hac : c = a <;> simp [hac, Ne.symm]
  have hsq : (coordSwapMatrix i j).det ^ 2 = 1 := by rw [sq, ← det_mul, hmul, det_one]
  rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]

private lemma coordSwapMatrix_mem_ball_iff (R : ℝ) (i j : Fin 2 ⊕ Fin 2) (z : PhaseSpace 2) :
    (coordSwapMatrix i j *ᵥ z) ∈ phaseSpaceBall2 R ↔ z ∈ phaseSpaceBall2 R := by
  simp only [mem_phaseSpaceBall2_iff, coordSwapMatrix_mulVec]
  rw [Equiv.sum_comp (Equiv.swap i j) (fun k ↦ z k ^ 2)]

private lemma coord_sq_le_of_mem_phaseSpaceBall2 {R : ℝ} {z : PhaseSpace 2}
    (hz : z ∈ phaseSpaceBall2 R) (i : Fin 2 ⊕ Fin 2) : z i ^ 2 ≤ R ^ 2 :=
  (Finset.single_le_sum (fun k _ ↦ sq_nonneg (z k)) (Finset.mem_univ i)).trans
    (mem_phaseSpaceBall2_iff R z |>.mp hz).le

private lemma abs_coord_le_of_mem_phaseSpaceBall2 {R : ℝ} (hR : 0 ≤ R) {z : PhaseSpace 2}
    (hz : z ∈ phaseSpaceBall2 R) (i : Fin 2 ⊕ Fin 2) : |z i| ≤ R := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR]
  exact Real.sqrt_le_sqrt (coord_sq_le_of_mem_phaseSpaceBall2 hz i)

/-- Second moment of each coordinate on `phaseSpaceBall2 R` (`0 ≤ R`):
`∫_{B(R)} z_i² = (R² / 6) |B(R)|`. -/
theorem setIntegral_coord_sq_phaseSpaceBall2 {R : ℝ} (hR : 0 ≤ R) (i : Fin 2 ⊕ Fin 2) :
    (∫ z in phaseSpaceBall2 R, z i ^ 2) = (R ^ 2 / 6) * volume.real (phaseSpaceBall2 R) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hemp : phaseSpaceBall2 0 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      have hnn : 0 ≤ ∑ k : Fin 2 ⊕ Fin 2, z k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hlt : ∑ k : Fin 2 ⊕ Fin 2, z k ^ 2 < 0 ^ 2 := hz
      linarith
    simp [hemp]
  have hsymm : ∀ j : Fin 2 ⊕ Fin 2,
      (∫ z in phaseSpaceBall2 R, z j ^ 2) = ∫ z in phaseSpaceBall2 R, z i ^ 2 := by
    intro j
    have h1 := integral_comp_mulVec_of_abs_det_eq_one (coordSwapMatrix_abs_det i j)
      (fun z ↦ (phaseSpaceBall2 R).indicator (fun w ↦ w i ^ 2) z)
    have h2 : (fun z : PhaseSpace 2 ↦
        (phaseSpaceBall2 R).indicator (fun w ↦ w i ^ 2) (coordSwapMatrix i j *ᵥ z)) =
        (phaseSpaceBall2 R).indicator (fun w ↦ w j ^ 2) := by
      ext z
      by_cases hz : z ∈ phaseSpaceBall2 R
      · simp [hz, (coordSwapMatrix_mem_ball_iff R i j z).mpr hz, coordSwapMatrix_mulVec]
      · simp [hz, (coordSwapMatrix_mem_ball_iff R i j z).not.mpr hz]
    rw [h2] at h1
    simpa only [integral_indicator (measurableSet_phaseSpaceBall2 R)] using h1
  have hfin : volume (phaseSpaceBall2 R) < ⊤ := by
    rw [volume_phaseSpaceBall2 hR]; exact ENNReal.ofReal_lt_top
  have hint_sq : ∀ j : Fin 2 ⊕ Fin 2, IntegrableOn (fun z ↦ z j ^ 2) (phaseSpaceBall2 R) :=
    fun j ↦ IntegrableOn.of_bound hfin ((continuous_apply j).pow 2).aestronglyMeasurable (R ^ 2)
      (ae_restrict_of_forall_mem (measurableSet_phaseSpaceBall2 R) fun z hz ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact coord_sq_le_of_mem_phaseSpaceBall2 hz j)
  have hsum_eq : 4 * (∫ z in phaseSpaceBall2 R, z i ^ 2) =
      ∫ z in phaseSpaceBall2 R, ∑ j : Fin 2 ⊕ Fin 2, z j ^ 2 := by
    rw [integral_finsetSum Finset.univ (fun j _ ↦ hint_sq j),
      show (4 : ℝ) = ((Finset.univ : Finset (Fin 2 ⊕ Fin 2)).card : ℝ) by norm_num,
      ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun j _ ↦ (hsymm j).symm
  let e := MeasurableEquiv.toLp 2 (Fin 2 ⊕ Fin 2 → ℝ)
  have hball_int :
      (∫ z in phaseSpaceBall2 R, ∑ j : Fin 2 ⊕ Fin 2, z j ^ 2) =
        ∫ x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2), (Iio R).indicator (fun r ↦ r ^ 2) ‖x‖ := by
    have hset : (phaseSpaceBall2 R).indicator (fun z ↦ ∑ j : Fin 2 ⊕ Fin 2, z j ^ 2) =
        fun z ↦ (Iio R).indicator (fun r ↦ r ^ 2) ‖e z‖ := by
      ext z
      have hmem : z ∈ phaseSpaceBall2 R ↔ ‖e z‖ ∈ Iio R := by
        rw [phaseSpaceBall2_eq_preimage_ball hR, Set.mem_preimage, Metric.mem_ball,
          dist_zero_right, Set.mem_Iio]
      by_cases hz : z ∈ phaseSpaceBall2 R
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.mp hz), toLp2_norm_sq z]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (hmem.not.mp hz)]
    rw [← integral_indicator (measurableSet_phaseSpaceBall2 R), hset]
    exact measurePreserving_toLp2.integral_comp' (fun x ↦ (Iio R).indicator (fun r ↦ r ^ 2) ‖x‖)
  rw [hball_int, MeasureTheory.integral_fun_norm_addHaar] at hsum_eq
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) = 4 := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]
  have hvol1 : (volume : Measure (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))).real
      (Metric.ball 0 1) = Real.pi ^ 2 / 2 := by
    have hdim2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) = 2 * 2 := hdim
    rw [Measure.real_def, InnerProductSpace.volume_ball_of_dim_even hdim2 0 1, hdim2]
    simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.mul_one, Nat.cast_ofNat,
      ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi ^ 2 / 2)]
  have hrad : (∫ y in Ioi (0 : ℝ), y ^ (4 - 1) • (Iio R).indicator (fun r ↦ r ^ 2) y) =
      R ^ 6 / 6 := by
    have hfn : Set.EqOn (fun y : ℝ ↦ y ^ (4 - 1) • (Iio R).indicator (fun r ↦ r ^ 2) y)
        ((Iio R).indicator (fun y ↦ y ^ 5)) (Ioi 0) := fun y _ ↦ by
      by_cases hy : y < R <;> [simp only [Set.indicator_of_mem (Set.mem_Iio.mpr hy), smul_eq_mul];
        simp [hy]]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfn, ← integral_indicator measurableSet_Ioi,
      Set.indicator_indicator, show Ioi (0 : ℝ) ∩ Iio R = Ioo 0 R from by ext y; simp [and_comm],
      integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR_pos.le, integral_pow]
    norm_num
  rw [hdim, hvol1, hrad] at hsum_eq
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at hsum_eq
  have hsingle : (∫ z in phaseSpaceBall2 R, z i ^ 2) = Real.pi ^ 2 / 2 * (R ^ 6 / 6) := by
    linarith
  rw [hsingle, volume_real_phaseSpaceBall2 hR]
  ring

/-! ### 3. Example 1 Distribution, Energies, Minimizers, and Asymptotics -/

private lemma indicator_const_eq_of_iff {α β : Type*} (s : Set α) (t : Set β) (c : ℝ)
    (x : α) (y : β) (h : x ∈ s ↔ y ∈ t) :
    s.indicator (fun _ ↦ c) x = t.indicator (fun _ ↦ c) y := by
  by_cases hy : y ∈ t
  · rw [Set.indicator_of_mem (h.mpr hy), Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem (h.not.mpr hy), Set.indicator_of_notMem hy]

/-- Rescaled indicator distribution `example1Dist R = (6 / (R² |B(R)|)) χ_{B(R)}` on
`PhaseSpace 2`. -/
noncomputable def example1Dist (R : ℝ) (z : PhaseSpace 2) : ℝ :=
  Set.indicator (phaseSpaceBall2 R) (fun _ ↦ 6 / (R ^ 2 * volume.real (phaseSpaceBall2 R))) z

lemma example1Dist_def (R : ℝ) :
    example1Dist R =
      Set.indicator (phaseSpaceBall2 R)
        (fun _ ↦ 6 / (R ^ 2 * volume.real (phaseSpaceBall2 R))) := by rfl

@[simp]
lemma example1Dist_apply (R : ℝ) (z : PhaseSpace 2) :
    example1Dist R z =
      Set.indicator (phaseSpaceBall2 R)
        (fun _ ↦ 6 / (R ^ 2 * volume.real (phaseSpaceBall2 R))) z := by rfl

theorem example1Dist_nonneg (R : ℝ) (z : PhaseSpace 2) : 0 ≤ example1Dist R z := by
  rw [example1Dist_apply]; exact Set.indicator_nonneg (fun _ _ ↦ by positivity) z

theorem integrable_example1Dist {R : ℝ} (hR : 0 ≤ R) : Integrable (example1Dist R) := by
  rw [example1Dist_def, integrable_indicator_iff (measurableSet_phaseSpaceBall2 R)]
  refine integrableOn_const (by rw [volume_phaseSpaceBall2 hR]; exact ENNReal.ofReal_ne_top)

theorem integrable_coord_mul_example1Dist {R : ℝ} (hR : 0 ≤ R) (i : Fin 2 ⊕ Fin 2) :
    Integrable (fun z ↦ z i * example1Dist R z) := by
  have heq : (fun z : PhaseSpace 2 ↦ z i * example1Dist R z) =
      (phaseSpaceBall2 R).indicator
        (fun z ↦ z i * (6 / (R ^ 2 * volume.real (phaseSpaceBall2 R)))) := by
    ext z; by_cases hz : z ∈ phaseSpaceBall2 R <;> simp [hz]
  rw [heq, integrable_indicator_iff (measurableSet_phaseSpaceBall2 R)]
  have hfin : volume (phaseSpaceBall2 R) < ⊤ := by
    rw [volume_phaseSpaceBall2 hR]; exact ENNReal.ofReal_lt_top
  refine IntegrableOn.of_bound hfin ((continuous_apply i).mul continuous_const).aestronglyMeasurable
    (R * (6 / (R ^ 2 * volume.real (phaseSpaceBall2 R))))
    (ae_restrict_of_forall_mem (measurableSet_phaseSpaceBall2 R) fun z hz ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (abs_coord_le_of_mem_phaseSpaceBall2 hR hz i) (by positivity)

theorem integrable_coord_mul_coord_mul_example1Dist {R : ℝ} (hR : 0 ≤ R)
    (i j : Fin 2 ⊕ Fin 2) :
    Integrable (fun z ↦ z i * z j * example1Dist R z) := by
  have heq : (fun z : PhaseSpace 2 ↦ z i * z j * example1Dist R z) =
      (phaseSpaceBall2 R).indicator
        (fun z ↦ z i * z j * (6 / (R ^ 2 * volume.real (phaseSpaceBall2 R)))) := by
    ext z; by_cases hz : z ∈ phaseSpaceBall2 R <;> simp [hz]
  rw [heq, integrable_indicator_iff (measurableSet_phaseSpaceBall2 R)]
  have hfin : volume (phaseSpaceBall2 R) < ⊤ := by
    rw [volume_phaseSpaceBall2 hR]; exact ENNReal.ofReal_lt_top
  refine IntegrableOn.of_bound hfin
    ((((continuous_apply i).mul (continuous_apply j)).mul continuous_const).aestronglyMeasurable)
    (R ^ 2 * (6 / (R ^ 2 * volume.real (phaseSpaceBall2 R))))
    (ae_restrict_of_forall_mem (measurableSet_phaseSpaceBall2 R) fun z hz ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have hprod : |z i| * |z j| ≤ R ^ 2 := by
    rw [sq]
    exact mul_le_mul (abs_coord_le_of_mem_phaseSpaceBall2 hR hz i)
      (abs_coord_le_of_mem_phaseSpaceBall2 hR hz j) (abs_nonneg _) hR
  exact mul_le_mul_of_nonneg_right hprod (by positivity)

/-- Total particle number of `example1Dist R` (`0 < R`) is `N = 6 / R²`. -/
theorem particleNumber_example1Dist {R : ℝ} (hR : 0 < R) :
    particleNumber (example1Dist R) = 6 / R ^ 2 := by
  rw [particleNumber_def, example1Dist_def, integral_indicator (measurableSet_phaseSpaceBall2 R),
    setIntegral_const, smul_eq_mul]
  have hvol : volume.real (phaseSpaceBall2 R) ≠ 0 := (volume_real_phaseSpaceBall2_pos hR).ne'
  field_simp

/-- Center of mass of `example1Dist R` is `0`. -/
theorem centerOfMass_example1Dist (R : ℝ) : centerOfMass (example1Dist R) = 0 := by
  ext i
  rw [centerOfMass_apply, Pi.zero_apply]
  have heq : (fun z : PhaseSpace 2 ↦ z i * example1Dist R z) =
      (phaseSpaceBall2 R).indicator
        (fun z ↦ z i * (6 / (R ^ 2 * volume.real (phaseSpaceBall2 R)))) := by
    ext z; by_cases hz : z ∈ phaseSpaceBall2 R <;> simp [hz]
  rw [heq, integral_indicator (measurableSet_phaseSpaceBall2 R),
    integral_mul_const, setIntegral_coord_phaseSpaceBall2_eq_zero R i, zero_mul, mul_zero]

/-- Covariance matrix of `example1Dist R` (`0 < R`) is the `4 × 4` identity matrix `1`. -/
theorem covarianceMatrix_example1Dist {R : ℝ} (hR : 0 < R) :
    covarianceMatrix (example1Dist R) = 1 := by
  ext i j
  rw [covarianceMatrix_apply, centerOfMass_example1Dist R]
  simp_rw [add_zero]
  have heq : (fun z : PhaseSpace 2 ↦ z i * z j * example1Dist R z) =
      (phaseSpaceBall2 R).indicator
        (fun z ↦ z i * z j * (6 / (R ^ 2 * volume.real (phaseSpaceBall2 R)))) := by
    ext z; by_cases hz : z ∈ phaseSpaceBall2 R <;> simp [hz]
  rw [heq, integral_indicator (measurableSet_phaseSpaceBall2 R), integral_mul_const]
  by_cases hij : i = j
  · subst hij
    simp_rw [← sq]
    rw [setIntegral_coord_sq_phaseSpaceBall2 hR.le i, Matrix.one_apply_eq]
    have hvol : volume.real (phaseSpaceBall2 R) ≠ 0 := (volume_real_phaseSpaceBall2_pos hR).ne'
    field_simp
  · rw [setIntegral_coord_mul_phaseSpaceBall2_eq_zero R hij, zero_mul, Matrix.one_apply_ne hij]

private lemma integrable_centered_coord_mul_example1Dist {R : ℝ} (hR : 0 ≤ R)
    (i j : Fin 2 ⊕ Fin 2) :
    Integrable (fun z ↦ z i * z j * example1Dist R (z + centerOfMass (example1Dist R))) := by
  simpa only [centerOfMass_example1Dist R, add_zero] using
    integrable_coord_mul_coord_mul_example1Dist hR i j

private lemma distributionEnergy_example1Potential_centered {f : PhaseSpace 2 → ℝ}
    (hf : Integrable f) (hc : centerOfMass f = 0)
    (hcov : ∀ i j, Integrable (fun z ↦ z i * z j * f (z + centerOfMass f))) (ε : ℝ) :
    distributionEnergy (example1Potential ε).eval f =
      ((example1Potential ε).V * covarianceMatrix f).trace := by
  let I₁ : Matrix.SpecialLinearGroup (Fin 2 ⊕ Fin 2) ℝ := 1
  have hI₁ : (I₁ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = 1 := rfl
  have h0 := distributionEnergy_optimalTranslate (example1Potential ε) I₁ hf hcov
  have heq : linearTransformDist I₁.1 (centerOfMass f - I₁.1⁻¹ *ᵥ (example1Potential ε).d) f =
      f := by
    ext z
    rw [linearTransformDist_apply, hc, example1Potential_d, mulVec_zero, sub_zero, add_zero,
      hI₁, inv_one, one_mulVec]
  rw [heq, hI₁, example1Potential_V₀, zero_mul, zero_add, Matrix.mul_one, transpose_one,
    Matrix.mul_one] at h0
  exact h0

/-- Initial energy of `example1Dist R` (`0 < R`) under `example1Potential ε` is `3 + ε²`. -/
theorem distributionEnergy_example1Dist {R : ℝ} (hR : 0 < R) (ε : ℝ) :
    distributionEnergy (example1Potential ε).eval (example1Dist R) = 3 + ε ^ 2 := by
  rw [distributionEnergy_example1Potential_centered (integrable_example1Dist hR.le)
    (centerOfMass_example1Dist R) (integrable_centered_coord_mul_example1Dist hR.le),
    covarianceMatrix_example1Dist hR, Matrix.mul_one, example1Potential_V, trace_diagonal,
    Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [add_assoc]
  ring

/-- Linear Gardner energy of `example1Dist R` under `example1Potential ε` (`0 < R`, `0 < ε`) is
`4 √ε`. -/
theorem linearGardnerEnergy_example1Dist {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    linearGardnerEnergy (example1Potential ε).eval (example1Dist R) = 4 * Real.sqrt ε := by
  have hN : 0 < particleNumber (example1Dist R) := by
    rw [particleNumber_example1Dist hR]; positivity
  rw [linearGardnerEnergy_eq (example1Potential ε) (example1Potential_V_posDef hε)
    (by rw [covarianceMatrix_example1Dist hR]; exact Matrix.PosDef.one)
    hN (integrable_example1Dist hR.le) (integrable_coord_mul_example1Dist hR.le)
    (integrable_centered_coord_mul_example1Dist hR.le),
    example1Potential_V₀, mul_zero, zero_add, covarianceMatrix_example1Dist hR, Matrix.mul_one,
    example1Potential_V_det]
  norm_num
  rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le, Real.sqrt_eq_rpow]
  norm_num

/-- Inaccessible energy fraction `F_{SL(4)} = 4 √ε / (3 + ε²)` for `example1Dist R` under
`example1Potential ε`. -/
theorem inaccessibleFractionSL_example1Dist {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    linearGardnerEnergy (example1Potential ε).eval (example1Dist R) /
      distributionEnergy (example1Potential ε).eval (example1Dist R) =
      4 * Real.sqrt ε / (3 + ε ^ 2) := by
  rw [linearGardnerEnergy_example1Dist hR hε, distributionEnergy_example1Dist hR ε]

private lemma example1MinimizerSL_det {ε : ℝ} (hε : 0 < ε) :
    (Matrix.diagonal (Sum.elim ![ε ^ (1 / 4 : ℝ), ε ^ (-(3 / 4 : ℝ))]
      ![ε ^ (1 / 4 : ℝ), ε ^ (1 / 4 : ℝ)])).det = 1 := by
  rw [det_diagonal, Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Real.rpow_add hε, ← Real.rpow_add hε, ← Real.rpow_add hε]
  norm_num

/-- Optimal `SL(4)` matrix `diag(ε^{1/4}, ε^{-3/4}, ε^{1/4}, ε^{1/4})` minimizing the energy of
`example1Dist R` under `example1Potential ε`. -/
noncomputable def example1MinimizerSL {ε : ℝ} (hε : 0 < ε) :
    Matrix.SpecialLinearGroup (Fin 2 ⊕ Fin 2) ℝ :=
  ⟨Matrix.diagonal (Sum.elim ![ε ^ (1 / 4 : ℝ), ε ^ (-(3 / 4 : ℝ))]
    ![ε ^ (1 / 4 : ℝ), ε ^ (1 / 4 : ℝ)]), example1MinimizerSL_det hε⟩

@[simp]
lemma coe_example1MinimizerSL {ε : ℝ} (hε : 0 < ε) :
    ((example1MinimizerSL hε : Matrix.SpecialLinearGroup (Fin 2 ⊕ Fin 2) ℝ) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      Matrix.diagonal (Sum.elim ![ε ^ (1 / 4 : ℝ), ε ^ (-(3 / 4 : ℝ))]
        ![ε ^ (1 / 4 : ℝ), ε ^ (1 / 4 : ℝ)]) := by rfl

private lemma coe_example1MinimizerSL_inv {ε : ℝ} (hε : 0 < ε) :
    ((example1MinimizerSL hε : Matrix.SpecialLinearGroup (Fin 2 ⊕ Fin 2) ℝ) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)⁻¹ =
      Matrix.diagonal (Sum.elim ![ε ^ (-(1 / 4 : ℝ)), ε ^ (3 / 4 : ℝ)]
        ![ε ^ (-(1 / 4 : ℝ)), ε ^ (-(1 / 4 : ℝ))]) := by
  apply Matrix.inv_eq_right_inv
  rw [coe_example1MinimizerSL, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext (i | i) <;> fin_cases i
  · change ε ^ (1 / 4 : ℝ) * ε ^ (-(1 / 4 : ℝ)) = 1; rw [← Real.rpow_add hε]; norm_num
  · change ε ^ (-(3 / 4 : ℝ)) * ε ^ (3 / 4 : ℝ) = 1; rw [← Real.rpow_add hε]; norm_num
  · change ε ^ (1 / 4 : ℝ) * ε ^ (-(1 / 4 : ℝ)) = 1; rw [← Real.rpow_add hε]; norm_num
  · change ε ^ (1 / 4 : ℝ) * ε ^ (-(1 / 4 : ℝ)) = 1; rw [← Real.rpow_add hε]; norm_num

private lemma example1MinimizerSL_inv_mem_ball_iff {ε : ℝ} (hε : 0 < ε) (R : ℝ)
    (z : PhaseSpace 2) :
    ((example1MinimizerSL hε : Matrix.SpecialLinearGroup (Fin 2 ⊕ Fin 2) ℝ) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)⁻¹ *ᵥ z ∈ phaseSpaceBall2 R ↔
      ε ^ (-(1 / 2 : ℝ)) *
          (z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2 + z (Sum.inr 1) ^ 2) +
        ε ^ (3 / 2 : ℝ) * z (Sum.inl 1) ^ 2 < R ^ 2 := by
  rw [coe_example1MinimizerSL_inv hε]
  simp only [mem_phaseSpaceBall2_iff, Fintype.sum_sum_type, Fin.sum_univ_two, mulVec_diagonal,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  have hm1 : (ε ^ (-(1 / 4 : ℝ))) ^ 2 = ε ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hε.le]; norm_num
  have hm2 : (ε ^ (3 / 4 : ℝ)) ^ 2 = ε ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hε.le]; norm_num
  rw [hm1, hm2]
  constructor <;> intro h <;> linarith

/-- Explicit pushforward distribution under `example1MinimizerSL` supported on the ellipsoid
`ε^{-1/2}(x² + p_x² + p_y²) + ε^{3/2} y² < R²`. -/
theorem linearTransformDist_example1MinimizerSL_apply {ε : ℝ} (hε : 0 < ε) (R : ℝ)
    (z : PhaseSpace 2) :
    linearTransformDist (example1MinimizerSL hε).1 0 (example1Dist R) z =
      Set.indicator { w : PhaseSpace 2 |
          ε ^ (-(1 / 2 : ℝ)) *
              (w (Sum.inl 0) ^ 2 + w (Sum.inr 0) ^ 2 + w (Sum.inr 1) ^ 2) +
            ε ^ (3 / 2 : ℝ) * w (Sum.inl 1) ^ 2 < R ^ 2 }
        (fun _ ↦ 6 / (R ^ 2 * volume.real (phaseSpaceBall2 R))) z := by
  rw [linearTransformDist_apply, add_zero, example1Dist_apply]
  refine indicator_const_eq_of_iff _ _ _ _ z ?_
  exact example1MinimizerSL_inv_mem_ball_iff hε R z

/-- The optimal `SL(4)` pushforward attains `linearGardnerEnergy = 4 √ε`. -/
theorem distributionEnergy_example1MinimizerSL {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    distributionEnergy (example1Potential ε).eval
        (linearTransformDist (example1MinimizerSL hε).1 0 (example1Dist R)) =
      4 * Real.sqrt ε := by
  have h0 := distributionEnergy_optimalTranslate (example1Potential ε) (example1MinimizerSL hε)
    (integrable_example1Dist hR.le) (integrable_centered_coord_mul_example1Dist hR.le)
  have hb : centerOfMass (example1Dist R) - (example1MinimizerSL hε).1⁻¹ *ᵥ
      (example1Potential ε).d = 0 := by
    rw [centerOfMass_example1Dist R, example1Potential_d, mulVec_zero, sub_zero]
  rw [hb, example1Potential_V₀, zero_mul, zero_add, covarianceMatrix_example1Dist hR,
    Matrix.mul_one] at h0
  rw [h0, coe_example1MinimizerSL, example1Potential_V, diagonal_transpose,
    diagonal_mul_diagonal, diagonal_mul_diagonal, trace_diagonal, Fintype.sum_sum_type,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : 1 * ε ^ (1 / 4 : ℝ) * ε ^ (1 / 4 : ℝ) = Real.sqrt ε := by
    rw [one_mul, ← Real.rpow_add hε, Real.sqrt_eq_rpow]; norm_num
  have h2 : ε ^ 2 * ε ^ (-(3 / 4 : ℝ)) * ε ^ (-(3 / 4 : ℝ)) = Real.sqrt ε := by
    rw [mul_assoc, ← Real.rpow_add hε, ← Real.rpow_natCast ε 2, ← Real.rpow_add hε,
      Real.sqrt_eq_rpow]
    norm_num
  rw [h1, h2]
  ring

/-- Linear Gromov energy of `example1Dist R` under `example1Potential ε` (`0 < R`, `0 < ε`) is
`2 (1 + ε)`. -/
theorem linearGromovEnergy_example1Dist {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    linearGromovEnergy (example1Potential ε).eval (example1Dist R) = 2 * (1 + ε) := by
  have hN : 0 < particleNumber (example1Dist R) := by
    rw [particleNumber_example1Dist hR]; positivity
  have hH : (covarianceMatrix (example1Dist R)).PosDef := by
    rw [covarianceMatrix_example1Dist hR]; exact Matrix.PosDef.one
  have hH_eig : symplecticEigenvaluesDesc hH = fun _ ↦ 1 := by
    refine symplecticEigenvaluesDesc_eq_of_williamson hH (1 : Matrix.symplecticGroup (Fin 2) ℝ).2
      (fun _ ↦ zero_lt_one) (fun _ _ _ ↦ le_rfl) ?_
    rw [covarianceMatrix_example1Dist hR, williamsonDiag_one]
    simp
  rw [linearGromovEnergy_eq (example1Potential ε) (example1Potential_V_posDef hε) hH hN
    (integrable_example1Dist hR.le) (integrable_coord_mul_example1Dist hR.le)
    (integrable_centered_coord_mul_example1Dist hR.le),
    example1Potential_V₀, mul_zero, zero_add, hH_eig,
    symplecticEigenvaluesDesc_example1Potential hε, Fin.sum_univ_two]
  simp only [Fin.rev, one_mul, Fin.isValue, Fin.val_zero, Fin.val_one]
  norm_num

/-- Inaccessible energy fraction `F_{Sp(4)} = (2 + 2 ε) / (3 + ε²)` for `example1Dist R` under
`example1Potential ε`. -/
theorem inaccessibleFractionSp_example1Dist {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    linearGromovEnergy (example1Potential ε).eval (example1Dist R) /
      distributionEnergy (example1Potential ε).eval (example1Dist R) =
      (2 + 2 * ε) / (3 + ε ^ 2) := by
  rw [linearGromovEnergy_example1Dist hR hε, distributionEnergy_example1Dist hR ε]
  ring

private lemma coe_example1MinimizerSp_inv {ε : ℝ} (hε : 0 < ε) :
    ((example1MinimizerSp hε : Matrix.symplecticGroup (Fin 2) ℝ) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)⁻¹ =
      Matrix.diagonal (Sum.elim ![1, Real.sqrt ε] ![1, (Real.sqrt ε)⁻¹]) := by
  apply Matrix.inv_eq_right_inv
  rw [coe_example1MinimizerSp, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext (i | i) <;> fin_cases i <;>
    simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr hε).ne',
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne']

/-- Explicit pushforward distribution under `example1MinimizerSp` supported on the ellipsoid
`x² + ε y² + p_x² + ε⁻¹ p_y² < R²`. -/
theorem linearTransformDist_example1MinimizerSp_apply {ε : ℝ} (hε : 0 < ε) (R : ℝ)
    (z : PhaseSpace 2) :
    linearTransformDist (example1MinimizerSp hε).1 0 (example1Dist R) z =
      Set.indicator { w : PhaseSpace 2 |
          w (Sum.inl 0) ^ 2 + ε * w (Sum.inl 1) ^ 2 +
            w (Sum.inr 0) ^ 2 + ε⁻¹ * w (Sum.inr 1) ^ 2 < R ^ 2 }
        (fun _ ↦ 6 / (R ^ 2 * volume.real (phaseSpaceBall2 R))) z := by
  rw [linearTransformDist_apply, add_zero, coe_example1MinimizerSp_inv hε, example1Dist_apply]
  refine indicator_const_eq_of_iff _ _ _ _ z ?_
  simp only [mem_phaseSpaceBall2_iff, Fintype.sum_sum_type, Fin.sum_univ_two, mulVec_diagonal,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow,
    Real.sq_sqrt hε.le, inv_pow]
  change _ < R ^ 2 ↔ _ < R ^ 2
  constructor <;> intro h <;> linarith

/-- The optimal `Sp(4)` pushforward attains `linearGromovEnergy = 2 (1 + ε)`. -/
theorem distributionEnergy_example1MinimizerSp {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    distributionEnergy (example1Potential ε).eval
        (linearTransformDist (example1MinimizerSp hε).1 0 (example1Dist R)) =
      2 * (1 + ε) := by
  have h0 := distributionEnergy_optimalTranslate (example1Potential ε)
    (symplecticToSL (example1MinimizerSp hε))
    (integrable_example1Dist hR.le) (integrable_centered_coord_mul_example1Dist hR.le)
  have hb : centerOfMass (example1Dist R) -
      (symplecticToSL (example1MinimizerSp hε)).1⁻¹ *ᵥ (example1Potential ε).d = 0 := by
    rw [centerOfMass_example1Dist R, example1Potential_d, mulVec_zero, sub_zero]
  rw [hb, coe_symplecticToSL, example1Potential_V₀, zero_mul, zero_add,
    covarianceMatrix_example1Dist hR, Matrix.mul_one] at h0
  rw [h0, coe_example1MinimizerSp, example1Potential_V, diagonal_transpose,
    diagonal_mul_diagonal, diagonal_mul_diagonal, trace_diagonal, Fintype.sum_sum_type,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, mul_one]
  have h1 : ε ^ 2 * (Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹ = ε := by
    calc ε ^ 2 * (Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹
        = ε ^ 2 * ((Real.sqrt ε)⁻¹) ^ 2 := by ring
      _ = ε := sq_mul_inv_sqrt_sq hε
  rw [h1, Real.mul_self_sqrt hε.le]
  ring

/-- Nonlinear Gardner energy of `example1Dist R` under `example1Potential ε` (`0 < R`, `0 < ε`)
equals `4 √ε`, agreeing with `linearGardnerEnergy` via the bathtub rearrangement inequality. -/
theorem gardnerEnergy_example1Dist {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    gardnerEnergy (example1Potential ε).eval (example1Dist R) = 4 * Real.sqrt ε := by
  let P := example1Potential ε
  let A₀ := example1MinimizerSL hε
  let ϕ₀ := affineSLMeasurePreservingEquiv A₀ 0
  let E₀ : Set (PhaseSpace 2) := { z | P.eval z < R ^ 2 * Real.sqrt ε }
  let c : ℝ := 6 / (R ^ 2 * volume.real (phaseSpaceBall2 R))
  have hc_nonneg : 0 ≤ c := by positivity
  have hsublevel : ∀ z : PhaseSpace 2, z ∈ E₀ ↔
      ε ^ (-(1 / 2 : ℝ)) * (z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2 + z (Sum.inr 1) ^ 2) +
        ε ^ (3 / 2 : ℝ) * z (Sum.inl 1) ^ 2 < R ^ 2 := by
    intro z
    have hsqrt : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hm1 : Real.sqrt ε * ε ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
    have hm2 : Real.sqrt ε * ε ^ (3 / 2 : ℝ) = ε ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hε, ← Real.rpow_natCast ε 2]; norm_num
    have hmul_eq : Real.sqrt ε * (ε ^ (-(1 / 2 : ℝ)) *
          (z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2 + z (Sum.inr 1) ^ 2) +
          ε ^ (3 / 2 : ℝ) * z (Sum.inl 1) ^ 2) = P.eval z := by
      simp only [P, example1Potential_eval_apply]
      linear_combination (z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2 + z (Sum.inr 1) ^ 2) * hm1 +
        z (Sum.inl 1) ^ 2 * hm2
    change P.eval z < R ^ 2 * Real.sqrt ε ↔ _
    rw [← hmul_eq, mul_comm (R ^ 2) (Real.sqrt ε)]
    exact mul_lt_mul_iff_right₀ hsqrt
  have hfn : (fun z ↦ example1Dist R (ϕ₀.1.symm z)) =
      linearTransformDist A₀.1 0 (example1Dist R) := by
    ext z
    rw [affineSLMeasurePreservingEquiv_symm_apply, add_zero, linearTransformDist_apply, add_zero]
  have hg₀_eq : ∀ z : PhaseSpace 2,
      example1Dist R (ϕ₀.1.symm z) = Set.indicator E₀ (fun _ ↦ c) z := fun z ↦ by
    rw [congrFun hfn z]
    exact (linearTransformDist_example1MinimizerSL_apply hε R z).trans
      (indicator_const_eq_of_iff _ _ _ z z (hsublevel z).symm)
  have hcont_P : Continuous P.eval := by simp only [P, example1Potential_eval_def]; fun_prop
  have hE₀_meas : MeasurableSet E₀ := (isOpen_lt hcont_P continuous_const).measurableSet
  have hg₀_int : Integrable (fun z ↦ example1Dist R (ϕ₀.1.symm z)) :=
    ((ϕ₀.2.symm ϕ₀.1).integrable_comp (integrable_example1Dist hR.le).aestronglyMeasurable).mpr
      (integrable_example1Dist hR.le)
  have hP_g₀_int : Integrable (fun z ↦ P.eval z * example1Dist R (ϕ₀.1.symm z)) := by
    have h1 : Integrable (fun z ↦ P.eval z * Set.indicator E₀ (fun _ ↦ c) z) := by
      have heq : (fun z ↦ P.eval z * Set.indicator E₀ (fun _ ↦ c) z) =
          E₀.indicator (fun z ↦ P.eval z * c) := by
        ext z; by_cases hz : z ∈ E₀ <;> simp [hz]
      rw [heq, integrable_indicator_iff hE₀_meas]
      have hinv : E₀ = ϕ₀.1.symm ⁻¹' phaseSpaceBall2 R := by
        ext z
        rw [Set.mem_preimage, hsublevel z, affineSLMeasurePreservingEquiv_symm_apply, add_zero]
        exact (example1MinimizerSL_inv_mem_ball_iff hε R z).symm
      have hE₀_fin : volume E₀ < ⊤ := by
        rw [hinv, (ϕ₀.2.symm ϕ₀.1).measure_preimage
          (measurableSet_phaseSpaceBall2 R).nullMeasurableSet, volume_phaseSpaceBall2 hR.le]
        exact ENNReal.ofReal_lt_top
      refine IntegrableOn.of_bound hE₀_fin (hcont_P.mul continuous_const).aestronglyMeasurable
        ((R ^ 2 * Real.sqrt ε) * c) (ae_restrict_of_forall_mem hE₀_meas fun z hz ↦ ?_)
      have hP_nn : 0 ≤ P.eval z := by simp only [P, example1Potential_eval_apply]; positivity
      rw [norm_mul, Real.norm_of_nonneg hP_nn, Real.norm_of_nonneg hc_nonneg]
      exact mul_le_mul_of_nonneg_right (le_of_lt hz) hc_nonneg
    exact h1.congr (Filter.Eventually.of_forall fun z ↦ by dsimp only; rw [hg₀_eq z])
  have hP_bdd : BddBelow (Set.range P.eval) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; simp only [P, example1Potential_eval_apply]; positivity⟩
  apply le_antisymm
  · refine (gardnerEnergy_le hP_bdd (example1Dist_nonneg R) (integrable_example1Dist hR.le)
      ϕ₀ hP_g₀_int).trans_eq ?_
    rw [hfn]; exact distributionEnergy_example1MinimizerSL hR hε
  · have h0_int : Integrable (fun z ↦ P.eval z * example1Dist R z) := by
      have heq : (fun z : PhaseSpace 2 ↦ P.eval z * example1Dist R z) = fun z ↦
          z (Sum.inl 0) * z (Sum.inl 0) * example1Dist R z +
            ε ^ 2 * (z (Sum.inl 1) * z (Sum.inl 1) * example1Dist R z) +
            z (Sum.inr 0) * z (Sum.inr 0) * example1Dist R z +
            z (Sum.inr 1) * z (Sum.inr 1) * example1Dist R z := by
        ext z; simp only [P, example1Potential_eval_apply]; ring
      rw [heq]
      have hi := integrable_coord_mul_coord_mul_example1Dist hR.le
      exact (((hi (Sum.inl 0) (Sum.inl 0)).add ((hi (Sum.inl 1) (Sum.inl 1)).const_mul _)).add
        (hi (Sum.inr 0) (Sum.inr 0))).add (hi (Sum.inr 1) (Sum.inr 1))
    refine le_gardnerEnergy h0_int fun ϕ hϕ_int ↦ ?_
    have hg_int : Integrable (fun z ↦ example1Dist R (ϕ.1.symm z)) :=
      ((ϕ.2.symm ϕ.1).integrable_comp (integrable_example1Dist hR.le).aestronglyMeasurable).mpr
        (integrable_example1Dist hR.le)
    let t : ℝ := R ^ 2 * Real.sqrt ε
    have hpt : ∀ z : PhaseSpace 2,
        P.eval z * example1Dist R (ϕ₀.1.symm z) - t * example1Dist R (ϕ₀.1.symm z) ≤
          P.eval z * example1Dist R (ϕ.1.symm z) - t * example1Dist R (ϕ.1.symm z) := by
      intro z
      rw [hg₀_eq z]
      have hg_le : example1Dist R (ϕ.1.symm z) ≤ c := by
        rw [example1Dist_apply]
        exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ hc_nonneg) _
      have hmul_nn : 0 ≤ (P.eval z - t) * (example1Dist R (ϕ.1.symm z) -
          Set.indicator E₀ (fun _ ↦ c) z) := by
        by_cases hz : z ∈ E₀
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_neg.mpr hz).le
            (by rw [Set.indicator_of_mem hz]; linarith)
        · exact mul_nonneg (sub_nonneg.mpr (not_lt.mp hz))
            (by rw [Set.indicator_of_notMem hz, sub_zero]; exact example1Dist_nonneg R _)
      linarith
    have hint_le := integral_mono (hP_g₀_int.sub (hg₀_int.const_mul t))
      (hϕ_int.sub (hg_int.const_mul t)) hpt
    simp only [Pi.sub_apply] at hint_le
    rw [integral_sub hP_g₀_int (hg₀_int.const_mul t),
      integral_sub hϕ_int (hg_int.const_mul t), integral_const_mul, integral_const_mul,
      (ϕ₀.2.symm ϕ₀.1).integral_comp' (example1Dist R),
      (ϕ.2.symm ϕ.1).integral_comp' (example1Dist R)] at hint_le
    have hE₀_val : (∫ z, P.eval z * example1Dist R (ϕ₀.1.symm z)) = 4 * Real.sqrt ε := by
      rw [← distributionEnergy_def, hfn]; exact distributionEnergy_example1MinimizerSL hR hε
    rw [distributionEnergy_def]
    linarith

/-- For `example1Dist R` under `example1Potential ε`, the nonlinear and linear Gardner energies
coincide (`E_G = E_{SL(4)}`). -/
theorem gardnerEnergy_example1Dist_eq_linearGardnerEnergy {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    gardnerEnergy (example1Potential ε).eval (example1Dist R) =
      linearGardnerEnergy (example1Potential ε).eval (example1Dist R) := by
  rw [gardnerEnergy_example1Dist hR hε, linearGardnerEnergy_example1Dist hR hε]

private lemma example1_energyRatio_eq {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    linearGromovEnergy (example1Potential ε).eval (example1Dist R) /
        linearGardnerEnergy (example1Potential ε).eval (example1Dist R) =
      (2 * Real.sqrt ε)⁻¹ + Real.sqrt ε / 2 := by
  rw [linearGromovEnergy_example1Dist hR hε, linearGardnerEnergy_example1Dist hR hε]
  have hs : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
  field_simp
  linarith

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨(max b 0) ^ 2, fun _ hx ↦
    (le_max_left b 0).trans
      ((Real.sqrt_sq (le_max_right b 0)).symm.le.trans (Real.sqrt_le_sqrt hx))⟩

/-- As `ε → 0⁺`, `E_{Sp(4)}` for `example1Dist R` under `example1Potential ε` tends to `2`. -/
theorem tendsto_linearGromovEnergy_nhdsWithin_zero {R : ℝ} (hR : 0 < R) :
    Tendsto (fun ε : ℝ ↦ linearGromovEnergy (example1Potential ε).eval (example1Dist R))
      (𝓝[>] 0) (𝓝 2) := by
  have hev : (fun ε : ℝ ↦ linearGromovEnergy (example1Potential ε).eval (example1Dist R)) =ᶠ[𝓝[>] 0]
      fun ε ↦ 2 * (1 + ε) :=
    Filter.Eventually.mono self_mem_nhdsWithin fun _ hε ↦ linearGromovEnergy_example1Dist hR hε
  refine Tendsto.congr' hev.symm ?_
  have ht : Tendsto (fun ε : ℝ ↦ 2 * (1 + ε)) (𝓝 (0 : ℝ)) (𝓝 (2 * (1 + 0))) :=
    (continuous_const.mul (continuous_const.add continuous_id)).continuousAt.tendsto
  simpa using ht.mono_left nhdsWithin_le_nhds

/-- As `ε → +∞`, `E_{Sp(4)} - E_{SL(4)}` for `example1Dist R` under `example1Potential ε` diverges
to `+∞`. -/
theorem tendsto_linearGromovEnergy_sub_linearGardnerEnergy_atTop {R : ℝ} (hR : 0 < R) :
    Tendsto (fun ε : ℝ ↦
      linearGromovEnergy (example1Potential ε).eval (example1Dist R) -
        linearGardnerEnergy (example1Potential ε).eval (example1Dist R)) atTop atTop := by
  have hev : (fun ε : ℝ ↦
      linearGromovEnergy (example1Potential ε).eval (example1Dist R) -
        linearGardnerEnergy (example1Potential ε).eval (example1Dist R)) =ᶠ[atTop]
      fun ε ↦ 2 * (Real.sqrt ε - 1) ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    rw [linearGromovEnergy_example1Dist hR hε, linearGardnerEnergy_example1Dist hR hε]
    have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    nlinarith
  refine Tendsto.congr' hev.symm (Tendsto.const_mul_atTop two_pos
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_atTop_add_const_right atTop (-1) tendsto_sqrt_atTop)))

/-- As `ε → 0⁺`, `E_{Sp(4)} / E_{SL(4)}` for `example1Dist R` under `example1Potential ε` diverges
to `+∞`. -/
theorem tendsto_linearGromovEnergy_div_linearGardnerEnergy_nhdsWithin_zero {R : ℝ} (hR : 0 < R) :
    Tendsto (fun ε : ℝ ↦
      linearGromovEnergy (example1Potential ε).eval (example1Dist R) /
        linearGardnerEnergy (example1Potential ε).eval (example1Dist R)) (𝓝[>] 0) atTop := by
  have hev : (fun ε : ℝ ↦
      linearGromovEnergy (example1Potential ε).eval (example1Dist R) /
        linearGardnerEnergy (example1Potential ε).eval (example1Dist R)) =ᶠ[𝓝[>] 0]
      fun ε ↦ (2 * Real.sqrt ε)⁻¹ + Real.sqrt ε / 2 :=
    Filter.Eventually.mono self_mem_nhdsWithin fun _ hε ↦ example1_energyRatio_eq hR hε
  refine Tendsto.congr' hev.symm ?_
  have hsqrt0 : Tendsto (fun ε : ℝ ↦ 2 * Real.sqrt ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun ε : ℝ ↦ 2 * Real.sqrt ε) (𝓝 (0 : ℝ)) (𝓝 (2 * Real.sqrt 0)) :=
        (continuous_const.mul Real.continuous_sqrt).continuousAt.tendsto
      rw [show (2 : ℝ) * Real.sqrt 0 = 0 by simp] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · exact Filter.Eventually.mono self_mem_nhdsWithin fun _ hε ↦
        mul_pos two_pos (Real.sqrt_pos.mpr hε)
  exact tendsto_atTop_mono
    (fun ε ↦ by dsimp only [Function.comp_apply]; linarith [Real.sqrt_nonneg ε])
    (tendsto_inv_nhdsGT_zero.comp hsqrt0)

/-- As `ε → +∞`, `E_{Sp(4)} / E_{SL(4)}` for `example1Dist R` under `example1Potential ε` diverges
to `+∞`. -/
theorem tendsto_linearGromovEnergy_div_linearGardnerEnergy_atTop {R : ℝ} (hR : 0 < R) :
    Tendsto (fun ε : ℝ ↦
      linearGromovEnergy (example1Potential ε).eval (example1Dist R) /
        linearGardnerEnergy (example1Potential ε).eval (example1Dist R)) atTop atTop := by
  have hev : (fun ε : ℝ ↦
      linearGromovEnergy (example1Potential ε).eval (example1Dist R) /
        linearGardnerEnergy (example1Potential ε).eval (example1Dist R)) =ᶠ[atTop]
      fun ε ↦ (2 * Real.sqrt ε)⁻¹ + Real.sqrt ε / 2 :=
    Filter.Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun _ hε ↦ example1_energyRatio_eq hR hε
  refine Tendsto.congr' hev.symm (tendsto_atTop_mono (fun ε ↦ by
    have hnn : 0 ≤ (2 * Real.sqrt ε)⁻¹ := inv_nonneg.mpr (by positivity); linarith)
    (tendsto_sqrt_atTop.atTop_div_const two_pos))

/-! ### 4. Section 2.3 Errata Counterexamples -/

/-- When `R ≠ √6` (`0 < R`), `particleNumber (example1Dist R) = 6 / R² ≠ 1`. -/
theorem example1_erratum_particleNumber_ne_one {R : ℝ} (hR : 0 < R) (hR6 : R ≠ Real.sqrt 6) :
    particleNumber (example1Dist R) ≠ 1 := by
  rw [particleNumber_example1Dist hR]
  intro h
  have hsq : R ^ 2 = 6 := by
    have hR0 : R ^ 2 ≠ 0 := (pow_pos hR 2).ne'
    field_simp at h; linarith
  exact hR6 (by rw [← hsq, Real.sqrt_sq hR.le])

/-- When `ε ≠ 1` (`0 < R`, `0 < ε`), the initial energy `3 + ε²` of `example1Dist R` differs from
`3 + ε`. -/
theorem example1_erratum_initialEnergy_ne {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hε1 : ε ≠ 1) :
    distributionEnergy (example1Potential ε).eval (example1Dist R) ≠ 3 + ε := by
  rw [distributionEnergy_example1Dist hR ε]
  intro h
  rcases mul_eq_zero.mp (show ε * (ε - 1) = 0 by linarith) with rfl | h0
  · exact hε.ne' rfl
  · exact hε1 (sub_eq_zero.mp h0)

/-- The linear Gardner energy `4 √ε` of `example1Dist R` (`0 < R`, `0 < ε`) differs from `√ε`. -/
theorem example1_erratum_linearGardner_ne {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    linearGardnerEnergy (example1Potential ε).eval (example1Dist R) ≠ Real.sqrt ε := by
  rw [linearGardnerEnergy_example1Dist hR hε]
  linarith [Real.sqrt_pos.mpr hε]

/-- The linear Gromov energy `2 (1 + ε)` of `example1Dist R` (`0 < R`, `0 < ε`) differs from
`(1 + ε) / 2`. -/
theorem example1_erratum_linearGromov_ne {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    linearGromovEnergy (example1Potential ε).eval (example1Dist R) ≠ (1 + ε) / 2 := by
  rw [linearGromovEnergy_example1Dist hR hε]
  linarith

/-- When `R ≠ √6` (`0 < R`), the rescaled amplitude `6 / (R² |B(R)|)` of `example1Dist R` (and of
its `SL(4)` pushforward) differs from `1 / |B(R)|`. -/
theorem example1_erratum_pushed_prefactor_ne {R : ℝ} (hR : 0 < R) (hR6 : R ≠ Real.sqrt 6) :
    6 / (R ^ 2 * volume.real (phaseSpaceBall2 R)) ≠ 1 / volume.real (phaseSpaceBall2 R) := by
  intro h
  have hvol : volume.real (phaseSpaceBall2 R) ≠ 0 := (volume_real_phaseSpaceBall2_pos hR).ne'
  have hR0 : R ^ 2 ≠ 0 := (pow_pos hR 2).ne'
  have hsq : R ^ 2 = 6 := by field_simp at h; linarith
  exact hR6 (by rw [← hsq, Real.sqrt_sq hR.le])

/-! ### 5. Example 2 Gaussian Distribution and Moments -/

/-- Two-degree-of-freedom anisotropic Gaussian distribution
`f₀(z) = (2 (2π)²)⁻¹ exp(-1/2 * (p_x² + p_y² + (1/4) x² + y²))`. -/
noncomputable def example2Dist (z : PhaseSpace 2) : ℝ :=
  (2 * (2 * Real.pi) ^ 2)⁻¹ *
    Real.exp (-(1 / 2 : ℝ) *
      (z (Sum.inr 0) ^ 2 + z (Sum.inr 1) ^ 2 +
        (1 / 4 : ℝ) * z (Sum.inl 0) ^ 2 + z (Sum.inl 1) ^ 2))

lemma example2Dist_def :
    example2Dist = fun z : PhaseSpace 2 ↦
      (2 * (2 * Real.pi) ^ 2)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) *
          (z (Sum.inr 0) ^ 2 + z (Sum.inr 1) ^ 2 +
            (1 / 4 : ℝ) * z (Sum.inl 0) ^ 2 + z (Sum.inl 1) ^ 2)) := by rfl

@[simp]
lemma example2Dist_apply (z : PhaseSpace 2) :
    example2Dist z =
      (2 * (2 * Real.pi) ^ 2)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) *
          (z (Sum.inr 0) ^ 2 + z (Sum.inr 1) ^ 2 +
            (1 / 4 : ℝ) * z (Sum.inl 0) ^ 2 + z (Sum.inl 1) ^ 2)) := by rfl

theorem example2Dist_nonneg (z : PhaseSpace 2) : 0 ≤ example2Dist z := by
  rw [example2Dist_apply]; positivity

theorem example2Dist_pos (z : PhaseSpace 2) : 0 < example2Dist z := by
  rw [example2Dist_apply]; positivity

private noncomputable def ex2Rate : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim ![1 / 8, 1 / 2] ![1 / 2, 1 / 2]

private lemma ex2Rate_pos (k : Fin 2 ⊕ Fin 2) : 0 < ex2Rate k := by
  rcases k with k | k <;> fin_cases k <;> simp [ex2Rate]

private lemma example2Dist_eq_prod (z : PhaseSpace 2) :
    example2Dist z =
      (2 * (2 * Real.pi) ^ 2)⁻¹ * ∏ k : Fin 2 ⊕ Fin 2, Real.exp (-ex2Rate k * z k ^ 2) := by
  rw [example2Dist_apply, ← Real.exp_sum, Fintype.sum_sum_type, Fin.sum_univ_two,
    Fin.sum_univ_two]
  congr 2
  simp only [ex2Rate, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma example2Dist_mul_coord_eq_prod (i : Fin 2 ⊕ Fin 2) (z : PhaseSpace 2) :
    z i * example2Dist z = (2 * (2 * Real.pi) ^ 2)⁻¹ *
      ∏ k : Fin 2 ⊕ Fin 2, (if k = i then z k else 1) * Real.exp (-ex2Rate k * z k ^ 2) := by
  rw [example2Dist_eq_prod, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

private lemma example2Dist_mul_coord_mul_eq_prod (i j : Fin 2 ⊕ Fin 2) (z : PhaseSpace 2) :
    z i * z j * example2Dist z = (2 * (2 * Real.pi) ^ 2)⁻¹ *
      ∏ k : Fin 2 ⊕ Fin 2, (if k = i then z k else 1) * (if k = j then z k else 1) *
        Real.exp (-ex2Rate k * z k ^ 2) := by
  rw [example2Dist_eq_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_ite_eq', Finset.prod_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

private lemma gaussian_first_moment (b : ℝ) :
    (∫ u : ℝ, u * Real.exp (-b * u ^ 2)) = 0 := by
  have hmp : (∫ u : ℝ, (-u) * Real.exp (-b * (-u) ^ 2)) =
      ∫ u : ℝ, u * Real.exp (-b * u ^ 2) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding (fun u : ℝ ↦ u * Real.exp (-b * u ^ 2))
  have hneg : (fun u : ℝ ↦ (-u) * Real.exp (-b * (-u) ^ 2)) =
      fun u ↦ -(u * Real.exp (-b * u ^ 2)) := by
    ext u; simp
  rw [hneg, integral_neg] at hmp
  linarith

private lemma integrable_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-b * u ^ 2)) := by
  simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)

private lemma gaussian_second_moment {b : ℝ} (hb : 0 < b) :
    (∫ u : ℝ, u ^ 2 * Real.exp (-b * u ^ 2)) = (2 * b)⁻¹ * Real.sqrt (Real.pi / b) := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun t ↦ -(2 * b)⁻¹ * (t * Real.exp (-b * t ^ 2)))
      (u ^ 2 * Real.exp (-b * u ^ 2) - (2 * b)⁻¹ * Real.exp (-b * u ^ 2)) u := fun u ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-b * t ^ 2))
        (Real.exp (-b * u ^ 2) * (-b * (2 * u))) u := by
      convert ((hasDerivAt_pow 2 u).const_mul (-b)).exp using 1; simp [mul_comm]
    convert ((hasDerivAt_id' u).mul hexp).const_mul (-(2 * b)⁻¹) using 1
    field_simp [hb.ne']; ring
  have htop0 : Tendsto (fun u : ℝ ↦ u * Real.exp (-b * u ^ 2)) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb 1).trans_tendsto
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num)))
  have hbot0 : Tendsto (fun u : ℝ ↦ u * Real.exp (-b * u ^ 2)) atBot (𝓝 0) := by
    simpa using ((htop0.comp tendsto_neg_atBot_atTop).neg).congr fun u ↦ by simp
  have hF'_int : Integrable
      (fun u ↦ u ^ 2 * Real.exp (-b * u ^ 2) - (2 * b)⁻¹ * Real.exp (-b * u ^ 2)) :=
    (integrable_sq_mul_exp_neg_mul_sq hb).sub ((integrable_exp_neg_mul_sq hb).const_mul _)
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv hF'_int
    (by simpa using hbot0.const_mul (-(2 * b)⁻¹)) (by simpa using htop0.const_mul (-(2 * b)⁻¹))
  rw [sub_self, integral_sub (integrable_sq_mul_exp_neg_mul_sq hb)
    ((integrable_exp_neg_mul_sq hb).const_mul _), integral_const_mul, integral_gaussian] at hftc
  linarith

private lemma prod_gaussian_norm :
    (∏ k : Fin 2 ⊕ Fin 2, Real.sqrt (Real.pi / ex2Rate k)) = 2 * (2 * Real.pi) ^ 2 := by
  rw [Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [ex2Rate, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show Real.pi / (1 / 8 : ℝ) = 2 ^ 2 * (2 * Real.pi) by ring,
    show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  calc 2 * Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) *
        (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))
      = 2 * (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) ^ 2 := by ring
    _ = 2 * (2 * Real.pi) ^ 2 := by rw [Real.mul_self_sqrt (by positivity)]

private lemma integrable_ex2Prod (c : ℝ) (f : Fin 2 ⊕ Fin 2 → ℝ → ℝ)
    (hf : ∀ k, Integrable (f k)) :
    Integrable (fun z : PhaseSpace 2 ↦ c * ∏ k : Fin 2 ⊕ Fin 2, f k (z k)) :=
  (Integrable.fintype_prod (μ := fun _ ↦ (volume : Measure ℝ)) hf).const_mul c

theorem integrable_example2Dist : Integrable example2Dist := by
  rw [show example2Dist = fun z : PhaseSpace 2 ↦
      (2 * (2 * Real.pi) ^ 2)⁻¹ * ∏ k : Fin 2 ⊕ Fin 2, Real.exp (-ex2Rate k * z k ^ 2) from
    funext example2Dist_eq_prod]
  exact integrable_ex2Prod _ _ fun k ↦ integrable_exp_neg_mul_sq (ex2Rate_pos k)

theorem integrable_coord_mul_example2Dist (i : Fin 2 ⊕ Fin 2) :
    Integrable (fun z ↦ z i * example2Dist z) := by
  rw [show (fun z : PhaseSpace 2 ↦ z i * example2Dist z) =
      fun z ↦ (2 * (2 * Real.pi) ^ 2)⁻¹ *
        ∏ k : Fin 2 ⊕ Fin 2, (if k = i then z k else 1) * Real.exp (-ex2Rate k * z k ^ 2) from
    funext (example2Dist_mul_coord_eq_prod i)]
  refine integrable_ex2Prod _ (fun k u ↦ (if k = i then u else 1) * Real.exp (-ex2Rate k * u ^ 2))
    fun k ↦ ?_
  by_cases hk : k = i
  · subst hk; simpa using integrable_mul_exp_neg_mul_sq (ex2Rate_pos k)
  · simpa [hk] using integrable_exp_neg_mul_sq (ex2Rate_pos k)

theorem integrable_coord_mul_coord_mul_example2Dist (i j : Fin 2 ⊕ Fin 2) :
    Integrable (fun z ↦ z i * z j * example2Dist z) := by
  rw [show (fun z : PhaseSpace 2 ↦ z i * z j * example2Dist z) =
      fun z ↦ (2 * (2 * Real.pi) ^ 2)⁻¹ *
        ∏ k : Fin 2 ⊕ Fin 2, (if k = i then z k else 1) * (if k = j then z k else 1) *
          Real.exp (-ex2Rate k * z k ^ 2) from
    funext (example2Dist_mul_coord_mul_eq_prod i j)]
  refine integrable_ex2Prod _
    (fun k u ↦ (if k = i then u else 1) * (if k = j then u else 1) *
      Real.exp (-ex2Rate k * u ^ 2)) fun k ↦ ?_
  by_cases hki : k = i
  · subst hki
    by_cases hkj : k = j
    · subst hkj; simpa [← sq] using integrable_sq_mul_exp_neg_mul_sq (ex2Rate_pos k)
    · simpa [hkj] using integrable_mul_exp_neg_mul_sq (ex2Rate_pos k)
  · by_cases hkj : k = j
    · subst hkj; simpa [hki] using integrable_mul_exp_neg_mul_sq (ex2Rate_pos k)
    · simpa [hki, hkj] using integrable_exp_neg_mul_sq (ex2Rate_pos k)

/-- Total particle number of `example2Dist` is `1`. -/
theorem particleNumber_example2Dist : particleNumber example2Dist = 1 := by
  rw [particleNumber_def, show example2Dist = fun z : PhaseSpace 2 ↦
      (2 * (2 * Real.pi) ^ 2)⁻¹ * ∏ k : Fin 2 ⊕ Fin 2, Real.exp (-ex2Rate k * z k ^ 2) from
    funext example2Dist_eq_prod, integral_const_mul,
    MeasureTheory.integral_fintype_prod_volume_eq_prod (fun k u ↦ Real.exp (-ex2Rate k * u ^ 2))]
  simp_rw [integral_gaussian, prod_gaussian_norm]
  exact inv_mul_cancel₀ (by positivity)

private lemma particleNumber_example2Dist_pos : 0 < particleNumber example2Dist := by
  rw [particleNumber_example2Dist]; exact zero_lt_one

/-- Center of mass of `example2Dist` is `0`. -/
theorem centerOfMass_example2Dist : centerOfMass example2Dist = 0 := by
  ext i
  rw [centerOfMass_apply, Pi.zero_apply, particleNumber_example2Dist, inv_one, one_mul,
    show (fun z : PhaseSpace 2 ↦ z i * example2Dist z) =
      fun z ↦ (2 * (2 * Real.pi) ^ 2)⁻¹ *
        ∏ k : Fin 2 ⊕ Fin 2, (if k = i then z k else 1) * Real.exp (-ex2Rate k * z k ^ 2) from
      funext (example2Dist_mul_coord_eq_prod i),
    integral_const_mul, MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun k u ↦ (if k = i then u else 1) * Real.exp (-ex2Rate k * u ^ 2))]
  have hprod0 : (∏ k : Fin 2 ⊕ Fin 2,
      ∫ u : ℝ, (if k = i then u else 1) * Real.exp (-ex2Rate k * u ^ 2)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [↓reduceIte]; exact gaussian_first_moment _
  rw [hprod0, mul_zero]

/-- Covariance matrix of `example2Dist` is `diag(4, 1, 1, 1)`. -/
theorem covarianceMatrix_example2Dist :
    covarianceMatrix example2Dist = Matrix.diagonal (Sum.elim ![4, 1] ![1, 1]) := by
  ext i j
  rw [covarianceMatrix_apply, centerOfMass_example2Dist]
  simp_rw [add_zero]
  rw [show (fun z : PhaseSpace 2 ↦ z i * z j * example2Dist z) =
      fun z ↦ (2 * (2 * Real.pi) ^ 2)⁻¹ *
        ∏ k : Fin 2 ⊕ Fin 2, (if k = i then z k else 1) * (if k = j then z k else 1) *
          Real.exp (-ex2Rate k * z k ^ 2) from
      funext (example2Dist_mul_coord_mul_eq_prod i j),
    integral_const_mul, MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun k u ↦ (if k = i then u else 1) * (if k = j then u else 1) *
        Real.exp (-ex2Rate k * u ^ 2))]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : (∫ u : ℝ, (if i = i then u else 1) * (if i = i then u else 1) *
        Real.exp (-ex2Rate i * u ^ 2)) = (2 * ex2Rate i)⁻¹ * Real.sqrt (Real.pi / ex2Rate i) := by
      simp only [↓reduceIte, ← sq]; exact gaussian_second_moment (ex2Rate_pos i)
    have herase : (∏ k ∈ Finset.univ.erase i,
        ∫ u : ℝ, (if k = i then u else 1) * (if k = i then u else 1) *
          Real.exp (-ex2Rate k * u ^ 2)) =
        ∏ k ∈ Finset.univ.erase i, Real.sqrt (Real.pi / ex2Rate k) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp only [(Finset.mem_erase.mp hk).1, ↓reduceIte, mul_one, one_mul]
      exact integral_gaussian _
    rw [hdiag, herase, mul_assoc, Finset.mul_prod_erase Finset.univ
      (fun k ↦ Real.sqrt (Real.pi / ex2Rate k)) (Finset.mem_univ i), prod_gaussian_norm,
      show (2 * (2 * Real.pi) ^ 2)⁻¹ * ((2 * ex2Rate i)⁻¹ * (2 * (2 * Real.pi) ^ 2)) =
        (2 * ex2Rate i)⁻¹ from by field_simp [Real.pi_ne_zero]]
    rcases i with i | i <;> fin_cases i <;> norm_num [ex2Rate]
  · rw [Matrix.diagonal_apply_ne _ hij]
    have hprod0 : (∏ k : Fin 2 ⊕ Fin 2,
        ∫ u : ℝ, (if k = i then u else 1) * (if k = j then u else 1) *
          Real.exp (-ex2Rate k * u ^ 2)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [↓reduceIte, hij, mul_one]; exact gaussian_first_moment _
    rw [hprod0, mul_zero]

theorem posDef_covarianceMatrix_example2Dist : (covarianceMatrix example2Dist).PosDef := by
  rw [covarianceMatrix_example2Dist, posDef_diagonal_iff]
  rintro (i | i) <;> fin_cases i <;> norm_num

/-! ### 6. Example 2 Symplectic Spectrum, Energies, Tangency, and Non-Differentiability -/

private lemma example2SymplecticDiagH_mem_sp :
    Matrix.diagonal (Sum.elim ![(Real.sqrt 2)⁻¹, 1] ![Real.sqrt 2, 1]) ∈
      Matrix.symplecticGroup (Fin 2) ℝ := by
  rw [mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul, diagonal_transpose,
    symplecticJ_def, ← fromBlocks_diagonal, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    add_zero, zero_add, neg_zero, diagonal_mul_diagonal]
  have h1 : (fun i : Fin 2 ↦ (![(Real.sqrt 2)⁻¹, 1] : Fin 2 → ℝ) i *
      (![Real.sqrt 2, 1] : Fin 2 → ℝ) i) = fun _ ↦ 1 := by ext i; fin_cases i <;> simp
  have h2' : (fun i : Fin 2 ↦ (![Real.sqrt 2, 1] : Fin 2 → ℝ) i *
      (![(Real.sqrt 2)⁻¹, 1] : Fin 2 → ℝ) i) = fun _ ↦ 1 := by ext i; fin_cases i <;> simp
  rw [h1, h2', diagonal_one]

/-- Symplectic diagonalizer `S_H = diag(2^{-1/2}, 1, 2^{1/2}, 1) ∈ Sp(4)` of
`covarianceMatrix example2Dist`. -/
noncomputable def example2SymplecticDiagH : Matrix.symplecticGroup (Fin 2) ℝ :=
  ⟨Matrix.diagonal (Sum.elim ![(Real.sqrt 2)⁻¹, 1] ![Real.sqrt 2, 1]),
    example2SymplecticDiagH_mem_sp⟩

@[simp]
lemma coe_example2SymplecticDiagH :
    ((example2SymplecticDiagH : Matrix.symplecticGroup (Fin 2) ℝ) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      Matrix.diagonal (Sum.elim ![(Real.sqrt 2)⁻¹, 1] ![Real.sqrt 2, 1]) := by rfl

/-- The descending symplectic eigenvalues of `covarianceMatrix example2Dist` are `![2, 1]`. -/
theorem symplecticEigenvaluesDesc_example2Dist (hH : (covarianceMatrix example2Dist).PosDef) :
    symplecticEigenvaluesDesc hH = ![2, 1] := by
  have hconj : example2SymplecticDiagH.1ᵀ * covarianceMatrix example2Dist *
      example2SymplecticDiagH.1 = Matrix.williamsonDiag ![2, 1] := by
    rw [coe_example2SymplecticDiagH, covarianceMatrix_example2Dist, diagonal_transpose,
      diagonal_mul_diagonal, diagonal_mul_diagonal, williamsonDiag_eq_diagonal_sumElim]
    congr 1
    ext (i | i) <;> fin_cases i
    · change (Real.sqrt 2)⁻¹ * 4 * (Real.sqrt 2)⁻¹ = 2
      rw [show (Real.sqrt 2)⁻¹ * 4 * (Real.sqrt 2)⁻¹ = 4 * ((Real.sqrt 2)⁻¹) ^ 2 by ring,
        inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    · simp
    · simp
    · simp
  have hd_pos : ∀ i : Fin 2, (0 : ℝ) < (![2, 1] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hd_anti : Antitone (![2, 1] : Fin 2 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  exact symplecticEigenvaluesDesc_eq_of_williamson hH example2SymplecticDiagH.2
    hd_pos hd_anti hconj

private lemma integrable_centered_coord_mul_example2Dist (i j : Fin 2 ⊕ Fin 2) :
    Integrable (fun z ↦ z i * z j * example2Dist (z + centerOfMass example2Dist)) := by
  simpa only [centerOfMass_example2Dist, add_zero] using
    integrable_coord_mul_coord_mul_example2Dist i j

/-- Initial energy of `example2Dist` under `example1Potential ε` is `6 + ε²`. -/
theorem distributionEnergy_example2Dist (ε : ℝ) :
    distributionEnergy (example1Potential ε).eval example2Dist = 6 + ε ^ 2 := by
  rw [distributionEnergy_example1Potential_centered integrable_example2Dist
    centerOfMass_example2Dist integrable_centered_coord_mul_example2Dist,
    covarianceMatrix_example2Dist, example1Potential_V, diagonal_mul_diagonal, trace_diagonal,
    Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [add_assoc]
  ring

/-- Linear Gardner energy of `example2Dist` under `example1Potential ε` (`0 < ε`) is
`4 √(2 ε)`. -/
theorem linearGardnerEnergy_example2Dist {ε : ℝ} (hε : 0 < ε) :
    linearGardnerEnergy (example1Potential ε).eval example2Dist = 4 * Real.sqrt (2 * ε) := by
  rw [linearGardnerEnergy_eq (example1Potential ε) (example1Potential_V_posDef hε)
    posDef_covarianceMatrix_example2Dist particleNumber_example2Dist_pos integrable_example2Dist
    integrable_coord_mul_example2Dist integrable_centered_coord_mul_example2Dist,
    example1Potential_V₀, mul_zero, zero_add, covarianceMatrix_example2Dist,
    example1Potential_V, diagonal_mul_diagonal, det_diagonal, Fintype.prod_sum_type,
    Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, mul_one]
  rw [show (2 * (2 : ℕ) : ℝ) = 4 by norm_num, show 4 * ε ^ 2 = (2 * ε) ^ 2 by ring,
    ← Real.rpow_natCast (2 * ε) 2, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
  norm_num

/-- Linear Gromov energy of `example2Dist` under `example1Potential ε` for `0 < ε < 1` is
`4 ε + 2`. -/
theorem linearGromovEnergy_example2Dist_lt {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    linearGromovEnergy (example1Potential ε).eval example2Dist = 4 * ε + 2 := by
  rw [linearGromovEnergy_eq (example1Potential ε) (example1Potential_V_posDef hε)
    posDef_covarianceMatrix_example2Dist particleNumber_example2Dist_pos integrable_example2Dist
    integrable_coord_mul_example2Dist integrable_centered_coord_mul_example2Dist,
    example1Potential_V₀, mul_zero, zero_add,
    symplecticEigenvaluesDesc_example2Dist posDef_covarianceMatrix_example2Dist,
    symplecticEigenvaluesDesc_example1Potential hε, Fin.sum_univ_two]
  simp [Fin.rev, min_eq_right hε1.le, max_eq_left hε1.le]
  ring

/-- Linear Gromov energy of `example2Dist` under `example1Potential ε` for `1 ≤ ε` is
`2 ε + 4`. -/
theorem linearGromovEnergy_example2Dist_ge {ε : ℝ} (hε : 1 ≤ ε) :
    linearGromovEnergy (example1Potential ε).eval example2Dist = 2 * ε + 4 := by
  have hε_pos : 0 < ε := by linarith
  rw [linearGromovEnergy_eq (example1Potential ε) (example1Potential_V_posDef hε_pos)
    posDef_covarianceMatrix_example2Dist particleNumber_example2Dist_pos integrable_example2Dist
    integrable_coord_mul_example2Dist integrable_centered_coord_mul_example2Dist,
    example1Potential_V₀, mul_zero, zero_add,
    symplecticEigenvaluesDesc_example2Dist posDef_covarianceMatrix_example2Dist,
    symplecticEigenvaluesDesc_example1Potential hε_pos, Fin.sum_univ_two]
  simp [Fin.rev, min_eq_left hε, max_eq_right hε]
  ring

private lemma hasDerivAt_linear (a b x : ℝ) : HasDerivAt (fun t ↦ a * t + b) a x := by
  simpa using ((hasDerivAt_id' x).const_mul a).add_const b

private lemma hasDerivAt_example2Gardner {ε₀ d : ℝ} (hε₀ : 0 < ε₀)
    (hd : 4 / Real.sqrt (2 * ε₀) = d) :
    HasDerivAt (fun ε ↦ linearGardnerEnergy (example1Potential ε).eval example2Dist) d ε₀ := by
  have hder : HasDerivAt (fun ε : ℝ ↦ 4 * Real.sqrt (2 * ε)) d ε₀ := by
    convert (HasDerivAt.sqrt (HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id' ε₀))
      (by positivity)).const_mul 4 using 1
    rw [← hd]
    have hs : Real.sqrt (2 * ε₀) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  exact hder.congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioi_mem_nhds hε₀) fun _ hε ↦ linearGardnerEnergy_example2Dist hε)

/-- Tangency of `E_{SL(4)}` and `E_{Sp(4)}` for `example2Dist` under `example1Potential` at
`ε = 1 / 2`: both take value `4` and derivative `4`. -/
theorem linearGardnerEnergy_eq_linearGromovEnergy_example2Dist_half :
    linearGardnerEnergy (example1Potential (1 / 2)).eval example2Dist = 4 ∧
      linearGromovEnergy (example1Potential (1 / 2)).eval example2Dist = 4 ∧
      HasDerivAt
        (fun ε ↦ linearGardnerEnergy (example1Potential ε).eval example2Dist) 4 (1 / 2) ∧
      HasDerivAt
        (fun ε ↦ linearGromovEnergy (example1Potential ε).eval example2Dist) 4 (1 / 2) := by
  have hg : linearGardnerEnergy (example1Potential (1 / 2)).eval example2Dist = 4 := by
    rw [linearGardnerEnergy_example2Dist (by norm_num)]; norm_num
  have hsp : linearGromovEnergy (example1Potential (1 / 2)).eval example2Dist = 4 := by
    rw [linearGromovEnergy_example2Dist_lt (by norm_num) (by norm_num)]; norm_num
  refine ⟨hg, hsp, hasDerivAt_example2Gardner (by norm_num) (by norm_num),
    (hasDerivAt_linear 4 2 (1 / 2)).congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)] with ε hε
  exact linearGromovEnergy_example2Dist_lt hε.1 hε.2

/-- Tangency of `E_{SL(4)}` and `E_{Sp(4)}` for `example2Dist` under `example1Potential` at
`ε = 2`: both take value `8` and derivative `2`. -/
theorem linearGardnerEnergy_eq_linearGromovEnergy_example2Dist_two :
    linearGardnerEnergy (example1Potential 2).eval example2Dist = 8 ∧
      linearGromovEnergy (example1Potential 2).eval example2Dist = 8 ∧
      HasDerivAt (fun ε ↦ linearGardnerEnergy (example1Potential ε).eval example2Dist) 2 2 ∧
      HasDerivAt (fun ε ↦ linearGromovEnergy (example1Potential ε).eval example2Dist) 2 2 := by
  have h4 : Real.sqrt (2 * 2) = 2 := by
    rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hg : linearGardnerEnergy (example1Potential 2).eval example2Dist = 8 := by
    rw [linearGardnerEnergy_example2Dist (by norm_num), h4]; norm_num
  have hsp : linearGromovEnergy (example1Potential 2).eval example2Dist = 8 := by
    rw [linearGromovEnergy_example2Dist_ge (by norm_num)]; norm_num
  refine ⟨hg, hsp, hasDerivAt_example2Gardner (by norm_num) (by rw [h4]; norm_num),
    (hasDerivAt_linear 2 4 2).congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)] with ε hε
  exact linearGromovEnergy_example2Dist_ge hε.le

/-- `ε ↦ E_{Sp(4)}(ε)` for `example2Dist` under `example1Potential` fails to be differentiable at
`ε = 1` (left derivative `4` versus right derivative `2`). -/
theorem not_differentiableAt_linearGromovEnergy_example2Dist_one :
    ¬ DifferentiableAt ℝ
        (fun ε ↦ linearGromovEnergy (example1Potential ε).eval example2Dist) 1 := by
  intro hf
  have h1 : linearGromovEnergy (example1Potential 1).eval example2Dist = 6 := by
    rw [linearGromovEnergy_example2Dist_ge le_rfl]; norm_num
  have hleft : HasDerivWithinAt
      (fun ε ↦ linearGromovEnergy (example1Potential ε).eval example2Dist) 4 (Iio 1) 1 :=
    (hasDerivAt_linear 4 2 1).hasDerivWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (Ioi_mem_nhds zero_lt_one)
        fun ε hε hlt ↦ linearGromovEnergy_example2Dist_lt hε hlt)) (by linarith [h1])
  have hright : HasDerivWithinAt
      (fun ε ↦ linearGromovEnergy (example1Potential ε).eval example2Dist) 2 (Ici 1) 1 :=
    (hasDerivAt_linear 2 4 1).hasDerivWithinAt.congr
      (fun ε hε ↦ linearGromovEnergy_example2Dist_ge hε) (by linarith [h1])
  have heq4 : deriv (fun ε ↦ linearGromovEnergy (example1Potential ε).eval example2Dist) 1 = 4 :=
    (uniqueDiffWithinAt_Iio 1).eq_deriv _ hf.hasDerivAt.hasDerivWithinAt hleft
  have heq2 : deriv (fun ε ↦ linearGromovEnergy (example1Potential ε).eval example2Dist) 1 = 2 :=
    (uniqueDiffWithinAt_Ici 1).eq_deriv _ hf.hasDerivAt.hasDerivWithinAt hright
  linarith

end Papers.arxiv_2503_07965
