module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.LocalHigherError
public import Papers.arxiv_2508_16485.QuicsortContractivity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation

/-!
# Coordinate Transformation Matrix and Phase-Space `L_2` Helpers

This module formalizes the block coordinate transformation `A = [[0, I_d], [γ I_d, I_d]]`
(generalized to `coordMatrix d w z`), its exact singular values `σ_min`, `σ_max`, spectral condition
number `κ = σ_max / σ_min`, `L_2` norm equivalence, measurability of `quicsortProcess`, and the
`L_2` conditional-expectation inner-product bound used in `GlobalError.lean`, under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2508.16485».coordMatrix`, `Papers.«arxiv-2508.16485».coordTransform`,
  `Papers.«arxiv-2508.16485».coordSigmaMax`, `Papers.«arxiv-2508.16485».coordSigmaMin`,
  `Papers.«arxiv-2508.16485».coordCondNum`: coordinate change, singular values, condition number.
* `Papers.«arxiv-2508.16485».norm_coordTransform_bounds`, `lpNorm_coordTransform_bounds`:
  exact pointwise and `L_2` equivalence bounds.
* `Papers.«arxiv-2508.16485».measurable_quicsortProcess_filtration`: filtration measurability
  of QUICSORT iterates.
* `Papers.«arxiv-2508.16485».integral_inner_le_lpNorm_condExp`: conditional-expectation inner
  product bound `∫ ⟪y, z⟫ ∂P ≤ ‖y‖_{L₂} ‖E[z | m]‖_{L₂}`.

## Source correspondence

* Appendix D (`thm:global_error_bound_app`, lines 1992–2141) in `arXiv:2508.16485v1`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace

/-! ### Coordinate Transformation Matrix, Singular Values, and Condition Number -/

section CoordinateTransform

/-- Block coordinate transformation matrix `A = [[w I_d, I_d], [z I_d, I_d]]` on `Fin (d + d)`. -/
def coordMatrix (d : ℕ) (w z : ℝ) : Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (w • (1 : Matrix (Fin d) (Fin d) ℝ)) (1 : Matrix (Fin d) (Fin d) ℝ)
      (z • (1 : Matrix (Fin d) (Fin d) ℝ)) (1 : Matrix (Fin d) (Fin d) ℝ))

theorem coordMatrix_def (d : ℕ) (w z : ℝ) :
    coordMatrix d w z = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (w • (1 : Matrix (Fin d) (Fin d) ℝ)) (1 : Matrix (Fin d) (Fin d) ℝ)
        (z • (1 : Matrix (Fin d) (Fin d) ℝ)) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [coordMatrix]

/-- Continuous linear block coordinate map `phasePack (x, v) ↦ phasePack (w x + v, z x + v)`. -/
def coordTransform {d : ℕ} (w z : ℝ) :
    EuclideanSpace ℝ (Fin (d + d)) →L[ℝ] EuclideanSpace ℝ (Fin (d + d)) :=
  (phasePack d).toContinuousLinearMap.comp
    ((w • (phaseFst d).toContinuousLinearMap + (phaseSnd d).toContinuousLinearMap).prod
      (z • (phaseFst d).toContinuousLinearMap + (phaseSnd d).toContinuousLinearMap))

theorem coordTransform_apply {d : ℕ} (w z : ℝ) (q : EuclideanSpace ℝ (Fin (d + d))) :
    coordTransform w z q =
      phasePack d (w • phaseFst d q + phaseSnd d q, z • phaseFst d q + phaseSnd d q) := by
  rw [coordTransform]
  rfl

@[simp]
theorem coordTransform_phasePack {d : ℕ} (w z : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    coordTransform w z (phasePack d (x, v)) = phasePack d (w • x + v, z • x + v) := by
  simp [coordTransform_apply]

theorem coordTransform_phasePack_sub_eq {d : ℕ} (w z : ℝ)
    (X V Y U : EuclideanSpace ℝ (Fin d)) :
    coordTransform w z (phasePack d (X - Y, V - U)) =
      phasePack d (coordW w X V Y U, coordZ z X V Y U) := by
  rw [coordTransform_phasePack, coordW_eq, coordZ_eq]

theorem toEuclideanLin_coordMatrix {d : ℕ} (w z : ℝ) (q : EuclideanSpace ℝ (Fin (d + d))) :
    Matrix.toEuclideanLin (coordMatrix d w z) q = coordTransform w z q := by
  ext k
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  dsimp only [Matrix.mulVec, dotProduct]
  rw [coordMatrix_def, coordTransform_apply]
  have hsum : ∀ g : Fin (d + d) → ℝ, (∑ j : Fin (d + d), g j) =
      (∑ j : Fin d, g (Fin.castAdd d j)) + ∑ j : Fin d, g (Fin.natAdd d j) := fun g ↦
    Fin.sum_univ_add g
  rcases h : finSumFinEquiv.symm k with a | b
  · have hk : k = Fin.castAdd d a := by
      simpa [finSumFinEquiv_apply_left] using congrArg finSumFinEquiv h
    rw [hk, hsum, phasePack_apply_castAdd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      phaseFst_apply, phaseSnd_apply]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have s1 : ∑ j : Fin d, (w * if a = j then (1 : ℝ) else 0) * q (Fin.castAdd d j) =
        w * q (Fin.castAdd d a) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hja; simp [hja.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have s2 : ∑ j : Fin d, (if a = j then (1 : ℝ) else 0) * q (Fin.natAdd d j) =
        q (Fin.natAdd d a) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hja; simp [hja.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hna : Fin.natAdd d a = a.addNat d := Fin.ext (Nat.add_comm _ _)
    rw [s1, s2, hna]
  · have hk : k = Fin.natAdd d b := by
      simpa [finSumFinEquiv_apply_right] using congrArg finSumFinEquiv h
    rw [hk, hsum, phasePack_apply_natAdd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      phaseFst_apply, phaseSnd_apply]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have s1 : ∑ j : Fin d, (z * if b = j then (1 : ℝ) else 0) * q (Fin.castAdd d j) =
        z * q (Fin.castAdd d b) := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [hjb.symm]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have s2 : ∑ j : Fin d, (if b = j then (1 : ℝ) else 0) * q (Fin.natAdd d j) =
        q (Fin.natAdd d b) := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [hjb.symm]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have hnb : Fin.natAdd d b = b.addNat d := Fin.ext (Nat.add_comm _ _)
    rw [s1, s2, hnb]

/-- Largest singular value `σ_max` of `coordMatrix d w z` (for `d ≥ 1`). -/
def coordSigmaMax (w z : ℝ) : ℝ :=
  Real.sqrt
    (((w ^ 2 + z ^ 2 + 2) + Real.sqrt ((w ^ 2 + z ^ 2 - 2) ^ 2 + 4 * (w + z) ^ 2)) / 2)

/-- Smallest singular value `σ_min` of `coordMatrix d w z` (for `d ≥ 1`). -/
def coordSigmaMin (w z : ℝ) : ℝ :=
  Real.sqrt
    (((w ^ 2 + z ^ 2 + 2) - Real.sqrt ((w ^ 2 + z ^ 2 - 2) ^ 2 + 4 * (w + z) ^ 2)) / 2)

/-- Spectral condition number `κ = σ_max / σ_min` of `coordMatrix d w z`. -/
def coordCondNum (w z : ℝ) : ℝ :=
  coordSigmaMax w z / coordSigmaMin w z

theorem coordSigmaMax_def (w z : ℝ) :
    coordSigmaMax w z = Real.sqrt
      (((w ^ 2 + z ^ 2 + 2) + Real.sqrt ((w ^ 2 + z ^ 2 - 2) ^ 2 + 4 * (w + z) ^ 2)) / 2) := by
  rw [coordSigmaMax]

theorem coordSigmaMin_def (w z : ℝ) :
    coordSigmaMin w z = Real.sqrt
      (((w ^ 2 + z ^ 2 + 2) - Real.sqrt ((w ^ 2 + z ^ 2 - 2) ^ 2 + 4 * (w + z) ^ 2)) / 2) := by
  rw [coordSigmaMin]

theorem coordCondNum_def (w z : ℝ) :
    coordCondNum w z = coordSigmaMax w z / coordSigmaMin w z := by
  rw [coordCondNum]

theorem coordSigmaMax_nonneg (w z : ℝ) : 0 ≤ coordSigmaMax w z := by
  rw [coordSigmaMax_def]; exact Real.sqrt_nonneg _

theorem coordSigmaMin_nonneg (w z : ℝ) : 0 ≤ coordSigmaMin w z := by
  rw [coordSigmaMin_def]; exact Real.sqrt_nonneg _

theorem coordSigmaMax_pos (w z : ℝ) : 0 < coordSigmaMax w z := by
  rw [coordSigmaMax_def, Real.sqrt_pos]
  have h1 : 0 ≤ Real.sqrt ((w ^ 2 + z ^ 2 - 2) ^ 2 + 4 * (w + z) ^ 2) := Real.sqrt_nonneg _
  have h2 : 0 ≤ w ^ 2 + z ^ 2 := by positivity
  linarith

theorem coordSigmaMin_pos {w z : ℝ} (hwz : w ≠ z) : 0 < coordSigmaMin w z := by
  rw [coordSigmaMin_def, Real.sqrt_pos]
  have hD : 0 < (w - z) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hwz)
  have hΔ : (w ^ 2 + z ^ 2 - 2) ^ 2 + 4 * (w + z) ^ 2 < (w ^ 2 + z ^ 2 + 2) ^ 2 := by
    have hid : (w ^ 2 + z ^ 2 + 2) ^ 2 - ((w ^ 2 + z ^ 2 - 2) ^ 2 + 4 * (w + z) ^ 2) =
        4 * (w - z) ^ 2 := by ring
    linarith
  have hrt : Real.sqrt ((w ^ 2 + z ^ 2 - 2) ^ 2 + 4 * (w + z) ^ 2) < w ^ 2 + z ^ 2 + 2 :=
    (Real.sqrt_lt' (by positivity)).mpr hΔ
  linarith

theorem coordSigmaMin_le_coordSigmaMax (w z : ℝ) : coordSigmaMin w z ≤ coordSigmaMax w z := by
  rw [coordSigmaMin_def, coordSigmaMax_def]
  exact Real.sqrt_le_sqrt
    (by linarith [Real.sqrt_nonneg ((w ^ 2 + z ^ 2 - 2) ^ 2 + 4 * (w + z) ^ 2)])

theorem one_le_coordCondNum {w z : ℝ} (hwz : w ≠ z) : 1 ≤ coordCondNum w z := by
  rw [coordCondNum_def, one_le_div (coordSigmaMin_pos hwz)]
  exact coordSigmaMin_le_coordSigmaMax w z

theorem coordCondNum_pos {w z : ℝ} (hwz : w ≠ z) : 0 < coordCondNum w z :=
  lt_of_lt_of_le one_pos (one_le_coordCondNum hwz)

theorem norm_coordTransform_bounds {d : ℕ} (w z : ℝ) (q : EuclideanSpace ℝ (Fin (d + d))) :
    coordSigmaMin w z * ‖q‖ ≤ ‖coordTransform w z q‖ ∧
      ‖coordTransform w z q‖ ≤ coordSigmaMax w z * ‖q‖ := by
  set T := w ^ 2 + z ^ 2 + 2
  set Δ := (w ^ 2 + z ^ 2 - 2) ^ 2 + 4 * (w + z) ^ 2
  set μ₂ := (T + Real.sqrt Δ) / 2
  set μ₁ := (T - Real.sqrt Δ) / 2
  have hΔ_nn : 0 ≤ Δ := by positivity
  have hT_nn : 0 ≤ T := by positivity
  have hΔ_sq : Δ ≤ T ^ 2 := by
    have hid : T ^ 2 - Δ = 4 * (w - z) ^ 2 := by dsimp only [T, Δ]; ring
    nlinarith [sq_nonneg (w - z)]
  have hrt_le_T : Real.sqrt Δ ≤ T := (Real.sqrt_le_iff).mpr ⟨hT_nn, hΔ_sq⟩
  have hμ₁_nn : 0 ≤ μ₁ := by dsimp only [μ₁]; linarith
  have hμ₂_nn : 0 ≤ μ₂ := by dsimp only [μ₂]; linarith [Real.sqrt_nonneg Δ]
  have hdiff_abs : |w ^ 2 + z ^ 2 - 2| ≤ Real.sqrt Δ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have ha2 : 0 ≤ μ₂ - (w ^ 2 + z ^ 2) := by
    have := (abs_le.mp hdiff_abs).2; dsimp only [μ₂, T]; linarith
  have hb2 : 0 ≤ μ₂ - 2 := by
    have := (abs_le.mp hdiff_abs).1; dsimp only [μ₂, T]; linarith
  have ha1 : 0 ≤ (w ^ 2 + z ^ 2) - μ₁ := by
    have := (abs_le.mp hdiff_abs).1; dsimp only [μ₁, T]; linarith
  have hb1 : 0 ≤ 2 - μ₁ := by
    have := (abs_le.mp hdiff_abs).2; dsimp only [μ₁, T]; linarith
  have hrt_sq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_nn
  have hid1 : T ^ 2 - Δ = 4 * (w - z) ^ 2 := by dsimp only [T, Δ]; ring
  have hid2 : (w - z) ^ 2 + 4 * w * z = (w + z) ^ 2 := by ring
  have hp2 : (μ₂ - (w ^ 2 + z ^ 2)) * (μ₂ - 2) = (w + z) ^ 2 := by
    dsimp only [μ₂]; nlinarith [hrt_sq, hid1, hid2]
  have hp1 : ((w ^ 2 + z ^ 2) - μ₁) * (2 - μ₁) = (w + z) ^ 2 := by
    dsimp only [μ₁]; nlinarith [hrt_sq, hid1, hid2]
  set x := phaseFst d q
  set v := phaseSnd d q
  have hq_sq : ‖q‖ ^ 2 = ‖x‖ ^ 2 + ‖v‖ ^ 2 := (norm_phaseFst_sq_add_norm_phaseSnd_sq q).symm
  have hAq_sq : ‖coordTransform w z q‖ ^ 2 =
      (w ^ 2 + z ^ 2) * ‖x‖ ^ 2 + 2 * (w + z) * ⟪x, v⟫ + 2 * ‖v‖ ^ 2 := by
    rw [coordTransform_apply, norm_phasePack_sq]
    have h1 : ‖w • x + v‖ ^ 2 = w ^ 2 * ‖x‖ ^ 2 + 2 * w * ⟪x, v⟫ + ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v x]
      ring
    have h2 : ‖z • x + v‖ ^ 2 = z ^ 2 * ‖x‖ ^ 2 + 2 * z * ⟪x, v⟫ + ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v x]
      ring
    rw [h1, h2]; ring
  have hcs : |⟪x, v⟫| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
  have h2_bd : 2 * |w + z| * (‖x‖ * ‖v‖) ≤
      (μ₂ - (w ^ 2 + z ^ 2)) * ‖x‖ ^ 2 + (μ₂ - 2) * ‖v‖ ^ 2 := by
    have hs : 0 ≤ (Real.sqrt (μ₂ - (w ^ 2 + z ^ 2)) * ‖x‖ - Real.sqrt (μ₂ - 2) * ‖v‖) ^ 2 :=
      sq_nonneg _
    have hm : Real.sqrt (μ₂ - (w ^ 2 + z ^ 2)) * Real.sqrt (μ₂ - 2) = |w + z| := by
      rw [← Real.sqrt_mul ha2, hp2, Real.sqrt_sq_eq_abs]
    have hs' :
        (Real.sqrt (μ₂ - (w ^ 2 + z ^ 2)) * ‖x‖ - Real.sqrt (μ₂ - 2) * ‖v‖) ^ 2 =
        (μ₂ - (w ^ 2 + z ^ 2)) * ‖x‖ ^ 2 + (μ₂ - 2) * ‖v‖ ^ 2 -
          2 * |w + z| * (‖x‖ * ‖v‖) := by
      calc _ = Real.sqrt (μ₂ - (w ^ 2 + z ^ 2)) ^ 2 * ‖x‖ ^ 2 +
            Real.sqrt (μ₂ - 2) ^ 2 * ‖v‖ ^ 2 -
            2 * (Real.sqrt (μ₂ - (w ^ 2 + z ^ 2)) * Real.sqrt (μ₂ - 2)) * (‖x‖ * ‖v‖) := by ring
        _ = _ := by rw [Real.sq_sqrt ha2, Real.sq_sqrt hb2, hm]
    linarith
  have h1_bd : 2 * |w + z| * (‖x‖ * ‖v‖) ≤
      ((w ^ 2 + z ^ 2) - μ₁) * ‖x‖ ^ 2 + (2 - μ₁) * ‖v‖ ^ 2 := by
    have hs : 0 ≤ (Real.sqrt ((w ^ 2 + z ^ 2) - μ₁) * ‖x‖ - Real.sqrt (2 - μ₁) * ‖v‖) ^ 2 :=
      sq_nonneg _
    have hm : Real.sqrt ((w ^ 2 + z ^ 2) - μ₁) * Real.sqrt (2 - μ₁) = |w + z| := by
      rw [← Real.sqrt_mul ha1, hp1, Real.sqrt_sq_eq_abs]
    have hs' :
        (Real.sqrt ((w ^ 2 + z ^ 2) - μ₁) * ‖x‖ - Real.sqrt (2 - μ₁) * ‖v‖) ^ 2 =
        ((w ^ 2 + z ^ 2) - μ₁) * ‖x‖ ^ 2 + (2 - μ₁) * ‖v‖ ^ 2 -
          2 * |w + z| * (‖x‖ * ‖v‖) := by
      calc _ = Real.sqrt ((w ^ 2 + z ^ 2) - μ₁) ^ 2 * ‖x‖ ^ 2 +
            Real.sqrt (2 - μ₁) ^ 2 * ‖v‖ ^ 2 -
            2 * (Real.sqrt ((w ^ 2 + z ^ 2) - μ₁) * Real.sqrt (2 - μ₁)) * (‖x‖ * ‖v‖) := by ring
        _ = _ := by rw [Real.sq_sqrt ha1, Real.sq_sqrt hb1, hm]
    linarith
  have hinner_abs : |(w + z) * ⟪x, v⟫| ≤ |w + z| * (‖x‖ * ‖v‖) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
  have hlow_sq : coordSigmaMin w z ^ 2 * ‖q‖ ^ 2 ≤ ‖coordTransform w z q‖ ^ 2 := by
    rw [coordSigmaMin_def, Real.sq_sqrt hμ₁_nn, hq_sq, hAq_sq]
    linarith [(neg_le_abs ((w + z) * ⟪x, v⟫)).trans hinner_abs]
  have hupp_sq : ‖coordTransform w z q‖ ^ 2 ≤ coordSigmaMax w z ^ 2 * ‖q‖ ^ 2 := by
    rw [coordSigmaMax_def, Real.sq_sqrt hμ₂_nn, hq_sq, hAq_sq]
    linarith [(le_abs_self ((w + z) * ⟪x, v⟫)).trans hinner_abs]
  refine ⟨?_, ?_⟩
  · exact (sq_le_sq₀ (mul_nonneg (coordSigmaMin_nonneg w z) (norm_nonneg _))
      (norm_nonneg _)).mp (by rw [mul_pow]; exact hlow_sq)
  · exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (coordSigmaMax_nonneg w z) (norm_nonneg _))).mp (by rw [mul_pow]; exact hupp_sq)

theorem lpNorm_coordTransform_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (w z : ℝ) {F : Ω → EuclideanSpace ℝ (Fin (d + d))} (hF : MemLp F 2 P) :
    MemLp (fun ω ↦ coordTransform w z (F ω)) 2 P ∧
      coordSigmaMin w z * lpNorm F 2 P ≤ lpNorm (fun ω ↦ coordTransform w z (F ω)) 2 P ∧
      lpNorm (fun ω ↦ coordTransform w z (F ω)) 2 P ≤ coordSigmaMax w z * lpNorm F 2 P := by
  have hm : AEStronglyMeasurable (fun ω ↦ coordTransform w z (F ω)) P :=
    (coordTransform w z).continuous.comp_aestronglyMeasurable hF.aestronglyMeasurable
  have hmem : MemLp (fun ω ↦ coordTransform w z (F ω)) 2 P :=
    (hF.norm.const_mul (coordSigmaMax w z)).mono' hm (.of_forall fun ω ↦ by
      simpa using (norm_coordTransform_bounds w z (F ω)).2)
  have hconst_lp : ∀ c : ℝ, 0 ≤ c →
      lpNorm (fun ω ↦ c * ‖F ω‖) 2 P = c * lpNorm F 2 P := fun c hc ↦ by
    have heq := eLpNorm_const_smul c (fun ω ↦ ‖F ω‖) 2 P
    change eLpNorm (fun ω ↦ c * ‖F ω‖) 2 P = ‖c‖ₑ * eLpNorm (fun ω ↦ ‖F ω‖) 2 P at heq
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc] at heq
    rw [lpNorm, heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ← lpNorm,
      lpNorm_norm hF.aestronglyMeasurable]
  refine ⟨hmem, ?_, ?_⟩
  · have h1 := lpNorm_mono_real (f := fun ω ↦ coordSigmaMin w z * ‖F ω‖) hmem.norm fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (coordSigmaMin_nonneg w z) (norm_nonneg _))]
      exact (norm_coordTransform_bounds w z (F ω)).1
    rw [lpNorm_norm hm] at h1
    exact (hconst_lp _ (coordSigmaMin_nonneg w z)).symm.trans_le h1
  · have h1 := lpNorm_mono_real (hF.norm.const_mul (coordSigmaMax w z)) fun ω ↦ by
      simpa using (norm_coordTransform_bounds w z (F ω)).2
    exact h1.trans_eq (hconst_lp _ (coordSigmaMax_nonneg w z))

end CoordinateTransform

/-! ### Phase-Space `L_2` Helpers, Measurability, and Conditional Inner Product -/

section Helpers

theorem lpNorm_phasePack_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 P) (hV : MemLp V 2 P) :
    lpNorm (fun ω ↦ phasePack d (X ω, V ω)) 2 P ^ 2 =
      lpNorm X 2 P ^ 2 + lpNorm V 2 P ^ 2 := by
  have hp := (lpNorm_phasePack_le hX hV).1
  rw [lpNorm_two_sq_eq_integral hp.aestronglyMeasurable,
    lpNorm_two_sq_eq_integral hX.aestronglyMeasurable,
    lpNorm_two_sq_eq_integral hV.aestronglyMeasurable]
  simp_rw [norm_phasePack_sq]
  exact integral_add (hX.integrable_norm_pow (by norm_num))
    (hV.integrable_norm_pow (by norm_num))

theorem lpNorm_phaseFst_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 P) (hV : MemLp V 2 P) :
    lpNorm X 2 P ≤ lpNorm (fun ω ↦ phasePack d (X ω, V ω)) 2 P := by
  rw [← sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg, lpNorm_phasePack_sq hX hV]
  linarith [sq_nonneg (lpNorm V 2 P)]

theorem lpNorm_phasePack_zero_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 P) :
    lpNorm (fun ω ↦ phasePack d (X ω, 0)) 2 P = lpNorm X 2 P := by
  have hZ : MemLp (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin d))) 2 P := MemLp.zero
  have h0 : lpNorm (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin d))) 2 P = 0 := by simp [lpNorm]
  have hsq : lpNorm (fun ω ↦ phasePack d (X ω, 0)) 2 P ^ 2 = lpNorm X 2 P ^ 2 := by
    rw [lpNorm_phasePack_sq hX hZ, h0]
    simp
  exact (sq_eq_sq₀ lpNorm_nonneg lpNorm_nonneg).mp hsq

theorem continuous_quicsortNext {d : ℕ} {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha2 : HasPotentialA2 M₁ f) (γ u h : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      quicsortNext f γ u h p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have hgrad : Continuous (gradient f) :=
    (LipschitzWith.of_dist_le_mul fun a b ↦ by
      simp_rw [dist_eq_norm]
      rw [Real.coe_toNNReal M₁ ha2.nonneg]
      exact ha2.lipschitz a b).continuous
  let cX : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.1
  let cV : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.2.1
  let cW : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.2.2.1
  let cH : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.2.2.2.1
  let cK : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.2.2.2.2
  have hcX : Continuous cX := continuous_fst
  have hcV : Continuous cV := continuous_fst.comp continuous_snd
  have hcW : Continuous cW := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hcH : Continuous cH :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hcK : Continuous cK :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have cV1 : Continuous (fun p ↦ quicsortV1 γ u (cV p) (cH p) (cK p)) := by
    simp_rw [quicsortV1_def]
    exact hcV.add ((hcH.add (hcK.const_smul (6 : ℝ))).const_smul (uldSigma γ u))
  have cC : Continuous (fun p ↦ quicsortC γ u (cW p) (cK p)) := by
    simp_rw [quicsortC_def]
    exact (hcW.sub (hcK.const_smul (12 : ℝ))).const_smul (uldSigma γ u)
  have cX1 : Continuous (fun p ↦ quicsortX1 γ u h (cX p) (cV p) (cW p) (cH p) (cK p)) := by
    simp_rw [quicsortX1_def]
    exact (hcX.add (cV1.const_smul (phiFn γ h 1 lambdaMinus))).add
      (cC.const_smul (phiFn γ h 2 lambdaMinus / h))
  have cG1 := hgrad.comp cX1
  have cX2 : Continuous (fun p ↦ quicsortX2 f γ u h (cX p) (cV p) (cW p) (cH p) (cK p)) := by
    simp_rw [quicsortX2_def]
    exact ((hcX.add (cV1.const_smul (phiFn γ h 1 lambdaPlus))).sub
      (cG1.const_smul (phiFn γ h 1 (1 / 3 : ℝ) * u * h))).add
      (cC.const_smul (phiFn γ h 2 lambdaPlus / h))
  have cG2 := hgrad.comp cX2
  have cXnext : Continuous
      (fun p ↦ quicsortXNext f γ u h (cX p) (cV p) (cW p) (cH p) (cK p)) := by
    simp_rw [quicsortXNext_def]
    exact (((hcX.sub (cG1.const_smul ((1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h))).sub
      (cG2.const_smul ((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h))).add
      (cV1.const_smul (phiFn γ h 1 1))).add (cC.const_smul (phiFn γ h 2 1 / h))
  have cVnext : Continuous
      (fun p ↦ quicsortVNext f γ u h (cX p) (cV p) (cW p) (cH p) (cK p)) := by
    simp_rw [quicsortVNext_def, quicsortV2_def]
    exact ((((cV1.const_smul (phiFn γ h 0 1)).sub
      (cG1.const_smul ((1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h))).sub
      (cG2.const_smul ((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h))).add
      (cC.const_smul (phiFn γ h 1 1 / h))).sub
      ((hcH.sub (hcK.const_smul (6 : ℝ))).const_smul (uldSigma γ u))
  simp_rw [quicsortNext_def]
  exact cXnext.prodMk cVnext

theorem measurable_quicsortProcess_filtration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} {ℱ : Filtration ℝ≥0 mΩ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f)
    {γ u h : ℝ} (hh0 : 0 < h) {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsFilteredStandardBrownianVec ℱ W P)
    {X₀ V₀ : Ω → EuclideanSpace ℝ (Fin d)} (hX₀ : Measurable[ℱ 0] X₀) (hV₀ : Measurable[ℱ 0] V₀)
    (n : ℕ) :
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * h
    let tₙ : ℕ → ℝ≥0 := fun k ↦ ⟨(k : ℝ) * h, mul_nonneg (Nat.cast_nonneg k) hh0.le⟩
    Measurable[ℱ (tₙ n)] (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, V₀ ω)) n) := by
  intro t tₙ
  induction n with
  | zero =>
      have h0 : quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, V₀ ω)) 0 =
          fun ω ↦ (X₀ ω, V₀ ω) := funext fun ω ↦ quicsortProcess_zero f γ u t W _ ω
      have ht0 : tₙ 0 = 0 := Subtype.ext (by dsimp only [tₙ]; simp)
      rw [h0, ht0]
      exact hX₀.prodMk hV₀
  | succ n ih =>
      have hsub_t : t (n + 1) - t n = h := by dsimp only [t]; push_cast; ring
      have hle : tₙ n ≤ tₙ (n + 1) := by
        rw [← NNReal.coe_le_coe]
        change (n : ℝ) * h ≤ ((n + 1 : ℕ) : ℝ) * h
        push_cast; linarith
      have hlt : (tₙ n : ℝ) < t (n + 1) := by
        change (n : ℝ) * h < ((n + 1 : ℕ) : ℝ) * h
        push_cast; linarith
      have ht1_nn : (t (n + 1)).toNNReal = tₙ (n + 1) := by
        ext
        rw [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hh0.le)]
        rfl
      have hQn : Measurable[ℱ (tₙ (n + 1))]
          (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, V₀ ω)) n) := ih.mono (ℱ.mono hle) le_rfl
      have hbm0 : bmW W (t n) (t (n + 1)) = bmVec 0 W (t n) (t (n + 1)) :=
        funext fun ω ↦ (bmVec_zero W _ _ ω).symm
      have hbm1 : bmH W (t n) (t (n + 1)) = bmVec 1 W (t n) (t (n + 1)) :=
        funext fun ω ↦ (bmVec_one W _ _ ω).symm
      have hbm2 : bmK W (t n) (t (n + 1)) = bmVec 2 W (t n) (t (n + 1)) :=
        funext fun ω ↦ (bmVec_two W _ _ ω).symm
      have hW_m : Measurable[ℱ (tₙ (n + 1))] (bmW W (t n) (t (n + 1))) := by
        rw [hbm0, ← ht1_nn]; exact measurable_bmVec_filtration hW (tₙ n) hlt 0
      have hH_m : Measurable[ℱ (tₙ (n + 1))] (bmH W (t n) (t (n + 1))) := by
        rw [hbm1, ← ht1_nn]; exact measurable_bmVec_filtration hW (tₙ n) hlt 1
      have hK_m : Measurable[ℱ (tₙ (n + 1))] (bmK W (t n) (t (n + 1))) := by
        rw [hbm2, ← ht1_nn]; exact measurable_bmVec_filtration hW (tₙ n) hlt 2
      have h_eq : quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, V₀ ω)) (n + 1) =
          fun ω ↦ quicsortNext f γ u h
            (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, V₀ ω)) n ω).1
            (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, V₀ ω)) n ω).2
            (bmW W (t n) (t (n + 1)) ω) (bmH W (t n) (t (n + 1)) ω)
            (bmK W (t n) (t (n + 1)) ω) := by
        funext ω; rw [quicsortProcess_succ, hsub_t]
      rw [h_eq]
      exact (continuous_quicsortNext ha2 γ u h).measurable.comp
        ((measurable_fst.comp hQn).prodMk ((measurable_snd.comp hQn).prodMk
          (hW_m.prodMk (hH_m.prodMk hK_m))))

/-- `L_2` conditional-expectation inner product bound: if `y` is `m`-measurable and `y, z ∈ L_2`,
then `∫ ⟪y, z⟫ ∂P ≤ lpNorm y 2 P * lpNorm P[z | m] 2 P`. -/
theorem integral_inner_le_lpNorm_condExp {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {N : ℕ}
    {y z : Ω → EuclideanSpace ℝ (Fin N)}
    (hy_m : Measurable[m] y) (hy_lp : MemLp y 2 P) (hz_lp : MemLp z 2 P) :
    ∫ ω, ⟪y ω, z ω⟫ ∂P ≤ lpNorm y 2 P * lpNorm P[z | m] 2 P := by
  have hz_ce_lp : MemLp P[z | m] 2 P := hz_lp.condExp one_le_two
  have hy_i : ∀ i : Fin N, MemLp (fun ω ↦ y ω i) 2 P := fun i ↦
    hy_lp.norm.mono' ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).measurable.comp
      (hy_m.mono hm le_rfl)).aestronglyMeasurable
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y ω) i)
  have hz_i : ∀ i : Fin N, MemLp (fun ω ↦ z ω i) 2 P := fun i ↦
    hz_lp.norm.mono'
      ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).measurable.comp_aemeasurable
        hz_lp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z ω) i)
  have hce_i : ∀ i : Fin N, MemLp (fun ω ↦ P[z | m] ω i) 2 P := fun i ↦
    hz_ce_lp.norm.mono'
      ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).measurable.comp_aemeasurable
        hz_ce_lp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (P[z | m] ω) i)
  have hid_i : ∀ i : Fin N,
      ∫ ω, y ω i * z ω i ∂P = ∫ ω, y ω i * P[z | m] ω i ∂P := fun i ↦ by
    let yi : Ω → ℝ := fun ω ↦ y ω i
    let zi : Ω → ℝ := fun ω ↦ z ω i
    have hyi_m : Measurable[m] yi :=
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).measurable.comp hy_m
    have hyi_sm : @StronglyMeasurable Ω ℝ _ m yi := Measurable.stronglyMeasurable (mα := m) hyi_m
    have hprod_int : Integrable (yi * zi) P := (hy_i i).integrable_mul (hz_i i)
    have hpull : P[yi * zi | m] =ᵐ[P] yi * P[zi | m] :=
      condExp_mul_of_stronglyMeasurable_left hyi_sm hprod_int ((hz_i i).integrable one_le_two)
    have hproj : P[zi | m] =ᵐ[P] fun ω ↦ P[z | m] ω i :=
      condExp_comp_clm m hm (EuclideanSpace.proj i) (hz_lp.integrable one_le_two)
    have hce_int : ∫ ω, P[yi * zi | m] ω ∂P = ∫ ω, yi ω * zi ω ∂P := integral_condExp hm
    rw [← hce_int]
    refine integral_congr_ae ?_
    filter_upwards [hpull, hproj] with ω h1 h2
    simp only [Pi.mul_apply] at h1
    rw [h1, h2]
  have hid : ∫ ω, ⟪y ω, z ω⟫ ∂P = ∫ ω, ⟪y ω, P[z | m] ω⟫ ∂P := by
    have hL : (fun ω ↦ ⟪y ω, z ω⟫) = fun ω ↦ ∑ i : Fin N, y ω i * z ω i := by
      ext ω; simp [PiLp.inner_apply, mul_comm]
    have hR : (fun ω ↦ ⟪y ω, P[z | m] ω⟫) = fun ω ↦ ∑ i : Fin N, y ω i * P[z | m] ω i := by
      ext ω; simp [PiLp.inner_apply, mul_comm]
    rw [hL, hR,
      integral_finsetSum _ (fun i _ ↦
        show Integrable (fun ω ↦ y ω i * z ω i) P from (hy_i i).integrable_mul (hz_i i)),
      integral_finsetSum _ (fun i _ ↦
        show Integrable (fun ω ↦ y ω i * P[z | m] ω i) P from (hy_i i).integrable_mul (hce_i i))]
    exact Finset.sum_congr rfl fun i _ ↦ hid_i i
  have hint_prod : Integrable (fun ω ↦ ‖y ω‖ * ‖P[z | m] ω‖) P :=
    hy_lp.norm.integrable_mul hz_ce_lp.norm
  have hint_inn : Integrable (fun ω ↦ ⟪y ω, P[z | m] ω⟫) P := by
    have hL : (fun ω ↦ ⟪y ω, P[z | m] ω⟫) = fun ω ↦ ∑ i : Fin N, y ω i * P[z | m] ω i := by
      ext ω; simp [PiLp.inner_apply, mul_comm]
    rw [hL]
    exact integrable_finsetSum _ fun i _ ↦
      show Integrable (fun ω ↦ y ω i * P[z | m] ω i) P from (hy_i i).integrable_mul (hce_i i)
  rw [hid]
  refine (integral_mono hint_inn hint_prod fun ω ↦ real_inner_le_norm _ _).trans ?_
  have hy2 : MemLp (fun ω ↦ ‖y ω‖) (2 * (1 : ℝ≥0∞)) P := by simpa using hy_lp.norm
  have hz2 : MemLp (fun ω ↦ ‖P[z | m] ω‖) (2 * (1 : ℝ≥0∞)) P := by simpa using hz_ce_lp.norm
  have hmul := lpNorm_le_mul_lpNorm_two_mul (p := 1) (C := 1) zero_le_one
    (hy_lp.norm.aestronglyMeasurable.mul hz_ce_lp.norm.aestronglyMeasurable) hy2 hz2
    (fun ω ↦ by
      change ‖‖y ω‖ * ‖P[z | m] ω‖‖ ≤ 1 * ‖‖y ω‖‖ * ‖‖P[z | m] ω‖‖
      rw [norm_norm, norm_norm, one_mul,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))])
  have hmul2 :
      lpNorm (fun ω ↦ ‖y ω‖ * ‖P[z | m] ω‖) 1 P ≤ lpNorm y 2 P * lpNorm P[z | m] 2 P := by
    have h2 := hmul.2
    simp only [one_mul, mul_one] at h2
    change lpNorm (fun ω ↦ ‖y ω‖ * ‖P[z | m] ω‖) 1 P ≤
        lpNorm (fun ω ↦ ‖y ω‖) 2 P * lpNorm (fun ω ↦ ‖P[z | m] ω‖) 2 P at h2
    rwa [lpNorm_norm hy_lp.aestronglyMeasurable, lpNorm_norm hz_ce_lp.aestronglyMeasurable] at h2
  have h1 : lpNorm (fun ω ↦ ‖y ω‖ * ‖P[z | m] ω‖) 1 P =
      ∫ ω, ‖y ω‖ * ‖P[z | m] ω‖ ∂P := by
    rw [lpNorm_one_eq_integral_norm hint_prod.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact h1.symm.trans_le hmul2

end Helpers

end Papers.arxiv_2508_16485

end
