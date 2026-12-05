module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Mestre, Adrian Agustin,
   "Beamfocusing Capabilities of a Uniform Linear Array in the Holographic Regime",
   arXiv:2502.07318 (v1), https://arxiv.org/abs/2502.07318. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2502_07318.FiniteQuadric
public import Papers.arxiv_2502_07318.HolographicMoments

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Beamfocusing Ellipsoid Geometry, Symmetry, Schur Complement, and Volume

This module formalizes the geometric characterization and Lebesgue volume of the second-order
SNR beamfocusing sublevel sets in both the finite-$M$ ULA regime and the continuous-aperture
holographic regime under standard Lean axioms.

For a target receiver located in the $yz$-plane ($x_0 = 0$, $z_0 \neq 0$), the block-diagonal
quadric curvature matrices $\mathcal{M}_M = \mathrm{diag}(\gamma_M^{(1)}, \mathcal{M}_M^{(2)})$
and $\mathcal{M} = \mathrm{diag}(\gamma_1, \mathcal{M}_2)$ have strictly positive transverse
curvatures ($\gamma_M^{(1)} > 0$ and $\gamma_1 > 0$), so positive definiteness of the full
$3 \times 3$ quadric matrix is equivalent to positive definiteness of the $2 \times 2$ in-plane
block. When positive definite and $\kappa < 1$, the sublevel set achieving at least
$\kappa \mathsf{SNR}(\mathbf{r}_0)$ under the second-order approximation is a non-degenerate
ellipsoid symmetric about the $yz$-plane, centered in the $yz$-plane at
$\mathbf{r}_0 - \mathcal{M}^{-1} \mathfrak{m}$, with level parameter $\mu > 0$ given by a
$4 \times 4$ Schur complement determinant ratio and enclosed Lebesgue volume
$\frac{4\pi}{3} l_1 l_2 l_3 = \frac{4\pi}{3} \sqrt{\mu^3 / (\gamma_1 \det \mathcal{M}_2)}$.

## Main declarations

* Finite-$M$ ellipsoid parameters and geometry: `finiteEllipsoidMu`, `finiteEllipsoidSemiAxis`,
  `finiteEllipsoidVolume`, `finiteEllipsoidVolume_eq_prod_semiAxes`, `finiteEllipsoidCenter`,
  `quadricSublevelSet`, `finiteQuadricMatrix_posDef_iff`, `finiteEllipsoidMu_pos`,
  `finiteEllipsoidMu_eq_schur`, `finiteEllipsoidCenter_apply_zero`,
  `finiteEllipsoidCenter_apply_succ`, `quadricSublevelSet_symm_x`, `volume_quadricSublevelSet`.
* Holographic ellipsoid parameters and geometry: `holoEllipsoidCenter`, `holoQuadricSublevelSet`,
  `holoEllipsoidMu_pos`, `holoEllipsoidMu_eq_schur`, `holoEllipsoidCenter_apply_zero`,
  `holoEllipsoidCenter_apply_succ`, `holoQuadricSublevelSet_symm_x`,
  `holoEllipsoidVolume_eq_prod_semiAxes`, `volume_holoQuadricSublevelSet`.

## Source correspondence

Formalizes Section II (Eqs. (18)–(19) and subsequent finite-$M$ ellipsoid volume and center
displays) and Section III (continuous-aperture holographic ellipsoid semi-axes, center, and
volume displays) of `main.tex` (`arXiv:2502.07318v1`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2502_07318

open Matrix
open scoped Matrix RealInnerProductSpace

/-! ### Generic Block-Diagonal Ellipsoid Geometry Helpers -/

private lemma blockDiag3_posDef_iff {γ₁ : ℝ} (hγ : 0 < γ₁) {M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hM₂_herm : M₂.IsHermitian) :
    (Matrix.of (Fin.cases (Fin.cases γ₁ (fun _ ↦ 0))
      (fun i ↦ Fin.cases 0 (fun j ↦ M₂ i j)))).PosDef ↔ M₂.PosDef := by
  set M₃ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of (Fin.cases (Fin.cases γ₁ (fun _ ↦ 0)) (fun i ↦ Fin.cases 0 (fun j ↦ M₂ i j)))
  have hM₃_herm : M₃.IsHermitian := by
    ext i j; induction i using Fin.cases <;> induction j using Fin.cases
    · simp [M₃]
    · simp [M₃]
    · simp [M₃]
    · simpa [M₃] using hM₂_herm.apply _ _
  have hdot : ∀ x : Fin 3 → ℝ,
      dotProduct (star x) (M₃ *ᵥ x) =
      γ₁ * x 0 ^ 2 + dotProduct (star (fun j : Fin 2 ↦ x j.succ))
        (M₂ *ᵥ (fun j : Fin 2 ↦ x j.succ)) := fun x ↦ by
    rw [dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      show (1 : Fin 3) = Fin.succ 0 from rfl, show (2 : Fin 3) = Fin.succ 1 from rfl,
      M₃, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, star_trivial]
    ring
  constructor
  · intro hP
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hM₂_herm fun x hx ↦ ?_
    have hx3 : (Fin.cases 0 x : Fin 3 → ℝ) ≠ 0 :=
      fun h0 ↦ hx (funext fun j ↦ congrFun h0 j.succ)
    have hpos := hP.dotProduct_mulVec_pos hx3
    rw [hdot (Fin.cases 0 x)] at hpos; simpa using hpos
  · intro hP
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hM₃_herm fun x hx ↦ ?_
    rw [hdot x]
    let x2 : Fin 2 → ℝ := fun j ↦ x j.succ
    by_cases hx2 : x2 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ Fin.cases h0 (congrFun hx2) i)
      have hpos1 : 0 < γ₁ * x 0 ^ 2 := mul_pos hγ (sq_pos_of_ne_zero hx0)
      have hzero2 : dotProduct (star x2) (M₂ *ᵥ x2) = 0 := by simp [x2, hx2]
      linarith
    · have hpos2 := hP.dotProduct_mulVec_pos hx2
      have hnonneg1 : 0 ≤ γ₁ * x 0 ^ 2 := mul_nonneg hγ.le (sq_nonneg _)
      linarith

private lemma posDef_ellipsoidMu_pos {M₂ : Matrix (Fin 2) (Fin 2) ℝ} (hM₂ : M₂.PosDef)
    (m₂ : Fin 2 → ℝ) {kappa : ℝ} (hkappa : kappa < 1) :
    0 < 1 - kappa + dotProduct m₂ (M₂⁻¹ *ᵥ m₂) := by
  set y : Fin 2 → ℝ := M₂⁻¹ *ᵥ m₂
  have hmul : M₂ *ᵥ y = m₂ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M₂ (isUnit_iff_ne_zero.mpr hM₂.det_pos.ne'),
      Matrix.one_mulVec]
  have hquad_nonneg : 0 ≤ dotProduct m₂ y := by
    have hsymm : m₂ ⬝ᵥ y = star y ⬝ᵥ (M₂ *ᵥ y) := by
      rw [← hmul, dotProduct_comm _ y, star_trivial]
    rw [hsymm]; exact hM₂.posSemidef.dotProduct_mulVec_nonneg y
  linarith

private lemma blockDiag3_inv_mulVec_zero_drift {γ₁ : ℝ} {M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    {M₃ : Matrix (Fin 3) (Fin 3) ℝ} {m₂ : Fin 2 → ℝ} {m₃ : Fin 3 → ℝ}
    (hγ : γ₁ ≠ 0) (hdet : M₂.det ≠ 0)
    (hM₃_det : M₃.det = γ₁ * M₂.det)
    (h00 : M₃ 0 0 = γ₁) (h0s : ∀ j : Fin 2, M₃ 0 j.succ = 0)
    (hs0 : ∀ i : Fin 2, M₃ i.succ 0 = 0) (hss : ∀ i j : Fin 2, M₃ i.succ j.succ = M₂ i j)
    (hm0 : m₃ 0 = 0) (hms : ∀ j : Fin 2, m₃ j.succ = m₂ j) :
    M₃⁻¹ *ᵥ m₃ = Fin.cases 0 (M₂⁻¹ *ᵥ m₂) := by
  set c₂ : Fin 2 → ℝ := M₂⁻¹ *ᵥ m₂
  set c₃ : Fin 3 → ℝ := Fin.cases 0 c₂
  have hdet3 : M₃.det ≠ 0 := by rw [hM₃_det]; exact mul_ne_zero hγ hdet
  have hmul2 : M₂ *ᵥ c₂ = m₂ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M₂ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hmul3 : M₃ *ᵥ c₃ = m₃ := by
    ext i; induction i using Fin.cases with
    | zero =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, c₃, hm0,
        show (1 : Fin 3) = Fin.succ 0 from rfl, show (2 : Fin 3) = Fin.succ 1 from rfl,
        Fin.cases_zero, Fin.cases_succ, h00, h0s]
      ring
    | succ j =>
      have hj := congrFun hmul2 j
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two] at hj ⊢
      have hM3z : M₃ j.succ 0 = 0 := hs0 j
      have hM30 : M₃ j.succ 1 = M₂ j 0 := hss j 0
      have hM31 : M₃ j.succ 2 = M₂ j 1 := hss j 1
      have hc1 : c₃ 1 = c₂ 0 := rfl; have hc2 : c₃ 2 = c₂ 1 := rfl
      rw [hM3z, hM30, hM31, hc1, hc2, hms j, ← hj]; ring
  rw [← hmul3, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul M₃ (isUnit_iff_ne_zero.mpr hdet3), Matrix.one_mulVec]

private lemma blockDiag3_mu_eq_schur {γ₁ : ℝ} {M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    {M₃ : Matrix (Fin 3) (Fin 3) ℝ} {m₂ : Fin 2 → ℝ} {m₃ : Fin 3 → ℝ} (kappa : ℝ)
    (hγ : γ₁ ≠ 0) (hdet : M₂.det ≠ 0)
    (hM₃_det : M₃.det = γ₁ * M₂.det)
    (h00 : M₃ 0 0 = γ₁) (h0s : ∀ j : Fin 2, M₃ 0 j.succ = 0)
    (hs0 : ∀ i : Fin 2, M₃ i.succ 0 = 0) (hss : ∀ i j : Fin 2, M₃ i.succ j.succ = M₂ i j)
    (hm0 : m₃ 0 = 0) (hms : ∀ j : Fin 2, m₃ j.succ = m₂ j) :
    1 - kappa + dotProduct m₂ (M₂⁻¹ *ᵥ m₂) =
      -(Matrix.fromBlocks M₃ (Matrix.replicateCol (Fin 1) m₃)
        (Matrix.replicateRow (Fin 1) m₃)
        (Matrix.of fun _ _ : Fin 1 ↦ kappa - 1)).det / M₃.det := by
  set B : Matrix (Fin 3) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) m₃
  set C : Matrix (Fin 1) (Fin 3) ℝ := Matrix.replicateRow (Fin 1) m₃
  set D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ : Fin 1 ↦ kappa - 1
  have hdet3 : M₃.det ≠ 0 := by rw [hM₃_det]; exact mul_ne_zero hγ hdet
  let : Invertible M₃ := Matrix.invertibleOfIsUnitDet M₃ (isUnit_iff_ne_zero.mpr hdet3)
  rw [Matrix.det_fromBlocks₁₁ M₃ B C D, Matrix.det_fin_one, invOf_eq_nonsing_inv]
  have hschur0 : (D - C * M₃⁻¹ * B) 0 0 = (kappa - 1) - dotProduct m₃ (M₃⁻¹ *ᵥ m₃) := by
    simp only [D, B, C, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
      Matrix.replicateRow_apply, Matrix.replicateCol_apply, dotProduct, Matrix.mulVec,
      Fin.sum_univ_three]; ring
  have hinv := blockDiag3_inv_mulVec_zero_drift hγ hdet hM₃_det h00 h0s hs0 hss hm0 hms
  have hdot_eq : dotProduct m₃ (M₃⁻¹ *ᵥ m₃) = dotProduct m₂ (M₂⁻¹ *ᵥ m₂) := by
    rw [hinv, dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      show (1 : Fin 3) = Fin.succ 0 from rfl, show (2 : Fin 3) = Fin.succ 1 from rfl]
    simp only [Fin.cases_zero, Fin.cases_succ, hm0, hms, zero_mul, zero_add]
  rw [hschur0, hdot_eq]; field_simp [hdet3]; ring

private lemma posDef_three_sq_factor (M₃ : Matrix (Fin 3) (Fin 3) ℝ) (hM₃ : M₃.PosDef) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ * A = M₃ ∧ |A.det| = Real.sqrt M₃.det := by
  have hMsymm : M₃.IsHermitian := hM₃.isHermitian
  let U : Matrix (Fin 3) (Fin 3) ℝ := hMsymm.eigenvectorUnitary
  let ev : Fin 3 → ℝ := hMsymm.eigenvalues; let d : Fin 3 → ℝ := fun i ↦ Real.sqrt (ev i)
  refine ⟨Matrix.diagonal d * star U, ?_, ?_⟩
  · have hUstar : star U = Uᵀ := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hAT : (Matrix.diagonal d * star U)ᵀ = U * Matrix.diagonal d := by
      rw [Matrix.transpose_mul, hUstar, Matrix.transpose_transpose, Matrix.diagonal_transpose]
    have hd_sq : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal ev := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
      exact Real.mul_self_sqrt (hM₃.eigenvalues_pos i).le
    rw [hAT, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal d), hd_sq, ← Matrix.mul_assoc]
    have hspec := hMsymm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec; dsimp [U, ev]
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hspec.symm
  · rw [Matrix.det_mul, Matrix.det_diagonal, abs_mul]
    have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hMsymm.eigenvectorUnitary
    have hU_det : U.det * (star U).det = 1 := by
      simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hU_mul
    have hU_star_det : (star U).det = U.det := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.det_transpose]
    have hU_abs : |(star U).det| = 1 := by
      have hsq : (star U).det ^ 2 = 1 := by rw [sq]; nth_rw 1 [hU_star_det]; exact hU_det
      rcases sq_eq_one_iff.mp hsq with h1 | h1 <;> simp [h1]
    rw [hU_abs, mul_one, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ Real.sqrt_nonneg _),
      hMsymm.det_eq_prod_eigenvalues, Fin.prod_univ_three, Fin.prod_univ_three]; dsimp [d, ev]
    rw [← Real.sqrt_mul (hM₃.eigenvalues_pos 0).le,
      ← Real.sqrt_mul (mul_nonneg (hM₃.eigenvalues_pos 0).le (hM₃.eigenvalues_pos 1).le)]

private lemma volume_blockDiag3_sublevel {γ₁ : ℝ} {M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    {M₃ : Matrix (Fin 3) (Fin 3) ℝ} {m₂ : EuclideanSpace ℝ (Fin 2)}
    {m₃ : EuclideanSpace ℝ (Fin 3)} {kappa : ℝ}
    (hγ : 0 < γ₁) (hM₂ : M₂.PosDef) (hM₃ : M₃.PosDef) (hM₃_symm : M₃.IsSymm)
    (hM₃_det : M₃.det = γ₁ * M₂.det)
    (h00 : M₃ 0 0 = γ₁) (h0s : ∀ j : Fin 2, M₃ 0 j.succ = 0)
    (hs0 : ∀ i : Fin 2, M₃ i.succ 0 = 0) (hss : ∀ i j : Fin 2, M₃ i.succ j.succ = M₂ i j)
    (hm0 : m₃ 0 = 0) (hms : ∀ j : Fin 2, m₃ j.succ = m₂ j) (hkappa : kappa < 1) :
    let μ : ℝ := 1 - kappa + dotProduct (WithLp.ofLp m₂) (M₂⁻¹ *ᵥ WithLp.ofLp m₂)
    MeasureTheory.volume {Δr : EuclideanSpace ℝ (Fin 3) |
        2 * inner ℝ Δr m₃ + inner ℝ Δr (M₃.toEuclideanLin Δr) ≤ 1 - kappa} =
      ENNReal.ofReal ((4 * Real.pi / 3) * Real.sqrt (μ ^ 3 / (γ₁ * M₂.det))) := by
  intro μ
  have hμ : 0 < μ := posDef_ellipsoidMu_pos hM₂ (WithLp.ofLp m₂) hkappa
  have hM₃_det_pos : 0 < M₃.det := hM₃.det_pos
  set c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (M₃⁻¹ *ᵥ WithLp.ofLp m₃)
  have hMc : M₃.toEuclideanLin c = m₃ := by
    ext i
    exact congrFun (by rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M₃ (isUnit_iff_ne_zero.mpr hM₃_det_pos.ne'), Matrix.one_mulVec] :
        M₃ *ᵥ (M₃⁻¹ *ᵥ WithLp.ofLp m₃) = WithLp.ofLp m₃) i
  have hc_quad : inner ℝ c (M₃.toEuclideanLin c) = μ - (1 - kappa) := by
    rw [hMc, PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]
    have hinv := blockDiag3_inv_mulVec_zero_drift hγ.ne' hM₂.det_pos.ne' hM₃_det
      h00 h0s hs0 hss hm0 hms
    have hdot : dotProduct (WithLp.ofLp c) (WithLp.ofLp m₃) =
        dotProduct (WithLp.ofLp m₂) (M₂⁻¹ *ᵥ WithLp.ofLp m₂) := by
      change dotProduct (M₃⁻¹ *ᵥ WithLp.ofLp m₃) (WithLp.ofLp m₃) = _
      rw [hinv, dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
        show (1 : Fin 3) = Fin.succ 0 from rfl, show (2 : Fin 3) = Fin.succ 1 from rfl]
      simp only [Fin.cases_zero, Fin.cases_succ, hm0, hms, zero_mul, zero_add]; ring
    have hsum_dot : m₃.ofLp 0 * c.ofLp 0 + m₃.ofLp 1 * c.ofLp 1 + m₃.ofLp 2 * c.ofLp 2 =
        dotProduct (WithLp.ofLp c) (WithLp.ofLp m₃) := by
      simp [dotProduct, Fin.sum_univ_three, mul_comm]
    rw [hsum_dot, hdot]; dsimp [μ]; ring
  set E₀ : Set (EuclideanSpace ℝ (Fin 3)) := {x | inner ℝ x (M₃.toEuclideanLin x) ≤ μ}
  have hpre_trans : {Δr : EuclideanSpace ℝ (Fin 3) |
        2 * inner ℝ Δr m₃ + inner ℝ Δr (M₃.toEuclideanLin Δr) ≤ 1 - kappa} =
      (fun Δr : EuclideanSpace ℝ (Fin 3) ↦ Δr + c) ⁻¹' E₀ := by
    ext Δr; rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_ofPred_eq]
    have hsymm : inner ℝ c (M₃.toEuclideanLin Δr) = inner ℝ Δr m₃ := by
      rw [← hMc]; simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      rw [hM₃_symm.apply 0 1, hM₃_symm.apply 0 2, hM₃_symm.apply 1 2]; ring
    have hexp : inner ℝ (Δr + c) (M₃.toEuclideanLin (Δr + c)) =
        inner ℝ Δr (M₃.toEuclideanLin Δr) + 2 * inner ℝ Δr m₃ + (μ - (1 - kappa)) := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, hc_quad, hMc, hsymm]; ring
    rw [hexp]; constructor <;> intro h <;> linarith
  obtain ⟨A, hATA, hA_det_abs⟩ := posDef_three_sq_factor M₃ hM₃
  let T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A.toEuclideanLin
  have hT_norm : ∀ x : EuclideanSpace ℝ (Fin 3), ‖T x‖ ^ 2 = inner ℝ x (M₃.toEuclideanLin x) :=
      fun x ↦ by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply]
    simp only [T, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial]
    have hdot : (∑ i : Fin 3, (A *ᵥ WithLp.ofLp x) i * (A *ᵥ WithLp.ofLp x) i) =
        dotProduct (WithLp.ofLp x) ((Aᵀ * A) *ᵥ WithLp.ofLp x) := by
      change dotProduct (A *ᵥ WithLp.ofLp x) (A *ᵥ WithLp.ofLp x) = _
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose A (WithLp.ofLp x),
        Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
    rw [hdot, hATA]; simp [dotProduct, Fin.sum_univ_three, mul_comm]
  have hE₀_pre : E₀ = T ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt μ) := by
    ext x; rw [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      ← hT_norm x]
    exact ⟨fun hx ↦ (Real.sqrt_sq (norm_nonneg (T x))).symm ▸ Real.sqrt_le_sqrt hx,
      fun hx ↦ (pow_le_pow_left₀ (norm_nonneg (T x)) hx 2).trans_eq (Real.sq_sqrt hμ.le)⟩
  have hT_det : LinearMap.det T = A.det := by
    let e : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] (Fin 3 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
    have hconj : Matrix.toLin' A = (e : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (Fin 3 → ℝ)).comp
        (T.comp (e.symm : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) := by ext x; rfl
    rw [← LinearMap.det_toLin' A, hconj, LinearMap.det_conj T e]
  have hT_det_ne : LinearMap.det T ≠ 0 := by
    rw [hT_det, ← abs_ne_zero, hA_det_abs]
    exact (Real.sqrt_pos.mpr hM₃_det_pos).ne'
  rw [hpre_trans, MeasureTheory.measure_preimage_add_right MeasureTheory.volume c E₀, hE₀_pre,
    MeasureTheory.Measure.addHaar_preimage_linearMap MeasureTheory.volume hT_det_ne,
    EuclideanSpace.volume_closedBall_fin_three, hT_det, abs_inv, hA_det_abs,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg μ), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), hM₃_det]
  congr 1; have hγM₂ : 0 < γ₁ * M₂.det := mul_pos hγ hM₂.det_pos
  rw [pow_succ, Real.sq_sqrt hμ.le, Real.sqrt_div (pow_pos hμ 3).le, pow_succ,
    Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]; field_simp [(Real.sqrt_pos.mpr hγM₂).ne']

/-! ### Finite-$M$ Beamfocusing Ellipsoid Parameters and Geometry -/

/-- Finite-$M$ ellipsoid level parameter
$\mu_M = 1 - \kappa + (\mathfrak{m}_M^{(2)})^T (\mathcal{M}_M^{(2)})^{-1}
\mathfrak{m}_M^{(2)}$. -/
def finiteEllipsoidMu (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) (kappa : ℝ) : ℝ :=
  1 - kappa + dotProduct (WithLp.ofLp (finiteQuadricDrift2 M Δ_T r₀))
    ((finiteQuadricPlaneMatrix M Δ_T lam r₀)⁻¹ *ᵥ WithLp.ofLp (finiteQuadricDrift2 M Δ_T r₀))

theorem finiteEllipsoidMu_def (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) (kappa : ℝ) :
    finiteEllipsoidMu M Δ_T lam r₀ kappa = 1 - kappa +
      dotProduct (WithLp.ofLp (finiteQuadricDrift2 M Δ_T r₀))
        ((finiteQuadricPlaneMatrix M Δ_T lam r₀)⁻¹ *ᵥ
          WithLp.ofLp (finiteQuadricDrift2 M Δ_T r₀)) := rfl

@[simp] theorem finiteEllipsoidMu_one (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    finiteEllipsoidMu M Δ_T lam r₀ 1 = dotProduct (WithLp.ofLp (finiteQuadricDrift2 M Δ_T r₀))
      ((finiteQuadricPlaneMatrix M Δ_T lam r₀)⁻¹ *ᵥ
        WithLp.ofLp (finiteQuadricDrift2 M Δ_T r₀)) := by simp [finiteEllipsoidMu_def]

/-- Finite-$M$ ellipsoid semi-axis lengths
$l_M^{(k)}(\mathbf{r}_0) = \sqrt{\mu_M / \gamma_M^{(k)}}$ for $k \in \mathrm{Fin}\,3$, using
$\gamma_M^{(1)}$ for $k = 0$ and the eigenvalues of $\mathcal{M}_M^{(2)}$ for $k = 1, 2$. -/
def finiteEllipsoidSemiAxis (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3))
    (kappa : ℝ) (k : Fin 3) : ℝ :=
  let μ := finiteEllipsoidMu M Δ_T lam r₀ kappa
  Fin.cases (Real.sqrt (μ / finiteTransverseCurvature M Δ_T r₀))
    (fun j ↦ Real.sqrt (μ / (finiteQuadricPlaneMatrix_isHermitian M Δ_T lam r₀).eigenvalues j)) k

theorem finiteEllipsoidSemiAxis_def (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3))
    (kappa : ℝ) (k : Fin 3) : finiteEllipsoidSemiAxis M Δ_T lam r₀ kappa k =
      let μ := finiteEllipsoidMu M Δ_T lam r₀ kappa
      Fin.cases (Real.sqrt (μ / finiteTransverseCurvature M Δ_T r₀)) (fun j ↦ Real.sqrt
        (μ / (finiteQuadricPlaneMatrix_isHermitian M Δ_T lam r₀).eigenvalues j)) k := rfl

@[simp] theorem finiteEllipsoidSemiAxis_zero (M : ℕ) (Δ_T lam : ℝ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) (kappa : ℝ) : finiteEllipsoidSemiAxis M Δ_T lam r₀ kappa 0 =
      Real.sqrt (finiteEllipsoidMu M Δ_T lam r₀ kappa / finiteTransverseCurvature M Δ_T r₀) := rfl

@[simp] theorem finiteEllipsoidSemiAxis_succ (M : ℕ) (Δ_T lam : ℝ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) (kappa : ℝ) (j : Fin 2) :
    finiteEllipsoidSemiAxis M Δ_T lam r₀ kappa j.succ =
      Real.sqrt (finiteEllipsoidMu M Δ_T lam r₀ kappa /
        (finiteQuadricPlaneMatrix_isHermitian M Δ_T lam r₀).eigenvalues j) := rfl

/-- Finite-$M$ beamfocusing ellipsoid volume
$\mathcal{V}_M(\mathbf{r}_0) = \frac{4\pi}{3}
\sqrt{\mu_M^3 / (\gamma_M^{(1)} \det \mathcal{M}_M^{(2)})}$. -/
def finiteEllipsoidVolume (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3))
    (kappa : ℝ) : ℝ :=
  (4 * Real.pi / 3) * Real.sqrt (finiteEllipsoidMu M Δ_T lam r₀ kappa ^ 3 /
    (finiteTransverseCurvature M Δ_T r₀ * (finiteQuadricPlaneMatrix M Δ_T lam r₀).det))

theorem finiteEllipsoidVolume_def (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3))
    (kappa : ℝ) : finiteEllipsoidVolume M Δ_T lam r₀ kappa =
      (4 * Real.pi / 3) * Real.sqrt (finiteEllipsoidMu M Δ_T lam r₀ kappa ^ 3 /
        (finiteTransverseCurvature M Δ_T r₀ * (finiteQuadricPlaneMatrix M Δ_T lam r₀).det)) := rfl

/-- Product-of-semi-axes identity for the finite-$M$ beamfocusing ellipsoid volume:
$\mathcal{V}_M(\mathbf{r}_0) = \frac{4\pi}{3} l_M^{(1)} l_M^{(2)} l_M^{(3)}$. -/
theorem finiteEllipsoidVolume_eq_prod_semiAxes (M : ℕ) (Δ_T lam : ℝ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) (kappa : ℝ) (hμ : 0 ≤ finiteEllipsoidMu M Δ_T lam r₀ kappa)
    (hγ : 0 ≤ finiteTransverseCurvature M Δ_T r₀)
    (hM₂ : (finiteQuadricPlaneMatrix M Δ_T lam r₀).PosDef) :
    finiteEllipsoidVolume M Δ_T lam r₀ kappa =
      (4 * Real.pi / 3) * ∏ k : Fin 3, finiteEllipsoidSemiAxis M Δ_T lam r₀ kappa k := by
  set μ := finiteEllipsoidMu M Δ_T lam r₀ kappa; set γ₁ := finiteTransverseCurvature M Δ_T r₀
  set hH := finiteQuadricPlaneMatrix_isHermitian M Δ_T lam r₀
  have hdet : (finiteQuadricPlaneMatrix M Δ_T lam r₀).det =
      hH.eigenvalues 0 * hH.eigenvalues 1 := by
    rw [hH.det_eq_prod_eigenvalues, Fin.prod_univ_two]; rfl
  rw [finiteEllipsoidVolume_def, Fin.prod_univ_three, show (1 : Fin 3) = Fin.succ 0 from rfl,
    show (2 : Fin 3) = Fin.succ 1 from rfl, finiteEllipsoidSemiAxis_zero,
    finiteEllipsoidSemiAxis_succ, finiteEllipsoidSemiAxis_succ, hdet]; congr 1
  rw [← Real.sqrt_mul (div_nonneg hμ hγ),
    ← Real.sqrt_mul (mul_nonneg (div_nonneg hμ hγ) (div_nonneg hμ (hM₂.eigenvalues_pos 0).le))]
  congr 1; ring

/-- Center $\mathbf{r}_0 - \mathcal{M}_M^{-1} \mathfrak{m}_M$ of the finite-$M$ beamfocusing
ellipsoid. -/
def finiteEllipsoidCenter (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := r₀ - WithLp.toLp 2
    ((finiteQuadricMatrix M Δ_T lam r₀)⁻¹ *ᵥ WithLp.ofLp (finiteQuadricDrift M Δ_T r₀))

theorem finiteEllipsoidCenter_def (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    finiteEllipsoidCenter M Δ_T lam r₀ = r₀ - WithLp.toLp 2
      ((finiteQuadricMatrix M Δ_T lam r₀)⁻¹ *ᵥ WithLp.ofLp (finiteQuadricDrift M Δ_T r₀)) := rfl

/-- Second-order finite-$M$ SNR sublevel set
$\{\mathbf{\Delta}_r \in \mathbb{R}^3 \mid 2 \mathbf{\Delta}_r^T \mathfrak{m}_M +
\mathbf{\Delta}_r^T \mathcal{M}_M \mathbf{\Delta}_r \le 1 - \kappa\}$. -/
def quadricSublevelSet (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) (kappa : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) := {Δr | 2 * inner ℝ Δr (finiteQuadricDrift M Δ_T r₀) +
    inner ℝ Δr ((finiteQuadricMatrix M Δ_T lam r₀).toEuclideanLin Δr) ≤ 1 - kappa}

theorem quadricSublevelSet_def (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) (kappa : ℝ) :
    quadricSublevelSet M Δ_T lam r₀ kappa = {Δr | 2 * inner ℝ Δr (finiteQuadricDrift M Δ_T r₀) +
        inner ℝ Δr ((finiteQuadricMatrix M Δ_T lam r₀).toEuclideanLin Δr) ≤ 1 - kappa} := rfl

@[simp] theorem mem_quadricSublevelSet_iff (M : ℕ) (Δ_T lam : ℝ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) (kappa : ℝ) (Δr : EuclideanSpace ℝ (Fin 3)) :
    Δr ∈ quadricSublevelSet M Δ_T lam r₀ kappa ↔ 2 * inner ℝ Δr (finiteQuadricDrift M Δ_T r₀) +
        inner ℝ Δr ((finiteQuadricMatrix M Δ_T lam r₀).toEuclideanLin Δr) ≤ 1 - kappa := Iff.rfl

/-- Equivalence of positive definiteness between the $3 \times 3$ finite-$M$ quadric matrix
$\mathcal{M}_M$ and the $2 \times 2$ plane matrix $\mathcal{M}_M^{(2)}$ on the $yz$-plane. -/
theorem finiteQuadricMatrix_posDef_iff (M : ℕ) (Δ_T lam : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0) :
    (finiteQuadricMatrix M Δ_T lam r₀).PosDef ↔ (finiteQuadricPlaneMatrix M Δ_T lam r₀).PosDef :=
  blockDiag3_posDef_iff (finiteTransverseCurvature_pos M Δ_T hr0 hr2)
    (finiteQuadricPlaneMatrix_isHermitian M Δ_T lam r₀)

/-- Strict positivity of $\mu_M$ whenever $\mathcal{M}_M^{(2)}$ is positive definite and
$\kappa < 1$. -/
theorem finiteEllipsoidMu_pos (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3))
    (kappa : ℝ) (hM₂ : (finiteQuadricPlaneMatrix M Δ_T lam r₀).PosDef)
    (hkappa : kappa < 1) : 0 < finiteEllipsoidMu M Δ_T lam r₀ kappa :=
  posDef_ellipsoidMu_pos hM₂ (WithLp.ofLp (finiteQuadricDrift2 M Δ_T r₀)) hkappa

/-- Schur complement determinant formula for $\mu_M$:
$$\mu_M = \frac{-1}{\det \mathcal{M}_M} \det \begin{bmatrix} \mathcal{M}_M & \mathfrak{m}_M \\
\mathfrak{m}_M^T & \kappa - 1 \end{bmatrix}.$$ -/
theorem finiteEllipsoidMu_eq_schur (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3))
    (kappa : ℝ) (hγ : finiteTransverseCurvature M Δ_T r₀ ≠ 0)
    (hdet : (finiteQuadricPlaneMatrix M Δ_T lam r₀).det ≠ 0) :
    finiteEllipsoidMu M Δ_T lam r₀ kappa = -(Matrix.fromBlocks (finiteQuadricMatrix M Δ_T lam r₀)
        (Matrix.replicateCol (Fin 1) (WithLp.ofLp (finiteQuadricDrift M Δ_T r₀)))
        (Matrix.replicateRow (Fin 1) (WithLp.ofLp (finiteQuadricDrift M Δ_T r₀)))
        (Matrix.of fun _ _ : Fin 1 ↦ kappa - 1)).det / (finiteQuadricMatrix M Δ_T lam r₀).det :=
  blockDiag3_mu_eq_schur kappa hγ hdet (finiteQuadricMatrix_det M Δ_T lam r₀)
    rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl (finiteQuadricDrift_apply_succ M Δ_T r₀)

/-- First coordinate of `finiteEllipsoidCenter` equals $x_0$. -/
@[simp] theorem finiteEllipsoidCenter_apply_zero (M : ℕ) (Δ_T lam : ℝ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) (hγ : finiteTransverseCurvature M Δ_T r₀ ≠ 0)
    (hdet : (finiteQuadricPlaneMatrix M Δ_T lam r₀).det ≠ 0) :
    finiteEllipsoidCenter M Δ_T lam r₀ 0 = r₀ 0 := by
  rw [finiteEllipsoidCenter_def, PiLp.sub_apply,
    blockDiag3_inv_mulVec_zero_drift hγ hdet (finiteQuadricMatrix_det M Δ_T lam r₀)
      rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
      (finiteQuadricDrift_apply_succ M Δ_T r₀)]
  simp

/-- In-plane coordinates of `finiteEllipsoidCenter` equal
$[y_0, z_0]^T - (\mathcal{M}_M^{(2)})^{-1} \mathfrak{m}_M^{(2)}$. -/
theorem finiteEllipsoidCenter_apply_succ (M : ℕ) (Δ_T lam : ℝ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) (j : Fin 2) (hγ : finiteTransverseCurvature M Δ_T r₀ ≠ 0)
    (hdet : (finiteQuadricPlaneMatrix M Δ_T lam r₀).det ≠ 0) :
    finiteEllipsoidCenter M Δ_T lam r₀ j.succ =
      r₀ j.succ - ((finiteQuadricPlaneMatrix M Δ_T lam r₀)⁻¹ *ᵥ
        WithLp.ofLp (finiteQuadricDrift2 M Δ_T r₀)) j := by
  rw [finiteEllipsoidCenter_def, PiLp.sub_apply,
    blockDiag3_inv_mulVec_zero_drift hγ hdet (finiteQuadricMatrix_det M Δ_T lam r₀)
      rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
      (finiteQuadricDrift_apply_succ M Δ_T r₀)]
  rfl

/-- Symmetry of the finite-$M$ second-order SNR sublevel set with respect to reflection across
the $yz$-plane ($\Delta_x \mapsto -\Delta_x$). -/
theorem quadricSublevelSet_symm_x (M : ℕ) (Δ_T lam : ℝ) (r₀ : EuclideanSpace ℝ (Fin 3))
    (kappa : ℝ) (Δr : EuclideanSpace ℝ (Fin 3)) : Δr ∈ quadricSublevelSet M Δ_T lam r₀ kappa ↔
      (!₂[-(Δr 0), Δr 1, Δr 2] : EuclideanSpace ℝ (Fin 3)) ∈
        quadricSublevelSet M Δ_T lam r₀ kappa := by
  rw [mem_quadricSublevelSet_iff, mem_quadricSublevelSet_iff]
  let M₂ := finiteQuadricPlaneMatrix M Δ_T lam r₀; let γ₁ := finiteTransverseCurvature M Δ_T r₀
  have h1 : inner ℝ (!₂[-(Δr 0), Δr 1, Δr 2] : EuclideanSpace ℝ (Fin 3))
      (finiteQuadricDrift M Δ_T r₀) = inner ℝ Δr (finiteQuadricDrift M Δ_T r₀) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, finiteQuadricDrift_apply_zero, zero_mul]; rfl
  have h2 : inner ℝ (!₂[-(Δr 0), Δr 1, Δr 2] : EuclideanSpace ℝ (Fin 3))
      ((finiteQuadricMatrix M Δ_T lam r₀).toEuclideanLin
        (!₂[-(Δr 0), Δr 1, Δr 2] : EuclideanSpace ℝ (Fin 3))) =
      inner ℝ Δr ((finiteQuadricMatrix M Δ_T lam r₀).toEuclideanLin Δr) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      RCLike.inner_apply, conj_trivial, show (1 : Fin 3) = Fin.succ 0 from rfl,
      show (2 : Fin 3) = Fin.succ 1 from rfl, finiteQuadricMatrix_apply_zero_zero,
      finiteQuadricMatrix_apply_zero_succ, finiteQuadricMatrix_apply_succ_zero,
      finiteQuadricMatrix_apply_succ_succ]
    change (γ₁ * -(Δr 0) + 0 * Δr 1 + 0 * Δr 2) * -(Δr 0) +
        (0 * -(Δr 0) + M₂ 0 0 * Δr 1 + M₂ 0 1 * Δr 2) * Δr 1 +
        (0 * -(Δr 0) + M₂ 1 0 * Δr 1 + M₂ 1 1 * Δr 2) * Δr 2 =
      (γ₁ * Δr 0 + 0 * Δr 1 + 0 * Δr 2) * Δr 0 + (0 * Δr 0 + M₂ 0 0 * Δr 1 + M₂ 0 1 * Δr 2) *
        Δr 1 + (0 * Δr 0 + M₂ 1 0 * Δr 1 + M₂ 1 1 * Δr 2) * Δr 2; ring
  rw [h1, h2]

/-- Volume of the finite-$M$ beamfocusing ellipsoid sublevel set: when $x_0 = 0$, $z_0 \neq 0$,
$\mathcal{M}_M^{(2)} \succ 0$, and $\kappa < 1$,
$$\mathrm{Vol}\!\left(\{\mathbf{\Delta}_r \mid 2\mathbf{\Delta}_r^T \mathfrak{m}_M +
\mathbf{\Delta}_r^T \mathcal{M}_M \mathbf{\Delta}_r \le 1 - \kappa\}\right) =
\frac{4\pi}{3} \sqrt{\frac{\mu_M^3}{\gamma_M^{(1)} \det \mathcal{M}_M^{(2)}}}.$$ -/
theorem volume_quadricSublevelSet (M : ℕ) (Δ_T lam : ℝ)
    {r₀ : EuclideanSpace ℝ (Fin 3)} (hr0 : r₀ 0 = 0) (hr2 : r₀ 2 ≠ 0) (kappa : ℝ)
    (hM₂ : (finiteQuadricPlaneMatrix M Δ_T lam r₀).PosDef) (hkappa : kappa < 1) :
    MeasureTheory.volume (quadricSublevelSet M Δ_T lam r₀ kappa) =
      ENNReal.ofReal (finiteEllipsoidVolume M Δ_T lam r₀ kappa) :=
  volume_blockDiag3_sublevel (finiteTransverseCurvature_pos M Δ_T hr0 hr2) hM₂
    ((finiteQuadricMatrix_posDef_iff M Δ_T lam hr0 hr2).mpr hM₂)
    (finiteQuadricMatrix_isSymm M Δ_T lam r₀) (finiteQuadricMatrix_det M Δ_T lam r₀)
    rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
    (finiteQuadricDrift_apply_succ M Δ_T r₀) hkappa

/-! ### Continuous-Aperture Holographic Beamfocusing Ellipsoid Geometry -/

/-- Center $[0, y_0, z_0]^T - \mathcal{M}^{-1} \mathfrak{m}$ of the continuous-aperture
holographic beamfocusing ellipsoid. -/
def holoEllipsoidCenter (L lam y₀ z₀ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, y₀, z₀] - WithLp.toLp 2
    ((holoQuadricMatrix L lam y₀ z₀)⁻¹ *ᵥ WithLp.ofLp (holoDrift L y₀ z₀))

theorem holoEllipsoidCenter_def (L lam y₀ z₀ : ℝ) :
    holoEllipsoidCenter L lam y₀ z₀ = !₂[0, y₀, z₀] - WithLp.toLp 2
      ((holoQuadricMatrix L lam y₀ z₀)⁻¹ *ᵥ WithLp.ofLp (holoDrift L y₀ z₀)) := rfl

/-- Continuous-aperture holographic second-order SNR sublevel set
$\{\mathbf{\Delta}_r \in \mathbb{R}^3 \mid 2 \mathbf{\Delta}_r^T \mathfrak{m} +
\mathbf{\Delta}_r^T \mathcal{M} \mathbf{\Delta}_r \le 1 - \kappa\}$. -/
def holoQuadricSublevelSet (L lam y₀ z₀ kappa : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {Δr | 2 * inner ℝ Δr (holoDrift L y₀ z₀) +
    inner ℝ Δr ((holoQuadricMatrix L lam y₀ z₀).toEuclideanLin Δr) ≤ 1 - kappa}

theorem holoQuadricSublevelSet_def (L lam y₀ z₀ kappa : ℝ) :
    holoQuadricSublevelSet L lam y₀ z₀ kappa = {Δr | 2 * inner ℝ Δr (holoDrift L y₀ z₀) +
      inner ℝ Δr ((holoQuadricMatrix L lam y₀ z₀).toEuclideanLin Δr) ≤ 1 - kappa} := rfl

@[simp] theorem mem_holoQuadricSublevelSet_iff (L lam y₀ z₀ kappa : ℝ)
    (Δr : EuclideanSpace ℝ (Fin 3)) :
    Δr ∈ holoQuadricSublevelSet L lam y₀ z₀ kappa ↔ 2 * inner ℝ Δr (holoDrift L y₀ z₀) +
      inner ℝ Δr ((holoQuadricMatrix L lam y₀ z₀).toEuclideanLin Δr) ≤ 1 - kappa := Iff.rfl

private lemma holoQuadricMatrix_posDef_plane_iff (L lam y₀ z₀ : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0) :
    (holoQuadricMatrix L lam y₀ z₀).PosDef ↔ (holoPlaneMatrix L lam y₀ z₀).PosDef :=
  blockDiag3_posDef_iff (holoTransverseCurvature_pos L y₀ z₀ hL hz₀)
    (holoPlaneMatrix_isHermitian L lam y₀ z₀)

/-- Strict positivity of the holographic level parameter $\mu$ whenever $\mathcal{M}_2 \succ 0$
and $\kappa < 1$. -/
theorem holoEllipsoidMu_pos (L lam y₀ z₀ kappa : ℝ)
    (hM₂ : (holoPlaneMatrix L lam y₀ z₀).PosDef) (hkappa : kappa < 1) :
    0 < holoEllipsoidMu L lam y₀ z₀ kappa :=
  posDef_ellipsoidMu_pos hM₂ (WithLp.ofLp (holoDrift2 L y₀ z₀)) hkappa

/-- Schur complement determinant formula for the holographic level parameter $\mu$:
$$\mu = \frac{-1}{\det \mathcal{M}} \det \begin{bmatrix} \mathcal{M} & \mathfrak{m} \\
\mathfrak{m}^T & \kappa - 1 \end{bmatrix}.$$ -/
theorem holoEllipsoidMu_eq_schur (L lam y₀ z₀ kappa : ℝ)
    (hγ : holoTransverseCurvature L y₀ z₀ ≠ 0) (hdet : (holoPlaneMatrix L lam y₀ z₀).det ≠ 0) :
    holoEllipsoidMu L lam y₀ z₀ kappa = -(Matrix.fromBlocks (holoQuadricMatrix L lam y₀ z₀)
        (Matrix.replicateCol (Fin 1) (WithLp.ofLp (holoDrift L y₀ z₀)))
        (Matrix.replicateRow (Fin 1) (WithLp.ofLp (holoDrift L y₀ z₀)))
        (Matrix.of fun _ _ : Fin 1 ↦ kappa - 1)).det / (holoQuadricMatrix L lam y₀ z₀).det :=
  blockDiag3_mu_eq_schur kappa hγ hdet (holoQuadricMatrix_det L lam y₀ z₀)
    rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl (holoDrift_apply_succ L y₀ z₀)

/-- The $x$-coordinate of the holographic beamfocusing ellipsoid center is $0$ (the center lies
in the $yz$-plane). -/
@[simp] theorem holoEllipsoidCenter_apply_zero (L lam y₀ z₀ : ℝ)
    (hγ : holoTransverseCurvature L y₀ z₀ ≠ 0) (hdet : (holoPlaneMatrix L lam y₀ z₀).det ≠ 0) :
    holoEllipsoidCenter L lam y₀ z₀ 0 = 0 := by
  rw [holoEllipsoidCenter_def, PiLp.sub_apply,
    blockDiag3_inv_mulVec_zero_drift hγ hdet (holoQuadricMatrix_det L lam y₀ z₀)
      rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl (holoDrift_apply_succ L y₀ z₀)]
  simp

/-- In-plane $yz$-coordinates of the holographic beamfocusing ellipsoid center equal
$[y_0, z_0]^T - \mathcal{M}_2^{-1} \mathfrak{m}_2$. -/
theorem holoEllipsoidCenter_apply_succ (L lam y₀ z₀ : ℝ) (j : Fin 2)
    (hγ : holoTransverseCurvature L y₀ z₀ ≠ 0) (hdet : (holoPlaneMatrix L lam y₀ z₀).det ≠ 0) :
    holoEllipsoidCenter L lam y₀ z₀ j.succ =
      ![y₀, z₀] j - ((holoPlaneMatrix L lam y₀ z₀)⁻¹ *ᵥ WithLp.ofLp (holoDrift2 L y₀ z₀)) j := by
  rw [holoEllipsoidCenter_def, PiLp.sub_apply,
    blockDiag3_inv_mulVec_zero_drift hγ hdet (holoQuadricMatrix_det L lam y₀ z₀)
      rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl (holoDrift_apply_succ L y₀ z₀)]
  fin_cases j <;> rfl

/-- Symmetry of the holographic second-order SNR sublevel set with respect to reflection across
the $yz$-plane ($\Delta_x \mapsto -\Delta_x$). -/
theorem holoQuadricSublevelSet_symm_x (L lam y₀ z₀ kappa : ℝ)
    (Δr : EuclideanSpace ℝ (Fin 3)) : Δr ∈ holoQuadricSublevelSet L lam y₀ z₀ kappa ↔
      (!₂[-(Δr 0), Δr 1, Δr 2] : EuclideanSpace ℝ (Fin 3)) ∈
        holoQuadricSublevelSet L lam y₀ z₀ kappa := by
  rw [mem_holoQuadricSublevelSet_iff, mem_holoQuadricSublevelSet_iff]
  let M₂ := holoPlaneMatrix L lam y₀ z₀; let γ₁ := holoTransverseCurvature L y₀ z₀
  have h1 : inner ℝ (!₂[-(Δr 0), Δr 1, Δr 2] : EuclideanSpace ℝ (Fin 3))
      (holoDrift L y₀ z₀) = inner ℝ Δr (holoDrift L y₀ z₀) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, holoDrift_apply_zero, zero_mul]; rfl
  have h2 : inner ℝ (!₂[-(Δr 0), Δr 1, Δr 2] : EuclideanSpace ℝ (Fin 3))
      ((holoQuadricMatrix L lam y₀ z₀).toEuclideanLin
        (!₂[-(Δr 0), Δr 1, Δr 2] : EuclideanSpace ℝ (Fin 3))) =
      inner ℝ Δr ((holoQuadricMatrix L lam y₀ z₀).toEuclideanLin Δr) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      RCLike.inner_apply, conj_trivial, show (1 : Fin 3) = Fin.succ 0 from rfl,
      show (2 : Fin 3) = Fin.succ 1 from rfl, holoQuadricMatrix_apply_zero_zero,
      holoQuadricMatrix_apply_zero_succ, holoQuadricMatrix_apply_succ_zero,
      holoQuadricMatrix_apply_succ_succ]
    change (γ₁ * -(Δr 0) + 0 * Δr 1 + 0 * Δr 2) * -(Δr 0) +
        (0 * -(Δr 0) + M₂ 0 0 * Δr 1 + M₂ 0 1 * Δr 2) * Δr 1 +
        (0 * -(Δr 0) + M₂ 1 0 * Δr 1 + M₂ 1 1 * Δr 2) * Δr 2 =
      (γ₁ * Δr 0 + 0 * Δr 1 + 0 * Δr 2) * Δr 0 + (0 * Δr 0 + M₂ 0 0 * Δr 1 + M₂ 0 1 * Δr 2) *
        Δr 1 + (0 * Δr 0 + M₂ 1 0 * Δr 1 + M₂ 1 1 * Δr 2) * Δr 2; ring
  rw [h1, h2]

/-- Product-of-semi-axes identity for the holographic beamfocusing ellipsoid volume:
$\mathcal{V} = \frac{4\pi}{3} l_1 l_2 l_3$. -/
theorem holoEllipsoidVolume_eq_prod_semiAxes (L lam y₀ z₀ kappa : ℝ)
    (hμ : 0 ≤ holoEllipsoidMu L lam y₀ z₀ kappa)
    (hγ : 0 ≤ holoTransverseCurvature L y₀ z₀)
    (hM₂ : (holoPlaneMatrix L lam y₀ z₀).PosDef) :
    holoEllipsoidVolume L lam y₀ z₀ kappa =
      (4 * Real.pi / 3) * ∏ k : Fin 3, holoEllipsoidSemiAxis L lam y₀ z₀ kappa k := by
  set μ := holoEllipsoidMu L lam y₀ z₀ kappa; set γ₁ := holoTransverseCurvature L y₀ z₀
  set hH := holoPlaneMatrix_isHermitian L lam y₀ z₀
  have hdet : (holoPlaneMatrix L lam y₀ z₀).det = hH.eigenvalues 0 * hH.eigenvalues 1 := by
    rw [hH.det_eq_prod_eigenvalues, Fin.prod_univ_two]; rfl
  rw [holoEllipsoidVolume_def, Fin.prod_univ_three, show (1 : Fin 3) = Fin.succ 0 from rfl,
    show (2 : Fin 3) = Fin.succ 1 from rfl, holoEllipsoidSemiAxis_zero,
    holoEllipsoidSemiAxis_succ, holoEllipsoidSemiAxis_succ, hdet]; congr 1
  rw [← Real.sqrt_mul (div_nonneg hμ hγ),
    ← Real.sqrt_mul (mul_nonneg (div_nonneg hμ hγ) (div_nonneg hμ (hM₂.eigenvalues_pos 0).le))]
  congr 1; ring

/-- Volume of the continuous-aperture holographic beamfocusing ellipsoid sublevel set: for
$0 < L$, $z_0 \neq 0$, $\mathcal{M}_2 \succ 0$, and $\kappa < 1$,
$$\mathrm{Vol}\!\left(\{\mathbf{\Delta}_r \mid 2\mathbf{\Delta}_r^T \mathfrak{m} +
\mathbf{\Delta}_r^T \mathcal{M} \mathbf{\Delta}_r \le 1 - \kappa\}\right) =
\frac{4\pi}{3} \sqrt{\frac{\mu^3}{\gamma_1 \det \mathcal{M}_2}}.$$ -/
theorem volume_holoQuadricSublevelSet (L lam y₀ z₀ kappa : ℝ) (hL : 0 < L) (hz₀ : z₀ ≠ 0)
    (hM₂ : (holoPlaneMatrix L lam y₀ z₀).PosDef) (hkappa : kappa < 1) :
    MeasureTheory.volume (holoQuadricSublevelSet L lam y₀ z₀ kappa) =
      ENNReal.ofReal (holoEllipsoidVolume L lam y₀ z₀ kappa) :=
  volume_blockDiag3_sublevel (holoTransverseCurvature_pos L y₀ z₀ hL hz₀) hM₂
    ((holoQuadricMatrix_posDef_plane_iff L lam y₀ z₀ hL hz₀).mpr hM₂)
    (holoQuadricMatrix_isHermitian L lam y₀ z₀) (holoQuadricMatrix_det L lam y₀ z₀)
    rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl (holoDrift_apply_succ L y₀ z₀) hkappa

end Papers.arxiv_2502_07318
