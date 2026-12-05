module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Arnold Bruna, "Schur-Convex
   Curvature on Dihedral Exponential Families and the Golden-Ratio Stationary Point",
   arXiv:2510.20845 (v1), https://arxiv.org/abs/2510.20845. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_20845.FoldedMoments
public import Papers.arxiv_2510_20845.VariationalSchur

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Case-2 Refutations and Case-1 Counterexamples for `arXiv:2510.20845v1`

Formalizes all six groups of Case-2 disproofs and Case-1 counterexamples on canonical carriers,
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Convexity & strict convexity (`thm:convexity`, `lem:strict-convexity`, `main.tex:127`)**:
   `counterexample_convexity_with_coupling` and `counterexample_dihedral_collective_mode_nonconvex`.
2. **Golden-ratio stationarity (`thm:lockin`, `main.tex:167–174`)**: `refute_thm_lockin_exp`,
   `refute_thm_lockin_when_Fred_stationary`, and `counterexample_kappaSchur_not_stationary`.
3. **Quadratic folded law (`thm:quadratic`, Eq. (7) `eq:Q-class`, `main.tex:176–183, 433–467`)**:
   `refute_thm_quadratic_dihedral_hessian`, `circulantQuadraticFunctional`,
   `refute_quadratic_law_Q_class`, and `counterexample_quadratic_law_unconstrained`.
4. **Uniqueness (`cor:convex-unique`, `thm:unique`, `main.tex:356–357, 412–419`)**:
   `refute_cor_convex_unique_and_thm_unique` and `counterexample_uniqueness_without_Fred_convexity`.
5. **Stationarity bracket & rational `(A, B)` (`prop:phi-stationary`, Eqs. (11)–(12), Appendix G)**:
   `refute_prop_phi_stationary_unconstrained`, `refute_printed_AB_identity`, and
   `rational_AB_stationarity_forces_B_zero`.
6. **Printed Eq. (17) (`eq:S3-closed`) typo (`main.tex:592, 750`)**:
   `counterexample_printed_foldedSum_three_eq`.
-/

public section

namespace Papers.arxiv_2510_20845

open Matrix
open scoped InnerProductSpace MatrixOrder Real

/-! ### Shared Private Helpers -/

private lemma irrational_sqrt_five : Irrational (Real.sqrt 5) :=
  Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)

private lemma sqrt_five_bounds :
    2236067 / 1000000 < Real.sqrt 5 ∧ Real.sqrt 5 < 2236068 / 1000000 :=
  ⟨by rw [Real.lt_sqrt] <;> norm_num, by rw [Real.sqrt_lt'] <;> norm_num⟩

private lemma toEuclideanLin_one_apply {N : ℕ} [NeZero N] (v : EuclideanSpace ℝ (ZMod N)) :
    Matrix.toEuclideanLin (1 : Matrix (ZMod N) (ZMod N) ℝ) v = v := by
  ext i; simp

private lemma dihedralSchurCurvature_smul_one {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {c : ℝ} (hc : 0 < c) :
    dihedralSchurCurvature N (c • (1 : Matrix (ZMod N) (ZMod N) ℝ)) = c := by
  have hEq : IsDihedralEquivariantMatrix N (c • (1 : Matrix (ZMod N) (ZMod N) ℝ)) :=
    isDihedralEquivariantMatrix_smul c (isDihedralEquivariantMatrix_one N)
  rw [dihedralSchurCurvature_def,
    schurCurvature_eq_trace_bb_of_offDiag_zero _ _
      (dihedralBlockOO_posDef_of_posDef (Matrix.PosDef.one.smul hc))
      (dihedralBlockBO_eq_zero_of_equivariant hEq)]
  have hBB : dihedralBlockBB N (c • (1 : Matrix (ZMod N) (ZMod N) ℝ)) =
      c • (1 : Matrix (Fin (Module.finrank ℝ (bandSubspace N)))
        (Fin (Module.finrank ℝ (bandSubspace N))) ℝ) := by
    ext i j
    simp only [dihedralBlockBB_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, inner_smul_right]
    change c * ⟪stdOrthonormalBasis ℝ (bandSubspace N) i,
        stdOrthonormalBasis ℝ (bandSubspace N) j⟫_ℝ = c * if i = j then 1 else 0
    rw [orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ (bandSubspace N)).orthonormal i j]
  have hpos : 0 < Module.finrank ℝ (bandSubspace N) := finrank_bandSubspace_pos hN
  have hcard : (Fintype.card (Fin (Module.finrank ℝ (bandSubspace N))) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by simpa using hpos.ne')
  rw [hBB, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_div_cancel_right₀ _ hcard]

private lemma dihedralBlockBB_one_ne_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    dihedralBlockBB N (1 : Matrix (ZMod N) (ZMod N) ℝ) ≠ 0 := by
  intro h0
  have hcurv := dihedralSchurCurvature_smul_one hN one_pos
  rw [one_smul, dihedralSchurCurvature_def, schurCurvature_def, schurComplementBlock_def,
    h0, dihedralBlockBO_eq_zero_of_equivariant (isDihedralEquivariantMatrix_one N)] at hcurv
  simp at hcurv

private lemma hasDerivAt_reducedFunctional {N : ℕ} (hN : 1 ≤ N) {mRhoSq : ℝ}
    (hm : mRhoSq ≠ 0) {κ : ℝ → ℝ} {θ κ' : ℝ} (hκ : HasDerivAt κ κ' θ) :
    HasDerivAt (reducedFunctional N mRhoSq κ)
      ((κ' - (8 / mRhoSq) * foldedMoment N 1 (Real.exp θ) *
        deriv (fun t ↦ foldedMoment N 1 (Real.exp t)) θ) / (N : ℝ)) θ := by
  have hd1 := hasDerivAt_foldedMoment_exp hN 1 θ
  have hd1_sq : HasDerivAt (fun t ↦ (foldedMoment N 1 (Real.exp t)) ^ 2)
      (2 * foldedMoment N 1 (Real.exp θ) *
        deriv (fun t ↦ foldedMoment N 1 (Real.exp t)) θ) θ := by
    rw [hd1.deriv]
    convert hd1.mul hd1 using 1
    · ext t; simp [sq]
    · ring
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfn : reducedFunctional N mRhoSq κ =
      fun t ↦ (N : ℝ) - 4 * (foldedMoment N 1 (Real.exp t)) ^ 2 / ((N : ℝ) * mRhoSq) +
        κ t / (N : ℝ) := by
    ext t; simp [reducedFunctional_def]
  rw [hfn]
  convert ((hasDerivAt_const θ (N : ℝ)).sub
    ((hd1_sq.const_mul 4).div_const ((N : ℝ) * mRhoSq))).add
    (hκ.div_const (N : ℝ)) using 1
  field_simp [hN_ne, hm]; ring

private lemma hasDerivAt_quadraticFoldedLaw_twelve_exp (A B : ℝ) :
    HasDerivAt (fun t ↦ quadraticFoldedLaw 12 A B (Real.exp t))
      ((B * threeCycleLambda 12 + (2 * A - 2 * B) * foldedMoment 12 1 goldenLockIn) *
        deriv (fun t ↦ foldedMoment 12 1 (Real.exp t)) thetaStar) thetaStar := by
  have hd1 := hasDerivAt_foldedMoment_exp (by decide : 1 ≤ 12) 1 thetaStar
  have hd2 := hasDerivAt_foldedMoment_exp (by decide : 1 ≤ 12) 2 thetaStar
  have hd1_sq : HasDerivAt (fun t ↦ (foldedMoment 12 1 (Real.exp t)) ^ 2)
      (2 * foldedMoment 12 1 (Real.exp thetaStar) *
        deriv (fun t ↦ foldedMoment 12 1 (Real.exp t)) thetaStar) thetaStar := by
    rw [hd1.deriv]
    convert hd1.mul hd1 using 1
    · ext t; simp [sq]
    · ring
  have hdVar : HasDerivAt (fun t ↦ foldedVariance 12 (Real.exp t))
      (deriv (fun t ↦ foldedMoment 12 2 (Real.exp t)) thetaStar -
        2 * foldedMoment 12 1 (Real.exp thetaStar) *
          deriv (fun t ↦ foldedMoment 12 1 (Real.exp t)) thetaStar) thetaStar := by
    have hfn : (fun t ↦ foldedVariance 12 (Real.exp t)) =
        fun t ↦ foldedMoment 12 2 (Real.exp t) - (foldedMoment 12 1 (Real.exp t)) ^ 2 := by
      ext t; exact foldedVariance_def 12 (Real.exp t)
    rw [hfn, hd2.deriv]
    exact hd2.sub hd1_sq
  have hqfn : (fun t ↦ quadraticFoldedLaw 12 A B (Real.exp t)) =
      fun t ↦ A * (foldedMoment 12 1 (Real.exp t)) ^ 2 + B * foldedVariance 12 (Real.exp t) := by
    ext t; exact quadraticFoldedLaw_def 12 A B (Real.exp t)
  rw [hqfn]
  convert (hd1_sq.const_mul A).add (hdVar.const_mul B) using 1
  rw [three_cycle_proportionality (by decide), exp_thetaStar_eq]; ring

/-! ### Group 1: Non-Convexity of `κ_Schur` Under Coupling (`thm:convexity`,
  `lem:strict-convexity`) -/

/-- Constant PSD term `C_0 = I_2` on `Unit ⊕ Unit`. -/
@[expose]
def couplingCounterexampleC0 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ := 1

/-- Rank-one PSD exponential coefficient `C_1 = [[1, 1], [1, 1]]` on `Unit ⊕ Unit`. -/
@[expose]
def couplingCounterexampleC1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
  Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Closed-form Schur curvature `κ_Schur(θ) = 2 - (1 + e^θ)⁻¹` for
`H(θ) = C_0 + e^θ C_1`. -/
theorem couplingCounterexample_schurCurvature_eq (θ : ℝ) :
    schurCurvature
      (psdExpSum couplingCounterexampleC0 {1} (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₁₁
      (psdExpSum couplingCounterexampleC0 {1} (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₁₂
      (psdExpSum couplingCounterexampleC0 {1} (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₂₁
      (psdExpSum couplingCounterexampleC0 {1} (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₂₂ =
      2 - (1 + Real.exp θ)⁻¹ := by
  have hne : 1 + Real.exp θ ≠ 0 := by linarith [Real.exp_pos θ]
  have hBB : (psdExpSum couplingCounterexampleC0 {1}
      (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₁₁ =
      Matrix.of fun _ _ ↦ 1 + Real.exp θ := by
    ext i j; simp [psdExpSum_def, couplingCounterexampleC0, couplingCounterexampleC1,
      Matrix.toBlocks₁₁]
  have hBO : (psdExpSum couplingCounterexampleC0 {1}
      (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₁₂ =
      Matrix.of fun _ _ ↦ Real.exp θ := by
    ext i j; simp [psdExpSum_def, couplingCounterexampleC0, couplingCounterexampleC1,
      Matrix.toBlocks₁₂]
  have hOB : (psdExpSum couplingCounterexampleC0 {1}
      (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₂₁ =
      Matrix.of fun _ _ ↦ Real.exp θ := by
    ext i j; simp [psdExpSum_def, couplingCounterexampleC0, couplingCounterexampleC1,
      Matrix.toBlocks₂₁]
  have hOO : (psdExpSum couplingCounterexampleC0 {1}
      (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₂₂ =
      Matrix.of fun _ _ ↦ 1 + Real.exp θ := by
    ext i j; simp [psdExpSum_def, couplingCounterexampleC0, couplingCounterexampleC1,
      Matrix.toBlocks₂₂]
  have hOO_inv :
      ((Matrix.of fun (_ _ : Unit) ↦ 1 + Real.exp θ)⁻¹ : Matrix Unit Unit ℝ) =
        Matrix.of fun _ _ ↦ (1 + Real.exp θ)⁻¹ := by
    apply Matrix.inv_eq_right_inv; ext i j; simp [Matrix.mul_apply, mul_inv_cancel₀ hne]
  rw [schurCurvature_def, schurComplementBlock_def, hBB, hBO, hOB, hOO, hOO_inv]
  simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
    Fintype.univ_punit, Finset.sum_singleton, Fintype.card_unique, Nat.cast_one, div_one]
  field_simp [hne]; ring

/-- Scaled constant PSD term `C_0 = diag(1, 1/8)` on `Unit ⊕ Unit`. -/
@[expose]
noncomputable def couplingCounterexampleScaledC0 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl _, Sum.inl _ => 1
    | Sum.inr _, Sum.inr _ => 1 / 8
    | _, _ => 0

/-- Closed-form Schur curvature `κ_Schur(θ) = 9 / 8 - (64 * (1 / 8 + e^θ))⁻¹` for
`H(θ) = couplingCounterexampleScaledC0 + e^θ C_1`. -/
theorem couplingCounterexampleScaled_schurCurvature_eq (θ : ℝ) :
    schurCurvature
      (psdExpSum couplingCounterexampleScaledC0 {1}
        (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₁₁
      (psdExpSum couplingCounterexampleScaledC0 {1}
        (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₁₂
      (psdExpSum couplingCounterexampleScaledC0 {1}
        (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₂₁
      (psdExpSum couplingCounterexampleScaledC0 {1}
        (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₂₂ =
      9 / 8 - (64 * (1 / 8 + Real.exp θ))⁻¹ := by
  have hne : 1 / 8 + Real.exp θ ≠ 0 := by linarith [Real.exp_pos θ]
  have hBB : (psdExpSum couplingCounterexampleScaledC0 {1}
      (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₁₁ =
      Matrix.of fun _ _ ↦ 1 + Real.exp θ := by
    ext i j
    simp [psdExpSum_def, couplingCounterexampleScaledC0, couplingCounterexampleC1,
      Matrix.toBlocks₁₁]
  have hBO : (psdExpSum couplingCounterexampleScaledC0 {1}
      (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₁₂ =
      Matrix.of fun _ _ ↦ Real.exp θ := by
    ext i j
    simp [psdExpSum_def, couplingCounterexampleScaledC0, couplingCounterexampleC1,
      Matrix.toBlocks₁₂]
  have hOB : (psdExpSum couplingCounterexampleScaledC0 {1}
      (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₂₁ =
      Matrix.of fun _ _ ↦ Real.exp θ := by
    ext i j
    simp [psdExpSum_def, couplingCounterexampleScaledC0, couplingCounterexampleC1,
      Matrix.toBlocks₂₁]
  have hOO : (psdExpSum couplingCounterexampleScaledC0 {1}
      (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₂₂ =
      Matrix.of fun _ _ ↦ 1 / 8 + Real.exp θ := by
    ext i j
    simp [psdExpSum_def, couplingCounterexampleScaledC0, couplingCounterexampleC1,
      Matrix.toBlocks₂₂]
  have hOO_inv :
      ((Matrix.of fun (_ _ : Unit) ↦ 1 / 8 + Real.exp θ)⁻¹ : Matrix Unit Unit ℝ) =
        Matrix.of fun _ _ ↦ (1 / 8 + Real.exp θ)⁻¹ := by
    apply Matrix.inv_eq_right_inv; ext i j
    simpa [Matrix.mul_apply] using mul_inv_cancel₀ hne
  rw [schurCurvature_def, schurComplementBlock_def, hBB, hBO, hOB, hOO, hOO_inv]
  simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
    Fintype.univ_punit, Finset.sum_singleton, Fintype.card_unique, Nat.cast_one, div_one]
  field_simp [hne]; ring

/-- **Counterexample to unrestricted Theorem 3.1, Lemma 4.4, and Section 4 infimum proof**:
`C_0 ⪰ 0`, `C_1 ⪰ 0`, `H_{OO}(θ) ≻ 0` for all `θ`, and `(C_1)_{BB} ≠ 0`, yet `κ_Schur` fails
midpoint convexity on `(0, 1)` (i.e. `θ ∈ Set.Iio 0`) and on `ℝ`. -/
theorem counterexample_convexity_with_coupling :
    couplingCounterexampleScaledC0.PosSemidef ∧
    couplingCounterexampleC1.PosSemidef ∧
    (∀ θ : ℝ, ((psdExpSum couplingCounterexampleScaledC0 {1}
      (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₂₂).PosDef) ∧
    couplingCounterexampleC1.toBlocks₁₁ ≠ 0 ∧
    ¬ ConvexOn ℝ (Set.Iio (0 : ℝ)) (fun θ ↦ schurCurvature
      (psdExpSum couplingCounterexampleScaledC0 {1}
        (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₁₁
      (psdExpSum couplingCounterexampleScaledC0 {1}
        (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₁₂
      (psdExpSum couplingCounterexampleScaledC0 {1}
        (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₂₁
      (psdExpSum couplingCounterexampleScaledC0 {1}
        (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₂₂) ∧
    ¬ ConvexOn ℝ Set.univ (fun θ ↦ schurCurvature
      (psdExpSum couplingCounterexampleScaledC0 {1}
        (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₁₁
      (psdExpSum couplingCounterexampleScaledC0 {1}
        (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₁₂
      (psdExpSum couplingCounterexampleScaledC0 {1}
        (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₂₁
      (psdExpSum couplingCounterexampleScaledC0 {1}
        (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₂₂) := by
  have hC0_psd : couplingCounterexampleScaledC0.PosSemidef := by
    have hC0_symm : couplingCounterexampleScaledC0.IsSymm := by
      ext (i | i) (j | j) <;> simp [couplingCounterexampleScaledC0]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr hC0_symm) fun v ↦ ?_
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fintype.univ_punit,
      Finset.sum_singleton, couplingCounterexampleScaledC0, Matrix.of_apply]
    nlinarith [sq_nonneg (v (Sum.inl ())), sq_nonneg (v (Sum.inr ()))]
  have hC1_psd : couplingCounterexampleC1.PosSemidef := by
    have hv : couplingCounterexampleC1 =
        (Matrix.of fun (_ : Unit ⊕ Unit) (_ : Unit) ↦ (1 : ℝ)) *
          (Matrix.of fun (_ : Unit ⊕ Unit) (_ : Unit) ↦ (1 : ℝ))ᴴ := by
      ext i j; simp [couplingCounterexampleC1, Matrix.mul_apply]
    rw [hv]; exact Matrix.posSemidef_self_mul_conjTranspose _
  have hOO_pd : ∀ θ : ℝ, ((psdExpSum couplingCounterexampleScaledC0 {1}
      (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₂₂).PosDef := fun θ ↦ by
    have h_eq : (psdExpSum couplingCounterexampleScaledC0 {1}
        (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₂₂ =
        (1 / 8 + Real.exp θ) • (1 : Matrix Unit Unit ℝ) := by
      ext i j
      simp [psdExpSum_def, couplingCounterexampleScaledC0, couplingCounterexampleC1,
        Matrix.toBlocks₂₂]
    rw [h_eq]; exact Matrix.PosDef.one.smul (by linarith [Real.exp_pos θ])
  have hC1_BB_ne : couplingCounterexampleC1.toBlocks₁₁ ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun M : Matrix Unit Unit ℝ ↦ M () ()) h0
    simp [couplingCounterexampleC1, Matrix.toBlocks₁₁] at h1
  have hθ₁_neg : Real.log (1 / 4) ∈ Set.Iio (0 : ℝ) :=
    Real.log_neg (by norm_num) (by norm_num)
  have hθ₂_neg : Real.log (9 / 16) ∈ Set.Iio (0 : ℝ) :=
    Real.log_neg (by norm_num) (by norm_num)
  have hexp_mid : Real.exp ((1 / 2 : ℝ) * Real.log (1 / 4) +
      (1 / 2 : ℝ) * Real.log (9 / 16)) = 3 / 8 := by
    rw [Real.exp_add, mul_comm (1 / 2 : ℝ) (Real.log (1 / 4)), Real.exp_mul,
      Real.exp_log (by norm_num), mul_comm (1 / 2 : ℝ) (Real.log (9 / 16)), Real.exp_mul,
      Real.exp_log (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hfail : ∀ {S : Set ℝ}, Real.log (1 / 4) ∈ S → Real.log (9 / 16) ∈ S →
      ¬ ConvexOn ℝ S (fun θ ↦ schurCurvature
        (psdExpSum couplingCounterexampleScaledC0 {1}
          (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₁₁
        (psdExpSum couplingCounterexampleScaledC0 {1}
          (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₁₂
        (psdExpSum couplingCounterexampleScaledC0 {1}
          (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₂₁
        (psdExpSum couplingCounterexampleScaledC0 {1}
          (fun _ ↦ couplingCounterexampleC1) θ).toBlocks₂₂) := by
    intro S h1 h2 hconv
    have hmid := hconv.2 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp_rw [couplingCounterexampleScaled_schurCurvature_eq] at hmid
    simp only [smul_eq_mul] at hmid
    rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num), hexp_mid] at hmid
    norm_num at hmid
  exact ⟨hC0_psd, hC1_psd, hOO_pd, hC1_BB_ne,
    hfail hθ₁_neg hθ₂_neg, hfail (Set.mem_univ _) (Set.mem_univ _)⟩

/-- **Counterexample to Theorem 3.1 / Lemma 4.4 on a genuine `D_4`-equivariant PSD exponential
sum under an off-axis collective-mode split (`main.tex:127`)**:
`H(θ) = C_0 + e^θ C_1` on `ZMod 4 → ℝ` with
`C_0 = circulant ![3/16, 1/16, -1/16, 1/16]` and `C_1 = circulant ![1/4, -1/4, 1/4, -1/4]`
is `D_4`-equivariant and PSD, `u ∈ 1⊥` is a unit collective mode with orthonormal band basis
`{b_1, b_2}` of `(span {1, u})⊥`, `H_{OO}(θ) = 1/8 + (1/2) e^θ > 0` everywhere, and
`(C_1)_{BB} ≠ 0`, yet `κ_Schur(θ)` fails convexity on `(0, 1)` (`θ ∈ Set.Iio 0`) and on `ℝ`. -/
theorem counterexample_dihedral_collective_mode_nonconvex :
    let C₀ : Matrix (ZMod 4) (ZMod 4) ℝ :=
      Matrix.circulant ![3 / 16, 1 / 16, -1 / 16, 1 / 16]
    let C₁ : Matrix (ZMod 4) (ZMod 4) ℝ :=
      Matrix.circulant ![1 / 4, -1 / 4, 1 / 4, -1 / 4]
    let H : ℝ → Matrix (ZMod 4) (ZMod 4) ℝ :=
      psdExpSum C₀ {1} (fun _ ↦ C₁)
    let s2 : ℝ := (Real.sqrt 2)⁻¹
    let u : EuclideanSpace ℝ (ZMod 4) := (EuclideanSpace.equiv (ZMod 4) ℝ).symm
      (s2 • ![1 / 2, -1 / 2, 1 / 2, -1 / 2] + s2 • ![s2, 0, -s2, 0])
    let b₁ : EuclideanSpace ℝ (ZMod 4) := (EuclideanSpace.equiv (ZMod 4) ℝ).symm
      (s2 • ![1 / 2, -1 / 2, 1 / 2, -1 / 2] - s2 • ![s2, 0, -s2, 0])
    let b₂ : EuclideanSpace ℝ (ZMod 4) := (EuclideanSpace.equiv (ZMod 4) ℝ).symm
      ![0, s2, 0, -s2]
    let b : Fin 2 → EuclideanSpace ℝ (ZMod 4) := ![b₁, b₂]
    let H_BB : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun θ ↦
      Matrix.of fun i j ↦ ⟪b i, Matrix.toEuclideanLin (H θ) (b j)⟫_ℝ
    let H_BO : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun θ ↦
      Matrix.of fun i _ ↦ ⟪b i, Matrix.toEuclideanLin (H θ) u⟫_ℝ
    let H_OB : ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun θ ↦
      Matrix.of fun _ j ↦ ⟪u, Matrix.toEuclideanLin (H θ) (b j)⟫_ℝ
    let H_OO : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun θ ↦
      Matrix.of fun _ _ ↦ ⟪u, Matrix.toEuclideanLin (H θ) u⟫_ℝ
    let C₁_BB : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ ⟪b i, Matrix.toEuclideanLin C₁ (b j)⟫_ℝ
    IsDihedralEquivariantMatrix 4 C₀ ∧
    IsDihedralEquivariantMatrix 4 C₁ ∧
    C₀.PosSemidef ∧
    C₁.PosSemidef ∧
    u ∈ bandSubspace 4 ∧
    b₁ ∈ bandSubspace 4 ∧
    b₂ ∈ bandSubspace 4 ∧
    Orthonormal ℝ ![b₁, b₂, u] ∧
    (∀ θ : ℝ, H_OO θ 0 0 = 1 / 8 + (1 / 2) * Real.exp θ ∧ (H_OO θ).PosDef) ∧
    C₁_BB ≠ 0 ∧
    (∀ θ : ℝ,
      schurCurvature (H_BB θ) (H_BO θ) (H_OB θ) (H_OO θ) =
        3 / 8 - (4 * (1 + 4 * Real.exp θ))⁻¹) ∧
    ¬ ConvexOn ℝ (Set.Iio (0 : ℝ))
      (fun θ ↦ schurCurvature (H_BB θ) (H_BO θ) (H_OB θ) (H_OO θ)) ∧
    ¬ ConvexOn ℝ Set.univ
      (fun θ ↦ schurCurvature (H_BB θ) (H_BO θ) (H_OB θ) (H_OO θ)) := by
  intro C₀ C₁ H s2 u b₁ b₂ b H_BB H_BO H_OB H_OO C₁_BB
  let v₀ : ZMod 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
  let w : ZMod 4 → ℝ := ![1 / 2, -1 / 2, 1 / 2, -1 / 2]
  let e₁ : ZMod 4 → ℝ := ![s2, 0, -s2, 0]
  let e₂ : ZMod 4 → ℝ := ![0, s2, 0, -s2]
  have hs2 : s2 * s2 = 1 / 2 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [show s2 = (Real.sqrt 2)⁻¹ from rfl, ← mul_inv, h2]; norm_num
  have hsum4 : ∀ f : ZMod 4 → ℝ, ∑ k : ZMod 4, f k = f 0 + f 1 + f 2 + f 3 := by
    intro f
    have h : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hv0 : v₀ 0 = 1 / 2 := rfl
  have hv1 : v₀ 1 = 1 / 2 := rfl
  have hv2 : v₀ 2 = 1 / 2 := rfl
  have hv3 : v₀ 3 = 1 / 2 := rfl
  have hw0 : w 0 = 1 / 2 := rfl
  have hw1 : w 1 = -1 / 2 := rfl
  have hw2 : w 2 = 1 / 2 := rfl
  have hw3 : w 3 = -1 / 2 := rfl
  have he10 : e₁ 0 = s2 := rfl
  have he11 : e₁ 1 = 0 := rfl
  have he12 : e₁ 2 = -s2 := rfl
  have he13 : e₁ 3 = 0 := rfl
  have he20 : e₂ 0 = 0 := rfl
  have he21 : e₂ 1 = s2 := rfl
  have he22 : e₂ 2 = 0 := rfl
  have he23 : e₂ 3 = -s2 := rfl
  have hZMod4 : ∀ P : ZMod 4 → Prop, P 0 → P 1 → P 2 → P 3 → ∀ x : ZMod 4, P x := by
    intro P p0 p1 p2 p3 x
    fin_cases x
    · exact p0
    · exact p1
    · exact p2
    · exact p3
  have hC₀_decomp :
      C₀ = Matrix.of fun i j ↦ (1 / 4 : ℝ) * (v₀ i * v₀ j + e₁ i * e₁ j + e₂ i * e₂ j) := by
    let c₀ : ZMod 4 → ℝ := ![3 / 16, 1 / 16, -1 / 16, 1 / 16]
    have h0 : c₀ 0 = 3 / 16 := rfl
    have h1 : c₀ 1 = 1 / 16 := rfl
    have h2 : c₀ 2 = -1 / 16 := rfl
    have h3 : c₀ 3 = 1 / 16 := rfl
    have hcirc : ∀ i j : ZMod 4, C₀ i j = c₀ (i - j) :=
      fun i j ↦ Matrix.circulant_apply c₀ i j
    ext i j
    rw [Matrix.of_apply, hcirc]
    refine hZMod4 (fun a ↦ c₀ (a - j) =
        (1 / 4 : ℝ) * (v₀ a * v₀ j + e₁ a * e₁ j + e₂ a * e₂ j)) ?_ ?_ ?_ ?_ i
    · refine hZMod4 (fun b ↦ c₀ (0 - b) =
          (1 / 4 : ℝ) * (v₀ 0 * v₀ b + e₁ 0 * e₁ b + e₂ 0 * e₂ b)) ?_ ?_ ?_ ?_ j
      · rw [sub_zero, h0, hv0, he10, he20]; linear_combination -(1 / 4 : ℝ) * hs2
      · rw [show (0 - 1 : ZMod 4) = 3 from rfl, h3, hv0, hv1, he10, he11, he20, he21]; ring
      · rw [show (0 - 2 : ZMod 4) = 2 from rfl, h2, hv0, hv2, he10, he12, he20, he22]
        linear_combination (1 / 4 : ℝ) * hs2
      · rw [show (0 - 3 : ZMod 4) = 1 from rfl, h1, hv0, hv3, he10, he13, he20, he23]; ring
    · refine hZMod4 (fun b ↦ c₀ (1 - b) =
          (1 / 4 : ℝ) * (v₀ 1 * v₀ b + e₁ 1 * e₁ b + e₂ 1 * e₂ b)) ?_ ?_ ?_ ?_ j
      · rw [sub_zero, h1, hv1, hv0, he11, he10, he21, he20]; ring
      · rw [sub_self, h0, hv1, he11, he21]; linear_combination -(1 / 4 : ℝ) * hs2
      · rw [show (1 - 2 : ZMod 4) = 3 from rfl, h3, hv1, hv2, he11, he12, he21, he22]; ring
      · rw [show (1 - 3 : ZMod 4) = 2 from rfl, h2, hv1, hv3, he11, he13, he21, he23]
        linear_combination (1 / 4 : ℝ) * hs2
    · refine hZMod4 (fun b ↦ c₀ (2 - b) =
          (1 / 4 : ℝ) * (v₀ 2 * v₀ b + e₁ 2 * e₁ b + e₂ 2 * e₂ b)) ?_ ?_ ?_ ?_ j
      · rw [sub_zero, h2, hv2, hv0, he12, he10, he22, he20]
        linear_combination (1 / 4 : ℝ) * hs2
      · rw [show (2 - 1 : ZMod 4) = 1 from rfl, h1, hv2, hv1, he12, he11, he22, he21]; ring
      · rw [sub_self, h0, hv2, he12, he22]; linear_combination -(1 / 4 : ℝ) * hs2
      · rw [show (2 - 3 : ZMod 4) = 3 from rfl, h3, hv2, hv3, he12, he13, he22, he23]; ring
    · refine hZMod4 (fun b ↦ c₀ (3 - b) =
          (1 / 4 : ℝ) * (v₀ 3 * v₀ b + e₁ 3 * e₁ b + e₂ 3 * e₂ b)) ?_ ?_ ?_ ?_ j
      · rw [sub_zero, h3, hv3, hv0, he13, he10, he23, he20]; ring
      · rw [show (3 - 1 : ZMod 4) = 2 from rfl, h2, hv3, hv1, he13, he11, he23, he21]
        linear_combination (1 / 4 : ℝ) * hs2
      · rw [show (3 - 2 : ZMod 4) = 1 from rfl, h1, hv3, hv2, he13, he12, he23, he22]; ring
      · rw [sub_self, h0, hv3, he13, he23]; linear_combination -(1 / 4 : ℝ) * hs2
  have hC₀_eq : IsDihedralEquivariantMatrix 4 C₀ :=
    (isDihedralEquivariantMatrix_iff_isSymm_circulant C₀).mpr
      ⟨by ext i j; simp only [Matrix.transpose_apply, hC₀_decomp, Matrix.of_apply]; ring, _, rfl⟩
  have hC₀_psd : C₀.PosSemidef := by
    let M0 : Matrix (ZMod 4) Unit ℝ := Matrix.of fun i _ ↦ v₀ i
    let M1 : Matrix (ZMod 4) Unit ℝ := Matrix.of fun i _ ↦ e₁ i
    let M2 : Matrix (ZMod 4) Unit ℝ := Matrix.of fun i _ ↦ e₂ i
    have hsum_eq : C₀ = (1 / 4 : ℝ) • (M0 * M0ᴴ + M1 * M1ᴴ + M2 * M2ᴴ) := by
      ext i j
      simp [hC₀_decomp, M0, M1, M2, Matrix.mul_apply]
    rw [hsum_eq]
    exact (((Matrix.posSemidef_self_mul_conjTranspose M0).add
      (Matrix.posSemidef_self_mul_conjTranspose M1)).add
      (Matrix.posSemidef_self_mul_conjTranspose M2)).smul (by norm_num)
  have hC₁_rank1 : C₁ = Matrix.of fun i j ↦ w i * w j := by
    let v : ZMod 4 → ℝ := ![1 / 4, -1 / 4, 1 / 4, -1 / 4]
    have hc0 : v 0 = 1 / 4 := rfl
    have hc1 : v 1 = -1 / 4 := rfl
    have hc2 : v 2 = 1 / 4 := rfl
    have hc3 : v 3 = -1 / 4 := rfl
    have hcirc : ∀ i j : ZMod 4, C₁ i j = v (i - j) :=
      fun i j ↦ Matrix.circulant_apply v i j
    ext i j
    rw [Matrix.of_apply, hcirc]
    refine hZMod4 (fun a ↦ v (a - j) = w a * w j) ?_ ?_ ?_ ?_ i
    · refine hZMod4 (fun b ↦ v (0 - b) = w 0 * w b) ?_ ?_ ?_ ?_ j
      · rw [sub_zero, hc0, hw0]; norm_num
      · rw [show (0 - 1 : ZMod 4) = 3 from rfl, hc3, hw0, hw1]; norm_num
      · rw [show (0 - 2 : ZMod 4) = 2 from rfl, hc2, hw0, hw2]; norm_num
      · rw [show (0 - 3 : ZMod 4) = 1 from rfl, hc1, hw0, hw3]; norm_num
    · refine hZMod4 (fun b ↦ v (1 - b) = w 1 * w b) ?_ ?_ ?_ ?_ j
      · rw [sub_zero, hc1, hw1, hw0]; norm_num
      · rw [sub_self, hc0, hw1]; norm_num
      · rw [show (1 - 2 : ZMod 4) = 3 from rfl, hc3, hw1, hw2]; norm_num
      · rw [show (1 - 3 : ZMod 4) = 2 from rfl, hc2, hw1, hw3]; norm_num
    · refine hZMod4 (fun b ↦ v (2 - b) = w 2 * w b) ?_ ?_ ?_ ?_ j
      · rw [sub_zero, hc2, hw2, hw0]; norm_num
      · rw [show (2 - 1 : ZMod 4) = 1 from rfl, hc1, hw2, hw1]; norm_num
      · rw [sub_self, hc0, hw2]; norm_num
      · rw [show (2 - 3 : ZMod 4) = 3 from rfl, hc3, hw2, hw3]; norm_num
    · refine hZMod4 (fun b ↦ v (3 - b) = w 3 * w b) ?_ ?_ ?_ ?_ j
      · rw [sub_zero, hc3, hw3, hw0]; norm_num
      · rw [show (3 - 1 : ZMod 4) = 2 from rfl, hc2, hw3, hw1]; norm_num
      · rw [show (3 - 2 : ZMod 4) = 1 from rfl, hc1, hw3, hw2]; norm_num
      · rw [sub_self, hc0, hw3]; norm_num
  have hC₁_eq : IsDihedralEquivariantMatrix 4 C₁ :=
    (isDihedralEquivariantMatrix_iff_isSymm_circulant C₁).mpr
      ⟨by ext i j; simp [hC₁_rank1, mul_comm], _, rfl⟩
  have hC₁_psd : C₁.PosSemidef := by
    have hv : C₁ = (Matrix.of fun i (_ : Unit) ↦ w i) *
        (Matrix.of fun i (_ : Unit) ↦ w i)ᴴ := by
      ext i j; simp [hC₁_rank1, Matrix.mul_apply]
    rw [hv]; exact Matrix.posSemidef_self_mul_conjTranspose _
  have hww : w ⬝ᵥ w = 1 := by
    rw [dotProduct, hsum4, hw0, hw1, hw2, hw3]; norm_num
  have he₁e₁ : e₁ ⬝ᵥ e₁ = 1 := by
    rw [dotProduct, hsum4, he10, he11, he12, he13]
    linear_combination 2 * hs2
  have he₂e₂ : e₂ ⬝ᵥ e₂ = 1 := by
    rw [dotProduct, hsum4, he20, he21, he22, he23]
    linear_combination 2 * hs2
  have hv₀w : v₀ ⬝ᵥ w = 0 := by
    rw [dotProduct, hsum4, hv0, hv1, hv2, hv3, hw0, hw1, hw2, hw3]; ring
  have hv₀e₁ : v₀ ⬝ᵥ e₁ = 0 := by
    rw [dotProduct, hsum4, hv0, hv1, hv2, hv3, he10, he11, he12, he13]; ring
  have hv₀e₂ : v₀ ⬝ᵥ e₂ = 0 := by
    rw [dotProduct, hsum4, hv0, hv1, hv2, hv3, he20, he21, he22, he23]; ring
  have hwe₁ : w ⬝ᵥ e₁ = 0 := by
    rw [dotProduct, hsum4, hw0, hw1, hw2, hw3, he10, he11, he12, he13]; ring
  have hwe₂ : w ⬝ᵥ e₂ = 0 := by
    rw [dotProduct, hsum4, hw0, hw1, hw2, hw3, he20, he21, he22, he23]; ring
  have he₁e₂ : e₁ ⬝ᵥ e₂ = 0 := by
    rw [dotProduct, hsum4, he10, he11, he12, he13, he20, he21, he22, he23]; ring
  have hdot_lin : ∀ a₁ a₂ b₁' b₂' : ℝ,
      (a₁ • w + a₂ • e₁) ⬝ᵥ (b₁' • w + b₂' • e₁) = a₁ * b₁' + a₂ * b₂' := fun a₁ a₂ b₁' b₂' ↦ by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hww, he₁e₁,
      hwe₁, dotProduct_comm e₁ w]
    ring
  have hinner_eq : ∀ x y : EuclideanSpace ℝ (ZMod 4),
      ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := fun x y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hu_ofLp : u.ofLp = s2 • w + s2 • e₁ := rfl
  have hb₁_ofLp : b₁.ofLp = s2 • w + (-s2) • e₁ := by
    change s2 • w - s2 • e₁ = _; rw [sub_eq_add_neg, neg_smul]
  have hb₂_ofLp : b₂.ofLp = e₂ := rfl
  have huu : ⟪u, u⟫_ℝ = 1 := by
    rw [hinner_eq, hu_ofLp, hdot_lin]; linear_combination 2 * hs2
  have hb₁b₁ : ⟪b₁, b₁⟫_ℝ = 1 := by
    rw [hinner_eq, hb₁_ofLp, hdot_lin]; linear_combination 2 * hs2
  have hb₂b₂ : ⟪b₂, b₂⟫_ℝ = 1 := by rw [hinner_eq, hb₂_ofLp, he₂e₂]
  have hb₁b₂ : ⟪b₁, b₂⟫_ℝ = 0 := by
    rw [hinner_eq, hb₁_ofLp, hb₂_ofLp, add_dotProduct, smul_dotProduct, smul_dotProduct,
      hwe₂, he₁e₂]
    simp
  have hb₁u : ⟪b₁, u⟫_ℝ = 0 := by rw [hinner_eq, hb₁_ofLp, hu_ofLp, hdot_lin]; ring
  have hb₂u : ⟪b₂, u⟫_ℝ = 0 := by
    rw [hinner_eq, hb₂_ofLp, hu_ofLp, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_comm e₂ w, hwe₂, dotProduct_comm e₂ e₁, he₁e₂, smul_zero, add_zero]
  have hub₁ : ⟪u, b₁⟫_ℝ = 0 := by rw [real_inner_comm, hb₁u]
  have hub₂ : ⟪u, b₂⟫_ℝ = 0 := by rw [real_inner_comm, hb₂u]
  have hb₂b₁ : ⟪b₂, b₁⟫_ℝ = 0 := by rw [real_inner_comm, hb₁b₂]
  have hb₁_norm : ‖b₁‖ = 1 := by
    have h1 : ‖b₁‖ ^ 2 = 1 ^ 2 := by rw [real_inner_self_eq_norm_sq b₁ |>.symm, hb₁b₁]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg b₁) (by norm_num)).mp h1
  have hb₂_norm : ‖b₂‖ = 1 := by
    have h1 : ‖b₂‖ ^ 2 = 1 ^ 2 := by rw [real_inner_self_eq_norm_sq b₂ |>.symm, hb₂b₂]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg b₂) (by norm_num)).mp h1
  have hu_norm : ‖u‖ = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 ^ 2 := by rw [real_inner_self_eq_norm_sq u |>.symm, huu]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg u) (by norm_num)).mp h1
  have horth : Orthonormal ℝ ![b₁, b₂, u] := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hb₁_norm, hb₂_norm, hu_norm, hb₁b₂, hb₂b₁, hb₁u, hb₂u, hub₁, hub₂]
  have hC₀_inner : ∀ x y : EuclideanSpace ℝ (ZMod 4),
      ⟪x, Matrix.toEuclideanLin C₀ y⟫_ℝ =
        (1 / 4 : ℝ) * ((v₀ ⬝ᵥ x.ofLp) * (v₀ ⬝ᵥ y.ofLp) +
          (e₁ ⬝ᵥ x.ofLp) * (e₁ ⬝ᵥ y.ofLp) +
          (e₂ ⬝ᵥ x.ofLp) * (e₂ ⬝ᵥ y.ofLp)) := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change x.ofLp ⬝ᵥ (C₀ *ᵥ y.ofLp) = _
    simp only [dotProduct, mulVec, hC₀_decomp, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hC₁_inner : ∀ x y : EuclideanSpace ℝ (ZMod 4),
      ⟪x, Matrix.toEuclideanLin C₁ y⟫_ℝ = (w ⬝ᵥ x.ofLp) * (w ⬝ᵥ y.ofLp) := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change x.ofLp ⬝ᵥ (C₁ *ᵥ y.ofLp) = (w ⬝ᵥ x.ofLp) * (w ⬝ᵥ y.ofLp)
    simp only [dotProduct, mulVec, hC₁_rank1, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hH_inner : ∀ (θ : ℝ) (x y : EuclideanSpace ℝ (ZMod 4)),
      ⟪x, Matrix.toEuclideanLin (H θ) y⟫_ℝ =
        (1 / 4 : ℝ) * ((v₀ ⬝ᵥ x.ofLp) * (v₀ ⬝ᵥ y.ofLp) +
          (e₁ ⬝ᵥ x.ofLp) * (e₁ ⬝ᵥ y.ofLp) +
          (e₂ ⬝ᵥ x.ofLp) * (e₂ ⬝ᵥ y.ofLp)) +
        Real.exp θ * ((w ⬝ᵥ x.ofLp) * (w ⬝ᵥ y.ofLp)) := by
    intro θ x y
    have hH_eq : H θ = C₀ + Real.exp θ • C₁ := by simp [H, psdExpSum_def]
    rw [hH_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right, hC₀_inner, hC₁_inner]
  have hv₀u : v₀ ⬝ᵥ u.ofLp = 0 := by
    rw [hu_ofLp, dotProduct_add, dotProduct_smul, dotProduct_smul, hv₀w, hv₀e₁]; ring
  have hv₀b₁ : v₀ ⬝ᵥ b₁.ofLp = 0 := by
    rw [hb₁_ofLp, dotProduct_add, dotProduct_smul, dotProduct_smul, hv₀w, hv₀e₁]; ring
  have hv₀b₂ : v₀ ⬝ᵥ b₂.ofLp = 0 := by rw [hb₂_ofLp, hv₀e₂]
  have he₁u : e₁ ⬝ᵥ u.ofLp = s2 := by
    rw [hu_ofLp, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_comm e₁ w,
      hwe₁, he₁e₁]; ring
  have he₁b₁ : e₁ ⬝ᵥ b₁.ofLp = -s2 := by
    rw [hb₁_ofLp, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_comm e₁ w,
      hwe₁, he₁e₁]; ring
  have he₁b₂ : e₁ ⬝ᵥ b₂.ofLp = 0 := by rw [hb₂_ofLp, he₁e₂]
  have he₂u : e₂ ⬝ᵥ u.ofLp = 0 := by
    rw [hu_ofLp, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_comm e₂ w,
      hwe₂, dotProduct_comm e₂ e₁, he₁e₂]; ring
  have he₂b₁ : e₂ ⬝ᵥ b₁.ofLp = 0 := by
    rw [hb₁_ofLp, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_comm e₂ w,
      hwe₂, dotProduct_comm e₂ e₁, he₁e₂]; ring
  have he₂b₂ : e₂ ⬝ᵥ b₂.ofLp = 1 := by rw [hb₂_ofLp, he₂e₂]
  have hwu : w ⬝ᵥ u.ofLp = s2 := by
    rw [hu_ofLp, dotProduct_add, dotProduct_smul, dotProduct_smul, hww, hwe₁]; ring
  have hwb₁ : w ⬝ᵥ b₁.ofLp = s2 := by
    rw [hb₁_ofLp, dotProduct_add, dotProduct_smul, dotProduct_smul, hww, hwe₁]; ring
  have hwb₂ : w ⬝ᵥ b₂.ofLp = 0 := by rw [hb₂_ofLp, hwe₂]
  have hOO_val : ∀ θ : ℝ, H_OO θ 0 0 = 1 / 8 + (1 / 2) * Real.exp θ := fun θ ↦ by
    simp only [H_OO, Matrix.of_apply, hH_inner, hv₀u, he₁u, he₂u, hwu]
    linear_combination (1 / 4 + Real.exp θ) * hs2
  have hOO_pd : ∀ θ : ℝ, (H_OO θ).PosDef := fun θ ↦ by
    have h_eq : H_OO θ = (1 / 8 + (1 / 2) * Real.exp θ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [hOO_val θ]
    rw [h_eq]; exact Matrix.PosDef.one.smul (by linarith [Real.exp_pos θ])
  have hC₁_BB_ne : C₁_BB ≠ 0 := by
    intro h0; have h00 := congr_fun₂ h0 0 0
    simp only [C₁_BB, b, Matrix.of_apply, Matrix.cons_val_zero, hC₁_inner, hwb₁,
      Matrix.zero_apply] at h00
    linarith [hs2]
  have hcurv : ∀ θ : ℝ,
      schurCurvature (H_BB θ) (H_BO θ) (H_OB θ) (H_OO θ) =
        3 / 8 - (4 * (1 + 4 * Real.exp θ))⁻¹ := by
    intro θ
    have hne : 1 / 8 + (1 / 2) * Real.exp θ ≠ 0 := by linarith [Real.exp_pos θ]
    have hne' : 1 + 4 * Real.exp θ ≠ 0 := by linarith [Real.exp_pos θ]
    have hOO_inv : (H_OO θ)⁻¹ =
        Matrix.of fun (_ _ : Fin 1) ↦ (1 / 8 + (1 / 2) * Real.exp θ)⁻¹ := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, hOO_val θ]
      field_simp [hne]
    rw [schurCurvature_def, schurComplementBlock_def, hOO_inv]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_one, H_BB, H_BO, H_OB, b, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, hH_inner, hv₀b₁, hv₀b₂, hv₀u, he₁b₁, he₁b₂, he₁u, he₂b₁, he₂b₂, he₂u,
      hwb₁, hwb₂, hwu, Fintype.card_fin, Nat.cast_ofNat]
    simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, neg_mul, mul_neg]
    rw [show s2 * s2 = 1 / 2 from hs2]
    field_simp [hne, hne']; ring
  have hw_sum : ∑ k : ZMod 4, w k = 0 := by rw [hsum4]; simp [w]; norm_num
  have he₁_sum : ∑ k : ZMod 4, e₁ k = 0 := by rw [hsum4]; simp [e₁]
  have he₂_sum : ∑ k : ZMod 4, e₂ k = 0 := by rw [hsum4]; simp [e₂]
  have hθ₁_neg : Real.log (1 / 4) ∈ Set.Iio (0 : ℝ) :=
    Real.log_neg (by norm_num) (by norm_num)
  have hθ₂_neg : Real.log (9 / 16) ∈ Set.Iio (0 : ℝ) :=
    Real.log_neg (by norm_num) (by norm_num)
  have hexp_mid : Real.exp ((1 / 2 : ℝ) * Real.log (1 / 4) +
      (1 / 2 : ℝ) * Real.log (9 / 16)) = 3 / 8 := by
    rw [Real.exp_add, mul_comm (1 / 2 : ℝ) (Real.log (1 / 4)), Real.exp_mul,
      Real.exp_log (by norm_num), mul_comm (1 / 2 : ℝ) (Real.log (9 / 16)), Real.exp_mul,
      Real.exp_log (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hfail : ∀ {S : Set ℝ}, Real.log (1 / 4) ∈ S → Real.log (9 / 16) ∈ S →
      ¬ ConvexOn ℝ S (fun θ ↦ schurCurvature (H_BB θ) (H_BO θ) (H_OB θ) (H_OO θ)) := by
    intro S h1 h2 hconv
    have hmid := hconv.2 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [hcurv, smul_eq_mul] at hmid
    rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num), hexp_mid] at hmid
    norm_num at hmid
  refine ⟨hC₀_eq, hC₁_eq, hC₀_psd, hC₁_psd, ?_, ?_, ?_, horth,
    fun θ ↦ ⟨hOO_val θ, hOO_pd θ⟩, hC₁_BB_ne, hcurv,
    hfail hθ₁_neg hθ₂_neg, hfail (Set.mem_univ _) (Set.mem_univ _)⟩
  · rw [mem_bandSubspace_iff_sum_zero]
    simp only [hu_ofLp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw_sum, he₁_sum, mul_zero, add_zero]
  · rw [mem_bandSubspace_iff_sum_zero]
    simp only [hb₁_ofLp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw_sum, he₁_sum, mul_zero, add_zero]
  · rw [mem_bandSubspace_iff_sum_zero]
    rw [hb₂_ofLp, he₂_sum]

/-! ### Group 2: Refutations of Theorem 3.2 (`thm:lockin`) -/

/-- **Refutation of Theorem 3.2 (`thm:lockin`) on an explicit `D_12`-equivariant exponential
Hessian**: for `H(θ) = e^θ I_12`, `κ_Schur(θ) = e^θ` everywhere on `ℝ`, so `κ_Schur'(θ) = e^θ > 0`
for all `θ` and `κ_Schur'(θ_⋆) = q_⋆ ≠ 0` (zero stationary points on `ℝ` or `(0, 1)`). -/
theorem refute_thm_lockin_exp :
    IsDihedralEquivariantMatrix 12 (1 : Matrix (ZMod 12) (ZMod 12) ℝ) ∧
    (1 : Matrix (ZMod 12) (ZMod 12) ℝ).PosSemidef ∧
    (∀ θ : ℝ, dihedralSchurCurvature 12 (psdExpSum 0 {1} (fun _ ↦ 1) θ) = Real.exp θ) ∧
    (∀ θ : ℝ, 0 < deriv (fun t ↦ dihedralSchurCurvature 12 (psdExpSum 0 {1} (fun _ ↦ 1) t)) θ) ∧
    (deriv (fun t ↦ dihedralSchurCurvature 12 (psdExpSum 0 {1} (fun _ ↦ 1) t)) thetaStar =
      goldenLockIn ∧ goldenLockIn ≠ 0) ∧
    (∀ θ : ℝ, (dihedralBlockOO 12 (psdExpSum 0 {1} (fun _ ↦ 1) θ)).PosDef) ∧
    StrictConvexOn ℝ Set.univ
      (fun θ ↦ dihedralSchurCurvature 12 (psdExpSum 0 {1} (fun _ ↦ 1) θ)) ∧
    deriv (fun q ↦ dihedralSchurCurvature 12 (psdExpSum 0 {1} (fun _ ↦ 1) (Real.log q)))
      goldenLockIn = 1 := by
  have hH : ∀ θ : ℝ,
      psdExpSum (0 : Matrix (ZMod 12) (ZMod 12) ℝ) {1} (fun _ ↦ 1) θ =
        Real.exp θ • (1 : Matrix (ZMod 12) (ZMod 12) ℝ) := fun θ ↦ by simp [psdExpSum_def]
  have hcurv : ∀ θ : ℝ,
      dihedralSchurCurvature 12 (psdExpSum 0 {1} (fun _ ↦ 1) θ) = Real.exp θ := fun θ ↦ by
    rw [hH θ, dihedralSchurCurvature_smul_one (by decide : 2 ≤ 12) (Real.exp_pos θ)]
  have hderiv : ∀ θ : ℝ,
      deriv (fun t ↦ dihedralSchurCurvature 12 (psdExpSum 0 {1} (fun _ ↦ 1) t)) θ =
        Real.exp θ := fun θ ↦ by simp_rw [hcurv]; rw [Real.deriv_exp]
  have hC0 : IsDihedralEquivariantMatrix 12 (0 : Matrix (ZMod 12) (ZMod 12) ℝ) := by
    simpa using isDihedralEquivariantMatrix_smul (0 : ℝ) (isDihedralEquivariantMatrix_one 12)
  have hOO : ∀ θ : ℝ, (dihedralBlockOO 12 (psdExpSum 0 {1} (fun _ ↦ 1) θ)).PosDef := fun θ ↦ by
    rw [hH θ]
    exact dihedralBlockOO_posDef_of_posDef (Matrix.PosDef.one.smul (Real.exp_pos θ))
  have hsconv :
      StrictConvexOn ℝ Set.univ
        (fun θ ↦ dihedralSchurCurvature 12 (psdExpSum 0 {1} (fun _ ↦ 1) θ)) :=
    dihedralSchurCurvature_strictConvexOn 12 (by decide : 2 ≤ 12) 0 {1} (fun _ ↦ 1)
      ⟨Matrix.PosSemidef.zero, hC0⟩
      (fun _ _ ↦ ⟨Matrix.PosSemidef.one, isDihedralEquivariantMatrix_one 12⟩) hOO
      ⟨1, Finset.mem_singleton_self 1, one_ne_zero,
        dihedralBlockBB_one_ne_zero (by decide : 2 ≤ 12)⟩
  have hqderiv :
      deriv (fun q ↦ dihedralSchurCurvature 12 (psdExpSum 0 {1} (fun _ ↦ 1) (Real.log q)))
        goldenLockIn = 1 := by
    have hev :
        (fun q ↦ dihedralSchurCurvature 12 (psdExpSum 0 {1} (fun _ ↦ 1) (Real.log q))) =ᶠ[
          nhds goldenLockIn] id := by
      filter_upwards [eventually_gt_nhds goldenLockIn_pos] with q hq
      rw [hcurv, Real.exp_log hq]; rfl
    rw [hev.deriv_eq]; simp
  refine ⟨isDihedralEquivariantMatrix_one 12, Matrix.PosSemidef.one, hcurv,
    fun θ ↦ by rw [hderiv θ]; exact Real.exp_pos θ,
    ⟨by rw [hderiv thetaStar, exp_thetaStar_eq], goldenLockIn_pos.ne'⟩,
    hOO, hsconv, hqderiv⟩

/-- **General refutation of Theorem 3.2 whenever `F_red'(θ_⋆) = 0`**: for any `N ≥ 2`, `m_ρ^2 > 0`,
and differentiable `κ : ℝ → ℝ`, stationarity `F_red'(θ_⋆) = 0` forces
`κ'(θ_⋆) = (8 / m_ρ^2) I_1(q_⋆) I_1'(θ_⋆) > 0`. -/
theorem refute_thm_lockin_when_Fred_stationary
    {N : ℕ} (hN : 2 ≤ N) {mRhoSq : ℝ} (hm : 0 < mRhoSq)
    {κ : ℝ → ℝ} (hκ : Differentiable ℝ κ)
    (hstat : deriv (reducedFunctional N mRhoSq κ) thetaStar = 0) :
    deriv κ thetaStar =
      (8 / mRhoSq) * foldedMoment N 1 goldenLockIn *
        deriv (fun t ↦ foldedMoment N 1 (Real.exp t)) thetaStar ∧
    0 < deriv κ thetaStar := by
  have hd := hasDerivAt_reducedFunctional (by omega : 1 ≤ N) hm.ne'
    (hκ.differentiableAt.hasDerivAt (x := thetaStar))
  rw [hd.deriv, exp_thetaStar_eq] at hstat
  have hsub : deriv κ thetaStar - (8 / mRhoSq) * foldedMoment N 1 goldenLockIn *
      deriv (fun t ↦ foldedMoment N 1 (Real.exp t)) thetaStar = 0 :=
    (div_eq_zero_iff.mp hstat).resolve_right (Nat.cast_ne_zero.mpr (by omega))
  have heq : deriv κ thetaStar = (8 / mRhoSq) * foldedMoment N 1 goldenLockIn *
      deriv (fun t ↦ foldedMoment N 1 (Real.exp t)) thetaStar := sub_eq_zero.mp hsub
  refine ⟨heq, ?_⟩
  rw [heq, deriv_foldedMoment_one_exp (by omega : 1 ≤ N), exp_thetaStar_eq]
  have hI1 : 0 < foldedMoment N 1 goldenLockIn := foldedMoment_one_pos (by omega) goldenLockIn_pos
  have hVar : 0 < foldedVariance N goldenLockIn := foldedVariance_pos hN goldenLockIn_pos
  positivity

/-- **Counterexample to literal Theorem 3.2 (`thm:lockin`)**: at `(N, m_ρ^2) = (12, 2)`, when
`A, B` (`B ≤ 0`, e.g. `B = 0, A = 2`) satisfy `B Λ(12) + 2A - 2B = 4` (Eq. (12), `eq:AB-identity`),
`κ_Schur'(θ_⋆) > 0`. -/
theorem counterexample_kappaSchur_not_stationary
    {A B : ℝ} (hAB : B * threeCycleLambda 12 + 2 * A - 2 * B = 4) (hB : B ≤ 0) :
    0 < deriv (fun t ↦ quadraticFoldedLaw 12 A B (Real.exp t)) thetaStar := by
  rw [(hasDerivAt_quadraticFoldedLaw_twelve_exp A B).deriv,
    deriv_foldedMoment_twelve_at_thetaStar.1]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hI1_gt_one : 1 < foldedMoment 12 1 goldenLockIn := by
    rw [foldedMoment_twelve_at_goldenLockIn.1.1]; nlinarith
  have hL_gt : (5 : ℝ) < threeCycleLambda 12 := by
    rw [threeCycleLambda_twelve_eq.1]; nlinarith
  set I1 := foldedMoment 12 1 goldenLockIn
  set L := threeCycleLambda 12
  have hbracket : 0 < B * L + (2 * A - 2 * B) * I1 := by
    have h1 : 2 * A - 2 * B = 4 - B * L := by linarith
    rw [h1, show B * L + (4 - B * L) * I1 = B * L * (1 - I1) + 4 * I1 by ring]
    have hBL_nonpos : B * L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB (by linarith)
    nlinarith
  positivity

/-! ### Group 3: Refutations of Theorem 3.3 (`thm:quadratic`) & Eq. (7) (`sec:quadratic-law`) -/

/-- **Counterexample to unrestricted Theorem 3.3 (`thm:quadratic`)**: for `N = 3`,
`q + q^2` does not equal `A I_1(q)^2 + B Var(q)` on `(0, 1)` for any constants `A, B : ℝ`. -/
theorem counterexample_quadratic_law_unconstrained :
    ¬ ∃ A B : ℝ, ∀ q : ℝ, 0 < q → q < 1 → q + q ^ 2 = quadraticFoldedLaw 3 A B q := by
  rintro ⟨A, B, hAB⟩
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hhalf := hAB (1 / 2) (by norm_num) (by norm_num)
  have hthird := hAB (1 / 3) (by norm_num) (by norm_num)
  have hquarter := hAB (1 / 4) (by norm_num) (by norm_num)
  simp only [quadraticFoldedLaw_def, foldedVariance_def, foldedMoment_def, foldedSum_def, hIcc,
    Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton] at hhalf hthird hquarter
  norm_num at hhalf hthird hquarter
  linarith

/-- **Refutation of Theorem 3.3 on a `D_3`-equivariant strictly convex PSD exponential sum**:
for `H(θ) = e^θ I_3 + e^{2θ} I_3` on `bandSubspace 3 ⊕ collectiveSubspace 3`,
`dihedralSchurCurvature 3 (H (ln q)) = q + q^2` for all `q > 0`, which is not of the form
`quadraticFoldedLaw 3 A B q` on `(0, 1)`. -/
theorem refute_thm_quadratic_dihedral_hessian :
    (∀ q : ℝ, 0 < q →
      dihedralSchurCurvature 3
        (psdExpSum (0 : Matrix (ZMod 3) (ZMod 3) ℝ) {1, 2} (fun _ ↦ 1) (Real.log q)) =
        q + q ^ 2) ∧
    (¬ ∃ A B : ℝ, ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      dihedralSchurCurvature 3
        (psdExpSum (0 : Matrix (ZMod 3) (ZMod 3) ℝ) {1, 2} (fun _ ↦ 1) (Real.log q)) =
        quadraticFoldedLaw 3 A B q) ∧
    IsDihedralEquivariantMatrix 3 (1 : Matrix (ZMod 3) (ZMod 3) ℝ) ∧
    (1 : Matrix (ZMod 3) (ZMod 3) ℝ).PosSemidef ∧
    (∀ θ : ℝ,
      (dihedralBlockOO 3
        (psdExpSum (0 : Matrix (ZMod 3) (ZMod 3) ℝ) {1, 2} (fun _ ↦ 1) θ)).PosDef) ∧
    StrictConvexOn ℝ Set.univ
      (fun θ ↦ dihedralSchurCurvature 3
        (psdExpSum (0 : Matrix (ZMod 3) (ZMod 3) ℝ) {1, 2} (fun _ ↦ 1) θ)) := by
  have hH_exp : ∀ θ : ℝ,
      psdExpSum (0 : Matrix (ZMod 3) (ZMod 3) ℝ) {1, 2} (fun _ ↦ 1) θ =
        (Real.exp θ + Real.exp (2 * θ)) • (1 : Matrix (ZMod 3) (ZMod 3) ℝ) := fun θ ↦ by
    simp [psdExpSum_def, Finset.sum_pair (by decide : (1 : ℤ) ≠ 2), add_smul]
  have heval : ∀ q : ℝ, 0 < q →
      dihedralSchurCurvature 3
        (psdExpSum (0 : Matrix (ZMod 3) (ZMod 3) ℝ) {1, 2} (fun _ ↦ 1) (Real.log q)) =
        q + q ^ 2 := fun q hq ↦ by
    rw [hH_exp (Real.log q), dihedralSchurCurvature_smul_one (by decide : 2 ≤ 3)
      (add_pos (Real.exp_pos _) (Real.exp_pos _)), Real.exp_log hq,
      show Real.exp (2 * Real.log q) = q ^ 2 by
        rw [mul_comm, Real.exp_mul, Real.exp_log hq]; norm_num]
  have hnot : ¬ ∃ A B : ℝ, ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      dihedralSchurCurvature 3
        (psdExpSum (0 : Matrix (ZMod 3) (ZMod 3) ℝ) {1, 2} (fun _ ↦ 1) (Real.log q)) =
        quadraticFoldedLaw 3 A B q := by
    rintro ⟨A, B, hAB⟩
    refine counterexample_quadratic_law_unconstrained ⟨A, B, fun q hq0 hq1 ↦ ?_⟩
    rw [← heval q hq0]
    exact hAB q ⟨hq0, hq1⟩
  have hC0 : IsDihedralEquivariantMatrix 3 (0 : Matrix (ZMod 3) (ZMod 3) ℝ) := by
    simpa using isDihedralEquivariantMatrix_smul (0 : ℝ) (isDihedralEquivariantMatrix_one 3)
  have hOO : ∀ θ : ℝ,
      (dihedralBlockOO 3
        (psdExpSum (0 : Matrix (ZMod 3) (ZMod 3) ℝ) {1, 2} (fun _ ↦ 1) θ)).PosDef := fun θ ↦ by
    rw [hH_exp θ]
    exact dihedralBlockOO_posDef_of_posDef
      (Matrix.PosDef.one.smul (add_pos (Real.exp_pos _) (Real.exp_pos _)))
  have hsconv : StrictConvexOn ℝ Set.univ
      (fun θ ↦ dihedralSchurCurvature 3
        (psdExpSum (0 : Matrix (ZMod 3) (ZMod 3) ℝ) {1, 2} (fun _ ↦ 1) θ)) :=
    dihedralSchurCurvature_strictConvexOn 3 (by decide : 2 ≤ 3) 0 {1, 2} (fun _ ↦ 1)
      ⟨Matrix.PosSemidef.zero, hC0⟩
      (fun _ _ ↦ ⟨Matrix.PosSemidef.one, isDihedralEquivariantMatrix_one 3⟩) hOO
      ⟨1, by simp, one_ne_zero, dihedralBlockBB_one_ne_zero (by decide : 2 ≤ 3)⟩
  exact ⟨heval, hnot, isDihedralEquivariantMatrix_one 3, Matrix.PosSemidef.one, hOO, hsconv⟩

private lemma foldedMoment_twelve_two_thirds :
    foldedSum 12 0 (2 / 3) = 1054690 / 531441 ∧
    foldedMoment 12 1 (2 / 3) = 1532883 / 527345 ∧
    foldedVariance 12 (2 / 3) = 7025439 / 527345 - (1532883 / 527345 : ℝ) ^ 2 := by
  have hpow12 : (2 / 3 : ℝ) ^ 12 = 4096 / 531441 := by norm_num
  have hpow13 : (2 / 3 : ℝ) ^ 13 = 8192 / 1594323 := by norm_num
  have hpow14 : (2 / 3 : ℝ) ^ 14 = 16384 / 4782969 := by norm_num
  have hS0 : foldedSum 12 0 (2 / 3) = 1054690 / 531441 := by
    rw [foldedSum_zero_eq 12 (by norm_num : (2 / 3 : ℝ) ≠ 1), hpow12]; norm_num
  have hS1 : foldedSum 12 1 (2 / 3) = 1021922 / 177147 := by
    rw [foldedSum_one_eq 12 (by norm_num : (2 / 3 : ℝ) ≠ 1), hpow12, hpow13]; norm_num
  have hS2 : foldedSum 12 2 (2 / 3) = 4683626 / 177147 := by
    rw [foldedSum_two_eq 12 (by norm_num : (2 / 3 : ℝ) ≠ 1), hpow12, hpow13, hpow14]; norm_num
  have hI1 : foldedMoment 12 1 (2 / 3) = 1532883 / 527345 := by
    rw [foldedMoment_def, hS1, hS0]; norm_num
  have hI2 : foldedMoment 12 2 (2 / 3) = 7025439 / 527345 := by
    rw [foldedMoment_def, hS2, hS0]; norm_num
  have hVar : foldedVariance 12 (2 / 3) =
      7025439 / 527345 - (1532883 / 527345 : ℝ) ^ 2 := by
    rw [foldedVariance_def, hI2, hI1]
  exact ⟨hS0, hI1, hVar⟩

/-- **Refutation of Theorem 3.3 on a `D_12`-equivariant strictly convex PSD exponential sum**:
for `H(θ) = e^θ I_12 + e^{2θ} I_12` on `bandSubspace 12 ⊕ collectiveSubspace 12`,
`dihedralSchurCurvature 12 (H (ln q)) = q + q^2` for all `q > 0`, which is not of the form
`quadraticFoldedLaw 12 A B q` on `(0, 1)`. -/
theorem refute_thm_quadratic_dihedral_hessian_twelve :
    (∀ q : ℝ, 0 < q →
      dihedralSchurCurvature 12
        (psdExpSum (0 : Matrix (ZMod 12) (ZMod 12) ℝ) {1, 2} (fun _ ↦ 1) (Real.log q)) =
        q + q ^ 2) ∧
    (¬ ∃ A B : ℝ, ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      dihedralSchurCurvature 12
        (psdExpSum (0 : Matrix (ZMod 12) (ZMod 12) ℝ) {1, 2} (fun _ ↦ 1) (Real.log q)) =
        quadraticFoldedLaw 12 A B q) ∧
    IsDihedralEquivariantMatrix 12 (1 : Matrix (ZMod 12) (ZMod 12) ℝ) ∧
    (1 : Matrix (ZMod 12) (ZMod 12) ℝ).PosSemidef ∧
    (∀ θ : ℝ,
      (dihedralBlockOO 12
        (psdExpSum (0 : Matrix (ZMod 12) (ZMod 12) ℝ) {1, 2} (fun _ ↦ 1) θ)).PosDef) ∧
    StrictConvexOn ℝ Set.univ
      (fun θ ↦ dihedralSchurCurvature 12
        (psdExpSum (0 : Matrix (ZMod 12) (ZMod 12) ℝ) {1, 2} (fun _ ↦ 1) θ)) := by
  have hH_exp : ∀ θ : ℝ,
      psdExpSum (0 : Matrix (ZMod 12) (ZMod 12) ℝ) {1, 2} (fun _ ↦ 1) θ =
        (Real.exp θ + Real.exp (2 * θ)) • (1 : Matrix (ZMod 12) (ZMod 12) ℝ) := fun θ ↦ by
    simp [psdExpSum_def, Finset.sum_pair (by decide : (1 : ℤ) ≠ 2), add_smul]
  have heval : ∀ q : ℝ, 0 < q →
      dihedralSchurCurvature 12
        (psdExpSum (0 : Matrix (ZMod 12) (ZMod 12) ℝ) {1, 2} (fun _ ↦ 1) (Real.log q)) =
        q + q ^ 2 := fun q hq ↦ by
    rw [hH_exp (Real.log q), dihedralSchurCurvature_smul_one (by decide : 2 ≤ 12)
      (add_pos (Real.exp_pos _) (Real.exp_pos _)), Real.exp_log hq,
      show Real.exp (2 * Real.log q) = q ^ 2 by
        rw [mul_comm, Real.exp_mul, Real.exp_log hq]; norm_num]
  have hnot : ¬ ∃ A B : ℝ, ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      dihedralSchurCurvature 12
        (psdExpSum (0 : Matrix (ZMod 12) (ZMod 12) ℝ) {1, 2} (fun _ ↦ 1) (Real.log q)) =
        quadraticFoldedLaw 12 A B q := by
    rintro ⟨A, B, hAB⟩
    have hhalf := hAB (1 / 2) ⟨by norm_num, by norm_num⟩
    have hthird := hAB (1 / 3) ⟨by norm_num, by norm_num⟩
    have htwothirds := hAB (2 / 3) ⟨by norm_num, by norm_num⟩
    rw [heval (1 / 2) (by norm_num), quadraticFoldedLaw_def,
      foldedMoment_twelve_half_and_third.1.1, foldedMoment_twelve_half_and_third.1.2] at hhalf
    rw [heval (1 / 3) (by norm_num), quadraticFoldedLaw_def,
      foldedMoment_twelve_half_and_third.2.1, foldedMoment_twelve_half_and_third.2.2] at hthird
    rw [heval (2 / 3) (by norm_num), quadraticFoldedLaw_def,
      foldedMoment_twelve_two_thirds.2.1, foldedMoment_twelve_two_thirds.2.2] at htwothirds
    norm_num at hhalf hthird htwothirds
    linarith
  have hC0 : IsDihedralEquivariantMatrix 12 (0 : Matrix (ZMod 12) (ZMod 12) ℝ) := by
    simpa using isDihedralEquivariantMatrix_smul (0 : ℝ) (isDihedralEquivariantMatrix_one 12)
  have hOO : ∀ θ : ℝ,
      (dihedralBlockOO 12
        (psdExpSum (0 : Matrix (ZMod 12) (ZMod 12) ℝ) {1, 2} (fun _ ↦ 1) θ)).PosDef := fun θ ↦ by
    rw [hH_exp θ]
    exact dihedralBlockOO_posDef_of_posDef
      (Matrix.PosDef.one.smul (add_pos (Real.exp_pos _) (Real.exp_pos _)))
  have hsconv : StrictConvexOn ℝ Set.univ
      (fun θ ↦ dihedralSchurCurvature 12
        (psdExpSum (0 : Matrix (ZMod 12) (ZMod 12) ℝ) {1, 2} (fun _ ↦ 1) θ)) :=
    dihedralSchurCurvature_strictConvexOn 12 (by decide : 2 ≤ 12) 0 {1, 2} (fun _ ↦ 1)
      ⟨Matrix.PosSemidef.zero, hC0⟩
      (fun _ _ ↦ ⟨Matrix.PosSemidef.one, isDihedralEquivariantMatrix_one 12⟩) hOO
      ⟨1, by simp, one_ne_zero, dihedralBlockBB_one_ne_zero (by decide : 2 ≤ 12)⟩
  exact ⟨heval, hnot, isDihedralEquivariantMatrix_one 12, Matrix.PosSemidef.one, hOO, hsconv⟩

/-- The `D_N`-equivariant band-space quadratic functional `Q(x)` of Eq. (7) (`eq:Q-class`,
`sec:quadratic-law`). -/
@[expose]
noncomputable def circulantQuadraticFunctional (N : ℕ) [NeZero N] (k₁ k₂ x : ZMod N → ℝ) :
    ℝ :=
  ((bandProjector N)ᵀ * Matrix.circulant k₁ * Matrix.diagonal (fun r ↦ (x r)⁻¹) *
    Matrix.circulant k₂ * bandProjector N).trace / ((N : ℝ) - 1)

/-- **Refutation of the Eq. (7) (`eq:Q-class`) quadratic folded law**: for `N = 3` and
`k₁ = k₂ = Pi.single 0 1` (`Matrix.circulant k₁ = 1`), `circulantQuadraticFunctional` on
`x_r(q)` does not equal `quadraticFoldedLaw 3 A B q` on `(0, 1)` for any `A, B : ℝ`. -/
theorem refute_quadratic_law_Q_class :
    let k₁ : ZMod 3 → ℝ := Pi.single 0 1
    let k₂ : ZMod 3 → ℝ := Pi.single 0 1
    ¬ ∃ A B : ℝ, ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      circulantQuadraticFunctional 3 k₁ k₂ (fun r : ZMod 3 ↦ foldedWeight 3 q (r.val + 1)) =
        quadraticFoldedLaw 3 A B q := by
  intro k₁ k₂
  have hcirc : Matrix.circulant k₁ = (1 : Matrix (ZMod 3) (ZMod 3) ℝ) := by
    ext i j
    rw [Matrix.circulant_apply, Matrix.one_apply]
    dsimp only [k₁]
    rw [Pi.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (sub_eq_zero.mp h1) h2
    · exact absurd (sub_eq_zero.mpr h2) h1
    · rfl
  have hsum3 : ∀ f : ZMod 3 → ℝ, ∑ k : ZMod 3, f k = f 0 + f 1 + f 2 := by
    intro f
    have h : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hk12 : k₂ = k₁ := rfl
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have hv0 : (0 : ZMod 3).val = 0 := rfl
  have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  have hQ : ∀ q : ℝ,
      circulantQuadraticFunctional 3 k₁ k₂ (fun r : ZMod 3 ↦ foldedWeight 3 q (r.val + 1)) =
        (1 / 3) * ((foldedWeight 3 q 1)⁻¹ + (foldedWeight 3 q 2)⁻¹ + (foldedWeight 3 q 3)⁻¹) := by
    intro q
    rw [circulantQuadraticFunctional, hk12, hcirc, Matrix.mul_one]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, bandProjector_apply]
    simp_rw [hsum3]
    simp only [Matrix.one_apply, h01, h02, h12, h01.symm, h02.symm, h12.symm, hv0, hv1, hv2]
    norm_num
    ring
  rintro ⟨A, B, hAB⟩
  have hhalf := hAB (1 / 2) ⟨by norm_num, by norm_num⟩
  have hthird := hAB (1 / 3) ⟨by norm_num, by norm_num⟩
  have hquarter := hAB (1 / 4) ⟨by norm_num, by norm_num⟩
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hQ] at hhalf hthird hquarter
  simp only [quadraticFoldedLaw_def, foldedVariance_def, foldedMoment_def, foldedWeight_def,
    foldedSum_def, hIcc, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at hhalf hthird hquarter
  norm_num at hhalf hthird hquarter
  linarith

/-- **Refutation of the Eq. (7) (`eq:Q-class`) quadratic folded law at `N = 12`**: for `N = 12`
and `k₁ = k₂ = Pi.single 0 1` (`Matrix.circulant k₁ = 1`, symmetric and `D_12`-equivariant),
`circulantQuadraticFunctional` on `x_r(q)` does not equal `quadraticFoldedLaw 12 A B q` on
`(0, 1)` for any `A, B : ℝ`. -/
theorem refute_quadratic_law_Q_class_twelve :
    let k₁ : ZMod 12 → ℝ := Pi.single 0 1
    let k₂ : ZMod 12 → ℝ := Pi.single 0 1
    ¬ ∃ A B : ℝ, ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      circulantQuadraticFunctional 12 k₁ k₂ (fun r : ZMod 12 ↦ foldedWeight 12 q (r.val + 1)) =
        quadraticFoldedLaw 12 A B q := by
  intro k₁ k₂
  have hcirc : Matrix.circulant k₁ = (1 : Matrix (ZMod 12) (ZMod 12) ℝ) := by
    ext i j
    rw [Matrix.circulant_apply, Matrix.one_apply]
    dsimp only [k₁]
    rw [Pi.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (sub_eq_zero.mp h1) h2
    · exact absurd (sub_eq_zero.mpr h2) h1
    · rfl
  have hP_t : (bandProjector 12)ᵀ = bandProjector 12 := by
    ext i j; simp [bandProjector_apply, Matrix.one_apply, eq_comm]
  have hP_sq : bandProjector 12 * bandProjector 12 = bandProjector 12 := by
    have hC_sq : collectiveProjector 12 * collectiveProjector 12 = collectiveProjector 12 := by
      ext i j; simp [Matrix.mul_apply, collectiveProjector_apply]
    simp only [bandProjector_def, mul_sub, sub_mul, Matrix.one_mul, Matrix.mul_one, hC_sq]
    abel
  have hQ_eval : ∀ q : ℝ,
      circulantQuadraticFunctional 12 k₁ k₂ (fun r : ZMod 12 ↦ foldedWeight 12 q (r.val + 1)) =
        (1 / 12 : ℝ) * (foldedSum 12 0 q * foldedSum 12 0 q⁻¹) := by
    intro q
    have htr :
        ((bandProjector 12)ᵀ * 1 *
          Matrix.diagonal (fun r : ZMod 12 ↦ (foldedWeight 12 q (r.val + 1))⁻¹) * 1 *
          bandProjector 12).trace =
          (11 / 12 : ℝ) * (foldedSum 12 0 q * foldedSum 12 0 q⁻¹) := by
      have himg : (Finset.univ : Finset (ZMod 12)).image (fun r : ZMod 12 ↦ r.val + 1) =
          Finset.Icc 1 12 := by decide
      rw [hP_t, Matrix.mul_one, Matrix.mul_one,
        Matrix.trace_mul_comm (bandProjector 12 * Matrix.diagonal _), ← Matrix.mul_assoc, hP_sq]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, bandProjector_apply,
        Matrix.one_apply_eq]
      rw [foldedSum_zero_def 12 q⁻¹, ← himg,
        Finset.sum_image (fun a _ b _ h ↦ ZMod.val_injective 12 (Nat.succ.inj h))]
      simp_rw [foldedWeight_def, inv_div, div_eq_mul_inv, inv_pow, ← Finset.mul_sum]
      norm_num
    rw [circulantQuadraticFunctional, show k₂ = k₁ from rfl, hcirc, htr]; norm_num; ring
  rintro ⟨A, B, hAB⟩
  have hhalf := hAB (1 / 2) ⟨by norm_num, by norm_num⟩
  have hthird := hAB (1 / 3) ⟨by norm_num, by norm_num⟩
  have htwothirds := hAB (2 / 3) ⟨by norm_num, by norm_num⟩
  rw [hQ_eval, foldedSum_zero_eq 12 (by norm_num : (1 / 2 : ℝ) ≠ 1),
    foldedSum_zero_eq 12 (by norm_num : ((1 / 2 : ℝ)⁻¹) ≠ 1), quadraticFoldedLaw_def,
    foldedMoment_twelve_half_and_third.1.1, foldedMoment_twelve_half_and_third.1.2] at hhalf
  rw [hQ_eval, foldedSum_zero_eq 12 (by norm_num : (1 / 3 : ℝ) ≠ 1),
    foldedSum_zero_eq 12 (by norm_num : ((1 / 3 : ℝ)⁻¹) ≠ 1), quadraticFoldedLaw_def,
    foldedMoment_twelve_half_and_third.2.1, foldedMoment_twelve_half_and_third.2.2] at hthird
  rw [hQ_eval, foldedSum_zero_eq 12 (by norm_num : ((2 / 3 : ℝ)⁻¹) ≠ 1), quadraticFoldedLaw_def,
    foldedMoment_twelve_two_thirds.1, foldedMoment_twelve_two_thirds.2.1,
    foldedMoment_twelve_two_thirds.2.2] at htwothirds
  norm_num at hhalf hthird htwothirds
  linarith

/-! ### Group 4: Refutations of Corollary 4.5 & Theorem 5.2 (`cor:convex-unique`, `thm:unique`) -/

/-- **Counterexample to the proof step in Theorem 5.2 (`thm:unique`)**: `g(θ) = 2θ + 11` has
`g'(θ) = 2 > 0` and `h(θ) = θ^3 + θ + 11 > 0` on `(-2, 2)`, yet `g - h` has three zeros
`-1, 0, 1 ∈ (-2, 2)`. -/
theorem counterexample_uniqueness_without_Fred_convexity :
    StrictMono (fun θ : ℝ ↦ 2 * θ + 11) ∧
      (∀ θ ∈ Set.Ioo (-2 : ℝ) 2, 0 < θ ^ 3 + θ + 11) ∧
      (((fun θ : ℝ ↦ 2 * θ + 11) (-1) - (fun θ : ℝ ↦ θ ^ 3 + θ + 11) (-1) = 0) ∧
       ((fun θ : ℝ ↦ 2 * θ + 11) 0 - (fun θ : ℝ ↦ θ ^ 3 + θ + 11) 0 = 0) ∧
       ((fun θ : ℝ ↦ 2 * θ + 11) 1 - (fun θ : ℝ ↦ θ ^ 3 + θ + 11) 1 = 0)) := by
  refine ⟨fun a b hab ↦ by linarith, fun θ hθ ↦ ?_, by norm_num, by norm_num, by norm_num⟩
  have h1 : (θ + 2) * ((θ - 1) ^ 2 + 4) + 1 = θ ^ 3 + θ + 11 := by ring
  have h2 : 0 ≤ (θ + 2) * ((θ - 1) ^ 2 + 4) :=
    mul_nonneg (by linarith [hθ.1]) (add_nonneg (sq_nonneg _) (by norm_num))
  linarith

private lemma foldedMoment_variance_twelve_two_fifths :
    foldedMoment 12 1 (2 / 5) = 271230042 / 162757686 ∧
    foldedVariance 12 (2 / 5) = 2447450402969870 / 2207505362672883 := by
  have hpow12 : (2 / 5 : ℝ) ^ 12 = 4096 / 244140625 := by
    rw [div_pow, show (2 : ℝ) ^ 12 = 4096 by norm_num, show (5 : ℝ) ^ 12 = 244140625 by norm_num]
  have hpow13 : (2 / 5 : ℝ) ^ 13 = 8192 / 1220703125 := by
    rw [pow_succ, hpow12]; norm_num
  have hpow14 : (2 / 5 : ℝ) ^ 14 = 16384 / 6103515625 := by
    rw [pow_succ, hpow13]; norm_num
  have hS0 : foldedSum 12 0 (2 / 5) = 162757686 / 244140625 := by
    rw [foldedSum_zero_eq 12 (by norm_num : (2 / 5 : ℝ) ≠ 1), hpow12]; norm_num
  have hS1 : foldedSum 12 1 (2 / 5) = 271230042 / 244140625 := by
    rw [foldedSum_one_eq 12 (by norm_num : (2 / 5 : ℝ) ≠ 1), hpow12, hpow13]; norm_num
  have hS2 : foldedSum 12 2 (2 / 5) = 632444114 / 244140625 := by
    rw [foldedSum_two_eq 12 (by norm_num : (2 / 5 : ℝ) ≠ 1), hpow12, hpow13, hpow14]; norm_num
  have hI1 : foldedMoment 12 1 (2 / 5) = 271230042 / 162757686 := by
    rw [foldedMoment_def, hS1, hS0]; norm_num
  have hI2 : foldedMoment 12 2 (2 / 5) = 632444114 / 162757686 := by
    rw [foldedMoment_def, hS2, hS0]; norm_num
  exact ⟨hI1, by rw [foldedVariance_def, hI2, hI1]; norm_num⟩

/-- **Refutation of Corollary 4.5 (second sentence) and Theorem 5.2 (`thm:unique`)**: for
`N = 12`, `m_ρ^2 = 2`, and `H(θ) = c_1 e^θ I_12 + c_10 e^{10θ} I_12`, `κ_Schur` is strictly
convex on `ℝ`, `I_1(e^θ)` is strictly increasing, and `F_red'(θ_⋆) = 0`, yet `F_red` has a
second stationary point `θ_2 ∈ (θ_⋆, 0)` with `θ_2 ≠ θ_⋆`. -/
theorem refute_cor_convex_unique_and_thm_unique :
    let c₁₀ : ℝ := (1 / 10) * goldenLockIn⁻¹ ^ 10
    let c₁ : ℝ := (4 * foldedMoment 12 1 goldenLockIn * (719 / 720) - 1) * goldenLockIn⁻¹
    let C : ℤ → Matrix (ZMod 12) (ZMod 12) ℝ := fun s ↦
      if s = 1 then c₁ • (1 : Matrix (ZMod 12) (ZMod 12) ℝ)
      else if s = 10 then c₁₀ • (1 : Matrix (ZMod 12) (ZMod 12) ℝ)
      else 0
    let H : ℝ → Matrix (ZMod 12) (ZMod 12) ℝ := psdExpSum 0 {1, 10} C
    let κ : ℝ → ℝ := fun θ ↦ dihedralSchurCurvature 12 (H θ)
    0 < c₁₀ ∧ 0 < c₁ ∧
    IsDihedralEquivariantMatrix 12 (0 : Matrix (ZMod 12) (ZMod 12) ℝ) ∧
    (∀ s ∈ ({1, 10} : Finset ℤ), (C s).PosSemidef ∧ IsDihedralEquivariantMatrix 12 (C s)) ∧
    dihedralBlockBB 12 (C 1) ≠ 0 ∧
    (∀ θ : ℝ, (dihedralBlockOO 12 (H θ)).PosDef) ∧
    StrictConvexOn ℝ Set.univ κ ∧
    StrictMono (fun θ ↦ foldedMoment 12 1 (Real.exp θ)) ∧
    deriv (reducedFunctional 12 2 κ) thetaStar = 0 ∧
    ∃ θ₂ ∈ Set.Ioo thetaStar 0, deriv (reducedFunctional 12 2 κ) θ₂ = 0 ∧ θ₂ ≠ thetaStar := by
  intro c₁₀ c₁ C H κ
  have hq_pos : 0 < goldenLockIn := goldenLockIn_pos
  have hq_inv_pos : 0 < goldenLockIn⁻¹ := inv_pos.mpr hq_pos
  have hc₁₀ : 0 < c₁₀ := by positivity
  have hI1_lo : 16179 / 10000 < foldedMoment 12 1 goldenLockIn :=
    foldedMoment_twelve_goldenLockIn_bounds.1
  have hc₁ : 0 < c₁ := mul_pos (by linarith) hq_inv_pos
  have hC0_eq : IsDihedralEquivariantMatrix 12 (0 : Matrix (ZMod 12) (ZMod 12) ℝ) := by
    simpa using isDihedralEquivariantMatrix_smul (0 : ℝ) (isDihedralEquivariantMatrix_one 12)
  have hC1_eq : C 1 = c₁ • (1 : Matrix (ZMod 12) (ZMod 12) ℝ) := by simp [C]
  have hC10_eq : C 10 = c₁₀ • (1 : Matrix (ZMod 12) (ZMod 12) ℝ) := by simp [C]
  have hC_spec : ∀ s ∈ ({1, 10} : Finset ℤ),
      (C s).PosSemidef ∧ IsDihedralEquivariantMatrix 12 (C s) := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs10
    · rw [hC1_eq]
      exact ⟨Matrix.PosSemidef.one.smul hc₁.le,
        isDihedralEquivariantMatrix_smul c₁ (isDihedralEquivariantMatrix_one 12)⟩
    · rcases Finset.mem_singleton.mp hs10 with rfl
      rw [hC10_eq]
      exact ⟨Matrix.PosSemidef.one.smul hc₁₀.le,
        isDihedralEquivariantMatrix_smul c₁₀ (isDihedralEquivariantMatrix_one 12)⟩
  have hBB_ne : dihedralBlockBB 12 (C 1) ≠ 0 := by
    intro h0
    have hBO : dihedralBlockBO 12 (C 1) = 0 := by
      rw [hC1_eq]
      exact dihedralBlockBO_eq_zero_of_equivariant
        (isDihedralEquivariantMatrix_smul c₁ (isDihedralEquivariantMatrix_one 12))
    have hcurv := dihedralSchurCurvature_smul_one (by decide : 2 ≤ 12) hc₁
    rw [← hC1_eq, dihedralSchurCurvature_def, schurCurvature_def, schurComplementBlock_def,
      h0, hBO] at hcurv
    simp only [sub_self, Matrix.zero_mul, Matrix.trace_zero, zero_div] at hcurv
    exact hc₁.ne' hcurv.symm
  have hH_eq : ∀ θ : ℝ,
      H θ = (c₁ * Real.exp θ + c₁₀ * Real.exp (10 * θ)) •
        (1 : Matrix (ZMod 12) (ZMod 12) ℝ) := fun θ ↦ by
    simp [H, psdExpSum_def, Finset.sum_pair (by decide : (1 : ℤ) ≠ 10), hC1_eq, hC10_eq,
      add_smul, smul_smul, mul_comm]
  have hOO_pd : ∀ θ : ℝ, (dihedralBlockOO 12 (H θ)).PosDef := fun θ ↦ by
    rw [hH_eq θ]
    exact dihedralBlockOO_posDef_of_posDef
      (Matrix.PosDef.one.smul (add_pos (mul_pos hc₁ (Real.exp_pos θ))
        (mul_pos hc₁₀ (Real.exp_pos (10 * θ)))))
  have hsconv : StrictConvexOn ℝ Set.univ κ :=
    dihedralSchurCurvature_strictConvexOn 12 (by decide : 2 ≤ 12) 0 {1, 10} C
      ⟨Matrix.PosSemidef.zero, hC0_eq⟩ hC_spec hOO_pd ⟨1, by simp, by decide, hBB_ne⟩
  have hκ_eq : ∀ θ : ℝ, κ θ = c₁ * Real.exp θ + c₁₀ * Real.exp (10 * θ) := fun θ ↦ by
    simp only [κ]
    rw [hH_eq θ, dihedralSchurCurvature_smul_one (by decide : 2 ≤ 12)
      (add_pos (mul_pos hc₁ (Real.exp_pos θ)) (mul_pos hc₁₀ (Real.exp_pos (10 * θ))))]
  let g : ℝ → ℝ := fun θ ↦
    (c₁ * Real.exp θ + 10 * c₁₀ * Real.exp (10 * θ) -
      4 * foldedMoment 12 1 (Real.exp θ) * foldedVariance 12 (Real.exp θ)) / 12
  have hd_κ : ∀ θ : ℝ, HasDerivAt κ (c₁ * Real.exp θ + 10 * c₁₀ * Real.exp (10 * θ)) θ := by
    intro θ
    have h10 : HasDerivAt (fun t ↦ c₁₀ * Real.exp (10 * t))
        (10 * c₁₀ * Real.exp (10 * θ)) θ := by
      have hcomp := (Real.hasDerivAt_exp (10 * θ)).comp θ ((hasDerivAt_id θ).const_mul 10)
      have hmul := hcomp.const_mul c₁₀
      refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
      · simp [mul_comm]
      · simp only [mul_one]; ring
    have hadd := ((Real.hasDerivAt_exp θ).const_mul c₁).add h10
    refine hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [hκ_eq t]
  have hderiv_eq : ∀ θ : ℝ, deriv (reducedFunctional 12 2 κ) θ = g θ := fun θ ↦ by
    have hdF := hasDerivAt_reducedFunctional (by decide : 1 ≤ 12) (by norm_num : (2 : ℝ) ≠ 0)
      (hd_κ θ)
    rw [hdF.deriv, deriv_foldedMoment_one_exp (by decide : 1 ≤ 12)]
    simp only [g]; ring
  have hstat : deriv (reducedFunctional 12 2 κ) thetaStar = 0 := by
    rw [hderiv_eq]; simp only [g]
    have h10 : Real.exp (10 * thetaStar) = goldenLockIn ^ 10 := by
      rw [mul_comm, Real.exp_mul, exp_thetaStar_eq]; norm_num
    have hd1_val : foldedVariance 12 goldenLockIn = 719 / 720 := by
      rw [← exp_thetaStar_eq, ← deriv_foldedMoment_one_exp (by decide : 1 ≤ 12)]
      exact deriv_foldedMoment_twelve_at_thetaStar.1
    have hq_ne : goldenLockIn ≠ 0 := hq_pos.ne'
    have hc1_mul : c₁ * goldenLockIn = 4 * foldedMoment 12 1 goldenLockIn * (719 / 720) - 1 := by
      simp only [c₁]; field_simp [hq_ne]
    have hc10_mul : 10 * c₁₀ * goldenLockIn ^ 10 = 1 := by
      simp only [c₁₀]; field_simp [hq_ne]
    rw [exp_thetaStar_eq, h10, hd1_val, hc1_mul, hc10_mul]; ring
  have hq_inv_eq : goldenLockIn⁻¹ = (3 + Real.sqrt 5) / 2 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [inv_eq_iff_eq_inv]; symm; rw [inv_eq_iff_eq_inv]; symm
    rw [goldenLockIn_eq_sub_sqrt_five]
    have hden : 3 - Real.sqrt 5 ≠ 0 := by linarith [sqrt_five_bounds.2]
    field_simp [hden]
    nlinarith [h5]
  have hq_inv10 : goldenLockIn⁻¹ ^ 10 = 17711 - 6765 * goldenLockIn := by
    rw [inv_pow]
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    rw [goldenLockIn_pow_table_twelve.2.2.2.2.2.2.2.2.2.2.1]
    linear_combination -6765 ^ 2 * goldenLockIn_sq_sub_three_mul_add_one
  have hg_lo : g (Real.log (2 / 5)) < 0 := by
    simp only [g]
    have hexp10 : Real.exp (10 * Real.log (2 / 5)) = (2 / 5 : ℝ) ^ 10 := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num)]; norm_num
    rw [Real.exp_log (by norm_num), hexp10,
      foldedMoment_variance_twelve_two_fifths.1, foldedMoment_variance_twelve_two_fifths.2]
    dsimp only [c₁, c₁₀]
    rw [hq_inv10, foldedMoment_twelve_at_goldenLockIn.1.1, hq_inv_eq,
      goldenLockIn_eq_sub_sqrt_five]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
    ring_nf; rw [h5]; linarith
  have hg_hi : 0 < g (Real.log (1 / 2)) := by
    simp only [g]
    have hexp10 : Real.exp (10 * Real.log (1 / 2)) = (1 / 2 : ℝ) ^ 10 := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num)]; norm_num
    rw [Real.exp_log (by norm_num), hexp10,
      foldedMoment_twelve_half_and_third.1.1, foldedMoment_twelve_half_and_third.1.2]
    dsimp only [c₁, c₁₀]
    rw [hq_inv10, foldedMoment_twelve_at_goldenLockIn.1.1, hq_inv_eq,
      goldenLockIn_eq_sub_sqrt_five]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
    ring_nf; rw [h5]; linarith
  have hg_cont : Continuous g := by
    have hS : ∀ k : ℕ, Continuous (fun θ : ℝ ↦ foldedSum 12 k (Real.exp θ)) := fun k ↦ by
      simp only [foldedSum_def]
      refine Finset.induction_on (Finset.Icc 1 12) continuous_zero fun a s has ih ↦ ?_
      simp only [Finset.sum_insert has]
      exact (continuous_const.mul (Real.continuous_exp.pow a)).add ih
    have hM : ∀ k : ℕ, Continuous (fun θ : ℝ ↦ foldedMoment 12 k (Real.exp θ)) := fun k ↦
      (hS k).div (hS 0) fun θ ↦ foldedSum_zero_ne_zero (by decide) (Real.exp_pos θ)
    have hV : Continuous (fun θ : ℝ ↦ foldedVariance 12 (Real.exp θ)) :=
      (hM 2).sub ((hM 1).pow 2)
    exact (((continuous_const.mul Real.continuous_exp).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).sub
      ((continuous_const.mul (hM 1)).mul hV)).div_const 12
  obtain ⟨θ₂, hθ₂_mem, hθ₂_zero⟩ := intermediate_value_Icc
    (Real.log_lt_log (by norm_num) (by norm_num)).le hg_cont.continuousOn ⟨hg_lo.le, hg_hi.le⟩
  have hθ₂_Ioo : θ₂ ∈ Set.Ioo thetaStar 0 :=
    ⟨lt_of_lt_of_le (Real.log_lt_log hq_pos (by linarith [goldenLockIn_bounds.2])) hθ₂_mem.1,
      lt_of_le_of_lt hθ₂_mem.2 (Real.log_neg (by norm_num) (by norm_num))⟩
  exact ⟨hc₁₀, hc₁, hC0_eq, hC_spec, hBB_ne, hOO_pd, hsconv,
    strictMono_foldedMoment_one_exp (by decide : 2 ≤ 12), hstat,
    ⟨θ₂, hθ₂_Ioo, (hderiv_eq θ₂).trans hθ₂_zero, hθ₂_Ioo.1.ne'⟩⟩

/-! ### Group 5: Refutations of Proposition 5.1, Eq. (12), & Appendix G Rationality -/

/-- **Refutation of unrestricted Proposition 5.1 (`prop:phi-stationary`)**: for `N = 12`,
`m_ρ^2 = 2`, and the constant `D_12`-equivariant PSD Hessian `H(θ) = I_12`,
`F_red'(θ_⋆) < 0`. -/
theorem refute_prop_phi_stationary_unconstrained :
    deriv (reducedFunctional 12 2
      (fun θ ↦ dihedralSchurCurvature 12 (psdExpSum 1 ∅ (fun _ ↦ 0) θ))) thetaStar < 0 := by
  have hκ : (fun θ : ℝ ↦ dihedralSchurCurvature 12
      (psdExpSum (1 : Matrix (ZMod 12) (ZMod 12) ℝ) ∅ (fun _ ↦ 0) θ)) = fun _ ↦ 1 := by
    ext θ
    have h1 : psdExpSum (1 : Matrix (ZMod 12) (ZMod 12) ℝ) ∅ (fun _ ↦ 0) θ =
        (1 : ℝ) • (1 : Matrix (ZMod 12) (ZMod 12) ℝ) := by simp [psdExpSum_def]
    rw [h1, dihedralSchurCurvature_smul_one (by decide : 2 ≤ 12) one_pos]
  rw [hκ]
  have hdF := hasDerivAt_reducedFunctional (by decide : 1 ≤ 12) (by norm_num : (2 : ℝ) ≠ 0)
    (hasDerivAt_const thetaStar (1 : ℝ))
  rw [hdF.deriv, exp_thetaStar_eq, deriv_foldedMoment_twelve_at_thetaStar.1]
  have hI1 : 0 < foldedMoment 12 1 goldenLockIn :=
    foldedMoment_one_pos (by decide) goldenLockIn_pos
  linarith

/-- **Refutation of Proposition 5.1 (`prop:phi-stationary`) under strict convexity**:
for `N = 12`, `m_ρ^2 = 2`, and `H(θ) = e^θ I_12`, `H(θ)` satisfies `D_12`-equivariance, PSD,
strict positivity on the collective block, and strict convexity of `κ_Schur(θ)` on `ℝ`, yet
`F_red'(θ_⋆) < 0`. -/
theorem refute_prop_phi_stationary_strict_convex :
    let H : ℝ → Matrix (ZMod 12) (ZMod 12) ℝ := psdExpSum 0 {1} (fun _ ↦ 1)
    IsDihedralEquivariantMatrix 12 (1 : Matrix (ZMod 12) (ZMod 12) ℝ) ∧
    (1 : Matrix (ZMod 12) (ZMod 12) ℝ).PosSemidef ∧
    (∀ θ : ℝ, (dihedralBlockOO 12 (H θ)).PosDef) ∧
    StrictConvexOn ℝ Set.univ (fun θ ↦ dihedralSchurCurvature 12 (H θ)) ∧
    deriv (reducedFunctional 12 2 (fun θ ↦ dihedralSchurCurvature 12 (H θ))) thetaStar < 0 := by
  intro H
  obtain ⟨hEq, hPSD, hcurv, _, _, hOO, hsconv, _⟩ := refute_thm_lockin_exp
  have hκ : (fun θ ↦ dihedralSchurCurvature 12 (H θ)) = Real.exp := funext hcurv
  have hF_deriv :
      deriv (reducedFunctional 12 2 (fun θ ↦ dihedralSchurCurvature 12 (H θ))) thetaStar =
        (goldenLockIn - 4 * foldedMoment 12 1 goldenLockIn * (719 / 720)) / 12 := by
    rw [hκ]
    have hdF := hasDerivAt_reducedFunctional (by decide : 1 ≤ 12) (by norm_num : (2 : ℝ) ≠ 0)
      (Real.hasDerivAt_exp thetaStar)
    rw [hdF.deriv, exp_thetaStar_eq, deriv_foldedMoment_twelve_at_thetaStar.1]; norm_num
  have hneg :
      deriv (reducedFunctional 12 2 (fun θ ↦ dihedralSchurCurvature 12 (H θ))) thetaStar < 0 := by
    rw [hF_deriv]
    have hq_hi := goldenLockIn_bounds.2
    have hI1_lo := foldedMoment_twelve_goldenLockIn_bounds.1
    linarith
  exact ⟨hEq, hPSD, hOO, hsconv, hneg⟩

/-- **Refutation of the printed Eq. (12) (`eq:AB-identity`) identity
(`B Λ(12) + 2A - 2B = 4`)**: when `B ≠ 0` and `B Λ(12) + 2A - 2B = 4`, `F_red'(θ_⋆) ≠ 0` under
`κ(θ) = quadraticFoldedLaw 12 A B (e^θ)`. -/
theorem refute_printed_AB_identity {A B : ℝ}
    (hAB : B * threeCycleLambda 12 + 2 * A - 2 * B = 4) (hB : B ≠ 0) :
    deriv (reducedFunctional 12 2 (fun t ↦ quadraticFoldedLaw 12 A B (Real.exp t))) thetaStar ≠
      0 := by
  have hdκ := hasDerivAt_quadraticFoldedLaw_twelve_exp A B
  have hdF := hasDerivAt_reducedFunctional (by decide : 1 ≤ 12) (by norm_num : (2 : ℝ) ≠ 0) hdκ
  have hsub : 2 * A - 2 * B - 4 = -(B * threeCycleLambda 12) := by linarith
  have hval : deriv (reducedFunctional 12 2
      (fun t ↦ quadraticFoldedLaw 12 A B (Real.exp t))) thetaStar =
      (B * threeCycleLambda 12 * (1 - foldedMoment 12 1 goldenLockIn)) *
        deriv (fun t ↦ foldedMoment 12 1 (Real.exp t)) thetaStar / 12 := by
    rw [hdF.deriv, exp_thetaStar_eq]
    calc
      ((B * threeCycleLambda 12 + (2 * A - 2 * B) * foldedMoment 12 1 goldenLockIn) *
          deriv (fun t ↦ foldedMoment 12 1 (Real.exp t)) thetaStar -
        8 / 2 * foldedMoment 12 1 goldenLockIn *
          deriv (fun t ↦ foldedMoment 12 1 (Real.exp t)) thetaStar) / 12
        = (B * threeCycleLambda 12 + (2 * A - 2 * B - 4) * foldedMoment 12 1 goldenLockIn) *
            deriv (fun t ↦ foldedMoment 12 1 (Real.exp t)) thetaStar / 12 := by ring
      _ = (B * threeCycleLambda 12 * (1 - foldedMoment 12 1 goldenLockIn)) *
            deriv (fun t ↦ foldedMoment 12 1 (Real.exp t)) thetaStar / 12 := by
          rw [hsub]; ring
  rw [hval]
  have hL_ne : threeCycleLambda 12 ≠ 0 := by linarith [threeCycleLambda_twelve_bounds.1]
  have hI1_ne : 1 - foldedMoment 12 1 goldenLockIn ≠ 0 := by
    linarith [foldedMoment_twelve_goldenLockIn_bounds.1]
  have hder_ne : deriv (fun t ↦ foldedMoment 12 1 (Real.exp t)) thetaStar ≠ 0 := by
    rw [deriv_foldedMoment_twelve_at_thetaStar.1]; norm_num
  have h12 : (12 : ℝ) ≠ 0 := by norm_num
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hB hL_ne) hI1_ne) hder_ne)
    h12

/-- **Non-vacuous counterexample witnessing the refutation of printed Eq. (12)**
(`eq:AB-identity`): `B = 1` and `A = (6 - Λ(12)) / 2` satisfy `B ≠ 0` and
`B Λ(12) + 2A - 2B = 4`, yet `F_red'(θ_⋆) ≠ 0`. -/
theorem exists_printed_AB_identity_counterexample :
    ∃ A B : ℝ,
      B ≠ 0 ∧ B * threeCycleLambda 12 + 2 * A - 2 * B = 4 ∧
      deriv (reducedFunctional 12 2 (fun t ↦ quadraticFoldedLaw 12 A B (Real.exp t))) thetaStar ≠
        0 := by
  refine ⟨(6 - threeCycleLambda 12) / 2, 1, one_ne_zero, by ring, ?_⟩
  exact refute_printed_AB_identity (by ring) one_ne_zero

/-- **Refutation of the Appendix G (`app:AB-constants`) rational `(A, B)` lock-in claim**
(`main.tex:1015, 1018–1022`): if `A, B : ℚ` satisfy the exact stationarity condition
`B Λ(12) + (2A - 2B - 4) I_1(q_⋆) = 0`, irrationality of `√5` forces `B = 0` and `A = 2`. -/
theorem rational_AB_stationarity_forces_B_zero (A B : ℚ)
    (hstat : (B : ℝ) * threeCycleLambda 12 +
      (2 * (A : ℝ) - 2 * (B : ℝ) - 4) * foldedMoment 12 1 goldenLockIn = 0) :
    B = 0 ∧ A = 2 := by
  rw [threeCycleLambda_twelve_eq.1, foldedMoment_twelve_at_goldenLockIn.1.1] at hstat
  let x : ℚ := 13 * B + (13 / 2) * (2 * A - 2 * B - 4)
  let y : ℚ := -(2425 / 719) * B - (131 / 60) * (2 * A - 2 * B - 4)
  have hxy : (x : ℝ) + (y : ℝ) * Real.sqrt 5 = 0 := by
    simp only [x, y]; push_cast; linarith
  have hy : y = 0 := by
    by_contra hy0
    have hrat : Real.sqrt 5 = ((-x / y : ℚ) : ℝ) := by
      push_cast; rw [eq_div_iff (Rat.cast_ne_zero.mpr hy0)]; linarith
    exact irrational_sqrt_five ⟨-x / y, hrat.symm⟩
  have hx : x = 0 := by
    rw [hy, Rat.cast_zero, zero_mul, add_zero] at hxy
    exact Rat.cast_eq_zero.mp hxy
  have hA : A = 2 := by
    have hx' : 13 * (A - 2) = 0 := by dsimp [x] at hx; linarith
    linarith
  have hB : B = 0 := by
    have hy' : (21439 / 21570 : ℚ) * B = 0 := by dsimp [y] at hy; rw [hA] at hy; linarith
    linarith
  exact ⟨hB, hA⟩

/-! ### Group 6: Case-1 Algebraic Typo in Printed Eq. (17) (`eq:S3-closed`, `main.tex:592, 750`) -/

/-- **Counterexample to printed Eq. (17) (`eq:S3-closed`, `main.tex:592, 750`)**: at `N = 2`
and `q = 1 / 2` (`2 ≤ N`, `q ∈ (0, 1)`), `S_3(1/2) = 5/2`, whereas the printed closed-form
expression (with `-1` and `-N` in place of `-4` and `-3N + 1`) evaluates to `4`. -/
theorem counterexample_printed_foldedSum_three_eq :
    foldedSum 2 3 (1 / 2) = 5 / 2 ∧
    (1 / 2 : ℝ) * (1 + 4 * (1 / 2) + (1 / 2) ^ 2 - ((2 : ℝ) + 1) ^ 3 * (1 / 2) ^ 2 +
      (3 * (2 : ℝ) ^ 3 + 6 * (2 : ℝ) ^ 2 - 1) * (1 / 2) ^ (2 + 1) -
      (3 * (2 : ℝ) ^ 3 + 3 * (2 : ℝ) ^ 2 - (2 : ℝ)) * (1 / 2) ^ (2 + 2) +
      (2 : ℝ) ^ 3 * (1 / 2) ^ (2 + 3)) / (1 - 1 / 2) ^ 4 = 4 ∧
    foldedSum 2 3 (1 / 2) ≠
      (1 / 2 : ℝ) * (1 + 4 * (1 / 2) + (1 / 2) ^ 2 - ((2 : ℝ) + 1) ^ 3 * (1 / 2) ^ 2 +
        (3 * (2 : ℝ) ^ 3 + 6 * (2 : ℝ) ^ 2 - 1) * (1 / 2) ^ (2 + 1) -
        (3 * (2 : ℝ) ^ 3 + 3 * (2 : ℝ) ^ 2 - (2 : ℝ)) * (1 / 2) ^ (2 + 2) +
        (2 : ℝ) ^ 3 * (1 / 2) ^ (2 + 3)) / (1 - 1 / 2) ^ 4 := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hS : foldedSum 2 3 (1 / 2) = 5 / 2 := by
    simp only [foldedSum_def, hIcc, Finset.mem_singleton, Nat.reduceEqDiff,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    norm_num
  have hP : (1 / 2 : ℝ) * (1 + 4 * (1 / 2) + (1 / 2) ^ 2 - ((2 : ℝ) + 1) ^ 3 * (1 / 2) ^ 2 +
      (3 * (2 : ℝ) ^ 3 + 6 * (2 : ℝ) ^ 2 - 1) * (1 / 2) ^ (2 + 1) -
      (3 * (2 : ℝ) ^ 3 + 3 * (2 : ℝ) ^ 2 - (2 : ℝ)) * (1 / 2) ^ (2 + 2) +
      (2 : ℝ) ^ 3 * (1 / 2) ^ (2 + 3)) / (1 - 1 / 2) ^ 4 = 4 := by
    norm_num
  exact ⟨hS, hP, by rw [hS, hP]; norm_num⟩

/-- **Counterexample to printed Eq. (17) (`eq:S3-closed`) at `N = 12, q = 1 / 2`**
(`main.tex:750`): under the paper's canonical `N = 12` setting and `q = 1 / 2 ∈ (0, 1)`, `S_3(1/2)`
disagrees with the printed closed-form expression. -/
theorem counterexample_printed_foldedSum_three_eq_twelve :
    foldedSum 12 3 (1 / 2) ≠
      (1 / 2 : ℝ) * (1 + 4 * (1 / 2) + (1 / 2) ^ 2 - ((12 : ℝ) + 1) ^ 3 * (1 / 2) ^ 12 +
        (3 * (12 : ℝ) ^ 3 + 6 * (12 : ℝ) ^ 2 - 1) * (1 / 2) ^ (12 + 1) -
        (3 * (12 : ℝ) ^ 3 + 3 * (12 : ℝ) ^ 2 - (12 : ℝ)) * (1 / 2) ^ (12 + 2) +
        (12 : ℝ) ^ 3 * (1 / 2) ^ (12 + 3)) / (1 - 1 / 2) ^ 4 := by
  rw [foldedSum_three_eq 12 (by norm_num)]
  norm_num

/-- **Verification of Table 2 polynomial residuals (`tab:numcheck`, `main.tex:954–956`)**: exact
evaluation of `q^2 - 3q + 1` at `q = 0.38` (`+0.0044 ≠ +0.003`) and `q = 0.40`
(`-0.04 ≠ -0.004`). -/
theorem table_two_polynomial_residual_eval :
    ((38 / 100 : ℝ) ^ 2 - 3 * (38 / 100) + 1 = 44 / 10000 ∧ (44 / 10000 : ℝ) ≠ 3 / 1000) ∧
    ((40 / 100 : ℝ) ^ 2 - 3 * (40 / 100) + 1 = -400 / 10000 ∧ (-400 / 10000 : ℝ) ≠ -4 / 1000) := by
  norm_num

end Papers.arxiv_2510_20845
