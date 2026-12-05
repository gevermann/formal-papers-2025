module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Francesco Dell'Accio,
   Wolfgang Erb, Federico Nudo, "Bivariate polynomial histopolation techniques on Padua, Fekete
   and Leja triangles", arXiv:2506.03025, https://arxiv.org/abs/2506.03025v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03025.Histopolation
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Histopolation-Regression, Constrained Least Squares, and Operator Norm Bounds

Formalization of the constrained least-squares histopolation-regression method, KKT linear
system, projector property, Lebesgue-type approximation inequality, QR direct elimination, and
operator-norm bound from Sections 2.2 and 2.3 of Ludovico Bruni Bruno, Francesco Dell'Accio,
Wolfgang Erb, and Federico Nudo, *Bivariate polynomial histopolation techniques on Padua, Fekete
and Leja triangles* (`arXiv:2506.03025v1`).

## Main declarations

* `collocationMatrix`: rectangular collocation matrix `[μ_i(p_j)]` (`\eqref{eq:rectVanderm}`).
* `kktBlockMatrix`, `kktBlockMatrix_isUnit_det`, `kktCoeff_minimizes_norm_sq`,
  `kktCoeff_unique_minimizer`: well-posedness of the KKT saddle-point system
  (`\eqref{LagrangeMultmethod}`) and equivalence to the constrained least-squares problem
  (`\eqref{LSProblem}`).
* `collocationMatrix_surjective_of_isUnisolvent`, `collocationMatrix_injective_of_isUnisolvent`:
  full-rank guarantees from exact histopolation unisolvence on subsets of `𝒯_N`.
* `histopolationRegressionPolyOp`, `histopolationRegressionCLM`,
  `histopolationRegressionCLM_idemp`, `lebesgue_inequality_of_projector`,
  `exists_best_poly_approx`, `exists_best_poly_histopolationRegressionCLM_lebesgue_inequality`:
  histopolation-regression projector (`\eqref{operatorPhat}`), idempotence (`\eqref{cind2}`), and
  Lebesgue inequality with attained best approximation (`\eqref{eq:lebesguelikeinequality}`).
* `exists_qr_of_isUnit`, `kktCoeff_eq_direct_elimination`: QR factorization and direct elimination
  formulas (`\eqref{a1eq}`, `\eqref{a2eq}`).
* `matrixOneNorm`, `histopolationRegressionCLM_norm_le`, `histopolationRegressionCLM_norm_le_sharp`,
  `histopolationRegressionCLM_norm_le_of_le_add`:
  matrix `1`-norm operator bounds (`Proposition \ref{Thm:EstimateOfNorm}`, `\eqref{eq:BoundThm}`)
  with `N` (and `N - M`) replacing `D` in general and the literal `D`-formula when `N ≤ D + M`,
  plus `b_norm_one_gt_D_example` refuting `‖b(f)‖_1 ≤ D ‖f‖_∞` when `D < N`.

## Source correspondence

* `paper.tex` (`arXiv:2506.03025v1`):
  * Eq. `\eqref{eq:rectVanderm}`, `\eqref{LSProblem}`, `\eqref{LagrangeMultmethod}`:
    `collocationMatrix`, `kktBlockMatrix`, `kktCoeff_unique_minimizer`.
  * Eq. `\eqref{operatorPhat}`, `\eqref{cind2}`, `\eqref{eq:lebesguelikeinequality}`:
    `histopolationRegressionPolyOp`, `histopolationRegressionCLM_idemp`,
    `lebesgue_inequality_of_projector`,
    `exists_best_poly_histopolationRegressionCLM_lebesgue_inequality`.
  * Eq. `\eqref{a1eq}`, `\eqref{a2eq}`: `kktCoeff_eq_direct_elimination`.
  * Proposition `\ref{Thm:EstimateOfNorm}` (`\eqref{eq:BoundThm}`):
    `histopolationRegressionCLM_norm_le`, `histopolationRegressionCLM_norm_le_sharp`,
    `histopolationRegressionCLM_norm_le_of_le_add`.

## Formalization Notes

* In the proof of Proposition `\ref{Thm:EstimateOfNorm}` (`paper.tex:632`), `‖b(f)‖_1` is written
  as `∑_{i=1}^D |μ_i(f)| ≤ D ‖f‖_∞` even though `b(f) ∈ ℝ^N` (`paper.tex:387`), so for `f ≡ 1`
  and `D < N` one has `‖b(1)‖_1 = N > D` (`b_norm_one_gt_D_example`), and for `N > D + M` the
  operator norm `‖Π̂_d‖_op` itself can strictly exceed the literal `D`-formula `ζ_d(D) + η_d(D)`
  (`histopolationRegressionCLM_norm_gt_literal_D` in `Benchmarks.lean`). Replacing `D` by `N` (or
  `N - M` for injective `tSub`) in `η_d` (`paper.tex:577`) yields the verified bounds
  `histopolationRegressionCLM_norm_le` and `histopolationRegressionCLM_norm_le_sharp`, while for
  `N ≤ D + M` the literal `D`-formula holds (`histopolationRegressionCLM_norm_le_of_le_add`).
-/

public section

namespace Papers.arxiv_2506_03025

open MeasureTheory Set
open scoped BigOperators Matrix

/-! ### 1. Rectangular Collocation Matrices, KKT System, and Constrained Least Squares -/

/-- Rectangular collocation matrix `W_{i,j} = μ_i(p_j)` for `N` triangles `t` and `D`
polynomials `p`. -/
@[expose] noncomputable def collocationMatrix {N D : ℕ} (p : Fin D → MvPolynomial (Fin 2) ℝ)
    (t : Fin N → Tri2) : Matrix (Fin N) (Fin D) ℝ :=
  Matrix.of fun i j ↦ triangleAvg (t i) (evalVec2 (p j))

theorem collocationMatrix_def {N D : ℕ} (p : Fin D → MvPolynomial (Fin 2) ℝ)
    (t : Fin N → Tri2) :
    collocationMatrix p t = Matrix.of fun i j ↦ triangleAvg (t i) (evalVec2 (p j)) :=
  rfl

@[simp, grind =]
theorem collocationMatrix_apply {N D : ℕ} (p : Fin D → MvPolynomial (Fin 2) ℝ)
    (t : Fin N → Tri2) (i : Fin N) (j : Fin D) :
    collocationMatrix p t i j = triangleAvg (t i) (evalVec2 (p j)) :=
  rfl

theorem collocationMatrix_mulVec_eq {N D : ℕ} (p : Fin D → MvPolynomial (Fin 2) ℝ)
    (t : Fin N → Tri2) (a : Fin D → ℝ) (i : Fin N) :
    (collocationMatrix p t *ᵥ a) i =
      triangleAvg (t i) (evalVec2 (∑ j : Fin D, a j • p j)) := by
  rw [Matrix.mulVec, dotProduct]
  have heq : (fun j : Fin D ↦ triangleAvg (t i) (evalVec2 (p j)) * a j) =
      fun j : Fin D ↦ histopolationFunctional (t i) (a j • p j) := by
    ext j; rw [map_smul, smul_eq_mul, histopolationFunctional_apply, mul_comm]
  rw [show (∑ j : Fin D, collocationMatrix p t i j * a j) =
      ∑ j : Fin D, histopolationFunctional (t i) (a j • p j) from by
        simp only [collocationMatrix_apply, ← heq]]
  rw [← map_sum, histopolationFunctional_apply]

/-- KKT saddle-point block matrix `[[2 Wᵀ W, Cᵀ], [C, 0]]`. -/
@[expose] def kktBlockMatrix {ι κ δ : Type*} [Fintype ι]
    (W : Matrix ι δ ℝ) (C : Matrix κ δ ℝ) : Matrix (δ ⊕ κ) (δ ⊕ κ) ℝ :=
  Matrix.fromBlocks (2 • (Wᵀ * W)) Cᵀ C 0

theorem kktBlockMatrix_def {ι κ δ : Type*} [Fintype ι]
    (W : Matrix ι δ ℝ) (C : Matrix κ δ ℝ) :
    kktBlockMatrix W C = Matrix.fromBlocks (2 • (Wᵀ * W)) Cᵀ C 0 :=
  rfl

private lemma dotProduct_self_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    ext i
    have hsum : ∑ j : ι, v j ^ 2 = 0 := by simpa [dotProduct, sq] using hv
    have hi : v i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (v j)).mp hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro rfl; simp

private lemma mulVec_dotProduct {ι δ : Type*} [Fintype ι] [Fintype δ]
    (M : Matrix ι δ ℝ) (v : δ → ℝ) (w : ι → ℝ) :
    (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Mᵀ *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- When `W` has injective `mulVec` (full column rank) and `C` has surjective `mulVec` (full row
rank), the KKT block matrix `kktBlockMatrix W C` has injective `mulVec`. -/
theorem kktBlockMatrix_injective {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    {W : Matrix ι δ ℝ} {C : Matrix κ δ ℝ}
    (hW : Function.Injective W.mulVec) (hC : Function.Surjective C.mulVec) :
    Function.Injective (kktBlockMatrix W C).mulVec := by
  change Function.Injective (kktBlockMatrix W C).mulVecLin
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hx' : kktBlockMatrix W C *ᵥ x = 0 := hx
  let a : δ → ℝ := x ∘ Sum.inl
  let z : κ → ℝ := x ∘ Sum.inr
  have hx_eq : x = Sum.elim a z := by ext (i | i) <;> rfl
  rw [hx_eq, kktBlockMatrix_def, Matrix.fromBlocks_mulVec] at hx'
  have ha_eq : (2 • (Wᵀ * W)) *ᵥ a + Cᵀ *ᵥ z = 0 := congrArg (· ∘ Sum.inl) hx'
  have hc_eq : C *ᵥ a + 0 *ᵥ z = 0 := congrArg (· ∘ Sum.inr) hx'
  rw [Matrix.zero_mulVec, add_zero] at hc_eq
  have hdot : a ⬝ᵥ ((2 • (Wᵀ * W)) *ᵥ a + Cᵀ *ᵥ z) = 0 := by rw [ha_eq, dotProduct_zero]
  have hquad : 2 * ((W *ᵥ a) ⬝ᵥ (W *ᵥ a)) = 0 := by
    calc
      2 * ((W *ᵥ a) ⬝ᵥ (W *ᵥ a))
          = a ⬝ᵥ ((2 • (Wᵀ * W)) *ᵥ a) + (C *ᵥ a) ⬝ᵥ z := by
            rw [hc_eq, zero_dotProduct, add_zero, Matrix.smul_mulVec, dotProduct_smul,
              nsmul_eq_mul, Nat.cast_ofNat, ← Matrix.mulVec_mulVec, mulVec_dotProduct]
      _ = a ⬝ᵥ ((2 • (Wᵀ * W)) *ᵥ a + Cᵀ *ᵥ z) := by
            rw [dotProduct_add, mulVec_dotProduct]
      _ = 0 := hdot
  have hWa : W *ᵥ a = 0 := (dotProduct_self_eq_zero_iff (W *ᵥ a)).mp (by linarith)
  have ha0 : a = 0 := hW (by simpa using hWa)
  have hCz : Cᵀ *ᵥ z = 0 := by simpa [ha0] using ha_eq
  have hz0 : z = 0 := by
    obtain ⟨u, hu⟩ := hC z
    have hzz : z ⬝ᵥ z = 0 := by
      calc
        z ⬝ᵥ z = (C *ᵥ u) ⬝ᵥ z := by rw [hu]
        _ = u ⬝ᵥ (Cᵀ *ᵥ z) := mulVec_dotProduct C u z
        _ = 0 := by rw [hCz, dotProduct_zero]
    exact (dotProduct_self_eq_zero_iff z).mp hzz
  rw [hx_eq, ha0, hz0]; ext (i | i) <;> rfl

/-- Invertibility (`IsUnit det`) of the KKT block matrix under full column rank of `W` and full
row rank of `C`. -/
theorem kktBlockMatrix_isUnit_det {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] [DecidableEq δ]
    {W : Matrix ι δ ℝ} {C : Matrix κ δ ℝ}
    (hW : Function.Injective W.mulVec) (hC : Function.Surjective C.mulVec) :
    IsUnit (kktBlockMatrix W C).det := by
  have hinj : Function.Injective (kktBlockMatrix W C).mulVecLin :=
    kktBlockMatrix_injective hW hC
  have hbij : Function.Bijective (kktBlockMatrix W C).mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e := LinearEquiv.ofBijective (kktBlockMatrix W C).mulVecLin hbij
  let Kinv := LinearMap.toMatrix' e.symm.toLinearMap
  have hKinv : Kinv.mulVecLin = e.symm.toLinearMap := Matrix.toLin'_toMatrix' _
  have hmul : Kinv * kktBlockMatrix W C = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
    change (Kinv * kktBlockMatrix W C) *ᵥ v = (1 : Matrix (δ ⊕ κ) (δ ⊕ κ) ℝ) *ᵥ v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    change Kinv.mulVecLin ((kktBlockMatrix W C).mulVecLin v) = v
    rw [hKinv]
    exact e.symm_apply_apply v
  exact isUnit_iff_exists_inv.mpr
    ⟨Kinv.det, by rw [mul_comm, ← Matrix.det_mul, hmul, Matrix.det_one]⟩

/-- Unique solution `(a, z)` to the KKT linear system. -/
@[expose] noncomputable def kktSol {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] [DecidableEq δ] (W : Matrix ι δ ℝ) (C : Matrix κ δ ℝ)
    (b : ι → ℝ) (d : κ → ℝ) : δ ⊕ κ → ℝ :=
  (kktBlockMatrix W C)⁻¹ *ᵥ Sum.elim (2 • (Wᵀ *ᵥ b)) d

/-- Optimal polynomial coefficient vector `a` from the KKT saddle-point system. -/
@[expose] noncomputable def kktCoeff {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] [DecidableEq δ] (W : Matrix ι δ ℝ) (C : Matrix κ δ ℝ)
    (b : ι → ℝ) (d : κ → ℝ) : δ → ℝ :=
  kktSol W C b d ∘ Sum.inl

/-- Lagrange multiplier vector `z` from the KKT saddle-point system. -/
@[expose] noncomputable def kktMultiplier {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] [DecidableEq δ] (W : Matrix ι δ ℝ) (C : Matrix κ δ ℝ)
    (b : ι → ℝ) (d : κ → ℝ) : κ → ℝ :=
  kktSol W C b d ∘ Sum.inr

theorem kktSol_mulVec {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] [DecidableEq δ]
    {W : Matrix ι δ ℝ} {C : Matrix κ δ ℝ} (hW : Function.Injective W.mulVec)
    (hC : Function.Surjective C.mulVec) (b : ι → ℝ) (d : κ → ℝ) :
    kktBlockMatrix W C *ᵥ kktSol W C b d = Sum.elim (2 • (Wᵀ *ᵥ b)) d := by
  rw [kktSol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (kktBlockMatrix_isUnit_det hW hC),
    Matrix.one_mulVec]

theorem kktCoeff_stationarity {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] [DecidableEq δ]
    {W : Matrix ι δ ℝ} {C : Matrix κ δ ℝ} (hW : Function.Injective W.mulVec)
    (hC : Function.Surjective C.mulVec) (b : ι → ℝ) (d : κ → ℝ) :
    (2 • (Wᵀ * W)) *ᵥ kktCoeff W C b d + Cᵀ *ᵥ kktMultiplier W C b d = 2 • (Wᵀ *ᵥ b) := by
  have h := congrArg (· ∘ Sum.inl) (kktSol_mulVec hW hC b d)
  have hsol : kktSol W C b d = Sum.elim (kktCoeff W C b d) (kktMultiplier W C b d) := by
    ext (i | i) <;> rfl
  rw [hsol, kktBlockMatrix_def, Matrix.fromBlocks_mulVec] at h
  exact h

theorem kktCoeff_constraint {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] [DecidableEq δ]
    {W : Matrix ι δ ℝ} {C : Matrix κ δ ℝ} (hW : Function.Injective W.mulVec)
    (hC : Function.Surjective C.mulVec) (b : ι → ℝ) (d : κ → ℝ) :
    C *ᵥ kktCoeff W C b d = d := by
  have h := congrArg (· ∘ Sum.inr) (kktSol_mulVec hW hC b d)
  have hsol : kktSol W C b d = Sum.elim (kktCoeff W C b d) (kktMultiplier W C b d) := by
    ext (i | i) <;> rfl
  rw [hsol, kktBlockMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero] at h
  exact h

theorem kktCoeff_add {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] [DecidableEq δ] {W : Matrix ι δ ℝ} {C : Matrix κ δ ℝ}
    (b₁ b₂ : ι → ℝ) (d₁ d₂ : κ → ℝ) :
    kktCoeff W C (b₁ + b₂) (d₁ + d₂) = kktCoeff W C b₁ d₁ + kktCoeff W C b₂ d₂ := by
  ext i
  dsimp [kktCoeff, kktSol]
  have hsum : Sum.elim (2 • (Wᵀ *ᵥ (b₁ + b₂))) (d₁ + d₂) =
      Sum.elim (2 • (Wᵀ *ᵥ b₁)) d₁ + Sum.elim (2 • (Wᵀ *ᵥ b₂)) d₂ := by
    ext (j | j) <;> simp [Matrix.mulVec_add, smul_add]
  rw [hsum, Matrix.mulVec_add]; rfl

theorem kktCoeff_smul {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] [DecidableEq δ] {W : Matrix ι δ ℝ} {C : Matrix κ δ ℝ}
    (c : ℝ) (b : ι → ℝ) (d : κ → ℝ) :
    kktCoeff W C (c • b) (c • d) = c • kktCoeff W C b d := by
  ext i
  dsimp [kktCoeff, kktSol]
  have hsmul : Sum.elim (2 • (Wᵀ *ᵥ (c • b))) (c • d) =
      c • Sum.elim (2 • (Wᵀ *ᵥ b)) d := by
    ext (j | j) <;> simp [Matrix.mulVec_smul]
  rw [hsmul, Matrix.mulVec_smul]; rfl

/-- Exact Pythagoras identity for constrained least squares: every feasible `a'` with
`C *ᵥ a' = d` satisfies `∑ (W a' - b)_i² = ∑ (W a - b)_i² + ∑ (W (a' - a))_i²`. -/
theorem kktCoeff_pythagoras {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] [DecidableEq δ]
    {W : Matrix ι δ ℝ} {C : Matrix κ δ ℝ} (hW : Function.Injective W.mulVec)
    (hC : Function.Surjective C.mulVec) (b : ι → ℝ) (d : κ → ℝ) {a' : δ → ℝ}
    (ha' : C *ᵥ a' = d) :
    ∑ i : ι, (W *ᵥ a' - b) i ^ 2 =
      ∑ i : ι, (W *ᵥ kktCoeff W C b d - b) i ^ 2 +
        ∑ i : ι, (W *ᵥ (a' - kktCoeff W C b d)) i ^ 2 := by
  set a := kktCoeff W C b d
  set z := kktMultiplier W C b d
  set u := a' - a
  have hCu : C *ᵥ u = 0 := by
    rw [show u = a' - a from rfl, Matrix.mulVec_sub, ha', kktCoeff_constraint hW hC b d, sub_self]
  have hstat := kktCoeff_stationarity hW hC b d
  have hcross : 2 * ((W *ᵥ a - b) ⬝ᵥ (W *ᵥ u)) = 0 := by
    calc
      2 * ((W *ᵥ a - b) ⬝ᵥ (W *ᵥ u))
          = 2 * (u ⬝ᵥ (Wᵀ *ᵥ (W *ᵥ a - b))) := by
            rw [dotProduct_comm (W *ᵥ a - b) (W *ᵥ u), mulVec_dotProduct]
      _ = u ⬝ᵥ (2 • (Wᵀ *ᵥ (W *ᵥ a - b))) := by
            rw [dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]
      _ = u ⬝ᵥ ((2 • (Wᵀ * W)) *ᵥ a - 2 • (Wᵀ *ᵥ b)) := by
            rw [Matrix.mulVec_sub, Matrix.smul_mulVec, Matrix.mulVec_mulVec, smul_sub]
      _ = u ⬝ᵥ (-(Cᵀ *ᵥ z)) := by
            rw [show (2 • (Wᵀ * W)) *ᵥ a - 2 • (Wᵀ *ᵥ b) = -(Cᵀ *ᵥ z) by rw [← hstat]; abel]
      _ = -((C *ᵥ u) ⬝ᵥ z) := by rw [dotProduct_neg, mulVec_dotProduct]
      _ = 0 := by rw [hCu, zero_dotProduct, neg_zero]
  have hsq : ∀ i : ι, (W *ᵥ a' - b) i ^ 2 =
      (W *ᵥ a - b) i ^ 2 + 2 * ((W *ᵥ a - b) i * (W *ᵥ u) i) + (W *ᵥ u) i ^ 2 := fun i ↦ by
    have hi : (W *ᵥ a' - b) i = (W *ᵥ a - b) i + (W *ᵥ u) i := by
      simp only [u, Matrix.mulVec_sub, Pi.sub_apply]; ring
    rw [hi]; ring
  simp_rw [hsq, Finset.sum_add_distrib]
  have hcross' : ∑ i : ι, 2 * ((W *ᵥ a - b) i * (W *ᵥ u) i) = 0 := by
    rw [← Finset.mul_sum]; exact hcross
  rw [hcross', add_zero]

/-- Constrained least-squares minimality: `kktCoeff W C b d` uniquely minimizes
`∑ i, (W *ᵥ a' - b) i ^ 2` among all `a'` satisfying `C *ᵥ a' = d`. -/
theorem kktCoeff_minimizes_norm_sq {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] [DecidableEq δ]
    {W : Matrix ι δ ℝ} {C : Matrix κ δ ℝ} (hW : Function.Injective W.mulVec)
    (hC : Function.Surjective C.mulVec) (b : ι → ℝ) (d : κ → ℝ) {a' : δ → ℝ}
    (ha' : C *ᵥ a' = d) :
    ∑ i : ι, (W *ᵥ kktCoeff W C b d - b) i ^ 2 ≤ ∑ i : ι, (W *ᵥ a' - b) i ^ 2 := by
  rw [kktCoeff_pythagoras hW hC b d ha']
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem kktCoeff_unique_minimizer {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] [DecidableEq δ]
    {W : Matrix ι δ ℝ} {C : Matrix κ δ ℝ} (hW : Function.Injective W.mulVec)
    (hC : Function.Surjective C.mulVec) (b : ι → ℝ) (d : κ → ℝ) {a' : δ → ℝ}
    (ha' : C *ᵥ a' = d)
    (hmin : ∑ i : ι, (W *ᵥ a' - b) i ^ 2 ≤
      ∑ i : ι, (W *ᵥ kktCoeff W C b d - b) i ^ 2) :
    a' = kktCoeff W C b d := by
  have hpy := kktCoeff_pythagoras hW hC b d ha'
  have h0 : ∑ i : ι, (W *ᵥ (a' - kktCoeff W C b d)) i ^ 2 = 0 := by
    have hnn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      sq_nonneg ((W *ᵥ (a' - kktCoeff W C b d)) i)
    linarith
  have hWu : W *ᵥ (a' - kktCoeff W C b d) = 0 :=
    (dotProduct_self_eq_zero_iff _).mp (by simpa [dotProduct, sq] using h0)
  have hu : a' - kktCoeff W C b d = 0 := hW (by simpa using hWu)
  exact sub_eq_zero.mp hu

/-- Characterization of any KKT solution pair: if `(a, z)` satisfies the KKT stationarity and
feasibility equations, then `a = kktCoeff W C b d` and `z = kktMultiplier W C b d`. -/
theorem eq_kktCoeff_of_kkt_eq {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    [DecidableEq κ] [DecidableEq δ]
    {W : Matrix ι δ ℝ} {C : Matrix κ δ ℝ} (hW : Function.Injective W.mulVec)
    (hC : Function.Surjective C.mulVec) (b : ι → ℝ) (d : κ → ℝ)
    {a : δ → ℝ} {z : κ → ℝ}
    (hstat : (2 • (Wᵀ * W)) *ᵥ a + Cᵀ *ᵥ z = 2 • (Wᵀ *ᵥ b)) (hcon : C *ᵥ a = d) :
    a = kktCoeff W C b d ∧ z = kktMultiplier W C b d := by
  have hmul : kktBlockMatrix W C *ᵥ Sum.elim a z = kktBlockMatrix W C *ᵥ kktSol W C b d := by
    rw [kktSol_mulVec hW hC b d, kktBlockMatrix_def, Matrix.fromBlocks_mulVec]
    have h1 : Sum.elim a z ∘ Sum.inl = a := rfl
    have h2 : Sum.elim a z ∘ Sum.inr = z := rfl
    rw [h1, h2, Matrix.zero_mulVec, add_zero, hstat, hcon]
  have heq := kktBlockMatrix_injective hW hC hmul
  exact ⟨funext fun i ↦ congrFun heq (Sum.inl i), funext fun i ↦ congrFun heq (Sum.inr i)⟩

/-- Monotonicity of `paduaDim`: `m ≤ d → paduaDim m ≤ paduaDim d`. -/
theorem paduaDim_mono {m d : ℕ} (hmd : m ≤ d) : paduaDim m ≤ paduaDim d := by
  simp only [paduaDim_def]
  exact Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hmd 1)
    (Nat.add_le_add_right hmd 2))

/-- Full-row-rank guarantee: if `m ≤ d`, `B` is any basis of `ℙ_d(ℝ²)`, and
`tSub : Fin (paduaDim m) → Tri2` is histopolation-unisolvent in `ℙ_m(ℝ²)`, then the constraint
matrix `collocationMatrix (fun j ↦ (B j).1) tSub` has surjective `mulVec`. -/
theorem collocationMatrix_surjective_of_isUnisolvent {m d : ℕ} (hmd : m ≤ d)
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (tSub : Fin (paduaDim m) → Tri2) (huni : IsHistopolationUnisolvent m tSub) :
    Function.Surjective (collocationMatrix (fun j ↦ (B j).1) tSub).mulVec := by
  intro y
  let q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ m :=
    ∑ i : Fin (paduaDim m), y i • histopolationLagrangeBasis huni i
  have hsub : q.1 ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) d q.1).mpr
      (((MvPolynomial.mem_restrictTotalDegree (Fin 2) m q.1).mp q.2).trans hmd)
  let a : Fin (paduaDim d) → ℝ := B.repr ⟨q.1, hsub⟩
  refine ⟨a, funext fun i ↦ ?_⟩
  rw [collocationMatrix_mulVec_eq]
  have hsum : ∑ j : Fin (paduaDim d), a j • (B j).1 = q.1 := by
    simpa only [a, Submodule.coe_sum, Submodule.coe_smul] using
      congrArg Subtype.val (B.sum_repr ⟨q.1, hsub⟩)
  rw [hsum, ← histopolationFunctional_apply]
  exact apply_sum_nodalBasis huni y i

/-- Full-column-rank guarantee: if `t : Fin N → Tri2` contains a histopolation-unisolvent
subset `t ∘ ι` of size `paduaDim d` for `ℙ_d(ℝ²)`, then the collocation matrix
`collocationMatrix (fun j ↦ (B j).1) t` has injective `mulVec`. -/
theorem collocationMatrix_injective_of_isUnisolvent {d N : ℕ}
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (t : Fin N → Tri2) (ι : Fin (paduaDim d) → Fin N)
    (huni : IsHistopolationUnisolvent d (t ∘ ι)) :
    Function.Injective (collocationMatrix (fun j ↦ (B j).1) t).mulVec := by
  change Function.Injective (collocationMatrix (fun j ↦ (B j).1) t).mulVecLin
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  let p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d := ∑ j : Fin (paduaDim d), a j • B j
  have hzero : ∀ k : Fin (paduaDim d), triangleAvg (t (ι k)) (evalVec2 p.1) = 0 := fun k ↦ by
    have hk := congrFun ha (ι k)
    change (collocationMatrix (fun j ↦ (B j).1) t *ᵥ a) (ι k) = 0 at hk
    rw [collocationMatrix_mulVec_eq] at hk
    simpa [p] using hk
  have hp0 : p.1 = 0 :=
    (isHistopolationUnisolvent_iff_forall_eq_zero.mp huni) p.1 p.2 hzero
  have hp_sub0 : p = 0 := Subtype.ext hp0
  have hlin := B.linearIndependent
  rw [Fintype.linearIndependent_iff] at hlin
  exact funext (hlin a hp_sub0)

/-- Invertibility of the leading `paduaDim m × paduaDim m` block of the constraint matrix when
the first `paduaDim m` basis polynomials lie in `ℙ_m(ℝ²)` and `tSub` is unisolvent in `ℙ_m`. -/
theorem isUnit_leadingBlock_of_isUnisolvent {m d : ℕ} (hmd : m ≤ d)
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (hB_head : ∀ j : Fin (paduaDim m),
      (B (Fin.castLE (paduaDim_mono hmd) j)).1 ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m)
    (tSub : Fin (paduaDim m) → Tri2) (huni : IsHistopolationUnisolvent m tSub) :
    IsUnit (collocationMatrix (fun j : Fin (paduaDim m) ↦
      (B (Fin.castLE (paduaDim_mono hmd) j)).1) tSub).det := by
  let C₁ := collocationMatrix
    (fun j : Fin (paduaDim m) ↦ (B (Fin.castLE (paduaDim_mono hmd) j)).1) tSub
  have hinj : Function.Injective C₁.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    let p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ m :=
      ⟨∑ j : Fin (paduaDim m), v j • (B (Fin.castLE (paduaDim_mono hmd) j)).1,
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hB_head j)⟩
    have hzero : ∀ i : Fin (paduaDim m), triangleAvg (tSub i) (evalVec2 p.1) = 0 := fun i ↦ by
      have hi := congrFun hv i
      change (C₁ *ᵥ v) i = 0 at hi
      rwa [collocationMatrix_mulVec_eq] at hi
    have hp0 : p.1 = 0 :=
      (isHistopolationUnisolvent_iff_forall_eq_zero.mp huni) p.1 p.2 hzero
    have hsum_d : (∑ j : Fin (paduaDim m), v j • B (Fin.castLE (paduaDim_mono hmd) j) :
        MvPolynomial.restrictTotalDegree (Fin 2) ℝ d) = 0 := by
      ext1; simpa [p] using hp0
    have hlin := B.linearIndependent.comp (Fin.castLE (paduaDim_mono hmd))
      (Fin.castLE_injective (paduaDim_mono hmd))
    rw [Fintype.linearIndependent_iff] at hlin
    exact funext (hlin v hsum_d)
  have hbij : Function.Bijective C₁.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e := LinearEquiv.ofBijective C₁.mulVecLin hbij
  let K := LinearMap.toMatrix' e.symm.toLinearMap
  have hK : K.mulVecLin = e.symm.toLinearMap := Matrix.toLin'_toMatrix' _
  have hmul : K * C₁ = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
    change (K * C₁) *ᵥ v = (1 : Matrix (Fin (paduaDim m)) (Fin (paduaDim m)) ℝ) *ᵥ v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    change K.mulVecLin (C₁.mulVecLin v) = v
    rw [hK]
    exact e.symm_apply_apply v
  exact isUnit_iff_exists_inv.mpr ⟨K.det, by rw [mul_comm, ← Matrix.det_mul, hmul, Matrix.det_one]⟩

/-! ### 2. Histopolation-Regression Operator, Projector Property, and Lebesgue Inequality -/

/-- Polynomial-valued histopolation-regression operator `Π̂_d : C(Ω, ℝ) →ₗ[ℝ] ℙ_d(ℝ²)`,
enforcing exact histopolation on `t ∘ tSub` and least-squares regression on `t`. -/
@[expose] noncomputable def histopolationRegressionPolyOp {Ω : Set Vec2} {d M N D : ℕ}
    (B : Module.Basis (Fin D) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (t : Fin N → Tri2) (tSub : Fin M → Fin N)
    (ht_sub : ∀ i : Fin N, (t i).closedInterior ⊆ Ω) :
    C(Ω, ℝ) →ₗ[ℝ] MvPolynomial.restrictTotalDegree (Fin 2) ℝ d where
  toFun f :=
    let W := collocationMatrix (fun j ↦ (B j).1) t
    let C := collocationMatrix (fun j ↦ (B j).1) (t ∘ tSub)
    let b : Fin N → ℝ := fun i ↦ triangleAvgLinearMap (t i) (ht_sub i) f
    let dvec : Fin M → ℝ := fun i ↦ triangleAvgLinearMap (t (tSub i)) (ht_sub (tSub i)) f
    ∑ j : Fin D, kktCoeff W C b dvec j • B j
  map_add' f g := by
    dsimp only
    have hb : (fun i : Fin N ↦ triangleAvgLinearMap (t i) (ht_sub i) (f + g)) =
        (fun i ↦ triangleAvgLinearMap (t i) (ht_sub i) f) +
          fun i ↦ triangleAvgLinearMap (t i) (ht_sub i) g := by
      ext i; exact map_add _ f g
    have hd : (fun i : Fin M ↦ triangleAvgLinearMap (t (tSub i)) (ht_sub (tSub i)) (f + g)) =
        (fun i ↦ triangleAvgLinearMap (t (tSub i)) (ht_sub (tSub i)) f) +
          fun i ↦ triangleAvgLinearMap (t (tSub i)) (ht_sub (tSub i)) g := by
      ext i; exact map_add _ f g
    rw [hb, hd, kktCoeff_add]
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    dsimp only
    have hb : (fun i : Fin N ↦ triangleAvgLinearMap (t i) (ht_sub i) (c • f)) =
        c • fun i ↦ triangleAvgLinearMap (t i) (ht_sub i) f := by
      ext i; exact map_smul _ c f
    have hd : (fun i : Fin M ↦ triangleAvgLinearMap (t (tSub i)) (ht_sub (tSub i)) (c • f)) =
        c • fun i ↦ triangleAvgLinearMap (t (tSub i)) (ht_sub (tSub i)) f := by
      ext i; exact map_smul _ c f
    rw [hb, hd, kktCoeff_smul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_smul]

theorem histopolationRegressionPolyOp_def {Ω : Set Vec2} {d M N D : ℕ}
    (B : Module.Basis (Fin D) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (t : Fin N → Tri2) (tSub : Fin M → Fin N)
    (ht_sub : ∀ i : Fin N, (t i).closedInterior ⊆ Ω) (f : C(Ω, ℝ)) :
    histopolationRegressionPolyOp B t tSub ht_sub f =
      ∑ j : Fin D, kktCoeff (collocationMatrix (fun k ↦ (B k).1) t)
        (collocationMatrix (fun k ↦ (B k).1) (t ∘ tSub))
        (fun i ↦ triangleAvgLinearMap (t i) (ht_sub i) f)
        (fun i ↦ triangleAvgLinearMap (t (tSub i)) (ht_sub (tSub i)) f) j • B j :=
  rfl

/-- Exact histopolation on the constrained subset `t ∘ tSub`. -/
@[simp]
theorem triangleAvg_histopolationRegressionPolyOp_constraint {Ω : Set Vec2} {d M N D : ℕ}
    (B : Module.Basis (Fin D) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (t : Fin N → Tri2) (tSub : Fin M → Fin N)
    (ht_sub : ∀ i : Fin N, (t i).closedInterior ⊆ Ω)
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) t).mulVec)
    (hC : Function.Surjective (collocationMatrix (fun j ↦ (B j).1) (t ∘ tSub)).mulVec)
    (f : C(Ω, ℝ)) (i : Fin M) :
    triangleAvg (t (tSub i)) (evalVec2 (histopolationRegressionPolyOp B t tSub ht_sub f).1) =
      triangleAvgLinearMap (t (tSub i)) (ht_sub (tSub i)) f := by
  rw [histopolationRegressionPolyOp_def, Submodule.coe_sum]
  simp_rw [Submodule.coe_smul]
  rw [show triangleAvg (t (tSub i)) (evalVec2 _) = triangleAvg ((t ∘ tSub) i) (evalVec2 _) from rfl,
    ← collocationMatrix_mulVec_eq (fun j ↦ (B j).1) (t ∘ tSub) _ i,
    kktCoeff_constraint hW hC]

/-- Exact reproduction on `ℙ_d(ℝ²)`: `Π̂_d[p] = p` for all `p ∈ ℙ_d(ℝ²)`. -/
@[simp]
theorem histopolationRegressionPolyOp_polyToContinuousMap {Ω : Set Vec2} {d M N D : ℕ}
    (B : Module.Basis (Fin D) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (t : Fin N → Tri2) (tSub : Fin M → Fin N)
    (ht_sub : ∀ i : Fin N, (t i).closedInterior ⊆ Ω)
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) t).mulVec)
    (hC : Function.Surjective (collocationMatrix (fun j ↦ (B j).1) (t ∘ tSub)).mulVec)
    (p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d) :
    histopolationRegressionPolyOp B t tSub ht_sub (polyToContinuousMap Ω p) = p := by
  let W := collocationMatrix (fun j ↦ (B j).1) t
  let C := collocationMatrix (fun j ↦ (B j).1) (t ∘ tSub)
  let a : Fin D → ℝ := B.repr p
  have hp_sum : ∑ j : Fin D, a j • (B j).1 = p.1 := by
    simpa only [a, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (B.sum_repr p)
  let b : Fin N → ℝ := fun i ↦ triangleAvgLinearMap (t i) (ht_sub i) (polyToContinuousMap Ω p)
  let dvec : Fin M → ℝ :=
    fun i ↦ triangleAvgLinearMap (t (tSub i)) (ht_sub (tSub i)) (polyToContinuousMap Ω p)
  have hWa : W *ᵥ a = b := funext fun i ↦ by
    rw [collocationMatrix_mulVec_eq, hp_sum]
    exact (triangleAvgLinearMap_eq_of_eqOn (t i) (ht_sub i) _ fun _ _ ↦ rfl).symm
  have hCa : C *ᵥ a = dvec := funext fun i ↦ by
    rw [collocationMatrix_mulVec_eq, hp_sum]
    exact (triangleAvgLinearMap_eq_of_eqOn (t (tSub i)) (ht_sub (tSub i)) _ fun _ _ ↦ rfl).symm
  have hstat : (2 • (Wᵀ * W)) *ᵥ a + Cᵀ *ᵥ (0 : Fin M → ℝ) = 2 • (Wᵀ *ᵥ b) := by
    rw [Matrix.mulVec_zero, add_zero, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hWa]
  have ha_eq := (eq_kktCoeff_of_kkt_eq hW hC b dvec hstat hCa).1
  rw [histopolationRegressionPolyOp_def, ← ha_eq]
  exact B.sum_repr p

/-- Continuous linear histopolation-regression operator `Π̂_d : C(Ω, ℝ) →L[ℝ] C(Ω, ℝ)`. -/
@[expose] noncomputable def histopolationRegressionCLM {Ω : Set Vec2} [CompactSpace Ω]
    {d M N D : ℕ} (B : Module.Basis (Fin D) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (t : Fin N → Tri2) (tSub : Fin M → Fin N)
    (ht_sub : ∀ i : Fin N, (t i).closedInterior ⊆ Ω) :
    C(Ω, ℝ) →L[ℝ] C(Ω, ℝ) :=
  let W := collocationMatrix (fun j ↦ (B j).1) t
  let C := collocationMatrix (fun j ↦ (B j).1) (t ∘ tSub)
  let Kinv := (kktBlockMatrix W C)⁻¹
  let bound : ℝ := ∑ j : Fin D, max 0 (supNormOn Ω (evalVec2 (B j).1)) *
    ((∑ r : Fin D, |Kinv (Sum.inl j) (Sum.inl r)| * (2 * ∑ i : Fin N, |W i r|)) +
      ∑ k : Fin M, |Kinv (Sum.inl j) (Sum.inr k)|)
  LinearMap.mkContinuous
    ((polyToContinuousMapLinear Ω d).comp (histopolationRegressionPolyOp B t tSub ht_sub))
    bound fun f ↦ by
      by_cases hΩn : Ω.Nonempty
      · change ‖polyToContinuousMap Ω (histopolationRegressionPolyOp B t tSub ht_sub f)‖ ≤ _
        rw [norm_polyToContinuousMap_eq_supNormOn hΩn]
        refine supNormOn_le hΩn fun x hx ↦ ?_
        let b : Fin N → ℝ := fun i ↦ triangleAvgLinearMap (t i) (ht_sub i) f
        let dvec : Fin M → ℝ := fun k ↦ triangleAvgLinearMap (t (tSub k)) (ht_sub (tSub k)) f
        have hb_le : ∀ i : Fin N, |b i| ≤ ‖f‖ := fun i ↦
          abs_triangleAvgLinearMap_le_norm (t i) (ht_sub i) f
        have hd_le : ∀ k : Fin M, |dvec k| ≤ ‖f‖ := fun k ↦
          abs_triangleAvgLinearMap_le_norm (t (tSub k)) (ht_sub (tSub k)) f
        have ha_le : ∀ j : Fin D, |kktCoeff W C b dvec j| ≤
            ((∑ r : Fin D, |Kinv (Sum.inl j) (Sum.inl r)| * (2 * ∑ i : Fin N, |W i r|)) +
              ∑ k : Fin M, |Kinv (Sum.inl j) (Sum.inr k)|) * ‖f‖ := fun j ↦ by
          change |∑ r : Fin D ⊕ Fin M,
              Kinv (Sum.inl j) r * Sum.elim (2 • (Wᵀ *ᵥ b)) dvec r| ≤ _
          rw [Fintype.sum_sum_type]
          calc
            |∑ r : Fin D, Kinv (Sum.inl j) (Sum.inl r) * (2 • (Wᵀ *ᵥ b)) r +
                  ∑ k : Fin M, Kinv (Sum.inl j) (Sum.inr k) * dvec k|
                ≤ (∑ r : Fin D, |Kinv (Sum.inl j) (Sum.inl r)| * |(2 • (Wᵀ *ᵥ b)) r|) +
                    ∑ k : Fin M, |Kinv (Sum.inl j) (Sum.inr k)| * |dvec k| := by
                  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
                  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
                    rw [abs_mul]
            _ ≤ (∑ r : Fin D, |Kinv (Sum.inl j) (Sum.inl r)| * ((2 * ∑ i : Fin N, |W i r|) * ‖f‖)) +
                  ∑ k : Fin M, |Kinv (Sum.inl j) (Sum.inr k)| * ‖f‖ := by
                refine add_le_add (Finset.sum_le_sum fun r _ ↦
                  mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
                  (Finset.sum_le_sum fun k _ ↦
                    mul_le_mul_of_nonneg_left (hd_le k) (abs_nonneg _))
                rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, abs_mul,
                  abs_of_pos (two_pos : (0 : ℝ) < 2)]
                simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
                calc
                  2 * |∑ i : Fin N, W i r * b i|
                      ≤ 2 * ∑ i : Fin N, |W i r| * ‖f‖ := by
                        refine mul_le_mul_of_nonneg_left
                          ((Finset.abs_sum_le_sum_abs _ _).trans
                            (Finset.sum_le_sum fun i _ ↦ ?_)) (by norm_num)
                        rw [abs_mul]
                        exact mul_le_mul_of_nonneg_left (hb_le i) (abs_nonneg _)
                  _ = (2 * ∑ i : Fin N, |W i r|) * ‖f‖ := by
                        rw [← Finset.sum_mul]; ring
            _ = ((∑ r : Fin D, |Kinv (Sum.inl j) (Sum.inl r)| * (2 * ∑ i : Fin N, |W i r|)) +
                  ∑ k : Fin M, |Kinv (Sum.inl j) (Sum.inr k)|) * ‖f‖ := by
                simp only [← mul_assoc, ← Finset.sum_mul, ← add_mul]
        have hΩ : IsCompact Ω := isCompact_iff_compactSpace.mpr inferInstance
        rw [histopolationRegressionPolyOp_def, Submodule.coe_sum, evalVec2_eq_leval, map_sum]
        calc
          |∑ j : Fin D, MvPolynomial.leval (fun k ↦ x k)
                (kktCoeff W C b dvec j • B j : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d)|
              ≤ ∑ j : Fin D, |kktCoeff W C b dvec j| * |evalVec2 (B j).1 x| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                rw [Submodule.coe_smul, map_smul, smul_eq_mul, ← evalVec2_eq_leval, abs_mul]
          _ ≤ ∑ j : Fin D, (((∑ r : Fin D,
                  |Kinv (Sum.inl j) (Sum.inl r)| * (2 * ∑ i : Fin N, |W i r|)) +
                ∑ k : Fin M, |Kinv (Sum.inl j) (Sum.inr k)|) * ‖f‖) *
                max 0 (supNormOn Ω (evalVec2 (B j).1)) := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul (ha_le j) ?_ (abs_nonneg _)
                (by positivity)
              exact (abs_le_supNormOn hΩ (continuous_evalVec2 (B j).1).continuousOn hx).trans
                (le_max_right _ _)
          _ = bound * ‖f‖ := by
              dsimp only [bound]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
      · have hzero :
            polyToContinuousMap Ω (histopolationRegressionPolyOp B t tSub ht_sub f) = 0 := by
          ext ⟨x, hx⟩; exact absurd ⟨x, hx⟩ hΩn
        change ‖polyToContinuousMap Ω
          (histopolationRegressionPolyOp B t tSub ht_sub f)‖ ≤ bound * ‖f‖
        rw [hzero, norm_zero]
        exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (le_max_left _ _) (by positivity))
          (norm_nonneg f)

@[simp, grind =]
theorem histopolationRegressionCLM_apply {Ω : Set Vec2} [CompactSpace Ω] {d M N D : ℕ}
    (B : Module.Basis (Fin D) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (t : Fin N → Tri2) (tSub : Fin M → Fin N)
    (ht_sub : ∀ i : Fin N, (t i).closedInterior ⊆ Ω) (f : C(Ω, ℝ)) (x : Ω) :
    histopolationRegressionCLM B t tSub ht_sub f x =
      evalVec2 (histopolationRegressionPolyOp B t tSub ht_sub f).1 x.1 :=
  rfl

/-- Projector idempotence: `Π̂_d ∘ Π̂_d = Π̂_d`. -/
@[simp]
theorem histopolationRegressionCLM_idemp {Ω : Set Vec2} [CompactSpace Ω] {d M N D : ℕ}
    (B : Module.Basis (Fin D) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (t : Fin N → Tri2) (tSub : Fin M → Fin N)
    (ht_sub : ∀ i : Fin N, (t i).closedInterior ⊆ Ω)
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) t).mulVec)
    (hC : Function.Surjective (collocationMatrix (fun j ↦ (B j).1) (t ∘ tSub)).mulVec)
    (f : C(Ω, ℝ)) :
    histopolationRegressionCLM B t tSub ht_sub
        (histopolationRegressionCLM B t tSub ht_sub f) =
      histopolationRegressionCLM B t tSub ht_sub f := by
  ext x
  change evalVec2 (histopolationRegressionPolyOp B t tSub ht_sub
    (polyToContinuousMap Ω (histopolationRegressionPolyOp B t tSub ht_sub f))).1 x.1 = _
  rw [histopolationRegressionPolyOp_polyToContinuousMap B t tSub ht_sub hW hC]
  rfl

/-- Lebesgue-type quasi-optimality: for any continuous linear operator `P : C(Ω, ℝ) →L[ℝ] C(Ω, ℝ)`
that reproduces `ℙ_d(ℝ²)`, `‖f - P f‖ ≤ (1 + ‖P‖) ‖f - p‖` for every `p ∈ ℙ_d(ℝ²)`. -/
theorem lebesgue_inequality_of_projector {Ω : Set Vec2} [CompactSpace Ω] {d : ℕ}
    (P : C(Ω, ℝ) →L[ℝ] C(Ω, ℝ))
    (hrepro : ∀ p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
      P (polyToContinuousMap Ω p) = polyToContinuousMap Ω p)
    (f : C(Ω, ℝ)) (p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d) :
    ‖f - P f‖ ≤ (1 + ‖P‖) * ‖f - polyToContinuousMap Ω p‖ := by
  have hsub : f - P f = (f - polyToContinuousMap Ω p) - P (f - polyToContinuousMap Ω p) := by
    rw [map_sub, hrepro p]; abel
  calc
    ‖f - P f‖ = ‖(f - polyToContinuousMap Ω p) - P (f - polyToContinuousMap Ω p)‖ := by
        rw [hsub]
    _ ≤ ‖f - polyToContinuousMap Ω p‖ + ‖P (f - polyToContinuousMap Ω p)‖ := norm_sub_le _ _
    _ ≤ ‖f - polyToContinuousMap Ω p‖ + ‖P‖ * ‖f - polyToContinuousMap Ω p‖ :=
        add_le_add le_rfl (ContinuousLinearMap.le_opNorm P _)
    _ = (1 + ‖P‖) * ‖f - polyToContinuousMap Ω p‖ := by ring

/-- Best-approximation infimum form of `lebesgue_inequality_of_projector`. -/
theorem lebesgue_inequality_iInf_of_projector {Ω : Set Vec2} [CompactSpace Ω] {d : ℕ}
    (P : C(Ω, ℝ) →L[ℝ] C(Ω, ℝ))
    (hrepro : ∀ p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
      P (polyToContinuousMap Ω p) = polyToContinuousMap Ω p)
    (f : C(Ω, ℝ)) :
    ‖f - P f‖ ≤
      (1 + ‖P‖) * ⨅ p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
        ‖f - polyToContinuousMap Ω p‖ := by
  by_cases h1 : 1 + ‖P‖ = 0
  · linarith [norm_nonneg P]
  · have hpos : 0 < 1 + ‖P‖ := lt_of_le_of_ne (by positivity) (Ne.symm h1)
    rw [← div_le_iff₀' hpos]
    refine le_ciInf fun p ↦ ?_
    rw [div_le_iff₀' hpos]
    exact lebesgue_inequality_of_projector P hrepro f p

theorem histopolationRegressionCLM_lebesgue_inequality {Ω : Set Vec2} [CompactSpace Ω]
    {d M N D : ℕ} (B : Module.Basis (Fin D) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (t : Fin N → Tri2) (tSub : Fin M → Fin N)
    (ht_sub : ∀ i : Fin N, (t i).closedInterior ⊆ Ω)
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) t).mulVec)
    (hC : Function.Surjective (collocationMatrix (fun j ↦ (B j).1) (t ∘ tSub)).mulVec)
    (f : C(Ω, ℝ)) :
    ‖f - histopolationRegressionCLM B t tSub ht_sub f‖ ≤
      (1 + ‖histopolationRegressionCLM B t tSub ht_sub‖) *
        ⨅ p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
          ‖f - polyToContinuousMap Ω p‖ :=
  lebesgue_inequality_iInf_of_projector _ (fun p ↦ by
    ext x
    change evalVec2 (histopolationRegressionPolyOp B t tSub ht_sub (polyToContinuousMap Ω p)).1
      x.1 = evalVec2 p.1 x.1
    rw [histopolationRegressionPolyOp_polyToContinuousMap B t tSub ht_sub hW hC]) f

theorem histopolationCLM_lebesgue_inequality {Ω : Set Vec2} [CompactSpace Ω] {m : ℕ}
    {t : Fin (paduaDim m) → Tri2} (huni : IsHistopolationUnisolvent m t)
    (ht_sub : ∀ i : Fin (paduaDim m), (t i).closedInterior ⊆ Ω) (f : C(Ω, ℝ)) :
    ‖f - histopolationCLM huni ht_sub f‖ ≤
      (1 + ‖histopolationCLM huni ht_sub‖) *
        ⨅ p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ m,
          ‖f - polyToContinuousMap Ω p‖ :=
  lebesgue_inequality_iInf_of_projector _ (fun p ↦ by
    ext x
    change evalVec2 (histopolationPolyOp huni ht_sub (polyToContinuousMap Ω p)).1 x.1 =
      evalVec2 p.1 x.1
    rw [histopolationPolyOp_polyToContinuousMap]) f

/-- Attainment of the best uniform polynomial approximation on any compact domain `Ω`: for every
`f ∈ C(Ω, ℝ)` and degree `d`, there exists `p_best ∈ ℙ_d(ℝ²)` minimizing `‖f - p‖` on `ℙ_d(ℝ²)`. -/
theorem exists_best_poly_approx (Ω : Set Vec2) [CompactSpace Ω] (d : ℕ) (f : C(Ω, ℝ)) :
    ∃ p_best : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
      (∀ q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
        ‖f - polyToContinuousMap Ω p_best‖ ≤ ‖f - polyToContinuousMap Ω q‖) ∧
      ‖f - polyToContinuousMap Ω p_best‖ =
        ⨅ q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
          ‖f - polyToContinuousMap Ω q‖ := by
  let L := polyToContinuousMapLinear Ω d
  let V : Submodule ℝ C(Ω, ℝ) := LinearMap.range L
  have : FiniteDimensional ℝ V := LinearMap.finiteDimensional_range L
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  let S : Set V := Metric.closedBall (0 : V) (2 * ‖f‖)
  have h0S : (0 : V) ∈ S := by
    rw [Metric.mem_closedBall, dist_self]
    exact mul_nonneg zero_le_two (norm_nonneg f)
  have hcont : Continuous (fun v : V ↦ ‖f - v.1‖) :=
    (continuous_const.sub continuous_subtype_val).norm
  obtain ⟨v₀, _, hv₀_min⟩ :=
    (isCompact_closedBall (0 : V) (2 * ‖f‖)).exists_isMinOn ⟨0, h0S⟩ hcont.continuousOn
  have hv₀_le_f : ‖f - v₀.1‖ ≤ ‖f‖ := by
    have h := hv₀_min h0S
    simpa using h
  have hv₀_all : ∀ v : V, ‖f - v₀.1‖ ≤ ‖f - v.1‖ := fun v ↦ by
    by_cases hv : v ∈ S
    · exact hv₀_min hv
    · have hgt : 2 * ‖f‖ < ‖v.1‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
        exact hv
      have htri : ‖v.1‖ ≤ ‖f‖ + ‖f - v.1‖ := by
        calc
          ‖v.1‖ = ‖f - (f - v.1)‖ := by abel_nf
          _ ≤ ‖f‖ + ‖f - v.1‖ := norm_sub_le _ _
      linarith
  obtain ⟨p_best, hp_best⟩ := v₀.2
  have hp_min : ∀ q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
      ‖f - polyToContinuousMap Ω p_best‖ ≤ ‖f - polyToContinuousMap Ω q‖ := fun q ↦ by
    have hq := hv₀_all ⟨L q, q, rfl⟩
    rw [← hp_best] at hq
    exact hq
  refine ⟨p_best, hp_min, le_antisymm (le_ciInf hp_min) ?_⟩
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ p_best

/-- Attained-minimum Lebesgue inequality for `histopolationRegressionCLM`: there exists a best
uniform polynomial approximant `p_best ∈ ℙ_d(ℝ²)` such that
`‖f - Π̂_d f‖ ≤ (1 + ‖Π̂_d‖) * ‖f - p_best‖`. -/
theorem exists_best_poly_histopolationRegressionCLM_lebesgue_inequality {Ω : Set Vec2}
    [CompactSpace Ω] {d M N D : ℕ}
    (B : Module.Basis (Fin D) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (t : Fin N → Tri2) (tSub : Fin M → Fin N)
    (ht_sub : ∀ i : Fin N, (t i).closedInterior ⊆ Ω)
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) t).mulVec)
    (hC : Function.Surjective (collocationMatrix (fun j ↦ (B j).1) (t ∘ tSub)).mulVec)
    (f : C(Ω, ℝ)) :
    ∃ p_best : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
      (∀ q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
        ‖f - polyToContinuousMap Ω p_best‖ ≤ ‖f - polyToContinuousMap Ω q‖) ∧
      ‖f - histopolationRegressionCLM B t tSub ht_sub f‖ ≤
        (1 + ‖histopolationRegressionCLM B t tSub ht_sub‖) *
          ‖f - polyToContinuousMap Ω p_best‖ := by
  obtain ⟨p_best, hmin, heq⟩ := exists_best_poly_approx Ω d f
  refine ⟨p_best, hmin, ?_⟩
  rw [heq]
  exact histopolationRegressionCLM_lebesgue_inequality B t tSub ht_sub hW hC f

/-! ### 3. QR Factorization and Direct Elimination -/

/-- QR decomposition of `[C₁, C₂]` with invertible leading block `C₁` via Householder
reflections (`Matrix.exists_qr_factorization`): produces an orthogonal matrix `Q` (`Qᵀ * Q = 1`),
an invertible upper-triangular `R₁`, and `R₂` such that `Q * R₁ = C₁` and `Q * R₂ = C₂`. -/
theorem exists_qr_of_isUnit {M K : ℕ} (C₁ : Matrix (Fin M) (Fin M) ℝ)
    (hC₁ : IsUnit C₁.det) (C₂ : Matrix (Fin M) (Fin K) ℝ) :
    ∃ (Q R₁ : Matrix (Fin M) (Fin M) ℝ) (R₂ : Matrix (Fin M) (Fin K) ℝ),
      Qᵀ * Q = 1 ∧ IsUnit R₁.det ∧ (∀ i j : Fin M, j < i → R₁ i j = 0) ∧
        Q * R₁ = C₁ ∧ Q * R₂ = C₂ := by
  obtain ⟨Q, hQ, R₁, hR₁_trap, _, hC₁_eq⟩ := Matrix.exists_qr_factorization C₁
  have hQTQ : Qᵀ * Q = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hQ
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQTQ
  have hR₁_det : IsUnit R₁.det := by
    have hdet : C₁.det = Q.det * R₁.det := by rw [hC₁_eq, Matrix.det_mul]
    rw [hdet] at hC₁
    exact isUnit_of_mul_isUnit_right hC₁
  let R₂ : Matrix (Fin M) (Fin K) ℝ := Qᵀ * C₂
  have hQR₂ : Q * R₂ = C₂ := by rw [← Matrix.mul_assoc, hQQT, Matrix.one_mul]
  exact ⟨Q, R₁, R₂, hQTQ, hR₁_det,
    fun i j hji ↦ Matrix.isUpperTrapezoidal_iff.mp hR₁_trap i j hji, hC₁_eq.symm, hQR₂⟩

/-- In direct elimination, full column rank of `[W₁, W₂]` implies full column rank of the
eliminated matrix `A = W₂ - W₁ R₁⁻¹ R₂` and invertibility of `Aᵀ * A`. -/
theorem isUnit_elimGram_of_injective {N M K : ℕ}
    {W₁ : Matrix (Fin N) (Fin M) ℝ} {W₂ : Matrix (Fin N) (Fin K) ℝ}
    (R₁ : Matrix (Fin M) (Fin M) ℝ) (R₂ : Matrix (Fin M) (Fin K) ℝ)
    (hW : Function.Injective (Matrix.fromCols W₁ W₂).mulVec) :
    let A := W₂ - W₁ * R₁⁻¹ * R₂
    Function.Injective A.mulVec ∧ IsUnit (Aᵀ * A).det := by
  intro A
  have hA_inj : Function.Injective A.mulVec := by
    change Function.Injective A.mulVecLin
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    let u : Fin M ⊕ Fin K → ℝ := Sum.elim (-(R₁⁻¹ *ᵥ (R₂ *ᵥ v))) v
    have hWu : Matrix.fromCols W₁ W₂ *ᵥ u = 0 := by
      rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_neg]
      have hAv : W₂ *ᵥ v - (W₁ * R₁⁻¹ * R₂) *ᵥ v = 0 := by
        have hv' : (W₂ - W₁ * R₁⁻¹ * R₂) *ᵥ v = 0 := hv
        rwa [Matrix.sub_mulVec] at hv'
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sub_eq_zero.mp hAv]
      ext i; simp [add_comm]
    have hu0 : u = 0 := hW (by simpa using hWu)
    exact funext fun j ↦ congrFun hu0 (Sum.inr j)
  have hGram_inj : Function.Injective (Aᵀ * A).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : (Aᵀ * A) *ᵥ v = 0 := hv
    have hdot : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = 0 := by
      rw [mulVec_dotProduct, Matrix.mulVec_mulVec, hv', dotProduct_zero]
    have hAv : A *ᵥ v = 0 := (dotProduct_self_eq_zero_iff (A *ᵥ v)).mp hdot
    exact hA_inj (by simpa using hAv)
  have hbij : Function.Bijective (Aᵀ * A).mulVecLin :=
    ⟨hGram_inj, LinearMap.injective_iff_surjective.mp hGram_inj⟩
  let e := LinearEquiv.ofBijective (Aᵀ * A).mulVecLin hbij
  let Ginv := LinearMap.toMatrix' e.symm.toLinearMap
  have hGinv : Ginv.mulVecLin = e.symm.toLinearMap := Matrix.toLin'_toMatrix' _
  have hmul : Ginv * (Aᵀ * A) = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
    change (Ginv * (Aᵀ * A)) *ᵥ v = (1 : Matrix (Fin K) (Fin K) ℝ) *ᵥ v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    change Ginv.mulVecLin ((Aᵀ * A).mulVecLin v) = v
    rw [hGinv]
    exact e.symm_apply_apply v
  exact ⟨hA_inj, isUnit_iff_exists_inv.mpr
    ⟨Ginv.det, by rw [mul_comm, ← Matrix.det_mul, hmul, Matrix.det_one]⟩⟩

/-- Direct elimination block splitting: under `W = [W₁, W₂]` (full column rank) and
`C = Q [R₁, R₂]` (`Qᵀ Q = 1`, `R₁` invertible), the KKT coefficient vector `kktCoeff W C b d`
splits as `Sum.elim a₁ a₂` with `a₂ = (Aᵀ A)⁻¹ Aᵀ b₁` and `a₁ = R₁⁻¹ (Qᵀ d - R₂ a₂)`. -/
theorem kktCoeff_eq_direct_elimination {N M K : ℕ}
    {W₁ : Matrix (Fin N) (Fin M) ℝ} {W₂ : Matrix (Fin N) (Fin K) ℝ}
    {Q R₁ : Matrix (Fin M) (Fin M) ℝ} {R₂ : Matrix (Fin M) (Fin K) ℝ}
    (hQTQ : Qᵀ * Q = 1) (hR₁ : IsUnit R₁.det)
    (hW : Function.Injective (Matrix.fromCols W₁ W₂).mulVec)
    (b : Fin N → ℝ) (d : Fin M → ℝ) :
    let W := Matrix.fromCols W₁ W₂
    let C := Matrix.fromCols (Q * R₁) (Q * R₂)
    let A := W₂ - W₁ * R₁⁻¹ * R₂
    let b₁ := b - W₁ *ᵥ (R₁⁻¹ *ᵥ (Qᵀ *ᵥ d))
    let a₂ := (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b₁)
    let a₁ := R₁⁻¹ *ᵥ (Qᵀ *ᵥ d - R₂ *ᵥ a₂)
    kktCoeff W C b d = Sum.elim a₁ a₂ := by
  intro W C A b₁ a₂ a₁
  have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQTQ
  have hC_surj : Function.Surjective C.mulVec := fun y ↦ by
    refine ⟨Sum.elim (R₁⁻¹ *ᵥ (Qᵀ *ᵥ y)) 0, ?_⟩
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero,
      Matrix.mulVec_mulVec _ (Q * R₁) R₁⁻¹, Matrix.mul_assoc Q R₁ R₁⁻¹,
      Matrix.mul_nonsing_inv _ hR₁, Matrix.mul_one, Matrix.mulVec_mulVec,
      hQQT, Matrix.one_mulVec]
  have hGram_det : IsUnit (Aᵀ * A).det := (isUnit_elimGram_of_injective R₁ R₂ hW).2
  have hcon : C *ᵥ Sum.elim a₁ a₂ = d := by
    rw [Matrix.fromCols_mulVec_sumElim]
    have h1 : (Q * R₁) *ᵥ a₁ = Q *ᵥ (Qᵀ *ᵥ d) - Q *ᵥ (R₂ *ᵥ a₂) := by
      dsimp only [a₁]
      rw [Matrix.mulVec_mulVec _ (Q * R₁) R₁⁻¹, Matrix.mul_assoc Q R₁ R₁⁻¹,
        Matrix.mul_nonsing_inv _ hR₁, Matrix.mul_one, Matrix.mulVec_sub]
    have h2 : (Q * R₂) *ᵥ a₂ = Q *ᵥ (R₂ *ᵥ a₂) := by rw [← Matrix.mulVec_mulVec]
    rw [h1, h2, sub_add_cancel, Matrix.mulVec_mulVec, hQQT, Matrix.one_mulVec]
  have hres : b - W *ᵥ Sum.elim a₁ a₂ = b₁ - A *ᵥ a₂ := by
    rw [Matrix.fromCols_mulVec_sumElim]
    have ha1_exp : W₁ *ᵥ a₁ = W₁ *ᵥ (R₁⁻¹ *ᵥ (Qᵀ *ᵥ d)) - (W₁ * R₁⁻¹ * R₂) *ᵥ a₂ := by
      dsimp only [a₁]
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    dsimp only [A, b₁]
    rw [ha1_exp, Matrix.sub_mulVec]
    ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hA_res : Aᵀ *ᵥ (b - W *ᵥ Sum.elim a₁ a₂) = 0 := by
    rw [hres, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    dsimp only [a₂]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGram_det, Matrix.one_mulVec, sub_self]
  let z : Fin M → ℝ := Q *ᵥ ((R₁ᵀ)⁻¹ *ᵥ (2 • (W₁ᵀ *ᵥ (b - W *ᵥ Sum.elim a₁ a₂))))
  have hR₁T : IsUnit R₁ᵀ.det := by rwa [Matrix.det_transpose]
  have hCTz : Cᵀ *ᵥ z = 2 • (Wᵀ *ᵥ (b - W *ᵥ Sum.elim a₁ a₂)) := by
    ext (i | j)
    · have hinl : (Cᵀ *ᵥ z) (Sum.inl i) = ((Q * R₁)ᵀ *ᵥ z) i := rfl
      have hWinl : (2 • (Wᵀ *ᵥ (b - W *ᵥ Sum.elim a₁ a₂))) (Sum.inl i) =
          (2 • (W₁ᵀ *ᵥ (b - W *ᵥ Sum.elim a₁ a₂))) i := rfl
      rw [hinl, hWinl, Matrix.transpose_mul]
      have hprod : (R₁ᵀ * Qᵀ) *ᵥ z = 2 • (W₁ᵀ *ᵥ (b - W *ᵥ Sum.elim a₁ a₂)) := by
        dsimp only [z]
        rw [Matrix.mulVec_mulVec _ (R₁ᵀ * Qᵀ) Q, Matrix.mul_assoc R₁ᵀ Qᵀ Q,
          hQTQ, Matrix.mul_one, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hR₁T,
          Matrix.one_mulVec]
      exact congrFun hprod i
    · have hinr : (Cᵀ *ᵥ z) (Sum.inr j) = ((Q * R₂)ᵀ *ᵥ z) j := rfl
      have hWinr : (2 • (Wᵀ *ᵥ (b - W *ᵥ Sum.elim a₁ a₂))) (Sum.inr j) =
          (2 • (W₂ᵀ *ᵥ (b - W *ᵥ Sum.elim a₁ a₂))) j := rfl
      rw [hinr, hWinr, Matrix.transpose_mul]
      have hprod1 : (R₂ᵀ * Qᵀ) *ᵥ z =
          2 • ((W₁ * R₁⁻¹ * R₂)ᵀ *ᵥ (b - W *ᵥ Sum.elim a₁ a₂)) := by
        dsimp only [z]
        rw [Matrix.mulVec_mulVec _ (R₂ᵀ * Qᵀ) Q, Matrix.mul_assoc R₂ᵀ Qᵀ Q,
          hQTQ, Matrix.mul_one, Matrix.mulVec_mulVec _ R₂ᵀ R₁ᵀ⁻¹, Matrix.mulVec_smul,
          Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_nonsing_inv, Matrix.mul_assoc R₂ᵀ R₁ᵀ⁻¹ W₁ᵀ]
      have hW₂_eq : W₂ = A + W₁ * R₁⁻¹ * R₂ := by simp [A]
      have hprod2 : 2 • (W₂ᵀ *ᵥ (b - W *ᵥ Sum.elim a₁ a₂)) =
          2 • ((W₁ * R₁⁻¹ * R₂)ᵀ *ᵥ (b - W *ᵥ Sum.elim a₁ a₂)) := by
        rw [hW₂_eq, Matrix.transpose_add, Matrix.add_mulVec, hA_res, zero_add]
      rw [hprod2]
      exact congrFun hprod1 j
  have hstat : (2 • (Wᵀ * W)) *ᵥ Sum.elim a₁ a₂ + Cᵀ *ᵥ z = 2 • (Wᵀ *ᵥ b) := by
    rw [hCTz, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← smul_add, Matrix.mulVec_sub,
      add_sub_cancel]
  exact (eq_kktCoeff_of_kkt_eq hW hC_surj b d hstat hcon).1.symm

/-! ### 4. Matrix `1`-Norm and Proposition 2.3 -/

/-- Discrete `ℓ¹`-norm `∑ i, |v i|` of a finite vector. -/
@[expose] def vecOneNorm {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i : Fin n, |v i|

theorem vecOneNorm_def {n : ℕ} (v : Fin n → ℝ) : vecOneNorm v = ∑ i : Fin n, |v i| := rfl

theorem vecOneNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecOneNorm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem vecOneNorm_add_le {n : ℕ} (u v : Fin n → ℝ) :
    vecOneNorm (u + v) ≤ vecOneNorm u + vecOneNorm v := by
  simp only [vecOneNorm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _

theorem vecOneNorm_sub_le {n : ℕ} (u v : Fin n → ℝ) :
    vecOneNorm (u - v) ≤ vecOneNorm u + vecOneNorm v := by
  simp only [vecOneNorm_def, Pi.sub_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ abs_sub _ _

/-- Induced matrix `1`-norm `max_j ∑_i |M_{i,j}|`. -/
@[expose] def matrixOneNorm {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) : ℝ :=
  if hc : 0 < c then
    (Finset.univ : Finset (Fin c)).sup' ⟨⟨0, hc⟩, Finset.mem_univ _⟩
      fun j ↦ ∑ i : Fin r, |M i j|
  else 0

theorem matrixOneNorm_nonneg {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) : 0 ≤ matrixOneNorm M := by
  dsimp [matrixOneNorm]; split_ifs with hc
  · exact le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.le_sup' (fun j ↦ ∑ i : Fin r, |M i j|) (Finset.mem_univ ⟨0, hc⟩))
  · exact le_rfl

theorem col_abs_sum_le_matrixOneNorm {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (j : Fin c) :
    ∑ i : Fin r, |M i j| ≤ matrixOneNorm M := by
  dsimp [matrixOneNorm]
  split_ifs with hc
  · exact Finset.le_sup' (fun k ↦ ∑ i : Fin r, |M i k|) (Finset.mem_univ j)
  · exact absurd (Fin.pos j) hc

/-- Submultiplicativity of the induced matrix `1`-norm: `‖M v‖₁ ≤ ‖M‖₁ ‖v‖₁`. -/
theorem vecOneNorm_mulVec_le {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (v : Fin c → ℝ) :
    vecOneNorm (M *ᵥ v) ≤ matrixOneNorm M * vecOneNorm v := by
  calc
    vecOneNorm (M *ᵥ v)
        = ∑ i : Fin r, |∑ j : Fin c, M i j * v j| := rfl
    _ ≤ ∑ i : Fin r, ∑ j : Fin c, |M i j| * |v j| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
    _ = ∑ j : Fin c, (∑ i : Fin r, |M i j|) * |v j| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ j : Fin c, matrixOneNorm M * |v j| :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (col_abs_sum_le_matrixOneNorm M j) (abs_nonneg _)
    _ = matrixOneNorm M * vecOneNorm v := by
        rw [← Finset.mul_sum]; rfl

private lemma kktCoeff_reindex {ι κ δ₁ δ₂ : Type*} [Fintype ι] [Fintype κ] [Fintype δ₁]
    [Fintype δ₂] [DecidableEq κ] [DecidableEq δ₁] [DecidableEq δ₂]
    (W : Matrix ι δ₁ ℝ) (C : Matrix κ δ₁ ℝ) (e : δ₂ ≃ δ₁)
    (hW : Function.Injective W.mulVec) (hC : Function.Surjective C.mulVec)
    (b : ι → ℝ) (dvec : κ → ℝ) :
    kktCoeff (W.submatrix id e) (C.submatrix id e) b dvec = (kktCoeff W C b dvec) ∘ e := by
  classical
  let W' := W.submatrix id e
  let C' := C.submatrix id e
  have hW' : Function.Injective W'.mulVec := by
    intro u v huv
    have heq : W *ᵥ (u ∘ e.symm) = W *ᵥ (v ∘ e.symm) := funext fun i ↦ by
      have hi := congrFun huv i
      simp only [W', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq] at hi
      simpa only [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e, Function.comp_apply,
        e.symm_apply_apply] using hi
    have huv' := hW heq
    ext j
    have hj := congrFun huv' (e j)
    simpa using hj
  have hC' : Function.Surjective C'.mulVec := fun y ↦ by
    obtain ⟨u, hu⟩ := hC y
    refine ⟨u ∘ e, funext fun i ↦ ?_⟩
    have hi := congrFun hu i
    simp only [C', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    rw [Equiv.sum_comp e fun x ↦ C i x * u x]
    exact hi
  let a := kktCoeff W C b dvec
  let z := kktMultiplier W C b dvec
  have hCa : C' *ᵥ (a ∘ e) = dvec := funext fun i ↦ by
    have hi := congrFun (kktCoeff_constraint hW hC b dvec) i
    simp only [C', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    rw [Equiv.sum_comp e fun x ↦ C i x * a x]
    exact hi
  have hWa : W' *ᵥ (a ∘ e) = W *ᵥ a := funext fun i ↦ by
    simp only [W', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    exact Equiv.sum_comp e fun x ↦ W i x * a x
  have hstat : (2 • (W'ᵀ * W')) *ᵥ (a ∘ e) + C'ᵀ *ᵥ z = 2 • (W'ᵀ *ᵥ b) := by
    have horig := kktCoeff_stationarity hW hC b dvec
    ext j
    have hj := congrFun horig (e j)
    have h1 : ((2 • (W'ᵀ * W')) *ᵥ (a ∘ e)) j = 2 * (W'ᵀ *ᵥ (W' *ᵥ (a ∘ e))) j := by
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    have h2 : ((2 • (Wᵀ * W)) *ᵥ a) (e j) = 2 * (Wᵀ *ᵥ (W *ᵥ a)) (e j) := by
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    change ((2 • (W'ᵀ * W')) *ᵥ (a ∘ e)) j + (C'ᵀ *ᵥ z) j = (2 • (W'ᵀ *ᵥ b)) j
    change ((2 • (Wᵀ * W)) *ᵥ a) (e j) + (Cᵀ *ᵥ z) (e j) = (2 • (Wᵀ *ᵥ b)) (e j) at hj
    rw [h1, hWa]
    rw [h2] at hj
    exact hj
  exact (eq_kktCoeff_of_kkt_eq hW' hC' b dvec hstat hCa).1.symm

private lemma vecOneNorm_triangleAvg_le {Ω : Set Vec2} [CompactSpace Ω] {M : ℕ}
    (s : Fin M → Tri2) (hs : ∀ k : Fin M, (s k).closedInterior ⊆ Ω) (f : C(Ω, ℝ)) :
    vecOneNorm (fun k ↦ triangleAvgLinearMap (s k) (hs k) f) ≤ (M : ℝ) * ‖f‖ := by
  calc
    vecOneNorm (fun k ↦ triangleAvgLinearMap (s k) (hs k) f)
        = ∑ k : Fin M, |triangleAvgLinearMap (s k) (hs k) f| := rfl
    _ ≤ ∑ _k : Fin M, ‖f‖ :=
        Finset.sum_le_sum fun k _ ↦ abs_triangleAvgLinearMap_le_norm (s k) (hs k) f
    _ = (M : ℝ) * ‖f‖ := by simp

private lemma histopolationRegressionCLM_norm_le_of_bOne {Ω : Set Vec2} [CompactSpace Ω]
    {d M N D K : ℕ} (hΩn : Ω.Nonempty)
    (B : Module.Basis (Fin D) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (hB_norm : ∀ j : Fin D, supNormOn Ω (evalVec2 (B j).1) ≤ 1)
    (t : Fin N → Tri2) (tSub : Fin M → Fin N)
    (ht_sub : ∀ i : Fin N, (t i).closedInterior ⊆ Ω)
    (e : Fin M ⊕ Fin K ≃ Fin D)
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) t).mulVec)
    (Q R₁ : Matrix (Fin M) (Fin M) ℝ) (R₂ : Matrix (Fin M) (Fin K) ℝ)
    (hQTQ : Qᵀ * Q = 1) (hR₁ : IsUnit R₁.det)
    (hQR₁ : Q * R₁ = (collocationMatrix (fun j ↦ (B j).1) (t ∘ tSub)).submatrix id
      (e ∘ Sum.inl))
    (hQR₂ : Q * R₂ = (collocationMatrix (fun j ↦ (B j).1) (t ∘ tSub)).submatrix id
      (e ∘ Sum.inr))
    (c : ℝ) (hc0 : 0 ≤ c)
    (hb₁_bd : ∀ f : C(Ω, ℝ),
      vecOneNorm ((fun i ↦ triangleAvgLinearMap (t i) (ht_sub i) f) -
        (collocationMatrix (fun j ↦ (B j).1) t).submatrix id (e ∘ Sum.inl) *ᵥ
          (R₁⁻¹ *ᵥ (Qᵀ *ᵥ (fun k ↦ triangleAvgLinearMap (t (tSub k)) (ht_sub (tSub k)) f)))) ≤
        c * ‖f‖) :
    let W := collocationMatrix (fun j ↦ (B j).1) t
    let W₁ := W.submatrix id (e ∘ Sum.inl)
    let W₂ := W.submatrix id (e ∘ Sum.inr)
    let A := W₂ - W₁ * R₁⁻¹ * R₂
    let η_d := matrixOneNorm ((Aᵀ * A)⁻¹ * Aᵀ) * c
    let ζ_d := matrixOneNorm R₁⁻¹ * ((M : ℝ) * matrixOneNorm Qᵀ + matrixOneNorm R₂ * η_d)
    ‖histopolationRegressionCLM B t tSub ht_sub‖ ≤ ζ_d + η_d := by
  intro W W₁ W₂ A η_d ζ_d
  let C := collocationMatrix (fun j ↦ (B j).1) (t ∘ tSub)
  have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQTQ
  have hW_split : W.submatrix id e = Matrix.fromCols W₁ W₂ := by ext i (j | j) <;> rfl
  have hC_split : C.submatrix id e = Matrix.fromCols (Q * R₁) (Q * R₂) := by
    ext i (j | j)
    · exact (congrFun (congrFun hQR₁ i) j).symm
    · exact (congrFun (congrFun hQR₂ i) j).symm
  have hW' : Function.Injective (Matrix.fromCols W₁ W₂).mulVec := by
    intro u v huv
    have heq : W *ᵥ (u ∘ e.symm) = W *ᵥ (v ∘ e.symm) := funext fun i ↦ by
      have hi := congrFun huv i
      rw [← hW_split] at hi
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq] at hi
      simpa only [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e, Function.comp_apply,
        e.symm_apply_apply] using hi
    have huv' := hW heq
    ext j; have hj := congrFun huv' (e j); simpa using hj
  have hC_surj : Function.Surjective C.mulVec := fun y ↦ by
    refine ⟨(Sum.elim (R₁⁻¹ *ᵥ (Qᵀ *ᵥ y)) 0) ∘ e.symm, funext fun i ↦ ?_⟩
    have hsum : (C.submatrix id e *ᵥ Sum.elim (R₁⁻¹ *ᵥ (Qᵀ *ᵥ y)) 0) i = y i := by
      rw [hC_split, Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero,
        Matrix.mulVec_mulVec _ (Q * R₁) R₁⁻¹, Matrix.mul_assoc Q R₁ R₁⁻¹,
        Matrix.mul_nonsing_inv _ hR₁, Matrix.mul_one, Matrix.mulVec_mulVec, hQQT,
        Matrix.one_mulVec]
    have hsum2 : (C *ᵥ ((Sum.elim (R₁⁻¹ *ᵥ (Qᵀ *ᵥ y)) 0) ∘ e.symm)) i =
        (C.submatrix id e *ᵥ Sum.elim (R₁⁻¹ *ᵥ (Qᵀ *ᵥ y)) 0) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      rw [← Equiv.sum_comp e]
      simp
    exact hsum2.trans hsum
  have hη_nn : 0 ≤ η_d := mul_nonneg (matrixOneNorm_nonneg _) hc0
  have hζ_nn : 0 ≤ ζ_d :=
    mul_nonneg (matrixOneNorm_nonneg _) (add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (matrixOneNorm_nonneg _))
      (mul_nonneg (matrixOneNorm_nonneg _) hη_nn))
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hζ_nn hη_nn) fun f ↦ ?_
  let b : Fin N → ℝ := fun i ↦ triangleAvgLinearMap (t i) (ht_sub i) f
  let dvec : Fin M → ℝ := fun k ↦ triangleAvgLinearMap (t (tSub k)) (ht_sub (tSub k)) f
  let b₁ : Fin N → ℝ := b - W₁ *ᵥ (R₁⁻¹ *ᵥ (Qᵀ *ᵥ dvec))
  let a₂ : Fin K → ℝ := (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b₁)
  let a₁ : Fin M → ℝ := R₁⁻¹ *ᵥ (Qᵀ *ᵥ dvec - R₂ *ᵥ a₂)
  have ha_split : kktCoeff W C b dvec ∘ e = Sum.elim a₁ a₂ := by
    rw [← kktCoeff_reindex W C e hW hC_surj b dvec, hW_split, hC_split]
    exact kktCoeff_eq_direct_elimination hQTQ hR₁ hW' b dvec
  have hd_norm : vecOneNorm dvec ≤ (M : ℝ) * ‖f‖ :=
    vecOneNorm_triangleAvg_le (t ∘ tSub) (fun k ↦ ht_sub (tSub k)) f
  have ha₂_norm : vecOneNorm a₂ ≤ η_d * ‖f‖ := by
    have hprod : a₂ = ((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ b₁ := by
      dsimp only [a₂]; rw [Matrix.mulVec_mulVec]
    rw [hprod]
    exact (vecOneNorm_mulVec_le _ _).trans
      ((mul_le_mul_of_nonneg_left (hb₁_bd f) (matrixOneNorm_nonneg _)).trans_eq (by
        dsimp only [η_d]; ring))
  have ha₁_norm : vecOneNorm a₁ ≤ ζ_d * ‖f‖ := by
    calc
      vecOneNorm a₁ ≤ matrixOneNorm R₁⁻¹ * vecOneNorm (Qᵀ *ᵥ dvec - R₂ *ᵥ a₂) :=
          vecOneNorm_mulVec_le _ _
      _ ≤ matrixOneNorm R₁⁻¹ * (vecOneNorm (Qᵀ *ᵥ dvec) + vecOneNorm (R₂ *ᵥ a₂)) :=
          mul_le_mul_of_nonneg_left (vecOneNorm_sub_le _ _) (matrixOneNorm_nonneg _)
      _ ≤ matrixOneNorm R₁⁻¹ *
            (matrixOneNorm Qᵀ * vecOneNorm dvec + matrixOneNorm R₂ * vecOneNorm a₂) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (vecOneNorm_mulVec_le _ _) (vecOneNorm_mulVec_le _ _))
            (matrixOneNorm_nonneg _)
      _ ≤ matrixOneNorm R₁⁻¹ *
            (matrixOneNorm Qᵀ * ((M : ℝ) * ‖f‖) + matrixOneNorm R₂ * (η_d * ‖f‖)) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hd_norm (matrixOneNorm_nonneg _))
            (mul_le_mul_of_nonneg_left ha₂_norm (matrixOneNorm_nonneg _)))
            (matrixOneNorm_nonneg _)
      _ = ζ_d * ‖f‖ := by dsimp only [ζ_d]; ring
  have hΩ : IsCompact Ω := isCompact_iff_compactSpace.mpr inferInstance
  change ‖polyToContinuousMap Ω (histopolationRegressionPolyOp B t tSub ht_sub f)‖ ≤ _
  rw [norm_polyToContinuousMap_eq_supNormOn hΩn]
  refine supNormOn_le hΩn fun x hx ↦ ?_
  rw [histopolationRegressionPolyOp_def, Submodule.coe_sum, evalVec2_eq_leval, map_sum]
  calc
    |∑ j : Fin D, MvPolynomial.leval (fun k ↦ x k)
          (kktCoeff W C b dvec j • B j : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d)|
        ≤ ∑ j : Fin D, |kktCoeff W C b dvec j| * |evalVec2 (B j).1 x| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [Submodule.coe_smul, map_smul, smul_eq_mul, ← evalVec2_eq_leval, abs_mul]
    _ ≤ ∑ j : Fin D, |kktCoeff W C b dvec j| * 1 := by
        refine Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (abs_le_supNormOn hΩ (continuous_evalVec2 (B j).1).continuousOn hx).trans (hB_norm j)
    _ = vecOneNorm a₁ + vecOneNorm a₂ := by
        simp_rw [mul_one]
        rw [← Equiv.sum_comp e fun j ↦ |kktCoeff W C b dvec j|]
        change ∑ u : Fin M ⊕ Fin K, |(kktCoeff W C b dvec ∘ e) u| = _
        rw [ha_split, Fintype.sum_sum_type]
        rfl
    _ ≤ ζ_d * ‖f‖ + η_d * ‖f‖ := add_le_add ha₁_norm ha₂_norm
    _ = (ζ_d + η_d) * ‖f‖ := by ring

/-- Matrix `1`-norm operator-norm bound: when the basis polynomials `{B_j}` satisfy
`max_j ‖B_j‖_∞ ≤ 1` on `Ω` and `C = Q [R₁, R₂]` under column split `e : Fin M ⊕ Fin K ≃ Fin D`
(`Qᵀ Q = 1`, `R₁` invertible, `W` full column rank), the operator norm of
`histopolationRegressionCLM` is bounded by `ζ_d + η_d`, with `N = #𝒯_N` (the true length of
`b(f) ∈ ℝ^N`). -/
theorem histopolationRegressionCLM_norm_le {Ω : Set Vec2} [CompactSpace Ω]
    {d M N D K : ℕ} (hΩn : Ω.Nonempty)
    (B : Module.Basis (Fin D) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (hB_norm : ∀ j : Fin D, supNormOn Ω (evalVec2 (B j).1) ≤ 1)
    (t : Fin N → Tri2) (tSub : Fin M → Fin N)
    (ht_sub : ∀ i : Fin N, (t i).closedInterior ⊆ Ω)
    (e : Fin M ⊕ Fin K ≃ Fin D)
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) t).mulVec)
    (Q R₁ : Matrix (Fin M) (Fin M) ℝ) (R₂ : Matrix (Fin M) (Fin K) ℝ)
    (hQTQ : Qᵀ * Q = 1) (hR₁ : IsUnit R₁.det)
    (hQR₁ : Q * R₁ = (collocationMatrix (fun j ↦ (B j).1) (t ∘ tSub)).submatrix id
      (e ∘ Sum.inl))
    (hQR₂ : Q * R₂ = (collocationMatrix (fun j ↦ (B j).1) (t ∘ tSub)).submatrix id
      (e ∘ Sum.inr)) :
    let W := collocationMatrix (fun j ↦ (B j).1) t
    let W₁ := W.submatrix id (e ∘ Sum.inl)
    let W₂ := W.submatrix id (e ∘ Sum.inr)
    let A := W₂ - W₁ * R₁⁻¹ * R₂
    let η_d := matrixOneNorm ((Aᵀ * A)⁻¹ * Aᵀ) *
      ((N : ℝ) + (M : ℝ) * matrixOneNorm (W₁ * R₁⁻¹ * Qᵀ))
    let ζ_d := matrixOneNorm R₁⁻¹ * ((M : ℝ) * matrixOneNorm Qᵀ + matrixOneNorm R₂ * η_d)
    ‖histopolationRegressionCLM B t tSub ht_sub‖ ≤ ζ_d + η_d := by
  intro W W₁ W₂ A η_d ζ_d
  refine histopolationRegressionCLM_norm_le_of_bOne hΩn B hB_norm t tSub ht_sub e hW Q R₁ R₂ hQTQ
    hR₁ hQR₁ hQR₂ ((N : ℝ) + (M : ℝ) * matrixOneNorm (W₁ * R₁⁻¹ * Qᵀ))
    (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (matrixOneNorm_nonneg _)))
    fun f ↦ ?_
  let b : Fin N → ℝ := fun i ↦ triangleAvgLinearMap (t i) (ht_sub i) f
  let dvec : Fin M → ℝ := fun k ↦ triangleAvgLinearMap (t (tSub k)) (ht_sub (tSub k)) f
  have hb_norm : vecOneNorm b ≤ (N : ℝ) * ‖f‖ := vecOneNorm_triangleAvg_le t ht_sub f
  have hd_norm : vecOneNorm dvec ≤ (M : ℝ) * ‖f‖ :=
    vecOneNorm_triangleAvg_le (t ∘ tSub) (fun k ↦ ht_sub (tSub k)) f
  have hterm : W₁ *ᵥ (R₁⁻¹ *ᵥ (Qᵀ *ᵥ dvec)) = (W₁ * R₁⁻¹ * Qᵀ) *ᵥ dvec := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  calc
    vecOneNorm (b - W₁ *ᵥ (R₁⁻¹ *ᵥ (Qᵀ *ᵥ dvec)))
        ≤ vecOneNorm b + vecOneNorm (W₁ *ᵥ (R₁⁻¹ *ᵥ (Qᵀ *ᵥ dvec))) := vecOneNorm_sub_le _ _
    _ ≤ (N : ℝ) * ‖f‖ + matrixOneNorm (W₁ * R₁⁻¹ * Qᵀ) * vecOneNorm dvec := by
        rw [hterm]; exact add_le_add hb_norm (vecOneNorm_mulVec_le _ _)
    _ ≤ (N : ℝ) * ‖f‖ + matrixOneNorm (W₁ * R₁⁻¹ * Qᵀ) * ((M : ℝ) * ‖f‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hd_norm (matrixOneNorm_nonneg _))
    _ = ((N : ℝ) + (M : ℝ) * matrixOneNorm (W₁ * R₁⁻¹ * Qᵀ)) * ‖f‖ := by ring

/-- Sharper `(N - M)` variant of the matrix `1`-norm operator-norm bound when
`tSub : Fin M → Fin N` is injective: exact interpolation on `t ∘ tSub` cancels the `M` rows in
`Set.range tSub` of `b₁ = b - W₁ R₁⁻¹ Qᵀ d`, replacing `N` by `N - M` in `η_d`. -/
theorem histopolationRegressionCLM_norm_le_sharp {Ω : Set Vec2} [CompactSpace Ω]
    {d M N D K : ℕ} (hΩn : Ω.Nonempty)
    (B : Module.Basis (Fin D) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (hB_norm : ∀ j : Fin D, supNormOn Ω (evalVec2 (B j).1) ≤ 1)
    (t : Fin N → Tri2) (tSub : Fin M → Fin N) (htSub_inj : Function.Injective tSub)
    (ht_sub : ∀ i : Fin N, (t i).closedInterior ⊆ Ω)
    (e : Fin M ⊕ Fin K ≃ Fin D)
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) t).mulVec)
    (Q R₁ : Matrix (Fin M) (Fin M) ℝ) (R₂ : Matrix (Fin M) (Fin K) ℝ)
    (hQTQ : Qᵀ * Q = 1) (hR₁ : IsUnit R₁.det)
    (hQR₁ : Q * R₁ = (collocationMatrix (fun j ↦ (B j).1) (t ∘ tSub)).submatrix id
      (e ∘ Sum.inl))
    (hQR₂ : Q * R₂ = (collocationMatrix (fun j ↦ (B j).1) (t ∘ tSub)).submatrix id
      (e ∘ Sum.inr)) :
    let W := collocationMatrix (fun j ↦ (B j).1) t
    let W₁ := W.submatrix id (e ∘ Sum.inl)
    let W₂ := W.submatrix id (e ∘ Sum.inr)
    let A := W₂ - W₁ * R₁⁻¹ * R₂
    let η_d := matrixOneNorm ((Aᵀ * A)⁻¹ * Aᵀ) *
      (((N - M : ℕ) : ℝ) + (M : ℝ) * matrixOneNorm (W₁ * R₁⁻¹ * Qᵀ))
    let ζ_d := matrixOneNorm R₁⁻¹ * ((M : ℝ) * matrixOneNorm Qᵀ + matrixOneNorm R₂ * η_d)
    ‖histopolationRegressionCLM B t tSub ht_sub‖ ≤ ζ_d + η_d := by
  intro W W₁ W₂ A η_d ζ_d
  have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQTQ
  refine histopolationRegressionCLM_norm_le_of_bOne hΩn B hB_norm t tSub ht_sub e hW Q R₁ R₂ hQTQ
    hR₁ hQR₁ hQR₂ (((N - M : ℕ) : ℝ) + (M : ℝ) * matrixOneNorm (W₁ * R₁⁻¹ * Qᵀ))
    (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (matrixOneNorm_nonneg _)))
    fun f ↦ ?_
  let b : Fin N → ℝ := fun i ↦ triangleAvgLinearMap (t i) (ht_sub i) f
  let dvec : Fin M → ℝ := fun k ↦ triangleAvgLinearMap (t (tSub k)) (ht_sub (tSub k)) f
  let b₁ : Fin N → ℝ := b - W₁ *ᵥ (R₁⁻¹ *ᵥ (Qᵀ *ᵥ dvec))
  have hb₁_zero : ∀ k : Fin M, b₁ (tSub k) = 0 := fun k ↦ by
    dsimp only [b₁, Pi.sub_apply]
    have hrow_eq : ∀ j : Fin M, W₁ (tSub k) j = (Q * R₁) k j := fun j ↦
      (congrFun (congrFun hQR₁ k) j).symm
    have hrow : (W₁ *ᵥ (R₁⁻¹ *ᵥ (Qᵀ *ᵥ dvec))) (tSub k) =
        ((Q * R₁) *ᵥ (R₁⁻¹ *ᵥ (Qᵀ *ᵥ dvec))) k := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hrow_eq j]
    rw [hrow, Matrix.mulVec_mulVec _ (Q * R₁) R₁⁻¹, Matrix.mul_assoc Q R₁ R₁⁻¹,
      Matrix.mul_nonsing_inv _ hR₁, Matrix.mul_one, Matrix.mulVec_mulVec, hQQT, Matrix.one_mulVec]
    exact sub_self _
  have hd_norm : vecOneNorm dvec ≤ (M : ℝ) * ‖f‖ :=
    vecOneNorm_triangleAvg_le (t ∘ tSub) (fun k ↦ ht_sub (tSub k)) f
  let S_rest : Finset (Fin N) := Finset.univ \ Finset.univ.image tSub
  have hS_card : S_rest.card = N - M := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective Finset.univ htSub_inj, Finset.card_univ, Fintype.card_fin]
  have hsum_split : vecOneNorm b₁ = ∑ i ∈ S_rest, |b₁ i| := by
    rw [vecOneNorm_def, ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image tSub))]
    have hzero_img : ∑ i ∈ Finset.univ.image tSub, |b₁ i| = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
        rw [hb₁_zero k, abs_zero]
    rw [hzero_img, add_zero]
  have hterm : W₁ *ᵥ (R₁⁻¹ *ᵥ (Qᵀ *ᵥ dvec)) = (W₁ * R₁⁻¹ * Qᵀ) *ᵥ dvec := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hrest_le : ∑ i ∈ S_rest, |b₁ i| ≤
      ∑ i ∈ S_rest, |b i| + ∑ i : Fin N, |((W₁ * R₁⁻¹ * Qᵀ) *ᵥ dvec) i| := by
    calc
      ∑ i ∈ S_rest, |b₁ i|
          ≤ ∑ i ∈ S_rest, (|b i| + |((W₁ * R₁⁻¹ * Qᵀ) *ᵥ dvec) i|) :=
            Finset.sum_le_sum fun i _ ↦ by
              dsimp only [b₁, Pi.sub_apply]
              rw [← hterm]
              exact abs_sub _ _
      _ = ∑ i ∈ S_rest, |b i| + ∑ i ∈ S_rest, |((W₁ * R₁⁻¹ * Qᵀ) *ᵥ dvec) i| :=
          Finset.sum_add_distrib
      _ ≤ ∑ i ∈ S_rest, |b i| + ∑ i : Fin N, |((W₁ * R₁⁻¹ * Qᵀ) *ᵥ dvec) i| :=
          add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ abs_nonneg _)
  calc
    vecOneNorm b₁ = ∑ i ∈ S_rest, |b₁ i| := hsum_split
    _ ≤ ∑ i ∈ S_rest, |b i| + vecOneNorm ((W₁ * R₁⁻¹ * Qᵀ) *ᵥ dvec) := hrest_le
    _ ≤ (S_rest.card : ℝ) * ‖f‖ + matrixOneNorm (W₁ * R₁⁻¹ * Qᵀ) * vecOneNorm dvec := by
        refine add_le_add ?_ (vecOneNorm_mulVec_le _ _)
        calc
          ∑ i ∈ S_rest, |b i| ≤ ∑ _i ∈ S_rest, ‖f‖ :=
              Finset.sum_le_sum fun i _ ↦ abs_triangleAvgLinearMap_le_norm (t i) (ht_sub i) f
          _ = (S_rest.card : ℝ) * ‖f‖ := by simp
    _ ≤ ((N - M : ℕ) : ℝ) * ‖f‖ + matrixOneNorm (W₁ * R₁⁻¹ * Qᵀ) * ((M : ℝ) * ‖f‖) := by
        rw [hS_card]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hd_norm (matrixOneNorm_nonneg _))
    _ = (((N - M : ℕ) : ℝ) + (M : ℝ) * matrixOneNorm (W₁ * R₁⁻¹ * Qᵀ)) * ‖f‖ := by ring

/-- When `tSub : Fin M → Fin N` is injective and `N ≤ D + M`, `(N - M : ℕ) ≤ D` holds, so the
literal `D`-formula `‖histopolationRegressionCLM‖ ≤ ζ_d + η_d` with `D` in place of `N - M` holds
unconditionally. -/
theorem histopolationRegressionCLM_norm_le_of_le_add {Ω : Set Vec2} [CompactSpace Ω]
    {d M N D K : ℕ} (hΩn : Ω.Nonempty)
    (B : Module.Basis (Fin D) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (hB_norm : ∀ j : Fin D, supNormOn Ω (evalVec2 (B j).1) ≤ 1)
    (t : Fin N → Tri2) (tSub : Fin M → Fin N) (htSub_inj : Function.Injective tSub)
    (hND : N ≤ D + M)
    (ht_sub : ∀ i : Fin N, (t i).closedInterior ⊆ Ω)
    (e : Fin M ⊕ Fin K ≃ Fin D)
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) t).mulVec)
    (Q R₁ : Matrix (Fin M) (Fin M) ℝ) (R₂ : Matrix (Fin M) (Fin K) ℝ)
    (hQTQ : Qᵀ * Q = 1) (hR₁ : IsUnit R₁.det)
    (hQR₁ : Q * R₁ = (collocationMatrix (fun j ↦ (B j).1) (t ∘ tSub)).submatrix id
      (e ∘ Sum.inl))
    (hQR₂ : Q * R₂ = (collocationMatrix (fun j ↦ (B j).1) (t ∘ tSub)).submatrix id
      (e ∘ Sum.inr)) :
    let W := collocationMatrix (fun j ↦ (B j).1) t
    let A := W.submatrix id (e ∘ Sum.inr) - W.submatrix id (e ∘ Sum.inl) * R₁⁻¹ * R₂
    let η_d := matrixOneNorm ((Aᵀ * A)⁻¹ * Aᵀ) *
      ((D : ℝ) + (M : ℝ) * matrixOneNorm (W.submatrix id (e ∘ Sum.inl) * R₁⁻¹ * Qᵀ))
    let ζ_d := matrixOneNorm R₁⁻¹ * ((M : ℝ) * matrixOneNorm Qᵀ + matrixOneNorm R₂ * η_d)
    ‖histopolationRegressionCLM B t tSub ht_sub‖ ≤ ζ_d + η_d := by
  intro W A η_d ζ_d
  have hsharp := histopolationRegressionCLM_norm_le_sharp hΩn B hB_norm t tSub htSub_inj ht_sub e
    hW Q R₁ R₂ hQTQ hR₁ hQR₁ hQR₂
  dsimp only at hsharp
  have hsub_le : ((N - M : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.sub_le_iff_le_add.mpr hND
  have hη_le : matrixOneNorm ((Aᵀ * A)⁻¹ * Aᵀ) *
      (((N - M : ℕ) : ℝ) + (M : ℝ) * matrixOneNorm (W.submatrix id (e ∘ Sum.inl) * R₁⁻¹ * Qᵀ)) ≤
        η_d :=
    mul_le_mul_of_nonneg_left (add_le_add hsub_le le_rfl) (matrixOneNorm_nonneg _)
  have hζ_le : matrixOneNorm R₁⁻¹ * ((M : ℝ) * matrixOneNorm Qᵀ + matrixOneNorm R₂ *
      (matrixOneNorm ((Aᵀ * A)⁻¹ * Aᵀ) *
        (((N - M : ℕ) : ℝ) +
          (M : ℝ) * matrixOneNorm (W.submatrix id (e ∘ Sum.inl) * R₁⁻¹ * Qᵀ)))) ≤ ζ_d :=
    mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hη_le (matrixOneNorm_nonneg _)))
      (matrixOneNorm_nonneg _)
  exact hsharp.trans (add_le_add hζ_le hη_le)

/-- Counterexample to the bound `‖b(f)‖₁ ≤ D ‖f‖_∞`: on the regular Friedrichs–Keller
triangulation of `[-1, 1]²` with `n = 2` (`N = 8` triangles), taking `d = 2`
(`D = paduaDim 2 = 6 < 8 = N`) and `f ≡ 1`, we have `‖b(1)‖₁ = 8 > 6 = D ‖1‖_∞`. -/
theorem b_norm_one_gt_D_example :
    let 𝒯 := friedrichsKellerTriangulation 2 (by omega)
    let f : C(paduaSquare, ℝ) := ContinuousMap.const paduaSquare 1
    let b : Fin (2 * 2 ^ 2) → ℝ :=
      fun i ↦ triangleAvgLinearMap (𝒯.cells i) (𝒯.closedInterior_subset i) f
    (paduaDim 2 : ℝ) * ‖f‖ < vecOneNorm b := by
  dsimp only
  have hb : ∀ i : Fin (2 * 2 ^ 2),
      triangleAvgLinearMap ((friedrichsKellerTriangulation 2 (by omega)).cells i)
        ((friedrichsKellerTriangulation 2 (by omega)).closedInterior_subset i)
        (ContinuousMap.const paduaSquare 1) = 1 :=
    fun i ↦ triangleAvgLinearMap_const _ _ 1
  have hf_norm : ‖ContinuousMap.const paduaSquare (1 : ℝ)‖ = 1 := by
    refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by norm_num) ?_
    have hmem : vec2 0 0 ∈ paduaSquare := by simp [mem_paduaSquare_iff]
    have h1 := ContinuousMap.norm_coe_le_norm (ContinuousMap.const paduaSquare (1 : ℝ))
      ⟨vec2 0 0, hmem⟩
    rw [ContinuousMap.const_apply, norm_one] at h1
    exact h1
  have hD : paduaDim 2 = 6 := by decide
  rw [vecOneNorm_def]
  simp_rw [hb, abs_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, hD, hf_norm]
  norm_num

end Papers.arxiv_2506_03025
end

