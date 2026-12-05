module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Onisk, Malena Sabaté Landman,
   "Iterative Refinement and Flexible Iteratively Reweighed Solvers for Linear Inverse Problems
   with Sparse Solutions", arXiv:2502.02303v1, https://arxiv.org/abs/2502.02303. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2502_02303.InverseProblem

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Smoothed Majorants and Weighted Tikhonov Objectives (`arXiv:2502.02303v1`)

This module formalizes (under standard Lean axioms) Sections 2.1 and 5 of Onisk and Sabaté Landman
(`arXiv:2502.02303v1`): the smoothed iteratively reweighted norm (IRN) weight matrices, quadratic
tangent majorants, weighted Tikhonov subproblems, and exact IRN majorization-minimization recursion
on `EuclideanSpace ℝ n`, building on `Papers.«arxiv-2502.02303».InverseProblem`.

## Main declarations

- `Papers.«arxiv-2502.02303».irnSmoothWeightEntry`,
  `Papers.«arxiv-2502.02303».irnSmoothWeightMatrix`,
  `Papers.«arxiv-2502.02303».irnSmoothFunctional`,
  `Papers.«arxiv-2502.02303».irnSmoothMajorant`: smoothed IRN weights
  $[\widetilde{W}(u)]_{ii} = (u_i^2 + \tau^2)^{(p - 2)/4}$ (strictly positive, symmetric,
  positive definite, invertible, and kernel-preserving for $\tau \ne 0$), smoothed $\ell_p$
  functional, and global smooth quadratic tangent majorant (value match, everywhere Fréchet
  derivative / gradient match, global upper bound with strict inequality when $p < 2$, and strict
  convexity of $t \mapsto (t^2 + \tau^2)^{p/2}$ for $1 \le p$ and $\tau \ne 0$).
- `Papers.«arxiv-2502.02303».irnWeightedObj`, `Papers.«arxiv-2502.02303».irnWeightedGram`,
  `Papers.«arxiv-2502.02303».irnWeightedSol`, `Papers.«arxiv-2502.02303».irnTrueSmoothedObj`,
  `Papers.«arxiv-2502.02303».irnTrueMajorantObj`, `Papers.«arxiv-2502.02303».irnLiteralT`,
  `Papers.«arxiv-2502.02303».irnExactStep`, `Papers.«arxiv-2502.02303».irnExactSeq`:
  weighted Tikhonov subproblem $T_k(x) = \|A x - b\|_2^2 + \lambda \|W L x\|_2^2$ (positive
  definite normal matrix, unique global minimizer, normal equations, and exact quadratic excess
  identity), true smoothed Tikhonov objective and its tangent majorant (with unique global
  minimizer for $1 \le p \le 2$ and $\tau \ne 0$), literal $T(x)$ functional, and exact IRN
  majorization-minimization recursion with monotone objective decrease.

## Source correspondence

- `\label{eq:l1weightssmooth}`, `\label{recursion}`
  (`main_final.tex`, Section 2.1) and `\label{eq:T}`,
  `\label{eq:Tk}` (Section 5): `irnSmoothWeightEntry`, `irnSmoothWeightMatrix`,
  `posDef_irnSmoothWeightMatrix`, `isUnit_irnSmoothWeightMatrix`,
  `inv_irnSmoothWeightMatrix`, `ker_irnSmoothWeightMatrix_mul`, `irnSmoothFunctional`,
  `irnSmoothMajorant`, `irnSmoothMajorant_self`, `hasFDerivAt_irnSmoothMajorant`,
  `hasFDerivAt_irnSmoothFunctional`, `fderiv_irnSmoothMajorant_eq_irnSmoothFunctional`,
  `gradient_irnSmoothMajorant_eq_irnSmoothFunctional`,
  `irnSmoothFunctional_le_irnSmoothMajorant`, `irnSmoothFunctional_lt_irnSmoothMajorant`,
  `strictConvexOn_rpow_sq_add_sq`, `irnWeightedObj`, `irnWeightedGram`, `irnWeightedSol`,
  `posDef_irnWeightedGram`, `irnWeightedSol_normal_eq`, `irnWeightedObj_sub_irnWeightedSol`,
  `existsUnique_isMin_irnWeightedObj`, `irnTrueSmoothedObj`, `irnTrueMajorantObj`,
  `irnTrueSmoothedObj_le_of_irnWeightedObj_le`, `existsUnique_isMin_irnTrueSmoothedObj`,
  `irnLiteralT`, `irnExactStep`, `irnExactSeq`, `irnTrueSmoothedObj_irnExactSeq_antitone`.

-/

@[expose] public section

open Filter Matrix Metric Set
open scoped ComplexOrder Gradient InnerProductSpace Topology

namespace Papers.arxiv_2502_02303

/-! ### 1. Private analytical and linear-algebraic helpers -/

section Helpers

private lemma rpow_le_tangent_of_le_one {q a b : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (ha : 0 ≤ a) (hb : 0 < b) :
    a ^ q ≤ q * b ^ (q - 1) * a + (1 - q) * b ^ q := by
  have hconc := Real.concaveOn_rpow hq0.le hq1
  have hderiv := Real.hasDerivAt_rpow_const (x := b) (p := q) (Or.inl hb.ne')
  have hbq : b ^ (q - 1) * b = b ^ q := by
    simpa [sub_add_cancel] using (Real.rpow_add hb (q - 1) 1).symm
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hsl := hconc.le_slope_of_hasDerivAt ha hb.le hab hderiv
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hab)] at hsl
    nlinarith [hbq]
  · nlinarith [hbq]
  · have hsl := hconc.slope_le_of_hasDerivAt hb.le ha hba hderiv
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hba)] at hsl
    nlinarith [hbq]

private lemma rpow_lt_tangent_of_lt_one {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≠ b) :
    a ^ q < q * b ^ (q - 1) * a + (1 - q) * b ^ q := by
  have hconc := Real.strictConcaveOn_rpow hq0 hq1
  have hderiv := Real.hasDerivAt_rpow_const (x := b) (p := q) (Or.inl hb.ne')
  have hbq : b ^ (q - 1) * b = b ^ q := by
    simpa [sub_add_cancel] using (Real.rpow_add hb (q - 1) 1).symm
  rcases hab.lt_or_gt with hlt | hgt
  · have hsl := hconc.lt_slope_of_hasDerivAt ha hb.le hlt hderiv
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at hsl
    nlinarith [hbq]
  · have hsl := hconc.slope_lt_of_hasDerivAt hb.le ha hgt hderiv
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at hsl
    nlinarith [hbq]

private lemma one_div_p_rpow_le_majorant {p a b : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    (ha : 0 ≤ a) (hb : 0 < b) :
    (1 / p) * a ^ (p / 2) ≤
      (1 / 2) * b ^ ((p - 2) / 2) * a + (1 / p - 1 / 2) * b ^ (p / 2) := by
  have htan := rpow_le_tangent_of_le_one (by positivity : 0 < p / 2) (by linarith) ha hb
  have hexp : p / 2 - 1 = (p - 2) / 2 := by ring
  rw [hexp] at htan
  have hmul := mul_le_mul_of_nonneg_left htan (by positivity : 0 ≤ 1 / p)
  have hcalc : (1 / p) * (p / 2 * b ^ ((p - 2) / 2) * a + (1 - p / 2) * b ^ (p / 2)) =
      (1 / 2) * b ^ ((p - 2) / 2) * a + (1 / p - 1 / 2) * b ^ (p / 2) := by field_simp [hp0.ne']
  linarith

private lemma one_div_p_rpow_lt_majorant {p a b : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≠ b) :
    (1 / p) * a ^ (p / 2) <
      (1 / 2) * b ^ ((p - 2) / 2) * a + (1 / p - 1 / 2) * b ^ (p / 2) := by
  have htan := rpow_lt_tangent_of_lt_one (by positivity : 0 < p / 2) (by linarith) ha hb hab
  have hexp : p / 2 - 1 = (p - 2) / 2 := by ring
  rw [hexp] at htan
  have hmul := mul_lt_mul_of_pos_left htan (by positivity : 0 < 1 / p)
  have hcalc : (1 / p) * (p / 2 * b ^ ((p - 2) / 2) * a + (1 - p / 2) * b ^ (p / 2)) =
      (1 / 2) * b ^ ((p - 2) / 2) * a + (1 / p - 1 / 2) * b ^ (p / 2) := by field_simp [hp0.ne']
  linarith

private lemma norm_diagonal_toEuclideanLin_sq {s : Type*} [Fintype s] [DecidableEq s]
    (d : s → ℝ) (u : EuclideanSpace ℝ s) :
    ‖(Matrix.diagonal d).toEuclideanLin u‖ ^ 2 = ∑ i, (d i * u i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (Matrix.diagonal d).toEuclideanLin u i = d i * u i := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  rw [h1, Real.norm_eq_abs, sq_abs]


private lemma norm_combo_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
  have ha2 : a ^ 2 = a * (1 - b) := by nlinarith
  have hb2 : b ^ 2 = b * (1 - a) := by nlinarith
  nlinarith

private lemma unique_of_strictConvexOn_univ {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : StrictConvexOn ℝ univ f) {x y : E}
    (hx : ∀ z, f x ≤ f z) (hy : ∀ z, f y ≤ f z) : x = y := by
  by_contra hxy
  have hmid := hf.2 (mem_univ x) (mem_univ y) hxy
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  linarith [hx ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y), le_antisymm (hx y) (hy x)]

private lemma hasGradientAt_half_weighted_norm_sq {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (W : Matrix s s ℝ) (L : Matrix s n ℝ) (x : EuclideanSpace ℝ n) :
    HasGradientAt (fun y : EuclideanSpace ℝ n ↦
      (1 / 2 : ℝ) * ‖W.toEuclideanLin (L.toEuclideanLin y)‖ ^ 2)
      ((Lᵀ * Wᵀ * W * L).toEuclideanLin x) x := by
  let M : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ s :=
    (W * L).toEuclideanLin.toContinuousLinearMap
  have hfn : (fun y : EuclideanSpace ℝ n ↦
      (1 / 2 : ℝ) * ‖W.toEuclideanLin (L.toEuclideanLin y)‖ ^ 2) =
      fun y ↦ (1 / 2 : ℝ) * ‖M y‖ ^ 2 := by
    ext y; simp [M, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hfn, hasGradientAt_iff_hasFDerivAt]
  refine ((M.hasFDerivAt.norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hadj := (W * L).toEuclideanLin_conjTranspose_eq_adjoint
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  have hinner : ⟪M x, M v⟫_ℝ = ⟪(Lᵀ * Wᵀ * W * L).toEuclideanLin x, v⟫_ℝ := by
    change ⟪(W * L).toEuclideanLin x, (W * L).toEuclideanLin v⟫_ℝ = _
    rw [← LinearMap.adjoint_inner_left, ← hadj]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.transpose_mul, Matrix.mul_assoc]
  linarith

end Helpers

/-! ### 2. Smoothed IRN weights & smoothed quadratic tangent majorant (Section 2.1) -/

section SmoothedIRN

/-- Smoothed scalar IRN weight $(t^2 + \tau^2)^{(p - 2)/4}$. -/
noncomputable def irnSmoothWeightEntry (p tau t : ℝ) : ℝ :=
  (t ^ 2 + tau ^ 2) ^ ((p - 2) / 4)

/-- Definitional unfolding of `irnSmoothWeightEntry`. -/
theorem irnSmoothWeightEntry_def (p tau t : ℝ) :
    irnSmoothWeightEntry p tau t = (t ^ 2 + tau ^ 2) ^ ((p - 2) / 4) := rfl

/-- Nonnegativity of `irnSmoothWeightEntry` for all $p, \tau, t \in \mathbb{R}$. -/
theorem irnSmoothWeightEntry_nonneg (p tau t : ℝ) : 0 ≤ irnSmoothWeightEntry p tau t :=
  Real.rpow_nonneg (by positivity) _

@[simp, grind =]
theorem irnSmoothWeightEntry_zero_tau (p t : ℝ) :
    irnSmoothWeightEntry p 0 t = irnRawWeightEntry p t := by
  simp [irnSmoothWeightEntry, irnRawWeightEntry_def, sq_abs]

@[simp, grind =]
theorem irnSmoothWeightEntry_neg_tau (p tau t : ℝ) :
    irnSmoothWeightEntry p (-tau) t = irnSmoothWeightEntry p tau t := by
  simp [irnSmoothWeightEntry]

@[simp, grind =]
theorem irnSmoothWeightEntry_neg_arg (p tau t : ℝ) :
    irnSmoothWeightEntry p tau (-t) = irnSmoothWeightEntry p tau t := by
  simp [irnSmoothWeightEntry]

/-- For $\tau \ne 0$, every smoothed weight entry is strictly positive. -/
theorem irnSmoothWeightEntry_pos (p : ℝ) {tau : ℝ} (htau : tau ≠ 0) (t : ℝ) :
    0 < irnSmoothWeightEntry p tau t :=
  Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_ne_zero htau)) _

/-- For $\tau \ne 0$, `(irnSmoothWeightEntry p tau t) ^ 2 = (t ^ 2 + tau ^ 2) ^ ((p - 2) / 2)`. -/
theorem irnSmoothWeightEntry_sq (p : ℝ) {tau : ℝ} (htau : tau ≠ 0) (t : ℝ) :
    irnSmoothWeightEntry p tau t ^ 2 = (t ^ 2 + tau ^ 2) ^ ((p - 2) / 2) := by
  have hpos : 0 < t ^ 2 + tau ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_ne_zero htau)
  rw [irnSmoothWeightEntry, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; ring_nf

/-- For $\tau \ne 0$, `(irnSmoothWeightEntry p tau t)⁻¹ = (t ^ 2 + tau ^ 2) ^ ((2 - p) / 4)`. -/
theorem irnSmoothWeightEntry_inv (p : ℝ) {tau : ℝ} (htau : tau ≠ 0) (t : ℝ) :
    (irnSmoothWeightEntry p tau t)⁻¹ = (t ^ 2 + tau ^ 2) ^ ((2 - p) / 4) := by
  have hpos : 0 < t ^ 2 + tau ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_ne_zero htau)
  rw [irnSmoothWeightEntry, ← Real.rpow_neg hpos.le]; ring_nf

/-- Smoothed diagonal IRN weight matrix
$\widetilde{W}(u) = \mathrm{diag}_i\big((u_i^2 + \tau^2)^{(p - 2)/4}\big)$. -/
noncomputable def irnSmoothWeightMatrix {s : Type*} [DecidableEq s]
    (p tau : ℝ) (u : EuclideanSpace ℝ s) : Matrix s s ℝ :=
  Matrix.diagonal fun i ↦ irnSmoothWeightEntry p tau (u i)

/-- Definitional unfolding of `irnSmoothWeightMatrix`. -/
theorem irnSmoothWeightMatrix_def {s : Type*} [DecidableEq s] (p tau : ℝ)
    (u : EuclideanSpace ℝ s) :
    irnSmoothWeightMatrix p tau u = Matrix.diagonal fun i ↦ irnSmoothWeightEntry p tau (u i) := rfl

@[simp, grind =]
theorem irnSmoothWeightMatrix_apply_same {s : Type*} [DecidableEq s] (p tau : ℝ)
    (u : EuclideanSpace ℝ s) (i : s) :
    irnSmoothWeightMatrix p tau u i i = irnSmoothWeightEntry p tau (u i) := by
  simp [irnSmoothWeightMatrix]

@[simp, grind =]
theorem irnSmoothWeightMatrix_zero_tau {s : Type*} [DecidableEq s] (p : ℝ)
    (u : EuclideanSpace ℝ s) :
    irnSmoothWeightMatrix p 0 u = irnRawWeightMatrix p u := by
  simp [irnSmoothWeightMatrix, irnRawWeightMatrix_def]

@[simp, grind =]
theorem irnSmoothWeightMatrix_transpose {s : Type*} [DecidableEq s] (p tau : ℝ)
    (u : EuclideanSpace ℝ s) :
    (irnSmoothWeightMatrix p tau u)ᵀ = irnSmoothWeightMatrix p tau u := by
  simp [irnSmoothWeightMatrix]

/-- `irnSmoothWeightMatrix` is always symmetric. -/
theorem isSymm_irnSmoothWeightMatrix {s : Type*} [DecidableEq s] (p tau : ℝ)
    (u : EuclideanSpace ℝ s) :
    (irnSmoothWeightMatrix p tau u).IsSymm :=
  irnSmoothWeightMatrix_transpose p tau u

/-- For $\tau \ne 0$, `irnSmoothWeightMatrix p tau u` is symmetric positive definite. -/
theorem posDef_irnSmoothWeightMatrix {s : Type*} [DecidableEq s]
    (p : ℝ) {tau : ℝ} (htau : tau ≠ 0) (u : EuclideanSpace ℝ s) :
    (irnSmoothWeightMatrix p tau u).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ irnSmoothWeightEntry_pos p htau (u i)

/-- For $\tau \ne 0$, `irnSmoothWeightMatrix p tau u` is invertible (`IsUnit`). -/
theorem isUnit_irnSmoothWeightMatrix {s : Type*} [Fintype s] [DecidableEq s]
    (p : ℝ) {tau : ℝ} (htau : tau ≠ 0) (u : EuclideanSpace ℝ s) :
    IsUnit (irnSmoothWeightMatrix p tau u) :=
  (posDef_irnSmoothWeightMatrix p htau u).isUnit

/-- Explicit diagonal inverse of `irnSmoothWeightMatrix p tau u` for $\tau \ne 0$:
$\widetilde{W}(u)^{-1} = \mathrm{diag}_i\big((u_i^2 + \tau^2)^{(2 - p)/4}\big)$. -/
theorem inv_irnSmoothWeightMatrix {s : Type*} [Fintype s] [DecidableEq s]
    (p : ℝ) {tau : ℝ} (htau : tau ≠ 0) (u : EuclideanSpace ℝ s) :
    (irnSmoothWeightMatrix p tau u)⁻¹ =
      Matrix.diagonal fun i ↦ (u i ^ 2 + tau ^ 2) ^ ((2 - p) / 4) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [irnSmoothWeightMatrix, Matrix.diagonal_mul_diagonal]
  have h1 : (fun i : s ↦ irnSmoothWeightEntry p tau (u i) *
      (u i ^ 2 + tau ^ 2) ^ ((2 - p) / 4)) = fun _ ↦ 1 := by
    ext i
    rw [← irnSmoothWeightEntry_inv p htau (u i),
      mul_inv_cancel₀ (irnSmoothWeightEntry_pos p htau (u i)).ne']
  rw [h1, Matrix.diagonal_one]

/-- **Kernel invariance under smoothed IRN reweighting.** For $\tau \ne 0$,
$\ker(\widetilde{W}(u) L) = \ker(L)$, so $\ker(A) \cap \ker(\widetilde{W}(u) L) = \{0\}$ iff
$\ker(A) \cap \ker(L) = \{0\}$. -/
theorem ker_irnSmoothWeightMatrix_mul {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (p : ℝ) {tau : ℝ} (htau : tau ≠ 0)
    (u : EuclideanSpace ℝ s) (L : Matrix s n ℝ) :
    LinearMap.ker ((irnSmoothWeightMatrix p tau u * L).toEuclideanLin) =
      LinearMap.ker L.toEuclideanLin := by
  ext x
  simp only [LinearMap.mem_ker]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hmul : (irnSmoothWeightMatrix p tau u)⁻¹ * (irnSmoothWeightMatrix p tau u * L) = L := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_irnSmoothWeightMatrix p htau u)),
        Matrix.one_mul]
    calc L.toEuclideanLin x
        = ((irnSmoothWeightMatrix p tau u)⁻¹ *
            (irnSmoothWeightMatrix p tau u * L)).toEuclideanLin x := by rw [hmul]
      _ = (irnSmoothWeightMatrix p tau u)⁻¹.toEuclideanLin
            ((irnSmoothWeightMatrix p tau u * L).toEuclideanLin x) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = 0 := by rw [hx, map_zero]
  · calc (irnSmoothWeightMatrix p tau u * L).toEuclideanLin x
        = (irnSmoothWeightMatrix p tau u).toEuclideanLin (L.toEuclideanLin x) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = 0 := by rw [hx, map_zero]

/-- Joint kernel equivalence under nonsingular smoothed weight multiplication: for $\tau \ne 0$,
$\ker(A) \cap \ker(\widetilde{W}(u) L) = \{0\} \iff \ker(A) \cap \ker(L) = \{0\}$. -/
@[grind =]
theorem ker_inf_irnSmoothWeightMatrix_mul_eq_bot_iff {m n s : Type*}
    [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]
    (A : Matrix m n ℝ) (L : Matrix s n ℝ) (p : ℝ) {tau : ℝ} (htau : tau ≠ 0)
    (u : EuclideanSpace ℝ s) :
    LinearMap.ker A.toEuclideanLin ⊓
      LinearMap.ker ((irnSmoothWeightMatrix p tau u * L).toEuclideanLin) = ⊥ ↔
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ := by
  rw [ker_irnSmoothWeightMatrix_mul p htau u L]

/-- Smoothed $\ell_p$ regularizer functional (Charbonnier / smoothed $\ell_p$ penalty):
$\widetilde{\Phi}(x) = \frac{1}{p} \sum_i ((L x)_i^2 + \tau^2)^{p/2}$. -/
noncomputable def irnSmoothFunctional {n s : Type*} [Fintype n] [DecidableEq n] [Fintype s]
    (L : Matrix s n ℝ) (p tau : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  (1 / p) * ∑ i : s, ((L.toEuclideanLin x i) ^ 2 + tau ^ 2) ^ (p / 2)

/-- Definitional unfolding of `irnSmoothFunctional`. -/
theorem irnSmoothFunctional_def {n s : Type*} [Fintype n] [DecidableEq n] [Fintype s]
    (L : Matrix s n ℝ) (p tau : ℝ) (x : EuclideanSpace ℝ n) :
    irnSmoothFunctional L p tau x =
      (1 / p) * ∑ i : s, ((L.toEuclideanLin x i) ^ 2 + tau ^ 2) ^ (p / 2) := rfl

/-- Nonnegativity of `irnSmoothFunctional` when $0 \le p$. -/
theorem irnSmoothFunctional_nonneg {n s : Type*} [Fintype n] [DecidableEq n] [Fintype s]
    (L : Matrix s n ℝ) {p : ℝ} (hp : 0 ≤ p) (tau : ℝ) (x : EuclideanSpace ℝ n) :
    0 ≤ irnSmoothFunctional L p tau x :=
  mul_nonneg (one_div_nonneg.mpr hp)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)

@[simp, grind =]
theorem irnSmoothFunctional_zero_tau {n s : Type*} [Fintype n] [DecidableEq n] [Fintype s]
    (L : Matrix s n ℝ) (p : ℝ) (x : EuclideanSpace ℝ n) :
    irnSmoothFunctional L p 0 x = irnRawFunctional L p x := by
  rw [irnSmoothFunctional, irnRawFunctional_def, lpSemiNormPow_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ((L.toEuclideanLin x i) ^ 2 + (0 : ℝ) ^ 2) ^ (p / 2)
      = (|L.toEuclideanLin x i| ^ (2 : ℝ)) ^ (p / 2) := by
          rw [← sq_abs (L.toEuclideanLin x i), Real.rpow_two]; norm_num
    _ = |L.toEuclideanLin x i| ^ p := by
          rw [← Real.rpow_mul (abs_nonneg _)]; ring_nf

/-- Smoothed quadratic tangent majorant of `irnSmoothFunctional` at $\bar{x}$:
$\widetilde{\Phi}^{\bar{x}}(x) = \frac{1}{2} \|\widetilde{W}(L \bar{x}) L x\|_2^2 +
\big(\widetilde{\Phi}(\bar{x}) - \frac{1}{2} \|\widetilde{W}(L \bar{x}) L \bar{x}\|_2^2\big)$. -/
noncomputable def irnSmoothMajorant {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) (p tau : ℝ)
    (xBar x : EuclideanSpace ℝ n) : ℝ :=
  (1 / 2) * ‖(irnSmoothWeightMatrix p tau (L.toEuclideanLin xBar)).toEuclideanLin
    (L.toEuclideanLin x)‖ ^ 2 +
    ((1 / p) * ∑ i : s, ((L.toEuclideanLin xBar i) ^ 2 + tau ^ 2) ^ (p / 2) -
      (1 / 2) * ‖(irnSmoothWeightMatrix p tau (L.toEuclideanLin xBar)).toEuclideanLin
        (L.toEuclideanLin xBar)‖ ^ 2)

/-- Definitional unfolding of `irnSmoothMajorant`. -/
theorem irnSmoothMajorant_def {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) (p tau : ℝ)
    (xBar x : EuclideanSpace ℝ n) :
    irnSmoothMajorant L p tau xBar x =
      (1 / 2) * ‖(irnSmoothWeightMatrix p tau (L.toEuclideanLin xBar)).toEuclideanLin
        (L.toEuclideanLin x)‖ ^ 2 +
        ((1 / p) * ∑ i : s, ((L.toEuclideanLin xBar i) ^ 2 + tau ^ 2) ^ (p / 2) -
          (1 / 2) * ‖(irnSmoothWeightMatrix p tau (L.toEuclideanLin xBar)).toEuclideanLin
            (L.toEuclideanLin xBar)‖ ^ 2) := rfl

/-- **Value match at $\bar{x}$ (unconditional on coordinates!).** For all $p, \tau, \bar{x}$,
$\widetilde{\Phi}^{\bar{x}}(\bar{x}) = \widetilde{\Phi}(\bar{x})$. -/
@[simp, grind =]
theorem irnSmoothMajorant_self {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) (p tau : ℝ) (xBar : EuclideanSpace ℝ n) :
    irnSmoothMajorant L p tau xBar xBar = irnSmoothFunctional L p tau xBar := by
  rw [irnSmoothMajorant, irnSmoothFunctional]; ring

/-- Explicit Euclidean gradient of `irnSmoothMajorant L p tau xBar` at any $x$. -/
theorem hasGradientAt_irnSmoothMajorant {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) (p tau : ℝ)
    (xBar x : EuclideanSpace ℝ n) :
    let W := irnSmoothWeightMatrix p tau (L.toEuclideanLin xBar)
    HasGradientAt (irnSmoothMajorant L p tau xBar) ((Lᵀ * Wᵀ * W * L).toEuclideanLin x) x := by
  intro W
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hasGradientAt_half_weighted_norm_sq W L x).hasFDerivAt.add_const _

/-- Explicit Fréchet derivative of `irnSmoothMajorant L p tau xBar` at any $x$. -/
theorem hasFDerivAt_irnSmoothMajorant {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) (p tau : ℝ)
    (xBar x : EuclideanSpace ℝ n) :
    let W := irnSmoothWeightMatrix p tau (L.toEuclideanLin xBar)
    HasFDerivAt (irnSmoothMajorant L p tau xBar)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) ((Lᵀ * Wᵀ * W * L).toEuclideanLin x)) x :=
  (hasGradientAt_irnSmoothMajorant L p tau xBar x).hasFDerivAt

/-- Explicit Euclidean gradient of `irnSmoothFunctional L p tau` everywhere on `EuclideanSpace ℝ n`
whenever $p \ne 0$ and $\tau \ne 0$ (no nonzero-coordinate hypothesis required!). -/
theorem hasGradientAt_irnSmoothFunctional {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) {p tau : ℝ} (hp : p ≠ 0) (htau : tau ≠ 0)
    (xBar : EuclideanSpace ℝ n) :
    let W := irnSmoothWeightMatrix p tau (L.toEuclideanLin xBar)
    HasGradientAt (irnSmoothFunctional L p tau) ((Lᵀ * Wᵀ * W * L).toEuclideanLin xBar) xBar := by
  intro W
  rw [hasGradientAt_iff_hasFDerivAt]
  let li : s → (EuclideanSpace ℝ n →L[ℝ] ℝ) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp L.toEuclideanLin.toContinuousLinearMap
  have hterm : ∀ i ∈ (Finset.univ : Finset s),
      HasFDerivAt (fun x : EuclideanSpace ℝ n ↦ ((L.toEuclideanLin x i) ^ 2 + tau ^ 2) ^ (p / 2))
        ((p * irnSmoothWeightEntry p tau (L.toEuclideanLin xBar i) ^ 2 *
          L.toEuclideanLin xBar i) • li i) xBar := fun i _ ↦ by
    have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ n ↦ (L.toEuclideanLin x i) ^ 2 + tau ^ 2)
        ((2 * li i xBar) • li i) xBar :=
      (((hasDerivAt_pow 2 (li i xBar)).comp_hasFDerivAt xBar (li i).hasFDerivAt).add_const
        (tau ^ 2)).congr_fderiv (by ext v; simp [li, pow_one])
    have hpos : (L.toEuclideanLin xBar i) ^ 2 + tau ^ 2 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero htau)).ne'
    refine (hsq.rpow_const (p := p / 2) (Or.inl hpos)).congr_fderiv ?_
    ext v
    simp only [li, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      EuclideanSpace.proj, PiLp.proj_apply, smul_apply, smul_eq_mul]
    rw [(by ring : p / 2 - 1 = (p - 2) / 2), ← irnSmoothWeightEntry_sq p htau]; ring
  refine ((HasFDerivAt.fun_sum hterm).const_mul (1 / p)).congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, li, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, Finset.mul_sum]
  have hlhs : ∑ i : s, 1 / p * (p * irnSmoothWeightEntry p tau (L.toEuclideanLin xBar i) ^ 2 *
        L.toEuclideanLin xBar i * L.toEuclideanLin v i) =
      ∑ i : s, (irnSmoothWeightEntry p tau (L.toEuclideanLin xBar i) * L.toEuclideanLin xBar i) *
        (irnSmoothWeightEntry p tau (L.toEuclideanLin xBar i) * L.toEuclideanLin v i) :=
    Finset.sum_congr rfl fun _ _ ↦ by field_simp [hp]
  have hadj := (W * L).toEuclideanLin_conjTranspose_eq_adjoint
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  have hrhs : ⟪(Lᵀ * Wᵀ * W * L).toEuclideanLin xBar, v⟫_ℝ =
      ⟪W.toEuclideanLin (L.toEuclideanLin xBar), W.toEuclideanLin (L.toEuclideanLin v)⟫_ℝ := by
    rw [(by simp [Matrix.transpose_mul, Matrix.mul_assoc] : Lᵀ * Wᵀ * W * L = (W * L)ᵀ * (W * L))]
    calc ⟪((W * L)ᵀ * (W * L)).toEuclideanLin xBar, v⟫_ℝ
        = ⟪(W * L)ᵀ.toEuclideanLin ((W * L).toEuclideanLin xBar), v⟫_ℝ := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = ⟪(W * L).toEuclideanLin xBar, (W * L).toEuclideanLin v⟫_ℝ := by
            rw [hadj, LinearMap.adjoint_inner_left]
      _ = ⟪W.toEuclideanLin (L.toEuclideanLin xBar),
            W.toEuclideanLin (L.toEuclideanLin v)⟫_ℝ := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hlhs, hrhs, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hw_apply : ∀ u : EuclideanSpace ℝ s,
      W.toEuclideanLin u i = irnSmoothWeightEntry p tau (L.toEuclideanLin xBar i) * u i :=
    fun u ↦ by simp [W, irnSmoothWeightMatrix, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  rw [RCLike.inner_apply, conj_trivial, hw_apply, hw_apply]; ring

/-- Explicit Fréchet derivative of `irnSmoothFunctional L p tau` everywhere on `EuclideanSpace ℝ n`
for $p \ne 0$ and $\tau \ne 0$. -/
theorem hasFDerivAt_irnSmoothFunctional {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) {p tau : ℝ} (hp : p ≠ 0) (htau : tau ≠ 0)
    (xBar : EuclideanSpace ℝ n) :
    let W := irnSmoothWeightMatrix p tau (L.toEuclideanLin xBar)
    HasFDerivAt (irnSmoothFunctional L p tau)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) ((Lᵀ * Wᵀ * W * L).toEuclideanLin xBar))
      xBar :=
  (hasGradientAt_irnSmoothFunctional L hp htau xBar).hasFDerivAt

/-- **Fréchet derivative match at $\bar{x}$ (everywhere smooth for $\tau \ne 0$).** -/
theorem fderiv_irnSmoothMajorant_eq_irnSmoothFunctional {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) {p tau : ℝ} (hp : p ≠ 0) (htau : tau ≠ 0)
    (xBar : EuclideanSpace ℝ n) :
    fderiv ℝ (irnSmoothMajorant L p tau xBar) xBar =
      fderiv ℝ (irnSmoothFunctional L p tau) xBar := by
  rw [(hasFDerivAt_irnSmoothMajorant L p tau xBar xBar).fderiv,
    (hasFDerivAt_irnSmoothFunctional L hp htau xBar).fderiv]

/-- **Euclidean gradient match at $\bar{x}$ (everywhere smooth for $\tau \ne 0$).** -/
theorem gradient_irnSmoothMajorant_eq_irnSmoothFunctional {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) {p tau : ℝ} (hp : p ≠ 0) (htau : tau ≠ 0)
    (xBar : EuclideanSpace ℝ n) :
    ∇ (irnSmoothMajorant L p tau xBar) xBar = ∇ (irnSmoothFunctional L p tau) xBar := by
  rw [(hasGradientAt_irnSmoothMajorant L p tau xBar xBar).gradient,
    (hasGradientAt_irnSmoothFunctional L hp htau xBar).gradient]

/-- **Global tangent majorization of `irnSmoothFunctional` by `irnSmoothMajorant`.** For all
$0 < p \le 2$, $\tau \ne 0$, and $\bar{x}, x \in \mathrm{EuclideanSpace}\;\mathbb{R}\;n$ (with no
nonzero-coordinate restriction), $\widetilde{\Phi}(x) \le \widetilde{\Phi}^{\bar{x}}(x)$. -/
theorem irnSmoothFunctional_le_irnSmoothMajorant {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) {p tau : ℝ}
    (hp0 : 0 < p) (hp2 : p ≤ 2) (htau : tau ≠ 0) (xBar x : EuclideanSpace ℝ n) :
    irnSmoothFunctional L p tau x ≤ irnSmoothMajorant L p tau xBar x := by
  rw [irnSmoothFunctional, Finset.mul_sum, irnSmoothMajorant, irnSmoothWeightMatrix,
    norm_diagonal_toEuclideanLin_sq, norm_diagonal_toEuclideanLin_sq, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set u := L.toEuclideanLin x i
  set v := L.toEuclideanLin xBar i
  set a := u ^ 2 + tau ^ 2
  set b := v ^ 2 + tau ^ 2
  have ha : 0 ≤ a := by positivity
  have hb : 0 < b := add_pos_of_nonneg_of_pos (sq_nonneg v) (sq_pos_of_ne_zero htau)
  have hw1 : (irnSmoothWeightEntry p tau v * u) ^ 2 = b ^ ((p - 2) / 2) * (a - tau ^ 2) := by
    rw [mul_pow, irnSmoothWeightEntry_sq p htau v]
    dsimp [a]; ring
  have hw2 : (irnSmoothWeightEntry p tau v * v) ^ 2 =
      b ^ (p / 2) - b ^ ((p - 2) / 2) * tau ^ 2 := by
    have hbb : b ^ ((p - 2) / 2) * b = b ^ (p / 2) := by
      calc b ^ ((p - 2) / 2) * b = b ^ ((p - 2) / 2) * b ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = b ^ ((p - 2) / 2 + 1) := (Real.rpow_add hb _ _).symm
        _ = b ^ (p / 2) := by ring_nf
    rw [mul_pow, irnSmoothWeightEntry_sq p htau v]
    have hbv : v ^ 2 = b - tau ^ 2 := by dsimp [b]; ring
    calc (v ^ 2 + tau ^ 2) ^ ((p - 2) / 2) * v ^ 2
        = b ^ ((p - 2) / 2) * (b - tau ^ 2) := by rw [← hbv]
      _ = b ^ (p / 2) - b ^ ((p - 2) / 2) * tau ^ 2 := by rw [mul_sub, hbb]
  rw [hw1, hw2]
  have hmaj := one_div_p_rpow_le_majorant hp0 hp2 ha hb
  linarith

/-- **Strict global tangent majorization for $0 < p < 2$.** Whenever $0 < p < 2$, $\tau \ne 0$, and
there exists a coordinate $i$ with $|(L x)_i| \ne |(L \bar{x})_i|$, we have strict inequality
$\widetilde{\Phi}(x) < \widetilde{\Phi}^{\bar{x}}(x)$. -/
theorem irnSmoothFunctional_lt_irnSmoothMajorant {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) {p tau : ℝ}
    (hp0 : 0 < p) (hp2 : p < 2) (htau : tau ≠ 0) {xBar x : EuclideanSpace ℝ n}
    (hdiff : ∃ i : s, |L.toEuclideanLin x i| ≠ |L.toEuclideanLin xBar i|) :
    irnSmoothFunctional L p tau x < irnSmoothMajorant L p tau xBar x := by
  obtain ⟨i0, hi0⟩ := hdiff
  rw [irnSmoothFunctional, Finset.mul_sum, irnSmoothMajorant, irnSmoothWeightMatrix,
    norm_diagonal_toEuclideanLin_sq, norm_diagonal_toEuclideanLin_sq, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hterm_id : ∀ i : s,
      (1 / 2) * (irnSmoothWeightEntry p tau (L.toEuclideanLin xBar i) *
        L.toEuclideanLin x i) ^ 2 +
        ((1 / p) * ((L.toEuclideanLin xBar i) ^ 2 + tau ^ 2) ^ (p / 2) -
          (1 / 2) * (irnSmoothWeightEntry p tau (L.toEuclideanLin xBar i) *
            L.toEuclideanLin xBar i) ^ 2) =
      (1 / 2) * ((L.toEuclideanLin xBar i) ^ 2 + tau ^ 2) ^ ((p - 2) / 2) *
        ((L.toEuclideanLin x i) ^ 2 + tau ^ 2) +
        (1 / p - 1 / 2) * ((L.toEuclideanLin xBar i) ^ 2 + tau ^ 2) ^ (p / 2) := fun i ↦ by
    set u := L.toEuclideanLin x i
    set v := L.toEuclideanLin xBar i
    set b := v ^ 2 + tau ^ 2
    have hb : 0 < b := add_pos_of_nonneg_of_pos (sq_nonneg v) (sq_pos_of_ne_zero htau)
    have hbb : b ^ ((p - 2) / 2) * b = b ^ (p / 2) := by
      calc b ^ ((p - 2) / 2) * b = b ^ ((p - 2) / 2) * b ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = b ^ ((p - 2) / 2 + 1) := (Real.rpow_add hb _ _).symm
        _ = b ^ (p / 2) := by ring_nf
    rw [mul_pow, mul_pow, irnSmoothWeightEntry_sq p htau v]
    have hbv : v ^ 2 = b - tau ^ 2 := by dsimp [b]; ring
    have hmulv : (v ^ 2 + tau ^ 2) ^ ((p - 2) / 2) * v ^ 2 =
        b ^ (p / 2) - b ^ ((p - 2) / 2) * tau ^ 2 := by
      change b ^ ((p - 2) / 2) * v ^ 2 = _
      rw [hbv, mul_sub, hbb]
    linarith
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
  · rw [hterm_id i]
    exact one_div_p_rpow_le_majorant hp0 hp2.le (by positivity)
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero htau))
  · rw [hterm_id i0]
    have hsq_ne : (L.toEuclideanLin x i0) ^ 2 + tau ^ 2 ≠
        (L.toEuclideanLin xBar i0) ^ 2 + tau ^ 2 := by
      intro heq
      have hsq : (L.toEuclideanLin x i0) ^ 2 = (L.toEuclideanLin xBar i0) ^ 2 := by linarith
      exact hi0 (by rwa [← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs])
    exact one_div_p_rpow_lt_majorant hp0 hp2 (by positivity)
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero htau)) hsq_ne

/-- **Strict convexity of the scalar smoothed $\ell_p$ kernel $t \mapsto (t^2 + \tau^2)^{p/2}$**
on all of $\mathbb{R}$ whenever $1 \le p$ and $\tau \ne 0$: its second derivative is
$p (t^2 + \tau^2)^{p/2 - 2} \big((p - 1) t^2 + \tau^2\big) > 0$ everywhere. -/
theorem strictConvexOn_rpow_sq_add_sq {p tau : ℝ} (hp : 1 ≤ p) (htau : tau ≠ 0) :
    StrictConvexOn ℝ univ (fun t : ℝ ↦ (t ^ 2 + tau ^ 2) ^ (p / 2)) := by
  let ψ : ℝ → ℝ := fun t ↦ (t ^ 2 + tau ^ 2) ^ (p / 2)
  let ψ' : ℝ → ℝ := fun t ↦ p * t * (t ^ 2 + tau ^ 2) ^ (p / 2 - 1)
  have hpos : ∀ t : ℝ, 0 < t ^ 2 + tau ^ 2 := fun t ↦
    add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_ne_zero htau)
  have hcont : Continuous ψ :=
    ((continuous_id.pow 2).add continuous_const).rpow_const fun t ↦ Or.inl (hpos t).ne'
  have hderiv1 : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + tau ^ 2) (2 * t) t := by
      simpa [pow_one] using (hasDerivAt_pow 2 t).add_const (tau ^ 2)
    have h2 := (Real.hasDerivAt_rpow_const (p := p / 2) (Or.inl (hpos t).ne')).comp t h1
    refine h2.congr_deriv ?_
    dsimp [ψ']; ring
  have hderiv1_eq : deriv ψ = ψ' := funext fun t ↦ (hderiv1 t).deriv
  refine strictConvexOn_univ_of_deriv2_pos hcont fun t ↦ ?_
  rw [Function.iterate_succ_apply', Function.iterate_one, hderiv1_eq]
  have hpt : HasDerivAt (fun s : ℝ ↦ p * s) p t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul p
  have hinner_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2 + tau ^ 2) (2 * t) t := by
    simpa [pow_one] using (hasDerivAt_pow 2 t).add_const (tau ^ 2)
  have hrpow2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + tau ^ 2) ^ (p / 2 - 1))
      ((p / 2 - 1) * (t ^ 2 + tau ^ 2) ^ (p / 2 - 2) * (2 * t)) t := by
    have hr := Real.hasDerivAt_rpow_const (x := t ^ 2 + tau ^ 2) (p := p / 2 - 1)
      (Or.inl (hpos t).ne')
    have hc := hr.comp t hinner_sq
    refine hc.congr_deriv ?_
    have hsub : p / 2 - 1 - 1 = p / 2 - 2 := by ring
    rw [hsub]
  have hderiv2 := hpt.mul hrpow2
  have hpsi'_eq : ψ' = (fun s : ℝ ↦ p * s) * (fun s : ℝ ↦ (s ^ 2 + tau ^ 2) ^ (p / 2 - 1)) :=
    rfl
  change 0 < deriv ψ' t
  rw [hpsi'_eq, hderiv2.deriv]
  have hsplit : (t ^ 2 + tau ^ 2) ^ (p / 2 - 1) =
      (t ^ 2 + tau ^ 2) ^ (p / 2 - 2) * (t ^ 2 + tau ^ 2) := by
    calc (t ^ 2 + tau ^ 2) ^ (p / 2 - 1)
        = (t ^ 2 + tau ^ 2) ^ ((p / 2 - 2) + 1) := by ring_nf
      _ = (t ^ 2 + tau ^ 2) ^ (p / 2 - 2) * (t ^ 2 + tau ^ 2) := by
            rw [Real.rpow_add (hpos t), Real.rpow_one]
  have hsimp : p * (t ^ 2 + tau ^ 2) ^ (p / 2 - 1) +
        p * t * ((p / 2 - 1) * (t ^ 2 + tau ^ 2) ^ (p / 2 - 2) * (2 * t)) =
      p * (t ^ 2 + tau ^ 2) ^ (p / 2 - 2) * ((p - 1) * t ^ 2 + tau ^ 2) := by
    rw [hsplit]; ring
  rw [hsimp]
  have hp_pos : 0 < p := by linarith
  have hr_pos : 0 < (t ^ 2 + tau ^ 2) ^ (p / 2 - 2) := Real.rpow_pos_of_pos (hpos t) _
  have hquad_pos : 0 < (p - 1) * t ^ 2 + tau ^ 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (sq_nonneg t)) (sq_pos_of_ne_zero htau)
  positivity

/-- Strict convexity of $u \mapsto \sum_i (u_i^2 + \tau^2)^{p/2}$ on `EuclideanSpace ℝ s` for
$1 \le p$ and $\tau \ne 0$. -/
theorem strictConvexOn_smoothLpSum {s : Type*} [Fintype s] {p tau : ℝ}
    (hp : 1 ≤ p) (htau : tau ≠ 0) :
    StrictConvexOn ℝ univ
      (fun u : EuclideanSpace ℝ s ↦ ∑ i : s, ((u i) ^ 2 + tau ^ 2) ^ (p / 2)) := by
  have hsc := strictConvexOn_rpow_sq_add_sq hp htau
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  obtain ⟨i0, hi0⟩ : ∃ i : s, u i ≠ v i := by
    by_contra hall; push Not at hall; exact huv (by ext i; exact hall i)
  change ∑ i : s, ((a * u i + b * v i) ^ 2 + tau ^ 2) ^ (p / 2) <
    a • ∑ i : s, ((u i) ^ 2 + tau ^ 2) ^ (p / 2) +
      b • ∑ i : s, ((v i) ^ 2 + tau ^ 2) ^ (p / 2)
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
  · simpa only [smul_eq_mul] using hsc.convexOn.2 (mem_univ (u i)) (mem_univ (v i)) ha.le hb.le hab
  · simpa only [smul_eq_mul] using hsc.2 (mem_univ (u i0)) (mem_univ (v i0)) hi0 ha hb hab

end SmoothedIRN

/-! ### 3. Weighted Tikhonov subproblem, smoothed IRN objectives & exact recursion -/

section WeightedTikhonovAndRecursion

/-- Weighted Tikhonov subproblem objective
$T_k(x) = \|A x - b\|_2^2 + \lambda \|(W L) x\|_2^2$. -/
noncomputable def irnWeightedObj {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (W : Matrix s s ℝ)
    (L : Matrix s n ℝ) (lam : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖(W * L).toEuclideanLin x‖ ^ 2

/-- Definitional unfolding of `irnWeightedObj`. -/
theorem irnWeightedObj_def {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype s]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (W : Matrix s s ℝ) (L : Matrix s n ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ n) :
    irnWeightedObj A b W L lam x =
      ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖(W * L).toEuclideanLin x‖ ^ 2 := rfl

@[simp, grind =]
theorem irnWeightedObj_zero_lam {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (W : Matrix s s ℝ)
    (L : Matrix s n ℝ) (x : EuclideanSpace ℝ n) :
    irnWeightedObj A b W L 0 x = ‖A.toEuclideanLin x - b‖ ^ 2 := by simp [irnWeightedObj]

@[simp, grind =]
theorem irnWeightedObj_at_zero {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (W : Matrix s s ℝ)
    (L : Matrix s n ℝ) (lam : ℝ) :
    irnWeightedObj A b W L lam 0 = ‖b‖ ^ 2 := by simp [irnWeightedObj]

/-- Nonnegativity of `irnWeightedObj` for $\lambda \ge 0$. -/
theorem irnWeightedObj_nonneg {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (W : Matrix s s ℝ)
    (L : Matrix s n ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ n) :
    0 ≤ irnWeightedObj A b W L lam x :=
  add_nonneg (sq_nonneg _) (mul_nonneg hlam (sq_nonneg _))

/-- Normal-equations Gram matrix $A^\top A + \lambda (W L)^\top (W L)$ of `irnWeightedObj`. -/
noncomputable def irnWeightedGram {m n s : Type*} [Fintype m] [Fintype s]
    (A : Matrix m n ℝ) (W : Matrix s s ℝ) (L : Matrix s n ℝ) (lam : ℝ) : Matrix n n ℝ :=
  Aᵀ * A + lam • ((W * L)ᵀ * (W * L))

/-- Definitional unfolding of `irnWeightedGram`. -/
theorem irnWeightedGram_def {m n s : Type*} [Fintype m] [Fintype s]
    (A : Matrix m n ℝ) (W : Matrix s s ℝ) (L : Matrix s n ℝ) (lam : ℝ) :
    irnWeightedGram A W L lam = Aᵀ * A + lam • ((W * L)ᵀ * (W * L)) := rfl

@[simp, grind =]
theorem irnWeightedGram_transpose {m n s : Type*} [Fintype m] [Fintype s]
    (A : Matrix m n ℝ) (W : Matrix s s ℝ) (L : Matrix s n ℝ) (lam : ℝ) :
    (irnWeightedGram A W L lam)ᵀ = irnWeightedGram A W L lam := by
  simp [irnWeightedGram, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.mul_assoc]

/-- Quadratic form identity for `irnWeightedGram`:
$\langle x, (A^\top A + \lambda (W L)^\top (W L)) x \rangle = \|A x\|^2 + \lambda \|(W L) x\|^2$. -/
theorem inner_irnWeightedGram_eq {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] (A : Matrix m n ℝ) (W : Matrix s s ℝ) (L : Matrix s n ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ n) :
    ⟪x, (irnWeightedGram A W L lam).toEuclideanLin x⟫_ℝ =
      ‖A.toEuclideanLin x‖ ^ 2 + lam * ‖(W * L).toEuclideanLin x‖ ^ 2 := by
  classical
  have hadjA := A.toEuclideanLin_conjTranspose_eq_adjoint
  have hadjWL := (W * L).toEuclideanLin_conjTranspose_eq_adjoint
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadjA hadjWL
  have hA : ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ = ‖A.toEuclideanLin x‖ ^ 2 := by
    calc ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ
        = ⟪x, Aᵀ.toEuclideanLin (A.toEuclideanLin x)⟫_ℝ := by simp [Matrix.toEuclideanLin]
      _ = ⟪A.toEuclideanLin x, A.toEuclideanLin x⟫_ℝ := by
            rw [hadjA, LinearMap.adjoint_inner_right]
      _ = ‖A.toEuclideanLin x‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hWL : ⟪x, ((W * L)ᵀ * (W * L)).toEuclideanLin x⟫_ℝ = ‖(W * L).toEuclideanLin x‖ ^ 2 := by
    calc ⟪x, ((W * L)ᵀ * (W * L)).toEuclideanLin x⟫_ℝ
        = ⟪x, (W * L)ᵀ.toEuclideanLin ((W * L).toEuclideanLin x)⟫_ℝ := by
            simp [Matrix.toEuclideanLin]
      _ = ⟪(W * L).toEuclideanLin x, (W * L).toEuclideanLin x⟫_ℝ := by
            rw [hadjWL, LinearMap.adjoint_inner_right]
      _ = ‖(W * L).toEuclideanLin x‖ ^ 2 := real_inner_self_eq_norm_sq _
  rw [irnWeightedGram, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    inner_add_right, real_inner_smul_right, hA, hWL]

/-- Positive definiteness of `irnWeightedGram A W L lam` whenever
$(0 < \lambda \land \ker(A) \cap \ker(W L) = \{0\}) \lor (0 \le \lambda \land \ker(A) = \{0\})$. -/
theorem posDef_irnWeightedGram {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] (A : Matrix m n ℝ) (W : Matrix s s ℝ) (L : Matrix s n ℝ) {lam : ℝ}
    (h : (0 < lam ∧ LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (W * L).toEuclideanLin = ⊥) ∨
         (0 ≤ lam ∧ LinearMap.ker A.toEuclideanLin = ⊥)) :
    (irnWeightedGram A W L lam).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      irnWeightedGram_transpose], fun v hv ↦ ?_⟩
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
  have hdot : star v ⬝ᵥ (irnWeightedGram A W L lam *ᵥ v) =
      ⟪x, (irnWeightedGram A W L lam).toEuclideanLin x⟫_ℝ := by
    simp [x, PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
  rw [hdot, inner_irnWeightedGram_eq]
  rcases h with ⟨hlam, hker⟩ | ⟨hlam, hkerA⟩
  · by_contra hle
    push Not at hle
    have hA_sq_nonneg : 0 ≤ ‖A.toEuclideanLin x‖ ^ 2 := sq_nonneg _
    have hWL_sq_nonneg : 0 ≤ ‖(W * L).toEuclideanLin x‖ ^ 2 := sq_nonneg _
    have hA0 : A.toEuclideanLin x = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      le_antisymm (by nlinarith) hA_sq_nonneg
    have hWL0 : (W * L).toEuclideanLin x = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      le_antisymm (by nlinarith) hWL_sq_nonneg
    have hmem : x ∈ LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (W * L).toEuclideanLin :=
      ⟨hA0, hWL0⟩
    rw [hker, Submodule.mem_bot] at hmem
    exact hx_ne hmem
  · have hAne : A.toEuclideanLin x ≠ 0 := fun hA0 ↦ hx_ne <| by
      have hmem : x ∈ LinearMap.ker A.toEuclideanLin := hA0
      rwa [hkerA, Submodule.mem_bot] at hmem
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hAne))
      (mul_nonneg hlam (sq_nonneg _))

/-- Invertibility (`IsUnit`) of `irnWeightedGram A W L lam`. -/
theorem isUnit_irnWeightedGram {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] (A : Matrix m n ℝ) (W : Matrix s s ℝ) (L : Matrix s n ℝ) {lam : ℝ}
    (h : (0 < lam ∧ LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (W * L).toEuclideanLin = ⊥) ∨
         (0 ≤ lam ∧ LinearMap.ker A.toEuclideanLin = ⊥)) :
    IsUnit (irnWeightedGram A W L lam) :=
  (posDef_irnWeightedGram A W L h).isUnit

/-- Closed-form global minimizer `(Aᵀ * A + lam • (W * L)ᵀ * (W * L))⁻¹ * Aᵀ b` of the weighted
Tikhonov subproblem `irnWeightedObj A b W L lam`. -/
noncomputable def irnWeightedSol {m n s : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) (lam : ℝ) : EuclideanSpace ℝ n :=
  ((irnWeightedGram A W L lam)⁻¹ * Aᵀ).toEuclideanLin b

/-- Definitional unfolding of `irnWeightedSol`. -/
theorem irnWeightedSol_def {m n s : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) (lam : ℝ) :
    irnWeightedSol A b W L lam = ((irnWeightedGram A W L lam)⁻¹ * Aᵀ).toEuclideanLin b := rfl

@[simp, grind =]
theorem irnWeightedSol_zero_rhs {m n s : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype s] (A : Matrix m n ℝ) (W : Matrix s s ℝ) (L : Matrix s n ℝ)
    (lam : ℝ) : irnWeightedSol A 0 W L lam = 0 := by simp [irnWeightedSol]

/-- **Normal equations for `irnWeightedSol`.** Under positive definiteness of `irnWeightedGram`,
`(Aᵀ * A + lam • (W * L)ᵀ * (W * L)) xStar = Aᵀ b`. -/
theorem irnWeightedSol_normal_eq {m n s : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) {lam : ℝ}
    (h : (0 < lam ∧ LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (W * L).toEuclideanLin = ⊥) ∨
         (0 ≤ lam ∧ LinearMap.ker A.toEuclideanLin = ⊥)) :
    (irnWeightedGram A W L lam).toEuclideanLin (irnWeightedSol A b W L lam) =
      Aᵀ.toEuclideanLin b := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_irnWeightedGram A W L h)
  rw [irnWeightedSol, Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- **Exact quadratic excess identity for `irnWeightedObj`.** Whenever `xStar` satisfies the normal
equations `(irnWeightedGram A W L lam) xStar = Aᵀ b` (in particular for
`xStar = irnWeightedSol A b W L lam`), every `x` satisfies
`irnWeightedObj A b W L lam x - irnWeightedObj A b W L lam xStar =
  ‖A (x - xStar)‖^2 + lam * ‖W L (x - xStar)‖^2`. -/
theorem irnWeightedObj_sub_of_normal_eq {m n s : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) (lam : ℝ) {xStar : EuclideanSpace ℝ n}
    (hnorm : (irnWeightedGram A W L lam).toEuclideanLin xStar = Aᵀ.toEuclideanLin b)
    (x : EuclideanSpace ℝ n) :
    irnWeightedObj A b W L lam x - irnWeightedObj A b W L lam xStar =
      ‖A.toEuclideanLin (x - xStar)‖ ^ 2 + lam * ‖(W * L).toEuclideanLin (x - xStar)‖ ^ 2 := by
  classical
  set d := x - xStar
  have hx : x = xStar + d := (add_sub_cancel xStar x).symm
  have hadjA := A.toEuclideanLin_conjTranspose_eq_adjoint
  have hadjWL := (W * L).toEuclideanLin_conjTranspose_eq_adjoint
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadjA hadjWL
  have horth : ⟪A.toEuclideanLin xStar - b, A.toEuclideanLin d⟫_ℝ +
      lam * ⟪(W * L).toEuclideanLin xStar, (W * L).toEuclideanLin d⟫_ℝ = 0 := by
    have h0 : ⟪(irnWeightedGram A W L lam).toEuclideanLin xStar - Aᵀ.toEuclideanLin b, d⟫_ℝ = 0 :=
      by rw [hnorm, sub_self, inner_zero_left]
    rw [irnWeightedGram, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply] at h0
    have h1 : ⟪(Aᵀ * A).toEuclideanLin xStar, d⟫_ℝ =
        ⟪A.toEuclideanLin xStar, A.toEuclideanLin d⟫_ℝ := by
      calc ⟪(Aᵀ * A).toEuclideanLin xStar, d⟫_ℝ
          = ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin xStar), d⟫_ℝ := by
              simp [Matrix.toEuclideanLin]
        _ = ⟪A.toEuclideanLin xStar, A.toEuclideanLin d⟫_ℝ := by
              rw [hadjA, LinearMap.adjoint_inner_left]
    have h2 : ⟪((W * L)ᵀ * (W * L)).toEuclideanLin xStar, d⟫_ℝ =
        ⟪(W * L).toEuclideanLin xStar, (W * L).toEuclideanLin d⟫_ℝ := by
      calc ⟪((W * L)ᵀ * (W * L)).toEuclideanLin xStar, d⟫_ℝ
          = ⟪(W * L)ᵀ.toEuclideanLin ((W * L).toEuclideanLin xStar), d⟫_ℝ := by
              simp [Matrix.toEuclideanLin]
        _ = ⟪(W * L).toEuclideanLin xStar, (W * L).toEuclideanLin d⟫_ℝ := by
              rw [hadjWL, LinearMap.adjoint_inner_left]
    have h3 : ⟪Aᵀ.toEuclideanLin b, d⟫_ℝ = ⟪b, A.toEuclideanLin d⟫_ℝ := by
      rw [hadjA, LinearMap.adjoint_inner_left]
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, h1, h2, h3] at h0
    have hsub : ⟪A.toEuclideanLin xStar - b, A.toEuclideanLin d⟫_ℝ =
        ⟪A.toEuclideanLin xStar, A.toEuclideanLin d⟫_ℝ - ⟪b, A.toEuclideanLin d⟫_ℝ :=
      inner_sub_left _ _ _
    linarith
  have hres : ‖A.toEuclideanLin x - b‖ ^ 2 =
      ‖A.toEuclideanLin xStar - b‖ ^ 2 +
        2 * ⟪A.toEuclideanLin xStar - b, A.toEuclideanLin d⟫_ℝ + ‖A.toEuclideanLin d‖ ^ 2 := by
    rw [(by rw [hx, map_add]; abel :
      A.toEuclideanLin x - b = (A.toEuclideanLin xStar - b) + A.toEuclideanLin d),
      norm_add_sq_real]
  have hreg : ‖(W * L).toEuclideanLin x‖ ^ 2 =
      ‖(W * L).toEuclideanLin xStar‖ ^ 2 +
        2 * ⟪(W * L).toEuclideanLin xStar, (W * L).toEuclideanLin d⟫_ℝ +
        ‖(W * L).toEuclideanLin d‖ ^ 2 := by
    conv_lhs => rw [hx, map_add]
    exact norm_add_sq_real _ _
  dsimp [irnWeightedObj]
  rw [hres, hreg]
  linarith

/-- **Exact quadratic excess identity at `irnWeightedSol`.** -/
theorem irnWeightedObj_sub_irnWeightedSol {m n s : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) {lam : ℝ}
    (h : (0 < lam ∧ LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (W * L).toEuclideanLin = ⊥) ∨
         (0 ≤ lam ∧ LinearMap.ker A.toEuclideanLin = ⊥))
    (x : EuclideanSpace ℝ n) :
    let xStar := irnWeightedSol A b W L lam
    irnWeightedObj A b W L lam x - irnWeightedObj A b W L lam xStar =
      ‖A.toEuclideanLin (x - xStar)‖ ^ 2 + lam * ‖(W * L).toEuclideanLin (x - xStar)‖ ^ 2 :=
  irnWeightedObj_sub_of_normal_eq A b W L lam (irnWeightedSol_normal_eq A b W L h) x

/-- **Global optimality and uniqueness of `irnWeightedSol` for `irnWeightedObj`, plus normal
equations equivalence.** -/
theorem isMin_irnWeightedObj_iff {m n s : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) {lam : ℝ}
    (h : (0 < lam ∧ LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (W * L).toEuclideanLin = ⊥) ∨
         (0 ≤ lam ∧ LinearMap.ker A.toEuclideanLin = ⊥))
    (x : EuclideanSpace ℝ n) :
    (∀ y, irnWeightedObj A b W L lam x ≤ irnWeightedObj A b W L lam y) ↔
      x = irnWeightedSol A b W L lam := by
  let xStar := irnWeightedSol A b W L lam
  have hlam0 : 0 ≤ lam := h.elim (fun h1 ↦ h1.1.le) (fun h2 ↦ h2.1)
  have hStar_le : ∀ y, irnWeightedObj A b W L lam xStar ≤ irnWeightedObj A b W L lam y := fun y ↦ by
    have hex := irnWeightedObj_sub_irnWeightedSol A b W L h y
    dsimp only at hex
    linarith [sq_nonneg ‖A.toEuclideanLin (y - xStar)‖,
      mul_nonneg hlam0 (sq_nonneg ‖(W * L).toEuclideanLin (y - xStar)‖)]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hStar_le⟩
  have hex := irnWeightedObj_sub_irnWeightedSol A b W L h x
  dsimp only at hex
  have hzero : ‖A.toEuclideanLin (x - xStar)‖ ^ 2 +
      lam * ‖(W * L).toEuclideanLin (x - xStar)‖ ^ 2 = 0 :=
    le_antisymm (by linarith [hx xStar])
      (add_nonneg (sq_nonneg _) (mul_nonneg hlam0 (sq_nonneg _)))
  have hinner : ⟪x - xStar, (irnWeightedGram A W L lam).toEuclideanLin (x - xStar)⟫_ℝ = 0 := by
    rw [inner_irnWeightedGram_eq, hzero]
  by_contra hne
  have hv_ne : (x - xStar).ofLp ≠ 0 :=
    fun h0 ↦ hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 (by simpa using h0)))
  have hpos := (posDef_irnWeightedGram A W L h).dotProduct_mulVec_pos hv_ne
  have hdot : star (x - xStar).ofLp ⬝ᵥ (irnWeightedGram A W L lam *ᵥ (x - xStar).ofLp) =
      ⟪x - xStar, (irnWeightedGram A W L lam).toEuclideanLin (x - xStar)⟫_ℝ := by
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
  linarith

/-- Normal-equations characterization of `irnWeightedSol`. -/
theorem normal_eq_irnWeightedGram_iff {m n s : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) {lam : ℝ}
    (h : (0 < lam ∧ LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (W * L).toEuclideanLin = ⊥) ∨
         (0 ≤ lam ∧ LinearMap.ker A.toEuclideanLin = ⊥))
    (x : EuclideanSpace ℝ n) :
    (irnWeightedGram A W L lam).toEuclideanLin x = Aᵀ.toEuclideanLin b ↔
      x = irnWeightedSol A b W L lam := by
  refine ⟨fun hnorm ↦ ?_, fun hx ↦ hx ▸ irnWeightedSol_normal_eq A b W L h⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_irnWeightedGram A W L h)
  calc x = ((irnWeightedGram A W L lam)⁻¹ * irnWeightedGram A W L lam).toEuclideanLin x := by
          rw [Matrix.nonsing_inv_mul _ hdet]; simp [Matrix.toEuclideanLin]
    _ = (irnWeightedGram A W L lam)⁻¹.toEuclideanLin
          ((irnWeightedGram A W L lam).toEuclideanLin x) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    _ = irnWeightedSol A b W L lam := by
          rw [hnorm, irnWeightedSol]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- Existence and uniqueness of the global minimizer of `irnWeightedObj A b W L lam`. -/
theorem existsUnique_isMin_irnWeightedObj {m n s : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) {lam : ℝ}
    (h : (0 < lam ∧ LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (W * L).toEuclideanLin = ⊥) ∨
         (0 ≤ lam ∧ LinearMap.ker A.toEuclideanLin = ⊥)) :
    ∃! xStar : EuclideanSpace ℝ n,
      ∀ y : EuclideanSpace ℝ n,
        irnWeightedObj A b W L lam xStar ≤ irnWeightedObj A b W L lam y := by
  classical
  exact ⟨irnWeightedSol A b W L lam, (isMin_irnWeightedObj_iff A b W L h _).mpr rfl,
    fun _ hy ↦ (isMin_irnWeightedObj_iff A b W L h _).mp hy⟩

/-- **True smoothed Tikhonov objective** (absorbing the factor $2$ into $\lambda$):
$\mathcal{J}_{\tau}(x) = \|A x - b\|_2^2 + \lambda \cdot \frac{2}{p}
\sum_i ((L x)_i^2 + \tau^2)^{p/2}$. -/
noncomputable def irnTrueSmoothedObj {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    (lam p tau : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  ‖A.toEuclideanLin x - b‖ ^ 2 +
    lam * ((2 / p) * ∑ i : s, ((L.toEuclideanLin x i) ^ 2 + tau ^ 2) ^ (p / 2))

/-- Definitional unfolding of `irnTrueSmoothedObj`. -/
theorem irnTrueSmoothedObj_def {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    (lam p tau : ℝ) (x : EuclideanSpace ℝ n) :
    irnTrueSmoothedObj A b L lam p tau x =
      ‖A.toEuclideanLin x - b‖ ^ 2 +
        lam * ((2 / p) * ∑ i : s, ((L.toEuclideanLin x i) ^ 2 + tau ^ 2) ^ (p / 2)) := rfl

/-- `irnTrueSmoothedObj` expressed directly via `2 * irnSmoothFunctional L p tau x`. -/
theorem irnTrueSmoothedObj_eq_add_two_irnSmoothFunctional {m n s : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype s]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    (lam p tau : ℝ) (x : EuclideanSpace ℝ n) :
    irnTrueSmoothedObj A b L lam p tau x =
      ‖A.toEuclideanLin x - b‖ ^ 2 + lam * (2 * irnSmoothFunctional L p tau x) := by
  rw [irnTrueSmoothedObj, irnSmoothFunctional]; ring

@[simp, grind =]
theorem irnTrueSmoothedObj_zero_lam {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    (p tau : ℝ) (x : EuclideanSpace ℝ n) :
    irnTrueSmoothedObj A b L 0 p tau x = ‖A.toEuclideanLin x - b‖ ^ 2 := by
  simp [irnTrueSmoothedObj]

@[simp, grind =]
theorem irnTrueSmoothedObj_zero_tau {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    (lam p : ℝ) (x : EuclideanSpace ℝ n) :
    irnTrueSmoothedObj A b L lam p 0 x = lpRegObjective A b L (lam * (2 / p)) p x := by
  rw [irnTrueSmoothedObj_eq_add_two_irnSmoothFunctional, irnSmoothFunctional_zero_tau,
    irnRawFunctional_def, lpRegObjective_def]; ring

/-- Nonnegativity of `irnTrueSmoothedObj` for $\lambda \ge 0$ and $p \ge 0$. -/
theorem irnTrueSmoothedObj_nonneg {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    {lam p : ℝ} (hlam : 0 ≤ lam) (hp : 0 ≤ p) (tau : ℝ) (x : EuclideanSpace ℝ n) :
    0 ≤ irnTrueSmoothedObj A b L lam p tau x := by
  rw [irnTrueSmoothedObj_eq_add_two_irnSmoothFunctional]
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg hlam (mul_nonneg zero_le_two (irnSmoothFunctional_nonneg L hp tau x)))

/-- **Quadratic tangent majorant of `irnTrueSmoothedObj` at `xPrev`.** -/
noncomputable def irnTrueMajorantObj {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (L : Matrix s n ℝ) (lam p tau : ℝ) (xPrev x : EuclideanSpace ℝ n) : ℝ :=
  ‖A.toEuclideanLin x - b‖ ^ 2 +
    lam * (‖(irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev) * L).toEuclideanLin x‖ ^ 2 +
      ((2 / p) * ∑ i : s, ((L.toEuclideanLin xPrev i) ^ 2 + tau ^ 2) ^ (p / 2) -
        ‖(irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev) * L).toEuclideanLin xPrev‖ ^ 2))

/-- Definitional unfolding of `irnTrueMajorantObj`. -/
theorem irnTrueMajorantObj_def {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (L : Matrix s n ℝ) (lam p tau : ℝ) (xPrev x : EuclideanSpace ℝ n) :
    irnTrueMajorantObj A b L lam p tau xPrev x =
      ‖A.toEuclideanLin x - b‖ ^ 2 +
        lam * (‖(irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev) * L).toEuclideanLin x‖ ^ 2 +
          ((2 / p) * ∑ i : s, ((L.toEuclideanLin xPrev i) ^ 2 + tau ^ 2) ^ (p / 2) -
            ‖(irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev) *
              L).toEuclideanLin xPrev‖ ^ 2)) := rfl

/-- `irnTrueMajorantObj` equals `‖A x - b‖^2 + lam * (2 * irnSmoothMajorant L p tau xPrev x)`. -/
theorem irnTrueMajorantObj_eq_add_two_irnSmoothMajorant {m n s : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    (lam p tau : ℝ) (xPrev x : EuclideanSpace ℝ n) :
    irnTrueMajorantObj A b L lam p tau xPrev x =
      ‖A.toEuclideanLin x - b‖ ^ 2 + lam * (2 * irnSmoothMajorant L p tau xPrev x) := by
  have hcomp : ∀ z : EuclideanSpace ℝ n,
      (irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev) * L).toEuclideanLin z =
        (irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev)).toEuclideanLin
          (L.toEuclideanLin z) := fun z ↦ by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [irnTrueMajorantObj, irnSmoothMajorant, hcomp x, hcomp xPrev]; ring

/-- `irnTrueMajorantObj` differs from `irnWeightedObj` by a constant independent of `x`. -/
theorem irnTrueMajorantObj_eq_irnWeightedObj_add_const {m n s : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    (lam p tau : ℝ) (xPrev x : EuclideanSpace ℝ n) :
    let W := irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev)
    irnTrueMajorantObj A b L lam p tau xPrev x =
      irnWeightedObj A b W L lam x +
        lam * ((2 / p) * ∑ i : s, ((L.toEuclideanLin xPrev i) ^ 2 + tau ^ 2) ^ (p / 2) -
          ‖(W * L).toEuclideanLin xPrev‖ ^ 2) := by
  intro W; rw [irnTrueMajorantObj, irnWeightedObj]; ring

@[simp, grind =]
theorem irnTrueMajorantObj_self {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (L : Matrix s n ℝ) (lam p tau : ℝ) (xPrev : EuclideanSpace ℝ n) :
    irnTrueMajorantObj A b L lam p tau xPrev xPrev =
      irnTrueSmoothedObj A b L lam p tau xPrev := by
  rw [irnTrueMajorantObj_eq_add_two_irnSmoothMajorant, irnSmoothMajorant_self,
    irnTrueSmoothedObj_eq_add_two_irnSmoothFunctional]

/-- Global majorization of `irnTrueSmoothedObj` by `irnTrueMajorantObj` for $\lambda \ge 0$,
$0 < p \le 2$, and $\tau \ne 0$. -/
theorem irnTrueSmoothedObj_le_irnTrueMajorantObj {m n s : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    {lam p tau : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 < p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    (xPrev x : EuclideanSpace ℝ n) :
    irnTrueSmoothedObj A b L lam p tau x ≤ irnTrueMajorantObj A b L lam p tau xPrev x := by
  rw [irnTrueSmoothedObj_eq_add_two_irnSmoothFunctional,
    irnTrueMajorantObj_eq_add_two_irnSmoothMajorant]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (irnSmoothFunctional_le_irnSmoothMajorant L hp0 hp2 htau xPrev x)
      zero_le_two) hlam) _

/-- Order equivalence between `irnTrueMajorantObj` and `irnWeightedObj` at fixed `xPrev`. -/
@[simp, grind =]
theorem irnTrueMajorantObj_le_iff_irnWeightedObj_le {m n s : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    (lam p tau : ℝ) (xPrev x y : EuclideanSpace ℝ n) :
    irnTrueMajorantObj A b L lam p tau xPrev x ≤ irnTrueMajorantObj A b L lam p tau xPrev y ↔
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev)) L lam x ≤
        irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev)) L lam y := by
  rw [irnTrueMajorantObj_eq_irnWeightedObj_add_const A b L lam p tau xPrev x,
    irnTrueMajorantObj_eq_irnWeightedObj_add_const A b L lam p tau xPrev y]
  exact add_le_add_iff_right _

/-- **Majorization-minimization descent bridge.** Whenever `xNext` does not increase the weighted
Tikhonov subproblem objective `irnWeightedObj` relative to `xPrev` (for instance, any subspace
minimization containing the zero update), `xNext` monotonically decreases `irnTrueSmoothedObj`. -/
theorem irnTrueSmoothedObj_le_of_irnWeightedObj_le {m n s : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    {lam p tau : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 < p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    {xPrev xNext : EuclideanSpace ℝ n}
    (hstep : irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev)) L lam
        xNext ≤
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev)) L lam xPrev) :
    irnTrueSmoothedObj A b L lam p tau xNext ≤ irnTrueSmoothedObj A b L lam p tau xPrev :=
  calc irnTrueSmoothedObj A b L lam p tau xNext
      ≤ irnTrueMajorantObj A b L lam p tau xPrev xNext :=
          irnTrueSmoothedObj_le_irnTrueMajorantObj A b L hlam hp0 hp2 htau xPrev xNext
    _ ≤ irnTrueMajorantObj A b L lam p tau xPrev xPrev :=
          (irnTrueMajorantObj_le_iff_irnWeightedObj_le A b L lam p tau xPrev xNext xPrev).mpr hstep
    _ = irnTrueSmoothedObj A b L lam p tau xPrev :=
          irnTrueMajorantObj_self A b L lam p tau xPrev

/-- Strict convexity of `irnTrueSmoothedObj A b L lam p tau` whenever $1 \le p$, $\tau \ne 0$,
$0 < \lambda$, and $\ker(A) \cap \ker(L) = \{0\}$. -/
theorem strictConvexOn_irnTrueSmoothedObj {m n s : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (L : Matrix s n ℝ) {lam p tau : ℝ} (hp : 1 ≤ p) (htau : tau ≠ 0) (hlam : 0 < lam)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥) :
    StrictConvexOn ℝ univ (irnTrueSmoothedObj A b L lam p tau) := by
  have hp_pos : 0 < p := by linarith
  have hsc_sum := strictConvexOn_smoothLpSum (s := s) hp htau
  refine ⟨convex_univ, fun x _ y _ hxy a c ha hc hac ↦ ?_⟩
  have haff : A.toEuclideanLin (a • x + c • y) - b =
      a • (A.toEuclideanLin x - b) + c • (A.toEuclideanLin y - b) := by
    have hb1 : a • b + c • b = b := by rw [← add_smul, hac, one_smul]
    calc A.toEuclideanLin (a • x + c • y) - b
        = a • A.toEuclideanLin x + c • A.toEuclideanLin y - (a • b + c • b) := by
            rw [map_add, map_smul, map_smul, hb1]
      _ = a • (A.toEuclideanLin x - b) + c • (A.toEuclideanLin y - b) := by
            rw [smul_sub, smul_sub]; abel
  have hquad := norm_combo_sq_eq (A.toEuclideanLin x - b) (A.toEuclideanLin y - b) ha.le hc.le hac
  rw [← haff, (by rw [map_sub]; abel :
    (A.toEuclideanLin x - b) - (A.toEuclideanLin y - b) = A.toEuclideanLin (x - y))] at hquad
  simp only [smul_eq_mul]
  have hcoeff_pos : 0 < lam * (2 / p) := by positivity
  change ‖A.toEuclideanLin (a • x + c • y) - b‖ ^ 2 +
      lam * (2 / p * ∑ i : s, ((L.toEuclideanLin (a • x + c • y) i) ^ 2 + tau ^ 2) ^ (p / 2)) <
    a * (‖A.toEuclideanLin x - b‖ ^ 2 +
      lam * (2 / p * ∑ i : s, ((L.toEuclideanLin x i) ^ 2 + tau ^ 2) ^ (p / 2))) +
    c * (‖A.toEuclideanLin y - b‖ ^ 2 +
      lam * (2 / p * ∑ i : s, ((L.toEuclideanLin y i) ^ 2 + tau ^ 2) ^ (p / 2)))
  rcases eq_or_ne (L.toEuclideanLin x) (L.toEuclideanLin y) with hLeq | hLne
  · have hAne : A.toEuclideanLin (x - y) ≠ 0 := fun hA0 ↦ hxy <| sub_eq_zero.mp <| by
      have hL0 : L.toEuclideanLin (x - y) = 0 := by rw [map_sub, hLeq, sub_self]
      have hmem : x - y ∈ LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin :=
        ⟨hA0, hL0⟩
      rwa [hker, Submodule.mem_bot] at hmem
    have hpos_quad := mul_pos (mul_pos ha hc) (sq_pos_of_pos (norm_pos_iff.mpr hAne))
    have hsum_le : ∑ i : s, ((L.toEuclideanLin (a • x + c • y) i) ^ 2 + tau ^ 2) ^ (p / 2) ≤
        a * ∑ i : s, ((L.toEuclideanLin x i) ^ 2 + tau ^ 2) ^ (p / 2) +
          c * ∑ i : s, ((L.toEuclideanLin y i) ^ 2 + tau ^ 2) ^ (p / 2) := by
      rw [map_add, map_smul, map_smul]
      simpa only [smul_eq_mul] using hsc_sum.convexOn.2 (mem_univ _) (mem_univ _) ha.le hc.le hac
    have hmul := mul_le_mul_of_nonneg_left hsum_le hcoeff_pos.le
    linarith
  · have hsum_lt : ∑ i : s, ((L.toEuclideanLin (a • x + c • y) i) ^ 2 + tau ^ 2) ^ (p / 2) <
        a * ∑ i : s, ((L.toEuclideanLin x i) ^ 2 + tau ^ 2) ^ (p / 2) +
          c * ∑ i : s, ((L.toEuclideanLin y i) ^ 2 + tau ^ 2) ^ (p / 2) := by
      rw [map_add, map_smul, map_smul]
      simpa only [smul_eq_mul] using hsc_sum.2 (mem_univ _) (mem_univ _) hLne ha hc hac
    have hmul := mul_lt_mul_of_pos_left hsum_lt hcoeff_pos
    linarith [mul_nonneg (mul_nonneg ha.le hc.le) (sq_nonneg ‖A.toEuclideanLin (x - y)‖)]

/-- Lower bound comparing `irnTrueSmoothedObj` to `lpRegObjective`: for $0 \le \lambda$ and
$0 < p$, `lpRegObjective A b L (lam * (2 / p)) p x ≤ irnTrueSmoothedObj A b L lam p tau x`. -/
theorem lpRegObjective_le_irnTrueSmoothedObj {m n s : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (L : Matrix s n ℝ) {lam p : ℝ} (hlam : 0 ≤ lam) (hp : 0 < p) (tau : ℝ)
    (x : EuclideanSpace ℝ n) :
    lpRegObjective A b L (lam * (2 / p)) p x ≤ irnTrueSmoothedObj A b L lam p tau x := by
  rw [lpRegObjective_def, irnTrueSmoothedObj, mul_assoc]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
    hlam) _
  rw [lpSemiNormPow_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hu : |L.toEuclideanLin x i| ^ p = ((L.toEuclideanLin x i) ^ 2) ^ (p / 2) := by
    calc |L.toEuclideanLin x i| ^ p = (|L.toEuclideanLin x i| ^ (2 : ℝ)) ^ (p / 2) := by
          rw [← Real.rpow_mul (abs_nonneg _)]; ring_nf
      _ = ((L.toEuclideanLin x i) ^ 2) ^ (p / 2) := by rw [Real.rpow_two, sq_abs]
  rw [hu]
  exact Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg tau)) (by positivity)

/-- **Existence and uniqueness of the global minimizer of `irnTrueSmoothedObj`** whenever
$1 \le p$, $\tau \ne 0$, $0 < \lambda$, and $\ker(A) \cap \ker(L) = \{0\}$ (in particular for
$1 \le p \le 2$). -/
theorem existsUnique_isMin_irnTrueSmoothedObj {m n s : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (L : Matrix s n ℝ) {lam p tau : ℝ} (hp : 1 ≤ p) (htau : tau ≠ 0) (hlam : 0 < lam)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥) :
    ∃! xStar : EuclideanSpace ℝ n,
      ∀ y : EuclideanSpace ℝ n,
        irnTrueSmoothedObj A b L lam p tau xStar ≤ irnTrueSmoothedObj A b L lam p tau y := by
  have hp0 : 0 < p := by linarith
  have hsc := strictConvexOn_irnTrueSmoothedObj A b L hp htau hlam hker
  have hcont : Continuous (irnTrueSmoothedObj A b L lam p tau) := by
    have hterm : ∀ i : s, Continuous (fun x : EuclideanSpace ℝ n ↦
        ((L.toEuclideanLin x i) ^ 2 + tau ^ 2) ^ (p / 2)) := fun i ↦ by
      have hli : Continuous (fun x : EuclideanSpace ℝ n ↦ L.toEuclideanLin x i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          L.toEuclideanLin.toContinuousLinearMap.continuous
      exact ((hli.pow 2).add continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)
    unfold irnTrueSmoothedObj
    fun_prop
  by_cases hn : IsEmpty n
  · exact ⟨0, fun y ↦ by rw [Subsingleton.elim y 0], fun y _ ↦ Subsingleton.elim y 0⟩
  · rw [not_isEmpty_iff] at hn
    have hcoerc_lp := tendsto_lpRegObjective_cocompact_atTop A b L
      (by positivity : 0 < lam * (2 / p)) hp0 hker
    have hcoerc : Tendsto (irnTrueSmoothedObj A b L lam p tau)
        (cocompact (EuclideanSpace ℝ n)) atTop :=
      tendsto_atTop_mono (lpRegObjective_le_irnTrueSmoothedObj A b L hlam.le hp0 tau) hcoerc_lp
    obtain ⟨xStar, hxStar⟩ := hcont.exists_forall_le hcoerc
    exact ⟨xStar, hxStar, fun y hy ↦ (unique_of_strictConvexOn_univ hsc hxStar hy).symm⟩

/-- **Literal $T(x)$ functional**:
$T(x) = \|A x - b\|_2^2 + \lambda \|\widetilde{W}(L x) L x\|_2^2$. -/
noncomputable def irnLiteralT {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (L : Matrix s n ℝ) (lam p tau : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  ‖A.toEuclideanLin x - b‖ ^ 2 +
    lam * ‖(irnSmoothWeightMatrix p tau (L.toEuclideanLin x) * L).toEuclideanLin x‖ ^ 2

/-- Definitional unfolding of `irnLiteralT`. -/
theorem irnLiteralT_def {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (L : Matrix s n ℝ) (lam p tau : ℝ) (x : EuclideanSpace ℝ n) :
    irnLiteralT A b L lam p tau x =
      ‖A.toEuclideanLin x - b‖ ^ 2 +
        lam * ‖(irnSmoothWeightMatrix p tau (L.toEuclideanLin x) * L).toEuclideanLin x‖ ^ 2 := rfl

@[simp, grind =]
theorem irnLiteralT_eq_irnWeightedObj_self {m n s : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype s] [DecidableEq s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (L : Matrix s n ℝ) (lam p tau : ℝ) (x : EuclideanSpace ℝ n) :
    irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin x)) L lam x =
      irnLiteralT A b L lam p tau x := rfl

@[simp, grind =]
theorem irnLiteralT_zero_lam {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (L : Matrix s n ℝ) (p tau : ℝ) (x : EuclideanSpace ℝ n) :
    irnLiteralT A b L 0 p tau x = ‖A.toEuclideanLin x - b‖ ^ 2 := by simp [irnLiteralT]

/-- Nonnegativity of `irnLiteralT` for $\lambda \ge 0$. -/
theorem irnLiteralT_nonneg {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (L : Matrix s n ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (p tau : ℝ) (x : EuclideanSpace ℝ n) :
    0 ≤ irnLiteralT A b L lam p tau x :=
  add_nonneg (sq_nonneg _) (mul_nonneg hlam (sq_nonneg _))

/-- Coordinate expansion of `irnLiteralT` for $\tau \ne 0$:
$T(x) = \|A x - b\|_2^2 + \lambda \sum_i ((L x)_i^2 + \tau^2)^{(p - 2)/2} (L x)_i^2$. -/
theorem irnLiteralT_eq_sum {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (L : Matrix s n ℝ) (lam p : ℝ) {tau : ℝ} (htau : tau ≠ 0) (x : EuclideanSpace ℝ n) :
    irnLiteralT A b L lam p tau x =
      ‖A.toEuclideanLin x - b‖ ^ 2 +
        lam * ∑ i : s, ((L.toEuclideanLin x i) ^ 2 + tau ^ 2) ^ ((p - 2) / 2) *
          (L.toEuclideanLin x i) ^ 2 := by
  have hcomp : (irnSmoothWeightMatrix p tau (L.toEuclideanLin x) * L).toEuclideanLin x =
      (irnSmoothWeightMatrix p tau (L.toEuclideanLin x)).toEuclideanLin (L.toEuclideanLin x) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [irnLiteralT, hcomp, irnSmoothWeightMatrix, norm_diagonal_toEuclideanLin_sq]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, irnSmoothWeightEntry_sq p htau]

/-- **Exact IRN recursion step**
$x_k = \arg\min_x \big(\|A x - b\|_2^2 + \lambda_k \|\widetilde{W}(L x_{k-1}) L x\|_2^2\big)$. -/
noncomputable def irnExactStep {m n s : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    (lam p tau : ℝ) (xPrev : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  irnWeightedSol A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev)) L lam

/-- Definitional unfolding of `irnExactStep`. -/
theorem irnExactStep_def {m n s : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    (lam p tau : ℝ) (xPrev : EuclideanSpace ℝ n) :
    irnExactStep A b L lam p tau xPrev =
      irnWeightedSol A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev)) L lam := rfl

/-- Exact IRN iterate sequence `irnExactSeq A b L lamSeq p tau x0 k` with iteration-dependent
regularization schedule `lamSeq : ℕ → ℝ` (`lamSeq k` used at step `k + 1`). -/
noncomputable def irnExactSeq {m n s : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    (lamSeq : ℕ → ℝ) (p tau : ℝ) (x0 : EuclideanSpace ℝ n) : ℕ → EuclideanSpace ℝ n
  | 0 => x0
  | k + 1 => irnExactStep A b L (lamSeq k) p tau (irnExactSeq A b L lamSeq p tau x0 k)

@[simp, grind =]
theorem irnExactSeq_zero {m n s : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    (lamSeq : ℕ → ℝ) (p tau : ℝ) (x0 : EuclideanSpace ℝ n) :
    irnExactSeq A b L lamSeq p tau x0 0 = x0 := rfl

@[simp, grind =]
theorem irnExactSeq_succ {m n s : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    (lamSeq : ℕ → ℝ) (p tau : ℝ) (x0 : EuclideanSpace ℝ n) (k : ℕ) :
    irnExactSeq A b L lamSeq p tau x0 (k + 1) =
      irnExactStep A b L (lamSeq k) p tau (irnExactSeq A b L lamSeq p tau x0 k) := rfl

/-- Single-step decrease of `irnTrueSmoothedObj` under `irnExactStep` whenever $0 < \lambda$,
$0 < p \le 2$, $\tau \ne 0$, and $\ker(A) \cap \ker(L) = \{0\}$. -/
theorem irnTrueSmoothedObj_irnExactStep_le {m n s : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    {lam p tau : ℝ} (hlam : 0 < lam) (hp0 : 0 < p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    (xPrev : EuclideanSpace ℝ n) :
    irnTrueSmoothedObj A b L lam p tau (irnExactStep A b L lam p tau xPrev) ≤
      irnTrueSmoothedObj A b L lam p tau xPrev := by
  have hkerW : LinearMap.ker A.toEuclideanLin ⊓
      LinearMap.ker ((irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev) * L).toEuclideanLin) =
        ⊥ :=
    (ker_inf_irnSmoothWeightMatrix_mul_eq_bot_iff A L p htau (L.toEuclideanLin xPrev)).mpr hker
  have hmin := (isMin_irnWeightedObj_iff A b
    (irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev)) L (Or.inl ⟨hlam, hkerW⟩)
    (irnExactStep A b L lam p tau xPrev)).mpr rfl
  exact irnTrueSmoothedObj_le_of_irnWeightedObj_le A b L hlam.le hp0 hp2 htau (hmin xPrev)

/-- **Monotonicity (`Antitone`) of `irnTrueSmoothedObj` along the exact IRN sequence** for a fixed
regularization parameter $\lambda > 0$, $0 < p \le 2$, $\tau \ne 0$, and
$\ker(A) \cap \ker(L) = \{0\}$. -/
theorem irnTrueSmoothedObj_irnExactSeq_antitone {m n s : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    {lam p tau : ℝ} (hlam : 0 < lam) (hp0 : 0 < p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    (x0 : EuclideanSpace ℝ n) :
    Antitone (fun k : ℕ ↦
      irnTrueSmoothedObj A b L lam p tau (irnExactSeq A b L (fun _ ↦ lam) p tau x0 k)) :=
  antitone_nat_of_succ_le fun _ ↦
    irnTrueSmoothedObj_irnExactStep_le A b L hlam hp0 hp2 htau hker _

end WeightedTikhonovAndRecursion

end Papers.arxiv_2502_02303
