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

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Compact

/-!
# Linear Inverse Problems and Unsmoothed IRN Majorants (`arXiv:2502.02303v1`)

This module formalizes (under standard Lean axioms) Sections 1 and 2.1 of Onisk and Sabaté Landman
(`arXiv:2502.02303v1`): the discrete linear inverse problem setup, $\ell_p$-regularized variational
objectives, and unsmoothed iteratively reweighted norm (IRN) weight matrices and quadratic tangent
majorants on finite-dimensional real Euclidean spaces `EuclideanSpace ℝ n`.

## Main declarations

- `Papers.«arxiv-2502.02303».forwardMeasurement`, `Papers.«arxiv-2502.02303».lpSemiNormPow`,
  `Papers.«arxiv-2502.02303».lpRegObjective`: discrete forward measurement model
  $A x_{\mathrm{true}} + \epsilon = b$, powered $\ell_p$ semi-norm $\|u\|_p^p = \sum_i |u_i|^p$,
  and $\ell_p$-regularized variational objective $\|A x - b\|_2^2 + \lambda \|L x\|_p^p$, together
  with convexity at $p = 1$, non-convexity witnesses for $0 < p < 1$, coercivity and global
  minimizer existence under $\ker(A) \cap \ker(L) = \{0\}$, strict convexity and uniqueness when
  $p > 1$ or $\ker(A) = \{0\}$, and a concrete `Fin 2` counterexample demonstrating non-uniqueness
  of the unsmoothed $p = 1$ objective under $\ker(A) \cap \ker(L) = \{0\}$ alone.
- `Papers.«arxiv-2502.02303».irnRawFunctional`, `Papers.«arxiv-2502.02303».irnRawWeightEntry`,
  `Papers.«arxiv-2502.02303».irnRawWeightMatrix`, `Papers.«arxiv-2502.02303».irnRawMajorant`:
  unsmoothed $\ell_p$ regularizer $\Phi(x) = \frac{1}{p}\|L x\|_p^p$, diagonal weight matrix
  $W(u)$, nonlinear weighted $\ell_2$ identity, and quadratic tangent majorant $\Phi^{\bar{x}}$
  satisfying quadraticity, value match, Fréchet derivative / Euclidean gradient match, and global
  majorization for $0 < p \le 2$ at points with nonzero transformed coordinates.

## Source correspondence

- `\label{sec:Intro}`, `\label{eq:original}`, `\label{eq:l1}`
  (`main_final.tex`, Section 1): `forwardMeasurement`,
  `lpSemiNormPow`, `convexOn_lpSemiNormPow_one`, `not_convexOn_lpSemiNormPow_fin_one`,
  `lpRegObjective`, `exists_isLeast_lpRegObjective`, `strictConvexOn_lpRegObjective_of_one_lt`,
  `strictConvexOn_lpRegObjective_of_ker_eq_bot`, `existsUnique_isMin_lpRegObjective_of_one_lt`,
  `existsUnique_isMin_lpRegObjective_of_ker_eq_bot`,
  `exists_nonUnique_isMin_lpRegObjective_one_fin_two`.
- `\label{Sec-IRN}`, `\label{eq:l1weights}`, `\label{majorant}` (Section 2.1):
  `irnRawFunctional`, `irnRawWeightEntry`, `irnRawWeightMatrix`,
  `irnRawWeightMatrix_norm_sq_eq`, `irnRawMajorant`, `irnRawMajorant_eq_quad_add_const`,
  `irnRawMajorant_self`, `hasFDerivAt_irnRawMajorant`, `hasFDerivAt_irnRawFunctional`,
  `fderiv_irnRawMajorant_eq_irnRawFunctional`, `gradient_irnRawMajorant_eq_irnRawFunctional`,
  `irnRawFunctional_le_irnRawMajorant`.

## Formalization notes

- In Section 1 (`\label{eq:l1}`), the informal remark that $\ker(A) \cap \ker(L) = \{0\}$ suffices
  for uniqueness of the unsmoothed $p = 1$ problem $\min_x \|A x - b\|_2^2 + \lambda \|L x\|_1$
  does not hold in general when $\ker(A) \ne \{0\}$ because $\|\cdot\|_1$ is convex rather than
  strictly convex (`exists_nonUnique_isMin_lpRegObjective_one_fin_two` gives an explicit `Fin 2`
  counterexample with $A = [1\;\; -1]$, $L = I_2$, $\ker(A) \cap \ker(L) = \{0\}$, $b = [2]$, and
  $\lambda = 2$, where both $(0, -1)$ and $(1, 0)$ are global minimizers). Uniqueness holds
  whenever $p > 1$, whenever $\ker(A) = \{0\}$ with $p \ge 1$, or for the smoothed objective with
  $\tau \ne 0$ and $1 \le p \le 2$ under $\ker(A) \cap \ker(L) = \{0\}$ (see `SmoothedMajorant`).
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped Gradient InnerProductSpace Topology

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

private lemma exists_pos_le_max_norm_of_ker_inf_eq_bot {m n s : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype s] {A : Matrix m n ℝ} {L : Matrix s n ℝ}
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥) :
    ∃ c > 0, ∀ x : EuclideanSpace ℝ n,
      c * ‖x‖ ≤ max ‖A.toEuclideanLin x‖ ‖L.toEuclideanLin x‖ := by
  let g : EuclideanSpace ℝ n → ℝ := fun x ↦ max ‖A.toEuclideanLin x‖ ‖L.toEuclideanLin x‖
  have hg_cont : Continuous g :=
    (A.toEuclideanLin.toContinuousLinearMap.continuous.norm).max
      (L.toEuclideanLin.toContinuousLinearMap.continuous.norm)
  have hg_pos : ∀ x : EuclideanSpace ℝ n, x ≠ 0 → 0 < g x := by
    intro x hx
    by_contra hle
    push Not at hle
    have hA0 := norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (norm_nonneg _))
    have hL0 := norm_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (norm_nonneg _))
    have hmem : x ∈ LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin := ⟨hA0, hL0⟩
    rw [hker, Submodule.mem_bot] at hmem
    exact hx hmem
  by_cases hn : IsEmpty n
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0, norm_zero, mul_zero]
    exact le_max_of_le_left (norm_nonneg _)
  · rw [not_isEmpty_iff] at hn
    let e0 : EuclideanSpace ℝ n := EuclideanSpace.single (Classical.arbitrary n) 1
    have hne : (Metric.sphere (0 : EuclideanSpace ℝ n) 1).Nonempty :=
      ⟨e0, by simp [e0, PiLp.norm_single]⟩
    obtain ⟨xMin, hxMin_mem, hxMin_le⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).exists_isMinOn hne hg_cont.continuousOn
    have hxMin_norm : ‖xMin‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hxMin_mem
    have hxMin_ne : xMin ≠ 0 := fun h0 ↦ by simp [h0] at hxMin_norm
    refine ⟨g xMin, hg_pos xMin hxMin_ne, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · rw [norm_zero, mul_zero]; exact le_max_of_le_left (norm_nonneg _)
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu_mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
          inv_mul_cancel₀ hxn.ne']
      have hmin : g xMin ≤ g (‖x‖⁻¹ • x) := hxMin_le hu_mem
      have hgu : g (‖x‖⁻¹ • x) = ‖x‖⁻¹ * g x := by
        dsimp [g]
        rw [map_smul, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
          ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hxn.le)]
      rw [hgu] at hmin
      have hmul : ‖x‖ * g xMin ≤ g x := (le_inv_mul_iff₀ hxn).mp hmin
      rwa [mul_comm] at hmul

private lemma norm_diagonal_toEuclideanLin_sq {s : Type*} [Fintype s] [DecidableEq s]
    (d : s → ℝ) (u : EuclideanSpace ℝ s) :
    ‖(Matrix.diagonal d).toEuclideanLin u‖ ^ 2 = ∑ i, (d i * u i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (Matrix.diagonal d).toEuclideanLin u i = d i * u i := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  rw [h1, Real.norm_eq_abs, sq_abs]

private lemma exists_coord_abs_ge_div_sqrt {s : Type*} [Fintype s]
    {u : EuclideanSpace ℝ s} (hu : u ≠ 0) :
    ∃ i : s, ‖u‖ / Real.sqrt (Fintype.card s) ≤ |u i| := by
  have hs_ne : Nonempty s := by
    by_contra hempty; rw [not_nonempty_iff] at hempty; exact hu (Subsingleton.elim u 0)
  obtain ⟨iMax, _, hiMax⟩ := Finset.exists_max_image Finset.univ (fun i : s ↦ |u i|)
    Finset.univ_nonempty
  have hcard_pos : 0 < (Fintype.card s : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨iMax, (div_le_iff₀ (Real.sqrt_pos.mpr hcard_pos)).mpr ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  calc ‖u‖ ^ 2 = ∑ i : s, ‖u i‖ ^ 2 := EuclideanSpace.norm_sq_eq u
    _ ≤ ∑ _i : s, |u iMax| ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hiMax i (Finset.mem_univ i)) 2
    _ = (|u iMax| * Real.sqrt (Fintype.card s)) ^ 2 := by
        simp [mul_pow, Real.sq_sqrt hcard_pos.le, mul_comm]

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

/-! ### 2. Linear inverse problem & $\ell_p$-regularized objective (Section 1) -/

section LinearInverseProblem

/-- Discrete linear forward measurement model $A x_{\mathrm{true}} + \epsilon$ on finite-dimensional
real Euclidean spaces. -/
noncomputable def forwardMeasurement {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (xTrue : EuclideanSpace ℝ n) (ε : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ m :=
  A.toEuclideanLin xTrue + ε

/-- Definitional unfolding of `forwardMeasurement`. -/
theorem forwardMeasurement_def {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (xTrue : EuclideanSpace ℝ n) (ε : EuclideanSpace ℝ m) :
    forwardMeasurement A xTrue ε = A.toEuclideanLin xTrue + ε := rfl

@[simp, grind =]
theorem forwardMeasurement_zero_noise {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (xTrue : EuclideanSpace ℝ n) :
    forwardMeasurement A xTrue 0 = A.toEuclideanLin xTrue := by simp [forwardMeasurement]

@[simp, grind =]
theorem forwardMeasurement_zero_signal {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (ε : EuclideanSpace ℝ m) :
    forwardMeasurement A 0 ε = ε := by simp [forwardMeasurement]

@[simp, grind =]
theorem forwardMeasurement_sub_true {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (xTrue : EuclideanSpace ℝ n) (ε : EuclideanSpace ℝ m) :
    A.toEuclideanLin xTrue - forwardMeasurement A xTrue ε = -ε := by simp [forwardMeasurement]

/-- Powered $\ell_p$ semi-norm functional $\|u\|_p^p = \sum_{i} |u_i|^p$ on `EuclideanSpace ℝ s`. -/
noncomputable def lpSemiNormPow {s : Type*} [Fintype s] (p : ℝ) (u : EuclideanSpace ℝ s) : ℝ :=
  ∑ i : s, |u i| ^ p

/-- Definitional unfolding of `lpSemiNormPow`. -/
theorem lpSemiNormPow_def {s : Type*} [Fintype s] (p : ℝ) (u : EuclideanSpace ℝ s) :
    lpSemiNormPow p u = ∑ i : s, |u i| ^ p := rfl

/-- `lpSemiNormPow p u` is nonnegative for every $p \in \mathbb{R}$ and $u$. -/
theorem lpSemiNormPow_nonneg {s : Type*} [Fintype s] (p : ℝ) (u : EuclideanSpace ℝ s) :
    0 ≤ lpSemiNormPow p u :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (u i)) p

@[simp, grind =]
theorem lpSemiNormPow_zero_of_pos {s : Type*} [Fintype s] {p : ℝ} (hp : 0 < p) :
    lpSemiNormPow p (0 : EuclideanSpace ℝ s) = 0 := by simp [lpSemiNormPow, Real.zero_rpow hp.ne']

@[simp, grind =]
theorem lpSemiNormPow_neg {s : Type*} [Fintype s] (p : ℝ) (u : EuclideanSpace ℝ s) :
    lpSemiNormPow p (-u) = lpSemiNormPow p u := by simp [lpSemiNormPow]

/-- Absolute $p$-homogeneity of `lpSemiNormPow`: $\|c \cdot u\|_p^p = |c|^p \|u\|_p^p$. -/
theorem lpSemiNormPow_smul {s : Type*} [Fintype s] (p c : ℝ) (u : EuclideanSpace ℝ s) :
    lpSemiNormPow p (c • u) = |c| ^ p * lpSemiNormPow p u := by
  rw [lpSemiNormPow, lpSemiNormPow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change |c * u i| ^ p = |c| ^ p * |u i| ^ p
  rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (u i))]

@[simp, grind =]
theorem lpSemiNormPow_one_eq_sum_abs {s : Type*} [Fintype s] (u : EuclideanSpace ℝ s) :
    lpSemiNormPow 1 u = ∑ i : s, |u i| := by simp [lpSemiNormPow]

@[simp, grind =]
theorem lpSemiNormPow_two_eq_norm_sq {s : Type*} [Fintype s] (u : EuclideanSpace ℝ s) :
    lpSemiNormPow 2 u = ‖u‖ ^ 2 := by
  rw [lpSemiNormPow, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, Real.rpow_two]

/-- For $0 < p$, `lpSemiNormPow p u = 0` if and only if $u = 0$. -/
theorem lpSemiNormPow_eq_zero_iff {s : Type*} [Fintype s] {p : ℝ} (hp : 0 < p)
    {u : EuclideanSpace ℝ s} : lpSemiNormPow p u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h, lpSemiNormPow_zero_of_pos hp]⟩
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    fun i _ ↦ Real.rpow_nonneg (abs_nonneg (u i)) p).mp h0
  ext i
  by_contra hne
  exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) p).ne' (hall i (Finset.mem_univ i))

/-- Continuity of $u \mapsto \|u\|_p^p$ on `EuclideanSpace ℝ s` for $0 < p$. -/
theorem continuous_lpSemiNormPow {s : Type*} [Fintype s] {p : ℝ} (hp : 0 < p) :
    Continuous (lpSemiNormPow p : EuclideanSpace ℝ s → ℝ) := by
  have hterm : ∀ i : s, Continuous (fun u : EuclideanSpace ℝ s ↦ |u i| ^ p) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs).rpow_const fun _ ↦ Or.inr hp.le
  unfold lpSemiNormPow
  fun_prop

/-- At $p = 1$, $u \mapsto \|u\|_1^1 = \sum_i |u_i|$ is convex on all of `EuclideanSpace ℝ s`. -/
theorem convexOn_lpSemiNormPow_one {s : Type*} [Fintype s] :
    ConvexOn ℝ univ (lpSemiNormPow 1 : EuclideanSpace ℝ s → ℝ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  simp only [lpSemiNormPow_one_eq_sum_abs, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc |(a • u + b • v) i| = |a * u i + b * v i| := rfl
    _ ≤ |a * u i| + |b * v i| := abs_add_le _ _
    _ = a * |u i| + b * |v i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- For $1 < p$, $u \mapsto \|u\|_p^p = \sum_i |u_i|^p$ is strictly convex on
`EuclideanSpace ℝ s`. -/
theorem strictConvexOn_lpSemiNormPow {s : Type*} [Fintype s] {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ univ (lpSemiNormPow p : EuclideanSpace ℝ s → ℝ) := by
  have hsc : StrictConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ p) := strictConvexOn_rpow hp
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  obtain ⟨i0, hi0⟩ : ∃ i : s, u i ≠ v i := by
    by_contra hall; push Not at hall; exact huv (by ext i; exact hall i)
  have htri : ∀ i : s, |(a • u + b • v) i| ≤ a * |u i| + b * |v i| := fun i ↦ by
    calc |a * u i + b * v i| ≤ |a * u i| + |b * v i| := abs_add_le _ _
      _ = a * |u i| + b * |v i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha.le, abs_of_nonneg hb.le]
  simp only [lpSemiNormPow, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ (Real.rpow_le_rpow (abs_nonneg _) (htri i)
      (by linarith)).trans (hsc.convexOn.2 (abs_nonneg (u i)) (abs_nonneg (v i)) ha.le hb.le hab))
    ⟨i0, Finset.mem_univ i0, ?_⟩
  rcases eq_or_ne |u i0| |v i0| with habs_eq | habs_ne
  · have hui0_ne : u i0 ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero, eq_comm, abs_eq_zero] at habs_eq; exact hi0 (h0.trans habs_eq.symm)
    have hneg : v i0 = -u i0 := (abs_eq_abs.mp habs_eq.symm).resolve_left fun h ↦ hi0 h.symm
    have hstrict_tri : |(a • u + b • v) i0| < a * |u i0| + b * |v i0| := by
      change |a * u i0 + b * v i0| < a * |u i0| + b * |v i0|
      rw [hneg, abs_neg, (by ring : a * u i0 + b * -u i0 = (a - b) * u i0), abs_mul]
      have hab_lt : |a - b| < a + b := by rw [abs_lt]; constructor <;> linarith
      calc |a - b| * |u i0| < (a + b) * |u i0| :=
            mul_lt_mul_of_pos_right hab_lt (abs_pos.mpr hui0_ne)
        _ = a * |u i0| + b * |u i0| := add_mul a b |u i0|
    exact (Real.rpow_lt_rpow (abs_nonneg _) hstrict_tri (by linarith)).trans_le
      (hsc.convexOn.2 (abs_nonneg _) (abs_nonneg _) ha.le hb.le hab)
  · exact (Real.rpow_le_rpow (abs_nonneg _) (htri i0) (by linarith)).trans_lt
      (hsc.2 (abs_nonneg _) (abs_nonneg _) habs_ne ha hb hab)

/-- Convexity of `lpSemiNormPow p` on `EuclideanSpace ℝ s` for $1 \le p$. -/
theorem convexOn_lpSemiNormPow {s : Type*} [Fintype s] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ univ (lpSemiNormPow p : EuclideanSpace ℝ s → ℝ) := by
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · exact convexOn_lpSemiNormPow_one
  · exact (strictConvexOn_lpSemiNormPow hp_gt).convexOn

/-- Non-convexity of `lpSemiNormPow p` on `EuclideanSpace ℝ (Fin 1)` for every $0 < p < 1$. -/
theorem not_convexOn_lpSemiNormPow_fin_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ ConvexOn ℝ univ (lpSemiNormPow p : EuclideanSpace ℝ (Fin 1) → ℝ) := by
  intro hconv
  let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hmid := hconv.2 (mem_univ (0 : EuclideanSpace ℝ (Fin 1))) (mem_univ e1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 : lpSemiNormPow p (0 : EuclideanSpace ℝ (Fin 1)) = 0 := lpSemiNormPow_zero_of_pos hp0
  have he1 : lpSemiNormPow p e1 = 1 := by simp [lpSemiNormPow, e1]
  have hhalf : lpSemiNormPow p ((1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)) + (1 / 2 : ℝ) • e1) =
      (1 / 2 : ℝ) ^ p := by simp [lpSemiNormPow, e1]
  rw [h0, he1, hhalf] at hmid
  simp only [smul_eq_mul] at hmid
  have hgt := Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hp1
  rw [Real.rpow_one] at hgt
  linarith

/-- Variational $\ell_p$-regularized objective
$\|A x - b\|_2^2 + \lambda \|L x\|_p^p$ on `EuclideanSpace ℝ n`. -/
noncomputable def lpRegObjective {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ) (lam p : ℝ)
    (x : EuclideanSpace ℝ n) : ℝ :=
  ‖A.toEuclideanLin x - b‖ ^ 2 + lam * lpSemiNormPow p (L.toEuclideanLin x)

/-- Definitional unfolding of `lpRegObjective`. -/
theorem lpRegObjective_def {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype s]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ) (lam p : ℝ)
    (x : EuclideanSpace ℝ n) :
    lpRegObjective A b L lam p x =
      ‖A.toEuclideanLin x - b‖ ^ 2 + lam * lpSemiNormPow p (L.toEuclideanLin x) := rfl

@[simp, grind =]
theorem lpRegObjective_zero_lam {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ) (p : ℝ)
    (x : EuclideanSpace ℝ n) :
    lpRegObjective A b L 0 p x = ‖A.toEuclideanLin x - b‖ ^ 2 := by simp [lpRegObjective]

@[simp, grind =]
theorem lpRegObjective_at_zero {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ) (lam : ℝ)
    {p : ℝ} (hp : 0 < p) :
    lpRegObjective A b L lam p 0 = ‖b‖ ^ 2 := by simp [lpRegObjective, lpSemiNormPow_zero_of_pos hp]

/-- Nonnegativity of `lpRegObjective` for $\lambda \ge 0$. -/
theorem lpRegObjective_nonneg {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype s]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (p : ℝ) (x : EuclideanSpace ℝ n) :
    0 ≤ lpRegObjective A b L lam p x :=
  add_nonneg (sq_nonneg _) (mul_nonneg hlam (lpSemiNormPow_nonneg p _))

/-- Continuity of `lpRegObjective` for $0 < p$. -/
theorem continuous_lpRegObjective {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ) (lam : ℝ)
    {p : ℝ} (hp : 0 < p) :
    Continuous (lpRegObjective A b L lam p) := by
  unfold lpRegObjective
  exact (((A.toEuclideanLin.toContinuousLinearMap.continuous.sub continuous_const).norm).pow 2).add
    (continuous_const.mul ((continuous_lpSemiNormPow hp).comp
      L.toEuclideanLin.toContinuousLinearMap.continuous))

/-- Coercivity of `lpRegObjective`: when $0 < \lambda$, $0 < p$, and
$\ker(A) \cap \ker(L) = \{0\}$, `lpRegObjective A b L lam p x` tends to $+\infty$ along the
cocompact filter. -/
theorem tendsto_lpRegObjective_cocompact_atTop {m n s : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype s]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥) :
    Tendsto (lpRegObjective A b L lam p) (cocompact (EuclideanSpace ℝ n)) atTop := by
  obtain ⟨c, hc_pos, hmax⟩ := exists_pos_le_max_norm_of_ker_inf_eq_bot hker
  rw [Filter.tendsto_atTop]
  intro M
  let R1 : ℝ := (Real.sqrt (max M 0) + ‖b‖) / c + 1
  let R2 : ℝ := Real.sqrt (Fintype.card s + 1) * ((max M 0 / lam) ^ (1 / p) + 1) / c + 1
  filter_upwards [(tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ n)).eventually
    (eventually_ge_atTop (max R1 R2))] with x hx
  have hx1 : R1 ≤ ‖x‖ := (le_max_left R1 R2).trans hx
  have hx2 : R2 ≤ ‖x‖ := (le_max_right R1 R2).trans hx
  rcases le_max_iff.mp (hmax x) with hA | hL
  · have hAx_ge : Real.sqrt (max M 0) + ‖b‖ ≤ ‖A.toEuclideanLin x‖ := by
      have h1 := mul_le_mul_of_nonneg_left hx1 hc_pos.le
      have h2 : Real.sqrt (max M 0) + ‖b‖ + c = c * R1 := by dsimp [R1]; field_simp [hc_pos.ne']
      linarith
    have hres : Real.sqrt (max M 0) ≤ ‖A.toEuclideanLin x - b‖ := by
      linarith [norm_sub_norm_le (A.toEuclideanLin x) b]
    have hsq : max M 0 ≤ ‖A.toEuclideanLin x - b‖ ^ 2 := by
      calc max M 0 = Real.sqrt (max M 0) ^ 2 := (Real.sq_sqrt (le_max_right M 0)).symm
        _ ≤ ‖A.toEuclideanLin x - b‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hres 2
    dsimp [lpRegObjective]
    linarith [mul_nonneg hlam.le (lpSemiNormPow_nonneg p (L.toEuclideanLin x)), le_max_left M 0]
  · have hLx_pos : 0 < ‖L.toEuclideanLin x‖ :=
      (mul_pos hc_pos ((by dsimp [R2]; positivity : 0 < R2).trans_le hx2)).trans_le hL
    obtain ⟨i0, hi0⟩ := exists_coord_abs_ge_div_sqrt (norm_pos_iff.mp hLx_pos)
    have hcard_pos : 0 < Real.sqrt (Fintype.card s) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by
        by_contra hs0
        have hempty : IsEmpty s := Fintype.card_eq_zero_iff.mp (by omega)
        simp [Subsingleton.elim (L.toEuclideanLin x) 0] at hLx_pos))
    have hLx_ge : Real.sqrt (Fintype.card s + 1) * ((max M 0 / lam) ^ (1 / p) + 1) ≤
        ‖L.toEuclideanLin x‖ := by
      have h1 := mul_le_mul_of_nonneg_left hx2 hc_pos.le
      have h2 : Real.sqrt (Fintype.card s + 1) * ((max M 0 / lam) ^ (1 / p) + 1) + c = c * R2 := by
        dsimp [R2]; field_simp [hc_pos.ne']
      linarith
    have hcoord_ge : (max M 0 / lam) ^ (1 / p) ≤ |L.toEuclideanLin x i0| := by
      have hdiv : (max M 0 / lam) ^ (1 / p) + 1 ≤
          ‖L.toEuclideanLin x‖ / Real.sqrt (Fintype.card s) := by
        rw [le_div_iff₀ hcard_pos]
        have hstep := mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by linarith : (Fintype.card s : ℝ) ≤ Fintype.card s + 1))
          (by positivity : 0 ≤ (max M 0 / lam) ^ (1 / p) + 1)
        linarith
      linarith
    have hrpow_ge : max M 0 / lam ≤ |L.toEuclideanLin x i0| ^ p := by
      have hbase_nonneg : 0 ≤ max M 0 / lam := div_nonneg (le_max_right M 0) hlam.le
      calc max M 0 / lam = ((max M 0 / lam) ^ (1 / p)) ^ p := by
            rw [← Real.rpow_mul hbase_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one]
        _ ≤ |L.toEuclideanLin x i0| ^ p := Real.rpow_le_rpow (by positivity) hcoord_ge hp.le
    have hsum_ge : |L.toEuclideanLin x i0| ^ p ≤ lpSemiNormPow p (L.toEuclideanLin x) :=
      Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i0)
    have hterm : max M 0 ≤ lam * lpSemiNormPow p (L.toEuclideanLin x) := by
      linarith [(div_le_iff₀ hlam).mp (hrpow_ge.trans hsum_ge)]
    dsimp [lpRegObjective]
    linarith [sq_nonneg ‖A.toEuclideanLin x - b‖, le_max_left M 0]

/-- Global minimizer existence for `lpRegObjective A b L lam p` whenever $0 < \lambda$, $0 < p$,
and $\ker(A) \cap \ker(L) = \{0\}$. -/
theorem exists_isLeast_lpRegObjective {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥) :
    ∃ xStar : EuclideanSpace ℝ n,
      IsLeast (range (lpRegObjective A b L lam p)) (lpRegObjective A b L lam p xStar) := by
  by_cases hn : IsEmpty n
  · exact ⟨0, ⟨0, rfl⟩, fun _ ⟨y, hy⟩ ↦ hy ▸ by rw [Subsingleton.elim y 0]⟩
  · rw [not_isEmpty_iff] at hn
    obtain ⟨xStar, hxStar⟩ := (continuous_lpRegObjective A b L lam hp).exists_forall_le
      (tendsto_lpRegObjective_cocompact_atTop A b L hlam hp hker)
    exact ⟨xStar, ⟨xStar, rfl⟩, fun _ ⟨y, hy⟩ ↦ hy ▸ hxStar y⟩

/-- Strict convexity of `lpRegObjective A b L lam p` when $1 < p$, $0 < \lambda$, and
$\ker(A) \cap \ker(L) = \{0\}$. -/
theorem strictConvexOn_lpRegObjective_of_one_lt {m n s : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    {lam p : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥) :
    StrictConvexOn ℝ univ (lpRegObjective A b L lam p) := by
  have hsc_lp := strictConvexOn_lpSemiNormPow (s := s) hp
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
  rcases eq_or_ne (L.toEuclideanLin x) (L.toEuclideanLin y) with hLeq | hLne
  · have hAne : A.toEuclideanLin (x - y) ≠ 0 := fun hA0 ↦ hxy <| sub_eq_zero.mp <| by
      have hL0 : L.toEuclideanLin (x - y) = 0 := by rw [map_sub, hLeq, sub_self]
      have hmem : x - y ∈ LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin :=
        ⟨hA0, hL0⟩
      rwa [hker, Submodule.mem_bot] at hmem
    have hpos_quad := mul_pos (mul_pos ha hc) (sq_pos_of_pos (norm_pos_iff.mpr hAne))
    have hlp_le : lpSemiNormPow p (L.toEuclideanLin (a • x + c • y)) ≤
        a * lpSemiNormPow p (L.toEuclideanLin x) + c * lpSemiNormPow p (L.toEuclideanLin y) := by
      rw [map_add, map_smul, map_smul]
      simpa only [smul_eq_mul] using hsc_lp.convexOn.2 (mem_univ _) (mem_univ _) ha.le hc.le hac
    dsimp [lpRegObjective]; linarith [mul_le_mul_of_nonneg_left hlp_le hlam.le]
  · have hlp_lt : lpSemiNormPow p (L.toEuclideanLin (a • x + c • y)) <
        a * lpSemiNormPow p (L.toEuclideanLin x) + c * lpSemiNormPow p (L.toEuclideanLin y) := by
      rw [map_add, map_smul, map_smul]
      simpa only [smul_eq_mul] using hsc_lp.2 (mem_univ _) (mem_univ _) hLne ha hc hac
    dsimp [lpRegObjective]
    linarith [mul_lt_mul_of_pos_left hlp_lt hlam,
      mul_nonneg (mul_nonneg ha.le hc.le) (sq_nonneg ‖A.toEuclideanLin (x - y)‖)]

/-- Strict convexity of `lpRegObjective A b L lam p` when $0 \le \lambda$, $1 \le p$, and
$\ker(A) = \{0\}$. -/
theorem strictConvexOn_lpRegObjective_of_ker_eq_bot {m n s : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    {lam p : ℝ} (hlam : 0 ≤ lam) (hp : 1 ≤ p)
    (hkerA : LinearMap.ker A.toEuclideanLin = ⊥) :
    StrictConvexOn ℝ univ (lpRegObjective A b L lam p) := by
  have hconv_lp := convexOn_lpSemiNormPow (s := s) hp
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
  have hAne : A.toEuclideanLin (x - y) ≠ 0 := fun hA0 ↦ hxy <| sub_eq_zero.mp <| by
    have hmem : x - y ∈ LinearMap.ker A.toEuclideanLin := hA0
    rwa [hkerA, Submodule.mem_bot] at hmem
  have hpos_quad := mul_pos (mul_pos ha hc) (sq_pos_of_pos (norm_pos_iff.mpr hAne))
  have hlp_le : lpSemiNormPow p (L.toEuclideanLin (a • x + c • y)) ≤
      a * lpSemiNormPow p (L.toEuclideanLin x) + c * lpSemiNormPow p (L.toEuclideanLin y) := by
    rw [map_add, map_smul, map_smul]
    simpa only [smul_eq_mul] using hconv_lp.2 (mem_univ _) (mem_univ _) ha.le hc.le hac
  simp only [smul_eq_mul]; dsimp [lpRegObjective]
  linarith [mul_le_mul_of_nonneg_left hlp_le hlam]

/-- Existence and uniqueness of the global minimizer of `lpRegObjective A b L lam p` when
$1 < p$, $0 < \lambda$, and $\ker(A) \cap \ker(L) = \{0\}$. -/
theorem existsUnique_isMin_lpRegObjective_of_one_lt {m n s : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    {lam p : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥) :
    ∃! xStar : EuclideanSpace ℝ n,
      ∀ y : EuclideanSpace ℝ n,
        lpRegObjective A b L lam p xStar ≤ lpRegObjective A b L lam p y := by
  obtain ⟨xStar, _, hxMin⟩ := exists_isLeast_lpRegObjective A b L (lam := lam) (p := p) hlam
    (by linarith) hker
  have hxForall : ∀ y, lpRegObjective A b L lam p xStar ≤ lpRegObjective A b L lam p y :=
    fun y ↦ hxMin ⟨y, rfl⟩
  exact ⟨xStar, hxForall, fun y hy ↦ (unique_of_strictConvexOn_univ
    (strictConvexOn_lpRegObjective_of_one_lt A b L hp hlam hker) hxForall hy).symm⟩

/-- Existence and uniqueness of the global minimizer of `lpRegObjective A b L lam p` when
$0 \le \lambda$, $1 \le p$, and $\ker(A) = \{0\}$. -/
theorem existsUnique_isMin_lpRegObjective_of_ker_eq_bot {m n s : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype s] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ)
    {lam p : ℝ} (hlam : 0 ≤ lam) (hp : 1 ≤ p)
    (hkerA : LinearMap.ker A.toEuclideanLin = ⊥) :
    ∃! xStar : EuclideanSpace ℝ n,
      ∀ y : EuclideanSpace ℝ n,
        lpRegObjective A b L lam p xStar ≤ lpRegObjective A b L lam p y := by
  have hsc := strictConvexOn_lpRegObjective_of_ker_eq_bot A b L hlam hp hkerA
  by_cases hn : IsEmpty n
  · exact ⟨0, fun y ↦ by rw [Subsingleton.elim y 0], fun y _ ↦ Subsingleton.elim y 0⟩
  · rw [not_isEmpty_iff] at hn
    have hker0 : LinearMap.ker A.toEuclideanLin ⊓
        LinearMap.ker (0 : Matrix (Fin 1) n ℝ).toEuclideanLin = ⊥ := by simp [hkerA]
    obtain ⟨c, hc_pos, hmax⟩ := exists_pos_le_max_norm_of_ker_inf_eq_bot hker0
    have hcoerc : Tendsto (lpRegObjective A b L lam p)
        (cocompact (EuclideanSpace ℝ n)) atTop := by
      rw [Filter.tendsto_atTop]
      intro M
      let R : ℝ := (Real.sqrt (max M 0) + ‖b‖) / c + 1
      filter_upwards [(tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ n)).eventually
        (eventually_ge_atTop R)] with x hx
      have hAx : c * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by simpa using hmax x
      have hAx_ge : Real.sqrt (max M 0) + ‖b‖ ≤ ‖A.toEuclideanLin x‖ := by
        have h1 := mul_le_mul_of_nonneg_left hx hc_pos.le
        have h2 : Real.sqrt (max M 0) + ‖b‖ + c = c * R := by dsimp [R]; field_simp [hc_pos.ne']
        linarith
      have hres : Real.sqrt (max M 0) ≤ ‖A.toEuclideanLin x - b‖ := by
        linarith [norm_sub_norm_le (A.toEuclideanLin x) b]
      have hsq : max M 0 ≤ ‖A.toEuclideanLin x - b‖ ^ 2 := by
        calc max M 0 = Real.sqrt (max M 0) ^ 2 := (Real.sq_sqrt (le_max_right M 0)).symm
          _ ≤ ‖A.toEuclideanLin x - b‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hres 2
      dsimp [lpRegObjective]
      linarith [mul_nonneg hlam (lpSemiNormPow_nonneg p (L.toEuclideanLin x)), le_max_left M 0]
    obtain ⟨xStar, hxStar⟩ :=
      (continuous_lpRegObjective A b L lam (by linarith)).exists_forall_le hcoerc
    exact ⟨xStar, hxStar, fun y hy ↦ (unique_of_strictConvexOn_univ hsc hxStar hy).symm⟩

/-- **Concrete `Fin 2` counterexample to $p = 1$ uniqueness under $\ker(A) \cap \ker(L) = \{0\}$
alone.** For $A = [1\;\; -1] \in \mathbb{R}^{1 \times 2}$, $L = I_2 \in \mathbb{R}^{2 \times 2}$,
$b = [2] \in \mathbb{R}^1$, and $\lambda = 2 > 0$, we have $\ker(A) \cap \ker(L) = \{0\}$, yet
both $x^{(0)} = (0, -1)$ and $x^{(1)} = (1, 0)$ are distinct global minimizers of
$\|A x - b\|_2^2 + \lambda \|L x\|_1^1$ attaining minimum value $3$. -/
theorem exists_nonUnique_isMin_lpRegObjective_one_fin_two :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 1))
      (L : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (x0 x1 : EuclideanSpace ℝ (Fin 2)),
      0 < lam ∧
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ ∧
      x0 ≠ x1 ∧
      (∀ y, lpRegObjective A b L lam 1 x0 ≤ lpRegObjective A b L lam 1 y) ∧
      (∀ y, lpRegObjective A b L lam 1 x1 ≤ lpRegObjective A b L lam 1 y) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1]]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  let L : Matrix (Fin 2) (Fin 2) ℝ := 1
  let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  let x1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ := by
    have hkerL : LinearMap.ker L.toEuclideanLin = ⊥ := by simp [L, Matrix.toEuclideanLin]
    simp [hkerL]
  have hx_ne : x0 ≠ x1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [x0, x1] at h0
  have heval : ∀ y : EuclideanSpace ℝ (Fin 2),
      lpRegObjective A b L 2 1 y = (y 0 - y 1 - 2) ^ 2 + 2 * (|y 0| + |y 1|) := fun y ↦ by
    rw [lpRegObjective, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, lpSemiNormPow_one_eq_sum_abs,
      Fin.sum_univ_two]
    have hAy : (A.toEuclideanLin y - b) 0 = y 0 - y 1 - 2 := by
      simp [A, b, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]; ring
    have hLy : L.toEuclideanLin y = y := by simp [L, Matrix.toEuclideanLin]
    rw [hAy, hLy, Real.norm_eq_abs, sq_abs]
  have hge3 : ∀ y : EuclideanSpace ℝ (Fin 2), 3 ≤ lpRegObjective A b L 2 1 y := fun y ↦ by
    rw [heval y]
    have hsub : y 0 - y 1 ≤ |y 0| + |y 1| :=
      (le_abs_self _).trans <| by
        calc |y 0 - y 1| = |y 0 + -y 1| := by ring_nf
          _ ≤ |y 0| + |-y 1| := abs_add_le _ _
          _ = |y 0| + |y 1| := by rw [abs_neg]
    nlinarith [sq_nonneg (y 0 - y 1 - 1)]
  exact ⟨A, b, L, 2, x0, x1, by norm_num, hker, hx_ne,
    fun y ↦ (by rw [heval x0]; norm_num [x0] : lpRegObjective A b L 2 1 x0 = 3).trans_le (hge3 y),
    fun y ↦ (by rw [heval x1]; norm_num [x1] : lpRegObjective A b L 2 1 x1 = 3).trans_le (hge3 y)⟩

end LinearInverseProblem

/-! ### 3. Unsmoothed IRN weight matrix & quadratic tangent majorant (Section 2.1) -/

section UnsmoothedIRN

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

/-- Unsmoothed $\ell_p$ regularizer functional
$\Phi(x) = \frac{1}{p} \|L x\|_p^p = \frac{1}{p} \sum_i |(L x)_i|^p$. -/
noncomputable def irnRawFunctional {n s : Type*} [Fintype n] [DecidableEq n] [Fintype s]
    (L : Matrix s n ℝ) (p : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  (1 / p) * lpSemiNormPow p (L.toEuclideanLin x)

/-- Definitional unfolding of `irnRawFunctional`. -/
theorem irnRawFunctional_def {n s : Type*} [Fintype n] [DecidableEq n] [Fintype s]
    (L : Matrix s n ℝ) (p : ℝ) (x : EuclideanSpace ℝ n) :
    irnRawFunctional L p x = (1 / p) * lpSemiNormPow p (L.toEuclideanLin x) := rfl

/-- Nonnegativity of `irnRawFunctional` when $0 \le p$. -/
theorem irnRawFunctional_nonneg {n s : Type*} [Fintype n] [DecidableEq n] [Fintype s]
    (L : Matrix s n ℝ) {p : ℝ} (hp : 0 ≤ p) (x : EuclideanSpace ℝ n) :
    0 ≤ irnRawFunctional L p x :=
  mul_nonneg (one_div_nonneg.mpr hp) (lpSemiNormPow_nonneg p _)

@[simp, grind =]
theorem irnRawFunctional_zero {n s : Type*} [Fintype n] [DecidableEq n] [Fintype s]
    (L : Matrix s n ℝ) {p : ℝ} (hp : 0 < p) :
    irnRawFunctional L p 0 = 0 := by simp [irnRawFunctional, lpSemiNormPow_zero_of_pos hp]

/-- Scalar entry $(|t|^2)^{(p - 2)/4}$ of the unsmoothed IRN weight matrix $W(u)$, which equals
$|t|^{(p - 2)/2}$ in real arithmetic and avoids complex branches when $t < 0$. -/
noncomputable def irnRawWeightEntry (p t : ℝ) : ℝ :=
  (|t| ^ 2) ^ ((p - 2) / 4)

/-- Definitional unfolding of `irnRawWeightEntry`. -/
theorem irnRawWeightEntry_def (p t : ℝ) :
    irnRawWeightEntry p t = (|t| ^ 2) ^ ((p - 2) / 4) := rfl

/-- `irnRawWeightEntry` is nonnegative for all $p, t \in \mathbb{R}$. -/
theorem irnRawWeightEntry_nonneg (p t : ℝ) : 0 ≤ irnRawWeightEntry p t :=
  Real.rpow_nonneg (sq_nonneg _) _

@[simp, grind =]
theorem irnRawWeightEntry_neg (p t : ℝ) :
    irnRawWeightEntry p (-t) = irnRawWeightEntry p t := by simp [irnRawWeightEntry]

@[simp, grind =]
theorem irnRawWeightEntry_abs (p t : ℝ) :
    irnRawWeightEntry p |t| = irnRawWeightEntry p t := by simp [irnRawWeightEntry]

/-- For every $t \in \mathbb{R}$, `irnRawWeightEntry p t` equals $|t|^{(p - 2)/2}$. -/
theorem irnRawWeightEntry_eq_abs_rpow (p t : ℝ) :
    irnRawWeightEntry p t = |t| ^ ((p - 2) / 2) := by
  rw [irnRawWeightEntry, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]; ring_nf

/-- When $t = 0$ and $p < 2$, `irnRawWeightEntry p 0 = 0` under Mathlib's totalized convention
$0^r = 0$ ($r \ne 0$), reflecting the singularity of $t^{(p - 2)/2}$ at $t = 0$. -/
theorem irnRawWeightEntry_zero_of_lt_two {p : ℝ} (hp : p < 2) :
    irnRawWeightEntry p 0 = 0 := by
  simp [irnRawWeightEntry, Real.zero_rpow (by linarith : (p - 2) / 4 ≠ 0)]

/-- When $t \ne 0$, `(irnRawWeightEntry p t) ^ 2 = (t ^ 2) ^ ((p - 2) / 2)`. -/
theorem irnRawWeightEntry_sq {p t : ℝ} (ht : t ≠ 0) :
    irnRawWeightEntry p t ^ 2 = (t ^ 2) ^ ((p - 2) / 2) := by
  rw [irnRawWeightEntry, sq_abs, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (sq_pos_of_ne_zero ht).le]; ring_nf

/-- Unsmoothed diagonal IRN weight matrix
$W(u) = \mathrm{diag}_i\big((|u_i|^2)^{(p - 2)/4}\big)$. -/
noncomputable def irnRawWeightMatrix {s : Type*} [DecidableEq s]
    (p : ℝ) (u : EuclideanSpace ℝ s) : Matrix s s ℝ :=
  Matrix.diagonal fun i ↦ irnRawWeightEntry p (u i)

/-- Definitional unfolding of `irnRawWeightMatrix`. -/
theorem irnRawWeightMatrix_def {s : Type*} [DecidableEq s] (p : ℝ) (u : EuclideanSpace ℝ s) :
    irnRawWeightMatrix p u = Matrix.diagonal fun i ↦ irnRawWeightEntry p (u i) := rfl

@[simp, grind =]
theorem irnRawWeightMatrix_apply_same {s : Type*} [DecidableEq s] (p : ℝ)
    (u : EuclideanSpace ℝ s) (i : s) :
    irnRawWeightMatrix p u i i = irnRawWeightEntry p (u i) := by simp [irnRawWeightMatrix]

@[simp, grind =]
theorem irnRawWeightMatrix_transpose {s : Type*} [DecidableEq s] (p : ℝ)
    (u : EuclideanSpace ℝ s) :
    (irnRawWeightMatrix p u)ᵀ = irnRawWeightMatrix p u := by simp [irnRawWeightMatrix]

/-- **Nonlinear weighted $\ell_2$ representation of $\Phi(x)$.** Whenever every coordinate of $L x$
is nonzero, $\frac{1}{p} \|W(L x) L x\|_2^2 = \Phi(x)$. -/
theorem irnRawWeightMatrix_norm_sq_eq {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) (p : ℝ)
    {x : EuclideanSpace ℝ n} (hx : ∀ i : s, L.toEuclideanLin x i ≠ 0) :
    (1 / p) * ‖(irnRawWeightMatrix p (L.toEuclideanLin x)).toEuclideanLin
      (L.toEuclideanLin x)‖ ^ 2 = irnRawFunctional L p x := by
  rw [irnRawFunctional, lpSemiNormPow, irnRawWeightMatrix, norm_diagonal_toEuclideanLin_sq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set t := L.toEuclideanLin x i
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero (hx i)
  calc (irnRawWeightEntry p t * t) ^ 2
      = (t ^ 2) ^ ((p - 2) / 2) * (t ^ 2) ^ (1 : ℝ) := by
          rw [mul_pow, irnRawWeightEntry_sq (hx i), Real.rpow_one]
    _ = (|t| ^ (2 : ℝ)) ^ (p / 2) := by
          rw [← Real.rpow_add ht2, (by ring : (p - 2) / 2 + 1 = p / 2), ← sq_abs, Real.rpow_two]
    _ = |t| ^ p := by rw [← Real.rpow_mul (abs_nonneg t)]; ring_nf

/-- Unsmoothed quadratic tangent majorant of $\Phi$ at $\bar{x}$:
$\Phi^{\bar{x}}(x) = \frac{1}{2} \|W(L \bar{x}) L x\|_2^2 +
(\frac{1}{p} - \frac{1}{2}) \|W(L \bar{x}) L \bar{x}\|_2^2$. -/
noncomputable def irnRawMajorant {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) (p : ℝ)
    (xBar x : EuclideanSpace ℝ n) : ℝ :=
  (1 / 2) * ‖(irnRawWeightMatrix p (L.toEuclideanLin xBar)).toEuclideanLin
    (L.toEuclideanLin x)‖ ^ 2 +
    (1 / p - 1 / 2) * ‖(irnRawWeightMatrix p (L.toEuclideanLin xBar)).toEuclideanLin
      (L.toEuclideanLin xBar)‖ ^ 2

/-- Definitional unfolding of `irnRawMajorant`. -/
theorem irnRawMajorant_def {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) (p : ℝ)
    (xBar x : EuclideanSpace ℝ n) :
    irnRawMajorant L p xBar x =
      (1 / 2) * ‖(irnRawWeightMatrix p (L.toEuclideanLin xBar)).toEuclideanLin
        (L.toEuclideanLin x)‖ ^ 2 +
        (1 / p - 1 / 2) * ‖(irnRawWeightMatrix p (L.toEuclideanLin xBar)).toEuclideanLin
          (L.toEuclideanLin xBar)‖ ^ 2 := rfl

/-- **Property 1 (Quadraticity of $\Phi^{\bar{x}}$).** `irnRawMajorant L p xBar x` equals the pure
quadratic inner-product form $\frac{1}{2} \langle x, L^\top W(L \bar{x})^2 L x \rangle$ plus a
constant independent of $x$. -/
theorem irnRawMajorant_eq_quad_add_const {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) (p : ℝ)
    (xBar x : EuclideanSpace ℝ n) :
    let W := irnRawWeightMatrix p (L.toEuclideanLin xBar)
    irnRawMajorant L p xBar x =
      (1 / 2) * ⟪x, (Lᵀ * (Wᵀ * W) * L).toEuclideanLin x⟫_ℝ +
        (1 / p - 1 / 2) * ‖W.toEuclideanLin (L.toEuclideanLin xBar)‖ ^ 2 := by
  intro W
  rw [irnRawMajorant]
  congr 1; congr 1
  rw [← real_inner_self_eq_norm_sq]
  have hcomp : W.toEuclideanLin (L.toEuclideanLin x) = (W * L).toEuclideanLin x := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hadj := (W * L).toEuclideanLin_conjTranspose_eq_adjoint
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  rw [hcomp, ← LinearMap.adjoint_inner_right, ← hadj]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.transpose_mul, Matrix.mul_assoc]

/-- **Property 2 (Value match at $\bar{x}$).** Whenever every coordinate of $L \bar{x}$ is nonzero,
$\Phi^{\bar{x}}(\bar{x}) = \Phi(\bar{x})$ (written in shorthand as
$\Phi^{\bar{x}}(L \bar{x}) = \Phi(L \bar{x})$ in the source text). -/
theorem irnRawMajorant_self {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) (p : ℝ)
    {xBar : EuclideanSpace ℝ n} (hxBar : ∀ i : s, L.toEuclideanLin xBar i ≠ 0) :
    irnRawMajorant L p xBar xBar = irnRawFunctional L p xBar := by
  rw [(by rw [irnRawMajorant]; ring : irnRawMajorant L p xBar xBar =
    (1 / p) * ‖(irnRawWeightMatrix p (L.toEuclideanLin xBar)).toEuclideanLin
      (L.toEuclideanLin xBar)‖ ^ 2), irnRawWeightMatrix_norm_sq_eq L p hxBar]

/-- Explicit Euclidean gradient of `irnRawMajorant L p xBar` at any point $x$. -/
theorem hasGradientAt_irnRawMajorant {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) (p : ℝ)
    (xBar x : EuclideanSpace ℝ n) :
    let W := irnRawWeightMatrix p (L.toEuclideanLin xBar)
    HasGradientAt (irnRawMajorant L p xBar) ((Lᵀ * Wᵀ * W * L).toEuclideanLin x) x := by
  intro W
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hasGradientAt_half_weighted_norm_sq W L x).hasFDerivAt.add_const
    ((1 / p - 1 / 2) * ‖W.toEuclideanLin (L.toEuclideanLin xBar)‖ ^ 2)

/-- Explicit Fréchet derivative of `irnRawMajorant L p xBar` at any point $x$. -/
theorem hasFDerivAt_irnRawMajorant {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) (p : ℝ)
    (xBar x : EuclideanSpace ℝ n) :
    let W := irnRawWeightMatrix p (L.toEuclideanLin xBar)
    HasFDerivAt (irnRawMajorant L p xBar)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) ((Lᵀ * Wᵀ * W * L).toEuclideanLin x)) x :=
  (hasGradientAt_irnRawMajorant L p xBar x).hasFDerivAt

/-- Explicit Euclidean gradient of `irnRawFunctional L p` at $\bar{x}$ whenever $p \ne 0$ and every
coordinate of $L \bar{x}$ is nonzero: $\nabla \Phi(\bar{x}) = L^\top W(L \bar{x})^2 L \bar{x}$. -/
theorem hasGradientAt_irnRawFunctional {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) {p : ℝ} (hp : p ≠ 0)
    {xBar : EuclideanSpace ℝ n} (hxBar : ∀ i : s, L.toEuclideanLin xBar i ≠ 0) :
    let W := irnRawWeightMatrix p (L.toEuclideanLin xBar)
    HasGradientAt (irnRawFunctional L p) ((Lᵀ * Wᵀ * W * L).toEuclideanLin xBar) xBar := by
  intro W
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfn : irnRawFunctional L p = fun x : EuclideanSpace ℝ n ↦
      (1 / p) * ∑ i : s, ((L.toEuclideanLin x i) ^ 2) ^ (p / 2) := by
    ext x; rw [irnRawFunctional, lpSemiNormPow]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc |L.toEuclideanLin x i| ^ p = (|L.toEuclideanLin x i| ^ (2 : ℝ)) ^ (p / 2) := by
          rw [← Real.rpow_mul (abs_nonneg _)]; ring_nf
      _ = ((L.toEuclideanLin x i) ^ 2) ^ (p / 2) := by rw [Real.rpow_two, sq_abs]
  rw [hfn]
  let li : s → (EuclideanSpace ℝ n →L[ℝ] ℝ) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp L.toEuclideanLin.toContinuousLinearMap
  have hterm : ∀ i ∈ (Finset.univ : Finset s),
      HasFDerivAt (fun x : EuclideanSpace ℝ n ↦ ((L.toEuclideanLin x i) ^ 2) ^ (p / 2))
        ((p * irnRawWeightEntry p (L.toEuclideanLin xBar i) ^ 2 *
          L.toEuclideanLin xBar i) • li i) xBar := fun i _ ↦ by
    have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ n ↦ (L.toEuclideanLin x i) ^ 2)
        ((2 * li i xBar) • li i) xBar :=
      ((hasDerivAt_pow 2 (li i xBar)).comp_hasFDerivAt xBar (li i).hasFDerivAt).congr_fderiv
        (by ext v; simp [li, pow_one])
    refine (hsq.rpow_const (p := p / 2) (Or.inl (pow_ne_zero 2 (hxBar i)))).congr_fderiv ?_
    ext v
    simp only [li, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      EuclideanSpace.proj, PiLp.proj_apply, smul_apply, smul_eq_mul]
    rw [(by ring : p / 2 - 1 = (p - 2) / 2), ← irnRawWeightEntry_sq (hxBar i)]; ring
  refine ((HasFDerivAt.fun_sum hterm).const_mul (1 / p)).congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, li, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, Finset.mul_sum]
  have hlhs : ∑ i : s, 1 / p * (p * irnRawWeightEntry p (L.toEuclideanLin xBar i) ^ 2 *
        L.toEuclideanLin xBar i * L.toEuclideanLin v i) =
      ∑ i : s, (irnRawWeightEntry p (L.toEuclideanLin xBar i) * L.toEuclideanLin xBar i) *
        (irnRawWeightEntry p (L.toEuclideanLin xBar i) * L.toEuclideanLin v i) :=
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
      W.toEuclideanLin u i = irnRawWeightEntry p (L.toEuclideanLin xBar i) * u i := fun u ↦ by
    simp [W, irnRawWeightMatrix, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  rw [RCLike.inner_apply, conj_trivial, hw_apply, hw_apply]; ring

/-- Explicit Fréchet derivative of `irnRawFunctional L p` at $\bar{x}$ when $p \ne 0$ and every
coordinate of $L \bar{x}$ is nonzero. -/
theorem hasFDerivAt_irnRawFunctional {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) {p : ℝ} (hp : p ≠ 0)
    {xBar : EuclideanSpace ℝ n} (hxBar : ∀ i : s, L.toEuclideanLin xBar i ≠ 0) :
    let W := irnRawWeightMatrix p (L.toEuclideanLin xBar)
    HasFDerivAt (irnRawFunctional L p)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) ((Lᵀ * Wᵀ * W * L).toEuclideanLin xBar))
      xBar :=
  (hasGradientAt_irnRawFunctional L hp hxBar).hasFDerivAt

/-- **Property 3a (Fréchet derivative match at $\bar{x}$).** When $p \ne 0$ and every coordinate of
$L \bar{x}$ is nonzero, `fderiv ℝ (irnRawMajorant L p xBar) xBar` coincides with
`fderiv ℝ (irnRawFunctional L p) xBar`. -/
theorem fderiv_irnRawMajorant_eq_irnRawFunctional {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) {p : ℝ} (hp : p ≠ 0)
    {xBar : EuclideanSpace ℝ n} (hxBar : ∀ i : s, L.toEuclideanLin xBar i ≠ 0) :
    fderiv ℝ (irnRawMajorant L p xBar) xBar = fderiv ℝ (irnRawFunctional L p) xBar := by
  rw [(hasFDerivAt_irnRawMajorant L p xBar xBar).fderiv,
    (hasFDerivAt_irnRawFunctional L hp hxBar).fderiv]

/-- **Property 3b (Euclidean gradient match at $\bar{x}$).** When $p \ne 0$ and every coordinate of
$L \bar{x}$ is nonzero, $\nabla \Phi^{\bar{x}}(\bar{x}) = \nabla \Phi(\bar{x})$. -/
theorem gradient_irnRawMajorant_eq_irnRawFunctional {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) {p : ℝ} (hp : p ≠ 0)
    {xBar : EuclideanSpace ℝ n} (hxBar : ∀ i : s, L.toEuclideanLin xBar i ≠ 0) :
    ∇ (irnRawMajorant L p xBar) xBar = ∇ (irnRawFunctional L p) xBar := by
  rw [(hasGradientAt_irnRawMajorant L p xBar xBar).gradient,
    (hasGradientAt_irnRawFunctional L hp hxBar).gradient]

/-- **Property 4 (Global upper bound $\Phi(x) \le \Phi^{\bar{x}}(x)$).** Whenever $0 < p \le 2$ and
every coordinate of $L \bar{x}$ is nonzero, $\Phi(x) \le \Phi^{\bar{x}}(x)$ for **every**
$x \in \mathrm{EuclideanSpace}\;\mathbb{R}\;n$ (including vectors $x$ where $(L x)_i = 0$). -/
theorem irnRawFunctional_le_irnRawMajorant {n s : Type*} [Fintype n] [DecidableEq n]
    [Fintype s] [DecidableEq s] (L : Matrix s n ℝ) {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    {xBar : EuclideanSpace ℝ n} (hxBar : ∀ i : s, L.toEuclideanLin xBar i ≠ 0)
    (x : EuclideanSpace ℝ n) :
    irnRawFunctional L p x ≤ irnRawMajorant L p xBar x := by
  rw [irnRawFunctional, lpSemiNormPow, Finset.mul_sum, irnRawMajorant, irnRawWeightMatrix,
    norm_diagonal_toEuclideanLin_sq, norm_diagonal_toEuclideanLin_sq, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set u := L.toEuclideanLin x i
  set v := L.toEuclideanLin xBar i
  have hv2_pos : 0 < v ^ 2 := sq_pos_of_ne_zero (hxBar i)
  have hu_rpow : |u| ^ p = (u ^ 2) ^ (p / 2) := by
    calc |u| ^ p = (|u| ^ (2 : ℝ)) ^ (p / 2) := by rw [← Real.rpow_mul (abs_nonneg u)]; ring_nf
      _ = (u ^ 2) ^ (p / 2) := by rw [Real.rpow_two, sq_abs]
  have h1 : (irnRawWeightEntry p v * u) ^ 2 = (v ^ 2) ^ ((p - 2) / 2) * u ^ 2 := by
    rw [mul_pow, irnRawWeightEntry_sq (hxBar i)]
  have h2 : (irnRawWeightEntry p v * v) ^ 2 = (v ^ 2) ^ (p / 2) := by
    calc (irnRawWeightEntry p v * v) ^ 2
        = (v ^ 2) ^ ((p - 2) / 2) * (v ^ 2) ^ (1 : ℝ) := by
            rw [mul_pow, irnRawWeightEntry_sq (hxBar i), Real.rpow_one]
      _ = (v ^ 2) ^ (p / 2) := by rw [← Real.rpow_add hv2_pos]; ring_nf
  rw [hu_rpow, h1, h2]
  linarith [one_div_p_rpow_le_majorant hp0 hp2 (sq_nonneg u) hv2_pos]

end UnsmoothedIRN

end Papers.arxiv_2502_02303
