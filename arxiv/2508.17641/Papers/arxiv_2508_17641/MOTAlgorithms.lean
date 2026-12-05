/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Michael Shavlovsky, Holakou
   Rahmanian, Tesi Xiao, Lexing Ying, "An efficient algorithm for entropic optimal transport
   under martingale-type constraints", arXiv:2508.17641, https://arxiv.org/abs/2508.17641, DOI:
   https://doi.org/10.1007/s40687-026-00637-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2508_17641.APDAGD
public import Papers.arxiv_2508_17641.ApproxHessianSparsity

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Sinkhorn-Type and Three-Block Algorithms for Entropic MOT

Formalizes Section 4.1 (APDAGD specialization, line 351) and Section 4.2 (`\label{alg: Sinkhorn}`
and Remark 3 three-block alternating maximization, lines 354–401) of
Tang–Shavlovsky–Rahmanian–Xiao–Ying (`arXiv:2508.17641`,
`main.tex`), under standard Lean axioms in
`namespace Papers.arxiv_2508_17641`. Algorithm 2 (`alg: SNS augmented`) and its $\ell_1$
quadratic-form domination are split into `Papers.arxiv_2508_17641.MOTSparseNewton`.

## Main declarations
- **Concave Armijo line search & symmetric `PosDef` perturbation**: `armijoConcaveCond`,
  `armijoConcaveExp`, `armijoConcaveStep`, `exists_armijoConcaveCond_of_pos`,
  `le_apply_armijoConcaveStep`, `lt_apply_armijoConcaveStep_of_pos`,
  `posDef_inv_dotProduct_nonneg`, `posDef_inv_dotProduct_pos`,
  `posDef_of_posDef_and_matrixL1Norm_sub_lt`.
- **Algorithm 1 (`alg: Sinkhorn`) & APDAGD specialization**: `motApdagdObj`, `motApdagdGrad`,
  `motApdagdOutput`, `unpackMotG`, `motDualGradG`, `motNewtonDirG`, `motNewtonSlopeG`,
  `motNewtonStepG`, `motSinkhornOuterStep`, `motSinkhornIter`,
  `motDual_le_motSinkhornOuterStep`, `motDual_le_motSinkhornIter`,
  `motDual_lt_motSinkhornOuterStep_of_grad_ne_zero`, `motDual_eq_motSinkhornOuterStep_iff_isMaxOn`.
- **Remark 3 three-block split `(x, y, h = (A, B, u))`**: `MotHBlockCons`, `packMotHBlock`,
  `unpackMotHBlock`, `motHBlockEmb`, `motDualHessianHBlock`, `posDef_neg_motDualHessianHBlock`,
  `isUnit_motDualHessianHBlock`, `motDualGradHBlock`, `motNewtonDirHBlock`,
  `motNewtonSlopeHBlock`, `motNewtonStepHBlock`, `motThreeBlockStep`, `motThreeBlockIter`,
  `motDual_le_motThreeBlockStep`, `motDual_lt_motThreeBlockStep_of_grad_ne_zero`,
  `motDual_eq_motThreeBlockStep_iff_isMaxOn`.

## Source correspondence (`arXiv:2508.17641`, `main.tex`)
- Section 4.1 (line 351): `motApdagdObj`, `motApdagdGrad`, `motApdagdOutput`.
- Section 4.2 (`\label{alg: Sinkhorn}`, Remark lines 399–401):
  `motNewtonStepG`, `motSinkhornOuterStep`, `motSinkhornIter`, `motThreeBlockStep`,
  `motThreeBlockIter`, and strict ascent / fixed-point optimality theorems.

## Formalization Notes
None. (See `MOTSparseNewton.lean` and `README.md#formalization-notes` for the Algorithm 2
full-Hessian gauge fix.)
-/

public section
noncomputable section
open Filter Set Topology
open scoped InnerProductSpace Matrix
namespace Papers.arxiv_2508_17641

/-! ### 1. Concave Armijo Backtracking Line Search & Symmetric `PosDef` Perturbation -/
section ArmijoLineSearch
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Sufficient-increase condition `f z + c * α * slope ≤ f (z + α • d)` for concave backtracking
line search along direction `d` with directional slope `slope`. -/
def armijoConcaveCond (f : E → ℝ) (z d : E) (slope c α : ℝ) : Prop :=
  f z + c * α * slope ≤ f (z + α • d)

theorem armijoConcaveCond_def (f : E → ℝ) (z d : E) (slope c α : ℝ) :
    armijoConcaveCond f z d slope c α ↔ f z + c * α * slope ≤ f (z + α • d) := by rfl

@[simp, grind =] theorem armijoConcaveCond_iff {f : E → ℝ} {z d : E} {slope c α : ℝ} :
    armijoConcaveCond f z d slope c α ↔ f z + c * α * slope ≤ f (z + α • d) := by rfl

/-- Smallest backtracking exponent `k : ℕ` such that `β ^ k` satisfies `armijoConcaveCond`
(defaulting to `0` if none exists). -/
def armijoConcaveExp (f : E → ℝ) (z d : E) (slope c β : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, armijoConcaveCond f z d slope c (β ^ k) then Nat.find h else 0

/-- Backtracking step size `β ^ k` for the smallest `k` satisfying `armijoConcaveCond`
(defaulting to `0` if none exists). -/
def armijoConcaveStep (f : E → ℝ) (z d : E) (slope c β : ℝ) : ℝ := by
  classical
  exact if h : ∃ k : ℕ, armijoConcaveCond f z d slope c (β ^ k) then β ^ Nat.find h else 0

/-- When a valid backtracking exponent exists, `armijoConcaveStep` equals `β ^ armijoConcaveExp`. -/
theorem armijoConcaveStep_of_exists {f : E → ℝ} {z d : E} {slope c β : ℝ}
    (h : ∃ k : ℕ, armijoConcaveCond f z d slope c (β ^ k)) :
    armijoConcaveStep f z d slope c β = β ^ armijoConcaveExp f z d slope c β := by
  classical
  rw [armijoConcaveStep, armijoConcaveExp, dite_eq_left h, dite_eq_left h]

/-- When no valid backtracking exponent exists, `armijoConcaveStep` returns `0`. -/
theorem armijoConcaveStep_of_not_exists {f : E → ℝ} {z d : E} {slope c β : ℝ}
    (h : ¬ ∃ k : ℕ, armijoConcaveCond f z d slope c (β ^ k)) :
    armijoConcaveStep f z d slope c β = 0 := by
  classical
  rw [armijoConcaveStep, dite_eq_right h]

/-- Minimality bound `armijoConcaveExp ≤ k` for any exponent `k` satisfying `armijoConcaveCond`. -/
theorem armijoConcaveExp_le {f : E → ℝ} {z d : E} {slope c β : ℝ} {k : ℕ}
    (hk : armijoConcaveCond f z d slope c (β ^ k)) :
    armijoConcaveExp f z d slope c β ≤ k := by
  classical
  rw [armijoConcaveExp, dite_eq_left ⟨k, hk⟩]; exact Nat.find_min' ⟨k, hk⟩ hk

/-- Whenever a valid exponent exists, `armijoConcaveStep` satisfies `armijoConcaveCond`. -/
theorem armijoConcaveCond_armijoConcaveStep {f : E → ℝ} {z d : E} {slope c β : ℝ}
    (h : ∃ k : ℕ, armijoConcaveCond f z d slope c (β ^ k)) :
    armijoConcaveCond f z d slope c (armijoConcaveStep f z d slope c β) := by
  classical
  rw [armijoConcaveStep, dite_eq_left h]; exact Nat.find_spec h

/-- Finite termination of concave Armijo backtracking when the directional derivative `slope` at
`0` is strictly positive, `c < 1`, and `0 < β < 1`. -/
theorem exists_armijoConcaveCond_of_pos {f : E → ℝ} {z d : E} {slope c β : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ f (z + t • d)) slope 0) (hslope : 0 < slope)
    (hc : c < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ k : ℕ, armijoConcaveCond f z d slope c (β ^ k) := by
  have hpow : Tendsto (fun k : ℕ ↦ β ^ k) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1,
      Eventually.of_forall fun k ↦ mem_compl_singleton_iff.mpr (pow_ne_zero k hβ0.ne')⟩
  have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hpow
  obtain ⟨k, hk⟩ := (hlim.eventually (Ici_mem_nhds (by nlinarith : c * slope < slope))).exists
  refine ⟨k, armijoConcaveCond_iff.mpr ?_⟩
  change c * slope ≤ (β ^ k)⁻¹ • (f (z + (0 + β ^ k) • d) - f (z + (0 : ℝ) • d)) at hk
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hk
  have hbpos : 0 < β ^ k := pow_pos hβ0 k
  have hmul := mul_le_mul_of_nonneg_left hk hbpos.le
  rw [← mul_assoc (β ^ k) (β ^ k)⁻¹, mul_inv_cancel₀ hbpos.ne', one_mul] at hmul; linarith

/-- At `d = 0` and `slope = 0`, `armijoConcaveStep` accepts `k = 0` (`α = 1`) and fixes `z`. -/
theorem armijoConcaveStep_eq_one_of_zero (f : E → ℝ) (z : E) (c β : ℝ) :
    armijoConcaveStep f z 0 0 c β = 1 ∧ z + armijoConcaveStep f z 0 0 c β • (0 : E) = z := by
  have h0 : armijoConcaveCond f z 0 0 c (β ^ 0) := by simp [armijoConcaveCond_iff]
  have hexp : armijoConcaveExp f z 0 0 c β = 0 := Nat.eq_zero_of_le_zero (armijoConcaveExp_le h0)
  exact ⟨by rw [armijoConcaveStep_of_exists ⟨0, h0⟩, hexp, pow_zero], by simp⟩

/-- Nonnegativity of `armijoConcaveStep` for `0 ≤ β`. -/
theorem armijoConcaveStep_nonneg (f : E → ℝ) (z d : E) (slope c : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ armijoConcaveStep f z d slope c β := by
  by_cases h : ∃ k : ℕ, armijoConcaveCond f z d slope c (β ^ k)
  · rw [armijoConcaveStep_of_exists h]; exact pow_nonneg hβ _
  · rw [armijoConcaveStep_of_not_exists h]

/-- Strict positivity and sufficient increase of `armijoConcaveStep` when `0 < slope`, `c < 1`,
and `0 < β < 1`. -/
theorem armijoConcaveStep_pos_of_pos {f : E → ℝ} {z d : E} {slope c β : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ f (z + t • d)) slope 0) (hslope : 0 < slope)
    (hc : c < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < armijoConcaveStep f z d slope c β ∧
      armijoConcaveCond f z d slope c (armijoConcaveStep f z d slope c β) := by
  have hex := exists_armijoConcaveCond_of_pos hd hslope hc hβ0 hβ1
  exact ⟨by rw [armijoConcaveStep_of_exists hex]; exact pow_pos hβ0 _,
    armijoConcaveCond_armijoConcaveStep hex⟩

/-- Unconditional monotonicity `f z ≤ f (z + armijoConcaveStep • d)` when `0 ≤ c`, `0 ≤ slope`,
and `0 ≤ β`. -/
theorem le_apply_armijoConcaveStep (f : E → ℝ) (z d : E) {slope c β : ℝ}
    (hc : 0 ≤ c) (hslope : 0 ≤ slope) (hβ : 0 ≤ β) :
    f z ≤ f (z + armijoConcaveStep f z d slope c β • d) := by
  by_cases h : ∃ k : ℕ, armijoConcaveCond f z d slope c (β ^ k)
  · have hcond := armijoConcaveCond_iff.mp (armijoConcaveCond_armijoConcaveStep h)
    have hnn : 0 ≤ c * armijoConcaveStep f z d slope c β * slope :=
      mul_nonneg (mul_nonneg hc (armijoConcaveStep_nonneg f z d slope c hβ)) hslope
    linarith
  · rw [armijoConcaveStep_of_not_exists h, zero_smul, add_zero]

/-- Strict objective increase `f z < f (z + armijoConcaveStep • d)` when `0 < slope`, `0 < c < 1`,
and `0 < β < 1`. -/
theorem lt_apply_armijoConcaveStep_of_pos {f : E → ℝ} {z d : E} {slope c β : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ f (z + t • d)) slope 0) (hslope : 0 < slope)
    (hc0 : 0 < c) (hc1 : c < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    f z < f (z + armijoConcaveStep f z d slope c β • d) := by
  obtain ⟨hpos, hcond⟩ := armijoConcaveStep_pos_of_pos hd hslope hc1 hβ0 hβ1
  rw [armijoConcaveCond_iff] at hcond
  linarith [mul_pos (mul_pos hc0 hpos) hslope]

end ArmijoLineSearch

section PosDefPerturbation

/-- Nonnegativity of the inverse quadratic form `g ⬝ᵥ M⁻¹ *ᵥ g` for real `M.PosDef`. -/
theorem posDef_inv_dotProduct_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.PosDef) (g : m → ℝ) : 0 ≤ g ⬝ᵥ M⁻¹ *ᵥ g := by
  simpa using hM.inv.posSemidef.dotProduct_mulVec_nonneg g

/-- Strict positivity characterization `0 < g ⬝ᵥ M⁻¹ *ᵥ g ↔ g ≠ 0` for real `M.PosDef`. -/
theorem posDef_inv_dotProduct_pos {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.PosDef) (g : m → ℝ) : 0 < g ⬝ᵥ M⁻¹ *ᵥ g ↔ g ≠ 0 :=
  ⟨fun h h0 ↦ by simp [h0] at h, fun hg ↦ by simpa using hM.inv.dotProduct_mulVec_pos hg⟩

private lemma abs_apply_le_matrixL1Norm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (i : m) (j : n) : |M i j| ≤ matrixL1Norm M := by
  rw [matrixL1Norm_def]
  have hj : |M i j| ≤ ∑ j' : n, |M i j'| :=
    Finset.single_le_sum (f := fun j' ↦ |M i j'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  exact hj.trans (Finset.single_le_sum (f := fun i' ↦ ∑ j' : n, |M i' j'|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

/-- Entrywise $\ell_1$-perturbation stability of positive definiteness: if `A.PosDef`,
`B.IsHermitian`, and `|m| * ‖A - B‖₁ < λ_min(A)`, then `B.PosDef`. -/
theorem posDef_of_posDef_and_matrixL1Norm_sub_lt {m : Type*} [Nonempty m] [Fintype m]
    [DecidableEq m] {A B : Matrix m m ℝ} (hA : A.PosDef) (hB : B.IsHermitian)
    (herr : (Fintype.card m : ℝ) * matrixL1Norm (A - B) < hA.isHermitian.minEigenvalue) :
    B.PosDef := by
  have hentry : ∀ i j : m, ‖A i j - B i j‖ ≤ matrixL1Norm (A - B) := fun i j ↦ by
    simpa only [Real.norm_eq_abs, Matrix.sub_apply] using abs_apply_le_matrixL1Norm (A - B) i j
  have hgap := hA.isHermitian.abs_minEigenvalue_sub_le_of_entry_le hB hentry
  exact hB.posDef_iff_minEigenvalue_pos.mpr (by linarith [(abs_le.mp hgap).2])

private lemma neg_inv_eq_inv_neg {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m ℝ}
    (hM : (-M).PosDef) : -M⁻¹ = (-M)⁻¹ := by
  have huM : IsUnit M := by rw [← neg_neg M]; exact hM.isUnit.neg
  have hmul : (-M⁻¹) * (-M) = 1 := by
    rw [neg_mul_neg, Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp huM)]
  calc -M⁻¹ = (-M⁻¹ * (-M)) * (-M)⁻¹ := by
        rw [Matrix.mul_assoc,
          Matrix.mul_nonsing_inv (-M) ((Matrix.isUnit_iff_isUnit_det (-M)).mp hM.isUnit),
          Matrix.mul_one]
    _ = (-M)⁻¹ := by rw [hmul, Matrix.one_mul]

private lemma iterate_mono_of_le {α : Type*} (f : α → ℝ) (step : α → α)
    (hstep : ∀ w, f w ≤ f (step w)) (n : ℕ) (w : α) : f w ≤ f (step^[n] w) := by
  induction n generalizing w with
  | zero => simp
  | succ k ih => simpa only [Function.iterate_succ_apply] using (hstep w).trans (ih (step w))

end PosDefPerturbation

/-! ### 2. APDAGD Specialization & Algorithm 1 (`alg: Sinkhorn`, Section 4.2) -/
section ApdagdMotSpecialization
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

/-- Euclidean-space wrapper of `motDual` for APDAGD on `EuclideanSpace ℝ (MotCons ι κ δ)`. -/
def motApdagdObj (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c_marg : κ → ℝ) (ε η : ℝ) (z : EuclideanSpace ℝ (MotCons ι κ δ)) : ℝ :=
  let d := unpackMotDual z.ofLp
  motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2

theorem motApdagdObj_def (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c_marg : κ → ℝ) (ε η : ℝ) (z : EuclideanSpace ℝ (MotCons ι κ δ)) :
    motApdagdObj C V W r c_marg ε η z =
      let d := unpackMotDual z.ofLp
      motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 := by rfl

/-- Euclidean-space gradient map of `motDual` for APDAGD. -/
def motApdagdGrad (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c_marg : κ → ℝ) (ε η : ℝ)
    (z : EuclideanSpace ℝ (MotCons ι κ δ)) : EuclideanSpace ℝ (MotCons ι κ δ) :=
  WithLp.toLp 2 (let d := unpackMotDual z.ofLp
    packMotDual (motDualGrad C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2))

theorem motApdagdGrad_def (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c_marg : κ → ℝ) (ε η : ℝ) (z : EuclideanSpace ℝ (MotCons ι κ δ)) :
    motApdagdGrad C V W r c_marg ε η z =
      WithLp.toLp 2 (let d := unpackMotDual z.ofLp
        packMotDual (motDualGrad C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2)) := by
  rfl

/-- Output dual tuple after `N` APDAGD iterations on entropic MOT (`main.tex` line 351). -/
def motApdagdOutput (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c_marg : κ → ℝ) (ε η : ℝ) (z₀ : MotDualTuple ι κ δ) (N : ℕ) :
    MotDualTuple ι κ δ :=
  unpackMotDual (apdagdOutput (motApdagdObj C V W r c_marg ε η)
    (motApdagdGrad C V W r c_marg ε η) (WithLp.toLp 2 (packMotDual z₀)) N).ofLp

theorem motApdagdOutput_def (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c_marg : κ → ℝ) (ε η : ℝ) (z₀ : MotDualTuple ι κ δ) (N : ℕ) :
    motApdagdOutput C V W r c_marg ε η z₀ N =
      unpackMotDual (apdagdOutput (motApdagdObj C V W r c_marg ε η)
        (motApdagdGrad C V W r c_marg ε η) (WithLp.toLp 2 (packMotDual z₀)) N).ofLp := by rfl

/-- Global concavity of `motApdagdObj` when `0 < η`. -/
theorem concaveOn_motApdagdObj (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c_marg : κ → ℝ) (ε : ℝ) {η : ℝ} (hη : 0 < η) :
    ConcaveOn ℝ univ (motApdagdObj C V W r c_marg ε η) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hconc := (concaveOn_motDual C V W r c_marg ε hη).2
    (mem_univ (unpackMotDual z₁.ofLp)) (mem_univ (unpackMotDual z₂.ofLp)) ha hb hab
  have hlin : unpackMotDual (a • z₁ + b • z₂).ofLp =
      a • unpackMotDual z₁.ofLp + b • unpackMotDual z₂.ofLp := by
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul,
      ← packMotDual_unpackMotDual z₁.ofLp, ← packMotDual_unpackMotDual z₂.ofLp,
      ← packMotDual_smul, ← packMotDual_smul, ← packMotDual_add, unpackMotDual_packMotDual,
      unpackMotDual_packMotDual, unpackMotDual_packMotDual]
  simpa only [motApdagdObj_def, hlin] using hconc

end ApdagdMotSpecialization

section SinkhornAlgorithm
section UnpackG
variable {ι δ : Type*}

/-- Unpack a coordinate vector `g : MotGCons ι δ → ℝ` into `(x, A, B, u)`. -/
def unpackMotG (g : MotGCons ι δ → ℝ) : (ι → ℝ) × Matrix ι δ ℝ × Matrix ι δ ℝ × ℝ :=
  (fun i ↦ g (Sum.inl i), Matrix.of fun i k ↦ g (Sum.inr (Sum.inl (i, k))),
   Matrix.of fun i k ↦ g (Sum.inr (Sum.inr (Sum.inl (i, k)))), g (Sum.inr (Sum.inr (Sum.inr ()))))

theorem unpackMotG_def (g : MotGCons ι δ → ℝ) :
    unpackMotG g =
      (fun i ↦ g (Sum.inl i), Matrix.of fun i k ↦ g (Sum.inr (Sum.inl (i, k))),
       Matrix.of fun i k ↦ g (Sum.inr (Sum.inr (Sum.inl (i, k)))),
       g (Sum.inr (Sum.inr (Sum.inr ())))) := by rfl

@[simp, grind =] theorem unpackMotG_packMotG (x : ι → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    unpackMotG (packMotG x A B u) = (x, A, B, u) := by rfl

@[simp, grind =] theorem packMotG_unpackMotG (g : MotGCons ι δ → ℝ) :
    packMotG (unpackMotG g).1 (unpackMotG g).2.1 (unpackMotG g).2.2.1 (unpackMotG g).2.2.2 = g := by
  ext c; rcases c with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨⟩ <;> rfl

@[simp, grind =] theorem packMotG_zero :
    packMotG (0 : ι → ℝ) (0 : Matrix ι δ ℝ) (0 : Matrix ι δ ℝ) 0 = 0 := by
  ext c; rcases c with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨⟩ <;> rfl

@[simp, grind =] theorem unpackMotG_zero :
    unpackMotG (0 : MotGCons ι δ → ℝ) = 0 := by rfl

@[simp, grind =] theorem unpackMotG_add (g₁ g₂ : MotGCons ι δ → ℝ) :
    unpackMotG (g₁ + g₂) = unpackMotG g₁ + unpackMotG g₂ := by rfl

@[simp, grind =] theorem unpackMotG_smul (a : ℝ) (g : MotGCons ι δ → ℝ) :
    unpackMotG (a • g) = a • unpackMotG g := by rfl

end UnpackG

variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

/-- Reduced gradient `∇_g f` on `g = (x, A, B, u)` for Algorithm 1 (`alg: Sinkhorn`). -/
def motDualGradG (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ)
    (ε η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) : MotGCons ι δ → ℝ :=
  packMotG (motDualGradX C V r η x y A B) (motDualGradA C V W η x y A B u)
    (motDualGradB C V W η x y A B u) (motDualGradU ε η A B u)

theorem motDualGradG_def (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ)
    (ε η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    motDualGradG C V W r ε η x y A B u =
      packMotG (motDualGradX C V r η x y A B) (motDualGradA C V W η x y A B u)
        (motDualGradB C V W η x y A B u) (motDualGradU ε η A B u) := by rfl

/-- Newton search direction `Δg = -(∇²_g f)⁻¹ ∇_g f` in Algorithm 1 (`alg: Sinkhorn`, line 377). -/
def motNewtonDirG [DecidableEq (MotGCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (ε η : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u : ℝ) : MotGCons ι δ → ℝ :=
  -(motDualHessianG C V η x y A B u)⁻¹ *ᵥ motDualGradG C V W r ε η x y A B u

theorem motNewtonDirG_def [DecidableEq (MotGCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (ε η : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u : ℝ) :
    motNewtonDirG C V W r ε η x y A B u =
      -(motDualHessianG C V η x y A B u)⁻¹ *ᵥ motDualGradG C V W r ε η x y A B u := by rfl

/-- Directional Newton slope `∇_g f ⬝ᵥ Δg` on the `g = (x, A, B, u)` block. -/
def motNewtonSlopeG [DecidableEq (MotGCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (ε η : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u : ℝ) : ℝ :=
  motDualGradG C V W r ε η x y A B u ⬝ᵥ motNewtonDirG C V W r ε η x y A B u

theorem motNewtonSlopeG_def [DecidableEq (MotGCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (ε η : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u : ℝ) :
    motNewtonSlopeG C V W r ε η x y A B u =
      motDualGradG C V W r ε η x y A B u ⬝ᵥ motNewtonDirG C V W r ε η x y A B u := by rfl

/-- Single inner `g`-block damped Newton update of Algorithm 1 (`alg: Sinkhorn`, lines 377–379). -/
def motNewtonStepG [DecidableEq (MotGCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (ε η armijoC armijoBeta : ℝ)
    (z : MotDualTuple ι κ δ) : MotDualTuple ι κ δ :=
  let g := packMotG z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  let Δg := motNewtonDirG C V W r ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  let slope := motNewtonSlopeG C V W r ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  let obj := fun g' : MotGCons ι δ → ℝ ↦
    let t := unpackMotG g'
    motDual C V W r c_marg ε η t.1 z.2.1 t.2.1 t.2.2.1 t.2.2.2
  let tNext := unpackMotG (g + armijoConcaveStep obj g Δg slope armijoC armijoBeta • Δg)
  (tNext.1, z.2.1, tNext.2.1, tNext.2.2.1, tNext.2.2.2)

theorem motNewtonStepG_def [DecidableEq (MotGCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (ε η armijoC armijoBeta : ℝ)
    (z : MotDualTuple ι κ δ) :
    motNewtonStepG C V W r c_marg ε η armijoC armijoBeta z =
      let g := packMotG z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
      let Δg := motNewtonDirG C V W r ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
      let slope := motNewtonSlopeG C V W r ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
      let obj := fun g' : MotGCons ι δ → ℝ ↦
        let t := unpackMotG g'
        motDual C V W r c_marg ε η t.1 z.2.1 t.2.1 t.2.2.1 t.2.2.2
      let tNext := unpackMotG (g + armijoConcaveStep obj g Δg slope armijoC armijoBeta • Δg)
      (tNext.1, z.2.1, tNext.2.1, tNext.2.2.1, tNext.2.2.2) := by rfl

/-- One outer iteration of Algorithm 1 (`alg: Sinkhorn`, lines 369–382): column scaling on `y`
followed by `N_g` damped Newton steps on `g = (x, A, B, u)`. -/
def motSinkhornOuterStep [DecidableEq (MotGCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (ε η armijoC armijoBeta : ℝ)
    (N_g : ℕ) (z : MotDualTuple ι κ δ) : MotDualTuple ι κ δ :=
  let y' := motColScaleY C V η z.1 z.2.1 z.2.2.1 z.2.2.2.1 c_marg
  (motNewtonStepG C V W r c_marg ε η armijoC armijoBeta)^[N_g]
    (z.1, y', z.2.2.1, z.2.2.2.1, z.2.2.2.2)

theorem motSinkhornOuterStep_def [DecidableEq (MotGCons ι δ)] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ)
    (ε η armijoC armijoBeta : ℝ) (N_g : ℕ) (z : MotDualTuple ι κ δ) :
    motSinkhornOuterStep C V W r c_marg ε η armijoC armijoBeta N_g z =
      let y' := motColScaleY C V η z.1 z.2.1 z.2.2.1 z.2.2.2.1 c_marg
      (motNewtonStepG C V W r c_marg ε η armijoC armijoBeta)^[N_g]
        (z.1, y', z.2.2.1, z.2.2.2.1, z.2.2.2.2) := by rfl

/-- `N`-step outer trajectory of Algorithm 1 (`alg: Sinkhorn`) starting from `z₀`. -/
def motSinkhornIter [DecidableEq (MotGCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (ε η armijoC armijoBeta : ℝ)
    (N N_g : ℕ) (z₀ : MotDualTuple ι κ δ) : MotDualTuple ι κ δ :=
  (motSinkhornOuterStep C V W r c_marg ε η armijoC armijoBeta N_g)^[N] z₀

theorem motSinkhornIter_def [DecidableEq (MotGCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (ε η armijoC armijoBeta : ℝ)
    (N N_g : ℕ) (z₀ : MotDualTuple ι κ δ) :
    motSinkhornIter C V W r c_marg ε η armijoC armijoBeta N N_g z₀ =
      (motSinkhornOuterStep C V W r c_marg ε η armijoC armijoBeta N_g)^[N] z₀ := by rfl

private lemma hasDerivAt_motDual_g_line (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (ε : ℝ) {η : ℝ} (hη : η ≠ 0)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (Δg : MotGCons ι δ → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        let q := unpackMotG (packMotG x A B u + t • Δg)
        motDual C V W r c_marg ε η q.1 y q.2.1 q.2.2.1 q.2.2.2)
      (motDualGradG C V W r ε η x y A B u ⬝ᵥ Δg) 0 := by
  let d := unpackMotG Δg
  have hd := hasDerivAt_motDual_line C V W r c_marg ε hη x d.1 y 0 A d.2.1 B d.2.2.1 u d.2.2.2
  have hfun : (fun t : ℝ ↦ motDual C V W r c_marg ε η (x + t • d.1) (y + t • 0) (A + t • d.2.1)
      (B + t • d.2.2.1) (u + t * d.2.2.2)) =
      fun t : ℝ ↦
        let q := unpackMotG (packMotG x A B u + t • Δg)
        motDual C V W r c_marg ε η q.1 y q.2.1 q.2.2.1 q.2.2.2 := by
    ext t; simp [d, smul_zero, smul_eq_mul]
  have hdot : motDualGradX C V r η x y A B ⬝ᵥ d.1 + motDualGradY C V c_marg η x y A B ⬝ᵥ 0 +
      matrixDot (motDualGradA C V W η x y A B u) d.2.1 +
      matrixDot (motDualGradB C V W η x y A B u) d.2.2.1 + motDualGradU ε η A B u * d.2.2.2 =
      motDualGradG C V W r ε η x y A B u ⬝ᵥ Δg := by
    symm
    rw [motDualGradG_def, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_unique (ι := Unit)]
    simp [d, unpackMotG_def, dotProduct, matrixDot_def, add_assoc]
  rwa [hfun, hdot] at hd

/-- Nonnegativity of `motNewtonSlopeG` when `[Nonempty κ]` and `0 < η`. -/
theorem motNewtonSlopeG_nonneg [DecidableEq (MotGCons ι δ)] [Nonempty κ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (ε : ℝ) {η : ℝ} (hη : 0 < η)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    0 ≤ motNewtonSlopeG C V W r ε η x y A B u := by
  have hpd := posDef_neg_motDualHessianG C V hη x y A B u
  rw [motNewtonSlopeG_def, motNewtonDirG_def, neg_inv_eq_inv_neg hpd]
  exact posDef_inv_dotProduct_nonneg hpd _

/-- Strict positivity `0 < motNewtonSlopeG ↔ motDualGradG ≠ 0` when `[Nonempty κ]` and `0 < η`. -/
theorem motNewtonSlopeG_pos_iff [DecidableEq (MotGCons ι δ)] [Nonempty κ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (ε : ℝ) {η : ℝ} (hη : 0 < η)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    0 < motNewtonSlopeG C V W r ε η x y A B u ↔ motDualGradG C V W r ε η x y A B u ≠ 0 := by
  have hpd := posDef_neg_motDualHessianG C V hη x y A B u
  rw [motNewtonSlopeG_def, motNewtonDirG_def, neg_inv_eq_inv_neg hpd]
  exact posDef_inv_dotProduct_pos hpd _

/-- Dual objective non-decrease across a single `motNewtonStepG`. -/
theorem motDual_le_motNewtonStepG [DecidableEq (MotGCons ι δ)] [Nonempty κ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (ε : ℝ)
    {η armijoC armijoBeta : ℝ} (hη : 0 < η) (hc : 0 ≤ armijoC) (hβ : 0 ≤ armijoBeta)
    (z : MotDualTuple ι κ δ) :
    motDual C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ≤
      let z' := motNewtonStepG C V W r c_marg ε η armijoC armijoBeta z
      motDual C V W r c_marg ε η z'.1 z'.2.1 z'.2.2.1 z'.2.2.2.1 z'.2.2.2.2 := by
  have hle := le_apply_armijoConcaveStep
    (fun g' : MotGCons ι δ → ℝ ↦
      let t := unpackMotG g'; motDual C V W r c_marg ε η t.1 z.2.1 t.2.1 t.2.2.1 t.2.2.2)
    (packMotG z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (motNewtonDirG C V W r ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    hc (motNewtonSlopeG_nonneg C V W r ε hη z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) hβ
  let f : MotDualTuple ι κ δ → ℝ := fun d ↦
    motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  change f z ≤ f (motNewtonStepG C V W r c_marg ε η armijoC armijoBeta z)
  rw [motNewtonStepG_def]; simpa only [f, unpackMotG_packMotG] using hle

/-- Strict dual ascent across `motNewtonStepG` whenever `motDualGradG ≠ 0`. -/
theorem motDual_lt_motNewtonStepG_of_ne_zero [DecidableEq (MotGCons ι δ)] [Nonempty κ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ)
    (ε : ℝ) {η armijoC armijoBeta : ℝ} (hη : 0 < η) (hc0 : 0 < armijoC) (hc1 : armijoC < 1)
    (hβ0 : 0 < armijoBeta) (hβ1 : armijoBeta < 1) {z : MotDualTuple ι κ δ}
    (hg : motDualGradG C V W r ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ≠ 0) :
    motDual C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 <
      let z' := motNewtonStepG C V W r c_marg ε η armijoC armijoBeta z
      motDual C V W r c_marg ε η z'.1 z'.2.1 z'.2.2.1 z'.2.2.2.1 z'.2.2.2.2 := by
  have hsl := (motNewtonSlopeG_pos_iff C V W r ε hη z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2).mpr hg
  have hd := hasDerivAt_motDual_g_line C V W r c_marg ε hη.ne' z.1 z.2.1 z.2.2.1 z.2.2.2.1
    z.2.2.2.2 (motNewtonDirG C V W r ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
  rw [← motNewtonSlopeG_def] at hd
  have hlt := lt_apply_armijoConcaveStep_of_pos
    (f := fun g' : MotGCons ι δ → ℝ ↦
      let t := unpackMotG g'; motDual C V W r c_marg ε η t.1 z.2.1 t.2.1 t.2.2.1 t.2.2.2)
    hd hsl hc0 hc1 hβ0 hβ1
  let f : MotDualTuple ι κ δ → ℝ := fun d ↦
    motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  change f z < f (motNewtonStepG C V W r c_marg ε η armijoC armijoBeta z)
  rw [motNewtonStepG_def]; simpa only [f, unpackMotG_packMotG] using hlt

/-- Monotonicity of `motDual` across a single outer step of Algorithm 1 (`alg: Sinkhorn`). -/
theorem motDual_le_motSinkhornOuterStep [DecidableEq (MotGCons ι δ)] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ)
    {c_marg : κ → ℝ} (hc_pos : ∀ j, 0 < c_marg j) (ε : ℝ) {η armijoC armijoBeta : ℝ}
    (hη : 0 < η) (hc : 0 ≤ armijoC) (hβ : 0 ≤ armijoBeta) (N_g : ℕ)
    (z : MotDualTuple ι κ δ) :
    motDual C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ≤
      let z' := motSinkhornOuterStep C V W r c_marg ε η armijoC armijoBeta N_g z
      motDual C V W r c_marg ε η z'.1 z'.2.1 z'.2.2.1 z'.2.2.2.1 z'.2.2.2.2 := by
  let f : MotDualTuple ι κ δ → ℝ := fun d ↦
    motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  change f z ≤ f (motSinkhornOuterStep C V W r c_marg ε η armijoC armijoBeta N_g z)
  rw [motSinkhornOuterStep_def]
  have hy : f z ≤ f (z.1, motColScaleY C V η z.1 z.2.1 z.2.2.1 z.2.2.2.1 c_marg,
      z.2.2.1, z.2.2.2.1, z.2.2.2.2) :=
    isMaxOn_iff.mp (isMaxOn_motDual_motColScaleY C V W r hc_pos ε hη z.1 z.2.1 z.2.2.1 z.2.2.2.1
      z.2.2.2.2) z.2.1 (mem_univ _)
  exact hy.trans (iterate_mono_of_le f (motNewtonStepG C V W r c_marg ε η armijoC armijoBeta)
    (fun w ↦ motDual_le_motNewtonStepG C V W r c_marg ε hη hc hβ w) N_g _)

/-- Monotonicity of `motDual` along `N` iterations of Algorithm 1 (`motSinkhornIter`). -/
theorem motDual_le_motSinkhornIter [DecidableEq (MotGCons ι δ)] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ)
    {c_marg : κ → ℝ} (hc_pos : ∀ j, 0 < c_marg j) (ε : ℝ) {η armijoC armijoBeta : ℝ}
    (hη : 0 < η) (hc : 0 ≤ armijoC) (hβ : 0 ≤ armijoBeta) (N N_g : ℕ)
    (z₀ : MotDualTuple ι κ δ) :
    motDual C V W r c_marg ε η z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1 z₀.2.2.2.2 ≤
      let z' := motSinkhornIter C V W r c_marg ε η armijoC armijoBeta N N_g z₀
      motDual C V W r c_marg ε η z'.1 z'.2.1 z'.2.2.1 z'.2.2.2.1 z'.2.2.2.2 := by
  let f : MotDualTuple ι κ δ → ℝ := fun d ↦
    motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  change f z₀ ≤ f (motSinkhornIter C V W r c_marg ε η armijoC armijoBeta N N_g z₀)
  rw [motSinkhornIter_def]
  exact iterate_mono_of_le f (motSinkhornOuterStep C V W r c_marg ε η armijoC armijoBeta N_g)
    (fun w ↦ motDual_le_motSinkhornOuterStep C V W r hc_pos ε hη hc hβ N_g w) N z₀

private lemma eq_zero_of_isMaxOn_y (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c_marg : κ → ℝ) (ε : ℝ) {η : ℝ} (hη : η ≠ 0) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u : ℝ)
    (hmax : IsMaxOn (fun y'' ↦ motDual C V W r c_marg ε η x y'' A B u) univ y) :
    motDualGradY C V c_marg η x y A B = 0 ∧ motColScaleY C V η x y A B c_marg = y := by
  have hgy : motDualGradY C V c_marg η x y A B = 0 := by
    ext j; classical
    let ej : κ → ℝ := Pi.single j 1
    have hd := hasDerivAt_motDual_line C V W r c_marg ε hη x 0 y ej A 0 B 0 u 0
    simp only [smul_zero, mul_zero, add_zero, dotProduct_zero, matrixDot_zero_right] at hd
    have hloc : IsLocalMax (fun t : ℝ ↦ motDual C V W r c_marg ε η x (y + t • ej) A B u) 0 :=
      Eventually.of_forall fun t ↦ by
        simpa only [zero_smul, add_zero] using isMaxOn_iff.mp hmax (y + t • ej) (mem_univ _)
    simpa [ej] using hloc.hasDerivAt_eq_zero hd
  refine ⟨hgy, ?_⟩
  ext j; have hj := congrFun hgy j
  simp only [motDualGradY_apply, Pi.zero_apply, sub_eq_zero] at hj
  rw [motColScaleY_apply, hj, sub_self, zero_div, add_zero]

/-- Strict dual ascent of `motSinkhornOuterStep` whenever `1 ≤ N_g` and `motDualGrad ≠ 0`. -/
theorem motDual_lt_motSinkhornOuterStep_of_grad_ne_zero [DecidableEq (MotGCons ι δ)]
    [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) {c_marg : κ → ℝ} (hc_pos : ∀ j, 0 < c_marg j) (ε : ℝ)
    {η armijoC armijoBeta : ℝ} (hη : 0 < η) (hc0 : 0 < armijoC) (hc1 : armijoC < 1)
    (hβ0 : 0 < armijoBeta) (hβ1 : armijoBeta < 1) {N_g : ℕ} (hNg : 1 ≤ N_g)
    {z : MotDualTuple ι κ δ}
    (hgrad : motDualGrad C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ≠ 0) :
    motDual C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 <
      let z' := motSinkhornOuterStep C V W r c_marg ε η armijoC armijoBeta N_g z
      motDual C V W r c_marg ε η z'.1 z'.2.1 z'.2.2.1 z'.2.2.2.1 z'.2.2.2.2 := by
  let f : MotDualTuple ι κ δ → ℝ := fun d ↦
    motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  change f z < f (motSinkhornOuterStep C V W r c_marg ε η armijoC armijoBeta N_g z)
  rw [motSinkhornOuterStep_def]
  set y' := motColScaleY C V η z.1 z.2.1 z.2.2.1 z.2.2.2.1 c_marg
  set z₁ : MotDualTuple ι κ δ := (z.1, y', z.2.2.1, z.2.2.2.1, z.2.2.2.2)
  change f z < f ((motNewtonStepG C V W r c_marg ε η armijoC armijoBeta)^[N_g] z₁)
  have hymax := isMaxOn_motDual_motColScaleY C V W r hc_pos ε hη z.1 z.2.1 z.2.2.1 z.2.2.2.1
    z.2.2.2.2
  have hle₁ : f z ≤ f z₁ := isMaxOn_iff.mp hymax z.2.1 (mem_univ _)
  by_cases hlt₁ : f z < f z₁
  · exact hlt₁.trans_le (iterate_mono_of_le f
      (motNewtonStepG C V W r c_marg ε η armijoC armijoBeta)
      (fun w ↦ motDual_le_motNewtonStepG C V W r c_marg ε hη hc0.le hβ0.le w) N_g z₁)
  · have heq₁ := le_antisymm hle₁ (not_lt.mp hlt₁)
    have hmax_z : IsMaxOn (fun y'' ↦ motDual C V W r c_marg ε η z.1 y'' z.2.2.1 z.2.2.2.1
        z.2.2.2.2) univ z.2.1 :=
      isMaxOn_iff.mpr fun y'' hy'' ↦ (isMaxOn_iff.mp hymax y'' hy'').trans_eq heq₁.symm
    obtain ⟨hgy, hy_eq⟩ := eq_zero_of_isMaxOn_y C V W r c_marg ε hη.ne' z.1 z.2.1 z.2.2.1
      z.2.2.2.1 z.2.2.2.2 hmax_z
    have hz₁ : z₁ = z := by rcases z with ⟨_, _, _, _, _⟩; simpa [z₁, y'] using hy_eq
    have hgG : motDualGradG C V W r ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ≠ 0 := by
      intro hg0; apply hgrad
      have hunp := congrArg unpackMotG hg0
      rw [motDualGradG_def, unpackMotG_packMotG, unpackMotG_zero] at hunp
      have hgx := congrArg Prod.fst hunp
      have hgA := congrArg (fun p ↦ p.2.1) hunp
      have hgB := congrArg (fun p ↦ p.2.2.1) hunp
      have hgu := congrArg (fun p ↦ p.2.2.2) hunp
      rw [motDualGrad_def, hgy]
      exact Prod.ext hgx (Prod.ext rfl (Prod.ext hgA (Prod.ext hgB hgu)))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hNg
    rw [hz₁, Function.iterate_succ_apply]
    exact (motDual_lt_motNewtonStepG_of_ne_zero C V W r c_marg ε hη hc0 hc1 hβ0 hβ1 hgG).trans_le
      (iterate_mono_of_le f (motNewtonStepG C V W r c_marg ε η armijoC armijoBeta)
        (fun w ↦ motDual_le_motNewtonStepG C V W r c_marg ε hη hc0.le hβ0.le w) k _)

/-- Fixed-value characterization of global dual optimality for `motSinkhornOuterStep`. -/
theorem motDual_eq_motSinkhornOuterStep_iff_isMaxOn [DecidableEq (MotGCons ι δ)]
    [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) {c_marg : κ → ℝ} (hc_pos : ∀ j, 0 < c_marg j) (ε : ℝ)
    {η armijoC armijoBeta : ℝ} (hη : 0 < η) (hc0 : 0 < armijoC) (hc1 : armijoC < 1)
    (hβ0 : 0 < armijoBeta) (hβ1 : armijoBeta < 1) {N_g : ℕ} (hNg : 1 ≤ N_g)
    (z : MotDualTuple ι κ δ) :
    (let z' := motSinkhornOuterStep C V W r c_marg ε η armijoC armijoBeta N_g z
     motDual C V W r c_marg ε η z'.1 z'.2.1 z'.2.2.1 z'.2.2.2.1 z'.2.2.2.2) =
      motDual C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ↔
      IsMaxOn (fun d : MotDualTuple ι κ δ ↦
        motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2) univ z := by
  let f : MotDualTuple ι κ δ → ℝ := fun d ↦
    motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  change f (motSinkhornOuterStep C V W r c_marg ε η armijoC armijoBeta N_g z) = f z ↔
    IsMaxOn f univ z
  refine ⟨fun heq ↦ ?_, fun hmax ↦ le_antisymm (isMaxOn_iff.mp hmax _ (mem_univ _))
    (motDual_le_motSinkhornOuterStep C V W r hc_pos ε hη hc0.le hβ0.le N_g z)⟩
  rcases z with ⟨x, y, A, B, u⟩
  rw [isMaxOn_motDual_iff_grad_eq_zero C V W r c_marg ε hη x y A B u]
  by_contra hgrad
  have hlt := motDual_lt_motSinkhornOuterStep_of_grad_ne_zero C V W r hc_pos ε hη hc0 hc1 hβ0 hβ1
    hNg (z := (x, y, A, B, u)) hgrad
  exact hlt.ne heq.symm

end SinkhornAlgorithm

/-! ### 3. Remark 3: Three-Block `(x, y, h = (A, B, u))` Split (`main.tex` lines 399–401) -/
section ThreeBlockSplit

/-- Index type for the `h = (A, B, u)` block in Remark 3 (`main.tex` lines 399–401). -/
abbrev MotHBlockCons (ι δ : Type*) := (ι × δ) ⊕ (ι × δ) ⊕ Unit

section HBlockPack
variable {ι κ δ : Type*}

/-- Pack `(A, B, u)` into a coordinate vector `MotHBlockCons ι δ → ℝ`. -/
def packMotHBlock (A B : Matrix ι δ ℝ) (u : ℝ) : MotHBlockCons ι δ → ℝ
  | Sum.inl (i, k) => A i k
  | Sum.inr (Sum.inl (i, k)) => B i k
  | Sum.inr (Sum.inr ()) => u

@[simp, grind =] theorem packMotHBlock_inl (A B : Matrix ι δ ℝ) (u : ℝ) (p : ι × δ) :
    packMotHBlock A B u (Sum.inl p) = A p.1 p.2 := by rfl

@[simp, grind =] theorem packMotHBlock_inr_inl (A B : Matrix ι δ ℝ) (u : ℝ) (p : ι × δ) :
    packMotHBlock A B u (Sum.inr (Sum.inl p)) = B p.1 p.2 := by rfl

@[simp, grind =] theorem packMotHBlock_inr_inr (A B : Matrix ι δ ℝ) (u : ℝ) (t : Unit) :
    packMotHBlock A B u (Sum.inr (Sum.inr t)) = u := by cases t; rfl

/-- Unpack a coordinate vector `h : MotHBlockCons ι δ → ℝ` into `(A, B, u)`. -/
def unpackMotHBlock (h : MotHBlockCons ι δ → ℝ) : Matrix ι δ ℝ × Matrix ι δ ℝ × ℝ :=
  (Matrix.of fun i k ↦ h (Sum.inl (i, k)),
   Matrix.of fun i k ↦ h (Sum.inr (Sum.inl (i, k))),
   h (Sum.inr (Sum.inr ())))

theorem unpackMotHBlock_def (h : MotHBlockCons ι δ → ℝ) :
    unpackMotHBlock h =
      (Matrix.of fun i k ↦ h (Sum.inl (i, k)),
       Matrix.of fun i k ↦ h (Sum.inr (Sum.inl (i, k))),
       h (Sum.inr (Sum.inr ()))) := by rfl

@[simp, grind =] theorem unpackMotHBlock_packMotHBlock (A B : Matrix ι δ ℝ) (u : ℝ) :
    unpackMotHBlock (packMotHBlock A B u) = (A, B, u) := by rfl

@[simp, grind =] theorem packMotHBlock_unpackMotHBlock (h : MotHBlockCons ι δ → ℝ) :
    packMotHBlock (unpackMotHBlock h).1 (unpackMotHBlock h).2.1 (unpackMotHBlock h).2.2 = h := by
  ext c; rcases c with ⟨_, _⟩ | ⟨_, _⟩ | ⟨⟩ <;> rfl

@[simp, grind =] theorem unpackMotHBlock_add (h₁ h₂ : MotHBlockCons ι δ → ℝ) :
    unpackMotHBlock (h₁ + h₂) = unpackMotHBlock h₁ + unpackMotHBlock h₂ := by rfl

@[simp, grind =] theorem unpackMotHBlock_smul (a : ℝ) (h : MotHBlockCons ι δ → ℝ) :
    unpackMotHBlock (a • h) = a • unpackMotHBlock h := by rfl

/-- Canonical embedding of `MotHBlockCons ι δ` into `MotCons ι κ δ` via `(A, B, u)`. -/
def motHBlockEmb : MotHBlockCons ι δ → MotCons ι κ δ :=
  fun h ↦ motConsEquivG.symm (Sum.inl (Sum.inr h))

theorem motHBlockEmb_def :
    (motHBlockEmb : MotHBlockCons ι δ → MotCons ι κ δ) =
      fun h ↦ motConsEquivG.symm (Sum.inl (Sum.inr h)) := by rfl

theorem motHBlockEmb_injective : Function.Injective (motHBlockEmb (ι := ι) (κ := κ) (δ := δ)) :=
  motConsEquivG.symm.injective.comp (Sum.inl_injective.comp Sum.inr_injective)

end HBlockPack

variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

/-- Reduced Hessian `∇²_h f` on the `h = (A, B, u)` block (`main.tex` lines 399–401). -/
def motDualHessianHBlock (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    Matrix (MotHBlockCons ι δ) (MotHBlockCons ι δ) ℝ :=
  (motDualHessian C V η x y A B u).submatrix motHBlockEmb motHBlockEmb

theorem motDualHessianHBlock_def (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ)
    (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    motDualHessianHBlock C V η x y A B u =
      (motDualHessian C V η x y A B u).submatrix motHBlockEmb motHBlockEmb := by rfl

/-- `motDualHessianHBlock` is the `Sum.inr` principal submatrix of `motDualHessianG`. -/
theorem motDualHessianHBlock_eq_submatrix_G (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    motDualHessianHBlock C V η x y A B u =
      (motDualHessianG C V η x y A B u).submatrix Sum.inr Sum.inr := by
  rw [motDualHessianHBlock_def, motDualHessianG_eq_motDualHessian_submatrix]; rfl

/-- Strict negative definiteness of `∇²_h f` when `[Nonempty κ]` and `0 < η`. -/
theorem posDef_neg_motDualHessianHBlock [Nonempty κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    {η : ℝ} (hη : 0 < η) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    (-motDualHessianHBlock C V η x y A B u).PosDef := by
  rw [motDualHessianHBlock_eq_submatrix_G,
    show -(motDualHessianG C V η x y A B u).submatrix Sum.inr Sum.inr =
      (-motDualHessianG C V η x y A B u).submatrix Sum.inr Sum.inr from rfl]
  exact (posDef_neg_motDualHessianG C V hη x y A B u).submatrix Sum.inr_injective

/-- Invertibility of `∇²_h f` when `[Nonempty κ]` and `0 < η`. -/
theorem isUnit_motDualHessianHBlock [DecidableEq (MotHBlockCons ι δ)] [Nonempty κ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) {η : ℝ} (hη : 0 < η) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u : ℝ) : IsUnit (motDualHessianHBlock C V η x y A B u) := by
  rw [← neg_neg (motDualHessianHBlock C V η x y A B u)]
  exact (posDef_neg_motDualHessianHBlock C V hη x y A B u).isUnit.neg

/-- Reduced gradient `∇_h f` on `h = (A, B, u)`. -/
def motDualGradHBlock (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (ε η : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) : MotHBlockCons ι δ → ℝ :=
  packMotHBlock (motDualGradA C V W η x y A B u) (motDualGradB C V W η x y A B u)
    (motDualGradU ε η A B u)

theorem motDualGradHBlock_def (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (ε η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    motDualGradHBlock C V W ε η x y A B u =
      packMotHBlock (motDualGradA C V W η x y A B u) (motDualGradB C V W η x y A B u)
        (motDualGradU ε η A B u) := by rfl

/-- Newton search direction `Δh = -(∇²_h f)⁻¹ ∇_h f` on the `h = (A, B, u)` block. -/
def motNewtonDirHBlock [DecidableEq (MotHBlockCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (ε η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    MotHBlockCons ι δ → ℝ :=
  -(motDualHessianHBlock C V η x y A B u)⁻¹ *ᵥ motDualGradHBlock C V W ε η x y A B u

theorem motNewtonDirHBlock_def [DecidableEq (MotHBlockCons ι δ)] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (ε η : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u : ℝ) :
    motNewtonDirHBlock C V W ε η x y A B u =
      -(motDualHessianHBlock C V η x y A B u)⁻¹ *ᵥ motDualGradHBlock C V W ε η x y A B u := by rfl

/-- Directional Newton slope `∇_h f ⬝ᵥ Δh` on the `h = (A, B, u)` block. -/
def motNewtonSlopeHBlock [DecidableEq (MotHBlockCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (ε η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) : ℝ :=
  motDualGradHBlock C V W ε η x y A B u ⬝ᵥ motNewtonDirHBlock C V W ε η x y A B u

theorem motNewtonSlopeHBlock_def [DecidableEq (MotHBlockCons ι δ)] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (ε η : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u : ℝ) :
    motNewtonSlopeHBlock C V W ε η x y A B u =
      motDualGradHBlock C V W ε η x y A B u ⬝ᵥ motNewtonDirHBlock C V W ε η x y A B u := by rfl

/-- Single damped Newton step on the `h = (A, B, u)` block (Remark 3). -/
def motNewtonStepHBlock [DecidableEq (MotHBlockCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (ε η armijoC armijoBeta : ℝ)
    (z : MotDualTuple ι κ δ) : MotDualTuple ι κ δ :=
  let h := packMotHBlock z.2.2.1 z.2.2.2.1 z.2.2.2.2
  let Δh := motNewtonDirHBlock C V W ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  let slope := motNewtonSlopeHBlock C V W ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  let obj := fun h' : MotHBlockCons ι δ → ℝ ↦
    let t := unpackMotHBlock h'
    motDual C V W r c_marg ε η z.1 z.2.1 t.1 t.2.1 t.2.2
  let tNext := unpackMotHBlock (h + armijoConcaveStep obj h Δh slope armijoC armijoBeta • Δh)
  (z.1, z.2.1, tNext.1, tNext.2.1, tNext.2.2)

theorem motNewtonStepHBlock_def [DecidableEq (MotHBlockCons ι δ)] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ)
    (ε η armijoC armijoBeta : ℝ) (z : MotDualTuple ι κ δ) :
    motNewtonStepHBlock C V W r c_marg ε η armijoC armijoBeta z =
      let h := packMotHBlock z.2.2.1 z.2.2.2.1 z.2.2.2.2
      let Δh := motNewtonDirHBlock C V W ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
      let slope := motNewtonSlopeHBlock C V W ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
      let obj := fun h' : MotHBlockCons ι δ → ℝ ↦
        let t := unpackMotHBlock h'
        motDual C V W r c_marg ε η z.1 z.2.1 t.1 t.2.1 t.2.2
      let tNext := unpackMotHBlock (h + armijoConcaveStep obj h Δh slope armijoC armijoBeta • Δh)
      (z.1, z.2.1, tNext.1, tNext.2.1, tNext.2.2) := by rfl

/-- One outer iteration of the Remark 3 three-block split `(x, y, h = (A, B, u))`: row scaling
`motRowScaleX`, column scaling `motColScaleY`, and `N_h` damped Newton steps on `h`. -/
def motThreeBlockStep [DecidableEq (MotHBlockCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (ε η armijoC armijoBeta : ℝ) (N_h : ℕ)
    (z : MotDualTuple ι κ δ) : MotDualTuple ι κ δ :=
  let x' := motRowScaleX C V η z.1 z.2.1 z.2.2.1 z.2.2.2.1 r
  let y' := motColScaleY C V η x' z.2.1 z.2.2.1 z.2.2.2.1 c_marg
  (motNewtonStepHBlock C V W r c_marg ε η armijoC armijoBeta)^[N_h]
    (x', y', z.2.2.1, z.2.2.2.1, z.2.2.2.2)

theorem motThreeBlockStep_def [DecidableEq (MotHBlockCons ι δ)] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ)
    (ε η armijoC armijoBeta : ℝ) (N_h : ℕ) (z : MotDualTuple ι κ δ) :
    motThreeBlockStep C V W r c_marg ε η armijoC armijoBeta N_h z =
      let x' := motRowScaleX C V η z.1 z.2.1 z.2.2.1 z.2.2.2.1 r
      let y' := motColScaleY C V η x' z.2.1 z.2.2.1 z.2.2.2.1 c_marg
      (motNewtonStepHBlock C V W r c_marg ε η armijoC armijoBeta)^[N_h]
        (x', y', z.2.2.1, z.2.2.2.1, z.2.2.2.2) := by rfl

/-- `N`-step outer trajectory of the Remark 3 three-block algorithm. -/
def motThreeBlockIter [DecidableEq (MotHBlockCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (ε η armijoC armijoBeta : ℝ)
    (N N_h : ℕ) (z₀ : MotDualTuple ι κ δ) : MotDualTuple ι κ δ :=
  (motThreeBlockStep C V W r c_marg ε η armijoC armijoBeta N_h)^[N] z₀

theorem motThreeBlockIter_def [DecidableEq (MotHBlockCons ι δ)] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ)
    (ε η armijoC armijoBeta : ℝ) (N N_h : ℕ) (z₀ : MotDualTuple ι κ δ) :
    motThreeBlockIter C V W r c_marg ε η armijoC armijoBeta N N_h z₀ =
      (motThreeBlockStep C V W r c_marg ε η armijoC armijoBeta N_h)^[N] z₀ := by rfl

private lemma hasDerivAt_motDual_h_line (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (ε : ℝ) {η : ℝ} (hη : η ≠ 0)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) (Δh : MotHBlockCons ι δ → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        let q := unpackMotHBlock (packMotHBlock A B u + t • Δh)
        motDual C V W r c_marg ε η x y q.1 q.2.1 q.2.2)
      (motDualGradHBlock C V W ε η x y A B u ⬝ᵥ Δh) 0 := by
  let d := unpackMotHBlock Δh
  have hd := hasDerivAt_motDual_line C V W r c_marg ε hη x 0 y 0 A d.1 B d.2.1 u d.2.2
  have hfun : (fun t : ℝ ↦ motDual C V W r c_marg ε η (x + t • 0) (y + t • 0) (A + t • d.1)
      (B + t • d.2.1) (u + t * d.2.2)) =
      fun t : ℝ ↦
        let q := unpackMotHBlock (packMotHBlock A B u + t • Δh)
        motDual C V W r c_marg ε η x y q.1 q.2.1 q.2.2 := by
    ext t; simp [d, smul_zero, smul_eq_mul]
  have hdot : motDualGradX C V r η x y A B ⬝ᵥ 0 + motDualGradY C V c_marg η x y A B ⬝ᵥ 0 +
      matrixDot (motDualGradA C V W η x y A B u) d.1 +
      matrixDot (motDualGradB C V W η x y A B u) d.2.1 + motDualGradU ε η A B u * d.2.2 =
      motDualGradHBlock C V W ε η x y A B u ⬝ᵥ Δh := by
    symm
    rw [motDualGradHBlock_def, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_unique (ι := Unit)]
    simp [d, unpackMotHBlock_def, matrixDot_def, add_assoc]
  rwa [hfun, hdot] at hd

/-- Nonnegativity and positivity of `motNewtonSlopeHBlock` when `[Nonempty κ]` and `0 < η`. -/
theorem motNewtonSlopeHBlock_nonneg [DecidableEq (MotHBlockCons ι δ)] [Nonempty κ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (ε : ℝ) {η : ℝ} (hη : 0 < η)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    0 ≤ motNewtonSlopeHBlock C V W ε η x y A B u := by
  have hpd := posDef_neg_motDualHessianHBlock C V hη x y A B u
  rw [motNewtonSlopeHBlock_def, motNewtonDirHBlock_def, neg_inv_eq_inv_neg hpd]
  exact posDef_inv_dotProduct_nonneg hpd _

/-- Strict positivity `0 < motNewtonSlopeHBlock ↔ motDualGradHBlock ≠ 0`. -/
theorem motNewtonSlopeHBlock_pos_iff [DecidableEq (MotHBlockCons ι δ)] [Nonempty κ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (ε : ℝ) {η : ℝ} (hη : 0 < η)
    (x : ι → ℝ) (y : κ → ℝ) (A B : Matrix ι δ ℝ) (u : ℝ) :
    0 < motNewtonSlopeHBlock C V W ε η x y A B u ↔
      motDualGradHBlock C V W ε η x y A B u ≠ 0 := by
  have hpd := posDef_neg_motDualHessianHBlock C V hη x y A B u
  rw [motNewtonSlopeHBlock_def, motNewtonDirHBlock_def, neg_inv_eq_inv_neg hpd]
  exact posDef_inv_dotProduct_pos hpd _

/-- Dual objective non-decrease across `motNewtonStepHBlock`. -/
theorem motDual_le_motNewtonStepHBlock [DecidableEq (MotHBlockCons ι δ)] [Nonempty κ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ)
    (ε : ℝ) {η armijoC armijoBeta : ℝ} (hη : 0 < η) (hc : 0 ≤ armijoC) (hβ : 0 ≤ armijoBeta)
    (z : MotDualTuple ι κ δ) :
    motDual C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ≤
      let z' := motNewtonStepHBlock C V W r c_marg ε η armijoC armijoBeta z
      motDual C V W r c_marg ε η z'.1 z'.2.1 z'.2.2.1 z'.2.2.2.1 z'.2.2.2.2 := by
  have hle := le_apply_armijoConcaveStep
    (fun h' : MotHBlockCons ι δ → ℝ ↦
      let t := unpackMotHBlock h'; motDual C V W r c_marg ε η z.1 z.2.1 t.1 t.2.1 t.2.2)
    (packMotHBlock z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (motNewtonDirHBlock C V W ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    hc (motNewtonSlopeHBlock_nonneg C V W ε hη z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) hβ
  let f : MotDualTuple ι κ δ → ℝ := fun d ↦
    motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  change f z ≤ f (motNewtonStepHBlock C V W r c_marg ε η armijoC armijoBeta z)
  rw [motNewtonStepHBlock_def]; simpa only [f, unpackMotHBlock_packMotHBlock] using hle

/-- Strict dual ascent across `motNewtonStepHBlock` whenever `motDualGradHBlock ≠ 0`. -/
theorem motDual_lt_motNewtonStepHBlock_of_ne_zero [DecidableEq (MotHBlockCons ι δ)] [Nonempty κ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ)
    (ε : ℝ) {η armijoC armijoBeta : ℝ} (hη : 0 < η) (hc0 : 0 < armijoC) (hc1 : armijoC < 1)
    (hβ0 : 0 < armijoBeta) (hβ1 : armijoBeta < 1) {z : MotDualTuple ι κ δ}
    (hh : motDualGradHBlock C V W ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ≠ 0) :
    motDual C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 <
      let z' := motNewtonStepHBlock C V W r c_marg ε η armijoC armijoBeta z
      motDual C V W r c_marg ε η z'.1 z'.2.1 z'.2.2.1 z'.2.2.2.1 z'.2.2.2.2 := by
  have hsl := (motNewtonSlopeHBlock_pos_iff C V W ε hη z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2).mpr hh
  have hd := hasDerivAt_motDual_h_line C V W r c_marg ε hη.ne' z.1 z.2.1 z.2.2.1 z.2.2.2.1
    z.2.2.2.2 (motNewtonDirHBlock C V W ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
  rw [← motNewtonSlopeHBlock_def] at hd
  have hlt := lt_apply_armijoConcaveStep_of_pos
    (f := fun h' : MotHBlockCons ι δ → ℝ ↦
      let t := unpackMotHBlock h'; motDual C V W r c_marg ε η z.1 z.2.1 t.1 t.2.1 t.2.2)
    hd hsl hc0 hc1 hβ0 hβ1
  let f : MotDualTuple ι κ δ → ℝ := fun d ↦
    motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  change f z < f (motNewtonStepHBlock C V W r c_marg ε η armijoC armijoBeta z)
  rw [motNewtonStepHBlock_def]; simpa only [f, unpackMotHBlock_packMotHBlock] using hlt

private lemma eq_zero_of_isMaxOn_x (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c_marg : κ → ℝ) (ε : ℝ) {η : ℝ} (hη : η ≠ 0) (x : ι → ℝ) (y : κ → ℝ)
    (A B : Matrix ι δ ℝ) (u : ℝ)
    (hmax : IsMaxOn (fun x'' ↦ motDual C V W r c_marg ε η x'' y A B u) univ x) :
    motDualGradX C V r η x y A B = 0 ∧ motRowScaleX C V η x y A B r = x := by
  have hgx : motDualGradX C V r η x y A B = 0 := by
    ext i; classical
    let ei : ι → ℝ := Pi.single i 1
    have hd := hasDerivAt_motDual_line C V W r c_marg ε hη x ei y 0 A 0 B 0 u 0
    simp only [smul_zero, mul_zero, add_zero, dotProduct_zero, matrixDot_zero_right] at hd
    have hloc : IsLocalMax (fun t : ℝ ↦ motDual C V W r c_marg ε η (x + t • ei) y A B u) 0 :=
      Eventually.of_forall fun t ↦ by
        simpa only [zero_smul, add_zero] using isMaxOn_iff.mp hmax (x + t • ei) (mem_univ _)
    simpa [ei] using hloc.hasDerivAt_eq_zero hd
  refine ⟨hgx, ?_⟩
  ext i; have hi := congrFun hgx i
  simp only [motDualGradX_apply, Pi.zero_apply, sub_eq_zero] at hi
  rw [motRowScaleX_apply, hi, sub_self, zero_div, add_zero]

/-- Monotonicity of `motDual` across a single Remark 3 three-block step. -/
theorem motDual_le_motThreeBlockStep [DecidableEq (MotHBlockCons ι δ)] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) {r : ι → ℝ} (hr_pos : ∀ i, 0 < r i)
    {c_marg : κ → ℝ} (hc_pos : ∀ j, 0 < c_marg j) (ε : ℝ) {η armijoC armijoBeta : ℝ}
    (hη : 0 < η) (hc : 0 ≤ armijoC) (hβ : 0 ≤ armijoBeta) (N_h : ℕ)
    (z : MotDualTuple ι κ δ) :
    motDual C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ≤
      let z' := motThreeBlockStep C V W r c_marg ε η armijoC armijoBeta N_h z
      motDual C V W r c_marg ε η z'.1 z'.2.1 z'.2.2.1 z'.2.2.2.1 z'.2.2.2.2 := by
  let f : MotDualTuple ι κ δ → ℝ := fun d ↦
    motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  change f z ≤ f (motThreeBlockStep C V W r c_marg ε η armijoC armijoBeta N_h z)
  rw [motThreeBlockStep_def]
  set x' := motRowScaleX C V η z.1 z.2.1 z.2.2.1 z.2.2.2.1 r
  set y' := motColScaleY C V η x' z.2.1 z.2.2.1 z.2.2.2.1 c_marg
  have hx : f z ≤ f (x', z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2) :=
    isMaxOn_iff.mp (isMaxOn_motDual_motRowScaleX C V W hr_pos c_marg ε hη z.1 z.2.1 z.2.2.1
      z.2.2.2.1 z.2.2.2.2) z.1 (mem_univ _)
  have hy : f (x', z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2) ≤
      f (x', y', z.2.2.1, z.2.2.2.1, z.2.2.2.2) :=
    isMaxOn_iff.mp (isMaxOn_motDual_motColScaleY C V W r hc_pos ε hη x' z.2.1 z.2.2.1
      z.2.2.2.1 z.2.2.2.2) z.2.1 (mem_univ _)
  exact (hx.trans hy).trans (iterate_mono_of_le f
    (motNewtonStepHBlock C V W r c_marg ε η armijoC armijoBeta)
    (fun w ↦ motDual_le_motNewtonStepHBlock C V W r c_marg ε hη hc hβ w) N_h _)

/-- Monotonicity of `motDual` along `N` iterations of the Remark 3 three-block algorithm. -/
theorem motDual_le_motThreeBlockIter [DecidableEq (MotHBlockCons ι δ)] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) {r : ι → ℝ} (hr_pos : ∀ i, 0 < r i)
    {c_marg : κ → ℝ} (hc_pos : ∀ j, 0 < c_marg j) (ε : ℝ) {η armijoC armijoBeta : ℝ}
    (hη : 0 < η) (hc : 0 ≤ armijoC) (hβ : 0 ≤ armijoBeta) (N N_h : ℕ)
    (z₀ : MotDualTuple ι κ δ) :
    motDual C V W r c_marg ε η z₀.1 z₀.2.1 z₀.2.2.1 z₀.2.2.2.1 z₀.2.2.2.2 ≤
      let z' := motThreeBlockIter C V W r c_marg ε η armijoC armijoBeta N N_h z₀
      motDual C V W r c_marg ε η z'.1 z'.2.1 z'.2.2.1 z'.2.2.2.1 z'.2.2.2.2 := by
  let f : MotDualTuple ι κ δ → ℝ := fun d ↦
    motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  change f z₀ ≤ f (motThreeBlockIter C V W r c_marg ε η armijoC armijoBeta N N_h z₀)
  rw [motThreeBlockIter_def]
  exact iterate_mono_of_le f (motThreeBlockStep C V W r c_marg ε η armijoC armijoBeta N_h)
    (fun w ↦ motDual_le_motThreeBlockStep C V W hr_pos hc_pos ε hη hc hβ N_h w) N z₀

/-- Strict dual ascent of `motThreeBlockStep` whenever `1 ≤ N_h` and `motDualGrad ≠ 0`. -/
theorem motDual_lt_motThreeBlockStep_of_grad_ne_zero [DecidableEq (MotHBlockCons ι δ)]
    [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    {r : ι → ℝ} (hr_pos : ∀ i, 0 < r i) {c_marg : κ → ℝ} (hc_pos : ∀ j, 0 < c_marg j) (ε : ℝ)
    {η armijoC armijoBeta : ℝ} (hη : 0 < η) (hc0 : 0 < armijoC) (hc1 : armijoC < 1)
    (hβ0 : 0 < armijoBeta) (hβ1 : armijoBeta < 1) {N_h : ℕ} (hNh : 1 ≤ N_h)
    {z : MotDualTuple ι κ δ}
    (hgrad : motDualGrad C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ≠ 0) :
    motDual C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 <
      let z' := motThreeBlockStep C V W r c_marg ε η armijoC armijoBeta N_h z
      motDual C V W r c_marg ε η z'.1 z'.2.1 z'.2.2.1 z'.2.2.2.1 z'.2.2.2.2 := by
  let f : MotDualTuple ι κ δ → ℝ := fun d ↦
    motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  change f z < f (motThreeBlockStep C V W r c_marg ε η armijoC armijoBeta N_h z)
  rw [motThreeBlockStep_def]
  set x' := motRowScaleX C V η z.1 z.2.1 z.2.2.1 z.2.2.2.1 r
  set z₁ : MotDualTuple ι κ δ := (x', z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2)
  set y' := motColScaleY C V η x' z.2.1 z.2.2.1 z.2.2.2.1 c_marg
  set z₂ : MotDualTuple ι κ δ := (x', y', z.2.2.1, z.2.2.2.1, z.2.2.2.2)
  change f z < f ((motNewtonStepHBlock C V W r c_marg ε η armijoC armijoBeta)^[N_h] z₂)
  have hxmax := isMaxOn_motDual_motRowScaleX C V W hr_pos c_marg ε hη z.1 z.2.1 z.2.2.1
    z.2.2.2.1 z.2.2.2.2
  have hymax := isMaxOn_motDual_motColScaleY C V W r hc_pos ε hη x' z.2.1 z.2.2.1 z.2.2.2.1
    z.2.2.2.2
  have hle₁ : f z ≤ f z₁ := isMaxOn_iff.mp hxmax z.1 (mem_univ _)
  have hle₂ : f z₁ ≤ f z₂ := isMaxOn_iff.mp hymax z.2.1 (mem_univ _)
  have hmonoH := iterate_mono_of_le f (motNewtonStepHBlock C V W r c_marg ε η armijoC armijoBeta)
    (fun w ↦ motDual_le_motNewtonStepHBlock C V W r c_marg ε hη hc0.le hβ0.le w)
  by_cases hlt₁ : f z < f z₁
  · exact (hlt₁.trans_le hle₂).trans_le (hmonoH N_h z₂)
  · have heq₁ := le_antisymm hle₁ (not_lt.mp hlt₁)
    have hmax_x : IsMaxOn (fun x'' ↦ motDual C V W r c_marg ε η x'' z.2.1 z.2.2.1 z.2.2.2.1
        z.2.2.2.2) univ z.1 :=
      isMaxOn_iff.mpr fun x'' hx'' ↦ (isMaxOn_iff.mp hxmax x'' hx'').trans_eq heq₁.symm
    obtain ⟨hgx, hx_eq⟩ := eq_zero_of_isMaxOn_x C V W r c_marg ε hη.ne' z.1 z.2.1 z.2.2.1
      z.2.2.2.1 z.2.2.2.2 hmax_x
    by_cases hlt₂ : f z₁ < f z₂
    · exact (hle₁.trans_lt hlt₂).trans_le (hmonoH N_h z₂)
    · have heq₂ := le_antisymm hle₂ (not_lt.mp hlt₂)
      have hmax_y : IsMaxOn (fun y'' ↦ motDual C V W r c_marg ε η z.1 y'' z.2.2.1 z.2.2.2.1
          z.2.2.2.2) univ z.2.1 :=
        isMaxOn_iff.mpr fun y'' hy'' ↦ by
          have h := (isMaxOn_iff.mp hymax y'' hy'').trans_eq heq₂.symm
          simpa only [x', hx_eq, z₁, f] using h
      obtain ⟨hgy, hy_eq⟩ := eq_zero_of_isMaxOn_y C V W r c_marg ε hη.ne' z.1 z.2.1 z.2.2.1
        z.2.2.2.1 z.2.2.2.2 hmax_y
      have hz₂ : z₂ = z := by
        rcases z with ⟨_, _, _, _, _⟩
        dsimp only [z₂, y', x'] at *
        rw [hx_eq, hy_eq]
      have hgH : motDualGradHBlock C V W ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ≠ 0 := by
        intro hh0; apply hgrad
        have hunp := congrArg unpackMotHBlock hh0
        rw [motDualGradHBlock_def, unpackMotHBlock_packMotHBlock] at hunp
        rw [motDualGrad_def, hgx, hgy]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext (congrArg Prod.fst hunp)
          (Prod.ext (congrArg (fun p ↦ p.2.1) hunp) (congrArg (fun p ↦ p.2.2) hunp))))
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hNh
      rw [hz₂, Function.iterate_succ_apply]
      exact (motDual_lt_motNewtonStepHBlock_of_ne_zero C V W r c_marg ε hη hc0 hc1 hβ0 hβ1
        hgH).trans_le (hmonoH k _)

/-- Fixed-value characterization of global dual optimality for `motThreeBlockStep`. -/
theorem motDual_eq_motThreeBlockStep_iff_isMaxOn [DecidableEq (MotHBlockCons ι δ)]
    [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    {r : ι → ℝ} (hr_pos : ∀ i, 0 < r i) {c_marg : κ → ℝ} (hc_pos : ∀ j, 0 < c_marg j) (ε : ℝ)
    {η armijoC armijoBeta : ℝ} (hη : 0 < η) (hc0 : 0 < armijoC) (hc1 : armijoC < 1)
    (hβ0 : 0 < armijoBeta) (hβ1 : armijoBeta < 1) {N_h : ℕ} (hNh : 1 ≤ N_h)
    (z : MotDualTuple ι κ δ) :
    (let z' := motThreeBlockStep C V W r c_marg ε η armijoC armijoBeta N_h z
     motDual C V W r c_marg ε η z'.1 z'.2.1 z'.2.2.1 z'.2.2.2.1 z'.2.2.2.2) =
      motDual C V W r c_marg ε η z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 ↔
      IsMaxOn (fun d : MotDualTuple ι κ δ ↦
        motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2) univ z := by
  let f : MotDualTuple ι κ δ → ℝ := fun d ↦
    motDual C V W r c_marg ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  change f (motThreeBlockStep C V W r c_marg ε η armijoC armijoBeta N_h z) = f z ↔
    IsMaxOn f univ z
  refine ⟨fun heq ↦ ?_, fun hmax ↦ le_antisymm (isMaxOn_iff.mp hmax _ (mem_univ _))
    (motDual_le_motThreeBlockStep C V W hr_pos hc_pos ε hη hc0.le hβ0.le N_h z)⟩
  rcases z with ⟨x, y, A, B, u⟩
  rw [isMaxOn_motDual_iff_grad_eq_zero C V W r c_marg ε hη x y A B u]
  by_contra hgrad
  have hlt := motDual_lt_motThreeBlockStep_of_grad_ne_zero C V W hr_pos hc_pos ε hη hc0 hc1 hβ0
    hβ1 hNh (z := (x, y, A, B, u)) hgrad
  exact hlt.ne heq.symm

end ThreeBlockSplit

end Papers.arxiv_2508_17641
end
