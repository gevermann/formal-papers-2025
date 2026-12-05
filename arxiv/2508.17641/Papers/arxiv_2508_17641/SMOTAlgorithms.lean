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

public import Papers.arxiv_2508_17641.MOTSparseNewton
public import Papers.arxiv_2508_17641.SMOTConvergence
public import Papers.arxiv_2508_17641.SMOTHessianSparsity

/-!
# Sinkhorn-Type and Sparse Newton Algorithms for Entropic SMOT

Formalizes Section 5 algorithmic development (`\label{alg: Sinkhorn SMOT}` lines 516–546 and
`\label{alg: SNS augmented SMOT}` lines 549–578) of Tang–Shavlovsky–Rahmanian–Xiao–Ying
(`arXiv:2508.17641`, `main.tex`), under standard Lean axioms in
`namespace Papers.arxiv_2508_17641`.

## Main declarations
- **Algorithm 3 (`alg: Sinkhorn SMOT`)**: `unpackSmotH`, `smotDualGradH`, `smotNewtonDirH`,
  `smotNewtonSlopeH`, `smotNewtonStepH`, `smotSinkhornOuterStep`, `smotSinkhornIter`,
  `smotDual_le_smotSinkhornOuterStep`, `smotDual_le_smotSinkhornIter`,
  `smotDual_lt_smotSinkhornOuterStep_of_grad_ne_zero`,
  `smotDual_eq_smotSinkhornOuterStep_iff_isMaxOn`.
- **Asymptotic Hessian sparsity & `ℓ₁` perturbation stability**:
  `isApproxSparse_smotDualHessian_of_near_opt`, `sparsifySmotHessian_eq_of_one_le`,
  `sparsifySmotGaugeHessian_eq_of_one_le`, `sparsifySmotGaugeHessian_nnz_le`,
  `matrixL1Norm_smotGaugeHessian_sub_sparsifySmotGaugeHessian_le`,
  `posDef_neg_sparsifySmotGaugeHessian_of_err_lt`,
  `posDef_neg_sparsifySmotGaugeHessian_of_near_sparsePlan`.
- **Algorithm 4 (`alg: SNS augmented SMOT`) & witness**: `smotGaugeGrad_eq_zero_iff`,
  `smotSparseNewtonDir`, `smotSparseNewtonSlope`, `smotSparseNewtonStep`, `smotSnsIter`,
  `smotDualHessian_mulVec_smotSparseNewtonDir_of_one_le`, `smotDual_le_smotSparseNewtonStep`,
  `smotDual_le_smotSnsIter`, `smotDual_lt_smotSparseNewtonStep_of_grad_ne_zero`,
  `smotDual_eq_smotSparseNewtonStep_iff_isMaxOn`, `smotAlgorithms_fin_two_witness`.

## Formalization Notes
Line 570 of `main.tex` writes `-H⁻¹(∇g(z))` on the full dual
tuple `(x, y, A)`, where at `ρ = 1` the unreduced Hessian `∇²g` has shift nullspace
`smotShiftNullVec = (1, -1, 0)`. Eliminating one column multiplier gauge coordinate `y_{j₀} = 0`
(`sparsifySmotGaugeHessian`) yields an unconditionally invertible negative-definite linear system
for all `ρ : ℝ`, and at `1 ≤ ρ` with balanced marginals `∑ r = ∑ c` its zero-extension solves the
full unreduced equation `∇²g · Δz = -∇g` (`smotDualHessian_mulVec_smotSparseNewtonDir_of_one_le`).
-/

public section
noncomputable section
open Filter Set Topology
open scoped InnerProductSpace Matrix
namespace Papers.arxiv_2508_17641

private lemma neg_inv_eq_inv_neg_smot {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : (-M).PosDef) : -M⁻¹ = (-M)⁻¹ := by
  have huM : IsUnit M := by rw [← neg_neg M]; exact hM.isUnit.neg
  have hmul : (-M⁻¹) * (-M) = 1 := by
    rw [neg_mul_neg, Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp huM)]
  calc -M⁻¹ = (-M⁻¹ * (-M)) * (-M)⁻¹ := by
        rw [Matrix.mul_assoc,
          Matrix.mul_nonsing_inv (-M) ((Matrix.isUnit_iff_isUnit_det (-M)).mp hM.isUnit),
          Matrix.mul_one]
    _ = (-M)⁻¹ := by rw [hmul, Matrix.one_mul]

private lemma iterate_mono_of_le_smot {α : Type*} (f : α → ℝ) (step : α → α)
    (hstep : ∀ w, f w ≤ f (step w)) (n : ℕ) (w : α) : f w ≤ f (step^[n] w) := by
  induction n generalizing w with
  | zero => simp
  | succ k ih => simpa only [Function.iterate_succ_apply] using (hstep w).trans (ih (step w))

/-! ### 1. Algorithm 3 (`alg: Sinkhorn SMOT`, Section 5 lines 520–546) -/
section SmotSinkhornAlgorithm

section UnpackH
variable {ι δ : Type*}

/-- Unpack a coordinate vector `h : SmotHCons ι δ → ℝ` into `(x, A)`. -/
def unpackSmotH (h : SmotHCons ι δ → ℝ) : (ι → ℝ) × Matrix ι δ ℝ :=
  (fun i ↦ h (Sum.inl i), Matrix.of fun i k ↦ h (Sum.inr (i, k)))

theorem unpackSmotH_def (h : SmotHCons ι δ → ℝ) :
    unpackSmotH h = (fun i ↦ h (Sum.inl i), Matrix.of fun i k ↦ h (Sum.inr (i, k))) := by rfl

@[simp, grind =] theorem unpackSmotH_packSmotH (x : ι → ℝ) (A : Matrix ι δ ℝ) :
    unpackSmotH (packSmotH x A) = (x, A) := by
  ext <;> simp [unpackSmotH_def]

@[simp, grind =] theorem packSmotH_unpackSmotH (h : SmotHCons ι δ → ℝ) :
    packSmotH (unpackSmotH h).1 (unpackSmotH h).2 = h := by
  ext c; rcases c with _ | ⟨_, _⟩ <;> simp [unpackSmotH_def]

@[simp, grind =] theorem packSmotH_zero :
    packSmotH (0 : ι → ℝ) (0 : Matrix ι δ ℝ) = 0 := by
  ext c; rcases c with _ | ⟨_, _⟩ <;> simp

@[simp, grind =] theorem unpackSmotH_zero :
    unpackSmotH (0 : SmotHCons ι δ → ℝ) = 0 := by rfl

@[simp, grind =] theorem unpackSmotH_add (h₁ h₂ : SmotHCons ι δ → ℝ) :
    unpackSmotH (h₁ + h₂) = unpackSmotH h₁ + unpackSmotH h₂ := by rfl

@[simp, grind =] theorem unpackSmotH_smul (a : ℝ) (h : SmotHCons ι δ → ℝ) :
    unpackSmotH (a • h) = a • unpackSmotH h := by rfl
end UnpackH

section GradHDef
variable {ι κ δ : Type*} [Fintype κ] [Fintype δ]

/-- Reduced gradient `∇_h g` on `h = (x, A)` for Algorithm 3 (`alg: Sinkhorn SMOT`). -/
def smotDualGradH (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ)
    (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) : SmotHCons ι δ → ℝ :=
  packSmotH (smotDualGradX C V r η x y A) (smotDualGradA C V W η x y A)

theorem smotDualGradH_def (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ)
    (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    smotDualGradH C V W r η x y A =
      packSmotH (smotDualGradX C V r η x y A) (smotDualGradA C V W η x y A) := by rfl
end GradHDef

variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

/-- Newton search direction `Δh = -(∇²_h g)⁻¹ ∇_h g` in Algorithm 3 (`alg: Sinkhorn SMOT`,
line 535). -/
def smotNewtonDirH [DecidableEq (SmotHCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    SmotHCons ι δ → ℝ :=
  -(smotDualHessianH C V η x y A)⁻¹ *ᵥ smotDualGradH C V W r η x y A

theorem smotNewtonDirH_def [DecidableEq (SmotHCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    smotNewtonDirH C V W r η x y A =
      -(smotDualHessianH C V η x y A)⁻¹ *ᵥ smotDualGradH C V W r η x y A := by rfl

/-- Directional Newton slope `∇_h g ⬝ᵥ Δh` on the `h = (x, A)` block. -/
def smotNewtonSlopeH [DecidableEq (SmotHCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) : ℝ :=
  smotDualGradH C V W r η x y A ⬝ᵥ smotNewtonDirH C V W r η x y A

theorem smotNewtonSlopeH_def [DecidableEq (SmotHCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    smotNewtonSlopeH C V W r η x y A =
      smotDualGradH C V W r η x y A ⬝ᵥ smotNewtonDirH C V W r η x y A := by rfl

/-- Single inner `h`-block damped Newton update of Algorithm 3 (`alg: Sinkhorn SMOT`,
lines 535–537). -/
def smotNewtonStepH [DecidableEq (SmotHCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (η armijoC armijoBeta : ℝ)
    (z : SmotDualTuple ι κ δ) : SmotDualTuple ι κ δ :=
  let h := packSmotH z.1 z.2.2
  let Δh := smotNewtonDirH C V W r η z.1 z.2.1 z.2.2
  let slope := smotNewtonSlopeH C V W r η z.1 z.2.1 z.2.2
  let obj := fun h' : SmotHCons ι δ → ℝ ↦
    let t := unpackSmotH h'
    smotDual C V W r c_marg η t.1 z.2.1 t.2
  let tNext := unpackSmotH (h + armijoConcaveStep obj h Δh slope armijoC armijoBeta • Δh)
  (tNext.1, z.2.1, tNext.2)

theorem smotNewtonStepH_def [DecidableEq (SmotHCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (η armijoC armijoBeta : ℝ)
    (z : SmotDualTuple ι κ δ) :
    smotNewtonStepH C V W r c_marg η armijoC armijoBeta z =
      let h := packSmotH z.1 z.2.2
      let Δh := smotNewtonDirH C V W r η z.1 z.2.1 z.2.2
      let slope := smotNewtonSlopeH C V W r η z.1 z.2.1 z.2.2
      let obj := fun h' : SmotHCons ι δ → ℝ ↦
        let t := unpackSmotH h'
        smotDual C V W r c_marg η t.1 z.2.1 t.2
      let tNext := unpackSmotH (h + armijoConcaveStep obj h Δh slope armijoC armijoBeta • Δh)
      (tNext.1, z.2.1, tNext.2) := by rfl

/-- One outer iteration of Algorithm 3 (`alg: Sinkhorn SMOT`, lines 527–540): column scaling
`smotColScaleY` followed by `N_h` damped Newton steps on `h = (x, A)`. -/
def smotSinkhornOuterStep [DecidableEq (SmotHCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (η armijoC armijoBeta : ℝ) (N_h : ℕ)
    (z : SmotDualTuple ι κ δ) : SmotDualTuple ι κ δ :=
  let y' := smotColScaleY C V η z.1 z.2.1 z.2.2 c_marg
  (smotNewtonStepH C V W r c_marg η armijoC armijoBeta)^[N_h] (z.1, y', z.2.2)

theorem smotSinkhornOuterStep_def [DecidableEq (SmotHCons ι δ)] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ)
    (η armijoC armijoBeta : ℝ) (N_h : ℕ) (z : SmotDualTuple ι κ δ) :
    smotSinkhornOuterStep C V W r c_marg η armijoC armijoBeta N_h z =
      let y' := smotColScaleY C V η z.1 z.2.1 z.2.2 c_marg
      (smotNewtonStepH C V W r c_marg η armijoC armijoBeta)^[N_h] (z.1, y', z.2.2) := by rfl

/-- `N`-step outer trajectory of Algorithm 3 (`alg: Sinkhorn SMOT`) starting from `z₀`. -/
def smotSinkhornIter [DecidableEq (SmotHCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (η armijoC armijoBeta : ℝ) (N N_h : ℕ)
    (z₀ : SmotDualTuple ι κ δ) : SmotDualTuple ι κ δ :=
  (smotSinkhornOuterStep C V W r c_marg η armijoC armijoBeta N_h)^[N] z₀

theorem smotSinkhornIter_def [DecidableEq (SmotHCons ι δ)] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (η armijoC armijoBeta : ℝ) (N N_h : ℕ)
    (z₀ : SmotDualTuple ι κ δ) :
    smotSinkhornIter C V W r c_marg η armijoC armijoBeta N N_h z₀ =
      (smotSinkhornOuterStep C V W r c_marg η armijoC armijoBeta N_h)^[N] z₀ := by rfl

private lemma hasDerivAt_smotDual_h_line (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) {η : ℝ} (hη : η ≠ 0) (x : ι → ℝ)
    (y : κ → ℝ) (A : Matrix ι δ ℝ) (Δh : SmotHCons ι δ → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        let q := unpackSmotH (packSmotH x A + t • Δh)
        smotDual C V W r c_marg η q.1 y q.2)
      (smotDualGradH C V W r η x y A ⬝ᵥ Δh) 0 := by
  let d := unpackSmotH Δh
  have hd := hasDerivAt_smotDual_line C V W r c_marg hη x d.1 y 0 A d.2
  have hfun : (fun t : ℝ ↦ smotDual C V W r c_marg η (x + t • d.1) (y + t • 0) (A + t • d.2)) =
      fun t : ℝ ↦
        let q := unpackSmotH (packSmotH x A + t • Δh)
        smotDual C V W r c_marg η q.1 y q.2 := by
    ext t; simp [d, smul_zero]
  have hdot : smotDualGradX C V r η x y A ⬝ᵥ d.1 + smotDualGradY C V c_marg η x y A ⬝ᵥ 0 +
      matrixDot (smotDualGradA C V W η x y A) d.2 =
      smotDualGradH C V W r η x y A ⬝ᵥ Δh := by
    symm
    rw [smotDualGradH_def, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [d, unpackSmotH_def, dotProduct, matrixDot_def]
  rwa [hfun, hdot] at hd

/-- Nonnegativity of `smotNewtonSlopeH` when `[Nonempty κ]` and `0 < η`. -/
theorem smotNewtonSlopeH_nonneg [DecidableEq (SmotHCons ι δ)] [Nonempty κ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) {η : ℝ} (hη : 0 < η) (x : ι → ℝ)
    (y : κ → ℝ) (A : Matrix ι δ ℝ) : 0 ≤ smotNewtonSlopeH C V W r η x y A := by
  have hpd := posDef_neg_smotDualHessianH C V hη x y A
  rw [smotNewtonSlopeH_def, smotNewtonDirH_def, neg_inv_eq_inv_neg_smot hpd]
  exact posDef_inv_dotProduct_nonneg hpd _

/-- Strict positivity `0 < smotNewtonSlopeH ↔ smotDualGradH ≠ 0` when `[Nonempty κ]` and
`0 < η`. -/
theorem smotNewtonSlopeH_pos_iff [DecidableEq (SmotHCons ι δ)] [Nonempty κ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) {η : ℝ} (hη : 0 < η) (x : ι → ℝ)
    (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    0 < smotNewtonSlopeH C V W r η x y A ↔ smotDualGradH C V W r η x y A ≠ 0 := by
  have hpd := posDef_neg_smotDualHessianH C V hη x y A
  rw [smotNewtonSlopeH_def, smotNewtonDirH_def, neg_inv_eq_inv_neg_smot hpd]
  exact posDef_inv_dotProduct_pos hpd _

/-- Dual objective non-decrease across a single `smotNewtonStepH`. -/
theorem smotDual_le_smotNewtonStepH [DecidableEq (SmotHCons ι δ)] [Nonempty κ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ)
    {η armijoC armijoBeta : ℝ} (hη : 0 < η) (hc : 0 ≤ armijoC) (hβ : 0 ≤ armijoBeta)
    (z : SmotDualTuple ι κ δ) :
    smotDual C V W r c_marg η z.1 z.2.1 z.2.2 ≤
      let z' := smotNewtonStepH C V W r c_marg η armijoC armijoBeta z
      smotDual C V W r c_marg η z'.1 z'.2.1 z'.2.2 := by
  have hle := le_apply_armijoConcaveStep
    (fun h' : SmotHCons ι δ → ℝ ↦
      let t := unpackSmotH h'; smotDual C V W r c_marg η t.1 z.2.1 t.2)
    (packSmotH z.1 z.2.2) (smotNewtonDirH C V W r η z.1 z.2.1 z.2.2)
    hc (smotNewtonSlopeH_nonneg C V W r hη z.1 z.2.1 z.2.2) hβ
  let g : SmotDualTuple ι κ δ → ℝ := fun d ↦ smotDual C V W r c_marg η d.1 d.2.1 d.2.2
  change g z ≤ g (smotNewtonStepH C V W r c_marg η armijoC armijoBeta z)
  rw [smotNewtonStepH_def]; simpa only [g, unpackSmotH_packSmotH] using hle

/-- Strict dual ascent across `smotNewtonStepH` whenever `smotDualGradH ≠ 0`. -/
theorem smotDual_lt_smotNewtonStepH_of_ne_zero [DecidableEq (SmotHCons ι δ)] [Nonempty κ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ)
    {η armijoC armijoBeta : ℝ} (hη : 0 < η) (hc0 : 0 < armijoC) (hc1 : armijoC < 1)
    (hβ0 : 0 < armijoBeta) (hβ1 : armijoBeta < 1) {z : SmotDualTuple ι κ δ}
    (hh : smotDualGradH C V W r η z.1 z.2.1 z.2.2 ≠ 0) :
    smotDual C V W r c_marg η z.1 z.2.1 z.2.2 <
      let z' := smotNewtonStepH C V W r c_marg η armijoC armijoBeta z
      smotDual C V W r c_marg η z'.1 z'.2.1 z'.2.2 := by
  have hsl := (smotNewtonSlopeH_pos_iff C V W r hη z.1 z.2.1 z.2.2).mpr hh
  have hd := hasDerivAt_smotDual_h_line C V W r c_marg hη.ne' z.1 z.2.1 z.2.2
    (smotNewtonDirH C V W r η z.1 z.2.1 z.2.2)
  rw [← smotNewtonSlopeH_def] at hd
  have hlt := lt_apply_armijoConcaveStep_of_pos
    (f := fun h' : SmotHCons ι δ → ℝ ↦
      let t := unpackSmotH h'; smotDual C V W r c_marg η t.1 z.2.1 t.2)
    hd hsl hc0 hc1 hβ0 hβ1
  let g : SmotDualTuple ι κ δ → ℝ := fun d ↦ smotDual C V W r c_marg η d.1 d.2.1 d.2.2
  change g z < g (smotNewtonStepH C V W r c_marg η armijoC armijoBeta z)
  rw [smotNewtonStepH_def]; simpa only [g, unpackSmotH_packSmotH] using hlt

/-- Monotonicity of `smotDual` across a single outer step of Algorithm 3 (`alg: Sinkhorn SMOT`). -/
theorem smotDual_le_smotSinkhornOuterStep [DecidableEq (SmotHCons ι δ)] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) {c_marg : κ → ℝ}
    (hc_pos : ∀ j, 0 < c_marg j) {η armijoC armijoBeta : ℝ} (hη : 0 < η) (hc : 0 ≤ armijoC)
    (hβ : 0 ≤ armijoBeta) (N_h : ℕ) (z : SmotDualTuple ι κ δ) :
    smotDual C V W r c_marg η z.1 z.2.1 z.2.2 ≤
      let z' := smotSinkhornOuterStep C V W r c_marg η armijoC armijoBeta N_h z
      smotDual C V W r c_marg η z'.1 z'.2.1 z'.2.2 := by
  let g : SmotDualTuple ι κ δ → ℝ := fun d ↦ smotDual C V W r c_marg η d.1 d.2.1 d.2.2
  change g z ≤ g (smotSinkhornOuterStep C V W r c_marg η armijoC armijoBeta N_h z)
  rw [smotSinkhornOuterStep_def]
  have hy : g z ≤ g (z.1, smotColScaleY C V η z.1 z.2.1 z.2.2 c_marg, z.2.2) :=
    isMaxOn_iff.mp (isMaxOn_smotDual_smotColScaleY C V W r hc_pos hη z.1 z.2.1 z.2.2) z.2.1
      (mem_univ _)
  exact hy.trans (iterate_mono_of_le_smot g (smotNewtonStepH C V W r c_marg η armijoC armijoBeta)
    (fun w ↦ smotDual_le_smotNewtonStepH C V W r c_marg hη hc hβ w) N_h _)

/-- Monotonicity of `smotDual` along `N` iterations of Algorithm 3 (`smotSinkhornIter`). -/
theorem smotDual_le_smotSinkhornIter [DecidableEq (SmotHCons ι δ)] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) {c_marg : κ → ℝ}
    (hc_pos : ∀ j, 0 < c_marg j) {η armijoC armijoBeta : ℝ} (hη : 0 < η) (hc : 0 ≤ armijoC)
    (hβ : 0 ≤ armijoBeta) (N N_h : ℕ) (z₀ : SmotDualTuple ι κ δ) :
    smotDual C V W r c_marg η z₀.1 z₀.2.1 z₀.2.2 ≤
      let z' := smotSinkhornIter C V W r c_marg η armijoC armijoBeta N N_h z₀
      smotDual C V W r c_marg η z'.1 z'.2.1 z'.2.2 := by
  let g : SmotDualTuple ι κ δ → ℝ := fun d ↦ smotDual C V W r c_marg η d.1 d.2.1 d.2.2
  change g z₀ ≤ g (smotSinkhornIter C V W r c_marg η armijoC armijoBeta N N_h z₀)
  rw [smotSinkhornIter_def]
  exact iterate_mono_of_le_smot g (smotSinkhornOuterStep C V W r c_marg η armijoC armijoBeta N_h)
    (fun w ↦ smotDual_le_smotSinkhornOuterStep C V W r hc_pos hη hc hβ N_h w) N z₀

private lemma eq_zero_of_isMaxOn_smotY (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c_marg : κ → ℝ) {η : ℝ} (hη : η ≠ 0) (x : ι → ℝ) (y : κ → ℝ)
    (A : Matrix ι δ ℝ)
    (hmax : IsMaxOn (fun y'' ↦ smotDual C V W r c_marg η x y'' A) univ y) :
    smotDualGradY C V c_marg η x y A = 0 ∧ smotColScaleY C V η x y A c_marg = y := by
  have hgy : smotDualGradY C V c_marg η x y A = 0 := by
    ext j; classical
    let ej : κ → ℝ := Pi.single j 1
    have hd := hasDerivAt_smotDual_line C V W r c_marg hη x 0 y ej A 0
    simp only [smul_zero, add_zero, dotProduct_zero, matrixDot_zero_right] at hd
    have hloc : IsLocalMax (fun t : ℝ ↦ smotDual C V W r c_marg η x (y + t • ej) A) 0 :=
      Eventually.of_forall fun t ↦ by
        simpa only [zero_smul, add_zero] using isMaxOn_iff.mp hmax (y + t • ej) (mem_univ _)
    simpa [ej] using hloc.hasDerivAt_eq_zero hd
  refine ⟨hgy, ?_⟩
  ext j; have hj := congrFun hgy j
  simp only [smotDualGradY_apply, Pi.zero_apply, sub_eq_zero] at hj
  rw [smotColScaleY_apply, hj, sub_self, zero_div, add_zero]

/-- Strict dual ascent of `smotSinkhornOuterStep` whenever `1 ≤ N_h` and `smotDualGrad ≠ 0`. -/
theorem smotDual_lt_smotSinkhornOuterStep_of_grad_ne_zero [DecidableEq (SmotHCons ι δ)]
    [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) {c_marg : κ → ℝ} (hc_pos : ∀ j, 0 < c_marg j) {η armijoC armijoBeta : ℝ}
    (hη : 0 < η) (hc0 : 0 < armijoC) (hc1 : armijoC < 1) (hβ0 : 0 < armijoBeta)
    (hβ1 : armijoBeta < 1) {N_h : ℕ} (hNh : 1 ≤ N_h) {z : SmotDualTuple ι κ δ}
    (hgrad : smotDualGrad C V W r c_marg η z.1 z.2.1 z.2.2 ≠ 0) :
    smotDual C V W r c_marg η z.1 z.2.1 z.2.2 <
      let z' := smotSinkhornOuterStep C V W r c_marg η armijoC armijoBeta N_h z
      smotDual C V W r c_marg η z'.1 z'.2.1 z'.2.2 := by
  let g : SmotDualTuple ι κ δ → ℝ := fun d ↦ smotDual C V W r c_marg η d.1 d.2.1 d.2.2
  change g z < g (smotSinkhornOuterStep C V W r c_marg η armijoC armijoBeta N_h z)
  rw [smotSinkhornOuterStep_def]
  set y' := smotColScaleY C V η z.1 z.2.1 z.2.2 c_marg
  set z₁ : SmotDualTuple ι κ δ := (z.1, y', z.2.2)
  change g z < g ((smotNewtonStepH C V W r c_marg η armijoC armijoBeta)^[N_h] z₁)
  have hymax := isMaxOn_smotDual_smotColScaleY C V W r hc_pos hη z.1 z.2.1 z.2.2
  have hle₁ : g z ≤ g z₁ := isMaxOn_iff.mp hymax z.2.1 (mem_univ _)
  by_cases hlt₁ : g z < g z₁
  · exact hlt₁.trans_le (iterate_mono_of_le_smot g
      (smotNewtonStepH C V W r c_marg η armijoC armijoBeta)
      (fun w ↦ smotDual_le_smotNewtonStepH C V W r c_marg hη hc0.le hβ0.le w) N_h z₁)
  · have heq₁ := le_antisymm hle₁ (not_lt.mp hlt₁)
    have hmax_z : IsMaxOn (fun y'' ↦ smotDual C V W r c_marg η z.1 y'' z.2.2) univ z.2.1 :=
      isMaxOn_iff.mpr fun y'' hy'' ↦ (isMaxOn_iff.mp hymax y'' hy'').trans_eq heq₁.symm
    obtain ⟨hgy, hy_eq⟩ := eq_zero_of_isMaxOn_smotY C V W r c_marg hη.ne' z.1 z.2.1 z.2.2 hmax_z
    have hz₁ : z₁ = z := by rcases z with ⟨_, _, _⟩; simpa [z₁, y'] using hy_eq
    have hgH : smotDualGradH C V W r η z.1 z.2.1 z.2.2 ≠ 0 := by
      intro hh0; apply hgrad
      have hunp := congrArg unpackSmotH hh0
      rw [smotDualGradH_def, unpackSmotH_packSmotH, unpackSmotH_zero] at hunp
      have hgx := congrArg Prod.fst hunp
      have hgA := congrArg Prod.snd hunp
      rw [smotDualGrad_def, hgy]
      exact Prod.ext hgx (Prod.ext rfl hgA)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hNh
    rw [hz₁, Function.iterate_succ_apply]
    exact (smotDual_lt_smotNewtonStepH_of_ne_zero C V W r c_marg hη hc0 hc1 hβ0 hβ1 hgH).trans_le
      (iterate_mono_of_le_smot g (smotNewtonStepH C V W r c_marg η armijoC armijoBeta)
        (fun w ↦ smotDual_le_smotNewtonStepH C V W r c_marg hη hc0.le hβ0.le w) k _)

/-- Fixed-value characterization of global dual optimality for `smotSinkhornOuterStep`. -/
theorem smotDual_eq_smotSinkhornOuterStep_iff_isMaxOn [DecidableEq (SmotHCons ι δ)] [Nonempty ι]
    [Nonempty κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ)
    {c_marg : κ → ℝ} (hc_pos : ∀ j, 0 < c_marg j) {η armijoC armijoBeta : ℝ} (hη : 0 < η)
    (hc0 : 0 < armijoC) (hc1 : armijoC < 1) (hβ0 : 0 < armijoBeta) (hβ1 : armijoBeta < 1)
    {N_h : ℕ} (hNh : 1 ≤ N_h) (z : SmotDualTuple ι κ δ) :
    (let z' := smotSinkhornOuterStep C V W r c_marg η armijoC armijoBeta N_h z
     smotDual C V W r c_marg η z'.1 z'.2.1 z'.2.2) = smotDual C V W r c_marg η z.1 z.2.1 z.2.2 ↔
      IsMaxOn (fun d : SmotDualTuple ι κ δ ↦ smotDual C V W r c_marg η d.1 d.2.1 d.2.2) univ
        z := by
  let g : SmotDualTuple ι κ δ → ℝ := fun d ↦ smotDual C V W r c_marg η d.1 d.2.1 d.2.2
  change g (smotSinkhornOuterStep C V W r c_marg η armijoC armijoBeta N_h z) = g z ↔
    IsMaxOn g univ z
  refine ⟨fun heq ↦ ?_, fun hmax ↦ le_antisymm (isMaxOn_iff.mp hmax _ (mem_univ _))
    (smotDual_le_smotSinkhornOuterStep C V W r hc_pos hη hc0.le hβ0.le N_h z)⟩
  rcases z with ⟨x, y, A⟩
  rw [isMaxOn_smotDual_iff_grad_eq_zero C V W r c_marg hη x y A]
  by_contra hgrad
  have hlt := smotDual_lt_smotSinkhornOuterStep_of_grad_ne_zero C V W r hc_pos hη hc0 hc1 hβ0 hβ1
    hNh (z := (x, y, A)) hgrad
  exact hlt.ne heq.symm

end SmotSinkhornAlgorithm

/-! ### 2. Asymptotic SMOT Dual Hessian Sparsity & `ℓ₁` Perturbation Stability -/
section SmotHessianStability

/-- **Asymptotic Approximate Sparsity of `∇² g` Near `P^\star_\eta`** (Section 5 lines 551–556):
whenever `P = smotGibbsPlan C V η x y A` satisfies `‖P - P^\star_\eta‖₁ ≤ δ_P` and `η ≥ 1 / Δ`,
`smotDualHessian C V η x y A` is `(λ_H, δ_H)`-sparse with `λ_H = O(1 / n)` and
`δ_H = 2 η K_V (δ_P + 6 R₁ exp(-η Δ))`. -/
theorem isApproxSparse_smotDualHessian_of_near_opt {ι δ : Type*} [Fintype ι] [Fintype δ]
    (C : Matrix ι ι ℝ) (r c : ι → ℝ) (V W : Matrix ι δ ℝ) (hr_sum : ∑ i, r i = 1)
    (huniq : ∃! PStar, PStar ∈ smotFeasible r c V W ∧
      IsMinOn (matrixDot C) (smotFeasible r c V W) PStar) :
    let n : ℕ := Fintype.card ι; let d : ℕ := Fintype.card δ
    let K_V : ℝ := 1 + (d : ℝ) * matrixLInfNorm V
    let R₁ : ℝ := smotSlackL1Bound ι δ V W
    ∃ Δ > 0, ∀ {η : ℝ}, 1 / Δ ≤ η →
      ∀ (x y : ι → ℝ) (A : Matrix ι δ ℝ) {δ_P : ℝ},
        matrixL1Norm (smotGibbsPlan C V η x y A - smotEntropicOptPlan C r c V W η) ≤ δ_P →
        IsApproxSparse (smotDualHessian C V η x y A)
          (((6 + 8 * (d : ℝ) + 3 * (d : ℝ) ^ 2) * (n : ℝ)) /
            ((2 * (n : ℝ) + (n : ℝ) * (d : ℝ)) ^ 2))
          (2 * η * K_V * (δ_P + 6 * R₁ * Real.exp (-η * Δ))) := by
  intro n d K_V R₁
  have hι : Nonempty ι := by
    by_contra hne; have hEmpty : IsEmpty ι := not_nonempty_iff.mp hne; simp at hr_sum
  have hspec := Classical.choose_spec huniq; let PStar := Classical.choose huniq
  have hPStar_nnz : PStar.nnz ≤ 2 * n - 1 + n * d := by
    have h1 := smot_unique_opt_nnz_le hspec.1.1 hspec.1.2 (fun Q hQ hQmin ↦ hspec.2 Q ⟨hQ, hQmin⟩)
    dsimp only [PStar, n, d]; omega
  let ρ : ℝ := (2 * (n : ℝ) - 1 + (n : ℝ) * (d : ℝ)) / ((n : ℝ) ^ 2)
  have h2n : 1 ≤ 2 * n := by have := Fintype.card_pos (α := ι); omega
  have hcast : ((2 * n - 1 + n * d : ℕ) : ℝ) = 2 * (n : ℝ) - 1 + (n : ℝ) * (d : ℝ) := by
    push_cast [h2n]; ring
  have hPStar_sp : matrixSparsity PStar ≤ ρ := by
    rw [matrixSparsity_def, ← sq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hle : (PStar.nnz : ℝ) ≤ ((2 * n - 1 + n * d : ℕ) : ℝ) := by exact_mod_cast hPStar_nnz
    linarith
  obtain ⟨Δ, hΔ, hconv⟩ := smot_exp_convergence C r c V W hr_sum huniq
  refine ⟨Δ, hΔ, fun {η} hη_lb x y A {δ_P} hnear ↦ ?_⟩
  have hη_pos : 0 < η := lt_of_lt_of_le (div_pos zero_lt_one hΔ) hη_lb
  let P := smotGibbsPlan C V η x y A
  refine isApproxSparse_iff.mpr ⟨sparsifySmotHessian C V η x y A ρ, ?_, ?_⟩
  · have hceil : (Nat.ceil (ρ * (n * n : ℝ)) : ℝ) ≤ 2 * (n : ℝ) - 1 + (n : ℝ) * (d : ℝ) := by
      have hn_ne : (n : ℝ) ^ 2 ≠ 0 := by positivity
      have hρ_eq : ρ * ((n : ℝ) * (n : ℝ)) = ((2 * n - 1 + n * d : ℕ) : ℝ) := by
        dsimp only [ρ]; rw [← sq, div_mul_cancel₀ _ hn_ne, hcast]
      rw [hρ_eq, Nat.ceil_natCast, hcast]
    have hnnz : ((sparsifyPlan P ρ).nnz : ℝ) ≤ 2 * (n : ℝ) - 1 + (n : ℝ) * (d : ℝ) :=
      (Nat.cast_le.mpr (sparsifyPlan_nnz_le P ρ)).trans (by simpa [n] using hceil)
    refine (sparsifySmotHessian_sparsity_le C V η x y A ρ).trans ?_
    have hden : ((n : ℝ) + (n : ℝ) + (n : ℝ) * (d : ℝ)) ^ 2 =
        (2 * (n : ℝ) + (n : ℝ) * (d : ℝ)) ^ 2 := by ring
    rw [hden]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hdk : 0 ≤ 1 + (d : ℝ) := by positivity
    nlinarith
  · have htri : matrixL1Norm (P - PStar) ≤ δ_P + 6 * R₁ * Real.exp (-η * Δ) := by
      have hsplit : P - PStar =
          (P - smotEntropicOptPlan C r c V W η) + (smotEntropicOptPlan C r c V W η - PStar) := by
        abel
      rw [hsplit]
      exact (matrixL1Norm_add_le _ _).trans (add_le_add hnear (hconv η hη_lb))
    have hK_nn : 0 ≤ K_V := by
      have := matrixLInfNorm_nonneg V; dsimp only [K_V]; positivity
    calc matrixL1Norm (smotDualHessian C V η x y A - sparsifySmotHessian C V η x y A ρ)
        ≤ 2 * |η| * K_V * matrixL1Norm (P - sparsifyPlan P ρ) :=
          matrixL1Norm_smotDualHessian_sub_sparsifySmotHessian_le C V η x y A ρ
      _ = 2 * η * K_V * matrixL1Norm (P - sparsifyPlan P ρ) := by rw [abs_of_pos hη_pos]
      _ ≤ 2 * η * K_V * matrixL1Norm (P - PStar) :=
          mul_le_mul_of_nonneg_left (matrixL1Norm_sub_sparsifyPlan_le P PStar hPStar_sp)
            (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left htri (by positivity)

variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

/-- Exact Hessian recovery: when `[Nonempty ι] [Nonempty κ]` and `1 ≤ ρ`,
`sparsifySmotHessian C V η x y A ρ = smotDualHessian C V η x y A`. -/
theorem sparsifySmotHessian_eq_of_one_le [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) {ρ : ℝ}
    (hρ : 1 ≤ ρ) :
    sparsifySmotHessian C V η x y A ρ = smotDualHessian C V η x y A := by
  ext r₁ r₂
  have hsp : sparsifyPlan (smotGibbsPlan C V η x y A) ρ = smotGibbsPlan C V η x y A :=
    sparsifyPlan_eq_self_of_one_le _ hρ
  rcases r₁ with i₁ | j₁ | ⟨i₁, k₁⟩ <;> rcases r₂ with i₂ | j₂ | ⟨i₂, k₂⟩
  all_goals first
    | (rw [sparsifySmotHessian_xy_apply, hsp, smotDualHessian_xy_apply])
    | (rw [sparsifySmotHessian_yx_apply, hsp, smotDualHessian_yx_apply])
    | (rw [sparsifySmotHessian_yA_apply, hsp, smotDualHessian_yA_apply])
    | (rw [sparsifySmotHessian_Ay_apply, hsp, smotDualHessian_Ay_apply])
    | (rw [sparsifySmotHessian_def]; rfl)

/-- Exact gauge-fixed SMOT Hessian recovery when `[Nonempty ι]`, `[Nonempty κ]`, and `1 ≤ ρ`. -/
theorem sparsifySmotGaugeHessian_eq_of_one_le [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (η : ℝ) (j₀ : κ) (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) {ρ : ℝ}
    (hρ : 1 ≤ ρ) :
    sparsifySmotGaugeHessian C V η j₀ x y A ρ = smotGaugeHessian C V η j₀ x y A := by
  rw [sparsifySmotGaugeHessian_def, smotGaugeHessian_def,
    sparsifySmotHessian_eq_of_one_le C V η x y A hρ]

/-- Nonzero count monotonicity
`(sparsifySmotGaugeHessian ...).nnz ≤ (sparsifySmotHessian ...).nnz`. -/
theorem sparsifySmotGaugeHessian_nnz_le (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (j₀ : κ)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) (ρ : ℝ) :
    (sparsifySmotGaugeHessian C V η j₀ x y A ρ).nnz ≤
      (sparsifySmotHessian C V η x y A ρ).nnz := by
  rw [Matrix.nnz_def, Matrix.nnz_def]
  let f : SmotConsNoY₀ ι κ δ j₀ × SmotConsNoY₀ ι κ δ j₀ → SmotCons ι κ δ × SmotCons ι κ δ :=
    Prod.map (smotGaugeEmb j₀) (smotGaugeEmb j₀)
  have hf : Function.Injective f := (smotGaugeEmb_injective j₀).prodMap (smotGaugeEmb_injective j₀)
  have hsub : f '' (sparsifySmotGaugeHessian C V η j₀ x y A ρ).supportPattern ⊆
      (sparsifySmotHessian C V η x y A ρ).supportPattern := by
    rintro _ ⟨⟨g₁, g₂⟩, hg, rfl⟩
    simpa only [Matrix.mem_supportPattern_iff, sparsifySmotGaugeHessian_apply, f,
      Prod.map_apply] using hg
  rw [← Set.ncard_image_of_injective _ hf]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma sum_smotCons_eq_y₀_add_gauge' [DecidableEq κ] (j₀ : κ) (f : SmotCons ι κ δ → ℝ) :
    ∑ row : SmotCons ι κ δ, f row =
      f (Sum.inr (Sum.inl j₀)) + ∑ g : SmotConsNoY₀ ι κ δ j₀, f (smotGaugeEmb j₀ g) := by
  have hκ : ∑ j : κ, f (Sum.inr (Sum.inl j)) =
      f (Sum.inr (Sum.inl j₀)) + ∑ j : {j : κ // j ≠ j₀}, f (Sum.inr (Sum.inl j.1)) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j : κ ↦ f (Sum.inr (Sum.inl j)))
        (Finset.mem_univ j₀),
      Finset.sum_subtype (p := fun j ↦ j ≠ j₀) (Finset.univ.erase j₀)
        (fun _ ↦ by simp [Finset.mem_erase])]
  simp only [Fintype.sum_sum_type, smotGaugeEmb_inl, smotGaugeEmb_inr_inl,
    smotGaugeEmb_inr_inr, hκ]; ring

/-- Entrywise $\ell_1$-perturbation bound between `-smotGaugeHessian` and
`-sparsifySmotGaugeHessian`. -/
theorem matrixL1Norm_smotGaugeHessian_sub_sparsifySmotGaugeHessian_le [DecidableEq κ]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (η : ℝ) (j₀ : κ) (x : ι → ℝ) (y : κ → ℝ)
    (A : Matrix ι δ ℝ) (ρ : ℝ) :
    matrixL1Norm ((-smotGaugeHessian C V η j₀ x y A) -
        (-sparsifySmotGaugeHessian C V η j₀ x y A ρ)) ≤
      2 * |η| * (1 + (Fintype.card δ : ℝ) * matrixLInfNorm V) *
        matrixL1Norm (smotGibbsPlan C V η x y A - sparsifyPlan (smotGibbsPlan C V η x y A) ρ) := by
  classical
  have hsub : matrixL1Norm ((-smotGaugeHessian C V η j₀ x y A) -
      (-sparsifySmotGaugeHessian C V η j₀ x y A ρ)) ≤
      matrixL1Norm (smotDualHessian C V η x y A - sparsifySmotHessian C V η x y A ρ) := by
    rw [matrixL1Norm_def, matrixL1Norm_def, sum_smotCons_eq_y₀_add_gauge' j₀]
    have hnn1 : 0 ≤ ∑ r₂ : SmotCons ι κ δ,
        |(smotDualHessian C V η x y A - sparsifySmotHessian C V η x y A ρ)
          (Sum.inr (Sum.inl j₀)) r₂| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine le_add_of_nonneg_of_le hnn1 (Finset.sum_le_sum fun g₁ _ ↦ ?_)
    rw [sum_smotCons_eq_y₀_add_gauge' j₀]
    refine le_add_of_nonneg_of_le (abs_nonneg _) (Finset.sum_le_sum fun g₂ _ ↦ le_of_eq ?_)
    simp only [Matrix.sub_apply, Matrix.neg_apply, smotGaugeHessian_apply,
      sparsifySmotGaugeHessian_apply]
    rw [show -smotDualHessian C V η x y A (smotGaugeEmb j₀ g₁) (smotGaugeEmb j₀ g₂) -
        -sparsifySmotHessian C V η x y A ρ (smotGaugeEmb j₀ g₁) (smotGaugeEmb j₀ g₂) =
        -(smotDualHessian C V η x y A (smotGaugeEmb j₀ g₁) (smotGaugeEmb j₀ g₂) -
          sparsifySmotHessian C V η x y A ρ (smotGaugeEmb j₀ g₁) (smotGaugeEmb j₀ g₂)) by ring,
      abs_neg]
  exact hsub.trans (matrixL1Norm_smotDualHessian_sub_sparsifySmotHessian_le C V η x y A ρ)

/-- Perturbation-threshold corollary for `-sparsifySmotGaugeHessian` via Weyl's bound. -/
theorem posDef_neg_sparsifySmotGaugeHessian_of_err_lt [DecidableEq κ] [Nonempty ι]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) {η : ℝ} (hη : 0 < η) (j₀ : κ)
    [DecidableEq (SmotConsNoY₀ ι κ δ j₀)] (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) (ρ : ℝ)
    (herr : (Fintype.card (SmotConsNoY₀ ι κ δ j₀) : ℝ) *
        (2 * η * (1 + (Fintype.card δ : ℝ) * matrixLInfNorm V) *
          matrixL1Norm (smotGibbsPlan C V η x y A -
            sparsifyPlan (smotGibbsPlan C V η x y A) ρ)) <
        (posDef_neg_smotGaugeHessian C V hη j₀ x y A).isHermitian.minEigenvalue) :
    (-sparsifySmotGaugeHessian C V η j₀ x y A ρ).PosDef := by
  have hB : (-sparsifySmotGaugeHessian C V η j₀ x y A ρ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (sparsifySmotGaugeHessian_symmetric C V η j₀ x y A ρ).neg
  have hbound := matrixL1Norm_smotGaugeHessian_sub_sparsifySmotGaugeHessian_le C V η j₀ x y A ρ
  rw [abs_of_pos hη] at hbound
  exact posDef_of_posDef_and_matrixL1Norm_sub_lt (posDef_neg_smotGaugeHessian C V hη j₀ x y A) hB
    ((mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)).trans_lt herr)

/-- Reference-plan perturbation corollary: when `matrixSparsity PStar ≤ ρ` and
`‖P - PStar‖₁` is within the spectral margin of `-smotGaugeHessian`,
`-sparsifySmotGaugeHessian` is positive definite. -/
theorem posDef_neg_sparsifySmotGaugeHessian_of_near_sparsePlan [DecidableEq κ] [Nonempty ι]
    [Nonempty κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) {η : ℝ} (hη : 0 < η) (j₀ : κ)
    [DecidableEq (SmotConsNoY₀ ι κ δ j₀)] (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) (ρ : ℝ)
    {PStar : Matrix ι κ ℝ} (hsp : matrixSparsity PStar ≤ ρ)
    (herr : (Fintype.card (SmotConsNoY₀ ι κ δ j₀) : ℝ) *
        (2 * η * (1 + (Fintype.card δ : ℝ) * matrixLInfNorm V) *
          matrixL1Norm (smotGibbsPlan C V η x y A - PStar)) <
        (posDef_neg_smotGaugeHessian C V hη j₀ x y A).isHermitian.minEigenvalue) :
    (-sparsifySmotGaugeHessian C V η j₀ x y A ρ).PosDef := by
  have hK : 0 ≤ 1 + (Fintype.card δ : ℝ) * matrixLInfNorm V := by
    have := matrixLInfNorm_nonneg V; positivity
  have hplan := matrixL1Norm_sub_sparsifyPlan_le (smotGibbsPlan C V η x y A) PStar hsp
  exact posDef_neg_sparsifySmotGaugeHessian_of_err_lt C V hη j₀ x y A ρ
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hplan (by positivity))
      (Nat.cast_nonneg _)).trans_lt herr)

end SmotHessianStability

/-! ### 3. Algorithm 4 (`alg: SNS augmented SMOT`, Section 5 lines 558–577) -/
section SmotSparseNewtonAlgorithm
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]

/-- Gauge-reduced SMOT gradient equivalence under balanced marginals `∑ r = ∑ c`:
the gauge-restricted gradient vanishes iff the full gradient `smotDualGrad` vanishes. -/
theorem smotGaugeGrad_eq_zero_iff (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    {r : ι → ℝ} {c_marg : κ → ℝ} (hmass : ∑ i, r i = ∑ j, c_marg j) (η : ℝ) (j₀ : κ)
    (x : ι → ℝ) (y : κ → ℝ) (A : Matrix ι δ ℝ) :
    (packSmotDual (smotDualGrad C V W r c_marg η x y A) ∘ smotGaugeEmb j₀ = 0) ↔
      smotDualGrad C V W r c_marg η x y A = 0 := by
  classical
  constructor
  · intro h0
    have hdot := dotProduct_shiftNullVec_smotDualGrad C V W r c_marg η x y A
    rw [hmass, sub_self, dotProduct, sum_smotCons_eq_y₀_add_gauge' j₀] at hdot
    have hsum0 : ∑ g : SmotConsNoY₀ ι κ δ j₀,
        packSmotDual smotShiftNullVec (smotGaugeEmb j₀ g) *
          packSmotDual (smotDualGrad C V W r c_marg η x y A) (smotGaugeEmb j₀ g) = 0 :=
      Finset.sum_eq_zero fun g _ ↦ by
        have hg := congrFun h0 g; simp only [Function.comp_apply, Pi.zero_apply] at hg
        rw [hg, mul_zero]
    rw [hsum0, add_zero, packSmotDual_inr_inl, smotShiftNullVec_snd_fst_apply, neg_one_mul,
      neg_eq_zero] at hdot
    have hpack : packSmotDual (smotDualGrad C V W r c_marg η x y A) = 0 := by
      ext row; rcases row with i | j | p
      · simpa using congrFun h0 (Sum.inl i)
      · by_cases hj : j = j₀
        · subst hj; exact hdot
        · simpa using congrFun h0 (Sum.inr (Sum.inl ⟨j, hj⟩))
      · simpa using congrFun h0 (Sum.inr (Sum.inr p))
    have hu := congrArg unpackSmotDual hpack
    rw [unpackSmotDual_packSmotDual] at hu
    simpa only [← packSmotDual_zero, unpackSmotDual_packSmotDual] using hu
  · intro h0; rw [h0, packSmotDual_zero]; rfl

/-- Sparse Newton search direction in Algorithm 4 (`alg: SNS augmented SMOT`, line 570), solving
the gauge-fixed system `(-sparsifySmotGaugeHessian)⁻¹ *ᵥ g₀` and extending by `Δy_{j₀} = 0`. -/
def smotSparseNewtonDir [DecidableEq κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c_marg : κ → ℝ) (η : ℝ) (j₀ : κ) [DecidableEq (SmotConsNoY₀ ι κ δ j₀)]
    (ρ : ℝ) (z : SmotDualTuple ι κ δ) : SmotDualTuple ι κ δ :=
  let g₀ := packSmotDual (smotDualGrad C V W r c_marg η z.1 z.2.1 z.2.2) ∘ smotGaugeEmb j₀
  unpackSmotDual (smotExtendFromGauge j₀
    (-(sparsifySmotGaugeHessian C V η j₀ z.1 z.2.1 z.2.2 ρ)⁻¹ *ᵥ g₀))

theorem smotSparseNewtonDir_def [DecidableEq κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (η : ℝ) (j₀ : κ)
    [DecidableEq (SmotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) (z : SmotDualTuple ι κ δ) :
    smotSparseNewtonDir C V W r c_marg η j₀ ρ z =
      let g₀ := packSmotDual (smotDualGrad C V W r c_marg η z.1 z.2.1 z.2.2) ∘ smotGaugeEmb j₀
      unpackSmotDual (smotExtendFromGauge j₀
        (-(sparsifySmotGaugeHessian C V η j₀ z.1 z.2.1 z.2.2 ρ)⁻¹ *ᵥ g₀)) := by rfl

/-- Directional slope `∇g(z) ⬝ᵥ Δz` of the SMOT sparse Newton search direction. -/
def smotSparseNewtonSlope [DecidableEq κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (η : ℝ) (j₀ : κ)
    [DecidableEq (SmotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) (z : SmotDualTuple ι κ δ) : ℝ :=
  packSmotDual (smotDualGrad C V W r c_marg η z.1 z.2.1 z.2.2) ⬝ᵥ
    packSmotDual (smotSparseNewtonDir C V W r c_marg η j₀ ρ z)

theorem smotSparseNewtonSlope_def [DecidableEq κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (η : ℝ) (j₀ : κ)
    [DecidableEq (SmotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) (z : SmotDualTuple ι κ δ) :
    smotSparseNewtonSlope C V W r c_marg η j₀ ρ z =
      packSmotDual (smotDualGrad C V W r c_marg η z.1 z.2.1 z.2.2) ⬝ᵥ
        packSmotDual (smotSparseNewtonDir C V W r c_marg η j₀ ρ z) := by rfl

/-- Gauge-reduced representation of `smotSparseNewtonSlope`:
`smotSparseNewtonSlope = g₀ ⬝ᵥ (-sparsifySmotGaugeHessian)⁻¹ *ᵥ g₀`. -/
theorem smotSparseNewtonSlope_eq_gauge [DecidableEq κ] [Nonempty ι] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) {η : ℝ} (hη : 0 < η)
    (j₀ : κ) [DecidableEq (SmotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) (z : SmotDualTuple ι κ δ) :
    let g₀ := packSmotDual (smotDualGrad C V W r c_marg η z.1 z.2.1 z.2.2) ∘ smotGaugeEmb j₀
    smotSparseNewtonSlope C V W r c_marg η j₀ ρ z =
      g₀ ⬝ᵥ (-sparsifySmotGaugeHessian C V η j₀ z.1 z.2.1 z.2.2 ρ)⁻¹ *ᵥ g₀ := by
  intro g₀
  have hpd := posDef_neg_sparsifySmotGaugeHessian C V hη j₀ z.1 z.2.1 z.2.2 ρ
  rw [smotSparseNewtonSlope_def, smotSparseNewtonDir_def, packSmotDual_unpackSmotDual, dotProduct,
    sum_smotCons_eq_y₀_add_gauge' j₀, smotExtendFromGauge_y₀, mul_zero, zero_add]
  simp only [smotExtendFromGauge_smotGaugeEmb, neg_inv_eq_inv_neg_smot hpd]; rfl

/-- Single sparse Newton backtracking step (`alg: SNS augmented SMOT`, lines 569–572). -/
def smotSparseNewtonStep [DecidableEq κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    (r : ι → ℝ) (c_marg : κ → ℝ) (η armijoC armijoBeta : ℝ) (j₀ : κ)
    [DecidableEq (SmotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) (z : SmotDualTuple ι κ δ) :
    SmotDualTuple ι κ δ :=
  let Δz := smotSparseNewtonDir C V W r c_marg η j₀ ρ z
  let slope := smotSparseNewtonSlope C V W r c_marg η j₀ ρ z
  let obj : SmotDualTuple ι κ δ → ℝ := fun d ↦ smotDual C V W r c_marg η d.1 d.2.1 d.2.2
  z + armijoConcaveStep obj z Δz slope armijoC armijoBeta • Δz

theorem smotSparseNewtonStep_def [DecidableEq κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) (η armijoC armijoBeta : ℝ) (j₀ : κ)
    [DecidableEq (SmotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) (z : SmotDualTuple ι κ δ) :
    smotSparseNewtonStep C V W r c_marg η armijoC armijoBeta j₀ ρ z =
      let Δz := smotSparseNewtonDir C V W r c_marg η j₀ ρ z
      let slope := smotSparseNewtonSlope C V W r c_marg η j₀ ρ z
      let obj : SmotDualTuple ι κ δ → ℝ := fun d ↦ smotDual C V W r c_marg η d.1 d.2.1 d.2.2
      z + armijoConcaveStep obj z Δz slope armijoC armijoBeta • Δz := by rfl

/-- Full Sinkhorn-Newton-Sparse (SNS) algorithm for entropic SMOT
(`\label{alg: SNS augmented SMOT}`, lines 558–577): `N₁` outer iterations of Algorithm 3 (`N_h`
inner Newton steps) followed by `N₂` sparse Newton iterations at density threshold `ρ`. -/
def smotSnsIter [DecidableEq κ] [DecidableEq (SmotHCons ι δ)] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ)
    (η armijoC armijoBeta : ℝ) (j₀ : κ) [DecidableEq (SmotConsNoY₀ ι κ δ j₀)] (ρ : ℝ)
    (N₁ N₂ N_h : ℕ) (z₀ : SmotDualTuple ι κ δ) : SmotDualTuple ι κ δ :=
  (smotSparseNewtonStep C V W r c_marg η armijoC armijoBeta j₀ ρ)^[N₂]
    (smotSinkhornIter C V W r c_marg η armijoC armijoBeta N₁ N_h z₀)

theorem smotSnsIter_def [DecidableEq κ] [DecidableEq (SmotHCons ι δ)] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ)
    (η armijoC armijoBeta : ℝ) (j₀ : κ) [DecidableEq (SmotConsNoY₀ ι κ δ j₀)] (ρ : ℝ)
    (N₁ N₂ N_h : ℕ) (z₀ : SmotDualTuple ι κ δ) :
    smotSnsIter C V W r c_marg η armijoC armijoBeta j₀ ρ N₁ N₂ N_h z₀ =
      (smotSparseNewtonStep C V W r c_marg η armijoC armijoBeta j₀ ρ)^[N₂]
        (smotSinkhornIter C V W r c_marg η armijoC armijoBeta N₁ N_h z₀) := by rfl

/-- **Exact Full-Newton Recovery at `1 ≤ ρ`**: under balanced marginals `∑ r = ∑ c`,
`smotSparseNewtonDir` solves the full unreduced SMOT Newton system `∇² g *ᵥ Δz = -∇ g`. -/
theorem smotDualHessian_mulVec_smotSparseNewtonDir_of_one_le [DecidableEq κ] [Nonempty ι]
    [Nonempty κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) {r : ι → ℝ}
    {c_marg : κ → ℝ} (hmass : ∑ i, r i = ∑ j, c_marg j) {η : ℝ} (hη : 0 < η) (j₀ : κ)
    [DecidableEq (SmotConsNoY₀ ι κ δ j₀)] {ρ : ℝ} (hρ : 1 ≤ ρ) (z : SmotDualTuple ι κ δ) :
    smotDualHessian C V η z.1 z.2.1 z.2.2 *ᵥ
        packSmotDual (smotSparseNewtonDir C V W r c_marg η j₀ ρ z) =
      -packSmotDual (smotDualGrad C V W r c_marg η z.1 z.2.1 z.2.2) := by
  rw [smotSparseNewtonDir_def, packSmotDual_unpackSmotDual,
    sparsifySmotGaugeHessian_eq_of_one_le C V η j₀ z.1 z.2.1 z.2.2 hρ,
    Matrix.neg_mulVec, ← Matrix.mulVec_neg]
  exact exists_smotDualHessian_mulVec_eq_neg_grad C V W hmass hη j₀ z.1 z.2.1 z.2.2

/-- Unconditional nonnegativity of `smotSparseNewtonSlope` for all `ρ : ℝ` when `[Nonempty ι]`
and `0 < η`. -/
theorem smotSparseNewtonSlope_nonneg [DecidableEq κ] [Nonempty ι] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) {η : ℝ} (hη : 0 < η)
    (j₀ : κ) [DecidableEq (SmotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) (z : SmotDualTuple ι κ δ) :
    0 ≤ smotSparseNewtonSlope C V W r c_marg η j₀ ρ z := by
  rw [smotSparseNewtonSlope_eq_gauge C V W r c_marg hη j₀ ρ z]
  exact posDef_inv_dotProduct_nonneg
    (posDef_neg_sparsifySmotGaugeHessian C V hη j₀ z.1 z.2.1 z.2.2 ρ) _

/-- Strict positivity `0 < smotSparseNewtonSlope ↔ smotDualGrad ≠ 0` under balanced marginals
`∑ r = ∑ c` for all `ρ : ℝ`. -/
theorem smotSparseNewtonSlope_pos_iff [DecidableEq κ] [Nonempty ι] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) {r : ι → ℝ} {c_marg : κ → ℝ}
    (hmass : ∑ i, r i = ∑ j, c_marg j) {η : ℝ} (hη : 0 < η) (j₀ : κ)
    [DecidableEq (SmotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) (z : SmotDualTuple ι κ δ) :
    0 < smotSparseNewtonSlope C V W r c_marg η j₀ ρ z ↔
      smotDualGrad C V W r c_marg η z.1 z.2.1 z.2.2 ≠ 0 := by
  rw [smotSparseNewtonSlope_eq_gauge C V W r c_marg hη j₀ ρ z,
    posDef_inv_dotProduct_pos (posDef_neg_sparsifySmotGaugeHessian C V hη j₀ z.1 z.2.1 z.2.2 ρ),
    not_iff_not]
  exact smotGaugeGrad_eq_zero_iff C V W hmass η j₀ z.1 z.2.1 z.2.2

private lemma hasDerivAt_smotDual_tuple_line (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ) {η : ℝ} (hη : η ≠ 0)
    (z d : SmotDualTuple ι κ δ) :
    HasDerivAt
      (fun t : ℝ ↦ let q := z + t • d; smotDual C V W r c_marg η q.1 q.2.1 q.2.2)
      (packSmotDual (smotDualGrad C V W r c_marg η z.1 z.2.1 z.2.2) ⬝ᵥ packSmotDual d) 0 := by
  have hd := hasDerivAt_smotDual_line C V W r c_marg hη z.1 d.1 z.2.1 d.2.1 z.2.2 d.2.2
  have hdot : smotDualGradX C V r η z.1 z.2.1 z.2.2 ⬝ᵥ d.1 +
      smotDualGradY C V c_marg η z.1 z.2.1 z.2.2 ⬝ᵥ d.2.1 +
      matrixDot (smotDualGradA C V W η z.1 z.2.1 z.2.2) d.2.2 =
      packSmotDual (smotDualGrad C V W r c_marg η z.1 z.2.1 z.2.2) ⬝ᵥ packSmotDual d := by
    symm
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
      smotDualGrad_def]
    simp [dotProduct, matrixDot_def, add_assoc]
  rwa [hdot] at hd

/-- Unconditional dual monotonicity across `smotSparseNewtonStep` for all `ρ : ℝ`. -/
theorem smotDual_le_smotSparseNewtonStep [DecidableEq κ] [Nonempty ι] (C : Matrix ι κ ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ) (c_marg : κ → ℝ)
    {η armijoC armijoBeta : ℝ} (hη : 0 < η) (hc : 0 ≤ armijoC) (hβ : 0 ≤ armijoBeta) (j₀ : κ)
    [DecidableEq (SmotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) (z : SmotDualTuple ι κ δ) :
    smotDual C V W r c_marg η z.1 z.2.1 z.2.2 ≤
      let z' := smotSparseNewtonStep C V W r c_marg η armijoC armijoBeta j₀ ρ z
      smotDual C V W r c_marg η z'.1 z'.2.1 z'.2.2 := by
  let g : SmotDualTuple ι κ δ → ℝ := fun d ↦ smotDual C V W r c_marg η d.1 d.2.1 d.2.2
  change g z ≤ g (smotSparseNewtonStep C V W r c_marg η armijoC armijoBeta j₀ ρ z)
  rw [smotSparseNewtonStep_def]
  exact le_apply_armijoConcaveStep g z _ hc
    (smotSparseNewtonSlope_nonneg C V W r c_marg hη j₀ ρ z) hβ

/-- Unconditional dual monotonicity across the full SMOT SNS pipeline `smotSnsIter`. -/
theorem smotDual_le_smotSnsIter [DecidableEq κ] [DecidableEq (SmotHCons ι δ)] [Nonempty ι]
    [Nonempty κ] (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (r : ι → ℝ)
    {c_marg : κ → ℝ} (hc_pos : ∀ j, 0 < c_marg j) {η armijoC armijoBeta : ℝ} (hη : 0 < η)
    (hc : 0 ≤ armijoC) (hβ : 0 ≤ armijoBeta) (j₀ : κ) [DecidableEq (SmotConsNoY₀ ι κ δ j₀)]
    (ρ : ℝ) (N₁ N₂ N_h : ℕ) (z₀ : SmotDualTuple ι κ δ) :
    smotDual C V W r c_marg η z₀.1 z₀.2.1 z₀.2.2 ≤
      let z' := smotSnsIter C V W r c_marg η armijoC armijoBeta j₀ ρ N₁ N₂ N_h z₀
      smotDual C V W r c_marg η z'.1 z'.2.1 z'.2.2 := by
  let g : SmotDualTuple ι κ δ → ℝ := fun d ↦ smotDual C V W r c_marg η d.1 d.2.1 d.2.2
  change g z₀ ≤ g (smotSnsIter C V W r c_marg η armijoC armijoBeta j₀ ρ N₁ N₂ N_h z₀)
  rw [smotSnsIter_def]
  exact (smotDual_le_smotSinkhornIter C V W r hc_pos hη hc hβ N₁ N_h z₀).trans
    (iterate_mono_of_le_smot g (smotSparseNewtonStep C V W r c_marg η armijoC armijoBeta j₀ ρ)
      (fun w ↦ smotDual_le_smotSparseNewtonStep C V W r c_marg hη hc hβ j₀ ρ w) N₂ _)

/-- Unconditional strict dual ascent across `smotSparseNewtonStep` for all `ρ : ℝ` whenever
`∑ r = ∑ c` and `smotDualGrad ≠ 0`. -/
theorem smotDual_lt_smotSparseNewtonStep_of_grad_ne_zero [DecidableEq κ] [Nonempty ι]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) {r : ι → ℝ} {c_marg : κ → ℝ}
    (hmass : ∑ i, r i = ∑ j, c_marg j) {η armijoC armijoBeta : ℝ} (hη : 0 < η)
    (hc0 : 0 < armijoC) (hc1 : armijoC < 1) (hβ0 : 0 < armijoBeta) (hβ1 : armijoBeta < 1)
    (j₀ : κ) [DecidableEq (SmotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) {z : SmotDualTuple ι κ δ}
    (hgrad : smotDualGrad C V W r c_marg η z.1 z.2.1 z.2.2 ≠ 0) :
    smotDual C V W r c_marg η z.1 z.2.1 z.2.2 <
      let z' := smotSparseNewtonStep C V W r c_marg η armijoC armijoBeta j₀ ρ z
      smotDual C V W r c_marg η z'.1 z'.2.1 z'.2.2 := by
  let g : SmotDualTuple ι κ δ → ℝ := fun d ↦ smotDual C V W r c_marg η d.1 d.2.1 d.2.2
  change g z < g (smotSparseNewtonStep C V W r c_marg η armijoC armijoBeta j₀ ρ z)
  rw [smotSparseNewtonStep_def]
  have hsl := (smotSparseNewtonSlope_pos_iff C V W hmass hη j₀ ρ z).mpr hgrad
  have hd := hasDerivAt_smotDual_tuple_line C V W r c_marg hη.ne' z
    (smotSparseNewtonDir C V W r c_marg η j₀ ρ z)
  rw [← smotSparseNewtonSlope_def] at hd
  exact lt_apply_armijoConcaveStep_of_pos (f := g) hd hsl hc0 hc1 hβ0 hβ1

/-- Fixed-value characterization of global dual optimality for `smotSparseNewtonStep`
(all `ρ : ℝ`). -/
theorem smotDual_eq_smotSparseNewtonStep_iff_isMaxOn [DecidableEq κ] [Nonempty ι]
    (C : Matrix ι κ ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) {r : ι → ℝ} {c_marg : κ → ℝ}
    (hmass : ∑ i, r i = ∑ j, c_marg j) {η armijoC armijoBeta : ℝ} (hη : 0 < η)
    (hc0 : 0 < armijoC) (hc1 : armijoC < 1) (hβ0 : 0 < armijoBeta) (hβ1 : armijoBeta < 1)
    (j₀ : κ) [DecidableEq (SmotConsNoY₀ ι κ δ j₀)] (ρ : ℝ) (z : SmotDualTuple ι κ δ) :
    (let z' := smotSparseNewtonStep C V W r c_marg η armijoC armijoBeta j₀ ρ z
     smotDual C V W r c_marg η z'.1 z'.2.1 z'.2.2) = smotDual C V W r c_marg η z.1 z.2.1 z.2.2 ↔
      IsMaxOn (fun d : SmotDualTuple ι κ δ ↦ smotDual C V W r c_marg η d.1 d.2.1 d.2.2) univ
        z := by
  let g : SmotDualTuple ι κ δ → ℝ := fun d ↦ smotDual C V W r c_marg η d.1 d.2.1 d.2.2
  change g (smotSparseNewtonStep C V W r c_marg η armijoC armijoBeta j₀ ρ z) = g z ↔
    IsMaxOn g univ z
  refine ⟨fun heq ↦ ?_, fun hmax ↦ le_antisymm (isMaxOn_iff.mp hmax _ (mem_univ _))
    (smotDual_le_smotSparseNewtonStep C V W r c_marg hη hc0.le hβ0.le j₀ ρ z)⟩
  rcases z with ⟨x, y, A⟩
  rw [isMaxOn_smotDual_iff_grad_eq_zero C V W r c_marg hη x y A]
  by_contra hgrad
  have hlt := smotDual_lt_smotSparseNewtonStep_of_grad_ne_zero C V W hmass hη hc0 hc1 hβ0 hβ1
    j₀ ρ (z := (x, y, A)) hgrad
  exact hlt.ne heq.symm

end SmotSparseNewtonAlgorithm

/-! ### 4. Joint Non-Vacuity Witness on `Fin 2` -/
section Witness

/-- **Joint Non-Vacuity Witness on `Fin 2`**: verifies nonzero gradient at `z₀ = (1, 0, 0)`,
strict dual ascent of Algorithm 3 (`smotSinkhornOuterStep`), genuine sparse truncation
`sparsifyPlan P (3 / 4) ≠ P` with positive-definite `-sparsifySmotGaugeHessian`, strict dual
ascent of Algorithm 4 (`smotSparseNewtonStep`), full-Newton recovery at `ρ = 1`, and asymptotic
`(λ_H, δ_H)` approximate sparsity of `smotDualHessian` at the entropic optimizer. -/
theorem smotAlgorithms_fin_two_witness :
    let r : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then 0 else 1
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then -1 / 8 else 1 / 4
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let η : ℝ := 1; let armijoC : ℝ := 1 / 4; let armijoBeta : ℝ := 1 / 2
    let z₀ : SmotDualTuple (Fin 2) (Fin 2) (Fin 1) := (fun _ ↦ 1, 0, 0)
    let j₀ : Fin 2 := 0
    smotDualGrad C V W r c η z₀.1 z₀.2.1 z₀.2.2 ≠ 0 ∧
      (let z₁ := smotSinkhornOuterStep C V W r c η armijoC armijoBeta 1 z₀
       smotDual C V W r c η z₀.1 z₀.2.1 z₀.2.2 < smotDual C V W r c η z₁.1 z₁.2.1 z₁.2.2) ∧
      sparsifyPlan (smotGibbsPlan C V η z₀.1 z₀.2.1 z₀.2.2) (3 / 4) ≠
        smotGibbsPlan C V η z₀.1 z₀.2.1 z₀.2.2 ∧
      (-sparsifySmotGaugeHessian C V η j₀ z₀.1 z₀.2.1 z₀.2.2 (3 / 4)).PosDef ∧
      (let z₂ := smotSparseNewtonStep C V W r c η armijoC armijoBeta j₀ (3 / 4) z₀
       smotDual C V W r c η z₀.1 z₀.2.1 z₀.2.2 < smotDual C V W r c η z₂.1 z₂.2.1 z₂.2.2) ∧
      smotDualHessian C V η z₀.1 z₀.2.1 z₀.2.2 *ᵥ
          packSmotDual (smotSparseNewtonDir C V W r c η j₀ 1 z₀) =
        -packSmotDual (smotDualGrad C V W r c η z₀.1 z₀.2.1 z₀.2.2) ∧
      (∃ Δ > 0, ∀ {η' : ℝ}, 1 / Δ ≤ η' →
        ∃ xStar yStar AStar,
          smotGibbsPlan C V η' xStar yStar AStar = smotEntropicOptPlan C r c V W η' ∧
          IsApproxSparse (smotDualHessian C V η' xStar yStar AStar) (17 / 18)
            (2 * η' * 2 * (6 * (5 / 2) * Real.exp (-η' * Δ)))) := by
  intro r c V W C η armijoC armijoBeta z₀ j₀
  have hc_pos : ∀ j : Fin 2, 0 < c j := fun j ↦ by fin_cases j <;> norm_num [c]
  have hmass : ∑ i : Fin 2, r i = ∑ j : Fin 2, c j := by simp [r, c, Fin.sum_univ_two]
  have hr_sum : ∑ i : Fin 2, r i = 1 := by simp [r, Fin.sum_univ_two]; norm_num
  have hgrad : smotDualGrad C V W r c η z₀.1 z₀.2.1 z₀.2.2 ≠ 0 := by
    intro h0
    have hx0 := congrFun (congrArg Prod.fst h0) (0 : Fin 2)
    rw [smotDualGrad_fst, smotDualGradX_apply] at hx0
    dsimp only [z₀] at hx0
    have hpos : 0 < smotGibbsPlan C V η (fun _ ↦ 1) 0 0 0 1 :=
      smotGibbsPlan_pos C V η _ _ _ _ _
    have h00 : smotGibbsPlan C V η (fun _ ↦ 1) 0 0 0 0 = 1 := by
      simp [smotGibbsPlan_apply, C, η]
    rw [Fin.sum_univ_two, h00] at hx0
    simp only [r, Matrix.cons_val_zero, Prod.fst_zero, Pi.zero_apply] at hx0
    linarith
  have hsp_ne : sparsifyPlan (smotGibbsPlan C V η z₀.1 z₀.2.1 z₀.2.2) (3 / 4) ≠
      smotGibbsPlan C V η z₀.1 z₀.2.1 z₀.2.2 := by
    intro heq
    have hnnz_le : (smotGibbsPlan C V η z₀.1 z₀.2.1 z₀.2.2).nnz ≤ 3 := by
      rw [← heq]
      refine (sparsifyPlan_nnz_le _ (3 / 4)).trans ?_
      have hceil : Nat.ceil ((3 / 4 : ℝ) * (Fintype.card (Fin 2) * Fintype.card (Fin 2) : ℝ)) =
          3 := by norm_num
      exact hceil.le
    have hnnz_eq : (smotGibbsPlan C V η z₀.1 z₀.2.1 z₀.2.2).nnz = 4 := by
      rw [Matrix.nnz_def]
      have huniv : (smotGibbsPlan C V η z₀.1 z₀.2.1 z₀.2.2).supportPattern = Set.univ := by
        ext ⟨i, j⟩
        simp only [Matrix.mem_supportPattern_iff, Set.mem_univ, iff_true]
        exact (smotGibbsPlan_pos C V η z₀.1 z₀.2.1 z₀.2.2 i j).ne'
      rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card]; simp
    omega
  obtain ⟨_, hsf, _, huniq, _, _, hR1, hdual, _, _, _⟩ := smotConvergence_fin_two_witness
  have hKV : 1 + (1 : ℝ) * matrixLInfNorm V = 2 := by
    have hVinf : matrixLInfNorm V = 1 := by
      refine le_antisymm ?_ (by simpa [V] using abs_apply_le_matrixLInfNorm V 1 0)
      rw [matrixLInfNorm_def]; split_ifs with h
      · refine Finset.sup'_le _ _ fun p _ ↦ ?_
        rcases p with ⟨j, k⟩; fin_cases j <;> fin_cases k <;> simp [V]
      · exact absurd Finset.univ_nonempty h
    rw [hVinf]; norm_num
  obtain ⟨Δ, hΔ, hsparse⟩ := isApproxSparse_smotDualHessian_of_near_opt C r c V W hr_sum huniq
  simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one] at hsparse
  rw [hKV, hR1] at hsparse
  refine ⟨hgrad,
    smotDual_lt_smotSinkhornOuterStep_of_grad_ne_zero C V W r hc_pos (by norm_num [η])
      (by norm_num [armijoC]) (by norm_num [armijoC]) (by norm_num [armijoBeta])
      (by norm_num [armijoBeta]) le_rfl hgrad,
    hsp_ne,
    posDef_neg_sparsifySmotGaugeHessian C V (by norm_num [η]) j₀ z₀.1 z₀.2.1 z₀.2.2 (3 / 4),
    smotDual_lt_smotSparseNewtonStep_of_grad_ne_zero C V W hmass (by norm_num [η])
      (by norm_num [armijoC]) (by norm_num [armijoC]) (by norm_num [armijoBeta])
      (by norm_num [armijoBeta]) j₀ (3 / 4) hgrad,
    smotDualHessian_mulVec_smotSparseNewtonDir_of_one_le C V W hmass (by norm_num [η]) j₀
      le_rfl z₀,
    ⟨Δ, hΔ, fun {η'} hη'_lb ↦ ?_⟩⟩
  have hη'_pos : 0 < η' := lt_of_lt_of_le (div_pos zero_lt_one hΔ) hη'_lb
  obtain ⟨xStar, yStar, AStar, _, hplan⟩ := hdual hη'_pos
  have h0 : matrixL1Norm (smotGibbsPlan C V η' xStar yStar AStar -
      smotEntropicOptPlan C r c V W η') ≤ 0 := by
    rw [show smotGibbsPlan C V η' xStar yStar AStar = smotEntropicOptPlan C r c V W η' from hplan,
      sub_self, matrixL1Norm_zero]
  have hs := hsparse hη'_lb xStar yStar AStar h0
  refine ⟨xStar, yStar, AStar, hplan, ?_⟩
  norm_num at hs ⊢; exact hs

end Witness
end Papers.arxiv_2508_17641
end
