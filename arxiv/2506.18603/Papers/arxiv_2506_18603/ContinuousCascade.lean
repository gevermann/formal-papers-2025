module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Smirnov, "Darboux formulae for
   linear hyperbolic equations in discrete case", arXiv:2506.18603 (v1),
   https://arxiv.org/abs/2506.18603. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18603.Continuous
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.Analysis.ODE.DysonSeries

import all Papers.arxiv_2506_18603.Continuous

/-!
# Continuous Laplace Cascades, Linear ODE Infrastructure, and Theorem 1

This module formalizes Section 2 (`\label{nnn,ooo,ppp}`, lines 171–197) of Sergey V. Smirnov,
*"Darboux formulae for linear hyperbolic equations in discrete case"* (`arXiv:2506.18603v1`),
along with the smoothness, antiderivative, and linear ordinary differential equation infrastructure
used in Section 3, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_18603.IsSmooth1`, `Papers.arxiv_2506_18603.IsSmooth2`,
  `Papers.arxiv_2506_18603.ContinuousHyperbolicOp.IsSmooth`,
  `Papers.arxiv_2506_18603.antiDerivX`, `Papers.arxiv_2506_18603.antiDerivY`: smoothness
  predicates and explicit antiderivative operators on `ℝ → ℝ` and `ℝ → ℝ → ℝ`.
* `Papers.arxiv_2506_18603.nthOrderODE_fundamentalSystem`,
  `Papers.arxiv_2506_18603.nthOrderODE_solve_inhomog`: fundamental solution systems and
  inhomogeneous smooth solvers for linear scalar ODEs via `TauCeti.dysonSeriesLeft`.
* `Papers.arxiv_2506_18603.contCascadePos`, `Papers.arxiv_2506_18603.contCascadeNeg`,
  `Papers.arxiv_2506_18603.isSolution_contCascadePos`,
  `Papers.arxiv_2506_18603.isSolution_contCascadeNeg_fwd`,
  `Papers.arxiv_2506_18603.contCascadeInvPos_contCascadePos`,
  `Papers.arxiv_2506_18603.contCascadeInvNeg_contCascadeNeg`,
  `Papers.arxiv_2506_18603.theorem1_pos_iff`, `Papers.arxiv_2506_18603.theorem1_neg_iff`:
  forward/inverse Laplace cascades and full bidirectional Theorem 1 characterizations.

## Source correspondence

* Section 2, Theorem 1 (`\label{nnn}`, lines 171–197):
  `contCascadePos`, `contCascadeNeg`, `isSolution_contCascadePos`, `isSolution_contCascadeNeg_fwd`,
  `contCascadeInvPos_contCascadePos`, `contCascadeInvNeg_contCascadeNeg`,
  `isSolution_iff_factorizedSolH_of_hInv_eq_zero`,
  `isSolution_iff_factorizedSolK_of_kInv_eq_zero`, `theorem1_pos_iff`, `theorem1_neg_iff`.
-/

public section

namespace Papers.arxiv_2506_18603

open Matrix

/-! ### Smoothness, Antiderivatives, and Linear ODE Infrastructure -/

/-- Smoothness (`C^∞`) for a single-variable function `f : ℝ → ℝ`. -/
def IsSmooth1 (f : ℝ → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) f

/-- Characterization of `IsSmooth1`. -/
@[simp, grind =] theorem isSmooth1_iff (f : ℝ → ℝ) :
    IsSmooth1 f ↔ ContDiff ℝ (⊤ : ℕ∞) f := Iff.rfl

/-- Smoothness (`C^∞`) for a two-variable function `f : ℝ → ℝ → ℝ`. -/
def IsSmooth2 (f : ℝ → ℝ → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)

/-- Characterization of `IsSmooth2`. -/
@[simp, grind =] theorem isSmooth2_iff (f : ℝ → ℝ → ℝ) :
    IsSmooth2 f ↔ ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f) := Iff.rfl

/-- Smoothness (`C^∞`) of all coefficient functions of a `ContinuousHyperbolicOp`. -/
def ContinuousHyperbolicOp.IsSmooth (L : ContinuousHyperbolicOp) : Prop :=
  IsSmooth2 L.a ∧ IsSmooth2 L.b ∧ IsSmooth2 L.c

/-- Characterization of `ContinuousHyperbolicOp.IsSmooth`. -/
@[simp, grind =] theorem ContinuousHyperbolicOp.isSmooth_iff (L : ContinuousHyperbolicOp) :
    L.IsSmooth ↔ IsSmooth2 L.a ∧ IsSmooth2 L.b ∧ IsSmooth2 L.c := Iff.rfl

/-- Definite antiderivative in the first variable `∫ t in 0..x, f t y`. -/
noncomputable def antiDerivX (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, f t y

/-- Definitional unfolding of `antiDerivX`. -/
@[simp, grind =] theorem antiDerivX_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    antiDerivX f x y = ∫ t in (0 : ℝ)..x, f t y := by rfl

/-- Definite antiderivative in the second variable `∫ τ in 0..y, f x τ`. -/
noncomputable def antiDerivY (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := ∫ τ in 0..y, f x τ

/-- Definitional unfolding of `antiDerivY`. -/
@[simp, grind =] theorem antiDerivY_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    antiDerivY f x y = ∫ τ in 0..y, f x τ := by rfl

/-- Coordinate swap `(x, y) ↦ f y x` on two-variable real functions. -/
def swapXY (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun x y ↦ f y x

/-- Definitional unfolding of `swapXY`. -/
@[simp, grind =] theorem swapXY_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    swapXY f x y = f y x := by rfl

private noncomputable def ContinuousHyperbolicOp.swapXY (L : ContinuousHyperbolicOp) :
    ContinuousHyperbolicOp where
  a := Papers.arxiv_2506_18603.swapXY L.b
  b := Papers.arxiv_2506_18603.swapXY L.a
  c := Papers.arxiv_2506_18603.swapXY L.c

/-- Coordinate swap preserves two-variable `C^∞` smoothness. -/
theorem isSmooth2_swapXY {f : ℝ → ℝ → ℝ} (hf : IsSmooth2 f) : IsSmooth2 (swapXY f) :=
  hf.comp (contDiff_snd.prodMk contDiff_fst)

private lemma isSmooth2_of_swapXY {f : ℝ → ℝ → ℝ} (hf : IsSmooth2 (swapXY f)) : IsSmooth2 f :=
  hf.comp (contDiff_snd.prodMk contDiff_fst)

private lemma op_isSmooth_swapXY {L : ContinuousHyperbolicOp} (hL : L.IsSmooth) :
    L.swapXY.IsSmooth :=
  ⟨isSmooth2_swapXY hL.2.1, isSmooth2_swapXY hL.1, isSmooth2_swapXY hL.2.2⟩

private lemma op_isSmooth_of_swapXY {L : ContinuousHyperbolicOp} (hL : L.swapXY.IsSmooth) :
    L.IsSmooth :=
  ⟨isSmooth2_of_swapXY hL.2.1, isSmooth2_of_swapXY hL.1, isSmooth2_of_swapXY hL.2.2⟩

private lemma hInv_swapXY (L : ContinuousHyperbolicOp) (x y : ℝ) :
    L.swapXY.hInv x y = L.kInv y x := by
  rw [ContinuousHyperbolicOp.hInv_def, ContinuousHyperbolicOp.kInv_def,
    partialY_def, partialX_def]
  change L.c y x - L.b y x * L.a y x - deriv (fun x' ↦ L.a x' x) y = _; ring

private lemma forwardDarbouxOp_swapXY (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    L.swapXY.forwardDarbouxOp (swapXY ψ) x y = L.backwardDarbouxOp ψ y x := by
  rw [ContinuousHyperbolicOp.forwardDarbouxOp_def, ContinuousHyperbolicOp.backwardDarbouxOp_def,
    partialX_def, partialY_def]
  dsimp only [ContinuousHyperbolicOp.swapXY, swapXY]

private lemma backwardDarbouxOp_swapXY (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    L.swapXY.backwardDarbouxOp (swapXY ψ) x y = L.forwardDarbouxOp ψ y x := by
  rw [ContinuousHyperbolicOp.backwardDarbouxOp_def, ContinuousHyperbolicOp.forwardDarbouxOp_def,
    partialY_def, partialX_def]
  rfl

private lemma forwardDarbouxInvOp_swapXY (L : ContinuousHyperbolicOp) (φ : ℝ → ℝ → ℝ) (x y : ℝ) :
    L.swapXY.forwardDarbouxInvOp (swapXY φ) x y = L.backwardDarbouxInvOp φ y x := by
  rw [ContinuousHyperbolicOp.forwardDarbouxInvOp_def,
    ContinuousHyperbolicOp.backwardDarbouxInvOp_def, backwardDarbouxOp_swapXY, hInv_swapXY]

private lemma laplaceForward_swapXY (L : ContinuousHyperbolicOp) :
    L.swapXY.laplaceForward = L.laplaceBackward.swapXY := by
  ext x y
  · rfl
  · change L.a y x - partialX (fun x' y' ↦ L.swapXY.hInv x' y') x y / L.swapXY.hInv x y =
      L.a y x - partialY L.kInv y x / L.kInv y x
    simp only [partialX_def, partialY_def, hInv_swapXY]
  · change L.swapXY.hInv x y + L.b y x *
        (L.a y x - partialX (fun x' y' ↦ L.swapXY.hInv x' y') x y / L.swapXY.hInv x y) +
        partialX (swapXY L.b) x y =
      L.kInv y x + (L.a y x - partialY L.kInv y x / L.kInv y x) * L.b y x + partialY L.b y x
    simp only [partialX_def, partialY_def, hInv_swapXY, swapXY]; ring

private lemma laplaceSeriesPos_swapXY (L : ContinuousHyperbolicOp) :
    ∀ n, L.swapXY.laplaceSeriesPos n = (L.laplaceSeriesNeg n).swapXY
  | 0 => rfl
  | n + 1 => by
    rw [← L.swapXY.laplaceForward_laplaceSeriesPos n, laplaceForward_swapXY,
      ← L.laplaceBackward_laplaceSeriesNeg n]
    exact laplaceSeriesPos_swapXY L.laplaceBackward n

/-- Iterated derivatives of a `C^∞` single-variable function are `C^∞`. -/
theorem isSmooth1_iteratedDeriv {f : ℝ → ℝ} (hf : IsSmooth1 f) :
    ∀ k : ℕ, IsSmooth1 (deriv^[k] f)
  | 0 => hf
  | k + 1 => by
    rw [Function.iterate_succ_apply', isSmooth1_iff]
    exact ((contDiff_infty_iff_deriv (𝕜 := ℝ)).mp (isSmooth1_iteratedDeriv hf k)).2

/-- Pointwise derivative `HasDerivAt` for iterated derivatives of a `C^∞` function. -/
theorem hasDerivAt_iterDeriv {f : ℝ → ℝ} (hf : IsSmooth1 f) (k : ℕ) (x : ℝ) :
    HasDerivAt (deriv^[k] f) (deriv^[k + 1] f x) x := by
  simpa only [Function.iterate_succ_apply'] using
    ((isSmooth1_iteratedDeriv hf k).differentiable (by simp) x).hasDerivAt

/-- Fixing the second coordinate of a `C^∞` two-variable function yields a `C^∞` function. -/
theorem isSmooth2_sliceX {f : ℝ → ℝ → ℝ} (hf : IsSmooth2 f) (y : ℝ) :
    IsSmooth1 (fun x ↦ f x y) := hf.comp (contDiff_id.prodMk contDiff_const)

/-- Fixing the first coordinate of a `C^∞` two-variable function yields a `C^∞` function. -/
theorem isSmooth2_sliceY {f : ℝ → ℝ → ℝ} (hf : IsSmooth2 f) (x : ℝ) : IsSmooth1 (f x) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma partialX_eq_fderiv {f : ℝ → ℝ → ℝ} (hf : IsSmooth2 f) (x y : ℝ) :
    partialX f x y = fderiv ℝ (Function.uncurry f) (x, y) (1, 0) := by
  rw [partialX_def]
  change deriv ((Function.uncurry f) ∘ fun x' ↦ (x', y)) x = _
  exact (HasFDerivAt.comp_hasDerivAt x ((hf.differentiable (by simp) (x, y)).hasFDerivAt)
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv

private lemma partialY_eq_fderiv {f : ℝ → ℝ → ℝ} (hf : IsSmooth2 f) (x y : ℝ) :
    partialY f x y = fderiv ℝ (Function.uncurry f) (x, y) (0, 1) := by
  rw [partialY_def]
  change deriv ((Function.uncurry f) ∘ Prod.mk x) y = _
  exact (HasFDerivAt.comp_hasDerivAt y ((hf.differentiable (by simp) (x, y)).hasFDerivAt)
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).deriv

/-- Partial derivative `partialX` preserves two-variable `C^∞` smoothness. -/
theorem isSmooth2_partialX {f : ℝ → ℝ → ℝ} (hf : IsSmooth2 f) : IsSmooth2 (partialX f) := by
  rw [isSmooth2_iff, show Function.uncurry (partialX f) = fun p ↦
    fderiv ℝ (Function.uncurry f) p (1, 0) from funext fun ⟨x, y⟩ ↦ partialX_eq_fderiv hf x y]
  exact (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

/-- Partial derivative `partialY` preserves two-variable `C^∞` smoothness. -/
theorem isSmooth2_partialY {f : ℝ → ℝ → ℝ} (hf : IsSmooth2 f) : IsSmooth2 (partialY f) :=
  isSmooth2_of_swapXY (isSmooth2_partialX (isSmooth2_swapXY hf))

/-- Symmetry of mixed partial derivatives `∂_y ∂_x f = ∂_x ∂_y f` for `C^∞` functions. -/
theorem isSmooth2_partialYX_eq {f : ℝ → ℝ → ℝ} (hf : IsSmooth2 f) (x y : ℝ) :
    partialYX f x y = partialXY f x y := by
  have hd2 := ((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable
    (by simp) (x, y)).hasFDerivAt
  have hxy : partialXY f x y = fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (1, 0) (0, 1) := by
    rw [partialXY_def]; change deriv (fun x' ↦ partialY f x' y) x = _
    rw [show (fun x' ↦ partialY f x' y) = fun x' ↦ fderiv ℝ (Function.uncurry f) (x', y) (0, 1)
      from funext fun x' ↦ partialY_eq_fderiv hf x' y]
    simpa [Function.comp_def] using
      ((hd2.clm_apply (hasFDerivAt_const (0, 1) (x, y))).comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv
  have hyx : partialYX f x y = fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y) (0, 1) (1, 0) := by
    rw [partialYX_def]; change deriv (fun y' ↦ partialX f x y') y = _
    rw [show (fun y' ↦ partialX f x y') = fun y' ↦ fderiv ℝ (Function.uncurry f) (x, y') (1, 0)
      from funext fun y' ↦ partialX_eq_fderiv hf x y']
    simpa [Function.comp_def] using
      ((hd2.clm_apply (hasFDerivAt_const (1, 0) (x, y))).comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).deriv
  have hf' : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f) := hf
  rw [hyx, hxy, (hf'.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)]

/-- Definite antiderivative `antiDerivX` preserves two-variable `C^∞` smoothness. -/
theorem isSmooth2_antiDerivX {f : ℝ → ℝ → ℝ} (hf : IsSmooth2 f) :
    IsSmooth2 (antiDerivX f) := by
  rw [isSmooth2_iff, show Function.uncurry (antiDerivX f) =
      fun p : ℝ × ℝ ↦ p.1 * ∫ u in (0 : ℝ)..1, Function.uncurry f (u * p.1, p.2) from
    funext fun ⟨x, y⟩ ↦ by simpa [antiDerivX_def, smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := (1 : ℝ))
        (fun t ↦ f t y) x).symm]
  exact contDiff_fst.mul <| (hf.comp ((contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk
    (contDiff_snd.comp contDiff_fst))).parametric_intervalIntegral

/-- Definite antiderivative `antiDerivY` preserves two-variable `C^∞` smoothness. -/
theorem isSmooth2_antiDerivY {f : ℝ → ℝ → ℝ} (hf : IsSmooth2 f) :
    IsSmooth2 (antiDerivY f) :=
  isSmooth2_of_swapXY (isSmooth2_antiDerivX (isSmooth2_swapXY hf))

private lemma isSmooth2_det {N : ℕ} {M : ℝ → ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j, IsSmooth2 (fun x y ↦ M x y i j)) : IsSmooth2 (fun x y ↦ (M x y).det) := by
  rw [isSmooth2_iff, show Function.uncurry (fun x y ↦ (M x y).det) = fun p : ℝ × ℝ ↦
      ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) *
        ∏ i : Fin N, Function.uncurry (fun x y ↦ M x y (σ i) i) p from
    funext fun ⟨x, y⟩ ↦ by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ hM (σ i) i)

/-- Adjugate entries of a matrix family with `C^∞` entries are `C^∞`. -/
theorem isSmooth2_adjugate {N : ℕ} {M : ℝ → ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j, IsSmooth2 (fun x y ↦ M x y i j)) (i j : Fin N) :
    IsSmooth2 (fun x y ↦ (M x y).adjugate i j) := by
  rw [show (fun x y ↦ (M x y).adjugate i j) = fun x y ↦ ((M x y).updateRow j (Pi.single i 1)).det
    from funext fun x ↦ funext fun y ↦ Matrix.adjugate_apply _ _ _]
  refine isSmooth2_det fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simp only [Matrix.updateRow_ne hr]; exact hM r c

/-- The Laplace invariant `L.hInv` of a smooth hyperbolic operator is `C^∞`. -/
theorem isSmooth2_hInv {L : ContinuousHyperbolicOp} (hL : L.IsSmooth) : IsSmooth2 L.hInv := by
  rw [show L.hInv = fun x y ↦ L.c x y - L.a x y * L.b x y - partialY L.b x y from
    funext fun x ↦ funext fun y ↦ L.hInv_def x y]
  exact (hL.2.2.sub (hL.1.mul hL.2.1)).sub (isSmooth2_partialY hL.2.1)

/-- The Laplace invariant `L.kInv` of a smooth hyperbolic operator is `C^∞`. -/
theorem isSmooth2_kInv {L : ContinuousHyperbolicOp} (hL : L.IsSmooth) : IsSmooth2 L.kInv :=
  isSmooth2_of_swapXY <| by
    rw [show swapXY L.kInv = L.swapXY.hInv from
      funext fun x ↦ funext fun y ↦ (hInv_swapXY L x y).symm]
    exact isSmooth2_hInv (op_isSmooth_swapXY hL)

/-- The forward Darboux operator `L.forwardDarbouxOp` preserves `C^∞` smoothness. -/
theorem isSmooth2_forwardDarbouxOp {L : ContinuousHyperbolicOp} {ψ : ℝ → ℝ → ℝ}
    (hL : L.IsSmooth) (hψ : IsSmooth2 ψ) : IsSmooth2 (L.forwardDarbouxOp ψ) := by
  rw [show L.forwardDarbouxOp ψ = fun x y ↦ partialX ψ x y + L.b x y * ψ x y from
    funext fun x ↦ funext fun y ↦ L.forwardDarbouxOp_def ψ x y]
  exact (isSmooth2_partialX hψ).add (hL.2.1.mul hψ)

/-- The backward Darboux operator `L.backwardDarbouxOp` preserves `C^∞` smoothness. -/
theorem isSmooth2_backwardDarbouxOp {L : ContinuousHyperbolicOp} {ψ : ℝ → ℝ → ℝ}
    (hL : L.IsSmooth) (hψ : IsSmooth2 ψ) : IsSmooth2 (L.backwardDarbouxOp ψ) :=
  isSmooth2_of_swapXY (isSmooth2_forwardDarbouxOp (op_isSmooth_swapXY hL) (isSmooth2_swapXY hψ))

/-- The inverse forward Darboux operator `L.forwardDarbouxInvOp` preserves `C^∞` smoothness when
`L.hInv` is nowhere zero. -/
theorem isSmooth2_forwardDarbouxInvOp {L : ContinuousHyperbolicOp} {φ : ℝ → ℝ → ℝ}
    (hL : L.IsSmooth) (hφ : IsSmooth2 φ) (hh : ∀ x y, L.hInv x y ≠ 0) :
    IsSmooth2 (L.forwardDarbouxInvOp φ) := by
  rw [show L.forwardDarbouxInvOp φ = fun x y ↦ -(L.backwardDarbouxOp φ x y / L.hInv x y) from
    funext fun x ↦ funext fun y ↦ by rw [L.forwardDarbouxInvOp_def]; ring]
  exact ((isSmooth2_backwardDarbouxOp hL hφ).div (isSmooth2_hInv hL) fun p ↦ hh p.1 p.2).neg

/-- The inverse backward Darboux operator `L.backwardDarbouxInvOp` preserves `C^∞` smoothness when
`L.kInv` is nowhere zero. -/
theorem isSmooth2_backwardDarbouxInvOp {L : ContinuousHyperbolicOp} {φ : ℝ → ℝ → ℝ}
    (hL : L.IsSmooth) (hφ : IsSmooth2 φ) (hk : ∀ x y, L.kInv x y ≠ 0) :
    IsSmooth2 (L.backwardDarbouxInvOp φ) :=
  isSmooth2_of_swapXY <| by
    rw [show swapXY (L.backwardDarbouxInvOp φ) = L.swapXY.forwardDarbouxInvOp (swapXY φ) from
      funext fun x ↦ funext fun y ↦ (forwardDarbouxInvOp_swapXY L φ x y).symm]
    exact isSmooth2_forwardDarbouxInvOp (op_isSmooth_swapXY hL) (isSmooth2_swapXY hφ)
      fun x y ↦ by rw [hInv_swapXY]; exact hk y x

/-- Forward Laplace transformation `L.laplaceForward` preserves `C^∞` smoothness when `L.hInv` is
nowhere zero. -/
theorem laplaceForward_isSmooth {L : ContinuousHyperbolicOp}
    (hL : L.IsSmooth) (hh : ∀ x y, L.hInv x y ≠ 0) : L.laplaceForward.IsSmooth :=
  have hhS := isSmooth2_hInv hL
  have hb1 := hL.2.1.sub ((isSmooth2_partialX hhS).div hhS fun p ↦ hh p.1 p.2)
  ⟨hL.1, hb1, (hhS.add (hL.1.mul hb1)).add (isSmooth2_partialX hL.1)⟩

/-- Backward Laplace transformation `L.laplaceBackward` preserves `C^∞` smoothness when `L.kInv`
is nowhere zero. -/
theorem laplaceBackward_isSmooth {L : ContinuousHyperbolicOp}
    (hL : L.IsSmooth) (hk : ∀ x y, L.kInv x y ≠ 0) : L.laplaceBackward.IsSmooth :=
  op_isSmooth_of_swapXY (laplaceForward_swapXY L ▸ laplaceForward_isSmooth (op_isSmooth_swapXY hL)
    fun x y ↦ by rw [hInv_swapXY]; exact hk y x)

/-- Iterated forward Laplace transforms `L.laplaceSeriesPos r` remain `C^∞` while intermediate
`hInv` invariants are nowhere zero. -/
theorem laplaceSeriesPos_isSmooth (L : ContinuousHyperbolicOp) (hL : L.IsSmooth) :
    ∀ r, (∀ j < r, ∀ x y, (L.laplaceSeriesPos j).hInv x y ≠ 0) → (L.laplaceSeriesPos r).IsSmooth
  | 0, _ => hL
  | r + 1, hh => laplaceForward_isSmooth
      (laplaceSeriesPos_isSmooth L hL r fun j hj ↦ hh j (Nat.lt_succ_of_lt hj))
      (hh r (Nat.lt_succ_self r))

/-- Iterated backward Laplace transforms `L.laplaceSeriesNeg s` remain `C^∞` while intermediate
`kInv` invariants are nowhere zero. -/
theorem laplaceSeriesNeg_isSmooth (L : ContinuousHyperbolicOp) (hL : L.IsSmooth)
    (s : ℕ) (hk : ∀ i < s, ∀ x y, (L.laplaceSeriesNeg i).kInv x y ≠ 0) :
    (L.laplaceSeriesNeg s).IsSmooth :=
  op_isSmooth_of_swapXY (laplaceSeriesPos_swapXY L s ▸
    laplaceSeriesPos_isSmooth L.swapXY (op_isSmooth_swapXY hL) s fun j hj x y ↦ by
      rw [laplaceSeriesPos_swapXY, hInv_swapXY]; exact hk j hj y x)

/-- Iterated derivatives of the zero function vanish identically. -/
theorem iterDeriv_zero : ∀ (m : ℕ) (x : ℝ), deriv^[m] (0 : ℝ → ℝ) x = 0
  | 0, _ => rfl
  | m + 1, x => by rw [Function.iterate_succ_apply]; simp [iterDeriv_zero m]

/-- Scalar multiplication commutes with iterated `deriv`. -/
theorem iterDeriv_const_mul (c : ℝ) (g : ℝ → ℝ) :
    ∀ m, deriv^[m] (fun t ↦ c * g t) = fun t ↦ c * deriv^[m] g t
  | 0 => rfl
  | m + 1 => funext fun t ↦ by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        iterDeriv_const_mul c g m, deriv_const_mul_field]

/-- The `i`-th derivative of `(t - x₀)^k` at `x₀` is `k! * δ_{i, k}`. -/
theorem iterDeriv_monomial (k i : ℕ) (x₀ : ℝ) :
    deriv^[i] (fun t ↦ (t - x₀) ^ k) x₀ = if i = k then (k.factorial : ℝ) else 0 := by
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i =>
      rw [Function.iterate_succ_apply]
      simpa [show deriv (fun _ : ℝ ↦ (1 : ℝ)) = (0 : ℝ → ℝ) from funext fun _ ↦ deriv_const _ _]
        using iterDeriv_zero i x₀
  | succ k ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [Function.iterate_succ_apply, show deriv (fun t : ℝ ↦ (t - x₀) ^ (k + 1)) =
        fun t ↦ ((k + 1 : ℕ) : ℝ) * (t - x₀) ^ k from funext fun _ ↦ by simp, iterDeriv_const_mul]
      change ((k + 1 : ℕ) : ℝ) * deriv^[i] (fun t ↦ (t - x₀) ^ k) x₀ = _
      rw [ih i]
      split_ifs with h1 h2 h3
      · subst h1; simp [Nat.factorial_succ]
      · omega
      · omega
      · ring

/-- The `i`-th derivative of the Taylor monomial `(t - x₀)^k / k!` at `x₀` is `δ_{i, k}`. -/
theorem iterDeriv_taylor_monomial (k i : ℕ) (x₀ : ℝ) :
    deriv^[i] (fun t ↦ (t - x₀) ^ k / (k.factorial : ℝ)) x₀ = if i = k then 1 else 0 := by
  simp_rw [div_eq_mul_inv, mul_comm _ ((k.factorial : ℝ)⁻¹), iterDeriv_const_mul,
    iterDeriv_monomial k i x₀]
  split_ifs with h
  · subst h; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  · ring

/-- Linear independence of point-evaluation functionals `f ↦ f^{(i)}(x₀)` on `C^∞` functions. -/
theorem coeff_eq_zero_of_sum_iterDeriv_eq_zero {n : ℕ} (c : Fin (n + 1) → ℝ) (x₀ : ℝ)
    (h : ∀ f : ℝ → ℝ, IsSmooth1 f → (∑ i : Fin (n + 1), c i * deriv^[i.val] f x₀) = 0)
    (m : Fin (n + 1)) : c m = 0 := by
  have hsum := h (fun t ↦ (t - x₀) ^ m.val) ((contDiff_id.sub contDiff_const).pow m.val)
  simp_rw [iterDeriv_monomial m.val _ x₀] at hsum
  have hsingle : (∑ i : Fin (n + 1), c i * (if i.val = m.val then (m.val.factorial : ℝ) else 0)) =
      c m * (m.val.factorial : ℝ) :=
    (Finset.sum_eq_single m (fun i _ him ↦ by
      simp [show i.val ≠ m.val from fun hv ↦ him (Fin.ext hv)])
      (fun hm ↦ absurd (Finset.mem_univ m) hm)).trans (by simp)
  rw [hsingle] at hsum
  exact (mul_eq_zero.mp hsum).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m.val))

private noncomputable def odeCompanionCLM (m : ℕ) (c : Fin (m + 2) → ℝ → ℝ) (t : ℝ) :
    (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i ↦ if h : i.val < m then v ⟨i.val + 1, by omega⟩
        else -(∑ k : Fin (m + 1), (c k.castSucc t / c (Fin.last (m + 1)) t) * v k)
      map_add' := fun u v ↦ by
        ext i; by_cases h : i.val < m
        · simp [h]
        · simp only [h, ↓reduceDIte, Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add]
      map_smul' := fun r v ↦ by
        ext i; by_cases h : i.val < m
        · simp [h]
        · simp only [h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_neg,
            Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring }

private lemma continuous_odeCompanionCLM (m : ℕ) (c : Fin (m + 2) → ℝ → ℝ)
    (hc : ∀ i, Continuous (c i)) (hc_top : ∀ t, c (Fin.last (m + 1)) t ≠ 0) :
    Continuous (odeCompanionCLM m c) := by
  rw [continuous_clm_apply]; intro v; rw [continuous_pi_iff]; intro i
  by_cases hi : i.val < m
  · simpa [odeCompanionCLM, hi] using continuous_const
  · simp only [odeCompanionCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, hi, ↓reduceDIte]
    have hsum : ∀ (S : Finset (Fin (m + 1))), Continuous (fun t ↦
        ∑ k ∈ S, (c k.castSucc t / c (Fin.last (m + 1)) t) * v k) := fun S ↦
      S.induction_on (by simp [continuous_const]) fun k S hk ih ↦ by
        simp_rw [Finset.sum_insert hk]
        exact (((hc k.castSucc).div (hc (Fin.last (m + 1))) hc_top).mul continuous_const).add ih
    exact (hsum Finset.univ).neg

private lemma dysonState_eq_iterDeriv {m : ℕ} {c : Fin (m + 2) → ℝ → ℝ}
    {w : ℝ → Fin (m + 1) → ℝ} {f : ℝ → ℝ}
    (hw : ∀ τ, HasDerivAt w (odeCompanionCLM m c τ (w τ) +
      fun i ↦ if i.val = m then f τ / c (Fin.last (m + 1)) τ else 0) τ)
    (k : Fin (m + 1)) (t : ℝ) : w t k = deriv^[k.val] (fun τ ↦ w τ 0) t := by
  have hk : ∀ (n : ℕ) (hn : n < m + 1) (τ : ℝ), w τ ⟨n, hn⟩ = deriv^[n] (fun s ↦ w s 0) τ := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro hn τ
      have hderiv : HasDerivAt (fun s ↦ w s ⟨n, by omega⟩) (w τ ⟨n + 1, hn⟩) τ := by
        simpa [odeCompanionCLM, show n < m by omega, show n ≠ m by omega] using
          (hasDerivAt_pi.mp (hw τ)) ⟨n, by omega⟩
      rw [show (fun s ↦ w s ⟨n, by omega⟩) = deriv^[n] (fun s ↦ w s 0) from
        funext (ih (by omega))] at hderiv
      rw [Function.iterate_succ_apply', hderiv.deriv]
  exact hk k.val k.isLt t

private lemma contDiff_of_contDiff_iteratedDeriv {m d : ℕ} {X : ℝ → ℝ}
    (hdiff : ∀ k : ℕ, k ≤ m → Differentiable ℝ (deriv^[k] X))
    (htop : ContDiff ℝ d (deriv^[m] X)) : ContDiff ℝ (m + d : ℕ) X := by
  induction m generalizing X with
  | zero => simpa using htop
  | succ m ih =>
    have h2 : ContDiff ℝ (m + d : ℕ) (deriv X) := ih
      (fun k hk ↦ by simpa only [← Function.iterate_succ_apply] using hdiff (k + 1) (by omega))
      (by simpa only [← Function.iterate_succ_apply] using htop)
    rw [show (m + 1 + d : ℕ) = (m + d : ℕ) + 1 by omega, Nat.cast_add, Nat.cast_one,
      contDiff_succ_iff_deriv]
    exact ⟨hdiff 0 (Nat.zero_le _), by simp, h2⟩

private lemma contDiff_iterDeriv {X : ℝ → ℝ} :
    ∀ k (d : ℕ), ContDiff ℝ (k + d : ℕ) X → ContDiff ℝ d (deriv^[k] X)
  | 0, _, h => by simpa using h
  | k + 1, d, h => by
    rw [Function.iterate_succ_apply, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      add_right_comm] at *
    exact contDiff_iterDeriv k d ((contDiff_succ_iff_deriv (𝕜 := ℝ)).mp h).2.2

private lemma isSmooth1_of_nthOrderODE {m : ℕ} (c : Fin (m + 2) → ℝ → ℝ)
    (hc : ∀ i, IsSmooth1 (c i)) (hc_top : ∀ t, c (Fin.last (m + 1)) t ≠ 0)
    (f : ℝ → ℝ) (hf : IsSmooth1 f) (X : ℝ → ℝ)
    (hdiff : ∀ k : ℕ, k ≤ m + 1 → Differentiable ℝ (deriv^[k] X))
    (hode : ∀ t, (∑ i : Fin (m + 2), c i t * deriv^[i.val] X t) = f t) : IsSmooth1 X := by
  have hstep : ∀ d : ℕ, ContDiff ℝ (m + 1 + d : ℕ) X := by
    intro d; induction d with
    | zero =>
      exact contDiff_of_contDiff_iteratedDeriv (m := m + 1) (d := 0) hdiff
        (contDiff_zero.mpr (hdiff (m + 1) le_rfl).continuous)
    | succ d ih =>
      have heq : deriv^[m + 1] X = fun t ↦
          (f t - ∑ j : Fin (m + 1), c j.castSucc t * deriv^[j.val] X t) /
            c (Fin.last (m + 1)) t := by
        ext t; have h := hode t; rw [Fin.sum_univ_castSucc] at h
        simp only [Fin.val_last, Fin.val_castSucc] at h
        exact eq_div_of_mul_eq (hc_top t) (by linarith)
      have hcd : ContDiff ℝ (d + 1 : ℕ) (deriv^[m + 1] X) := by
        rw [heq]
        refine ((hf.of_le (by simp)).sub (ContDiff.sum fun j _ ↦
          ((hc j.castSucc).of_le (by simp)).mul (contDiff_iterDeriv j.val (d + 1)
            (ih.of_le (by exact_mod_cast
              (by have := j.isLt; omega : j.val + (d + 1) ≤ m + 1 + d)))))).div
          ((hc (Fin.last (m + 1))).of_le (by simp)) hc_top
      exact contDiff_of_contDiff_iteratedDeriv (m := m + 1) (d := d + 1) hdiff hcd
  rw [isSmooth1_iff, contDiff_infty]; intro n
  exact (hstep n).of_le (by exact_mod_cast (by omega : n ≤ m + 1 + n))

private lemma dyson_nthOrderODE_eq_zero_and_diff {m : ℕ} (c : Fin (m + 2) → ℝ → ℝ)
    (hc : ∀ i, IsSmooth1 (c i)) (hc_top : ∀ t, c (Fin.last (m + 1)) t ≠ 0)
    (f : ℝ → ℝ) (hf : IsSmooth1 f) (w : ℝ → Fin (m + 1) → ℝ)
    (hw : ∀ τ, HasDerivAt w (odeCompanionCLM m c τ (w τ) +
      fun i ↦ if i.val = m then f τ / c (Fin.last (m + 1)) τ else 0) τ) :
    IsSmooth1 (fun τ ↦ w τ 0) ∧
      ∀ t, (∑ i : Fin (m + 2), c i t * deriv^[i.val] (fun τ ↦ w τ 0) t) = f t := by
  let X : ℝ → ℝ := fun τ ↦ w τ 0; have hwt := dysonState_eq_iterDeriv hw
  have hode : ∀ t, (∑ i : Fin (m + 2), c i t * deriv^[i.val] X t) = f t := fun t ↦ by
    have hcomp := (hasDerivAt_pi.mp (hw t)) ⟨m, Nat.lt_succ_self m⟩
    rw [show (fun τ ↦ w τ ⟨m, Nat.lt_succ_self m⟩) = deriv^[m] X from funext (hwt _)] at hcomp
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_last, Fin.val_castSucc]
    rw [Function.iterate_succ_apply', hcomp.deriv, Pi.add_apply]
    simp only [odeCompanionCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
    have ht0 := hc_top t
    have hmul : c (Fin.last (m + 1)) t * (-(∑ k : Fin (m + 1),
        (c k.castSucc t / c (Fin.last (m + 1)) t) * w t k) + f t / c (Fin.last (m + 1)) t) =
        -(∑ k : Fin (m + 1), c k.castSucc t * deriv^[k.val] X t) + f t := by
      rw [mul_add, mul_neg, Finset.mul_sum, mul_div_cancel₀ _ ht0]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [X]; rw [hwt k t]; field_simp [ht0]
    linarith
  have hdiff : ∀ k : ℕ, k ≤ m + 1 → Differentiable ℝ (deriv^[k] X) := fun k hk ↦ by
    by_cases hklt : k < m + 1
    · rw [show deriv^[k] X = fun t ↦ w t ⟨k, hklt⟩ from (funext (hwt ⟨k, hklt⟩)).symm]
      exact fun t ↦ ((hasDerivAt_pi.mp (hw t)) ⟨k, hklt⟩).differentiableAt
    · obtain rfl : k = m + 1 := by omega
      rw [show deriv^[m + 1] X = fun t ↦
          (f t - ∑ j : Fin (m + 1), c j.castSucc t * deriv^[j.val] X t) / c (Fin.last (m + 1)) t
        from funext fun t ↦ eq_div_of_mul_eq (hc_top t) (by
          have h := hode t; rw [Fin.sum_univ_castSucc] at h
          simp only [Fin.val_last, Fin.val_castSucc] at h; linarith)]
      exact ((hf.differentiable (by simp)).sub (Differentiable.fun_sum fun j _ ↦
        ((hc j.castSucc).differentiable (by simp)).mul (by
          rw [show deriv^[j.val] X = fun t ↦ w t j from (funext (hwt j)).symm]
          exact fun t ↦ ((hasDerivAt_pi.mp (hw t)) j).differentiableAt))).div
        ((hc (Fin.last (m + 1))).differentiable (by simp)) hc_top
  exact ⟨isSmooth1_of_nthOrderODE c hc hc_top f hf X hdiff hode, hode⟩

/-- Existence of a `C^∞` fundamental solution system with everywhere nonvanishing Wronskian
determinant for a homogeneous linear scalar ODE of order `m + 1` with smooth coefficients and
nowhere-vanishing leading coefficient. -/
theorem nthOrderODE_fundamentalSystem (m : ℕ) (c : Fin (m + 2) → ℝ → ℝ)
    (hc : ∀ i, IsSmooth1 (c i)) (hc_top : ∀ t, c (Fin.last (m + 1)) t ≠ 0) :
    ∃ ξ : Fin (m + 1) → ℝ → ℝ, (∀ k, IsSmooth1 (ξ k)) ∧
      (∀ k t, (∑ i : Fin (m + 2), c i t * deriv^[i.val] (ξ k) t) = 0) ∧
      (∀ t, (Matrix.of fun k i : Fin (m + 1) ↦ deriv^[i.val] (ξ k) t).det ≠ 0) := by
  let M := odeCompanionCLM m c
  have hM := continuous_odeCompanionCLM m c (fun i ↦ (hc i).continuous) hc_top
  let ξ : Fin (m + 1) → ℝ → ℝ := fun k t ↦ TauCeti.dysonSeriesLeft M t (Pi.single k 1) 0
  have hsol : ∀ k, IsSmooth1 (ξ k) ∧
      (∀ t, (∑ i : Fin (m + 2), c i t * deriv^[i.val] (ξ k) t) = 0) := fun k ↦
    dyson_nthOrderODE_eq_zero_and_diff c hc hc_top (fun _ ↦ 0) contDiff_const
      (fun t ↦ TauCeti.dysonSeriesLeft M t (Pi.single k 1)) fun τ ↦
      (TauCeti.hasDerivAt_dysonSeriesLeft_apply hM (Pi.single k 1) τ).congr_deriv
        (by ext i; simp [M])
  refine ⟨ξ, fun k ↦ (hsol k).1, fun k ↦ (hsol k).2, fun t hdet ↦ ?_⟩
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hlin : TauCeti.dysonSeriesLeft M t v = 0 := by
    rw [show v = ∑ k : Fin (m + 1), v k • (Pi.single k (1 : ℝ)) from
      funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply], map_sum]
    ext i; simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hvi := congrFun hv i
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at hvi
    refine hvi.symm ▸ Finset.sum_congr rfl fun k _ ↦ congrArg (v k * ·) ?_
    exact dysonState_eq_iterDeriv (c := c) (f := fun _ ↦ 0) (fun τ ↦
      (TauCeti.hasDerivAt_dysonSeriesLeft_apply hM (Pi.single k 1) τ).congr_deriv
        (by ext j; simp)) i t
  have hvv := congrArg (fun f : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) ↦ f v)
    (TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hM t)
  change TauCeti.dysonSeries (-M) t (TauCeti.dysonSeriesLeft M t v) = v at hvv
  rw [hlin, map_zero] at hvv; exact hv0 hvv.symm

/-- Existence of a global `C^∞` solution to an inhomogeneous linear scalar ODE of order `m + 1`
with smooth coefficients, smooth forcing `f`, and nowhere-vanishing leading coefficient. -/
theorem nthOrderODE_solve_inhomog (m : ℕ) (c : Fin (m + 2) → ℝ → ℝ)
    (hc : ∀ i, IsSmooth1 (c i)) (hc_top : ∀ t, c (Fin.last (m + 1)) t ≠ 0)
    (f : ℝ → ℝ) (hf : IsSmooth1 f) :
    ∃ X : ℝ → ℝ, IsSmooth1 X ∧ ∀ t, (∑ i : Fin (m + 2), c i t * deriv^[i.val] X t) = f t := by
  let M := odeCompanionCLM m c
  have hM := continuous_odeCompanionCLM m c (fun i ↦ (hc i).continuous) hc_top
  let g : ℝ → Fin (m + 1) → ℝ := fun t i ↦ if i.val = m then f t / c (Fin.last (m + 1)) t else 0
  have hg : Continuous g := continuous_pi_iff.mpr fun i ↦ by
    by_cases him : i.val = m
    · rw [show (fun t ↦ g t i) = fun t ↦ f t / c (Fin.last (m + 1)) t from
        funext fun t ↦ by simp [g, him]]
      exact hf.continuous.div (hc (Fin.last (m + 1))).continuous hc_top
    · rw [show (fun t ↦ g t i) = fun _ ↦ 0 from funext fun t ↦ by simp [g, him]]
      exact continuous_const
  exact ⟨_, dyson_nthOrderODE_eq_zero_and_diff c hc hc_top f hf
    (fun t ↦ TauCeti.dysonSeriesLeft M t (0 + ∫ s in (0 : ℝ)..t, TauCeti.dysonSeries (-M) s (g s)))
    fun τ ↦ TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hM hg 0 τ⟩

/-- Pointwise differentiability in the first coordinate for a `C^∞` two-variable function. -/
theorem diffX_of_smooth {f : ℝ → ℝ → ℝ} (hf : IsSmooth2 f) (x y : ℝ) :
    DifferentiableAt ℝ (fun x' ↦ f x' y) x := ((isSmooth2_sliceX hf y).differentiable (by simp)) x

/-- Pointwise differentiability in the second coordinate for a `C^∞` two-variable function. -/
theorem diffY_of_smooth {f : ℝ → ℝ → ℝ} (hf : IsSmooth2 f) (x y : ℝ) :
    DifferentiableAt ℝ (f x) y := ((isSmooth2_sliceY hf x).differentiable (by simp)) y

/-- Fundamental theorem of calculus for `antiDerivX`: `∂_x (antiDerivX f) = f`. -/
theorem partialX_antiDerivX {f : ℝ → ℝ → ℝ} (hf : IsSmooth2 f) (x y : ℝ) :
    partialX (antiDerivX f) x y = f x y := by
  rw [partialX_def]
  exact ((isSmooth2_sliceX hf y).continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.deriv

/-- Fundamental theorem of calculus for `antiDerivY`: `∂_y (antiDerivY f) = f`. -/
theorem partialY_antiDerivY {f : ℝ → ℝ → ℝ} (hf : IsSmooth2 f) (x y : ℝ) :
    partialY (antiDerivY f) x y = f x y := by
  rw [partialY_def]
  exact ((isSmooth2_sliceY hf x).continuous.integral_hasStrictDerivAt 0 y).hasDerivAt.deriv

private lemma eq_at_zero_of_hasDerivAt_zero {g : ℝ → ℝ} (hd : ∀ t, HasDerivAt g 0 t) (t : ℝ) :
    g t = g 0 :=
  is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-! ### Section 2: Forward Continuous Laplace Cascades and Theorem 1 -/

/-- Iterated forward Laplace cascade operator in the positive direction:
$\psi_r = \mathcal{D}_{r-1} \cdots \mathcal{D}_0 \psi_0$. -/
noncomputable def contCascadePos (L : ContinuousHyperbolicOp) :
    ℕ → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ)
  | 0, ψ => ψ
  | r + 1, ψ => contCascadePos L.laplaceForward r (L.forwardDarbouxOp ψ)

/-- Base case `r = 0` of `contCascadePos`. -/
@[simp, grind =] theorem contCascadePos_zero (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ) :
    contCascadePos L 0 ψ = ψ := by rfl

/-- Step identity `r + 1` of `contCascadePos`. -/
@[simp, grind =] theorem contCascadePos_succ (L : ContinuousHyperbolicOp) (r : ℕ)
    (ψ : ℝ → ℝ → ℝ) :
    contCascadePos L (r + 1) ψ = contCascadePos L.laplaceForward r (L.forwardDarbouxOp ψ) := by rfl

/-- Right-step identity for `contCascadePos`:
$\mathcal{D}_r (\text{contCascadePos } \mathcal{L}\ r\ \psi) =
\text{contCascadePos } \mathcal{L}\ (r + 1)\ \psi$. -/
theorem contCascadePos_succ_right (L : ContinuousHyperbolicOp) (r : ℕ) (ψ : ℝ → ℝ → ℝ) :
    contCascadePos L (r + 1) ψ =
      (L.laplaceSeriesPos r).forwardDarbouxOp (contCascadePos L r ψ) := by
  induction r generalizing L ψ with
  | zero => rfl
  | succ r ih =>
    rw [contCascadePos_succ, ih L.laplaceForward (L.forwardDarbouxOp ψ),
      L.laplaceForward_laplaceSeriesPos r]; rfl

/-- Iterated forward Laplace cascade operator in the negative direction:
$\psi_{-s} = \mathcal{D}'_{-s+1} \cdots \mathcal{D}'_0 \psi_0$. -/
noncomputable def contCascadeNeg (L : ContinuousHyperbolicOp) :
    ℕ → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ)
  | 0, ψ => ψ
  | s + 1, ψ => contCascadeNeg L.laplaceBackward s (L.backwardDarbouxOp ψ)

/-- Base case `s = 0` of `contCascadeNeg`. -/
@[simp, grind =] theorem contCascadeNeg_zero (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ) :
    contCascadeNeg L 0 ψ = ψ := by rfl

/-- Step identity `s + 1` of `contCascadeNeg`. -/
@[simp, grind =] theorem contCascadeNeg_succ (L : ContinuousHyperbolicOp) (s : ℕ)
    (ψ : ℝ → ℝ → ℝ) :
    contCascadeNeg L (s + 1) ψ =
      contCascadeNeg L.laplaceBackward s (L.backwardDarbouxOp ψ) := by rfl

/-- Right-step identity for `contCascadeNeg`:
$\mathcal{D}'_{-s} (\text{contCascadeNeg } \mathcal{L}\ s\ \psi) =
\text{contCascadeNeg } \mathcal{L}\ (s + 1)\ \psi$. -/
theorem contCascadeNeg_succ_right (L : ContinuousHyperbolicOp) (s : ℕ) (ψ : ℝ → ℝ → ℝ) :
    contCascadeNeg L (s + 1) ψ =
      (L.laplaceSeriesNeg s).backwardDarbouxOp (contCascadeNeg L s ψ) := by
  induction s generalizing L ψ with
  | zero => rfl
  | succ s ih =>
    rw [contCascadeNeg_succ, ih L.laplaceBackward (L.backwardDarbouxOp ψ),
      L.laplaceBackward_laplaceSeriesNeg s]; rfl

/-- Base case `r = 0` of `contCascadeInvPos`. -/
@[simp, grind =] theorem contCascadeInvPos_zero (L : ContinuousHyperbolicOp)
    (ψ : ℝ → ℝ → ℝ) : contCascadeInvPos L 0 ψ = ψ := by rfl

/-- Step identity `r + 1` of `contCascadeInvPos`. -/
@[simp, grind =] theorem contCascadeInvPos_succ (L : ContinuousHyperbolicOp) (r : ℕ)
    (ψ : ℝ → ℝ → ℝ) :
    contCascadeInvPos L (r + 1) ψ =
      L.forwardDarbouxInvOp (contCascadeInvPos L.laplaceForward r ψ) := by rfl

/-- Base case `s = 0` of `contCascadeInvNeg`. -/
@[simp, grind =] theorem contCascadeInvNeg_zero (L : ContinuousHyperbolicOp)
    (ψ : ℝ → ℝ → ℝ) : contCascadeInvNeg L 0 ψ = ψ := by rfl

/-- Step identity `s + 1` of `contCascadeInvNeg`. -/
@[simp, grind =] theorem contCascadeInvNeg_succ (L : ContinuousHyperbolicOp) (s : ℕ)
    (ψ : ℝ → ℝ → ℝ) :
    contCascadeInvNeg L (s + 1) ψ =
      L.backwardDarbouxInvOp (contCascadeInvNeg L.laplaceBackward s ψ) := by rfl

private lemma contCascadePos_swapXY : ∀ (n : ℕ) (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ),
    contCascadePos L.swapXY n (swapXY ψ) = swapXY (contCascadeNeg L n ψ)
  | 0, _, _ => rfl
  | n + 1, L, ψ => by
    rw [contCascadePos_succ, contCascadeNeg_succ, laplaceForward_swapXY,
      show L.swapXY.forwardDarbouxOp (swapXY ψ) = swapXY (L.backwardDarbouxOp ψ) from
        funext fun x ↦ funext fun y ↦ forwardDarbouxOp_swapXY L ψ x y]
    exact contCascadePos_swapXY n L.laplaceBackward (L.backwardDarbouxOp ψ)

private lemma contCascadeInvPos_swapXY : ∀ (n : ℕ) (L : ContinuousHyperbolicOp) (φ : ℝ → ℝ → ℝ),
    contCascadeInvPos L.swapXY n (swapXY φ) = swapXY (contCascadeInvNeg L n φ)
  | 0, _, _ => rfl
  | n + 1, L, φ => by
    rw [contCascadeInvPos_succ, contCascadeInvNeg_succ, laplaceForward_swapXY,
      contCascadeInvPos_swapXY n L.laplaceBackward φ]
    exact funext fun x ↦ funext fun y ↦ forwardDarbouxInvOp_swapXY L _ x y

private lemma isSolution_swapXY {L : ContinuousHyperbolicOp} {ψ : ℝ → ℝ → ℝ} (hψ : IsSmooth2 ψ) :
    L.swapXY.IsSolution (swapXY ψ) ↔ L.IsSolution ψ := by
  have hev : ∀ x y, L.swapXY.eval (swapXY ψ) x y = L.eval ψ y x := fun x y ↦ by
    rw [ContinuousHyperbolicOp.eval_def, ContinuousHyperbolicOp.eval_def,
      show partialXY (swapXY ψ) x y = partialYX ψ y x from by
        rw [partialXY_def, partialYX_def]; rfl,
      isSmooth2_partialYX_eq hψ y x,
      show partialX (swapXY ψ) x y = partialY ψ y x from by
        rw [partialX_def, partialY_def]; rfl,
      show partialY (swapXY ψ) x y = partialX ψ y x from by
        rw [partialY_def, partialX_def]; rfl]
    dsimp only [ContinuousHyperbolicOp.swapXY, swapXY]; ring
  exact ⟨fun h y x ↦ hev x y ▸ h x y, fun h x y ↦ (hev x y).symm ▸ h y x⟩

/-- Smoothness preservation for the inverse positive Laplace cascade `contCascadeInvPos`. -/
theorem isSmooth2_contCascadeInvPos : ∀ (r : ℕ) (L : ContinuousHyperbolicOp)
    (φ : ℝ → ℝ → ℝ), L.IsSmooth → IsSmooth2 φ →
    (∀ j < r, ∀ x y, (L.laplaceSeriesPos j).hInv x y ≠ 0) → IsSmooth2 (contCascadeInvPos L r φ)
  | 0, _, _, _, hφ, _ => hφ
  | r + 1, L, φ, hL, hφ, hh =>
    have hh0 := hh 0 (Nat.zero_lt_succ r)
    isSmooth2_forwardDarbouxInvOp hL (isSmooth2_contCascadeInvPos r L.laplaceForward φ
      (laplaceForward_isSmooth hL hh0) hφ fun j hj x y ↦ by
        rw [L.laplaceForward_laplaceSeriesPos j]; exact hh (j + 1) (by omega) x y) hh0

/-- Smoothness preservation for the inverse negative Laplace cascade `contCascadeInvNeg`. -/
theorem isSmooth2_contCascadeInvNeg (s : ℕ) (L : ContinuousHyperbolicOp) (φ : ℝ → ℝ → ℝ)
    (hL : L.IsSmooth) (hφ : IsSmooth2 φ)
    (hk : ∀ i < s, ∀ x y, (L.laplaceSeriesNeg i).kInv x y ≠ 0) :
    IsSmooth2 (contCascadeInvNeg L s φ) :=
  isSmooth2_of_swapXY (contCascadeInvPos_swapXY s L φ ▸
    isSmooth2_contCascadeInvPos s L.swapXY (swapXY φ) (op_isSmooth_swapXY hL) (isSmooth2_swapXY hφ)
      fun j hj x y ↦ by rw [laplaceSeriesPos_swapXY, hInv_swapXY]; exact hk j hj y x)

/-- Smoothness preservation for the forward positive Laplace cascade `contCascadePos`. -/
theorem isSmooth2_contCascadePos : ∀ (r : ℕ) (L : ContinuousHyperbolicOp)
    (ψ : ℝ → ℝ → ℝ), L.IsSmooth → IsSmooth2 ψ →
    (∀ j < r, ∀ x y, (L.laplaceSeriesPos j).hInv x y ≠ 0) → IsSmooth2 (contCascadePos L r ψ)
  | 0, _, _, _, hψ, _ => hψ
  | r + 1, L, ψ, hL, hψ, hh =>
    have hh0 := hh 0 (Nat.zero_lt_succ r)
    isSmooth2_contCascadePos r L.laplaceForward (L.forwardDarbouxOp ψ)
      (laplaceForward_isSmooth hL hh0) (isSmooth2_forwardDarbouxOp hL hψ) fun j hj x y ↦ by
        rw [L.laplaceForward_laplaceSeriesPos j]; exact hh (j + 1) (by omega) x y

/-- Smoothness preservation for the forward negative Laplace cascade `contCascadeNeg`. -/
theorem isSmooth2_contCascadeNeg (s : ℕ) (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ)
    (hL : L.IsSmooth) (hψ : IsSmooth2 ψ)
    (hk : ∀ i < s, ∀ x y, (L.laplaceSeriesNeg i).kInv x y ≠ 0) : IsSmooth2 (contCascadeNeg L s ψ) :=
  isSmooth2_of_swapXY (contCascadePos_swapXY s L ψ ▸
    isSmooth2_contCascadePos s L.swapXY (swapXY ψ) (op_isSmooth_swapXY hL) (isSmooth2_swapXY hψ)
      fun j hj x y ↦ by rw [laplaceSeriesPos_swapXY, hInv_swapXY]; exact hk j hj y x)

/-- Smoothness and nonvanishing Laplace invariants imply `ValidPosCascade`. -/
theorem validPosCascade_of_smooth (r : ℕ) (L : ContinuousHyperbolicOp) (φ : ℝ → ℝ → ℝ)
    (hL : L.IsSmooth) (hφ : IsSmooth2 φ)
    (hh : ∀ j < r, ∀ x y, (L.laplaceSeriesPos j).hInv x y ≠ 0) : ValidPosCascade r L φ := by
  induction r generalizing L with
  | zero => trivial
  | succ r ih =>
    have hh0 := hh 0 (Nat.zero_lt_succ r)
    have hhL1 : ∀ j < r, ∀ x y, (L.laplaceForward.laplaceSeriesPos j).hInv x y ≠ 0 :=
      fun j hj x y ↦ by rw [L.laplaceForward_laplaceSeriesPos j]; exact hh (j + 1) (by omega) x y
    have hL1 := laplaceForward_isSmooth hL hh0
    have hrecS := isSmooth2_contCascadeInvPos r L.laplaceForward φ hL1 hφ hhL1
    have hinvS := isSmooth2_forwardDarbouxInvOp hL hrecS hh0
    exact ⟨ih L.laplaceForward hL1 hhL1, fun x y ↦ diffX_of_smooth (isSmooth2_hInv hL) x y,
      fun x y ↦ diffX_of_smooth (isSmooth2_partialY hrecS) x y,
      fun x y ↦ diffX_of_smooth hL.1 x y, fun x y ↦ diffX_of_smooth hrecS x y, hh0,
      fun x y ↦ diffY_of_smooth (isSmooth2_partialX hinvS) x y,
      fun x y ↦ diffY_of_smooth hL.2.1 x y, fun x y ↦ diffY_of_smooth hinvS x y,
      fun x y ↦ isSmooth2_partialYX_eq hinvS x y⟩

/-- Smoothness and nonvanishing Laplace invariants imply `ValidNegCascade`. -/
theorem validNegCascade_of_smooth (s : ℕ) (L : ContinuousHyperbolicOp) (φ : ℝ → ℝ → ℝ)
    (hL : L.IsSmooth) (hφ : IsSmooth2 φ)
    (hk : ∀ i < s, ∀ x y, (L.laplaceSeriesNeg i).kInv x y ≠ 0) : ValidNegCascade s L φ := by
  induction s generalizing L with
  | zero => trivial
  | succ s ih =>
    have hk0 := hk 0 (Nat.zero_lt_succ s)
    have hkL1 : ∀ i < s, ∀ x y, (L.laplaceBackward.laplaceSeriesNeg i).kInv x y ≠ 0 :=
      fun i hi x y ↦ by rw [L.laplaceBackward_laplaceSeriesNeg i]; exact hk (i + 1) (by omega) x y
    have hL1 := laplaceBackward_isSmooth hL hk0
    have hrecS := isSmooth2_contCascadeInvNeg s L.laplaceBackward φ hL1 hφ hkL1
    have hinvS := isSmooth2_backwardDarbouxInvOp hL hrecS hk0
    exact ⟨ih L.laplaceBackward hL1 hkL1, fun x y ↦ diffY_of_smooth (isSmooth2_kInv hL) x y,
      fun x y ↦ diffY_of_smooth (isSmooth2_partialX hrecS) x y,
      fun x y ↦ diffY_of_smooth hL.2.1 x y, fun x y ↦ diffY_of_smooth hrecS x y,
      fun x y ↦ isSmooth2_partialYX_eq hrecS x y, hk0,
      fun x y ↦ diffX_of_smooth (isSmooth2_partialY hinvS) x y,
      fun x y ↦ diffX_of_smooth hL.1 x y, fun x y ↦ diffX_of_smooth hinvS x y⟩

/-- Single forward Darboux step maps smooth solutions of `L ψ = 0` to solutions of
`L.laplaceForward (D ψ) = 0`. -/
theorem isSolution_forwardDarbouxOp {L : ContinuousHyperbolicOp} {ψ : ℝ → ℝ → ℝ}
    (hL : L.IsSmooth) (hψ : IsSmooth2 ψ) (hsol : L.IsSolution ψ)
    (hh0 : ∀ x y, L.hInv x y ≠ 0) : L.laplaceForward.IsSolution (L.forwardDarbouxOp ψ) := by
  intro x y; have hDψ := isSmooth2_forwardDarbouxOp hL hψ
  have h0 : (fun x' ↦ L.eval ψ x' y) = fun _ ↦ 0 := funext fun x' ↦ hsol x' y
  rw [L.laplaceForward_intertwine ψ x y
    (fun x' ↦ diffY_of_smooth (isSmooth2_partialX hψ) x' y)
    (fun x' ↦ diffY_of_smooth hL.2.1 x' y) (fun x' ↦ diffY_of_smooth hψ x' y)
    (fun x' ↦ isSmooth2_partialYX_eq hψ x' y)
    (diffX_of_smooth (isSmooth2_partialY hDψ) x y) (diffX_of_smooth hL.1 x y)
    (diffX_of_smooth hDψ x y) (by rw [h0]; exact differentiableAt_const (0 : ℝ))
    (diffX_of_smooth (isSmooth2_hInv hL) x y) (diffX_of_smooth hψ x y) (hh0 x y),
    ContinuousHyperbolicOp.forwardDarbouxOp_def, partialX_def, h0, deriv_const, hsol x y,
    mul_zero, add_zero]

/-- Single backward Darboux step maps smooth solutions of `L ψ = 0` to solutions of
`L.laplaceBackward (D' ψ) = 0`. -/
theorem isSolution_backwardDarbouxOp {L : ContinuousHyperbolicOp} {ψ : ℝ → ℝ → ℝ}
    (hL : L.IsSmooth) (hψ : IsSmooth2 ψ) (hsol : L.IsSolution ψ)
    (hk0 : ∀ x y, L.kInv x y ≠ 0) : L.laplaceBackward.IsSolution (L.backwardDarbouxOp ψ) := by
  rw [← isSolution_swapXY (isSmooth2_backwardDarbouxOp hL hψ), ← laplaceForward_swapXY,
    show swapXY (L.backwardDarbouxOp ψ) = L.swapXY.forwardDarbouxOp (swapXY ψ) from
      funext fun x ↦ funext fun y ↦ (forwardDarbouxOp_swapXY L ψ x y).symm]
  exact isSolution_forwardDarbouxOp (op_isSmooth_swapXY hL) (isSmooth2_swapXY hψ)
    ((isSolution_swapXY hψ).mpr hsol) fun x y ↦ by rw [hInv_swapXY]; exact hk0 y x

/-- Forward positive Laplace cascade preserves solutions: if $\mathcal{L}\psi = 0$, then
$\mathcal{L}_r (\text{contCascadePos } \mathcal{L}\ r\ \psi) = 0$. -/
theorem isSolution_contCascadePos (r : ℕ) (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ)
    (hL : L.IsSmooth) (hψ : IsSmooth2 ψ) (hsol : L.IsSolution ψ)
    (hh : ∀ j < r, ∀ x y, (L.laplaceSeriesPos j).hInv x y ≠ 0) :
    (L.laplaceSeriesPos r).IsSolution (contCascadePos L r ψ) := by
  induction r generalizing L ψ with
  | zero => exact hsol
  | succ r ih =>
    have hh0 := hh 0 (Nat.zero_lt_succ r)
    rw [contCascadePos_succ, ← L.laplaceForward_laplaceSeriesPos r]
    exact ih L.laplaceForward (L.forwardDarbouxOp ψ) (laplaceForward_isSmooth hL hh0)
      (isSmooth2_forwardDarbouxOp hL hψ) (isSolution_forwardDarbouxOp hL hψ hsol hh0)
      fun j hj x y ↦ by rw [L.laplaceForward_laplaceSeriesPos j]; exact hh (j + 1) (by omega) x y

/-- Forward negative Laplace cascade preserves solutions: if $\mathcal{L}\psi = 0$, then
$\mathcal{L}_{-s} (\text{contCascadeNeg } \mathcal{L}\ s\ \psi) = 0$. -/
theorem isSolution_contCascadeNeg_fwd (s : ℕ) (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ)
    (hL : L.IsSmooth) (hψ : IsSmooth2 ψ) (hsol : L.IsSolution ψ)
    (hk : ∀ i < s, ∀ x y, (L.laplaceSeriesNeg i).kInv x y ≠ 0) :
    (L.laplaceSeriesNeg s).IsSolution (contCascadeNeg L s ψ) := by
  rw [← isSolution_swapXY (isSmooth2_contCascadeNeg s L ψ hL hψ hk),
    ← contCascadePos_swapXY, ← laplaceSeriesPos_swapXY]
  exact isSolution_contCascadePos s L.swapXY (swapXY ψ) (op_isSmooth_swapXY hL)
    (isSmooth2_swapXY hψ) ((isSolution_swapXY hψ).mpr hsol)
    fun j hj x y ↦ by rw [laplaceSeriesPos_swapXY, hInv_swapXY]; exact hk j hj y x

/-- Left-invertibility of `contCascadePos` on $\ker \mathcal{L}$:
$\text{contCascadeInvPos } \mathcal{L}\ r\ (\text{contCascadePos } \mathcal{L}\ r\ \psi) = \psi$. -/
theorem contCascadeInvPos_contCascadePos (r : ℕ) (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ)
    (hL : L.IsSmooth) (hψ : IsSmooth2 ψ) (hsol : L.IsSolution ψ)
    (hh : ∀ j < r, ∀ x y, (L.laplaceSeriesPos j).hInv x y ≠ 0) :
    contCascadeInvPos L r (contCascadePos L r ψ) = ψ := by
  induction r generalizing L ψ with
  | zero => rfl
  | succ r ih =>
    have hh0 := hh 0 (Nat.zero_lt_succ r)
    rw [contCascadePos_succ, contCascadeInvPos_succ,
      ih L.laplaceForward (L.forwardDarbouxOp ψ) (laplaceForward_isSmooth hL hh0)
        (isSmooth2_forwardDarbouxOp hL hψ) (isSolution_forwardDarbouxOp hL hψ hsol hh0)
        fun j hj x y ↦ by rw [L.laplaceForward_laplaceSeriesPos j]; exact hh (j + 1) (by omega) x y]
    exact funext fun x ↦ funext fun y ↦ L.forwardDarbouxInvOp_forwardDarbouxOp ψ x y
      (diffY_of_smooth (isSmooth2_partialX hψ) x y)
      (diffY_of_smooth hL.2.1 x y) (diffY_of_smooth hψ x y)
      (isSmooth2_partialYX_eq hψ x y) (hsol x y) (hh0 x y)

/-- Right-invertibility of `contCascadePos` on $\ker \mathcal{L}_r$:
$\text{contCascadePos } \mathcal{L}\ r\ (\text{contCascadeInvPos } \mathcal{L}\ r\ \varphi) =
\varphi$. -/
theorem contCascadePos_contCascadeInvPos (r : ℕ) (L : ContinuousHyperbolicOp) (φ : ℝ → ℝ → ℝ)
    (hL : L.IsSmooth) (hφ : IsSmooth2 φ) (hsol : (L.laplaceSeriesPos r).IsSolution φ)
    (hh : ∀ j < r, ∀ x y, (L.laplaceSeriesPos j).hInv x y ≠ 0) :
    contCascadePos L r (contCascadeInvPos L r φ) = φ := by
  induction r generalizing L with
  | zero => rfl
  | succ r ih =>
    have hh0 := hh 0 (Nat.zero_lt_succ r)
    have hhL1 : ∀ j < r, ∀ x y, (L.laplaceForward.laplaceSeriesPos j).hInv x y ≠ 0 :=
      fun j hj x y ↦ by rw [L.laplaceForward_laplaceSeriesPos j]; exact hh (j + 1) (by omega) x y
    have hL1 := laplaceForward_isSmooth hL hh0
    have hsol' : (L.laplaceForward.laplaceSeriesPos r).IsSolution φ := by
      rw [L.laplaceForward_laplaceSeriesPos r]; exact hsol
    have hrec_sol := isSolution_contCascadeInvPos r L.laplaceForward φ
      (validPosCascade_of_smooth r L.laplaceForward φ hL1 hφ hhL1) hsol'
    have hrecS := isSmooth2_contCascadeInvPos r L.laplaceForward φ hL1 hφ hhL1
    rw [contCascadeInvPos_succ, contCascadePos_succ,
      show L.forwardDarbouxOp (L.forwardDarbouxInvOp (contCascadeInvPos L.laplaceForward r φ)) =
        contCascadeInvPos L.laplaceForward r φ from funext fun x ↦ funext fun y ↦
      L.forwardDarbouxOp_forwardDarbouxInvOp _ x y (diffX_of_smooth (isSmooth2_hInv hL) x y)
        (diffX_of_smooth (isSmooth2_partialY hrecS) x y) (diffX_of_smooth hL.1 x y)
        (diffX_of_smooth hrecS x y) (hh0 x y) (hrec_sol x y)]
    exact ih L.laplaceForward hL1 hsol' hhL1

/-- Left-invertibility of `contCascadeNeg` on $\ker \mathcal{L}$:
$\text{contCascadeInvNeg } \mathcal{L}\ s\ (\text{contCascadeNeg } \mathcal{L}\ s\ \psi) = \psi$. -/
theorem contCascadeInvNeg_contCascadeNeg (s : ℕ) (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ)
    (hL : L.IsSmooth) (hψ : IsSmooth2 ψ) (hsol : L.IsSolution ψ)
    (hk : ∀ i < s, ∀ x y, (L.laplaceSeriesNeg i).kInv x y ≠ 0) :
    contCascadeInvNeg L s (contCascadeNeg L s ψ) = ψ := by
  have h := contCascadeInvPos_contCascadePos s L.swapXY (swapXY ψ) (op_isSmooth_swapXY hL)
    (isSmooth2_swapXY hψ) ((isSolution_swapXY hψ).mpr hsol)
    fun j hj x y ↦ by rw [laplaceSeriesPos_swapXY, hInv_swapXY]; exact hk j hj y x
  rw [contCascadePos_swapXY, contCascadeInvPos_swapXY] at h
  exact funext fun x ↦ funext fun y ↦ congrFun (congrFun h y) x

/-- Right-invertibility of `contCascadeNeg` on $\ker \mathcal{L}_{-s}$:
$\text{contCascadeNeg } \mathcal{L}\ s\ (\text{contCascadeInvNeg } \mathcal{L}\ s\ \varphi) =
\varphi$. -/
theorem contCascadeNeg_contCascadeInvNeg (s : ℕ) (L : ContinuousHyperbolicOp) (φ : ℝ → ℝ → ℝ)
    (hL : L.IsSmooth) (hφ : IsSmooth2 φ) (hsol : (L.laplaceSeriesNeg s).IsSolution φ)
    (hk : ∀ i < s, ∀ x y, (L.laplaceSeriesNeg i).kInv x y ≠ 0) :
    contCascadeNeg L s (contCascadeInvNeg L s φ) = φ := by
  have h := contCascadePos_contCascadeInvPos s L.swapXY (swapXY φ) (op_isSmooth_swapXY hL)
    (isSmooth2_swapXY hφ) (laplaceSeriesPos_swapXY L s ▸ (isSolution_swapXY hφ).mpr hsol)
    fun j hj x y ↦ by rw [laplaceSeriesPos_swapXY, hInv_swapXY]; exact hk j hj y x
  rw [contCascadeInvPos_swapXY, contCascadePos_swapXY] at h
  exact funext fun x ↦ funext fun y ↦ congrFun (congrFun h y) x

private lemma factorizedSolH_isSmooth {L : ContinuousHyperbolicOp} {X Y : ℝ → ℝ}
    (hL : L.IsSmooth) (hX : IsSmooth1 X) (hY : IsSmooth1 Y) :
    IsSmooth2 (factorizedSolH (antiDerivX L.b)
      (antiDerivX fun x' y' ↦ X x' * Real.exp (antiDerivX L.b x' y' - antiDerivY L.a x' y'))
      Y) := by
  have hI : IsSmooth2 (antiDerivX fun x' y' ↦
      X x' * Real.exp (antiDerivX L.b x' y' - antiDerivY L.a x' y')) := isSmooth2_antiDerivX
    ((hX.comp contDiff_fst).mul ((isSmooth2_antiDerivX hL.2.1).sub (isSmooth2_antiDerivY hL.1)).exp)
  rw [isSmooth2_iff, show Function.uncurry (factorizedSolH (antiDerivX L.b)
      (antiDerivX fun x' y' ↦ X x' * Real.exp (antiDerivX L.b x' y' - antiDerivY L.a x' y')) Y) =
      fun p : ℝ × ℝ ↦ (Function.uncurry (antiDerivX fun x' y' ↦
        X x' * Real.exp (antiDerivX L.b x' y' - antiDerivY L.a x' y')) p + Y p.2) *
        Real.exp (-Function.uncurry (antiDerivX L.b) p) from
    funext fun ⟨x, y⟩ ↦ by simp [factorizedSolH_def]]
  exact (hI.add (hY.comp contDiff_snd)).mul (isSmooth2_antiDerivX hL.2.1).neg.exp

private lemma factorizedSolH_swapXY (L : ContinuousHyperbolicOp) (X Y : ℝ → ℝ) :
    factorizedSolH (antiDerivX L.swapXY.b)
      (antiDerivX fun x' y' ↦ Y x' * Real.exp (antiDerivX L.swapXY.b x' y' -
        antiDerivY L.swapXY.a x' y')) X =
      swapXY (factorizedSolK (antiDerivY L.a)
        (antiDerivY fun x' y' ↦ Y y' * Real.exp (antiDerivY L.a x' y' - antiDerivX L.b x' y'))
        X) :=
  funext fun x ↦ funext fun y ↦ by
    simp only [factorizedSolH_def, factorizedSolK_def, antiDerivX_def, antiDerivY_def, swapXY_def,
      ContinuousHyperbolicOp.swapXY]

/-- Integrating factor solution in `y` for `(∂_y + a) g = 0`: `g x y = g x 0 * exp(-∫_0^y a)`. -/
theorem exp_antiDerivY_mul_eq_zero {a : ℝ → ℝ → ℝ} (ha : IsSmooth2 a)
    {g : ℝ → ℝ → ℝ} (hg : IsSmooth2 g)
    (hode : ∀ x y', partialY g x y' + a x y' * g x y' = 0) (x y : ℝ) :
    g x y = g x 0 * Real.exp (-antiDerivY a x y) := by
  have hc := eq_at_zero_of_hasDerivAt_zero
    (g := fun y' ↦ Real.exp (antiDerivY a x y') * g x y') (fun y' ↦ by
      have hy := hode x y'; rw [partialY_def] at hy
      refine (((isSmooth2_sliceY ha x).continuous.integral_hasStrictDerivAt 0
        y').hasDerivAt.exp.mul (diffY_of_smooth hg x y').hasDerivAt).congr_deriv ?_
      change Real.exp (antiDerivY a x y') * a x y' * g x y' +
          Real.exp (antiDerivY a x y') * deriv (g x) y' = 0
      linear_combination Real.exp (antiDerivY a x y') * hy) y
  have hc0 : antiDerivY a x 0 = 0 := by
    rw [antiDerivY_def]; exact intervalIntegral.integral_same
  rw [hc0, Real.exp_zero, one_mul] at hc
  rw [Real.exp_neg, eq_mul_inv_iff_mul_eq₀ (Real.exp_ne_zero _)]; linarith

/-- Integrating factor solution in `x` for `(∂_x + b) g = 0`: `g x y = g 0 y * exp(-∫_0^x b)`. -/
theorem exp_antiDerivX_mul_eq_zero {b : ℝ → ℝ → ℝ} (hb : IsSmooth2 b)
    {g : ℝ → ℝ → ℝ} (hg : IsSmooth2 g)
    (hode : ∀ x' y, partialX g x' y + b x' y * g x' y = 0) (x y : ℝ) :
    g x y = g 0 y * Real.exp (-antiDerivX b x y) :=
  exp_antiDerivY_mul_eq_zero (isSmooth2_swapXY hb) (isSmooth2_swapXY hg)
    (fun y' x' ↦ hode x' y') y x

/-- Canonical `factorizedSolH` representation of a smooth solution when `hInv = 0`. -/
theorem factorizedSolH_eq_canonical {L : ContinuousHyperbolicOp} {ψ : ℝ → ℝ → ℝ}
    (hL : L.IsSmooth) (hh : ∀ x y, L.hInv x y = 0) (hψ : IsSmooth2 ψ) (hsol : L.IsSolution ψ) :
    ψ = factorizedSolH (antiDerivX L.b) (antiDerivX fun x' y' ↦
      L.forwardDarbouxOp ψ x' 0 * Real.exp (antiDerivX L.b x' y' - antiDerivY L.a x' y'))
      (fun y ↦ ψ 0 y) := by
  let A := antiDerivY L.a; let B := antiDerivX L.b; have hDψ := isSmooth2_forwardDarbouxOp hL hψ
  have hIf : IsSmooth2 (fun x' y' ↦ L.forwardDarbouxOp ψ x' 0 * Real.exp (B x' y' - A x' y')) :=
    ((isSmooth2_sliceX hDψ 0).comp contDiff_fst).mul
      ((isSmooth2_antiDerivX hL.2.1).sub (isSmooth2_antiDerivY hL.1)).exp
  let I := antiDerivX fun x' y' ↦ L.forwardDarbouxOp ψ x' 0 * Real.exp (B x' y' - A x' y')
  have hstep1 := exp_antiDerivY_mul_eq_zero hL.1 hDψ fun x y' ↦ by
    have hback := L.backward_forward_add_hInv ψ x y'
      (diffY_of_smooth (isSmooth2_partialX hψ) x y') (diffY_of_smooth hL.2.1 x y')
      (diffY_of_smooth hψ x y') (isSmooth2_partialYX_eq hψ x y')
    rw [hh x y', zero_mul, add_zero, hsol x y', ContinuousHyperbolicOp.backwardDarbouxOp_def]
      at hback; exact hback
  ext x y
  have hc := eq_at_zero_of_hasDerivAt_zero
    (g := fun x' ↦ Real.exp (B x' y) * ψ x' y - I x' y - ψ 0 y) (fun x' ↦ by
      have hf := hstep1 x' y; rw [ContinuousHyperbolicOp.forwardDarbouxOp_def, partialX_def] at hf
      refine (((((isSmooth2_sliceX hL.2.1 y).continuous.integral_hasStrictDerivAt 0
        x').hasDerivAt.exp.mul (diffX_of_smooth hψ x' y).hasDerivAt).sub
        ((isSmooth2_sliceX hIf y).continuous.integral_hasStrictDerivAt 0
          x').hasDerivAt).sub_const (ψ 0 y)).congr_deriv ?_
      rw [show Real.exp (B x' y - A x' y) = Real.exp (B x' y) * Real.exp (-A x' y) by
        rw [← Real.exp_add, sub_eq_add_neg]]
      change Real.exp (B x' y) * L.b x' y * ψ x' y +
          Real.exp (B x' y) * deriv (fun t ↦ ψ t y) x' -
          L.forwardDarbouxOp ψ x' 0 * (Real.exp (B x' y) * Real.exp (-A x' y)) = 0
      linear_combination Real.exp (B x' y) * hf) x
  have hB0 : B 0 y = 0 := by
    dsimp only [B]; rw [antiDerivX_def]; exact intervalIntegral.integral_same
  have hI0 : I 0 y = 0 := by
    dsimp only [I]; rw [antiDerivX_def]; exact intervalIntegral.integral_same
  rw [hB0, hI0, Real.exp_zero, one_mul, sub_zero, sub_self] at hc
  rw [factorizedSolH_def, Real.exp_neg, eq_mul_inv_iff_mul_eq₀ (Real.exp_ne_zero _)]; linarith

/-- Canonical `factorizedSolK` representation of a smooth solution when `kInv = 0`. -/
theorem factorizedSolK_eq_canonical {L : ContinuousHyperbolicOp} {ψ : ℝ → ℝ → ℝ}
    (hL : L.IsSmooth) (hk : ∀ x y, L.kInv x y = 0) (hψ : IsSmooth2 ψ) (hsol : L.IsSolution ψ) :
    ψ = factorizedSolK (antiDerivY L.a) (antiDerivY fun x' y' ↦
      L.backwardDarbouxOp ψ 0 y' * Real.exp (antiDerivY L.a x' y' - antiDerivX L.b x' y'))
      (fun x ↦ ψ x 0) := by
  have h := factorizedSolH_eq_canonical (op_isSmooth_swapXY hL)
    (fun x y ↦ by rw [hInv_swapXY]; exact hk y x) (isSmooth2_swapXY hψ)
    ((isSolution_swapXY hψ).mpr hsol)
  rw [factorizedSolH_swapXY] at h
  exact funext fun x ↦ funext fun y ↦ congrFun (congrFun h y) x

/-- Bidirectional characterization of smooth solutions when $h = 0$: $\mathcal{L}\psi = 0$
if and only if $\psi$ is of the factorized form `factorizedSolH`. -/
theorem isSolution_iff_factorizedSolH_of_hInv_eq_zero (L : ContinuousHyperbolicOp)
    (hL : L.IsSmooth) (hh : ∀ x y, L.hInv x y = 0) (ψ : ℝ → ℝ → ℝ) (hψ : IsSmooth2 ψ) :
    L.IsSolution ψ ↔ ∃ X Y : ℝ → ℝ, IsSmooth1 X ∧ IsSmooth1 Y ∧
      ψ = factorizedSolH (antiDerivX L.b)
        (antiDerivX fun x' y' ↦ X x' * Real.exp (antiDerivX L.b x' y' - antiDerivY L.a x' y'))
        Y := by
  let A := antiDerivY L.a; let B := antiDerivX L.b
  have hA := isSmooth2_antiDerivY hL.1; have hB := isSmooth2_antiDerivX hL.2.1
  refine ⟨fun hsol ↦ ⟨_, _, isSmooth2_sliceX (isSmooth2_forwardDarbouxOp hL hψ) 0,
    isSmooth2_sliceY hψ 0, factorizedSolH_eq_canonical hL hh hψ hsol⟩, ?_⟩
  rintro ⟨X, Y, hX, hY, rfl⟩ x y
  have hIf : IsSmooth2 (fun x' y' ↦ X x' * Real.exp (B x' y' - A x' y')) :=
    (hX.comp contDiff_fst).mul (hB.sub hA).exp
  have hsolS := factorizedSolH_isSmooth hL hX hY
  exact eval_factorizedSolH_eq_zero L A B
    (antiDerivX fun x' y' ↦ X x' * Real.exp (B x' y' - A x' y')) X Y x y
    (fun y' ↦ diffX_of_smooth hB x y') (fun y' ↦ diffX_of_smooth (isSmooth2_antiDerivX hIf) x y')
    (fun y' ↦ partialX_antiDerivX hL.2.1 x y') (fun y' ↦ partialX_antiDerivX hIf x y')
    (diffY_of_smooth hA x y) (partialY_antiDerivY hL.1 x y)
    (diffY_of_smooth (isSmooth2_partialX hsolS) x y) (diffY_of_smooth hL.2.1 x y)
    (diffY_of_smooth hsolS x y) (isSmooth2_partialYX_eq hsolS x y) (hh x y)

/-- Bidirectional characterization of smooth solutions when $k = 0$: $\mathcal{L}\psi = 0$
if and only if $\psi$ is of the factorized form `factorizedSolK`. -/
theorem isSolution_iff_factorizedSolK_of_kInv_eq_zero (L : ContinuousHyperbolicOp)
    (hL : L.IsSmooth) (hk : ∀ x y, L.kInv x y = 0) (ψ : ℝ → ℝ → ℝ) (hψ : IsSmooth2 ψ) :
    L.IsSolution ψ ↔ ∃ X Y : ℝ → ℝ, IsSmooth1 X ∧ IsSmooth1 Y ∧
      ψ = factorizedSolK (antiDerivY L.a)
        (antiDerivY fun x' y' ↦ Y y' * Real.exp (antiDerivY L.a x' y' - antiDerivX L.b x' y'))
        X := by
  rw [← isSolution_swapXY hψ, isSolution_iff_factorizedSolH_of_hInv_eq_zero L.swapXY
    (op_isSmooth_swapXY hL) (fun x y ↦ by rw [hInv_swapXY]; exact hk y x) (swapXY ψ)
    (isSmooth2_swapXY hψ)]
  refine ⟨fun ⟨Y, X, hY, hX, h⟩ ↦ ⟨X, Y, hX, hY, ?_⟩, fun ⟨X, Y, hX, hY, h⟩ ↦ ⟨Y, X, hY, hX, ?_⟩⟩
  · rw [factorizedSolH_swapXY] at h; exact funext fun x ↦ funext fun y ↦ congrFun (congrFun h y) x
  · rw [factorizedSolH_swapXY, h]

/-- **Theorem 1 (positive direction)**: if the Laplace series of $\mathcal{L}_0$ terminates at
$\mathcal{L}_r$ ($h_r = 0$, $h_j \ne 0$ for $j < r$), then $\mathcal{L}_0 \psi = 0$ if and only if
$\psi = \text{contCascadeInvPos } \mathcal{L}_0\ r\ (\text{factorizedSolH } \dots)$ for smooth
single-variable functions $X(x)$ and $Y(y)$. -/
theorem theorem1_pos_iff (r : ℕ) (L₀ : ContinuousHyperbolicOp) (hL₀ : L₀.IsSmooth)
    (hh_nz : ∀ j < r, ∀ x y, (L₀.laplaceSeriesPos j).hInv x y ≠ 0)
    (hh_term : ∀ x y, (L₀.laplaceSeriesPos r).hInv x y = 0) (ψ : ℝ → ℝ → ℝ) (hψ : IsSmooth2 ψ) :
    L₀.IsSolution ψ ↔ ∃ X Y : ℝ → ℝ, IsSmooth1 X ∧ IsSmooth1 Y ∧
      ψ = contCascadeInvPos L₀ r (factorizedSolH (antiDerivX (L₀.laplaceSeriesPos r).b)
        (antiDerivX fun x' y' ↦ X x' * Real.exp (antiDerivX (L₀.laplaceSeriesPos r).b x' y' -
          antiDerivY (L₀.laplaceSeriesPos r).a x' y')) Y) := by
  have hLr := laplaceSeriesPos_isSmooth L₀ hL₀ r hh_nz
  constructor
  · intro hsol
    obtain ⟨X, Y, hX, hY, hfac⟩ := (isSolution_iff_factorizedSolH_of_hInv_eq_zero _ hLr hh_term _
      (isSmooth2_contCascadePos r L₀ ψ hL₀ hψ hh_nz)).mp
      (isSolution_contCascadePos r L₀ ψ hL₀ hψ hsol hh_nz)
    exact ⟨X, Y, hX, hY, by rw [← hfac, contCascadeInvPos_contCascadePos r L₀ ψ hL₀ hψ hsol hh_nz]⟩
  · rintro ⟨X, Y, hX, hY, rfl⟩
    have hφS := factorizedSolH_isSmooth hLr hX hY
    exact isSolution_contCascadeInvPos r L₀ _ (validPosCascade_of_smooth r L₀ _ hL₀ hφS hh_nz)
      ((isSolution_iff_factorizedSolH_of_hInv_eq_zero _ hLr hh_term _ hφS).mpr ⟨X, Y, hX, hY, rfl⟩)

/-- **Theorem 1 (negative direction)**: if the Laplace series of $\mathcal{L}_0$ terminates at
$\mathcal{L}_{-s}$ ($k_{-s} = 0$, $k_{-i} \ne 0$ for $i < s$), then $\mathcal{L}_0 \psi = 0$ if
and only if $\psi = \text{contCascadeInvNeg } \mathcal{L}_0\ s\ (\text{factorizedSolK } \dots)$ for
smooth single-variable functions $X(x)$ and $Y(y)$. -/
theorem theorem1_neg_iff (s : ℕ) (L₀ : ContinuousHyperbolicOp) (hL₀ : L₀.IsSmooth)
    (hk_nz : ∀ i < s, ∀ x y, (L₀.laplaceSeriesNeg i).kInv x y ≠ 0)
    (hk_term : ∀ x y, (L₀.laplaceSeriesNeg s).kInv x y = 0) (ψ : ℝ → ℝ → ℝ) (hψ : IsSmooth2 ψ) :
    L₀.IsSolution ψ ↔ ∃ X Y : ℝ → ℝ, IsSmooth1 X ∧ IsSmooth1 Y ∧
      ψ = contCascadeInvNeg L₀ s (factorizedSolK (antiDerivY (L₀.laplaceSeriesNeg s).a)
        (antiDerivY fun x' y' ↦ Y y' * Real.exp (antiDerivY (L₀.laplaceSeriesNeg s).a x' y' -
          antiDerivX (L₀.laplaceSeriesNeg s).b x' y')) X) := by
  rw [← isSolution_swapXY hψ, theorem1_pos_iff s L₀.swapXY (op_isSmooth_swapXY hL₀)
    (fun j hj x y ↦ by rw [laplaceSeriesPos_swapXY, hInv_swapXY]; exact hk_nz j hj y x)
    (fun x y ↦ by rw [laplaceSeriesPos_swapXY, hInv_swapXY]; exact hk_term y x)
    (swapXY ψ) (isSmooth2_swapXY hψ)]
  have hfac_eq : ∀ X Y : ℝ → ℝ,
      contCascadeInvPos L₀.swapXY s (factorizedSolH (antiDerivX (L₀.swapXY.laplaceSeriesPos s).b)
        (antiDerivX fun x' y' ↦ Y x' * Real.exp (antiDerivX (L₀.swapXY.laplaceSeriesPos s).b x' y' -
          antiDerivY (L₀.swapXY.laplaceSeriesPos s).a x' y')) X) =
      swapXY (contCascadeInvNeg L₀ s (factorizedSolK (antiDerivY (L₀.laplaceSeriesNeg s).a)
        (antiDerivY fun x' y' ↦ Y y' * Real.exp (antiDerivY (L₀.laplaceSeriesNeg s).a x' y' -
          antiDerivX (L₀.laplaceSeriesNeg s).b x' y')) X)) := fun X Y ↦ by
    rw [laplaceSeriesPos_swapXY, factorizedSolH_swapXY, contCascadeInvPos_swapXY]
  refine ⟨fun ⟨Y, X, hY, hX, h⟩ ↦ ⟨X, Y, hX, hY, ?_⟩, fun ⟨X, Y, hX, hY, h⟩ ↦ ⟨Y, X, hY, hX, ?_⟩⟩
  · rw [hfac_eq] at h; exact funext fun x ↦ funext fun y ↦ congrFun (congrFun h y) x
  · rw [hfac_eq, h]

end Papers.arxiv_2506_18603
