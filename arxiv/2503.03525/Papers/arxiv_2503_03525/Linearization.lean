module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Anh Nguyen, Arnold Reusken,
   "Discretization error analysis for a radially symmetric harmonic map heat flow problem",
   arXiv:2503.03525, https://arxiv.org/abs/2503.03525, DOI:
   https://doi.org/10.1093/imanum/draf078. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03525.Consistency
public import Papers.arxiv_2503_03525.Stability

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Linearization Error Splitting and Pointwise Bounds for Radial HMHF

This module formalizes the regularity bundle, explicit mesh-independent error constants, the
three-term linearization splitting, the symmetrized error propagation identity, and the
linearization bounds (including the counterexample and sharp `h`-dependent norm bound for the
standalone `E₂` estimate) in Section 4 of Nam Anh Nguyen and Arnold Reusken, *Discretization error
analysis for a radially symmetric harmonic map heat flow problem* (`arXiv:2503.03525`,
`HMHFdiscreteRevision.tex`).

## Main declarations (in `Papers.arxiv_2503_03525`)

* `IsSmoothRadialHMHFProfile`, `hmhfFirstSpaceLinConst`, `hmhfPointwiseE2Const`,
  `hmhfSecondSpaceLinConst`, `hmhfTruncConst`, `hmhfCoreErrorConst`, `hmhfErrorConst`
* `nonlinErrorSplitE1`, `nonlinErrorSplitE2`, `nonlinErrorSplitE3`,
  `gridDiagPow_half_mulVec_nonlinDiff_eq_split`,
  `scaled_discretizationError_step_eq_of_isInhomogeneous`, `scaled_discretizationError_step_eq`
* `abs_nonlinErrorSplitE2_apply_le`, `scaledL2Norm_nonlinErrorSplitE1_le`,
  `scaledL2Norm_nonlinErrorSplitE2_le`, `exists_counterexample_nonlinErrorSplitE2_bound`

## Source correspondence

`HMHFdiscreteRevision.tex`:
* Section 4 (`\label{Secdiscrerror}`, lines 394–463):
  `IsSmoothRadialHMHFProfile`, `hmhfFirstSpaceLinConst`, `hmhfPointwiseE2Const`,
  `hmhfSecondSpaceLinConst`, `hmhfTruncConst`, `hmhfCoreErrorConst`, `hmhfErrorConst`,
  `nonlinErrorSplitE1`, `nonlinErrorSplitE2`, `nonlinErrorSplitE3`,
  `scaled_discretizationError_step_eq`, `scaledL2Norm_nonlinErrorSplitE1_le`,
  `scaledL2Norm_nonlinErrorSplitE2_le`, `exists_counterexample_nonlinErrorSplitE2_bound`.

## Formalization Notes

See `README.md#formalization-notes` for the missing `h^(-1/2)` factor in the standalone
intermediate bound `\eqref{estE2}` / `\eqref{R5}` (`exists_counterexample_nonlinErrorSplitE2_bound`)
and its sharp `h`-dependent norm repair (`scaledL2Norm_nonlinErrorSplitE2_le`).
-/

@[expose] public section

open scoped Matrix Topology

namespace Papers.arxiv_2503_03525

/-! ### 1. Regularity Bundle and Explicit Error Constants -/

/-- Slice regularity and uniform derivative boundedness assumptions on `[0, 1] × [0, T]` used in
the discretization error analysis (`u` is `C^4` in `x`, `C^2` in `t`, with bounded spatial
derivatives up to order `4` and temporal derivatives up to order `2`). -/
def IsSmoothRadialHMHFProfile (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 4 (fun x ↦ u x t) (Set.Icc 0 1)) ∧
    (∀ x ∈ Set.Icc 0 1, ContDiffOn ℝ 2 (fun t ↦ u x t) (Set.Icc 0 T)) ∧
    (∀ j ≤ 4,
      BddAbove ((fun p : ℝ × ℝ ↦ |partialX j u p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T))) ∧
    (∀ j ≤ 2,
      BddAbove ((fun p : ℝ × ℝ ↦ |partialT T j u p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T)))

/-- Definitional unfolding of `IsSmoothRadialHMHFProfile`. -/
theorem isSmoothRadialHMHFProfile_def (T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsSmoothRadialHMHFProfile T u ↔
      (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 4 (fun x ↦ u x t) (Set.Icc 0 1)) ∧
        (∀ x ∈ Set.Icc 0 1, ContDiffOn ℝ 2 (fun t ↦ u x t) (Set.Icc 0 T)) ∧
        (∀ j ≤ 4,
          BddAbove ((fun p : ℝ × ℝ ↦ |partialX j u p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T))) ∧
        (∀ j ≤ 2,
          BddAbove ((fun p : ℝ × ℝ ↦ |partialT T j u p.1 p.2|) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 T))) :=
  Iff.rfl

/-- Global `C^4` regularity of `u.uncurry` implies `IsSmoothRadialHMHFProfile T u`. -/
theorem isSmoothRadialHMHFProfile_of_contDiff (T : ℝ) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 4 u.uncurry) : IsSmoothRadialHMHFProfile T u :=
  bddAbove_partialX_and_partialT_of_contDiff T hu

/-- Explicit constant `(4 / 3) * c₁^2 * ‖u_t‖_∞` bounding `‖E₁‖_{2, h} / Δt` in `\eqref{erreq5}`. -/
noncomputable def hmhfFirstSpaceLinConst (T : ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  (4 / 3) * partialXSupNorm 1 T u ^ 2 * partialTSupNorm 1 T u

/-- Definitional unfolding of `hmhfFirstSpaceLinConst`. -/
theorem hmhfFirstSpaceLinConst_def (T : ℝ) (u : ℝ → ℝ → ℝ) :
    hmhfFirstSpaceLinConst T u = (4 / 3) * partialXSupNorm 1 T u ^ 2 * partialTSupNorm 1 T u := rfl

theorem hmhfFirstSpaceLinConst_nonneg (T : ℝ) (u : ℝ → ℝ → ℝ) :
    0 ≤ hmhfFirstSpaceLinConst T u := by
  rw [hmhfFirstSpaceLinConst_def]
  have hx1 := partialXSupNorm_nonneg 1 T u
  have ht1 := partialTSupNorm_nonneg 1 T u
  positivity

/-- Sharp repaired `h`-dependent constant `(4 / 3) * max c₁ d_α * c₁ * h^(α - 1)` bounding
`‖E₂‖_{2, h} / ‖e^n‖_{D, h}` in the standalone inequality `\eqref{R5}`. -/
noncomputable def hmhfPointwiseE2Const (T α dα h : ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  (4 / 3) * max (partialXSupNorm 1 T u) dα * partialXSupNorm 1 T u * h ^ (α - 1)

/-- Definitional unfolding of `hmhfPointwiseE2Const`. -/
theorem hmhfPointwiseE2Const_def (T α dα h : ℝ) (u : ℝ → ℝ → ℝ) :
    hmhfPointwiseE2Const T α dα h u =
      (4 / 3) * max (partialXSupNorm 1 T u) dα * partialXSupNorm 1 T u * h ^ (α - 1) := rfl

theorem hmhfPointwiseE2Const_nonneg (T α dα : ℝ) {h : ℝ} (hh : 0 ≤ h) (u : ℝ → ℝ → ℝ) :
    0 ≤ hmhfPointwiseE2Const T α dα h u := by
  rw [hmhfPointwiseE2Const_def]
  have hx1 := partialXSupNorm_nonneg 1 T u
  have hmax : 0 ≤ max (partialXSupNorm 1 T u) dα := hx1.trans (le_max_left _ _)
  have hrp : 0 ≤ h ^ (α - 1) := Real.rpow_nonneg hh _
  positivity

/-- Mesh-independent spatial linearization constant `(4 / 3) * max c₁ d_α * c₁` governing the
`E₂` inner-product estimate via discrete radial Hardy–Poincaré coercivity. -/
noncomputable def hmhfSecondSpaceLinConst (T dα : ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  (4 / 3) * max (partialXSupNorm 1 T u) dα * partialXSupNorm 1 T u

/-- Definitional unfolding of `hmhfSecondSpaceLinConst`. -/
theorem hmhfSecondSpaceLinConst_def (T dα : ℝ) (u : ℝ → ℝ → ℝ) :
    hmhfSecondSpaceLinConst T dα u =
      (4 / 3) * max (partialXSupNorm 1 T u) dα * partialXSupNorm 1 T u := rfl

theorem hmhfSecondSpaceLinConst_nonneg (T dα : ℝ) (u : ℝ → ℝ → ℝ) :
    0 ≤ hmhfSecondSpaceLinConst T dα u := by
  rw [hmhfSecondSpaceLinConst_def]
  have hx1 := partialXSupNorm_nonneg 1 T u
  have hmax : 0 ≤ max (partialXSupNorm 1 T u) dα := hx1.trans (le_max_left _ _)
  positivity

/-- Explicit truncation-error constant combining temporal, fourth-order spatial, and logarithmic
third-order spatial discretization bounds in `\eqref{eq7}`. -/
noncomputable def hmhfTruncConst (T : ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 2) * partialTSupNorm 2 T u +
    (1 / Real.sqrt (Real.log 2) + 1) *
      ((1 / 12) * partialXSupNorm 4 T u +
        (1 / 6) * Real.sqrt (1 / Real.log 2 + 1) * partialXSupNorm 3 T u)

/-- Definitional unfolding of `hmhfTruncConst`. -/
theorem hmhfTruncConst_def (T : ℝ) (u : ℝ → ℝ → ℝ) :
    hmhfTruncConst T u =
      (1 / 2) * partialTSupNorm 2 T u +
        (1 / Real.sqrt (Real.log 2) + 1) *
          ((1 / 12) * partialXSupNorm 4 T u +
            (1 / 6) * Real.sqrt (1 / Real.log 2 + 1) * partialXSupNorm 3 T u) := rfl

theorem hmhfTruncConst_nonneg (T : ℝ) (u : ℝ → ℝ → ℝ) : 0 ≤ hmhfTruncConst T u := by
  rw [hmhfTruncConst_def]
  have ht2 := partialTSupNorm_nonneg 2 T u
  have hx4 := partialXSupNorm_nonneg 4 T u
  have hx3 := partialXSupNorm_nonneg 3 T u
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  positivity

/-- Explicit `(h, Δt)`-independent core error constant in Theorem `\label{mainthm}`
(`\eqref{optboound}`), depending only on `T`, `α`, `d_α`, `‖∂_x^j u‖_∞` (`j ≤ 4`), and
`‖∂_t^j u‖_∞` (`j ≤ 2`). -/
noncomputable def hmhfCoreErrorConst (T α dα : ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  Real.sqrt 2 * T *
    Real.exp (1 / 2 + hmhfSecondSpaceLinConst T dα u ^ 2 * T / (2 * (2 * α - 1))) *
    (hmhfFirstSpaceLinConst T u + hmhfTruncConst T u)

/-- Definitional unfolding of `hmhfCoreErrorConst`. -/
theorem hmhfCoreErrorConst_def (T α dα : ℝ) (u : ℝ → ℝ → ℝ) :
    hmhfCoreErrorConst T α dα u =
      Real.sqrt 2 * T *
        Real.exp (1 / 2 + hmhfSecondSpaceLinConst T dα u ^ 2 * T / (2 * (2 * α - 1))) *
        (hmhfFirstSpaceLinConst T u + hmhfTruncConst T u) := rfl

theorem hmhfCoreErrorConst_nonneg {T : ℝ} (hT : 0 ≤ T) (α dα : ℝ) (u : ℝ → ℝ → ℝ) :
    0 ≤ hmhfCoreErrorConst T α dα u := by
  rw [hmhfCoreErrorConst_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hT) (Real.exp_pos _).le)
    (add_nonneg (hmhfFirstSpaceLinConst_nonneg T u) (hmhfTruncConst_nonneg T u))

/-- Explicit `(h, Δt)`-independent global constant `c` in Theorem `\label{mainthm}`
(`\eqref{optboound}`) and Lemma `\label{energy_lemma}` (`\eqref{diss1}`), depending only on `T`,
`α`, `d_α`, `‖∂_x^j u‖_∞` (`j ≤ 4`), and `‖∂_t^j u‖_∞` (`j ≤ 2`). -/
noncomputable def hmhfErrorConst (T α dα : ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  hmhfCoreErrorConst T α dα u + (1 / 2) * partialTSupNorm 1 T u

/-- Definitional unfolding of `hmhfErrorConst`. -/
theorem hmhfErrorConst_def (T α dα : ℝ) (u : ℝ → ℝ → ℝ) :
    hmhfErrorConst T α dα u =
      hmhfCoreErrorConst T α dα u + (1 / 2) * partialTSupNorm 1 T u := rfl

theorem hmhfCoreErrorConst_le_hmhfErrorConst (T α dα : ℝ) (u : ℝ → ℝ → ℝ) :
    hmhfCoreErrorConst T α dα u ≤ hmhfErrorConst T α dα u := by
  rw [hmhfErrorConst_def]
  linarith [partialTSupNorm_nonneg 1 T u]

theorem hmhfErrorConst_nonneg {T : ℝ} (hT : 0 ≤ T) (α dα : ℝ) (u : ℝ → ℝ → ℝ) :
    0 ≤ hmhfErrorConst T α dα u :=
  (hmhfCoreErrorConst_nonneg hT α dα u).trans (hmhfCoreErrorConst_le_hmhfErrorConst T α dα u)

/-! ### 2. Linearization Splitting `\eqref{splitE}` and Scaled Error Recursion `\eqref{erreq8}` -/

/-- First linearization splitting term
`E₁ = (G(u(t_{n+1})) - G(u(t_n))) * D^(-3/2) *ᵥ u(t_{n+1})` in `\eqref{splitE}`. -/
noncomputable def nonlinErrorSplitE1 (N : ℕ) (T : ℝ) (M : ℕ) (u : ℝ → ℝ → ℝ) (n : ℕ) :
    Fin N → ℝ :=
  ((nonlinDiagMatrix (gridRestrict N (fun x ↦ u x (timeNode T M (n + 1)))) -
      nonlinDiagMatrix (gridRestrict N (fun x ↦ u x (timeNode T M n)))) *
    gridDiagPow N (-3 / 2)) *ᵥ gridRestrict N (fun x ↦ u x (timeNode T M (n + 1)))

/-- Definitional unfolding of `nonlinErrorSplitE1`. -/
theorem nonlinErrorSplitE1_def (N : ℕ) (T : ℝ) (M : ℕ) (u : ℝ → ℝ → ℝ) (n : ℕ) :
    nonlinErrorSplitE1 N T M u n =
      ((nonlinDiagMatrix (gridRestrict N (fun x ↦ u x (timeNode T M (n + 1)))) -
          nonlinDiagMatrix (gridRestrict N (fun x ↦ u x (timeNode T M n)))) *
        gridDiagPow N (-3 / 2)) *ᵥ gridRestrict N (fun x ↦ u x (timeNode T M (n + 1))) := rfl

/-- Second linearization splitting term
`E₂ = (G(u(t_n)) - G(u^n)) * D^(-3/2) *ᵥ u(t_{n+1})` in `\eqref{splitE}`. -/
noncomputable def nonlinErrorSplitE2 (N : ℕ) (T : ℝ) (M : ℕ) (u : ℝ → ℝ → ℝ)
    (uSeq : ℕ → Fin N → ℝ) (n : ℕ) : Fin N → ℝ :=
  ((nonlinDiagMatrix (gridRestrict N (fun x ↦ u x (timeNode T M n))) -
      nonlinDiagMatrix (uSeq n)) *
    gridDiagPow N (-3 / 2)) *ᵥ gridRestrict N (fun x ↦ u x (timeNode T M (n + 1)))

/-- Definitional unfolding of `nonlinErrorSplitE2`. -/
theorem nonlinErrorSplitE2_def (N : ℕ) (T : ℝ) (M : ℕ) (u : ℝ → ℝ → ℝ)
    (uSeq : ℕ → Fin N → ℝ) (n : ℕ) :
    nonlinErrorSplitE2 N T M u uSeq n =
      ((nonlinDiagMatrix (gridRestrict N (fun x ↦ u x (timeNode T M n))) -
          nonlinDiagMatrix (uSeq n)) *
        gridDiagPow N (-3 / 2)) *ᵥ gridRestrict N (fun x ↦ u x (timeNode T M (n + 1))) := rfl

/-- Third linearization splitting term
`E₃ = G(u^n) * D^(-3/2) *ᵥ e^{n+1}` in `\eqref{splitE}`. -/
noncomputable def nonlinErrorSplitE3 (N : ℕ) (T : ℝ) (M : ℕ) (u : ℝ → ℝ → ℝ)
    (uSeq : ℕ → Fin N → ℝ) (n : ℕ) : Fin N → ℝ :=
  (nonlinDiagMatrix (uSeq n) * gridDiagPow N (-3 / 2)) *ᵥ
    discretizationError N T M u uSeq (n + 1)

/-- Definitional unfolding of `nonlinErrorSplitE3`. -/
theorem nonlinErrorSplitE3_def (N : ℕ) (T : ℝ) (M : ℕ) (u : ℝ → ℝ → ℝ)
    (uSeq : ℕ → Fin N → ℝ) (n : ℕ) :
    nonlinErrorSplitE3 N T M u uSeq n =
      (nonlinDiagMatrix (uSeq n) * gridDiagPow N (-3 / 2)) *ᵥ
        discretizationError N T M u uSeq (n + 1) := rfl

/-- Exact linearization identity `\eqref{splitE}`:
`D^(1/2) *ᵥ (G(u(t_{n+1})) D⁻² u(t_{n+1}) - G(u^n) D⁻² u^{n+1}) = E₁ + E₂ + E₃`. -/
theorem gridDiagPow_half_mulVec_nonlinDiff_eq_split (N : ℕ) (T : ℝ) (M : ℕ) (u : ℝ → ℝ → ℝ)
    (uSeq : ℕ → Fin N → ℝ) (n : ℕ) :
    gridDiagPow N (1 / 2) *ᵥ
        ((nonlinDiagMatrix (gridRestrict N (fun x ↦ u x (timeNode T M (n + 1)))) *
            gridDiagPow N (-2)) *ᵥ gridRestrict N (fun x ↦ u x (timeNode T M (n + 1))) -
          (nonlinDiagMatrix (uSeq n) * gridDiagPow N (-2)) *ᵥ uSeq (n + 1)) =
      nonlinErrorSplitE1 N T M u n + nonlinErrorSplitE2 N T M u uSeq n +
        nonlinErrorSplitE3 N T M u uSeq n := by
  ext i
  simp only [nonlinErrorSplitE1_def, nonlinErrorSplitE2_def, nonlinErrorSplitE3_def,
    discretizationError_def, nonlinDiagMatrix_def, gridDiagPow_def,
    Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal,
    Pi.sub_apply, Pi.add_apply, gridRestrict_apply]
  have hxi : 0 < gridPoint N i := gridPoint_pos N i
  have hrp : (gridPoint N i) ^ (1 / 2 : ℝ) * (gridPoint N i) ^ (-2 : ℝ) =
      (gridPoint N i) ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_add hxi]
    norm_num
  set g1 := hmhfNonlinFactor (u (gridPoint N i) (timeNode T M (n + 1)))
  set g0 := hmhfNonlinFactor (u (gridPoint N i) (timeNode T M n))
  set gn := hmhfNonlinFactor (uSeq n i)
  set v1 := u (gridPoint N i) (timeNode T M (n + 1))
  set vn := uSeq (n + 1) i
  calc
    (gridPoint N i) ^ (1 / 2 : ℝ) *
        (g1 * (gridPoint N i) ^ (-2 : ℝ) * v1 - gn * (gridPoint N i) ^ (-2 : ℝ) * vn)
      = ((gridPoint N i) ^ (1 / 2 : ℝ) * (gridPoint N i) ^ (-2 : ℝ)) * (g1 * v1 - gn * vn) := by
          ring
    _ = (gridPoint N i) ^ (-3 / 2 : ℝ) * (g1 * v1 - gn * vn) := by rw [hrp]
    _ = (g1 - g0) * (gridPoint N i) ^ (-3 / 2 : ℝ) * v1 +
          (g0 - gn) * (gridPoint N i) ^ (-3 / 2 : ℝ) * v1 +
          gn * (gridPoint N i) ^ (-3 / 2 : ℝ) * (v1 - vn) := by ring

/-- Scaled error propagation equation `\eqref{erreq8}` for `D^(1/2) *ᵥ e^{n+1}` under inhomogeneous
outer boundary datum `b`. -/
theorem scaled_discretizationError_step_eq_of_isInhomogeneous (N : ℕ) {T b : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsInhomogeneousRadialHMHFSolution T b u₀ u) {M : ℕ}
    {uSeq : ℕ → Fin N → ℝ} (hsol : IsInhomogeneousDiscreteHMHFSolution N M T b u₀ uSeq) {n : ℕ}
    (hM : 0 < M) (hn : n < M) :
    symmStepMatrix N (timeStep T M) (uSeq n) *ᵥ
        (gridDiagPow N (1 / 2) *ᵥ discretizationError N T M u uSeq (n + 1)) =
      gridDiagPow N (1 / 2) *ᵥ discretizationError N T M u uSeq n -
        timeStep T M • (nonlinErrorSplitE1 N T M u n + nonlinErrorSplitE2 N T M u uSeq n) -
        (timeStep T M) ^ 2 • (gridDiagPow N (1 / 2) *ᵥ timeTruncError N T M u n) +
        (timeStep T M * meshStep N ^ 2) •
          (gridDiagPow N (1 / 2) *ᵥ secondSpaceTruncError N b u (timeNode T M (n + 1))) +
        (timeStep T M * meshStep N ^ 2) •
          (gridDiagPow N (-1 / 2) *ᵥ firstSpaceTruncError N b u (timeNode T M (n + 1))) := by
  have hT : 0 < T := ((isInhomogeneousRadialHMHFSolution_def T b u₀ u).mp hu).1
  have hdt : timeStep T M ≠ 0 := (timeStep_pos hT hM).ne'
  have hstep := discretizationError_step_eq_of_isInhomogeneous N hu hsol hM hn
  have hsplit := gridDiagPow_half_mulVec_nonlinDiff_eq_split N T M u uSeq n
  ext i
  have hi := congrFun hstep i
  have hsi := congrFun hsplit i
  simp only [symmStepMatrix_def, symmSpatialMatrix_def, nonlinErrorSplitE3_def,
    Matrix.mulVec_mulVec, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.add_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi hsi ⊢
  have hlin : ((gridDiagPow N (1 / 2) * radialLinearMatrix N * gridDiagPow N (-1 / 2) *
      gridDiagPow N (1 / 2)) *ᵥ discretizationError N T M u uSeq (n + 1)) i =
      (gridDiagPow N (1 / 2) *ᵥ
        (radialLinearMatrix N *ᵥ discretizationError N T M u uSeq (n + 1))) i := by
    rw [Matrix.mul_assoc (gridDiagPow N (1 / 2) * radialLinearMatrix N),
      gridDiagPow_mul_gridDiagPow, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, gridDiagPow_zero,
      Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hnonlin : ((nonlinDiagMatrix (uSeq n) * gridDiagPow N (-2) * gridDiagPow N (1 / 2)) *ᵥ
      discretizationError N T M u uSeq (n + 1)) i =
      ((nonlinDiagMatrix (uSeq n) * gridDiagPow N (-3 / 2)) *ᵥ
        discretizationError N T M u uSeq (n + 1)) i := by
    rw [Matrix.mul_assoc (nonlinDiagMatrix (uSeq n)),
      gridDiagPow_mul_gridDiagPow, show (-2 : ℝ) + 1 / 2 = -3 / 2 by ring]
  have hfirst : (gridDiagPow N (-1 / 2) *ᵥ firstSpaceTruncError N b u (timeNode T M (n + 1))) i =
      (gridDiagPow N (1 / 2) *ᵥ
        (gridDiagPow N (-1) *ᵥ firstSpaceTruncError N b u (timeNode T M (n + 1)))) i := by
    rw [Matrix.mulVec_mulVec, gridDiagPow_mul_gridDiagPow, show (1 / 2 : ℝ) + -1 = -1 / 2 by ring]
  rw [hlin, hnonlin, hfirst]
  set e0 := (gridDiagPow N (1 / 2) *ᵥ discretizationError N T M u uSeq n) i
  set e1 := (gridDiagPow N (1 / 2) *ᵥ discretizationError N T M u uSeq (n + 1)) i
  set cterm := (gridDiagPow N (1 / 2) *ᵥ
    (radialLinearMatrix N *ᵥ discretizationError N T M u uSeq (n + 1))) i
  set E1i := nonlinErrorSplitE1 N T M u n i
  set E2i := nonlinErrorSplitE2 N T M u uSeq n i
  set E3i := ((nonlinDiagMatrix (uSeq n) * gridDiagPow N (-3 / 2)) *ᵥ
    discretizationError N T M u uSeq (n + 1)) i
  set tti := (gridDiagPow N (1 / 2) *ᵥ timeTruncError N T M u n) i
  set s2i := (gridDiagPow N (1 / 2) *ᵥ secondSpaceTruncError N b u (timeNode T M (n + 1))) i
  set s1i := (gridDiagPow N (1 / 2) *ᵥ
    (gridDiagPow N (-1) *ᵥ firstSpaceTruncError N b u (timeNode T M (n + 1)))) i
  have hlhs : e1 - e0 =
      timeStep T M * ((gridPoint N i) ^ (1 / 2 : ℝ) * (1 / timeStep T M *
        (discretizationError N T M u uSeq (n + 1) i -
          discretizationError N T M u uSeq n i))) := by
    dsimp [e1, e0]
    simp only [gridDiagPow_mulVec_apply, discretizationError_apply]
    field_simp [hdt]
  have hscaled : e1 - e0 =
      timeStep T M * (-cterm - (E1i + E2i + E3i) - timeStep T M * tti +
        meshStep N ^ 2 * s2i + meshStep N ^ 2 * s1i) := by
    have hmul := congrArg (fun z : ℝ ↦ (gridPoint N i) ^ (1 / 2 : ℝ) * z) hi
    simp only [gridDiagPow_mulVec_apply] at hmul hsi ⊢
    rw [hlhs, hmul]
    congr 1
    dsimp [cterm, E1i, E2i, E3i, tti, s2i, s1i]
    simp only [gridDiagPow_mulVec_apply]
    calc
      (gridPoint N i) ^ (1 / 2 : ℝ) *
          (-(radialLinearMatrix N *ᵥ discretizationError N T M u uSeq (n + 1)) i -
            (((nonlinDiagMatrix (gridRestrict N fun x ↦ u x (timeNode T M (n + 1))) *
                gridDiagPow N (-2)) *ᵥ
              gridRestrict N fun x ↦ u x (timeNode T M (n + 1))) i -
              ((nonlinDiagMatrix (uSeq n) * gridDiagPow N (-2)) *ᵥ uSeq (n + 1)) i) -
            timeStep T M * timeTruncError N T M u n i +
            meshStep N ^ 2 * secondSpaceTruncError N b u (timeNode T M (n + 1)) i +
            meshStep N ^ 2 *
              ((gridPoint N i) ^ (-1 : ℝ) * firstSpaceTruncError N b u (timeNode T M (n + 1)) i))
        = -((gridPoint N i) ^ (1 / 2 : ℝ) *
              (radialLinearMatrix N *ᵥ discretizationError N T M u uSeq (n + 1)) i) -
            (gridPoint N i) ^ (1 / 2 : ℝ) *
              (((nonlinDiagMatrix (gridRestrict N fun x ↦ u x (timeNode T M (n + 1))) *
                  gridDiagPow N (-2)) *ᵥ
                gridRestrict N fun x ↦ u x (timeNode T M (n + 1))) -
                (nonlinDiagMatrix (uSeq n) * gridDiagPow N (-2)) *ᵥ uSeq (n + 1)) i -
            timeStep T M * ((gridPoint N i) ^ (1 / 2 : ℝ) * timeTruncError N T M u n i) +
            meshStep N ^ 2 *
              ((gridPoint N i) ^ (1 / 2 : ℝ) *
                secondSpaceTruncError N b u (timeNode T M (n + 1)) i) +
            meshStep N ^ 2 *
              ((gridPoint N i) ^ (1 / 2 : ℝ) *
                ((gridPoint N i) ^ (-1 : ℝ) *
                  firstSpaceTruncError N b u (timeNode T M (n + 1)) i)) := by
          simp only [Pi.sub_apply]
          ring
      _ = _ := by rw [hsi]
  calc
    e1 + timeStep T M * (cterm + E3i)
      = (e1 - e0) + e0 + timeStep T M * (cterm + E3i) := by ring
    _ = _ := by rw [hscaled]; ring

/-- Scaled error propagation equation `\eqref{erreq8}` for the homogeneous scheme. -/
theorem scaled_discretizationError_step_eq (N : ℕ) {T : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsRadialHMHFSolution T u₀ u) {M : ℕ} {uSeq : ℕ → Fin N → ℝ}
    (hsol : IsDiscreteHMHFSolution N M T u₀ uSeq) {n : ℕ} (hM : 0 < M) (hn : n < M) :
    symmStepMatrix N (timeStep T M) (uSeq n) *ᵥ
        (gridDiagPow N (1 / 2) *ᵥ discretizationError N T M u uSeq (n + 1)) =
      gridDiagPow N (1 / 2) *ᵥ discretizationError N T M u uSeq n -
        timeStep T M • (nonlinErrorSplitE1 N T M u n + nonlinErrorSplitE2 N T M u uSeq n) -
        (timeStep T M) ^ 2 • (gridDiagPow N (1 / 2) *ᵥ timeTruncError N T M u n) +
        (timeStep T M * meshStep N ^ 2) •
          (gridDiagPow N (1 / 2) *ᵥ secondSpaceTruncError N 0 u (timeNode T M (n + 1))) +
        (timeStep T M * meshStep N ^ 2) •
          (gridDiagPow N (-1 / 2) *ᵥ firstSpaceTruncError N 0 u (timeNode T M (n + 1))) :=
  scaled_discretizationError_step_eq_of_isInhomogeneous N ((isRadialHMHFSolution_def T u₀ u).mp hu)
    ((isInhomogeneousDiscreteHMHFSolution_zero_iff N M T u₀ uSeq).mpr hsol) hM hn

/-! ### 3. Linearization Estimates `\eqref{erreq5}` & `\eqref{R5}` and One-Step Recursion -/

private lemma rpow_neg_three_halves_eq (N : ℕ) (i : Fin N) :
    (gridPoint N i) ^ (-3 / 2 : ℝ) = (gridPoint N i) ^ (-1 / 2 : ℝ) * (gridPoint N i)⁻¹ := by
  have hxi : 0 < gridPoint N i := gridPoint_pos N i
  rw [← Real.rpow_neg_one, ← Real.rpow_add hxi]
  norm_num

private lemma rpow_neg_half_le_inv (N : ℕ) (i : Fin N) :
    (gridPoint N i) ^ (-1 / 2 : ℝ) ≤ (gridPoint N i)⁻¹ := by
  have hxi_pos : 0 < gridPoint N i := gridPoint_pos N i
  have hxi_le : gridPoint N i ≤ 1 := gridPoint_le_one N i
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge hxi_pos hxi_le (by norm_num)

/-- Bound `\eqref{erreq5}`: `‖E₁‖_{2, h} ≤ hmhfFirstSpaceLinConst T u * Δt`. -/
theorem scaledL2Norm_nonlinErrorSplitE1_le (N : ℕ) {T b : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsInhomogeneousRadialHMHFSolution T b u₀ u) (hreg : IsSmoothRadialHMHFProfile T u)
    {M n : ℕ} (hM : 0 < M) (hn : n < M) :
    scaledL2Norm (nonlinErrorSplitE1 N T M u n) ≤ hmhfFirstSpaceLinConst T u * timeStep T M := by
  rcases (isInhomogeneousRadialHMHFSolution_def T b u₀ u).mp hu with ⟨hT, -, -, -, -, -, -, hbc, -⟩
  rcases hreg with ⟨hx_reg, ht_reg, hx_bdd, ht_bdd⟩
  have hdt_pos : 0 < timeStep T M := timeStep_pos hT hM
  have ht0 : timeNode T M n ∈ Set.Icc 0 T := timeNode_mem_Icc hT.le hM hn.le
  have ht1 : timeNode T M (n + 1) ∈ Set.Icc 0 T :=
    timeNode_mem_Icc hT.le hM (Nat.succ_le_of_lt hn)
  have hslope0 : ‖gridDiagPow N (-1) *ᵥ gridRestrict N (fun x ↦ u x (timeNode T M n))‖ ≤
      partialXSupNorm 1 T u :=
    norm_gridDiagPow_neg_one_gridRestrict_le N ht0 (hbc _ ht0).1
      ((hx_reg _ ht0).of_le (by norm_num)) (hx_bdd 1 (by decide))
  have hslope1 : ‖gridDiagPow N (-1) *ᵥ gridRestrict N (fun x ↦ u x (timeNode T M (n + 1)))‖ ≤
      partialXSupNorm 1 T u :=
    norm_gridDiagPow_neg_one_gridRestrict_le N ht1 (hbc _ ht1).1
      ((hx_reg _ ht1).of_le (by norm_num)) (hx_bdd 1 (by decide))
  have htdiff :
      ‖gridRestrict N (fun x ↦ u x (timeNode T M (n + 1))) -
        gridRestrict N (fun x ↦ u x (timeNode T M n))‖ ≤
        timeStep T M * partialTSupNorm 1 T u :=
    norm_gridRestrict_timeNode_succ_sub_le N hT hM hn (fun x hx ↦ (ht_reg x hx).of_le (by norm_num))
      (ht_bdd 1 (by decide))
  have hc1_nn : 0 ≤ partialXSupNorm 1 T u := partialXSupNorm_nonneg 1 T u
  have hct_nn : 0 ≤ partialTSupNorm 1 T u := partialTSupNorm_nonneg 1 T u
  refine (scaledL2Norm_le_norm _).trans ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (hmhfFirstSpaceLinConst_nonneg T u)
    hdt_pos.le)).mpr fun i ↦ ?_
  set x_i : ℝ := gridPoint N i
  set u1 := u x_i (timeNode T M (n + 1))
  set u0 := u x_i (timeNode T M n)
  have hxi_pos : 0 < x_i := gridPoint_pos N i
  have hu1_div : x_i⁻¹ * |u1| ≤ partialXSupNorm 1 T u := by
    have h := norm_le_pi_norm
      (gridDiagPow N (-1) *ᵥ gridRestrict N (fun x ↦ u x (timeNode T M (n + 1)))) i
    rw [Real.norm_eq_abs, gridDiagPow_mulVec_apply, gridRestrict_apply, Real.rpow_neg_one,
      abs_mul, abs_of_pos (inv_pos.mpr hxi_pos)] at h
    exact h.trans hslope1
  have hu0_div : x_i⁻¹ * |u0| ≤ partialXSupNorm 1 T u := by
    have h := norm_le_pi_norm
      (gridDiagPow N (-1) *ᵥ gridRestrict N (fun x ↦ u x (timeNode T M n))) i
    rw [Real.norm_eq_abs, gridDiagPow_mulVec_apply, gridRestrict_apply, Real.rpow_neg_one,
      abs_mul, abs_of_pos (inv_pos.mpr hxi_pos)] at h
    exact h.trans hslope0
  have hudiff_i : |u1 - u0| ≤ timeStep T M * partialTSupNorm 1 T u := by
    have h := norm_le_pi_norm
      (gridRestrict N (fun x ↦ u x (timeNode T M (n + 1))) -
        gridRestrict N (fun x ↦ u x (timeNode T M n))) i
    rw [Real.norm_eq_abs, Pi.sub_apply, gridRestrict_apply, gridRestrict_apply] at h
    exact h.trans htdiff
  have hmax_div : x_i⁻¹ * max |u1| |u0| ≤ partialXSupNorm 1 T u := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hxi_pos.le)]
    exact max_le hu1_div hu0_div
  have hg_scaled : x_i⁻¹ * |hmhfNonlinFactor u1 - hmhfNonlinFactor u0| ≤
      (4 / 3) * partialXSupNorm 1 T u * (timeStep T M * partialTSupNorm 1 T u) := by
    have h1 : x_i⁻¹ * |hmhfNonlinFactor u1 - hmhfNonlinFactor u0| ≤
        x_i⁻¹ * ((4 / 3) * max |u1| |u0| * |u1 - u0|) :=
      mul_le_mul_of_nonneg_left (abs_hmhfNonlinFactor_sub_le u1 u0) (inv_nonneg.mpr hxi_pos.le)
    have h2 : x_i⁻¹ * ((4 / 3) * max |u1| |u0| * |u1 - u0|) =
        (4 / 3) * (x_i⁻¹ * max |u1| |u0|) * |u1 - u0| := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hmax_div (by norm_num))
      hudiff_i (abs_nonneg _) (by positivity))
  simp only [Real.norm_eq_abs, nonlinErrorSplitE1_def, nonlinDiagMatrix_def, gridDiagPow_def,
    Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal,
    gridRestrict_apply]
  rw [abs_mul, abs_mul, rpow_neg_three_halves_eq N i,
    abs_of_pos (by positivity : 0 < x_i ^ (-1 / 2 : ℝ) * x_i⁻¹)]
  have hfactor : |hmhfNonlinFactor u1 - hmhfNonlinFactor u0| *
      (x_i ^ (-1 / 2 : ℝ) * x_i⁻¹) * |u1| =
      (x_i ^ (-1 / 2 : ℝ) * |hmhfNonlinFactor u1 - hmhfNonlinFactor u0|) * (x_i⁻¹ * |u1|) := by
    ring
  rw [hfactor]
  have hleft : x_i ^ (-1 / 2 : ℝ) * |hmhfNonlinFactor u1 - hmhfNonlinFactor u0| ≤
      (4 / 3) * partialXSupNorm 1 T u * (timeStep T M * partialTSupNorm 1 T u) :=
    (mul_le_mul_of_nonneg_right (rpow_neg_half_le_inv N i) (abs_nonneg _)).trans hg_scaled
  exact (mul_le_mul hleft hu1_div (by positivity) (by positivity)).trans_eq
    (by rw [hmhfFirstSpaceLinConst_def]; ring)

/-- Coordinatewise upper bound on `|nonlinErrorSplitE2 N T M u uSeq n i|` in terms of the
mesh-independent constant `hmhfSecondSpaceLinConst T dα u` and the radial weight `x_i^(α - 1)`. -/
theorem abs_nonlinErrorSplitE2_apply_le (N : ℕ) {T b α dα : ℝ}
    (hα : α ∈ Set.Ioo (1 / 2) 1) {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsInhomogeneousRadialHMHFSolution T b u₀ u) (hreg : IsSmoothRadialHMHFProfile T u)
    {M n : ℕ} (hM : 0 < M) (hn : n < M) {uSeq : ℕ → Fin N → ℝ}
    (hbound : ∀ i : Fin N, (gridPoint N i) ^ (-α) * |uSeq n i| ≤ dα) (i : Fin N) :
    |nonlinErrorSplitE2 N T M u uSeq n i| ≤
      hmhfSecondSpaceLinConst T dα u * (gridPoint N i) ^ (α - 1) *
        ((gridPoint N i) ^ (1 / 2 : ℝ) * |discretizationError N T M u uSeq n i|) := by
  rcases (isInhomogeneousRadialHMHFSolution_def T b u₀ u).mp hu with ⟨hT, -, -, -, -, -, -, hbc, -⟩
  rcases hreg with ⟨hx_reg, -, hx_bdd, -⟩
  have ht0 : timeNode T M n ∈ Set.Icc 0 T := timeNode_mem_Icc hT.le hM hn.le
  have ht1 : timeNode T M (n + 1) ∈ Set.Icc 0 T :=
    timeNode_mem_Icc hT.le hM (Nat.succ_le_of_lt hn)
  have hslope0 : ‖gridDiagPow N (-1) *ᵥ gridRestrict N (fun x ↦ u x (timeNode T M n))‖ ≤
      partialXSupNorm 1 T u :=
    norm_gridDiagPow_neg_one_gridRestrict_le N ht0 (hbc _ ht0).1
      ((hx_reg _ ht0).of_le (by norm_num)) (hx_bdd 1 (by decide))
  have hslope1 : ‖gridDiagPow N (-1) *ᵥ gridRestrict N (fun x ↦ u x (timeNode T M (n + 1)))‖ ≤
      partialXSupNorm 1 T u :=
    norm_gridDiagPow_neg_one_gridRestrict_le N ht1 (hbc _ ht1).1
      ((hx_reg _ ht1).of_le (by norm_num)) (hx_bdd 1 (by decide))
  set x_i : ℝ := gridPoint N i
  set u0 := u x_i (timeNode T M n)
  set u1 := u x_i (timeNode T M (n + 1))
  set un := uSeq n i
  set ei := discretizationError N T M u uSeq n i
  have hxi_pos : 0 < x_i := gridPoint_pos N i
  have hxi_le : x_i ≤ 1 := gridPoint_le_one N i
  have hu0_div : x_i⁻¹ * |u0| ≤ partialXSupNorm 1 T u := by
    have h := norm_le_pi_norm
      (gridDiagPow N (-1) *ᵥ gridRestrict N (fun x ↦ u x (timeNode T M n))) i
    rw [Real.norm_eq_abs, gridDiagPow_mulVec_apply, gridRestrict_apply, Real.rpow_neg_one,
      abs_mul, abs_of_pos (inv_pos.mpr hxi_pos)] at h
    exact h.trans hslope0
  have hu1_div : x_i⁻¹ * |u1| ≤ partialXSupNorm 1 T u := by
    have h := norm_le_pi_norm
      (gridDiagPow N (-1) *ᵥ gridRestrict N (fun x ↦ u x (timeNode T M (n + 1)))) i
    rw [Real.norm_eq_abs, gridDiagPow_mulVec_apply, gridRestrict_apply, Real.rpow_neg_one,
      abs_mul, abs_of_pos (inv_pos.mpr hxi_pos)] at h
    exact h.trans hslope1
  have hu0_alpha : x_i ^ (-α) * |u0| ≤ partialXSupNorm 1 T u := by
    have hrp : x_i ^ (-α) ≤ x_i⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hxi_pos hxi_le (by linarith [hα.2])
    exact (mul_le_mul_of_nonneg_right hrp (abs_nonneg _)).trans hu0_div
  have hmax_alpha : x_i ^ (-α) * max |u0| |un| ≤ max (partialXSupNorm 1 T u) dα := by
    rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg hxi_pos.le _)]
    exact max_le (hu0_alpha.trans (le_max_left _ _)) ((hbound i).trans (le_max_right _ _))
  have hrp_split : x_i ^ (-3 / 2 : ℝ) = x_i ^ (-α) * x_i ^ (1 / 2 : ℝ) * x_i ^ (α - 2) := by
    rw [← Real.rpow_add hxi_pos, ← Real.rpow_add hxi_pos]
    congr 1; ring
  have hrp_alpha2 : x_i ^ (α - 2) = x_i ^ (α - 1) * x_i⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hxi_pos]
    congr 1; ring
  simp only [nonlinErrorSplitE2_def, nonlinDiagMatrix_def, gridDiagPow_def,
    Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal,
    gridRestrict_apply]
  rw [abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hxi_pos (-3 / 2 : ℝ)), hrp_split, hrp_alpha2]
  have h2 : |hmhfNonlinFactor u0 - hmhfNonlinFactor un| *
      (x_i ^ (-α) * x_i ^ (1 / 2 : ℝ) * (x_i ^ (α - 1) * x_i⁻¹)) * |u1| ≤
      ((4 / 3) * (x_i ^ (-α) * max |u0| |un|) * (x_i⁻¹ * |u1|) * x_i ^ (α - 1)) *
        (x_i ^ (1 / 2 : ℝ) * |ei|) := by
    have hlip := abs_hmhfNonlinFactor_sub_le u0 un
    have hnonneg : 0 ≤ ((4 / 3) * max |u0| |un| * |u0 - un| -
        |hmhfNonlinFactor u0 - hmhfNonlinFactor un|) *
        (x_i ^ (-α) * x_i ^ (1 / 2 : ℝ) * (x_i ^ (α - 1) * x_i⁻¹)) * |u1| :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hlip) (by positivity)) (abs_nonneg _)
    have hid : |hmhfNonlinFactor u0 - hmhfNonlinFactor un| *
        (x_i ^ (-α) * x_i ^ (1 / 2 : ℝ) * (x_i ^ (α - 1) * x_i⁻¹)) * |u1| =
        ((4 / 3) * (x_i ^ (-α) * max |u0| |un|) * (x_i⁻¹ * |u1|) * x_i ^ (α - 1)) *
          (x_i ^ (1 / 2 : ℝ) * |ei|) -
        ((4 / 3) * max |u0| |un| * |u0 - un| - |hmhfNonlinFactor u0 - hmhfNonlinFactor un|) *
          (x_i ^ (-α) * x_i ^ (1 / 2 : ℝ) * (x_i ^ (α - 1) * x_i⁻¹)) * |u1| := by
      dsimp [ei]; ring
    linarith
  have hc1_nn : 0 ≤ partialXSupNorm 1 T u := partialXSupNorm_nonneg 1 T u
  have hmax_nn : 0 ≤ max (partialXSupNorm 1 T u) dα := hc1_nn.trans (le_max_left _ _)
  refine h2.trans ?_
  rw [hmhfSecondSpaceLinConst_def]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hxi_pos.le _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hmax_alpha (by norm_num)) hu1_div
    (by positivity) (by positivity)

/-- Sharp repaired `h`-dependent norm bound for `\eqref{R5}` (`α ∈ (1 / 2, 1)`):
`‖E₂‖_{2, h} ≤ hmhfPointwiseE2Const T α dα (meshStep N) u * ‖e^n‖_{D, h}`. -/
theorem scaledL2Norm_nonlinErrorSplitE2_le (N : ℕ) {T b α dα : ℝ} (hα : α ∈ Set.Ioo (1 / 2) 1)
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsInhomogeneousRadialHMHFSolution T b u₀ u)
    (hreg : IsSmoothRadialHMHFProfile T u) {M n : ℕ} (hM : 0 < M) (hn : n < M)
    {uSeq : ℕ → Fin N → ℝ} (hbound : ∀ i : Fin N, (gridPoint N i) ^ (-α) * |uSeq n i| ≤ dα) :
    scaledL2Norm (nonlinErrorSplitE2 N T M u uSeq n) ≤
      hmhfPointwiseE2Const T α dα (meshStep N) u *
        diagScaledL2Norm (discretizationError N T M u uSeq n) := by
  have hC_nn : 0 ≤ hmhfPointwiseE2Const T α dα (meshStep N) u :=
    hmhfPointwiseE2Const_nonneg T α dα (meshStep_pos N).le u
  rw [← sq_le_sq₀ (scaledL2Norm_nonneg _) (mul_nonneg hC_nn (diagScaledL2Norm_nonneg _)),
    mul_pow, scaledL2Norm_sq, diagScaledL2Norm_def, scaledL2Norm_sq, dotProduct, dotProduct]
  conv_rhs =>
    rw [← mul_assoc,
      mul_comm (hmhfPointwiseE2Const T α dα (meshStep N) u ^ 2) (meshStep N),
      mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (meshStep_pos N).le
  set x_i : ℝ := gridPoint N i
  set ei := discretizationError N T M u uSeq n i
  have hxi_pos : 0 < x_i := gridPoint_pos N i
  have hxi_alpha_sub : x_i ^ (α - 1) ≤ (meshStep N) ^ (α - 1) := by
    rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hxi_pos.le,
      Real.rpow_neg (meshStep_pos N).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (meshStep_pos N) (1 - α))
      (Real.rpow_le_rpow (meshStep_pos N).le (meshStep_le_gridPoint N i) (by linarith [hα.2]))
  have habs_le : |nonlinErrorSplitE2 N T M u uSeq n i| ≤
      hmhfPointwiseE2Const T α dα (meshStep N) u * (x_i ^ (1 / 2 : ℝ) * |ei|) := by
    refine (abs_nonlinErrorSplitE2_apply_le N hα hu hreg hM hn hbound i).trans ?_
    rw [hmhfPointwiseE2Const_def, ← hmhfSecondSpaceLinConst_def]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hxi_alpha_sub (hmhfSecondSpaceLinConst_nonneg T dα u))
      (by positivity)
  have hsq : nonlinErrorSplitE2 N T M u uSeq n i ^ 2 ≤
      (hmhfPointwiseE2Const T α dα (meshStep N) u * (x_i ^ (1 / 2 : ℝ) * |ei|)) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (mul_nonneg hC_nn (by positivity))]
    exact habs_le
  calc
    nonlinErrorSplitE2 N T M u uSeq n i * nonlinErrorSplitE2 N T M u uSeq n i
      = (nonlinErrorSplitE2 N T M u uSeq n i) ^ 2 := (sq _).symm
    _ ≤ (hmhfPointwiseE2Const T α dα (meshStep N) u * (x_i ^ (1 / 2 : ℝ) * |ei|)) ^ 2 := hsq
    _ = hmhfPointwiseE2Const T α dα (meshStep N) u ^ 2 *
          ((gridDiagPow N (1 / 2) *ᵥ discretizationError N T M u uSeq n) i *
            (gridDiagPow N (1 / 2) *ᵥ discretizationError N T M u uSeq n) i) := by
        rw [gridDiagPow_mulVec_apply]
        dsimp [ei]
        rw [mul_pow, mul_pow, sq_abs]
        ring

private lemma one_sub_two_mul_sq_le_hmhfNonlinFactor {y : ℝ} (hy : |y| ≤ 1 / 4) :
    1 - 2 * y ^ 2 ≤ hmhfNonlinFactor y := by
  have hy_pi : |2 * y| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos two_pos]
    linarith [Real.two_le_pi]
  have hcos : Real.cos (2 * y) ≤ hmhfNonlinFactor y := by
    rw [hmhfNonlinFactor_def]
    exact Real.cos_le_sinc hy_pi
  have hsin_sq : Real.sin y ^ 2 ≤ y ^ 2 := by
    simpa [sq_abs] using sq_le_sq.mpr (Real.abs_sin_le_abs (x := y))
  linarith [Real.cos_two_mul' y, Real.cos_sq' y]

private lemma hmhfNonlinFactor_le_one_sub_half_sq {y : ℝ} (hy : |y| ≤ 1) :
    hmhfNonlinFactor y ≤ 1 - (1 / 2) * y ^ 2 := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [hmhfNonlinFactor_zero]
  · set w : ℝ := 2 * |y|
    have hw_pos : 0 < w := mul_pos two_pos (abs_pos.mpr hy0)
    have hw_le : w ≤ 2 := by dsimp [w]; linarith
    have hsin_ub : Real.sin w ≤ w - w ^ 3 / 6 + w ^ 5 / 120 := by
      have hcos_lb : ∀ s ∈ Set.Icc 0 w, 1 - s ^ 2 / 2 ≤ Real.cos s := by
        intro s _
        have hsin_s : Real.sin (s / 2) ^ 2 ≤ (s / 2) ^ 2 := by
          simpa [sq_abs] using sq_le_sq.mpr (Real.abs_sin_le_abs (x := s / 2))
        have h2s := Real.cos_two_mul' (s / 2)
        rw [show 2 * (s / 2) = s by ring] at h2s
        linarith [Real.cos_sq' (s / 2)]
      have hsin_lb3 : ∀ s ∈ Set.Icc 0 w, s - s ^ 3 / 6 ≤ Real.sin s := by
        intro s hs
        have hm : MonotoneOn (fun r ↦ Real.sin r - (r - r ^ 3 / 6)) (Set.Icc 0 w) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 w) (by fun_prop) (by fun_prop)
            fun r hr ↦ ?_
          rw [interior_Icc] at hr
          have hd : HasDerivAt (fun r ↦ Real.sin r - (r - r ^ 3 / 6))
              (Real.cos r - (1 - r ^ 2 / 2)) r := by
            convert (Real.hasDerivAt_sin r).sub
              ((hasDerivAt_id' r).sub (((hasDerivAt_id' r).pow 3).div_const 6)) using 1
            ring
          rw [hd.deriv]
          have hc := hcos_lb r ⟨hr.1.le, hr.2.le⟩
          linarith
        have h0 := hm (Set.left_mem_Icc.mpr hw_pos.le) hs hs.1
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
          Real.sin_zero] at h0
        linarith
      have h1 : ∀ t ∈ Set.Icc 0 w, Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
        intro t ht
        have hm4 : MonotoneOn (fun r ↦ 1 - r ^ 2 / 2 + r ^ 4 / 24 - Real.cos r) (Set.Icc 0 w) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 w) (by fun_prop) (by fun_prop)
            fun r hr ↦ ?_
          rw [interior_Icc] at hr
          have hd : HasDerivAt (fun r ↦ 1 - r ^ 2 / 2 + r ^ 4 / 24 - Real.cos r)
              (Real.sin r - (r - r ^ 3 / 6)) r := by
            convert (((hasDerivAt_const r 1).sub (((hasDerivAt_id' r).pow 2).div_const 2)).add
              (((hasDerivAt_id' r).pow 4).div_const 24)).sub (Real.hasDerivAt_cos r) using 1
            ring
          rw [hd.deriv]
          have hs := hsin_lb3 r ⟨hr.1.le, hr.2.le⟩
          linarith
        have h0 := hm4 (Set.left_mem_Icc.mpr hw_pos.le) ht ht.1
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
          add_zero, Real.cos_zero, sub_self] at h0
        linarith
      have hm5 : MonotoneOn (fun r ↦ r - r ^ 3 / 6 + r ^ 5 / 120 - Real.sin r) (Set.Icc 0 w) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 w) (by fun_prop) (by fun_prop)
          fun r hr ↦ ?_
        rw [interior_Icc] at hr
        have hd : HasDerivAt (fun r ↦ r - r ^ 3 / 6 + r ^ 5 / 120 - Real.sin r)
            (1 - r ^ 2 / 2 + r ^ 4 / 24 - Real.cos r) r := by
          convert ((((hasDerivAt_id' r).sub (((hasDerivAt_id' r).pow 3).div_const 6)).add
            (((hasDerivAt_id' r).pow 5).div_const 120))).sub (Real.hasDerivAt_sin r) using 1
          ring
        rw [hd.deriv]
        have hc := h1 r ⟨hr.1.le, hr.2.le⟩
        linarith
      have h0 := hm5 (Set.left_mem_Icc.mpr hw_pos.le) (Set.right_mem_Icc.mpr hw_pos.le) hw_pos.le
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
        add_zero, Real.sin_zero] at h0
      linarith
    have heven : hmhfNonlinFactor y = Real.sin w / w := by
      rw [hmhfNonlinFactor_of_ne_zero hy0]
      rcases lt_or_gt_of_ne hy0 with hneg | hpos
      · have hw_eq : w = -(2 * y) := by dsimp [w]; rw [abs_of_neg hneg]; ring
        rw [hw_eq, Real.sin_neg, neg_div_neg_eq]
      · have hw_eq : w = 2 * y := by dsimp [w]; rw [abs_of_pos hpos]
        rw [hw_eq]
    rw [heven, div_le_iff₀ hw_pos]
    have hw_sq : w ^ 2 ≤ 4 := by nlinarith
    have hw_poly : w - w ^ 3 / 6 + w ^ 5 / 120 ≤ (1 - (1 / 2) * y ^ 2) * w := by
      have hyw : y ^ 2 = w ^ 2 / 4 := by dsimp [w]; rw [mul_pow, sq_abs]; ring
      rw [hyw]
      nlinarith [sq_nonneg w, pow_pos hw_pos 3]
    exact hsin_ub.trans hw_poly

/-- Counterexample disproving the paper's `h`-independent bound `\eqref{R5}`
(`‖E₂‖_{2,h} ≤ c ‖e^n‖_{D,h}`) for every `α ∈ (1 / 2, 1)` and every constant `C > 0`: for
`u(x, t) = c_α x (1 - x)` and `u^n_1 = x_1^α`, `u^n_i = u(x_i, t_n)` (`i ≥ 2`),
`‖E₂‖_{2,h} / ‖e^n‖_{D,h} = Ω(h^(α - 1)) → ∞`. -/
theorem exists_counterexample_nonlinErrorSplitE2_bound {α : ℝ} (hα : α ∈ Set.Ioo (1 / 2) 1)
    (C : ℝ) :
    ∃ (N : ℕ) (u : ℝ → ℝ → ℝ) (uSeq : ℕ → Fin N → ℝ),
      0 < N ∧
        IsSmoothRadialHMHFProfile 1 u ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, u 0 t = 0 ∧ u 1 t = 0) ∧
        ‖gridRestrict N (fun x ↦ u x 0)‖ ≤ criticalThreshold α ∧
        (∀ i : Fin N, (gridPoint N i) ^ (-α) * |uSeq 0 i| ≤
          ‖gridDiagPow N (-α) *ᵥ gridRestrict N (fun x ↦ u x 0)‖ + 1) ∧
        C * diagScaledL2Norm (discretizationError N 1 1 u uSeq 0) <
          scaledL2Norm (nonlinErrorSplitE2 N 1 1 u uSeq 0) := by
  let cα : ℝ := criticalThreshold α
  have hc_pos : 0 < cα := criticalThreshold_pos ⟨by linarith [hα.1], hα.2⟩
  let u : ℝ → ℝ → ℝ := fun x _ ↦ cα * x * (1 - x)
  have hu_smooth : ContDiff ℝ 4 u.uncurry := by
    change ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ cα * p.1 * (1 - p.1))
    fun_prop
  have hu_reg : IsSmoothRadialHMHFProfile 1 u := isSmoothRadialHMHFProfile_of_contDiff 1 hu_smooth
  have hu_bc : ∀ t ∈ Set.Icc (0 : ℝ) 1, u 0 t = 0 ∧ u 1 t = 0 := fun _ _ ↦ by
    dsimp [u]; constructor <;> ring
  have hexp_neg : α - 1 < 0 := by linarith [hα.2]
  have h2a_lt_2 : 2 * α < 2 := by linarith [hα.2]
  have htend_h : Filter.Tendsto (fun N : ℕ ↦ meshStep N) Filter.atTop (𝓝 0) := by
    simp only [meshStep_def]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_ha : Filter.Tendsto (fun N : ℕ ↦ (meshStep N) ^ α) Filter.atTop (𝓝 0) := by
    have hcomp :=
      (Real.continuous_rpow_const (by linarith [hα.1] : 0 ≤ α)).continuousAt.tendsto.comp htend_h
    simpa [Function.comp_def, Real.zero_rpow (by linarith [hα.1] : α ≠ 0)] using hcomp
  have htend_h1a : Filter.Tendsto (fun N : ℕ ↦ (meshStep N) ^ (1 - α)) Filter.atTop (𝓝 0) := by
    have hcomp :=
      (Real.continuous_rpow_const (by linarith [hα.2] : 0 ≤ 1 - α)).continuousAt.tendsto.comp
        htend_h
    simpa [Function.comp_def, Real.zero_rpow (by linarith [hα.2] : 1 - α ≠ 0)] using hcomp
  have htend_h22a :
      Filter.Tendsto (fun N : ℕ ↦ (meshStep N) ^ (2 - 2 * α)) Filter.atTop (𝓝 0) := by
    have hcomp :=
      (Real.continuous_rpow_const (by linarith [hα.2] : 0 ≤ 2 - 2 * α)).continuousAt.tendsto.comp
        htend_h
    simpa [Function.comp_def, Real.zero_rpow (by linarith [hα.2] : 2 - 2 * α ≠ 0)] using hcomp
  have htend_blow :
      Filter.Tendsto (fun N : ℕ ↦ (cα / 8) * (meshStep N) ^ (α - 1)) Filter.atTop
        Filter.atTop := by
    have hinv : Filter.Tendsto (fun N : ℕ ↦ ((meshStep N) ^ (1 - α))⁻¹) Filter.atTop Filter.atTop :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_h1a
          (Filter.Eventually.of_forall fun N ↦ Real.rpow_pos_of_pos (meshStep_pos N) _))
    have hmul := Filter.Tendsto.const_mul_atTop (by positivity : 0 < cα / 8) hinv
    refine hmul.congr fun N ↦ ?_
    rw [← Real.rpow_neg (meshStep_pos N).le, show -(1 - α) = α - 1 by ring]
  have h2ca_lt : 2 * cα ^ 2 * 0 < 1 / 4 := by simp
  have hq_pos : (0 : ℝ) < 1 / 4 := by norm_num
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      0 < N ∧
        (meshStep N) ^ α ≤ 1 / 4 ∧
        cα * meshStep N ≤ 1 / 4 ∧
        meshStep N ≤ 1 / 2 ∧
        cα * (meshStep N) ^ (1 - α) ≤ 1 ∧
        2 * cα ^ 2 * (meshStep N) ^ (2 - 2 * α) ≤ 1 / 4 ∧
        max C 0 < (cα / 8) * (meshStep N) ^ (α - 1) := by
    refine ((((((Filter.eventually_gt_atTop 0).and
      (htend_ha.eventually (ge_mem_nhds hq_pos))).and
      ((htend_h.const_mul cα).eventually (ge_mem_nhds (by norm_num : cα * 0 < 1 / 4)))).and
      (htend_h.eventually (ge_mem_nhds hhalf_pos))).and
      ((htend_h1a.const_mul cα).eventually (ge_mem_nhds (by norm_num : cα * 0 < 1)))).and
      ((htend_h22a.const_mul (2 * cα ^ 2)).eventually (ge_mem_nhds h2ca_lt))).and
      (htend_blow.eventually (Filter.eventually_gt_atTop (max C 0))) |>.mono fun N h ↦ ?_
    rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨N, hN, hha_q, hpih_q, hh_half, hpih1a, h2pi2, hC_lt⟩ := hev.exists
  let i0 : Fin N := ⟨0, hN⟩
  let uSeq : ℕ → Fin N → ℝ := fun _ i ↦
    if i = i0 then (meshStep N) ^ α else u (gridPoint N i) (timeNode 1 1 0)
  refine ⟨N, u, uSeq, hN, hu_reg, hu_bc, ?_, ?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg hc_pos.le).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, gridRestrict_apply]
    dsimp [u]
    have hx_pos := gridPoint_pos N i
    have hx_le := gridPoint_le_one N i
    have h1mx : 0 ≤ 1 - gridPoint N i := sub_nonneg.mpr hx_le
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hc_pos.le hx_pos.le) h1mx)]
    have hprod : gridPoint N i * (1 - gridPoint N i) ≤ 1 :=
      (mul_le_of_le_one_right hx_pos.le (sub_le_self 1 hx_pos.le)).trans hx_le
    calc
      cα * gridPoint N i * (1 - gridPoint N i)
        = cα * (gridPoint N i * (1 - gridPoint N i)) := by ring
      _ ≤ cα * 1 := mul_le_mul_of_nonneg_left hprod hc_pos.le
      _ = criticalThreshold α := mul_one _
  · intro i
    by_cases hi : i = i0
    · subst hi
      have hgp0 : gridPoint N i0 = meshStep N := by simp [i0, gridPoint_def]
      dsimp [uSeq]
      simp only [hgp0]
      rw [abs_of_pos (Real.rpow_pos_of_pos (meshStep_pos N) α), ← Real.rpow_add (meshStep_pos N),
        neg_add_cancel, Real.rpow_zero]
      linarith [norm_nonneg (gridDiagPow N (-α) *ᵥ gridRestrict N (fun x ↦ u x 0))]
    · dsimp [uSeq]
      simp only [hi, ↓reduceIte, timeNode_zero]
      have hle := norm_le_pi_norm (gridDiagPow N (-α) *ᵥ gridRestrict N (fun x ↦ u x 0)) i
      rw [Real.norm_eq_abs, gridDiagPow_mulVec_apply, gridRestrict_apply, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (gridPoint_pos N i) (-α))] at hle
      linarith
  · set h : ℝ := meshStep N
    have hh_pos : 0 < h := meshStep_pos N
    have hgp0 : gridPoint N i0 = h := by simp [i0, gridPoint_def, h]
    have h1mh_pos : 0 < 1 - h := by linarith
    have h1mh_ge : 1 / 2 ≤ 1 - h := by linarith
    have hu_pos : 0 < u h 0 := mul_pos (mul_pos hc_pos hh_pos) h1mh_pos
    have hu_le_pih : u h 0 ≤ cα * h :=
      mul_le_of_le_one_right (mul_nonneg hc_pos.le hh_pos.le) (sub_le_self 1 hh_pos.le)
    have hu_ge_half : (cα / 2) * h ≤ u h 0 := by
      calc
        (cα / 2) * h = (cα * h) * (1 / 2) := by ring
        _ ≤ (cα * h) * (1 - h) := mul_le_mul_of_nonneg_left h1mh_ge (mul_nonneg hc_pos.le hh_pos.le)
        _ = u h 0 := rfl
    have h1a_eq : h ^ (1 + α) = h * h ^ α := by
      rw [Real.rpow_add hh_pos, Real.rpow_one]
    have h2_eq : h ^ 2 = h ^ (2 * α) * h ^ (2 - 2 * α) := by
      rw [← Real.rpow_natCast h 2, ← Real.rpow_add hh_pos]
      exact congrArg (fun e : ℝ ↦ h ^ e) (by ring)
    have hu_le_ha : u h 0 ≤ h ^ α := by
      have hpih_le : cα * h ≤ h ^ α := by
        calc
          cα * h = (cα * h ^ (1 - α)) * h ^ α := by
            rw [mul_assoc, ← Real.rpow_add hh_pos, show 1 - α + α = (1 : ℝ) by ring, Real.rpow_one]
          _ ≤ 1 * h ^ α :=
            mul_le_mul_of_nonneg_right hpih1a (Real.rpow_nonneg hh_pos.le α)
          _ = h ^ α := one_mul _
      exact hu_le_pih.trans hpih_le
    have herr_vec : discretizationError N 1 1 u uSeq 0 =
        fun i ↦ if i = i0 then u h 0 - h ^ α else 0 := by
      ext i
      rw [discretizationError_apply]
      dsimp [uSeq]
      by_cases hi : i = i0
      · subst hi
        simp only [↓reduceIte, hgp0, timeNode_zero]
        rfl
      · simp [hi, timeNode_zero]
    have herr_norm : diagScaledL2Norm (discretizationError N 1 1 u uSeq 0) ≤ h ^ (1 + α) := by
      rw [diagScaledL2Norm_def, scaledL2Norm_def, dotProduct, herr_vec]
      have hsum : ∑ i : Fin N,
          (gridDiagPow N (1 / 2) *ᵥ fun j ↦ if j = i0 then u h 0 - h ^ α else 0) i *
            (gridDiagPow N (1 / 2) *ᵥ fun j ↦ if j = i0 then u h 0 - h ^ α else 0) i =
          h * (u h 0 - h ^ α) ^ 2 := by
        rw [Finset.sum_eq_single i0]
        · simp only [↓reduceIte, gridDiagPow_mulVec_apply, hgp0]
          calc
            h ^ (1 / 2 : ℝ) * (u h 0 - h ^ α) * (h ^ (1 / 2 : ℝ) * (u h 0 - h ^ α))
              = (h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ)) * (u h 0 - h ^ α) ^ 2 := by ring
            _ = h * (u h 0 - h ^ α) ^ 2 := by
                rw [← Real.rpow_add hh_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
                  Real.rpow_one]
        · intro b _ hb; simp [hb]
        · intro habs; exact (habs (Finset.mem_univ _)).elim
      rw [hsum, show h * (h * (u h 0 - h ^ α) ^ 2) = (h * (h ^ α - u h 0)) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg hh_pos.le (sub_nonneg.mpr hu_le_ha))]
      have hdiff_le : h ^ α - u h 0 ≤ h ^ α := sub_le_self _ hu_pos.le
      calc
        h * (h ^ α - u h 0) ≤ h * h ^ α := mul_le_mul_of_nonneg_left hdiff_le hh_pos.le
        _ = h ^ (1 + α) := h1a_eq.symm
    have hg_gap : (1 / 4) * h ^ (2 * α) ≤ hmhfNonlinFactor (u h 0) - hmhfNonlinFactor (h ^ α) := by
      have hg0 : 1 - 2 * (u h 0) ^ 2 ≤ hmhfNonlinFactor (u h 0) :=
        one_sub_two_mul_sq_le_hmhfNonlinFactor
          (by rw [abs_of_pos hu_pos]; exact hu_le_pih.trans hpih_q)
      have hga : hmhfNonlinFactor (h ^ α) ≤ 1 - (1 / 2) * (h ^ α) ^ 2 :=
        hmhfNonlinFactor_le_one_sub_half_sq
          (by rw [abs_of_pos (Real.rpow_pos_of_pos hh_pos α)]; exact hha_q.trans (by norm_num))
      have hsq_ha : (h ^ α) ^ 2 = h ^ (2 * α) := by
        rw [← Real.rpow_natCast (h ^ α) 2, ← Real.rpow_mul hh_pos.le]
        congr 1; ring
      have hsq_u : 2 * (u h 0) ^ 2 ≤ (1 / 4) * h ^ (2 * α) := by
        have hsq1 : (u h 0) ^ 2 ≤ (cα * h) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hu_pos, abs_of_nonneg (by positivity)]; exact hu_le_pih)
        calc
          2 * (u h 0) ^ 2 ≤ 2 * cα ^ 2 * h ^ 2 := by nlinarith
          _ = (2 * cα ^ 2 * h ^ (2 - 2 * α)) * h ^ (2 * α) := by
              rw [h2_eq]; ring
          _ ≤ (1 / 4) * h ^ (2 * α) :=
              mul_le_mul_of_nonneg_right h2pi2 (Real.rpow_nonneg hh_pos.le _)
      rw [hsq_ha] at hga
      linarith
    have hE2_lb : (cα / 8) * h ^ (2 * α) ≤ scaledL2Norm (nonlinErrorSplitE2 N 1 1 u uSeq 0) := by
      rw [scaledL2Norm_def, dotProduct]
      have hterm0 : (cα / 8) * h ^ (2 * α) ≤
          h ^ (1 / 2 : ℝ) * |nonlinErrorSplitE2 N 1 1 u uSeq 0 i0| := by
        simp only [nonlinErrorSplitE2_def, nonlinDiagMatrix_def, gridDiagPow_def,
          Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal,
          gridRestrict_apply]
        dsimp [uSeq]
        simp only [hgp0, timeNode_def]
        have hu_t : u h ((0 + 1 : ℕ) * (1 / (1 : ℕ))) = u h 0 := rfl
        rw [hu_t, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hh_pos (-3 / 2 : ℝ)),
          abs_of_pos hu_pos, abs_of_nonneg (by linarith [Real.rpow_nonneg hh_pos.le (2 * α)])]
        have hrp_half : h ^ (1 / 2 : ℝ) * h ^ (-3 / 2 : ℝ) = h⁻¹ := by
          rw [← Real.rpow_add hh_pos, show (1 / 2 : ℝ) + -3 / 2 = -1 by norm_num, Real.rpow_neg_one]
        have hpos_rhs2 : 0 ≤ (cα / 2) * h * h⁻¹ := by positivity
        calc
          (cα / 8) * h ^ (2 * α)
            = ((1 / 4) * h ^ (2 * α)) * ((cα / 2) * h * h⁻¹) := by
                field_simp [hh_pos.ne']; ring
          _ ≤ (hmhfNonlinFactor (u h 0) - hmhfNonlinFactor (h ^ α)) * (u h 0 * h⁻¹) :=
                mul_le_mul hg_gap (mul_le_mul_of_nonneg_right hu_ge_half
                  (inv_nonneg.mpr hh_pos.le)) hpos_rhs2
                  (sub_nonneg.mpr (by linarith [Real.rpow_pos_of_pos hh_pos (2 * α)]))
          _ = h ^ (1 / 2 : ℝ) *
                ((hmhfNonlinFactor (u h 0) - hmhfNonlinFactor (h ^ α)) *
                  h ^ (-3 / 2 : ℝ) * u h 0) := by
                rw [← hrp_half]; ring
      have hpos_lhs : 0 ≤ (cα / 8) * h ^ (2 * α) := by positivity
      have hsum_single : ((cα / 8) * h ^ (2 * α)) ^ 2 ≤
          h * ∑ i : Fin N,
            nonlinErrorSplitE2 N 1 1 u uSeq 0 i * nonlinErrorSplitE2 N 1 1 u uSeq 0 i := by
        have hsingle := Finset.single_le_sum
          (fun i _ ↦ mul_self_nonneg (nonlinErrorSplitE2 N 1 1 u uSeq 0 i)) (Finset.mem_univ i0)
        have hsq0 : ((cα / 8) * h ^ (2 * α)) ^ 2 ≤
            h * (nonlinErrorSplitE2 N 1 1 u uSeq 0 i0 * nonlinErrorSplitE2 N 1 1 u uSeq 0 i0) := by
          have hsq' : ((cα / 8) * h ^ (2 * α)) ^ 2 ≤
              (h ^ (1 / 2 : ℝ) * |nonlinErrorSplitE2 N 1 1 u uSeq 0 i0|) ^ 2 := by
            refine sq_le_sq.mpr ?_
            rw [abs_of_nonneg hpos_lhs, abs_of_nonneg (by positivity)]
            exact hterm0
          calc
            ((cα / 8) * h ^ (2 * α)) ^ 2
              ≤ (h ^ (1 / 2 : ℝ) * |nonlinErrorSplitE2 N 1 1 u uSeq 0 i0|) ^ 2 := hsq'
            _ = (h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ)) *
                  (nonlinErrorSplitE2 N 1 1 u uSeq 0 i0 *
                    nonlinErrorSplitE2 N 1 1 u uSeq 0 i0) := by
                rw [mul_pow, sq_abs]; ring
            _ = h * (nonlinErrorSplitE2 N 1 1 u uSeq 0 i0 *
                  nonlinErrorSplitE2 N 1 1 u uSeq 0 i0) := by
                rw [← Real.rpow_add hh_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
        exact hsq0.trans (mul_le_mul_of_nonneg_left hsingle hh_pos.le)
      exact (Real.sqrt_sq hpos_lhs).symm.trans_le (Real.sqrt_le_sqrt hsum_single)
    have h2a_eq : h ^ (2 * α) = h ^ (α - 1) * h ^ (1 + α) := by
      rw [← Real.rpow_add hh_pos]
      congr 1; ring
    have hC_step : C * diagScaledL2Norm (discretizationError N 1 1 u uSeq 0) ≤
        max C 0 * h ^ (1 + α) :=
      mul_le_mul (le_max_left C 0) herr_norm (diagScaledL2Norm_nonneg _) (le_max_right C 0)
    have hstrict : max C 0 * h ^ (1 + α) < (cα / 8) * h ^ (2 * α) := by
      rw [h2a_eq, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hh_pos _)
    linarith

end Papers.arxiv_2503_03525
