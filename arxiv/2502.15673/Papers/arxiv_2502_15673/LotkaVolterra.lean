module
/- Source paper attribution (adapted work):
   Adapted from Guillaume Blanc, Alice Contat (https://arxiv.org/abs/2502.15673); copyright (c)
   2025 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2502.15673/README.md. -/
public import PaperLib.Analysis.ODE.CompactExit

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# The Generalized Blasius Lotka–Volterra System and Goh's Theorem (`arxiv-2502.15673`)

Formalization of Section 2.1 (`prop:basic`, lines 585–614) and Section 2.2 (the matrix $A$,
vector $b$, positive equilibrium $w^* = A^{-1} b$, Goh's theorem, and the explicit $1 \le d \le 10$
diagonal-Lyapunov certificate `eq:onemillion` / `prop:lessbasic` part 1, lines 174–182, 617–714,
and 769–795) of Guillaume Blanc and Alice Contat, *Blow-up rate of solution to generalised Blasius
equation* (`blasiusVbis.tex`).

## Main declarations

- **Canonical Lotka–Volterra objects**:
  - `ODE.lvField`, `ODE.lvMatrix`, `ODE.lvVec`, `ODE.lvEqPt`, `ODE.lvPsi`, `ODE.lvProd`,
    `ODE.lvWeightedSym`, `ODE.lvLyapunov`, `ODE.lvPosOrthant`, `ODE.lvNonnegOrthant`.
- **Smoothness, matrix algebra, and equilibria**:
  - `ODE.contDiff_lvField`, `ODE.locallyLipschitz_lvField`, `ODE.lvField_eq_mulVec`,
    `ODE.lvMatrix_mulVec_eq_zero`, `ODE.lvMatrix_mulVec_injective`, `ODE.isUnit_lvMatrix`,
    `ODE.lvMatrix_mulVec_lvEqPt`, `ODE.lvMatrix_inv_mulVec_lvVec`, `ODE.lvField_lvEqPt`,
    `ODE.lvPsi_eq_sum`, `ODE.lvField_eq_zero_of_zero_ne`, `ODE.lvField_eq_zero_of_pos_zero`,
    `ODE.lvPsi_eq_one_of_lvField_eq_zero_boundary`.
- **Forward invariance, uniform bounds, and global existence (`prop:basic`)**:
  - `ODE.lv_sol_eq_mul_exp_of_isForwardODESolIco`, `ODE.pos_iff_pos_zero_of_isForwardODESolIco`,
    `ODE.nonneg_of_isForwardODESolIco`, `ODE.le_sup_max_one_of_isForwardODESolIco`,
    `ODE.existsUnique_globalForwardODESol_lvField_of_nonneg`,
    `ODE.forwardExistenceSet_lvField_of_nonneg`, `ODE.prop_basic`,
    `ODE.lvProd_eq_mul_exp_of_isGlobalForwardODESol`, `ODE.hasDerivWithinAt_lvProd`,
    `ODE.hasDerivAt_lvProd`.
- **Goh's theorem and the explicit `1 ≤ d ≤ 10` certificate (`prop:lessbasic` part 1)**:
  - `ODE.lvLyapunov_nonneg`, `ODE.lvLyapunov_eq_zero_iff`, `ODE.hasDerivWithinAt_lvLyapunov`,
    `ODE.hasDerivAt_lvLyapunov`, `ODE.goh_tendsto_of_posDef`, `ODE.lam10`,
    `ODE.lvWeightedSym_lam10_posDef`, `ODE.lvWeightedSym_le_ten_posDef`,
    `ODE.exists_pos_lvWeightedSym_posDef_of_le_ten`, `ODE.lv_tendsto_eqPt_of_le_ten`.
- **Concrete non-vacuity witnesses**:
  - `ODE.prop_basic_unit_witness`, `ODE.lv_tendsto_eqPt_unit_witness`.

## Source correspondence

- Lines 559–573 (`eq:lotkavolterra`): `ODE.lvField`, `ODE.lvPosOrthant`, `ODE.lvNonnegOrthant`.
- Lines 585–614 (`prop:basic`): `ODE.prop_basic` (together with boundary-inclusive extensions
  `ODE.existsUnique_globalForwardODESol_lvField_of_nonneg` and
  `ODE.forwardExistenceSet_lvField_of_nonneg`).
- Lines 617–653 ($A$, $b$, $w^* = A^{-1} b$): `ODE.lvMatrix`, `ODE.lvVec`, `ODE.lvEqPt`,
  `ODE.lvField_eq_mulVec`, `ODE.isUnit_lvMatrix`, `ODE.lvMatrix_mulVec_lvEqPt`,
  `ODE.lvMatrix_inv_mulVec_lvVec`.
- Lines 657–714 & 769–795 (`prop:lessbasic` part 1, Goh's theorem, `eq:onemillion`):
  `ODE.lvWeightedSym`, `ODE.lvLyapunov`, `ODE.goh_tendsto_of_posDef`, `ODE.lam10`,
  `ODE.lvWeightedSym_le_ten_posDef`, `ODE.lv_tendsto_eqPt_of_le_ten`.
- Lines 801–813 & 884–888 (`P`, `ψ`, integral identity): `ODE.lvProd`, `ODE.lvPsi`,
  `ODE.lvPsi_eq_sum`, `ODE.lvField_eq_zero_of_pos_zero`,
  `ODE.lvProd_eq_mul_exp_of_isGlobalForwardODESol`.
-/

@[expose] public section

open Filter Matrix MeasureTheory Set ODE
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2502_15673.ODE

/-! ## 1. Canonical Definitions and Evaluation APIs -/

/-- The `d`-dimensional generalized Blasius Lotka–Volterra vector field
`w_i ↦ w_i (w_{i+1} - w_0 - w_i)` for `i + 1 < d` and `w_{d-1} ↦ w_{d-1} (1 - w_0 - w_{d-1})`. -/
def lvField (d : ℕ) (w : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦
    if h : i.1 + 1 < d then
      w i * (w ⟨i.1 + 1, h⟩ - w ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - w i)
    else
      w i * (1 - w ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - w i)

/-- Definitional equation for `ODE.lvField`. -/
lemma lvField_def (d : ℕ) (w : Fin d → ℝ) :
    lvField d w = fun i ↦
      if h : i.1 + 1 < d then
        w i * (w ⟨i.1 + 1, h⟩ - w ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - w i)
      else
        w i * (1 - w ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - w i) := rfl

/-- Coordinate formula for `ODE.lvField` at non-terminal indices `i.1 + 1 < d`. -/
@[simp, grind =]
theorem lvField_apply_of_lt {d : ℕ} (w : Fin d → ℝ) {i : Fin d} (h : i.1 + 1 < d) :
    lvField d w i = w i * (w ⟨i.1 + 1, h⟩ - w ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - w i) := by
  simp only [lvField_def, h, dite_true]

/-- Coordinate formula for `ODE.lvField` at the last index `¬ i.1 + 1 < d`. -/
@[simp, grind =]
theorem lvField_apply_of_not_lt {d : ℕ} (w : Fin d → ℝ) {i : Fin d} (h : ¬ i.1 + 1 < d) :
    lvField d w i = w i * (1 - w ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - w i) := by
  simp only [lvField_def, h, dite_false]

/-- Interaction matrix `A` of the generalized Blasius Lotka–Volterra system. -/
def lvMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then 1 else 0) + (if j.1 = 0 then 1 else 0) - (if i.1 + 1 = j.1 then 1 else 0)

/-- Definitional equation for `ODE.lvMatrix`. -/
lemma lvMatrix_def (d : ℕ) :
    lvMatrix d = Matrix.of fun i j ↦
      (if i = j then 1 else 0) + (if j.1 = 0 then 1 else 0) - (if i.1 + 1 = j.1 then 1 else 0) :=
  rfl

/-- Entry formula for `ODE.lvMatrix`. -/
@[simp, grind =]
theorem lvMatrix_apply (d : ℕ) (i j : Fin d) :
    lvMatrix d i j =
      (if i = j then 1 else 0) + (if j.1 = 0 then 1 else 0) - (if i.1 + 1 = j.1 then 1 else 0) :=
  rfl

/-- Intrinsic growth-rate vector `b` of the generalized Blasius Lotka–Volterra system
(`0` in coordinates `0 ≤ i < d - 1` and `1` at `i = d - 1`). -/
def lvVec (d : ℕ) : Fin d → ℝ :=
  fun i ↦ if i.1 + 1 = d then 1 else 0

/-- Definitional equation for `ODE.lvVec`. -/
lemma lvVec_def (d : ℕ) :
    lvVec d = fun i ↦ if i.1 + 1 = d then 1 else 0 := rfl

/-- Coordinate formula for `ODE.lvVec`. -/
@[simp, grind =]
theorem lvVec_apply (d : ℕ) (i : Fin d) :
    lvVec d i = if i.1 + 1 = d then 1 else 0 := rfl

/-- The unique strictly positive equilibrium `w*` with `w* i = (i + 1) / (d + 1)`. -/
noncomputable def lvEqPt (d : ℕ) : Fin d → ℝ :=
  fun i ↦ (i.1 + 1 : ℝ) / (d + 1)

/-- Definitional equation for `ODE.lvEqPt`. -/
lemma lvEqPt_def (d : ℕ) :
    lvEqPt d = fun i ↦ (i.1 + 1 : ℝ) / (d + 1) := rfl

/-- Coordinate formula for `ODE.lvEqPt`. -/
@[simp, grind =]
theorem lvEqPt_apply (d : ℕ) (i : Fin d) :
    lvEqPt d i = (i.1 + 1 : ℝ) / (d + 1) := rfl

/-- Every coordinate of `ODE.lvEqPt` is strictly positive. -/
theorem lvEqPt_pos (d : ℕ) (i : Fin d) : 0 < lvEqPt d i := by
  rw [lvEqPt_apply]; positivity

/-- Hofbauer average-Lyapunov exponent `ψ(w) = 1 - (d + 1) w_0` (guarded to `1` for `d = 0`). -/
def lvPsi (d : ℕ) (w : Fin d → ℝ) : ℝ :=
  1 - (d + 1 : ℝ) * if h : 0 < d then w ⟨0, h⟩ else 0

/-- Definitional equation for `ODE.lvPsi`. -/
lemma lvPsi_def (d : ℕ) (w : Fin d → ℝ) :
    lvPsi d w = 1 - (d + 1 : ℝ) * if h : 0 < d then w ⟨0, h⟩ else 0 := rfl

/-- Evaluation of `ODE.lvPsi` for `0 < d`. -/
@[simp, grind =]
theorem lvPsi_apply_pos {d : ℕ} (hd : 0 < d) (w : Fin d → ℝ) :
    lvPsi d w = 1 - (d + 1 : ℝ) * w ⟨0, hd⟩ := by
  simp only [lvPsi_def, hd, dite_true]

/-- The average-Lyapunov exponent `ODE.lvPsi` vanishes at `ODE.lvEqPt` for `0 < d`. -/
theorem lvPsi_lvEqPt {d : ℕ} (hd : 0 < d) : lvPsi d (lvEqPt d) = 0 := by
  rw [lvPsi_apply_pos hd, lvEqPt_apply]
  have hden : (d : ℝ) + 1 ≠ 0 := by positivity
  simp [hden]

/-- Product of all coordinates `P(w) = ∏ i, w_i`. -/
def lvProd (d : ℕ) (w : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, w i

/-- Definitional equation for `ODE.lvProd`. -/
lemma lvProd_def (d : ℕ) (w : Fin d → ℝ) : lvProd d w = ∏ i : Fin d, w i := rfl

/-- For a nonnegative vector, `ODE.lvProd` is strictly positive iff every coordinate is positive. -/
theorem lvProd_pos_iff {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 < lvProd d w ↔ ∀ i, 0 < w i := by
  rw [lvProd_def]
  refine ⟨fun h i ↦ ?_, fun h ↦ Finset.prod_pos fun i _ ↦ h i⟩
  by_contra hle
  have hi0 : w i = 0 := le_antisymm (not_lt.mp hle) (hw i)
  have hprod0 : ∏ j : Fin d, w j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi0
  linarith

/-- For a nonnegative vector, `ODE.lvProd` is nonnegative. -/
theorem lvProd_nonneg {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) : 0 ≤ lvProd d w :=
  Finset.prod_nonneg fun i _ ↦ hw i

/-- `ODE.lvProd` vanishes iff at least one coordinate vanishes. -/
theorem lvProd_eq_zero_iff {d : ℕ} (w : Fin d → ℝ) : lvProd d w = 0 ↔ ∃ i, w i = 0 := by
  rw [lvProd_def, Finset.prod_eq_zero_iff]
  simp

/-- Symmetrized weighted interaction matrix `D A + (D A)ᵀ` with `D = Matrix.diagonal lam`. -/
def lvWeightedSym (d : ℕ) (lam : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal lam * lvMatrix d + (Matrix.diagonal lam * lvMatrix d)ᵀ

/-- Definitional equation for `ODE.lvWeightedSym`. -/
lemma lvWeightedSym_def (d : ℕ) (lam : Fin d → ℝ) :
    lvWeightedSym d lam =
      Matrix.diagonal lam * lvMatrix d + (Matrix.diagonal lam * lvMatrix d)ᵀ := rfl

/-- Entry formula for `ODE.lvWeightedSym`. -/
@[simp, grind =]
theorem lvWeightedSym_apply (d : ℕ) (lam : Fin d → ℝ) (i j : Fin d) :
    lvWeightedSym d lam i j = lam i * lvMatrix d i j + lam j * lvMatrix d j i := by
  simp only [lvWeightedSym_def, Matrix.add_apply, Matrix.transpose_apply, Matrix.diagonal_mul]

/-- `ODE.lvWeightedSym` is symmetric. -/
theorem lvWeightedSym_isSymm (d : ℕ) (lam : Fin d → ℝ) : (lvWeightedSym d lam).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, lvWeightedSym_apply]
  ring

/-- `ODE.lvWeightedSym` is Hermitian over `ℝ`. -/
theorem lvWeightedSym_isHermitian (d : ℕ) (lam : Fin d → ℝ) :
    (lvWeightedSym d lam).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (lvWeightedSym_isSymm d lam)

/-- Goh's relative-entropy Lyapunov function
`V(w) = ∑ i, lam i * (w i - w* i - w* i * log (w i / w* i))` on the positive orthant. -/
noncomputable def lvLyapunov (d : ℕ) (lam w : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, lam i * (w i - lvEqPt d i - lvEqPt d i * Real.log (w i / lvEqPt d i))

/-- Definitional equation for `ODE.lvLyapunov`. -/
lemma lvLyapunov_def (d : ℕ) (lam w : Fin d → ℝ) :
    lvLyapunov d lam w =
      ∑ i : Fin d, lam i * (w i - lvEqPt d i - lvEqPt d i * Real.log (w i / lvEqPt d i)) := rfl

/-- `ODE.lvLyapunov` vanishes at the equilibrium `ODE.lvEqPt`. -/
@[simp, grind =]
theorem lvLyapunov_lvEqPt (d : ℕ) (lam : Fin d → ℝ) : lvLyapunov d lam (lvEqPt d) = 0 := by
  rw [lvLyapunov_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hpos : lvEqPt d i ≠ 0 := (lvEqPt_pos d i).ne'
  rw [div_self hpos, sub_self, Real.log_one, mul_zero, sub_zero, mul_zero]

/-- Open strictly positive orthant `(ℝ₊*)^d`. -/
def lvPosOrthant (d : ℕ) : Set (Fin d → ℝ) :=
  {w | ∀ i, 0 < w i}

/-- Definitional equation for `ODE.lvPosOrthant`. -/
lemma lvPosOrthant_def (d : ℕ) : lvPosOrthant d = {w | ∀ i, 0 < w i} := rfl

/-- Membership characterization for `ODE.lvPosOrthant`. -/
@[simp, grind =]
theorem mem_lvPosOrthant_iff {d : ℕ} {w : Fin d → ℝ} : w ∈ lvPosOrthant d ↔ ∀ i, 0 < w i :=
  Iff.rfl

/-- Closed nonnegative orthant `ℝ₊^d`. -/
def lvNonnegOrthant (d : ℕ) : Set (Fin d → ℝ) :=
  {w | ∀ i, 0 ≤ w i}

/-- Definitional equation for `ODE.lvNonnegOrthant`. -/
lemma lvNonnegOrthant_def (d : ℕ) : lvNonnegOrthant d = {w | ∀ i, 0 ≤ w i} := rfl

/-- Membership characterization for `ODE.lvNonnegOrthant`. -/
@[simp, grind =]
theorem mem_lvNonnegOrthant_iff {d : ℕ} {w : Fin d → ℝ} :
    w ∈ lvNonnegOrthant d ↔ ∀ i, 0 ≤ w i :=
  Iff.rfl

/-- The positive orthant is contained in the nonnegative orthant. -/
theorem lvPosOrthant_subset_lvNonnegOrthant (d : ℕ) :
    lvPosOrthant d ⊆ lvNonnegOrthant d := fun _ hw i ↦ (hw i).le

/-- The equilibrium `ODE.lvEqPt` lies in `ODE.lvPosOrthant`. -/
theorem lvEqPt_mem_lvPosOrthant (d : ℕ) : lvEqPt d ∈ lvPosOrthant d :=
  lvEqPt_pos d

/-- `ODE.lvPosOrthant` is open. -/
theorem isOpen_lvPosOrthant (d : ℕ) : IsOpen (lvPosOrthant d) := by
  have heq : lvPosOrthant d = ⋂ i : Fin d, {w : Fin d → ℝ | 0 < w i} := by
    ext w; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

/-- `ODE.lvNonnegOrthant` is closed. -/
theorem isClosed_lvNonnegOrthant (d : ℕ) : IsClosed (lvNonnegOrthant d) := by
  have heq : lvNonnegOrthant d = ⋂ i : Fin d, {w : Fin d → ℝ | 0 ≤ w i} := by
    ext w; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

/-! ## 2. Smoothness, Matrix Algebra, and Equilibrium Uniqueness -/

/-- `ODE.lvField d` is `C^∞` (and in particular `C^1`) on `Fin d → ℝ`. -/
theorem contDiff_lvField (d : ℕ) (n : WithTop ℕ∞) : ContDiff ℝ n (lvField d) := by
  rw [show lvField d = fun w i ↦
      if h : i.1 + 1 < d then
        w i * (w ⟨i.1 + 1, h⟩ - w ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - w i)
      else
        w i * (1 - w ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - w i) from funext (lvField_def d)]
  refine contDiff_pi.mpr fun i ↦ ?_
  by_cases h : i.1 + 1 < d
  · simp only [h, dite_true]
    exact (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).mul
      (((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) ⟨i.1 + 1, h⟩).sub
        (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) ⟨0, Nat.zero_lt_of_lt i.isLt⟩)).sub
        (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i))
  · simp only [h, dite_false]
    exact (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).mul
      ((contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ)
        ⟨0, Nat.zero_lt_of_lt i.isLt⟩)).sub (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i))

/-- `ODE.lvField d` is locally Lipschitz on `Fin d → ℝ`. -/
theorem locallyLipschitz_lvField (d : ℕ) : LocallyLipschitz (lvField d) :=
  (contDiff_lvField d 1).locallyLipschitz

/-- Coordinate formula for `(lvMatrix d).mulVec w` at non-terminal indices `i.1 + 1 < d`. -/
theorem lvMatrix_mulVec_of_lt {d : ℕ} (w : Fin d → ℝ) {i : Fin d} (h : i.1 + 1 < d) :
    (lvMatrix d).mulVec w i = w i + w ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - w ⟨i.1 + 1, h⟩ := by
  rw [Matrix.mulVec, dotProduct]
  have h0 : ∀ j : Fin d, j.1 = 0 ↔ j = ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := fun j ↦
    ⟨fun hj ↦ Fin.ext hj, fun hj ↦ by subst hj; rfl⟩
  have h1 : ∀ j : Fin d, i.1 + 1 = j.1 ↔ j = ⟨i.1 + 1, h⟩ := fun j ↦
    ⟨fun hj ↦ Fin.ext hj.symm, fun hj ↦ by subst hj; rfl⟩
  simp_rw [lvMatrix_apply, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp [h0, h1]

/-- Coordinate formula for `(lvMatrix d).mulVec w` at the last index `¬ i.1 + 1 < d`. -/
theorem lvMatrix_mulVec_of_not_lt {d : ℕ} (w : Fin d → ℝ) {i : Fin d} (h : ¬ i.1 + 1 < d) :
    (lvMatrix d).mulVec w i = w i + w ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := by
  rw [Matrix.mulVec, dotProduct]
  have h0 : ∀ j : Fin d, j.1 = 0 ↔ j = ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := fun j ↦
    ⟨fun hj ↦ Fin.ext hj, fun hj ↦ by subst hj; rfl⟩
  have h1 : ∀ j : Fin d, i.1 + 1 ≠ j.1 := fun j hj ↦ h (hj ▸ j.isLt)
  simp_rw [lvMatrix_apply, h1]
  simp [add_mul, Finset.sum_add_distrib, h0]

/-- Matrix-vector representation `lvField d w i = w i * (lvVec d i - (lvMatrix d).mulVec w i)`. -/
theorem lvField_eq_mulVec {d : ℕ} (w : Fin d → ℝ) (i : Fin d) :
    lvField d w i = w i * (lvVec d i - (lvMatrix d).mulVec w i) := by
  by_cases h : i.1 + 1 < d
  · have hne : i.1 + 1 ≠ d := h.ne
    rw [lvField_apply_of_lt w h, lvVec_apply, lvMatrix_mulVec_of_lt w h]
    split_ifs with hc
    · exact (hne hc).elim
    · ring
  · have heq : i.1 + 1 = d := Nat.le_antisymm i.isLt (not_lt.mp h)
    rw [lvField_apply_of_not_lt w h, lvVec_apply, lvMatrix_mulVec_of_not_lt w h]
    split_ifs
    ring

/-- The kernel of `ODE.lvMatrix d` is trivial: `(lvMatrix d).mulVec w = 0 → w = 0`. -/
theorem lvMatrix_mulVec_eq_zero {d : ℕ} {w : Fin d → ℝ} (hw : (lvMatrix d).mulVec w = 0) :
    w = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim w 0
  have hstep : ∀ k : ℕ, ∀ hk : k < d, w ⟨k, hk⟩ = (k + 1 : ℝ) * w ⟨0, hd⟩ := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk1
      have hk : k < d := Nat.lt_of_succ_lt hk1
      have hrow := congrFun hw ⟨k, hk⟩
      rw [Pi.zero_apply, lvMatrix_mulVec_of_lt w hk1] at hrow
      have hrec := ih hk
      have hval : w ⟨k + 1, hk1⟩ = w ⟨k, hk⟩ + w ⟨0, hd⟩ := by linarith
      rw [hval, hrec]
      push_cast
      ring
  have hlast_lt : d - 1 < d := Nat.sub_lt hd Nat.zero_lt_one
  have hnot : ¬ (d - 1) + 1 < d := by omega
  have hlast := congrFun hw ⟨d - 1, hlast_lt⟩
  rw [Pi.zero_apply, lvMatrix_mulVec_of_not_lt w hnot, hstep (d - 1) hlast_lt] at hlast
  have hcast : ((d - 1 : ℕ) : ℝ) + 1 = d := by
    have hd1 : 1 ≤ d := hd
    rw [Nat.cast_sub hd1, Nat.cast_one]
    ring
  have hmul : (d + 1 : ℝ) * w ⟨0, hd⟩ = 0 := by
    rw [hcast] at hlast
    linarith
  have hd_ne : (d + 1 : ℝ) ≠ 0 := by positivity
  have hw0 : w ⟨0, hd⟩ = 0 := (mul_eq_zero.mp hmul).resolve_left hd_ne
  ext ⟨k, hk⟩
  rw [hstep k hk, hw0, mul_zero, Pi.zero_apply]

/-- `mulVec` of `ODE.lvMatrix d` is injective. -/
theorem lvMatrix_mulVec_injective (d : ℕ) : Function.Injective (lvMatrix d).mulVec := by
  intro u v huv
  rw [← sub_eq_zero]
  exact lvMatrix_mulVec_eq_zero (by rw [Matrix.mulVec_sub, huv, sub_self])

/-- `ODE.lvMatrix d` is invertible (`IsUnit (lvMatrix d)`). -/
theorem isUnit_lvMatrix (d : ℕ) : IsUnit (lvMatrix d) :=
  Matrix.mulVec_injective_iff_isUnit.mp (lvMatrix_mulVec_injective d)

/-- The determinant of `ODE.lvMatrix d` is nonzero. -/
theorem det_lvMatrix_ne_zero (d : ℕ) : (lvMatrix d).det ≠ 0 :=
  isUnit_iff_ne_zero.mp (Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_lvMatrix d))

/-- `ODE.lvEqPt d` solves the linear system `A w* = b`. -/
theorem lvMatrix_mulVec_lvEqPt (d : ℕ) : (lvMatrix d).mulVec (lvEqPt d) = lvVec d := by
  ext i
  by_cases h : i.1 + 1 < d
  · have hne : i.1 + 1 ≠ d := h.ne
    rw [lvMatrix_mulVec_of_lt _ h, lvVec_apply]
    split_ifs with hc
    · exact (hne hc).elim
    · simp only [lvEqPt_apply, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one]
      ring
  · have heq : i.1 + 1 = d := Nat.le_antisymm i.isLt (not_lt.mp h)
    rw [lvMatrix_mulVec_of_not_lt _ h, lvVec_apply]
    split_ifs
    simp only [lvEqPt_apply, Nat.cast_zero, zero_add]
    have hd_ne : (d : ℝ) + 1 ≠ 0 := by positivity
    have heqR : (i.1 : ℝ) + 1 = d := by exact_mod_cast heq
    rw [heqR]
    field_simp [hd_ne]

/-- Explicit inverse equilibrium identity `A⁻¹ b = w*`. -/
theorem lvMatrix_inv_mulVec_lvVec (d : ℕ) : (lvMatrix d)⁻¹ *ᵥ lvVec d = lvEqPt d := by
  apply lvMatrix_mulVec_injective d
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
    (isUnit_lvMatrix d)), Matrix.one_mulVec, lvMatrix_mulVec_lvEqPt]

/-- `ODE.lvEqPt d` is an equilibrium of `ODE.lvField d`. -/
@[simp, grind =]
theorem lvField_lvEqPt (d : ℕ) : lvField d (lvEqPt d) = 0 := by
  ext i
  rw [lvField_eq_mulVec, lvMatrix_mulVec_lvEqPt, sub_self, mul_zero, Pi.zero_apply]

/-- Column sum of `ODE.lvMatrix d`: column `0` sums to `d + 1`, all others sum to `0`. -/
private lemma sum_lvMatrix_col {d : ℕ} (j : Fin d) :
    ∑ i : Fin d, lvMatrix d i j = if j.1 = 0 then (d + 1 : ℝ) else 0 := by
  have hj_lt : j.1 < d := j.isLt
  have hid : ∑ i : Fin d, (if i = j then (1 : ℝ) else 0) = 1 := by simp
  have hcol0 : ∑ _i : Fin d, (if j.1 = 0 then (1 : ℝ) else 0) =
      if j.1 = 0 then (d : ℝ) else 0 := by
    split_ifs <;> simp
  have hsub : ∑ i : Fin d, (if i.1 + 1 = j.1 then (1 : ℝ) else 0) =
      if j.1 = 0 then 0 else 1 := by
    split_ifs with hj0
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have : i.1 + 1 ≠ j.1 := by omega
      simp [this]
    · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj0
      have hlt_d : j.1 - 1 < d := by omega
      have huniq : ∀ i : Fin d, i.1 + 1 = j.1 ↔ i = ⟨j.1 - 1, hlt_d⟩ := fun i ↦
        ⟨fun hi ↦ Fin.ext (by change i.1 = j.1 - 1; omega),
         fun hi ↦ by rw [hi]; change j.1 - 1 + 1 = j.1; omega⟩
      simp [huniq]
  simp only [lvMatrix_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, hid, hcol0, hsub]
  split_ifs <;> ring

/-- Sum identity `∑ i, (b_i - (A w)_i) = ψ(w)` for `1 ≤ d`. -/
theorem lvPsi_eq_sum {d : ℕ} (hd : 1 ≤ d) (w : Fin d → ℝ) :
    ∑ i : Fin d, (lvVec d i - (lvMatrix d).mulVec w i) = lvPsi d w := by
  have hvec : ∑ i : Fin d, lvVec d i = 1 := by
    have hlt_d : d - 1 < d := Nat.sub_lt hd Nat.zero_lt_one
    have huniq : ∀ i : Fin d, i.1 + 1 = d ↔ i = ⟨d - 1, hlt_d⟩ := fun i ↦
      ⟨fun hi ↦ Fin.ext (by change i.1 = d - 1; omega),
       fun hi ↦ by rw [hi]; change d - 1 + 1 = d; omega⟩
    simp [lvVec_apply, huniq]
  have hmul : ∑ i : Fin d, (lvMatrix d).mulVec w i = (d + 1 : ℝ) * w ⟨0, hd⟩ := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    have hcol : ∀ j : Fin d, ∑ i : Fin d, lvMatrix d i j * w j =
        (if j.1 = 0 then (d + 1 : ℝ) else 0) * w j := fun j ↦ by
      rw [← Finset.sum_mul, sum_lvMatrix_col j]
    simp only [hcol]
    have h0 : ∀ j : Fin d, j.1 = 0 ↔ j = ⟨0, hd⟩ := fun j ↦
      ⟨fun hj ↦ Fin.ext hj, fun hj ↦ by subst hj; rfl⟩
    simp [ite_mul, h0]
  rw [Finset.sum_sub_distrib, hvec, hmul, lvPsi_apply_pos hd]

/-- Any zero of `ODE.lvField d` with `w 0 ≠ 0` equals `ODE.lvEqPt d`. -/
theorem lvField_eq_zero_of_zero_ne {d : ℕ} (hd : 1 ≤ d) {w : Fin d → ℝ}
    (hF : lvField d w = 0) (hw0 : w ⟨0, hd⟩ ≠ 0) : w = lvEqPt d := by
  have hstep : ∀ k : ℕ, ∀ hk : k < d,
      w ⟨k, hk⟩ = (k + 1 : ℝ) * w ⟨0, hd⟩ ∧ w ⟨k, hk⟩ ≠ 0 := by
    intro k
    induction k with
    | zero => intro hk; exact ⟨by simp, hw0⟩
    | succ k ih =>
      intro hk1
      have hk : k < d := Nat.lt_of_succ_lt hk1
      obtain ⟨hrec, hne⟩ := ih hk
      have hFk := congrFun hF ⟨k, hk⟩
      rw [Pi.zero_apply, lvField_apply_of_lt w hk1] at hFk
      have hsub : w ⟨k + 1, hk1⟩ - w ⟨0, hd⟩ - w ⟨k, hk⟩ = 0 :=
        (mul_eq_zero.mp hFk).resolve_left hne
      have hval : w ⟨k + 1, hk1⟩ = ((k + 1 : ℕ) + 1 : ℝ) * w ⟨0, hd⟩ := by
        rw [show w ⟨k + 1, hk1⟩ = w ⟨k, hk⟩ + w ⟨0, hd⟩ by linarith, hrec]
        push_cast
        ring
      refine ⟨hval, ?_⟩
      rw [hval]
      exact mul_ne_zero (by positivity) hw0
  have hlast_lt : d - 1 < d := Nat.sub_lt hd Nat.zero_lt_one
  have hnot : ¬ (d - 1) + 1 < d := by omega
  obtain ⟨hlast_eq, hlast_ne⟩ := hstep (d - 1) hlast_lt
  have hFlast := congrFun hF ⟨d - 1, hlast_lt⟩
  rw [Pi.zero_apply, lvField_apply_of_not_lt w hnot] at hFlast
  have hsub : 1 - w ⟨0, hd⟩ - w ⟨d - 1, hlast_lt⟩ = 0 :=
    (mul_eq_zero.mp hFlast).resolve_left hlast_ne
  rw [hlast_eq] at hsub
  have hcast : ((d - 1 : ℕ) : ℝ) + 1 = d := by
    rw [Nat.cast_sub hd, Nat.cast_one]
    ring
  rw [hcast] at hsub
  have hw0_eq : w ⟨0, hd⟩ = 1 / (d + 1 : ℝ) := by
    have hd_ne : (d : ℝ) + 1 ≠ 0 := by positivity
    have hmul : (d + 1 : ℝ) * w ⟨0, hd⟩ = 1 := by linarith
    field_simp [hd_ne]
    linarith
  ext ⟨k, hk⟩
  rw [(hstep k hk).1, hw0_eq, lvEqPt_apply]
  ring

/-- Any zero of `ODE.lvField d` with `0 < w 0` equals `ODE.lvEqPt d`. -/
theorem lvField_eq_zero_of_pos_zero {d : ℕ} (hd : 1 ≤ d) {w : Fin d → ℝ}
    (hF : lvField d w = 0) (hw0 : 0 < w ⟨0, hd⟩) : w = lvEqPt d :=
  lvField_eq_zero_of_zero_ne hd hF hw0.ne'

/-- Boundary equilibrium consequence for Jansen's criterion: any zero of `ODE.lvField d`
with a vanishing coordinate `∃ i, w i = 0` satisfies `w 0 = 0` and `lvPsi d w = 1 > 0`. -/
theorem lvPsi_eq_one_of_lvField_eq_zero_boundary {d : ℕ} (hd : 1 ≤ d) {w : Fin d → ℝ}
    (hF : lvField d w = 0) (hbdy : ∃ i, w i = 0) :
    w ⟨0, hd⟩ = 0 ∧ lvPsi d w = 1 ∧ 0 < lvPsi d w := by
  have hw0 : w ⟨0, hd⟩ = 0 := by
    by_contra hne
    have heq := lvField_eq_zero_of_zero_ne hd hF hne
    obtain ⟨i, hi⟩ := hbdy
    have hpos := lvEqPt_pos d i
    rw [← heq] at hpos
    exact hpos.ne' hi
  have hpsi : lvPsi d w = 1 := by
    rw [lvPsi_apply_pos hd, hw0, mul_zero, sub_zero]
  exact ⟨hw0, hpsi, by linarith⟩

/-! ## 3. Integrating Factor, Support Invariance, Bounds, and `prop:basic` -/

/-- **Exponential integrating-factor representation** on `[0, τ)` for any local forward solution of
`ODE.lvField d` (with arbitrary initial condition `w₀ : Fin d → ℝ`). -/
theorem lv_sol_eq_mul_exp_of_isForwardODESolIco {d : ℕ} {w₀ : Fin d → ℝ} {τ : ℝ}
    {w : ℝ → Fin d → ℝ} (hw : IsForwardODESolIco (lvField d) univ w₀ τ w) :
    ∀ t ∈ Ico 0 τ, ∀ i : Fin d,
      w t i = w₀ i * Real.exp (∫ s in (0 : ℝ)..t, (lvVec d i - (lvMatrix d).mulVec (w s) i)) := by
  intro t ht i
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp [hw.apply_zero]
  let g : ℝ → ℝ := fun s ↦ lvVec d i - (lvMatrix d).mulVec (w s) i
  have hw_cont : ContinuousOn w (Icc 0 t) :=
    hw.continuousOn.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hg_cont : ContinuousOn g (Icc 0 t) := by
    have hmv : ContinuousOn (fun s ↦ ∑ j : Fin d, lvMatrix d i j * w s j) (Icc 0 t) :=
      continuousOn_finsetSum Finset.univ fun j _ ↦
        continuousOn_const.mul ((continuous_apply j).comp_continuousOn hw_cont)
    exact continuousOn_const.sub (hmv.congr fun s _ ↦ rfl)
  let G : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, g s
  let h : ℝ → ℝ := fun u ↦ w u i * Real.exp (-G u)
  have hG_deriv : ∀ u ∈ Icc 0 t, HasDerivWithinAt G (g u) (Icc 0 t) u := fun u hu ↦ by
    have hfact : Fact (u ∈ Icc 0 t) := ⟨hu⟩
    have hint : IntervalIntegrable g volume 0 u :=
      (hg_cont.mono (uIcc_subset_Icc ⟨le_rfl, ht_pos.le⟩ hu)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter g (𝓝[Icc 0 t] u) :=
      hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas (hg_cont u hu)
  have hh_deriv : ∀ u ∈ Icc 0 t, HasDerivWithinAt h 0 (Icc 0 t) u := fun u hu ↦ by
    have hwu_ico : u ∈ Ico 0 τ := ⟨hu.1, hu.2.trans_lt ht.2⟩
    have hwu_deriv : HasDerivWithinAt (fun r ↦ w r i) (lvField d (w u) i) (Icc 0 t) u := by
      have hd_all := hasDerivWithinAt_pi.mp (hw.2.2.2 u hwu_ico) i
      exact hd_all.mono fun _ hr ↦ ⟨hr.1, hr.2.trans_lt ht.2⟩
    have hwu_eq : lvField d (w u) i = w u i * g u := lvField_eq_mulVec (w u) i
    have hexp_deriv : HasDerivWithinAt (fun r ↦ Real.exp (-G r))
        (-(g u) * Real.exp (-G u)) (Icc 0 t) u := by
      simpa [mul_comm] using (hG_deriv u hu).neg.exp
    have hmul := hwu_deriv.mul hexp_deriv
    rw [hwu_eq] at hmul
    convert hmul using 1
    ring
  have hh_diff : DifferentiableOn ℝ h (Icc 0 t) := fun u hu ↦
    (hh_deriv u hu).differentiableWithinAt
  have hh_zero : ∀ u ∈ Icc 0 t, fderivWithin ℝ h (Icc 0 t) u = 0 := fun u hu ↦ by
    have hf := (hh_deriv u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc ht_pos u hu)
    simpa using hf
  have hconst : h t = h 0 :=
    (convex_Icc 0 t).is_const_of_fderivWithin_eq_zero hh_diff hh_zero ⟨ht_pos.le, le_rfl⟩
      ⟨le_rfl, ht_pos.le⟩
  have h0_eq : h 0 = w₀ i := by
    simp [h, G, hw.apply_zero]
  calc
    w t i = h t * Real.exp (G t) := by
      dsimp [h]
      rw [mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
    _ = w₀ i * Real.exp (G t) := by rw [hconst, h0_eq]

/-- Strict coordinate positivity is preserved forward and backward on `[0, τ)`:
`0 < w t i ↔ 0 < w₀ i`. -/
theorem pos_iff_pos_zero_of_isForwardODESolIco {d : ℕ} {w₀ : Fin d → ℝ} {τ : ℝ}
    {w : ℝ → Fin d → ℝ} (hw : IsForwardODESolIco (lvField d) univ w₀ τ w)
    {t : ℝ} (ht : t ∈ Ico 0 τ) (i : Fin d) :
    0 < w t i ↔ 0 < w₀ i := by
  rw [lv_sol_eq_mul_exp_of_isForwardODESolIco hw t ht i]
  exact mul_pos_iff_of_pos_right (Real.exp_pos _)

/-- Zero coordinates are preserved forward and backward on `[0, τ)`: `w t i = 0 ↔ w₀ i = 0`. -/
theorem eq_zero_iff_zero_of_isForwardODESolIco {d : ℕ} {w₀ : Fin d → ℝ} {τ : ℝ}
    {w : ℝ → Fin d → ℝ} (hw : IsForwardODESolIco (lvField d) univ w₀ τ w)
    {t : ℝ} (ht : t ∈ Ico 0 τ) (i : Fin d) :
    w t i = 0 ↔ w₀ i = 0 := by
  rw [lv_sol_eq_mul_exp_of_isForwardODESolIco hw t ht i, mul_eq_zero]
  simp [(Real.exp_pos _).ne']

/-- Forward invariance of the nonnegative orthant `ODE.lvNonnegOrthant d` on `[0, τ)`. -/
theorem nonneg_of_isForwardODESolIco {d : ℕ} {w₀ : Fin d → ℝ} {τ : ℝ}
    {w : ℝ → Fin d → ℝ} (hw : IsForwardODESolIco (lvField d) univ w₀ τ w)
    (hw₀ : ∀ i, 0 ≤ w₀ i) : ∀ t ∈ Ico 0 τ, ∀ i, 0 ≤ w t i := fun t ht i ↦ by
  rw [lv_sol_eq_mul_exp_of_isForwardODESolIco hw t ht i]
  exact mul_nonneg (hw₀ i) (Real.exp_pos _).le

/-- **Uniform upper bound on `[0, τ)`** for every nonnegative initial condition (both interior and
boundary), proved by backwards induction `i = d - 1` down to `0` via scalar barrier comparison
`ODE.le_of_hasDerivWithinAt_nonpos_of_gt`. -/
theorem le_sup_max_one_of_isForwardODESolIco {d : ℕ} (hd : 1 ≤ d) {w₀ : Fin d → ℝ} {τ : ℝ}
    {w : ℝ → Fin d → ℝ} (hw : IsForwardODESolIco (lvField d) univ w₀ τ w)
    (hw₀ : ∀ i, 0 ≤ w₀ i) :
    ∀ t ∈ Ico 0 τ, ∀ i : Fin d,
      w t i ≤ max (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ w₀) 1 := by
  let C : ℝ := max (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ w₀) 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hw₀C : ∀ i : Fin d, w₀ i ≤ C := fun i ↦
    (Finset.le_sup' w₀ (Finset.mem_univ i)).trans (le_max_left _ _)
  have hnn : ∀ t ∈ Ico 0 τ, ∀ i : Fin d, 0 ≤ w t i := nonneg_of_isForwardODESolIco hw hw₀
  have hback : ∀ k : ℕ, k < d → ∀ t ∈ Ico 0 τ, w t ⟨d - 1 - k, by omega⟩ ≤ C := by
    intro k
    induction k with
    | zero =>
      intro hk t ht
      let i : Fin d := ⟨d - 1 - 0, by omega⟩
      have hnot : ¬ i.1 + 1 < d := by dsimp [i]; omega
      have hcont : ContinuousOn (fun s ↦ w s i) (Ico 0 τ) :=
        (continuous_apply i).comp_continuousOn hw.continuousOn
      have hderiv : ∀ s ∈ Ico 0 τ,
          HasDerivWithinAt (fun r ↦ w r i) (lvField d (w s) i) (Ici s) s := fun s hs ↦
        hasDerivWithinAt_pi.mp (hw.hasDerivWithinAt_Ici hs) i
      have hdec : ∀ s ∈ Ico 0 τ, C < w s i → lvField d (w s) i ≤ 0 := fun s hs hgt ↦ by
        rw [lvField_apply_of_not_lt (w s) hnot]
        have hs0 : 0 ≤ w s ⟨0, hd⟩ := hnn s hs ⟨0, hd⟩
        have hpos : 0 < w s i := lt_of_lt_of_le (by positivity) hgt.le
        have hneg : 1 - w s ⟨0, hd⟩ - w s i ≤ 0 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos hpos.le hneg
      exact le_of_hasDerivWithinAt_nonpos_of_gt hcont hderiv
        (by simpa [hw.apply_zero] using hw₀C i) hdec t ht
    | succ k ih =>
      intro hk1 t ht
      let i : Fin d := ⟨d - 1 - (k + 1), by omega⟩
      have hlt : i.1 + 1 < d := by dsimp [i]; omega
      have hnext_eq : (⟨i.1 + 1, hlt⟩ : Fin d) = ⟨d - 1 - k, by omega⟩ := by
        ext; dsimp [i]; omega
      have hnext_le : ∀ s ∈ Ico 0 τ, w s ⟨i.1 + 1, hlt⟩ ≤ C := fun s hs ↦ by
        rw [hnext_eq]
        exact ih (by omega) s hs
      have hcont : ContinuousOn (fun s ↦ w s i) (Ico 0 τ) :=
        (continuous_apply i).comp_continuousOn hw.continuousOn
      have hderiv : ∀ s ∈ Ico 0 τ,
          HasDerivWithinAt (fun r ↦ w r i) (lvField d (w s) i) (Ici s) s := fun s hs ↦
        hasDerivWithinAt_pi.mp (hw.hasDerivWithinAt_Ici hs) i
      have hdec : ∀ s ∈ Ico 0 τ, C < w s i → lvField d (w s) i ≤ 0 := fun s hs hgt ↦ by
        rw [lvField_apply_of_lt (w s) hlt]
        have hs0 : 0 ≤ w s ⟨0, hd⟩ := hnn s hs ⟨0, hd⟩
        have hpos : 0 < w s i := lt_of_lt_of_le (by positivity) hgt.le
        have hneg : w s ⟨i.1 + 1, hlt⟩ - w s ⟨0, hd⟩ - w s i ≤ 0 := by
          linarith [hnext_le s hs]
        exact mul_nonpos_of_nonneg_of_nonpos hpos.le hneg
      exact le_of_hasDerivWithinAt_nonpos_of_gt hcont hderiv
        (by simpa [hw.apply_zero] using hw₀C i) hdec t ht
  intro t ht ⟨m, hm⟩
  have hidx : (⟨d - 1 - (d - 1 - m), by omega⟩ : Fin d) = ⟨m, hm⟩ := by
    ext; dsimp; omega
  rw [← hidx]
  exact hback (d - 1 - m) (by omega) t ht

/-- **Global existence and uniqueness on `ODE.lvNonnegOrthant d`** (covering both interior
`(ℝ₊*)^d` and boundary `∂(ℝ₊^d)` trajectories), with support invariance and explicit box bound. -/
theorem existsUnique_globalForwardODESol_lvField_of_nonneg {d : ℕ} (hd : 1 ≤ d)
    {w₀ : Fin d → ℝ} (hw₀ : w₀ ∈ lvNonnegOrthant d) :
    ∃ w : ℝ → Fin d → ℝ,
      IsGlobalForwardODESol (lvField d) univ w₀ w ∧
      (∀ t ∈ Ici 0, ∀ i : Fin d,
        0 ≤ w t i ∧
        w t i ≤ max (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ w₀) 1 ∧
        (0 < w t i ↔ 0 < w₀ i)) ∧
      ∀ y : ℝ → Fin d → ℝ, IsGlobalForwardODESol (lvField d) univ w₀ y → EqOn y w (Ici 0) := by
  let C : ℝ := max (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ w₀) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rcases exists_globalForwardODESol_or_compact_exit (v := lvField d) (Ω := univ) (x₀ := w₀)
      isOpen_univ (locallyLipschitz_lvField d).locallyLipschitzOn (mem_univ w₀) with
    ⟨w, hw, huniq⟩ | ⟨T, _, w, _, hw, _, hcompact_exit⟩
  · refine ⟨w, hw, fun t ht i ↦ ?_, huniq⟩
    have ht0 : 0 ≤ t := ht
    have hw_ico := hw.restrict_Ico (show (0 : ℝ) < t + 1 by linarith)
    have ht_ico : t ∈ Ico 0 (t + 1) := ⟨ht0, by linarith⟩
    exact ⟨nonneg_of_isForwardODESolIco hw_ico hw₀ t ht_ico i,
      le_sup_max_one_of_isForwardODESolIco hd hw_ico hw₀ t ht_ico i,
      pos_iff_pos_zero_of_isForwardODESolIco hw_ico ht_ico i⟩
  · exfalso
    have hK : IsCompact (Metric.closedBall (0 : Fin d → ℝ) C) := isCompact_closedBall _ _
    obtain ⟨t₀, ht₀, hnotmem⟩ := hcompact_exit _ hK (fun _ _ ↦ mem_univ _)
    have hmem : w t₀ ∈ Metric.closedBall (0 : Fin d → ℝ) C := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hC_pos.le]
      intro i
      have hi_nn : 0 ≤ w t₀ i := nonneg_of_isForwardODESolIco hw hw₀ t₀ ht₀ i
      have hi_le : w t₀ i ≤ C := le_sup_max_one_of_isForwardODESolIco hd hw hw₀ t₀ ht₀ i
      rw [Real.norm_eq_abs, abs_of_nonneg hi_nn]
      exact hi_le
    exact hnotmem t₀ ⟨le_rfl, ht₀.2⟩ hmem

/-- **Global forward existence set (`τ = ∞`)** for every `w₀ ∈ ODE.lvNonnegOrthant d`. -/
theorem forwardExistenceSet_lvField_of_nonneg {d : ℕ} (hd : 1 ≤ d) {w₀ : Fin d → ℝ}
    (hw₀ : w₀ ∈ lvNonnegOrthant d) :
    forwardExistenceSet (lvField d) univ w₀ = Ici 0 := by
  obtain ⟨w, hw, _, _⟩ := existsUnique_globalForwardODESol_lvField_of_nonneg hd hw₀
  ext T
  exact ⟨fun hT ↦ hT.choose_spec.1, fun hT ↦ ⟨w, hw.restrict_Icc hT⟩⟩

/-- Every global forward solution of `ODE.lvField d` starting in `ODE.lvNonnegOrthant d` obeys
the exponential formula, support invariance, and uniform coordinate bound. -/
theorem isGlobalForwardODESol_lvField_properties {d : ℕ} (hd : 1 ≤ d) {w₀ : Fin d → ℝ}
    (hw₀ : w₀ ∈ lvNonnegOrthant d) {w : ℝ → Fin d → ℝ}
    (hw : IsGlobalForwardODESol (lvField d) univ w₀ w) :
    (∀ t ∈ Ici 0, ∀ i : Fin d,
      w t i = w₀ i * Real.exp (∫ s in (0 : ℝ)..t, (lvVec d i - (lvMatrix d).mulVec (w s) i))) ∧
    (∀ t ∈ Ici 0, ∀ i : Fin d,
      0 ≤ w t i ∧
      w t i ≤ max (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ w₀) 1 ∧
      (0 < w t i ↔ 0 < w₀ i) ∧ (w t i = 0 ↔ w₀ i = 0)) := by
  refine ⟨fun t ht i ↦ ?_, fun t ht i ↦ ?_⟩
  · have ht0 : 0 ≤ t := ht
    exact lv_sol_eq_mul_exp_of_isForwardODESolIco
      (hw.restrict_Ico (show (0 : ℝ) < t + 1 by linarith)) t ⟨ht0, by linarith⟩ i
  · have ht0 : 0 ≤ t := ht
    have hw_ico := hw.restrict_Ico (show (0 : ℝ) < t + 1 by linarith)
    have ht_ico : t ∈ Ico 0 (t + 1) := ⟨ht0, by linarith⟩
    exact ⟨nonneg_of_isForwardODESolIco hw_ico hw₀ t ht_ico i,
      le_sup_max_one_of_isForwardODESolIco hd hw_ico hw₀ t ht_ico i,
      pos_iff_pos_zero_of_isForwardODESolIco hw_ico ht_ico i,
      eq_zero_iff_zero_of_isForwardODESolIco hw_ico ht_ico i⟩

/-- **Proposition `prop:basic` (lines 585–614)**: for `1 ≤ d` and `w₀ ∈ (ℝ₊*)^d`, the Cauchy
problem for `ODE.lvField d` has maximal forward existence set `[0, ∞)` (`τ = ∞`), and admits a
unique global forward solution `w : ℝ → Fin d → ℝ` remaining in a bounded box `(0, C]^d`. -/
theorem prop_basic {d : ℕ} (hd : 1 ≤ d) {w₀ : Fin d → ℝ} (hw₀ : w₀ ∈ lvPosOrthant d) :
    forwardExistenceSet (lvField d) univ w₀ = Ici 0 ∧
    ∃ w : ℝ → Fin d → ℝ,
      IsGlobalForwardODESol (lvField d) (lvPosOrthant d) w₀ w ∧
      (∀ y : ℝ → Fin d → ℝ, IsGlobalForwardODESol (lvField d) univ w₀ y → EqOn y w (Ici 0)) ∧
      ∃ C > 0, ∀ t ∈ Ici 0, ∀ i : Fin d, 0 < w t i ∧ w t i ≤ C := by
  have hw₀_nn : w₀ ∈ lvNonnegOrthant d := lvPosOrthant_subset_lvNonnegOrthant d hw₀
  obtain ⟨w, hw, hbounds, huniq⟩ := existsUnique_globalForwardODESol_lvField_of_nonneg hd hw₀_nn
  let C : ℝ := max (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ w₀) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hw_pos : ∀ t ∈ Ici 0, ∀ i : Fin d, 0 < w t i := fun t ht i ↦
    (hbounds t ht i).2.2.mpr (hw₀ i)
  have hw_dom : IsGlobalForwardODESol (lvField d) (lvPosOrthant d) w₀ w :=
    ⟨hw.apply_zero, fun t ht i ↦ hw_pos t ht i, hw.2.2⟩
  exact ⟨forwardExistenceSet_lvField_of_nonneg hd hw₀_nn,
    w, hw_dom, huniq, C, hC, fun t ht i ↦ ⟨hw_pos t ht i, (hbounds t ht i).2.1⟩⟩

/-- Integrated log-coordinate formula along positive components of any global forward solution. -/
theorem log_sub_log_eq_integral_of_pos {d : ℕ} {w₀ : Fin d → ℝ} {w : ℝ → Fin d → ℝ}
    (hw : IsGlobalForwardODESol (lvField d) univ w₀ w) {i : Fin d} (hi : 0 < w₀ i)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.log (w t i) - Real.log (w₀ i) =
      ∫ s in (0 : ℝ)..t, (lvVec d i - (lvMatrix d).mulVec (w s) i) := by
  have hw_ico := hw.restrict_Ico (show (0 : ℝ) < t + 1 by linarith)
  have hwt := lv_sol_eq_mul_exp_of_isForwardODESolIco hw_ico t ⟨ht, by linarith⟩ i
  rw [hwt, Real.log_mul hi.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Product-integrating-factor identity `P(w(t)) = P(w₀) * exp (∫_0^t ψ(w(s)) ds)` for every
global forward solution (valid on both `(ℝ₊*)^d` and `∂(ℝ₊^d)`). -/
theorem lvProd_eq_mul_exp_of_isGlobalForwardODESol {d : ℕ} (hd : 1 ≤ d) {w₀ : Fin d → ℝ}
    {w : ℝ → Fin d → ℝ} (hw : IsGlobalForwardODESol (lvField d) univ w₀ w)
    {t : ℝ} (ht : 0 ≤ t) :
    lvProd d (w t) = lvProd d w₀ * Real.exp (∫ s in (0 : ℝ)..t, lvPsi d (w s)) := by
  have hw_ico := hw.restrict_Ico (show (0 : ℝ) < t + 1 by linarith)
  have hcont : ContinuousOn w (Icc 0 t) := hw.continuousOn.mono Icc_subset_Ici_self
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      IntervalIntegrable (fun s ↦ lvVec d i - (lvMatrix d).mulVec (w s) i) volume 0 t := by
    intro i _
    have hci : ContinuousOn (fun s ↦ lvVec d i - (lvMatrix d).mulVec (w s) i) (Icc 0 t) := by
      have hmv : ContinuousOn (fun s ↦ ∑ j : Fin d, lvMatrix d i j * w s j) (Icc 0 t) :=
        continuousOn_finsetSum Finset.univ fun j _ ↦
          continuousOn_const.mul ((continuous_apply j).comp_continuousOn hcont)
      exact continuousOn_const.sub (hmv.congr fun s _ ↦ rfl)
    exact hci.intervalIntegrable_of_Icc ht
  calc
    lvProd d (w t) = ∏ i : Fin d,
        (w₀ i * Real.exp (∫ s in (0 : ℝ)..t, (lvVec d i - (lvMatrix d).mulVec (w s) i))) := by
      rw [lvProd_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact lv_sol_eq_mul_exp_of_isForwardODESolIco hw_ico t ⟨ht, by linarith⟩ i
    _ = (∏ i : Fin d, w₀ i) *
        ∏ i : Fin d, Real.exp (∫ s in (0 : ℝ)..t, (lvVec d i - (lvMatrix d).mulVec (w s) i)) :=
      Finset.prod_mul_distrib
    _ = lvProd d w₀ *
        Real.exp (∑ i : Fin d, ∫ s in (0 : ℝ)..t, (lvVec d i - (lvMatrix d).mulVec (w s) i)) := by
      rw [lvProd_def, Real.exp_sum]
    _ = lvProd d w₀ *
        Real.exp (∫ s in (0 : ℝ)..t, ∑ i : Fin d, (lvVec d i - (lvMatrix d).mulVec (w s) i)) := by
      rw [intervalIntegral.integral_finsetSum hint]
    _ = lvProd d w₀ * Real.exp (∫ s in (0 : ℝ)..t, lvPsi d (w s)) := by
      congr 2
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      exact lvPsi_eq_sum hd (w s)

/-- Derivative of `P ∘ w` along any differentiable curve solving `w' = lvField d w`. -/
theorem hasDerivWithinAt_lvProd {d : ℕ} (hd : 1 ≤ d) {w : ℝ → Fin d → ℝ} {s : Set ℝ} {t : ℝ}
    (hw : HasDerivWithinAt w (lvField d (w t)) s t) :
    HasDerivWithinAt (fun r ↦ lvProd d (w r)) (lvPsi d (w t) * lvProd d (w t)) s t := by
  have hpi : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      HasDerivWithinAt (fun r ↦ w r i) (lvField d (w t) i) s t := fun i _ ↦
    hasDerivWithinAt_pi.mp hw i
  have hprod := HasDerivWithinAt.fun_finsetProd (u := Finset.univ) hpi
  refine hprod.congr_deriv ?_
  have hterm : ∀ i : Fin d,
      (∏ j ∈ Finset.univ.erase i, w t j) * lvField d (w t) i =
        (lvVec d i - (lvMatrix d).mulVec (w t) i) * lvProd d (w t) := fun i ↦ by
    rw [lvField_eq_mulVec (w t) i]
    have hsplit : w t i * ∏ j ∈ Finset.univ.erase i, w t j = lvProd d (w t) :=
      Finset.mul_prod_erase Finset.univ (fun j ↦ w t j) (Finset.mem_univ i)
    calc
      (∏ j ∈ Finset.univ.erase i, w t j) * (w t i * (lvVec d i - (lvMatrix d).mulVec (w t) i))
        = (lvVec d i - (lvMatrix d).mulVec (w t) i) * (w t i * ∏ j ∈ Finset.univ.erase i, w t j) :=
          by ring
      _ = (lvVec d i - (lvMatrix d).mulVec (w t) i) * lvProd d (w t) := by rw [hsplit]
  calc
    ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, w t j) * lvField d (w t) i
      = ∑ i : Fin d, (lvVec d i - (lvMatrix d).mulVec (w t) i) * lvProd d (w t) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (∑ i : Fin d, (lvVec d i - (lvMatrix d).mulVec (w t) i)) * lvProd d (w t) := by
        rw [← Finset.sum_mul]
    _ = lvPsi d (w t) * lvProd d (w t) := by rw [lvPsi_eq_sum hd (w t)]

/-- Two-sided derivative of `P ∘ w` along a curve with `HasDerivAt w (lvField d (w t)) t`. -/
theorem hasDerivAt_lvProd {d : ℕ} (hd : 1 ≤ d) {w : ℝ → Fin d → ℝ} {t : ℝ}
    (hw : HasDerivAt w (lvField d (w t)) t) :
    HasDerivAt (fun r ↦ lvProd d (w r)) (lvPsi d (w t) * lvProd d (w t)) t := by
  rw [← hasDerivWithinAt_univ] at hw ⊢
  exact hasDerivWithinAt_lvProd hd hw

/-! ## 4. Goh's Lyapunov Function and Global Asymptotic Stability -/

private lemma scalar_relative_entropy_nonneg {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    0 ≤ x - a - a * Real.log (x / a) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx ha)
  have hmul := mul_le_mul_of_nonneg_left hlog ha.le
  have heq : a * (x / a - 1) = x - a := by field_simp [ha.ne']
  linarith

private lemma scalar_relative_entropy_eq_zero_iff {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    x - a - a * Real.log (x / a) = 0 ↔ x = a := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [ha.ne']⟩
  by_contra hne
  have hu_pos : 0 < x / a := div_pos hx ha
  have hu_ne1 : x / a ≠ 1 := fun hdiv ↦ hne <| by
    calc
      x = (x / a) * a := by field_simp [ha.ne']
      _ = 1 * a := by rw [hdiv]
      _ = a := one_mul a
  have hlog_ne : Real.log (x / a) ≠ 0 := by
    rw [Real.log_ne_zero]
    exact ⟨hu_pos.ne', hu_ne1, by linarith⟩
  have hlt := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log hu_pos] at hlt
  have hmul : a * (Real.log (x / a) + 1) < a * (x / a) := mul_lt_mul_of_pos_left hlt ha
  have heq : a * (x / a) = x := by field_simp [ha.ne']
  linarith

/-- Nonnegativity of `ODE.lvLyapunov` on `ODE.lvPosOrthant d` when `0 ≤ lam i`. -/
theorem lvLyapunov_nonneg {d : ℕ} {lam w : Fin d → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hw : ∀ i, 0 < w i) : 0 ≤ lvLyapunov d lam w := by
  rw [lvLyapunov_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hlam i) (scalar_relative_entropy_nonneg (lvEqPt_pos d i) (hw i))

/-- `ODE.lvLyapunov` vanishes on `ODE.lvPosOrthant d` iff `w = ODE.lvEqPt d` (for `0 < lam i`). -/
theorem lvLyapunov_eq_zero_iff {d : ℕ} {lam w : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    (hw : ∀ i, 0 < w i) : lvLyapunov d lam w = 0 ↔ w = lvEqPt d := by
  rw [lvLyapunov_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hlam i).le (scalar_relative_entropy_nonneg (lvEqPt_pos d i) (hw i))]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i _ ↦ by
    rw [h, lvEqPt_apply, div_self (by positivity), Real.log_one]; ring⟩
  have hi := h i (Finset.mem_univ i)
  have h0 : w i - lvEqPt d i - lvEqPt d i * Real.log (w i / lvEqPt d i) = 0 :=
    (mul_eq_zero.mp hi).resolve_left (hlam i).ne'
  exact (scalar_relative_entropy_eq_zero_iff (lvEqPt_pos d i) (hw i)).mp h0

/-- Quadratic symmetrization identity `2 * (u ⬝ᵥ (D * A) *ᵥ u) = u ⬝ᵥ (D A + (D A)ᵀ) *ᵥ u`. -/
private lemma two_mul_dotProduct_diag_mul_lvMatrix (d : ℕ) (lam u : Fin d → ℝ) :
    2 * (u ⬝ᵥ ((Matrix.diagonal lam * lvMatrix d) *ᵥ u)) =
      u ⬝ᵥ (lvWeightedSym d lam *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, lvWeightedSym_apply, Matrix.diagonal_mul]
  have hswap : ∑ i : Fin d, u i * ∑ j : Fin d, lam j * lvMatrix d j i * u j =
      ∑ i : Fin d, u i * ∑ j : Fin d, lam i * lvMatrix d i j * u j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [add_mul, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, hswap]
  ring

/-- Right-hand / within-set derivative of `ODE.lvLyapunov` along any solution of `ODE.lvField d`
with strictly positive state at `t`. -/
theorem hasDerivWithinAt_lvLyapunov {d : ℕ} (lam : Fin d → ℝ) {w : ℝ → Fin d → ℝ}
    {s : Set ℝ} {t : ℝ} (hw : HasDerivWithinAt w (lvField d (w t)) s t)
    (hw_pos : ∀ i, 0 < w t i) :
    HasDerivWithinAt (fun r ↦ lvLyapunov d lam (w r))
      (-(1 / 2) * dotProduct (w t - lvEqPt d) ((lvWeightedSym d lam).mulVec (w t - lvEqPt d)))
      s t := by
  have hsum : HasDerivWithinAt
      (fun r ↦ ∑ i : Fin d,
        lam i * (w r i - lvEqPt d i - lvEqPt d i * Real.log (w r i / lvEqPt d i)))
      (∑ i : Fin d, lam i * (lvField d (w t) i - lvEqPt d i * (lvField d (w t) i / w t i)))
      s t := by
    refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
    have hwi : HasDerivWithinAt (fun r ↦ w r i) (lvField d (w t) i) s t :=
      hasDerivWithinAt_pi.mp hw i
    have hdiv : HasDerivWithinAt (fun r ↦ w r i / lvEqPt d i)
        (lvField d (w t) i / lvEqPt d i) s t := hwi.div_const (lvEqPt d i)
    have hne : w t i / lvEqPt d i ≠ 0 := div_ne_zero (hw_pos i).ne' (lvEqPt_pos d i).ne'
    have hlog := hdiv.log hne
    have hlog' : HasDerivWithinAt (fun r ↦ Real.log (w r i / lvEqPt d i))
        (lvField d (w t) i / w t i) s t := by
      refine hlog.congr_deriv ?_
      have ha : lvEqPt d i ≠ 0 := (lvEqPt_pos d i).ne'
      field_simp [ha, (hw_pos i).ne']
    exact (((hwi.sub_const (lvEqPt d i)).sub (hlog'.const_mul (lvEqPt d i))).const_mul (lam i))
  have hfun : (fun r ↦ lvLyapunov d lam (w r)) =
      fun r ↦ ∑ i : Fin d,
        lam i * (w r i - lvEqPt d i - lvEqPt d i * Real.log (w r i / lvEqPt d i)) :=
    funext fun r ↦ lvLyapunov_def d lam (w r)
  rw [hfun]
  refine hsum.congr_deriv ?_
  let u : Fin d → ℝ := w t - lvEqPt d
  have hterm : ∀ i : Fin d,
      lam i * (lvField d (w t) i - lvEqPt d i * (lvField d (w t) i / w t i)) =
        -(u i * ((Matrix.diagonal lam * lvMatrix d) *ᵥ u) i) := fun i ↦ by
    have hwi_ne : w t i ≠ 0 := (hw_pos i).ne'
    have hFi : lvField d (w t) i = w t i * (lvVec d i - (lvMatrix d).mulVec (w t) i) :=
      lvField_eq_mulVec (w t) i
    have hdiff : lvVec d i - (lvMatrix d).mulVec (w t) i = -((lvMatrix d).mulVec u i) := by
      have heq : lvVec d i = (lvMatrix d *ᵥ lvEqPt d) i :=
        (congrFun (lvMatrix_mulVec_lvEqPt d) i).symm
      rw [heq]
      dsimp [u]
      rw [Matrix.mulVec_sub, Pi.sub_apply]
      ring
    have hdiag : ((Matrix.diagonal lam * lvMatrix d) *ᵥ u) i =
        lam i * (lvMatrix d).mulVec u i := by
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hFi, hdiff, hdiag]
    dsimp [u]
    field_simp [hwi_ne]
    ring
  calc
    ∑ i : Fin d, lam i * (lvField d (w t) i - lvEqPt d i * (lvField d (w t) i / w t i))
      = - ∑ i : Fin d, u i * ((Matrix.diagonal lam * lvMatrix d) *ᵥ u) i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = - (u ⬝ᵥ ((Matrix.diagonal lam * lvMatrix d) *ᵥ u)) := rfl
    _ = -(1 / 2) * (u ⬝ᵥ (lvWeightedSym d lam *ᵥ u)) := by
        linarith [two_mul_dotProduct_diag_mul_lvMatrix d lam u]

/-- Two-sided derivative of `ODE.lvLyapunov` along a solution with `HasDerivAt w ... t`. -/
theorem hasDerivAt_lvLyapunov {d : ℕ} (lam : Fin d → ℝ) {w : ℝ → Fin d → ℝ} {t : ℝ}
    (hw : HasDerivAt w (lvField d (w t)) t) (hw_pos : ∀ i, 0 < w t i) :
    HasDerivAt (fun r ↦ lvLyapunov d lam (w r))
      (-(1 / 2) * dotProduct (w t - lvEqPt d) ((lvWeightedSym d lam).mulVec (w t - lvEqPt d)))
      t := by
  rw [← hasDerivWithinAt_univ] at hw ⊢
  exact hasDerivWithinAt_lvLyapunov lam hw hw_pos

private lemma bdd_exp_relative_entropy_sublevel {a M : ℝ} (ha : 0 < a) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ r : ℝ,
      Real.exp r - a - a * (r - Real.log a) ≤ M → |r| ≤ R := by
  let L : ℝ := -(M + a - a * Real.log a) / a
  let U : ℝ := (M + a - a * Real.log a - 2 * a * (1 - Real.log (2 * a))) / a
  refine ⟨max |L| |U|, le_trans (abs_nonneg L) (le_max_left _ _), fun r hr ↦ ?_⟩
  have hlo : L ≤ r := by
    have hexp_nn : 0 ≤ Real.exp r := (Real.exp_pos r).le
    have h1 : -a * r ≤ M + a - a * Real.log a := by linarith
    have h2 : -(M + a - a * Real.log a) ≤ a * r := by linarith
    exact (div_le_iff₀' ha).mpr h2
  have hhi : r ≤ U := by
    have ha2 : 0 < 2 * a := by positivity
    have hadd := Real.add_one_le_exp (r - Real.log (2 * a))
    have hmul : (2 * a) * (r - Real.log (2 * a) + 1) ≤ Real.exp r := by
      calc
        (2 * a) * (r - Real.log (2 * a) + 1)
          ≤ (2 * a) * Real.exp (r - Real.log (2 * a)) := mul_le_mul_of_nonneg_left hadd ha2.le
        _ = Real.exp r := by
          rw [Real.exp_sub, Real.exp_log ha2]
          field_simp [ha2.ne']
    have har : a * r ≤ M + a - a * Real.log a - 2 * a * (1 - Real.log (2 * a)) := by
      linarith
    exact (le_div_iff₀' ha).mpr har
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left |L| |U|)).trans ((neg_abs_le L).trans hlo),
    hhi.trans ((le_abs_self U).trans (le_max_right |L| |U|))⟩

/-- **Goh's theorem (lines 665–669, 769–795)**: if `1 ≤ d` and `lam : Fin d → ℝ` has
`∀ i, 0 < lam i` and positive definite symmetrization `(lvWeightedSym d lam).PosDef`, then every
global forward solution `w` of `ODE.lvField d` starting in `ODE.lvPosOrthant d` converges to
`ODE.lvEqPt d` as `t → +∞`. -/
theorem goh_tendsto_of_posDef {d : ℕ} (hd : 1 ≤ d) {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) (hPD : (lvWeightedSym d lam).PosDef)
    {w₀ : Fin d → ℝ} (hw₀ : w₀ ∈ lvPosOrthant d) {w : ℝ → Fin d → ℝ}
    (hw : IsGlobalForwardODESol (lvField d) univ w₀ w) :
    Tendsto w atTop (𝓝 (lvEqPt d)) := by
  have hw_pos : ∀ t ∈ Ici 0, ∀ i : Fin d, 0 < w t i := fun t ht i ↦
    ((isGlobalForwardODESol_lvField_properties hd (lvPosOrthant_subset_lvNonnegOrthant d hw₀)
      hw).2 t ht i).2.2.1.mpr (hw₀ i)
  let x : ℝ → Fin d → ℝ := fun t i ↦ Real.log (w (t + 1) i)
  let expVec : (Fin d → ℝ) → (Fin d → ℝ) := fun z i ↦ Real.exp (z i)
  let fLog : (Fin d → ℝ) → (Fin d → ℝ) := fun z ↦ lvVec d - (lvMatrix d).mulVec (expVec z)
  let V : (Fin d → ℝ) → ℝ := fun z ↦ lvLyapunov d lam (expVec z)
  let W : (Fin d → ℝ) → ℝ := fun z ↦
    (1 / 2) * dotProduct (expVec z - lvEqPt d) ((lvWeightedSym d lam).mulVec (expVec z - lvEqPt d))
  have hexp_cont : Continuous expVec :=
    continuous_pi fun i ↦ Real.continuous_exp.comp (continuous_apply i)
  have hf_cont : Continuous fLog := by
    refine continuous_const.sub (continuous_pi fun i ↦ ?_)
    exact continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp hexp_cont)
  have hV_cont : Continuous V := by
    simp only [V, lvLyapunov_def]
    refine continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul ?_
    have hpos : ∀ z : Fin d → ℝ, expVec z i / lvEqPt d i ≠ 0 := fun z ↦
      div_ne_zero (Real.exp_pos _).ne' (lvEqPt_pos d i).ne'
    exact (((continuous_apply i).comp hexp_cont).sub continuous_const).sub
      (continuous_const.mul
        ((((continuous_apply i).comp hexp_cont).div_const (lvEqPt d i)).log hpos))
  have hW_cont : Continuous W := by
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
    have hdiff : Continuous (fun z ↦ expVec z - lvEqPt d) := hexp_cont.sub continuous_const
    exact ((continuous_apply i).comp hdiff).mul
      (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp hdiff))
  have hW_nonneg : ∀ z : Fin d → ℝ, 0 ≤ W z := fun z ↦ by
    refine mul_nonneg (by positivity) ?_
    simpa [star_trivial] using hPD.posSemidef.dotProduct_mulVec_nonneg (expVec z - lvEqPt d)
  have hx_exp : ∀ s ≥ (0 : ℝ), expVec (x s) = w (s + 1) := fun s hs ↦ funext fun i ↦
    Real.exp_log (hw_pos (s + 1) (show 0 ≤ s + 1 by linarith) i)
  have hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x (fLog (x t)) t := fun t ht ↦ by
    rw [hasDerivAt_pi]
    intro i
    have ht1 : 0 < t + 1 := by linarith
    have hw_at : HasDerivAt (fun s ↦ w (s + 1) i) (lvField d (w (t + 1)) i) t :=
      (hasDerivAt_pi.mp (hw.hasDerivAt ht1) i).comp_add_const t 1
    have hpos_t1 : w (t + 1) i ≠ 0 := (hw_pos (t + 1) ht1.le i).ne'
    have hlog := hw_at.log hpos_t1
    refine hlog.congr_deriv ?_
    rw [lvField_eq_mulVec (w (t + 1)) i, mul_div_cancel_left₀ _ hpos_t1]
    dsimp [fLog]
    rw [hx_exp t ht]
  have hVd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (V ∘ x) (-W (x t)) (Ici t) t := fun t ht ↦ by
    have ht1 : 0 < t + 1 := by linarith
    have hw_shift : HasDerivAt (fun s ↦ w (s + 1)) (lvField d (w (t + 1))) t :=
      (hw.hasDerivAt ht1).comp_add_const t 1
    have hlyap := hasDerivAt_lvLyapunov lam hw_shift (fun i ↦ hw_pos (t + 1) ht1.le i)
    have hV_eq : ∀ s ∈ Ici t, (V ∘ x) s = lvLyapunov d lam (w (s + 1)) := fun s hs ↦ by
      simp [V, hx_exp s (ht.trans hs)]
    have hderiv_eq : -W (x t) =
        -(1 / 2) * dotProduct (w (t + 1) - lvEqPt d)
          ((lvWeightedSym d lam).mulVec (w (t + 1) - lvEqPt d)) := by
      simp [W, hx_exp t ht]
    rw [hderiv_eq]
    exact hlyap.hasDerivWithinAt.congr hV_eq (hV_eq t le_rfl)
  have hbdd : Bornology.IsBounded {y : Fin d → ℝ | V y ≤ V (x 0)} := by
    have hcoord : ∀ i : Fin d, ∃ R : ℝ, 0 ≤ R ∧
        ∀ y ∈ {y : Fin d → ℝ | V y ≤ V (x 0)}, |y i| ≤ R := fun i ↦ by
      obtain ⟨R, hR0, hR⟩ := bdd_exp_relative_entropy_sublevel
        (M := V (x 0) / lam i) (lvEqPt_pos d i)
      refine ⟨R, hR0, fun y hy ↦ hR (y i) ?_⟩
      have hterm_le : lam i *
          (expVec y i - lvEqPt d i - lvEqPt d i * Real.log (expVec y i / lvEqPt d i)) ≤
          V (x 0) := by
        have hsum_nn : ∀ j ∈ (Finset.univ : Finset (Fin d)), 0 ≤ lam j *
            (expVec y j - lvEqPt d j - lvEqPt d j * Real.log (expVec y j / lvEqPt d j)) :=
          fun j _ ↦ mul_nonneg (hlam j).le
            (scalar_relative_entropy_nonneg (lvEqPt_pos d j) (Real.exp_pos _))
        exact (Finset.single_le_sum hsum_nn (Finset.mem_univ i)).trans hy
      have hdiv_le : expVec y i - lvEqPt d i - lvEqPt d i * Real.log (expVec y i / lvEqPt d i) ≤
          V (x 0) / lam i := (le_div_iff₀' (hlam i)).mpr hterm_le
      have hlog_eq : Real.log (expVec y i / lvEqPt d i) = y i - Real.log (lvEqPt d i) := by
        change Real.log (Real.exp (y i) / lvEqPt d i) = y i - Real.log (lvEqPt d i)
        rw [Real.log_div (Real.exp_pos _).ne' (lvEqPt_pos d i).ne', Real.log_exp]
      change Real.exp (y i) - lvEqPt d i - lvEqPt d i * Real.log (Real.exp (y i) / lvEqPt d i) ≤
          V (x 0) / lam i at hdiv_le
      rw [hlog_eq] at hdiv_le
      exact hdiv_le
    choose R hR0 hR using hcoord
    let Rmax : ℝ := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ R
    have hRmax0 : 0 ≤ Rmax := (hR0 ⟨0, hd⟩).trans (Finset.le_sup' R (Finset.mem_univ _))
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)]
    refine ⟨Rmax, fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hRmax0]
    intro i
    rw [Real.norm_eq_abs]
    exact (hR i y hy).trans (Finset.le_sup' R (Finset.mem_univ i))
  let eqLog : Fin d → ℝ := fun i ↦ Real.log (lvEqPt d i)
  have hinv : ∀ z : ℝ → Fin d → ℝ, (∀ t ≥ (0 : ℝ), HasDerivAt z (fLog (z t)) t) →
      (∀ t ≥ (0 : ℝ), z t ∈ {y : Fin d → ℝ | V y ≤ V (x 0) ∧ W y = 0}) →
      ∀ t ≥ (0 : ℝ), z t = eqLog := by
    intro z _ hz_in t ht
    have hW0 : W (z t) = 0 := (hz_in t ht).2
    have hdot0 : dotProduct (expVec (z t) - lvEqPt d)
        ((lvWeightedSym d lam).mulVec (expVec (z t) - lvEqPt d)) = 0 := by
      dsimp [W] at hW0
      linarith
    have hu0 : expVec (z t) - lvEqPt d = 0 := by
      by_contra hne
      have hpos : 0 < dotProduct (expVec (z t) - lvEqPt d)
          ((lvWeightedSym d lam).mulVec (expVec (z t) - lvEqPt d)) := by
        simpa [star_trivial] using hPD.dotProduct_mulVec_pos hne
      linarith
    ext i
    have hei : Real.exp (z t i) = lvEqPt d i := sub_eq_zero.mp (congrFun hu0 i)
    change z t i = Real.log (lvEqPt d i)
    rw [← hei, Real.log_exp]
  have hx_lim : Tendsto x atTop (𝓝 eqLog) :=
    tendsto_of_lasalle_of_isBounded hf_cont hx_deriv hV_cont hbdd hW_cont hW_nonneg hVd
      (fun _ _ ↦ le_rfl) hinv
  have hexp_lim : Tendsto (fun t ↦ expVec (x t)) atTop (𝓝 (expVec eqLog)) :=
    (hexp_cont.tendsto eqLog).comp hx_lim
  have heq_target : expVec eqLog = lvEqPt d := funext fun i ↦
    Real.exp_log (lvEqPt_pos d i)
  rw [heq_target] at hexp_lim
  have hshift_lim : Tendsto (fun t ↦ w (t + 1)) atTop (𝓝 (lvEqPt d)) :=
    hexp_lim.congr' (eventually_atTop.mpr ⟨0, hx_exp⟩)
  have hsub1 : Tendsto (fun t : ℝ ↦ t - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  have hcomp := hshift_lim.comp hsub1
  have hfun_eq : ((fun t ↦ w (t + 1)) ∘ fun t : ℝ ↦ t - 1) = w :=
    funext fun t ↦ by simp [sub_add_cancel]
  rwa [hfun_eq] at hcomp

/-! ## 5. Explicit `1 ≤ d ≤ 10` Diagonal-Lyapunov Certificate -/

/-- Explicit positive rational weights for `d = 10` (Equation `eq:onemillion`, lines 696–700). -/
def lam10 : Fin 10 → ℚ :=
  ![1024, 227, 118, 92, 89, 97, 116, 153, 232, 481]

/-- Definitional equation for `ODE.lam10`. -/
lemma lam10_def : lam10 = ![1024, 227, 118, 92, 89, 97, 116, 153, 232, 481] := rfl

/-- Positivity of all ten weights in `ODE.lam10`. -/
theorem lam10_pos (i : Fin 10) : 0 < lam10 i := by
  fin_cases i <;> decide

private def lam10Fn (k : ℕ) : ℚ :=
  if k = 0 then 1024 else if k = 1 then 227 else if k = 2 then 118
  else if k = 3 then 92 else if k = 4 then 89 else if k = 5 then 97
  else if k = 6 then 116 else if k = 7 then 153 else if k = 8 then 232
  else if k = 9 then 481 else 0

private lemma lam10_eq_lam10Fn (i : Fin 10) : lam10 i = lam10Fn i.1 := by
  fin_cases i <;> rfl

/-- Rational interaction matrix `ODE.lvMatrix` for `1 ≤ d ≤ 10` certification. -/
private def lvMatrixRat (d : ℕ) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of fun i j ↦
    (if i = j then 1 else 0) + (if j.1 = 0 then 1 else 0) - (if i.1 + 1 = j.1 then 1 else 0)

/-- Rational symmetrized weighted matrix `D A + (D A)ᵀ`. -/
private def lvWeightedSymRat (d : ℕ) (lam : Fin d → ℚ) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.diagonal lam * lvMatrixRat d + (Matrix.diagonal lam * lvMatrixRat d)ᵀ

private lemma lvWeightedSymRat_map_real (d : ℕ) (lam : Fin d → ℚ) :
    (lvWeightedSymRat d lam).map (Rat.cast : ℚ → ℝ) =
      lvWeightedSym d (fun i ↦ (lam i : ℝ)) := by
  ext i j
  simp only [Matrix.map_apply, lvWeightedSymRat, lvMatrixRat, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.of_apply, lvWeightedSym_apply,
    lvMatrix_apply, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℝ),
    Rat.cast_one, Rat.cast_zero]

private def s10Fn (i j : ℕ) : ℚ :=
  lam10Fn i * ((if i = j then 1 else 0) + (if j = 0 then 1 else 0) - (if i + 1 = j then 1 else 0)) +
  lam10Fn j * ((if j = i then 1 else 0) + (if i = 0 then 1 else 0) - (if j + 1 = i then 1 else 0))

private lemma s10Fn_symm (i j : ℕ) : s10Fn i j = s10Fn j i := by
  simp only [s10Fn]
  ring

private lemma lvWeightedSymRat_ten_eq_s10Fn (i j : Fin 10) :
    lvWeightedSymRat 10 lam10 i j = s10Fn i.1 j.1 := by
  have hij : (i = j) ↔ (i.1 = j.1) := Fin.val_inj.symm
  have hji : (j = i) ↔ (j.1 = i.1) := Fin.val_inj.symm
  simp only [lvWeightedSymRat, lvMatrixRat, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.diagonal_mul, Matrix.of_apply, s10Fn, lam10_eq_lam10Fn, hij, hji]

/-- Explicit unit lower-triangular factor `L` of the `LDLᵀ` decomposition of `D A + (D A)ᵀ`
for `d = 10`. -/
private def l10Fn (i j : ℕ) : ℚ :=
  if i = 0 then if j = 0 then 1 else 0
  else if i = 1 then
    if j = 0 then -797 / 4096 else if j = 1 then 1 else 0
  else if i = 2 then
    if j = 0 then 59 / 2048 else if j = 1 then -278582 / 408125 else if j = 2 then 1 else 0
  else if i = 3 then
    if j = 0 then 23 / 1024 else if j = 1 then 73324 / 1224375
    else if j = 2 then -266587 / 229448 else if j = 3 then 1 else 0
  else if i = 4 then
    if j = 0 then 89 / 4096 else if j = 1 then 70933 / 1224375
    else if j = 2 then 3777961 / 38088368 else if j = 3 then -58014259 / 37775990
    else if j = 4 then 1 else 0
  else if i = 5 then
    if j = 0 then 97 / 4096 else if j = 1 then 77309 / 1224375
    else if j = 2 then 4117553 / 38088368 else if j = 3 then 5790997 / 37775990
    else if j = 4 then -125857941347 / 70093243834 else if j = 5 then 1 else 0
  else if i = 6 then
    if j = 0 then 29 / 1024 else if j = 1 then 92452 / 1224375
    else if j = 2 then 42449 / 328348 else if j = 3 then 3462658 / 18887995
    else if j = 4 then 8172425852 / 35046621917
    else if j = 5 then -664314148962 / 342511544027 else if j = 6 then 1 else 0
  else if i = 7 then
    if j = 0 then 153 / 4096 else if j = 1 then 40647 / 408125
    else if j = 2 then 6494697 / 38088368 else if j = 3 then 9134253 / 37775990
    else if j = 4 then 10779147891 / 35046621917
    else if j = 5 then 120204261130 / 342511544027
    else if j = 6 then -17184201606737 / 9545111260463 else if j = 7 then 1 else 0
  else if i = 8 then
    if j = 0 then 29 / 512 else if j = 1 then 184904 / 1224375
    else if j = 2 then 42449 / 164174 else if j = 3 then 6925316 / 18887995
    else if j = 4 then 16344851704 / 35046621917
    else if j = 5 then 1640434622480 / 3082603896243
    else if j = 6 then 4066016755976 / 9545111260463
    else if j = 7 then -1403371209602503 / 965047497367580 else if j = 8 then 1 else 0
  else if i = 9 then
    if j = 0 then 481 / 4096 else if j = 1 then 383357 / 1224375
    else if j = 2 then 20417969 / 38088368 else if j = 3 then 28716181 / 37775990
    else if j = 4 then 33887386507 / 35046621917
    else if j = 5 then 3401073506090 / 3082603896243
    else if j = 6 then 8429974394933 / 9545111260463
    else if j = 7 then 59120304250969 / 482523748683790
    else if j = 8 then -3044660815735178638 / 1600970703226887593
    else if j = 9 then 1 else 0
  else 0

private def d10Fn (k : ℕ) : ℚ :=
  if k = 0 then 4096 else if k = 1 then 1224375 / 4096
  else if k = 2 then 38088368 / 408125 else if k = 3 then 18887995 / 344172
  else if k = 4 then 70093243834 / 1567703585 else if k = 5 then 3082603896243 / 70093243834
  else if k = 6 then 19090222520926 / 342511544027
  else if k = 7 then 965047497367580 / 9545111260463
  else if k = 8 then 1600970703226887593 / 8685427476308220
  else if k = 9 then 17119136177785861956 / 1600970703226887593 else 0

private def l10Mat : Matrix (Fin 10) (Fin 10) ℚ := Matrix.of fun i j ↦ l10Fn i.1 j.1

private def d10Vec : Fin 10 → ℚ := fun k ↦ d10Fn k.1

private lemma d10Vec_pos (i : Fin 10) : 0 < d10Vec i := by
  rcases i with ⟨k, hk⟩
  interval_cases k <;> simp [d10Vec, d10Fn]

private lemma l10Mat_diag (i : Fin 10) : l10Mat i i = 1 := by
  rcases i with ⟨k, hk⟩
  interval_cases k <;> simp [l10Mat, l10Fn]

private lemma l10Mat_upper (i j : Fin 10) (hij : i < j) : l10Mat i j = 0 := by
  rcases i with ⟨a, ha⟩
  rcases j with ⟨b, hb⟩
  have hab : a < b := hij
  interval_cases a <;> interval_cases b <;> first | omega | simp [l10Mat, l10Fn]

private lemma mulVec_transpose_injective_of_unitLower {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ)
    (hdiag : ∀ i, L i i = 1) (hupper : ∀ i j, i < j → L i j = 0) :
    Function.Injective fun x ↦ Lᵀ *ᵥ x := by
  intro u v huv
  have huv' : Lᵀ *ᵥ u = Lᵀ *ᵥ v := huv
  rw [← sub_eq_zero]
  set x : Fin n → ℚ := u - v
  have hx : Lᵀ *ᵥ x = 0 := by
    dsimp [x]
    rw [Matrix.mulVec_sub, huv', sub_self]
  have hzero : ∀ k : ℕ, ∀ m : ℕ, m ≤ k → ∀ hm : m < n, x ⟨n - 1 - m, by omega⟩ = 0 := by
    intro k
    induction k with
    | zero =>
      intro m hm hm_lt
      have hm0 : m = 0 := Nat.le_zero.mp hm
      subst hm0
      let i : Fin n := ⟨n - 1 - 0, by omega⟩
      have hrow := congrFun hx i
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hrow
      have hterm : ∀ j : Fin n, Lᵀ i j * x j = if j = i then x i else 0 := fun j ↦ by
        rcases eq_or_ne j i with rfl | hne
        · rw [Matrix.transpose_apply, hdiag i, one_mul]
          simp
        · have hj_lt : j.1 < n := j.isLt
          have hlt : j < i := lt_of_le_of_ne (by change j.1 ≤ n - 1 - 0; omega) hne
          rw [Matrix.transpose_apply, hupper j i hlt, zero_mul]
          simp [hne]
      have hsum_eq : ∑ j : Fin n, Lᵀ i j * x j = x i := by
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum_eq] at hrow
      exact hrow
    | succ k ih =>
      intro m hmk hm_lt
      rcases lt_or_eq_of_le hmk with hlt | rfl
      · exact ih m (Nat.lt_succ_iff.mp hlt) hm_lt
      let i : Fin n := ⟨n - 1 - (k + 1), by omega⟩
      have hrow := congrFun hx i
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hrow
      have hterm : ∀ j : Fin n, Lᵀ i j * x j =
          if j = i then x i else if j < i then 0 else L j i * x j := fun j ↦ by
        rcases lt_trichotomy j i with hlt | rfl | hgt
        · simp [hlt.ne, hlt, Matrix.transpose_apply, hupper j i hlt]
        · simp [Matrix.transpose_apply, hdiag i]
        · have hne : j ≠ i := hgt.ne'
          have hnlt : ¬ j < i := not_lt_of_gt hgt
          simp [hne, hnlt, Matrix.transpose_apply]
      have hgt0 : ∀ j : Fin n, i < j → x j = 0 := fun j hij ↦ by
        have hij_val : n - 1 - (k + 1) < j.1 := hij
        have hj_lt : j.1 < n := j.isLt
        have hm' : n - 1 - j.1 ≤ k := by omega
        have hj_eq : j = ⟨n - 1 - (n - 1 - j.1), by omega⟩ := by
          ext; dsimp; omega
        rw [hj_eq]
        exact ih (n - 1 - j.1) hm' (by omega)
      have hsplit : ∑ j : Fin n, Lᵀ i j * x j = x i := by
        calc
          ∑ j : Fin n, Lᵀ i j * x j
            = ∑ j : Fin n, (if j = i then x i else if j < i then 0 else L j i * x j) :=
              Finset.sum_congr rfl fun j _ ↦ hterm j
          _ = ∑ j : Fin n, (if j = i then x i else 0) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              split_ifs with hji hlt
              · rfl
              · rfl
              · have hgt : i < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hji)
                rw [hgt0 j hgt, mul_zero]
          _ = x i := by simp
      rw [hsplit] at hrow
      exact hrow
  ext ⟨m, hm⟩
  have hm_eq : (⟨n - 1 - (n - 1 - m), by omega⟩ : Fin n) = ⟨m, hm⟩ := by
    ext; dsimp; omega
  rw [← hm_eq]
  exact hzero (n - 1 - m) (n - 1 - m) le_rfl (by omega)

private lemma sum_fin10_eq_sum_range (f : ℕ → ℚ) :
    (∑ k : Fin 10, f k.1) = ∑ k ∈ Finset.range 10, f k := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Fin.val_zero, Fin.val_succ, zero_add, add_zero]
  ring

private lemma l10Fn_eq_zero_of_lt {i k : ℕ} (hi : i < 10) (hk : k < 10) (hik : i < k) :
    l10Fn i k = 0 := by
  interval_cases i <;> interval_cases k <;> first | omega | simp [l10Fn]

private lemma ldlt_entry_0_4 (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ i) :
    (∑ k ∈ Finset.range (j + 1), l10Fn i k * d10Fn k * l10Fn j k) = s10Fn i j := by
  interval_cases i <;> interval_cases j <;>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      l10Fn, d10Fn, s10Fn, lam10Fn] <;> norm_num

private lemma ldlt_entry_5_7 (i j : ℕ) (hi5 : 5 ≤ i) (hi7 : i ≤ 7) (hj : j ≤ i) :
    (∑ k ∈ Finset.range (j + 1), l10Fn i k * d10Fn k * l10Fn j k) = s10Fn i j := by
  interval_cases i <;> interval_cases j <;>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      l10Fn, d10Fn, s10Fn, lam10Fn] <;> norm_num

private lemma ldlt_entry_8_9 (i j : ℕ) (hi8 : 8 ≤ i) (hi9 : i < 10) (hj : j ≤ i) :
    (∑ k ∈ Finset.range (j + 1), l10Fn i k * d10Fn k * l10Fn j k) = s10Fn i j := by
  interval_cases i <;> interval_cases j <;>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      l10Fn, d10Fn, s10Fn, lam10Fn] <;> norm_num

private lemma ldlt_entry_nat (i j : ℕ) (hi : i < 10) (hj : j ≤ i) :
    (∑ k ∈ Finset.range 10, l10Fn i k * d10Fn k * l10Fn j k) = s10Fn i j := by
  have hsub : ∑ k ∈ Finset.range 10, l10Fn i k * d10Fn k * l10Fn j k =
      ∑ k ∈ Finset.range (j + 1), l10Fn i k * d10Fn k * l10Fn j k := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
    intro k hk10 hk_not
    rw [Finset.mem_range] at hk10 hk_not
    rw [l10Fn_eq_zero_of_lt (hj.trans_lt hi) hk10 (by omega), mul_zero]
  rw [hsub]
  by_cases h4 : i ≤ 4
  · exact ldlt_entry_0_4 i j h4 hj
  · by_cases h7 : i ≤ 7
    · exact ldlt_entry_5_7 i j (by omega) h7 hj
    · exact ldlt_entry_8_9 i j (by omega) hi hj

private lemma ldlt_entry_nat_all (i j : ℕ) (hi : i < 10) (hj : j < 10) :
    (∑ k ∈ Finset.range 10, l10Fn i k * d10Fn k * l10Fn j k) = s10Fn i j := by
  rcases le_or_gt j i with hji | hij
  · exact ldlt_entry_nat i j hi hji
  · have hswap : (∑ k ∈ Finset.range 10, l10Fn i k * d10Fn k * l10Fn j k) =
        ∑ k ∈ Finset.range 10, l10Fn j k * d10Fn k * l10Fn i k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hswap, ldlt_entry_nat j i hj hij.le, s10Fn_symm]

private lemma l10_ldlt_eq :
    (l10Matᵀ)ᴴ * Matrix.diagonal d10Vec * l10Matᵀ = lvWeightedSymRat 10 lam10 := by
  have hconj : (l10Matᵀ)ᴴ = l10Mat := by
    ext i j; simp
  rw [hconj]
  ext i j
  rw [lvWeightedSymRat_ten_eq_s10Fn]
  have hmul : (l10Mat * Matrix.diagonal d10Vec * l10Matᵀ) i j =
      ∑ k ∈ Finset.range 10, l10Fn i.1 k * d10Fn k * l10Fn j.1 k := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, l10Mat, Matrix.of_apply]
    exact sum_fin10_eq_sum_range (fun k ↦ l10Fn i.1 k * d10Fn k * l10Fn j.1 k)
  rw [hmul]
  exact ldlt_entry_nat_all i.1 j.1 i.isLt j.isLt

/-- Positive definiteness of the `d = 10` weighted symmetrization `lvWeightedSym 10 lam10`. -/
theorem lvWeightedSym_lam10_posDef :
    (lvWeightedSym 10 (fun i ↦ (lam10 i : ℝ))).PosDef := by
  have hD : (Matrix.diagonal d10Vec).PosDef := Matrix.posDef_diagonal_iff.mpr d10Vec_pos
  have hInj : Function.Injective fun x ↦ l10Matᵀ *ᵥ x :=
    mulVec_transpose_injective_of_unitLower l10Mat l10Mat_diag l10Mat_upper
  have hQ : (lvWeightedSymRat 10 lam10).PosDef := by
    rw [← l10_ldlt_eq]
    exact hD.conjTranspose_mul_mul_same hInj
  rw [← lvWeightedSymRat_map_real 10 lam10]
  exact TauCeti.Matrix.posDef_map_ratCast_iff.mpr hQ

/-- Positive definiteness of the truncated `d × d` weighted symmetrization for every `d ≤ 10`. -/
theorem lvWeightedSym_le_ten_posDef {d : ℕ} (hd : d ≤ 10) :
    (lvWeightedSym d (fun i ↦ (lam10 (Fin.castLE hd i) : ℝ))).PosDef := by
  have hsub : lvWeightedSym d (fun i ↦ (lam10 (Fin.castLE hd i) : ℝ)) =
      (lvWeightedSym 10 (fun i ↦ (lam10 i : ℝ))).submatrix (Fin.castLE hd) (Fin.castLE hd) := by
    ext i j
    simp [lvWeightedSym_apply, lvMatrix_apply]
  rw [hsub]
  exact lvWeightedSym_lam10_posDef.submatrix (Fin.castLE_injective hd)

/-- Existence of positive diagonal multipliers `lam` making `lvWeightedSym d lam` positive
definite for every `d ≤ 10` (lines 692–714). -/
theorem exists_pos_lvWeightedSym_posDef_of_le_ten {d : ℕ} (hd : d ≤ 10) :
    ∃ lam : Fin d → ℝ, (∀ i, 0 < lam i) ∧ (lvWeightedSym d lam).PosDef := by
  refine ⟨fun i ↦ (lam10 (Fin.castLE hd i) : ℝ), fun i ↦ ?_, lvWeightedSym_le_ten_posDef hd⟩
  exact Rat.cast_pos.mpr (lam10_pos (Fin.castLE hd i))

/-- **Proposition `prop:lessbasic` part 1 (lines 657–714)**: for `1 ≤ d ≤ 10`, every global
forward solution `w` of `ODE.lvField d` starting in `ODE.lvPosOrthant d` converges to
`ODE.lvEqPt d` as `t → +∞`. -/
theorem lv_tendsto_eqPt_of_le_ten {d : ℕ} (hd : 1 ≤ d) (hd10 : d ≤ 10)
    {w₀ : Fin d → ℝ} (hw₀ : w₀ ∈ lvPosOrthant d) {w : ℝ → Fin d → ℝ}
    (hw : IsGlobalForwardODESol (lvField d) univ w₀ w) :
    Tendsto w atTop (𝓝 (lvEqPt d)) := by
  obtain ⟨lam, hlam, hPD⟩ := exists_pos_lvWeightedSym_posDef_of_le_ten hd10
  exact goh_tendsto_of_posDef hd hlam hPD hw₀ hw

/-! ## 6. Concrete Non-Vacuity Witnesses -/

/-- **Non-vacuity witness for `prop:basic`**: for `d = 2` and initial condition `w₀ = fun _ ↦ 1`,
the Lotka–Volterra Cauchy problem has `[0, ∞)` forward existence and a unique bounded strictly
positive global solution. -/
theorem prop_basic_unit_witness :
    forwardExistenceSet (lvField 2) univ (fun _ : Fin 2 ↦ (1 : ℝ)) = Ici 0 ∧
    ∃ w : ℝ → Fin 2 → ℝ,
      IsGlobalForwardODESol (lvField 2) (lvPosOrthant 2) (fun _ ↦ 1) w ∧
      ∃ C > 0, ∀ t ∈ Ici 0, ∀ i : Fin 2, 0 < w t i ∧ w t i ≤ C := by
  obtain ⟨hex, w, hw, _, C, hC, hbd⟩ :=
    prop_basic (d := 2) (by omega) (w₀ := fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  exact ⟨hex, w, hw, C, hC, hbd⟩

/-- **Non-vacuity witness for `prop:lessbasic` part 1**: for `d = 10` and `w₀ = fun _ ↦ 1`,
there exists a unique global forward solution of `ODE.lvField 10` converging to `ODE.lvEqPt 10`. -/
theorem lv_tendsto_eqPt_unit_witness :
    ∃ w : ℝ → Fin 10 → ℝ,
      IsGlobalForwardODESol (lvField 10) univ (fun _ ↦ 1) w ∧
      Tendsto w atTop (𝓝 (lvEqPt 10)) := by
  have hw₀ : (fun _ : Fin 10 ↦ (1 : ℝ)) ∈ lvPosOrthant 10 := fun _ ↦ zero_lt_one
  obtain ⟨w, hw, _, _⟩ := existsUnique_globalForwardODESol_lvField_of_nonneg (d := 10)
    (by omega) (lvPosOrthant_subset_lvNonnegOrthant 10 hw₀)
  exact ⟨w, hw, lv_tendsto_eqPt_of_le_ten (by omega) le_rfl hw₀ hw⟩

end Papers.arxiv_2502_15673.ODE
