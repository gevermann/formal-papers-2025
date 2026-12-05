module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Boundary Extrapolation Technique for Finite Difference Methods on Complex Domains
   with Cartesian Meshes", arXiv:2501.17103, https://arxiv.org/abs/2501.17103v1, DOI:
   https://doi.org/10.1007/s10915-015-0043-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17103.InflowStability
public import Papers.arxiv_2501_17103.NormalLineStencils

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Small-Cut Cell Instability and Node-Removal Stabilization Analysis

Formalization under standard Lean axioms of the small-cut cell instability and node-removal
stabilization results (Examples 3 and 4, `k = 1 / 8`, Courant number `0.9`) from Antonio Baeza,
Pep Mulet, and David Zorío, *High order boundary extrapolation technique for finite difference
methods on complex domains with Cartesian meshes* (`arXiv:2501.17103v1`,
`BMZ16a.tex`, Section 5.1.1).

## Main declarations

* **Un-dropped small-cut cell instability (`k = 1 / 8`, `dt = (9 / 10) hx`)**:
  `Papers.arxiv_2501_17103.InflowStability.inflowUpwindRollout_smallCut_zero_succ`,
  `Papers.arxiv_2501_17103.InflowStability.inflowUpwindRollout_smallCut_zero_eq`,
  `Papers.arxiv_2501_17103.InflowStability.inflowUpwindRollout_smallCut_sign_alternates`,
  `Papers.arxiv_2501_17103.InflowStability.tendsto_abs_inflowUpwindRollout_smallCut_atTop`,
  `Papers.arxiv_2501_17103.InflowStability.shiftedIntervalGridPoint`,
  `Papers.arxiv_2501_17103.InflowStability.undroppedFiveStencil`,
  `Papers.arxiv_2501_17103.InflowStability.eval_basis_undroppedFiveStencil_x0`,
  `Papers.arxiv_2501_17103.InflowStability.eval_interpolate_undroppedFiveStencil`,
  `Papers.arxiv_2501_17103.InflowStability.upwindUndroppedFiveHomogeneousAmp`,
  `Papers.arxiv_2501_17103.InflowStability.abs_upwindUndroppedFiveHomogeneousAmp_gt_one`.
* **Reduced time-step stabilization (`dt = (9 / 10) (hx / 8)`)**:
  `Papers.arxiv_2501_17103.InflowStability.cflNumber_reducedSmallCut_eq`,
  `Papers.arxiv_2501_17103.InflowStability.cflNumber_reducedSmallCut_le_smallCut`,
  `Papers.arxiv_2501_17103.InflowStability.inflowUpwindRollout_reducedSmallCut_mem_Icc`,
  `Papers.arxiv_2501_17103.InflowStability.abs_inflowUpwindRollout_reducedSmallCut_le`.
* **Node-removal stabilization (dropping `N'_1 = x_0`)**:
  `Papers.arxiv_2501_17103.InflowStability.nodeRemovedLinearNodes`,
  `Papers.arxiv_2501_17103.InflowStability.nodeRemovedLinearGhost`,
  `Papers.arxiv_2501_17103.InflowStability.eval_interpolate_nodeRemovedLinearGhost`,
  `Papers.arxiv_2501_17103.InflowStability.upwindNodeRemovedBoundaryUpdate_eq`,
  `Papers.arxiv_2501_17103.InflowStability.nodeRemovedEffectiveCourant_mem_Ico`,
  `Papers.arxiv_2501_17103.InflowStability.nodeRemovedEffectiveCourant_mem_Icc`,
  `Papers.arxiv_2501_17103.InflowStability.nodeRemovedEffectiveCourant_smallCut_eq`,
  `Papers.arxiv_2501_17103.InflowStability.nodeRemovedUpwindRollout`,
  `Papers.arxiv_2501_17103.InflowStability.nodeRemovedUpwindRollout_mem_Icc`,
  `Papers.arxiv_2501_17103.InflowStability.abs_nodeRemovedUpwindRollout_le`,
  `Papers.arxiv_2501_17103.InflowStability.nodeRemovedFiveStencil`,
  `Papers.arxiv_2501_17103.InflowStability.nodeRemovedFiveStencil_eq_normalNodesInflow1D`,
  `Papers.arxiv_2501_17103.InflowStability.eval_interpolate_nodeRemovedFiveStencil`.

## Source correspondence

* Section 5.1.1, Examples 3 & 4 (lines 1080–1174 of `BMZ16a.tex`, `arXiv:2501.17103v1`,
  `\eqref{eq:nodesinflow1d}` on line 556, Table `\label{nremoval}`, Figures
  `\label{fig:sremoval}` & `\label{fig:oscillation_stabilized}`).

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial
open Papers.arxiv_2501_17103.CartesianMesh

namespace Papers.arxiv_2501_17103.InflowStability

/-! ### 1. Un-Dropped Small-Cut Instability (`k = 1 / 8`, `CFL = 9 / 10`) -/

/-- One-step homogeneous (`G = 0`) boundary update at `k = 1 / 8` and `dt = (9 / 10) * hx`
(`0 < hx`): the cut-cell value `U_0^n` is multiplied by `-31 / 5 = -6.2` at every step. -/
theorem inflowUpwindRollout_smallCut_zero_succ {hx : ℝ} (hhx : 0 < hx) (U₀ : ℕ → ℝ) (n : ℕ) :
    inflowUpwindRollout hx ((9 / 10 : ℝ) * hx) (1 / 8 : ℝ) (fun _ ↦ 0) U₀ (n + 1) 0 =
      (-31 / 5 : ℝ) *
        inflowUpwindRollout hx ((9 / 10 : ℝ) * hx) (1 / 8 : ℝ) (fun _ ↦ 0) U₀ n 0 := by
  have hhx0 : hx ≠ 0 := hhx.ne'
  rw [inflowUpwindRollout_succ_zero]
  field_simp [hhx0]
  ring

/-- Closed-form geometric formula `U_0^n = (-31 / 5)^n U_0^0` for the homogeneous boundary node at
`k = 1 / 8` and `dt = (9 / 10) * hx`. -/
theorem inflowUpwindRollout_smallCut_zero_eq {hx : ℝ} (hhx : 0 < hx) (U₀ : ℕ → ℝ) (n : ℕ) :
    inflowUpwindRollout hx ((9 / 10 : ℝ) * hx) (1 / 8 : ℝ) (fun _ ↦ 0) U₀ n 0 =
      (-31 / 5 : ℝ) ^ n * U₀ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [inflowUpwindRollout_smallCut_zero_succ hhx U₀ n, ih, pow_succ']
    ring

/-- Strict step-to-step sign alternation `U_0^n * U_0^{n+1} < 0` at the small-cut boundary node
for `k = 1 / 8`, `dt = (9 / 10) * hx`, and `U₀ 0 ≠ 0`, matching the boundary oscillations
observed without node removal. -/
theorem inflowUpwindRollout_smallCut_sign_alternates {hx : ℝ} (hhx : 0 < hx) {U₀ : ℕ → ℝ}
    (hU₀ : U₀ 0 ≠ 0) (n : ℕ) :
    inflowUpwindRollout hx ((9 / 10 : ℝ) * hx) (1 / 8 : ℝ) (fun _ ↦ 0) U₀ n 0 *
        inflowUpwindRollout hx ((9 / 10 : ℝ) * hx) (1 / 8 : ℝ) (fun _ ↦ 0) U₀ (n + 1) 0 <
      0 := by
  rw [inflowUpwindRollout_smallCut_zero_succ hhx U₀ n]
  have hnz : inflowUpwindRollout hx ((9 / 10 : ℝ) * hx) (1 / 8 : ℝ) (fun _ ↦ 0) U₀ n 0 ≠ 0 := by
    rw [inflowUpwindRollout_smallCut_zero_eq hhx U₀ n]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) hU₀
  have hsq := sq_pos_of_ne_zero hnz
  nlinarith

/-- Exponential blow-up `|U_0^n| → +∞` as `n → ∞` for the un-dropped small-cut boundary node at
`k = 1 / 8` and `dt = (9 / 10) * hx` whenever `U₀ 0 ≠ 0`. -/
theorem tendsto_abs_inflowUpwindRollout_smallCut_atTop {hx : ℝ} (hhx : 0 < hx) {U₀ : ℕ → ℝ}
    (hU₀ : U₀ 0 ≠ 0) :
    Filter.Tendsto
      (fun n ↦ |inflowUpwindRollout hx ((9 / 10 : ℝ) * hx) (1 / 8 : ℝ) (fun _ ↦ 0) U₀ n 0|)
      Filter.atTop Filter.atTop := by
  have heq :
      (fun n ↦ |inflowUpwindRollout hx ((9 / 10 : ℝ) * hx) (1 / 8 : ℝ) (fun _ ↦ 0) U₀ n 0|) =
        fun n ↦ (31 / 5 : ℝ) ^ n * |U₀ 0| := by
    ext n
    rw [inflowUpwindRollout_smallCut_zero_eq hhx U₀ n, abs_mul, abs_pow]
    norm_num
  rw [heq]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 31 / 5)).atTop_mul_const
    (abs_pos.mpr hU₀)

/-- Shifted spatial grid `x_j = -1 + (j + k) h_x` on `(-1, 1)` with inflow boundary at `x = -1`. -/
def shiftedIntervalGridPoint (hx k : ℝ) (j : ℤ) : ℝ :=
  -1 + ((j : ℝ) + k) * hx

theorem shiftedIntervalGridPoint_def (hx k : ℝ) :
    shiftedIntervalGridPoint hx k = fun j : ℤ ↦ -1 + ((j : ℝ) + k) * hx := rfl

@[simp, grind =]
theorem shiftedIntervalGridPoint_eq_neg_one_add_cutGridPoint (hx k : ℝ) (j : ℤ) :
    shiftedIntervalGridPoint hx k j = -1 + cutGridPoint hx k j := by
  simp only [shiftedIntervalGridPoint, cutGridPoint_apply]
  ring

/-- First ghost cell location `-1 - (7 / 8) * hx` on the `k = 1 / 8` shifted grid. -/
theorem shiftedIntervalGridPoint_smallCut_neg_one (hx : ℝ) :
    shiftedIntervalGridPoint hx (1 / 8 : ℝ) (-1) = -1 - (7 / 8 : ℝ) * hx := by
  simp only [shiftedIntervalGridPoint, Int.cast_neg, Int.cast_one]
  ring

/-- Five-node un-dropped inflow stencil `{-1, x_0, x_1, x_2, x_3}` on `(-1, 1)` with small-cut
offset `k = 1 / 8`, where `x_0 = -1 + (1 / 8) h_x` is retained adjacent to the boundary `-1`. -/
noncomputable def undroppedFiveStencil (hx : ℝ) : Fin 5 → ℝ :=
  ![-1,
    shiftedIntervalGridPoint hx (1 / 8 : ℝ) 0,
    shiftedIntervalGridPoint hx (1 / 8 : ℝ) 1,
    shiftedIntervalGridPoint hx (1 / 8 : ℝ) 2,
    shiftedIntervalGridPoint hx (1 / 8 : ℝ) 3]

theorem undroppedFiveStencil_def (hx : ℝ) :
    undroppedFiveStencil hx =
      ![-1,
        shiftedIntervalGridPoint hx (1 / 8 : ℝ) 0,
        shiftedIntervalGridPoint hx (1 / 8 : ℝ) 1,
        shiftedIntervalGridPoint hx (1 / 8 : ℝ) 2,
        shiftedIntervalGridPoint hx (1 / 8 : ℝ) 3] := rfl

@[simp, grind =]
theorem undroppedFiveStencil_zero (hx : ℝ) :
    undroppedFiveStencil hx 0 = -1 := rfl

@[simp, grind =]
theorem undroppedFiveStencil_succ (hx : ℝ) (i : Fin 4) :
    undroppedFiveStencil hx i.succ = shiftedIntervalGridPoint hx (1 / 8 : ℝ) (i : ℤ) := by
  fin_cases i <;> rfl

/-- Injectivity of the 5-node un-dropped stencil `{-1, x_0, x_1, x_2, x_3}` whenever `hx ≠ 0`. -/
theorem injOn_undroppedFiveStencil {hx : ℝ} (hhx : hx ≠ 0) :
    Set.InjOn (undroppedFiveStencil hx) (Finset.univ : Finset (Fin 5)) := by
  intro i _ j _ hij
  by_contra hne
  apply hhx
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, not_true_eq_false]
      at hne <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, undroppedFiveStencil,
      shiftedIntervalGridPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_zero, Int.cast_one, Int.cast_ofNat] at hij <;>
    linarith

private lemma eval_basisDivisor_affine {hx : ℝ} (hhx : hx ≠ 0) (a b x : ℝ) :
    (Lagrange.basisDivisor (-1 + a * hx) (-1 + b * hx)).eval (-1 + x * hx) =
      (x - b) / (a - b) := by
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, ← div_eq_inv_mul]
  have hsub1 : (-1 + a * hx) - (-1 + b * hx) = (a - b) * hx := by ring
  have hsub2 : (-1 + x * hx) - (-1 + b * hx) = (x - b) * hx := by ring
  rw [hsub1, hsub2, mul_div_mul_right _ _ hhx]

/-- Exact Lagrange basis weight `-28` attached to the un-dropped cut node `x_0 = -1 + (1 / 8) h_x`
when extrapolating from `{-1, x_0, x_1, x_2, x_3}` to the first ghost cell
`x_{-1} = -1 - (7 / 8) h_x`. -/
theorem eval_basis_undroppedFiveStencil_x0 {hx : ℝ} (hhx : hx ≠ 0) :
    (Lagrange.basis (Finset.univ : Finset (Fin 5)) (undroppedFiveStencil hx) 1).eval
        (shiftedIntervalGridPoint hx (1 / 8 : ℝ) (-1)) =
      (-28 : ℝ) := by
  have herase1 : (Finset.univ : Finset (Fin 5)).erase 1 = {0, 2, 3, 4} := by decide
  have h0 : undroppedFiveStencil hx 0 = -1 + 0 * hx := by simp [undroppedFiveStencil]
  rw [Lagrange.basis, herase1]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.prod_insert, Finset.prod_singleton, eval_mul, h0]
  simp only [undroppedFiveStencil, shiftedIntervalGridPoint, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, eval_basisDivisor_affine hhx]
  norm_num

/-- The Lagrange extrapolation weight on the un-dropped cut node `x_0` has magnitude `28 > 1`. -/
theorem abs_eval_basis_undroppedFiveStencil_x0_gt_one {hx : ℝ} (hhx : hx ≠ 0) :
    1 < |(Lagrange.basis (Finset.univ : Finset (Fin 5)) (undroppedFiveStencil hx) 1).eval
        (shiftedIntervalGridPoint hx (1 / 8 : ℝ) (-1))| := by
  rw [eval_basis_undroppedFiveStencil_x0 hhx]
  norm_num

/-- Exact closed-form 5-node `Lagrange.interpolate` formula at the ghost cell
`x_{-1} = -1 - (7 / 8) h_x` from the un-dropped stencil `{-1, x_0, x_1, x_2, x_3}`:
`(32768 / 1275) G - 28 U₀ + (14 / 3) U₁ - (28 / 17) U₂ + (7 / 25) U₃`. -/
theorem eval_interpolate_undroppedFiveStencil {hx : ℝ} (hhx : hx ≠ 0)
    (G U₀ U₁ U₂ U₃ : ℝ) :
    (Lagrange.interpolate (Finset.univ : Finset (Fin 5)) (undroppedFiveStencil hx)
        ![G, U₀, U₁, U₂, U₃]).eval (shiftedIntervalGridPoint hx (1 / 8 : ℝ) (-1)) =
      (32768 / 1275 : ℝ) * G - 28 * U₀ + (14 / 3 : ℝ) * U₁ -
        (28 / 17 : ℝ) * U₂ + (7 / 25 : ℝ) * U₃ := by
  have he0 : (Finset.univ : Finset (Fin 5)).erase 0 = {1, 2, 3, 4} := by decide
  have he1 : (Finset.univ : Finset (Fin 5)).erase 1 = {0, 2, 3, 4} := by decide
  have he2 : (Finset.univ : Finset (Fin 5)).erase 2 = {0, 1, 3, 4} := by decide
  have he3 : (Finset.univ : Finset (Fin 5)).erase 3 = {0, 1, 2, 4} := by decide
  have he4 : (Finset.univ : Finset (Fin 5)).erase 4 = {0, 1, 2, 3} := by decide
  have h0 : undroppedFiveStencil hx 0 = -1 + 0 * hx := by simp [undroppedFiveStencil]
  rw [Lagrange.interpolate_apply, Fin.sum_univ_five]
  simp only [Lagrange.basis, he0, he1, he2, he3, he4, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
    eval_add, eval_mul, eval_C, h0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, undroppedFiveStencil,
    shiftedIntervalGridPoint, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg,
    eval_basisDivisor_affine hhx]
  ring

/-- Homogeneous boundary amplification factor `U_0^{n+1} / U_0^n` when coupling the 5-node
un-dropped ghost extrapolation (`G = U₁ = U₂ = U₃ = 0`) with the upwind step at `x_0`. -/
noncomputable def upwindUndroppedFiveHomogeneousAmp (hx dt : ℝ) : ℝ :=
  1 - (dt / hx) *
    (1 - (Lagrange.basis (Finset.univ : Finset (Fin 5)) (undroppedFiveStencil hx) 1).eval
      (shiftedIntervalGridPoint hx (1 / 8 : ℝ) (-1)))

theorem upwindUndroppedFiveHomogeneousAmp_def (hx dt : ℝ) :
    upwindUndroppedFiveHomogeneousAmp hx dt =
      1 - (dt / hx) *
        (1 - (Lagrange.basis (Finset.univ : Finset (Fin 5)) (undroppedFiveStencil hx) 1).eval
          (shiftedIntervalGridPoint hx (1 / 8 : ℝ) (-1))) := rfl

/-- On an isolated unit boundary perturbation `U₀ = u₀`, `G = U₁ = U₂ = U₃ = 0`, the upwind update
at `x_0` using the 5-node un-dropped Lagrange ghost value equals
`upwindUndroppedFiveHomogeneousAmp hx dt * u₀`, with amplification factor `-251 / 10` (magnitude
`25.1 > 1`) at `dt = (9 / 10) * hx`. -/
theorem abs_upwindUndroppedFiveHomogeneousAmp_gt_one {hx : ℝ} (hhx : 0 < hx) (u₀ : ℝ) :
    u₀ - (((9 / 10 : ℝ) * hx) / hx) *
        (u₀ - (Lagrange.interpolate (Finset.univ : Finset (Fin 5)) (undroppedFiveStencil hx)
          ![0, u₀, 0, 0, 0]).eval (shiftedIntervalGridPoint hx (1 / 8 : ℝ) (-1))) =
      upwindUndroppedFiveHomogeneousAmp hx ((9 / 10 : ℝ) * hx) * u₀ ∧
    upwindUndroppedFiveHomogeneousAmp hx ((9 / 10 : ℝ) * hx) = (-251 / 10 : ℝ) ∧
    1 < |upwindUndroppedFiveHomogeneousAmp hx ((9 / 10 : ℝ) * hx)| := by
  have hhx0 : hx ≠ 0 := hhx.ne'
  have hval : upwindUndroppedFiveHomogeneousAmp hx ((9 / 10 : ℝ) * hx) = (-251 / 10 : ℝ) := by
    rw [upwindUndroppedFiveHomogeneousAmp, eval_basis_undroppedFiveStencil_x0 hhx0]
    field_simp [hhx0]
    ring
  refine ⟨?_, hval, by rw [hval]; norm_num⟩
  rw [eval_interpolate_undroppedFiveStencil hhx0, hval]
  field_simp [hhx0]
  ring

/-! ### 2. Stabilization via Reduced Time Step (`dt = (9 / 10) * (hx / 8)`) -/

/-- Reducing the time step to `dt = (9 / 10) * (hx / 8)` based on the cut-cell spacing `hx / 8`
gives exact Courant number `9 / 80`. -/
theorem cflNumber_reducedSmallCut_eq {hx : ℝ} (hhx : 0 < hx) :
    cflNumber ((9 / 10 : ℝ) * (hx / 8)) hx = (9 / 80 : ℝ) := by
  have hhx0 : hx ≠ 0 := hhx.ne'
  rw [cflNumber_def]
  field_simp [hhx0]
  ring

/-- The reduced time step `dt = (9 / 10) * (hx / 8)` satisfies the small-cut CFL condition
`cflNumber ((9 / 10) * (hx / 8)) hx ≤ 1 / 8`. -/
theorem cflNumber_reducedSmallCut_le_smallCut {hx : ℝ} (hhx : 0 < hx) :
    cflNumber ((9 / 10 : ℝ) * (hx / 8)) hx ≤ (1 / 8 : ℝ) := by
  rw [cflNumber_reducedSmallCut_eq hhx]
  norm_num

/-- With the reduced time step `dt = (9 / 10) * (hx / 8)`, the un-dropped small-cut rollout
(`k = 1 / 8`) satisfies the uniform invariant-interval bound `Set.Icc m M` for all `n, j`. -/
theorem inflowUpwindRollout_reducedSmallCut_mem_Icc {hx m M : ℝ} {G U₀ : ℕ → ℝ}
    (hhx : 0 < hx) (hU₀ : ∀ j, U₀ j ∈ Set.Icc m M) (hG : ∀ n, G n ∈ Set.Icc m M) :
    ∀ n j, inflowUpwindRollout hx ((9 / 10 : ℝ) * (hx / 8)) (1 / 8 : ℝ) G U₀ n j ∈ Set.Icc m M :=
  inflowUpwindRollout_mem_Icc hhx (by positivity) ⟨by norm_num, by norm_num⟩
    (cflNumber_reducedSmallCut_le_smallCut hhx) hU₀ hG

/-- Uniform `ℓ^∞` bound `|U_j^n| ≤ B` for the un-dropped `k = 1 / 8` rollout under the reduced
time step `dt = (9 / 10) * (hx / 8)`. -/
theorem abs_inflowUpwindRollout_reducedSmallCut_le {hx B : ℝ} {G U₀ : ℕ → ℝ}
    (hhx : 0 < hx) (hU₀ : ∀ j, |U₀ j| ≤ B) (hG : ∀ n, |G n| ≤ B) (n j : ℕ) :
    |inflowUpwindRollout hx ((9 / 10 : ℝ) * (hx / 8)) (1 / 8 : ℝ) G U₀ n j| ≤ B :=
  abs_inflowUpwindRollout_le hhx (by positivity) ⟨by norm_num, by norm_num⟩
    (cflNumber_reducedSmallCut_le_smallCut hhx) hU₀ hG n j

/-! ### 3. Node-Removal Stabilization (Dropping `x_0`) -/

/-- Two-point inflow stencil `![0, (1 + k) * hx]` obtained after dropping the small-cut node
`N'_1 = x_0 = k h_x`, so the closest retained interior node is `x_1 = (1 + k) h_x`. -/
def nodeRemovedLinearNodes (hx k : ℝ) : Fin 2 → ℝ :=
  ![0, (1 + k) * hx]

theorem nodeRemovedLinearNodes_def (hx k : ℝ) :
    nodeRemovedLinearNodes hx k = ![0, (1 + k) * hx] := rfl

@[simp, grind =]
theorem nodeRemovedLinearNodes_zero (hx k : ℝ) :
    nodeRemovedLinearNodes hx k 0 = 0 := rfl

@[simp, grind =]
theorem nodeRemovedLinearNodes_one (hx k : ℝ) :
    nodeRemovedLinearNodes hx k 1 = (1 + k) * hx := rfl

/-- Linearly extrapolated ghost-cell value `(2 / (1 + k)) G + ((k - 1) / (1 + k)) U₁` at
`x_{-1} = (k - 1) h_x` obtained from `(0, G)` and `((1 + k) h_x, U₁)` after dropping `x_0`. -/
noncomputable def nodeRemovedLinearGhost (k G U₁ : ℝ) : ℝ :=
  (2 / (1 + k)) * G + ((k - 1) / (1 + k)) * U₁

theorem nodeRemovedLinearGhost_def (k G U₁ : ℝ) :
    nodeRemovedLinearGhost k G U₁ = (2 / (1 + k)) * G + ((k - 1) / (1 + k)) * U₁ := rfl

@[simp, grind =]
theorem nodeRemovedLinearGhost_one (G U₁ : ℝ) :
    nodeRemovedLinearGhost 1 G U₁ = G := by simp only [nodeRemovedLinearGhost]; ring

/-- Linear `Lagrange.interpolate` from `(0, G)` and `((1 + k) h_x, U₁)` evaluated at
`x_{-1} = (k - 1) h_x` equals `nodeRemovedLinearGhost k G U₁` whenever `hx ≠ 0` and `1 + k ≠ 0`. -/
theorem eval_interpolate_nodeRemovedLinearGhost {hx k : ℝ} (hhx : hx ≠ 0) (hk : 1 + k ≠ 0)
    (G U₁ : ℝ) :
    (Lagrange.interpolate (Finset.univ : Finset (Fin 2)) ![0, (1 + k) * hx] ![G, U₁]).eval
        ((k - 1) * hx) =
      nodeRemovedLinearGhost k G U₁ := by
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [Lagrange.interpolate_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Lagrange.basis,
    herase0, herase1, Finset.prod_singleton, Lagrange.basisDivisor, eval_add, eval_mul, eval_C,
    eval_sub, eval_X, nodeRemovedLinearGhost]
  field_simp [hhx, hk]
  ring

/-- Upwind update at the first retained node `x_1 = (1 + k) h_x` across the span
`x_1 - x_{-1} = 2 h_x` using the node-removed ghost value `nodeRemovedLinearGhost k G U₁`:
the effective boundary Courant weight is `dt / ((1 + k) * hx)`. -/
theorem upwindNodeRemovedBoundaryUpdate_eq {hx k : ℝ} (hhx : hx ≠ 0) (hk : 1 + k ≠ 0)
    (dt G U₁ : ℝ) :
    U₁ - (dt / (2 * hx)) * (U₁ - nodeRemovedLinearGhost k G U₁) =
        (1 - dt / ((1 + k) * hx)) * U₁ + (dt / ((1 + k) * hx)) * G ∧
      (1 - dt / ((1 + k) * hx)) * U₁ + (dt / ((1 + k) * hx)) * G =
        U₁ - (dt / ((1 + k) * hx)) * (U₁ - G) := by
  refine ⟨?_, by ring⟩
  simp only [nodeRemovedLinearGhost]
  field_simp [hhx, hk]
  ring

/-- Node removal completely eliminates the small-cut CFL restriction: for every cut fraction
`k ∈ Set.Ioc 0 1` and every standard interior Courant number `cflNumber dt hx ≤ 1`, the
effective boundary Courant ratio `dt / ((1 + k) * hx)` lies strictly below `1` in `Set.Ico 0 1`. -/
theorem nodeRemovedEffectiveCourant_mem_Ico {hx dt k : ℝ} (hhx : 0 < hx) (hdt : 0 < dt)
    (hk : k ∈ Set.Ioc 0 1) (hcfl : cflNumber dt hx ≤ 1) :
    dt / ((1 + k) * hx) ∈ Set.Ico 0 1 := by
  have hk1 : 1 < 1 + k := by linarith [hk.1]
  have hden : 0 < (1 + k) * hx := mul_pos (by linarith [hk.1]) hhx
  refine ⟨(div_pos hdt hden).le, (div_lt_one hden).mpr ?_⟩
  have hdthx : dt ≤ hx := (div_le_one hhx).mp (cflNumber_def dt hx ▸ hcfl)
  nlinarith

/-- Consequently, `dt / ((1 + k) * hx) ∈ Set.Icc 0 1` and the Von Neumann Fourier stability bound
`‖vonNeumannFactor (dt / ((1 + k) * hx)) θ‖ ≤ 1` holds for all `θ : ℝ` uniformly in `k ∈ (0, 1]`. -/
theorem nodeRemovedEffectiveCourant_mem_Icc {hx dt k : ℝ} (hhx : 0 < hx) (hdt : 0 < dt)
    (hk : k ∈ Set.Ioc 0 1) (hcfl : cflNumber dt hx ≤ 1) :
    dt / ((1 + k) * hx) ∈ Set.Icc 0 1 ∧
      ∀ θ : ℝ, ‖vonNeumannFactor (dt / ((1 + k) * hx)) θ‖ ≤ 1 := by
  have hmem := nodeRemovedEffectiveCourant_mem_Ico hhx hdt hk hcfl
  have hicc : dt / ((1 + k) * hx) ∈ Set.Icc 0 1 := ⟨hmem.1, hmem.2.le⟩
  exact ⟨hicc, (vonNeumannStable_iff_mem_Icc _).mpr hicc⟩

/-- Exact strict-threshold characterization of the node-removed effective Courant ratio: for
`0 < hx` and `0 < 1 + k`, `dt / ((1 + k) * hx) < 1` if and only if `cflNumber dt hx < 1 + k`. -/
@[simp, grind =]
theorem nodeRemovedEffectiveCourant_lt_one_iff_cfl_lt_succ {hx dt k : ℝ} (hhx : 0 < hx)
    (hk : 0 < 1 + k) :
    dt / ((1 + k) * hx) < 1 ↔ cflNumber dt hx < 1 + k := by
  rw [cflNumber_def, div_lt_one (mul_pos hk hhx), div_lt_iff₀ hhx]

/-- At the benchmark parameters `k = 1 / 8` and `dt = (9 / 10) * hx` (`0 < hx`),
the node-removed effective Courant ratio equals `4 / 5 ∈ Set.Icc 0 1`. -/
theorem nodeRemovedEffectiveCourant_smallCut_eq {hx : ℝ} (hhx : 0 < hx) :
    ((9 / 10 : ℝ) * hx) / ((1 + (1 / 8 : ℝ)) * hx) = (4 / 5 : ℝ) ∧
      ((9 / 10 : ℝ) * hx) / ((1 + (1 / 8 : ℝ)) * hx) ∈ Set.Icc (0 : ℝ) 1 := by
  have hhx0 : hx ≠ 0 := hhx.ne'
  have hval : ((9 / 10 : ℝ) * hx) / ((1 + (1 / 8 : ℝ)) * hx) = (4 / 5 : ℝ) := by
    field_simp [hhx0]; ring
  exact ⟨hval, hval ▸ ⟨by norm_num, by norm_num⟩⟩

/-- Coupled rollout on the retained grid `{x_1, x_2, …}` (reindexed by `m : ℕ` corresponding to
`x_{m+1}`) after dropping the small-cut node `x_0`. -/
noncomputable def nodeRemovedUpwindRollout (hx dt k : ℝ) (G : ℕ → ℝ) (W₀ : ℕ → ℝ) :
    ℕ → ℕ → ℝ :=
  inflowUpwindRollout hx dt (1 + k) G W₀

theorem nodeRemovedUpwindRollout_def (hx dt k : ℝ) (G : ℕ → ℝ) (W₀ : ℕ → ℝ) :
    nodeRemovedUpwindRollout hx dt k G W₀ = inflowUpwindRollout hx dt (1 + k) G W₀ := rfl

@[simp, grind =]
theorem nodeRemovedUpwindRollout_zero (hx dt k : ℝ) (G : ℕ → ℝ) (W₀ : ℕ → ℝ) (j : ℕ) :
    nodeRemovedUpwindRollout hx dt k G W₀ 0 j = W₀ j := rfl

@[simp, grind =]
theorem nodeRemovedUpwindRollout_succ_zero (hx dt k : ℝ) (G : ℕ → ℝ) (W₀ : ℕ → ℝ) (n : ℕ) :
    nodeRemovedUpwindRollout hx dt k G W₀ (n + 1) 0 =
      (1 - dt / ((1 + k) * hx)) * nodeRemovedUpwindRollout hx dt k G W₀ n 0 +
        (dt / ((1 + k) * hx)) * G n := rfl

@[simp, grind =]
theorem nodeRemovedUpwindRollout_succ_succ (hx dt k : ℝ) (G : ℕ → ℝ) (W₀ : ℕ → ℝ) (n j : ℕ) :
    nodeRemovedUpwindRollout hx dt k G W₀ (n + 1) (j + 1) =
      (1 - dt / hx) * nodeRemovedUpwindRollout hx dt k G W₀ n (j + 1) +
        (dt / hx) * nodeRemovedUpwindRollout hx dt k G W₀ n j := rfl

/-- Uniform discrete maximum principle `[m, M]` for the node-removed coupled rollout across
all small-cut fractions `k ∈ Set.Ioc 0 1` under the standard interior CFL condition
`cflNumber dt hx ≤ 1`. -/
theorem nodeRemovedUpwindRollout_mem_Icc {hx dt k m M : ℝ} {G W₀ : ℕ → ℝ}
    (hhx : 0 < hx) (hdt : 0 < dt) (hk : k ∈ Set.Ioc 0 1) (hcfl : cflNumber dt hx ≤ 1)
    (hW₀ : ∀ j, W₀ j ∈ Set.Icc m M) (hG : ∀ n, G n ∈ Set.Icc m M) :
    ∀ n j, nodeRemovedUpwindRollout hx dt k G W₀ n j ∈ Set.Icc m M :=
  inflowUpwindRollout_mem_Icc_of_cfl hhx hdt (by linarith [hk.1]) hcfl
    (hcfl.trans (by linarith [hk.1])) hW₀ hG

/-- Uniform `ℓ^∞` bound `|W_j^n| ≤ B` for the node-removed coupled rollout across all
`k ∈ Set.Ioc 0 1` whenever `cflNumber dt hx ≤ 1`. -/
theorem abs_nodeRemovedUpwindRollout_le {hx dt k B : ℝ} {G W₀ : ℕ → ℝ}
    (hhx : 0 < hx) (hdt : 0 < dt) (hk : k ∈ Set.Ioc 0 1) (hcfl : cflNumber dt hx ≤ 1)
    (hW₀ : ∀ j, |W₀ j| ≤ B) (hG : ∀ n, |G n| ≤ B) (n j : ℕ) :
    |nodeRemovedUpwindRollout hx dt k G W₀ n j| ≤ B :=
  abs_le.mpr (nodeRemovedUpwindRollout_mem_Icc hhx hdt hk hcfl
    (fun i ↦ abs_le.mp (hW₀ i)) (fun m ↦ abs_le.mp (hG m)) n j)

/-- Five-node node-removed inflow stencil `{-1, x_1, x_2, x_3, x_4}` for small-cut offset
`k = 1 / 8`, where `x_0` is dropped so every adjacent pair has spacing at least `(7 / 8) h_x`. -/
noncomputable def nodeRemovedFiveStencil (hx : ℝ) : Fin 5 → ℝ :=
  ![-1,
    shiftedIntervalGridPoint hx (1 / 8 : ℝ) 1,
    shiftedIntervalGridPoint hx (1 / 8 : ℝ) 2,
    shiftedIntervalGridPoint hx (1 / 8 : ℝ) 3,
    shiftedIntervalGridPoint hx (1 / 8 : ℝ) 4]

theorem nodeRemovedFiveStencil_def (hx : ℝ) :
    nodeRemovedFiveStencil hx =
      ![-1,
        shiftedIntervalGridPoint hx (1 / 8 : ℝ) 1,
        shiftedIntervalGridPoint hx (1 / 8 : ℝ) 2,
        shiftedIntervalGridPoint hx (1 / 8 : ℝ) 3,
        shiftedIntervalGridPoint hx (1 / 8 : ℝ) 4] := rfl

@[simp, grind =]
theorem nodeRemovedFiveStencil_zero (hx : ℝ) :
    nodeRemovedFiveStencil hx 0 = -1 := rfl

@[simp, grind =]
theorem nodeRemovedFiveStencil_succ (hx : ℝ) (i : Fin 4) :
    nodeRemovedFiveStencil hx i.succ =
      shiftedIntervalGridPoint hx (1 / 8 : ℝ) ((i : ℤ) + 1) := by
  fin_cases i <;> simp [nodeRemovedFiveStencil]

/-- Exact bridge theorem: for `0 < hx`, `nodeRemovedFiveStencil hx` coincides identically with the
general 1D inflow normal-line stencil `normalNodesInflow1D` at `x_* = x_{-1} = -1 - (7 / 8) hx` and
`N(x_*) = -1`. -/
theorem nodeRemovedFiveStencil_eq_normalNodesInflow1D {hx : ℝ} (hhx : 0 < hx) :
    nodeRemovedFiveStencil hx =
      normalNodesInflow1D (shiftedIntervalGridPoint hx (1 / 8 : ℝ) (-1)) (-1) hx 5 := by
  have hxstar : shiftedIntervalGridPoint hx (1 / 8 : ℝ) (-1) = -1 - (7 / 8 : ℝ) * hx :=
    shiftedIntervalGridPoint_smallCut_neg_one hx
  have hquot : (-1 - (-1 - (7 / 8 : ℝ) * hx)) / hx = 7 / 8 := by field_simp [hhx.ne']; ring
  have hceil : ⌈(7 / 8 : ℝ)⌉₊ = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by norm_num)) (Nat.lt_ceil.mpr (by norm_num))
  have hround : outwardRound ((-1 - (-1 - (7 / 8 : ℝ) * hx)) / hx) = 1 := by
    rw [hquot, outwardRound_of_nonneg (by norm_num), hceil]; rfl
  ext i
  rw [hxstar, normalNodesInflow1D_apply]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, nodeRemovedFiveStencil_def,
      shiftedIntervalGridPoint, normalAuxNode1D_def, hround, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    push_cast <;> ring

/-- Every adjacent spacing in `nodeRemovedFiveStencil hx` (`0 < hx`) is at least the
boundary-to-ghost distance `v = -1 - x_{-1} = (7 / 8) h_x`. -/
theorem sub_nodeRemovedFiveStencil_ge_ghost_dist {hx : ℝ} (hhx : 0 < hx) (i : Fin 4) :
    (7 / 8 : ℝ) * hx ≤
      nodeRemovedFiveStencil hx i.succ - nodeRemovedFiveStencil hx i.castSucc := by
  fin_cases i
  · change (7 / 8 : ℝ) * hx ≤ nodeRemovedFiveStencil hx 1 - nodeRemovedFiveStencil hx 0
    simp only [nodeRemovedFiveStencil, shiftedIntervalGridPoint, Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.cast_one]; linarith
  · change (7 / 8 : ℝ) * hx ≤ nodeRemovedFiveStencil hx 2 - nodeRemovedFiveStencil hx 1
    simp only [nodeRemovedFiveStencil, shiftedIntervalGridPoint, Matrix.cons_val_one,
      Matrix.cons_val, Int.cast_one, Int.cast_ofNat]; linarith
  · change (7 / 8 : ℝ) * hx ≤ nodeRemovedFiveStencil hx 3 - nodeRemovedFiveStencil hx 2
    simp only [nodeRemovedFiveStencil, shiftedIntervalGridPoint, Matrix.cons_val,
      Int.cast_ofNat]; linarith
  · change (7 / 8 : ℝ) * hx ≤ nodeRemovedFiveStencil hx 4 - nodeRemovedFiveStencil hx 3
    simp only [nodeRemovedFiveStencil, shiftedIntervalGridPoint, Matrix.cons_val,
      Int.cast_ofNat]; linarith

/-- Exact closed-form 5-node `Lagrange.interpolate` formula at `x_{-1} = -1 - (7 / 8) h_x` for the
node-removed stencil `{-1, x_1, x_2, x_3, x_4}`, reducing the first-interior-node weight magnitude
from `28` (without node removal) to `70 / 9 < 8`. -/
theorem eval_interpolate_nodeRemovedFiveStencil {hx : ℝ} (hhx : hx ≠ 0)
    (G U₁ U₂ U₃ U₄ : ℝ) :
    (Lagrange.interpolate (Finset.univ : Finset (Fin 5)) (nodeRemovedFiveStencil hx)
        ![G, U₁, U₂, U₃, U₄]).eval (shiftedIntervalGridPoint hx (1 / 8 : ℝ) (-1)) =
      (32768 / 8415 : ℝ) * G - (70 / 9 : ℝ) * U₁ + (140 / 17 : ℝ) * U₂ -
        (21 / 5 : ℝ) * U₃ + (28 / 33 : ℝ) * U₄ := by
  have he0 : (Finset.univ : Finset (Fin 5)).erase 0 = {1, 2, 3, 4} := by decide
  have he1 : (Finset.univ : Finset (Fin 5)).erase 1 = {0, 2, 3, 4} := by decide
  have he2 : (Finset.univ : Finset (Fin 5)).erase 2 = {0, 1, 3, 4} := by decide
  have he3 : (Finset.univ : Finset (Fin 5)).erase 3 = {0, 1, 2, 4} := by decide
  have he4 : (Finset.univ : Finset (Fin 5)).erase 4 = {0, 1, 2, 3} := by decide
  have h0 : nodeRemovedFiveStencil hx 0 = -1 + 0 * hx := by simp [nodeRemovedFiveStencil]
  rw [Lagrange.interpolate_apply, Fin.sum_univ_five]
  simp only [Lagrange.basis, he0, he1, he2, he3, he4, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
    eval_add, eval_mul, eval_C, h0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, nodeRemovedFiveStencil,
    shiftedIntervalGridPoint, Int.cast_one, Int.cast_ofNat, Int.cast_neg,
    eval_basisDivisor_affine hhx]
  ring

end Papers.arxiv_2501_17103.InflowStability
