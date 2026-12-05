module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "Critical
   lack of equilibrium in stochastic kinetic proofreading", arXiv:2508.19983,
   https://arxiv.org/abs/2508.19983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2508_19983.Parameters

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Infinite-Dimensional Half-Line Kinetic Proofreading ODE and Laplace System

This module formalizes the $N \to \infty$ half-line kinetic proofreading ODE system on
$\ell^1(\mathrm{Option}\,\mathbb{N}, \mathbb{R})$ (`\eqref{ODE half line detail}`), constructs
its unique global nonnegative mass-preserving solution via the Banach-space operator exponential,
and derives the exact algebraic Laplace-transform system `\eqref{Laplace ODE half line}` on the
open right half-plane $\{\mathrm{Re}(z) > 0\}$.

## Main declarations

- `Papers.arxiv_2508_19983.HalfLineState`: canonical state space
  $\ell^1(\mathrm{Option}\,\mathbb{N}, \mathbb{R})$.
- `Papers.arxiv_2508_19983.halfS`, `Papers.arxiv_2508_19983.halfC`,
  `Papers.arxiv_2508_19983.halfInit`: free-ligand and complex coordinates and initial state
  $(1, 0, 0, \dots)$.
- `Papers.arxiv_2508_19983.halfLineOp`: bounded linear generator on `HalfLineState`.
- `Papers.arxiv_2508_19983.halfLineSol`: Banach-space exponential solution
  $e^{t L} n(0)$.
- `Papers.arxiv_2508_19983.hasDerivAt_halfLineSol`, `Papers.arxiv_2508_19983.hasDerivAt_halfS`,
  `Papers.arxiv_2508_19983.hasDerivAt_halfC_zero`,
  `Papers.arxiv_2508_19983.hasDerivAt_halfC_succ`: exact coordinate ODEs
  `\eqref{ODE half line detail}`.
- `Papers.arxiv_2508_19983.halfLineSol_nonneg`,
  `Papers.arxiv_2508_19983.halfLineSol_totalMass`,
  `Papers.arxiv_2508_19983.norm_halfLineSol_le_one`: positivity, exact mass conservation,
  and $\ell^1$ contractivity.
- `Papers.arxiv_2508_19983.halfLaplaceS`, `Papers.arxiv_2508_19983.halfLaplaceC`,
  `Papers.arxiv_2508_19983.summable_halfLaplaceC`,
  `Papers.arxiv_2508_19983.halfLaplace_mass`,
  `Papers.arxiv_2508_19983.halfLaplaceS_eq`,
  `Papers.arxiv_2508_19983.halfLaplaceC_zero_eq`,
  `Papers.arxiv_2508_19983.halfLaplaceC_succ_eq`: Laplace transforms and exact Laplace system
  `\eqref{Laplace ODE half line}`.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`), Section 5
(`\label{sec:half line}`, lines 1099–1122):
- `\eqref{ODE half line detail}`: `hasDerivAt_halfS`, `hasDerivAt_halfC_zero`,
  `hasDerivAt_halfC_succ`, `halfLineSol_zero`.
- Mass conservation $M(t) = n_S(t) + \sum_{k=0}^\infty n_k(t) = 1$: `halfLineSol_totalMass`,
  `halfLineSol_nonneg`.
- `\eqref{Laplace ODE half line}`: `halfLaplaceS_eq`, `halfLaplaceC_zero_eq`,
  `halfLaplaceC_succ_eq`, `halfLaplace_mass`.

## Formalization Notes

None in the equations formalized in this module.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2508_19983

/-! ### State Space and Basic $\ell^1(\mathrm{Option}\,\mathbb{N}, \mathbb{R})$ API -/

section StateSpace

/-- Canonical $\ell^1$ state space for the half-line kinetic proofreading ODE: index `none`
stores the free-ligand occupancy $n_S$, and index `some k` stores complex occupancy $n_k$. -/
abbrev HalfLineState := lp (fun _ : Option ℕ ↦ ℝ) 1

/-- Free-ligand coordinate $n_S$ of a half-line state. -/
def halfS (x : HalfLineState) : ℝ := x none

theorem halfS_def (x : HalfLineState) : halfS x = x none := by
  rfl

/-- Phosphorylated-complex coordinate $n_k$ of a half-line state. -/
def halfC (x : HalfLineState) (k : ℕ) : ℝ := x (some k)

theorem halfC_def (x : HalfLineState) (k : ℕ) : halfC x k = x (some k) := by
  rfl

/-- Initial state $n(0) = (1, 0, 0, \dots)$ with $n_S(0) = 1$ and $n_k(0) = 0$. -/
noncomputable def halfInit : HalfLineState := lp.single 1 none (1 : ℝ)

theorem halfInit_def : halfInit = lp.single 1 none (1 : ℝ) := by
  rfl

@[simp, grind =]
theorem halfS_halfInit : halfS halfInit = 1 := by
  simp [halfS_def, halfInit_def]

@[simp, grind =]
theorem halfC_halfInit (k : ℕ) : halfC halfInit k = 0 := by
  simp [halfC_def, halfInit_def]

private lemma halfLineState_norm_eq_tsum (x : HalfLineState) :
    ‖x‖ = ∑' i : Option ℕ, ‖x i‖ := by
  have h := lp.norm_eq_tsum_rpow (p := (1 : ℝ≥0∞)) (by norm_num) x
  simpa using h

private lemma halfLineState_summable_norm (x : HalfLineState) :
    Summable fun i : Option ℕ ↦ ‖x i‖ := by
  have h := (memℓp_gen_iff (p := (1 : ℝ≥0∞)) (by norm_num)).mp (lp.memℓp x)
  simpa using h

private lemma halfLineState_summable_halfC_norm (x : HalfLineState) :
    Summable fun k : ℕ ↦ ‖halfC x k‖ :=
  (halfLineState_summable_norm x).comp_injective (Option.some_injective ℕ)

theorem summable_halfC (x : HalfLineState) : Summable (halfC x) :=
  (halfLineState_summable_halfC_norm x).of_norm

private def optionNatEquiv : ℕ ≃ Option ℕ where
  toFun
    | 0 => none
    | k + 1 => some k
  invFun
    | none => 0
    | some k => k + 1
  left_inv
    | 0 => rfl
    | _ + 1 => rfl
  right_inv
    | none => rfl
    | some _ => rfl

private lemma tsum_option_eq {α : Type*} [NormedAddCommGroup α]
    {f : Option ℕ → α} (hf : Summable f) :
    (∑' i : Option ℕ, f i) = f none + ∑' k : ℕ, f (some k) := by
  have hf' : Summable (f ∘ optionNatEquiv) := (Equiv.summable_iff optionNatEquiv).mpr hf
  rw [← Equiv.tsum_eq optionNatEquiv f]
  simpa [Function.comp_def, optionNatEquiv] using Summable.tsum_eq_zero_add hf'

private lemma summable_option_iff {α : Type*} [NormedAddCommGroup α]
    {f : Option ℕ → α} : Summable f ↔ Summable (fun k : ℕ ↦ f (some k)) := by
  rw [← Equiv.summable_iff optionNatEquiv, ← summable_nat_add_iff 1]
  rfl

private lemma halfLineState_norm_eq_add (x : HalfLineState) :
    ‖x‖ = ‖halfS x‖ + ∑' k : ℕ, ‖halfC x k‖ := by
  rw [halfLineState_norm_eq_tsum, tsum_option_eq (halfLineState_summable_norm x)]
  rfl

private lemma memℓp_one_of_summable_some {f : Option ℕ → ℝ}
    (h : Summable fun k : ℕ ↦ ‖f (some k)‖) : Memℓp f 1 := by
  rw [memℓp_gen_iff (p := (1 : ℝ≥0∞)) (by norm_num)]
  simpa using (summable_option_iff (f := fun i ↦ ‖f i‖)).mpr h

private lemma norm_halfS_le (x : HalfLineState) : ‖halfS x‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by norm_num) x none

private lemma norm_halfC_le (x : HalfLineState) (k : ℕ) : ‖halfC x k‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by norm_num) x (some k)

private lemma summable_exp_neg_mul {E : ℝ} (hE : 0 < E) :
    Summable fun k : ℕ ↦ Real.exp (-(k : ℝ) * E) := by
  have hr0 : 0 ≤ Real.exp (-E) := (Real.exp_pos _).le
  have hr1 : Real.exp (-E) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hE)
  have h := summable_geometric_of_lt_one hr0 hr1
  refine h.congr fun k ↦ ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private lemma tsum_exp_neg_mul {E : ℝ} (hE : 0 < E) :
    (∑' k : ℕ, Real.exp (-(k : ℝ) * E)) = (1 - Real.exp (-E))⁻¹ := by
  have hr0 : 0 ≤ Real.exp (-E) := (Real.exp_pos _).le
  have hr1 : Real.exp (-E) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hE)
  have hcongr : (fun k : ℕ ↦ Real.exp (-(k : ℝ) * E)) = fun k : ℕ ↦ (Real.exp (-E)) ^ k := by
    ext k
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hcongr, tsum_geometric_of_lt_one hr0 hr1]

/-- Coordinate evaluation functional `x ↦ x i` as a continuous linear map on `HalfLineState`. -/
noncomputable def halfCoordCLM (i : Option ℕ) : HalfLineState →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by
      simp only [one_mul]
      exact lp.norm_apply_le_norm (by norm_num) x i)

theorem halfCoordCLM_apply (i : Option ℕ) (x : HalfLineState) : halfCoordCLM i x = x i := by
  rfl

/-- Total mass functional $M(x) = x_S + \sum_{k=0}^\infty x_k$ as a continuous linear map on
`HalfLineState`. -/
noncomputable def totalMassHalf : HalfLineState →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ halfS x + ∑' k : ℕ, halfC x k
      map_add' := fun x y ↦ by
        change (halfS x + halfS y) + ∑' k : ℕ, (halfC x k + halfC y k) =
          (halfS x + ∑' k : ℕ, halfC x k) + (halfS y + ∑' k : ℕ, halfC y k)
        rw [(summable_halfC x).tsum_add (summable_halfC y)]
        ring
      map_smul' := fun c x ↦ by
        change c * halfS x + ∑' k : ℕ, c * halfC x k =
          c * (halfS x + ∑' k : ℕ, halfC x k)
        rw [tsum_mul_left]
        ring }
    1 (fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      calc ‖halfS x + ∑' k : ℕ, halfC x k‖
          ≤ ‖halfS x‖ + ‖∑' k : ℕ, halfC x k‖ := norm_add_le _ _
        _ ≤ ‖halfS x‖ + ∑' k : ℕ, ‖halfC x k‖ :=
            add_le_add_right (norm_tsum_le_tsum_norm (halfLineState_summable_halfC_norm x)) _
        _ = ‖x‖ := (halfLineState_norm_eq_add x).symm)

theorem totalMassHalf_apply (x : HalfLineState) :
    totalMassHalf x = halfS x + ∑' k : ℕ, halfC x k := by
  rfl

@[simp]
theorem totalMassHalf_halfInit : totalMassHalf halfInit = 1 := by
  simp [totalMassHalf_apply]

end StateSpace

/-! ### Bounded Linear Generator of the Half-Line ODE -/

section Generator

/-- Raw coordinate formula for the half-line kinetic proofreading generator
`\eqref{ODE half line detail}` when $E > 0$. -/
private noncomputable def halfLineRaw (α E Δ σ : ℝ) (x : HalfLineState) : Option ℕ → ℝ
  | none =>
      -(1 - Real.exp (-E))⁻¹ * halfS x + Real.exp σ * ∑' k : ℕ, halfC x k
  | some 0 =>
      halfS x - (Real.exp σ + α * Real.exp Δ) * halfC x 0 + α * Real.exp E * halfC x 1
  | some (k + 1) =>
      Real.exp (-((k + 1 : ℕ) : ℝ) * E) * halfS x -
        (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * halfC x (k + 1) +
        α * Real.exp E * halfC x (k + 2) + α * Real.exp Δ * halfC x k

private noncomputable def halfLineBoundConst (α E Δ σ : ℝ) : ℝ :=
  2 * (1 - Real.exp (-E))⁻¹ + 2 * Real.exp σ + 2 * |α| * Real.exp E + 2 * |α| * Real.exp Δ

private lemma halfLineRaw_some_norm_le (α E Δ σ : ℝ) (x : HalfLineState) (k : ℕ) :
    ‖halfLineRaw α E Δ σ x (some k)‖ ≤
      Real.exp (-(k : ℝ) * E) * ‖halfS x‖ +
        (Real.exp σ + |α| * Real.exp E + |α| * Real.exp Δ) * ‖halfC x k‖ +
        (|α| * Real.exp E) * ‖halfC x (k + 1)‖ +
        (|α| * Real.exp Δ) * (match k with | 0 => 0 | j + 1 => ‖halfC x j‖) := by
  cases k with
  | zero =>
    simp only [halfLineRaw, Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, one_mul, mul_zero,
      add_zero]
    have h1 : ‖halfS x - (Real.exp σ + α * Real.exp Δ) * halfC x 0 +
          α * Real.exp E * halfC x 1‖ ≤
        ‖halfS x‖ + ‖(Real.exp σ + α * Real.exp Δ) * halfC x 0‖ +
          ‖α * Real.exp E * halfC x 1‖ := by
      calc _ ≤ ‖halfS x - (Real.exp σ + α * Real.exp Δ) * halfC x 0‖ +
                ‖α * Real.exp E * halfC x 1‖ := norm_add_le _ _
        _ ≤ (‖halfS x‖ + ‖(Real.exp σ + α * Real.exp Δ) * halfC x 0‖) +
                ‖α * Real.exp E * halfC x 1‖ := by gcongr; exact norm_sub_le _ _
    have h2 : ‖Real.exp σ + α * Real.exp Δ‖ ≤ Real.exp σ + |α| * Real.exp E + |α| * Real.exp Δ := by
      calc ‖Real.exp σ + α * Real.exp Δ‖
          ≤ ‖Real.exp σ‖ + ‖α * Real.exp Δ‖ := norm_add_le _ _
        _ = Real.exp σ + |α| * Real.exp Δ := by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_mul, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp σ + |α| * Real.exp E + |α| * Real.exp Δ := by
            linarith [mul_nonneg (abs_nonneg α) (Real.exp_pos E).le]
    have h3 : ‖α * Real.exp E‖ = |α| * Real.exp E := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ ‖halfS x‖ + ‖Real.exp σ + α * Real.exp Δ‖ * ‖halfC x 0‖ +
              ‖α * Real.exp E‖ * ‖halfC x 1‖ := by simpa [norm_mul] using h1
      _ ≤ ‖halfS x‖ + (Real.exp σ + |α| * Real.exp E + |α| * Real.exp Δ) * ‖halfC x 0‖ +
              (|α| * Real.exp E) * ‖halfC x 1‖ := by rw [h3]; gcongr
  | succ j =>
    simp only [halfLineRaw]
    have htri : ‖Real.exp (-((j + 1 : ℕ) : ℝ) * E) * halfS x -
          (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * halfC x (j + 1) +
          α * Real.exp E * halfC x (j + 2) + α * Real.exp Δ * halfC x j‖ ≤
        ‖Real.exp (-((j + 1 : ℕ) : ℝ) * E) * halfS x‖ +
          ‖(Real.exp σ + α * Real.exp E + α * Real.exp Δ) * halfC x (j + 1)‖ +
          ‖α * Real.exp E * halfC x (j + 2)‖ + ‖α * Real.exp Δ * halfC x j‖ := by
      calc _ ≤ ‖Real.exp (-((j + 1 : ℕ) : ℝ) * E) * halfS x -
                  (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * halfC x (j + 1) +
                  α * Real.exp E * halfC x (j + 2)‖ +
                ‖α * Real.exp Δ * halfC x j‖ := norm_add_le _ _
        _ ≤ (‖Real.exp (-((j + 1 : ℕ) : ℝ) * E) * halfS x -
                  (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * halfC x (j + 1)‖ +
                ‖α * Real.exp E * halfC x (j + 2)‖) +
                ‖α * Real.exp Δ * halfC x j‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ((‖Real.exp (-((j + 1 : ℕ) : ℝ) * E) * halfS x‖ +
                  ‖(Real.exp σ + α * Real.exp E + α * Real.exp Δ) * halfC x (j + 1)‖) +
                ‖α * Real.exp E * halfC x (j + 2)‖) +
                ‖α * Real.exp Δ * halfC x j‖ := by gcongr; exact norm_sub_le _ _
    have hcoeff : ‖Real.exp σ + α * Real.exp E + α * Real.exp Δ‖ ≤
        Real.exp σ + |α| * Real.exp E + |α| * Real.exp Δ := by
      calc ‖Real.exp σ + α * Real.exp E + α * Real.exp Δ‖
          ≤ ‖Real.exp σ + α * Real.exp E‖ + ‖α * Real.exp Δ‖ := norm_add_le _ _
        _ ≤ (‖Real.exp σ‖ + ‖α * Real.exp E‖) + ‖α * Real.exp Δ‖ := by gcongr; exact norm_add_le _ _
        _ = Real.exp σ + |α| * Real.exp E + |α| * Real.exp Δ := by
            simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : ‖Real.exp (-((j + 1 : ℕ) : ℝ) * E) * halfS x‖ =
        Real.exp (-((j + 1 : ℕ) : ℝ) * E) * ‖halfS x‖ := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h2 : ‖α * Real.exp E * halfC x (j + 2)‖ = |α| * Real.exp E * ‖halfC x (j + 2)‖ := by
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h3 : ‖α * Real.exp Δ * halfC x j‖ = |α| * Real.exp Δ * ‖halfC x j‖ := by
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [h1, h2, h3, norm_mul] at htri
    exact htri.trans (by gcongr)

private lemma summable_halfLineRaw_some_norm {E : ℝ} (hE : 0 < E) (α Δ σ : ℝ)
    (x : HalfLineState) :
    Summable fun k : ℕ ↦ ‖halfLineRaw α E Δ σ x (some k)‖ := by
  have hS : Summable fun k : ℕ ↦ Real.exp (-(k : ℝ) * E) * ‖halfS x‖ :=
    (summable_exp_neg_mul hE).mul_right _
  have hC0 : Summable fun k : ℕ ↦
      (Real.exp σ + |α| * Real.exp E + |α| * Real.exp Δ) * ‖halfC x k‖ :=
    (halfLineState_summable_halfC_norm x).mul_left _
  have hC1 : Summable fun k : ℕ ↦ (|α| * Real.exp E) * ‖halfC x (k + 1)‖ :=
    ((summable_nat_add_iff 1).mpr (halfLineState_summable_halfC_norm x)).mul_left _
  have hCprev : Summable fun k : ℕ ↦
      (|α| * Real.exp Δ) * (match k with | 0 => 0 | j + 1 => ‖halfC x j‖) := by
    rw [← summable_nat_add_iff 1]
    simpa using (halfLineState_summable_halfC_norm x).mul_left (|α| * Real.exp Δ)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (halfLineRaw_some_norm_le α E Δ σ x) (((hS.add hC0).add hC1).add hCprev)

private lemma memℓp_halfLineRaw {E : ℝ} (hE : 0 < E) (α Δ σ : ℝ) (x : HalfLineState) :
    Memℓp (halfLineRaw α E Δ σ x) 1 :=
  memℓp_one_of_summable_some (summable_halfLineRaw_some_norm hE α Δ σ x)

private lemma norm_halfLineRaw_le {E : ℝ} (hE : 0 < E) (α Δ σ : ℝ) (x : HalfLineState) :
    ‖(⟨halfLineRaw α E Δ σ x, memℓp_halfLineRaw hE α Δ σ x⟩ : HalfLineState)‖ ≤
      halfLineBoundConst α E Δ σ * ‖x‖ := by
  have hE1 : 0 < 1 - Real.exp (-E) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hE))
  rw [halfLineState_norm_eq_add, halfLineState_norm_eq_add x]
  have hnone : ‖halfLineRaw α E Δ σ x none‖ ≤
      (1 - Real.exp (-E))⁻¹ * ‖halfS x‖ + Real.exp σ * ∑' k : ℕ, ‖halfC x k‖ := by
    simp only [halfLineRaw]
    have hnorm1 : ‖-(1 - Real.exp (-E))⁻¹ * halfS x‖ = (1 - Real.exp (-E))⁻¹ * ‖halfS x‖ := by
      rw [norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hE1)]
    have hnorm2 : ‖Real.exp σ * ∑' k : ℕ, halfC x k‖ =
        Real.exp σ * ‖∑' k : ℕ, halfC x k‖ := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos σ)]
    calc ‖-(1 - Real.exp (-E))⁻¹ * halfS x + Real.exp σ * ∑' k : ℕ, halfC x k‖
        ≤ ‖-(1 - Real.exp (-E))⁻¹ * halfS x‖ + ‖Real.exp σ * ∑' k : ℕ, halfC x k‖ :=
          norm_add_le _ _
      _ = (1 - Real.exp (-E))⁻¹ * ‖halfS x‖ + Real.exp σ * ‖∑' k : ℕ, halfC x k‖ := by
          rw [hnorm1, hnorm2]
      _ ≤ (1 - Real.exp (-E))⁻¹ * ‖halfS x‖ + Real.exp σ * ∑' k : ℕ, ‖halfC x k‖ := by
          gcongr
          exact norm_tsum_le_tsum_norm (halfLineState_summable_halfC_norm x)
  have hS : Summable fun k : ℕ ↦ Real.exp (-(k : ℝ) * E) * ‖halfS x‖ :=
    (summable_exp_neg_mul hE).mul_right _
  have hC0 : Summable fun k : ℕ ↦
      (Real.exp σ + |α| * Real.exp E + |α| * Real.exp Δ) * ‖halfC x k‖ :=
    (halfLineState_summable_halfC_norm x).mul_left _
  have hC1 : Summable fun k : ℕ ↦ (|α| * Real.exp E) * ‖halfC x (k + 1)‖ :=
    ((summable_nat_add_iff 1).mpr (halfLineState_summable_halfC_norm x)).mul_left _
  have hCprev : Summable fun k : ℕ ↦
      (|α| * Real.exp Δ) * (match k with | 0 => 0 | j + 1 => ‖halfC x j‖) := by
    rw [← summable_nat_add_iff 1]
    simpa using (halfLineState_summable_halfC_norm x).mul_left (|α| * Real.exp Δ)
  have hsome : (∑' k : ℕ, ‖halfLineRaw α E Δ σ x (some k)‖) ≤
      (1 - Real.exp (-E))⁻¹ * ‖halfS x‖ +
        (Real.exp σ + 2 * |α| * Real.exp E + 2 * |α| * Real.exp Δ) * ∑' k : ℕ, ‖halfC x k‖ := by
    have h1 := Summable.tsum_le_tsum (halfLineRaw_some_norm_le α E Δ σ x)
      (summable_halfLineRaw_some_norm hE α Δ σ x) (((hS.add hC0).add hC1).add hCprev)
    rw [((hS.add hC0).add hC1).tsum_add hCprev, (hS.add hC0).tsum_add hC1,
      hS.tsum_add hC0, tsum_mul_right, tsum_exp_neg_mul hE, tsum_mul_left, tsum_mul_left] at h1
    have htail : (∑' k : ℕ, ‖halfC x (k + 1)‖) ≤ ∑' k : ℕ, ‖halfC x k‖ := by
      rw [Summable.tsum_eq_zero_add (halfLineState_summable_halfC_norm x)]
      linarith [norm_nonneg (halfC x 0)]
    have hprev : (∑' k : ℕ, (|α| * Real.exp Δ) * (match k with | 0 => 0 | j + 1 => ‖halfC x j‖)) =
        (|α| * Real.exp Δ) * ∑' k : ℕ, ‖halfC x k‖ := by
      rw [Summable.tsum_eq_zero_add hCprev]
      simp [tsum_mul_left]
    rw [hprev] at h1
    have hE_nonneg : 0 ≤ |α| * Real.exp E := mul_nonneg (abs_nonneg α) (Real.exp_pos E).le
    have h2 : (|α| * Real.exp E) * ∑' k : ℕ, ‖halfC x (k + 1)‖ ≤
        (|α| * Real.exp E) * ∑' k : ℕ, ‖halfC x k‖ :=
      mul_le_mul_of_nonneg_left htail hE_nonneg
    linarith
  have hcomb : ‖halfLineRaw α E Δ σ x none‖ + ∑' k : ℕ, ‖halfLineRaw α E Δ σ x (some k)‖ ≤
      (2 * (1 - Real.exp (-E))⁻¹) * ‖halfS x‖ +
        (2 * Real.exp σ + 2 * |α| * Real.exp E + 2 * |α| * Real.exp Δ) *
          ∑' k : ℕ, ‖halfC x k‖ := by
    linarith
  have h1c : 2 * (1 - Real.exp (-E))⁻¹ ≤ halfLineBoundConst α E Δ σ := by
    simp only [halfLineBoundConst]
    have h1 : 0 ≤ 2 * Real.exp σ := by positivity
    have h2 : 0 ≤ 2 * |α| * Real.exp E := by positivity
    have h3 : 0 ≤ 2 * |α| * Real.exp Δ := by positivity
    linarith
  have h2c : 2 * Real.exp σ + 2 * |α| * Real.exp E + 2 * |α| * Real.exp Δ ≤
      halfLineBoundConst α E Δ σ := by
    simp only [halfLineBoundConst]
    have h0 : 0 ≤ 2 * (1 - Real.exp (-E))⁻¹ := by positivity
    linarith
  have hsum_nonneg : 0 ≤ ∑' k : ℕ, ‖halfC x k‖ := tsum_nonneg fun _ ↦ norm_nonneg _
  change ‖halfLineRaw α E Δ σ x none‖ + ∑' k : ℕ, ‖halfLineRaw α E Δ σ x (some k)‖ ≤
    halfLineBoundConst α E Δ σ * (‖halfS x‖ + ∑' k : ℕ, ‖halfC x k‖)
  nlinarith [norm_nonneg (halfS x)]

private noncomputable def halfLineOpOfPos (α : ℝ) {E : ℝ} (hE : 0 < E) (Δ σ : ℝ) :
    HalfLineState →L[ℝ] HalfLineState :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨halfLineRaw α E Δ σ x, memℓp_halfLineRaw hE α Δ σ x⟩
      map_add' := fun x y ↦ by
        ext i
        cases i with
        | none =>
          change -(1 - Real.exp (-E))⁻¹ * (halfS x + halfS y) +
              Real.exp σ * ∑' k : ℕ, (halfC x k + halfC y k) =
            (-(1 - Real.exp (-E))⁻¹ * halfS x + Real.exp σ * ∑' k : ℕ, halfC x k) +
            (-(1 - Real.exp (-E))⁻¹ * halfS y + Real.exp σ * ∑' k : ℕ, halfC y k)
          rw [(summable_halfC x).tsum_add (summable_halfC y)]
          ring
        | some k =>
          cases k with
          | zero =>
            change (halfS x + halfS y) - (Real.exp σ + α * Real.exp Δ) * (halfC x 0 + halfC y 0) +
                α * Real.exp E * (halfC x 1 + halfC y 1) =
              (halfS x - (Real.exp σ + α * Real.exp Δ) * halfC x 0 +
                α * Real.exp E * halfC x 1) +
              (halfS y - (Real.exp σ + α * Real.exp Δ) * halfC y 0 +
                α * Real.exp E * halfC y 1)
            ring
          | succ j =>
            change Real.exp (-((j + 1 : ℕ) : ℝ) * E) * (halfS x + halfS y) -
                (Real.exp σ + α * Real.exp E + α * Real.exp Δ) *
                  (halfC x (j + 1) + halfC y (j + 1)) +
                α * Real.exp E * (halfC x (j + 2) + halfC y (j + 2)) +
                α * Real.exp Δ * (halfC x j + halfC y j) =
              (Real.exp (-((j + 1 : ℕ) : ℝ) * E) * halfS x -
                (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * halfC x (j + 1) +
                α * Real.exp E * halfC x (j + 2) + α * Real.exp Δ * halfC x j) +
              (Real.exp (-((j + 1 : ℕ) : ℝ) * E) * halfS y -
                (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * halfC y (j + 1) +
                α * Real.exp E * halfC y (j + 2) + α * Real.exp Δ * halfC y j)
            ring
      map_smul' := fun c x ↦ by
        ext i
        cases i with
        | none =>
          change -(1 - Real.exp (-E))⁻¹ * (c * halfS x) +
              Real.exp σ * ∑' k : ℕ, (c * halfC x k) =
            c * (-(1 - Real.exp (-E))⁻¹ * halfS x + Real.exp σ * ∑' k : ℕ, halfC x k)
          rw [tsum_mul_left]
          ring
        | some k =>
          cases k with
          | zero =>
            change (c * halfS x) - (Real.exp σ + α * Real.exp Δ) * (c * halfC x 0) +
                α * Real.exp E * (c * halfC x 1) =
              c * (halfS x - (Real.exp σ + α * Real.exp Δ) * halfC x 0 +
                α * Real.exp E * halfC x 1)
            ring
          | succ j =>
            change Real.exp (-((j + 1 : ℕ) : ℝ) * E) * (c * halfS x) -
                (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * (c * halfC x (j + 1)) +
                α * Real.exp E * (c * halfC x (j + 2)) + α * Real.exp Δ * (c * halfC x j) =
              c * (Real.exp (-((j + 1 : ℕ) : ℝ) * E) * halfS x -
                (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * halfC x (j + 1) +
                α * Real.exp E * halfC x (j + 2) + α * Real.exp Δ * halfC x j)
            ring }
    (halfLineBoundConst α E Δ σ) (norm_halfLineRaw_le hE α Δ σ)

/-- Bounded linear generator $L$ of the half-line kinetic proofreading ODE
`\eqref{ODE half line detail}` on `HalfLineState` (defined as `0` for degenerate $E \le 0$). -/
noncomputable def halfLineOp (α E Δ σ : ℝ) : HalfLineState →L[ℝ] HalfLineState :=
  if hE : 0 < E then halfLineOpOfPos α hE Δ σ else 0

@[simp]
theorem halfS_halfLineOp {α E Δ σ : ℝ} (hE : 0 < E) (x : HalfLineState) :
    halfS (halfLineOp α E Δ σ x) =
      -(1 - Real.exp (-E))⁻¹ * halfS x + Real.exp σ * ∑' k : ℕ, halfC x k := by
  simp [halfLineOp, hE, halfLineOpOfPos, halfS, halfLineRaw]

@[simp]
theorem halfC_halfLineOp_zero {α E Δ σ : ℝ} (hE : 0 < E) (x : HalfLineState) :
    halfC (halfLineOp α E Δ σ x) 0 =
      halfS x - (Real.exp σ + α * Real.exp Δ) * halfC x 0 + α * Real.exp E * halfC x 1 := by
  simp [halfLineOp, hE, halfLineOpOfPos, halfC, halfLineRaw]

@[simp]
theorem halfC_halfLineOp_succ {α E Δ σ : ℝ} (hE : 0 < E) (x : HalfLineState) (k : ℕ) :
    halfC (halfLineOp α E Δ σ x) (k + 1) =
      Real.exp (-((k + 1 : ℕ) : ℝ) * E) * halfS x -
        (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * halfC x (k + 1) +
        α * Real.exp E * halfC x (k + 2) + α * Real.exp Δ * halfC x k := by
  simp [halfLineOp, hE, halfLineOpOfPos, halfC, halfLineRaw]

/-- Exact generator mass annihilation: $M(L x) = 0$ for every $x \in \ell^1$. -/
theorem totalMassHalf_halfLineOp {α E Δ σ : ℝ} (hE : 0 < E) (x : HalfLineState) :
    totalMassHalf (halfLineOp α E Δ σ x) = 0 := by
  rw [totalMassHalf_apply, halfS_halfLineOp hE x]
  have hsumL : Summable (halfC (halfLineOp α E Δ σ x)) := summable_halfC _
  rw [Summable.tsum_eq_zero_add hsumL, halfC_halfLineOp_zero hE x]
  have h1 : Summable fun k : ℕ ↦ Real.exp (-((k + 1 : ℕ) : ℝ) * E) * halfS x :=
    ((summable_nat_add_iff 1).mpr (summable_exp_neg_mul hE)).mul_right (halfS x)
  have h2 : Summable fun k : ℕ ↦
      -(Real.exp σ + α * Real.exp E + α * Real.exp Δ) * halfC x (k + 1) :=
    ((summable_nat_add_iff 1).mpr (summable_halfC x)).mul_left _
  have h3 : Summable fun k : ℕ ↦ α * Real.exp E * halfC x (k + 2) :=
    ((summable_nat_add_iff 2).mpr (summable_halfC x)).mul_left _
  have h4 : Summable fun k : ℕ ↦ α * Real.exp Δ * halfC x k :=
    (summable_halfC x).mul_left _
  have hterm : (fun k : ℕ ↦ halfC (halfLineOp α E Δ σ x) (k + 1)) =
      fun k : ℕ ↦
        (Real.exp (-((k + 1 : ℕ) : ℝ) * E) * halfS x +
          -(Real.exp σ + α * Real.exp E + α * Real.exp Δ) * halfC x (k + 1)) +
        α * Real.exp E * halfC x (k + 2) + α * Real.exp Δ * halfC x k := by
    ext k
    rw [halfC_halfLineOp_succ hE x k]
    ring
  rw [hterm, ((h1.add h2).add h3).tsum_add h4, (h1.add h2).tsum_add h3, h1.tsum_add h2]
  simp only [tsum_mul_right, tsum_mul_left]
  have htailE : (1 : ℝ) + ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) * E) =
      (1 - Real.exp (-E))⁻¹ := by
    rw [← tsum_exp_neg_mul hE, Summable.tsum_eq_zero_add (summable_exp_neg_mul hE)]
    simp
  have htail1 : ∑' k : ℕ, halfC x (k + 1) = (∑' k : ℕ, halfC x k) - halfC x 0 := by
    have h := Summable.tsum_eq_zero_add (summable_halfC x)
    linarith
  have htail2 : ∑' k : ℕ, halfC x (k + 2) =
      (∑' k : ℕ, halfC x k) - halfC x 0 - halfC x 1 := by
    have h := Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mpr (summable_halfC x))
    linarith
  rw [htail1, htail2]
  have hEsplit : (∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) * E)) =
      (1 - Real.exp (-E))⁻¹ - 1 := by linarith
  rw [hEsplit]
  ring

end Generator

/-! ### Global Solution via Operator Exponential, Positivity, and Mass Conservation -/

section GlobalSolution

/-- Global solution $n(t) = e^{t L} n(0)$ of the half-line kinetic proofreading ODE
`\eqref{ODE half line detail}` on `HalfLineState`. -/
noncomputable def halfLineSol (α E Δ σ : ℝ) (t : ℝ) : HalfLineState :=
  NormedSpace.exp (t • halfLineOp α E Δ σ) halfInit

theorem halfLineSol_def (α E Δ σ : ℝ) (t : ℝ) :
    halfLineSol α E Δ σ t = NormedSpace.exp (t • halfLineOp α E Δ σ) halfInit := by
  rfl

@[simp]
theorem halfLineSol_zero (α E Δ σ : ℝ) : halfLineSol α E Δ σ 0 = halfInit := by
  simp [halfLineSol_def]

theorem halfS_halfLineSol_zero (α E Δ σ : ℝ) : halfS (halfLineSol α E Δ σ 0) = 1 := by
  simp

theorem halfC_halfLineSol_zero (α E Δ σ : ℝ) (k : ℕ) : halfC (halfLineSol α E Δ σ 0) k = 0 := by
  simp

/-- Banach-space time derivative $\frac{d}{dt} n(t) = L n(t)$. -/
theorem hasDerivAt_halfLineSol (α E Δ σ : ℝ) (t : ℝ) :
    HasDerivAt (halfLineSol α E Δ σ) (halfLineOp α E Δ σ (halfLineSol α E Δ σ t)) t := by
  have hexp := hasDerivAt_exp_smul_const' (𝔸 := HalfLineState →L[ℝ] HalfLineState)
    (halfLineOp α E Δ σ) t
  have heval := (ContinuousLinearMap.apply ℝ HalfLineState halfInit).hasFDerivAt.comp_hasDerivAt
    t hexp
  have hfun : (fun x : ℝ ↦ (ContinuousLinearMap.apply ℝ HalfLineState halfInit)
      (NormedSpace.exp (x • halfLineOp α E Δ σ))) = halfLineSol α E Δ σ := by
    ext x i
    rfl
  change HasDerivAt (fun x : ℝ ↦ (ContinuousLinearMap.apply ℝ HalfLineState halfInit)
      (NormedSpace.exp (x • halfLineOp α E Δ σ)))
      ((halfLineOp α E Δ σ * NormedSpace.exp (t • halfLineOp α E Δ σ)) halfInit) t at heval
  rw [hfun] at heval
  exact heval

theorem continuous_halfLineSol (α E Δ σ : ℝ) : Continuous (halfLineSol α E Δ σ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_halfLineSol α E Δ σ t).continuousAt

/-- First equation of `\eqref{ODE half line detail}`:
$\frac{d n_S}{dt} = -n_S - \frac{e^{-E}}{1 - e^{-E}} n_S + e^\sigma \sum_{k=0}^\infty n_k$. -/
theorem hasDerivAt_halfS {α E Δ σ : ℝ} (hE : 0 < E) (t : ℝ) :
    HasDerivAt (fun u ↦ halfS (halfLineSol α E Δ σ u))
      (-halfS (halfLineSol α E Δ σ t) -
        (Real.exp (-E) / (1 - Real.exp (-E))) * halfS (halfLineSol α E Δ σ t) +
        Real.exp σ * ∑' k : ℕ, halfC (halfLineSol α E Δ σ t) k) t := by
  have h1 := (halfCoordCLM none).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_halfLineSol α E Δ σ t)
  have hE1 : 1 - Real.exp (-E) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hE))).ne'
  have hid : -(1 - Real.exp (-E))⁻¹ * halfS (halfLineSol α E Δ σ t) +
      Real.exp σ * ∑' k : ℕ, halfC (halfLineSol α E Δ σ t) k =
      -halfS (halfLineSol α E Δ σ t) -
        (Real.exp (-E) / (1 - Real.exp (-E))) * halfS (halfLineSol α E Δ σ t) +
        Real.exp σ * ∑' k : ℕ, halfC (halfLineSol α E Δ σ t) k := by
    field_simp [hE1]
    ring
  have h2 : halfCoordCLM none (halfLineOp α E Δ σ (halfLineSol α E Δ σ t)) =
      -(1 - Real.exp (-E))⁻¹ * halfS (halfLineSol α E Δ σ t) +
        Real.exp σ * ∑' k : ℕ, halfC (halfLineSol α E Δ σ t) k := by
    simpa [halfCoordCLM_apply, halfS_def] using halfS_halfLineOp hE (halfLineSol α E Δ σ t)
  rw [h2, hid] at h1
  exact h1

/-- Second equation of `\eqref{ODE half line detail}`:
$\frac{d n_0}{dt} = n_S - e^\sigma n_0 + \alpha e^E n_1 - \alpha e^\Delta n_0$. -/
theorem hasDerivAt_halfC_zero {α E Δ σ : ℝ} (hE : 0 < E) (t : ℝ) :
    HasDerivAt (fun u ↦ halfC (halfLineSol α E Δ σ u) 0)
      (halfS (halfLineSol α E Δ σ t) -
        (Real.exp σ + α * Real.exp Δ) * halfC (halfLineSol α E Δ σ t) 0 +
        α * Real.exp E * halfC (halfLineSol α E Δ σ t) 1) t := by
  have h1 := (halfCoordCLM (some 0)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_halfLineSol α E Δ σ t)
  have h2 : halfCoordCLM (some 0) (halfLineOp α E Δ σ (halfLineSol α E Δ σ t)) =
      halfS (halfLineSol α E Δ σ t) -
        (Real.exp σ + α * Real.exp Δ) * halfC (halfLineSol α E Δ σ t) 0 +
        α * Real.exp E * halfC (halfLineSol α E Δ σ t) 1 := by
    simpa [halfCoordCLM_apply, halfC_def] using halfC_halfLineOp_zero hE (halfLineSol α E Δ σ t)
  rw [h2] at h1
  exact h1

/-- Third equation of `\eqref{ODE half line detail}` for $k \ge 1$:
$\frac{d n_k}{dt} = e^{-k E} n_S - (e^\sigma + \alpha e^E + \alpha e^\Delta) n_k +
\alpha e^E n_{k+1} + \alpha e^\Delta n_{k-1}$. -/
theorem hasDerivAt_halfC_succ {α E Δ σ : ℝ} (hE : 0 < E) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun u ↦ halfC (halfLineSol α E Δ σ u) (k + 1))
      (Real.exp (-((k + 1 : ℕ) : ℝ) * E) * halfS (halfLineSol α E Δ σ t) -
        (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * halfC (halfLineSol α E Δ σ t) (k + 1) +
        α * Real.exp E * halfC (halfLineSol α E Δ σ t) (k + 2) +
        α * Real.exp Δ * halfC (halfLineSol α E Δ σ t) k) t := by
  have h1 := (halfCoordCLM (some (k + 1))).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_halfLineSol α E Δ σ t)
  have h2 : halfCoordCLM (some (k + 1)) (halfLineOp α E Δ σ (halfLineSol α E Δ σ t)) =
      Real.exp (-((k + 1 : ℕ) : ℝ) * E) * halfS (halfLineSol α E Δ σ t) -
        (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * halfC (halfLineSol α E Δ σ t) (k + 1) +
        α * Real.exp E * halfC (halfLineSol α E Δ σ t) (k + 2) +
        α * Real.exp Δ * halfC (halfLineSol α E Δ σ t) k := by
    simpa [halfCoordCLM_apply, halfC_def] using
      halfC_halfLineOp_succ hE (halfLineSol α E Δ σ t) k
  rw [h2] at h1
  exact h1

/-- Exact total mass conservation: $n_S(t) + \sum_{k=0}^\infty n_k(t) = 1$ for all
$t \in \mathbb{R}$. -/
theorem halfLineSol_totalMass {α E Δ σ : ℝ} (hE : 0 < E) (t : ℝ) :
    halfS (halfLineSol α E Δ σ t) + ∑' k : ℕ, halfC (halfLineSol α E Δ σ t) k = 1 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun s ↦ totalMassHalf (halfLineSol α E Δ σ s)) 0 u := by
    intro u
    have h := totalMassHalf.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_halfLineSol α E Δ σ u)
    simpa [Function.comp_def, totalMassHalf_halfLineOp hE] using h
  have hconst : totalMassHalf (halfLineSol α E Δ σ t) =
      totalMassHalf (halfLineSol α E Δ σ 0) :=
    is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
      (fun u ↦ (hderiv u).deriv) t 0
  simpa [totalMassHalf_apply] using hconst

private lemma shifted_op_nonneg {α E Δ σ : ℝ} (hα : 0 ≤ α) (hE : 0 < E) :
    let c := max (1 - Real.exp (-E))⁻¹ (Real.exp σ + α * Real.exp E + α * Real.exp Δ)
    let P : HalfLineState →L[ℝ] HalfLineState :=
      halfLineOp α E Δ σ + c • ContinuousLinearMap.id ℝ HalfLineState
    ∀ x : HalfLineState, (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ P x i := by
  intro c P x hx i
  have h1 : (1 - Real.exp (-E))⁻¹ ≤ c := le_max_left _ _
  have h2 : Real.exp σ + α * Real.exp E + α * Real.exp Δ ≤ c := le_max_right _ _
  cases i with
  | none =>
    have hEq : P x none =
        (c - (1 - Real.exp (-E))⁻¹) * halfS x + Real.exp σ * ∑' k : ℕ, halfC x k := by
      simp only [P, add_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_add,
        lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hs := halfS_halfLineOp (α := α) (Δ := Δ) (σ := σ) hE x
      rw [halfS_def] at hs
      rw [hs, halfS_def]
      ring
    rw [hEq]
    have hS0 : 0 ≤ halfS x := hx none
    have htsum : 0 ≤ ∑' k : ℕ, halfC x k := tsum_nonneg fun k ↦ hx (some k)
    have hc1 : 0 ≤ c - (1 - Real.exp (-E))⁻¹ := sub_nonneg.mpr h1
    positivity
  | some k =>
    cases k with
    | zero =>
      have hEq : P x (some 0) =
          halfS x + (c - (Real.exp σ + α * Real.exp Δ)) * halfC x 0 +
            α * Real.exp E * halfC x 1 := by
        simp only [P, add_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_add,
          lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hc0 := halfC_halfLineOp_zero (α := α) (Δ := Δ) (σ := σ) hE x
        rw [halfC_def] at hc0
        rw [hc0, halfC_def]
        ring
      rw [hEq]
      have hS0 : 0 ≤ halfS x := hx none
      have hC0 : 0 ≤ halfC x 0 := hx (some 0)
      have hC1 : 0 ≤ halfC x 1 := hx (some 1)
      have hc0 : 0 ≤ c - (Real.exp σ + α * Real.exp Δ) := by
        have hαE : 0 ≤ α * Real.exp E := mul_nonneg hα (Real.exp_pos E).le
        linarith
      positivity
    | succ j =>
      have hEq : P x (some (j + 1)) =
          Real.exp (-((j + 1 : ℕ) : ℝ) * E) * halfS x +
            (c - (Real.exp σ + α * Real.exp E + α * Real.exp Δ)) * halfC x (j + 1) +
            α * Real.exp E * halfC x (j + 2) + α * Real.exp Δ * halfC x j := by
        simp only [P, add_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_add,
          lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hcj := halfC_halfLineOp_succ (α := α) (Δ := Δ) (σ := σ) hE x j
        rw [halfC_def] at hcj
        rw [hcj, halfC_def]
        ring
      rw [hEq]
      have hS0 : 0 ≤ halfS x := hx none
      have hCj : 0 ≤ halfC x j := hx (some j)
      have hCj1 : 0 ≤ halfC x (j + 1) := hx (some (j + 1))
      have hCj2 : 0 ≤ halfC x (j + 2) := hx (some (j + 2))
      have hcc : 0 ≤ c - (Real.exp σ + α * Real.exp E + α * Real.exp Δ) := sub_nonneg.mpr h2
      positivity

private lemma pow_op_nonneg {P : HalfLineState →L[ℝ] HalfLineState}
    (hP : ∀ x : HalfLineState, (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ P x i)
    {x : HalfLineState} (hx : ∀ i, 0 ≤ x i) :
    ∀ m : ℕ, ∀ i, 0 ≤ (P ^ m) x i
  | 0, i => by simpa using hx i
  | m + 1, i => by
    rw [pow_succ']
    exact hP ((P ^ m) x) (pow_op_nonneg hP hx m) i

private lemma exp_smul_add_smul_one_eq (L : HalfLineState →L[ℝ] HalfLineState) (c t : ℝ) :
    NormedSpace.exp (t • L) =
      Real.exp (-c * t) •
        NormedSpace.exp (t • (L + c • (1 : HalfLineState →L[ℝ] HalfLineState))) := by
  let P : HalfLineState →L[ℝ] HalfLineState := L + c • (1 : HalfLineState →L[ℝ] HalfLineState)
  let Φ : ℝ → (HalfLineState →L[ℝ] HalfLineState) :=
    fun s ↦ Real.exp (-c * s) • NormedSpace.exp (s • P)
  have hΦ0 : Φ 0 = 1 := by simp [Φ]
  have hderiv_Φ : ∀ s : ℝ, HasDerivAt Φ (L * Φ s) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-c * u)) (Real.exp (-c * s) * (-c)) s := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -c * u) (-c) s := by
        simpa using (hasDerivAt_id s).const_mul (-c)
      exact hlin.exp
    have h2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • P)) (P * NormedSpace.exp (s • P)) s :=
      hasDerivAt_exp_smul_const' P s
    have h3 := h1.smul h2
    have hEq : Real.exp (-c * s) • (P * NormedSpace.exp (s • P)) +
        (Real.exp (-c * s) * (-c)) • NormedSpace.exp (s • P) = L * Φ s := by
      simp only [Φ, P, add_mul, smul_mul_assoc, one_mul, mul_smul_comm]
      rw [smul_add, add_assoc]
      have hzero : Real.exp (-c * s) • (c • NormedSpace.exp (s • P)) +
          (Real.exp (-c * s) * -c) • NormedSpace.exp (s • P) = 0 := by
        rw [smul_smul, ← add_smul]
        have : Real.exp (-c * s) * c + Real.exp (-c * s) * -c = 0 := by ring
        rw [this, zero_smul]
      rw [hzero, add_zero]
    rw [hEq] at h3
    exact h3
  let Ψ : ℝ → (HalfLineState →L[ℝ] HalfLineState) :=
    fun s ↦ NormedSpace.exp ((-s) • L) * Φ s
  have hderiv_Ψ : ∀ s : ℝ, HasDerivAt Ψ 0 s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • L))
        (-(NormedSpace.exp ((-s) • L) * L)) s := by
      have hbase := hasDerivAt_exp_smul_const (-L) s
      have heq1 : (fun u : ℝ ↦ NormedSpace.exp (u • -L)) =
          fun u : ℝ ↦ NormedSpace.exp ((-u) • L) := by
        ext u; rw [smul_neg, neg_smul]
      rw [heq1, smul_neg, ← neg_smul, mul_neg] at hbase
      exact hbase
    have h2 := h1.mul (hderiv_Φ s)
    have hzero : -(NormedSpace.exp ((-s) • L) * L) * Φ s +
        NormedSpace.exp ((-s) • L) * (L * Φ s) = 0 := by
      simp [mul_assoc]
    rwa [hzero] at h2
  have hconst : Ψ t = Ψ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv_Ψ s).differentiableAt)
      (fun s ↦ (hderiv_Ψ s).deriv) t 0
  have hΨ0 : Ψ 0 = 1 := by simp [Ψ, hΦ0]
  have hΨt : NormedSpace.exp ((-t) • L) * Φ t = 1 := by rw [← hΨ0]; exact hconst
  have hinv : NormedSpace.exp (t • L) * NormedSpace.exp ((-t) • L) = 1 := by
    have hcomm : Commute (t • L) ((-t) • L) := by
      change (t • L) * ((-t) • L) = ((-t) • L) * (t • L)
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
        mul_comm t (-t)]
    have hadd : NormedSpace.exp (t • L + (-t) • L) =
        NormedSpace.exp (t • L) * NormedSpace.exp ((-t) • L) :=
      NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
        ((NormedSpace.expSeries_radius_eq_top ℝ
          (HalfLineState →L[ℝ] HalfLineState)).symm ▸ edist_lt_top _ _)
        ((NormedSpace.expSeries_radius_eq_top ℝ
          (HalfLineState →L[ℝ] HalfLineState)).symm ▸ edist_lt_top _ _)
    rw [← hadd, ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  calc NormedSpace.exp (t • L)
      = NormedSpace.exp (t • L) * (NormedSpace.exp ((-t) • L) * Φ t) := by rw [hΨt, mul_one]
    _ = (NormedSpace.exp (t • L) * NormedSpace.exp ((-t) • L)) * Φ t := by rw [mul_assoc]
    _ = Φ t := by rw [hinv, one_mul]

/-- Coordinatewise nonnegativity of the half-line solution $n(t) \ge 0$ for all $t \ge 0$ when
$\alpha \ge 0$ and $E > 0$. -/
theorem halfLineSol_nonneg {α E Δ σ t : ℝ} (hα : 0 ≤ α) (hE : 0 < E) (ht : 0 ≤ t)
    (i : Option ℕ) : 0 ≤ halfLineSol α E Δ σ t i := by
  let c := max (1 - Real.exp (-E))⁻¹ (Real.exp σ + α * Real.exp E + α * Real.exp Δ)
  let L := halfLineOp α E Δ σ
  let P : HalfLineState →L[ℝ] HalfLineState := L + c • ContinuousLinearMap.id ℝ HalfLineState
  have hP : ∀ x : HalfLineState, (∀ j, 0 ≤ x j) → ∀ j, 0 ≤ P x j := shifted_op_nonneg hα hE
  have hinit : ∀ j, 0 ≤ halfInit j := by
    intro j
    cases j with
    | none => simp [halfInit_def]
    | some k => simp [halfInit_def]
  have hsol_eq : halfLineSol α E Δ σ t i =
      Real.exp (-c * t) * (NormedSpace.exp (t • P) halfInit) i := by
    rw [halfLineSol_def]
    change (NormedSpace.exp (t • L) halfInit) i = _
    have hsplit := exp_smul_add_smul_one_eq L c t
    rw [hsplit]
    change (Real.exp (-c * t) • NormedSpace.exp (t • P) halfInit) i = _
    simp [lp.coeFn_smul]
  rw [hsol_eq]
  refine mul_nonneg (Real.exp_pos _).le ?_
  have hsum_op : HasSum
      (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ : ℝ) • (t • P) ^ m) (NormedSpace.exp (t • P)) := by
    have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • P)
    simpa [NormedSpace.expSeries_apply_eq] using h
  let hL_eval : (HalfLineState →L[ℝ] HalfLineState) →L[ℝ] ℝ :=
    (halfCoordCLM i).comp (ContinuousLinearMap.apply ℝ HalfLineState halfInit)
  have hsum_coord : HasSum
      (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ * t ^ m * ((P ^ m) halfInit i))
      ((NormedSpace.exp (t • P) halfInit) i) := by
    have h := hL_eval.hasSum hsum_op
    refine h.congr_fun fun m ↦ ?_
    simp only [hL_eval, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      halfCoordCLM_apply, smul_pow, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      mul_assoc]
  rw [← hsum_coord.tsum_eq]
  refine tsum_nonneg fun m ↦ ?_
  have hpm : 0 ≤ (P ^ m) halfInit i := pow_op_nonneg hP hinit m i
  positivity

theorem halfS_halfLineSol_nonneg {α E Δ σ t : ℝ} (hα : 0 ≤ α) (hE : 0 < E) (ht : 0 ≤ t) :
    0 ≤ halfS (halfLineSol α E Δ σ t) :=
  halfLineSol_nonneg hα hE ht none

theorem halfC_halfLineSol_nonneg {α E Δ σ t : ℝ} (hα : 0 ≤ α) (hE : 0 < E) (ht : 0 ≤ t)
    (k : ℕ) : 0 ≤ halfC (halfLineSol α E Δ σ t) k :=
  halfLineSol_nonneg hα hE ht (some k)

/-- Exact $\ell^1$ norm bound $\|n(t)\|_1 \le 1$ (in fact $= 1$) for $t \ge 0$, $\alpha \ge 0$,
$E > 0$. -/
theorem norm_halfLineSol_le_one {α E Δ σ t : ℝ} (hα : 0 ≤ α) (hE : 0 < E) (ht : 0 ≤ t) :
    ‖halfLineSol α E Δ σ t‖ ≤ 1 := by
  rw [halfLineState_norm_eq_add]
  have hS : ‖halfS (halfLineSol α E Δ σ t)‖ = halfS (halfLineSol α E Δ σ t) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (halfS_halfLineSol_nonneg hα hE ht)]
  have hC : (fun k : ℕ ↦ ‖halfC (halfLineSol α E Δ σ t) k‖) =
      fun k : ℕ ↦ halfC (halfLineSol α E Δ σ t) k := by
    ext k
    rw [Real.norm_eq_abs, abs_of_nonneg (halfC_halfLineSol_nonneg hα hE ht k)]
  rw [hS, hC, halfLineSol_totalMass hE t]

theorem halfS_halfLineSol_le_one {α E Δ σ t : ℝ} (hα : 0 ≤ α) (hE : 0 < E) (ht : 0 ≤ t) :
    halfS (halfLineSol α E Δ σ t) ≤ 1 := by
  calc halfS (halfLineSol α E Δ σ t)
      ≤ ‖halfS (halfLineSol α E Δ σ t)‖ := le_abs_self _
    _ ≤ ‖halfLineSol α E Δ σ t‖ := norm_halfS_le _
    _ ≤ 1 := norm_halfLineSol_le_one hα hE ht

theorem halfC_halfLineSol_le_one {α E Δ σ t : ℝ} (hα : 0 ≤ α) (hE : 0 < E) (ht : 0 ≤ t)
    (k : ℕ) : halfC (halfLineSol α E Δ σ t) k ≤ 1 := by
  calc halfC (halfLineSol α E Δ σ t) k
      ≤ ‖halfC (halfLineSol α E Δ σ t) k‖ := le_abs_self _
    _ ≤ ‖halfLineSol α E Δ σ t‖ := norm_halfC_le _ k
    _ ≤ 1 := norm_halfLineSol_le_one hα hE ht

end GlobalSolution

/-! ### Laplace Transforms on $\{\mathrm{Re}(z) > 0\}$ and Algebraic Laplace System -/

section LaplaceSystem

/-- Laplace transform $\hat{n}_S(z) = \int_0^\infty e^{-z t} n_S(t)\,dt$ of the free-ligand
occupancy. -/
noncomputable def halfLaplaceS (α E Δ σ : ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (halfS (halfLineSol α E Δ σ t) : ℂ)

theorem halfLaplaceS_def (α E Δ σ : ℝ) (z : ℂ) :
    halfLaplaceS α E Δ σ z =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (halfS (halfLineSol α E Δ σ t) : ℂ) := by
  rfl

/-- Laplace transform $\hat{n}_k(z) = \int_0^\infty e^{-z t} n_k(t)\,dt$ of the $k$-th complex
occupancy. -/
noncomputable def halfLaplaceC (α E Δ σ : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (halfC (halfLineSol α E Δ σ t) k : ℂ)

theorem halfLaplaceC_def (α E Δ σ : ℝ) (k : ℕ) (z : ℂ) :
    halfLaplaceC α E Δ σ k z =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (halfC (halfLineSol α E Δ σ t) k : ℂ) := by
  rfl

private lemma norm_cexp_neg_mul_ofReal (z : ℂ) (t : ℝ) :
    ‖Complex.exp (-z * (t : ℂ))‖ = Real.exp (-z.re * t) := by
  rw [Complex.norm_exp]
  congr 1
  simp

private lemma integrableOn_laplace_of_bound {f : ℝ → ℝ} (hf_cont : Continuous f)
    {M : ℝ} (hf_bd : ∀ t, 0 ≤ t → ‖f t‖ ≤ M) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (f t : ℂ)) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (f t : ℂ)) (volume.restrict (Ioi 0)) := by
    have hcont : Continuous fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (f t : ℂ) :=
      ((continuous_const.mul Complex.continuous_ofReal).cexp).mul
        (Complex.continuous_ofReal.comp hf_cont)
    exact hcont.aestronglyMeasurable
  refine ((exp_neg_integrableOn_Ioi 0 hz).const_mul M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_cexp_neg_mul_ofReal, Complex.norm_real]
  calc Real.exp (-z.re * t) * ‖f t‖
      ≤ Real.exp (-z.re * t) * M :=
        mul_le_mul_of_nonneg_left (hf_bd t (mem_Ioi.mp ht).le) (Real.exp_pos _).le
    _ = M * Real.exp (-z.re * t) := mul_comm _ _

private lemma integral_Ioi_cexp_neg_mul {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ))) = z⁻¹ := by
  have hz_ne : z ≠ 0 := by intro h; simp [h] at hz
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))) (Ioi 0) := by
    have h := integrableOn_laplace_of_bound (f := fun _ : ℝ ↦ (1 : ℝ)) continuous_const
      (M := 1) (fun _ _ ↦ by simp) hz
    simpa using h
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ ↦ (-z)⁻¹ * Complex.exp (-z * (u : ℂ)))
        (Complex.exp (-z * (t : ℂ))) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ -z * (u : ℂ)) (-z) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
    have h2 : HasDerivAt (fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)))
        (Complex.exp (-z * (t : ℂ)) * (-z)) t := h1.cexp
    have h3 := h2.const_mul (-z)⁻¹
    have hsimp : (-z)⁻¹ * (Complex.exp (-z * (t : ℂ)) * -z) = Complex.exp (-z * (t : ℂ)) := by
      field_simp [neg_ne_zero.mpr hz_ne]
    rwa [hsimp] at h3
  have htend : Tendsto (fun T : ℝ ↦ (-z)⁻¹ * Complex.exp (-z * (T : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hexp0 : Tendsto (fun T : ℝ ↦ ‖(-z)⁻¹‖ * Real.exp (-z.re * T)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun T : ℝ ↦ (-z.re) * T) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hz) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul ‖(-z)⁻¹‖
    refine hexp0.congr fun T ↦ ?_
    rw [norm_mul, norm_cexp_neg_mul_ofReal]
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hftc : ∀ T : ℝ,
      (∫ t in (0 : ℝ)..T, Complex.exp (-z * (t : ℂ))) =
        (-z)⁻¹ * Complex.exp (-z * (T : ℂ)) - (-z)⁻¹ := by
    intro T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (((continuous_const.mul Complex.continuous_ofReal).cexp).intervalIntegrable _ _)]
    simp
  simp_rw [hftc] at hlim
  have hlim2 : Tendsto (fun T : ℝ ↦ (-z)⁻¹ * Complex.exp (-z * (T : ℂ)) - (-z)⁻¹)
      atTop (𝓝 (0 - (-z)⁻¹)) := htend.sub tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim hlim2
  simpa using heq

private lemma laplace_deriv_eq {f f' : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf'_cont : Continuous f')
    {M M' : ℝ} (hf_bd : ∀ t, 0 ≤ t → ‖f t‖ ≤ M) (hf'_bd : ∀ t, 0 ≤ t → ‖f' t‖ ≤ M')
    {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)) =
      z * (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f t : ℂ)) - (f 0 : ℂ) := by
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  have hint_f : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (f t : ℂ)) (Ioi 0) :=
    integrableOn_laplace_of_bound hf_cont hf_bd hz
  have hint_f' : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)) (Ioi 0) :=
    integrableOn_laplace_of_bound hf'_cont hf'_bd hz
  have hprod_deriv : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)) * (f u : ℂ))
        ((-z) * (Complex.exp (-z * (t : ℂ)) * (f t : ℂ)) +
          Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ -z * (u : ℂ)) (-z) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
    have h1e : HasDerivAt (fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)))
        (Complex.exp (-z * (t : ℂ)) * (-z)) t := h1.cexp
    have h2 : HasDerivAt (fun u : ℝ ↦ (f u : ℂ)) (f' t : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hderiv t)
    have h3 := h1e.mul h2
    have hring : Complex.exp (-z * (t : ℂ)) * (-z) * (f t : ℂ) +
        Complex.exp (-z * (t : ℂ)) * (f' t : ℂ) =
        (-z) * (Complex.exp (-z * (t : ℂ)) * (f t : ℂ)) +
          Complex.exp (-z * (t : ℂ)) * (f' t : ℂ) := by ring
    rwa [hring] at h3
  have hcont_f : Continuous fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)) * (f u : ℂ) :=
    ((continuous_const.mul Complex.continuous_ofReal).cexp).mul
      (Complex.continuous_ofReal.comp hf_cont)
  have hcont_f' : Continuous fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)) * (f' u : ℂ) :=
    ((continuous_const.mul Complex.continuous_ofReal).cexp).mul
      (Complex.continuous_ofReal.comp hf'_cont)
  have hftc : ∀ T : ℝ,
      (∫ t in (0 : ℝ)..T, Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)) =
        Complex.exp (-z * (T : ℂ)) * (f T : ℂ) - (f 0 : ℂ) +
          z * (∫ t in (0 : ℝ)..T, Complex.exp (-z * (t : ℂ)) * (f t : ℂ)) := by
    intro T
    have hint1 : IntervalIntegrable
        (fun t : ℝ ↦ (-z) * (Complex.exp (-z * (t : ℂ)) * (f t : ℂ))) volume 0 T :=
      (hcont_f.const_mul (-z)).intervalIntegrable 0 T
    have hint2 : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)) volume 0 T :=
      hcont_f'.intervalIntegrable 0 T
    have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := T)
      (fun t _ ↦ hprod_deriv t) (hint1.add hint2)
    change (∫ t in (0 : ℝ)..T,
        (-z) * (Complex.exp (-z * (t : ℂ)) * (f t : ℂ)) +
          Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)) =
      Complex.exp (-z * (T : ℂ)) * (f T : ℂ) -
        Complex.exp (-z * ((0 : ℝ) : ℂ)) * (f 0 : ℂ) at hsum
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hsum
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hsum
    linear_combination hsum
  have hlim_lhs := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_f' tendsto_id
  have hlim_int := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_f tendsto_id
  have hlim_bdry : Tendsto (fun T : ℝ ↦ Complex.exp (-z * (T : ℂ)) * (f T : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun T : ℝ ↦ Real.exp (-z.re * T) * M) atTop (𝓝 0) := by
      have hlin : Tendsto (fun T : ℝ ↦ (-z.re) * T) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hz) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hlin).mul_const M
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [norm_mul, norm_cexp_neg_mul_ofReal, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hf_bd T hT) (Real.exp_pos _).le
  have hlim_rhs : Tendsto (fun T : ℝ ↦
      Complex.exp (-z * (T : ℂ)) * (f T : ℂ) - (f 0 : ℂ) +
        z * (∫ t in (0 : ℝ)..T, Complex.exp (-z * (t : ℂ)) * (f t : ℂ)))
      atTop (𝓝 (0 - (f 0 : ℂ) +
        z * (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f t : ℂ)))) :=
    (hlim_bdry.sub tendsto_const_nhds).add (hlim_int.const_mul z)
  simp_rw [hftc] at hlim_lhs
  have heq := tendsto_nhds_unique hlim_lhs hlim_rhs
  simpa [sub_eq_add_neg, add_comm] using heq

theorem integrableOn_halfLaplaceS {α E Δ σ : ℝ} (hα : 0 ≤ α) (hE : 0 < E)
    {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (halfS (halfLineSol α E Δ σ t) : ℂ)) (Ioi 0) :=
  integrableOn_laplace_of_bound
    ((halfCoordCLM none).continuous.comp (continuous_halfLineSol α E Δ σ))
    (M := 1) (fun _ ht ↦ (norm_halfS_le _).trans (norm_halfLineSol_le_one hα hE ht)) hz

theorem integrableOn_halfLaplaceC {α E Δ σ : ℝ} (hα : 0 ≤ α) (hE : 0 < E) (k : ℕ)
    {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (halfC (halfLineSol α E Δ σ t) k : ℂ))
      (Ioi 0) :=
  integrableOn_laplace_of_bound
    ((halfCoordCLM (some k)).continuous.comp (continuous_halfLineSol α E Δ σ))
    (M := 1) (fun _ ht ↦ (norm_halfC_le _ k).trans (norm_halfLineSol_le_one hα hE ht)) hz

private lemma summable_integral_norm_halfLaplaceC {α E Δ σ : ℝ} (hα : 0 ≤ α) (hE : 0 < E)
    {z : ℂ} (hz : 0 < z.re) :
    Summable fun k : ℕ ↦
      ∫ t in Ioi (0 : ℝ),
        ‖Complex.exp (-z * (t : ℂ)) * (halfC (halfLineSol α E Δ σ t) k : ℂ)‖ := by
  refine summable_of_sum_le
    (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (c := ∫ t in Ioi (0 : ℝ), Real.exp (-z.re * t)) fun s ↦ ?_
  rw [← MeasureTheory.integral_finsetSum s fun k _ ↦ (integrableOn_halfLaplaceC hα hE k hz).norm]
  refine setIntegral_mono_on
    (integrable_finsetSum s fun k _ ↦ (integrableOn_halfLaplaceC hα hE k hz).norm)
    (exp_neg_integrableOn_Ioi 0 hz) measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
  have hterm : ∑ k ∈ s, ‖Complex.exp (-z * (t : ℂ)) * (halfC (halfLineSol α E Δ σ t) k : ℂ)‖ =
      Real.exp (-z.re * t) * ∑ k ∈ s, halfC (halfLineSol α E Δ σ t) k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_mul, norm_cexp_neg_mul_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (halfC_halfLineSol_nonneg hα hE ht0 k)]
  rw [hterm]
  have hsum_le : (∑ k ∈ s, halfC (halfLineSol α E Δ σ t) k) ≤ 1 := by
    calc ∑ k ∈ s, halfC (halfLineSol α E Δ σ t) k
        ≤ ∑' k : ℕ, halfC (halfLineSol α E Δ σ t) k :=
          (summable_halfC _).sum_le_tsum s fun k _ ↦ halfC_halfLineSol_nonneg hα hE ht0 k
      _ ≤ halfS (halfLineSol α E Δ σ t) + ∑' k : ℕ, halfC (halfLineSol α E Δ σ t) k := by
          linarith [halfS_halfLineSol_nonneg (α := α) (Δ := Δ) (σ := σ) hα hE ht0]
      _ = 1 := halfLineSol_totalMass hE t
  simpa using mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le

/-- Summability of the complex Laplace transforms $\{\hat{n}_k(z)\}_{k \ge 0}$ for
$\mathrm{Re}(z) > 0$. -/
theorem summable_halfLaplaceC {α E Δ σ : ℝ} (hα : 0 ≤ α) (hE : 0 < E)
    {z : ℂ} (hz : 0 < z.re) :
    Summable fun k : ℕ ↦ halfLaplaceC α E Δ σ k z := by
  refine Summable.of_norm ?_
  exact (summable_integral_norm_halfLaplaceC hα hE hz).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ norm_integral_le_integral_norm _

private lemma tsum_halfLaplaceC_eq_integral {α E Δ σ : ℝ} (hα : 0 ≤ α) (hE : 0 < E)
    {z : ℂ} (hz : 0 < z.re) :
    (∑' k : ℕ, halfLaplaceC α E Δ σ k z) =
      ∫ t in Ioi (0 : ℝ),
        Complex.exp (-z * (t : ℂ)) * ((∑' k : ℕ, halfC (halfLineSol α E Δ σ t) k : ℝ) : ℂ) := by
  have h := MeasureTheory.integral_tsum_of_summable_integral_norm
    (F := fun k : ℕ ↦ fun t : ℝ ↦
      Complex.exp (-z * (t : ℂ)) * (halfC (halfLineSol α E Δ σ t) k : ℂ))
    (fun k ↦ integrableOn_halfLaplaceC hα hE k hz)
    (summable_integral_norm_halfLaplaceC (Δ := Δ) (σ := σ) hα hE hz)
  refine h.trans (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_)
  have hcsum : HasSum (fun k : ℕ ↦ (halfC (halfLineSol α E Δ σ t) k : ℂ))
      ((∑' k : ℕ, halfC (halfLineSol α E Δ σ t) k : ℝ) : ℂ) :=
    Complex.ofRealCLM.hasSum (summable_halfC _).hasSum
  rw [tsum_mul_left, hcsum.tsum_eq]

/-- Laplace-domain total mass identity: $z (\hat{n}_S(z) + \sum_{k=0}^\infty \hat{n}_k(z)) = 1$
for $\mathrm{Re}(z) > 0$. -/
theorem halfLaplace_mass {α E Δ σ : ℝ} (hα : 0 ≤ α) (hE : 0 < E)
    {z : ℂ} (hz : 0 < z.re) :
    z * (halfLaplaceS α E Δ σ z + ∑' k : ℕ, halfLaplaceC α E Δ σ k z) = 1 := by
  have hz_ne : z ≠ 0 := by intro h; simp [h] at hz
  rw [tsum_halfLaplaceC_eq_integral hα hE hz, halfLaplaceS_def]
  have hint_sum : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
        ((∑' k : ℕ, halfC (halfLineSol α E Δ σ t) k : ℝ) : ℂ)) (Ioi 0) := by
    have hcont_sum : Continuous fun t : ℝ ↦ ∑' k : ℕ, halfC (halfLineSol α E Δ σ t) k := by
      have heq : (fun t : ℝ ↦ ∑' k : ℕ, halfC (halfLineSol α E Δ σ t) k) =
          fun t : ℝ ↦ 1 - halfS (halfLineSol α E Δ σ t) := by
        ext t
        linarith [halfLineSol_totalMass (α := α) (Δ := Δ) (σ := σ) hE t]
      rw [heq]
      exact continuous_const.sub
        ((halfCoordCLM none).continuous.comp (continuous_halfLineSol α E Δ σ))
    refine integrableOn_laplace_of_bound hcont_sum (M := 1) (fun t ht ↦ ?_) hz
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun k ↦ halfC_halfLineSol_nonneg hα hE ht k)]
    linarith [halfLineSol_totalMass (α := α) (Δ := Δ) (σ := σ) hE t,
      halfS_halfLineSol_nonneg (α := α) (Δ := Δ) (σ := σ) hα hE ht]
  rw [← integral_add (integrableOn_halfLaplaceS hα hE hz) hint_sum]
  have hcongr : (∫ t in Ioi (0 : ℝ),
        (Complex.exp (-z * (t : ℂ)) * (halfS (halfLineSol α E Δ σ t) : ℂ) +
          Complex.exp (-z * (t : ℂ)) *
            ((∑' k : ℕ, halfC (halfLineSol α E Δ σ t) k : ℝ) : ℂ))) =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← mul_add, ← Complex.ofReal_add, halfLineSol_totalMass hE t, Complex.ofReal_one, mul_one]
  rw [hcongr, integral_Ioi_cexp_neg_mul hz, mul_inv_cancel₀ hz_ne]

private lemma norm_halfLineOp_halfLineSol_le {α E Δ σ t : ℝ} (hα : 0 ≤ α) (hE : 0 < E)
    (ht : 0 ≤ t) :
    ‖halfLineOp α E Δ σ (halfLineSol α E Δ σ t)‖ ≤ ‖halfLineOp α E Δ σ‖ := by
  calc ‖halfLineOp α E Δ σ (halfLineSol α E Δ σ t)‖
      ≤ ‖halfLineOp α E Δ σ‖ * ‖halfLineSol α E Δ σ t‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖halfLineOp α E Δ σ‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_halfLineSol_le_one hα hE ht) (norm_nonneg _)
    _ = ‖halfLineOp α E Δ σ‖ := mul_one _

/-- First equation of `\eqref{Laplace ODE half line}`:
$\left(z + (1 - e^{-E})^{-1}\right) \hat{n}_S(z) = 1 + e^\sigma \sum_{k=0}^\infty \hat{n}_k(z)$. -/
theorem halfLaplaceS_eq {α E Δ σ : ℝ} (hα : 0 ≤ α) (hE : 0 < E)
    {z : ℂ} (hz : 0 < z.re) :
    (z + ((1 - Real.exp (-E))⁻¹ : ℂ)) * halfLaplaceS α E Δ σ z =
      1 + Complex.exp (σ : ℂ) * ∑' k : ℕ, halfLaplaceC α E Δ σ k z := by
  let f : ℝ → ℝ := fun t ↦ halfS (halfLineSol α E Δ σ t)
  let f' : ℝ → ℝ := fun t ↦ halfS (halfLineOp α E Δ σ (halfLineSol α E Δ σ t))
  have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦
    (halfCoordCLM none).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_halfLineSol α E Δ σ t)
  have hf'_cont : Continuous f' :=
    ((halfCoordCLM none).comp (halfLineOp α E Δ σ)).continuous.comp
      (continuous_halfLineSol α E Δ σ)
  have hlap := laplace_deriv_eq hderiv hf'_cont
    (M := 1) (M' := ‖halfLineOp α E Δ σ‖)
    (fun _ ht ↦ (norm_halfS_le _).trans (norm_halfLineSol_le_one hα hE ht))
    (fun _ ht ↦ (norm_halfS_le _).trans (norm_halfLineOp_halfLineSol_le hα hE ht))
    hz
  have hint_sum : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
        ((∑' k : ℕ, halfC (halfLineSol α E Δ σ t) k : ℝ) : ℂ)) (Ioi 0) := by
    have hcont_sum : Continuous fun t : ℝ ↦ ∑' k : ℕ, halfC (halfLineSol α E Δ σ t) k := by
      have heq : (fun t : ℝ ↦ ∑' k : ℕ, halfC (halfLineSol α E Δ σ t) k) =
          fun t : ℝ ↦ 1 - halfS (halfLineSol α E Δ σ t) := by
        ext t
        linarith [halfLineSol_totalMass (α := α) (Δ := Δ) (σ := σ) hE t]
      rw [heq]
      exact continuous_const.sub
        ((halfCoordCLM none).continuous.comp (continuous_halfLineSol α E Δ σ))
    refine integrableOn_laplace_of_bound hcont_sum (M := 1) (fun t ht ↦ ?_) hz
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun k ↦ halfC_halfLineSol_nonneg hα hE ht k)]
    linarith [halfLineSol_totalMass (α := α) (Δ := Δ) (σ := σ) hE t,
      halfS_halfLineSol_nonneg (α := α) (Δ := Δ) (σ := σ) hα hE ht]
  have hlhs : (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)) =
      -((1 - Real.exp (-E))⁻¹ : ℂ) * halfLaplaceS α E Δ σ z +
        Complex.exp (σ : ℂ) * ∑' k : ℕ, halfLaplaceC α E Δ σ k z := by
    have hcongr : (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)) =
        fun t : ℝ ↦
          (-((1 - Real.exp (-E))⁻¹ : ℂ)) *
            (Complex.exp (-z * (t : ℂ)) * (halfS (halfLineSol α E Δ σ t) : ℂ)) +
          Complex.exp (σ : ℂ) *
            (Complex.exp (-z * (t : ℂ)) *
              ((∑' k : ℕ, halfC (halfLineSol α E Δ σ t) k : ℝ) : ℂ)) := by
      ext t
      dsimp only [f']
      rw [halfS_halfLineOp hE]
      push_cast [Complex.ofReal_exp]
      ring
    rw [hcongr, integral_add ((integrableOn_halfLaplaceS (Δ := Δ) (σ := σ) hα hE hz).const_mul _)
      (hint_sum.const_mul _), integral_const_mul, integral_const_mul,
      ← halfLaplaceS_def, ← tsum_halfLaplaceC_eq_integral hα hE hz]
  have hf0 : (f 0 : ℂ) = 1 := by simp [f]
  change (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)) =
      z * halfLaplaceS α E Δ σ z - (f 0 : ℂ) at hlap
  rw [hlhs, hf0] at hlap
  linear_combination -hlap

/-- Second equation of `\eqref{Laplace ODE half line}`:
$(e^\sigma + z + \alpha e^\Delta) \hat{n}_0(z) = \hat{n}_S(z) + \alpha e^E \hat{n}_1(z)$. -/
theorem halfLaplaceC_zero_eq {α E Δ σ : ℝ} (hα : 0 ≤ α) (hE : 0 < E)
    {z : ℂ} (hz : 0 < z.re) :
    (Complex.exp (σ : ℂ) + z + (α : ℂ) * Complex.exp (Δ : ℂ)) * halfLaplaceC α E Δ σ 0 z =
      halfLaplaceS α E Δ σ z + (α : ℂ) * Complex.exp (E : ℂ) * halfLaplaceC α E Δ σ 1 z := by
  let f : ℝ → ℝ := fun t ↦ halfC (halfLineSol α E Δ σ t) 0
  let f' : ℝ → ℝ := fun t ↦ halfC (halfLineOp α E Δ σ (halfLineSol α E Δ σ t)) 0
  have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦
    (halfCoordCLM (some 0)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_halfLineSol α E Δ σ t)
  have hf'_cont : Continuous f' :=
    ((halfCoordCLM (some 0)).comp (halfLineOp α E Δ σ)).continuous.comp
      (continuous_halfLineSol α E Δ σ)
  have hlap := laplace_deriv_eq hderiv hf'_cont
    (M := 1) (M' := ‖halfLineOp α E Δ σ‖)
    (fun _ ht ↦ (norm_halfC_le _ 0).trans (norm_halfLineSol_le_one hα hE ht))
    (fun _ ht ↦ (norm_halfC_le _ 0).trans (norm_halfLineOp_halfLineSol_le hα hE ht))
    hz
  have hlhs : (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)) =
      halfLaplaceS α E Δ σ z -
        (Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ)) * halfLaplaceC α E Δ σ 0 z +
        (α : ℂ) * Complex.exp (E : ℂ) * halfLaplaceC α E Δ σ 1 z := by
    have hcongr : (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)) =
        fun t : ℝ ↦
          ((Complex.exp (-z * (t : ℂ)) * (halfS (halfLineSol α E Δ σ t) : ℂ)) -
            (Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ)) *
              (Complex.exp (-z * (t : ℂ)) * (halfC (halfLineSol α E Δ σ t) 0 : ℂ))) +
          ((α : ℂ) * Complex.exp (E : ℂ)) *
            (Complex.exp (-z * (t : ℂ)) * (halfC (halfLineSol α E Δ σ t) 1 : ℂ)) := by
      ext t
      dsimp only [f']
      rw [halfC_halfLineOp_zero hE]
      push_cast [Complex.ofReal_exp]
      ring
    have hS := integrableOn_halfLaplaceS (Δ := Δ) (σ := σ) hα hE hz
    have hC0 := (integrableOn_halfLaplaceC (Δ := Δ) (σ := σ) hα hE 0 hz).const_mul
      (Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ))
    have hC1 := (integrableOn_halfLaplaceC (Δ := Δ) (σ := σ) hα hE 1 hz).const_mul
      ((α : ℂ) * Complex.exp (E : ℂ))
    change (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)) = _
    rw [hcongr]
    erw [integral_add (hS.sub hC0) hC1, integral_sub hS hC0]
    rw [integral_const_mul, integral_const_mul, ← halfLaplaceS_def, ← halfLaplaceC_def,
      ← halfLaplaceC_def]
  have hf0 : (f 0 : ℂ) = 0 := by simp [f]
  change (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)) =
      z * halfLaplaceC α E Δ σ 0 z - (f 0 : ℂ) at hlap
  rw [hlhs, hf0] at hlap
  linear_combination -hlap

/-- Third equation of `\eqref{Laplace ODE half line}` for $k \ge 1$:
$(z + e^\sigma + \alpha e^\Delta + \alpha e^E) \hat{n}_{k+1}(z) =
e^{-(k+1) E} \hat{n}_S(z) + \alpha e^E \hat{n}_{k+2}(z) + \alpha e^\Delta \hat{n}_k(z)$. -/
theorem halfLaplaceC_succ_eq {α E Δ σ : ℝ} (hα : 0 ≤ α) (hE : 0 < E) (k : ℕ)
    {z : ℂ} (hz : 0 < z.re) :
    (z + Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ) + (α : ℂ) * Complex.exp (E : ℂ)) *
        halfLaplaceC α E Δ σ (k + 1) z =
      Complex.exp (-((k + 1 : ℕ) : ℂ) * (E : ℂ)) * halfLaplaceS α E Δ σ z +
        (α : ℂ) * Complex.exp (E : ℂ) * halfLaplaceC α E Δ σ (k + 2) z +
        (α : ℂ) * Complex.exp (Δ : ℂ) * halfLaplaceC α E Δ σ k z := by
  let f : ℝ → ℝ := fun t ↦ halfC (halfLineSol α E Δ σ t) (k + 1)
  let f' : ℝ → ℝ := fun t ↦ halfC (halfLineOp α E Δ σ (halfLineSol α E Δ σ t)) (k + 1)
  have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦
    (halfCoordCLM (some (k + 1))).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_halfLineSol α E Δ σ t)
  have hf'_cont : Continuous f' :=
    ((halfCoordCLM (some (k + 1))).comp (halfLineOp α E Δ σ)).continuous.comp
      (continuous_halfLineSol α E Δ σ)
  have hlap := laplace_deriv_eq hderiv hf'_cont
    (M := 1) (M' := ‖halfLineOp α E Δ σ‖)
    (fun _ ht ↦ (norm_halfC_le _ (k + 1)).trans (norm_halfLineSol_le_one hα hE ht))
    (fun _ ht ↦ (norm_halfC_le _ (k + 1)).trans (norm_halfLineOp_halfLineSol_le hα hE ht))
    hz
  have hlhs : (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)) =
      Complex.exp (-((k + 1 : ℕ) : ℂ) * (E : ℂ)) * halfLaplaceS α E Δ σ z -
        (Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (E : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ)) *
          halfLaplaceC α E Δ σ (k + 1) z +
        (α : ℂ) * Complex.exp (E : ℂ) * halfLaplaceC α E Δ σ (k + 2) z +
        (α : ℂ) * Complex.exp (Δ : ℂ) * halfLaplaceC α E Δ σ k z := by
    have hcongr : (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)) =
        fun t : ℝ ↦
          ((Complex.exp (-((k + 1 : ℕ) : ℂ) * (E : ℂ)) *
              (Complex.exp (-z * (t : ℂ)) * (halfS (halfLineSol α E Δ σ t) : ℂ)) -
            (Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (E : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ)) *
              (Complex.exp (-z * (t : ℂ)) * (halfC (halfLineSol α E Δ σ t) (k + 1) : ℂ))) +
          ((α : ℂ) * Complex.exp (E : ℂ)) *
            (Complex.exp (-z * (t : ℂ)) * (halfC (halfLineSol α E Δ σ t) (k + 2) : ℂ))) +
          ((α : ℂ) * Complex.exp (Δ : ℂ)) *
            (Complex.exp (-z * (t : ℂ)) * (halfC (halfLineSol α E Δ σ t) k : ℂ)) := by
      ext t
      dsimp only [f']
      rw [halfC_halfLineOp_succ hE]
      push_cast [Complex.ofReal_exp]
      ring
    have hS := (integrableOn_halfLaplaceS (Δ := Δ) (σ := σ) hα hE hz).const_mul
      (Complex.exp (-((k + 1 : ℕ) : ℂ) * (E : ℂ)))
    have hC1 := (integrableOn_halfLaplaceC (Δ := Δ) (σ := σ) hα hE (k + 1) hz).const_mul
      (Complex.exp (σ : ℂ) + (α : ℂ) * Complex.exp (E : ℂ) + (α : ℂ) * Complex.exp (Δ : ℂ))
    have hC2 := (integrableOn_halfLaplaceC (Δ := Δ) (σ := σ) hα hE (k + 2) hz).const_mul
      ((α : ℂ) * Complex.exp (E : ℂ))
    have hC0 := (integrableOn_halfLaplaceC (Δ := Δ) (σ := σ) hα hE k hz).const_mul
      ((α : ℂ) * Complex.exp (Δ : ℂ))
    change (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)) = _
    rw [hcongr]
    erw [integral_add ((hS.sub hC1).add hC2) hC0, integral_add (hS.sub hC1) hC2,
      integral_sub hS hC1]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      ← halfLaplaceS_def, ← halfLaplaceC_def, ← halfLaplaceC_def, ← halfLaplaceC_def]
  have hf0 : (f 0 : ℂ) = 0 := by simp [f]
  change (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (f' t : ℂ)) =
      z * halfLaplaceC α E Δ σ (k + 1) z - (f 0 : ℂ) at hlap
  rw [hlhs, hf0] at hlap
  linear_combination -hlap

end LaplaceSystem

end Papers.arxiv_2508_19983
