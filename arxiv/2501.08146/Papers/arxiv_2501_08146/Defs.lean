module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushen Huang, Yifan Sun, "Proximal Flow
   Inspired Multi-Step Methods", arXiv:2501.08146v1, https://arxiv.org/abs/2501.08146v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Shared Multi-Step Proximal Operators, BDF Weights, and Benchmark Objectives

Core paper-wide definitions and basic API shared across the formalization of Yushen Huang and
Yifan Sun, *Proximal Flow Inspired Multi-Step Methods* (`arXiv:2501.08146v1`), in Lean under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `proxOp`, `proxOp_def`: the exact proximal operator `\mathrm{prox}_{\beta F}(x)` via
  `TauCeti.proximalMap`.
- `bdfMixWindow`, `multistepMix`: multi-step affine history-mixing operators
  `\tilde{x}^{(k)} = \sum_{i=1}^\tau \xi_i x^{(k - \tau + i)}`.
- `bdf1StepScale`–`bdf4StepScale`, `bdf1Weights`–`bdf4Weights`, `sum_bdf1Weights`–`sum_bdf4Weights`:
  Backward Differentiation Formula (BDF) step-size scales and history weights of orders `1`–`4`.
- `IsApproxProxContractive`, `IsExactMultiStepPPM`, `IsInexactMultiStepPPM`: exact and
  `\gamma`-contractive approximate multi-step proximal point recurrences.
- `l1Norm`, `convexOn_l1Norm`, `lspLoss`: shared `\ell_1` norm and nonconvex log-sum penalty
  (LSP) objective on `EuclideanSpace ℝ (Fin n)`.
- `vec1`, `vec1_apply`, `norm_vec1`: shared 1-dimensional Euclidean point constructor and norm API.

## Source correspondence

- `dynsystem.tex` (Sections 2.2, 2.5):
  `proxOp`, `l1Norm`, `lspLoss`.
- `bdf_system.tex` (Section 3, Table 1):
  `bdfMixWindow`, `multistepMix`, `bdf1StepScale`–`bdf4Weights`.
- `quadratic.tex` (Section 4.1) &
  `theoretical.tex` (Section 5):
  `IsApproxProxContractive`, `IsExactMultiStepPPM`, `IsInexactMultiStepPPM`.
- **Source discrepancies**: None in this shared definitions module (see leaf modules and
  `README.md#formalization-notes`).
-/

public section
noncomputable section

open Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2501_08146

/-! ### Exact Proximal Operator -/

/-- Exact proximal operator `\mathrm{prox}_{\beta F}(x)` minimizing
`F(z) + \|x - z\|^2 / (2\beta)` via `TauCeti.proximalMap`. -/
@[expose] def proxOp {E : Type*} [NormedAddCommGroup E] (F : E → ℝ) (β : ℝ) (x : E) : E :=
  TauCeti.proximalMap (fun z ↦ (F z : EReal)) (Real.toNNReal β) x

/-- Definitional unfolding of `proxOp`. -/
theorem proxOp_def {E : Type*} [NormedAddCommGroup E] (F : E → ℝ) (β : ℝ) (x : E) :
    proxOp F β x = TauCeti.proximalMap (fun z ↦ (F z : EReal)) (Real.toNNReal β) x := rfl

/-! ### Multi-Step History Mixing and BDF Weights (Orders 1–4) -/

/-- Multi-step linear combination of a window of `τ` iterates with weights `ξ`. -/
@[expose] def bdfMixWindow {E : Type*} [AddCommMonoid E] [Module ℝ E] {τ : ℕ}
    (ξ : Fin τ → ℝ) (w : Fin τ → E) : E :=
  ∑ i : Fin τ, ξ i • w i

/-- Coordinate expansion of `bdfMixWindow`. -/
@[simp, grind =] theorem bdfMixWindow_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] {τ : ℕ}
    (ξ : Fin τ → ℝ) (w : Fin τ → E) :
    bdfMixWindow ξ w = ∑ i : Fin τ, ξ i • w i := rfl

/-- A normalized multi-step window (`∑ i, ξ i = 1`) preserves constant vectors. -/
theorem bdfMixWindow_const {E : Type*} [AddCommGroup E] [Module ℝ E] {τ : ℕ}
    {ξ : Fin τ → ℝ} (hξ : ∑ i : Fin τ, ξ i = 1) (c : E) :
    bdfMixWindow ξ (fun _ ↦ c) = c := by
  simp only [bdfMixWindow_apply, ← Finset.sum_smul, hξ, one_smul]

/-- Extrapolated `τ`-step history combination
`\tilde{x}^{(k)} = \sum_{i=0}^{\tau - 1} \xi_i x^{(k + 1 - \tau + i)}`. -/
@[expose] def multistepMix {E : Type*} [AddCommMonoid E] [Module ℝ E] {τ : ℕ}
    (ξ : Fin τ → ℝ) (x : ℕ → E) (k : ℕ) : E :=
  ∑ i : Fin τ, ξ i • x (k + 1 - τ + i.1)

/-- Definitional unfolding of `multistepMix`. -/
theorem multistepMix_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {τ : ℕ}
    (ξ : Fin τ → ℝ) (x : ℕ → E) (k : ℕ) :
    multistepMix ξ x k = ∑ i : Fin τ, ξ i • x (k + 1 - τ + i.1) := rfl

/-- Rewrites `multistepMix` at index `k` in terms of `bdfMixWindow`. -/
theorem multistepMix_eq_bdfMixWindow {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {τ : ℕ} (ξ : Fin τ → ℝ) (x : ℕ → E) (k : ℕ) :
    multistepMix ξ x k = bdfMixWindow ξ (fun i ↦ x (k + 1 - τ + i.1)) := rfl

/-- Single-step mixing with weight `![1]` returns `x k`. -/
@[simp, grind =] theorem multistepMix_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : ℕ → E) (k : ℕ) : multistepMix (![1] : Fin 1 → ℝ) x k = x k := by
  simp [multistepMix_def]

/-- Shifted window identity for `multistepMix` at index `k + τ`. -/
theorem multistepMix_add {E : Type*} [AddCommMonoid E] [Module ℝ E] {τ : ℕ}
    (ξ : Fin τ → ℝ) (x : ℕ → E) (k : ℕ) :
    multistepMix ξ x (k + τ) = bdfMixWindow ξ (fun i ↦ x (k + 1 + i.1)) :=
  Finset.sum_congr rfl fun i _ ↦ by rw [show k + τ + 1 - τ + i.1 = k + 1 + i.1 by omega]

/-- Step-size normalization constant `1` for BDF1. -/
def bdf1StepScale : ℝ := 1

/-- Definitional unfolding of `bdf1StepScale`. -/
theorem bdf1StepScale_def : bdf1StepScale = 1 := by rfl

/-- History-mixing weights `![1]` for BDF1. -/
def bdf1Weights : Fin 1 → ℝ := ![1]

/-- Definitional unfolding of `bdf1Weights`. -/
theorem bdf1Weights_def : bdf1Weights = ![1] := by rfl

/-- Step-size normalization constant `2 / 3` for BDF2. -/
def bdf2StepScale : ℝ := 2 / 3

/-- Definitional unfolding of `bdf2StepScale`. -/
theorem bdf2StepScale_def : bdf2StepScale = 2 / 3 := by rfl

/-- History-mixing weights `![-1 / 3, 4 / 3]` for BDF2. -/
def bdf2Weights : Fin 2 → ℝ := ![-1 / 3, 4 / 3]

/-- Definitional unfolding of `bdf2Weights`. -/
theorem bdf2Weights_def : bdf2Weights = ![-1 / 3, 4 / 3] := by rfl

/-- Step-size normalization constant `6 / 11` for BDF3. -/
def bdf3StepScale : ℝ := 6 / 11

/-- Definitional unfolding of `bdf3StepScale`. -/
theorem bdf3StepScale_def : bdf3StepScale = 6 / 11 := by rfl

/-- History-mixing weights `![2 / 11, -9 / 11, 18 / 11]` for BDF3. -/
def bdf3Weights : Fin 3 → ℝ := ![2 / 11, -9 / 11, 18 / 11]

/-- Definitional unfolding of `bdf3Weights`. -/
theorem bdf3Weights_def : bdf3Weights = ![2 / 11, -9 / 11, 18 / 11] := by rfl

/-- Step-size normalization constant `12 / 25` for BDF4. -/
def bdf4StepScale : ℝ := 12 / 25

/-- Definitional unfolding of `bdf4StepScale`. -/
theorem bdf4StepScale_def : bdf4StepScale = 12 / 25 := by rfl

/-- History-mixing weights `![-3 / 25, 16 / 25, -36 / 25, 48 / 25]` for BDF4. -/
def bdf4Weights : Fin 4 → ℝ := ![-3 / 25, 16 / 25, -36 / 25, 48 / 25]

/-- Definitional unfolding of `bdf4Weights`. -/
theorem bdf4Weights_def : bdf4Weights = ![-3 / 25, 16 / 25, -36 / 25, 48 / 25] := by rfl

/-- Sum of BDF1 weights equals `1`. -/
theorem sum_bdf1Weights : ∑ i : Fin 1, bdf1Weights i = 1 := by
  simp [bdf1Weights]

/-- Sum of BDF2 weights equals `1`. -/
theorem sum_bdf2Weights : ∑ i : Fin 2, bdf2Weights i = 1 := by
  simp [bdf2Weights]; norm_num

/-- Sum of BDF3 weights equals `1`. -/
@[simp] theorem sum_bdf3Weights : ∑ i : Fin 3, bdf3Weights i = 1 := by
  simp [bdf3Weights, Fin.sum_univ_three]; norm_num

/-- Sum of BDF4 weights equals `1`. -/
@[simp] theorem sum_bdf4Weights : ∑ i : Fin 4, bdf4Weights i = 1 := by
  simp [bdf4Weights, Fin.sum_univ_four]; norm_num

/-! ### Exact and `γ`-Contractive Approximate Multi-Step Proximal Point Recurrences -/

/-- Single-step `γ`-contractive approximate proximal condition relative to exact `proxOp`:
`‖xNext - proxOp F β xTilde‖ ≤ γ * ‖xTilde - proxOp F β xTilde‖`. -/
def IsApproxProxContractive {E : Type*} [NormedAddCommGroup E] (F : E → ℝ) (β γ : ℝ)
    (xTilde xNext : E) : Prop :=
  ‖xNext - proxOp F β xTilde‖ ≤ γ * ‖xTilde - proxOp F β xTilde‖

/-- Logical characterization of `IsApproxProxContractive`. -/
@[simp, grind =] theorem isApproxProxContractive_iff {E : Type*} [NormedAddCommGroup E]
    {F : E → ℝ} {β γ : ℝ} {xTilde xNext : E} :
    IsApproxProxContractive F β γ xTilde xNext ↔
      ‖xNext - proxOp F β xTilde‖ ≤ γ * ‖xTilde - proxOp F β xTilde‖ := by rfl

/-- Exact `τ`-step proximal point recurrence: `x (k + 1) = proxOp F β (multistepMix ξ x k)`
for all `k ≥ τ - 1`. -/
def IsExactMultiStepPPM {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (F : E → ℝ) (β : ℝ) {τ : ℕ} (ξ : Fin τ → ℝ) (x : ℕ → E) : Prop :=
  ∀ k : ℕ, τ - 1 ≤ k → x (k + 1) = proxOp F β (multistepMix ξ x k)

/-- Logical characterization of `IsExactMultiStepPPM`. -/
@[simp, grind =] theorem isExactMultiStepPPM_iff {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (F : E → ℝ) (β : ℝ) {τ : ℕ} (ξ : Fin τ → ℝ) (x : ℕ → E) :
    IsExactMultiStepPPM F β ξ x ↔
      ∀ k, τ - 1 ≤ k → x (k + 1) = proxOp F β (multistepMix ξ x k) := by rfl

/-- Inexact `τ`-step proximal point recurrence satisfying `IsApproxProxContractive` along
`multistepMix ξ x k` for all `k ≥ τ - 1`. -/
def IsInexactMultiStepPPM {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (F : E → ℝ) (β γ : ℝ) {τ : ℕ} (ξ : Fin τ → ℝ) (x : ℕ → E) : Prop :=
  ∀ k : ℕ, τ - 1 ≤ k → IsApproxProxContractive F β γ (multistepMix ξ x k) (x (k + 1))

/-- Logical characterization of `IsInexactMultiStepPPM`. -/
@[simp, grind =] theorem isInexactMultiStepPPM_iff {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (F : E → ℝ) (β γ : ℝ) {τ : ℕ} (ξ : Fin τ → ℝ) (x : ℕ → E) :
    IsInexactMultiStepPPM F β γ ξ x ↔
      ∀ k, τ - 1 ≤ k → IsApproxProxContractive F β γ (multistepMix ξ x k) (x (k + 1)) := by rfl

/-- Every exact multi-step proximal point sequence is `γ`-contractive for every `γ ≥ 0`. -/
theorem IsExactMultiStepPPM.isInexactMultiStepPPM {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {F : E → ℝ} {β γ : ℝ} {τ : ℕ} {ξ : Fin τ → ℝ} {x : ℕ → E}
    (hx : IsExactMultiStepPPM F β ξ x) (hγ : 0 ≤ γ) : IsInexactMultiStepPPM F β γ ξ x :=
  fun k hk ↦ by
    rw [isApproxProxContractive_iff, hx k hk, sub_self, norm_zero]
    exact mul_nonneg hγ (norm_nonneg _)

/-! ### Shared Sparsity Penalties -/

/-- The `\ell_1` norm `\|x\|_1 = \sum_i |x_i|` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def l1Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, |x i|

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l1Norm x = ∑ i : Fin n, |x i| := rfl

/-- `l1Norm` is globally convex on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_l1Norm {n : ℕ} : ConvexOn ℝ Set.univ (l1Norm : EuclideanSpace ℝ (Fin n) → ℝ) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simp only [l1Norm_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])⟩

/-- The nonconvex log-sum penalty (LSP) objective `F(x) = \sum_i \log(1 + |x_i| / \theta)`. -/
@[expose] def lspLoss {n : ℕ} (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, Real.log (1 + |x i| / θ)

/-- Definitional unfolding of `lspLoss`. -/
theorem lspLoss_def {n : ℕ} (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lspLoss θ x = ∑ i : Fin n, Real.log (1 + |x i| / θ) := rfl

/-! ### Shared 1-Dimensional Euclidean Embedding -/

/-- Standard 1-dimensional Euclidean point `(t) ∈ EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def vec1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![t]

/-- Definitional unfolding of `vec1`. -/
theorem vec1_def (t : ℝ) : vec1 t = (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![t] := rfl

/-- Coordinate evaluation of `vec1`. -/
@[simp, grind =] theorem vec1_apply (t : ℝ) (i : Fin 1) : vec1 t i = t := by
  fin_cases i; rfl

/-- Euclidean norm of `vec1 t`. -/
@[simp, grind =] theorem norm_vec1 (t : ℝ) : ‖vec1 t‖ = |t| := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [vec1_apply, Real.sqrt_sq_eq_abs]

/-- Addition law on `vec1`. -/
theorem vec1_add (a b : ℝ) : vec1 a + vec1 b = vec1 (a + b) := by
  ext i; fin_cases i; simp [vec1_apply]

/-- Subtraction law on `vec1`. -/
theorem vec1_sub (a b : ℝ) : vec1 a - vec1 b = vec1 (a - b) := by
  ext i; fin_cases i; simp [vec1_apply]

/-- Scalar multiplication law on `vec1`. -/
theorem vec1_smul (c a : ℝ) : c • vec1 a = vec1 (c * a) := by
  ext i; fin_cases i; simp [vec1_apply]

end Papers.arxiv_2501_08146
