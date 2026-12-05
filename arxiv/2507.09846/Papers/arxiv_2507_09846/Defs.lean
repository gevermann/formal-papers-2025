module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minhak Song, Beomhan Baek, Kwangjun Ahn,
   Chulhee Yun, "Through the River: Understanding the Benefit of Schedule-Free Methods for
   Language Model Training", arXiv:2507.09846 (v4), https://arxiv.org/abs/2507.09846. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Definitions for Schedule-Free Optimization Dynamics

Core definitions and foundational properties for the Schedule-Free (`SF`) optimization framework
of `arXiv:2507.09846v4`, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2507.09846».vanillaWeight`, `Papers.«arxiv-2507.09846».refinedWeight`:
  the standard averaging weight $c_t = 1/t$ and decoupled weight $c_t = (1 - \beta) C / t$.
- `Papers.«arxiv-2507.09846».sfX`, `Papers.«arxiv-2507.09846».sfY`,
  `Papers.«arxiv-2507.09846».sfZ`: the general 1-indexed Schedule-Free iterate sequences
  $(\mathbf{x}_t, \mathbf{y}_t, \mathbf{z}_t)$ with $\mathbf{z}_1 = \mathbf{x}_1$.
- `Papers.«arxiv-2507.09846».sfSeqX`, `Papers.«arxiv-2507.09846».sfSeqY`,
  `Papers.«arxiv-2507.09846».sfSeqZ`: Schedule-Free iterates driven by an arbitrary update
  direction sequence $\Delta_t$.
- `Papers.«arxiv-2507.09846».sfGDX`, `Papers.«arxiv-2507.09846».sfPrecondGDX`,
  `Papers.«arxiv-2507.09846».sfPrecondGDWX`: Schedule-Free gradient descent (`SF-GD`),
  preconditioned gradient descent (`SF-PrecondGD`), and preconditioned gradient descent with
  weight decay (`SF-PrecondGDW`).
- `Papers.«arxiv-2507.09846».quadraticObjective`, `Papers.«arxiv-2507.09846».sharpness`,
  `Papers.«arxiv-2507.09846».preconditionedSharpness`: quadratic objective
  $f(\mathbf{w}) = \frac{1}{2}\mathbf{w}^\top \mathbf{H} \mathbf{w} + \mathbf{g}^\top \mathbf{w}
  + c_0$, Hessian sharpness $\lambda_1(\mathbf{H})$, and preconditioned sharpness
  $\lambda_1(\mathbf{P}^{-1}\mathbf{H})$.
- `Papers.«arxiv-2507.09846».toyRiverValleyObjective`: the two-dimensional river-valley loss
  landscape $f(w^{(1)}, w^{(2)}) = \frac{1}{2}(w^{(1)} w^{(2)} - 1)^2
  + \log(1 + \exp(-w^{(1)}))$.

## Source correspondence

- `main.tex` lines 216–228 (`\label{sec:sf}`, `\label{eq:schefree}`):
  abstract Schedule-Free update and Polyak–Ruppert / primal averaging interpolations.
- `main.tex` lines 308–316 (`\label{sec:toy}`):
  two-dimensional river-valley objective.
- `main.tex` lines 358–370 (`\label{sec:eos}`) and
  `appendix.tex` lines 235–248, 296–299:
  sharpness, preconditioned sharpness, quadratic objective, `SF-GD`, `SF-PrecondGD`, and
  `SF-PrecondGDW`.
- `main.tex` lines 480–486 (`\label{sec:refined}`):
  decoupled averaging schedule $c_t = (1 - \beta) C / t$.
-/

public section

namespace Papers.arxiv_2507_09846

open Matrix Filter Topology
open scoped InnerProductSpace Gradient ContDiff

/-! ### Weight Schedules -/

/-- The standard Schedule-Free averaging weight $c_t = 1 / t$ for $t \in \mathbb{N}$. -/
noncomputable def vanillaWeight (t : ℕ) : ℝ :=
  1 / (t : ℝ)

theorem vanillaWeight_def (t : ℕ) : vanillaWeight t = 1 / (t : ℝ) := by
  rfl

@[simp]
theorem vanillaWeight_zero : vanillaWeight 0 = 0 := by
  simp [vanillaWeight]

@[simp]
theorem vanillaWeight_one : vanillaWeight 1 = 1 := by
  simp [vanillaWeight]

theorem vanillaWeight_pos {t : ℕ} (ht : 1 ≤ t) : 0 < vanillaWeight t := by
  have ht' : (0 : ℝ) < (t : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one ht
  exact one_div_pos.mpr ht'

theorem vanillaWeight_nonneg (t : ℕ) : 0 ≤ vanillaWeight t := by
  rw [vanillaWeight_def]
  positivity

theorem vanillaWeight_le_one (t : ℕ) : vanillaWeight t ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [vanillaWeight_def, div_le_one (by positivity)]
    exact_mod_cast Nat.pos_of_ne_zero ht

theorem one_sub_vanillaWeight_nonneg (t : ℕ) : 0 ≤ 1 - vanillaWeight t :=
  sub_nonneg.mpr (vanillaWeight_le_one t)

/-- The decoupled Schedule-Free averaging weight $c_t = (1 - \beta) C / t$. -/
noncomputable def refinedWeight (β C : ℝ) (t : ℕ) : ℝ :=
  (1 - β) * C / (t : ℝ)

theorem refinedWeight_def (β C : ℝ) (t : ℕ) :
    refinedWeight β C t = (1 - β) * C / (t : ℝ) := by
  rfl

@[simp]
theorem refinedWeight_zero (β C : ℝ) : refinedWeight β C 0 = 0 := by
  simp [refinedWeight]

/-- Setting $C = 1 / (1 - \beta)$ in `refinedWeight` recovers `vanillaWeight` whenever
$\beta \neq 1$. -/
theorem refinedWeight_inv_one_sub {β : ℝ} (hβ : β ≠ 1) (t : ℕ) :
    refinedWeight β (1 / (1 - β)) t = vanillaWeight t := by
  have h1 : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  rw [refinedWeight_def, vanillaWeight_def, mul_one_div_cancel h1]

/-! ### Abstract Schedule-Free Iteration -/

section AbstractSF

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Internal state recursion $(\mathbf{x}_t, \mathbf{z}_t)$ for the 1-indexed Schedule-Free
method initialized at $\mathbf{z}_1 = \mathbf{x}_1$ (with sentinel $\mathbf{x}_0 = \mathbf{x}_1$
so $\mathbf{x}_1 = (1 - c_1)\mathbf{x}_0 + c_1 \mathbf{z}_1$). -/
private def sfState (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) : ℕ → E × E
  | 0 => (x₁, x₁)
  | 1 => (x₁, x₁)
  | t + 2 =>
    let xz := sfState stepDir β γ c x₁ (t + 1)
    let y := (1 - β) • xz.2 + β • xz.1
    let zNext := xz.2 - γ • stepDir (t + 1) y
    let xNext := (1 - c (t + 2)) • xz.1 + c (t + 2) • zNext
    (xNext, zNext)

/-- Averaged iterate sequence $\mathbf{x}_t$ of the general Schedule-Free method with step-direction
operator `stepDir`, interpolation parameter $\beta$, learning rate $\gamma$, averaging weights `c`,
and initial point `x₁`. -/
def sfX (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (t : ℕ) : E :=
  (sfState stepDir β γ c x₁ t).1

/-- Base iterate sequence $\mathbf{z}_t$ of the general Schedule-Free method initialized at
$\mathbf{z}_1 = \mathbf{x}_1$. -/
def sfZ (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (t : ℕ) : E :=
  (sfState stepDir β γ c x₁ t).2

/-- Gradient-evaluation (interpolation) sequence
$\mathbf{y}_t = (1 - \beta)\mathbf{z}_t + \beta \mathbf{x}_t$ of the general Schedule-Free
method. -/
def sfY (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (t : ℕ) : E :=
  (1 - β) • sfZ stepDir β γ c x₁ t + β • sfX stepDir β γ c x₁ t

@[simp]
theorem sfX_zero (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) :
    sfX stepDir β γ c x₁ 0 = x₁ := by
  rfl

@[simp]
theorem sfZ_zero (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) :
    sfZ stepDir β γ c x₁ 0 = x₁ := by
  rfl

@[simp]
theorem sfX_one (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) :
    sfX stepDir β γ c x₁ 1 = x₁ := by
  rfl

@[simp]
theorem sfZ_one (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) :
    sfZ stepDir β γ c x₁ 1 = x₁ := by
  rfl

theorem sfY_def (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (t : ℕ) :
    sfY stepDir β γ c x₁ t =
      (1 - β) • sfZ stepDir β γ c x₁ t + β • sfX stepDir β γ c x₁ t := by
  rfl

@[simp]
theorem sfY_zero (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) :
    sfY stepDir β γ c x₁ 0 = x₁ := by
  rw [sfY_def, sfZ_zero, sfX_zero, ← add_smul, sub_add_cancel, one_smul]

@[simp]
theorem sfY_one (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) :
    sfY stepDir β γ c x₁ 1 = x₁ := by
  rw [sfY_def, sfZ_one, sfX_one, ← add_smul, sub_add_cancel, one_smul]

/-- Update law $\mathbf{z}_{t+1} = \mathbf{z}_t - \gamma \Delta_t$ for every $t \ge 1$. -/
theorem sfZ_succ (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) {t : ℕ} (ht : 1 ≤ t) :
    sfZ stepDir β γ c x₁ (t + 1) =
      sfZ stepDir β γ c x₁ t - γ • stepDir t (sfY stepDir β γ c x₁ t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- Averaging update law $\mathbf{x}_{t+1} = (1 - c_{t+1})\mathbf{x}_t + c_{t+1}\mathbf{z}_{t+1}$
for every $t \ge 1$. -/
theorem sfX_succ (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) {t : ℕ} (ht : 1 ≤ t) :
    sfX stepDir β γ c x₁ (t + 1) =
      (1 - c (t + 1)) • sfX stepDir β γ c x₁ t +
        c (t + 1) • sfZ stepDir β γ c x₁ (t + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- The Schedule-Free averaging recurrence
$\mathbf{x}_t = (1 - c_t)\mathbf{x}_{t-1} + c_t \mathbf{z}_t$ holds for all $t \ge 1$. -/
theorem sfX_eq_recurrence (stepDir : ℕ → E → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E)
    {t : ℕ} (ht : 1 ≤ t) :
    sfX stepDir β γ c x₁ t =
      (1 - c t) • sfX stepDir β γ c x₁ (t - 1) + c t • sfZ stepDir β γ c x₁ t := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · simp [← add_smul]
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
    exact sfX_succ stepDir β γ c x₁ (t := k + 1) (by omega)

/-- Schedule-Free $\mathbf{x}_t$ sequence driven by an explicit update sequence
$\Delta : \mathbb{N} \to E$. -/
def sfSeqX (Δ : ℕ → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (t : ℕ) : E :=
  sfX (fun s _ ↦ Δ s) β γ c x₁ t

/-- Schedule-Free $\mathbf{y}_t$ sequence driven by an explicit update sequence
$\Delta : \mathbb{N} \to E$. -/
def sfSeqY (Δ : ℕ → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (t : ℕ) : E :=
  sfY (fun s _ ↦ Δ s) β γ c x₁ t

/-- Schedule-Free $\mathbf{z}_t$ sequence driven by an explicit update sequence
$\Delta : \mathbb{N} \to E$. -/
def sfSeqZ (Δ : ℕ → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (t : ℕ) : E :=
  sfZ (fun s _ ↦ Δ s) β γ c x₁ t

theorem sfSeqX_def (Δ : ℕ → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (t : ℕ) :
    sfSeqX Δ β γ c x₁ t = sfX (fun s _ ↦ Δ s) β γ c x₁ t := by
  rfl

theorem sfSeqY_def (Δ : ℕ → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (t : ℕ) :
    sfSeqY Δ β γ c x₁ t = sfY (fun s _ ↦ Δ s) β γ c x₁ t := by
  rfl

theorem sfSeqZ_def (Δ : ℕ → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (t : ℕ) :
    sfSeqZ Δ β γ c x₁ t = sfZ (fun s _ ↦ Δ s) β γ c x₁ t := by
  rfl

@[simp]
theorem sfSeqX_one (Δ : ℕ → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) :
    sfSeqX Δ β γ c x₁ 1 = x₁ := by
  rfl

@[simp]
theorem sfSeqY_one (Δ : ℕ → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) :
    sfSeqY Δ β γ c x₁ 1 = x₁ :=
  sfY_one _ β γ c x₁

@[simp]
theorem sfSeqZ_one (Δ : ℕ → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) :
    sfSeqZ Δ β γ c x₁ 1 = x₁ := by
  rfl

theorem sfSeqY_apply (Δ : ℕ → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (t : ℕ) :
    sfSeqY Δ β γ c x₁ t = (1 - β) • sfSeqZ Δ β γ c x₁ t + β • sfSeqX Δ β γ c x₁ t := by
  rfl

theorem sfSeqZ_succ (Δ : ℕ → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) {t : ℕ} (ht : 1 ≤ t) :
    sfSeqZ Δ β γ c x₁ (t + 1) = sfSeqZ Δ β γ c x₁ t - γ • Δ t :=
  sfZ_succ _ β γ c x₁ ht

theorem sfSeqX_succ (Δ : ℕ → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) {t : ℕ} (ht : 1 ≤ t) :
    sfSeqX Δ β γ c x₁ (t + 1) =
      (1 - c (t + 1)) • sfSeqX Δ β γ c x₁ t + c (t + 1) • sfSeqZ Δ β γ c x₁ (t + 1) :=
  sfX_succ _ β γ c x₁ ht

theorem sfSeqX_eq_recurrence (Δ : ℕ → E) (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) {t : ℕ} (ht : 1 ≤ t) :
    sfSeqX Δ β γ c x₁ t =
      (1 - c t) • sfSeqX Δ β γ c x₁ (t - 1) + c t • sfSeqZ Δ β γ c x₁ t :=
  sfX_eq_recurrence _ β γ c x₁ ht

/-! ### Polyak–Ruppert ($\beta = 0$) and Primal Averaging ($\beta = 1$) Interpolations -/

/-- At $\beta = 0$, the evaluation point $\mathbf{y}_t$ coincides with the base iterate
$\mathbf{z}_t$ (Polyak–Ruppert regime). -/
@[simp]
theorem sfY_beta_zero (stepDir : ℕ → E → E) (γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (t : ℕ) :
    sfY stepDir 0 γ c x₁ t = sfZ stepDir 0 γ c x₁ t := by
  simp [sfY_def]

/-- At $\beta = 1$, the evaluation point $\mathbf{y}_t$ coincides with the averaged iterate
$\mathbf{x}_t$ (primal averaging regime). -/
@[simp]
theorem sfY_beta_one (stepDir : ℕ → E → E) (γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (t : ℕ) :
    sfY stepDir 1 γ c x₁ t = sfX stepDir 1 γ c x₁ t := by
  simp [sfY_def]

/-- Under the standard harmonic schedule $c_t = 1/t$, $t \mathbf{x}_t$ equals the cumulative sum
$\sum_{s=1}^t \mathbf{z}_s$ for all $t \ge 1$. -/
theorem nsmul_sfX_vanillaWeight_eq_sum (stepDir : ℕ → E → E) (β γ : ℝ) (x₁ : E)
    {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) • sfX stepDir β γ vanillaWeight x₁ t =
      ∑ s ∈ Finset.Icc 1 t, sfZ stepDir β γ vanillaWeight x₁ s := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [sfX_succ stepDir β γ vanillaWeight x₁ hk, vanillaWeight_def, smul_add, smul_smul,
      smul_smul]
    have hcoeff1 : ((k + 1 : ℕ) : ℝ) * (1 - 1 / ((k + 1 : ℕ) : ℝ)) = (k : ℝ) := by
      push_cast
      field_simp [hk1.ne']
      ring
    have hcoeff2 : ((k + 1 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) = 1 :=
      mul_one_div_cancel hk1.ne'
    rw [hcoeff1, hcoeff2, one_smul, ih, Finset.sum_Icc_succ_top (by omega)]

/-- Under the standard schedule $c_t = 1/t$, $\mathbf{x}_t = \frac{1}{t} \sum_{s=1}^t \mathbf{z}_s$
for every $t \ge 1$. -/
theorem sfX_vanillaWeight_eq_avg (stepDir : ℕ → E → E) (β γ : ℝ) (x₁ : E) {t : ℕ} (ht : 1 ≤ t) :
    sfX stepDir β γ vanillaWeight x₁ t =
      (1 / (t : ℝ)) • ∑ s ∈ Finset.Icc 1 t, sfZ stepDir β γ vanillaWeight x₁ s := by
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  rw [← nsmul_sfX_vanillaWeight_eq_sum stepDir β γ x₁ ht, smul_smul, one_div_mul_cancel ht0,
    one_smul]

/-- Equivariance of Schedule-Free iterates under any $\mathbb{R}$-linear map intertwining the
step-direction operators. -/
theorem LinearMap.map_sfState {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (stepE : ℕ → E → E) (stepF : ℕ → F → F)
    (hintertwine : ∀ s y, L (stepE s y) = stepF s (L y))
    (β γ : ℝ) (c : ℕ → ℝ) (x₁ : E) (t : ℕ) :
    L (sfX stepE β γ c x₁ t) = sfX stepF β γ c (L x₁) t ∧
      L (sfY stepE β γ c x₁ t) = sfY stepF β γ c (L x₁) t ∧
      L (sfZ stepE β γ c x₁ t) = sfZ stepF β γ c (L x₁) t := by
  have hxz : ∀ n, L (sfX stepE β γ c x₁ n) = sfX stepF β γ c (L x₁) n ∧
      L (sfZ stepE β γ c x₁ n) = sfZ stepF β γ c (L x₁) n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rcases m with _ | k
      · simp
      · obtain ⟨hx, hz⟩ := ih
        have hy : L (sfY stepE β γ c x₁ (k + 1)) = sfY stepF β γ c (L x₁) (k + 1) := by
          rw [sfY_def, sfY_def, map_add, map_smul, map_smul, hz, hx]
        have hz_next : L (sfZ stepE β γ c x₁ (k + 2)) = sfZ stepF β γ c (L x₁) (k + 2) := by
          rw [sfZ_succ _ _ _ _ _ (by omega : 1 ≤ k + 1),
            sfZ_succ _ _ _ _ _ (by omega : 1 ≤ k + 1), map_sub, map_smul, hz, hintertwine, hy]
        refine ⟨?_, hz_next⟩
        rw [sfX_succ _ _ _ _ _ (by omega : 1 ≤ k + 1),
          sfX_succ _ _ _ _ _ (by omega : 1 ≤ k + 1), map_add, map_smul, map_smul, hx, hz_next]
  obtain ⟨hx, hz⟩ := hxz t
  refine ⟨hx, ?_, hz⟩
  rw [sfY_def, sfY_def, map_add, map_smul, map_smul, hz, hx]

end AbstractSF

/-! ### Gradient-Based Schedule-Free Optimizers -/

section GradientOptimizers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Averaged iterate sequence $\mathbf{x}_t$ of Schedule-Free Gradient Descent (`SF-GD`) with
$\Delta_t = \nabla f(\mathbf{y}_t)$ and $c_t = 1 / t$. -/
noncomputable def sfGDX (f : E → ℝ) (β γ : ℝ) (x₁ : E) (t : ℕ) : E :=
  sfX (fun _ y ↦ ∇ f y) β γ vanillaWeight x₁ t

/-- Interpolation iterate sequence $\mathbf{y}_t$ of Schedule-Free Gradient Descent (`SF-GD`). -/
noncomputable def sfGDY (f : E → ℝ) (β γ : ℝ) (x₁ : E) (t : ℕ) : E :=
  sfY (fun _ y ↦ ∇ f y) β γ vanillaWeight x₁ t

/-- Base iterate sequence $\mathbf{z}_t$ of Schedule-Free Gradient Descent (`SF-GD`). -/
noncomputable def sfGDZ (f : E → ℝ) (β γ : ℝ) (x₁ : E) (t : ℕ) : E :=
  sfZ (fun _ y ↦ ∇ f y) β γ vanillaWeight x₁ t

theorem sfGDX_def (f : E → ℝ) (β γ : ℝ) (x₁ : E) (t : ℕ) :
    sfGDX f β γ x₁ t = sfX (fun _ y ↦ ∇ f y) β γ vanillaWeight x₁ t := by
  rfl

theorem sfGDY_def (f : E → ℝ) (β γ : ℝ) (x₁ : E) (t : ℕ) :
    sfGDY f β γ x₁ t = sfY (fun _ y ↦ ∇ f y) β γ vanillaWeight x₁ t := by
  rfl

theorem sfGDZ_def (f : E → ℝ) (β γ : ℝ) (x₁ : E) (t : ℕ) :
    sfGDZ f β γ x₁ t = sfZ (fun _ y ↦ ∇ f y) β γ vanillaWeight x₁ t := by
  rfl

@[simp]
theorem sfGDX_one (f : E → ℝ) (β γ : ℝ) (x₁ : E) : sfGDX f β γ x₁ 1 = x₁ := by
  rfl

@[simp]
theorem sfGDY_one (f : E → ℝ) (β γ : ℝ) (x₁ : E) : sfGDY f β γ x₁ 1 = x₁ :=
  sfY_one _ β γ vanillaWeight x₁

@[simp]
theorem sfGDZ_one (f : E → ℝ) (β γ : ℝ) (x₁ : E) : sfGDZ f β γ x₁ 1 = x₁ := by
  rfl

theorem sfGDY_apply (f : E → ℝ) (β γ : ℝ) (x₁ : E) (t : ℕ) :
    sfGDY f β γ x₁ t = (1 - β) • sfGDZ f β γ x₁ t + β • sfGDX f β γ x₁ t := by
  rfl

theorem sfGDZ_succ (f : E → ℝ) (β γ : ℝ) (x₁ : E) {t : ℕ} (ht : 1 ≤ t) :
    sfGDZ f β γ x₁ (t + 1) = sfGDZ f β γ x₁ t - γ • ∇ f (sfGDY f β γ x₁ t) :=
  sfZ_succ _ β γ vanillaWeight x₁ ht

theorem sfGDX_succ (f : E → ℝ) (β γ : ℝ) (x₁ : E) {t : ℕ} (ht : 1 ≤ t) :
    sfGDX f β γ x₁ (t + 1) =
      (1 - vanillaWeight (t + 1)) • sfGDX f β γ x₁ t +
        vanillaWeight (t + 1) • sfGDZ f β γ x₁ (t + 1) :=
  sfX_succ _ β γ vanillaWeight x₁ ht

theorem sfGDX_eq_recurrence (f : E → ℝ) (β γ : ℝ) (x₁ : E) {t : ℕ} (ht : 1 ≤ t) :
    sfGDX f β γ x₁ t =
      (1 - vanillaWeight t) • sfGDX f β γ x₁ (t - 1) + vanillaWeight t • sfGDZ f β γ x₁ t :=
  sfX_eq_recurrence _ β γ vanillaWeight x₁ ht

end GradientOptimizers

/-! ### Euclidean Preconditioned Optimizers, Quadratic Objective, and Sharpness -/

section EuclideanPrecond

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Averaged iterate sequence $\mathbf{x}_t$ of preconditioned Schedule-Free Gradient Descent
(`SF-PrecondGD`) with $\Delta_t = \mathbf{P}^{-1} \nabla f(\mathbf{y}_t)$ and $c_t = 1/t$. -/
noncomputable def sfPrecondGDX (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (β γ : ℝ) (x₁ : EuclideanSpace ℝ ι) (t : ℕ) : EuclideanSpace ℝ ι :=
  sfX (fun _ y ↦ P⁻¹.toEuclideanLin (∇ f y)) β γ vanillaWeight x₁ t

/-- Interpolation iterate sequence $\mathbf{y}_t$ of `SF-PrecondGD`. -/
noncomputable def sfPrecondGDY (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (β γ : ℝ) (x₁ : EuclideanSpace ℝ ι) (t : ℕ) : EuclideanSpace ℝ ι :=
  sfY (fun _ y ↦ P⁻¹.toEuclideanLin (∇ f y)) β γ vanillaWeight x₁ t

/-- Base iterate sequence $\mathbf{z}_t$ of `SF-PrecondGD`. -/
noncomputable def sfPrecondGDZ (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (β γ : ℝ) (x₁ : EuclideanSpace ℝ ι) (t : ℕ) : EuclideanSpace ℝ ι :=
  sfZ (fun _ y ↦ P⁻¹.toEuclideanLin (∇ f y)) β γ vanillaWeight x₁ t

theorem sfPrecondGDX_def (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (β γ : ℝ) (x₁ : EuclideanSpace ℝ ι) (t : ℕ) :
    sfPrecondGDX P f β γ x₁ t =
      sfX (fun _ y ↦ P⁻¹.toEuclideanLin (∇ f y)) β γ vanillaWeight x₁ t := by
  rfl

theorem sfPrecondGDY_def (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (β γ : ℝ) (x₁ : EuclideanSpace ℝ ι) (t : ℕ) :
    sfPrecondGDY P f β γ x₁ t =
      sfY (fun _ y ↦ P⁻¹.toEuclideanLin (∇ f y)) β γ vanillaWeight x₁ t := by
  rfl

theorem sfPrecondGDZ_def (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (β γ : ℝ) (x₁ : EuclideanSpace ℝ ι) (t : ℕ) :
    sfPrecondGDZ P f β γ x₁ t =
      sfZ (fun _ y ↦ P⁻¹.toEuclideanLin (∇ f y)) β γ vanillaWeight x₁ t := by
  rfl

@[simp]
theorem sfPrecondGDX_one (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (β γ : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    sfPrecondGDX P f β γ x₁ 1 = x₁ := by
  rfl

@[simp]
theorem sfPrecondGDY_one (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (β γ : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    sfPrecondGDY P f β γ x₁ 1 = x₁ :=
  sfY_one _ β γ vanillaWeight x₁

@[simp]
theorem sfPrecondGDZ_one (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (β γ : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    sfPrecondGDZ P f β γ x₁ 1 = x₁ := by
  rfl

/-- Averaged iterate sequence $\mathbf{x}_t$ of preconditioned Schedule-Free Gradient Descent with
weight decay (`SF-PrecondGDW`), defined by $\Delta_t = \mathbf{P}^{-1}\nabla f(\mathbf{y}_t)
+ \lambda \mathbf{y}_t$ and $c_t = 1/t$. -/
noncomputable def sfPrecondGDWX (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (lam β γ : ℝ) (x₁ : EuclideanSpace ℝ ι) (t : ℕ) : EuclideanSpace ℝ ι :=
  sfX (fun _ y ↦ P⁻¹.toEuclideanLin (∇ f y) + lam • y) β γ vanillaWeight x₁ t

/-- Interpolation iterate sequence $\mathbf{y}_t$ of `SF-PrecondGDW`. -/
noncomputable def sfPrecondGDWY (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (lam β γ : ℝ) (x₁ : EuclideanSpace ℝ ι) (t : ℕ) : EuclideanSpace ℝ ι :=
  sfY (fun _ y ↦ P⁻¹.toEuclideanLin (∇ f y) + lam • y) β γ vanillaWeight x₁ t

/-- Base iterate sequence $\mathbf{z}_t$ of `SF-PrecondGDW`. -/
noncomputable def sfPrecondGDWZ (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (lam β γ : ℝ) (x₁ : EuclideanSpace ℝ ι) (t : ℕ) : EuclideanSpace ℝ ι :=
  sfZ (fun _ y ↦ P⁻¹.toEuclideanLin (∇ f y) + lam • y) β γ vanillaWeight x₁ t

theorem sfPrecondGDWX_def (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (lam β γ : ℝ) (x₁ : EuclideanSpace ℝ ι) (t : ℕ) :
    sfPrecondGDWX P f lam β γ x₁ t =
      sfX (fun _ y ↦ P⁻¹.toEuclideanLin (∇ f y) + lam • y) β γ vanillaWeight x₁ t := by
  rfl

theorem sfPrecondGDWY_def (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (lam β γ : ℝ) (x₁ : EuclideanSpace ℝ ι) (t : ℕ) :
    sfPrecondGDWY P f lam β γ x₁ t =
      sfY (fun _ y ↦ P⁻¹.toEuclideanLin (∇ f y) + lam • y) β γ vanillaWeight x₁ t := by
  rfl

theorem sfPrecondGDWZ_def (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (lam β γ : ℝ) (x₁ : EuclideanSpace ℝ ι) (t : ℕ) :
    sfPrecondGDWZ P f lam β γ x₁ t =
      sfZ (fun _ y ↦ P⁻¹.toEuclideanLin (∇ f y) + lam • y) β γ vanillaWeight x₁ t := by
  rfl

@[simp]
theorem sfPrecondGDWX_one (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (lam β γ : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    sfPrecondGDWX P f lam β γ x₁ 1 = x₁ := by
  rfl

@[simp]
theorem sfPrecondGDWY_one (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (lam β γ : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    sfPrecondGDWY P f lam β γ x₁ 1 = x₁ :=
  sfY_one _ β γ vanillaWeight x₁

@[simp]
theorem sfPrecondGDWZ_one (P : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (lam β γ : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    sfPrecondGDWZ P f lam β γ x₁ 1 = x₁ := by
  rfl

/-- The quadratic objective $f(\mathbf{w}) = \frac{1}{2}\mathbf{w}^\top \mathbf{H} \mathbf{w}
+ \mathbf{g}^\top \mathbf{w} + c_0$ on $\mathbb{R}^\iota$. -/
noncomputable def quadraticObjective (H : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) (c₀ : ℝ)
    (w : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪w, H.toEuclideanLin w⟫_ℝ + ⟪g, w⟫_ℝ + c₀

theorem quadraticObjective_def (H : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) (c₀ : ℝ) :
    quadraticObjective H g c₀ =
      fun w ↦ (1 / 2 : ℝ) * ⟪w, H.toEuclideanLin w⟫_ℝ + ⟪g, w⟫_ℝ + c₀ := by
  rfl

@[simp]
theorem quadraticObjective_apply (H : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) (c₀ : ℝ)
    (w : EuclideanSpace ℝ ι) :
    quadraticObjective H g c₀ w =
      (1 / 2 : ℝ) * ⟪w, H.toEuclideanLin w⟫_ℝ + ⟪g, w⟫_ℝ + c₀ := by
  rfl

/-- Coordinate dot-product representation $\frac{1}{2} \mathbf{w}^\top (\mathbf{H}\mathbf{w})
+ \mathbf{g}^\top \mathbf{w} + c_0$ of `quadraticObjective`. -/
theorem quadraticObjective_eq_dotProduct (H : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) (c₀ : ℝ)
    (w : EuclideanSpace ℝ ι) :
    quadraticObjective H g c₀ w =
      (1 / 2 : ℝ) * dotProduct w.ofLp (H *ᵥ w.ofLp) + dotProduct g.ofLp w.ofLp + c₀ := by
  have hHw : (H.toEuclideanLin w).ofLp = H *ᵥ w.ofLp := by
    ext i
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, Matrix.mulVec, dotProduct]
  rw [quadraticObjective_apply, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, hHw]
  simp [dotProduct_comm]

/-- For symmetric $\mathbf{H}$, `quadraticObjective H g c₀` has gradient
$\mathbf{H}\mathbf{w} + \mathbf{g}$ at every $\mathbf{w}$. -/
theorem hasGradientAt_quadraticObjective {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (g : EuclideanSpace ℝ ι) (c₀ : ℝ) (w : EuclideanSpace ℝ ι) :
    HasGradientAt (quadraticObjective H g c₀) (H.toEuclideanLin w + g) w := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hT_adj : (toEuclideanCLM (𝕜 := ℝ) H).adjoint = toEuclideanCLM (𝕜 := ℝ) H := by
    rw [Matrix.adjoint_toEuclideanCLM, (Matrix.isHermitian_iff_isSymm.mpr hH).eq]
  have hsym : ∀ u v : EuclideanSpace ℝ ι,
      ⟪u, H.toEuclideanLin v⟫_ℝ = ⟪H.toEuclideanLin u, v⟫_ℝ := by
    intro u v
    rw [← Matrix.toEuclideanCLM_apply, ← ContinuousLinearMap.adjoint_inner_left, hT_adj,
      Matrix.toEuclideanCLM_apply]
  have hdiff : ∀ h : EuclideanSpace ℝ ι,
      quadraticObjective H g c₀ (w + h) - quadraticObjective H g c₀ w -
        ⟪H.toEuclideanLin w + g, h⟫_ℝ = (1 / 2 : ℝ) * ⟪h, toEuclideanCLM (𝕜 := ℝ) H h⟫_ℝ := by
    intro h
    simp only [quadraticObjective_apply, map_add, inner_add_left, inner_add_right,
      Matrix.toEuclideanCLM_apply]
    rw [hsym w h, real_inner_comm (H.toEuclideanLin w) h]
    ring
  rw [show (fun h ↦ quadraticObjective H g c₀ (w + h) - quadraticObjective H g c₀ w -
      ⟪H.toEuclideanLin w + g, h⟫_ℝ) =
      fun h ↦ (1 / 2 : ℝ) * ⟪h, toEuclideanCLM (𝕜 := ℝ) H h⟫_ℝ from funext hdiff]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := ‖toEuclideanCLM (𝕜 := ℝ) H‖ + 1
  have hM : 0 < M := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ι) (div_pos (mul_pos two_pos hε) hM)]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hinner : |⟪h, toEuclideanCLM (𝕜 := ℝ) H h⟫_ℝ| ≤ M * ‖h‖ * ‖h‖ := by
    calc |⟪h, toEuclideanCLM (𝕜 := ℝ) H h⟫_ℝ|
        ≤ ‖h‖ * ‖toEuclideanCLM (𝕜 := ℝ) H h‖ := abs_real_inner_le_norm h _
      _ ≤ ‖h‖ * (‖toEuclideanCLM (𝕜 := ℝ) H‖ * ‖h‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ h) (norm_nonneg h)
      _ ≤ ‖h‖ * (M * ‖h‖) := by
          gcongr
          linarith
      _ = M * ‖h‖ * ‖h‖ := by ring
  have hlt : M * ‖h‖ ≤ 2 * ε := le_of_lt ((lt_div_iff₀' hM).mp hh)
  calc (1 / 2 : ℝ) * |⟪h, toEuclideanCLM (𝕜 := ℝ) H h⟫_ℝ|
      ≤ (1 / 2 : ℝ) * (M * ‖h‖ * ‖h‖) := by gcongr
    _ ≤ (1 / 2 : ℝ) * (2 * ε * ‖h‖) := by gcongr
    _ = ε * ‖h‖ := by ring

/-- Gradient formula $\nabla f(\mathbf{w}) = \mathbf{H}\mathbf{w} + \mathbf{g}$ for symmetric
quadratic objectives. -/
@[simp]
theorem gradient_quadraticObjective {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (g : EuclideanSpace ℝ ι) (c₀ : ℝ) (w : EuclideanSpace ℝ ι) :
    ∇ (quadraticObjective H g c₀) w = H.toEuclideanLin w + g :=
  (hasGradientAt_quadraticObjective hH g c₀ w).gradient

/-- Every quadratic objective is smooth of class $C^\infty$. -/
theorem contDiff_quadraticObjective (H : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) (c₀ : ℝ) :
    ContDiff ℝ ∞ (quadraticObjective H g c₀) := by
  rw [quadraticObjective_def]
  have h1 : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ ι ↦ toEuclideanCLM (𝕜 := ℝ) H w) :=
    (toEuclideanCLM (𝕜 := ℝ) H).contDiff
  have hquad : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ ι ↦ ⟪w, H.toEuclideanLin w⟫_ℝ) := by
    simpa [Matrix.toEuclideanCLM_apply] using contDiff_id.inner ℝ h1
  have hlin : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ ι ↦ ⟪g, w⟫_ℝ) :=
    (innerSL ℝ g).contDiff
  exact ((contDiff_const.mul hquad).add hlin).add contDiff_const

/-- The Hessian operator of a symmetric quadratic objective is everywhere $\mathbf{H}$. -/
@[simp]
theorem hessianOperator_quadraticObjective {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (g : EuclideanSpace ℝ ι) (c₀ : ℝ) (w : EuclideanSpace ℝ ι) :
    TauCeti.hessianOperator (quadraticObjective H g c₀) w = toEuclideanCLM (𝕜 := ℝ) H := by
  rw [← TauCeti.fderiv_gradient]
  have hgrad : ∇ (quadraticObjective H g c₀) =
      fun x ↦ toEuclideanCLM (𝕜 := ℝ) H x + g := by
    ext x i
    simp [gradient_quadraticObjective hH, Matrix.toEuclideanCLM_apply]
  rw [hgrad]
  exact ((toEuclideanCLM (𝕜 := ℝ) H).hasFDerivAt.add_const g).fderiv

/-- Sharpness $\lambda_1(\mathbf{H})$, defined as the supremum of the real spectrum of
$\mathbf{H}$. -/
noncomputable def sharpness (H : Matrix ι ι ℝ) : ℝ :=
  sSup (spectrum ℝ H)

theorem sharpness_def (H : Matrix ι ι ℝ) : sharpness H = sSup (spectrum ℝ H) := by
  rfl

/-- Preconditioned sharpness $\lambda_1(\mathbf{P}^{-1}\mathbf{H})$, defined as the supremum of
the real spectrum of $\mathbf{P}^{-1}\mathbf{H}$. -/
noncomputable def preconditionedSharpness (P H : Matrix ι ι ℝ) : ℝ :=
  sSup (spectrum ℝ (P⁻¹ * H))

theorem preconditionedSharpness_def (P H : Matrix ι ι ℝ) :
    preconditionedSharpness P H = sSup (spectrum ℝ (P⁻¹ * H)) := by
  rfl

@[simp]
theorem preconditionedSharpness_one (H : Matrix ι ι ℝ) :
    preconditionedSharpness (1 : Matrix ι ι ℝ) H = sharpness H := by
  simp [preconditionedSharpness_def, sharpness_def]

end EuclideanPrecond

/-! ### Toy River-Valley Loss Landscape -/

/-- The two-dimensional river-valley objective
$f(w^{(1)}, w^{(2)}) = \frac{1}{2}(w^{(1)} w^{(2)} - 1)^2 + \log(1 + \exp(-w^{(1)}))$ on
$\mathbb{R}^2$. -/
noncomputable def toyRiverValleyObjective (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (w 0 * w 1 - 1) ^ 2 + Real.log (1 + Real.exp (-w 0))

theorem toyRiverValleyObjective_def (w : EuclideanSpace ℝ (Fin 2)) :
    toyRiverValleyObjective w =
      (1 / 2 : ℝ) * (w 0 * w 1 - 1) ^ 2 + Real.log (1 + Real.exp (-w 0)) := by
  rfl

/-- Point $(w_1, w_1^{-1})$ lying along the hyperbola $w^{(1)} w^{(2)} = 1$ forming the river floor
of `toyRiverValleyObjective`. -/
noncomputable def toyRiverPoint (w₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[w₁, w₁⁻¹]

@[simp]
theorem toyRiverPoint_zero (w₁ : ℝ) : toyRiverPoint w₁ 0 = w₁ := by
  rfl

@[simp]
theorem toyRiverPoint_one (w₁ : ℝ) : toyRiverPoint w₁ 1 = w₁⁻¹ := by
  rfl

/-- The toy river-valley objective is smooth ($C^\infty$) on $\mathbb{R}^2$. -/
theorem contDiff_toyRiverValleyObjective : ContDiff ℝ ∞ toyRiverValleyObjective := by
  have hp0 : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hterm1 : ContDiff ℝ ∞
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (w 0 * w 1 - 1) ^ 2) :=
    contDiff_const.mul (((hp0.mul hp1).sub contDiff_const).pow 2)
  have hterm2 : ContDiff ℝ ∞
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 + Real.exp (-w 0))) :=
    (contDiff_const.add hp0.neg.exp).log (fun w ↦ by positivity)
  exact hterm1.add hterm2

/-- `toyRiverValleyObjective` is strictly positive everywhere on $\mathbb{R}^2$. -/
theorem toyRiverValleyObjective_pos (w : EuclideanSpace ℝ (Fin 2)) :
    0 < toyRiverValleyObjective w := by
  rw [toyRiverValleyObjective_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) * (w 0 * w 1 - 1) ^ 2 := by positivity
  have h2 : 0 < Real.log (1 + Real.exp (-w 0)) :=
    Real.log_pos (by linarith [Real.exp_pos (-w 0)])
  linarith

/-- Along the river curve $w^{(1)} w^{(2)} = 1$ ($w_1 \neq 0$), the hill penalty vanishes and the
objective equals $\log(1 + \exp(-w_1))$. -/
theorem toyRiverValleyObjective_riverPoint {w₁ : ℝ} (hw₁ : w₁ ≠ 0) :
    toyRiverValleyObjective (toyRiverPoint w₁) = Real.log (1 + Real.exp (-w₁)) := by
  rw [toyRiverValleyObjective_def, toyRiverPoint_zero, toyRiverPoint_one, mul_inv_cancel₀ hw₁]
  ring

/-- Along the positive branch $w_1 > 0$ of the river floor $w^{(1)} w^{(2)} = 1$, the loss strictly
decreases as $w_1$ increases. -/
theorem strictAntiOn_toyRiverValleyObjective_riverPoint :
    StrictAntiOn (fun w₁ ↦ toyRiverValleyObjective (toyRiverPoint w₁)) (Set.Ioi 0) := by
  intro a ha b hb hab
  rw [Set.mem_Ioi] at ha hb
  dsimp only
  rw [toyRiverValleyObjective_riverPoint ha.ne', toyRiverValleyObjective_riverPoint hb.ne']
  apply Real.log_lt_log (by positivity)
  linarith [Real.exp_lt_exp.mpr (neg_lt_neg hab)]

/-- Along the river floor $w^{(1)} w^{(2)} = 1$, the loss converges to $0$ as $w_1 \to +\infty$. -/
theorem tendsto_toyRiverValleyObjective_riverPoint_atTop :
    Tendsto (fun w₁ ↦ toyRiverValleyObjective (toyRiverPoint w₁)) atTop (𝓝 0) := by
  have hexp : Tendsto (fun w₁ : ℝ ↦ Real.exp (-w₁)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h1 : Tendsto (fun w₁ : ℝ ↦ 1 + Real.exp (-w₁)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hexp
  rw [add_zero] at h1
  have hlog : Tendsto (fun w₁ : ℝ ↦ Real.log (1 + Real.exp (-w₁))) atTop (𝓝 (Real.log 1)) :=
    ((Real.continuousAt_log one_ne_zero).tendsto.comp h1 : _)
  rw [Real.log_one] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w₁ hw₁
  exact (toyRiverValleyObjective_riverPoint hw₁.ne').symm

end Papers.arxiv_2507_09846
