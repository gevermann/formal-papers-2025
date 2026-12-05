module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Jalal Fadili, Vyacheslav
   Kungurtsev, "Inexact and Stochastic Gradient Optimization Algorithms with Inertia and Hessian
   Driven Damping", arXiv:2509.19561, https://arxiv.org/abs/2509.19561. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Standing Objective Assumptions, I-IGAHD Recurrence, and Deterministic Lyapunov Energy

Foundational definitions and algebraic coefficient identities for the Inexact Inertial Gradient
Algorithm with Hessian Driven Damping (I-IGAHD) on real inner product spaces, built on canonical
`Mathlib` and `TauCeti` smoothness infrastructure under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.19561».argminSet`, `Papers.«arxiv-2509.19561».ConvexSmoothProblem`:
  global minimizer set and standing convex `L`-smooth assumptions.
* `Papers.«arxiv-2509.19561».alphaCoeff`, `Papers.«arxiv-2509.19561».timeScale`:
  momentum coefficient and Nesterov time-scale sequence with algebraic identities.
* `Papers.«arxiv-2509.19561».IsInexactIGAHD`, `Papers.«arxiv-2509.19561».DetErrorSummable`:
  I-IGAHD recurrence predicate and weighted error summability hypothesis.
* `Papers.«arxiv-2509.19561».perturbedObj`, `Papers.«arxiv-2509.19561».detLyapVec`,
  `Papers.«arxiv-2509.19561».detCombinedErr`, `Papers.«arxiv-2509.19561».detPartialEnergy`,
  `Papers.«arxiv-2509.19561».detEnergy`:
  perturbed objective, Lyapunov velocity/error vectors, partial energy, and full Lyapunov energy.
* `Papers.«arxiv-2509.19561».trivialQuadInexactIGAHD`:
  joint satisfiability witness on `ℝ` for `f x = x ^ 2 / 2`.
-/

public noncomputable section

namespace Papers.arxiv_2509_19561

open Set
open scoped InnerProductSpace

/-! ### Standing Objective Assumptions -/

section StandingObjective
variable {H : Type*}

/-- Global minimizer set of a real-valued objective `f` on `H`. -/
abbrev argminSet (f : H → ℝ) : Set H := {x : H | IsMinOn f Set.univ x}
/-- Defining formula for `argminSet`. -/
theorem argminSet_def (f : H → ℝ) : argminSet f = {x : H | IsMinOn f Set.univ x} := by rfl
/-- Characterization of membership in `argminSet f` via `IsMinOn`. -/
theorem mem_argminSet_iff {f : H → ℝ} {x : H} :
    x ∈ argminSet f ↔ IsMinOn f Set.univ x := by exact Iff.rfl
/-- Characterization of membership in `argminSet f` as a universal lower bound. -/
theorem mem_argminSet_iff_forall_le {f : H → ℝ} {x : H} :
    x ∈ argminSet f ↔ ∀ y : H, f x ≤ f y := by simp [argminSet, isMinOn_iff]

/-- All global minimizers of `f` attain the same objective value. -/
theorem f_val_eq_of_mem_argminSet {f : H → ℝ} {x y : H}
    (hx : x ∈ argminSet f) (hy : y ∈ argminSet f) : f x = f y :=
  le_antisymm (mem_argminSet_iff_forall_le.1 hx y) (mem_argminSet_iff_forall_le.1 hy x)

/-- Objective suboptimality `f x - f xStar` relative to any global minimizer is nonnegative. -/
theorem sub_nonneg_of_mem_argminSet {f : H → ℝ} {xStar : H}
    (hxStar : xStar ∈ argminSet f) (x : H) : 0 ≤ f x - f xStar :=
  sub_nonneg.2 (mem_argminSet_iff_forall_le.1 hxStar x)

private lemma argminSet_eq_sublevel {f : H → ℝ} {xStar : H} (hxStar : xStar ∈ argminSet f) :
    argminSet f = {x : H | f x ≤ f xStar} := by
  ext x; rw [mem_argminSet_iff_forall_le, mem_ofPred_eq]
  exact ⟨fun h ↦ h xStar, fun h y ↦ h.trans (mem_argminSet_iff_forall_le.1 hxStar y)⟩

end StandingObjective

section ConvexSmooth
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Standing objective assumptions: `f` is convex on `H`, has `L`-Lipschitz gradient `gradf`,
and admits at least one global minimizer. -/
def ConvexSmoothProblem (f : H → ℝ) (gradf : H → H) (L : ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f gradf ∧ (argminSet f).Nonempty
/-- Defining condition for `ConvexSmoothProblem`. -/
theorem convexSmoothProblem_def (f : H → ℝ) (gradf : H → H) (L : ℝ) :
    ConvexSmoothProblem f gradf L = (ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad L f gradf ∧ (argminSet f).Nonempty) := by rfl
/-- Characterization of `ConvexSmoothProblem`. -/
@[simp, grind =]
theorem convexSmoothProblem_iff {f : H → ℝ} {gradf : H → H} {L : ℝ} :
    ConvexSmoothProblem f gradf L ↔ ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad L f gradf ∧ (argminSet f).Nonempty := by exact Iff.rfl

namespace ConvexSmoothProblem
/-- Extract global convexity of the objective `f`. -/
theorem convexOn {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (h : ConvexSmoothProblem f gradf L) : ConvexOn ℝ Set.univ f := h.1
/-- Extract `L`-smoothness of `(f, gradf)`. -/
theorem hasLipschitzGrad {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (h : ConvexSmoothProblem f gradf L) : TauCeti.HasLipschitzGrad L f gradf := h.2.1
/-- Extract nonemptiness of the global minimizer set `argminSet f`. -/
theorem nonempty_argminSet {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (h : ConvexSmoothProblem f gradf L) : (argminSet f).Nonempty := h.2.2

/-- The global minimizer set of a `ConvexSmoothProblem` is closed. -/
theorem isClosed_argminSet {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (h : ConvexSmoothProblem f gradf L) : IsClosed (argminSet f) := by
  obtain ⟨xStar, hxStar⟩ := h.nonempty_argminSet
  rw [argminSet_eq_sublevel hxStar]
  exact isClosed_le h.hasLipschitzGrad.continuous continuous_const

/-- The global minimizer set of a `ConvexSmoothProblem` is convex. -/
theorem convex_argminSet {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (h : ConvexSmoothProblem f gradf L) : Convex ℝ (argminSet f) := by
  obtain ⟨xStar, hxStar⟩ := h.nonempty_argminSet
  have hsub : argminSet f = {x ∈ Set.univ | f x ≤ f xStar} := by
    rw [argminSet_eq_sublevel hxStar]; simp
  rw [hsub]; exact h.convexOn.convex_le (f xStar)

/-- First-order stationarity at any global minimizer of a `ConvexSmoothProblem`. -/
theorem gradf_eq_zero_of_mem_argminSet {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (h : ConvexSmoothProblem f gradf L) {xStar : H} (hxStar : xStar ∈ argminSet f) :
    gradf xStar = 0 := h.hasLipschitzGrad.grad_eq_zero_of_isMin hxStar

end ConvexSmoothProblem
end ConvexSmooth

/-! ### Algorithm Sequences and Coefficients -/

section AlgorithmSequences

/-- Momentum / inertial extrapolation coefficient `α_k = 1 - α / k` for `k ≥ 1`, `α_0 = 0`. -/
def alphaCoeff (α : ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else 1 - α / (k : ℝ)
/-- Defining formula for `alphaCoeff`. -/
theorem alphaCoeff_def (α : ℝ) (k : ℕ) :
    alphaCoeff α k = if k = 0 then 0 else 1 - α / (k : ℝ) := by rfl
/-- Base value `alphaCoeff α 0 = 0`. -/
@[simp, grind =] theorem alphaCoeff_zero (α : ℝ) : alphaCoeff α 0 = 0 := by simp [alphaCoeff_def]
/-- Positive-index formula `alphaCoeff α k = 1 - α / k` for `1 ≤ k`. -/
@[simp] theorem alphaCoeff_of_pos (α : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    alphaCoeff α k = 1 - α / (k : ℝ) := by rw [alphaCoeff_def, ite_eq_right (by omega)]

/-- `alphaCoeff α k` is nonnegative whenever `α ≤ k`. -/
theorem alphaCoeff_nonneg_of_le {α : ℝ} {k : ℕ} (h : α ≤ (k : ℝ)) : 0 ≤ alphaCoeff α k := by
  by_cases hk : k = 0
  · simp [hk]
  · have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk
    rw [alphaCoeff_of_pos α hkpos, sub_nonneg, div_le_one (Nat.cast_pos.2 hkpos)]
    exact h

/-- For `0 ≤ α`, `alphaCoeff α k ≤ 1` for all `k`. -/
theorem alphaCoeff_le_one {α : ℝ} (hα : 0 ≤ α) (k : ℕ) : alphaCoeff α k ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [alphaCoeff_of_pos α (Nat.pos_of_ne_zero hk)]; linarith [div_nonneg hα (Nat.cast_nonneg k)]

/-- Nesterov time-scale sequence `t_k = (k - 1) / (α - 1)` for `k ≥ 1`, with `t_0 = 0`. -/
def timeScale (α : ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else ((k : ℝ) - 1) / (α - 1)
/-- Defining formula for `timeScale`. -/
theorem timeScale_def (α : ℝ) (k : ℕ) :
    timeScale α k = if k = 0 then 0 else ((k : ℝ) - 1) / (α - 1) := by rfl
/-- Base value `timeScale α 0 = 0`. -/
@[simp, grind =] theorem timeScale_zero (α : ℝ) : timeScale α 0 = 0 := by simp [timeScale_def]
/-- Initial active value `timeScale α 1 = 0`. -/
theorem timeScale_one (α : ℝ) : timeScale α 1 = 0 := by simp [timeScale_def]
/-- Shifted formula `timeScale α (k + 1) = k / (α - 1)` for all `k : ℕ`. -/
@[simp, grind =]
theorem timeScale_succ (α : ℝ) (k : ℕ) : timeScale α (k + 1) = (k : ℝ) / (α - 1) := by
  rw [timeScale_def, ite_eq_right (Nat.succ_ne_zero k)]; push_cast; ring
/-- Positive-index formula `timeScale α k = (k - 1) / (α - 1)` for `1 ≤ k`. -/
theorem timeScale_of_pos (α : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    timeScale α k = ((k : ℝ) - 1) / (α - 1) := by rw [timeScale_def, ite_eq_right (by omega)]

/-- For `1 < α`, `timeScale α k` is nonnegative for every `k : ℕ`. -/
theorem timeScale_nonneg {α : ℝ} (hα : 1 < α) (k : ℕ) : 0 ≤ timeScale α k := by
  cases k with
  | zero => simp
  | succ m => rw [timeScale_succ]; exact div_nonneg (Nat.cast_nonneg m) (sub_pos.2 hα).le

/-- For `1 < α`, `timeScale α` is monotone on `ℕ`. -/
theorem timeScale_mono {α : ℝ} (hα : 1 < α) : Monotone (timeScale α) := by
  intro m n hmn
  by_cases hm : m = 0
  · subst hm; simpa using timeScale_nonneg hα n
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    rw [timeScale_of_pos α hm1, timeScale_of_pos α (hm1.trans hmn)]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (Nat.cast_le.2 hmn) 1) (sub_pos.2 hα).le

/-- Fundamental Lyapunov time-scale inequality `t_{k+1}^2 - t_{k+1} - t_k^2 ≤ 0` for `α ≥ 3`
and `1 ≤ k`. -/
theorem timeScale_sq_sub_le {α : ℝ} (hα : 3 ≤ α) {k : ℕ} (hk : 1 ≤ k) :
    timeScale α (k + 1) ^ 2 - timeScale α (k + 1) - timeScale α k ^ 2 ≤ 0 := by
  have hd : 0 < α - 1 := by linarith
  rw [timeScale_succ, timeScale_of_pos α hk, show ((k : ℝ) / (α - 1)) ^ 2 - (k : ℝ) / (α - 1) -
      (((k : ℝ) - 1) / (α - 1)) ^ 2 = ((3 - α) * (k : ℝ) - 1) / (α - 1) ^ 2 by
    field_simp [hd.ne']; ring]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-- Strict-supercritical (`α > 3`) linear lower bound on `t_k^2 - t_{k+1}^2 + t_{k+1}` for
`1 ≤ k`. -/
theorem timeScale_sq_sub_ge_linear {α : ℝ} (hα : 3 < α) {k : ℕ} (hk : 1 ≤ k) :
    (α - 3) / (α - 1) ^ 2 * (k : ℝ) ≤
      timeScale α k ^ 2 - timeScale α (k + 1) ^ 2 + timeScale α (k + 1) := by
  have hd : 0 < α - 1 := by linarith
  rw [timeScale_succ, timeScale_of_pos α hk, show (((k : ℝ) - 1) / (α - 1)) ^ 2 -
      ((k : ℝ) / (α - 1)) ^ 2 + (k : ℝ) / (α - 1) =
        (α - 3) / (α - 1) ^ 2 * (k : ℝ) + 1 / (α - 1) ^ 2 by field_simp [hd.ne']; ring]
  linarith [div_nonneg zero_le_one (sq_nonneg (α - 1))]

/-- Linking identity `t_{k+1} * α_k = t_k - 1` for `α > 1` and `k ≥ 1`. -/
theorem timeScale_mul_alphaCoeff {α : ℝ} (hα : 1 < α) {k : ℕ} (hk : 1 ≤ k) :
    timeScale α (k + 1) * alphaCoeff α k = timeScale α k - 1 := by
  have hd : α - 1 ≠ 0 := (sub_pos.2 hα).ne'
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [timeScale_succ, alphaCoeff_of_pos α hk, timeScale_of_pos α hk]
  field_simp [hd, hkR]; ring

/-- Linking identity `t_{k+1} * (1 - 1 / k) = t_k` for `k ≥ 1`. -/
theorem timeScale_mul_one_sub_inv {α : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    timeScale α (k + 1) * (1 - 1 / (k : ℝ)) = timeScale α k := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [timeScale_succ, timeScale_of_pos α hk]
  by_cases hd : α - 1 = 0
  · simp [hd]
  · field_simp [hd, hkR]

/-- Ratio bound `t_{k+1} ≤ 2 * t_k` for `α > 1` and `k ≥ 2`. -/
theorem timeScale_succ_le_two_mul {α : ℝ} (hα : 1 < α) {k : ℕ} (hk : 2 ≤ k) :
    timeScale α (k + 1) ≤ 2 * timeScale α k := by
  rw [timeScale_succ, timeScale_of_pos α (by omega), mul_div_assoc']
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hα).le

/-- Lower bound `4 / 3 ≤ t_{k+1}` once `4 * (α - 1) ≤ 3 * k` for `α > 1`. -/
theorem four_thirds_le_timeScale_succ {α : ℝ} (hα : 1 < α) {k : ℕ}
    (hk : 4 * (α - 1) ≤ 3 * (k : ℝ)) : (4 : ℝ) / 3 ≤ timeScale α (k + 1) := by
  rw [timeScale_succ, le_div_iff₀ (sub_pos.2 hα)]; linarith

end AlgorithmSequences

/-! ### I-IGAHD Recurrence and Deterministic Error Summability -/

section Recurrence
variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Deterministic Inexact Inertial Gradient Algorithm with Hessian Driven Damping (I-IGAHD)
recurrence. -/
def IsInexactIGAHD (gradf : H → H) (x y Mx My : ℕ → H) (s β : ℕ → ℝ) (α L : ℝ) : Prop :=
  3 ≤ α ∧ x 1 = x 0 ∧ (∀ k, 0 < s k ∧ s k * L ≤ 1) ∧ (∀ k, s (k + 1) ≤ s k) ∧
    (∀ k, 0 ≤ β k ∧ β k < 2 * √(s k)) ∧
    (∀ k ≥ 1, y k = x k + alphaCoeff α k • (x k - x (k - 1)) -
      (β k * √(s k)) • (gradf (x k) + Mx k) + (β (k - 1) * √(s (k - 1)) * (1 - 1 / (k : ℝ))) •
        (gradf (x (k - 1)) + Mx (k - 1))) ∧
    (∀ k ≥ 1, x (k + 1) = y k - s k • (gradf (y k) + My k))

/-- Defining condition for `IsInexactIGAHD`. -/
theorem isInexactIGAHD_def (gradf : H → H) (x y Mx My : ℕ → H) (s β : ℕ → ℝ) (α L : ℝ) :
    IsInexactIGAHD gradf x y Mx My s β α L = (3 ≤ α ∧ x 1 = x 0 ∧
      (∀ k, 0 < s k ∧ s k * L ≤ 1) ∧ (∀ k, s (k + 1) ≤ s k) ∧
      (∀ k, 0 ≤ β k ∧ β k < 2 * √(s k)) ∧
      (∀ k ≥ 1, y k = x k + alphaCoeff α k • (x k - x (k - 1)) -
        (β k * √(s k)) • (gradf (x k) + Mx k) + (β (k - 1) * √(s (k - 1)) * (1 - 1 / (k : ℝ))) •
          (gradf (x (k - 1)) + Mx (k - 1))) ∧
      (∀ k ≥ 1, x (k + 1) = y k - s k • (gradf (y k) + My k))) := by rfl

/-- Characterization of `IsInexactIGAHD`. -/
@[simp, grind =]
theorem isInexactIGAHD_iff {gradf : H → H} {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α L : ℝ} :
    IsInexactIGAHD gradf x y Mx My s β α L ↔ 3 ≤ α ∧ x 1 = x 0 ∧
      (∀ k, 0 < s k ∧ s k * L ≤ 1) ∧ (∀ k, s (k + 1) ≤ s k) ∧
      (∀ k, 0 ≤ β k ∧ β k < 2 * √(s k)) ∧
      (∀ k ≥ 1, y k = x k + alphaCoeff α k • (x k - x (k - 1)) -
        (β k * √(s k)) • (gradf (x k) + Mx k) + (β (k - 1) * √(s (k - 1)) * (1 - 1 / (k : ℝ))) •
          (gradf (x (k - 1)) + Mx (k - 1))) ∧
      (∀ k ≥ 1, x (k + 1) = y k - s k • (gradf (y k) + My k)) := by exact Iff.rfl

namespace IsInexactIGAHD
variable {gradf : H → H} {x y Mx My : ℕ → H} {s β : ℕ → ℝ} {α L : ℝ}

/-- Viscous damping parameter satisfies `3 ≤ α`. -/
theorem alpha_ge_three (h : IsInexactIGAHD gradf x y Mx My s β α L) : 3 ≤ α := h.1
/-- Viscous damping parameter satisfies `1 < α`. -/
theorem alpha_gt_one (h : IsInexactIGAHD gradf x y Mx My s β α L) : 1 < α := by
  linarith [h.alpha_ge_three]
/-- Initialization condition `x 1 = x 0`. -/
theorem x_one_eq_x_zero (h : IsInexactIGAHD gradf x y Mx My s β α L) : x 1 = x 0 := h.2.1
/-- Step-sizes are strictly positive at every iteration. -/
theorem step_pos (h : IsInexactIGAHD gradf x y Mx My s β α L) (k : ℕ) : 0 < s k := (h.2.2.1 k).1
/-- Step-sizes are nonnegative at every iteration. -/
theorem step_nonneg (h : IsInexactIGAHD gradf x y Mx My s β α L) (k : ℕ) : 0 ≤ s k :=
  (h.step_pos k).le
/-- Step-sizes satisfy `s k * L ≤ 1` at every iteration. -/
theorem step_mul_L_le_one (h : IsInexactIGAHD gradf x y Mx My s β α L) (k : ℕ) :
    s k * L ≤ 1 := (h.2.2.1 k).2
/-- Step-sizes satisfy `s (k + 1) ≤ s k` at every iteration. -/
theorem step_succ_le (h : IsInexactIGAHD gradf x y Mx My s β α L) (k : ℕ) : s (k + 1) ≤ s k :=
  h.2.2.2.1 k
/-- Step-size sequence `s` is antitone on `ℕ`. -/
theorem step_antitone (h : IsInexactIGAHD gradf x y Mx My s β α L) : Antitone s :=
  antitone_nat_of_succ_le h.2.2.2.1
/-- Hessian damping parameters `β k` are nonnegative. -/
theorem beta_nonneg (h : IsInexactIGAHD gradf x y Mx My s β α L) (k : ℕ) : 0 ≤ β k :=
  (h.2.2.2.2.1 k).1
/-- Hessian damping parameters satisfy `β k < 2 * √(s k)`. -/
theorem beta_lt (h : IsInexactIGAHD gradf x y Mx My s β α L) (k : ℕ) : β k < 2 * √(s k) :=
  (h.2.2.2.2.1 k).2
/-- Extrapolated `y`-update formula for all `k ≥ 1`. -/
theorem y_step (h : IsInexactIGAHD gradf x y Mx My s β α L) {k : ℕ} (hk : 1 ≤ k) :
    y k = x k + alphaCoeff α k • (x k - x (k - 1)) -
      (β k * √(s k)) • (gradf (x k) + Mx k) +
      (β (k - 1) * √(s (k - 1)) * (1 - 1 / (k : ℝ))) •
        (gradf (x (k - 1)) + Mx (k - 1)) := h.2.2.2.2.2.1 k hk
/-- Gradient-descent `x`-update formula for all `k ≥ 1`. -/
theorem x_step (h : IsInexactIGAHD gradf x y Mx My s β α L) {k : ℕ} (hk : 1 ≤ k) :
    x (k + 1) = y k - s k • (gradf (y k) + My k) := h.2.2.2.2.2.2 k hk

end IsInexactIGAHD
end Recurrence

section ErrorSummability
variable {H : Type*} [SeminormedAddCommGroup H]

/-- Deterministic weighted error summability condition for `Mx` and `My`. -/
def DetErrorSummable (s : ℕ → ℝ) (Mx My : ℕ → H) : Prop :=
  Summable (fun k ↦ s k * (k : ℝ) * ‖Mx k‖) ∧ Summable (fun k ↦ s k * (k : ℝ) * ‖My k‖)
/-- Defining condition for `DetErrorSummable`. -/
theorem detErrorSummable_def (s : ℕ → ℝ) (Mx My : ℕ → H) : DetErrorSummable s Mx My =
    (Summable (fun k ↦ s k * (k : ℝ) * ‖Mx k‖) ∧
      Summable (fun k ↦ s k * (k : ℝ) * ‖My k‖)) := by rfl
/-- Characterization of `DetErrorSummable`. -/
@[simp, grind =]
theorem detErrorSummable_iff {s : ℕ → ℝ} {Mx My : ℕ → H} : DetErrorSummable s Mx My ↔
    Summable (fun k ↦ s k * (k : ℝ) * ‖Mx k‖) ∧
      Summable (fun k ↦ s k * (k : ℝ) * ‖My k‖) := by exact Iff.rfl
/-- Weighted summability of `x`-errors extracted from `DetErrorSummable`. -/
theorem DetErrorSummable.summable_Mx {s : ℕ → ℝ} {Mx My : ℕ → H}
    (h : DetErrorSummable s Mx My) : Summable (fun k ↦ s k * (k : ℝ) * ‖Mx k‖) := h.1
/-- Weighted summability of `y`-errors extracted from `DetErrorSummable`. -/
theorem DetErrorSummable.summable_My {s : ℕ → ℝ} {Mx My : ℕ → H}
    (h : DetErrorSummable s Mx My) : Summable (fun k ↦ s k * (k : ℝ) * ‖My k‖) := h.2

end ErrorSummability

/-! ### Perturbed Objective and Deterministic Lyapunov Quantities -/

section PerturbedObj
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Linearly tilted objective `f_k(x) = f(x) + ⟪My k, x⟫_ℝ` at iteration `k`. -/
def perturbedObj (f : H → ℝ) (My : ℕ → H) (k : ℕ) (x : H) : ℝ := f x + ⟪My k, x⟫_ℝ
/-- Defining formula for `perturbedObj`. -/
theorem perturbedObj_def (f : H → ℝ) (My : ℕ → H) (k : ℕ) :
    perturbedObj f My k = fun x ↦ f x + ⟪My k, x⟫_ℝ := by rfl
/-- Fully applied formula for `perturbedObj`. -/
@[simp, grind =]
theorem perturbedObj_apply (f : H → ℝ) (My : ℕ → H) (k : ℕ) (x : H) :
    perturbedObj f My k x = f x + ⟪My k, x⟫_ℝ := by rfl

/-- Adding a linear functional preserves global convexity of `f`. -/
theorem convexOn_perturbedObj {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f) (My : ℕ → H) (k : ℕ) :
    ConvexOn ℝ Set.univ (perturbedObj f My k) := by
  have heq : perturbedObj f My k = fun x ↦ f x + ⟪My k, x⟫_ℝ := funext (perturbedObj_apply f My k)
  rw [heq]; exact hconv.add ((innerSL ℝ (My k)).toLinearMap.convexOn convex_univ)

/-- Adding a linear functional `⟪My k, ·⟫_ℝ` preserves `L`-Lipschitz gradient smoothness with
shifted gradient `z ↦ gradf z + My k`. -/
theorem hasLipschitzGrad_perturbedObj {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (My : ℕ → H) (k : ℕ) :
    TauCeti.HasLipschitzGrad L (perturbedObj f My k) (fun z ↦ gradf z + My k) := by
  refine ⟨hsmooth.nonneg, fun z ↦ ?_, fun x y ↦ ?_⟩
  · have hsum := (hsmooth.hasFDerivAt z).add (innerSL ℝ (My k)).hasFDerivAt
    have hfun : (fun w : H ↦ f w + ⟪My k, w⟫_ℝ) = perturbedObj f My k :=
      funext fun w ↦ (perturbedObj_apply f My k w).symm
    have hder : innerSL ℝ (gradf z) + innerSL ℝ (My k) = innerSL ℝ (gradf z + My k) := by
      ext w; simp
    rw [← hfun, ← hder]; exact hsum
  · dsimp only; rw [add_sub_add_right_eq_sub]; exact hsmooth.lipschitz x y

/-- Tilting by `⟪My k, ·⟫_ℝ` preserves both global convexity and `L`-smoothness. -/
theorem perturbedObj_convexSmooth {f : H → ℝ} {gradf : H → H} {L : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (My : ℕ → H) (k : ℕ) : ConvexOn ℝ Set.univ (perturbedObj f My k) ∧
      TauCeti.HasLipschitzGrad L (perturbedObj f My k) (fun z ↦ gradf z + My k) :=
  ⟨convexOn_perturbedObj hconv My k, hasLipschitzGrad_perturbedObj hsmooth My k⟩

end PerturbedObj

section LyapVecAndErr
variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Deterministic Lyapunov momentum vector `v_k` anchored at `xStar`. -/
def detLyapVec (gradf : H → H) (x : ℕ → H) (s β : ℕ → ℝ) (α : ℝ) (xStar : H) (k : ℕ) : H :=
  x (k - 1) - xStar +
    timeScale α k • (x k - x (k - 1) + (β (k - 1) * √(s (k - 1))) • gradf (x (k - 1)))
/-- Defining formula for `detLyapVec`. -/
theorem detLyapVec_def (gradf : H → H) (x : ℕ → H) (s β : ℕ → ℝ) (α : ℝ) (xStar : H) :
    detLyapVec gradf x s β α xStar = fun k ↦ x (k - 1) - xStar +
      timeScale α k • (x k - x (k - 1) + (β (k - 1) * √(s (k - 1))) • gradf (x (k - 1))) := by
  rfl
/-- Fully applied formula for `detLyapVec`. -/
@[simp, grind =]
theorem detLyapVec_apply
    (gradf : H → H) (x : ℕ → H) (s β : ℕ → ℝ) (α : ℝ) (xStar : H) (k : ℕ) :
    detLyapVec gradf x s β α xStar k = x (k - 1) - xStar +
      timeScale α k • (x k - x (k - 1) + (β (k - 1) * √(s (k - 1))) • gradf (x (k - 1))) := by
  rfl

/-- Combined deterministic gradient-error vector `M_k`. -/
def detCombinedErr (Mx My : ℕ → H) (s β : ℕ → ℝ) (α : ℝ) (k : ℕ) : H :=
  (β k * √(s k) * timeScale α (k + 1)) • Mx k -
    (β (k - 1) * √(s (k - 1)) * timeScale α k) • Mx (k - 1) +
    (s k * timeScale α (k + 1)) • My k
/-- Defining formula for `detCombinedErr`. -/
theorem detCombinedErr_def (Mx My : ℕ → H) (s β : ℕ → ℝ) (α : ℝ) :
    detCombinedErr Mx My s β α = fun k ↦ (β k * √(s k) * timeScale α (k + 1)) • Mx k -
      (β (k - 1) * √(s (k - 1)) * timeScale α k) • Mx (k - 1) +
      (s k * timeScale α (k + 1)) • My k := by rfl
/-- Fully applied formula for `detCombinedErr`. -/
@[simp, grind =]
theorem detCombinedErr_apply (Mx My : ℕ → H) (s β : ℕ → ℝ) (α : ℝ) (k : ℕ) :
    detCombinedErr Mx My s β α k = (β k * √(s k) * timeScale α (k + 1)) • Mx k -
      (β (k - 1) * √(s (k - 1)) * timeScale α k) • Mx (k - 1) +
      (s k * timeScale α (k + 1)) • My k := by rfl

end LyapVecAndErr

section PartialEnergy
variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H]

/-- Finite deterministic partial Lyapunov energy `s_k t_k^2 (f(x_k) - f(xStar)) + (1/2) ‖v_k‖^2`
without the infinite error tail. -/
def detPartialEnergy (f : H → ℝ) (gradf : H → H) (x : ℕ → H) (s β : ℕ → ℝ) (α : ℝ)
    (xStar : H) (k : ℕ) : ℝ :=
  s k * timeScale α k ^ 2 * (f (x k) - f xStar) +
    (1 / 2 : ℝ) * ‖detLyapVec gradf x s β α xStar k‖ ^ 2
/-- Defining formula for `detPartialEnergy`. -/
theorem detPartialEnergy_def (f : H → ℝ) (gradf : H → H) (x : ℕ → H) (s β : ℕ → ℝ) (α : ℝ)
    (xStar : H) : detPartialEnergy f gradf x s β α xStar = fun k ↦
      s k * timeScale α k ^ 2 * (f (x k) - f xStar) +
        (1 / 2 : ℝ) * ‖detLyapVec gradf x s β α xStar k‖ ^ 2 := by rfl
/-- Fully applied formula for `detPartialEnergy`. -/
@[simp, grind =]
theorem detPartialEnergy_apply (f : H → ℝ) (gradf : H → H) (x : ℕ → H) (s β : ℕ → ℝ) (α : ℝ)
    (xStar : H) (k : ℕ) : detPartialEnergy f gradf x s β α xStar k =
      s k * timeScale α k ^ 2 * (f (x k) - f xStar) +
        (1 / 2 : ℝ) * ‖detLyapVec gradf x s β α xStar k‖ ^ 2 := by rfl

/-- Nonnegativity of `detPartialEnergy` at any global minimizer `xStar` when `0 ≤ s k`. -/
theorem detPartialEnergy_nonneg {f : H → ℝ} {gradf : H → H} {x : ℕ → H} {s β : ℕ → ℝ} {α : ℝ}
    {xStar : H} (hxStar : xStar ∈ argminSet f) {k : ℕ} (hs : 0 ≤ s k) :
    0 ≤ detPartialEnergy f gradf x s β α xStar k := by
  rw [detPartialEnergy_apply]
  have h1 := mul_nonneg (mul_nonneg hs (sq_nonneg (timeScale α k)))
    (sub_nonneg_of_mem_argminSet hxStar (x k))
  have h2 : 0 ≤ (1 / 2 : ℝ) * ‖detLyapVec gradf x s β α xStar k‖ ^ 2 := by positivity
  exact add_nonneg h1 h2

end PartialEnergy

section FullEnergy
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Full deterministic Lyapunov energy `E_k` including the tail inner-product sum
`- ∑' κ, ⟪v_{κ + k + 1}, M_{κ + k}⟫_ℝ`. -/
def detEnergy (f : H → ℝ) (gradf : H → H) (x Mx My : ℕ → H) (s β : ℕ → ℝ) (α : ℝ)
    (xStar : H) (k : ℕ) : ℝ :=
  detPartialEnergy f gradf x s β α xStar k - ∑' κ : ℕ,
    ⟪detLyapVec gradf x s β α xStar (κ + k + 1), detCombinedErr Mx My s β α (κ + k)⟫_ℝ
/-- Defining formula for `detEnergy`. -/
theorem detEnergy_def (f : H → ℝ) (gradf : H → H) (x Mx My : ℕ → H) (s β : ℕ → ℝ) (α : ℝ)
    (xStar : H) : detEnergy f gradf x Mx My s β α xStar = fun k ↦
      detPartialEnergy f gradf x s β α xStar k - ∑' κ : ℕ,
        ⟪detLyapVec gradf x s β α xStar (κ + k + 1),
          detCombinedErr Mx My s β α (κ + k)⟫_ℝ := by rfl
/-- Fully applied formula for `detEnergy`. -/
@[simp, grind =]
theorem detEnergy_apply (f : H → ℝ) (gradf : H → H) (x Mx My : ℕ → H) (s β : ℕ → ℝ) (α : ℝ)
    (xStar : H) (k : ℕ) : detEnergy f gradf x Mx My s β α xStar k =
      detPartialEnergy f gradf x s β α xStar k - ∑' κ : ℕ,
        ⟪detLyapVec gradf x s β α xStar (κ + k + 1),
          detCombinedErr Mx My s β α (κ + k)⟫_ℝ := by rfl

end FullEnergy

/-! ### Non-Vacuity Joint Satisfiability Witness -/

section NonVacuityWitness

private def trivialQuadY (xPrev xCurr : ℝ) (k : ℕ) : ℝ :=
  let c : ℝ := √(1 / 2) / 4 * √(1 / 2)
  xCurr + alphaCoeff 3 k * (xCurr - xPrev) - c * xCurr + (c * (1 - 1 / (k : ℝ))) * xPrev

private def trivialQuadPair : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | m + 1 => let p := trivialQuadPair m; let yVal := trivialQuadY p.1 p.2 (m + 1)
      (p.2, yVal - (1 / 2 : ℝ) * yVal)

private def trivialQuadX (k : ℕ) : ℝ := (trivialQuadPair k).1

private def trivialQuadYSeq : ℕ → ℝ
  | 0 => 0
  | m + 1 => trivialQuadY (trivialQuadX m) (trivialQuadX (m + 1)) (m + 1)

/-- Joint non-vacuity witness: on `ℝ` with `f x = x ^ 2 / 2`, `s k = 1 / 2`,
`β k = √(1 / 2) / 4`, `α = 3`, `L = 1`, and zero errors `Mx = My = 0`, the standing problem
assumptions, the I-IGAHD recurrence (starting at `x 0 = 1`), and deterministic error summability
are jointly satisfiable. -/
theorem trivialQuadInexactIGAHD : ∃ x y : ℕ → ℝ,
    ConvexSmoothProblem (fun z : ℝ ↦ z ^ 2 / 2) id 1 ∧
      IsInexactIGAHD id x y 0 0 (fun _ ↦ 1 / 2) (fun _ ↦ √(1 / 2) / 4) 3 1 ∧
      DetErrorSummable (fun _ ↦ 1 / 2) (0 : ℕ → ℝ) 0 ∧ x 0 = 1 := by
  refine ⟨trivialQuadX, trivialQuadYSeq, ⟨?_, ?_, ⟨0, ?_⟩⟩, ?_, ?_, rfl⟩
  · refine convexOn_iff_forall_pos.2 ⟨convex_univ, fun {x} _ {y} _ {a b} ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]; rw [show b = 1 - a by linarith]
    nlinarith [mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (x - y))]
  · have hhalf : (fun z : ℝ ↦ z ^ 2 / 2) = fun z : ℝ ↦ ‖z‖ ^ 2 / 2 := by ext z; simp
    rw [hhalf]; exact TauCeti.hasLipschitzGrad_half_norm_sq
  · simp only [mem_argminSet_iff, isMinOn_iff, mem_univ, forall_const]
    intro y; norm_num; positivity
  · refine ⟨le_rfl, rfl, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ le_rfl, fun _ ↦ ?_,
        fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hsqrt : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
      exact ⟨by positivity, by linarith⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      change trivialQuadY (trivialQuadX m) (trivialQuadX (m + 1)) (m + 1) = _
      simp [trivialQuadY, smul_eq_mul]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      change (trivialQuadPair (m + 1)).2 = _
      simp [trivialQuadPair, trivialQuadYSeq, trivialQuadX, smul_eq_mul]
  · simp [DetErrorSummable, summable_zero]

end NonVacuityWitness

end Papers.arxiv_2509_19561

end
