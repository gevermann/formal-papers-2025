module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, Kangming Chen, Ellen H.
   Fukuda, "An inertial iteratively regularized extragradient method for bilevel variational
   inequality problems", arXiv:2507.16640 (v1), https://arxiv.org/abs/2507.16640. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16640.Algorithm
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Iteration-Complexity Analysis of `IneIREG` for Monotone Bilevel Variational Inequalities

This module formalizes the monotone iteration-complexity framework of `IneIREG` via optimality and
feasibility dual gap bounds for the stepsize-weighted ergodic iterate $\overline{y}_k$:
1. **Schedule assumptions** (`IsMonotoneStepsize`, `IsMonotoneSchedule`): nonincreasing positive
   $\{\eta_k\}$, nonincreasing $\{\alpha_k / \eta_k\}$ with $\alpha_0 \in [0, 1]$, stepsizes
   $\lambda_k \in [\underline{\lambda}, \overline{\lambda}] \subseteq (0, 1 / L_0]$, summable
   $\sum_{k=0}^\infty \delta_k / \eta_k$, and derived bounds $\alpha_k \in [0, 1]$ and
   $1 - \lambda_k^2 L_k^2 \ge 0$.
2. **Constructive schedules** (`ineIregAdaptiveState`, `ineIregAdaptiveAlpha`,
   `ineIregShiftedAlpha`): adaptive rule with $\sum_{k=0}^\infty \delta_k / \eta_k \le
   2 \theta / (1 - \theta)$ at $m = 0$, shifted summable schedule, and $\alpha_k \equiv 0$.
3. **Ergodic dual gap bounds** (`ineIregLambdaSum`, `ineIregErgodicY`,
   `dualGap_ergodicY_optimality`, `dualGap_ergodicY_feasibility`): $\Lambda_k \ge
   \underline{\lambda} k$, $\overline{y}_k \in X$, and bounds on $\mathrm{Gap}(\overline{y}_k, H,
   Q)$ and $\mathrm{Gap}(\overline{y}_k, F, X)$.

## Main declarations

- `IsMonotoneStepsize`, `IsMonotoneSchedule`, `antitone_and_mem_Icc_of_antitone_div_eta`,
  `IsMonotoneStepsize.lam_le_one_div_lipConst`,
  `IsMonotoneStepsize.one_sub_sq_mul_lipConst_sq_nonneg`.
- `ineIregAdaptiveState`, `ineIregAdaptiveAlpha`, `ineIregPair_ineIregAdaptiveAlpha`,
  `ineIregAdaptiveAlpha_succ`, `ineIregAdaptiveAlpha_schedule_props`,
  `tsum_ineIregDelta_div_eta_ineIregAdaptiveAlpha_zero_le`, `ineIregShiftedAlpha`,
  `ineIregShiftedAlpha_schedule_props`, `isMonotoneSchedule_zero`.
- `ineIregLambdaSum`, `ineIregErgodicY`, `lamLow_mul_le_ineIregLambdaSum`, `ineIregErgodicY_mem`,
  `dualGap_ergodicY_optimality`, `dualGap_ergodicY_feasibility`,
  `dualGap_ergodicY_optimality_zero`, `dualGap_ergodicY_feasibility_zero`.

## Source correspondence

Anchored to `Bilevel2025.tex` (`arXiv:2507.16640v1`):
`\label{sec:hardy}`, `\label{assu:var}` (`\label{assu:var.ter}`, `\label{assu:var.terb}`,
`\label{assu:var.seg}`, `\label{assu:var.qua}`), `\label{rem:var}` (`\label{rem:var.seg}`,
`\label{rem:var.ter}`, `\label{eq:pen}`, `\label{eq:bound_s}`, `\label{eq:narrow}`),
`\label{eq:def.ubs}`, `\label{eq:play}`, `\label{pro:optm01}` (`\label{eq:firstopt}`),
`\label{pro:feas}` (`\label{eq:4color02}`), `\label{rem:sensei}`.
-/

public section

namespace Papers.arxiv_2507_16640

open Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Parameter schedule assumptions and immediate consequences -/

section StepsizeAssumptions

variable {L_F L_H : ℝ} {lam η : ℕ → ℝ} {lamLow lamHigh : ℝ}

/-- Stepsize condition $0 < \underline{\lambda} \le \overline{\lambda} \le 1 / L_0$ with
$L_0 = L_F + \eta_0 L_H$ and $\lambda_k \in [\underline{\lambda}, \overline{\lambda}]$. -/
def IsMonotoneStepsize (L_F L_H : ℝ) (lam η : ℕ → ℝ) (lamLow lamHigh : ℝ) : Prop :=
  0 < lamLow ∧ lamLow ≤ lamHigh ∧ lamHigh ≤ 1 / ineIregLipConst L_F L_H η 0 ∧
  ∀ k, lam k ∈ Set.Icc lamLow lamHigh

/-- Definitional equality for `IsMonotoneStepsize`. -/
theorem isMonotoneStepsize_def (L_F L_H : ℝ) (lam η : ℕ → ℝ) (lamLow lamHigh : ℝ) :
    IsMonotoneStepsize L_F L_H lam η lamLow lamHigh =
      (0 < lamLow ∧ lamLow ≤ lamHigh ∧ lamHigh ≤ 1 / ineIregLipConst L_F L_H η 0 ∧
      ∀ k, lam k ∈ Set.Icc lamLow lamHigh) := by rfl

@[simp, grind =]
theorem isMonotoneStepsize_iff :
    IsMonotoneStepsize L_F L_H lam η lamLow lamHigh ↔
      0 < lamLow ∧ lamLow ≤ lamHigh ∧ lamHigh ≤ 1 / ineIregLipConst L_F L_H η 0 ∧
      ∀ k, lam k ∈ Set.Icc lamLow lamHigh := Iff.rfl

/-- Positivity `0 < lamLow` of the lower stepsize bound. -/
theorem IsMonotoneStepsize.lamLow_pos (h : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh) :
    0 < lamLow := h.1

/-- Ordering `lamLow ≤ lamHigh` of the stepsize interval endpoints. -/
theorem IsMonotoneStepsize.lamLow_le_lamHigh
    (h : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh) : lamLow ≤ lamHigh := h.2.1

/-- Lower bound `lamLow ≤ lam k` at iteration `k`. -/
theorem IsMonotoneStepsize.lamLow_le (h : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh)
    (k : ℕ) : lamLow ≤ lam k := (h.2.2.2 k).1

/-- Positivity `0 < lam k` at every iteration `k`. -/
theorem IsMonotoneStepsize.lam_pos (h : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh) (k : ℕ) :
    0 < lam k := h.lamLow_pos.trans_le (h.lamLow_le k)

/-- If $\alpha_k \ge 0$, $\eta_k > 0$, $\{\eta_k\}$ is nonincreasing, and $\{\alpha_k / \eta_k\}$
is nonincreasing, then $\{\alpha_k\}$ is nonincreasing. -/
theorem antitone_of_antitone_div_eta {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (hη_pos : ∀ k, 0 < η k)
    (hη_anti : Antitone η) (hαη : Antitone (fun k ↦ α k / η k)) : Antitone α := fun i j hij ↦ by
  calc α j = (α j / η j) * η j := (div_mul_cancel₀ (α j) (hη_pos j).ne').symm
    _ ≤ (α j / η j) * η i :=
        mul_le_mul_of_nonneg_left (hη_anti hij) (div_nonneg (hα j) (hη_pos j).le)
    _ ≤ (α i / η i) * η i := mul_le_mul_of_nonneg_right (hαη hij) (hη_pos i).le
    _ = α i := div_mul_cancel₀ (α i) (hη_pos i).ne'

/-- Nonincreasing $\{\eta_k\}$ and $\{\alpha_k / \eta_k\}$ with $\alpha_k \ge 0$, $\eta_k > 0$,
and $\alpha_0 \in [0, 1]$ imply `Antitone α` and $\alpha_k \in [0, 1]$ for all $k \ge 0$. -/
theorem antitone_and_mem_Icc_of_antitone_div_eta {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k)
    (hη_pos : ∀ k, 0 < η k) (hη_anti : Antitone η) (hα0 : α 0 ∈ Set.Icc 0 1)
    (hαη : Antitone (fun k ↦ α k / η k)) : Antitone α ∧ ∀ k, α k ∈ Set.Icc 0 1 :=
  let hanti := antitone_of_antitone_div_eta hα hη_pos hη_anti hαη
  ⟨hanti, fun k ↦ ⟨hα k, (hanti (Nat.zero_le k)).trans hα0.2⟩⟩

/-- Under $L_F, L_H > 0$ and positive nonincreasing $\{\eta_k\}$, `IsMonotoneStepsize` implies
$\lambda_k \le 1 / L_k$ for all $k \ge 0$. -/
theorem IsMonotoneStepsize.lam_le_one_div_lipConst
    (h : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh) (hLF : 0 < L_F) (hLH : 0 < L_H)
    (hη_pos : ∀ k, 0 < η k) (hη_anti : Antitone η) (k : ℕ) :
    lam k ≤ 1 / ineIregLipConst L_F L_H η k := by
  have hLk_pos : 0 < ineIregLipConst L_F L_H η k := ineIregLipConst_pos hLF hLH (hη_pos k)
  have hLk_le_L0 : ineIregLipConst L_F L_H η k ≤ ineIregLipConst L_F L_H η 0 := by
    simp only [ineIregLipConst_apply]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (hη_anti (Nat.zero_le k)) hLH.le) L_F
  exact (h.2.2.2 k).2.trans (h.2.2.1.trans (one_div_le_one_div_of_le hLk_pos hLk_le_L0))

/-- Under $L_F, L_H > 0$ and positive nonincreasing $\{\eta_k\}$, `IsMonotoneStepsize` implies
$0 \le 1 - \lambda_k^2 L_k^2$ for all $k \ge 0$. -/
theorem IsMonotoneStepsize.one_sub_sq_mul_lipConst_sq_nonneg
    (h : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh) (hLF : 0 < L_F) (hLH : 0 < L_H)
    (hη_pos : ∀ k, 0 < η k) (hη_anti : Antitone η) (k : ℕ) :
    0 ≤ 1 - lam k ^ 2 * ineIregLipConst L_F L_H η k ^ 2 := by
  have hLk_pos : 0 < ineIregLipConst L_F L_H η k := ineIregLipConst_pos hLF hLH (hη_pos k)
  have hprod : lam k * ineIregLipConst L_F L_H η k ≤ 1 :=
    (mul_le_mul_of_nonneg_right (h.lam_le_one_div_lipConst hLF hLH hη_pos hη_anti k)
      hLk_pos.le).trans_eq (one_div_mul_cancel hLk_pos.ne')
  have hsq := pow_le_pow_left₀ (mul_nonneg (h.lam_pos k).le hLk_pos.le) hprod 2
  linarith [show lam k ^ 2 * ineIregLipConst L_F L_H η k ^ 2 =
    (lam k * ineIregLipConst L_F L_H η k) ^ 2 by ring]

end StepsizeAssumptions

section ScheduleAssumptions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X Ω : Set E} {F H : E → E} {L_F L_H : ℝ} {α lam η : ℕ → ℝ} {x₀ : E} {lamLow lamHigh : ℝ}

/-- Combined parameter schedule conditions for `IneIREG` in the monotone regime. -/
def IsMonotoneSchedule (X Ω : Set E) (F H : E → E) (L_F L_H : ℝ) (α lam η : ℕ → ℝ) (x₀ : E)
    (lamLow lamHigh : ℝ) : Prop :=
  (∀ k, 0 ≤ α k) ∧ (∀ k, 0 < η k) ∧ Antitone η ∧ α 0 ∈ Set.Icc 0 1 ∧
  Antitone (fun k ↦ α k / η k) ∧ IsMonotoneStepsize L_F L_H lam η lamLow lamHigh ∧
  Summable (fun k ↦ ineIregDelta X Ω F H α lam η x₀ k / η k)

/-- Definitional equality for `IsMonotoneSchedule`. -/
theorem isMonotoneSchedule_def (X Ω : Set E) (F H : E → E) (L_F L_H : ℝ) (α lam η : ℕ → ℝ)
    (x₀ : E) (lamLow lamHigh : ℝ) :
    IsMonotoneSchedule X Ω F H L_F L_H α lam η x₀ lamLow lamHigh =
      ((∀ k, 0 ≤ α k) ∧ (∀ k, 0 < η k) ∧ Antitone η ∧ α 0 ∈ Set.Icc 0 1 ∧
      Antitone (fun k ↦ α k / η k) ∧ IsMonotoneStepsize L_F L_H lam η lamLow lamHigh ∧
      Summable (fun k ↦ ineIregDelta X Ω F H α lam η x₀ k / η k)) := by rfl

@[simp, grind =]
theorem isMonotoneSchedule_iff :
    IsMonotoneSchedule X Ω F H L_F L_H α lam η x₀ lamLow lamHigh ↔
      (∀ k, 0 ≤ α k) ∧ (∀ k, 0 < η k) ∧ Antitone η ∧ α 0 ∈ Set.Icc 0 1 ∧
      Antitone (fun k ↦ α k / η k) ∧ IsMonotoneStepsize L_F L_H lam η lamLow lamHigh ∧
      Summable (fun k ↦ ineIregDelta X Ω F H α lam η x₀ k / η k) := Iff.rfl

/-- Nonnegativity `0 ≤ α k` of the inertial parameter. -/
theorem IsMonotoneSchedule.alpha_nonneg
    (h : IsMonotoneSchedule X Ω F H L_F L_H α lam η x₀ lamLow lamHigh) (k : ℕ) : 0 ≤ α k := h.1 k

/-- Initial inertial parameter membership `α 0 ∈ Set.Icc 0 1`. -/
theorem IsMonotoneSchedule.alpha_zero_mem
    (h : IsMonotoneSchedule X Ω F H L_F L_H α lam η x₀ lamLow lamHigh) : α 0 ∈ Set.Icc 0 1 :=
  h.2.2.2.1

/-- Nonincreasing property `Antitone (fun k ↦ α k / η k)`. -/
theorem IsMonotoneSchedule.alpha_div_eta_antitone
    (h : IsMonotoneSchedule X Ω F H L_F L_H α lam η x₀ lamLow lamHigh) :
    Antitone (fun k ↦ α k / η k) := h.2.2.2.2.1

/-- Summability of `fun k ↦ ineIregDelta X Ω F H α lam η x₀ k / η k`. -/
theorem IsMonotoneSchedule.summable_delta_div_eta
    (h : IsMonotoneSchedule X Ω F H L_F L_H α lam η x₀ lamLow lamHigh) :
    Summable (fun k ↦ ineIregDelta X Ω F H α lam η x₀ k / η k) := h.2.2.2.2.2.2

/-- Nonincreasing property `Antitone α` derived from `IsMonotoneSchedule`. -/
theorem IsMonotoneSchedule.alpha_antitone
    (h : IsMonotoneSchedule X Ω F H L_F L_H α lam η x₀ lamLow lamHigh) : Antitone α :=
  antitone_of_antitone_div_eta h.1 h.2.1 h.2.2.1 h.2.2.2.2.1

end ScheduleAssumptions

/-! ### Constructive inertial schedules -/

/-- Shifted inertial sequence $\alpha_k = \xi_0$ for $k < m$ and $\alpha_k = \xi_{k - m}$ for
$k \ge m$. -/
def ineIregShiftedAlpha (ξ : ℕ → ℝ) (m k : ℕ) : ℝ := if k < m then ξ 0 else ξ (k - m)

/-- Definitional formula for `ineIregShiftedAlpha`. -/
theorem ineIregShiftedAlpha_def (ξ : ℕ → ℝ) (m k : ℕ) :
    ineIregShiftedAlpha ξ m k = if k < m then ξ 0 else ξ (k - m) := by rfl

@[simp, grind =]
theorem ineIregShiftedAlpha_apply (ξ : ℕ → ℝ) (m k : ℕ) :
    ineIregShiftedAlpha ξ m k = if k < m then ξ 0 else ξ (k - m) := by rfl

section AdaptiveDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (X Ω : Set E) (F H : E → E) (lam η : ℕ → ℝ) (x₀ : E) (α₀ : ℝ) (m : ℕ) (ρ θ : ℝ)

/-- Coupled state recurrence $((x_k, x_{k-1}), \alpha_k)$ for `IneIREG` with online adaptive
inertial weights. -/
noncomputable def ineIregAdaptiveState : ℕ → (E × E) × ℝ
  | 0 => ((x₀, x₀), α₀)
  | k + 1 =>
    let s := ineIregAdaptiveState k
    let wk := s.1.1 + s.2 • (s.1.1 - s.1.2)
    let wk' := Metric.nearestPointProj Ω wk
    let yk := Metric.nearestPointProj X (wk - lam k • (F wk' + η k • H wk'))
    let xnext := Metric.nearestPointProj X (wk - lam k • (F yk + η k • H yk))
    let αnext := if k + 1 < m then (η (k + 1) / η k) * s.2
      else η (k + 1) * min (θ ^ (k + 1) / (‖xnext - s.1.1‖ ^ 2 + ρ)) (s.2 / η k)
    ((xnext, s.1.1), αnext)

@[simp, grind =]
theorem ineIregAdaptiveState_zero :
    ineIregAdaptiveState X Ω F H lam η x₀ α₀ m ρ θ 0 = ((x₀, x₀), α₀) := by rfl

/-- Adaptive inertial parameter sequence $\alpha_k$ extracted from `ineIregAdaptiveState`. -/
noncomputable def ineIregAdaptiveAlpha (k : ℕ) : ℝ :=
  (ineIregAdaptiveState X Ω F H lam η x₀ α₀ m ρ θ k).2

/-- Explicit projection formula for `ineIregAdaptiveAlpha`. -/
theorem ineIregAdaptiveAlpha_def (k : ℕ) :
    ineIregAdaptiveAlpha X Ω F H lam η x₀ α₀ m ρ θ k =
      (ineIregAdaptiveState X Ω F H lam η x₀ α₀ m ρ θ k).2 := by rfl

@[simp, grind =]
theorem ineIregAdaptiveAlpha_zero :
    ineIregAdaptiveAlpha X Ω F H lam η x₀ α₀ m ρ θ 0 = α₀ := by rfl

/-- Running `ineIregPair` with `α := ineIregAdaptiveAlpha ...` produces the exact iterate pairs of
`ineIregAdaptiveState`. -/
theorem ineIregPair_ineIregAdaptiveAlpha (k : ℕ) :
    ineIregPair X Ω F H (ineIregAdaptiveAlpha X Ω F H lam η x₀ α₀ m ρ θ) lam η x₀ k =
      (ineIregAdaptiveState X Ω F H lam η x₀ α₀ m ρ θ k).1 := by
  induction k with
  | zero => simp only [ineIregPair_zero, ineIregAdaptiveState_zero]
  | succ k ih =>
    rw [ineIregPair_succ, ineIregAdaptiveState]; dsimp only; rw [ih, ← ineIregAdaptiveAlpha_def]

/-- Recurrence formula for `ineIregAdaptiveAlpha` at `k + 1` in terms of $x_{k+1}$ and $x_k$. -/
@[simp]
theorem ineIregAdaptiveAlpha_succ (k : ℕ) :
    ineIregAdaptiveAlpha X Ω F H lam η x₀ α₀ m ρ θ (k + 1) =
      let α := ineIregAdaptiveAlpha X Ω F H lam η x₀ α₀ m ρ θ
      if k + 1 < m then (η (k + 1) / η k) * α k
      else η (k + 1) * min
        (θ ^ (k + 1) /
          (‖ineIregX X Ω F H α lam η x₀ (k + 1) - ineIregX X Ω F H α lam η x₀ k‖ ^ 2 + ρ))
        (α k / η k) := by
  dsimp only; set α := ineIregAdaptiveAlpha X Ω F H lam η x₀ α₀ m ρ θ
  have hxk : (ineIregAdaptiveState X Ω F H lam η x₀ α₀ m ρ θ k).1.1 =
      ineIregX X Ω F H α lam η x₀ k := by rw [ineIregX_def, ineIregPair_ineIregAdaptiveAlpha]
  have hxnext : (ineIregAdaptiveState X Ω F H lam η x₀ α₀ m ρ θ (k + 1)).1.1 =
      ineIregX X Ω F H α lam η x₀ (k + 1) := by
    rw [ineIregX_def, ineIregPair_ineIregAdaptiveAlpha]
  rw [ineIregAdaptiveState] at hxnext; dsimp only at hxnext
  change (ineIregAdaptiveState X Ω F H lam η x₀ α₀ m ρ θ (k + 1)).2 = _
  rw [ineIregAdaptiveState]; dsimp only; rw [hxnext, hxk, ← ineIregAdaptiveAlpha_def]

end AdaptiveDefs

section ConstructiveSchedules

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X Ω : Set E} {F H : E → E} {lam η : ℕ → ℝ} {x₀ : E}

private theorem ineIregDelta_div_eta_ineIregAdaptiveAlpha_succ_le {α₀ : ℝ} {m : ℕ} {ρ θ : ℝ}
    (hη_pos : ∀ k, 0 < η k) (hρ : 0 < ρ) {k : ℕ} (hkm : m ≤ k + 1)
    (hα_mem : ineIregAdaptiveAlpha X Ω F H lam η x₀ α₀ m ρ θ (k + 1) ∈ Set.Icc 0 1) :
    let α := ineIregAdaptiveAlpha X Ω F H lam η x₀ α₀ m ρ θ
    ineIregDelta X Ω F H α lam η x₀ (k + 1) / η (k + 1) ≤ 2 * θ ^ (k + 1) := by
  intro α
  set d := ‖ineIregX X Ω F H α lam η x₀ (k + 1) - ineIregX X Ω F H α lam η x₀ k‖ ^ 2
  have hα_div_le : α (k + 1) / η (k + 1) ≤ θ ^ (k + 1) / (d + ρ) := by
    have hsucc := ineIregAdaptiveAlpha_succ X Ω F H lam η x₀ α₀ m ρ θ k
    change α (k + 1) = _ at hsucc
    rw [hsucc, ite_eq_right_iff.mpr fun hlt ↦ (hlt.not_ge hkm).elim,
      mul_div_cancel_left₀ _ (hη_pos (k + 1)).ne']
    exact min_le_left _ _
  have hprod_le : (α (k + 1) / η (k + 1)) * d ≤ θ ^ (k + 1) := by
    nlinarith [(le_div_iff₀ (by positivity : 0 < d + ρ)).mp hα_div_le,
      div_nonneg hα_mem.1 (hη_pos (k + 1)).le]
  have hdelta_eq : ineIregDelta X Ω F H α lam η x₀ (k + 1) / η (k + 1) =
      (1 + α (k + 1)) * ((α (k + 1) / η (k + 1)) * d) := by
    rw [ineIregDelta_def, ineIregXPrev_succ]
    change (α (k + 1) * (1 + α (k + 1)) * d) / η (k + 1) = _; ring
  rw [hdelta_eq]
  exact (mul_le_mul_of_nonneg_right (by linarith [hα_mem.2])
    (mul_nonneg (div_nonneg hα_mem.1 (hη_pos (k + 1)).le) (sq_nonneg _))).trans
    (mul_le_mul_of_nonneg_left hprod_le zero_le_two)

/-- Schedule properties of `ineIregAdaptiveAlpha` when $\{\eta_k\}$ is positive and nonincreasing,
$\alpha_0 \in [0, 1]$, $\rho > 0$, and $\theta \in (0, 1)$. -/
theorem ineIregAdaptiveAlpha_schedule_props {α₀ : ℝ} {m : ℕ} {ρ θ : ℝ}
    (hη_pos : ∀ k, 0 < η k) (hη_anti : Antitone η) (hα₀ : α₀ ∈ Set.Icc 0 1) (hρ : 0 < ρ)
    (hθ : θ ∈ Set.Ioo 0 1) :
    let α := ineIregAdaptiveAlpha X Ω F H lam η x₀ α₀ m ρ θ
    (∀ k, 0 ≤ α k) ∧ α 0 ∈ Set.Icc 0 1 ∧ Antitone (fun k ↦ α k / η k) ∧
      Summable (fun k ↦ ineIregDelta X Ω F H α lam η x₀ k / η k) := by
  intro α
  have hα_nonneg : ∀ k, 0 ≤ α k := fun k ↦ by
    induction k with
    | zero => exact hα₀.1
    | succ k ih =>
      dsimp only [α]; rw [ineIregAdaptiveAlpha_succ]; dsimp only; split_ifs
      · exact mul_nonneg (div_nonneg (hη_pos (k + 1)).le (hη_pos k).le) ih
      · exact mul_nonneg (hη_pos (k + 1)).le (le_min
          (div_nonneg (pow_nonneg hθ.1.le (k + 1)) (by positivity))
          (div_nonneg ih (hη_pos k).le))
  have hα_anti : Antitone (fun k ↦ α k / η k) := antitone_nat_of_succ_le fun k ↦ by
    have hη_succ : η (k + 1) ≠ 0 := (hη_pos (k + 1)).ne'
    dsimp only [α]; rw [ineIregAdaptiveAlpha_succ]; dsimp only; split_ifs
    · exact (by field_simp [hη_succ, (hη_pos k).ne'] :
        (η (k + 1) / η k * α k) / η (k + 1) = α k / η k).le
    · rw [mul_div_cancel_left₀ _ hη_succ]; exact min_le_right _ _
  have hα_mem := (antitone_and_mem_Icc_of_antitone_div_eta hα_nonneg hη_pos hη_anti hα₀ hα_anti).2
  refine ⟨hα_nonneg, hα₀, hα_anti, (summable_nat_add_iff (m + 1)).mp ?_⟩
  refine Summable.of_nonneg_of_le
    (fun _ ↦ div_nonneg (ineIregDelta_nonneg (hα_nonneg _)) (hη_pos _).le) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hθ.1.le hθ.2).mul_left (2 * θ ^ (m + 1)))
  have hle : ineIregDelta X Ω F H α lam η x₀ (n + m + 1) / η (n + m + 1) ≤ 2 * θ ^ (n + m + 1) :=
    ineIregDelta_div_eta_ineIregAdaptiveAlpha_succ_le hη_pos hρ (k := n + m) (by omega)
      (hα_mem (n + m + 1))
  have hpow : 2 * θ ^ (n + m + 1) = (2 * θ ^ (m + 1)) * θ ^ n := by
    rw [show n + m + 1 = (m + 1) + n by omega, pow_add]; ring
  rwa [show n + (m + 1) = n + m + 1 by omega, ← hpow]

/-- Explicit geometric bound $\sum_{k=0}^\infty \delta_k / \eta_k \le 2 \theta / (1 - \theta)$ for
`ineIregAdaptiveAlpha` when $m = 0$. -/
theorem tsum_ineIregDelta_div_eta_ineIregAdaptiveAlpha_zero_le {α₀ ρ θ : ℝ}
    (hη_pos : ∀ k, 0 < η k) (hη_anti : Antitone η) (hα₀ : α₀ ∈ Set.Icc 0 1) (hρ : 0 < ρ)
    (hθ : θ ∈ Set.Ioo 0 1) :
    let α := ineIregAdaptiveAlpha X Ω F H lam η x₀ α₀ 0 ρ θ
    (∑' k, ineIregDelta X Ω F H α lam η x₀ k / η k) ≤ 2 * θ / (1 - θ) := by
  intro α
  obtain ⟨hα_nonneg, _, hα_anti, hsum⟩ :=
    ineIregAdaptiveAlpha_schedule_props (X := X) (Ω := Ω) (F := F) (H := H) (lam := lam)
      (x₀ := x₀) (m := 0) hη_pos hη_anti hα₀ hρ hθ
  have hα_mem := (antitone_and_mem_Icc_of_antitone_div_eta hα_nonneg hη_pos hη_anti hα₀ hα_anti).2
  rw [hsum.tsum_eq_zero_add, ineIregDelta_zero, zero_div, zero_add]
  calc (∑' k, ineIregDelta X Ω F H α lam η x₀ (k + 1) / η (k + 1))
      ≤ ∑' k : ℕ, (2 * θ) * θ ^ k := by
        refine ((summable_nat_add_iff 1).mpr hsum).tsum_le_tsum (fun k ↦ ?_)
          ((summable_geometric_of_lt_one hθ.1.le hθ.2).mul_left (2 * θ))
        have hle : ineIregDelta X Ω F H α lam η x₀ (k + 1) / η (k + 1) ≤ 2 * θ ^ (k + 1) :=
          ineIregDelta_div_eta_ineIregAdaptiveAlpha_succ_le hη_pos hρ (k := k) (Nat.zero_le _)
            (hα_mem (k + 1))
        rwa [pow_succ, show 2 * (θ ^ k * θ) = (2 * θ) * θ ^ k by ring] at hle
    _ = 2 * θ / (1 - θ) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hθ.1.le hθ.2, div_eq_mul_inv]

/-- Under constant regularization $\eta_k \equiv \eta_{\mathrm{Const}} > 0$ on a closed convex
bounded set $X$ with $x_0 \in X$, if $\{\xi_k\}$ is nonincreasing, summable, and valued in
$[0, 1]$, then `α := ineIregShiftedAlpha ξ m` satisfies all inertial schedule conditions. -/
theorem ineIregShiftedAlpha_schedule_props [CompleteSpace E] {ηConst : ℝ} {ξ : ℕ → ℝ} {m : ℕ}
    (hηConst : 0 < ηConst) (hη : ∀ k, η k = ηConst)
    (hξ_anti : Antitone ξ) (hξ_mem : ∀ k, ξ k ∈ Set.Icc 0 1) (hξ_sum : Summable ξ)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hx₀ : x₀ ∈ X) :
    let α := ineIregShiftedAlpha ξ m
    (∀ k, 0 ≤ α k) ∧ α 0 ∈ Set.Icc 0 1 ∧ Antitone (fun k ↦ α k / η k) ∧
      Summable (ineIregDelta X Ω F H α lam η x₀) ∧
      Summable (fun k ↦ ineIregDelta X Ω F H α lam η x₀ k / η k) := by
  intro α
  have hα_mem : ∀ k, α k ∈ Set.Icc 0 1 := fun k ↦ by
    dsimp only [α, ineIregShiftedAlpha]; split_ifs <;> exact hξ_mem _
  have hα_anti : Antitone α := fun i j hij ↦ by
    dsimp only [α, ineIregShiftedAlpha]; split_ifs with hjm him him
    · exact le_rfl
    · omega
    · exact hξ_anti (Nat.zero_le (j - m))
    · exact hξ_anti (Nat.sub_le_sub_right hij m)
  have hαη_anti : Antitone (fun k ↦ α k / η k) := fun i j hij ↦ by
    dsimp only; rw [hη i, hη j]; exact div_le_div_of_nonneg_right (hα_anti hij) hηConst.le
  have hα_sum : Summable α :=
    (summable_nat_add_iff m).mp (by simpa [α, ineIregShiftedAlpha_apply] using hξ_sum)
  have hdelta_sum : Summable (ineIregDelta X Ω F H α lam η x₀) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ineIregDelta_nonneg (hα_mem k).1) (fun k ↦ ?_)
      (hα_sum.mul_left (2 * Metric.diam X ^ 2))
    have hdisp := norm_ineIregX_sub_ineIregXPrev_sq_le_diam_sq (Ω := Ω) (F := F) (H := H)
      (α := α) (lam := lam) (η := η) hX_closed hX_conv hX_bdd hx₀ k
    have h1 : α k * (1 + α k) ≤ α k * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [(hα_mem k).2]) (hα_mem k).1
    rw [ineIregDelta_def]
    exact ((mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hdisp (mul_nonneg (hα_mem k).1 zero_le_two))).trans_eq (by ring)
  exact ⟨fun k ↦ (hα_mem k).1, hα_mem 0, hαη_anti, hdelta_sum,
    by simpa only [hη] using hdelta_sum.div_const ηConst⟩

/-- For $\alpha_k \equiv 0$, the series $\sum_{k=0}^\infty \delta_k / \eta_k$ vanishes. -/
@[simp]
theorem tsum_ineIregDelta_div_eta_zero (X Ω : Set E) (F H : E → E) (lam η : ℕ → ℝ) (x₀ : E) :
    (∑' k, ineIregDelta X Ω F H (fun _ ↦ 0) lam η x₀ k / η k) = 0 := by
  simp [ineIregDelta_of_alpha_eq_zero]

/-- Non-inertial schedule constructor when $\alpha_k \equiv 0$. -/
theorem isMonotoneSchedule_zero (X Ω : Set E) (F H : E → E) {L_F L_H : ℝ} {lam η : ℕ → ℝ}
    (x₀ : E) {lamLow lamHigh : ℝ} (hη_pos : ∀ k, 0 < η k) (hη_anti : Antitone η)
    (hlam : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh) :
    IsMonotoneSchedule X Ω F H L_F L_H (fun _ ↦ 0) lam η x₀ lamLow lamHigh :=
  ⟨fun _ ↦ le_rfl, hη_pos, hη_anti, ⟨le_rfl, zero_le_one⟩, fun _ _ _ ↦ by simp, hlam,
    by simpa only [ineIregDelta_of_alpha_eq_zero, zero_div] using summable_zero⟩

end ConstructiveSchedules

/-! ### Stepsize-weighted ergodic mean -/

/-- Cumulative stepsize sum $\Lambda_k = \sum_{j=0}^{k-1} \lambda_j$. -/
def ineIregLambdaSum (lam : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, lam j

/-- Explicit formula for `ineIregLambdaSum`. -/
theorem ineIregLambdaSum_def (lam : ℕ → ℝ) (k : ℕ) :
    ineIregLambdaSum lam k = ∑ j ∈ Finset.range k, lam j := by rfl

@[simp, grind =]
theorem ineIregLambdaSum_zero (lam : ℕ → ℝ) : ineIregLambdaSum lam 0 = 0 := by
  simp [ineIregLambdaSum_def]

/-- Lower bound $\underline{\lambda} k \le \Lambda_k$ whenever $\lambda_j \ge \underline{\lambda}$
for all $j < k$. -/
theorem lamLow_mul_le_ineIregLambdaSum {lam : ℕ → ℝ} {lamLow : ℝ} {k : ℕ}
    (hlam : ∀ j < k, lamLow ≤ lam j) : lamLow * (k : ℝ) ≤ ineIregLambdaSum lam k := by
  rw [ineIregLambdaSum_def, show lamLow * (k : ℝ) = ∑ _j ∈ Finset.range k, lamLow by
    simp [mul_comm]]
  exact Finset.sum_le_sum fun j hj ↦ hlam j (Finset.mem_range.mp hj)

/-- Positivity `0 < ineIregLambdaSum lam k` for $k \ge 1$. -/
theorem ineIregLambdaSum_pos {lam : ℕ → ℝ} {lamLow : ℝ} {k : ℕ} (hlamLow : 0 < lamLow)
    (hlam : ∀ j < k, lamLow ≤ lam j) (hk : 1 ≤ k) : 0 < ineIregLambdaSum lam k :=
  (mul_pos hlamLow (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk))).trans_le
    (lamLow_mul_le_ineIregLambdaSum hlam)

section ErgodicMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Stepsize-weighted ergodic mean $\overline{y}_k$ of the midpoint iterates of `IneIREG`. -/
noncomputable def ineIregErgodicY (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E)
    (k : ℕ) : E :=
  (ineIregLambdaSum lam k)⁻¹ • ∑ j ∈ Finset.range k, lam j • ineIregY X Ω F H α lam η x₀ j

/-- Explicit formula for `ineIregErgodicY`. -/
theorem ineIregErgodicY_def (X Ω : Set E) (F H : E → E) (α lam η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    ineIregErgodicY X Ω F H α lam η x₀ k = (ineIregLambdaSum lam k)⁻¹ •
      ∑ j ∈ Finset.range k, lam j • ineIregY X Ω F H α lam η x₀ j := by rfl

/-- For $\Lambda_k > 0$ and nonnegative stepsizes, $\overline{y}_k \in X$. -/
theorem ineIregErgodicY_mem [CompleteSpace E] {X Ω : Set E} {F H : E → E} {α lam η : ℕ → ℝ}
    {x₀ : E} {k : ℕ} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hlam_nonneg : ∀ j < k, 0 ≤ lam j) (hΛ : 0 < ineIregLambdaSum lam k) :
    ineIregErgodicY X Ω F H α lam η x₀ k ∈ X := by
  rw [ineIregErgodicY_def, Finset.smul_sum]; simp only [smul_smul]
  refine hX_conv.sum_mem
    (fun j hj ↦ mul_nonneg (inv_nonneg.mpr hΛ.le) (hlam_nonneg j (Finset.mem_range.mp hj))) ?_
    (fun j _ ↦ ineIregY_mem hX_ne hX_closed hX_conv j)
  rw [← Finset.mul_sum, ← ineIregLambdaSum_def, inv_mul_cancel₀ hΛ.ne']

private theorem inner_ineIregErgodicY_sub {X Ω : Set E} {F H : E → E} {α lam η : ℕ → ℝ}
    {x₀ u x : E} {k : ℕ} (hΛ : ineIregLambdaSum lam k ≠ 0) :
    ⟪u, ineIregErgodicY X Ω F H α lam η x₀ k - x⟫_ℝ =
      (∑ j ∈ Finset.range k, lam j * ⟪u, ineIregY X Ω F H α lam η x₀ j - x⟫_ℝ) /
        ineIregLambdaSum lam k := by
  rw [ineIregErgodicY_def, inner_sub_right, real_inner_smul_right, inner_sum, div_eq_inv_mul]
  have h1 : ⟪u, x⟫_ℝ = (ineIregLambdaSum lam k)⁻¹ * ∑ j ∈ Finset.range k, lam j * ⟪u, x⟫_ℝ := by
    rw [← Finset.sum_mul, ← ineIregLambdaSum_def, inv_mul_cancel_left₀ hΛ]
  conv_lhs => rhs; rw [h1]
  rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right, ← mul_sub, ← inner_sub_right]

end ErgodicMean

/-! ### Optimality and feasibility bounds for the ergodic mean -/

private def prevSeq (b : ℕ → ℝ) : ℕ → ℝ | 0 => b 0 | j + 1 => b j

private theorem sum_range_inertial_telescope {u uPrev w c : ℕ → ℝ} {D2 : ℝ}
    (hu0 : uPrev 0 = u 0) (hu_succ : ∀ j, uPrev (j + 1) = u j)
    (hu_nonneg : ∀ j, 0 ≤ u j) (hu_le : ∀ j, u j ≤ D2)
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_mono : Monotone w)
    (hc_nonneg : ∀ j, 0 ≤ c j) (hc_anti : Antitone c) (hcw0 : c 0 ≤ w 0) (k : ℕ) :
    (∑ j ∈ Finset.range k, (w j * (u j - u (j + 1)) + c j * (u j - uPrev j))) ≤ w k * D2 := by
  have huPrev_le : ∀ j, uPrev j ≤ D2 :=
    fun | 0 => hu0.trans_le (hu_le 0) | j + 1 => (hu_succ j).trans_le (hu_le j)
  have hcPrev_le : ∀ j, c j ≤ prevSeq c j :=
    fun | 0 => le_rfl | j + 1 => hc_anti (Nat.le_succ j)
  have hcPrev_nonneg : ∀ j, 0 ≤ prevSeq c j := fun | 0 => hc_nonneg 0 | j + 1 => hc_nonneg j
  set L : ℕ → ℝ := fun j ↦ w j * u j - prevSeq c j * uPrev j - (w j - prevSeq c j) * D2
  have hstep : ∀ j, w j * (u j - u (j + 1)) + c j * (u j - uPrev j) ≤ L j - L (j + 1) :=
    fun j ↦ by
      have hdiff : L j - L (j + 1) =
          w j * (u j - u (j + 1)) + c j * (u j - uPrev j) +
            (w (j + 1) - w j) * (D2 - u (j + 1)) + (prevSeq c j - c j) * (D2 - uPrev j) := by
        have hc_s : prevSeq c (j + 1) = c j := rfl
        dsimp only [L]; rw [hc_s, hu_succ j]; ring
      linarith [mul_nonneg (sub_nonneg.mpr (hw_mono (Nat.le_succ j)))
          (sub_nonneg.mpr (hu_le (j + 1))),
        mul_nonneg (sub_nonneg.mpr (hcPrev_le j)) (sub_nonneg.mpr (huPrev_le j))]
  have hsum := (Finset.sum_le_sum fun j _ ↦ hstep j).trans_eq (Finset.sum_range_sub' L k)
  have hL0 : L 0 ≤ 0 := by
    have heq : L 0 = (w 0 - c 0) * (u 0 - D2) := by dsimp only [L, prevSeq]; rw [hu0]; ring
    exact heq.trans_le
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hcw0) (sub_nonpos.mpr (hu_le 0)))
  have hLk : -L k ≤ w k * D2 := by
    have heq : -L k = w k * D2 - w k * u k - prevSeq c k * (D2 - uPrev k) := by
      dsimp only [L]; ring
    linarith [mul_nonneg (hw_nonneg k) (hu_nonneg k),
      mul_nonneg (hcPrev_nonneg k) (sub_nonneg.mpr (huPrev_le k))]
  linarith

private theorem div_ineIregLambdaSum_le {lam : ℕ → ℝ} {lamLow S N : ℝ} {k : ℕ}
    (hlamLow : 0 < lamLow) (hk : 0 < (k : ℝ))
    (hΛ_lb : lamLow * (k : ℝ) ≤ ineIregLambdaSum lam k) (hN : 0 ≤ N) (h2 : 2 * S ≤ N) :
    S / ineIregLambdaSum lam k ≤ N / (2 * lamLow * (k : ℝ)) := by
  have hΛ_pos : 0 < ineIregLambdaSum lam k := (mul_pos hlamLow hk).trans_le hΛ_lb
  rw [div_le_div_iff₀ hΛ_pos (by positivity)]
  linarith [mul_le_mul_of_nonneg_right h2 (mul_pos hlamLow hk).le,
    mul_le_mul_of_nonneg_left hΛ_lb hN]

section OptimalityAndFeasibility

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {X Ω domF domH : Set E} {F H : E → E} {L_F L_H : ℝ} {α lam η : ℕ → ℝ} {x₀ : E}
  {lamLow lamHigh : ℝ}

private theorem two_mul_lam_inner_F_add_H_le {x : E}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H)
    (hsched : IsMonotoneSchedule X Ω F H L_F L_H α lam η x₀ lamLow lamHigh) (hx : x ∈ X) (j : ℕ) :
    2 * lam j * ⟪F x, ineIregY X Ω F H α lam η x₀ j - x⟫_ℝ +
      2 * lam j * η j * ⟪H x, ineIregY X Ω F H α lam η x₀ j - x⟫_ℝ ≤
      ineIregPhi X Ω F H α lam η x₀ x j - ineIregPhi X Ω F H α lam η x₀ x (j + 1) +
        α j * (ineIregPhi X Ω F H α lam η x₀ x j - ineIregPhiPrev X Ω F H α lam η x₀ x j) +
        ineIregDelta X Ω F H α lam η x₀ j := by
  set yj := ineIregY X Ω F H α lam η x₀ j
  have hyj_X : yj ∈ X := ineIregY_mem hp.X_nonempty hp.X_isClosed hp.X_convex j
  have hF_mono : ⟪F x, yj - x⟫_ℝ ≤ ⟪F yj, yj - x⟫_ℝ := by
    have hm := hp.monoF yj (hp.X_subset_domF hyj_X) x (hp.X_subset_domF hx)
    rw [inner_sub_left] at hm; linarith
  have hH_mono : ⟪H x, yj - x⟫_ℝ ≤ ⟪H yj, yj - x⟫_ℝ := by
    have hm := hp.monoH yj (hp.X_subset_domH hyj_X) x (hp.X_subset_domH hx)
    rw [inner_sub_left] at hm; linarith
  have hlam_pos := hsched.2.2.2.2.2.1.lam_pos j
  have hη_pos := hsched.2.1 j
  have hterm1 := mul_nonneg (hsched.2.2.2.2.2.1.one_sub_sq_mul_lipConst_sq_nonneg hp.LF_pos
    hp.LH_pos hsched.2.1 hsched.2.2.1 j) (sq_nonneg ‖ineIregW X Ω F H α lam η x₀ j - yj‖)
  linarith [mul_le_mul_of_nonneg_left hF_mono (by positivity : 0 ≤ 2 * lam j),
    mul_le_mul_of_nonneg_left hH_mono (by positivity : 0 ≤ 2 * lam j * η j),
    hp.ineIreg_norm_sub_sq_sub_ge (α := α) (x₀ := x₀) hlam_pos.le hη_pos.le hx,
    norm_ineIregW_sub_sq X Ω F H α lam η x₀ x j,
    (ineIregPhi_def X Ω F H α lam η x₀ x (j + 1)).symm]

private theorem two_mul_sum_lam_inner_H_le {x : E}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hsched : IsMonotoneSchedule X Ω F H L_F L_H α lam η x₀ lamLow lamHigh)
    (hx : x ∈ lowerLevelSolSet X F) (k : ℕ) :
    2 * (∑ j ∈ Finset.range k, lam j * ⟪H x, ineIregY X Ω F H α lam η x₀ j - x⟫_ℝ) ≤
      Metric.diam X ^ 2 / η k +
        ∑ j ∈ Finset.range k, ineIregDelta X Ω F H α lam η x₀ j / η j := by
  have hx_X : x ∈ X := lowerLevelSolSet_subset X F hx
  set φ := ineIregPhi X Ω F H α lam η x₀ x; set φPrev := ineIregPhiPrev X Ω F H α lam η x₀ x
  have hstep : ∀ j, 2 * (lam j * ⟪H x, ineIregY X Ω F H α lam η x₀ j - x⟫_ℝ) ≤
      ((1 / η j) * (φ j - φ (j + 1)) + (α j / η j) * (φ j - φPrev j)) +
        ineIregDelta X Ω F H α lam η x₀ j / η j := fun j ↦ by
    have hyj_X := ineIregY_mem (X := X) (Ω := Ω) (F := F) (H := H) (α := α) (lam := lam) (η := η)
      (x₀ := x₀) hp.X_nonempty hp.X_isClosed hp.X_convex j
    have hFx : 0 ≤ 2 * lam j * ⟪F x, ineIregY X Ω F H α lam η x₀ j - x⟫_ℝ :=
      mul_nonneg (mul_nonneg zero_le_two (hsched.2.2.2.2.2.1.lam_pos j).le)
        ((mem_lowerLevelSolSet_iff.mp hx).inner_nonneg hyj_X)
    have hbase := two_mul_lam_inner_F_add_H_le hp hsched hx_X j
    rw [show ((1 / η j) * (φ j - φ (j + 1)) + (α j / η j) * (φ j - φPrev j)) +
        ineIregDelta X Ω F H α lam η x₀ j / η j =
      (φ j - φ (j + 1) + α j * (φ j - φPrev j) + ineIregDelta X Ω F H α lam η x₀ j) / η j by ring]
    exact (le_div_iff₀ (hsched.2.1 j)).mpr (by linarith)
  have htel := sum_range_inertial_telescope
    (ineIregPhiPrev_zero_eq_ineIregPhi_zero X Ω F H α lam η x₀ x)
    (ineIregPhiPrev_succ X Ω F H α lam η x₀ x) (ineIregPhi_nonneg X Ω F H α lam η x₀ x)
    (ineIregPhi_le_diam_sq hp.X_isClosed hp.X_convex hX_bdd hx₀ hx_X)
    (fun j ↦ (one_div_pos.mpr (hsched.2.1 j)).le)
    (fun i j hij ↦ one_div_le_one_div_of_le (hsched.2.1 j) (hsched.2.2.1 hij))
    (fun j ↦ div_nonneg (hsched.alpha_nonneg j) (hsched.2.1 j).le) hsched.alpha_div_eta_antitone
    (div_le_div_of_nonneg_right hsched.alpha_zero_mem.2 (hsched.2.1 0).le) k
  rw [one_div_mul_eq_div] at htel
  have hsum := (Finset.sum_le_sum (s := Finset.range k) fun j _ ↦ hstep j).trans_eq
    Finset.sum_add_distrib
  rw [Finset.mul_sum]; linarith

/-- General ergodic optimality bounds on $Q = \mathrm{lowerLevelSolSet}(X, F)$ for $k \ge 1$. -/
theorem dualGap_ergodicY_optimality (hp : IsBilevelVIP X Ω domF domH F H L_F L_H)
    (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hsched : IsMonotoneSchedule X Ω F H L_F L_H α lam η x₀ lamLow lamHigh)
    {k : ℕ} (hk : 1 ≤ k) :
    -opNormSup H (lowerLevelSolSet X F) *
        Metric.infDist (ineIregErgodicY X Ω F H α lam η x₀ k) (lowerLevelSolSet X F) ≤
      dualGap H (lowerLevelSolSet X F) (ineIregErgodicY X Ω F H α lam η x₀ k) ∧
    dualGap H (lowerLevelSolSet X F) (ineIregErgodicY X Ω F H α lam η x₀ k) ≤
      1 / ((k : ℝ) * η k) * (Metric.diam X ^ 2 / (2 * lamLow)) +
        (∑ j ∈ Finset.range k, ineIregDelta X Ω F H α lam η x₀ j / η j) / (k : ℝ) *
          (1 / (2 * lamLow)) := by
  refine ⟨neg_opNormSup_mul_infDist_le_dualGap_of_isBounded_of_lipschitz hp.solSet_nonempty
    (isBounded_lowerLevelSolSet hX_bdd F) hp.solSet_subset_domH hp.LH_pos.le hp.lipH _,
    dualGap_le_of_forall_le hp.solSet_nonempty fun x hx ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hlam := hsched.2.2.2.2.2.1
  have hηk_pos := hsched.2.1 k
  have hΛ_pos := ineIregLambdaSum_pos hlam.lamLow_pos (fun j _ ↦ hlam.lamLow_le j) hk
  have hnum_nn : 0 ≤ Metric.diam X ^ 2 / η k +
      ∑ j ∈ Finset.range k, ineIregDelta X Ω F H α lam η x₀ j / η j :=
    add_nonneg (div_nonneg (sq_nonneg _) hηk_pos.le) (Finset.sum_nonneg fun j _ ↦
      div_nonneg (ineIregDelta_nonneg (hsched.alpha_nonneg j)) (hsched.2.1 j).le)
  rw [inner_ineIregErgodicY_sub hΛ_pos.ne']
  exact (div_ineIregLambdaSum_le hlam.lamLow_pos hk_pos
    (lamLow_mul_le_ineIregLambdaSum fun j _ ↦ hlam.lamLow_le j) hnum_nn
    (two_mul_sum_lam_inner_H_le hp hX_bdd hx₀ hsched hx k)).trans_eq
    (by field_simp [hk_pos.ne', hlam.lamLow_pos.ne', hηk_pos.ne'])

private theorem two_mul_sum_lam_inner_F_le {x : E}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hsched : IsMonotoneSchedule X Ω F H L_F L_H α lam η x₀ lamLow lamHigh)
    (hx : x ∈ X) (k : ℕ) :
    2 * (∑ j ∈ Finset.range k, lam j * ⟪F x, ineIregY X Ω F H α lam η x₀ j - x⟫_ℝ) ≤
      Metric.diam X ^ 2 + (∑ j ∈ Finset.range k, ineIregDelta X Ω F H α lam η x₀ j) +
        2 * (∑ j ∈ Finset.range k, η j) * (lamHigh * opNormSup H X * Metric.diam X) := by
  set D := Metric.diam X; set C_H := opNormSup H X
  set φ := ineIregPhi X Ω F H α lam η x₀ x; set φPrev := ineIregPhiPrev X Ω F H α lam η x₀ x
  have hHx_le : ‖H x‖ ≤ C_H :=
    norm_le_opNormSup_of_isBounded_of_lipschitz hX_bdd hp.X_subset_domH hp.LH_pos.le hp.lipH hx
  have hCH_nn : 0 ≤ C_H := opNormSup_nonneg H X; have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have hstep : ∀ j, 2 * (lam j * ⟪F x, ineIregY X Ω F H α lam η x₀ j - x⟫_ℝ) ≤
      ((1 : ℝ) * (φ j - φ (j + 1)) + α j * (φ j - φPrev j)) +
        ineIregDelta X Ω F H α lam η x₀ j + 2 * η j * (lamHigh * C_H * D) := fun j ↦ by
    set yj := ineIregY X Ω F H α lam η x₀ j
    have hyj_X : yj ∈ X := ineIregY_mem hp.X_nonempty hp.X_isClosed hp.X_convex j
    have hη_pos := hsched.2.1 j; have hlam_pos := hsched.2.2.2.2.2.1.lam_pos j
    have h1 : -⟪H x, yj - x⟫_ℝ ≤ ‖H x‖ * ‖yj - x‖ := by
      simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-H x) (yj - x)
    have hcs := h1.trans (mul_le_mul hHx_le
      (dist_eq_norm yj x ▸ Metric.dist_le_diam_of_mem hX_bdd hyj_X hx) (norm_nonneg _) hCH_nn)
    nlinarith [two_mul_lam_inner_F_add_H_le hp hsched hx j,
      mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * η j * lam j),
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hsched.2.2.2.2.2.1.2.2.2 j).2 (by positivity : 0 ≤ 2 * η j))
        (mul_nonneg hCH_nn hD_nn)]
  have htel := sum_range_inertial_telescope
    (ineIregPhiPrev_zero_eq_ineIregPhi_zero X Ω F H α lam η x₀ x)
    (ineIregPhiPrev_succ X Ω F H α lam η x₀ x) (ineIregPhi_nonneg X Ω F H α lam η x₀ x)
    (ineIregPhi_le_diam_sq hp.X_isClosed hp.X_convex hX_bdd hx₀ hx)
    (fun _ ↦ zero_le_one) monotone_const hsched.alpha_nonneg hsched.alpha_antitone
    hsched.alpha_zero_mem.2 k
  rw [one_mul] at htel
  have hpull : (∑ j ∈ Finset.range k, 2 * η j * (lamHigh * C_H * D)) =
      2 * (∑ j ∈ Finset.range k, η j) * (lamHigh * C_H * D) := by
    rw [Finset.mul_sum, Finset.sum_mul]
  have hsum := (Finset.sum_le_sum (s := Finset.range k) fun j _ ↦ hstep j).trans_eq
    (by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hpull])
  rw [Finset.mul_sum]; linarith

/-- General ergodic feasibility bounds on $X$ for $k \ge 1$. -/
theorem dualGap_ergodicY_feasibility (hp : IsBilevelVIP X Ω domF domH F H L_F L_H)
    (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hsched : IsMonotoneSchedule X Ω F H L_F L_H α lam η x₀ lamLow lamHigh)
    {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ dualGap F X (ineIregErgodicY X Ω F H α lam η x₀ k) ∧
    dualGap F X (ineIregErgodicY X Ω F H α lam η x₀ k) ≤
      1 / (k : ℝ) * (Metric.diam X ^ 2 / (2 * lamLow)) +
        (∑ j ∈ Finset.range k, ineIregDelta X Ω F H α lam η x₀ j) / (k : ℝ) *
          (1 / (2 * lamLow)) +
        (∑ j ∈ Finset.range k, η j) / (k : ℝ) *
          (lamHigh * opNormSup H X * Metric.diam X / lamLow) := by
  have hlam := hsched.2.2.2.2.2.1
  have hΛ_pos := ineIregLambdaSum_pos hlam.lamLow_pos (fun j _ ↦ hlam.lamLow_le j) hk
  have hybar_mem := ineIregErgodicY_mem (X := X) (Ω := Ω) (F := F) (H := H) (α := α) (η := η)
    (x₀ := x₀) hp.X_nonempty hp.X_isClosed hp.X_convex (fun j _ ↦ (hlam.lam_pos j).le) hΛ_pos
  refine ⟨dualGap_nonneg_of_mem_of_isBounded_of_lipschitz hX_bdd hp.X_subset_domF hp.LF_pos.le
    hp.lipF hybar_mem, dualGap_le_of_forall_le hp.X_nonempty fun x hx ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hlamLow_pos := hlam.lamLow_pos
  have hlamHigh_pos := hlamLow_pos.trans_le hlam.lamLow_le_lamHigh
  have hSδ_nn := Finset.sum_nonneg (s := Finset.range k)
    fun j _ ↦ ineIregDelta_nonneg (X := X) (Ω := Ω) (F := F) (H := H) (lam := lam) (η := η)
      (x₀ := x₀) (hsched.alpha_nonneg j)
  have hSη_nn := Finset.sum_nonneg (s := Finset.range k) fun j _ ↦ (hsched.2.1 j).le
  have hCH := opNormSup_nonneg H X; have hD : 0 ≤ Metric.diam X := Metric.diam_nonneg
  rw [inner_ineIregErgodicY_sub hΛ_pos.ne']
  exact (div_ineIregLambdaSum_le hlamLow_pos hk_pos
    (lamLow_mul_le_ineIregLambdaSum fun j _ ↦ hlam.lamLow_le j) (by positivity)
    (two_mul_sum_lam_inner_F_le hp hX_bdd hx₀ hsched hx k)).trans_eq
    (by field_simp [hk_pos.ne', hlamLow_pos.ne'])

/-- Non-inertial specialization ($\alpha_k \equiv 0$) of the ergodic optimality bound. -/
theorem dualGap_ergodicY_optimality_zero (hp : IsBilevelVIP X Ω domF domH F H L_F L_H)
    (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X) (hη_pos : ∀ k, 0 < η k) (hη_anti : Antitone η)
    (hlam : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh) {k : ℕ} (hk : 1 ≤ k) :
    -opNormSup H (lowerLevelSolSet X F) *
        Metric.infDist (ineIregErgodicY X Ω F H (fun _ ↦ 0) lam η x₀ k) (lowerLevelSolSet X F) ≤
      dualGap H (lowerLevelSolSet X F) (ineIregErgodicY X Ω F H (fun _ ↦ 0) lam η x₀ k) ∧
    dualGap H (lowerLevelSolSet X F) (ineIregErgodicY X Ω F H (fun _ ↦ 0) lam η x₀ k) ≤
      1 / ((k : ℝ) * η k) * (Metric.diam X ^ 2 / (2 * lamLow)) := by
  simpa [ineIregDelta_of_alpha_eq_zero] using dualGap_ergodicY_optimality hp hX_bdd hx₀
    (isMonotoneSchedule_zero X Ω F H x₀ hη_pos hη_anti hlam) hk

/-- Non-inertial specialization ($\alpha_k \equiv 0$) of the ergodic feasibility bound. -/
theorem dualGap_ergodicY_feasibility_zero (hp : IsBilevelVIP X Ω domF domH F H L_F L_H)
    (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X) (hη_pos : ∀ k, 0 < η k) (hη_anti : Antitone η)
    (hlam : IsMonotoneStepsize L_F L_H lam η lamLow lamHigh) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ dualGap F X (ineIregErgodicY X Ω F H (fun _ ↦ 0) lam η x₀ k) ∧
    dualGap F X (ineIregErgodicY X Ω F H (fun _ ↦ 0) lam η x₀ k) ≤
      1 / (k : ℝ) * (Metric.diam X ^ 2 / (2 * lamLow)) +
        (∑ j ∈ Finset.range k, η j) / (k : ℝ) *
          (lamHigh * opNormSup H X * Metric.diam X / lamLow) := by
  simpa [ineIregDelta_of_alpha_eq_zero] using dualGap_ergodicY_feasibility hp hX_bdd hx₀
    (isMonotoneSchedule_zero X Ω F H x₀ hη_pos hη_anti hlam) hk

end OptimalityAndFeasibility

end Papers.arxiv_2507_16640
