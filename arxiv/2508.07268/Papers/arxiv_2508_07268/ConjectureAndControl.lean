module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kimura, Hirotaka Kuma, Yikan Liu,
   Kazunori Matsui, Masahiro Yamamoto, Zhenxing Yang, "Threshold dynamics in time-delay systems:
   polynomial β-control in a pressing process and connections to blow-up", arXiv:2508.07268,
   https://arxiv.org/abs/2508.07268. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07268.NondimDynamics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Threshold Conjecture, Initial-Velocity Monotonicity, and Velocity-Constrained Control

This module formalizes the explicit Euler discretization of the nondimensionalized DDE,
Conjecture 3.3 on the overshoot threshold $g(\beta)$, Proposition 3.4 proving strict initial-value
monotonicity on $(0, 2]$, the velocity-constrained $\beta$-control algorithm from Section 4,
Problems 4.1 and 4.2, and Remark 4.3 of Kimura et al. (`arXiv:2508.07268`).

## Main declarations

- `eulerStepNondim`: explicit Euler scheme \eqref{sys_discr} for the nondimensionalized DDE.
- `IsOvershootThreshold`, `OvershootThresholdConjecture`, and `thresholdVel`: Conjecture 3.3
  (`Conj:overshoot`) characterizing the unique threshold $g(\beta) \in (0, 1)$.
- `nondimSol_strictMono_w₀_Ioc_zero_two` and `isNondimSol_strictMono_w₀_Ioc_zero_two`:
  Proposition 3.4 proving $u(t; \beta, w_0) < u(t; \beta, \tilde{w}_0)$ for $0 < t \le 2$.
- `thresholdStroke`, `constrainedInitVel`, and `constrainedPressVelocity`: the constrained
  velocity law \eqref{new_press} and its exact piecewise branch decompositions.
- `eulerStepOldPress` and `eulerStepNewPress`: discrete Euler schemes for Problems 4.1 and 4.2.
- `idealReachTime` and `idealStopTime`: Remark 4.3 travel-time bounds.

## Source correspondence

- `\eqref{sys_discr}` (`eulerStepNondim`)
- Conjecture 3.3 (`\label{Conj:overshoot}`, `\eqref{cp1}`, `\eqref{gb}`, `\eqref{beta_incre}`,
  `IsOvershootThreshold`, `OvershootThresholdConjecture`, `thresholdVel`)
- Proposition 3.4 (`nondimSol_strictMono_w₀_Ioc_zero_two`,
  `isNondimSol_strictMono_w₀_Ioc_zero_two`)
- `\eqref{new_press}` (`thresholdStroke`, `constrainedInitVel`, `constrainedPressVelocity`,
  `constrainedPressVelocity_of_le_thresholdStroke`,
  `constrainedPressVelocity_of_gt_thresholdStroke_of_lt`,
  `constrainedPressVelocity_of_gt_thresholdStroke_of_le`)
- Problem 4.1 (`\label{old_sys}`, `\eqref{old_discr}`, `eulerStepOldPress`)
- Problem 4.2 (`\label{new_sys}`, `\eqref{new_discr}`, `eulerStepNewPress`)
- Remark 4.3 (`idealReachTime`, `idealStopTime`)

## Formalization Notes

- Section 4, line 485 of `beta-control-v5_arxiv.tex` writes $\vmax |(\ell - X)/\ell|^\beta$ in the
  second branch ($\ell > \ell_1$, $\ell_1 \ge \ell - X$), a typographical slip for
  $\vmax |(\ell - X)/\ell_1|^\beta$; see `constrainedPressVelocity_of_gt_thresholdStroke_of_le`
  and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_07268

open Set Filter
open scoped Topology

/-- Explicit Euler scheme \eqref{sys_discr} with step size $\Delta t = 1 / N$: $u_n = w_0 n / N$
for $0 \le n \le N$ and $u_{n+1} = u_n + (1 / N) w_0 \lvert 1 - u_{n - N} \rvert^\beta$ for
$n \ge N$. -/
noncomputable def eulerStepNondim (β w₀ : ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    if n + 1 ≤ N then w₀ * ((n + 1 : ℕ) : ℝ) / (N : ℝ)
    else eulerStepNondim β w₀ N n +
      (1 / (N : ℝ)) * (w₀ * |1 - eulerStepNondim β w₀ N (n - N)| ^ β)

lemma eulerStepNondim_of_le (β w₀ : ℝ) {N n : ℕ} (hn : n ≤ N) :
    eulerStepNondim β w₀ N n = w₀ * (n : ℝ) / (N : ℝ) := by
  cases n with
  | zero => simp [eulerStepNondim]
  | succ m =>
    simp only [eulerStepNondim, hn, ↓reduceIte]

lemma eulerStepNondim_succ_of_not_le (β w₀ : ℝ) {N n : ℕ} (hn : ¬ n + 1 ≤ N) :
    eulerStepNondim β w₀ N (n + 1) =
      eulerStepNondim β w₀ N n +
        (1 / (N : ℝ)) * (w₀ * |1 - eulerStepNondim β w₀ N (n - N)| ^ β) := by
  simp only [eulerStepNondim, hn, ↓reduceIte]

lemma eulerStepNondim_succ_of_ge (β w₀ : ℝ) {N n : ℕ} (hn : N ≤ n) :
    eulerStepNondim β w₀ N (n + 1) =
      eulerStepNondim β w₀ N n +
        (1 / (N : ℝ)) * (w₀ * |1 - eulerStepNondim β w₀ N (n - N)| ^ β) :=
  eulerStepNondim_succ_of_not_le β w₀ (not_le.mpr (Nat.lt_succ_of_le hn))

/-- Difference-quotient form of the nondimensional explicit Euler scheme \eqref{sys_discr} with
$\Delta t = 1 / N$. -/
theorem eulerStepNondim_diff_quot (β w₀ : ℝ) {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) :
    (eulerStepNondim β w₀ N (n + 1) - eulerStepNondim β w₀ N n) / (1 / (N : ℝ)) =
      w₀ * |1 - eulerStepNondim β w₀ N (n - N)| ^ β := by
  have hdt : (1 : ℝ) / (N : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [eulerStepNondim_succ_of_ge β w₀ hn, add_sub_cancel_left, mul_div_cancel_left₀ _ hdt]

theorem eulerStepNondim_nonneg {β w₀ : ℝ} (hw₀ : 0 ≤ w₀) (N : ℕ) :
    ∀ n : ℕ, 0 ≤ eulerStepNondim β w₀ N n
  | 0 => by simp [eulerStepNondim]
  | n + 1 => by
    by_cases hn : n + 1 ≤ N
    · rw [eulerStepNondim_of_le β w₀ hn]
      exact div_nonneg (mul_nonneg hw₀ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · rw [eulerStepNondim_succ_of_not_le β w₀ hn]
      refine add_nonneg (eulerStepNondim_nonneg hw₀ N n) ?_
      exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
        (mul_nonneg hw₀ (Real.rpow_nonneg (abs_nonneg _) _))

theorem eulerStepNondim_monotone {β w₀ : ℝ} (hw₀ : 0 ≤ w₀) (N : ℕ) :
    Monotone (eulerStepNondim β w₀ N) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  by_cases hn : n + 1 ≤ N
  · rw [eulerStepNondim_of_le β w₀ (Nat.le_of_succ_le hn), eulerStepNondim_of_le β w₀ hn]
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hw₀) (Nat.cast_nonneg _)
  · rw [eulerStepNondim_succ_of_not_le β w₀ hn]
    refine le_add_of_nonneg_right ?_
    exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
      (mul_nonneg hw₀ (Real.rpow_nonneg (abs_nonneg _) _))

/-- Predicate asserting that $g \in (0, 1)$ is the overshoot threshold for exponent $\beta$ in
Conjecture 3.3 (`Conj:overshoot`): solutions with $w_0 \in (g, 1)$ cross $1$ in finite time,
while solutions with $w_0 \in (0, g]$ remain strictly below $1$ and converge to $1$ as
$t \to \infty$. -/
def IsOvershootThreshold (β g : ℝ) : Prop :=
  g ∈ Ioo 0 1 ∧
    (∀ w₀ ∈ Ioo g 1, ∃ tStar > 0,
      (∀ t ∈ Ico 0 tStar, nondimSol β w₀ t < 1) ∧
        nondimSol β w₀ tStar = 1 ∧
        (∀ t > tStar, 1 < nondimSol β w₀ t)) ∧
    (∀ w₀ ∈ Ioc 0 g,
      (∀ t ≥ 0, nondimSol β w₀ t < 1) ∧
        Tendsto (nondimSol β w₀) atTop (nhds 1))

lemma isOvershootThreshold_iff (β g : ℝ) :
    IsOvershootThreshold β g ↔
      g ∈ Ioo 0 1 ∧
        (∀ w₀ ∈ Ioo g 1, ∃ tStar > 0,
          (∀ t ∈ Ico 0 tStar, nondimSol β w₀ t < 1) ∧
            nondimSol β w₀ tStar = 1 ∧
            (∀ t > tStar, 1 < nondimSol β w₀ t)) ∧
        (∀ w₀ ∈ Ioc 0 g,
          (∀ t ≥ 0, nondimSol β w₀ t < 1) ∧
            Tendsto (nondimSol β w₀) atTop (nhds 1)) :=
  Iff.rfl

/-- **Conjecture 3.3**: For every $\beta \ge 1$, there exists a unique
threshold $g(\beta) \in (0, 1)$ separating finite-time overshoot from asymptotic convergence to
$1$, and the comparison properties \eqref{cp1} and \eqref{beta_incre} hold. -/
def OvershootThresholdConjecture : Prop :=
  (∀ {β : ℝ}, 1 ≤ β → ∃! g, IsOvershootThreshold β g) ∧
    (∀ {β w₀ w₁ : ℝ}, 1 ≤ β → 0 < w₀ → w₀ < w₁ → w₁ < 1 →
      ∀ t > 0, nondimSol β w₀ t < nondimSol β w₁ t) ∧
    (∀ {β β₁ g g₁ : ℝ}, 1 ≤ β → β < β₁ →
      IsOvershootThreshold β g → IsOvershootThreshold β₁ g₁ →
      ∀ t > 0, nondimSol β g t < nondimSol β₁ g₁ t)

lemma overshootThresholdConjecture_iff :
    OvershootThresholdConjecture ↔
      (∀ {β : ℝ}, 1 ≤ β → ∃! g, IsOvershootThreshold β g) ∧
        (∀ {β w₀ w₁ : ℝ}, 1 ≤ β → 0 < w₀ → w₀ < w₁ → w₁ < 1 →
          ∀ t > 0, nondimSol β w₀ t < nondimSol β w₁ t) ∧
        (∀ {β β₁ g g₁ : ℝ}, 1 ≤ β → β < β₁ →
          IsOvershootThreshold β g → IsOvershootThreshold β₁ g₁ →
          ∀ t > 0, nondimSol β g t < nondimSol β₁ g₁ t) :=
  Iff.rfl

/-- The threshold initial velocity $g(\beta) \in (0, 1)$ provided by Conjecture 3.3. -/
noncomputable def thresholdVel (hConj : OvershootThresholdConjecture) {β : ℝ} (hβ : 1 ≤ β) : ℝ :=
  (hConj.1 hβ).choose

theorem thresholdVel_spec (hConj : OvershootThresholdConjecture) {β : ℝ} (hβ : 1 ≤ β) :
    IsOvershootThreshold β (thresholdVel hConj hβ) :=
  (hConj.1 hβ).choose_spec.1

theorem thresholdVel_unique (hConj : OvershootThresholdConjecture) {β g : ℝ} (hβ : 1 ≤ β)
    (hg : IsOvershootThreshold β g) :
    g = thresholdVel hConj hβ :=
  (hConj.1 hβ).choose_spec.2 g hg

theorem thresholdVel_mem_Ioo (hConj : OvershootThresholdConjecture) {β : ℝ} (hβ : 1 ≤ β) :
    thresholdVel hConj hβ ∈ Ioo 0 1 :=
  (thresholdVel_spec hConj hβ).1

/-- **Proposition 3.4**: For fixed $\beta \ge 1$ and $0 < w_0 < w_1 < 1$, the
nondimensional solution satisfies $u(t; \beta, w_0) < u(t; \beta, w_1)$ for all
$t \in (0, 2]$. -/
theorem nondimSol_strictMono_w₀_Ioc_zero_two {β w₀ w₁ : ℝ} (hβ : 1 ≤ β)
    (hw₀ : 0 < w₀) (hwlt : w₀ < w₁) (hw₁ : w₁ < 1) :
    ∀ t ∈ Ioc (0 : ℝ) 2, nondimSol β w₀ t < nondimSol β w₁ t := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hβ1 : β + 1 ≠ 0 := by linarith
  intro t ht
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [nondimSol_eq_linear β w₀ ht1, nondimSol_eq_linear β w₁ ht1]
    exact mul_lt_mul_of_pos_right hwlt ht.1
  · rw [nondimSol_eq_closed_form_Icc_one_two hβ_pos hw₀.le (hwlt.trans hw₁).le ht1.le ht.2,
      nondimSol_eq_closed_form_Icc_one_two hβ_pos (hw₀.trans hwlt).le hw₁.le ht1.le ht.2]
    set φ : ℝ → ℝ := fun w ↦ w + (1 - (1 - w * (t - 1)) ^ (β + 1)) / (β + 1)
    set φ' : ℝ → ℝ := fun w ↦ 1 + (t - 1) * (1 - w * (t - 1)) ^ β
    have hcont : ContinuousOn φ (Icc w₀ w₁) := by
      refine (continuous_id'.add ((continuous_const.sub ?_).div_const (β + 1))).continuousOn
      exact ((continuous_const.sub (continuous_id'.mul continuous_const)).rpow_const
        fun _ ↦ Or.inr (by linarith))
    have hdiff : ∀ w ∈ Ioo w₀ w₁, HasDerivAt φ (φ' w) w := by
      intro w hw
      have hw_pos : 0 < w := hw₀.trans hw.1
      have hw_lt : w < 1 := hw.2.trans hw₁
      have hpos : 0 < 1 - w * (t - 1) := by
        have : w * (t - 1) < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_right hw_pos.le (by linarith [ht.2])) hw_lt
        linarith
      have hinner : HasDerivAt (fun r : ℝ ↦ 1 - r * (t - 1)) (-(t - 1)) w := by
        have hd := (hasDerivAt_id w).mul_const (t - 1)
        have hsub := (hasDerivAt_const w (1 : ℝ)).sub hd
        refine hsub.congr_deriv ?_
        ring
      have hrpow : HasDerivAt ((fun x : ℝ ↦ x ^ (β + 1)) ∘ (fun r : ℝ ↦ 1 - r * (t - 1)))
          ((β + 1) * (1 - w * (t - 1)) ^ (β + 1 - 1) * (-(t - 1))) w :=
        (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp w hinner
      have hnum := (hasDerivAt_const w (1 : ℝ)).sub hrpow
      have hdiv := hnum.div_const (β + 1)
      have hadd := (hasDerivAt_id w).add hdiv
      refine hadd.congr_deriv ?_
      have hsub : β + 1 - 1 = β := by ring
      rw [hsub]
      dsimp [φ']
      field_simp [hβ1]
      ring
    rcases exists_hasDerivAt_eq_slope φ φ' hwlt hcont hdiff with ⟨ξ, hξ, hc⟩
    have hξ_pos : 0 < φ' ξ := by
      have hξ0 : 0 < ξ := hw₀.trans hξ.1
      have hξ1 : ξ < 1 := hξ.2.trans hw₁
      have hbase : 0 < 1 - ξ * (t - 1) := by
        have : ξ * (t - 1) < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_right hξ0.le (by linarith [ht.2])) hξ1
        linarith
      dsimp [φ']
      exact add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (sub_nonneg.mpr ht1.le) (Real.rpow_nonneg hbase.le _))
    have hslope_pos : 0 < (φ w₁ - φ w₀) / (w₁ - w₀) := hc.symm ▸ hξ_pos
    have hsub_pos : 0 < φ w₁ - φ w₀ :=
      (div_pos_iff_of_pos_right (sub_pos.mpr hwlt)).mp hslope_pos
    exact sub_pos.mp hsub_pos

/-- Corollary of Proposition 3.4 for arbitrary solutions $u, u_1$ of `IsNondimSol`. -/
theorem isNondimSol_strictMono_w₀_Ioc_zero_two {β w₀ w₁ : ℝ} {u u₁ : ℝ → ℝ} (hβ : 1 ≤ β)
    (hw₀ : 0 < w₀) (hwlt : w₀ < w₁) (hw₁ : w₁ < 1)
    (hu : IsNondimSol β w₀ u) (hu₁ : IsNondimSol β w₁ u₁) :
    ∀ t ∈ Ioc (0 : ℝ) 2, u t < u₁ t := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have heq1 := isNondimSol_eqOn β w₀ hu (isNondimSol_nondimSol hβ_pos)
  have heq2 := isNondimSol_eqOn β w₁ hu₁ (isNondimSol_nondimSol hβ_pos)
  intro t ht
  rw [heq1 ht.1.le, heq2 ht.1.le]
  exact nondimSol_strictMono_w₀_Ioc_zero_two hβ hw₀ hwlt hw₁ t ht

/-- Critical threshold stroke $\ell_1 := \tau \vmax / G$ separating unsaturated and saturated
initial velocity regimes in Section 4. -/
@[expose] noncomputable def thresholdStroke (τ vmax G : ℝ) : ℝ :=
  τ * vmax / G

lemma thresholdStroke_def (τ vmax G : ℝ) :
    thresholdStroke τ vmax G = τ * vmax / G :=
  rfl

/-- Constrained initial velocity $v_0 := \min\{\ell G / \tau, \vmax\}$ in \eqref{new_press}. -/
@[expose] noncomputable def constrainedInitVel (l τ vmax G : ℝ) : ℝ :=
  min (l * G / τ) vmax

lemma constrainedInitVel_def (l τ vmax G : ℝ) :
    constrainedInitVel l τ vmax G = min (l * G / τ) vmax :=
  rfl

/-- Constrained polynomial $\beta$-control velocity law \eqref{new_press}:
$V(X) = v_0 \lvert \min\{\ell_1, \ell - X\} / \min\{\ell_1, \ell\} \rvert^\beta$. -/
@[expose] noncomputable def constrainedPressVelocity (l τ vmax G β X : ℝ) : ℝ :=
  constrainedInitVel l τ vmax G *
    |min (thresholdStroke τ vmax G) (l - X) / min (thresholdStroke τ vmax G) l| ^ β

lemma constrainedPressVelocity_def (l τ vmax G β X : ℝ) :
    constrainedPressVelocity l τ vmax G β X =
      constrainedInitVel l τ vmax G *
        |min (thresholdStroke τ vmax G) (l - X) / min (thresholdStroke τ vmax G) l| ^ β :=
  rfl

/-- When $\ell \le \ell_1$ and $X \ge 0$, the constrained velocity law \eqref{new_press} reduces
to the unconstrained optimal $\beta$-control law with initial velocity $\ell G / \tau$. -/
theorem constrainedPressVelocity_of_le_thresholdStroke {l τ vmax G β X : ℝ}
    (hτ : 0 < τ) (hG : 0 < G) (hX : 0 ≤ X) (hl : l ≤ thresholdStroke τ vmax G) :
    constrainedPressVelocity l τ vmax G β X = pressVelocity (l * G / τ) l β X := by
  have hv₀ : constrainedInitVel l τ vmax G = l * G / τ := by
    rw [constrainedInitVel_def, min_eq_left]
    rw [thresholdStroke_def, le_div_iff₀ hG] at hl
    rw [div_le_iff₀ hτ]
    linarith [mul_comm τ vmax]
  have hden : min (thresholdStroke τ vmax G) l = l := min_eq_right hl
  have hnum : min (thresholdStroke τ vmax G) (l - X) = l - X :=
    min_eq_right (by linarith)
  rw [constrainedPressVelocity_def, hv₀, hden, hnum, pressVelocity_def]

/-- When $\ell > \ell_1$ and $\ell_1 < \ell - X$, the constrained velocity law \eqref{new_press}
operates at constant maximum velocity $\vmax$. -/
theorem constrainedPressVelocity_of_gt_thresholdStroke_of_lt {l τ vmax G β X : ℝ}
    (hτ : 0 < τ) (hvmax : 0 < vmax) (hG : 0 < G)
    (hl : thresholdStroke τ vmax G < l) (hX : thresholdStroke τ vmax G < l - X) :
    constrainedPressVelocity l τ vmax G β X = vmax := by
  have hℓ₁_pos : 0 < thresholdStroke τ vmax G := by
    rw [thresholdStroke_def]
    exact div_pos (mul_pos hτ hvmax) hG
  have hv₀ : constrainedInitVel l τ vmax G = vmax := by
    rw [constrainedInitVel_def, min_eq_right]
    rw [thresholdStroke_def, div_lt_iff₀ hG] at hl
    rw [le_div_iff₀ hτ]
    linarith [mul_comm τ vmax]
  have hden : min (thresholdStroke τ vmax G) l = thresholdStroke τ vmax G := min_eq_left hl.le
  have hnum : min (thresholdStroke τ vmax G) (l - X) = thresholdStroke τ vmax G :=
    min_eq_left hX.le
  rw [constrainedPressVelocity_def, hv₀, hden, hnum, div_self hℓ₁_pos.ne']
  simp

/-- When $\ell > \ell_1$ and $\ell_1 \ge \ell - X$, the constrained velocity law \eqref{new_press}
switches continuously to $\vmax \lvert (\ell - X) / \ell_1 \rvert^\beta$, matching optimal
$\beta$-control on the remaining stroke $\ell_1$. -/
theorem constrainedPressVelocity_of_gt_thresholdStroke_of_le {l τ vmax G β X : ℝ}
    (hτ : 0 < τ) (hG : 0 < G)
    (hl : thresholdStroke τ vmax G < l) (hX : l - X ≤ thresholdStroke τ vmax G) :
    constrainedPressVelocity l τ vmax G β X =
      vmax * |(l - X) / thresholdStroke τ vmax G| ^ β := by
  have hv₀ : constrainedInitVel l τ vmax G = vmax := by
    rw [constrainedInitVel_def, min_eq_right]
    rw [thresholdStroke_def, div_lt_iff₀ hG] at hl
    rw [le_div_iff₀ hτ]
    linarith [mul_comm τ vmax]
  have hden : min (thresholdStroke τ vmax G) l = thresholdStroke τ vmax G := min_eq_left hl.le
  have hnum : min (thresholdStroke τ vmax G) (l - X) = l - X := min_eq_right hX
  rw [constrainedPressVelocity_def, hv₀, hden, hnum]

/-- Explicit Euler recurrence for conventional linear press control (**Problem 4.1**,
\eqref{old_discr}): $x_n = v_0 n \Delta t$ for $0 \le n \le N$ and
$x_{n+1} = x_n + \Delta t \cdot v_0 \lvert (\ell - x_{n - N}) / \ell \rvert$ for $n \ge N$. -/
noncomputable def eulerStepOldPress (v₀ l dt : ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    if n + 1 ≤ N then v₀ * (((n + 1 : ℕ) : ℝ) * dt)
    else eulerStepOldPress v₀ l dt N n +
      dt * (v₀ * |(l - eulerStepOldPress v₀ l dt N (n - N)) / l|)

lemma eulerStepOldPress_of_le (v₀ l dt : ℝ) {N n : ℕ} (hn : n ≤ N) :
    eulerStepOldPress v₀ l dt N n = v₀ * ((n : ℝ) * dt) := by
  cases n with
  | zero => simp [eulerStepOldPress]
  | succ m =>
    simp only [eulerStepOldPress, hn, ↓reduceIte]

lemma eulerStepOldPress_succ_of_not_le (v₀ l dt : ℝ) {N n : ℕ} (hn : ¬ n + 1 ≤ N) :
    eulerStepOldPress v₀ l dt N (n + 1) =
      eulerStepOldPress v₀ l dt N n +
        dt * (v₀ * |(l - eulerStepOldPress v₀ l dt N (n - N)) / l|) := by
  simp only [eulerStepOldPress, hn, ↓reduceIte]

lemma eulerStepOldPress_succ_of_ge (v₀ l dt : ℝ) {N n : ℕ} (hn : N ≤ n) :
    eulerStepOldPress v₀ l dt N (n + 1) =
      eulerStepOldPress v₀ l dt N n +
        dt * (v₀ * |(l - eulerStepOldPress v₀ l dt N (n - N)) / l|) :=
  eulerStepOldPress_succ_of_not_le v₀ l dt (not_le.mpr (Nat.lt_succ_of_le hn))

/-- Difference-quotient form of Problem 4.1 (\eqref{old_discr}). -/
theorem eulerStepOldPress_diff_quot (v₀ l : ℝ) {dt : ℝ} (hdt : dt ≠ 0) {N n : ℕ} (hn : N ≤ n) :
    (eulerStepOldPress v₀ l dt N (n + 1) - eulerStepOldPress v₀ l dt N n) / dt =
      v₀ * |(l - eulerStepOldPress v₀ l dt N (n - N)) / l| := by
  rw [eulerStepOldPress_succ_of_ge v₀ l dt hn, add_sub_cancel_left, mul_div_cancel_left₀ _ hdt]

theorem eulerStepOldPress_nonneg {v₀ l dt : ℝ} (hv₀ : 0 ≤ v₀) (hdt : 0 ≤ dt) (N : ℕ) :
    ∀ n : ℕ, 0 ≤ eulerStepOldPress v₀ l dt N n
  | 0 => by simp [eulerStepOldPress]
  | n + 1 => by
    by_cases hn : n + 1 ≤ N
    · rw [eulerStepOldPress_of_le v₀ l dt hn]
      exact mul_nonneg hv₀ (mul_nonneg (Nat.cast_nonneg _) hdt)
    · rw [eulerStepOldPress_succ_of_not_le v₀ l dt hn]
      refine add_nonneg (eulerStepOldPress_nonneg hv₀ hdt N n) ?_
      exact mul_nonneg hdt (mul_nonneg hv₀ (abs_nonneg _))

theorem eulerStepOldPress_monotone {v₀ l dt : ℝ} (hv₀ : 0 ≤ v₀) (hdt : 0 ≤ dt) (N : ℕ) :
    Monotone (eulerStepOldPress v₀ l dt N) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  by_cases hn : n + 1 ≤ N
  · rw [eulerStepOldPress_of_le v₀ l dt (Nat.le_of_succ_le hn), eulerStepOldPress_of_le v₀ l dt hn]
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hdt) hv₀
  · rw [eulerStepOldPress_succ_of_not_le v₀ l dt hn]
    exact le_add_of_nonneg_right (mul_nonneg hdt (mul_nonneg hv₀ (abs_nonneg _)))

/-- Explicit Euler recurrence for velocity-constrained polynomial $\beta$-control (**Problem 4.2**,
\eqref{new_discr}): $x_n = v_0 n \Delta t$ for $0 \le n \le N$ and
$x_{n+1} = x_n + \Delta t \cdot V(x_{n - N})$ for $n \ge N$. -/
noncomputable def eulerStepNewPress (l τ vmax G β dt : ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    if n + 1 ≤ N then constrainedInitVel l τ vmax G * (((n + 1 : ℕ) : ℝ) * dt)
    else eulerStepNewPress l τ vmax G β dt N n +
      dt * constrainedPressVelocity l τ vmax G β (eulerStepNewPress l τ vmax G β dt N (n - N))

lemma eulerStepNewPress_of_le (l τ vmax G β dt : ℝ) {N n : ℕ} (hn : n ≤ N) :
    eulerStepNewPress l τ vmax G β dt N n =
      constrainedInitVel l τ vmax G * ((n : ℝ) * dt) := by
  cases n with
  | zero => simp [eulerStepNewPress]
  | succ m =>
    simp only [eulerStepNewPress, hn, ↓reduceIte]

lemma eulerStepNewPress_succ_of_not_le (l τ vmax G β dt : ℝ) {N n : ℕ} (hn : ¬ n + 1 ≤ N) :
    eulerStepNewPress l τ vmax G β dt N (n + 1) =
      eulerStepNewPress l τ vmax G β dt N n +
        dt * constrainedPressVelocity l τ vmax G β
          (eulerStepNewPress l τ vmax G β dt N (n - N)) := by
  simp only [eulerStepNewPress, hn, ↓reduceIte]

lemma eulerStepNewPress_succ_of_ge (l τ vmax G β dt : ℝ) {N n : ℕ} (hn : N ≤ n) :
    eulerStepNewPress l τ vmax G β dt N (n + 1) =
      eulerStepNewPress l τ vmax G β dt N n +
        dt * constrainedPressVelocity l τ vmax G β
          (eulerStepNewPress l τ vmax G β dt N (n - N)) :=
  eulerStepNewPress_succ_of_not_le l τ vmax G β dt (not_le.mpr (Nat.lt_succ_of_le hn))

/-- Difference-quotient form of Problem 4.2 (\eqref{new_discr}). -/
theorem eulerStepNewPress_diff_quot (l τ vmax G β : ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    {N n : ℕ} (hn : N ≤ n) :
    (eulerStepNewPress l τ vmax G β dt N (n + 1) -
        eulerStepNewPress l τ vmax G β dt N n) / dt =
      constrainedPressVelocity l τ vmax G β
        (eulerStepNewPress l τ vmax G β dt N (n - N)) := by
  rw [eulerStepNewPress_succ_of_ge l τ vmax G β dt hn, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hdt]

theorem eulerStepNewPress_nonneg {l τ vmax G β dt : ℝ}
    (hl : 0 ≤ l) (hτ : 0 < τ) (hvmax : 0 ≤ vmax) (hG : 0 ≤ G) (hdt : 0 ≤ dt) (N : ℕ) :
    ∀ n : ℕ, 0 ≤ eulerStepNewPress l τ vmax G β dt N n
  | 0 => by simp [eulerStepNewPress]
  | n + 1 => by
    have hv₀ : 0 ≤ constrainedInitVel l τ vmax G :=
      le_min (div_nonneg (mul_nonneg hl hG) hτ.le) hvmax
    by_cases hn : n + 1 ≤ N
    · rw [eulerStepNewPress_of_le l τ vmax G β dt hn]
      exact mul_nonneg hv₀ (mul_nonneg (Nat.cast_nonneg _) hdt)
    · rw [eulerStepNewPress_succ_of_not_le l τ vmax G β dt hn]
      refine add_nonneg (eulerStepNewPress_nonneg hl hτ hvmax hG hdt N n) ?_
      rw [constrainedPressVelocity_def]
      exact mul_nonneg hdt (mul_nonneg hv₀ (Real.rpow_nonneg (abs_nonneg _) _))

theorem eulerStepNewPress_monotone {l τ vmax G β dt : ℝ}
    (hl : 0 ≤ l) (hτ : 0 < τ) (hvmax : 0 ≤ vmax) (hG : 0 ≤ G) (hdt : 0 ≤ dt) (N : ℕ) :
    Monotone (eulerStepNewPress l τ vmax G β dt N) := by
  have hv₀ : 0 ≤ constrainedInitVel l τ vmax G :=
    le_min (div_nonneg (mul_nonneg hl hG) hτ.le) hvmax
  refine monotone_nat_of_le_succ fun n ↦ ?_
  by_cases hn : n + 1 ≤ N
  · rw [eulerStepNewPress_of_le l τ vmax G β dt (Nat.le_of_succ_le hn),
      eulerStepNewPress_of_le l τ vmax G β dt hn]
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hdt) hv₀
  · rw [eulerStepNewPress_succ_of_not_le l τ vmax G β dt hn,
      constrainedPressVelocity_def]
    exact le_add_of_nonneg_right
      (mul_nonneg hdt (mul_nonneg hv₀ (Real.rpow_nonneg (abs_nonneg _) _)))

/-- In the unsaturated regime $\ell \le \ell_1$ with $\Delta t = \tau / N$, Problem 4.2 rescales
identically to the nondimensionalized Euler scheme \eqref{sys_discr} with $w_0 = G$:
$x_n = \ell u_n$. -/
theorem eulerStepNewPress_eq_dim_eulerStepNondim {l τ vmax G β : ℝ} {N : ℕ}
    (hl : 0 < l) (hτ : 0 < τ) (hG : 0 < G) (hN : 0 < N)
    (hl_le : l ≤ thresholdStroke τ vmax G) :
    ∀ n : ℕ, eulerStepNewPress l τ vmax G β (τ / (N : ℝ)) N n = l * eulerStepNondim β G N n := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hv₀ : constrainedInitVel l τ vmax G = l * G / τ := by
    rw [constrainedInitVel_def, min_eq_left]
    rw [thresholdStroke_def, le_div_iff₀ hG] at hl_le
    rw [div_le_iff₀ hτ]
    linarith [mul_comm τ vmax]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ N
    · rw [eulerStepNewPress_of_le l τ vmax G β (τ / (N : ℝ)) hn,
        eulerStepNondim_of_le β G hn, hv₀]
      field_simp [hτ.ne', hN_ne]
    · cases n with
      | zero => exact absurd (Nat.zero_le N) hn
      | succ m =>
        rw [eulerStepNewPress_succ_of_not_le l τ vmax G β (τ / (N : ℝ)) hn,
          eulerStepNondim_succ_of_not_le β G hn,
          ih m (Nat.lt_succ_self m), ih (m - N) (Nat.sub_lt_succ m N)]
        have hX_nonneg : 0 ≤ l * eulerStepNondim β G N (m - N) :=
          mul_nonneg hl.le (eulerStepNondim_nonneg hG.le N (m - N))
        rw [constrainedPressVelocity_of_le_thresholdStroke hτ hG hX_nonneg hl_le, pressVelocity_def]
        have harg : (l - l * eulerStepNondim β G N (m - N)) / l =
            1 - eulerStepNondim β G N (m - N) := by
          field_simp [hl.ne']
        rw [harg]
        field_simp [hτ.ne', hN_ne]

/-- Ideal minimum reach time $\max\{\tau, \ell / \vmax\}$ in Remark 4.3. -/
@[expose] noncomputable def idealReachTime (τ l vmax : ℝ) : ℝ :=
  max τ (l / vmax)

lemma idealReachTime_def (τ l vmax : ℝ) :
    idealReachTime τ l vmax = max τ (l / vmax) :=
  rfl

/-- Ideal total stopping time $\max\{\tau, \ell / \vmax\} + \tau$ including the delay needed to
detect arrival in Remark 4.3. -/
@[expose] noncomputable def idealStopTime (τ l vmax : ℝ) : ℝ :=
  idealReachTime τ l vmax + τ

lemma idealStopTime_def (τ l vmax : ℝ) :
    idealStopTime τ l vmax = idealReachTime τ l vmax + τ :=
  rfl

theorem idealReachTime_le_idealStopTime {τ : ℝ} (hτ : 0 ≤ τ) (l vmax : ℝ) :
    idealReachTime τ l vmax ≤ idealStopTime τ l vmax := by
  rw [idealStopTime_def]
  exact le_add_of_nonneg_right hτ

theorem idealReachTime_eq_tau_iff {τ l vmax : ℝ} (hvmax : 0 < vmax) :
    idealReachTime τ l vmax = τ ↔ l ≤ τ * vmax := by
  rw [idealReachTime_def, max_eq_left_iff, div_le_iff₀ hvmax]

/-- Rigorous lower bound backing Remark 4.3: any trajectory $x \in C^1([0, \infty))$ with
$x(0) = 0$, $x(t) = v_0 t$ on $[0, \tau]$ where $v_0 = \min\{\ell G / \tau, \vmax\}$
($G < 1$), and velocity bounded above by $\vmax$ cannot reach stroke $\ell$ before time
`idealReachTime τ l vmax`. -/
theorem idealReachTime_le_of_constrained_reach {x : ℝ → ℝ} {l τ vmax G T : ℝ}
    (hl : 0 < l) (hτ : 0 < τ) (hvmax : 0 < vmax) (hG : G < 1)
    (hcont : ContinuousOn x (Ici 0))
    (hdiff : DifferentiableOn ℝ x (Ioi 0))
    (hinit : ∀ t ∈ Icc 0 τ, x t = constrainedInitVel l τ vmax G * t)
    (hvel : ∀ t > 0, deriv x t ≤ vmax)
    (hT0 : 0 ≤ T) (hreach : l ≤ x T) :
    idealReachTime τ l vmax ≤ T := by
  have hx0 : x 0 = 0 := by
    simpa using hinit 0 ⟨le_rfl, hτ.le⟩
  have hτT : τ ≤ T := by
    by_contra hlt
    push Not at hlt
    have hxT : x T = constrainedInitVel l τ vmax G * T := hinit T ⟨hT0, hlt.le⟩
    have hv₀ : constrainedInitVel l τ vmax G ≤ l * G / τ := min_le_left _ _
    have hle1 : x T ≤ (l * G / τ) * T := by
      rw [hxT]
      exact mul_le_mul_of_nonneg_right hv₀ hT0
    have hlt1 : (l * G / τ) * T < l := by
      have hlt_frac : l * G / τ < l / τ :=
        div_lt_div_of_pos_right (by nlinarith) hτ
      rcases eq_or_lt_of_le hT0 with rfl | hTpos
      · simpa using hl
      · calc (l * G / τ) * T < (l / τ) * T := mul_lt_mul_of_pos_right hlt_frac hTpos
          _ < (l / τ) * τ := mul_lt_mul_of_pos_left hlt (div_pos hl hτ)
          _ = l := div_mul_cancel₀ l hτ.ne'
    linarith
  have hTpos : 0 < T := hτ.trans_le hτT
  have hcont_Icc : ContinuousOn x (Icc 0 T) := hcont.mono fun t ht ↦ ht.1
  have hdiff_Ioo : DifferentiableOn ℝ x (Ioo 0 T) := hdiff.mono fun t ht ↦ ht.1
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope x hTpos hcont_Icc hdiff_Ioo
  have hderiv_le : (x T - x 0) / (T - 0) ≤ vmax := hslope ▸ hvel c hc.1
  rw [hx0, sub_zero, sub_zero, div_le_iff₀ hTpos] at hderiv_le
  have hlv : l / vmax ≤ T := (div_le_iff₀ hvmax).mpr (by linarith [mul_comm T vmax])
  rw [idealReachTime_def]
  exact max_le hτT hlv

/-- First concrete Remark 4.3 example ($\tau = 40$, $\ell = 100$, $\vmax = 10$):
$\max\{40, 100 / 10\} + 40 = 80$. -/
theorem idealStopTime_example_100 : idealStopTime 40 100 10 = 80 := by
  rw [idealStopTime_def, idealReachTime_def]
  norm_num

/-- Second concrete Remark 4.3 example ($\tau = 40$, $\ell = 1000$, $\vmax = 10$):
$\max\{40, 1000 / 10\} + 40 = 140$. -/
theorem idealStopTime_example_1000 : idealStopTime 40 1000 10 = 140 := by
  rw [idealStopTime_def, idealReachTime_def]
  norm_num

end Papers.arxiv_2508_07268
