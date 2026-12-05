module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saori Morimoto, Makoto Katori, Hiraku
   Nishimori, "Interacting Particle Systems Modeling Self-Propelled Motions", arXiv:2502.08543
   (v1), https://arxiv.org/abs/2502.08543v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Dynamics.FixedPoints.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Dynamical Bifurcation and Linear Stability of the One-Dimensional Self-Propelled System

This module formalizes the dynamical system analysis of the one-dimensional discrete-time
velocity evolution equation in Morimoto, Katori, and Nishimori (`arXiv:2502.08543v1`), under
standard Lean axioms:

1. **Dimensionless rescaling**: rescaling the physical velocity $v$ to $V = v / (2 \sqrt{D})$ and
   grouping the physical parameters $(\alpha, \ell, D)$ into the dimensionless control parameter
   $C = 4 \sqrt{\pi} D^{3/2} / (\alpha \ell) > 0$, conjugating the physical velocity map
   $v \mapsto \frac{\alpha \ell}{4 \sqrt{\pi} D^{3/2}} v e^{-v^2 / (4 D)}$ to the one-parameter
   map $V \mapsto C^{-1} V e^{-V^2}$.
2. **Lambert $W$ quadratic transformation**: under the nonpositive quadratic coordinate
   $Y = -2 V^2 \le 0$, the evolution law transforms into $C^2 Y_{n+1} = Y_n e^{Y_n}$, inverted by
   the principal branch `Real.lambertW` ($W_0$) on $|V| \le 1 / \sqrt{2}$ and the lower real
   branch `Real.lambertWNeg` ($W_{-1}$) on $|V| \ge 1 / \sqrt{2}$.
3. **Fixed-point classification**: exact characterization of stationary solutions across $C \ge 1$
   (unique trivial fixed point $V_* = 0$) and $0 < C < 1$ (three fixed points
   $V_* \in \{0, \pm \sqrt{-\log C}\}$, corresponding to $v_* \in \{0, \pm 2 \sqrt{-D \log C}\}$).
4. **Linear stability and three-phase bifurcation theorem**: exact derivative formula
   $\lambda(V) = C^{-1} e^{-V^2} (1 - 2 V^2)$ and rigorous discrete-time Lyapunov, local
   asymptotic, and global asymptotic stability and instability proofs across all three regimes:
   - Rest phase ($C \ge 1$): $0$ is globally asymptotically stable on $\mathbb{R}$.
   - Steady-motion phase ($e^{-1} < C < 1$): $0$ is Lyapunov unstable while $\pm \sqrt{-\log C}$
     are locally asymptotically stable.
   - Oscillatory instability phase ($0 < C < e^{-1}$): all three fixed points are Lyapunov
     unstable.
5. **Parameter specialization and numerical benchmarks**: specialization to $\alpha = 50$,
   $D = 1 / 2$ giving $C = \sqrt{2 \pi} / (50 \ell)$, verifying that $\ell = 1 / 100$,
   $\ell = 1 / 10$, and $\ell = 1 / 2$ fall in phases (i), (ii), and (iii) respectively.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2502_08543

/-! ### 1. Dimensionless Rescaling -/

/-- Dimensionless velocity variable $V = v / (2 \sqrt{D})$. -/
def dimlessVel (D v : ℝ) : ℝ :=
  v / (2 * Real.sqrt D)

/-- Definitional unfolding of `dimlessVel`. -/
theorem dimlessVel_def (D v : ℝ) : dimlessVel D v = v / (2 * Real.sqrt D) :=
  rfl

/-- Dimensionless bifurcation parameter $C = 4 \sqrt{\pi} D^{3/2} / (\alpha \ell)$. -/
def bifurcationParam (α ℓ D : ℝ) : ℝ :=
  (4 * Real.sqrt Real.pi * D ^ (3 / 2 : ℝ)) / (α * ℓ)

/-- Definitional unfolding of `bifurcationParam`. -/
theorem bifurcationParam_def (α ℓ D : ℝ) :
    bifurcationParam α ℓ D = (4 * Real.sqrt Real.pi * D ^ (3 / 2 : ℝ)) / (α * ℓ) :=
  rfl

/-- Dimensionless self-propulsion nonlinear force profile $F(x) = x e^{-x^2}$. -/
def dimlessForce (x : ℝ) : ℝ :=
  x * Real.exp (-x ^ 2)

/-- Definitional unfolding of `dimlessForce`. -/
theorem dimlessForce_def (x : ℝ) : dimlessForce x = x * Real.exp (-x ^ 2) :=
  rfl

@[simp, grind =]
theorem dimlessForce_zero : dimlessForce 0 = 0 := by
  simp [dimlessForce_def]

/-- Dimensionless discrete-time velocity iteration map $x \mapsto C^{-1} F(x)$. -/
def dimlessMap (C x : ℝ) : ℝ :=
  (1 / C) * dimlessForce x

/-- Definitional unfolding of `dimlessMap`. -/
theorem dimlessMap_def (C x : ℝ) : dimlessMap C x = (1 / C) * dimlessForce x :=
  rfl

@[simp, grind =]
theorem dimlessMap_zero (C : ℝ) : dimlessMap C 0 = 0 := by
  simp [dimlessMap_def]

/-- Physical discrete-time velocity iteration map
$v \mapsto \frac{\alpha \ell}{4 \sqrt{\pi} D^{3/2}} v e^{-v^2 / (4 D)}$. -/
def physicalVelMap (α ℓ D v : ℝ) : ℝ :=
  (α * ℓ) / (4 * Real.sqrt Real.pi * D ^ (3 / 2 : ℝ)) * v * Real.exp (-v ^ 2 / (4 * D))

/-- Definitional unfolding of `physicalVelMap`. -/
theorem physicalVelMap_def (α ℓ D v : ℝ) :
    physicalVelMap α ℓ D v =
      (α * ℓ) / (4 * Real.sqrt Real.pi * D ^ (3 / 2 : ℝ)) * v * Real.exp (-v ^ 2 / (4 * D)) :=
  rfl

@[simp, grind =]
theorem physicalVelMap_zero (α ℓ D : ℝ) : physicalVelMap α ℓ D 0 = 0 := by
  simp [physicalVelMap_def]

/-- Positivity of the dimensionless bifurcation parameter $C$ for positive physical parameters
$\alpha, \ell, D > 0$. -/
theorem bifurcationParam_pos {α ℓ D : ℝ} (hα : 0 < α) (hℓ : 0 < ℓ) (hD : 0 < D) :
    0 < bifurcationParam α ℓ D := by
  rw [bifurcationParam_def]
  exact div_pos
    (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))
      (Real.rpow_pos_of_pos hD _))
    (mul_pos hα hℓ)

/-- One-step semiconjugacy between the physical velocity map and the dimensionless map under
$V = v / (2 \sqrt{D})$ for $D \ge 0$. -/
theorem dimlessVel_physicalVelMap {α ℓ D : ℝ} (hD : 0 ≤ D) (v : ℝ) :
    dimlessVel D (physicalVelMap α ℓ D v) =
      dimlessMap (bifurcationParam α ℓ D) (dimlessVel D v) := by
  simp only [dimlessVel_def, physicalVelMap_def, dimlessMap_def, bifurcationParam_def,
    dimlessForce_def, one_div_div]
  have hsq : -(v / (2 * Real.sqrt D)) ^ 2 = -v ^ 2 / (4 * D) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hD]
    ring
  rw [hsq]
  ring

/-- Multi-step semiconjugacy of iterates between `physicalVelMap` and `dimlessMap`. -/
theorem dimlessVel_iterate_physicalVelMap {α ℓ D : ℝ} (hD : 0 ≤ D) (n : ℕ) (v₀ : ℝ) :
    dimlessVel D ((physicalVelMap α ℓ D)^[n] v₀) =
      (dimlessMap (bifurcationParam α ℓ D))^[n] (dimlessVel D v₀) :=
  Function.Semiconj.iterate_right (dimlessVel_physicalVelMap hD) n v₀

/-- Homeomorphic rescaling equivalence $v \mapsto v / (2 \sqrt{D})$ for $D > 0$. -/
def dimlessVelHomeomorph {D : ℝ} (hD : 0 < D) : ℝ ≃ₜ ℝ where
  toFun := dimlessVel D
  invFun V := 2 * Real.sqrt D * V
  left_inv v := by
    have hne : 2 * Real.sqrt D ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hD).ne'
    rw [dimlessVel_def]
    field_simp [hne]
  right_inv V := by
    have hne : 2 * Real.sqrt D ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hD).ne'
    rw [dimlessVel_def]
    field_simp [hne]
  continuous_toFun := by
    unfold dimlessVel
    fun_prop
  continuous_invFun := by
    fun_prop

/-! ### 2. Lambert W Quadratic Transformation -/

/-- Nonpositive quadratic coordinate $Y(V) = -2 V^2 \le 0$. -/
def quadCoord (V : ℝ) : ℝ :=
  -2 * V ^ 2

/-- Definitional unfolding of `quadCoord`. -/
theorem quadCoord_def (V : ℝ) : quadCoord V = -2 * V ^ 2 :=
  rfl

/-- Nonpositivity of the quadratic coordinate $Y(V) = -2 V^2 \le 0$. -/
theorem quadCoord_nonpos (V : ℝ) : quadCoord V ≤ 0 := by
  rw [quadCoord_def]
  nlinarith [sq_nonneg V]

/-- Exponential-product identity $C^2 Y(\Phi_C(V)) = Y(V) e^{Y(V)}$ for $C \ne 0$. -/
theorem quadCoord_dimlessMap {C : ℝ} (hC : C ≠ 0) (V : ℝ) :
    C ^ 2 * quadCoord (dimlessMap C V) = quadCoord V * Real.exp (quadCoord V) := by
  simp only [quadCoord_def, dimlessMap_def, dimlessForce_def]
  have hexp : Real.exp (-V ^ 2) ^ 2 = Real.exp (-2 * V ^ 2) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  calc C ^ 2 * (-2 * ((1 / C) * (V * Real.exp (-V ^ 2))) ^ 2)
      = (C * (1 / C)) ^ 2 * (-2 * V ^ 2) * Real.exp (-V ^ 2) ^ 2 := by ring
    _ = 1 ^ 2 * (-2 * V ^ 2) * Real.exp (-2 * V ^ 2) := by rw [mul_one_div_cancel hC, hexp]
    _ = -2 * V ^ 2 * Real.exp (-2 * V ^ 2) := by ring

/-- Defining functional equation of the principal Lambert $W$ branch on $[-e^{-1}, \infty)$. -/
theorem lambertW_mul_exp {x : ℝ} (hx : -Real.exp (-1) ≤ x) :
    Real.lambertW x * Real.exp (Real.lambertW x) = x :=
  Real.lambertW_mul_exp hx

/-- Principal Lambert $W$ branch value at $0$. -/
theorem lambertW_zero : Real.lambertW 0 = 0 :=
  Real.lambertW_zero

/-- Principal Lambert $W$ branch value at $e$. -/
theorem lambertW_exp_one : Real.lambertW (Real.exp 1) = 1 :=
  Real.lambertW_exp_one

/-- Principal branch inversion $W_0(C^2 Y(\Phi_C(V))) = Y(V)$ in the inner regime
$|V| \le 1 / \sqrt{2}$, where $Y(V) \ge -1$. -/
theorem lambertW_quadCoord_eq_of_abs_le {C V : ℝ} (hC : C ≠ 0)
    (hV : |V| ≤ 1 / Real.sqrt 2) :
    Real.lambertW (C ^ 2 * quadCoord (dimlessMap C V)) = quadCoord V := by
  have hsq : V ^ 2 ≤ 1 / 2 := by
    have h1 : V ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2)]
      exact hV
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
    exact h1
  have hY : -1 ≤ quadCoord V := by
    rw [quadCoord_def]
    linarith
  rw [quadCoord_dimlessMap hC, Real.lambertW_mul_exp_self hY]

/-- Lower real branch inversion $W_{-1}(C^2 Y(\Phi_C(V))) = Y(V)$ in the outer regime
$|V| \ge 1 / \sqrt{2}$, where $Y(V) \le -1$. -/
theorem lambertWNeg_quadCoord_eq_of_abs_ge {C V : ℝ} (hC : C ≠ 0)
    (hV : 1 / Real.sqrt 2 ≤ |V|) :
    Real.lambertWNeg (C ^ 2 * quadCoord (dimlessMap C V)) = quadCoord V := by
  have hsq : 1 / 2 ≤ V ^ 2 := by
    have h1 : (1 / Real.sqrt 2) ^ 2 ≤ |V| ^ 2 := by
      rw [sq_le_sq, abs_abs, abs_of_nonneg (by positivity)]
      exact hV
    rw [sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
    exact h1
  have hY : quadCoord V ≤ -1 := by
    rw [quadCoord_def]
    linarith
  rw [quadCoord_dimlessMap hC, Real.lambertWNeg_mul_exp_self hY]

/-! ### 3. Fixed-Point Classification -/

/-- The origin $0$ is a fixed point of `dimlessMap C` for every $C \in \mathbb{R}$. -/
theorem isFixedPt_dimlessMap_zero (C : ℝ) : Function.IsFixedPt (dimlessMap C) 0 := by
  simp [Function.IsFixedPt]

/-- For $C \ge 1$, the unique fixed point of `dimlessMap C` is $V_* = 0$. -/
theorem isFixedPt_dimlessMap_iff_of_one_le {C V : ℝ} (hC : 1 ≤ C) :
    Function.IsFixedPt (dimlessMap C) V ↔ V = 0 := by
  have hC0 : C ≠ 0 := by linarith
  constructor
  · intro hfix
    change (1 / C) * (V * Real.exp (-V ^ 2)) = V at hfix
    by_contra hV
    have hmul : V * Real.exp (-V ^ 2) = V * C := by
      calc V * Real.exp (-V ^ 2)
          = C * ((1 / C) * (V * Real.exp (-V ^ 2))) := by field_simp [hC0]
        _ = C * V := by rw [hfix]
        _ = V * C := mul_comm C V
    have hexp : Real.exp (-V ^ 2) = C := mul_left_cancel₀ hV hmul
    have hle1 : Real.exp (-V ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg V])
    have hVsq0 : V ^ 2 = 0 := by
      have : -V ^ 2 = 0 := by
        have hC1 : C = 1 := le_antisymm (hexp ▸ hle1) hC
        exact Real.exp_injective (by simpa [hexp] using hC1)
      linarith
    exact hV (sq_eq_zero_iff.mp hVsq0)
  · rintro rfl
    exact isFixedPt_dimlessMap_zero C

/-- For $0 < C < 1$, the fixed points of `dimlessMap C` are $0$ and $\pm \sqrt{-\log C}$. -/
theorem isFixedPt_dimlessMap_iff_of_lt_one {C V : ℝ} (hC0 : 0 < C) (hC1 : C < 1) :
    Function.IsFixedPt (dimlessMap C) V ↔
      V = 0 ∨ V = Real.sqrt (-Real.log C) ∨ V = -Real.sqrt (-Real.log C) := by
  have hlog_nonneg : 0 ≤ -Real.log C := by linarith [Real.log_neg hC0 hC1]
  constructor
  · intro hfix
    change (1 / C) * (V * Real.exp (-V ^ 2)) = V at hfix
    by_cases hV : V = 0
    · exact Or.inl hV
    · right
      have hmul : V * Real.exp (-V ^ 2) = V * C := by
        calc V * Real.exp (-V ^ 2)
            = C * ((1 / C) * (V * Real.exp (-V ^ 2))) := by field_simp [hC0.ne']
          _ = C * V := by rw [hfix]
          _ = V * C := mul_comm C V
      have hexp : Real.exp (-V ^ 2) = C := mul_left_cancel₀ hV hmul
      have hsq : V ^ 2 = -Real.log C := by
        have hlog : -V ^ 2 = Real.log C := by
          rw [← hexp, Real.log_exp]
        linarith
      have hsq' : V ^ 2 = (Real.sqrt (-Real.log C)) ^ 2 := by
        rw [Real.sq_sqrt hlog_nonneg]
        exact hsq
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq'
  · rintro (rfl | rfl | rfl)
    · exact isFixedPt_dimlessMap_zero C
    · simp only [Function.IsFixedPt, dimlessMap_def, dimlessForce_def,
        Real.sq_sqrt hlog_nonneg, neg_neg, Real.exp_log hC0]
      field_simp [hC0.ne']
    · simp only [Function.IsFixedPt, dimlessMap_def, dimlessForce_def,
        neg_sq, Real.sq_sqrt hlog_nonneg, neg_neg, Real.exp_log hC0]
      field_simp [hC0.ne']

/-- The rest state $v_* = 0$ is always a fixed point of `physicalVelMap α ℓ D`. -/
theorem isFixedPt_physicalVelMap_zero (α ℓ D : ℝ) :
    Function.IsFixedPt (physicalVelMap α ℓ D) 0 := by
  simp [Function.IsFixedPt]

/-- Equivalence between physical fixed points and dimensionless fixed points for $D > 0$. -/
theorem isFixedPt_physicalVelMap_iff_dimlessMap {α ℓ D v : ℝ} (hD : 0 < D) :
    Function.IsFixedPt (physicalVelMap α ℓ D) v ↔
      Function.IsFixedPt (dimlessMap (bifurcationParam α ℓ D)) (dimlessVel D v) := by
  have hne : 2 * Real.sqrt D ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hD).ne'
  simp only [Function.IsFixedPt]
  rw [← dimlessVel_physicalVelMap hD.le v, dimlessVel_def, dimlessVel_def, div_eq_div_iff hne hne]
  exact (mul_eq_mul_right_iff.trans (or_iff_left hne)).symm

/-- For $D > 0$ and $C \ge 1$, the unique physical fixed point is $v_* = 0$. -/
theorem isFixedPt_physicalVelMap_iff_of_one_le {α ℓ D v : ℝ} (hD : 0 < D)
    (hC : 1 ≤ bifurcationParam α ℓ D) :
    Function.IsFixedPt (physicalVelMap α ℓ D) v ↔ v = 0 := by
  have hne : 2 * Real.sqrt D ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hD).ne'
  rw [isFixedPt_physicalVelMap_iff_dimlessMap hD, isFixedPt_dimlessMap_iff_of_one_le hC,
    dimlessVel_def, div_eq_zero_iff]
  exact or_iff_left hne

/-- For $D > 0$ and $0 < C < 1$, the physical fixed points are $v_* = 0$ and
$v_* = \pm 2 \sqrt{-D \log C}$. -/
theorem isFixedPt_physicalVelMap_iff_of_lt_one {α ℓ D v : ℝ} (hD : 0 < D)
    (hC0 : 0 < bifurcationParam α ℓ D) (hC1 : bifurcationParam α ℓ D < 1) :
    Function.IsFixedPt (physicalVelMap α ℓ D) v ↔
      v = 0 ∨ v = 2 * Real.sqrt (-D * Real.log (bifurcationParam α ℓ D)) ∨
        v = -2 * Real.sqrt (-D * Real.log (bifurcationParam α ℓ D)) := by
  have hne : 2 * Real.sqrt D ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hD).ne'
  have hprod : 2 * Real.sqrt D * Real.sqrt (-Real.log (bifurcationParam α ℓ D)) =
      2 * Real.sqrt (-D * Real.log (bifurcationParam α ℓ D)) := by
    rw [mul_assoc, ← Real.sqrt_mul hD.le]
    ring_nf
  rw [isFixedPt_physicalVelMap_iff_dimlessMap hD,
    isFixedPt_dimlessMap_iff_of_lt_one hC0 hC1, dimlessVel_def]
  constructor
  · rintro (h0 | hpos | hneg)
    · left
      exact (div_eq_zero_iff.mp h0).resolve_right hne
    · right; left
      have hv : v = 2 * Real.sqrt D * Real.sqrt (-Real.log (bifurcationParam α ℓ D)) := by
        have hmul := congrArg (fun x ↦ 2 * Real.sqrt D * x) hpos
        rwa [mul_div_cancel₀ v hne] at hmul
      linarith
    · right; right
      have hv : v = -(2 * Real.sqrt D * Real.sqrt (-Real.log (bifurcationParam α ℓ D))) := by
        have hmul := congrArg (fun x ↦ 2 * Real.sqrt D * x) hneg
        rwa [mul_div_cancel₀ v hne, mul_neg] at hmul
      linarith
  · rintro (rfl | rfl | rfl)
    · left; simp
    · right; left
      rw [← hprod, mul_div_cancel_left₀ _ hne]
    · right; right
      have : -2 * Real.sqrt (-D * Real.log (bifurcationParam α ℓ D)) =
          -(2 * Real.sqrt D * Real.sqrt (-Real.log (bifurcationParam α ℓ D))) := by
        linarith
      rw [this, neg_div, mul_div_cancel_left₀ _ hne]

/-! ### 4. Linear Stability and Three-Phase Bifurcation Theorem -/

/-- Linear stability multiplier $\lambda(V) = C^{-1} e^{-V^2} (1 - 2 V^2)$. -/
def stabilityMultiplier (C V : ℝ) : ℝ :=
  (1 / C) * Real.exp (-V ^ 2) * (1 - 2 * V ^ 2)

/-- Definitional unfolding of `stabilityMultiplier`. -/
theorem stabilityMultiplier_def (C V : ℝ) :
    stabilityMultiplier C V = (1 / C) * Real.exp (-V ^ 2) * (1 - 2 * V ^ 2) :=
  rfl

/-- Differentiability and exact derivative formula for `dimlessMap C`. -/
theorem hasDerivAt_dimlessMap (C V : ℝ) :
    HasDerivAt (dimlessMap C) (stabilityMultiplier C V) V := by
  have hsq : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-2 * V) V := by
    convert ((hasDerivAt_pow 2 V).neg) using 1
    ring
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) (Real.exp (-V ^ 2) * (-2 * V)) V :=
    hsq.exp
  have hprod : HasDerivAt (fun x : ℝ ↦ x * Real.exp (-x ^ 2))
      (1 * Real.exp (-V ^ 2) + V * (Real.exp (-V ^ 2) * (-2 * V))) V :=
    (hasDerivAt_id V).mul hexp
  have hscaled : HasDerivAt (fun x : ℝ ↦ (1 / C) * (x * Real.exp (-x ^ 2)))
      ((1 / C) * (1 * Real.exp (-V ^ 2) + V * (Real.exp (-V ^ 2) * (-2 * V)))) V :=
    hprod.const_mul (1 / C)
  have heq : (fun x : ℝ ↦ (1 / C) * (x * Real.exp (-x ^ 2))) = dimlessMap C := by
    ext x
    simp [dimlessMap_def, dimlessForce_def]
  rw [heq] at hscaled
  convert hscaled using 1
  rw [stabilityMultiplier_def]
  ring

/-- Derivative of `dimlessMap C` at $V$ equals `stabilityMultiplier C V`. -/
theorem deriv_dimlessMap (C V : ℝ) : deriv (dimlessMap C) V = stabilityMultiplier C V :=
  (hasDerivAt_dimlessMap C V).deriv

/-- Continuity of `stabilityMultiplier C`. -/
theorem continuous_stabilityMultiplier (C : ℝ) : Continuous (stabilityMultiplier C) := by
  unfold stabilityMultiplier
  fun_prop

/-- Multiplier value at the trivial fixed point $V_* = 0$: $\lambda(0) = 1 / C$. -/
@[simp, grind =]
theorem stabilityMultiplier_zero (C : ℝ) : stabilityMultiplier C 0 = 1 / C := by
  simp [stabilityMultiplier_def]

/-- Multiplier value at the positive nontrivial fixed point $V_* = \sqrt{-\log C}$ for
$0 < C < 1$: $\lambda(\sqrt{-\log C}) = 1 + 2 \log C$. -/
theorem stabilityMultiplier_pos_fixedPt {C : ℝ} (hC0 : 0 < C) (hC1 : C < 1) :
    stabilityMultiplier C (Real.sqrt (-Real.log C)) = 1 + 2 * Real.log C := by
  have hlog_nonneg : 0 ≤ -Real.log C := by linarith [Real.log_neg hC0 hC1]
  rw [stabilityMultiplier_def, Real.sq_sqrt hlog_nonneg, neg_neg, Real.exp_log hC0]
  field_simp [hC0.ne']
  ring

/-- Multiplier value at the negative nontrivial fixed point $V_* = -\sqrt{-\log C}$ for
$0 < C < 1$: $\lambda(-\sqrt{-\log C}) = 1 + 2 \log C$. -/
theorem stabilityMultiplier_neg_fixedPt {C : ℝ} (hC0 : 0 < C) (hC1 : C < 1) :
    stabilityMultiplier C (-Real.sqrt (-Real.log C)) = 1 + 2 * Real.log C := by
  have hlog_nonneg : 0 ≤ -Real.log C := by linarith [Real.log_neg hC0 hC1]
  rw [stabilityMultiplier_def, neg_sq, Real.sq_sqrt hlog_nonneg, neg_neg, Real.exp_log hC0]
  field_simp [hC0.ne']
  ring

/-- For $C > 1$, the trivial fixed point multiplier satisfies $|\lambda(0)| < 1$. -/
theorem abs_stabilityMultiplier_zero_lt_one {C : ℝ} (hC : 1 < C) :
    |stabilityMultiplier C 0| < 1 := by
  have hpos : 0 < 1 / C := div_pos zero_lt_one (zero_lt_one.trans hC)
  rw [stabilityMultiplier_zero, abs_of_pos hpos]
  exact div_lt_one (zero_lt_one.trans hC) |>.mpr hC

/-- For $0 < C < 1$, the trivial fixed point multiplier satisfies $\lambda(0) > 1$. -/
theorem one_lt_stabilityMultiplier_zero {C : ℝ} (hC0 : 0 < C) (hC1 : C < 1) :
    1 < stabilityMultiplier C 0 := by
  rw [stabilityMultiplier_zero]
  exact (one_lt_div hC0).mpr hC1

/-- For $0 < C < 1$, the nontrivial fixed point multiplier satisfies $|1 + 2 \log C| < 1$
if and only if $e^{-1} < C$. -/
theorem abs_stabilityMultiplier_nonzero_fixedPt_lt_one_iff {C : ℝ} (hC0 : 0 < C) (hC1 : C < 1) :
    |1 + 2 * Real.log C| < 1 ↔ Real.exp (-1) < C := by
  have hlog_neg : Real.log C < 0 := Real.log_neg hC0 hC1
  rw [abs_lt]
  constructor
  · rintro ⟨hlo, _⟩
    exact (Real.lt_log_iff_exp_lt hC0).mp (by linarith)
  · intro hC_gt
    have hlog_gt : -1 < Real.log C := (Real.lt_log_iff_exp_lt hC0).mpr hC_gt
    exact ⟨by linarith, by linarith⟩

/-- For $C > 0$, the nontrivial fixed point multiplier satisfies $1 + 2 \log C < -1$
if and only if $C < e^{-1}$. -/
theorem stabilityMultiplier_nonzero_fixedPt_lt_neg_one_iff {C : ℝ} (hC0 : 0 < C) :
    1 + 2 * Real.log C < -1 ↔ C < Real.exp (-1) := by
  constructor
  · intro hlt
    exact (Real.log_lt_iff_lt_exp hC0).mp (by linarith)
  · intro hC_lt
    have hlog_lt : Real.log C < -1 := (Real.log_lt_iff_lt_exp hC0).mpr hC_lt
    linarith

/-! #### Phase (i): Global Asymptotic Stability of $0$ for $C \ge 1$ -/

private lemma abs_dimlessMap_le_self {C : ℝ} (hC : 1 ≤ C) (x : ℝ) :
    |dimlessMap C x| ≤ |x| := by
  have hC_pos : 0 < C := zero_lt_one.trans_le hC
  have hinv_le : 1 / C ≤ 1 := (div_le_one hC_pos).mpr hC
  have hexp_le : Real.exp (-x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have hfactor : (1 / C) * Real.exp (-x ^ 2) ≤ 1 :=
    calc (1 / C) * Real.exp (-x ^ 2)
        ≤ 1 * 1 := mul_le_mul hinv_le hexp_le (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  rw [dimlessMap_def, dimlessForce_def, abs_mul, abs_mul,
    abs_of_pos (div_pos zero_lt_one hC_pos), abs_of_pos (Real.exp_pos _)]
  calc 1 / C * (|x| * Real.exp (-x ^ 2))
      = (1 / C * Real.exp (-x ^ 2)) * |x| := by ring
    _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hfactor (abs_nonneg x)
    _ = |x| := one_mul _

private lemma abs_iterate_dimlessMap_le {C : ℝ} (hC : 1 ≤ C) (n : ℕ) (x : ℝ) :
    |(dimlessMap C)^[n] x| ≤ |x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (abs_dimlessMap_le_self hC _).trans ih

private lemma abs_iterate_dimlessMap_antitone {C : ℝ} (hC : 1 ≤ C) (x : ℝ) :
    Antitone (fun n : ℕ ↦ |(dimlessMap C)^[n] x|) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact abs_dimlessMap_le_self hC _

/-- **Phase (i) global asymptotic stability ($C \ge 1$)**: the trivial fixed point $0$ is
globally asymptotically stable on $\mathbb{R}$ under `dimlessMap C` for every $C \ge 1$
(including the critical pitchfork boundary $C = 1$). -/
theorem isDiscreteGloballyAsymptoticallyStableIn_dimlessMap_zero {C : ℝ} (hC : 1 ≤ C) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (dimlessMap C) Set.univ 0 := by
  rw [Dynamics.isDiscreteGloballyAsymptoticallyStableIn_iff_norm]
  refine ⟨fun ε hε ↦ ⟨ε, hε, fun x _ hx n ↦ ?_⟩, fun x _ ↦ ?_⟩
  · simp only [sub_zero, Real.norm_eq_abs] at hx ⊢
    exact (abs_iterate_dimlessMap_le hC n x).trans_lt hx
  · simp only [sub_zero, Real.norm_eq_abs]
    set a : ℕ → ℝ := fun n ↦ |(dimlessMap C)^[n] x|
    have hanti : Antitone a := abs_iterate_dimlessMap_antitone hC x
    have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact abs_nonneg _⟩
    set L : ℝ := ⨅ n, a n
    have hlim : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
    have hL_nonneg : 0 ≤ L := le_ciInf fun n ↦ abs_nonneg _
    have hL_zero : L = 0 := by
      by_contra hL_ne
      have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_ne)
      have hC_pos : 0 < C := zero_lt_one.trans_le hC
      have hinv_le : 1 / C ≤ 1 := (div_le_one hC_pos).mpr hC
      have hstep : ∀ n : ℕ, a (n + 1) ≤ Real.exp (-L ^ 2) * a n := by
        intro n
        have hLa : L ≤ a n := ciInf_le hbdd n
        have hsq : L ^ 2 ≤ ((dimlessMap C)^[n] x) ^ 2 := by
          have h1 : L ^ 2 ≤ (a n) ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_pos hL_pos, abs_abs]
            exact hLa)
          simpa [a, sq_abs] using h1
        have hexp : Real.exp (-((dimlessMap C)^[n] x) ^ 2) ≤ Real.exp (-L ^ 2) :=
          Real.exp_le_exp.mpr (by linarith)
        have hfac : (1 / C) * Real.exp (-((dimlessMap C)^[n] x) ^ 2) ≤ Real.exp (-L ^ 2) :=
          calc (1 / C) * Real.exp (-((dimlessMap C)^[n] x) ^ 2)
              ≤ 1 * Real.exp (-L ^ 2) :=
                mul_le_mul hinv_le hexp (Real.exp_pos _).le zero_le_one
            _ = Real.exp (-L ^ 2) := one_mul _
        calc a (n + 1)
            = |(1 / C) * (((dimlessMap C)^[n] x) *
                Real.exp (-((dimlessMap C)^[n] x) ^ 2))| := by
                simp [a, Function.iterate_succ_apply', dimlessMap_def, dimlessForce_def]
          _ = (1 / C) * Real.exp (-((dimlessMap C)^[n] x) ^ 2) * a n := by
                rw [abs_mul, abs_mul, abs_of_pos (div_pos zero_lt_one hC_pos),
                  abs_of_pos (Real.exp_pos _)]
                dsimp [a]
                ring
          _ ≤ Real.exp (-L ^ 2) * a n :=
                mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
      have hlim_shift : Tendsto (fun n ↦ a (n + 1)) atTop (𝓝 L) :=
        (tendsto_add_atTop_iff_nat 1).mpr hlim
      have hlim_mul : Tendsto (fun n ↦ Real.exp (-L ^ 2) * a n) atTop (𝓝 (Real.exp (-L ^ 2) * L)) :=
        hlim.const_mul _
      have hL_le : L ≤ Real.exp (-L ^ 2) * L :=
        le_of_tendsto_of_tendsto hlim_shift hlim_mul (Eventually.of_forall hstep)
      have hexp_ge : 1 ≤ Real.exp (-L ^ 2) := by
        nlinarith
      have hneg_nonneg : 0 ≤ -L ^ 2 := Real.one_le_exp_iff.mp hexp_ge
      nlinarith [sq_pos_of_pos hL_pos]
    rwa [hL_zero] at hlim

/-- **Phase (i) Lyapunov stability ($C \ge 1$)**: $0$ is Lyapunov stable under `dimlessMap C`. -/
theorem isDiscreteLyapunovStable_dimlessMap_zero {C : ℝ} (hC : 1 ≤ C) :
    Dynamics.IsDiscreteLyapunovStable (dimlessMap C) 0 :=
  (isDiscreteGloballyAsymptoticallyStableIn_dimlessMap_zero hC).isDiscreteLyapunovStableIn

/-- **Phase (i) local asymptotic stability ($C \ge 1$)**: $0$ is locally asymptotically stable under
`dimlessMap C`. -/
theorem isDiscreteLocallyAsymptoticallyStable_dimlessMap_zero {C : ℝ} (hC : 1 ≤ C) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (dimlessMap C) 0 :=
  (isDiscreteGloballyAsymptoticallyStableIn_dimlessMap_zero
    hC).isDiscreteLocallyAsymptoticallyStableIn

/-! #### Phase (ii) and Phase (iii): Instability of $0$ for $0 < C < 1$ -/

/-- **Instability of $0$ for $0 < C < 1$**: whenever $0 < C < 1$, the trivial fixed point $0$ is
not discrete-time Lyapunov stable under `dimlessMap C`. -/
theorem not_isDiscreteLyapunovStable_dimlessMap_zero_of_lt_one {C : ℝ}
    (hC0 : 0 < C) (hC1 : C < 1) :
    ¬ Dynamics.IsDiscreteLyapunovStable (dimlessMap C) 0 := by
  intro hlyap
  rw [Dynamics.isDiscreteLyapunovStable_iff_norm] at hlyap
  have hlog_pos : 0 < -Real.log C := by linarith [Real.log_neg hC0 hC1]
  set Vstar : ℝ := Real.sqrt (-Real.log C)
  have hV_pos : 0 < Vstar := Real.sqrt_pos.mpr hlog_pos
  set ε : ℝ := Vstar / 2
  have hε : 0 < ε := half_pos hV_pos
  obtain ⟨δ, hδ, hstab⟩ := hlyap ε hε
  set x₀ : ℝ := min (δ / 2) (ε / 2)
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hδ) (half_pos hε)
  have hx₀_lt_δ : ‖x₀ - 0‖ < δ := by
    rw [sub_zero, Real.norm_eq_abs, abs_of_pos hx₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  set r : ℝ := (1 / C) * Real.exp (-ε ^ 2)
  have hr_gt_one : 1 < r := by
    have hsq_lt : ε ^ 2 < -Real.log C := by
      have hVsq : Vstar ^ 2 = -Real.log C := Real.sq_sqrt hlog_pos.le
      dsimp [ε]
      nlinarith
    have hexp_gt : C < Real.exp (-ε ^ 2) := by
      calc C = Real.exp (Real.log C) := (Real.exp_log hC0).symm
        _ < Real.exp (-ε ^ 2) := Real.exp_lt_exp.mpr (by linarith)
    dsimp [r]
    rw [one_div_mul_eq_div]
    exact (one_lt_div hC0).mpr hexp_gt
  have hgrow : ∀ n : ℕ, r ^ n * x₀ ≤ (dimlessMap C)^[n] x₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hpos_n : 0 < (dimlessMap C)^[n] x₀ :=
        lt_of_lt_of_le (mul_pos (pow_pos (zero_lt_one.trans hr_gt_one) n) hx₀_pos) ih
      have hlt_ε : (dimlessMap C)^[n] x₀ < ε := by
        have h := hstab x₀ hx₀_lt_δ n
        rw [sub_zero, Real.norm_eq_abs, abs_of_pos hpos_n] at h
        exact h
      have hsq_le : ((dimlessMap C)^[n] x₀) ^ 2 ≤ ε ^ 2 := by
        nlinarith
      have hexp_ge : Real.exp (-ε ^ 2) ≤ Real.exp (-((dimlessMap C)^[n] x₀) ^ 2) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Function.iterate_succ_apply', dimlessMap_def, dimlessForce_def, pow_succ', mul_assoc]
      calc r * (r ^ n * x₀)
          ≤ r * (dimlessMap C)^[n] x₀ :=
            mul_le_mul_of_nonneg_left ih (zero_lt_one.trans hr_gt_one).le
        _ = (1 / C) * Real.exp (-ε ^ 2) * (dimlessMap C)^[n] x₀ := rfl
        _ ≤ (1 / C) * Real.exp (-((dimlessMap C)^[n] x₀) ^ 2) * (dimlessMap C)^[n] x₀ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_ge (div_pos zero_lt_one hC0).le) hpos_n.le
        _ = (1 / C) * ((dimlessMap C)^[n] x₀ * Real.exp (-((dimlessMap C)^[n] x₀) ^ 2)) := by
            ring
  have hlim : Tendsto (fun n : ℕ ↦ r ^ n * x₀) atTop atTop :=
    Tendsto.atTop_mul_const hx₀_pos (tendsto_pow_atTop_atTop_of_one_lt hr_gt_one)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hlim ε)
  have hN_le := hN N le_rfl
  have hN_pos : 0 < (dimlessMap C)^[N] x₀ :=
    lt_of_lt_of_le (mul_pos (pow_pos (zero_lt_one.trans hr_gt_one) N) hx₀_pos) (hgrow N)
  have hN_lt := hstab x₀ hx₀_lt_δ N
  rw [sub_zero, Real.norm_eq_abs, abs_of_pos hN_pos] at hN_lt
  linarith [hgrow N]

/-! #### General 1D Contraction and Expansion Helpers -/

private lemma isDiscreteLocallyAsymptoticallyStable_of_abs_deriv_lt_one
    {f f' : ℝ → ℝ} {xstar : ℝ} (hfix : Function.IsFixedPt f xstar)
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x) (hcont : ContinuousAt f' xstar)
    (hlt : |f' xstar| < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable f xstar := by
  set q : ℝ := (|f' xstar| + 1) / 2
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    linarith [abs_nonneg (f' xstar)]
  have hq_lt_one : q < 1 := by
    dsimp [q]
    linarith
  have hlt_q : |f' xstar| < q := by
    dsimp [q]
    linarith
  have hnhds : {x : ℝ | |f' x| < q} ∈ 𝓝 xstar :=
    (hcont.abs.eventually (Iio_mem_nhds hlt_q))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hstep : ∀ x ∈ Metric.ball xstar r, ‖f x - xstar‖ ≤ q * ‖x - xstar‖ := by
    intro x hx
    have hconv : Convex ℝ (Metric.ball xstar r) := convex_ball xstar r
    have hbound : ∀ z ∈ Metric.ball xstar r, ‖f' z‖ ≤ q := fun z hz ↦ by
      rw [Real.norm_eq_abs]
      exact (hball hz).le
    have hlip := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (hderiv z).hasDerivWithinAt) hbound (Metric.mem_ball_self hr) hx
    simpa [hfix.eq] using hlip
  have hiter : ∀ (n : ℕ) {x : ℝ}, x ∈ Metric.ball xstar r →
      f^[n] x ∈ Metric.ball xstar r ∧ ‖f^[n] x - xstar‖ ≤ q ^ n * ‖x - xstar‖ := by
    intro n
    induction n with
    | zero =>
      intro x hx
      simpa using hx
    | succ n ih =>
      intro x hx
      obtain ⟨hmem_n, hnorm_n⟩ := ih hx
      have hstep_n : ‖f (f^[n] x) - xstar‖ ≤ q * ‖f^[n] x - xstar‖ := hstep _ hmem_n
      have hnorm_succ : ‖f^[n + 1] x - xstar‖ ≤ q ^ (n + 1) * ‖x - xstar‖ := by
        rw [Function.iterate_succ_apply', pow_succ']
        calc ‖f (f^[n] x) - xstar‖
            ≤ q * ‖f^[n] x - xstar‖ := hstep_n
          _ ≤ q * (q ^ n * ‖x - xstar‖) := mul_le_mul_of_nonneg_left hnorm_n hq_nonneg
          _ = q * q ^ n * ‖x - xstar‖ := by ring
      have hmem_succ : f^[n + 1] x ∈ Metric.ball xstar r := by
        rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
        calc ‖f^[n + 1] x - xstar‖
            ≤ q ^ (n + 1) * ‖x - xstar‖ := hnorm_succ
          _ ≤ 1 * ‖x - xstar‖ :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hq_nonneg hq_lt_one.le) (norm_nonneg _)
          _ < r := by simpa using hx
      exact ⟨hmem_succ, hnorm_succ⟩
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_norm]
  refine ⟨fun ε hε ↦ ⟨min ε r, lt_min hε hr, fun x hx n ↦ ?_⟩,
    r, hr, fun x hx ↦ ?_⟩
  · have hx_ball : x ∈ Metric.ball xstar r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hx.trans_le (min_le_right ε r)
    calc ‖f^[n] x - xstar‖
        ≤ q ^ n * ‖x - xstar‖ := (hiter n hx_ball).2
      _ ≤ 1 * ‖x - xstar‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hq_nonneg hq_lt_one.le) (norm_nonneg _)
      _ < ε := by
        rw [one_mul]
        exact hx.trans_le (min_le_left ε r)
  · have hx_ball : x ∈ Metric.ball xstar r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hx
    have hlim : Tendsto (fun n : ℕ ↦ q ^ n * ‖x - xstar‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const ‖x - xstar‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hiter n hx_ball).2) hlim

private lemma not_isDiscreteLyapunovStable_of_one_lt_abs_deriv
    {f f' : ℝ → ℝ} {xstar : ℝ} (hfix : Function.IsFixedPt f xstar)
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x) (hcont : ContinuousAt f' xstar)
    (hgt : 1 < |f' xstar|) :
    ¬ Dynamics.IsDiscreteLyapunovStable f xstar := by
  intro hlyap
  rw [Dynamics.isDiscreteLyapunovStable_iff_norm] at hlyap
  set q : ℝ := (1 + |f' xstar|) / 2
  have hq_gt_one : 1 < q := by
    dsimp [q]
    linarith
  have hq_lt : q < |f' xstar| := by
    dsimp [q]
    linarith
  have hnhds : {x : ℝ | q < |f' x|} ∈ 𝓝 xstar :=
    hcont.abs.eventually (Ioi_mem_nhds hq_lt)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨δ, hδ, hstab⟩ := hlyap ε hε
  set x₀ : ℝ := xstar + min (δ / 2) (ε / 2)
  have hdiff_pos : 0 < min (δ / 2) (ε / 2) := lt_min (half_pos hδ) (half_pos hε)
  have hx₀_lt_δ : ‖x₀ - xstar‖ < δ := by
    have : x₀ - xstar = min (δ / 2) (ε / 2) := add_sub_cancel_left xstar _
    rw [this, Real.norm_eq_abs, abs_of_pos hdiff_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hstep : ∀ y : ℝ, ‖y - xstar‖ < ε → q * ‖y - xstar‖ ≤ ‖f y - xstar‖ := by
    intro y hy
    rw [Real.norm_eq_abs] at hy
    by_cases hyx : y = xstar
    · subst hyx
      simp [hfix.eq]
    · rcases lt_trichotomy y xstar with hlt | rfl | hgt_yx
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
          (fun z _ ↦ (hderiv z).differentiableAt.continuousAt.continuousWithinAt)
          (fun z _ ↦ hderiv z)
        have hc_ball : c ∈ Metric.ball xstar ε := by
          rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs]
          rw [abs_of_neg (sub_neg.mpr hc.2)]
          rw [abs_of_neg (sub_neg.mpr hlt)] at hy
          linarith [hc.1]
        have hfc : q ≤ |f' c| := (hball hc_ball).le
        have hdiff_eq : f y - xstar = f' c * (y - xstar) := by
          have hne : xstar - y ≠ 0 := sub_ne_zero.mpr hlt.ne'
          have h1 : f xstar - f y = f' c * (xstar - y) := (div_eq_iff hne).mp hslope.symm
          rw [hfix.eq] at h1
          linarith
        rw [hdiff_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hfc (abs_nonneg _)
      · exact absurd rfl hyx
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt_yx
          (fun z _ ↦ (hderiv z).differentiableAt.continuousAt.continuousWithinAt)
          (fun z _ ↦ hderiv z)
        have hc_ball : c ∈ Metric.ball xstar ε := by
          rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs]
          rw [abs_of_pos (sub_pos.mpr hc.1)]
          rw [abs_of_pos (sub_pos.mpr hgt_yx)] at hy
          linarith [hc.2]
        have hfc : q ≤ |f' c| := (hball hc_ball).le
        have hdiff_eq : f y - xstar = f' c * (y - xstar) := by
          have hne : y - xstar ≠ 0 := sub_ne_zero.mpr hgt_yx.ne'
          have h1 : f y - f xstar = f' c * (y - xstar) := (div_eq_iff hne).mp hslope.symm
          rwa [hfix.eq] at h1
        rw [hdiff_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hfc (abs_nonneg _)
  have hgrow : ∀ n : ℕ, q ^ n * ‖x₀ - xstar‖ ≤ ‖f^[n] x₀ - xstar‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      calc q * (q ^ n * ‖x₀ - xstar‖)
          ≤ q * ‖f^[n] x₀ - xstar‖ := mul_le_mul_of_nonneg_left ih (zero_lt_one.trans hq_gt_one).le
        _ ≤ ‖f (f^[n] x₀) - xstar‖ := hstep _ (hstab x₀ hx₀_lt_δ n)
  have hx₀_norm_pos : 0 < ‖x₀ - xstar‖ := by
    have : x₀ - xstar = min (δ / 2) (ε / 2) := add_sub_cancel_left xstar _
    rw [this, Real.norm_eq_abs, abs_of_pos hdiff_pos]
    exact hdiff_pos
  have hlim : Tendsto (fun n : ℕ ↦ q ^ n * ‖x₀ - xstar‖) atTop atTop :=
    Tendsto.atTop_mul_const hx₀_norm_pos (tendsto_pow_atTop_atTop_of_one_lt hq_gt_one)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hlim ε)
  linarith [hN N le_rfl, hgrow N, hstab x₀ hx₀_lt_δ N]

/-! #### Phase (ii) and Phase (iii) Stability Results for Nontrivial Fixed Points -/

/-- **Phase (ii) local asymptotic stability ($e^{-1} < C < 1$)**: the positive nontrivial fixed
point $\sqrt{-\log C}$ is locally asymptotically stable under `dimlessMap C`. -/
theorem isDiscreteLocallyAsymptoticallyStable_dimlessMap_pos_fixedPt {C : ℝ}
    (hC0 : 0 < C) (hC1 : Real.exp (-1) < C) (hC2 : C < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (dimlessMap C) (Real.sqrt (-Real.log C)) := by
  refine isDiscreteLocallyAsymptoticallyStable_of_abs_deriv_lt_one
    ((isFixedPt_dimlessMap_iff_of_lt_one hC0 hC2).mpr (Or.inr (Or.inl rfl)))
    (hasDerivAt_dimlessMap C)
    (continuous_stabilityMultiplier C).continuousAt ?_
  rw [stabilityMultiplier_pos_fixedPt hC0 hC2]
  exact (abs_stabilityMultiplier_nonzero_fixedPt_lt_one_iff hC0 hC2).mpr hC1

/-- **Phase (ii) local asymptotic stability ($e^{-1} < C < 1$)**: the negative nontrivial fixed
point $-\sqrt{-\log C}$ is locally asymptotically stable under `dimlessMap C`. -/
theorem isDiscreteLocallyAsymptoticallyStable_dimlessMap_neg_fixedPt {C : ℝ}
    (hC0 : 0 < C) (hC1 : Real.exp (-1) < C) (hC2 : C < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (dimlessMap C) (-Real.sqrt (-Real.log C)) := by
  refine isDiscreteLocallyAsymptoticallyStable_of_abs_deriv_lt_one
    ((isFixedPt_dimlessMap_iff_of_lt_one hC0 hC2).mpr (Or.inr (Or.inr rfl)))
    (hasDerivAt_dimlessMap C)
    (continuous_stabilityMultiplier C).continuousAt ?_
  rw [stabilityMultiplier_neg_fixedPt hC0 hC2]
  exact (abs_stabilityMultiplier_nonzero_fixedPt_lt_one_iff hC0 hC2).mpr hC1

/-- **Phase (iii) instability ($0 < C < e^{-1}$)**: the positive nontrivial fixed point
$\sqrt{-\log C}$ is not discrete-time Lyapunov stable under `dimlessMap C`. -/
theorem not_isDiscreteLyapunovStable_dimlessMap_pos_fixedPt {C : ℝ}
    (hC0 : 0 < C) (hC1 : C < Real.exp (-1)) :
    ¬ Dynamics.IsDiscreteLyapunovStable (dimlessMap C) (Real.sqrt (-Real.log C)) := by
  have hC_lt_one : C < 1 := hC1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  refine not_isDiscreteLyapunovStable_of_one_lt_abs_deriv
    ((isFixedPt_dimlessMap_iff_of_lt_one hC0 hC_lt_one).mpr (Or.inr (Or.inl rfl)))
    (hasDerivAt_dimlessMap C)
    (continuous_stabilityMultiplier C).continuousAt ?_
  rw [stabilityMultiplier_pos_fixedPt hC0 hC_lt_one]
  have hlt_neg_one : 1 + 2 * Real.log C < -1 :=
    (stabilityMultiplier_nonzero_fixedPt_lt_neg_one_iff hC0).mpr hC1
  rw [abs_of_neg (by linarith)]
  linarith

/-- **Phase (iii) instability ($0 < C < e^{-1}$)**: the negative nontrivial fixed point
$-\sqrt{-\log C}$ is not discrete-time Lyapunov stable under `dimlessMap C`. -/
theorem not_isDiscreteLyapunovStable_dimlessMap_neg_fixedPt {C : ℝ}
    (hC0 : 0 < C) (hC1 : C < Real.exp (-1)) :
    ¬ Dynamics.IsDiscreteLyapunovStable (dimlessMap C) (-Real.sqrt (-Real.log C)) := by
  have hC_lt_one : C < 1 := hC1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  refine not_isDiscreteLyapunovStable_of_one_lt_abs_deriv
    ((isFixedPt_dimlessMap_iff_of_lt_one hC0 hC_lt_one).mpr (Or.inr (Or.inr rfl)))
    (hasDerivAt_dimlessMap C)
    (continuous_stabilityMultiplier C).continuousAt ?_
  rw [stabilityMultiplier_neg_fixedPt hC0 hC_lt_one]
  have hlt_neg_one : 1 + 2 * Real.log C < -1 :=
    (stabilityMultiplier_nonzero_fixedPt_lt_neg_one_iff hC0).mpr hC1
  rw [abs_of_neg (by linarith)]
  linarith

/-! #### Complete Three-Phase Bifurcation Theorem on Physical Parameters $(\alpha, \ell, D)$ -/

/-- **Three-phase dynamical bifurcation classification**: for positive physical parameters
$\alpha, \ell, D > 0$ with dimensionless bifurcation parameter
$C = 4 \sqrt{\pi} D^{3/2} / (\alpha \ell)$, characterizes all fixed points and their exact
discrete-time stability across all three phases:
- **(i) Rest phase ($C \ge 1$)**: $v_* = 0$ is the unique fixed point and is globally
  asymptotically stable on $\mathbb{R}$.
- **(ii) Steady-motion phase ($e^{-1} < C < 1$)**: there are three fixed points
  $v_* \in \{0, \pm 2 \sqrt{-D \log C}\}$; $0$ is Lyapunov unstable while $\pm 2 \sqrt{-D \log C}$
  are locally asymptotically stable.
- **(iii) Oscillatory instability phase ($0 < C < e^{-1}$)**: there are three fixed points
  $v_* \in \{0, \pm 2 \sqrt{-D \log C}\}$, all three of which are Lyapunov unstable. -/
theorem proposition_3_1_classification {α ℓ D : ℝ} (hα : 0 < α) (hℓ : 0 < ℓ) (hD : 0 < D) :
    let C := bifurcationParam α ℓ D
    let f := physicalVelMap α ℓ D
    (1 ≤ C →
      (∀ v : ℝ, Function.IsFixedPt f v ↔ v = 0) ∧
        Dynamics.IsDiscreteGloballyAsymptoticallyStableIn f Set.univ 0) ∧
    (Real.exp (-1) < C ∧ C < 1 →
      (∀ v : ℝ, Function.IsFixedPt f v ↔
        v = 0 ∨ v = 2 * Real.sqrt (-D * Real.log C) ∨ v = -2 * Real.sqrt (-D * Real.log C)) ∧
        ¬ Dynamics.IsDiscreteLyapunovStable f 0 ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable f (2 * Real.sqrt (-D * Real.log C)) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable f (-2 * Real.sqrt (-D * Real.log C))) ∧
    (0 < C ∧ C < Real.exp (-1) →
      (∀ v : ℝ, Function.IsFixedPt f v ↔
        v = 0 ∨ v = 2 * Real.sqrt (-D * Real.log C) ∨ v = -2 * Real.sqrt (-D * Real.log C)) ∧
        ¬ Dynamics.IsDiscreteLyapunovStable f 0 ∧
        ¬ Dynamics.IsDiscreteLyapunovStable f (2 * Real.sqrt (-D * Real.log C)) ∧
        ¬ Dynamics.IsDiscreteLyapunovStable f (-2 * Real.sqrt (-D * Real.log C))) := by
  intro C f
  have hC_pos : 0 < C := bifurcationParam_pos hα hℓ hD
  let e : ℝ ≃ₜ ℝ := dimlessVelHomeomorph hD
  have hconj : Function.Semiconj e f (dimlessMap C) := fun v ↦ dimlessVel_physicalVelMap hD.le v
  have he0 : e 0 = 0 := by
    change dimlessVel D 0 = 0
    simp [dimlessVel_def]
  have hne : 2 * Real.sqrt D ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hD).ne'
  have hprod : 2 * Real.sqrt D * Real.sqrt (-Real.log C) = 2 * Real.sqrt (-D * Real.log C) := by
    rw [mul_assoc, ← Real.sqrt_mul hD.le]
    ring_nf
  have he_pos : e (2 * Real.sqrt (-D * Real.log C)) = Real.sqrt (-Real.log C) := by
    change dimlessVel D (2 * Real.sqrt (-D * Real.log C)) = Real.sqrt (-Real.log C)
    rw [dimlessVel_def, ← hprod, mul_div_cancel_left₀ _ hne]
  have he_neg : e (-2 * Real.sqrt (-D * Real.log C)) = -Real.sqrt (-Real.log C) := by
    change dimlessVel D (-2 * Real.sqrt (-D * Real.log C)) = -Real.sqrt (-Real.log C)
    have hneg_eq : -2 * Real.sqrt (-D * Real.log C) =
        -(2 * Real.sqrt D * Real.sqrt (-Real.log C)) := by linarith
    rw [dimlessVel_def, hneg_eq, neg_div, mul_div_cancel_left₀ _ hne]
  refine ⟨fun hC1 ↦ ?_, fun ⟨hC_gt, hC_lt⟩ ↦ ?_, fun ⟨_, hC_lt⟩ ↦ ?_⟩
  · refine ⟨fun v ↦ isFixedPt_physicalVelMap_iff_of_one_le hD hC1, ?_⟩
    have hgas := isDiscreteGloballyAsymptoticallyStableIn_dimlessMap_zero hC1
    rw [← e.surjective.range_eq, ← Set.image_univ, ← he0] at hgas
    exact (Dynamics.isDiscreteGloballyAsymptoticallyStableIn_homeomorph_iff e hconj).mp hgas
  · refine ⟨fun v ↦ isFixedPt_physicalVelMap_iff_of_lt_one hD hC_pos hC_lt, ?_, ?_, ?_⟩
    · intro hlyap0
      have hlyap0' : Dynamics.IsDiscreteLyapunovStable (dimlessMap C) (e 0) :=
        (Dynamics.isDiscreteLyapunovStable_homeomorph_iff e hconj).mpr hlyap0
      rw [he0] at hlyap0'
      exact not_isDiscreteLyapunovStable_dimlessMap_zero_of_lt_one hC_pos hC_lt hlyap0'
    · have hlas := isDiscreteLocallyAsymptoticallyStable_dimlessMap_pos_fixedPt hC_pos hC_gt hC_lt
      rw [← he_pos] at hlas
      exact (Dynamics.isDiscreteLocallyAsymptoticallyStable_homeomorph_iff e hconj).mp hlas
    · have hlas := isDiscreteLocallyAsymptoticallyStable_dimlessMap_neg_fixedPt hC_pos hC_gt hC_lt
      rw [← he_neg] at hlas
      exact (Dynamics.isDiscreteLocallyAsymptoticallyStable_homeomorph_iff e hconj).mp hlas
  · have hC_lt_one : C < 1 := hC_lt.trans (Real.exp_lt_one_iff.mpr (by norm_num))
    refine ⟨fun v ↦ isFixedPt_physicalVelMap_iff_of_lt_one hD hC_pos hC_lt_one, ?_, ?_, ?_⟩
    · intro hlyap0
      have hlyap0' : Dynamics.IsDiscreteLyapunovStable (dimlessMap C) (e 0) :=
        (Dynamics.isDiscreteLyapunovStable_homeomorph_iff e hconj).mpr hlyap0
      rw [he0] at hlyap0'
      exact not_isDiscreteLyapunovStable_dimlessMap_zero_of_lt_one hC_pos hC_lt_one hlyap0'
    · intro hlyap_pos
      have hlyap_pos' : Dynamics.IsDiscreteLyapunovStable (dimlessMap C)
          (e (2 * Real.sqrt (-D * Real.log C))) :=
        (Dynamics.isDiscreteLyapunovStable_homeomorph_iff e hconj).mpr hlyap_pos
      rw [he_pos] at hlyap_pos'
      exact not_isDiscreteLyapunovStable_dimlessMap_pos_fixedPt hC_pos hC_lt hlyap_pos'
    · intro hlyap_neg
      have hlyap_neg' : Dynamics.IsDiscreteLyapunovStable (dimlessMap C)
          (e (-2 * Real.sqrt (-D * Real.log C))) :=
        (Dynamics.isDiscreteLyapunovStable_homeomorph_iff e hconj).mpr hlyap_neg
      rw [he_neg] at hlyap_neg'
      exact not_isDiscreteLyapunovStable_dimlessMap_neg_fixedPt hC_pos hC_lt hlyap_neg'

/-! ### 5. Parameter Specialization and Numerical Benchmarks -/

/-- Effective length parameter $\widehat{\ell} = \beta L_x^2 / \mu$ in the stochastic viscous
comparison. -/
def effectiveLength (β Lₓ μ : ℝ) : ℝ :=
  β * Lₓ ^ 2 / μ

/-- Definitional unfolding of `effectiveLength`. -/
theorem effectiveLength_def (β Lₓ μ : ℝ) : effectiveLength β Lₓ μ = β * Lₓ ^ 2 / μ :=
  rfl

/-- Benchmark bifurcation parameter $C(\ell) = \sqrt{2 \pi} / (50 \ell)$ at $\alpha = 50$ and
$D = 1 / 2$. -/
def benchmarkBifurcationParam (ℓ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) / (50 * ℓ)

/-- Definitional unfolding of `benchmarkBifurcationParam`. -/
theorem benchmarkBifurcationParam_def (ℓ : ℝ) :
    benchmarkBifurcationParam ℓ = Real.sqrt (2 * Real.pi) / (50 * ℓ) :=
  rfl

/-- Exact specialization of `bifurcationParam` at $\alpha = 50$ and $D = 1 / 2$ for $\ell \ne 0$. -/
theorem bifurcationParam_benchmark_eq {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    bifurcationParam 50 ℓ (1 / 2) = benchmarkBifurcationParam ℓ := by
  have hrpow : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt 2 / 4 := by
    have h3 : (3 / 2 : ℝ) = (3 : ℕ) * (1 / 2 : ℝ) := by norm_num
    rw [h3, Real.rpow_mul (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    have h8 : Real.sqrt ((1 / 2 : ℝ) ^ 3) = Real.sqrt 2 / 4 := by
      have : (1 / 2 : ℝ) ^ 3 = 2 * (1 / 4 : ℝ) ^ 2 := by norm_num
      rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      ring
    exact h8
  rw [bifurcationParam_def, benchmarkBifurcationParam_def, hrpow,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
  have h50 : (50 : ℝ) * ℓ ≠ 0 := mul_ne_zero (by norm_num) hℓ
  field_simp [h50]

private lemma exp_neg_one_lt_two_fifths : Real.exp (-1) < 2 / 5 := by
  have he : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
  linarith

private lemma one_third_lt_exp_neg_one : (1 / 3 : ℝ) < Real.exp (-1) := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
  linarith

/-- Benchmark $\ell = 1 / 100$ lies in the rest-state phase (i): $C(1 / 100) \ge 1$. -/
theorem benchmarkBifurcationParam_phase_i : 1 ≤ benchmarkBifurcationParam (1 / 100) := by
  rw [benchmarkBifurcationParam_def]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi) :=
    Real.one_le_sqrt.mpr (by linarith)
  have heq : Real.sqrt (2 * Real.pi) / (50 * (1 / 100 : ℝ)) = 2 * Real.sqrt (2 * Real.pi) := by
    ring
  rw [heq]
  linarith

/-- Benchmark $\ell = 1 / 10$ lies in the steady-motion phase (ii):
$e^{-1} < C(1 / 10) < 1$. -/
theorem benchmarkBifurcationParam_phase_ii :
    Real.exp (-1) < benchmarkBifurcationParam (1 / 10) ∧
      benchmarkBifurcationParam (1 / 10) < 1 := by
  rw [benchmarkBifurcationParam_def]
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hsqrt_gt : 2 < Real.sqrt (2 * Real.pi) := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (2 * Real.pi) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 5 := by
    calc Real.sqrt (2 * Real.pi)
        < Real.sqrt (5 ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
      _ = 5 := Real.sqrt_sq (by norm_num)
  have heq : Real.sqrt (2 * Real.pi) / (50 * (1 / 10 : ℝ)) = Real.sqrt (2 * Real.pi) / 5 := by
    ring
  rw [heq]
  exact ⟨exp_neg_one_lt_two_fifths.trans (by linarith), by linarith⟩

/-- Benchmark $\ell = 1 / 2$ lies in the oscillatory instability phase (iii):
$0 < C(1 / 2) < e^{-1}$. -/
theorem benchmarkBifurcationParam_phase_iii :
    0 < benchmarkBifurcationParam (1 / 2) ∧
      benchmarkBifurcationParam (1 / 2) < Real.exp (-1) := by
  rw [benchmarkBifurcationParam_def]
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 3 := by
    calc Real.sqrt (2 * Real.pi)
        < Real.sqrt (3 ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
      _ = 3 := Real.sqrt_sq (by norm_num)
  have heq : Real.sqrt (2 * Real.pi) / (50 * (1 / 2 : ℝ)) = Real.sqrt (2 * Real.pi) / 25 := by
    ring
  rw [heq]
  refine ⟨div_pos hsqrt_pos (by norm_num), ?_⟩
  linarith [one_third_lt_exp_neg_one]

end Papers.arxiv_2502_08543
