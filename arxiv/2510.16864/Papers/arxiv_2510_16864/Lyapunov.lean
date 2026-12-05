/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Szilard Csaba Laszlo, "Solving nonconvex optimization problems via a second order dynamical
system with unbounded damping", arXiv:2510.16864 (v1), https://arxiv.org/abs/2510.16864v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2510_16864.Existence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Lyapunov Auxiliary Trajectories, Dissipation Coefficients, and Energy Calculus

Auxiliary Lyapunov quantities, sign/threshold estimates, smoothness, derivative bounds, and
absolute continuity lemmas supporting Sections 4–5 of Szilárd Csaba László,
*Solving nonconvex optimization problems via a second order dynamical system with unbounded damping*
(`arXiv:2510.16864`).

## Main declarations

* `Papers.arxiv_2510_16864.ValidBeta`, `Papers.arxiv_2510_16864.exists_validBeta`:
  admissible coupling parameter `β > 0` satisfying `3 * L * β < 2 * γ` and `L * β ^ 2 < 2 * λ`.
* `Papers.arxiv_2510_16864.dissipCoeffA`, `Papers.arxiv_2510_16864.dissipCoeffB`,
  `Papers.arxiv_2510_16864.gradBoundQ`, `Papers.arxiv_2510_16864.gradBoundP`:
  dissipation and gradient-bound coefficients `A(t), B(t), q(t), p(t)`.
* `Papers.arxiv_2510_16864.trajU`, `Papers.arxiv_2510_16864.trajV`,
  `Papers.arxiv_2510_16864.trajUV`: auxiliary curves `u(t)`, `v(t)`, and `(u(t), v(t))`.
* `Papers.arxiv_2510_16864.lyapunovStartTime`,
  `Papers.arxiv_2510_16864.lyapunov_coeff_bounds`:
  threshold time `t₁` and strict positivity / negative dissipation bounds for `t ≥ t₁`.
* `Papers.arxiv_2510_16864.contDiff_one_regEnergy`,
  `Papers.arxiv_2510_16864.regEnergy_trajUV_eq`,
  `Papers.arxiv_2510_16864.lyapunovEnergy_deriv_le`,
  `Papers.arxiv_2510_16864.ac_lyapunovEnergy`:
  `C¹` regularity, identity, derivative bound, and local absolute continuity of the Lyapunov energy.

## Source correspondence

* `correctednewsys.tex`, Section 4:
  - Proof of `Theorem \ref{abstr}` (lines 404–450): `ValidBeta`, `dissipCoeffA`, `dissipCoeffB`,
    `lyapunovStartTime`, `lyapunov_coeff_bounds`, `lyapunovEnergy_deriv_le`, `ac_lyapunovEnergy`.
  - Statement of `Lemma \ref{reg}` (lines 515–531): `trajU`, `trajV`, `trajUV`, `gradBoundQ`,
    `gradBoundP`, `regEnergy_trajUV_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_16864

section LyapunovDefinitions

/-- Admissibility condition on the coupling parameter `β > 0`:
`3 * L * β < 2 * γ` and `L * β ^ 2 < 2 * λ`, equivalent to
`0 < β < min (2 * γ / (3 * L)) √(2 * λ / L)` when `L > 0` and reducing to `0 < β` when `L = 0`. -/
def ValidBeta (L lam gamma beta : ℝ) : Prop :=
  0 < beta ∧ 3 * L * beta < 2 * gamma ∧ L * beta ^ 2 < 2 * lam

/-- Defining formula for `Papers.arxiv_2510_16864.ValidBeta`. -/
theorem validBeta_def (L lam gamma beta : ℝ) :
    ValidBeta L lam gamma beta =
      (0 < beta ∧ 3 * L * beta < 2 * gamma ∧ L * beta ^ 2 < 2 * lam) := rfl

/-- Characterization of `Papers.arxiv_2510_16864.ValidBeta`. -/
@[simp, grind =]
theorem validBeta_iff {L lam gamma beta : ℝ} :
    ValidBeta L lam gamma beta ↔
      0 < beta ∧ 3 * L * beta < 2 * gamma ∧ L * beta ^ 2 < 2 * lam := Iff.rfl

/-- When `0 < L`, `ValidBeta L lam gamma beta` is equivalent to the paper's condition
`0 < beta ∧ beta < min (2 * gamma / (3 * L)) (Real.sqrt (2 * lam / L))` (`0 < lam`). -/
theorem validBeta_iff_lt_min_of_pos {L lam gamma beta : ℝ} (hL : 0 < L) :
    ValidBeta L lam gamma beta ↔
      0 < beta ∧ beta < min (2 * gamma / (3 * L)) (Real.sqrt (2 * lam / L)) := by
  rw [validBeta_iff, lt_min_iff]
  refine ⟨fun ⟨hb, h1, h2⟩ ↦ ⟨hb, (lt_div_iff₀ (by positivity)).2 (by linarith), ?_⟩,
    fun ⟨hb, h1, h2⟩ ↦ ⟨hb, ?_, ?_⟩⟩
  · rw [Real.lt_sqrt hb.le, lt_div_iff₀ hL]
    linarith
  · have h1' := (lt_div_iff₀ (by positivity)).1 h1
    linarith
  · have h2' : beta ^ 2 < 2 * lam / L := (Real.lt_sqrt hb.le).1 h2
    have hmul := (lt_div_iff₀ hL).1 h2'
    linarith

/-- Existence of an admissible `β` for any `L ≥ 0`, `λ > 0`, `γ > 0`. -/
theorem exists_validBeta {L lam gamma : ℝ} (hL : 0 ≤ L) (hlam : 0 < lam) (hgamma : 0 < gamma) :
    ∃ beta : ℝ, ValidBeta L lam gamma beta := by
  rcases eq_or_lt_of_le hL with rfl | hLpos
  · exact ⟨1, one_pos, by linarith, by linarith⟩
  · let m : ℝ := min (2 * gamma / (3 * L)) (Real.sqrt (2 * lam / L))
    have hm_pos : 0 < m := lt_min (by positivity) (Real.sqrt_pos.2 (by positivity))
    exact ⟨m / 2, (validBeta_iff_lt_min_of_pos hLpos).2 ⟨half_pos hm_pos, half_lt_self hm_pos⟩⟩

/-- Dissipation coefficient `A(t) = -(β * λ) / t ^ 3 + (L * β ^ 3) / (2 * t ^ 3)` from Section 4. -/
def dissipCoeffA (L lam beta t : ℝ) : ℝ :=
  -(beta * lam) / t ^ 3 + L * beta ^ 3 / (2 * t ^ 3)

/-- Defining formula for `Papers.arxiv_2510_16864.dissipCoeffA`. -/
theorem dissipCoeffA_def (L lam beta t : ℝ) :
    dissipCoeffA L lam beta t = -(beta * lam) / t ^ 3 + L * beta ^ 3 / (2 * t ^ 3) := rfl

/-- Dissipation coefficient
`B(t) = -γ / t + L * β / (2 * t) + L * |1 - β / t ^ 2| * (β / t) - λ / t ^ 3 + 2 * β * λ / t ^ 5`
from Section 4. -/
def dissipCoeffB (L lam gamma beta t : ℝ) : ℝ :=
  -gamma / t + L * beta / (2 * t) + L * |1 - beta / t ^ 2| * (beta / t) -
    lam / t ^ 3 + 2 * beta * lam / t ^ 5

/-- Defining formula for `Papers.arxiv_2510_16864.dissipCoeffB`. -/
theorem dissipCoeffB_def (L lam gamma beta t : ℝ) :
    dissipCoeffB L lam gamma beta t =
      -gamma / t + L * beta / (2 * t) + L * |1 - beta / t ^ 2| * (beta / t) -
        lam / t ^ 3 + 2 * beta * lam / t ^ 5 := rfl

/-- Acceleration gradient-bound weight `q(t) = λ / t ^ 2` from `Lemma \ref{reg}`. -/
def gradBoundQ (lam t : ℝ) : ℝ :=
  lam / t ^ 2

/-- Defining formula for `Papers.arxiv_2510_16864.gradBoundQ`. -/
theorem gradBoundQ_def (lam t : ℝ) : gradBoundQ lam t = lam / t ^ 2 := rfl

/-- Velocity gradient-bound weight
`p(t) = L * β / t + γ / t + 2 * √((β * γ + λ) / t ^ 2 - β * λ / t ^ 4)` from `Lemma \ref{reg}`. -/
def gradBoundP (L lam gamma beta t : ℝ) : ℝ :=
  L * beta / t + gamma / t + 2 * Real.sqrt ((beta * gamma + lam) / t ^ 2 - beta * lam / t ^ 4)

/-- Defining formula for `Papers.arxiv_2510_16864.gradBoundP`. -/
theorem gradBoundP_def (L lam gamma beta t : ℝ) :
    gradBoundP L lam gamma beta t =
      L * beta / t + gamma / t +
        2 * Real.sqrt ((beta * gamma + lam) / t ^ 2 - beta * lam / t ^ 4) := rfl

/-- First auxiliary trajectory `u(t) = (β / t) • x'(t) + x(t)` from `Lemma \ref{reg}`. -/
def trajU {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (beta : ℝ) (x : ℝ → H) (t : ℝ) : H :=
  (beta / t) • deriv x t + x t

/-- Defining formula for `Papers.arxiv_2510_16864.trajU`. -/
theorem trajU_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (beta : ℝ) (x : ℝ → H) (t : ℝ) :
    trajU beta x t = (beta / t) • deriv x t + x t := rfl

/-- Second auxiliary trajectory
`v(t) = (√((β * γ + λ) / t ^ 2 - β * λ / t ^ 4) + β / t) • x'(t) + x(t)` from `Lemma \ref{reg}`. -/
def trajV {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (lam gamma beta : ℝ) (x : ℝ → H) (t : ℝ) : H :=
  (Real.sqrt ((beta * gamma + lam) / t ^ 2 - beta * lam / t ^ 4) + beta / t) • deriv x t + x t

/-- Defining formula for `Papers.arxiv_2510_16864.trajV`. -/
theorem trajV_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (lam gamma beta : ℝ) (x : ℝ → H) (t : ℝ) :
    trajV lam gamma beta x t =
      (Real.sqrt ((beta * gamma + lam) / t ^ 2 - beta * lam / t ^ 4) + beta / t) • deriv x t +
        x t := rfl

/-- Bundled `L²`-product auxiliary trajectory `(u(t), v(t)) : WithLp 2 (H × H)`. -/
def trajUV {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (lam gamma beta : ℝ) (x : ℝ → H) (t : ℝ) : WithLp 2 (H × H) :=
  WithLp.toLp 2 (trajU beta x t, trajV lam gamma beta x t)

/-- Defining formula for `Papers.arxiv_2510_16864.trajUV`. -/
theorem trajUV_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (lam gamma beta : ℝ) (x : ℝ → H) (t : ℝ) :
    trajUV lam gamma beta x t = WithLp.toLp 2 (trajU beta x t, trajV lam gamma beta x t) := rfl

/-- First coordinate of `trajUV`. -/
@[simp, grind =]
theorem trajUV_fst {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (lam gamma beta : ℝ) (x : ℝ → H) (t : ℝ) :
    (trajUV lam gamma beta x t).fst = trajU beta x t := rfl

/-- Second coordinate of `trajUV`. -/
@[simp, grind =]
theorem trajUV_snd {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (lam gamma beta : ℝ) (x : ℝ → H) (t : ℝ) :
    (trajUV lam gamma beta x t).snd = trajV lam gamma beta x t := rfl

/-- Threshold time `t₁` above which `(β * γ + λ) / t ^ 2 - β * λ / t ^ 4 > 0`, `A(t) < 0`,
`B(t) < 0`, and `t ≥ 1`. -/
def lyapunovStartTime (t₀ beta : ℝ) : ℝ :=
  max (t₀ + 1) (Real.sqrt (2 * beta) + 1)

/-- Defining formula for `Papers.arxiv_2510_16864.lyapunovStartTime`. -/
theorem lyapunovStartTime_def (t₀ beta : ℝ) :
    lyapunovStartTime t₀ beta = max (t₀ + 1) (Real.sqrt (2 * beta) + 1) := rfl

/-- Strict positivity and sign bounds above `lyapunovStartTime t₀ beta`. -/
theorem lyapunov_coeff_bounds {L t₀ lam gamma beta : ℝ}
    (hL : 0 ≤ L) (ht₀ : 0 < t₀) (hlam : 0 < lam) (hgamma : 0 < gamma)
    (hbeta : ValidBeta L lam gamma beta) :
    let t₁ := lyapunovStartTime t₀ beta
    t₀ < t₁ ∧ 1 < t₁ ∧
      (∀ t ≥ t₁, 0 < (beta * gamma + lam) / t ^ 2 - beta * lam / t ^ 4) ∧
      (∀ t ≥ t₁, dissipCoeffA L lam beta t ≤ -((beta * lam - L * beta ^ 3 / 2) / t ^ 3)) ∧
      0 < beta * lam - L * beta ^ 3 / 2 ∧
      (∀ t ≥ t₁, dissipCoeffB L lam gamma beta t ≤ -((gamma - 3 * L * beta / 2) / t)) ∧
      0 < gamma - 3 * L * beta / 2 := by
  rcases hbeta with ⟨hb_pos, hb_gam, hb_lam⟩
  intro t₁
  have ht₀_lt : t₀ < t₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have h1_lt : 1 < t₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hcA : 0 < beta * lam - L * beta ^ 3 / 2 := by
    have hmul := mul_lt_mul_of_pos_left hb_lam hb_pos
    linarith
  have hcB : 0 < gamma - 3 * L * beta / 2 := by linarith
  refine ⟨ht₀_lt, h1_lt, fun t ht ↦ ?_, fun t ht ↦ ?_, hcA, fun t ht ↦ ?_, hcB⟩
  · have ht_pos : 0 < t := ht₀.trans_le (ht₀_lt.le.trans ht)
    have ht_sq : 2 * beta < t ^ 2 := by
      have h1 : Real.sqrt (2 * beta) < t := by
        have := (le_max_right (t₀ + 1) (Real.sqrt (2 * beta) + 1)).trans ht
        linarith
      exact (Real.sqrt_lt' ht_pos).1 h1
    have hnum : 0 < (beta * gamma + lam) * t ^ 2 - beta * lam := by
      nlinarith [mul_pos hb_pos hgamma]
    have hrew : (beta * gamma + lam) / t ^ 2 - beta * lam / t ^ 4 =
        ((beta * gamma + lam) * t ^ 2 - beta * lam) / t ^ 4 := by
      field_simp [ht_pos.ne']
    rw [hrew]
    exact div_pos hnum (by positivity)
  · have ht_pos : 0 < t := ht₀.trans_le (ht₀_lt.le.trans ht)
    rw [dissipCoeffA_def]
    have heq : -(beta * lam) / t ^ 3 + L * beta ^ 3 / (2 * t ^ 3) =
        -((beta * lam - L * beta ^ 3 / 2) / t ^ 3) := by
      field_simp [ht_pos.ne']; ring
    exact heq.le
  · have ht_pos : 0 < t := ht₀.trans_le (ht₀_lt.le.trans ht)
    have ht_sq : 2 * beta < t ^ 2 := by
      have h1 : Real.sqrt (2 * beta) < t := by
        have := (le_max_right (t₀ + 1) (Real.sqrt (2 * beta) + 1)).trans ht
        linarith
      exact (Real.sqrt_lt' ht_pos).1 h1
    have habs : |1 - beta / t ^ 2| ≤ 1 := by
      have hbt2 : beta / t ^ 2 ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
      rw [abs_of_nonneg (by linarith [div_pos hb_pos (sq_pos_of_pos ht_pos)])]
      linarith [div_pos hb_pos (sq_pos_of_pos ht_pos)]
    have hterm_abs : L * |1 - beta / t ^ 2| * (beta / t) ≤ L * beta / t := by
      have h1 : |1 - beta / t ^ 2| * (beta / t) ≤ 1 * (beta / t) :=
        mul_le_mul_of_nonneg_right habs (div_pos hb_pos ht_pos).le
      have h2 := mul_le_mul_of_nonneg_left h1 hL
      linarith [show L * (1 * (beta / t)) = L * beta / t by ring]
    have htail_neg : -(lam / t ^ 3) + 2 * beta * lam / t ^ 5 ≤ 0 := by
      have hrew : -(lam / t ^ 3) + 2 * beta * lam / t ^ 5 =
          -(lam * (t ^ 2 - 2 * beta)) / t ^ 5 := by
        field_simp [ht_pos.ne']; ring
      rw [hrew]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    rw [dissipCoeffB_def]
    have hsum : -gamma / t + L * beta / (2 * t) + L * beta / t =
        -((gamma - 3 * L * beta / 2) / t) := by
      field_simp [ht_pos.ne']; ring
    linarith

end LyapunovDefinitions

section LyapunovCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
/-- Any `L`-smooth potential `g : H → ℝ` is continuously Fréchet differentiable (`ContDiff ℝ 1`). -/
theorem contDiff_one_of_hasLipschitzGrad {L : ℝ} {g : H → ℝ} {grad : H → H}
    (hg : TauCeti.HasLipschitzGrad L g grad) : ContDiff ℝ 1 g := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y ↦ (hg.hasFDerivAt y).differentiableAt, ?_⟩
  have hfderiv_eq : fderiv ℝ g = fun y ↦ innerSL ℝ (grad y) :=
    funext fun y ↦ (hg.hasFDerivAt y).fderiv
  rw [hfderiv_eq]
  exact (innerSL ℝ).continuous.comp hg.continuous_grad

omit [FiniteDimensional ℝ H] in
/-- Any `L`-smooth potential `g` induces a `C¹` regularized potential `regEnergy g`. -/
theorem contDiff_one_regEnergy {L : ℝ} {g : H → ℝ} {grad : H → H}
    (hg : TauCeti.HasLipschitzGrad L g grad) : ContDiff ℝ 1 (regEnergy g) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z ↦ (hasFDerivAt_regEnergy (hg.hasFDerivAt z.fst)).differentiableAt, ?_⟩
  have hfderiv_eq : fderiv ℝ (regEnergy g) = fun z : WithLp 2 (H × H) ↦
      innerSL ℝ (WithLp.toLp 2 (grad z.fst + (z.fst - z.snd), z.snd - z.fst)) :=
    funext fun z ↦ (hasFDerivAt_regEnergy (hg.hasFDerivAt z.fst)).fderiv
  rw [hfderiv_eq]
  have h1 : Continuous fun z : WithLp 2 (H × H) ↦ grad z.fst + (z.fst - z.snd) :=
    (hg.continuous_grad.comp (WithLp.fstL 2 ℝ H H).continuous).add
      ((WithLp.fstL 2 ℝ H H).continuous.sub (WithLp.sndL 2 ℝ H H).continuous)
  have h2 : Continuous fun z : WithLp 2 (H × H) ↦ z.snd - z.fst :=
    (WithLp.sndL 2 ℝ H H).continuous.sub (WithLp.fstL 2 ℝ H H).continuous
  exact (innerSL ℝ).continuous.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuous.comp (h1.prodMk h2))

omit [FiniteDimensional ℝ H] in
/-- Algebraic identity expressing `regEnergy g (trajUV lam gamma beta x t)` as
`g (trajU beta x t) + (1 / 2) * ((β * γ + λ) / t ^ 2 - β * λ / t ^ 4) * ‖deriv x t‖ ^ 2` whenever
`0 ≤ (β * γ + λ) / t ^ 2 - β * λ / t ^ 4`. -/
theorem regEnergy_trajUV_eq {g : H → ℝ} {lam gamma beta : ℝ} (x : ℝ → H) {t : ℝ}
    (hw : 0 ≤ (beta * gamma + lam) / t ^ 2 - beta * lam / t ^ 4) :
    regEnergy g (trajUV lam gamma beta x t) =
      g (trajU beta x t) +
        (1 / 2 : ℝ) * ((beta * gamma + lam) / t ^ 2 - beta * lam / t ^ 4) * ‖deriv x t‖ ^ 2 := by
  rw [trajUV_def, regEnergy_apply]
  have hdiff : trajU beta x t - trajV lam gamma beta x t =
      (-Real.sqrt ((beta * gamma + lam) / t ^ 2 - beta * lam / t ^ 4)) • deriv x t := by
    rw [trajU_def, trajV_def, add_smul, neg_smul]
    abel
  change g (trajU beta x t) +
    (1 / 2 : ℝ) * ‖trajU beta x t - trajV lam gamma beta x t‖ ^ 2 = _
  rw [hdiff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq, Real.sq_sqrt hw]
  ring

private lemma hasDerivAt_lyapunovEnergy {L : ℝ} {g : H → ℝ} {grad : H → H}
    (hg : TauCeti.HasLipschitzGrad L g grad)
    {t₀ lam gamma beta : ℝ} (ht₀ : 0 < t₀)
    {u₀ v₀ : H} {x : ℝ → H} (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x)
    {t : ℝ} (ht : t₀ < t) :
    let E : ℝ → ℝ := fun s ↦
      g (trajU beta x s) +
        (1 / 2 : ℝ) * ((beta * gamma + lam) / s ^ 2 - beta * lam / s ^ 4) * ‖deriv x s‖ ^ 2
    HasDerivAt E
      (⟪grad (trajU beta x t) - grad (x t),
          (beta / t) • deriv (deriv x) t + (1 - beta / t ^ 2) • deriv x t⟫ +
        (-((beta * lam) / t ^ 3) * ‖deriv (deriv x) t‖ ^ 2 -
          ((gamma / t - gamma * beta / t ^ 3) +
            ((lam + beta * gamma) / t ^ 3 - 2 * beta * lam / t ^ 5)) * ‖deriv x t‖ ^ 2)) t := by
  intro E
  have ht_pos : 0 < t := ht₀.trans ht
  have ⟨hd_x, hd_dx⟩ := hx.hasDerivAt_and_deriv ht
  have hd_u : HasDerivAt (trajU beta x)
      ((beta / t) • deriv (deriv x) t + (1 - beta / t ^ 2) • deriv x t) t := by
    have hsc : HasDerivAt (fun s : ℝ ↦ beta / s) (-(beta / t ^ 2)) t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ beta * s⁻¹) (beta * -(t ^ 2)⁻¹) t :=
        (hasDerivAt_inv ht_pos.ne').const_mul beta
      convert h0 using 1
      · ext s; rw [div_eq_mul_inv]
      · ring
    have h1 := (hsc.fun_smul hd_dx).fun_add hd_x
    refine h1.congr_deriv ?_
    rw [sub_smul, one_smul, neg_smul]
    abel
  have hd_gu : HasDerivAt (fun s ↦ g (trajU beta x s))
      ⟪grad (trajU beta x t),
        (beta / t) • deriv (deriv x) t + (1 - beta / t ^ 2) • deriv x t⟫ t :=
    (((hg.hasFDerivAt (trajU beta x t)).comp_hasDerivAt t hd_u).congr_deriv
      (by simp [innerSL_apply_apply]))
  let w : ℝ → ℝ := fun s ↦ (beta * gamma + lam) / s ^ 2 - beta * lam / s ^ 4
  have hd_w : HasDerivAt w
      (-(2 * (beta * gamma + lam) / t ^ 3) + 4 * beta * lam / t ^ 5) t := by
    have hp2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-(2 * t) / (t ^ 2) ^ 2) t :=
      (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht_pos.ne')).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hp4 : HasDerivAt (fun s : ℝ ↦ (s ^ 4)⁻¹) (-(4 * t ^ 3) / (t ^ 4) ^ 2) t :=
      (((hasDerivAt_pow 4 t).inv (pow_ne_zero 4 ht_pos.ne')).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hw_eq : w = fun s ↦ (beta * gamma + lam) * (s ^ 2)⁻¹ - (beta * lam) * (s ^ 4)⁻¹ := by
      ext s; dsimp [w]; ring
    rw [hw_eq]
    refine ((hp2.const_mul (beta * gamma + lam)).fun_sub
      (hp4.const_mul (beta * lam))).congr_deriv ?_
    field_simp [ht_pos.ne']
    ring
  have hd_nsq : HasDerivAt (fun s ↦ ‖deriv x s‖ ^ 2) (2 * ⟪deriv (deriv x) t, deriv x t⟫) t := by
    have hinner := hd_dx.inner ℝ hd_dx
    refine (hinner.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
      (real_inner_self_eq_norm_sq (deriv x s)).symm)).congr_deriv ?_
    rw [real_inner_comm (deriv x t) (deriv (deriv x) t)]
    ring
  have hd_quad : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * w s * ‖deriv x s‖ ^ 2)
      (w t * ⟪deriv (deriv x) t, deriv x t⟫ +
        (-((lam + beta * gamma) / t ^ 3) + 2 * beta * lam / t ^ 5) * ‖deriv x t‖ ^ 2) t := by
    have hm := (hd_w.const_mul (1 / 2 : ℝ)).fun_mul hd_nsq
    refine hm.congr_deriv ?_
    dsimp [w]
    ring
  refine (hd_gu.fun_add hd_quad).congr_deriv ?_
  have heq_ode := hx.eq_on_Ici hg ht₀ t ht.le
  rw [gradient_eq_of_hasLipschitzGrad hg] at heq_ode
  have hgx : grad (x t) = -((lam / t ^ 2) • deriv (deriv x) t + (gamma / t) • deriv x t) := by
    apply eq_of_sub_eq_zero
    calc grad (x t) - -((lam / t ^ 2) • deriv (deriv x) t + (gamma / t) • deriv x t)
        = (lam / t ^ 2) • deriv (deriv x) t + (gamma / t) • deriv x t + grad (x t) := by abel
      _ = 0 := heq_ode
  set du : H := (beta / t) • deriv (deriv x) t + (1 - beta / t ^ 2) • deriv x t
  have hsplit_inner : ⟪grad (trajU beta x t), du⟫ =
      ⟪grad (trajU beta x t) - grad (x t), du⟫ + ⟪grad (x t), du⟫ := by
    rw [inner_sub_left, sub_add_cancel]
  have hgx_inner : ⟪grad (x t), du⟫ =
      -((beta * lam) / t ^ 3) * ‖deriv (deriv x) t‖ ^ 2 -
        w t * ⟪deriv (deriv x) t, deriv x t⟫ -
        (gamma / t - gamma * beta / t ^ 3) * ‖deriv x t‖ ^ 2 := by
    rw [hgx]
    dsimp [du, w]
    simp only [inner_neg_left, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (deriv x t) (deriv (deriv x) t)]
    field_simp [ht_pos.ne']
    ring
  rw [hsplit_inner, hgx_inner]
  ring

/-- Pointwise differential dissipation inequality `\eqref{e11}` for the Lyapunov functional
`s ↦ g(u(s)) + 1/2 ((β γ + λ)/s² - β λ/s⁴) ‖x'(s)‖²` at every `t > t₀`. -/
theorem lyapunovEnergy_deriv_le {L : ℝ} {g : H → ℝ} {grad : H → H}
    (hg : TauCeti.HasLipschitzGrad L g grad)
    {t₀ lam gamma beta : ℝ} (ht₀ : 0 < t₀) (hbeta : 0 < beta)
    {u₀ v₀ : H} {x : ℝ → H} (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x)
    {t : ℝ} (ht : t₀ < t) :
    let E : ℝ → ℝ := fun s ↦
      g (trajU beta x s) +
        (1 / 2 : ℝ) * ((beta * gamma + lam) / s ^ 2 - beta * lam / s ^ 4) * ‖deriv x s‖ ^ 2
    deriv E t ≤
      dissipCoeffA L lam beta t * ‖deriv (deriv x) t‖ ^ 2 +
        dissipCoeffB L lam gamma beta t * ‖deriv x t‖ ^ 2 := by
  intro E
  have ht_pos : 0 < t := ht₀.trans ht
  have hd := hasDerivAt_lyapunovEnergy hg ht₀ hx (beta := beta) ht
  rw [hd.deriv]
  set du : H := (beta / t) • deriv (deriv x) t + (1 - beta / t ^ 2) • deriv x t
  have hcs : ⟪grad (trajU beta x t) - grad (x t), du⟫ ≤
      L * ‖du‖ * ‖(beta / t) • deriv x t‖ := by
    have h1 := real_inner_le_norm (grad (trajU beta x t) - grad (x t)) du
    have h2 : ‖grad (trajU beta x t) - grad (x t)‖ ≤ L * ‖(beta / t) • deriv x t‖ := by
      simpa [trajU_def, add_sub_cancel_right] using hg.lipschitz (trajU beta x t) (x t)
    exact h1.trans (by
      have hm := mul_le_mul_of_nonneg_right h2 (norm_nonneg du)
      linarith [show L * ‖(beta / t) • deriv x t‖ * ‖du‖ =
        L * ‖du‖ * ‖(beta / t) • deriv x t‖ by ring])
  have hdu_prod : ‖du‖ * ‖(beta / t) • deriv x t‖ ≤
      (1 / 2 : ℝ) * ((beta / t) ^ 3 * ‖deriv (deriv x) t‖ ^ 2 + (beta / t) * ‖deriv x t‖ ^ 2) +
        |1 - beta / t ^ 2| * (beta / t) * ‖deriv x t‖ ^ 2 := by
    have htri : ‖du‖ ≤ (beta / t) * ‖deriv (deriv x) t‖ + |1 - beta / t ^ 2| * ‖deriv x t‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (div_pos hbeta ht_pos)]
    have hbt_norm : ‖(beta / t) • deriv x t‖ = (beta / t) * ‖deriv x t‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hbeta ht_pos)]
    rw [hbt_norm]
    have hmul := mul_le_mul_of_nonneg_right htri
      (mul_nonneg (div_pos hbeta ht_pos).le (norm_nonneg (deriv x t)))
    have hamgm : ((beta / t) * ‖deriv (deriv x) t‖) * ((beta / t) * ‖deriv x t‖) ≤
        (1 / 2 : ℝ) *
          ((beta / t) ^ 3 * ‖deriv (deriv x) t‖ ^ 2 + (beta / t) * ‖deriv x t‖ ^ 2) := by
      have hsq : 0 ≤ ((beta / t) * ‖deriv (deriv x) t‖ - ‖deriv x t‖) ^ 2 := sq_nonneg _
      have hb_pos : 0 < beta / t := div_pos hbeta ht_pos
      nlinarith [mul_nonneg hb_pos.le hsq]
    nlinarith
  have hL_prod := mul_le_mul_of_nonneg_left hdu_prod hg.nonneg
  rw [dissipCoeffA_def, dissipCoeffB_def]
  have halgA : -((beta * lam) / t ^ 3) + L * ((1 / 2 : ℝ) * (beta / t) ^ 3) =
      -(beta * lam) / t ^ 3 + L * beta ^ 3 / (2 * t ^ 3) := by
    field_simp [ht_pos.ne']
  have halgB : -((gamma / t - gamma * beta / t ^ 3) +
        ((lam + beta * gamma) / t ^ 3 - 2 * beta * lam / t ^ 5)) +
      L * ((1 / 2 : ℝ) * (beta / t) + |1 - beta / t ^ 2| * (beta / t)) =
      -gamma / t + L * beta / (2 * t) + L * |1 - beta / t ^ 2| * (beta / t) -
        lam / t ^ 3 + 2 * beta * lam / t ^ 5 := by
    field_simp [ht_pos.ne']; ring
  nlinarith

/-- Local absolute continuity on `[t₀, ∞)` of the Lyapunov functional
`s ↦ g(u(s)) + 1/2 ((β γ + λ)/s² - β λ/s⁴) ‖x'(s)‖²`. -/
theorem ac_lyapunovEnergy {L : ℝ} {g : H → ℝ} {grad : H → H}
    (hg : TauCeti.HasLipschitzGrad L g grad)
    {t₀ lam gamma beta : ℝ} (ht₀ : 0 < t₀)
    {u₀ v₀ : H} {x : ℝ → H} (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x) :
    IsLocallyAbsContOn t₀ (fun s ↦
      g (trajU beta x s) +
        (1 / 2 : ℝ) * ((beta * gamma + lam) / s ^ 2 - beta * lam / s ^ 4) * ‖deriv x s‖ ^ 2) := by
  intro a b ha hab
  have ha_pos : 0 < a := ht₀.trans_le ha
  have hs_ne : ∀ s ∈ uIcc a b, s ≠ 0 := fun s hs ↦
    (ha_pos.trans_le (uIcc_of_le hab ▸ hs).1).ne'
  have hid_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s) a b :=
    (LipschitzWith.id.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  have hinv_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s⁻¹) a b := hid_ac.inv hs_ne
  have hbt_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ beta / s) a b :=
    (((LipschitzWith.const beta).lipschitzOnWith.absolutelyContinuousOnInterval).smul
      hinv_ac).congr fun s _ ↦ (div_eq_mul_inv beta s).symm
  have hu_ac : AbsolutelyContinuousOnInterval (trajU beta x) a b :=
    (hbt_ac.smul (hx.absCont_deriv a b ha hab)).add (hx.absCont a b ha hab)
  have hg_c1 := contDiff_one_of_hasLipschitzGrad hg
  have hgu_ac : AbsolutelyContinuousOnInterval (fun s ↦ g (trajU beta x s)) a b :=
    hu_ac.comp_of_contDiffAt fun _ _ ↦ hg_c1.contDiffAt
  have hw_ac : AbsolutelyContinuousOnInterval
      (fun s : ℝ ↦ (1 / 2 : ℝ) * ((beta * gamma + lam) / s ^ 2 - beta * lam / s ^ 4)) a b := by
    have hp2_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s ^ 2) a b :=
      hid_ac.comp_of_contDiffAt (φ := fun r : ℝ ↦ r ^ 2) fun _ _ ↦ (contDiff_id.pow 2).contDiffAt
    have hp4_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s ^ 4) a b :=
      hid_ac.comp_of_contDiffAt (φ := fun r : ℝ ↦ r ^ 4) fun _ _ ↦ (contDiff_id.pow 4).contDiffAt
    have hc1 :=
      ((LipschitzWith.const (beta * gamma + lam)).lipschitzOnWith.absolutelyContinuousOnInterval
        ).div hp2_ac fun s hs ↦ pow_ne_zero 2 (hs_ne s hs)
    have hc2 :=
      ((LipschitzWith.const (beta * lam)).lipschitzOnWith.absolutelyContinuousOnInterval).div
      hp4_ac fun s hs ↦ pow_ne_zero 4 (hs_ne s hs)
    have hdiff_ac : AbsolutelyContinuousOnInterval
        (fun s : ℝ ↦ (beta * gamma + lam) / s ^ 2 - beta * lam / s ^ 4) a b :=
      (hc1.add hc2.neg).congr fun s _ ↦ (sub_eq_add_neg _ _).symm
    exact ((LipschitzWith.const (1 / 2 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval).smul
      hdiff_ac
  have hnsq_ac : AbsolutelyContinuousOnInterval (fun s ↦ ‖deriv x s‖ ^ 2) a b :=
    (hx.absCont_deriv a b ha hab).comp_of_contDiffAt (φ := fun v : H ↦ ‖v‖ ^ 2)
      fun _ _ ↦ (contDiff_norm_sq ℝ).contDiffAt
  exact (hgu_ac.add (hw_ac.smul hnsq_ac)).congr fun s _ ↦ by simp [smul_eq_mul, mul_assoc]

end LyapunovCalculus

section IntegrabilityHelpers

/-- Continuous nonnegative functions on `[t₀, ∞)` whose integrals on `[t₁, T]` are uniformly
bounded above are Lebesgue integrable on `[t₀, ∞)`. -/
theorem integrableOn_of_continuousOn_bdd_intervalIntegral {f : ℝ → ℝ} {t₀ t₁ M : ℝ}
    (ht₀₁ : t₀ ≤ t₁) (hf_cont : ContinuousOn f (Ici t₀))
    (hf_nn : ∀ t ≥ t₁, 0 ≤ f t)
    (hbdd : ∀ T ≥ t₁, ∫ s in t₁..T, f s ≤ M) :
    IntegrableOn f (Ici t₀) := by
  have hI_tail : IntegrableOn f (Ioi t₁) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded M t₁
      (b := fun n : ℕ ↦ t₁ + (n : ℝ)) (l := atTop) (fun n ↦ ?_)
      (tendsto_atTop_add_const_left atTop t₁ tendsto_natCast_atTop_atTop) ?_
    · exact ((hf_cont.mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ht₀₁))).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    · refine Eventually.of_forall fun n ↦ ?_
      have hle : t₁ ≤ t₁ + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
      have heq : ∫ s in t₁..(t₁ + (n : ℝ)), ‖f s‖ = ∫ s in t₁..(t₁ + (n : ℝ)), f s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hle] at hs
          exact Real.norm_of_nonneg (hf_nn s hs.1)
      rw [heq]
      exact hbdd (t₁ + (n : ℝ)) hle
  have hI_init : IntegrableOn f (Icc t₀ t₁) :=
    (hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc
  have hunion : Ici t₀ = Icc t₀ t₁ ∪ Ioi t₁ := by
    ext s
    simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
    exact ⟨fun hs ↦ (le_or_gt s t₁).imp (fun h ↦ ⟨hs, h⟩) id,
      fun h ↦ h.elim And.left fun hgt ↦ ht₀₁.trans hgt.le⟩
  rw [hunion]
  exact hI_init.union hI_tail

/-- Prepending a continuous segment `[t₀, t₁]` to a tail-integrable function on `[t₁, ∞)` gives
integrability on `[t₀, ∞)`. -/
theorem integrableOn_of_continuousOn_tail {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hf_cont : ContinuousOn f (Ici t₀))
    (htail : IntegrableOn f (Ici t₁)) : IntegrableOn f (Ici t₀) := by
  have hunion : Ici t₀ = Icc t₀ t₁ ∪ Ici t₁ := by
    ext s
    simp only [mem_Ici, mem_union, mem_Icc]
    exact ⟨fun hs ↦ (le_total s t₁).imp (fun h ↦ ⟨hs, h⟩) id,
      fun h ↦ h.elim And.left fun hge ↦ ht₀₁.trans hge⟩
  rw [hunion]
  exact ((hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc).union htail

/-- If `‖f t‖ ^ 2 → 0` as `t → ∞`, then `f t → 0`. -/
theorem tendsto_zero_of_norm_sq_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (h : Tendsto (fun t ↦ ‖f t‖ ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t ↦ by simp [Real.sqrt_sq (norm_nonneg (f t))]

/-- Perturbing a trajectory by a term tending to `0` preserves its `ω`-limit set. -/
theorem omegaLimitSet_add_eq_of_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    {x δ : ℝ → E} (hδ : Tendsto δ atTop (𝓝 0)) :
    ODE.omegaLimitSet (fun t ↦ δ t + x t) = ODE.omegaLimitSet x := by
  ext xBar
  rw [ODE.mem_omegaLimitSet_iff_exists_seq, ODE.mem_omegaLimitSet_iff_exists_seq]
  refine ⟨fun ⟨t, ht, hlim⟩ ↦ ⟨t, ht, ?_⟩, fun ⟨t, ht, hlim⟩ ↦ ⟨t, ht, ?_⟩⟩
  · have hsub := hlim.sub (hδ.comp ht)
    rw [sub_zero] at hsub
    exact hsub.congr fun k ↦ by simp [Function.comp_apply]
  · have hadd := (hδ.comp ht).add hlim
    rw [zero_add] at hadd
    exact hadd

/-- From `(1 / t) • deriv x t → 0`, both `trajU beta x t - x t → 0` and
`trajV lam gamma beta x t - x t → 0` follow. -/
theorem tendsto_trajUV_diff_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {lam gamma beta t₁ : ℝ} (hpos : ∀ t ≥ t₁, 0 < (beta * gamma + lam) / t ^ 2 - beta * lam / t ^ 4)
    (ht₁ : 0 < t₁) (x : ℝ → H)
    (hdx_div_t_zero : Tendsto (fun t ↦ (1 / t) • deriv x t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ (beta / t) • deriv x t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦
        (Real.sqrt ((beta * gamma + lam) / t ^ 2 - beta * lam / t ^ 4) + beta / t) • deriv x t)
        atTop (𝓝 0) := by
  have hu : Tendsto (fun t ↦ (beta / t) • deriv x t) atTop (𝓝 0) := by
    have h := hdx_div_t_zero.const_smul beta
    rw [smul_zero] at h
    exact h.congr fun t ↦ by rw [smul_smul, mul_one_div]
  have hv : Tendsto (fun t ↦
      (Real.sqrt ((beta * gamma + lam) / t ^ 2 - beta * lam / t ^ 4) + beta / t) • deriv x t)
      atTop (𝓝 0) := by
    have hcoef_bdd : Tendsto
        (fun t : ℝ ↦ Real.sqrt (beta * gamma + lam - beta * lam * (1 / t ^ 2)) + beta)
        atTop (𝓝 (Real.sqrt (beta * gamma + lam - beta * lam * 0) + beta)) := by
      have hinv2 : Tendsto (fun s : ℝ ↦ 1 / s ^ 2) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))).congr
          fun s ↦ (one_div (s ^ 2)).symm
      exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv2)).sqrt).add tendsto_const_nhds
    have hprod := hcoef_bdd.smul hdx_div_t_zero
    rw [smul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop t₁] with t ht
    have ht_pos : 0 < t := ht₁.trans_le ht
    rw [smul_smul]
    congr 1
    have hrew : (beta * gamma + lam) / t ^ 2 - beta * lam / t ^ 4 =
        (beta * gamma + lam - beta * lam * (1 / t ^ 2)) * (1 / t) ^ 2 := by
      field_simp [ht_pos.ne']
    have hnn : 0 ≤ beta * gamma + lam - beta * lam * (1 / t ^ 2) := by
      have hp := hpos t ht
      rw [hrew] at hp
      exact nonneg_of_mul_nonneg_left hp.le (sq_pos_of_pos (one_div_pos.2 ht_pos))
    rw [hrew, Real.sqrt_mul hnn, Real.sqrt_sq (one_div_pos.2 ht_pos).le]
    ring
  exact ⟨hu, hv⟩

end IntegrabilityHelpers

end Papers.arxiv_2510_16864

end
