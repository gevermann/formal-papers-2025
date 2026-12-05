module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Abhinav, Partha Guha, Indranil
   Mukherjee, "Quasi-integrability from PT-symmetry", arXiv:2510.05065 (v1),
   https://arxiv.org/abs/2510.05065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05065.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quasi-KdV 1-Soliton and 2-Soliton $\mathcal{PT}$-Symmetry (Subsection 2.1)

Formalizes the $\mathcal{PT}$-symmetry properties, $\tau$-function positivity guard, and
phase-centering counterexamples for the quasi-KdV 1-soliton (`NEq1`) and 2-soliton (`NEq2`)
profiles in Subsection 2.1 of `arXiv:2510.05065v1`.

## Main declarations

- `isPTEvenReal_quasiKdVOneSoliton`,
  `not_isPTEvenReal_quasiKdVOneSoliton_of_delta_ne_zero`: $\mathcal{PT}$-evenness of `NEq1` at
  $\delta = 0$ and obstruction when $\delta \neq 0$.
- `quasiKdVTwoSolitonTau_pos`, `isPTEvenReal_quasiKdVTwoSoliton`,
  `not_isPTEvenReal_quasiKdVTwoSoliton_of_uncentered`,
  `exists_not_isPTEvenReal_quasiKdVTwoSoliton`: strict positivity $0 < \tau(x, t)$ guarding
  $\log \tau$ in `NEq2`, $\mathcal{PT}$-evenness at $\delta_1 = \delta_2 = \Delta / 2$, and
  obstruction when phases are uncentered.

## Source correspondence

- `MS_arxiv_Final.tex` (`arXiv:2510.05065v1`), Subsection 2.1
  (`\label{Se2}`, lines 238–247, equations `NEq1`, `NEq2`).
-/

namespace Papers.arxiv_2510_05065

public section

private lemma cosh_eq_one_imp_eq_zero {x : ℝ} (h : Real.cosh x = 1) : x = 0 := by
  rw [Real.cosh_eq, Real.exp_neg] at h
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hsq : (Real.exp x - 1) ^ 2 = 0 := by
    calc
      (Real.exp x - 1) ^ 2 = Real.exp x * (2 * ((Real.exp x + (Real.exp x)⁻¹) / 2 - 1)) := by
        field_simp; ring
      _ = 0 := by rw [h]; ring
  exact Real.exp_injective ((sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)).trans Real.exp_zero.symm)

private lemma hasDerivAt_cosh_real (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  rw [show Real.cosh = fun y : ℝ ↦ (Real.exp y + Real.exp (-y)) / 2 from funext Real.cosh_eq,
    Real.sinh_eq]
  have hneg : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  exact (((Real.hasDerivAt_exp x).fun_add hneg).div_const (2 : ℝ)).congr_deriv (by ring)

private lemma hasDerivAt_sinh_real (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  rw [show Real.sinh = fun y : ℝ ↦ (Real.exp y - Real.exp (-y)) / 2 from funext Real.sinh_eq,
    Real.cosh_eq]
  have hneg : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  exact (((Real.hasDerivAt_exp x).fun_sub hneg).div_const (2 : ℝ)).congr_deriv (by ring)

/-- The quasi-KdV 1-soliton profile at $\delta = 0$ is $\mathcal{PT}$-even (`NEq1`). -/
theorem isPTEvenReal_quasiKdVOneSoliton (eps1 eps2 k omega : ℝ) :
    IsPTEvenReal (quasiKdVOneSoliton eps1 eps2 k omega 0) := by
  intro x t; simp only [ptReal_apply, quasiKdVOneSoliton_def]
  rw [show (k * -x - omega * -t + 0) / 2 = -((k * x - omega * t + 0) / 2) by ring, Real.cosh_neg]

/-- Nonzero phase shift $\delta \neq 0$ breaks $\mathcal{PT}$-evenness of the non-degenerate
quasi-KdV 1-soliton profile (`NEq1`). -/
theorem not_isPTEvenReal_quasiKdVOneSoliton_of_delta_ne_zero {eps1 eps2 k omega delta : ℝ}
    (hk : k ≠ 0) (hdelta : delta ≠ 0) (heps2 : 2 + eps2 ≠ 0)
    (heps1 : 1 - eps1 * k ^ 2 ≠ 0) :
    ¬IsPTEvenReal (quasiKdVOneSoliton eps1 eps2 k omega delta) := by
  intro hpt; have heq := hpt (delta / k) 0
  simp only [ptReal_apply, quasiKdVOneSoliton_def] at heq
  rw [show (k * -(delta / k) - omega * -0 + delta) / 2 = 0 by field_simp; ring,
    show (k * (delta / k) - omega * 0 + delta) / 2 = delta by field_simp; ring,
    Real.cosh_zero, inv_one, one_pow, mul_one] at heq
  have hamp : k ^ 2 / ((2 + eps2) * (1 - eps1 * k ^ 2)) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hk) (mul_ne_zero heps2 heps1)
  have hinv_sq : (Real.cosh delta)⁻¹ ^ 2 = 1 :=
    mul_left_cancel₀ hamp (heq.symm.trans (mul_one _).symm)
  have hcosh_pos : 0 < Real.cosh delta := Real.cosh_pos delta
  have hsq : Real.cosh delta ^ 2 = 1 := by
    calc Real.cosh delta ^ 2 = Real.cosh delta ^ 2 * (Real.cosh delta)⁻¹ ^ 2 := by
          rw [hinv_sq, mul_one]
      _ = 1 := by field_simp
  exact hdelta (cosh_eq_one_imp_eq_zero (by nlinarith))

/-- Strict positivity $0 < \tau(x, t)$ of the quasi-KdV 2-soliton $\tau$-function for all
parameters and space-time coordinates, guarding $\log \tau$ in `NEq2`. -/
theorem quasiKdVTwoSolitonTau_pos (k1 k2 omega1 omega2 delta1 delta2 bigDelta x t : ℝ) :
    0 < quasiKdVTwoSolitonTau k1 k2 omega1 omega2 delta1 delta2 bigDelta x t := by
  rw [quasiKdVTwoSolitonTau_def]
  have he1 := Real.exp_pos (bigDelta / 4)
  have he2 := Real.exp_pos (-bigDelta / 4)
  have hc1 := Real.cosh_pos (((k1 * x - omega1 * t + delta1 - bigDelta / 2) +
    (k2 * x - omega2 * t + delta2 - bigDelta / 2)) / 2)
  have hc2 := Real.cosh_pos (((k1 * x - omega1 * t + delta1 - bigDelta / 2) -
    (k2 * x - omega2 * t + delta2 - bigDelta / 2)) / 2)
  positivity

/-- The quasi-KdV 2-soliton profile with $\delta_1 = \delta_2 = \Delta / 2$ is
$\mathcal{PT}$-even (`NEq2`). -/
theorem isPTEvenReal_quasiKdVTwoSoliton (k1 k2 omega1 omega2 bigDelta : ℝ) :
    IsPTEvenReal
      (quasiKdVTwoSoliton k1 k2 omega1 omega2 (bigDelta / 2) (bigDelta / 2) bigDelta) := by
  intro x t
  let g : ℝ → ℝ → ℝ := fun y s ↦
    Real.log (quasiKdVTwoSolitonTau k1 k2 omega1 omega2 (bigDelta / 2) (bigDelta / 2) bigDelta y s)
  have hg_even : ∀ y s : ℝ, g (-y) (-s) = g y s := by
    intro y s; dsimp only [g]
    rw [quasiKdVTwoSolitonTau_def, quasiKdVTwoSolitonTau_def,
      show ((k1 * -y - omega1 * -s + bigDelta / 2 - bigDelta / 2) +
          (k2 * -y - omega2 * -s + bigDelta / 2 - bigDelta / 2)) / 2 =
        -(((k1 * y - omega1 * s + bigDelta / 2 - bigDelta / 2) +
          (k2 * y - omega2 * s + bigDelta / 2 - bigDelta / 2)) / 2) by ring,
      show ((k1 * -y - omega1 * -s + bigDelta / 2 - bigDelta / 2) -
          (k2 * -y - omega2 * -s + bigDelta / 2 - bigDelta / 2)) / 2 =
        -(((k1 * y - omega1 * s + bigDelta / 2 - bigDelta / 2) -
          (k2 * y - omega2 * s + bigDelta / 2 - bigDelta / 2)) / 2) by ring,
      Real.cosh_neg, Real.cosh_neg]
  have ht_odd : ∀ y : ℝ, deriv (fun s ↦ g y s) (-t) = -deriv (fun s ↦ g (-y) s) t := by
    intro y; have h1 := deriv_comp_neg (fun s ↦ g (-y) s) (-t)
    rw [funext (hg_even y)] at h1; simp only [neg_neg] at h1; linarith
  have hxt_even : deriv (fun y ↦ deriv (fun s ↦ g y s) (-t)) (-x) =
      deriv (fun y ↦ deriv (fun s ↦ g y s) t) x := by
    rw [funext ht_odd,
      show (fun y ↦ -deriv (fun s ↦ g (-y) s) t) =
        fun y ↦ (-1 : ℝ) * deriv (fun s ↦ g (-y) s) t from funext fun _ ↦ by ring,
      deriv_const_mul_field]
    have h2 := deriv_comp_neg (fun y ↦ deriv (fun s ↦ g y s) t) (-x)
    simp only [neg_neg] at h2; linarith
  simp only [ptReal_apply, quasiKdVTwoSoliton_def]
  change -deriv (fun y ↦ deriv (fun s ↦ g y s) (-t)) (-x) =
    -deriv (fun y ↦ deriv (fun s ↦ g y s) t) x
  rw [hxt_even]

/-- Uncentered phases $(\delta_1, \delta_2) = (2, 2) \neq (0, 0) = (\Delta / 2, \Delta / 2)$
with $(k_1, k_2, \omega_1, \omega_2, \Delta) = (1, 2, 1, 0, 0)$ break $\mathcal{PT}$-evenness of
the quasi-KdV 2-soliton profile (`NEq2`). -/
theorem not_isPTEvenReal_quasiKdVTwoSoliton_of_uncentered :
    ¬IsPTEvenReal (quasiKdVTwoSoliton 1 2 1 0 2 2 0) := by
  let tau : ℝ → ℝ → ℝ := fun y s ↦ Real.cosh ((3 * y - s + 4) / 2) + Real.cosh ((y + s) / 2)
  let tauX : ℝ → ℝ → ℝ := fun y s ↦
    (3 / 2 : ℝ) * Real.sinh ((3 * y - s + 4) / 2) + (1 / 2 : ℝ) * Real.sinh ((y + s) / 2)
  let tauT : ℝ → ℝ → ℝ := fun y s ↦
    -(1 / 2 : ℝ) * Real.sinh ((3 * y - s + 4) / 2) + (1 / 2 : ℝ) * Real.sinh ((y + s) / 2)
  let tauXT : ℝ → ℝ → ℝ := fun y s ↦
    -(3 / 4 : ℝ) * Real.cosh ((3 * y - s + 4) / 2) + (1 / 4 : ℝ) * Real.cosh ((y + s) / 2)
  have htau_eq : ∀ y s : ℝ, quasiKdVTwoSolitonTau 1 2 1 0 2 2 0 y s = tau y s := by
    intro y s; simp only [quasiKdVTwoSolitonTau_def, tau]
    rw [show ((1 * y - 1 * s + 2 - 0 / 2) + (2 * y - 0 * s + 2 - 0 / 2)) / 2 =
          (3 * y - s + 4) / 2 by ring,
      show ((1 * y - 1 * s + 2 - 0 / 2) - (2 * y - 0 * s + 2 - 0 / 2)) / 2 =
          -((y + s) / 2) by ring, Real.cosh_neg]
    norm_num
  have htau_ne : ∀ y s : ℝ, tau y s ≠ 0 := fun y s ↦ by
    rw [← htau_eq]; exact (quasiKdVTwoSolitonTau_pos 1 2 1 0 2 2 0 y s).ne'
  have hdt : ∀ y s : ℝ, deriv (fun r ↦ Real.log (tau y r)) s = tauT y s / tau y s := by
    intro y s
    have hd1 := (((hasDerivAt_const s (3 * y)).fun_sub (hasDerivAt_id s)).add_const 4).div_const
      (2 : ℝ)
    have hd2 := (((hasDerivAt_const s y).fun_add (hasDerivAt_id s)).div_const (2 : ℝ))
    have htau_dt : HasDerivAt (fun r ↦ tau y r) (tauT y s) s :=
      (((hasDerivAt_cosh_real _).comp s hd1).fun_add
        ((hasDerivAt_cosh_real _).comp s hd2)).congr_deriv (by dsimp only [tauT, id]; ring)
    exact (htau_dt.log (htau_ne y s)).deriv
  have hval : ∀ x : ℝ, quasiKdVTwoSoliton 1 2 1 0 2 2 0 x 0 =
      -((tauXT x 0 * tau x 0 - tauT x 0 * tauX x 0) / tau x 0 ^ 2) := by
    intro x
    simp only [quasiKdVTwoSoliton_def, htau_eq,
      show (fun y ↦ deriv (fun s ↦ Real.log (tau y s)) 0) = fun y ↦ tauT y 0 / tau y 0 from
        funext fun y ↦ hdt y 0]
    have ha := ((((hasDerivAt_id x).const_mul (3 : ℝ)).sub_const 0).add_const 4).div_const (2 : ℝ)
    have hb := (((hasDerivAt_id x).add_const 0).div_const (2 : ℝ))
    have hnum : HasDerivAt (fun y ↦ tauT y 0) (tauXT x 0) x :=
      ((((hasDerivAt_sinh_real _).comp x ha).const_mul (-(1 / 2 : ℝ))).fun_add
        (((hasDerivAt_sinh_real _).comp x hb).const_mul (1 / 2 : ℝ))).congr_deriv
        (by dsimp only [tauXT, id]; ring)
    have hden : HasDerivAt (fun y ↦ tau y 0) (tauX x 0) x :=
      (((hasDerivAt_cosh_real _).comp x ha).fun_add
        ((hasDerivAt_cosh_real _).comp x hb)).congr_deriv (by dsimp only [tauX, id]; ring)
    exact congrArg Neg.neg (hnum.div hden (htau_ne x 0)).deriv
  have hm2 : quasiKdVTwoSoliton 1 2 1 0 2 2 0 (-2) 0 = 1 / 4 := by
    rw [hval (-2)]; dsimp only [tau, tauX, tauT, tauXT]
    rw [show (3 * (-2 : ℝ) - 0 + 4) / 2 = -1 by ring, show ((-2 : ℝ) + 0) / 2 = -1 by ring,
      Real.cosh_neg, Real.sinh_neg]
    have hc_ne : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
    field_simp; ring
  have hp2 : quasiKdVTwoSoliton 1 2 1 0 2 2 0 2 0 = 1 / (4 * Real.cosh 2 ^ 2) := by
    rw [hval 2]; dsimp only [tau, tauX, tauT, tauXT]
    rw [show (3 * (2 : ℝ) - 0 + 4) / 2 = 5 by ring, show ((2 : ℝ) + 0) / 2 = 1 by ring]
    have hsq5 := Real.cosh_sq_sub_sinh_sq 5; have hsq1 := Real.cosh_sq_sub_sinh_sq 1
    have hc6 := Real.cosh_add 5 1; have hc33 := Real.cosh_add 3 3
    have hsq3 := Real.cosh_sq_sub_sinh_sq 3
    have ha := Real.cosh_add 3 2; have hb := Real.cosh_add 3 (-2)
    rw [Real.cosh_neg, Real.sinh_neg] at hb; norm_num at hc6 hc33 ha hb
    have hnum_id :
        -((-(3 / 4 : ℝ) * Real.cosh 5 + (1 / 4 : ℝ) * Real.cosh 1) *
            (Real.cosh 5 + Real.cosh 1) -
          (-(1 / 2 : ℝ) * Real.sinh 5 + (1 / 2 : ℝ) * Real.sinh 1) *
            ((3 / 2 : ℝ) * Real.sinh 5 + (1 / 2 : ℝ) * Real.sinh 1)) =
        Real.cosh 3 ^ 2 := by
      have hc33' : Real.cosh 6 = Real.cosh 3 ^ 2 + Real.sinh 3 ^ 2 := by
        simpa [sq] using hc33
      linear_combination (3 / 4 : ℝ) * hsq5 - (1 / 4 : ℝ) * hsq1 - (1 / 2 : ℝ) * hc6 +
        (1 / 2 : ℝ) * hc33' - (1 / 2 : ℝ) * hsq3
    have hden_id : Real.cosh 5 + Real.cosh 1 = 2 * Real.cosh 3 * Real.cosh 2 := by linarith
    rw [← neg_div, hnum_id, hden_id]
    have hc2_ne : Real.cosh 2 ≠ 0 := (Real.cosh_pos 2).ne'
    have hc3_ne : Real.cosh 3 ≠ 0 := (Real.cosh_pos 3).ne'
    field_simp; ring
  intro hpt; have heq := hpt 2 0
  simp only [ptReal_apply, neg_zero] at heq; rw [hm2, hp2] at heq
  have hden_ne : 4 * Real.cosh 2 ^ 2 ≠ 0 := by positivity [Real.cosh_pos 2]
  have hc2_sq : Real.cosh 2 ^ 2 = 1 := by
    have := (div_eq_div_iff (by norm_num : (4 : ℝ) ≠ 0) hden_ne).mp heq; linarith
  have hc2_pos : 0 < Real.cosh 2 := Real.cosh_pos 2
  exact absurd (cosh_eq_one_imp_eq_zero (by nlinarith)) (by norm_num)

/-- Existential witness that uncentered phases break $\mathcal{PT}$-evenness of the quasi-KdV
2-soliton profile (`NEq2`). -/
theorem exists_not_isPTEvenReal_quasiKdVTwoSoliton :
    ∃ k1 k2 omega1 omega2 delta1 delta2 bigDelta : ℝ,
      ¬IsPTEvenReal (quasiKdVTwoSoliton k1 k2 omega1 omega2 delta1 delta2 bigDelta) :=
  ⟨1, 2, 1, 0, 2, 2, 0, not_isPTEvenReal_quasiKdVTwoSoliton_of_uncentered⟩

end

end Papers.arxiv_2510_05065
