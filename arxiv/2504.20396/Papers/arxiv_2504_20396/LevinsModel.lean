module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Robledo, Ramiro Bustamante,
   "Generalizing the Levins metapopulation model to time varying colonization and extinction
   rates", arXiv:2504.20396 (v1), https://arxiv.org/abs/2504.20396. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PeriodicBernoulli
public import PaperLib.Dynamics.NonautonomousDichotomy.ScalarBohlSpectrum

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Generalizing the Levins Metapopulation Model to Time-Varying Rates

Formalization of the classical and nonautonomous Levins metapopulation models from Robledo and
Bustamante, *Generalizing the Levins metapopulation model to time varying colonization and
extinction rates* (`arXiv:2504.20396v1`), built on
`PaperLib.Dynamics.NonautonomousDichotomy.ScalarBohlSpectrum`,
`PaperLib.Analysis.ODE.PeriodicBernoulli`, and `TauCeti.Analysis.ODE.ScalarLinear`:

1. **Nonautonomous Levins model**: difference rate `levinsDiff`, fundamental transition propagator
   `levinsTransition`, linear ODE bridge, solution predicate `IsLevinsSolOn` bridged to
   `ODE.IsBernoulliLogisticSolOn`, closed-form solution `levinsSol` bridged to
   `ODE.bernoulliLogisticIVP`, positivity from `p(0) > 0`, forward uniqueness on `[0, ∞)`,
   reciprocal identity, and `[0, 1]` invariance.
2. **Classical Levins model**: autonomous predicate `IsClassicalLevinsSolOn`, explicit solution
   `classicalLevinsSol`, exponential convergence to `1 - e / c` when `e < c` and to `0` when
   `c < e`, and explicit algebraic `(p₀⁻¹ + c * t)⁻¹` non-exponential decay when `c = e`.
3. **Bohl dichotomy spectrum and persistence/extinction**: specialization of the scalar dichotomy
   spectrum, spectral gaps, linear growth/decay estimates, explicit solution formula, persistence
   with uniform lower bound when `β⁺(e - c) < 0`, exponential extinction when `0 < β⁻(e - c)`
   (`levins_extinction_of_bohlLower_pos` for arbitrary `p(0) > 0`, and
   `levins_extinction_of_bohlLower_pos_of_le_one` preserving `L₀` when `p(0) ≤ 1`), and
   constant-colonization / constant-extinction corollaries.
4. **Repaired Puccia–Levins covariance formula and errata witnesses**: exact logarithmic
   time-average identity for `E_t(p)` with covariance `pucciaCov c p t`, asymptotic convergence to
   `0` of the logarithmic boundary term under persistence, periodic examples, and Lean
   counterexamples for the omitted constant factor and sign discrepancy in the source paper.

## Main declarations

- `levinsDiff`, `levinsTransition`, `IsLevinsSolOn`, `levinsSol`
- `levinsSol_eq_bernoulliLogisticIVP`, `pos_of_isLevinsSolOn`, `eqOn_levinsSol_of_isLevinsSolOn`,
  `levinsSol_inv_eq_one_add`, `levinsSol_le_one_of_le_one`, `levinsSol_lt_one_of_lt_one`
- `IsClassicalLevinsSolOn`, `classicalLevinsSol`, `classicalLevins_asymptotic`,
  `classicalLevins_tendsto`
- `levins_scalarDichotomySpectrum_eq_Icc`, `levins_hasScalarExpDichotomy_zero_iff`,
  `levins_linear_decay_of_bohlUpper_neg`, `levins_linear_growth_of_bohlLower_pos`,
  `levins_explicit_formula`, `levins_persistence_of_bohlUpper_neg`,
  `levins_persistence_invariance_of_bohlUpper_neg`,
  `levins_extinction_of_bohlLower_pos`, `levins_extinction_of_bohlLower_pos_of_le_one`,
  `levins_const_colonization_extinction`, `levins_const_colonization_persistence`,
  `levins_const_extinction_persistence`, `levins_const_extinction_extinction`
- `pucciaCov`, `timeAverage_levins_eq`, `tendsto_timeAverage_levins_sub`
- `linear_growth_unit_factor_counterexample`, `puccia_levins_plus_sign_counterexample`

## Source correspondence

Corresponds to `arXiv:2504.20396v1`:
- Section 2.1: Eqs. (2.2)–(2.3), Remark 1 (`IsClassicalLevinsSolOn`, `classicalLevinsSol`,
  `classicalLevins_asymptotic`, `classicalLevins_tendsto`).
- Section 2.2 (Eq. (2.4)), Section 3 (Eq. (3.1)), Section 3.1 (Eqs. (3.2)–(3.9)), and Section 3.2
  (Eqs. (3.10)–(3.11), Figure 1): `levinsDiff`, `levinsTransition`, `IsLevinsSolOn`, `levinsSol`,
  `pucciaCov`, `timeAverage_levins_eq`, `tendsto_timeAverage_levins_sub`.
- Appendix A: Proposition 1, Remark 3, Proposition 2, Theorem 1 (Eqs. (A.4)–(A.6)), and Tables
  2–3. See `README.md` (`## Formalization Notes`) for notes on statement discrepancies and
  counterexamples (`linear_growth_unit_factor_counterexample`,
  `puccia_levins_plus_sign_counterexample`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2504_20396

/-! ### 1. Nonautonomous Levins model, propagator, and explicit solution -/

section NonautonomousLevins

/-- Difference between the extinction rate `e` and colonization rate `c` at time `t`:
`e t - c t`. -/
def levinsDiff (e c : ℝ → ℝ) (t : ℝ) : ℝ := e t - c t

/-- Definitional unfolding of `levinsDiff`. -/
theorem levinsDiff_def (e c : ℝ → ℝ) : levinsDiff e c = fun t ↦ e t - c t := rfl

/-- Pointwise evaluation of `levinsDiff`. -/
@[simp, grind =]
theorem levinsDiff_apply (e c : ℝ → ℝ) (t : ℝ) : levinsDiff e c t = e t - c t := rfl

/-- Continuity of `levinsDiff e c` on `[0, ∞)` when `c` and `e` are continuous on `[0, ∞)`. -/
theorem continuousOn_levinsDiff {c e : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0)) :
    ContinuousOn (levinsDiff e c) (Ici 0) :=
  he.sub hc

/-- Boundedness of `levinsDiff e c` on `[0, ∞)` from boundedness of `c` and `e` on `[0, ∞)`. -/
theorem bounded_levinsDiff {c e : ℝ → ℝ}
    (hc : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M) :
    ∃ M : ℝ, ∀ t ≥ 0, |levinsDiff e c t| ≤ M := by
  obtain ⟨Mc, hMc⟩ := hc
  obtain ⟨Me, hMe⟩ := he
  refine ⟨Me + Mc, fun t ht ↦ ?_⟩
  rw [levinsDiff_apply, sub_eq_add_neg]
  exact (abs_add_le (e t) (-c t)).trans (by rw [abs_neg]; exact add_le_add (hMe t ht) (hMc t ht))

/-- Fundamental transition operator `Φ(t, s) = exp (∫ r in s..t, (e r - c r))` associated to
the linear ODE `v' = (e - c) v`. -/
noncomputable def levinsTransition (e c : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  Dynamics.scalarPropagator (levinsDiff e c)

/-- Definitional unfolding of `levinsTransition`. -/
theorem levinsTransition_def (e c : ℝ → ℝ) :
    levinsTransition e c = Dynamics.scalarPropagator (levinsDiff e c) := rfl

/-- Pointwise evaluation of `levinsTransition`. -/
@[simp, grind =]
theorem levinsTransition_apply (e c : ℝ → ℝ) (t s : ℝ) :
    levinsTransition e c t s = Real.exp (∫ r in s..t, levinsDiff e c r) := rfl

/-- Diagonal identity `Φ(t, t) = 1` for `levinsTransition`. -/
theorem levinsTransition_self (e c : ℝ → ℝ) (t : ℝ) : levinsTransition e c t t = 1 :=
  Dynamics.scalarPropagator_self (levinsDiff e c) t

/-- Strict positivity of `levinsTransition e c t s` everywhere. -/
theorem levinsTransition_pos (e c : ℝ → ℝ) (t s : ℝ) : 0 < levinsTransition e c t s :=
  Dynamics.scalarPropagator_pos (levinsDiff e c) t s

/-- Nonvanishing of `levinsTransition e c t s` everywhere. -/
theorem levinsTransition_ne_zero (e c : ℝ → ℝ) (t s : ℝ) : levinsTransition e c t s ≠ 0 :=
  Dynamics.scalarPropagator_ne_zero (levinsDiff e c) t s

/-- Cocycle property `Φ(t, u) * Φ(u, s) = Φ(t, s)` on `[0, ∞)`. -/
theorem levinsTransition_mul {c e : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0))
    {t u s : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : 0 ≤ s) :
    levinsTransition e c t u * levinsTransition e c u s = levinsTransition e c t s :=
  Dynamics.scalarPropagator_mul (continuousOn_levinsDiff hc he) ht hu hs

/-- Inversion identity `(Φ(t, s))⁻¹ = Φ(s, t)`. -/
theorem levinsTransition_inv (e c : ℝ → ℝ) (t s : ℝ) :
    (levinsTransition e c t s)⁻¹ = levinsTransition e c s t :=
  Dynamics.scalarPropagator_inv (levinsDiff e c) t s

/-- Half-line derivative of `τ ↦ levinsTransition e c τ s` on `[0, ∞)`. -/
theorem hasDerivWithinAt_levinsTransition_fst {c e : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ levinsTransition e c τ s)
      (levinsDiff e c t * levinsTransition e c t s) (Ici 0) t :=
  Dynamics.hasDerivWithinAt_scalarPropagator_fst (continuousOn_levinsDiff hc he) hs ht

/-- Half-line derivative of `σ ↦ levinsTransition e c t σ` on `[0, ∞)`. -/
theorem hasDerivWithinAt_levinsTransition_snd {c e : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0))
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun σ ↦ levinsTransition e c t σ)
      (-levinsDiff e c s * levinsTransition e c t s) (Ici 0) s :=
  Dynamics.hasDerivWithinAt_scalarPropagator_snd (continuousOn_levinsDiff hc he) ht hs

/-- Linear ODE transition representation: every solution of `v' = (e - c) v` on `[0, ∞)` satisfies
`v t = levinsTransition e c t t₀ * v t₀`. -/
theorem levinsLinear_eq_levinsTransition_mul {c e v : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0))
    (hv : ∀ t ∈ Ici 0, HasDerivWithinAt v (levinsDiff e c t * v t) (Ici 0) t)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : 0 ≤ t) :
    v t = levinsTransition e c t t₀ * v t₀ :=
  Dynamics.eq_scalarPropagator_mul_of_hasDerivWithinAt (continuousOn_levinsDiff hc he) hv ht₀ ht

/-- Linear ODE time-average representation from `t₀ ≥ 0`: for `0 ≤ t₀ < t`,
`v t = exp (timeAverage (levinsDiff e c) t₀ t * (t - t₀)) * v t₀`. -/
theorem levinsLinear_eq_exp_timeAverage {c e v : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0))
    (hv : ∀ t ∈ Ici 0, HasDerivWithinAt v (levinsDiff e c t * v t) (Ici 0) t)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t) :
    v t = Real.exp (Dynamics.timeAverage (levinsDiff e c) t₀ t * (t - t₀)) * v t₀ := by
  rw [levinsLinear_eq_levinsTransition_mul hc he hv ht₀ (ht₀.trans hlt.le),
    levinsTransition_def, Dynamics.scalarPropagator_eq_exp_timeAverage (levinsDiff e c) hlt.ne',
    mul_comm (t - t₀)]

/-- Linear ODE time-average representation from `0`: for `0 < t`,
`v t = exp (timeAverage (levinsDiff e c) 0 t * t) * v 0`. -/
theorem levinsLinear_eq_exp_timeAverage_zero {c e v : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0))
    (hv : ∀ t ∈ Ici 0, HasDerivWithinAt v (levinsDiff e c t * v t) (Ici 0) t)
    {t : ℝ} (ht : 0 < t) :
    v t = Real.exp (Dynamics.timeAverage (levinsDiff e c) 0 t * t) * v 0 := by
  simpa only [sub_zero] using levinsLinear_eq_exp_timeAverage hc he hv le_rfl ht

/-- A function `p : ℝ → ℝ` solves the nonautonomous Levins metapopulation ODE
`p'(t) = c(t) p(t) (1 - p(t)) - e(t) p(t)` within `S ⊆ ℝ`. -/
def IsLevinsSolOn (c e p : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt p (c t * p t * (1 - p t) - e t * p t) S t

/-- Definitional equality for `IsLevinsSolOn`. -/
theorem isLevinsSolOn_def (c e p : ℝ → ℝ) (S : Set ℝ) :
    IsLevinsSolOn c e p S =
      (∀ t ∈ S, HasDerivWithinAt p (c t * p t * (1 - p t) - e t * p t) S t) := rfl

/-- Characterization of `IsLevinsSolOn`. -/
@[simp, grind =]
theorem isLevinsSolOn_iff (c e p : ℝ → ℝ) (S : Set ℝ) :
    IsLevinsSolOn c e p S ↔
      ∀ t ∈ S, HasDerivWithinAt p (c t * p t * (1 - p t) - e t * p t) S t := Iff.rfl

/-- Subset restriction for `IsLevinsSolOn`. -/
theorem IsLevinsSolOn.mono {c e p : ℝ → ℝ} {S T : Set ℝ}
    (hp : IsLevinsSolOn c e p T) (hST : S ⊆ T) : IsLevinsSolOn c e p S :=
  fun t ht ↦ (hp t (hST ht)).mono hST

/-- Every solution of the nonautonomous Levins ODE on `S` is continuous on `S`. -/
theorem IsLevinsSolOn.continuousOn {c e p : ℝ → ℝ} {S : Set ℝ}
    (hp : IsLevinsSolOn c e p S) : ContinuousOn p S :=
  fun t ht ↦ (hp t ht).continuousWithinAt

/-- Equivalence between the nonautonomous Levins ODE `p' = c p (1 - p) - e p` and the
Bernoulli–logistic ODE `p' = p * ((c - e) - c * p)`. -/
theorem isLevinsSolOn_iff_isBernoulliLogisticSolOn (c e p : ℝ → ℝ) (S : Set ℝ) :
    IsLevinsSolOn c e p S ↔ ODE.IsBernoulliLogisticSolOn (fun t ↦ c t - e t) c p S := by
  refine forall₂_congr fun t _ ↦ ?_
  rw [show c t * p t * (1 - p t) - e t * p t = p t * ((c t - e t) - c t * p t) by ring]

/-- Explicit closed-form forward solution of the nonautonomous Levins ODE starting from `p₀` at
`t = 0`. -/
noncomputable def levinsSol (c e : ℝ → ℝ) (p₀ t : ℝ) : ℝ :=
  (levinsTransition e c t 0 * p₀⁻¹ + ∫ s in (0 : ℝ)..t, levinsTransition e c t s * c s)⁻¹

/-- Definitional unfolding of `levinsSol`. -/
theorem levinsSol_def (c e : ℝ → ℝ) :
    levinsSol c e = fun p₀ t ↦
      (levinsTransition e c t 0 * p₀⁻¹ + ∫ s in (0 : ℝ)..t, levinsTransition e c t s * c s)⁻¹ :=
  rfl

/-- Pointwise evaluation of `levinsSol`. -/
@[simp, grind =]
theorem levinsSol_apply (c e : ℝ → ℝ) (p₀ t : ℝ) :
    levinsSol c e p₀ t =
      (levinsTransition e c t 0 * p₀⁻¹ + ∫ s in (0 : ℝ)..t, levinsTransition e c t s * c s)⁻¹ :=
  rfl

/-- At `t = 0`, `levinsSol` recovers the initial value `p₀`. -/
theorem levinsSol_zero (c e : ℝ → ℝ) (p₀ : ℝ) : levinsSol c e p₀ 0 = p₀ := by
  simp only [levinsSol_apply, levinsTransition_self, one_mul, intervalIntegral.integral_same,
    add_zero, inv_inv]

/-- Algebraic bridge between `levinsSol` and `ODE.bernoulliLogisticIVP` for `t ≥ 0` and
continuous rates on `[0, ∞)`. -/
theorem levinsSol_eq_bernoulliLogisticIVP {c e : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0))
    {p₀ t : ℝ} (ht : 0 ≤ t) :
    levinsSol c e p₀ t = ODE.bernoulliLogisticIVP (fun τ ↦ c τ - e τ) c 0 p₀ t := by
  let a : ℝ → ℝ := fun τ ↦ c τ - e τ
  have ha : ContinuousOn a (Ici 0) := hc.sub he
  have hdiff_eq : levinsDiff e c = fun r ↦ -a r := funext fun r ↦ by simp [a, levinsDiff_apply]
  have hneg : levinsTransition e c t 0 = Real.exp (-(∫ r in (0 : ℝ)..t, a r)) := by
    rw [levinsTransition_apply, hdiff_eq, intervalIntegral.integral_neg]
  have hint_eq : ∫ s in (0 : ℝ)..t, levinsTransition e c t s * c s =
      Real.exp (-(∫ r in (0 : ℝ)..t, a r)) *
        ∫ s in (0 : ℝ)..t, c s * Real.exp (∫ u in (0 : ℝ)..s, a u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    have hint₁ : IntervalIntegrable a volume 0 s :=
      (ha.mono (ordConnected_Ici.uIcc_subset le_rfl hs.1)).intervalIntegrable
    have hint₂ : IntervalIntegrable a volume s t :=
      (ha.mono (ordConnected_Ici.uIcc_subset hs.1 ht)).intervalIntegrable
    have hsplit : ∫ u in s..t, a u = (∫ u in (0 : ℝ)..t, a u) - ∫ u in (0 : ℝ)..s, a u := by
      linarith [intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
    rw [levinsTransition_apply, hdiff_eq, intervalIntegral.integral_neg, hsplit,
      show -((∫ u in (0 : ℝ)..t, a u) - ∫ u in (0 : ℝ)..s, a u) =
        -(∫ u in (0 : ℝ)..t, a u) + ∫ u in (0 : ℝ)..s, a u by ring, Real.exp_add]
    ring
  rw [levinsSol_apply, ODE.bernoulliLogisticIVP_def, hneg, hint_eq, ← mul_add, mul_inv,
    ← Real.exp_neg, neg_neg, div_eq_mul_inv, mul_comm]

/-- Forward strict positivity of `levinsSol c e p₀ t` for `t ≥ 0`, `p₀ > 0`, and `c ≥ 0`. -/
theorem levinsSol_pos {c e : ℝ → ℝ} (hc_nn : ∀ s ≥ 0, 0 ≤ c s)
    {p₀ t : ℝ} (hp₀ : 0 < p₀) (ht : 0 ≤ t) : 0 < levinsSol c e p₀ t := by
  rw [levinsSol_apply, inv_pos]
  exact add_pos_of_pos_of_nonneg (mul_pos (levinsTransition_pos e c t 0) (inv_pos.mpr hp₀))
    (intervalIntegral.integral_nonneg ht fun s hs ↦
      mul_nonneg (levinsTransition_pos e c t s).le (hc_nn s hs.1))

/-- For continuous `c, e` on `[0, ∞)` with `c ≥ 0` and `p₀ > 0`, `levinsSol c e p₀` solves the
nonautonomous Levins ODE on `[0, ∞)`. -/
theorem isLevinsSolOn_levinsSol_Ici {c e : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0))
    (hc_nn : ∀ s ≥ 0, 0 ≤ c s) {p₀ : ℝ} (hp₀ : 0 < p₀) :
    IsLevinsSolOn c e (levinsSol c e p₀) (Ici 0) := by
  rw [isLevinsSolOn_iff_isBernoulliLogisticSolOn]
  have hsol := ODE.isBernoulliLogisticSolOn_bernoulliLogisticIVP_Ici
    (hc.sub he) hc (fun s hs ↦ hc_nn s hs) hp₀
  intro t ht
  refine ((hsol t ht).congr (fun s hs ↦ levinsSol_eq_bernoulliLogisticIVP hc he hs)
    (levinsSol_eq_bernoulliLogisticIVP hc he ht)).congr_deriv ?_
  rw [levinsSol_eq_bernoulliLogisticIVP hc he ht]; rfl

/-- Every solution of the nonautonomous Levins ODE on `[0, ∞)` with `p 0 > 0` remains strictly
positive for all `t ≥ 0`, proved via the linear integrating-factor identity on
`p' = (c (1 - p) - e) p`. -/
theorem pos_of_isLevinsSolOn {c e p : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0))
    (hp : IsLevinsSolOn c e p (Ici 0)) (hp₀ : 0 < p 0) :
    ∀ t ≥ 0, 0 < p t := by
  intro t ht
  let g : ℝ → ℝ := fun τ ↦ c τ * (1 - p τ) - e τ
  have hg : ContinuousOn g (Ici 0) := (hc.mul (continuousOn_const.sub hp.continuousOn)).sub he
  have hp_smul : ∀ τ ∈ Ici 0, HasDerivWithinAt p (g τ • p τ) (Ici 0) τ := fun τ hτ ↦ by
    refine (hp τ hτ).congr_deriv ?_
    simp only [g, smul_eq_mul]; ring
  have heq := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici hg hp_smul
    self_mem_Ici ht
  rw [heq, smul_eq_mul]
  exact mul_pos (Real.exp_pos _) hp₀

/-- Forward uniqueness on `[0, ∞)`: any solution `p` of the nonautonomous Levins ODE with
`p 0 > 0` agrees with `levinsSol c e (p 0)` on `[0, ∞)`. -/
theorem eqOn_levinsSol_of_isLevinsSolOn {c e p : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0))
    (hp : IsLevinsSolOn c e p (Ici 0)) (hp₀ : 0 < p 0) :
    EqOn p (levinsSol c e (p 0)) (Ici 0) := by
  have hpos := pos_of_isLevinsSolOn hc he hp hp₀
  have hbern := ODE.eqOn_bernoulliLogisticIVP_of_isBernoulliLogisticSolOn
    (hc.sub he) hc ((isLevinsSolOn_iff_isBernoulliLogisticSolOn c e p (Ici 0)).mp hp) hpos
  intro t ht
  exact (hbern ht).trans (levinsSol_eq_bernoulliLogisticIVP hc he ht).symm

/-- Reciprocal identity for `levinsSol`:
`(levinsSol c e p₀ t)⁻¹ = 1 + levinsTransition e c t 0 * (p₀⁻¹ - 1) + ∫ s in 0..t, Φ(t, s) e(s)`. -/
theorem levinsSol_inv_eq_one_add {c e : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0))
    {p₀ t : ℝ} (ht : 0 ≤ t) :
    (levinsSol c e p₀ t)⁻¹ =
      1 + levinsTransition e c t 0 * (p₀⁻¹ - 1) +
        ∫ s in (0 : ℝ)..t, levinsTransition e c t s * e s := by
  let g : ℝ → ℝ := fun s ↦ levinsTransition e c t s
  have hderiv_ici : ∀ s ∈ Ici 0,
      HasDerivWithinAt g (-levinsDiff e c s * g s) (Ici 0) s := fun s hs ↦
    hasDerivWithinAt_levinsTransition_snd hc he ht hs
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    ContinuousOn.mono (fun s hs ↦ (hderiv_ici s hs).continuousWithinAt) Icc_subset_Ici_self
  have hderiv_ioo : ∀ s ∈ Ioo 0 t, HasDerivAt g (g s * c s - g s * e s) s := fun s hs ↦ by
    refine ((hderiv_ici s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).congr_deriv ?_
    simp only [levinsDiff_apply]; ring
  have hint_c : IntervalIntegrable (fun s ↦ g s * c s) volume 0 t :=
    ((hg_cont.mul (hc.mono Icc_subset_Ici_self)).mono (by rw [uIcc_of_le ht])).intervalIntegrable
  have hint_e : IntervalIntegrable (fun s ↦ g s * e s) volume 0 t :=
    ((hg_cont.mul (he.mono Icc_subset_Ici_self)).mono (by rw [uIcc_of_le ht])).intervalIntegrable
  have hftc : ∫ s in (0 : ℝ)..t, (g s * c s - g s * e s) = g t - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hderiv_ioo
      (hint_c.sub hint_e)
  have hgt : g t = 1 := levinsTransition_self e c t
  have hsplit : (∫ s in (0 : ℝ)..t, g s * c s) - ∫ s in (0 : ℝ)..t, g s * e s =
      1 - levinsTransition e c t 0 := by
    rw [← intervalIntegral.integral_sub hint_c hint_e, hftc, hgt]
  rw [levinsSol_apply, inv_inv]
  change g 0 * p₀⁻¹ + ∫ s in (0 : ℝ)..t, g s * c s =
    1 + g 0 * (p₀⁻¹ - 1) + ∫ s in (0 : ℝ)..t, g s * e s
  linarith

/-- If `0 < p₀ ≤ 1` and `e ≥ 0` on `[0, ∞)`, then `0 < levinsSol c e p₀ t ≤ 1` for all `t ≥ 0`. -/
theorem levinsSol_le_one_of_le_one {c e : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0))
    (he_nn : ∀ s ≥ 0, 0 ≤ e s) {p₀ t : ℝ} (hp₀_pos : 0 < p₀) (hp₀_le : p₀ ≤ 1)
    (ht : 0 ≤ t) : 0 < levinsSol c e p₀ t ∧ levinsSol c e p₀ t ≤ 1 := by
  have hinv := levinsSol_inv_eq_one_add hc he ht (p₀ := p₀)
  have hp₀_inv : 1 ≤ p₀⁻¹ := by
    simpa only [inv_one] using (inv_le_inv₀ zero_lt_one hp₀_pos).mpr hp₀_le
  have hterm1 : 0 ≤ levinsTransition e c t 0 * (p₀⁻¹ - 1) :=
    mul_nonneg (levinsTransition_pos e c t 0).le (sub_nonneg.mpr hp₀_inv)
  have hterm2 : 0 ≤ ∫ s in (0 : ℝ)..t, levinsTransition e c t s * e s :=
    intervalIntegral.integral_nonneg ht fun s hs ↦
      mul_nonneg (levinsTransition_pos e c t s).le (he_nn s hs.1)
  have hge : 1 ≤ (levinsSol c e p₀ t)⁻¹ := by linarith
  have hpos : 0 < levinsSol c e p₀ t := inv_pos.mp (zero_lt_one.trans_le hge)
  have hle : levinsSol c e p₀ t ≤ 1 := by
    simpa only [inv_inv, inv_one] using (inv_le_inv₀ (zero_lt_one.trans_le hge) zero_lt_one).mpr hge
  exact ⟨hpos, hle⟩

/-- If `0 < p₀ < 1` and `e ≥ 0` on `[0, ∞)`, then `0 < levinsSol c e p₀ t < 1` for all `t ≥ 0`. -/
theorem levinsSol_lt_one_of_lt_one {c e : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0))
    (he_nn : ∀ s ≥ 0, 0 ≤ e s) {p₀ t : ℝ} (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < 1)
    (ht : 0 ≤ t) : 0 < levinsSol c e p₀ t ∧ levinsSol c e p₀ t < 1 := by
  have hinv := levinsSol_inv_eq_one_add hc he ht (p₀ := p₀)
  have hp₀_inv : 1 < p₀⁻¹ := by
    simpa only [inv_one] using (inv_lt_inv₀ zero_lt_one hp₀_pos).mpr hp₀_lt
  have hterm1 : 0 < levinsTransition e c t 0 * (p₀⁻¹ - 1) :=
    mul_pos (levinsTransition_pos e c t 0) (sub_pos.mpr hp₀_inv)
  have hterm2 : 0 ≤ ∫ s in (0 : ℝ)..t, levinsTransition e c t s * e s :=
    intervalIntegral.integral_nonneg ht fun s hs ↦
      mul_nonneg (levinsTransition_pos e c t s).le (he_nn s hs.1)
  have hgt : 1 < (levinsSol c e p₀ t)⁻¹ := by linarith
  exact ⟨inv_pos.mp (zero_lt_one.trans hgt), by
    simpa only [inv_inv, inv_one] using (inv_lt_inv₀ (zero_lt_one.trans hgt) zero_lt_one).mpr hgt⟩

end NonautonomousLevins

/-! ### 2. Classical autonomous Levins model -/

section ClassicalLevins

/-- A function `p : ℝ → ℝ` solves the classical autonomous Levins ODE
`p'(t) = c p(t) (1 - p(t)) - e p(t)` within `S ⊆ ℝ`. -/
def IsClassicalLevinsSolOn (c e : ℝ) (p : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt p (c * p t * (1 - p t) - e * p t) S t

/-- Definitional equality for `IsClassicalLevinsSolOn`. -/
theorem isClassicalLevinsSolOn_def (c e : ℝ) (p : ℝ → ℝ) (S : Set ℝ) :
    IsClassicalLevinsSolOn c e p S =
      (∀ t ∈ S, HasDerivWithinAt p (c * p t * (1 - p t) - e * p t) S t) := rfl

/-- Characterization of `IsClassicalLevinsSolOn`. -/
@[simp, grind =]
theorem isClassicalLevinsSolOn_iff (c e : ℝ) (p : ℝ → ℝ) (S : Set ℝ) :
    IsClassicalLevinsSolOn c e p S ↔
      ∀ t ∈ S, HasDerivWithinAt p (c * p t * (1 - p t) - e * p t) S t := Iff.rfl

/-- Subset restriction for `IsClassicalLevinsSolOn`. -/
theorem IsClassicalLevinsSolOn.mono {c e : ℝ} {p : ℝ → ℝ} {S T : Set ℝ}
    (hp : IsClassicalLevinsSolOn c e p T) (hST : S ⊆ T) : IsClassicalLevinsSolOn c e p S :=
  fun t ht ↦ (hp t (hST ht)).mono hST

/-- Continuity of any solution of the classical Levins ODE on `S`. -/
theorem IsClassicalLevinsSolOn.continuousOn {c e : ℝ} {p : ℝ → ℝ} {S : Set ℝ}
    (hp : IsClassicalLevinsSolOn c e p S) : ContinuousOn p S :=
  fun t ht ↦ (hp t ht).continuousWithinAt

/-- Bridge from `IsClassicalLevinsSolOn` to `IsLevinsSolOn` with constant rate functions. -/
theorem isClassicalLevinsSolOn_iff_isLevinsSolOn (c e : ℝ) (p : ℝ → ℝ) (S : Set ℝ) :
    IsClassicalLevinsSolOn c e p S ↔ IsLevinsSolOn (fun _ ↦ c) (fun _ ↦ e) p S :=
  Iff.rfl

/-- Bridge from `IsClassicalLevinsSolOn` to `ODE.IsBernoulliLogisticSolOn`. -/
theorem isClassicalLevinsSolOn_iff_isBernoulliLogisticSolOn (c e : ℝ) (p : ℝ → ℝ) (S : Set ℝ) :
    IsClassicalLevinsSolOn c e p S ↔
      ODE.IsBernoulliLogisticSolOn (fun _ ↦ c - e) (fun _ ↦ c) p S :=
  isLevinsSolOn_iff_isBernoulliLogisticSolOn (fun _ ↦ c) (fun _ ↦ e) p S

/-- Closed-form explicit solution of the classical autonomous Levins ODE `p' = c p (1 - p) - e p`
with initial value `p(0) = p₀`. -/
noncomputable def classicalLevinsSol (c e p₀ t : ℝ) : ℝ :=
  if e = c then (p₀⁻¹ + c * t)⁻¹
  else (p₀⁻¹ * Real.exp ((e - c) * t) + c * (Real.exp ((e - c) * t) - 1) / (e - c))⁻¹

/-- Definitional unfolding of `classicalLevinsSol`. -/
theorem classicalLevinsSol_def (c e p₀ t : ℝ) :
    classicalLevinsSol c e p₀ t =
      if e = c then (p₀⁻¹ + c * t)⁻¹
      else (p₀⁻¹ * Real.exp ((e - c) * t) + c * (Real.exp ((e - c) * t) - 1) / (e - c))⁻¹ :=
  rfl

/-- At `t = 0`, `classicalLevinsSol` recovers the initial value `p₀`. -/
theorem classicalLevinsSol_zero (c e p₀ : ℝ) : classicalLevinsSol c e p₀ 0 = p₀ := by
  rw [classicalLevinsSol_def]
  split_ifs <;> simp

/-- Exact identification of `classicalLevinsSol` with `levinsSol` for constant rates on all `ℝ`. -/
theorem classicalLevinsSol_eq_levinsSol (c e p₀ t : ℝ) :
    classicalLevinsSol c e p₀ t = levinsSol (fun _ ↦ c) (fun _ ↦ e) p₀ t := by
  have htrans : ∀ s : ℝ,
      levinsTransition (fun _ ↦ e) (fun _ ↦ c) t s = Real.exp ((e - c) * (t - s)) := fun s ↦ by
    rw [levinsTransition_apply, levinsDiff_def, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm]
  rw [classicalLevinsSol_def, levinsSol_apply, htrans 0, sub_zero]
  split_ifs with hec
  · have hsub : e - c = 0 := sub_eq_zero.mpr hec
    have hint : ∫ s in (0 : ℝ)..t, levinsTransition (fun _ ↦ e) (fun _ ↦ c) t s * c = c * t := by
      calc ∫ s in (0 : ℝ)..t, levinsTransition (fun _ ↦ e) (fun _ ↦ c) t s * c
          = ∫ _ in (0 : ℝ)..t, c := intervalIntegral.integral_congr fun s _ ↦ by
              rw [htrans s, hsub, zero_mul, Real.exp_zero, one_mul]
        _ = c * t := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    rw [hsub, zero_mul, Real.exp_zero, one_mul, hint]
  · have hd_ne : e - c ≠ 0 := sub_ne_zero.mpr hec
    have hF : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun x ↦ -(e - c)⁻¹ * Real.exp ((e - c) * (t - x)))
          (Real.exp ((e - c) * (t - s))) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun x ↦ (e - c) * (t - x)) (-(e - c)) s :=
        (((hasDerivAt_const s t).fun_sub (hasDerivAt_id s)).const_mul (e - c)).congr_deriv
          (by ring)
      refine (hlin.exp.const_mul (-(e - c)⁻¹)).congr_deriv ?_
      field_simp [hd_ne]
    have hint_exp : ∫ s in (0 : ℝ)..t, Real.exp ((e - c) * (t - s)) =
        (Real.exp ((e - c) * t) - 1) / (e - c) := by
      have hcont_exp : Continuous (fun x ↦ Real.exp ((e - c) * (t - x))) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_const.fun_sub continuous_id))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont_exp.intervalIntegrable 0 t)]
      simp only [sub_self, sub_zero, mul_zero, Real.exp_zero]
      field_simp [hd_ne]; ring
    have hint : ∫ s in (0 : ℝ)..t, levinsTransition (fun _ ↦ e) (fun _ ↦ c) t s * c =
        c * (Real.exp ((e - c) * t) - 1) / (e - c) := by
      calc ∫ s in (0 : ℝ)..t, levinsTransition (fun _ ↦ e) (fun _ ↦ c) t s * c
          = (∫ s in (0 : ℝ)..t, Real.exp ((e - c) * (t - s))) * c := by
              rw [← intervalIntegral.integral_mul_const]
              exact intervalIntegral.integral_congr fun s _ ↦ by rw [htrans s]
        _ = c * (Real.exp ((e - c) * t) - 1) / (e - c) := by rw [hint_exp]; ring
    rw [hint, mul_comm (Real.exp ((e - c) * t)) p₀⁻¹]

/-- Bridge from `classicalLevinsSol` to `ODE.bernoulliLogisticIVP` for `t ≥ 0`. -/
theorem classicalLevinsSol_eq_bernoulliLogisticIVP {c e p₀ t : ℝ} (ht : 0 ≤ t) :
    classicalLevinsSol c e p₀ t = ODE.bernoulliLogisticIVP (fun _ ↦ c - e) (fun _ ↦ c) 0 p₀ t :=
  (classicalLevinsSol_eq_levinsSol c e p₀ t).trans
    (levinsSol_eq_bernoulliLogisticIVP continuousOn_const continuousOn_const ht)

/-- For `0 ≤ c` and `0 < p₀`, `classicalLevinsSol c e p₀` solves the classical Levins ODE on
`[0, ∞)`. -/
theorem isClassicalLevinsSolOn_classicalLevinsSol_Ici {c e p₀ : ℝ}
    (hc : 0 ≤ c) (hp₀ : 0 < p₀) :
    IsClassicalLevinsSolOn c e (classicalLevinsSol c e p₀) (Ici 0) := by
  rw [isClassicalLevinsSolOn_iff_isLevinsSolOn]
  have hsol := isLevinsSolOn_levinsSol_Ici (c := fun _ ↦ c) (e := fun _ ↦ e)
    continuousOn_const continuousOn_const (fun _ _ ↦ hc) hp₀
  intro t ht
  refine ((hsol t ht).congr (fun s _ ↦ classicalLevinsSol_eq_levinsSol c e p₀ s)
    (classicalLevinsSol_eq_levinsSol c e p₀ t)).congr_deriv ?_
  rw [classicalLevinsSol_eq_levinsSol]

/-- Every solution of the classical Levins ODE on `[0, ∞)` with `p 0 > 0` agrees on `[0, ∞)` with
`classicalLevinsSol c e (p 0)`. -/
theorem eqOn_classicalLevinsSol_of_isClassicalLevinsSolOn {c e : ℝ} {p : ℝ → ℝ}
    (hp : IsClassicalLevinsSolOn c e p (Ici 0)) (hp₀ : 0 < p 0) :
    EqOn p (classicalLevinsSol c e (p 0)) (Ici 0) := by
  have heq := eqOn_levinsSol_of_isLevinsSolOn continuousOn_const continuousOn_const
    ((isClassicalLevinsSolOn_iff_isLevinsSolOn c e p (Ici 0)).mp hp) hp₀
  intro t ht
  exact (heq ht).trans (classicalLevinsSol_eq_levinsSol c e (p 0) t).symm

/-- **Asymptotic trichotomy for the classical Levins model**: for `0 < c`, `0 < e`, and
`0 < p 0 ≤ 1`:
- if `e < c`, `p t` converges exponentially to `1 - e / c`;
- if `c < e`, `p t` stays strictly positive and decays exponentially to `0`;
- if `c = e`, `p t = ((p 0)⁻¹ + c * t)⁻¹` converges to `0` slower than any exponential. -/
theorem classicalLevins_asymptotic {c e : ℝ} {p : ℝ → ℝ}
    (hc : 0 < c) (he : 0 < e) (hp₀ : 0 < p 0) (hp₀_le : p 0 ≤ 1)
    (hp : IsClassicalLevinsSolOn c e p (Ici 0)) :
    (e < c → ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      (∀ t ≥ 0, |p t - (1 - e / c)| ≤ C * Real.exp (-α * t)) ∧
      Tendsto p atTop (𝓝 (1 - e / c))) ∧
    (c < e → ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
      (∀ t ≥ 0, 0 < p t ∧ p t ≤ C * Real.exp (-η * t)) ∧
      Tendsto p atTop (𝓝 0)) ∧
    (c = e → (∀ t ≥ 0, p t = ((p 0)⁻¹ + c * t)⁻¹) ∧ Tendsto p atTop (𝓝 0) ∧
      (∀ L η : ℝ, 0 < η → ∃ t ≥ 0, L * Real.exp (-η * t) < p t)) := by
  have heq : ∀ t ≥ 0, p t = classicalLevinsSol c e (p 0) t :=
    fun t ht ↦ eqOn_classicalLevinsSol_of_isClassicalLevinsSolOn hp hp₀ ht
  refine ⟨fun hec ↦ ?_, fun hce ↦ ?_, fun hceq ↦ ?_⟩
  · let α : ℝ := c - e
    have hα : 0 < α := sub_pos.mpr hec
    let C : ℝ := |1 - (p 0)⁻¹ * (α / c)| + 1
    have hbound : ∀ t ≥ 0, |p t - (1 - e / c)| ≤ C * Real.exp (-α * t) := by
      intro t ht
      rw [heq t ht, classicalLevinsSol_def]
      simp only [hec.ne, ↓reduceIte]
      set E : ℝ := Real.exp (-α * t)
      set D : ℝ := (p 0)⁻¹ * E + c * (E - 1) / (e - c)
      have hE_pos : 0 < E := Real.exp_pos _
      have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hp0_inv : 1 ≤ (p 0)⁻¹ := by
        simpa only [inv_one] using (inv_le_inv₀ zero_lt_one hp₀).mpr hp₀_le
      have hca_ge : 1 ≤ c / α := by rw [one_le_div hα]; linarith
      have hD_rew : D = (1 - E) * (c / α) + E * (p 0)⁻¹ := by
        dsimp [D]; rw [show e - c = -α by simp [α]]; field_simp [hα.ne']; ring
      have hD_ge : 1 ≤ D := by rw [hD_rew]; nlinarith [sub_nonneg.mpr hE_le]
      have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge
      have hpstar : 1 - e / c = α / c := by simp only [α]; field_simp [hc.ne']
      have hmul : D * (α / c) = 1 + ((p 0)⁻¹ * (α / c) - 1) * E := by
        rw [hD_rew]; field_simp [hc.ne', hα.ne']; ring
      have hdiff : D⁻¹ - (1 - e / c) = (1 - (p 0)⁻¹ * (α / c)) * E / D := by
        rw [hpstar, show D⁻¹ - α / c = (1 - D * (α / c)) / D by field_simp [hD_pos.ne'], hmul]
        ring
      rw [show (p 0)⁻¹ * Real.exp ((e - c) * t) + c * (Real.exp ((e - c) * t) - 1) / (e - c) =
        D by simp only [D, E, α, show e - c = -(c - e) by ring],
        hdiff, abs_div, abs_mul, abs_of_pos hE_pos, abs_of_pos hD_pos]
      calc |1 - (p 0)⁻¹ * (α / c)| * E / D
          ≤ |1 - (p 0)⁻¹ * (α / c)| * E / 1 :=
            div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hE_pos.le) zero_lt_one hD_ge
        _ ≤ C * E := by rw [div_one]; exact mul_le_mul_of_nonneg_right (by simp [C]) hE_pos.le
    have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-α * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id)).const_mul C
    refine ⟨C, α, by positivity, hα, hbound, tendsto_sub_nhds_zero_iff.mp
      (tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim))⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa only [Real.norm_eq_abs] using hbound t ht
  · let η : ℝ := e - c
    have hη : 0 < η := sub_pos.mpr hce
    have hbound : ∀ t ≥ 0, 0 < p t ∧ p t ≤ p 0 * Real.exp (-η * t) := by
      intro t ht
      rw [heq t ht, classicalLevinsSol_def]
      simp only [hce.ne', ↓reduceIte]
      set E : ℝ := Real.exp (η * t)
      set D : ℝ := (p 0)⁻¹ * E + c * (E - 1) / η
      have hE_ge : 1 ≤ E := Real.one_le_exp (mul_nonneg hη.le ht)
      have hterm_nn : 0 ≤ c * (E - 1) / η :=
        div_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hE_ge)) hη.le
      have hlow_pos : 0 < (p 0)⁻¹ * E := mul_pos (inv_pos.mpr hp₀) (Real.exp_pos _)
      have hlow_le : (p 0)⁻¹ * E ≤ D := le_add_of_nonneg_right hterm_nn
      have hD_pos : 0 < D := hlow_pos.trans_le hlow_le
      exact ⟨inv_pos.mpr hD_pos, ((inv_le_inv₀ hD_pos hlow_pos).mpr hlow_le).trans_eq
        (by dsimp only [E]; rw [mul_inv, inv_inv, ← Real.exp_neg, neg_mul])⟩
    have hlim : Tendsto (fun t : ℝ ↦ p 0 * Real.exp (-η * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hη) tendsto_id)).const_mul (p 0)
    refine ⟨p 0, η, hp₀, hη, hbound, tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (hbound t ht).1]; exact (hbound t ht).2
  · have heq' : ∀ t ≥ 0, p t = ((p 0)⁻¹ + c * t)⁻¹ := fun t ht ↦ by
      rw [heq t ht, classicalLevinsSol_def]; simp only [hceq.symm, ↓reduceIte]
    have hlin : Tendsto (fun t : ℝ ↦ (p 0)⁻¹ + c * t) atTop atTop := by
      simpa only [id_eq, add_comm] using
        (Tendsto.const_mul_atTop hc tendsto_id).atTop_add (tendsto_const_nhds (x := (p 0)⁻¹))
    refine ⟨heq', (tendsto_inv_atTop_zero.comp hlin).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (heq' t ht).symm), fun L η hη ↦ ?_⟩
    rcases le_or_gt L 0 with hL | hL
    · exact ⟨0, le_rfl, by rw [mul_zero, Real.exp_zero, mul_one]; exact hL.trans_lt hp₀⟩
    · set t : ℝ := max 1 (2 * L * ((p 0)⁻¹ + c) / η ^ 2)
      have ht1 : 1 ≤ t := le_max_left _ _
      have ht0 : 0 ≤ t := zero_le_one.trans ht1
      have hlin_le : (p 0)⁻¹ + c * t ≤ ((p 0)⁻¹ + c) * t := by nlinarith [inv_pos.mpr hp₀]
      have ht_ge : 2 * L * ((p 0)⁻¹ + c) / η ^ 2 ≤ t := le_max_right _ _
      have h1 : L * ((p 0)⁻¹ + c) ≤ (1 / 2) * η ^ 2 * t := by
        linarith [(div_le_iff₀ (sq_pos_of_pos hη)).mp ht_ge]
      have hquad : L * ((p 0)⁻¹ + c * t) ≤ (η * t) ^ 2 / 2 := calc
        L * ((p 0)⁻¹ + c * t) ≤ L * (((p 0)⁻¹ + c) * t) :=
          mul_le_mul_of_nonneg_left hlin_le hL.le
        _ = (L * ((p 0)⁻¹ + c)) * t := by ring
        _ ≤ ((1 / 2) * η ^ 2 * t) * t := mul_le_mul_of_nonneg_right h1 ht0
        _ = (η * t) ^ 2 / 2 := by ring
      have hexp_lt : L * ((p 0)⁻¹ + c * t) < Real.exp (η * t) :=
        hquad.trans_lt ((by nlinarith [mul_pos hη (zero_lt_one.trans_le ht1)] :
          (η * t) ^ 2 / 2 < 1 + η * t + (η * t) ^ 2 / 2).trans_le
          (Real.quadratic_le_exp_of_nonneg (mul_nonneg hη.le ht0)))
      have hden_pos : 0 < (p 0)⁻¹ + c * t := by positivity
      have hexp_pos : 0 < Real.exp (η * t) := Real.exp_pos _
      refine ⟨t, ht0, ?_⟩
      rw [heq' t ht0, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hexp_pos,
        inv_mul_eq_div, lt_div_iff₀ hden_pos]
      exact hexp_lt

/-- Classical Levins limit theorem: for `0 < c`, `0 < e`, `0 < p 0 ≤ 1`, any solution on `[0, ∞)`
converges to `1 - e / c` if `e < c` and to `0` if `c ≤ e`. -/
theorem classicalLevins_tendsto {c e : ℝ} {p : ℝ → ℝ}
    (hc : 0 < c) (he : 0 < e) (hp₀ : 0 < p 0) (hp₀_le : p 0 ≤ 1)
    (hp : IsClassicalLevinsSolOn c e p (Ici 0)) :
    Tendsto p atTop (𝓝 (if e < c then 1 - e / c else 0)) := by
  have hasymp := classicalLevins_asymptotic hc he hp₀ hp₀_le hp
  rcases lt_trichotomy e c with hec | rfl | hce
  · simp only [hec, ↓reduceIte]; exact (hasymp.1 hec).choose_spec.choose_spec.2.2.2
  · simp only [lt_irrefl, ↓reduceIte]; exact (hasymp.2.2 rfl).2.1
  · simp only [not_lt_of_gt hce, ↓reduceIte]; exact (hasymp.2.1 hce).choose_spec.choose_spec.2.2.2

end ClassicalLevins

/-! ### 3. Dichotomy spectrum, Bohl asymptotics, persistence/extinction, and tables -/

section BohlPersistenceAndExtinction

/-- Scalar dichotomy spectrum of `v' = (e - c) v` equals `[β⁻(e - c), β⁺(e - c)]`. -/
theorem levins_scalarDichotomySpectrum_eq_Icc {c e : ℝ → ℝ}
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M) :
    Dynamics.scalarDichotomySpectrum (levinsDiff e c) =
      Icc (Dynamics.bohlLower (levinsDiff e c)) (Dynamics.bohlUpper (levinsDiff e c)) :=
  Dynamics.scalarDichotomySpectrum_eq_Icc (bounded_levinsDiff hc_bdd he_bdd)

/-- Forward spectral gap characterization for `v' = (e - c) v`: a forward exponential dichotomy at
shift `λ` holds if and only if `β⁺(e - c) < λ`. -/
theorem levins_hasForwardScalarExpDichotomy_iff {c e : ℝ → ℝ}
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M) (lam : ℝ) :
    Dynamics.HasForwardScalarExpDichotomy (levinsDiff e c) lam ↔
      Dynamics.bohlUpper (levinsDiff e c) < lam :=
  Dynamics.hasForwardScalarExpDichotomy_iff (bounded_levinsDiff hc_bdd he_bdd) lam

/-- Backward spectral gap characterization for `v' = (e - c) v`: a backward exponential dichotomy
at shift `λ` holds if and only if `λ < β⁻(e - c)`. -/
theorem levins_hasBackwardScalarExpDichotomy_iff {c e : ℝ → ℝ}
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M) (lam : ℝ) :
    Dynamics.HasBackwardScalarExpDichotomy (levinsDiff e c) lam ↔
      lam < Dynamics.bohlLower (levinsDiff e c) :=
  Dynamics.hasBackwardScalarExpDichotomy_iff (bounded_levinsDiff hc_bdd he_bdd) lam

/-- Exponential dichotomy of `v' = (e - c) v` on `[0, ∞)` at `0` holds if and only if
`0 ∉ [β⁻(e - c), β⁺(e - c)]`. -/
theorem levins_hasScalarExpDichotomy_zero_iff {c e : ℝ → ℝ}
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M) :
    Dynamics.HasScalarExpDichotomy (levinsDiff e c) 0 ↔
      (0 : ℝ) ∉ Icc (Dynamics.bohlLower (levinsDiff e c))
        (Dynamics.bohlUpper (levinsDiff e c)) :=
  Dynamics.hasScalarExpDichotomy_zero_iff (bounded_levinsDiff hc_bdd he_bdd)

/-- Linear decay estimate when `β⁺(e - c) < 0`: any solution of `x' = (e - c) x` on `[0, ∞)`
satisfies `|x t| ≤ K * |x t₀| * exp (-α * (t - t₀))` for `0 ≤ t₀ ≤ t` and tends to `0`. -/
theorem levins_linear_decay_of_bohlUpper_neg {c e x : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M)
    (hbohl : Dynamics.bohlUpper (levinsDiff e c) < 0)
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (levinsDiff e c t * x t) (Ici 0) t) :
    (∃ K α : ℝ, 1 ≤ K ∧ 0 < α ∧ ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      |x t| ≤ K * |x t₀| * Real.exp (-α * (t - t₀))) ∧ Tendsto x atTop (𝓝 0) :=
  ⟨Dynamics.exists_exp_decay_of_bohlUpper_neg (continuousOn_levinsDiff hc_cont he_cont)
      (bounded_levinsDiff hc_bdd he_bdd) hbohl hx,
    Dynamics.tendsto_zero_of_bohlUpper_neg (continuousOn_levinsDiff hc_cont he_cont)
      (bounded_levinsDiff hc_bdd he_bdd) hbohl hx⟩

/-- Repaired linear growth estimate when `0 < β⁻(e - c)`: any solution of `x' = (e - c) x` on
`[0, ∞)` satisfies `|x t₀| ≤ L * |x t| * exp (-η * (t - t₀))` (equivalently
`|x t₀| * exp (η * (t - t₀)) ≤ L * |x t|`) for `0 ≤ t₀ ≤ t`, and nontrivial solutions diverge to
`+∞` in absolute value. -/
theorem levins_linear_growth_of_bohlLower_pos {c e x : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M)
    (hbohl : 0 < Dynamics.bohlLower (levinsDiff e c))
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (levinsDiff e c t * x t) (Ici 0) t) :
    (∃ L η : ℝ, 1 ≤ L ∧ 0 < η ∧ ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      |x t₀| ≤ L * |x t| * Real.exp (-η * (t - t₀)) ∧
      |x t₀| * Real.exp (η * (t - t₀)) ≤ L * |x t|) ∧
    (∀ {t₀ : ℝ}, 0 ≤ t₀ → x t₀ ≠ 0 → Tendsto (fun t ↦ |x t|) atTop atTop) := by
  obtain ⟨L, η, hL, hη, hbound⟩ := Dynamics.exists_exp_growth_of_bohlLower_pos
    (continuousOn_levinsDiff hc_cont he_cont) (bounded_levinsDiff hc_bdd he_bdd) hbohl hx
  refine ⟨⟨L, η, hL, hη, fun t₀ t ht₀ hle ↦ ?_⟩, fun ht₀ hx₀ ↦
    Dynamics.tendsto_atTop_abs_of_bohlLower_pos (continuousOn_levinsDiff hc_cont he_cont)
      (bounded_levinsDiff hc_bdd he_bdd) hbohl hx ht₀ hx₀⟩
  have hb := hbound t₀ t ht₀ hle
  refine ⟨hb, ?_⟩
  rw [show -η * (t - t₀) = -(η * (t - t₀)) by ring, Real.exp_neg, mul_assoc,
    ← div_eq_mul_inv, ← mul_div_assoc] at hb
  exact (le_div_iff₀ (Real.exp_pos _)).mp hb

/-- Explicit formula for any solution `p` of the nonautonomous Levins ODE on `[0, ∞)` with
`p 0 > 0`: for all `t ≥ 0`, `p t = levinsSol c e (p 0) t`. -/
theorem levins_explicit_formula {c e p : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0))
    (hp₀ : 0 < p 0) (hp : IsLevinsSolOn c e p (Ici 0)) :
    ∀ t ≥ 0, p t = levinsSol c e (p 0) t :=
  fun _ ht ↦ eqOn_levinsSol_of_isLevinsSolOn hc he hp hp₀ ht

/-- **Persistence under `β⁺(e - c) < 0`**: for bounded continuous rates on `[0, ∞)` with `c ≥ 0`
and `β⁺(e - c) < 0`, every solution `p` of the nonautonomous Levins ODE with `p 0 > 0` admits an
exponentially decaying remainder `r` such that `p t = ((∫ s in 0..t, Φ(t, s) c(s)) + r t)⁻¹` and
a strictly positive uniform persistence lower bound `p_min ≤ p t` for `t ≥ T₀`. -/
theorem levins_persistence_of_bohlUpper_neg {c e p : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M)
    (hc_nn : ∀ t ≥ 0, 0 ≤ c t)
    (hp : IsLevinsSolOn c e p (Ici 0)) (hp₀ : 0 < p 0)
    (hbohl : Dynamics.bohlUpper (levinsDiff e c) < 0) :
    ∃ r : ℝ → ℝ,
      (∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ t ≥ 0, |r t| ≤ C * Real.exp (-α * t)) ∧
      (∀ t ≥ 0, p t = ((∫ s in (0 : ℝ)..t, levinsTransition e c t s * c s) + r t)⁻¹) ∧
      (∃ p_min T₀ : ℝ, 0 < p_min ∧ 0 ≤ T₀ ∧ ∀ t ≥ T₀, p_min ≤ p t) := by
  obtain ⟨Mc, hMc⟩ := hc_bdd
  have hMc_nn : 0 ≤ Mc := (abs_nonneg (c 0)).trans (hMc 0 le_rfl)
  obtain ⟨K, α, hK, hα, hfwd⟩ :=
    (levins_hasForwardScalarExpDichotomy_iff ⟨Mc, hMc⟩ he_bdd 0).mpr hbohl
  let r : ℝ → ℝ := fun t ↦ levinsTransition e c t 0 * (p 0)⁻¹
  let C : ℝ := K * (p 0)⁻¹
  have hC : 0 < C := mul_pos (zero_lt_one.trans_le hK) (inv_pos.mpr hp₀)
  have hr_bd : ∀ t ≥ 0, |r t| ≤ C * Real.exp (-α * t) := fun t ht ↦ by
    have hprop := hfwd t 0 le_rfl ht
    simp only [sub_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] at hprop
    rw [abs_of_pos (mul_pos (levinsTransition_pos e c t 0) (inv_pos.mpr hp₀))]
    exact (mul_le_mul_of_nonneg_right hprop (inv_pos.mpr hp₀).le).trans_eq (by ring)
  have hp_eq : ∀ t ≥ 0,
      p t = ((∫ s in (0 : ℝ)..t, levinsTransition e c t s * c s) + r t)⁻¹ := fun t ht ↦ by
    rw [levins_explicit_formula hc_cont he_cont hp₀ hp t ht, levinsSol_apply, add_comm]
  have hint_bd : ∀ t ≥ 0, ∫ s in (0 : ℝ)..t, levinsTransition e c t s * c s ≤ Mc * K / α := by
    intro t ht
    have hΦ_cont : ContinuousOn (fun s ↦ levinsTransition e c t s) (Icc 0 t) :=
      ContinuousOn.mono (fun s hs ↦
        (hasDerivWithinAt_levinsTransition_snd hc_cont he_cont ht hs).continuousWithinAt)
        Icc_subset_Ici_self
    have hint_lhs : IntervalIntegrable (fun s ↦ levinsTransition e c t s * c s) volume 0 t :=
      ((hΦ_cont.mul (hc_cont.mono Icc_subset_Ici_self)).mono
        (by rw [uIcc_of_le ht])).intervalIntegrable
    have hcont_e : Continuous (fun x ↦ Real.exp (-α * (t - x))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.fun_sub continuous_id))
    have hmono : ∫ s in (0 : ℝ)..t, levinsTransition e c t s * c s ≤
        (Mc * K) * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht hint_lhs
        ((continuous_const.mul hcont_e).intervalIntegrable 0 t) fun s hs ↦ ?_
      have hprop := hfwd t s hs.1 hs.2
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hprop
      exact (mul_le_mul hprop ((le_abs_self _).trans (hMc s hs.1)) (hc_nn s hs.1)
        (by positivity)).trans_eq (by ring)
    have hF : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun x ↦ α⁻¹ * Real.exp (-α * (t - x))) (Real.exp (-α * (t - s))) s :=
      fun s _ ↦ by
        have hlin : HasDerivAt (fun x ↦ -α * (t - x)) α s :=
          (((hasDerivAt_const s t).fun_sub (hasDerivAt_id s)).const_mul (-α)).congr_deriv
            (by ring)
        exact (hlin.exp.const_mul α⁻¹).congr_deriv (by field_simp [hα.ne'])
    have hexp_le : ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) ≤ α⁻¹ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont_e.intervalIntegrable 0 t)]
      simp only [sub_self, sub_zero, mul_zero, Real.exp_zero]
      have hsub_le : 1 - Real.exp (-α * t) ≤ 1 := sub_le_self 1 (Real.exp_pos _).le
      simpa only [mul_sub, mul_one] using mul_le_mul_of_nonneg_left hsub_le (inv_pos.mpr hα).le
    calc ∫ s in (0 : ℝ)..t, levinsTransition e c t s * c s
        ≤ (Mc * K) * α⁻¹ := hmono.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      _ = Mc * K / α := (div_eq_mul_inv _ _).symm
  let D_max : ℝ := Mc * K / α + C
  have hD_max_pos : 0 < D_max := add_pos_of_nonneg_of_pos (by positivity) hC
  refine ⟨r, ⟨C, α, hC, hα, hr_bd⟩, hp_eq, D_max⁻¹, 0,
    inv_pos.mpr hD_max_pos, le_rfl, fun t ht ↦ ?_⟩
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, levinsTransition e c t s * c s :=
    intervalIntegral.integral_nonneg ht fun s hs ↦
      mul_nonneg (levinsTransition_pos e c t s).le (hc_nn s hs.1)
  have hden_pos : 0 < (∫ s in (0 : ℝ)..t, levinsTransition e c t s * c s) + r t :=
    add_pos_of_nonneg_of_pos hint_nn (mul_pos (levinsTransition_pos e c t 0) (inv_pos.mpr hp₀))
  have hr_le : r t ≤ C := (le_abs_self (r t)).trans ((hr_bd t ht).trans
    (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) hC.le))
  rw [hp_eq t ht]
  exact (inv_le_inv₀ hD_max_pos hden_pos).mpr (add_le_add (hint_bd t ht) hr_le)

/-- Persistence combined with `[0, 1]` forward invariance under `e ≥ 0` and `0 < p 0 ≤ 1`. -/
theorem levins_persistence_invariance_of_bohlUpper_neg {c e p : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M)
    (hc_nn : ∀ t ≥ 0, 0 ≤ c t) (he_nn : ∀ t ≥ 0, 0 ≤ e t)
    (hp : IsLevinsSolOn c e p (Ici 0)) (hp₀_pos : 0 < p 0) (hp₀_le : p 0 ≤ 1)
    (hbohl : Dynamics.bohlUpper (levinsDiff e c) < 0) :
    ∃ p_min T₀ : ℝ, 0 < p_min ∧ 0 ≤ T₀ ∧ (∀ t ≥ T₀, p_min ≤ p t) ∧ (∀ t ≥ 0, p t ≤ 1) := by
  obtain ⟨_, _, _, p_min, T₀, hp_min, hT₀, hge⟩ :=
    levins_persistence_of_bohlUpper_neg hc_cont he_cont hc_bdd he_bdd hc_nn hp hp₀_pos hbohl
  refine ⟨p_min, T₀, hp_min, hT₀, hge, fun t ht ↦ ?_⟩
  rw [levins_explicit_formula hc_cont he_cont hp₀_pos hp t ht]
  exact (levinsSol_le_one_of_le_one hc_cont he_cont he_nn hp₀_pos hp₀_le ht).2

/-- Extinction upper bound preserving the backward dichotomy constant `L`: for `0 < β⁻(e - c)`,
`0 < p t ≤ L * p 0 * exp (-η * t)` for all `t ≥ 0`. -/
theorem levins_extinction_bound_of_bohlLower_pos {c e p : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M)
    (hc_nn : ∀ t ≥ 0, 0 ≤ c t) (hp : IsLevinsSolOn c e p (Ici 0)) (hp₀ : 0 < p 0)
    (hbohl : 0 < Dynamics.bohlLower (levinsDiff e c)) :
    ∃ L η : ℝ, 1 ≤ L ∧ 0 < η ∧
      (∀ t ≥ 0, 0 < p t ∧ p t ≤ L * p 0 * Real.exp (-η * t)) ∧
      Tendsto p atTop (𝓝 0) := by
  obtain ⟨L, η, hL, hη, hbwd⟩ :=
    (levins_hasBackwardScalarExpDichotomy_iff hc_bdd he_bdd 0).mpr hbohl
  have hbound : ∀ t ≥ 0, 0 < p t ∧ p t ≤ L * p 0 * Real.exp (-η * t) := by
    intro t ht
    have hpos : 0 < p t := pos_of_isLevinsSolOn hc_cont he_cont hp hp₀ t ht
    have hprop := hbwd 0 t le_rfl ht
    simp only [sub_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] at hprop
    change levinsTransition e c 0 t ≤ L * Real.exp (-η * t) at hprop
    rw [← levinsTransition_inv e c t 0] at hprop
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, levinsTransition e c t s * c s :=
      intervalIntegral.integral_nonneg ht fun s hs ↦
        mul_nonneg (levinsTransition_pos e c t s).le (hc_nn s hs.1)
    have hlow_pos : 0 < levinsTransition e c t 0 * (p 0)⁻¹ :=
      mul_pos (levinsTransition_pos e c t 0) (inv_pos.mpr hp₀)
    have hden_le : levinsTransition e c t 0 * (p 0)⁻¹ ≤
        levinsTransition e c t 0 * (p 0)⁻¹ + ∫ s in (0 : ℝ)..t, levinsTransition e c t s * c s :=
      le_add_of_nonneg_right hint_nn
    have hp_le : p t ≤ (levinsTransition e c t 0 * (p 0)⁻¹)⁻¹ := by
      rw [levins_explicit_formula hc_cont he_cont hp₀ hp t ht, levinsSol_apply]
      exact (inv_le_inv₀ (hlow_pos.trans_le hden_le) hlow_pos).mpr hden_le
    refine ⟨hpos, hp_le.trans ?_⟩
    rw [mul_inv, inv_inv]
    exact (mul_le_mul_of_nonneg_right hprop hp₀.le).trans_eq (by ring)
  have hlim : Tendsto (fun t : ℝ ↦ (L * p 0) * Real.exp (-η * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hη) tendsto_id)).const_mul (L * p 0)
  refine ⟨L, η, hL, hη, hbound, tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (hbound t ht).1]; exact (hbound t ht).2

/-- **Extinction under `0 < β⁻(e - c)` for `0 < p 0 ≤ 1`**: `p t ≤ L * exp (-η * t)` for all
`t ≥ 0` directly with the backward dichotomy constant `L ≥ 1`, and `p t → 0`. -/
theorem levins_extinction_of_bohlLower_pos_of_le_one {c e p : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M)
    (hc_nn : ∀ t ≥ 0, 0 ≤ c t) (hp : IsLevinsSolOn c e p (Ici 0))
    (hp₀ : 0 < p 0) (hp₀_le : p 0 ≤ 1)
    (hbohl : 0 < Dynamics.bohlLower (levinsDiff e c)) :
    ∃ L η : ℝ, 1 ≤ L ∧ 0 < η ∧
      (∀ t ≥ 0, 0 < p t ∧ p t ≤ L * Real.exp (-η * t)) ∧
      Tendsto p atTop (𝓝 0) := by
  obtain ⟨L, η, hL, hη, hbound, hlim⟩ := levins_extinction_bound_of_bohlLower_pos
    hc_cont he_cont hc_bdd he_bdd hc_nn hp hp₀ hbohl
  refine ⟨L, η, hL, hη, fun t ht ↦ ⟨(hbound t ht).1, (hbound t ht).2.trans ?_⟩, hlim⟩
  have hLp : L * p 0 ≤ L := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp₀_le (zero_lt_one.trans_le hL).le
  exact mul_le_mul_of_nonneg_right hLp (Real.exp_pos _).le

/-- **Extinction under `0 < β⁻(e - c)` for arbitrary `0 < p 0`**: there exist `L ≥ 1` and `η > 0`
such that `0 < p t ≤ L * exp (-η * t)` for all `t ≥ 0`, and `p t → 0`. -/
theorem levins_extinction_of_bohlLower_pos {c e p : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M)
    (hc_nn : ∀ t ≥ 0, 0 ≤ c t) (hp : IsLevinsSolOn c e p (Ici 0)) (hp₀ : 0 < p 0)
    (hbohl : 0 < Dynamics.bohlLower (levinsDiff e c)) :
    ∃ L η : ℝ, 1 ≤ L ∧ 0 < η ∧
      (∀ t ≥ 0, 0 < p t ∧ p t ≤ L * Real.exp (-η * t)) ∧
      Tendsto p atTop (𝓝 0) := by
  obtain ⟨L₀, η, hL₀, hη, hbound, hlim⟩ := levins_extinction_bound_of_bohlLower_pos
    hc_cont he_cont hc_bdd he_bdd hc_nn hp hp₀ hbohl
  exact ⟨max L₀ (L₀ * p 0), η, hL₀.trans (le_max_left _ _), hη, fun t ht ↦ ⟨(hbound t ht).1,
    (hbound t ht).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩,
    hlim⟩

/-- Constant colonization rate `c ≥ 0`, extinction scenario: when `c < β⁻(e)`, every positive
solution decays exponentially to `0`. -/
theorem levins_const_colonization_extinction {c : ℝ} {e p : ℝ → ℝ}
    (hc_nn : 0 ≤ c) (he_cont : ContinuousOn e (Ici 0)) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M)
    (hp : IsLevinsSolOn (fun _ ↦ c) e p (Ici 0)) (hp₀ : 0 < p 0)
    (hlt : c < Dynamics.bohlLower e) :
    ∃ L η : ℝ, 1 ≤ L ∧ 0 < η ∧
      (∀ t ≥ 0, 0 < p t ∧ p t ≤ L * Real.exp (-η * t)) ∧
      Tendsto p atTop (𝓝 0) := by
  have hbohl : 0 < Dynamics.bohlLower (levinsDiff e (fun _ ↦ c)) := by
    rw [levinsDiff_def, Dynamics.bohlLower_sub_const he_cont he_bdd c]; linarith
  exact levins_extinction_of_bohlLower_pos continuousOn_const he_cont ⟨|c|, fun _ _ ↦ le_rfl⟩
    he_bdd (fun _ _ ↦ hc_nn) hp hp₀ hbohl

/-- Constant colonization rate `c ≥ 0`, persistence scenario: when `β⁺(e) < c`, every positive
solution admits an exponentially decaying remainder `r` with
`p t = (c * (∫ s in 0..t, Φ(t, s)) + r t)⁻¹` and a uniform positive persistence lower bound. -/
theorem levins_const_colonization_persistence {c : ℝ} {e p : ℝ → ℝ}
    (hc_nn : 0 ≤ c) (he_cont : ContinuousOn e (Ici 0)) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M)
    (hp : IsLevinsSolOn (fun _ ↦ c) e p (Ici 0)) (hp₀ : 0 < p 0)
    (hlt : Dynamics.bohlUpper e < c) :
    ∃ r : ℝ → ℝ,
      (∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ t ≥ 0, |r t| ≤ C * Real.exp (-α * t)) ∧
      (∀ t ≥ 0, p t = (c * (∫ s in (0 : ℝ)..t, levinsTransition e (fun _ ↦ c) t s) + r t)⁻¹) ∧
      (∃ p_min T₀ : ℝ, 0 < p_min ∧ 0 ≤ T₀ ∧ ∀ t ≥ T₀, p_min ≤ p t) := by
  have hbohl : Dynamics.bohlUpper (levinsDiff e (fun _ ↦ c)) < 0 := by
    rw [levinsDiff_def, Dynamics.bohlUpper_sub_const he_cont he_bdd c]; linarith
  obtain ⟨r, hr_bd, hp_eq, hp_min⟩ := levins_persistence_of_bohlUpper_neg continuousOn_const he_cont
    ⟨|c|, fun _ _ ↦ le_rfl⟩ he_bdd (fun _ _ ↦ hc_nn) hp hp₀ hbohl
  refine ⟨r, hr_bd, fun t ht ↦ ?_, hp_min⟩
  rw [hp_eq t ht, intervalIntegral.integral_mul_const, mul_comm _ c]

/-- Constant extinction rate `e`, persistence scenario: when `e < β⁻(c)`, every positive
solution satisfies the persistence asymptotic formula and uniform lower bound. -/
theorem levins_const_extinction_persistence {e : ℝ} {c p : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M)
    (hc_nn : ∀ t ≥ 0, 0 ≤ c t) (hp : IsLevinsSolOn c (fun _ ↦ e) p (Ici 0)) (hp₀ : 0 < p 0)
    (hlt : e < Dynamics.bohlLower c) :
    ∃ r : ℝ → ℝ,
      (∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ t ≥ 0, |r t| ≤ C * Real.exp (-α * t)) ∧
      (∀ t ≥ 0,
        p t = ((∫ s in (0 : ℝ)..t, levinsTransition (fun _ ↦ e) c t s * c s) + r t)⁻¹) ∧
      (∃ p_min T₀ : ℝ, 0 < p_min ∧ 0 ≤ T₀ ∧ ∀ t ≥ T₀, p_min ≤ p t) := by
  have hbohl : Dynamics.bohlUpper (levinsDiff (fun _ ↦ e) c) < 0 := by
    rw [levinsDiff_def, Dynamics.bohlUpper_const_sub hc_cont hc_bdd e]; linarith
  exact levins_persistence_of_bohlUpper_neg hc_cont continuousOn_const hc_bdd
    ⟨|e|, fun _ _ ↦ le_rfl⟩ hc_nn hp hp₀ hbohl

/-- Constant extinction rate `e`, extinction scenario: when `β⁺(c) < e`, every positive solution
decays exponentially to `0`. -/
theorem levins_const_extinction_extinction {e : ℝ} {c p : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M)
    (hc_nn : ∀ t ≥ 0, 0 ≤ c t) (hp : IsLevinsSolOn c (fun _ ↦ e) p (Ici 0)) (hp₀ : 0 < p 0)
    (hlt : Dynamics.bohlUpper c < e) :
    ∃ L η : ℝ, 1 ≤ L ∧ 0 < η ∧
      (∀ t ≥ 0, 0 < p t ∧ p t ≤ L * Real.exp (-η * t)) ∧
      Tendsto p atTop (𝓝 0) := by
  have hbohl : 0 < Dynamics.bohlLower (levinsDiff (fun _ ↦ e) c) := by
    rw [levinsDiff_def, Dynamics.bohlLower_const_sub hc_cont hc_bdd e]; linarith
  exact levins_extinction_of_bohlLower_pos hc_cont continuousOn_const hc_bdd
    ⟨|e|, fun _ _ ↦ le_rfl⟩ hc_nn hp hp₀ hbohl

end BohlPersistenceAndExtinction

/-! ### 4. Repaired Puccia–Levins covariance formula, examples, and errata witnesses -/

section PucciaCovarianceAndWitnesses

/-- Time-averaged covariance between `f` and `g` on `[0, t]`:
`E_t(f * g) - E_t(f) * E_t(g)`. -/
noncomputable def pucciaCov (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Dynamics.timeAverage (fun τ ↦ f τ * g τ) 0 t -
    Dynamics.timeAverage f 0 t * Dynamics.timeAverage g 0 t

/-- Definitional unfolding of `pucciaCov`. -/
theorem pucciaCov_def (f g : ℝ → ℝ) :
    pucciaCov f g = fun t ↦ Dynamics.timeAverage (fun τ ↦ f τ * g τ) 0 t -
      Dynamics.timeAverage f 0 t * Dynamics.timeAverage g 0 t := rfl

/-- Pointwise evaluation of `pucciaCov`. -/
@[simp, grind =]
theorem pucciaCov_apply (f g : ℝ → ℝ) (t : ℝ) :
    pucciaCov f g t = Dynamics.timeAverage (fun τ ↦ f τ * g τ) 0 t -
      Dynamics.timeAverage f 0 t * Dynamics.timeAverage g 0 t := rfl

/-- **Repaired Puccia–Levins finite-time covariance identity**: for any solution `p` of the
nonautonomous Levins ODE on `[0, ∞)` with `p 0 > 0`, `t > 0`, and `timeAverage c 0 t ≠ 0`,
`E_t(p) = 1 - E_t(e) / E_t(c) - Cov_t(c, p) / E_t(c) - (log(p t) - log(p 0)) / (t * E_t(c))`. -/
theorem timeAverage_levins_eq {c e p : ℝ → ℝ}
    (hc : ContinuousOn c (Ici 0)) (he : ContinuousOn e (Ici 0))
    (hp : IsLevinsSolOn c e p (Ici 0)) (hp₀ : 0 < p 0) {t : ℝ} (ht : 0 < t)
    (hc_avg : Dynamics.timeAverage c 0 t ≠ 0) :
    Dynamics.timeAverage p 0 t =
      1 - Dynamics.timeAverage e 0 t / Dynamics.timeAverage c 0 t -
        pucciaCov c p t / Dynamics.timeAverage c 0 t -
        (Real.log (p t) - Real.log (p 0)) / (t * Dynamics.timeAverage c 0 t) := by
  have hp_pos : ∀ τ ∈ Ici 0, 0 < p τ := pos_of_isLevinsSolOn hc he hp hp₀
  have hp_cont : ContinuousOn p (Icc 0 t) := hp.continuousOn.mono Icc_subset_Ici_self
  have hlog_cont : ContinuousOn (fun τ ↦ Real.log (p τ)) (Icc 0 t) :=
    hp_cont.log fun τ hτ ↦ (hp_pos τ hτ.1).ne'
  have hlog_deriv : ∀ τ ∈ Ioo 0 t,
      HasDerivAt (fun x ↦ Real.log (p x)) (c τ * (1 - p τ) - e τ) τ := fun τ hτ ↦ by
    have hpt_ne : p τ ≠ 0 := (hp_pos τ hτ.1.le).ne'
    refine (((hp τ hτ.1.le).log hpt_ne).hasDerivAt (Ici_mem_nhds hτ.1)).congr_deriv ?_
    field_simp [hpt_ne]
  have hc_int : IntervalIntegrable c volume 0 t :=
    ((hc.mono Icc_subset_Ici_self).mono (by rw [uIcc_of_le ht.le])).intervalIntegrable
  have hcp_int : IntervalIntegrable (fun τ ↦ c τ * p τ) volume 0 t :=
    (((hc.mono Icc_subset_Ici_self).mul hp_cont).mono (by rw [uIcc_of_le ht.le])).intervalIntegrable
  have he_int : IntervalIntegrable e volume 0 t :=
    ((he.mono Icc_subset_Ici_self).mono (by rw [uIcc_of_le ht.le])).intervalIntegrable
  have hrhs_int : IntervalIntegrable (fun τ ↦ c τ * (1 - p τ) - e τ) volume 0 t :=
    ((hc_int.sub hcp_int).sub he_int).congr fun τ _ ↦ by ring
  have hftc : ∫ τ in (0 : ℝ)..t, (c τ * (1 - p τ) - e τ) = Real.log (p t) - Real.log (p 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hlog_cont hlog_deriv hrhs_int
  have hsplit : (∫ τ in (0 : ℝ)..t, c τ) - (∫ τ in (0 : ℝ)..t, c τ * p τ) -
      (∫ τ in (0 : ℝ)..t, e τ) = Real.log (p t) - Real.log (p 0) := by
    rw [← intervalIntegral.integral_sub hc_int hcp_int,
      ← intervalIntegral.integral_sub (hc_int.sub hcp_int) he_int, ← hftc]
    exact intervalIntegral.integral_congr fun τ _ ↦ by ring
  have havg_mul : (Dynamics.timeAverage c 0 t - Dynamics.timeAverage (fun τ ↦ c τ * p τ) 0 t -
      Dynamics.timeAverage e 0 t) * t = Real.log (p t) - Real.log (p 0) := by
    simp only [Dynamics.timeAverage_apply, sub_zero]
    rw [← mul_sub, ← mul_sub, hsplit, mul_comm _ t, mul_inv_cancel_left₀ ht.ne']
  rw [pucciaCov_apply]
  field_simp [ht.ne', hc_avg]
  linarith [havg_mul]

/-- **Asymptotic Puccia–Levins covariance identity**: under bounded continuous rates with
`c(t) ≥ c⋆ > 0`, `e(t) ≥ 0`, `0 < p(0) ≤ 1`, and `β⁺(e - c) < 0`, the logarithmic boundary term in
`timeAverage_levins_eq` tends to `0` as `t → +∞`. -/
theorem tendsto_timeAverage_levins_sub {c e p : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Ici 0)) (he_cont : ContinuousOn e (Ici 0))
    (hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M) (he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M)
    (hcStar : ∃ cStar > 0, ∀ t ≥ 0, cStar ≤ c t) (he_nn : ∀ t ≥ 0, 0 ≤ e t)
    (hp : IsLevinsSolOn c e p (Ici 0)) (hp₀_pos : 0 < p 0) (hp₀_le : p 0 ≤ 1)
    (hbohl : Dynamics.bohlUpper (levinsDiff e c) < 0) :
    Tendsto (fun t ↦ Dynamics.timeAverage p 0 t -
      (1 - Dynamics.timeAverage e 0 t / Dynamics.timeAverage c 0 t -
        pucciaCov c p t / Dynamics.timeAverage c 0 t)) atTop (𝓝 0) := by
  obtain ⟨cStar, hcStar_pos, hcStar_le⟩ := hcStar
  have hc_nn : ∀ t ≥ 0, 0 ≤ c t := fun t ht ↦ hcStar_pos.le.trans (hcStar_le t ht)
  obtain ⟨_, _, _, p_min, T₀, hp_min_pos, hT₀_nn, hp_min_le⟩ :=
    levins_persistence_of_bohlUpper_neg hc_cont he_cont hc_bdd he_bdd hc_nn hp hp₀_pos hbohl
  let M_log : ℝ := |Real.log p_min| + |Real.log (p 0)|
  have hM_log_nn : 0 ≤ M_log := by positivity
  have havg_ge : ∀ t > 0, cStar ≤ Dynamics.timeAverage c 0 t := fun t ht ↦ by
    have hint_ge : ∫ _ in (0 : ℝ)..t, cStar ≤ ∫ τ in (0 : ℝ)..t, c τ :=
      intervalIntegral.integral_mono_on ht.le continuousOn_const.intervalIntegrable
        ((hc_cont.mono (by rw [uIcc_of_le ht.le]; exact Icc_subset_Ici_self)).intervalIntegrable)
        fun τ hτ ↦ hcStar_le τ hτ.1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_ge
    rw [Dynamics.timeAverage_apply, sub_zero, inv_mul_eq_div, le_div_iff₀ ht]; linarith
  have hlim : Tendsto (fun t : ℝ ↦ (M_log / cStar) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_ge_atTop (max 1 T₀)] with t ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have htT₀ : T₀ ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 ≤ t := hT₀_nn.trans htT₀
  have hc_avg_ge : cStar ≤ Dynamics.timeAverage c 0 t := havg_ge t ht_pos
  have hc_avg_pos : 0 < Dynamics.timeAverage c 0 t := hcStar_pos.trans_le hc_avg_ge
  have hp_le_one : p t ≤ 1 := by
    rw [levins_explicit_formula hc_cont he_cont hp₀_pos hp t ht0]
    exact (levinsSol_le_one_of_le_one hc_cont he_cont he_nn hp₀_pos hp₀_le ht0).2
  have hp_ge_min : p_min ≤ p t := hp_min_le t htT₀
  have hlog_bd : |Real.log (p t) - Real.log (p 0)| ≤ M_log := by
    have hlog_le0 : Real.log (p t) ≤ 0 :=
      Real.log_nonpos (hp_min_pos.trans_le hp_ge_min).le hp_le_one
    have hlog_ge : Real.log p_min ≤ Real.log (p t) := Real.log_le_log hp_min_pos hp_ge_min
    have hlog_abs : |Real.log (p t)| ≤ |Real.log p_min| := by
      rw [abs_of_nonpos hlog_le0]; linarith [neg_abs_le (Real.log p_min)]
    exact (abs_sub _ _).trans (add_le_add hlog_abs le_rfl)
  have hid := timeAverage_levins_eq hc_cont he_cont hp hp₀_pos ht_pos hc_avg_pos.ne'
  have hdiff : Dynamics.timeAverage p 0 t -
      (1 - Dynamics.timeAverage e 0 t / Dynamics.timeAverage c 0 t -
        pucciaCov c p t / Dynamics.timeAverage c 0 t) =
      -((Real.log (p t) - Real.log (p 0)) / (t * Dynamics.timeAverage c 0 t)) := by linarith
  rw [Real.norm_eq_abs, hdiff, abs_neg, abs_div, abs_of_pos (mul_pos ht_pos hc_avg_pos)]
  calc |Real.log (p t) - Real.log (p 0)| / (t * Dynamics.timeAverage c 0 t)
      ≤ M_log / (t * Dynamics.timeAverage c 0 t) :=
        div_le_div_of_nonneg_right hlog_bd (mul_pos ht_pos hc_avg_pos).le
    _ ≤ M_log / (t * cStar) := div_le_div_of_nonneg_left hM_log_nn (mul_pos ht_pos hcStar_pos)
        (mul_le_mul_of_nonneg_left hc_avg_ge ht_pos.le)
    _ = (M_log / cStar) / t := by ring

/-- Periodic `sin`/`cos` model family `c(t) = α + sin t`, `e(t) = β + cos t`: the upper and lower
Bohl exponents of `levinsDiff e c` both equal `β - α`. -/
theorem levins_sin_cos_bohl (α β : ℝ) :
    let c : ℝ → ℝ := fun t ↦ α + Real.sin t
    let e : ℝ → ℝ := fun t ↦ β + Real.cos t
    Dynamics.bohlLower (levinsDiff e c) = β - α ∧
      Dynamics.bohlUpper (levinsDiff e c) = β - α := by
  intro c e
  have hω : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcont : Continuous (levinsDiff e c) :=
    (continuous_const.fun_add Real.continuous_cos).fun_sub
      (continuous_const.fun_add Real.continuous_sin)
  have hper : Function.Periodic (levinsDiff e c) (2 * Real.pi) := fun t ↦ by
    simp only [levinsDiff_apply, c, e, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have havg : ODE.periodicAverage (2 * Real.pi) (levinsDiff e c) = β - α := by
    have hF : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ (β - α) * t + Real.sin t + Real.cos t) (levinsDiff e c x) x :=
      fun x _ ↦ by
        refine ((((hasDerivAt_id x).const_mul (β - α)).fun_add (Real.hasDerivAt_sin x)).fun_add
          (Real.hasDerivAt_cos x)).congr_deriv ?_
        simp only [levinsDiff_apply, c, e, mul_one]; ring
    rw [ODE.periodicAverage_def,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 _)]
    simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero, mul_zero]
    field_simp [Real.pi_ne_zero]; ring
  exact ⟨(Dynamics.bohlLower_periodic hω hcont hper).trans havg,
    (Dynamics.bohlUpper_periodic hω hcont hper).trans havg⟩

/-- Periodic `sin`/`cos` dichotomy: for `α ≥ 1`, `β ≥ 1`, positive solutions of the Levins model
with `c(t) = α + sin t` and `e(t) = β + cos t` remain in `(0, 1]` when `p 0 ≤ 1`, persist
uniformly when `β < α`, and decay exponentially to `0` when `α < β`. -/
theorem levins_sin_cos_dichotomy {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) {p : ℝ → ℝ}
    (hp : IsLevinsSolOn (fun t ↦ α + Real.sin t) (fun t ↦ β + Real.cos t) p (Ici 0))
    (hp₀ : 0 < p 0) :
    (p 0 ≤ 1 → ∀ t ≥ 0, 0 < p t ∧ p t ≤ 1) ∧
    (β < α → ∃ p_min T₀ : ℝ, 0 < p_min ∧ 0 ≤ T₀ ∧ ∀ t ≥ T₀, p_min ≤ p t) ∧
    (α < β → ∃ L η : ℝ, 1 ≤ L ∧ 0 < η ∧
      (∀ t ≥ 0, 0 < p t ∧ p t ≤ L * Real.exp (-η * t)) ∧ Tendsto p atTop (𝓝 0)) := by
  let c : ℝ → ℝ := fun t ↦ α + Real.sin t
  let e : ℝ → ℝ := fun t ↦ β + Real.cos t
  have hc_cont : ContinuousOn c (Ici 0) :=
    (continuous_const.fun_add Real.continuous_sin).continuousOn
  have he_cont : ContinuousOn e (Ici 0) :=
    (continuous_const.fun_add Real.continuous_cos).continuousOn
  have hc_bdd : ∃ M : ℝ, ∀ t ≥ 0, |c t| ≤ M := ⟨|α| + 1, fun t _ ↦
    (abs_add_le α (Real.sin t)).trans (add_le_add_right (Real.abs_sin_le_one t) |α|)⟩
  have he_bdd : ∃ M : ℝ, ∀ t ≥ 0, |e t| ≤ M := ⟨|β| + 1, fun t _ ↦
    (abs_add_le β (Real.cos t)).trans (add_le_add_right (Real.abs_cos_le_one t) |β|)⟩
  have hc_nn : ∀ t ≥ 0, 0 ≤ c t := fun t _ ↦ by
    have := (abs_le.mp (Real.abs_sin_le_one t)).1; dsimp [c]; linarith
  have he_nn : ∀ t ≥ 0, 0 ≤ e t := fun t _ ↦ by
    have := (abs_le.mp (Real.abs_cos_le_one t)).1; dsimp [e]; linarith
  obtain ⟨hlb, hub⟩ := levins_sin_cos_bohl α β
  refine ⟨fun hp₀_le t ht ↦ ?_, fun hba ↦ ?_, fun hab ↦ ?_⟩
  · rw [levins_explicit_formula hc_cont he_cont hp₀ hp t ht]
    exact levinsSol_le_one_of_le_one hc_cont he_cont he_nn hp₀ hp₀_le ht
  · have hneg : Dynamics.bohlUpper (levinsDiff e c) < 0 := by rw [hub]; linarith
    obtain ⟨_, _, _, p_min, T₀, hp_min, hT₀, hp_le⟩ :=
      levins_persistence_of_bohlUpper_neg hc_cont he_cont hc_bdd he_bdd hc_nn hp hp₀ hneg
    exact ⟨p_min, T₀, hp_min, hT₀, hp_le⟩
  · have hpos : 0 < Dynamics.bohlLower (levinsDiff e c) := by rw [hlb]; linarith
    exact levins_extinction_of_bohlLower_pos hc_cont he_cont hc_bdd he_bdd hc_nn hp hp₀ hpos

/-- **Source erratum witness for omitted factor `L`**: for `c(t) = 2 + cos t ≥ 1` and
`e(t) = 3 - cos t ≥ 2`, `β⁻(e - c) = 1 > 0` and `x(t) = exp(t - 2 sin t)` solves
`x' = (e - c) x` with `x(0) = 1`, yet `|x 0| * exp(η * t) ≤ |x t|` fails at `t = π / 2` for
every `η > 0`, confirming that a constant `L ≥ 1` (`L * |x t|`) is strictly required. -/
theorem linear_growth_unit_factor_counterexample :
    let c : ℝ → ℝ := fun t ↦ 2 + Real.cos t
    let e : ℝ → ℝ := fun t ↦ 3 - Real.cos t
    let x : ℝ → ℝ := fun t ↦ Real.exp (t - 2 * Real.sin t)
    ContinuousOn c (Ici 0) ∧ ContinuousOn e (Ici 0) ∧
      (∀ t ≥ 0, 1 ≤ c t ∧ c t ≤ 3) ∧ (∀ t ≥ 0, 2 ≤ e t ∧ e t ≤ 4) ∧
      Dynamics.bohlLower (levinsDiff e c) = 1 ∧
      (∀ t ∈ Ici 0, HasDerivWithinAt x (levinsDiff e c t * x t) (Ici 0) t) ∧
      x 0 = 1 ∧ ∀ η > 0, ∃ t ≥ 0, |x t| < |x 0| * Real.exp (η * t) := by
  intro c e x
  have hω : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc_cont : Continuous c := continuous_const.fun_add Real.continuous_cos
  have he_cont : Continuous e := continuous_const.fun_sub Real.continuous_cos
  have hdiff_cont : Continuous (levinsDiff e c) := he_cont.fun_sub hc_cont
  have hdiff_per : Function.Periodic (levinsDiff e c) (2 * Real.pi) := fun t ↦ by
    simp only [levinsDiff_apply, c, e, Real.cos_add_two_pi]
  have havg : ODE.periodicAverage (2 * Real.pi) (levinsDiff e c) = 1 := by
    have hF : ∀ r ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ t - 2 * Real.sin t) (levinsDiff e c r) r := fun r _ ↦ by
      refine ((hasDerivAt_id r).fun_sub ((Real.hasDerivAt_sin r).const_mul 2)).congr_deriv ?_
      simp only [levinsDiff_apply, c, e]; ring
    rw [ODE.periodicAverage_def,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hdiff_cont.intervalIntegrable 0 _)]
    simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_zero]
    field_simp [Real.pi_ne_zero]
  have hx_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt x (levinsDiff e c t * x t) (Ici 0) t := fun t _ ↦ by
    have harg : HasDerivAt (fun r ↦ r - 2 * Real.sin r) (1 - 2 * Real.cos t) t :=
      (hasDerivAt_id t).fun_sub ((Real.hasDerivAt_sin t).const_mul 2)
    refine (harg.exp.hasDerivWithinAt (s := Ici 0)).congr_deriv ?_
    simp only [x, levinsDiff_apply, c, e]; ring
  refine ⟨hc_cont.continuousOn, he_cont.continuousOn,
    fun t _ ↦ ⟨by linarith [(abs_le.mp (Real.abs_cos_le_one t)).1],
      by linarith [(abs_le.mp (Real.abs_cos_le_one t)).2]⟩,
    fun t _ ↦ ⟨by linarith [(abs_le.mp (Real.abs_cos_le_one t)).2],
      by linarith [(abs_le.mp (Real.abs_cos_le_one t)).1]⟩,
    (Dynamics.bohlLower_periodic hω hdiff_cont hdiff_per).trans havg, hx_deriv,
    by simp [x], fun η hη ↦ ⟨Real.pi / 2, by positivity, ?_⟩⟩
  have hlt_zero : Real.pi / 2 - 2 < 0 := by linarith [Real.pi_lt_four]
  have hx_pi2 : |x (Real.pi / 2)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    simpa only [x, Real.sin_pi_div_two, mul_one, Real.exp_lt_one_iff] using hlt_zero
  have hrhs : 1 < |x 0| * Real.exp (η * (Real.pi / 2)) := by
    rw [show x 0 = 1 by simp [x], abs_one, one_mul, Real.one_lt_exp_iff]
    exact mul_pos hη (by positivity)
  exact hx_pi2.trans hrhs

private lemma intervalIntegral_periodic_nat_mul {f : ℝ → ℝ} {T : ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f T) (k : ℕ) :
    ∫ τ in (0 : ℝ)..((k : ℝ) * T), f τ = (k : ℝ) * ∫ τ in (0 : ℝ)..T, f τ := by
  have h := hf_per.intervalIntegral_add_zsmul_eq (k : ℤ) 0
    (fun t₁ t₂ ↦ hf_cont.intervalIntegrable t₁ t₂)
  simpa only [zero_add, zsmul_eq_mul, Int.cast_natCast] using h

/-- **Source erratum witness for the Puccia–Levins covariance sign**: on the smooth
`2π`-periodic model `c(t) = 3 + sin t ≥ 2`, `e(t) = 2 + sin t + cos t / (3 + sin t) ≥ 1/2` with
`β⁺(e - c) = -1 < 0` and exact periodic solution `p(t) = (3 + sin t)⁻¹ ∈ [1/4, 1/2]`, the
repaired formula holds at `t = 2 k π` (`k ≥ 1`), whereas the `+ pucciaCov c p t / timeAverage c 0 t`
formula fails at every `t = 2 k π`. -/
theorem puccia_levins_plus_sign_counterexample :
    let c : ℝ → ℝ := fun t ↦ 3 + Real.sin t
    let e : ℝ → ℝ := fun t ↦ 2 + Real.sin t + Real.cos t / (3 + Real.sin t)
    let p : ℝ → ℝ := fun t ↦ (3 + Real.sin t)⁻¹
    ContinuousOn c (Ici 0) ∧ ContinuousOn e (Ici 0) ∧
      (∀ t ≥ 0, 2 ≤ c t ∧ c t ≤ 4) ∧ (∀ t ≥ 0, 1 / 2 ≤ e t ∧ e t ≤ 7 / 2) ∧
      IsLevinsSolOn c e p (Ici 0) ∧ (0 < p 0 ∧ p 0 ≤ 1) ∧
      Dynamics.bohlUpper (levinsDiff e c) = -1 ∧
      ∀ k : ℕ, 1 ≤ k →
        let t : ℝ := (k : ℝ) * (2 * Real.pi)
        Dynamics.timeAverage c 0 t = 3 ∧ Dynamics.timeAverage e 0 t = 2 ∧
        1 / 3 < Dynamics.timeAverage p 0 t ∧
        Dynamics.timeAverage p 0 t =
          1 - Dynamics.timeAverage e 0 t / Dynamics.timeAverage c 0 t -
            pucciaCov c p t / Dynamics.timeAverage c 0 t ∧
        Dynamics.timeAverage p 0 t ≠
          1 - Dynamics.timeAverage e 0 t / Dynamics.timeAverage c 0 t +
            pucciaCov c p t / Dynamics.timeAverage c 0 t := by
  intro c e p
  have hden_pos : ∀ t : ℝ, 2 ≤ 3 + Real.sin t := fun t ↦ by
    linarith [(abs_le.mp (Real.abs_sin_le_one t)).1]
  have hden_ne : ∀ t : ℝ, 3 + Real.sin t ≠ 0 :=
    fun t ↦ (by linarith [hden_pos t] : 0 < 3 + Real.sin t).ne'
  have hc_cont : Continuous c := continuous_const.fun_add Real.continuous_sin
  have he_cont : Continuous e :=
    (continuous_const.fun_add Real.continuous_sin).fun_add
      (Real.continuous_cos.div hc_cont hden_ne)
  have hp_cont : Continuous p := hc_cont.inv₀ hden_ne
  have hc_per : Function.Periodic c (2 * Real.pi) := fun t ↦ by simp [c, Real.sin_add_two_pi]
  have he_per : Function.Periodic e (2 * Real.pi) := fun t ↦ by
    simp [e, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hp_per : Function.Periodic p (2 * Real.pi) := fun t ↦ by simp [p, Real.sin_add_two_pi]
  have hp_sol : IsLevinsSolOn c e p (Ici 0) := fun t _ ↦ by
    have hdc : HasDerivAt c (Real.cos t) t := by
      simpa only [zero_add] using (hasDerivAt_const t (3 : ℝ)).fun_add (Real.hasDerivAt_sin t)
    have hdp : HasDerivAt p (-Real.cos t / (3 + Real.sin t) ^ 2) t :=
      (hdc.fun_inv (hden_ne t)).congr_deriv (by simp [c])
    refine (hdp.hasDerivWithinAt (s := Ici 0)).congr_deriv ?_
    simp only [c, e, p]; field_simp [hden_ne t]; ring
  have hω : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdiff_cont : Continuous (levinsDiff e c) := he_cont.fun_sub hc_cont
  have hdiff_per : Function.Periodic (levinsDiff e c) (2 * Real.pi) := fun t ↦ by
    simp only [levinsDiff_apply, he_per t, hc_per t]
  have hdiff_avg : ODE.periodicAverage (2 * Real.pi) (levinsDiff e c) = -1 := by
    have hF : ∀ r ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ -t + Real.log (3 + Real.sin t)) (levinsDiff e c r) r := fun r _ ↦ by
      have hdc : HasDerivAt (fun t ↦ 3 + Real.sin t) (Real.cos r) r := by
        simpa only [zero_add] using (hasDerivAt_const r (3 : ℝ)).fun_add (Real.hasDerivAt_sin r)
      refine ((hasDerivAt_id r).neg.fun_add (hdc.log (hden_ne r))).congr_deriv ?_
      simp only [levinsDiff_apply, c, e]; ring
    rw [ODE.periodicAverage_def,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hdiff_cont.intervalIntegrable 0 _)]
    simp only [Real.sin_two_pi, Real.sin_zero, neg_zero, zero_add]
    field_simp [Real.pi_ne_zero]; ring
  have hc_int2pi : ∫ τ in (0 : ℝ)..(2 * Real.pi), c τ = 3 * (2 * Real.pi) := by
    have hF : ∀ r ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun t ↦ 3 * t - Real.cos t) (c r) r :=
      fun r _ ↦ (((hasDerivAt_id r).const_mul 3).fun_sub (Real.hasDerivAt_cos r)).congr_deriv (by
        simp [c])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc_cont.intervalIntegrable 0 _)]
    simp only [Real.cos_two_pi, Real.cos_zero, mul_zero]; ring
  have he_int2pi : ∫ τ in (0 : ℝ)..(2 * Real.pi), e τ = 2 * (2 * Real.pi) := by
    have hF : ∀ r ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ 2 * t - Real.cos t + Real.log (3 + Real.sin t)) (e r) r :=
      fun r _ ↦ by
        have hdc : HasDerivAt (fun t ↦ 3 + Real.sin t) (Real.cos r) r := by
          simpa only [zero_add] using (hasDerivAt_const r (3 : ℝ)).fun_add (Real.hasDerivAt_sin r)
        refine ((((hasDerivAt_id r).const_mul 2).fun_sub (Real.hasDerivAt_cos r)).fun_add
          (hdc.log (hden_ne r))).congr_deriv ?_
        simp only [e]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (he_cont.intervalIntegrable 0 _)]
    simp only [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero, mul_zero]; ring
  have hp_int2pi : 2 * Real.pi / 3 < ∫ τ in (0 : ℝ)..(2 * Real.pi), p τ := by
    have hsplit : ∫ τ in (0 : ℝ)..(2 * Real.pi), p τ =
        (∫ τ in (0 : ℝ)..Real.pi, p τ) + ∫ τ in Real.pi..(2 * Real.pi), p τ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hp_cont.intervalIntegrable 0 Real.pi)
        (hp_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
    have hshift : ∫ τ in Real.pi..(2 * Real.pi), p τ =
        ∫ τ in (0 : ℝ)..Real.pi, (3 - Real.sin τ)⁻¹ := by
      have hcomp := intervalIntegral.integral_comp_add_right p Real.pi (a := 0) (b := Real.pi)
      rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hcomp
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun τ _ ↦ by simp [p, Real.sin_add_pi, sub_eq_add_neg]
    have hq_cont : Continuous (fun τ ↦ 6 / (9 - Real.sin τ ^ 2)) :=
      continuous_const.div (continuous_const.fun_sub (Real.continuous_sin.pow 2)) fun τ ↦ by
        nlinarith [Real.sin_sq_le_one τ]
    have hsum_int : ∫ τ in (0 : ℝ)..(2 * Real.pi), p τ =
        ∫ τ in (0 : ℝ)..Real.pi, 6 / (9 - Real.sin τ ^ 2) := by
      have hp2_cont : Continuous (fun τ ↦ (3 - Real.sin τ)⁻¹) :=
        (continuous_const.fun_sub Real.continuous_sin).inv₀ fun τ ↦ by
          linarith [(abs_le.mp (Real.abs_sin_le_one τ)).2]
      rw [hsplit, hshift, ← intervalIntegral.integral_add
        (hp_cont.intervalIntegrable 0 Real.pi) (hp2_cont.intervalIntegrable 0 Real.pi)]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have hs1 : 3 + Real.sin τ ≠ 0 := hden_ne τ
      have hs2 : 3 - Real.sin τ ≠ 0 := by linarith [(abs_le.mp (Real.abs_sin_le_one τ)).2]
      have hs3 : 9 - Real.sin τ ^ 2 ≠ 0 := by nlinarith [Real.sin_sq_le_one τ]
      dsimp only [p]; field_simp [hs1, hs2, hs3]; ring
    let d : ℝ → ℝ := fun τ ↦ 6 / (9 - Real.sin τ ^ 2) - 2 / 3
    have hd_nn : ∀ τ ∈ Ioc (0 : ℝ) Real.pi, 0 ≤ d τ := fun τ _ ↦ by
      have hden_gt : 0 < 9 - Real.sin τ ^ 2 := by nlinarith [Real.sin_sq_le_one τ]
      have hle : 2 / 3 ≤ 6 / (9 - Real.sin τ ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) hden_gt]; nlinarith [Real.sin_sq_le_one τ]
      dsimp only [d]; linarith
    have hd_int_pos : 0 < ∫ τ in (0 : ℝ)..Real.pi, d τ :=
      intervalIntegral.integral_pos Real.pi_pos (hq_cont.fun_sub continuous_const).continuousOn
        hd_nn ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩,
          by dsimp only [d]; rw [Real.sin_pi_div_two]; norm_num⟩
    have hd_sub : ∫ τ in (0 : ℝ)..Real.pi, d τ =
        (∫ τ in (0 : ℝ)..(2 * Real.pi), p τ) - 2 * Real.pi / 3 := by
      have hconst_int : ∫ _ in (0 : ℝ)..Real.pi, (2 / 3 : ℝ) = 2 * Real.pi / 3 := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      change ∫ τ in (0 : ℝ)..Real.pi, (6 / (9 - Real.sin τ ^ 2) - 2 / 3) = _
      rw [intervalIntegral.integral_sub (hq_cont.intervalIntegrable 0 Real.pi)
        intervalIntegrable_const, hconst_int, hsum_int]
    linarith
  have hc_bd : ∀ t ≥ 0, 2 ≤ c t ∧ c t ≤ 4 := fun t _ ↦
    ⟨hden_pos t, by linarith [(abs_le.mp (Real.abs_sin_le_one t)).2]⟩
  have he_bd : ∀ t ≥ 0, 1 / 2 ≤ e t ∧ e t ≤ 7 / 2 := fun t _ ↦ by
    have hfrac : |Real.cos t / (3 + Real.sin t)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by linarith [hden_pos t] : 0 < 3 + Real.sin t)]
      exact div_le_div₀ (by norm_num) (Real.abs_cos_le_one t) (by norm_num) (hden_pos t)
    have hsin := abs_le.mp (Real.abs_sin_le_one t)
    have hcos := abs_le.mp hfrac
    dsimp [e]; exact ⟨by linarith, by linarith⟩
  refine ⟨hc_cont.continuousOn, he_cont.continuousOn, hc_bd, he_bd, hp_sol,
    ⟨by norm_num [p], by norm_num [p]⟩,
    (Dynamics.bohlUpper_periodic hω hdiff_cont hdiff_per).trans hdiff_avg, fun k hk ↦ ?_⟩
  intro t
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have ht_pos : 0 < t := mul_pos hk_pos hω
  have hc_avg : Dynamics.timeAverage c 0 t = 3 := by
    rw [Dynamics.timeAverage_apply, sub_zero, show t = (k : ℝ) * (2 * Real.pi) from rfl,
      intervalIntegral_periodic_nat_mul hc_cont hc_per k, hc_int2pi]
    field_simp [hk_pos.ne', Real.pi_ne_zero]
  have he_avg : Dynamics.timeAverage e 0 t = 2 := by
    rw [Dynamics.timeAverage_apply, sub_zero, show t = (k : ℝ) * (2 * Real.pi) from rfl,
      intervalIntegral_periodic_nat_mul he_cont he_per k, he_int2pi]
    field_simp [hk_pos.ne', Real.pi_ne_zero]
  have hp_avg : 1 / 3 < Dynamics.timeAverage p 0 t := by
    rw [Dynamics.timeAverage_apply, sub_zero, show t = (k : ℝ) * (2 * Real.pi) from rfl,
      intervalIntegral_periodic_nat_mul hp_cont hp_per k]
    have hmul : 1 / 3 < (2 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi), p τ := by
      rw [inv_mul_eq_div, lt_div_iff₀ hω]; linarith
    have heq_avg : ((k : ℝ) * (2 * Real.pi))⁻¹ * ((k : ℝ) * ∫ τ in (0 : ℝ)..(2 * Real.pi), p τ) =
        (2 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi), p τ := by
      field_simp [hk_pos.ne', hω.ne']
    linarith
  have hlog_eq : Real.log (p t) - Real.log (p 0) = 0 := by
    have hpt : p t = p 0 := by
      have hp_nat := (hp_per.nsmul k) 0
      simpa only [t, zero_add, nsmul_eq_mul] using hp_nat
    rw [hpt, sub_self]
  have hrepaired : Dynamics.timeAverage p 0 t =
      1 - Dynamics.timeAverage e 0 t / Dynamics.timeAverage c 0 t -
        pucciaCov c p t / Dynamics.timeAverage c 0 t := by
    have hbase := timeAverage_levins_eq hc_cont.continuousOn he_cont.continuousOn hp_sol
      (by norm_num [p]) ht_pos (by rw [hc_avg]; norm_num)
    rw [hlog_eq, zero_div, sub_zero] at hbase; exact hbase
  have hcp_avg : Dynamics.timeAverage (fun τ ↦ c τ * p τ) 0 t = 1 := by
    rw [Dynamics.timeAverage_apply, sub_zero]
    have hint1 : ∫ τ in (0 : ℝ)..t, c τ * p τ = t := calc
      ∫ τ in (0 : ℝ)..t, c τ * p τ = ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_congr fun τ _ ↦ mul_inv_cancel₀ (hden_ne τ)
      _ = t := by simp
    rw [hint1, inv_mul_cancel₀ ht_pos.ne']
  have hcov : pucciaCov c p t = 1 - 3 * Dynamics.timeAverage p 0 t := by
    rw [pucciaCov_apply, hcp_avg, hc_avg]
  refine ⟨hc_avg, he_avg, hp_avg, hrepaired, fun hbad ↦ ?_⟩
  rw [hc_avg, he_avg, hcov] at hbad; linarith

end PucciaCovarianceAndWitnesses

end Papers.arxiv_2504_20396
