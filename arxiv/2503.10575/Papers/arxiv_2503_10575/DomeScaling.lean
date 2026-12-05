module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brune Massoulié, Clément Erignoux, Cristina
   Toninelli, Werner Krauth, "Velocity trapping in the lifted TASEP and the true self-avoiding
   random walk", arXiv:2503.10575 (v1), https://arxiv.org/abs/2503.10575v1, DOI:
   https://doi.org/10.1103/mqdr-x95j. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10575.LiftedTasep
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical Dome Scaling, Crossing Times, and Equilibrium Mixing Conjecture

Formalization of the hydrodynamic critical-dome scaling, density-step widths, microscopic
crossing-time identities, and equilibrium superdiffusive mixing conjecture for the lifted TASEP
(`HydroPhys.tex` lines 198–213 and 298–417, Eqs. (5)–(7), and Fig. 1):

1. **Critical dome difference equations (Eq. (5), lines 325–333)**: exact recurrence
   `domeSizeRec c₀ (t + 1) = domeSizeRec c₀ t + 1 / domeSizeRec c₀ t` (`domeSizeRec_sq_ge`,
   `domeSizeRec_sq_le`, `domeSizeRec_div_sqrt_two_mul_tendsto`) and symmetric two-boundary expansion
   `domeSizeTwoRec c₀ (t + 1) = domeSizeTwoRec c₀ t + 2 / domeSizeTwoRec c₀ t`
   (`domeSizeTwoRec_div_two_sqrt_tendsto`).
2. **Density-step width and equilibrium fluctuation scale (Eqs. (6)–(7), lines 351–375)**:
   `stepDomeWidth t ε = 2 * √(t / (2 * ε))`, `eqFluctuationEpsilon L = L ^ (-(1 / 2 : ℝ))`,
   `eqRelaxationTime L = L ^ (3 / 2 : ℝ)`, and the drift-velocity coupling identity.
3. **Microscopic crossing scales and Fig. 1 boundaries (lines 201–213, 388–417)**:
   `crossingTimeScale`, `crossingMassAdvance`, `macroscopicGrowthTimeScale`,
   `domeLeftBoundary`, `domeRightBoundary`, and `ensembleInterfaceWidth`.
4. **Equilibrium superdiffusive mixing conjecture and diffusive relaxation remark (lines 374–387)**:
   `LiftedTasepCriticalMixingConjecture` and `LiftedTasepDiffusiveRelaxationRemark` wired to
   `liftedTasepMatrix` and `uniformLiftedTasep`, together with non-vacuity and `t = 0` TV lower
   bound theorems.

## Source correspondence

* `HydroPhys.tex` lines 325–333, Eq. (5): `domeSizeRec`, `domeSizeRec_sq_ge`,
  `domeSizeRec_sq_le`, `domeSizeRec_div_sqrt_two_mul_tendsto`, `domeSizeRec_div_two_sqrt_tendsto`,
  `not_domeSizeRec_div_two_sqrt_tendsto_one`, `domeSizeTwoRec`,
  `domeSizeTwoRec_div_two_sqrt_tendsto`.
* `HydroPhys.tex` lines 351–375, Eqs. (6)–(7): `stepDomeWidth`, `domeWidthUnitStep`,
  `stepDomeWidth_half`, `stepDomeWidth_sq_eq`, `excessDensity_mul_stepDomeWidth_sq`,
  `eqFluctuationEpsilon`, `eqRelaxationTime`, `stepDomeWidth_eq_system_size`,
  `system_size_div_eqFluctuationEpsilon`, `coarseGrainedPointerDrift_eqFluctuation`.
* `HydroPhys.tex` lines 201–213, 388–417, Fig. 1 (`Triptych.pdf`): `crossingTimeScale`,
  `crossingMassAdvance`, `crossingMassAdvance_eq_sqrt`, `macroscopicGrowthTimeScale`,
  `domeLeftBoundary`, `domeRightBoundary`, `triptychBoundary_width`,
  `triptychBoundary_interval_at_quarter_sq`, `ensembleInterfaceWidth`.
* `HydroPhys.tex` lines 374–387: `LiftedTasepCriticalMixingConjecture`,
  `LiftedTasepDiffusiveRelaxationRemark`, `exists_nat_approx_density`,
  `one_le_mixingTime_liftedTasep`.

## Formalization Notes

* `HydroPhys.tex` lines 325–333 write the critical dome difference equation (Eq. (5)) as
  `|C_{t+1}| ≃ |C_t| + 1 / |C_t|` and immediately state that this difference equation (with
  `|C_0| ~ 1`) is solved by `|C_t| = 2 √t` for large `t`. In fact, for every `c₀ > 0`, the
  recurrence `domeSizeRec c₀ (t + 1) = domeSizeRec c₀ t + 1 / domeSizeRec c₀ t` satisfies
  `domeSizeRec c₀ t / √(2 * t) → 1` (`domeSizeRec_div_sqrt_two_mul_tendsto`) and
  `domeSizeRec c₀ t / (2 * √t) → 1 / √2 ≠ 1` (`not_domeSizeRec_div_two_sqrt_tendsto_one`).
  The `2 √t` scaling of Fig. 1 and Eq. (6) at `ε = 1 / 2` corresponds to expanding both
  boundaries by `1 / |C_t|` (`domeSizeTwoRec`, `domeSizeTwoRec_div_two_sqrt_tendsto`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2503_10575

open Filter
open scoped Topology

/-! ### 1. Critical Dome Difference Equations (Eq. (5)) -/

section CriticalDomeRecurrence

/-- Critical dome size recurrence `|C_{t+1}| = |C_t| + 1 / |C_t|` starting from `c₀` (Eq. (5)). -/
noncomputable def domeSizeRec (c₀ : ℝ) : ℕ → ℝ :=
  Nat.rec c₀ (fun _ prev ↦ prev + 1 / prev)

/-- Value of `domeSizeRec` at `t = 0`. -/
@[simp, grind =]
lemma domeSizeRec_zero (c₀ : ℝ) : domeSizeRec c₀ 0 = c₀ := by rfl

/-- One-step recurrence relation for `domeSizeRec`. -/
@[simp, grind =]
lemma domeSizeRec_succ (c₀ : ℝ) (t : ℕ) :
    domeSizeRec c₀ (t + 1) = domeSizeRec c₀ t + 1 / domeSizeRec c₀ t := by rfl

/-- Positivity of `domeSizeRec c₀ t` for every `t : ℕ` whenever `0 < c₀`. -/
theorem domeSizeRec_pos {c₀ : ℝ} (hc₀ : 0 < c₀) (t : ℕ) : 0 < domeSizeRec c₀ t := by
  induction t with
  | zero => simpa using hc₀
  | succ t ih => rw [domeSizeRec_succ]; positivity

/-- Strict monotonicity of `domeSizeRec c₀` whenever `0 < c₀`. -/
theorem domeSizeRec_strictMono {c₀ : ℝ} (hc₀ : 0 < c₀) : StrictMono (domeSizeRec c₀) :=
  strictMono_nat_of_lt_succ fun t ↦ by
    rw [domeSizeRec_succ]
    exact lt_add_of_pos_right _ (one_div_pos.mpr (domeSizeRec_pos hc₀ t))

/-- Exact quadratic step identity `(c_{t+1})^2 = c_t^2 + 2 + 1 / c_t^2` for `0 < c₀`. -/
theorem domeSizeRec_sq_succ {c₀ : ℝ} (hc₀ : 0 < c₀) (t : ℕ) :
    (domeSizeRec c₀ (t + 1)) ^ 2 = (domeSizeRec c₀ t) ^ 2 + 2 + 1 / (domeSizeRec c₀ t) ^ 2 := by
  have hne : domeSizeRec c₀ t ≠ 0 := (domeSizeRec_pos hc₀ t).ne'
  rw [domeSizeRec_succ]
  field_simp
  ring

/-- Quadratic lower bound `c₀^2 + 2 * t ≤ (domeSizeRec c₀ t)^2` for `0 < c₀`. -/
theorem domeSizeRec_sq_ge {c₀ : ℝ} (hc₀ : 0 < c₀) (t : ℕ) :
    c₀ ^ 2 + 2 * (t : ℝ) ≤ (domeSizeRec c₀ t) ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [domeSizeRec_sq_succ hc₀ t]
    have hnonneg : 0 ≤ 1 / (domeSizeRec c₀ t) ^ 2 := by positivity
    push_cast
    linarith

/-- Square-root lower bound `√(c₀^2 + 2 * t) ≤ domeSizeRec c₀ t` for `0 < c₀`. -/
theorem sqrt_two_mul_le_domeSizeRec {c₀ : ℝ} (hc₀ : 0 < c₀) (t : ℕ) :
    √(c₀ ^ 2 + 2 * (t : ℝ)) ≤ domeSizeRec c₀ t :=
  Real.sqrt_le_iff.mpr ⟨(domeSizeRec_pos hc₀ t).le, domeSizeRec_sq_ge hc₀ t⟩

private lemma one_div_nat_add_one_le_two_mul_sqrt_sub (t : ℕ) :
    1 / ((t : ℝ) + 1) ≤ 2 * (√((t : ℝ) + 1) - √(t : ℝ)) := by
  have ha_pos : 0 < √((t : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hb_le : √(t : ℝ) ≤ √((t : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hdiff : (√((t : ℝ) + 1) + √(t : ℝ)) * (√((t : ℝ) + 1) - √(t : ℝ)) = 1 := by
    calc
      (√((t : ℝ) + 1) + √(t : ℝ)) * (√((t : ℝ) + 1) - √(t : ℝ))
          = (√((t : ℝ) + 1)) ^ 2 - (√(t : ℝ)) ^ 2 := by ring
      _ = ((t : ℝ) + 1) - (t : ℝ) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg t)]
      _ = 1 := by ring
  have h2a : 1 ≤ 2 * √((t : ℝ) + 1) * (√((t : ℝ) + 1) - √(t : ℝ)) := by
    calc
      1 = (√((t : ℝ) + 1) + √(t : ℝ)) * (√((t : ℝ) + 1) - √(t : ℝ)) := hdiff.symm
      _ ≤ (2 * √((t : ℝ) + 1)) * (√((t : ℝ) + 1) - √(t : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hb_le)
  have hinv : 1 / √((t : ℝ) + 1) ≤ 2 * (√((t : ℝ) + 1) - √(t : ℝ)) := by
    rw [div_le_iff₀ ha_pos]
    linarith
  have ha_le : √((t : ℝ) + 1) ≤ (t : ℝ) + 1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) t]⟩
  exact (one_div_le_one_div_of_le ha_pos ha_le).trans hinv

/-- Quadratic upper bound `(domeSizeRec c₀ t)^2 ≤ c₀^2 + 2*t + 1/c₀^2 + 2*√t` for `0 < c₀`. -/
theorem domeSizeRec_sq_le {c₀ : ℝ} (hc₀ : 0 < c₀) (t : ℕ) :
    (domeSizeRec c₀ t) ^ 2 ≤ c₀ ^ 2 + 2 * (t : ℝ) + 1 / c₀ ^ 2 + 2 * √(t : ℝ) := by
  induction t with
  | zero =>
    simp only [domeSizeRec_zero, Nat.cast_zero, mul_zero, add_zero, Real.sqrt_zero]
    have hpos : 0 ≤ 1 / c₀ ^ 2 := by positivity
    linarith
  | succ t ih =>
    rw [domeSizeRec_sq_succ hc₀ t]
    rcases t with _ | m
    · simp only [domeSizeRec_zero, zero_add, Nat.cast_one, mul_one, Real.sqrt_one]
      linarith
    · have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hsq_ge : 2 * ((m + 1 : ℕ) : ℝ) ≤ (domeSizeRec c₀ (m + 1)) ^ 2 := by
        linarith [domeSizeRec_sq_ge hc₀ (m + 1), sq_nonneg c₀]
      have hinv1 : 1 / (domeSizeRec c₀ (m + 1)) ^ 2 ≤ 1 / (2 * ((m + 1 : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hsq_ge
      have hinv2 : 1 / (2 * ((m + 1 : ℕ) : ℝ)) ≤ 1 / (((m + 1 : ℕ) : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hinv3 := one_div_nat_add_one_le_two_mul_sqrt_sub (m + 1)
      have hstep : 1 / (domeSizeRec c₀ (m + 1)) ^ 2 ≤
          2 * (√(((m + 1 : ℕ) : ℝ) + 1) - √((m + 1 : ℕ) : ℝ)) :=
        (hinv1.trans hinv2).trans hinv3
      push_cast at ih hstep ⊢
      linarith

private lemma tendsto_sqrt_nat_atTop : Tendsto (fun t : ℕ ↦ √(t : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨Nat.ceil (max b 0 ^ 2), fun n hn ↦ ?_⟩
  have h1 : max b 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le h1)

private lemma tendsto_sqrt_nat_div_self : Tendsto (fun t : ℕ ↦ √(t : ℝ) / (t : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun t : ℕ ↦ 1 / √(t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_nat_atTop
  refine hinv.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_pos : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  rw [div_eq_div_iff hs_pos.ne' ht0, one_mul, Real.mul_self_sqrt (Nat.cast_nonneg t)]

private lemma tendsto_const_div_nat_mul (a c : ℝ) (hc : c ≠ 0) :
    Tendsto (fun t : ℕ ↦ a / (c * (t : ℝ))) atTop (𝓝 0) := by
  have hmul : Tendsto (fun t : ℕ ↦ c * (t : ℝ)) atTop atTop ∨
      Tendsto (fun t : ℕ ↦ c * (t : ℝ)) atTop atBot := by
    rcases lt_trichotomy c 0 with hneg | rfl | hpos
    · exact Or.inr (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hneg)
    · exact absurd rfl hc
    · exact Or.inl (tendsto_natCast_atTop_atTop.const_mul_atTop hpos)
  rcases hmul with htop | hbot
  · exact tendsto_const_nhds.div_atTop htop
  · exact tendsto_const_nhds.div_atBot hbot

/-- Asymptotic scaling of the single-term recurrence Eq. (5):
`domeSizeRec c₀ t / √(2 * t) → 1` as `t → ∞` for every `0 < c₀`. -/
theorem domeSizeRec_div_sqrt_two_mul_tendsto {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Tendsto (fun t : ℕ ↦ domeSizeRec c₀ t / √(2 * (t : ℝ))) atTop (𝓝 1) := by
  have hsq_lim : Tendsto (fun t : ℕ ↦ (domeSizeRec c₀ t) ^ 2 / (2 * (t : ℝ))) atTop (𝓝 1) := by
    have hlow : Tendsto (fun t : ℕ ↦ (c₀ ^ 2 + 2 * (t : ℝ)) / (2 * (t : ℝ))) atTop (𝓝 1) := by
      have hcongr : (fun t : ℕ ↦ (c₀ ^ 2 + 2 * (t : ℝ)) / (2 * (t : ℝ))) =ᶠ[atTop]
          (fun t : ℕ ↦ c₀ ^ 2 / (2 * (t : ℝ)) + 1) := by
        refine eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
        dsimp only
        have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      rw [tendsto_congr' hcongr]
      simpa using (tendsto_const_div_nat_mul (c₀ ^ 2) 2 (by norm_num)).add
        (tendsto_const_nhds (x := (1 : ℝ)))
    have hhigh : Tendsto
        (fun t : ℕ ↦ (c₀ ^ 2 + 2 * (t : ℝ) + 1 / c₀ ^ 2 + 2 * √(t : ℝ)) / (2 * (t : ℝ)))
        atTop (𝓝 1) := by
      have hcongr :
          (fun t : ℕ ↦ (c₀ ^ 2 + 2 * (t : ℝ) + 1 / c₀ ^ 2 + 2 * √(t : ℝ)) / (2 * (t : ℝ)))
          =ᶠ[atTop]
          (fun t : ℕ ↦ (c₀ ^ 2 + 1 / c₀ ^ 2) / (2 * (t : ℝ)) + √(t : ℝ) / (t : ℝ) + 1) := by
        refine eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
        dsimp only
        have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hc0 : c₀ ≠ 0 := hc₀.ne'
        field_simp
        ring
      rw [tendsto_congr' hcongr]
      have hlim := ((tendsto_const_div_nat_mul (c₀ ^ 2 + 1 / c₀ ^ 2) 2 (by norm_num)).add
        tendsto_sqrt_nat_div_self).add (tendsto_const_nhds (x := (1 : ℝ)))
      simpa only [zero_add] using hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · refine eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
      exact div_le_div_of_nonneg_right (domeSizeRec_sq_ge hc₀ t) (by positivity)
    · refine eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
      exact div_le_div_of_nonneg_right (domeSizeRec_sq_le hc₀ t) (by positivity)
  have hsqrt : Tendsto (fun t : ℕ ↦ √((domeSizeRec c₀ t) ^ 2 / (2 * (t : ℝ)))) atTop (𝓝 1) := by
    simpa using hsq_lim.sqrt
  refine hsqrt.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (domeSizeRec_pos hc₀ t).le]

/-- Ratio of `domeSizeRec c₀ t` to `2 * √t`: converges to `1 / √2` as `t → ∞`. -/
theorem domeSizeRec_div_two_sqrt_tendsto {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Tendsto (fun t : ℕ ↦ domeSizeRec c₀ t / (2 * √(t : ℝ))) atTop (𝓝 (1 / √2)) := by
  have hcongr : (fun t : ℕ ↦ domeSizeRec c₀ t / (2 * √(t : ℝ))) =ᶠ[atTop]
      (fun t : ℕ ↦ (domeSizeRec c₀ t / √(2 * (t : ℝ))) * (1 / √2)) := by
    refine eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
    dsimp only
    have hs2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (t : ℝ)]
    field_simp
    rw [hsq]
  rw [tendsto_congr' hcongr]
  simpa using (domeSizeRec_div_sqrt_two_mul_tendsto hc₀).mul_const (1 / √2)

/-- The single-term recurrence `domeSizeRec c₀` does NOT converge to `2 * √t` as `t → ∞`. -/
theorem not_domeSizeRec_div_two_sqrt_tendsto_one {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ¬ Tendsto (fun t : ℕ ↦ domeSizeRec c₀ t / (2 * √(t : ℝ))) atTop (𝓝 1) := by
  intro h1
  have heq : (1 / √2 : ℝ) = 1 :=
    tendsto_nhds_unique (domeSizeRec_div_two_sqrt_tendsto hc₀) h1
  have hsq : (1 / √2 : ℝ) ^ 2 = 1 ^ 2 := congrArg (fun x : ℝ ↦ x ^ 2) heq
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  norm_num at hsq

/-- Two-boundary critical dome recurrence `|C_{t+1}| = |C_t| + 2 / |C_t|` when both left and
right interfaces advance outward by `1 / |C_t|` per step. -/
noncomputable def domeSizeTwoRec (c₀ : ℝ) : ℕ → ℝ :=
  Nat.rec c₀ (fun _ prev ↦ prev + 2 / prev)

/-- Value of `domeSizeTwoRec` at `t = 0`. -/
@[simp, grind =]
lemma domeSizeTwoRec_zero (c₀ : ℝ) : domeSizeTwoRec c₀ 0 = c₀ := by rfl

/-- One-step recurrence relation for `domeSizeTwoRec`. -/
@[simp, grind =]
lemma domeSizeTwoRec_succ (c₀ : ℝ) (t : ℕ) :
    domeSizeTwoRec c₀ (t + 1) = domeSizeTwoRec c₀ t + 2 / domeSizeTwoRec c₀ t := by rfl

/-- Positivity of `domeSizeTwoRec c₀ t` whenever `0 < c₀`. -/
theorem domeSizeTwoRec_pos {c₀ : ℝ} (hc₀ : 0 < c₀) (t : ℕ) : 0 < domeSizeTwoRec c₀ t := by
  induction t with
  | zero => simpa using hc₀
  | succ t ih => rw [domeSizeTwoRec_succ]; positivity

/-- Exact rescaling relation `domeSizeTwoRec c₀ t = √2 * domeSizeRec (c₀ / √2) t`. -/
theorem domeSizeTwoRec_eq_sqrt_two_mul (c₀ : ℝ) (t : ℕ) :
    domeSizeTwoRec c₀ t = √2 * domeSizeRec (c₀ / √2) t := by
  have hs2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  induction t with
  | zero =>
    simp only [domeSizeTwoRec_zero, domeSizeRec_zero]
    field_simp
  | succ t ih =>
    rw [domeSizeTwoRec_succ, domeSizeRec_succ, ih]
    by_cases h0 : domeSizeRec (c₀ / √2) t = 0
    · simp [h0]
    · have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      field_simp
      rw [hsq]
      ring

/-- Asymptotic `2 * √t` scaling of the symmetric two-boundary critical dome recurrence. -/
theorem domeSizeTwoRec_div_two_sqrt_tendsto {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Tendsto (fun t : ℕ ↦ domeSizeTwoRec c₀ t / (2 * √(t : ℝ))) atTop (𝓝 1) := by
  have hc₀' : 0 < c₀ / √2 := div_pos hc₀ (Real.sqrt_pos.mpr (by norm_num))
  have hcongr : (fun t : ℕ ↦ domeSizeTwoRec c₀ t / (2 * √(t : ℝ))) =ᶠ[atTop]
      (fun t : ℕ ↦ domeSizeRec (c₀ / √2) t / √(2 * (t : ℝ))) := by
    refine eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
    dsimp only
    rw [domeSizeTwoRec_eq_sqrt_two_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (t : ℝ)]
    have hs2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp
    rw [hsq]
    ring
  rw [tendsto_congr' hcongr]
  exact domeSizeRec_div_sqrt_two_mul_tendsto hc₀'

end CriticalDomeRecurrence

/-! ### 2. Density-Step Dome Width and Equilibrium Relaxation Time (Eqs. (6)–(7)) -/

section DensityStepAndRelaxation

/-- Critical dome width `|C_t| = 2 * √(t / (2 * ε))` for a density step `ρ^{high,low} = ρ̄ ± ε`
(Eq. (6)). -/
noncomputable def stepDomeWidth (t ε : ℝ) : ℝ := 2 * √(t / (2 * ε))

lemma stepDomeWidth_def (t ε : ℝ) : stepDomeWidth t ε = 2 * √(t / (2 * ε)) := by rfl

/-- Unit-step critical dome width `2 * √t` (`ρ^{high,low} = (1, 0)`, i.e. `ε = 1 / 2`). -/
noncomputable def domeWidthUnitStep (t : ℝ) : ℝ := 2 * √t

lemma domeWidthUnitStep_def (t : ℝ) : domeWidthUnitStep t = 2 * √t := by rfl

/-- At `ε = 1 / 2`, Eq. (6) reduces to `2 * √t`. -/
theorem stepDomeWidth_half (t : ℝ) : stepDomeWidth t (1 / 2 : ℝ) = domeWidthUnitStep t := by
  rw [stepDomeWidth_def, domeWidthUnitStep_def]
  norm_num

/-- Squared critical dome width identity `(stepDomeWidth t ε)^2 = 2 * t / ε` for `0 ≤ t`,
`0 < ε`. -/
theorem stepDomeWidth_sq_eq {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    (stepDomeWidth t ε) ^ 2 = 2 * t / ε := by
  rw [stepDomeWidth_def, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

/-- Excess-density spreading identity `ε * (stepDomeWidth t ε)^2 = 2 * t` for `0 ≤ t`, `0 < ε`. -/
theorem excessDensity_mul_stepDomeWidth_sq {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    ε * (stepDomeWidth t ε) ^ 2 = 2 * t := by
  rw [stepDomeWidth_sq_eq ht hε]
  field_simp

/-- Typical equilibrium density fluctuation amplitude `ε(L) = L^{-1/2}` (line 364). -/
noncomputable def eqFluctuationEpsilon (L : ℝ) : ℝ := L ^ (-(1 / 2 : ℝ))

lemma eqFluctuationEpsilon_def (L : ℝ) : eqFluctuationEpsilon L = L ^ (-(1 / 2 : ℝ)) := by rfl

/-- Superdiffusive equilibrium relaxation time scale `t_eq(L) = L^{3/2}` (Eq. (7), line 368). -/
noncomputable def eqRelaxationTime (L : ℝ) : ℝ := L ^ (3 / 2 : ℝ)

lemma eqRelaxationTime_def (L : ℝ) : eqRelaxationTime L = L ^ (3 / 2 : ℝ) := by rfl

/-- At time `t = (1 / 2) * L^{3/2}` and equilibrium fluctuation `ε = L^{-1/2}`, the critical dome
width reaches the system size `L` (Eqs. (6)–(7)). -/
theorem stepDomeWidth_eq_system_size {L : ℝ} (hL : 0 < L) :
    stepDomeWidth ((1 / 2 : ℝ) * eqRelaxationTime L) (eqFluctuationEpsilon L) = L := by
  rw [stepDomeWidth_def, eqRelaxationTime_def, eqFluctuationEpsilon_def]
  have harg : (1 / 2 : ℝ) * L ^ (3 / 2 : ℝ) / (2 * L ^ (-(1 / 2 : ℝ))) = (L / 2) ^ 2 := by
    rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hL.le, neg_neg]
    have hpow : L ^ (3 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L ^ (2 : ℝ) := by
      rw [← Real.rpow_add hL]
      norm_num
    calc
      (1 / 2 : ℝ) * L ^ (3 / 2 : ℝ) * ((2 : ℝ)⁻¹ * L ^ (1 / 2 : ℝ))
          = (1 / 4 : ℝ) * (L ^ (3 / 2 : ℝ) * L ^ (1 / 2 : ℝ)) := by ring
      _ = (1 / 4 : ℝ) * L ^ (2 : ℝ) := by rw [hpow]
      _ = (L / 2) ^ 2 := by rw [Real.rpow_two]; ring
  rw [harg, Real.sqrt_sq (by positivity)]
  ring

/-- Length-to-velocity ratio `L / ε(L) = L^{3/2} = t_eq(L)` (lines 371–373). -/
theorem system_size_div_eqFluctuationEpsilon {L : ℝ} (hL : 0 < L) :
    L / eqFluctuationEpsilon L = eqRelaxationTime L := by
  rw [eqFluctuationEpsilon_def, eqRelaxationTime_def, div_eq_mul_inv, ← Real.rpow_neg hL.le,
    neg_neg]
  calc
    L * L ^ (1 / 2 : ℝ) = L ^ (1 : ℝ) * L ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
    _ = L ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add hL _ _).symm
    _ = L ^ (3 / 2 : ℝ) := by norm_num

/-- Coarse-grained pointer drift velocity at excess density `ε(L) = L^{-1/2}` (lines 372–373). -/
theorem coarseGrainedPointerDrift_eqFluctuation (ρbar L : ℝ) :
    coarseGrainedPointerDrift (ρbar + eqFluctuationEpsilon L) ρbar =
      eqFluctuationEpsilon L / (ρbar + eqFluctuationEpsilon L) := by
  rw [coarseGrainedPointerDrift_apply]
  ring

end DensityStepAndRelaxation

/-! ### 3. Microscopic Crossing Scales and Fig. 1 Dome Boundaries (Lines 201–213, 388–417) -/

section MicroscopicCrossingAndTriptych

/-- Pointer crossing time scale `δt = |C|^{3/2}` across a critical region of size `|C|`
(line 394). -/
noncomputable def crossingTimeScale (c : ℝ) : ℝ := c ^ (3 / 2 : ℝ)

lemma crossingTimeScale_def (c : ℝ) : crossingTimeScale c = c ^ (3 / 2 : ℝ) := by rfl

/-- Mass transport advance `δn = |C|^{3/2} / |C|` during a single pointer crossing (line 398). -/
noncomputable def crossingMassAdvance (c : ℝ) : ℝ := crossingTimeScale c / c

lemma crossingMassAdvance_def (c : ℝ) : crossingMassAdvance c = crossingTimeScale c / c := by rfl

/-- For `0 < c`, `crossingMassAdvance c = √c` (`|C|^{1/2}`, line 398). -/
theorem crossingMassAdvance_eq_sqrt {c : ℝ} (hc : 0 < c) :
    crossingMassAdvance c = √c := by
  rw [crossingMassAdvance_def, crossingTimeScale_def, Real.sqrt_eq_rpow]
  conv_lhs => arg 2; rw [← Real.rpow_one c]
  rw [← Real.rpow_sub hc]
  norm_num

/-- Macroscopic growth time scale `(c / δn) * δt` for `O(|C|)` expansion after `|C|^{1/2}`
back-and-forth crossings (lines 409–413). -/
noncomputable def macroscopicGrowthTimeScale (c : ℝ) : ℝ :=
  (c / crossingMassAdvance c) * crossingTimeScale c

lemma macroscopicGrowthTimeScale_def (c : ℝ) :
    macroscopicGrowthTimeScale c = (c / crossingMassAdvance c) * crossingTimeScale c := by rfl

/-- For `0 < c`, the macroscopic dome growth time scale equals `c^2` (line 413). -/
theorem macroscopicGrowthTimeScale_eq_sq {c : ℝ} (hc : 0 < c) :
    macroscopicGrowthTimeScale c = c ^ 2 := by
  rw [macroscopicGrowthTimeScale_def, crossingMassAdvance_eq_sqrt hc, crossingTimeScale_def,
    Real.sqrt_eq_rpow]
  have hpow : c ^ (3 / 2 : ℝ) / c ^ (1 / 2 : ℝ) = c := by
    rw [← Real.rpow_sub hc]
    norm_num
  calc
    c / c ^ (1 / 2 : ℝ) * c ^ (3 / 2 : ℝ) = c * (c ^ (3 / 2 : ℝ) / c ^ (1 / 2 : ℝ)) := by ring
    _ = c * c := by rw [hpow]
    _ = c ^ 2 := by ring

/-- Left critical-region interface `x_-(t) = L / 2 - √t` in Fig. 1 (`Triptych.pdf`). -/
noncomputable def domeLeftBoundary (L t : ℝ) : ℝ := L / 2 - √t

lemma domeLeftBoundary_def (L t : ℝ) : domeLeftBoundary L t = L / 2 - √t := by rfl

/-- Right critical-region interface `x_+(t) = L / 2 + √t` in Fig. 1 (`Triptych.pdf`). -/
noncomputable def domeRightBoundary (L t : ℝ) : ℝ := L / 2 + √t

lemma domeRightBoundary_def (L t : ℝ) : domeRightBoundary L t = L / 2 + √t := by rfl

/-- Width between the Fig. 1 critical-region boundaries equals `2 * √t`. -/
theorem triptychBoundary_width (L t : ℝ) :
    domeRightBoundary L t - domeLeftBoundary L t = 2 * √t := by
  rw [domeRightBoundary_def, domeLeftBoundary_def]
  ring

/-- At `t = L^2 / 4` (Fig. 1(a) bottom axis and line 392), the dome boundaries reach `0` and `L`. -/
theorem triptychBoundary_interval_at_quarter_sq {L : ℝ} (hL : 0 ≤ L) :
    domeLeftBoundary L (L ^ 2 / 4) = 0 ∧ domeRightBoundary L (L ^ 2 / 4) = L := by
  have hsq : L ^ 2 / 4 = (L / 2) ^ 2 := by ring
  rw [domeLeftBoundary_def, domeRightBoundary_def, hsq, Real.sqrt_sq (by positivity)]
  constructor <;> ring

/-- Ensemble-averaged interface fluctuation width `t^{1/4}` around `L / 2 ± √t` (Fig. 1(b) caption
and line 315). -/
noncomputable def ensembleInterfaceWidth (t : ℝ) : ℝ := t ^ (1 / 4 : ℝ)

lemma ensembleInterfaceWidth_def (t : ℝ) : ensembleInterfaceWidth t = t ^ (1 / 4 : ℝ) := by rfl

end MicroscopicCrossingAndTriptych

/-! ### 4. Equilibrium Superdiffusive Mixing Conjecture (Lines 374–387) -/

section EquilibriumMixingConjecture

/-- **Critical Lifted-TASEP Superdiffusive Mixing Conjecture** (`HydroPhys.tex` lines 382–387):
at the critical pullback `α_crit = ρ̄ = N / L` with bulk density bounded away from `0` and `1`,
the total-variation mixing time of the periodic lifted TASEP scales as `O(L^{3/2})`. -/
def LiftedTasepCriticalMixingConjecture : Prop :=
  ∀ {ρ₁ ρ₂ ε : ℝ}, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 → 0 < ε → ε < 1 →
    ∃ C > 0, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ N : ℕ, [NeZero L] →
      ρ₁ ≤ (N : ℝ) / (L : ℝ) → (N : ℝ) / (L : ℝ) ≤ ρ₂ →
      (∃ t : ℕ, (liftedTasepMatrix L N ((N : ℝ) / (L : ℝ))).maxTvDist
        (uniformLiftedTasep L N) t ≤ ε) ∧
      (liftedTasepMatrix L N ((N : ℝ) / (L : ℝ))).mixingTime (uniformLiftedTasep L N) ε ≤
        Nat.ceil (C * (L : ℝ) ^ (3 / 2 : ℝ))

lemma liftedTasepCriticalMixingConjecture_def :
    LiftedTasepCriticalMixingConjecture =
      ∀ {ρ₁ ρ₂ ε : ℝ}, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 → 0 < ε → ε < 1 →
        ∃ C > 0, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ N : ℕ, [NeZero L] →
          ρ₁ ≤ (N : ℝ) / (L : ℝ) → (N : ℝ) / (L : ℝ) ≤ ρ₂ →
          (∃ t : ℕ, (liftedTasepMatrix L N ((N : ℝ) / (L : ℝ))).maxTvDist
            (uniformLiftedTasep L N) t ≤ ε) ∧
          (liftedTasepMatrix L N ((N : ℝ) / (L : ℝ))).mixingTime (uniformLiftedTasep L N) ε ≤
            Nat.ceil (C * (L : ℝ) ^ (3 / 2 : ℝ)) := by rfl

/-- **Diffusive Spectral-Gap Relaxation Alternative** (`HydroPhys.tex` lines 378–382):
alternative `O(L^2)` relaxation time scaling corresponding to the isolated `1 / L^2` Bethe-ansatz
spectral gap. -/
def LiftedTasepDiffusiveRelaxationRemark : Prop :=
  ∀ {ρ₁ ρ₂ : ℝ}, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 →
    ∃ C > 0, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ N : ℕ, [NeZero L] →
      ρ₁ ≤ (N : ℝ) / (L : ℝ) → (N : ℝ) / (L : ℝ) ≤ ρ₂ →
      0 < (liftedTasepMatrix L N ((N : ℝ) / (L : ℝ))).absSpectralGap ∧
      (liftedTasepMatrix L N ((N : ℝ) / (L : ℝ))).relaxationTime ≤ C * (L : ℝ) ^ 2

lemma liftedTasepDiffusiveRelaxationRemark_def :
    LiftedTasepDiffusiveRelaxationRemark =
      ∀ {ρ₁ ρ₂ : ℝ}, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 →
        ∃ C > 0, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ N : ℕ, [NeZero L] →
          ρ₁ ≤ (N : ℝ) / (L : ℝ) → (N : ℝ) / (L : ℝ) ≤ ρ₂ →
          0 < (liftedTasepMatrix L N ((N : ℝ) / (L : ℝ))).absSpectralGap ∧
          (liftedTasepMatrix L N ((N : ℝ) / (L : ℝ))).relaxationTime ≤ C * (L : ℝ) ^ 2 := by rfl

/-- Non-vacuity at the half-filled density `ρ₁ = ρ₂ = 1 / 2`: arbitrarily large lattices admit
`(L, N)` with `2 ≤ N < L` and `N / L = 1 / 2`. -/
theorem exists_half_density_pair (L₀ : ℕ) :
    ∃ L : ℕ, L₀ ≤ L ∧ ∃ N : ℕ, 2 ≤ N ∧ N < L ∧ (N : ℝ) / (L : ℝ) = 1 / 2 := by
  refine ⟨2 * (max L₀ 2), by omega, max L₀ 2, by omega, by omega, ?_⟩
  push_cast
  have hne : ((max L₀ 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- Non-vacuity of the bulk density window `[ρ₁, ρ₂] ⊂ (0, 1)`: for every `0 < ρ₁ < ρ₂ < 1` and
sufficiently large `L`, there exists `N` with `2 ≤ N ≤ L` and `ρ₁ ≤ N / L ≤ ρ₂`. -/
theorem exists_nat_approx_density {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hρ₂ : ρ₂ < 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ N : ℕ, 2 ≤ N ∧ N ≤ L ∧ ρ₁ ≤ (N : ℝ) / (L : ℝ) ∧ (N : ℝ) / (L : ℝ) ≤ ρ₂ := by
  have hdiff : 0 < ρ₂ - ρ₁ := sub_pos.mpr hρ₁₂
  refine ⟨max (Nat.ceil (2 / (ρ₂ - ρ₁)) + 1) (Nat.ceil (3 / ρ₁) + 1), fun L hL ↦ ?_⟩
  have hL_ge1 : Nat.ceil (2 / (ρ₂ - ρ₁)) + 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL_ge2 : Nat.ceil (3 / ρ₁) + 1 ≤ L := le_trans (le_max_right _ _) hL
  have hL_pos : 0 < (L : ℝ) := by
    have : 1 ≤ L := by omega
    exact Nat.cast_pos.mpr (by omega)
  have hL_gap : 2 < (ρ₂ - ρ₁) * (L : ℝ) := by
    have hlt1 : (Nat.ceil (2 / (ρ₂ - ρ₁)) : ℝ) < (L : ℝ) := by
      exact_mod_cast (show Nat.ceil (2 / (ρ₂ - ρ₁)) < L by omega)
    have h1 : 2 / (ρ₂ - ρ₁) < (L : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) hlt1
    have h2 := (div_lt_iff₀ hdiff).mp h1
    linarith
  have hL_rho1 : 3 < ρ₁ * (L : ℝ) := by
    have hlt2 : (Nat.ceil (3 / ρ₁) : ℝ) < (L : ℝ) := by
      exact_mod_cast (show Nat.ceil (3 / ρ₁) < L by omega)
    have h1 : 3 / ρ₁ < (L : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) hlt2
    have h2 := (div_lt_iff₀ hρ₁).mp h1
    linarith
  refine ⟨Nat.ceil (ρ₁ * (L : ℝ)), ?_, ?_, ?_, ?_⟩
  · have h2 : (2 : ℝ) < (Nat.ceil (ρ₁ * (L : ℝ)) : ℝ) :=
      lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
    have : 2 < Nat.ceil (ρ₁ * (L : ℝ)) := by exact_mod_cast h2
    omega
  · refine Nat.ceil_le.mpr ?_
    have : ρ₁ * (L : ℝ) ≤ 1 * (L : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hL_pos.le
    linarith
  · exact (le_div_iff₀ hL_pos).mpr (Nat.le_ceil _)
  · rw [div_le_iff₀ hL_pos]
    have hceil_lt : (Nat.ceil (ρ₁ * (L : ℝ)) : ℝ) < ρ₁ * (L : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith

/-- Unconditional `t = 0` mixing-time lower bound: for `2 ≤ N < L` and `ε < 1 - 1 / |Ω|`,
`1 ≤ mixingTime` whenever the chain eventually mixes below `ε`, because a Dirac initial
configuration has TV distance `1 - 1 / |Ω|` from `uniformLiftedTasep L N`. -/
theorem one_le_mixingTime_liftedTasep {L N : ℕ} [NeZero L] (hN2 : 2 ≤ N) (hNL : N < L) (α : ℝ)
    {ε : ℝ} (hε : ε < 1 - 1 / (Fintype.card (LiftedTasepConfig L N) : ℝ))
    (hex : ∃ t : ℕ, (liftedTasepMatrix L N α).maxTvDist (uniformLiftedTasep L N) t ≤ ε) :
    1 ≤ (liftedTasepMatrix L N α).mixingTime (uniformLiftedTasep L N) ε := by
  have : Nonempty (LiftedTasepConfig L N) := nonempty_liftedTasepConfig (by omega) hNL.le
  obtain ⟨c₀⟩ := ‹Nonempty (LiftedTasepConfig L N)›
  have hsingle : ProbabilityTheory.IsProbDist (Pi.single c₀ (1 : ℝ)) :=
    ⟨fun c ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card (LiftedTasepConfig L N) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have htv0 : 1 - 1 / (Fintype.card (LiftedTasepConfig L N) : ℝ) ≤
      (liftedTasepMatrix L N α).maxTvDist (uniformLiftedTasep L N) 0 := by
    refine le_trans ?_
      ((liftedTasepMatrix L N α).tvDistVec_vecMul_pow_le_maxTvDist
        (uniformLiftedTasep L N) 0 hsingle)
    rw [pow_zero, Matrix.vecMul_one, ProbabilityTheory.tvDistVec_apply]
    let diffTerm : LiftedTasepConfig L N → ℝ :=
      fun c ↦ |(Pi.single (M := fun _ ↦ ℝ) c₀ (1 : ℝ)) c - uniformLiftedTasep L N c|
    have hsplit : ∑ c : LiftedTasepConfig L N, diffTerm c =
        diffTerm c₀ + ∑ c ∈ Finset.univ.erase c₀, diffTerm c :=
      (Finset.add_sum_erase Finset.univ diffTerm (Finset.mem_univ c₀)).symm
    rw [hsplit]
    dsimp only [diffTerm]
    rw [Pi.single_eq_same, uniformLiftedTasep_apply]
    have hcard_ge : (1 : ℝ) ≤ (Fintype.card (LiftedTasepConfig L N) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have h1_ge : 1 / (Fintype.card (LiftedTasepConfig L N) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ hcard_ge hcard_pos.le
    rw [abs_of_nonneg (sub_nonneg.mpr h1_ge)]
    have herase : ∑ c ∈ Finset.univ.erase c₀,
        |(Pi.single (M := fun _ ↦ ℝ) c₀ (1 : ℝ)) c -
          1 / (Fintype.card (LiftedTasepConfig L N) : ℝ)| =
        ((Fintype.card (LiftedTasepConfig L N) : ℝ) - 1) *
          (1 / (Fintype.card (LiftedTasepConfig L N) : ℝ)) := by
      have hterm : ∀ c ∈ Finset.univ.erase c₀,
          |(Pi.single (M := fun _ ↦ ℝ) c₀ (1 : ℝ)) c -
            1 / (Fintype.card (LiftedTasepConfig L N) : ℝ)| =
            1 / (Fintype.card (LiftedTasepConfig L N) : ℝ) := by
        intro c hc
        rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hc), zero_sub, abs_neg,
          abs_of_nonneg (by positivity)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, nsmul_eq_mul,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    simp only [uniformLiftedTasep_apply]
    rw [herase]
    have hne0 : (Fintype.card (LiftedTasepConfig L N) : ℝ) ≠ 0 := hcard_pos.ne'
    field_simp
    linarith
  by_contra! hlt
  have hzero : (liftedTasepMatrix L N α).mixingTime (uniformLiftedTasep L N) ε = 0 := by omega
  rw [Matrix.mixingTime_def] at hzero
  have hmem :
      (0 : ℕ) ∈ {t : ℕ | (liftedTasepMatrix L N α).maxTvDist (uniformLiftedTasep L N) t ≤ ε} :=
    hzero ▸ Nat.sInf_mem hex
  change (liftedTasepMatrix L N α).maxTvDist (uniformLiftedTasep L N) 0 ≤ ε at hmem
  linarith

end EquilibriumMixingConjecture

end Papers.arxiv_2503_10575
