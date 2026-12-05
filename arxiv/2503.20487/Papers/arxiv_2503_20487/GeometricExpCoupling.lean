module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kateryna Akbash, Ivan Matsak, "On
   asymptotic behavior of almost surely extreme values of independent random variables",
   arXiv:2503.20487, https://arxiv.org/abs/2503.20487. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_20487/README.md.
-/

public import PaperLib.Probability.ExtremeValue.PartialMaxCriterion
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Geometric
public import Papers.arxiv_2503_20487.Defs
public import Papers.arxiv_2503_20487.LowerAsymptotics
public import Papers.arxiv_2503_20487.RecordHits

import PaperLib.Probability.BorelCantelli.FatouSet
import PaperLib.Probability.Independence.BorelCantelli
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Geometric Distribution and Continuous-to-Discrete Exponential Floor Coupling

This module formalizes Example 3 and Remark 4 from Section 5 (together with the bounded positive
step-hazard recurrence criterion used for geometric laws) of K. Akbash and I. Matsak
(`arXiv:2503.20487v1`), under standard Lean axioms:

1. **Geometric distribution (`geometricMeasure q`, $0 < q < 1$)**: closed-form formulas for
   `cumLogTail`, `stepLogTail`, and `charLevel` of `geometricMeasure q`, together with almost-sure
   infinite recurrence of `charLevel (geometricMeasure q) n + m` for every $m \in \mathbb{Z}$.
2. **Exponential floor coupling (`expMeasure γ`, $\gamma > 0$)**: pushforward identification
   `(expMeasure γ).map Nat.floor = geometricMeasure (expFloorParam γ hγ)` for
   $q = 1 - e^{-\gamma}$, pathwise unit-interval coupling of partial maxima, and infinite
   recurrence of `[⌊log n / γ⌋₊ + m, ⌊log n / γ⌋₊ + m + 1]` for exponential partial maxima.

## Main declarations

* `Papers.arxiv_2503_20487.geometricMeasure_singleton_ne_zero`,
  `Papers.arxiv_2503_20487.cumLogTail_geometricMeasure`,
  `Papers.arxiv_2503_20487.stepLogTail_geometricMeasure`,
  `Papers.arxiv_2503_20487.charLevel_geometricMeasure`: geometric hazards and quantile levels.
* `Papers.arxiv_2503_20487.measure_frequently_sampleMax_eq_of_stepLogTail_bounds`:
  recurrence under uniform upper and eventual positive lower bounds on `stepLogTail`.
* `Papers.arxiv_2503_20487.example3_geometric_hits`: geometric recurrence for every
  $m \in \mathbb{Z}$.
* `Papers.arxiv_2503_20487.expFloorParam`, `Papers.arxiv_2503_20487.map_floor_expMeasure`,
  `Papers.arxiv_2503_20487.isIIDSample_floor_expMeasure`,
  `Papers.arxiv_2503_20487.ae_prefixSupMax_eq_add_floor_bounds`,
  `Papers.arxiv_2503_20487.remark4_exp_interval_hits`: exponential floor coupling and interval
  recurrence.

## Source correspondence

* `main.tex` (`arXiv:2503.20487v1`):
  - Section 1, lines 350–359, Theorem B(ii):
    `measure_frequently_sampleMax_eq_of_stepLogTail_bounds`.
  - Section 5, lines 984–1030, Example 3 and Remark 4:
    `example3_geometric_hits`, `map_floor_expMeasure`, `remark4_exp_interval_hits`.

## Formalization Notes

None for the geometric and exponential floor results formalized in this file.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped unitInterval

namespace Papers.arxiv_2503_20487

section Example3GeometricAndRemark4

/-- Every atom `{i}` has nonzero mass under `geometricMeasure q` for `0 < q < 1`. -/
theorem geometricMeasure_singleton_ne_zero {q : unitInterval}
    (hq0 : (q : ℝ) ≠ 0) (hq1 : (q : ℝ) ≠ 1) (i : ℕ) :
    geometricMeasure q {i} ≠ 0 := by
  intro h
  have hp := geometricMeasure_real_singleton_pos
    (Subtype.ext_iff.not.mpr hq0) (Subtype.ext_iff.not.mpr hq1) i
  simp [measureReal_def, h] at hp

/-- Exact cumulative log-tail hazard of `geometricMeasure q` (`0 < q`):
`cumLogTail (geometricMeasure q) n = -n * log (1 - q)`. -/
@[simp, grind =]
theorem cumLogTail_geometricMeasure {q : unitInterval}
    (hq0 : (q : ℝ) ≠ 0) (n : ℕ) :
    cumLogTail (geometricMeasure q) n = -(n : ℝ) * Real.log (1 - (q : ℝ)) := by
  rw [cumLogTail_def, show Set.Ici n = {k : ℕ | n ≤ k} from rfl,
    geometricMeasure_real_Ici (Subtype.ext_iff.not.mpr hq0) n, Real.log_pow]
  ring

/-- Constant step log-tail hazard of `geometricMeasure q` (`0 < q`) for `1 ≤ n`:
`stepLogTail (geometricMeasure q) n = -log (1 - q)`. -/
@[simp, grind =]
theorem stepLogTail_geometricMeasure {q : unitInterval}
    (hq0 : (q : ℝ) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    stepLogTail (geometricMeasure q) n = -Real.log (1 - (q : ℝ)) := by
  rw [stepLogTail_def, cumLogTail_geometricMeasure hq0, cumLogTail_geometricMeasure hq0,
    Nat.cast_sub hn]
  ring

/-- Exact quantile level of `geometricMeasure q` (`0 < q < 1`) for `1 ≤ n`:
`charLevel (geometricMeasure q) n = ⌊log n / (-log (1 - q))⌋₊`. -/
theorem charLevel_geometricMeasure {q : unitInterval}
    (hq0 : (q : ℝ) ≠ 0) (hq1 : (q : ℝ) ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    charLevel (geometricMeasure q) n = ⌊Real.log (n : ℝ) / (-Real.log (1 - (q : ℝ)))⌋₊ := by
  have h1q_pos : 0 < 1 - (q : ℝ) := sub_pos.mpr (lt_of_le_of_ne q.2.2 hq1)
  have h1q_lt1 : 1 - (q : ℝ) < 1 := sub_lt_self 1 (lt_of_le_of_ne q.2.1 hq0.symm)
  set γ : ℝ := -Real.log (1 - (q : ℝ))
  have hγ_pos : 0 < γ := neg_pos.mpr (Real.log_neg h1q_pos h1q_lt1)
  set k : ℕ := ⌊Real.log (n : ℝ) / γ⌋₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv_nn : 0 ≤ Real.log (n : ℝ) / γ :=
    div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) hγ_pos.le
  have hk_le : (k : ℝ) * γ ≤ Real.log (n : ℝ) :=
    (le_div_iff₀ hγ_pos).mp (Nat.floor_le hdiv_nn)
  have hk1_gt : Real.log (n : ℝ) < ((k + 1 : ℕ) : ℝ) * γ := by
    have hlt : Real.log (n : ℝ) / γ < ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one (Real.log (n : ℝ) / γ)
    exact (div_lt_iff₀ hγ_pos).mp hlt
  refine (charLevel_eq_iff (geometricMeasure_singleton_ne_zero hq0 hq1) hn).mpr ⟨?_, ?_⟩
  · rw [cumLogTail_geometricMeasure hq0,
      show -(k : ℝ) * Real.log (1 - (q : ℝ)) = (k : ℝ) * γ by dsimp only [γ]; ring]
    exact (Real.exp_le_exp.mpr hk_le).trans_eq (Real.exp_log hn_pos)
  · rw [cumLogTail_geometricMeasure hq0,
      show -((k + 1 : ℕ) : ℝ) * Real.log (1 - (q : ℝ)) = ((k + 1 : ℕ) : ℝ) * γ by
        dsimp only [γ]; ring]
    exact (Real.exp_log hn_pos).symm.trans_lt (Real.exp_lt_exp.mpr hk1_gt)

private lemma pow_sub_pow_ge_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * (b - a) * a ^ m ≤ b ^ (m + 1) - a ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * (b - a) * a ^ m :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hab)) (pow_nonneg ha m)
    have hmul : a * (((m + 1 : ℕ) : ℝ) * (b - a) * a ^ m) ≤ b * (b ^ (m + 1) - a ^ (m + 1)) :=
      mul_le_mul hab ih hnn (ha.trans hab)
    have hidx : m + 1 + 1 = m + 2 := rfl
    rw [hidx]
    calc ((m + 2 : ℕ) : ℝ) * (b - a) * a ^ (m + 1)
        = a * (((m + 1 : ℕ) : ℝ) * (b - a) * a ^ m) + (b - a) * a ^ (m + 1) := by
          push_cast; ring
      _ ≤ b * (b ^ (m + 1) - a ^ (m + 1)) + (b - a) * a ^ (m + 1) := by linarith
      _ = b ^ (m + 2) - a ^ (m + 2) := by ring

/-- Bounded positive step-hazard recurrence criterion: if `stepLogTail ν` is bounded above on
`Set.Ici 1` and eventually bounded below by `c₀ > 0`, then for every integer offset `m : ℤ`,
`sampleMax ξ n ω = charLevel ν n + m` infinitely often with probability `1`. -/
theorem measure_frequently_sampleMax_eq_of_stepLogTail_bounds {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hlo : ∀ᶠ k : ℕ in atTop, c₀ ≤ stepLogTail ν k)
    (hhi : ∀ k : ℕ, 1 ≤ k → stepLogTail ν k ≤ C₀) (m : ℤ) :
    μ {ω : Ω | ∃ᶠ n : ℕ in atTop,
      (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + m} = 1 := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  obtain ⟨K₀, hK₀⟩ := hlo.exists_forall_of_atTop
  have hC₀_pos : 0 < C₀ := hc₀.trans_le ((hK₀ (max K₀ 1) (le_max_left _ _)).trans
    (hhi (max K₀ 1) (le_max_right _ _)))
  have hcum_diff_le :
      ∀ {a b : ℕ}, a ≤ b → cumLogTail ν b - cumLogTail ν a ≤ ((b - a : ℕ) : ℝ) * C₀ :=
    fun {a b} hab ↦ by
      set d : ℕ := b - a
      have hb_eq : b = a + d := (Nat.add_sub_of_le hab).symm
      rw [hb_eq]
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep := hhi (a + d + 1) (Nat.succ_pos _)
        have heq : cumLogTail ν (a + (d + 1)) - cumLogTail ν a =
            (cumLogTail ν (a + d) - cumLogTail ν a) + stepLogTail ν (a + d + 1) := by
          rw [stepLogTail_def, show a + (d + 1) = a + d + 1 by omega, Nat.add_sub_cancel]; ring
        rw [heq]; push_cast; linarith
  set M₁ : ℝ := ((m.natAbs : ℝ) + 1) * C₀
  have hM₁_pos : 0 < M₁ := by positivity
  set δ : ℝ := Real.exp (-M₁) * (1 - Real.exp (-c₀)) * Real.exp (-2 * Real.exp M₁)
  have h1_exp_c₀ : 0 < 1 - Real.exp (-c₀) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc₀))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let A : ℕ → Set Ω := fun n ↦ {ω : Ω | (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + m}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦ by
    change MeasurableSet (sampleMax ξ n ⁻¹' {k : ℕ | (k : ℤ) = (charLevel ν n : ℤ) + m})
    exact MeasurableSet.of_discrete.preimage (measurable_sampleMax hξ.measurable n)
  have hev_prob : ∀ᶠ n : ℕ in atTop, δ ≤ μ.real (A n) := by
    filter_upwards [eventually_ge_atTop 2,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * Real.exp M₁),
      (tendsto_charLevel_atTop hpos).eventually_ge_atTop (max (K₀ + m.natAbs) (m.natAbs + 1))]
      with n hn2 hn_exp hk_ge
    set a_n : ℕ := charLevel ν n
    have ha_ge_abs : m.natAbs + 1 ≤ a_n := (le_max_right _ _).trans hk_ge
    set k_n : ℕ := ((a_n : ℤ) + m).toNat
    have hkn_pos : 1 ≤ k_n := by dsimp only [k_n]; omega
    have hkn_cast : (k_n : ℤ) = (a_n : ℤ) + m := Int.toNat_of_nonneg (by omega)
    have hkn_ge_K₀ : K₀ ≤ k_n + 1 := by
      have := (le_max_left (K₀ + m.natAbs) (m.natAbs + 1)).trans hk_ge
      dsimp only [k_n]; omega
    obtain ⟨hchar_lo, hchar_hi⟩ := (charLevel_eq_iff hpos (by omega : 1 ≤ n)).mp rfl
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hR_an_le : cumLogTail ν a_n ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hchar_lo; rwa [Real.log_exp] at this
    have hR_an1_gt : Real.log (n : ℝ) < cumLogTail ν (a_n + 1) := by
      have := Real.log_lt_log hn_pos hchar_hi; rwa [Real.log_exp] at this
    have hR_kn_le : cumLogTail ν k_n ≤ Real.log (n : ℝ) + M₁ := by
      by_cases hka : k_n ≤ a_n
      · exact ((strictMono_cumLogTail hpos).monotone hka).trans
          (by linarith : cumLogTail ν a_n ≤ Real.log (n : ℝ) + M₁)
      · have hdiff := hcum_diff_le (Nat.le_of_not_ge hka)
        have hsub_le : ((k_n - a_n : ℕ) : ℝ) ≤ (m.natAbs : ℝ) + 1 := by
          exact_mod_cast (by dsimp only [k_n]; omega : k_n - a_n ≤ m.natAbs + 1)
        linarith [mul_le_mul_of_nonneg_right hsub_le hC₀_pos.le]
    have hR_kn_gt : Real.log (n : ℝ) - M₁ ≤ cumLogTail ν k_n := by
      by_cases hka : a_n + 1 ≤ k_n
      · linarith [(strictMono_cumLogTail hpos).monotone hka]
      · have hdiff := hcum_diff_le (by omega : k_n ≤ a_n + 1)
        have hsub_le : ((a_n + 1 - k_n : ℕ) : ℝ) ≤ (m.natAbs : ℝ) + 1 := by
          exact_mod_cast (by dsimp only [k_n]; omega : a_n + 1 - k_n ≤ m.natAbs + 1)
        linarith [mul_le_mul_of_nonneg_right hsub_le hC₀_pos.le]
    set S₀ : ℝ := ν.real (Set.Ici k_n)
    set S₁ : ℝ := ν.real (Set.Ici (k_n + 1))
    have hS₀_ge : Real.exp (-M₁) / (n : ℝ) ≤ S₀ := by
      dsimp only [S₀]
      rw [← exp_neg_cumLogTail hpos k_n, div_eq_mul_inv, ← Real.exp_log hn_pos, ← Real.exp_neg,
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hS₀_le : S₀ ≤ Real.exp M₁ / (n : ℝ) := by
      dsimp only [S₀]
      rw [← exp_neg_cumLogTail hpos k_n, div_eq_mul_inv, ← Real.exp_log hn_pos, ← Real.exp_neg,
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hstep_c₀ : c₀ ≤ stepLogTail ν (k_n + 1) := hK₀ (k_n + 1) hkn_ge_K₀
    have hS₁_le : S₁ ≤ S₀ * Real.exp (-c₀) := by
      have hexp_step : S₁ / S₀ = Real.exp (-stepLogTail ν (k_n + 1)) := by
        dsimp only [S₀, S₁]
        rw [stepLogTail_def, Nat.add_sub_cancel,
          show -(cumLogTail ν (k_n + 1) - cumLogTail ν k_n) =
            -cumLogTail ν (k_n + 1) - (-cumLogTail ν k_n) by ring,
          Real.exp_sub, exp_neg_cumLogTail hpos, exp_neg_cumLogTail hpos]
      have hdiv_le : S₁ / S₀ ≤ Real.exp (-c₀) :=
        hexp_step.le.trans (Real.exp_le_exp.mpr (neg_le_neg hstep_c₀))
      have hS₀_pos : 0 < S₀ := measureReal_Ici_pos hpos k_n
      linarith [(div_le_iff₀ hS₀_pos).mp hdiv_le]
    have hdiff_ge : Real.exp (-M₁) * (1 - Real.exp (-c₀)) / (n : ℝ) ≤ S₀ - S₁ := by
      calc Real.exp (-M₁) * (1 - Real.exp (-c₀)) / (n : ℝ)
          = (Real.exp (-M₁) / (n : ℝ)) * (1 - Real.exp (-c₀)) := by ring
        _ ≤ S₀ * (1 - Real.exp (-c₀)) := mul_le_mul_of_nonneg_right hS₀_ge h1_exp_c₀.le
        _ ≤ S₀ - S₁ := by linarith
    have hS₀_half : S₀ ≤ 1 / 2 :=
      hS₀_le.trans ((div_le_iff₀ hn_pos).mpr (by linarith))
    have h1_sub_S₀_ge : Real.exp (-2 * S₀) ≤ 1 - S₀ := by
      have hS₀_nn : 0 ≤ S₀ := measureReal_nonneg
      have hquad : 1 ≤ (1 - S₀) * (1 + 2 * S₀) := by nlinarith
      have hexp_lin : 1 + 2 * S₀ ≤ Real.exp (2 * S₀) := by linarith [Real.add_one_le_exp (2 * S₀)]
      have hprod : 1 ≤ (1 - S₀) * Real.exp (2 * S₀) :=
        hquad.trans (mul_le_mul_of_nonneg_left hexp_lin (by linarith))
      calc Real.exp (-2 * S₀)
          ≤ Real.exp (-2 * S₀) * ((1 - S₀) * Real.exp (2 * S₀)) :=
            le_mul_of_one_le_right (Real.exp_pos _).le hprod
        _ = 1 - S₀ := by
            have hmul : Real.exp (-2 * S₀) * Real.exp (2 * S₀) = 1 := by
              rw [← Real.exp_add, show -2 * S₀ + 2 * S₀ = 0 by ring, Real.exp_zero]
            linear_combination (1 - S₀) * hmul
    have hpow_ge : Real.exp (-2 * Real.exp M₁) ≤ (1 - S₀) ^ (n - 1) := by
      have hnS₀ : ((n - 1 : ℕ) : ℝ) * S₀ ≤ Real.exp M₁ := by
        calc ((n - 1 : ℕ) : ℝ) * S₀ ≤ (n : ℝ) * (Real.exp M₁ / (n : ℝ)) :=
              mul_le_mul (Nat.cast_le.mpr (Nat.sub_le n 1)) hS₀_le measureReal_nonneg hn_pos.le
          _ = Real.exp M₁ := mul_div_cancel₀ _ hn_pos.ne'
      calc Real.exp (-2 * Real.exp M₁)
          ≤ Real.exp (-(((n - 1 : ℕ) : ℝ) * (2 * S₀))) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-2 * S₀)) ^ (n - 1) := by
            rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
        _ ≤ (1 - S₀) ^ (n - 1) := pow_le_pow_left₀ (Real.exp_pos _).le h1_sub_S₀_ge (n - 1)
    have hprob_eq : μ.real (A n) = (1 - S₁) ^ n - (1 - S₀) ^ n := by
      have hset : A n = {ω : Ω | sampleMax ξ n ω ≤ k_n} \ {ω : Ω | sampleMax ξ n ω ≤ k_n - 1} := by
        ext ω
        simp only [A, Set.mem_ofPred_eq, Set.mem_sdiff]
        omega
      have hsub_set : {ω : Ω | sampleMax ξ n ω ≤ k_n - 1} ⊆ {ω : Ω | sampleMax ξ n ω ≤ k_n} :=
        fun _ hω ↦ le_trans hω (Nat.sub_le k_n 1)
      have hmeas_le : MeasurableSet {ω : Ω | sampleMax ξ n ω ≤ k_n - 1} := by
        change MeasurableSet (sampleMax ξ n ⁻¹' Set.Iic (k_n - 1))
        exact MeasurableSet.of_discrete.preimage (measurable_sampleMax hξ.measurable n)
      rw [hset, measureReal_sdiff hsub_set hmeas_le,
        measureReal_sampleMax_le_of_isIIDSample hξ n k_n,
        measureReal_sampleMax_le_of_isIIDSample hξ n (k_n - 1), Nat.sub_add_cancel hkn_pos]
    have hS₁_le_S₀ : S₁ ≤ S₀ :=
      measureReal_mono (Set.Ici_subset_Ici.mpr (Nat.le_succ k_n)) (measure_ne_top ν _)
    have hp_diff : (n : ℝ) * (S₀ - S₁) * (1 - S₀) ^ (n - 1) ≤ (1 - S₁) ^ n - (1 - S₀) ^ n := by
      have hp := pow_sub_pow_ge_mul (by linarith : 0 ≤ 1 - S₀)
        (by linarith : 1 - S₀ ≤ 1 - S₁) (n - 1)
      simpa only [show (1 - S₁) - (1 - S₀) = S₀ - S₁ by ring,
        Nat.sub_add_cancel (by omega : 1 ≤ n)] using hp
    rw [hprob_eq]
    calc δ
        = (n : ℝ) * (Real.exp (-M₁) * (1 - Real.exp (-c₀)) / (n : ℝ)) *
            Real.exp (-2 * Real.exp M₁) := by
          dsimp only [δ]; field_simp [hn_pos.ne']
      _ ≤ (n : ℝ) * (S₀ - S₁) * (1 - S₀) ^ (n - 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdiff_ge hn_pos.le) hpow_ge
            (Real.exp_pos _).le (mul_nonneg hn_pos.le (by linarith))
      _ ≤ (1 - S₁) ^ n - (1 - S₀) ^ n := hp_diff
  have hlimsup_pos : 0 < μ.real (Filter.limsup A atTop) :=
    hδ_pos.trans_le (le_measureReal_limsup_of_frequently_le
      (fun m ↦ (hA_meas m).nullMeasurableSet) hev_prob.frequently)
  have hevent_eq : {ω : Ω | ∃ᶠ n : ℕ in atTop,
      (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + m} = Filter.limsup A atTop := by
    ext ω; change (∃ᶠ n in atTop, ω ∈ A n) ↔ _; exact mem_limsup_iff_frequently_mem.symm
  rcases measure_frequently_sampleMax_sub_eq_zero_or_one hξ m with h0 | h1
  · exfalso; rw [← hevent_eq, measureReal_def, h0, ENNReal.toReal_zero] at hlimsup_pos
    exact lt_irrefl 0 hlimsup_pos
  · exact h1

/-- For independent `geometricMeasure q` random variables (`0 < q < 1`), for every `m : ℤ`,
`sampleMax ξ n ω = charLevel (geometricMeasure q) n + m` infinitely often with probability `1`. -/
theorem example3_geometric_hits {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {μ : Measure Ω} {q : unitInterval}
    (hq0 : (q : ℝ) ≠ 0) (hq1 : (q : ℝ) ≠ 1)
    (hξ : IsIIDSample ξ (geometricMeasure q) μ) (m : ℤ) :
    μ {ω : Ω | ∃ᶠ n : ℕ in atTop,
      (sampleMax ξ n ω : ℤ) = (charLevel (geometricMeasure q) n : ℤ) + m} = 1 := by
  have hγ_pos : 0 < -Real.log (1 - (q : ℝ)) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr (lt_of_le_of_ne q.2.2 hq1))
      (sub_lt_self 1 (lt_of_le_of_ne q.2.1 hq0.symm)))
  exact measure_frequently_sampleMax_eq_of_stepLogTail_bounds hξ
    (geometricMeasure_singleton_ne_zero hq0 hq1) hγ_pos
    ((eventually_ge_atTop 1).mono fun k hk ↦ (stepLogTail_geometricMeasure hq0 hk).ge)
    (fun k hk ↦ (stepLogTail_geometricMeasure hq0 hk).le) m

/-- Geometric success parameter `q = 1 - exp (-γ) ∈ [0, 1]` associated with `⌊τ⌋₊` for
`τ ~ expMeasure γ` (`0 < γ`). -/
@[expose] noncomputable def expFloorParam (γ : ℝ) (hγ : 0 < γ) : unitInterval :=
  ⟨1 - Real.exp (-γ), ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)),
    sub_le_self 1 (Real.exp_pos _).le⟩⟩

@[simp, grind =]
theorem coe_expFloorParam {γ : ℝ} (hγ : 0 < γ) :
    (expFloorParam γ hγ : ℝ) = 1 - Real.exp (-γ) := rfl

private lemma expFloorParam_ne_zero {γ : ℝ} (hγ : 0 < γ) :
    (expFloorParam γ hγ : ℝ) ≠ 0 :=
  (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))).ne'

private lemma expFloorParam_ne_one {γ : ℝ} (hγ : 0 < γ) :
    (expFloorParam γ hγ : ℝ) ≠ 1 := by
  rw [coe_expFloorParam]; linarith [Real.exp_pos (-γ)]

private lemma preimage_natFloor_zero : (Nat.floor : ℝ → ℕ) ⁻¹' {0} = Set.Iio 1 := by
  ext x; simp

private lemma preimage_natFloor_succ (k : ℕ) :
    (Nat.floor : ℝ → ℕ) ⁻¹' {k + 1} = Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
  refine ⟨fun h ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have hx0 : 0 ≤ x := by
      by_contra! hneg; simp [Nat.floor_of_nonpos hneg.le] at h
    rw [Nat.floor_eq_iff hx0] at h
    exact ⟨h.1, by push_cast at h ⊢; linarith⟩
  · rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hlo)]
    exact ⟨hlo, by push_cast at hhi ⊢; linarith⟩

private lemma measurable_natFloor : Measurable (Nat.floor : ℝ → ℕ) := by
  intro s _
  have hpre : (Nat.floor : ℝ → ℕ) ⁻¹' s = ⋃ k ∈ s, (Nat.floor : ℝ → ℕ) ⁻¹' {k} := by
    ext x; simp
  rw [hpre]
  refine MeasurableSet.biUnion s.to_countable fun k _ ↦ ?_
  rcases k with _ | k
  · rw [preimage_natFloor_zero]; exact measurableSet_Iio
  · rw [preimage_natFloor_succ]; exact measurableSet_Ico

private lemma measureReal_Ici_expMeasure {γ : ℝ} (hγ : 0 < γ) {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure γ).real (Set.Ici x) = Real.exp (-(γ * x)) := by
  have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
  have h0 : (expMeasure γ).real {x} = 0 := by simp [measureReal_def, measure_singleton]
  have hunion : Set.Ici x = ({x} : Set ℝ) ∪ Set.Ioi x := by
    ext y; simp [le_iff_eq_or_lt]
  rw [hunion, measureReal_union (Set.disjoint_singleton_left.mpr (lt_irrefl x)) measurableSet_Ioi,
    h0, zero_add, TauCeti.Probability.measureReal_Ioi_expMeasure hγ x, ite_eq_left hx]

/-- Pushforward law of `expMeasure γ` (`0 < γ`) under `Nat.floor : ℝ → ℕ`:
`(expMeasure γ).map Nat.floor = geometricMeasure (expFloorParam γ hγ)`. -/
theorem map_floor_expMeasure {γ : ℝ} (hγ : 0 < γ) :
    (expMeasure γ).map Nat.floor = geometricMeasure (expFloorParam γ hγ) := by
  have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
  have : IsProbabilityMeasure ((expMeasure γ).map Nat.floor) :=
    (Measure.isProbabilityMeasure_map_iff measurable_natFloor.aemeasurable).mpr inferInstance
  have hq0 : expFloorParam γ hγ ≠ 0 := Subtype.ext_iff.not.mpr (expFloorParam_ne_zero hγ)
  refine Measure.ext_of_singleton fun k ↦ ?_
  have hmap : ((expMeasure γ).map Nat.floor).real {k} =
      (expMeasure γ).real (Nat.floor ⁻¹' {k}) := by
    rw [measureReal_def, Measure.map_apply measurable_natFloor (measurableSet_singleton k),
      ← measureReal_def]
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ {k}),
    ← ENNReal.ofReal_toReal (measure_ne_top (geometricMeasure _) {k}),
    ← measureReal_def, ← measureReal_def, hmap, geometricMeasure_real_singleton hq0,
    coe_expFloorParam hγ, sub_sub_cancel]
  rcases k with _ | k
  · rw [preimage_natFloor_zero, show Set.Iio (1 : ℝ) = (Set.Ici (1 : ℝ))ᶜ by ext y; simp,
      probReal_compl_eq_one_sub measurableSet_Ici,
      measureReal_Ici_expMeasure hγ zero_le_one, mul_one, pow_zero, one_mul]
  · have hdiff_set : Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) =
        Set.Ici ((k + 1 : ℕ) : ℝ) \ Set.Ici ((k + 2 : ℕ) : ℝ) := by ext y; simp
    have hsub : Set.Ici ((k + 2 : ℕ) : ℝ) ⊆ Set.Ici ((k + 1 : ℕ) : ℝ) :=
      Set.Ici_subset_Ici.mpr (Nat.cast_le.mpr (Nat.le_succ (k + 1)))
    rw [preimage_natFloor_succ, hdiff_set, measureReal_sdiff hsub measurableSet_Ici,
      measureReal_Ici_expMeasure hγ (by positivity),
      measureReal_Ici_expMeasure hγ (by positivity)]
    have hsplit : -(γ * ((k + 2 : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) * (-γ) + -γ := by
      push_cast; ring
    have hmul1 : -(γ * ((k + 1 : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) * (-γ) := by
      push_cast; ring
    rw [hmul1, hsplit, Real.exp_add, Real.exp_nat_mul]
    congr 1
    ring

/-- Flooring an `IsIIDSample` of `expMeasure γ` (`0 < γ`) yields an `IsIIDSample` of
`geometricMeasure (expFloorParam γ hγ)`. -/
theorem isIIDSample_floor_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {τ : ℕ → Ω → ℝ} {μ : Measure Ω} {γ : ℝ} (hγ : 0 < γ)
    (hτ : IsIIDSample τ (expMeasure γ) μ) :
    IsIIDSample (fun i ω ↦ ⌊τ i ω⌋₊) (geometricMeasure (expFloorParam γ hγ)) μ :=
  map_floor_expMeasure hγ ▸ hτ.comp_measurable measurable_natFloor

/-- Almost surely under `IsIIDSample τ (expMeasure γ) μ` (`0 < γ`), for every `1 ≤ n`,
`(sampleMax (fun i ω ↦ ⌊τ i ω⌋₊) n ω : ℝ) ≤ prefixSupMax τ n ω <
  (sampleMax (fun i ω ↦ ⌊τ i ω⌋₊) n ω : ℝ) + 1`. -/
theorem ae_prefixSupMax_eq_add_floor_bounds {Ω : Type*} [MeasurableSpace Ω]
    {τ : ℕ → Ω → ℝ} {μ : Measure Ω} {γ : ℝ} (hγ : 0 < γ)
    (hτ : IsIIDSample τ (expMeasure γ) μ) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n →
      (sampleMax (fun i ω' ↦ ⌊τ i ω'⌋₊) n ω : ℝ) ≤ prefixSupMax τ n ω ∧
        prefixSupMax τ n ω < (sampleMax (fun i ω' ↦ ⌊τ i ω'⌋₊) n ω : ℝ) + 1 := by
  have : IsProbabilityMeasure μ := hτ.isProbabilityMeasure_left
  have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
  have hae_nn : ∀ᵐ ω ∂μ, ∀ i : ℕ, 0 ≤ τ i ω := by
    rw [ae_all_iff]; intro i
    have h1 : (expMeasure γ) (Set.Ici 0) = 1 := by
      have hr := measureReal_Ici_expMeasure hγ le_rfl
      rw [mul_zero, neg_zero, Real.exp_zero] at hr
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, hr, ENNReal.ofReal_one]
    have h0 : (expMeasure γ) (Set.Iio 0) = 0 := by
      rw [show Set.Iio (0 : ℝ) = (Set.Ici (0 : ℝ))ᶜ by ext y; simp,
        prob_compl_eq_one_sub measurableSet_Ici, h1, tsub_self]
    rw [ae_iff]
    have hpre : {ω : Ω | ¬ 0 ≤ τ i ω} = τ i ⁻¹' Set.Iio 0 := by ext ω; simp
    rw [hpre, ← Measure.map_apply (hτ.measurable i) measurableSet_Iio, hτ.map_eq i, h0]
  filter_upwards [hae_nn] with ω hnn n hn1
  have hne : (Finset.range n).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hn1)
  refine ⟨?_, ?_⟩
  · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range n) hne (fun i ↦ ⌊τ i ω⌋₊)
    have hi₀_lt : i₀ < n := Finset.mem_range.mp hi₀
    have hmax' : sampleMax (fun i ω' ↦ ⌊τ i ω'⌋₊) n ω = ⌊τ i₀ ω⌋₊ := by
      rw [sampleMax_def]; exact hmax
    calc (sampleMax (fun i ω' ↦ ⌊τ i ω'⌋₊) n ω : ℝ)
        = (⌊τ i₀ ω⌋₊ : ℝ) := by rw [hmax']
      _ ≤ τ i₀ ω := Nat.floor_le (hnn i₀)
      _ ≤ prefixSupMax τ n ω := le_prefixSupMax τ hi₀_lt ω
  · rw [prefixSupMax_of_one_le τ hn1 ω, Finset.sup'_lt_iff hne]
    intro i hi
    have hle_max : (⌊τ i ω⌋₊ : ℝ) ≤ (sampleMax (fun j ω' ↦ ⌊τ j ω'⌋₊) n ω : ℝ) :=
      Nat.cast_le.mpr ((sampleMax_le_iff (ξ := fun j ω' ↦ ⌊τ j ω'⌋₊)).mp le_rfl i
        (Finset.mem_range.mp hi))
    linarith [Nat.lt_floor_add_one (τ i ω)]

/-- Continuous unit-interval recurrence for `IsIIDSample τ (expMeasure γ) μ` (`0 < γ`): for every
integer offset `m : ℤ`, `prefixSupMax τ n ω ∈ [⌊log n / γ⌋₊ + m, ⌊log n / γ⌋₊ + m + 1]` infinitely
often with probability `1`. -/
theorem remark4_exp_interval_hits {Ω : Type*} [MeasurableSpace Ω]
    {τ : ℕ → Ω → ℝ} {μ : Measure Ω} {γ : ℝ} (hγ : 0 < γ)
    (hτ : IsIIDSample τ (expMeasure γ) μ) (m : ℤ) :
    μ {ω : Ω | ∃ᶠ n : ℕ in atTop,
      prefixSupMax τ n ω ∈
        Set.Icc ((⌊Real.log (n : ℝ) / γ⌋₊ : ℝ) + (m : ℝ))
          ((⌊Real.log (n : ℝ) / γ⌋₊ : ℝ) + (m : ℝ) + 1)} = 1 := by
  have : IsProbabilityMeasure μ := hτ.isProbabilityMeasure_left
  let q : unitInterval := expFloorParam γ hγ
  have hq0 := expFloorParam_ne_zero hγ
  have hq1 := expFloorParam_ne_one hγ
  have hγ_eq : -Real.log (1 - (q : ℝ)) = γ := by
    rw [coe_expFloorParam hγ, sub_sub_cancel, Real.log_exp, neg_neg]
  have hhits := example3_geometric_hits hq0 hq1 (isIIDSample_floor_expMeasure hγ hτ) m
  have hbounds := ae_prefixSupMax_eq_add_floor_bounds hγ hτ
  rw [ae_iff] at hbounds
  have h1 : μ ({ω : Ω | ∃ᶠ n : ℕ in atTop,
        (sampleMax (fun i ω' ↦ ⌊τ i ω'⌋₊) n ω : ℤ) =
          (charLevel (geometricMeasure q) n : ℤ) + m} \
      {ω : Ω | ¬ ∀ n : ℕ, 1 ≤ n →
        (sampleMax (fun i ω' ↦ ⌊τ i ω'⌋₊) n ω : ℝ) ≤ prefixSupMax τ n ω ∧
          prefixSupMax τ n ω < (sampleMax (fun i ω' ↦ ⌊τ i ω'⌋₊) n ω : ℝ) + 1}) = 1 := by
    rw [measure_sdiff_null hbounds, hhits]
  refine le_antisymm prob_le_one (h1 ▸ measure_mono fun ω ⟨hfreq, hnot⟩ ↦ ?_)
  have hall : ∀ n : ℕ, 1 ≤ n →
      (sampleMax (fun i ω' ↦ ⌊τ i ω'⌋₊) n ω : ℝ) ≤ prefixSupMax τ n ω ∧
        prefixSupMax τ n ω < (sampleMax (fun i ω' ↦ ⌊τ i ω'⌋₊) n ω : ℝ) + 1 :=
    not_not.mp hnot
  refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨heq, hn1⟩ ↦ ?_
  obtain ⟨hlo, hhi⟩ := hall n hn1
  have hchar : charLevel (geometricMeasure q) n = ⌊Real.log (n : ℝ) / γ⌋₊ := by
    rw [charLevel_geometricMeasure hq0 hq1 hn1, hγ_eq]
  have hreal_eq : (sampleMax (fun i ω' ↦ ⌊τ i ω'⌋₊) n ω : ℝ) =
      (⌊Real.log (n : ℝ) / γ⌋₊ : ℝ) + (m : ℝ) := by
    have : (sampleMax (fun i ω' ↦ ⌊τ i ω'⌋₊) n ω : ℤ) =
        (⌊Real.log (n : ℝ) / γ⌋₊ : ℤ) + m := hchar ▸ heq
    exact_mod_cast this
  exact ⟨hreal_eq ▸ hlo, (hreal_eq ▸ hhi).le⟩

end Example3GeometricAndRemark4

end Papers.arxiv_2503_20487
