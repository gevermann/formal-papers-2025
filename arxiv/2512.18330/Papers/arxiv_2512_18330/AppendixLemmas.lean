module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tatiana Tatarenko and Lucas Wey Hacker, "Learning Generalized Nash Equilibria in Non-Monotone Games
with Quadratic Costs", arXiv:2512.18330 (v1), https://arxiv.org/abs/2512.18330. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Independence.InfinitePi

/-!
# Appendix Stochastic-Approximation Lemmas for Quadratic GNE Learning

This module formalizes the three stochastic-approximation appendix lemmas used in the convergence
and rate analysis of zero-order generalized Nash equilibrium learning in quadratic games
(`arXiv:2512.18330v1`), reusing the general `PaperLib.Probability.StochasticApproximation`
infrastructure:

1. **Robbins–Siegmund almost-sure convergence to zero**: multiplicative-growth and additive
   forms, together with an index-shifted form for inequalities holding for all `t ≥ t₀`.
2. **Chung's polynomial rate lemma**: signed big-O upper-bound form matching the paper's notation,
   standard `Asymptotics.IsBigO` form for nonnegative sequences, and 0-indexed shifted form.
3. **Martingale-difference series convergence and counterexample to the literal appendix
   statement**: an explicit counterexample on the infinite fair-coin space `ℕ → Bool` showing that
   finiteness of conditional second moments alone does not suffice for almost-sure convergence of
   `∑ t, a t * ζ t` when `∑ t, a t ^ 2 < ∞`, together with the sharp repaired Hilbert-space
   versions under either almost-sure conditional-variance summability or almost-sure uniform
   boundedness of conditional second moments.

## Main declarations

* `Papers.arxiv_2512_18330.robbinsSiegmund_bdd_and_tendsto_zero_of_mul_growth`,
  `Papers.arxiv_2512_18330.robbinsSiegmund_tendsto_zero`,
  `Papers.arxiv_2512_18330.robbinsSiegmund_tendsto_zero_of_ge`: Robbins–Siegmund almost-sure
  convergence to zero under multiplicative growth, additive perturbations, and delayed-onset
  recurrences.
* `Papers.arxiv_2512_18330.chung_bigO`, `Papers.arxiv_2512_18330.chung_isBigO_of_nonneg`,
  `Papers.arxiv_2512_18330.chung_isBigO_shift_one`: Chung's polynomial convergence-rate bounds.
* `Papers.arxiv_2512_18330.exists_counterexample_appendix_martingale_lemma`: counterexample on
  `ℕ → Bool` showing that finite conditional second moments and `∑ t, a t ^ 2 < ∞` do not imply
  almost-sure convergence of `∑ t, a t * ζ t`.
* `Papers.arxiv_2512_18330.martingaleSeries_ae_converges_of_ae_summable`,
  `Papers.arxiv_2512_18330.martingaleSeries_ae_converges_of_ae_bdd_condSecondMoment`: sharp
  repaired Hilbert-space martingale-difference series convergence theorems.

## Source correspondence

* Lemma 2 (Appendix A) in `arXiv:2512.18330v1`:
  `Papers.arxiv_2512_18330.robbinsSiegmund_tendsto_zero`,
  `Papers.arxiv_2512_18330.robbinsSiegmund_tendsto_zero_of_ge`,
  `Papers.arxiv_2512_18330.robbinsSiegmund_bdd_and_tendsto_zero_of_mul_growth`.
* Lemma 3 (Appendix B) in `arXiv:2512.18330v1`: `Papers.arxiv_2512_18330.chung_bigO`,
  `Papers.arxiv_2512_18330.chung_isBigO_of_nonneg`,
  `Papers.arxiv_2512_18330.chung_isBigO_shift_one`.
* Lemma 4 (Appendix C) in `arXiv:2512.18330v1`:
  `Papers.arxiv_2512_18330.exists_counterexample_appendix_martingale_lemma` (disproof of the
  literal statement), `Papers.arxiv_2512_18330.martingaleSeries_ae_converges_of_ae_summable`,
  `Papers.arxiv_2512_18330.martingaleSeries_ae_converges_of_ae_bdd_condSecondMoment` (repaired
  statements). See `README.md` (`## Formalization Notes`) for full details.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_18330

/-! ### Appendix A: Robbins–Siegmund convergence to zero -/

section RobbinsSiegmund

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ mΩ}

/-- Robbins–Siegmund almost-sure convergence to zero with multiplicative growth: if `V`, `β`, `a`,
and `c` are strongly adapted to `ℱ`, `V t` is `μ`-integrable and `V t, β t, a t, c t ≥ 0` a.e.,
`μ[V (t + 1) | ℱ t] ≤ (1 + β t) * V t - a t * V t + c t` a.e. for all `t`, and a.e.
`∑ t, β t < ∞`, `∑ t, c t < ∞`, and `∑ t, a t = ∞`, then `V t → 0` `μ`-almost everywhere. -/
theorem robbinsSiegmund_bdd_and_tendsto_zero_of_mul_growth
    {V β a c : ℕ → Ω → ℝ}
    (hV_adp : StronglyAdapted ℱ V) (hβ_adp : StronglyAdapted ℱ β)
    (ha_adp : StronglyAdapted ℱ a) (hc_adp : StronglyAdapted ℱ c)
    (hV_int : ∀ t, Integrable (V t) μ)
    (hV_nn : ∀ t, 0 ≤ᵐ[μ] V t) (hβ_nn : ∀ t, 0 ≤ᵐ[μ] β t)
    (ha_nn : ∀ t, 0 ≤ᵐ[μ] a t) (hc_nn : ∀ t, 0 ≤ᵐ[μ] c t)
    (hcond : ∀ t, μ[V (t + 1) | ℱ t] ≤ᵐ[μ]
      fun ω ↦ (1 + β t ω) * V t ω - a t ω * V t ω + c t ω)
    (hβ_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ β t ω))
    (hc_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ c t ω))
    (ha_ns : ∀ᵐ ω ∂μ, ¬ Summable (fun t ↦ a t ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ V t ω) atTop (𝓝 0) := by
  let D : ℕ → Ω → ℝ := fun t ω ↦ a t ω * V t ω
  have hD_adp : StronglyAdapted ℱ D := fun t ↦ (ha_adp t).mul (hV_adp t)
  have hD_nn : ∀ t, 0 ≤ᵐ[μ] D t := fun t ↦ by
    filter_upwards [ha_nn t, hV_nn t] with ω haω hVω
    exact mul_nonneg haω hVω
  have hasm : IsAlmostSupermartingale V β D c ℱ μ :=
    isAlmostSupermartingale_iff.mpr
      ⟨hV_adp, hβ_adp, hD_adp, hc_adp, hV_int, hV_nn, hβ_nn, hD_nn, hc_nn, hcond⟩
  obtain ⟨hD_sum, hV_lim⟩ := hasm.ae_summable_and_exists_tendsto hβ_sum hc_sum
  filter_upwards [hD_sum, hV_lim, ha_ns, ae_all_iff.mpr ha_nn] with ω hDω ⟨v, hv_nn, hv_lim⟩
    ha_nsω ha_nnω
  suffices hv0 : v = 0 by simpa only [hv0] using hv_lim
  by_contra hv_ne
  have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv_ne)
  have hev : ∀ᶠ t in atTop, v / 2 < V t ω :=
    hv_lim.eventually (lt_mem_nhds (half_lt_self hv_pos))
  obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
  have hD_shift : Summable (fun t ↦ D (t + N) ω) := (summable_nat_add_iff N).mpr hDω
  have ha_shift : Summable (fun t ↦ a (t + N) ω) := by
    refine Summable.of_nonneg_of_le (fun t ↦ ha_nnω (t + N)) (fun t ↦ ?_)
      (hD_shift.mul_left (2 / v))
    have ht_le : v / 2 ≤ V (t + N) ω := (hN (t + N) (Nat.le_add_left N t)).le
    have hmul : (v / 2) * a (t + N) ω ≤ a (t + N) ω * V (t + N) ω := by
      calc (v / 2) * a (t + N) ω
          = a (t + N) ω * (v / 2) := mul_comm _ _
        _ ≤ a (t + N) ω * V (t + N) ω := mul_le_mul_of_nonneg_left ht_le (ha_nnω (t + N))
    have h2v : 0 ≤ 2 / v := by positivity
    calc a (t + N) ω
        = (2 / v) * ((v / 2) * a (t + N) ω) := by field_simp [hv_pos.ne']
      _ ≤ (2 / v) * D (t + N) ω := mul_le_mul_of_nonneg_left hmul h2v
  exact ha_nsω ((summable_nat_add_iff N).mp ha_shift)

/-- Robbins–Siegmund almost-sure convergence to zero: if `V`, `a`, `b`, and `c` are strongly
adapted to `ℱ`, `V t` is `μ`-integrable and `V t, a t, b t, c t ≥ 0` a.e.,
`μ[V (t + 1) | ℱ t] ≤ (1 - a t) * V t + b t + c t` a.e. for all `t`, and a.e.
`∑ t, a t = ∞`, `∑ t, b t < ∞`, and `∑ t, c t < ∞`, then `V t → 0` `μ`-almost everywhere. -/
theorem robbinsSiegmund_tendsto_zero
    {V a b c : ℕ → Ω → ℝ}
    (hV_adp : StronglyAdapted ℱ V) (ha_adp : StronglyAdapted ℱ a)
    (hb_adp : StronglyAdapted ℱ b) (hc_adp : StronglyAdapted ℱ c)
    (hV_int : ∀ t, Integrable (V t) μ)
    (hV_nn : ∀ t, 0 ≤ᵐ[μ] V t) (ha_nn : ∀ t, 0 ≤ᵐ[μ] a t)
    (hb_nn : ∀ t, 0 ≤ᵐ[μ] b t) (hc_nn : ∀ t, 0 ≤ᵐ[μ] c t)
    (hcond : ∀ t, μ[V (t + 1) | ℱ t] ≤ᵐ[μ]
      fun ω ↦ (1 - a t ω) * V t ω + b t ω + c t ω)
    (ha_ns : ∀ᵐ ω ∂μ, ¬ Summable (fun t ↦ a t ω))
    (hb_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ b t ω))
    (hc_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ c t ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ V t ω) atTop (𝓝 0) := by
  refine robbinsSiegmund_bdd_and_tendsto_zero_of_mul_growth (β := 0)
    (c := fun t ω ↦ b t ω + c t ω)
    hV_adp (stronglyAdapted_zero ℝ ℱ) ha_adp (fun t ↦ (hb_adp t).add (hc_adp t))
    hV_int hV_nn (fun _ ↦ EventuallyLE.rfl) ha_nn
    (fun t ↦ by
      filter_upwards [hb_nn t, hc_nn t] with ω hbω hcω
      exact add_nonneg hbω hcω)
    (fun t ↦ by
      filter_upwards [hcond t] with ω hω
      simpa only [Pi.zero_apply, add_zero, one_mul, sub_mul, add_assoc] using hω)
    (ae_of_all _ fun _ ↦ summable_zero)
    (by filter_upwards [hb_sum, hc_sum] with ω hbω hcω using hbω.add hcω)
    ha_ns

/-- Index-shifted Robbins–Siegmund almost-sure convergence to zero: same conclusion as
`QuadraticGNE.robbinsSiegmund_tendsto_zero` when the conditional expectation inequality holds for
all `t ≥ t₀`. -/
theorem robbinsSiegmund_tendsto_zero_of_ge
    {V a b c : ℕ → Ω → ℝ} {t₀ : ℕ}
    (hV_adp : StronglyAdapted ℱ V) (ha_adp : StronglyAdapted ℱ a)
    (hb_adp : StronglyAdapted ℱ b) (hc_adp : StronglyAdapted ℱ c)
    (hV_int : ∀ t, Integrable (V t) μ)
    (hV_nn : ∀ t, 0 ≤ᵐ[μ] V t) (ha_nn : ∀ t, 0 ≤ᵐ[μ] a t)
    (hb_nn : ∀ t, 0 ≤ᵐ[μ] b t) (hc_nn : ∀ t, 0 ≤ᵐ[μ] c t)
    (hcond : ∀ t ≥ t₀, μ[V (t + 1) | ℱ t] ≤ᵐ[μ]
      fun ω ↦ (1 - a t ω) * V t ω + b t ω + c t ω)
    (ha_ns : ∀ᵐ ω ∂μ, ¬ Summable (fun t ↦ a t ω))
    (hb_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ b t ω))
    (hc_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ c t ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ V t ω) atTop (𝓝 0) := by
  let ℱ' : Filtration ℕ mΩ :=
    { seq := fun k ↦ ℱ (t₀ + k)
      mono' := fun _ _ hij ↦ ℱ.mono (Nat.add_le_add_left hij t₀)
      le' := fun k ↦ ℱ.le (t₀ + k) }
  have hshift : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ V (t₀ + k) ω) atTop (𝓝 0) :=
    robbinsSiegmund_tendsto_zero (ℱ := ℱ')
      (V := fun k ↦ V (t₀ + k)) (a := fun k ↦ a (t₀ + k))
      (b := fun k ↦ b (t₀ + k)) (c := fun k ↦ c (t₀ + k))
      (fun k ↦ hV_adp (t₀ + k)) (fun k ↦ ha_adp (t₀ + k))
      (fun k ↦ hb_adp (t₀ + k)) (fun k ↦ hc_adp (t₀ + k))
      (fun k ↦ hV_int (t₀ + k)) (fun k ↦ hV_nn (t₀ + k))
      (fun k ↦ ha_nn (t₀ + k)) (fun k ↦ hb_nn (t₀ + k))
      (fun k ↦ hc_nn (t₀ + k))
      (fun k ↦ by
        have hk : t₀ + (k + 1) = (t₀ + k) + 1 := Nat.add_assoc t₀ k 1 |>.symm
        rw [hk]
        exact hcond (t₀ + k) (Nat.le_add_right t₀ k))
      (by
        filter_upwards [ha_ns] with ω hω hs
        exact hω ((summable_nat_add_iff t₀).mp
          (hs.congr fun k ↦ by rw [Nat.add_comm])))
      (by
        filter_upwards [hb_sum] with ω hω
        exact ((summable_nat_add_iff t₀).mpr hω).congr fun k ↦ by rw [Nat.add_comm])
      (by
        filter_upwards [hc_sum] with ω hω
        exact ((summable_nat_add_iff t₀).mpr hω).congr fun k ↦ by rw [Nat.add_comm])
  filter_upwards [hshift] with ω hω
  exact (tendsto_add_atTop_iff_nat t₀).mp (hω.congr fun k ↦ by rw [Nat.add_comm])

end RobbinsSiegmund

/-! ### Appendix B: Chung's polynomial rate lemma -/

section Chung

/-- Chung's rate lemma in one-sided big-O form: if a real sequence `u` satisfies
`u (t + 1) ≤ (1 - c / t) * u t + d / t ^ (p + 1)` for all `t ≥ n₀` with `1 ≤ t`, where `0 < p < c`
and `0 < d`, then there exist `C > 0` and `t₀ : ℕ` such that `u t ≤ C / t ^ p` for all
`t ≥ t₀`. -/
theorem chung_bigO {u : ℕ → ℝ} {c d p : ℝ} {n₀ : ℕ}
    (hc : 0 < c) (hd : 0 < d) (hp : 0 < p) (hpc : p < c)
    (hrec : ∀ t ≥ n₀, 1 ≤ t → u (t + 1) ≤ (1 - c / (t : ℝ)) * u t + d / (t : ℝ) ^ (p + 1)) :
    ∃ C > 0, ∃ t₀ : ℕ, ∀ t ≥ t₀, u t ≤ C / (t : ℝ) ^ p := by
  let w : ℕ → ℝ := fun t ↦ max (u t) 0
  let v : ℕ → ℝ := fun k ↦ w (k + 1)
  let N : ℕ := max n₀ (Nat.ceil c)
  have hv_nn : ∀ k, 0 ≤ v k := fun _ ↦ le_max_right _ _
  have hv_rec : ∀ k ≥ N,
      v (k + 1) ≤ (1 - c / ((k : ℝ) + 1)) * v k + d / ((k : ℝ) + 1) ^ (1 + p) := by
    intro k hk
    have hk1_ge_n0 : k + 1 ≥ n₀ := (le_max_left _ _).trans (hk.trans (Nat.le_succ k))
    have hk1_ge_1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hc_le : c ≤ (k : ℝ) + 1 := by
      have hceil : c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
      have hN_le : Nat.ceil c ≤ k := (le_max_right _ _).trans hk
      have hcast : (Nat.ceil c : ℝ) ≤ (k : ℝ) := by exact_mod_cast hN_le
      linarith
    have h1mc_nn : 0 ≤ 1 - c / ((k : ℝ) + 1) :=
      sub_nonneg.mpr ((div_le_one hk1_pos).mpr hc_le)
    have hrec_k : u (k + 1 + 1) ≤
        (1 - c / ((k : ℝ) + 1)) * u (k + 1) + d / ((k : ℝ) + 1) ^ (1 + p) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_comm p 1] using hrec (k + 1) hk1_ge_n0 hk1_ge_1
    have hu_le : u (k + 1 + 1) ≤
        (1 - c / ((k : ℝ) + 1)) * v k + d / ((k : ℝ) + 1) ^ (1 + p) := by
      have hmul : (1 - c / ((k : ℝ) + 1)) * u (k + 1) ≤ (1 - c / ((k : ℝ) + 1)) * v k :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) h1mc_nn
      linarith
    have h0_le : 0 ≤ (1 - c / ((k : ℝ) + 1)) * v k + d / ((k : ℝ) + 1) ^ (1 + p) :=
      add_nonneg (mul_nonneg h1mc_nn (hv_nn k))
        (div_nonneg hd.le (Real.rpow_nonneg hk1_pos.le (1 + p)))
    exact max_le hu_le h0_le
  obtain ⟨M, hM_nn, hM⟩ := chung_rate_harmonic_bigO hv_nn one_pos hp hpc hd.le hv_rec
  refine ⟨M + c, add_pos_of_nonneg_of_pos hM_nn hc, 1, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have ht_rpow_pos : 0 < (t : ℝ) ^ p := Real.rpow_pos_of_pos ht_pos p
  rw [le_div_iff₀ ht_rpow_pos]
  have hcast : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
    have : t - 1 + 1 = t := Nat.sub_add_cancel ht
    exact_mod_cast this
  have hbound : (t : ℝ) ^ p * u t ≤ M := by
    calc (t : ℝ) ^ p * u t
        ≤ (t : ℝ) ^ p * w t := mul_le_mul_of_nonneg_left (le_max_left _ _) ht_rpow_pos.le
      _ = (((t - 1 : ℕ) : ℝ) + 1) ^ p * v (t - 1) := by
          simp only [v, hcast, Nat.sub_add_cancel ht]
      _ ≤ M := hM (t - 1)
  linarith [hc, mul_comm (u t) ((t : ℝ) ^ p)]

/-- `Asymptotics.IsBigO` form of Chung's rate lemma for nonnegative real sequences: under the
hypotheses of `QuadraticGNE.chung_bigO` together with `∀ t, 0 ≤ u t`, one has
`u =O[atTop] (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ) ^ p)`. -/
theorem chung_isBigO_of_nonneg {u : ℕ → ℝ} (hu : ∀ t, 0 ≤ u t) {c d p : ℝ} {n₀ : ℕ}
    (hc : 0 < c) (hd : 0 < d) (hp : 0 < p) (hpc : p < c)
    (hrec : ∀ t ≥ n₀, 1 ≤ t → u (t + 1) ≤ (1 - c / (t : ℝ)) * u t + d / (t : ℝ) ^ (p + 1)) :
    Asymptotics.IsBigO atTop u (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ) ^ p) := by
  obtain ⟨C, _, t₀, ht₀⟩ := chung_bigO hc hd hp hpc hrec
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max t₀ 1)] with t ht
  have ht₀' : t₀ ≤ t := (le_max_left _ _).trans ht
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hrpow_nn : 0 ≤ (1 : ℝ) / (t : ℝ) ^ p :=
    div_nonneg zero_le_one (Real.rpow_nonneg ht_pos.le p)
  rw [Real.norm_of_nonneg (hu t), Real.norm_of_nonneg hrpow_nn, mul_one_div]
  exact ht₀ t ht₀'

/-- 0-indexed Chung rate lemma: if `0 ≤ u t` and
`u (t + 1) ≤ (1 - c / (t + 1)) * u t + d / (t + 1) ^ (p + 1)` for all `t ≥ n₀`, with `0 < p < c`
and `0 < d`, then `u =O[atTop] (fun t ↦ 1 / (t + 1) ^ p)` and
`u =O[atTop] (fun t ↦ 1 / t ^ p)`. -/
theorem chung_isBigO_shift_one {u : ℕ → ℝ} (hu : ∀ t, 0 ≤ u t) {c d p : ℝ} {n₀ : ℕ}
    (hc : 0 < c) (hd : 0 < d) (hp : 0 < p) (hpc : p < c)
    (hrec : ∀ t ≥ n₀,
      u (t + 1) ≤ (1 - c / ((t : ℝ) + 1)) * u t + d / ((t : ℝ) + 1) ^ (p + 1)) :
    Asymptotics.IsBigO atTop u (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 1) ^ p) ∧
      Asymptotics.IsBigO atTop u (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ) ^ p) := by
  have hrec' : ∀ t ≥ n₀,
      u (t + 1) ≤ (1 - c / ((t : ℝ) + 1)) * u t + d / ((t : ℝ) + 1) ^ (1 + p) :=
    fun t ht ↦ by simpa only [add_comm 1 p] using hrec t ht
  obtain ⟨M, hM_nn, hM⟩ := chung_rate_harmonic_bigO hu one_pos hp hpc hd.le hrec'
  have hC_pos : 0 < M + c := add_pos_of_nonneg_of_pos hM_nn hc
  refine ⟨Asymptotics.IsBigO.of_bound (M + c) (Eventually.of_forall fun t ↦ ?_),
    Asymptotics.IsBigO.of_bound (M + c) ?_⟩
  · have hbase_pos : 0 < (t : ℝ) + 1 := by positivity
    have hrpow_pos : 0 < ((t : ℝ) + 1) ^ p := Real.rpow_pos_of_pos hbase_pos p
    rw [Real.norm_of_nonneg (hu t), Real.norm_of_nonneg (div_nonneg zero_le_one hrpow_pos.le),
      mul_one_div, le_div_iff₀ hrpow_pos, mul_comm]
    linarith [hM t, hC_pos]
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have ht_rpow_pos : 0 < (t : ℝ) ^ p := Real.rpow_pos_of_pos ht_pos p
    have ht1_rpow_pos : 0 < ((t : ℝ) + 1) ^ p := Real.rpow_pos_of_pos (by positivity) p
    rw [Real.norm_of_nonneg (hu t), Real.norm_of_nonneg (div_nonneg zero_le_one ht_rpow_pos.le),
      mul_one_div]
    calc u t
        ≤ (M + c) / ((t : ℝ) + 1) ^ p := by
          rw [le_div_iff₀ ht1_rpow_pos, mul_comm]
          linarith [hM t, hC_pos]
      _ ≤ (M + c) / (t : ℝ) ^ p :=
          div_le_div_of_nonneg_left hC_pos.le ht_rpow_pos
            (Real.rpow_le_rpow ht_pos.le (by linarith) hp.le)

end Chung

/-! ### Appendix C: Martingale-difference series convergence and counterexample -/

section MartingaleCounterexample

private noncomputable def fairBitMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private instance instIsProbabilityMeasureFairBitMeasure : IsProbabilityMeasure fairBitMeasure where
  measure_univ := by
    simp only [fairBitMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_fairBitMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairBitMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [fairBitMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private noncomputable def fairCoinSeqMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ fairBitMeasure)

private instance instIsProbabilityMeasureFairCoinSeqMeasure :
    IsProbabilityMeasure fairCoinSeqMeasure := by
  dsimp only [fairCoinSeqMeasure]
  infer_instance

private def fairCoinSeqFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq t := ⨆ (k : ℕ) (_ : k < t), MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance
  mono' _ _ hij := iSup₂_le fun k hk ↦ le_iSup₂_of_le k (lt_of_lt_of_le hk hij) le_rfl
  le' _ := iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le

private def counterexampleDiff (t : ℕ) (ω : ℕ → Bool) : ℝ :=
  ((t : ℝ) + 1) * (if ω t then (1 : ℝ) else -1)

private noncomputable def counterexampleStep (t : ℕ) : ℝ :=
  1 / ((t : ℝ) + 1)

private lemma stronglyMeasurable_counterexampleDiff (t : ℕ) :
    StronglyMeasurable[fairCoinSeqFiltration (t + 1)] (counterexampleDiff t) := by
  let g : Bool → ℝ := fun b ↦ ((t : ℝ) + 1) * (if b then (1 : ℝ) else -1)
  have hg : Measurable g := Measurable.of_discrete
  have hle : MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω t) inferInstance ≤
      fairCoinSeqFiltration (t + 1) :=
    le_iSup₂_of_le t (Nat.lt_succ_self t) le_rfl
  have heval : Measurable[fairCoinSeqFiltration (t + 1)] (fun ω : ℕ → Bool ↦ ω t) :=
    (comap_measurable (fun ω : ℕ → Bool ↦ ω t)).mono hle le_rfl
  exact (hg.comp heval).stronglyMeasurable

private lemma memLp_two_counterexampleDiff (t : ℕ) :
    MemLp (counterexampleDiff t) 2 fairCoinSeqMeasure := by
  have hsm : StronglyMeasurable (counterexampleDiff t) :=
    (stronglyMeasurable_counterexampleDiff t).mono (fairCoinSeqFiltration.le (t + 1))
  refine MemLp.of_bound hsm.aestronglyMeasurable ((t : ℝ) + 1) (ae_of_all _ fun ω ↦ ?_)
  have hpos : (0 : ℝ) ≤ (t : ℝ) + 1 := by positivity
  rw [Real.norm_eq_abs]
  dsimp only [counterexampleDiff]
  rw [abs_mul, abs_of_nonneg hpos]
  cases ω t <;> norm_num

private lemma indep_counterexampleDiff_filtration (t : ℕ) :
    Indep (MeasurableSpace.comap (counterexampleDiff t) inferInstance)
      (fairCoinSeqFiltration t) fairCoinSeqMeasure := by
  let S : Set ℕ := {k : ℕ | k < t}
  let T : Set ℕ := {t}
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_singleton_right]
    exact Nat.lt_irrefl t
  have hind : Indep
      (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ S.domRestrict ω) MeasurableSpace.pi)
      (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ T.domRestrict ω) MeasurableSpace.pi)
      fairCoinSeqMeasure :=
    TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ fairBitMeasure) hdisj
  have hle_left : MeasurableSpace.comap (counterexampleDiff t) inferInstance ≤
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ T.domRestrict ω) MeasurableSpace.pi := by
    let idx : T := ⟨t, Set.mem_singleton t⟩
    let ψ : (T → Bool) → ℝ := fun f ↦ ((t : ℝ) + 1) * (if f idx then (1 : ℝ) else -1)
    have hψ : Measurable ψ :=
      (Measurable.of_discrete (f := fun b : Bool ↦ ((t : ℝ) + 1) *
        (if b then (1 : ℝ) else -1))).comp (measurable_pi_apply idx)
    have hcomp : counterexampleDiff t = ψ ∘ (fun ω : ℕ → Bool ↦ T.domRestrict ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hψ.comap_le
  have hle_right : fairCoinSeqFiltration t ≤
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ S.domRestrict ω) MeasurableSpace.pi := by
    refine iSup₂_le fun k hk ↦ ?_
    let idx : S := ⟨k, hk⟩
    have hcomp : (fun ω : ℕ → Bool ↦ ω k) =
        (fun f : S → Bool ↦ f idx) ∘ (fun ω : ℕ → Bool ↦ S.domRestrict ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply idx).comap_le
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind.symm hle_right) hle_left

private lemma isMartingaleDifference_counterexampleDiff :
    IsMartingaleDifference counterexampleDiff fairCoinSeqFiltration fairCoinSeqMeasure := by
  refine isMartingaleDifference_iff.mpr ⟨stronglyMeasurable_counterexampleDiff,
    fun t ↦ (memLp_two_counterexampleDiff t).integrable one_le_two, fun t ↦ ?_⟩
  have hsm_amb : StronglyMeasurable (counterexampleDiff t) :=
    (stronglyMeasurable_counterexampleDiff t).mono (fairCoinSeqFiltration.le (t + 1))
  have hsm_comap : StronglyMeasurable[MeasurableSpace.comap (counterexampleDiff t) inferInstance]
      (counterexampleDiff t) :=
    Measurable.stronglyMeasurable (comap_measurable (counterexampleDiff t))
  have hce :
      fairCoinSeqMeasure[counterexampleDiff t | fairCoinSeqFiltration t] =ᵐ[fairCoinSeqMeasure]
        fun _ ↦ ∫ ω, counterexampleDiff t ω ∂fairCoinSeqMeasure :=
    condExp_indep_eq hsm_amb.measurable.comap_le (fairCoinSeqFiltration.le t) hsm_comap
      (indep_counterexampleDiff_filtration t)
  have hint0 : ∫ ω, counterexampleDiff t ω ∂fairCoinSeqMeasure = 0 := by
    have hmp : MeasurePreserving (Function.eval t) fairCoinSeqMeasure fairBitMeasure :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ fairBitMeasure) t
    let g : Bool → ℝ := fun b ↦ ((t : ℝ) + 1) * (if b then (1 : ℝ) else -1)
    have hg : Measurable g := Measurable.of_discrete
    have hcomp : ∫ ω, g (ω t) ∂fairCoinSeqMeasure = ∫ b, g b ∂fairBitMeasure := by
      have hmap := integral_map (μ := fairCoinSeqMeasure) hmp.measurable.aemeasurable
        hg.stronglyMeasurable.aestronglyMeasurable
      rw [hmp.map_eq] at hmap
      exact hmap.symm
    change ∫ ω, g (ω t) ∂fairCoinSeqMeasure = 0
    rw [hcomp, integral_fairBitMeasure]
    dsimp only [g]
    norm_num
    ring
  filter_upwards [hce] with ω hω
  rw [hω, hint0]
  rfl

/-- Counterexample showing that finiteness of conditional second moments alone is insufficient in
the martingale-difference series convergence lemma: on the infinite fair-coin probability space
`ℕ → Bool` with its canonical coordinate filtration `ℱ`, there exist a square-integrable
martingale-difference sequence `ζ` with deterministic finite conditional second moments
`μ[(ζ t)^2 | ℱ t] = (t + 1)^2` and a square-summable step-size sequence `a` with `∑ t, a t ^ 2 < ∞`
such that the partial sums `∑ t < N, a t * ζ t ω` diverge for every sample path `ω`. -/
theorem exists_counterexample_appendix_martingale_lemma :
    ∃ (μ : Measure (ℕ → Bool)) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (ζ : ℕ → (ℕ → Bool) → ℝ) (a : ℕ → ℝ),
      IsProbabilityMeasure μ ∧
      IsMartingaleDifference ζ ℱ μ ∧
      (∀ t, MemLp (ζ t) 2 μ) ∧
      (∀ t, μ[fun ω ↦ (ζ t ω) ^ 2 | ℱ t] =ᵐ[μ] fun _ ↦ ((t : ℝ) + 1) ^ 2) ∧
      Summable (fun t ↦ a t ^ 2) ∧
      ∀ ω, ¬ ∃ s : ℝ, Tendsto (fun N ↦ ∑ t ∈ Finset.range N, a t * ζ t ω) atTop (𝓝 s) := by
  refine ⟨fairCoinSeqMeasure, fairCoinSeqFiltration, counterexampleDiff, counterexampleStep,
    instIsProbabilityMeasureFairCoinSeqMeasure, isMartingaleDifference_counterexampleDiff,
    memLp_two_counterexampleDiff, fun t ↦ ?_, ?_, fun ω ⟨s, hs⟩ ↦ ?_⟩
  · have hsq : (fun ω : ℕ → Bool ↦ (counterexampleDiff t ω) ^ 2) =
        fun _ ↦ ((t : ℝ) + 1) ^ 2 := by
      ext ω
      dsimp only [counterexampleDiff]
      rw [mul_pow]
      cases ω t <;> norm_num
    rw [hsq, condExp_const (fairCoinSeqFiltration.le t)]
  · exact isRobbinsMonroStepSize_one_div_succ.summable_sq
  · have hdiff : Tendsto (fun N ↦ (∑ t ∈ Finset.range (N + 1),
        counterexampleStep t * counterexampleDiff t ω) -
        ∑ t ∈ Finset.range N, counterexampleStep t * counterexampleDiff t ω) atTop (𝓝 (s - s)) :=
      (hs.comp (tendsto_add_atTop_nat 1)).sub hs
    rw [sub_self] at hdiff
    have hterm : Tendsto (fun N ↦ counterexampleStep N * counterexampleDiff N ω) atTop (𝓝 0) :=
      hdiff.congr fun N ↦ by rw [Finset.sum_range_succ, add_sub_cancel_left]
    have habs : Tendsto (fun N ↦ |counterexampleStep N * counterexampleDiff N ω|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hterm.abs
    have hone : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
      refine habs.congr fun N ↦ ?_
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      dsimp only [counterexampleStep, counterexampleDiff]
      rw [one_div, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      cases ω N <;> norm_num
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hone
    norm_num at h10

end MartingaleCounterexample

/-! ### Appendix C (repaired): Hilbert-space martingale-difference series convergence -/

section MartingaleConvergence

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Sharp Hilbert-space martingale-difference series convergence under almost-sure conditional
variance summability: if `ζ` is an `L^2` martingale-difference sequence in a complete real inner
product space `E` and `∑ t, a t ^ 2 * μ[‖ζ t‖ ^ 2 | ℱ t] ω < ∞` for `μ`-almost every `ω`, then
the partial sums `∑ t ∈ Finset.range N, a t • ζ t ω` converge in `E` for `μ`-almost every `ω`. -/
theorem martingaleSeries_ae_converges_of_ae_summable
    {ζ : ℕ → Ω → E} (hd : IsMartingaleDifference ζ ℱ μ) (hd_L2 : ∀ t, MemLp (ζ t) 2 μ)
    {a : ℕ → ℝ}
    (hsum : ∀ᵐ ω ∂μ, Summable (fun t ↦ a t ^ 2 * μ[fun ω' ↦ ‖ζ t ω'‖ ^ 2 | ℱ t] ω)) :
    ∀ᵐ ω ∂μ, ∃ s : E, Tendsto (fun N ↦ ∑ t ∈ Finset.range N, a t • ζ t ω) atTop (𝓝 s) := by
  filter_upwards [hd.ae_exists_tendsto_deterministic_weightedNoiseSum_on_event hd_L2 a, hsum]
    with ω hω hsumω
  simpa only [weightedNoiseSum_def] using hω hsumω

/-- Uniform-bound specialization of Hilbert-space martingale-difference series convergence: if `ζ`
is an `L^2` martingale-difference sequence in a complete real inner product space `E`,
`∑ t, a t ^ 2 < ∞`, and the conditional second moments `μ[‖ζ t‖ ^ 2 | ℱ t]` are almost surely
uniformly bounded in `t`, then the partial sums `∑ t ∈ Finset.range N, a t • ζ t ω` converge in `E`
for `μ`-almost every `ω`. -/
theorem martingaleSeries_ae_converges_of_ae_bdd_condSecondMoment
    {ζ : ℕ → Ω → E} (hd : IsMartingaleDifference ζ ℱ μ) (hd_L2 : ∀ t, MemLp (ζ t) 2 μ)
    {a : ℕ → ℝ} (ha_sq : Summable (fun t ↦ a t ^ 2))
    (hbdd : ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ t, μ[fun ω' ↦ ‖ζ t ω'‖ ^ 2 | ℱ t] ω ≤ M) :
    ∀ᵐ ω ∂μ, ∃ s : E, Tendsto (fun N ↦ ∑ t ∈ Finset.range N, a t • ζ t ω) atTop (𝓝 s) := by
  refine martingaleSeries_ae_converges_of_ae_summable hd hd_L2 ?_
  have hnn : ∀ t, 0 ≤ᵐ[μ] μ[fun ω' ↦ ‖ζ t ω'‖ ^ 2 | ℱ t] := fun t ↦
    condExp_nonneg (ae_of_all _ fun ω' ↦ sq_nonneg ‖ζ t ω'‖)
  filter_upwards [hbdd, ae_all_iff.mpr hnn] with ω ⟨M, hM⟩ hnnω
  refine Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (sq_nonneg (a t)) (hnnω t))
    (fun t ↦ ?_)
    (ha_sq.mul_left M)
  calc a t ^ 2 * μ[fun ω' ↦ ‖ζ t ω'‖ ^ 2 | ℱ t] ω
      ≤ a t ^ 2 * M := mul_le_mul_of_nonneg_left (hM t) (sq_nonneg (a t))
    _ = M * a t ^ 2 := mul_comm _ _

end MartingaleConvergence

end Papers.arxiv_2512_18330
