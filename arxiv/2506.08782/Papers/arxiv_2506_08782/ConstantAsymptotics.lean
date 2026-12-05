module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Volkov, Magnus Wiktorsson, "First
   to reach $n$ game", arXiv:2506.08782 (v4), https://arxiv.org/abs/2506.08782v4. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08782.ConstantTailBounds
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import PaperLib.Combinatorics.Enumerative.CentralBinomialAsymptotics
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Asymptotic Normality and Winning Profit for the Constant-Probability Model

This module formalizes Theorem `T2`(b), Remark `rem3`, and Remark `rem5` from Sections 2.2 and 5 of
Volkov and Wiktorsson, *First to reach $n$ game* (`arXiv:2506.08782v4`).

## Main declarations

- `Papers.arxiv_2506_08782.two_scale_nb_half_concentration`: two-scale Chernoff remainder estimate
  $2 \exp(-n^{2/15} / 8) + 2 \exp(-n^{1/3} / 8)$ used in the $p = 1/2$ proof of Theorem `T2`(b).
- `Papers.arxiv_2506_08782.tendstoInDistribution_netProfit_std`: Theorem `T2`(b) — asymptotic
  normality $(p Z_{n,p} - \mu n) / \sqrt{nq} \xrightarrow{d} \mathcal{N}(0, 1)$ for
  $p \in [1/2, 1)$.
- `Papers.arxiv_2506_08782.tendsto_constRoundMeasure_netProfit_div_n` and
  `Papers.arxiv_2506_08782.tendsto_constRoundMeasure_netProfit_div_n_mem_Ioo`: Remark `rem3` —
  convergence in probability $Z_{n,p} / n \to (2p - 1) / \max(p, 1 - p)$ for $p \in [1/2, 1)$ and
  across all $p \in (0, 1)$ by player-swap symmetry.
- `Papers.arxiv_2506_08782.expected_abs_netProfit_half_eq`,
  `Papers.arxiv_2506_08782.tendsto_expected_abs_netProfit_half_div_sqrt`,
  `Papers.arxiv_2506_08782.isEquivalent_expected_abs_netProfit_half`, and
  `Papers.arxiv_2506_08782.isBigO_expected_abs_netProfit_half_sub`: Remark `rem5` — exact
  formula, asymptotic equivalence $\mathbb{E}|Z_{n,1/2}| \sim 2\sqrt{n/\pi}$, and explicit
  $O(n^{-1/2})$ remainder estimate.
- `Papers.arxiv_2506_08782.exists_nondegenerate_constantAsymptotics_witness`: non-vacuity
  witness for the positive drift limit $(2p - 1) / \max(p, 1 - p) > 0$.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2506_08782

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics ENNReal NNReal Topology

/-! ### Theorem `T2`(b) and Remarks `rem3`, `rem5` -/

section CentralLimitAndRemarks

private lemma charFun_nb_map_sub_div {r p : ℝ} (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (a b t : ℝ) :
    charFun
        (((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)).map
          (fun x : ℝ ↦ (x - b) / a)) t =
      charFun ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ))
          (t / a) *
        Complex.exp (-((t / a * b : ℝ) : ℂ) * Complex.I) := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure r p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp0 hp1
  have : IsProbabilityMeasure
      ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_from_top.aemeasurable).mpr hprob
  rw [MeasureTheory.charFun_apply_real,
    MeasureTheory.integral_map (by fun_prop) (by fun_prop),
    MeasureTheory.charFun_apply_real]
  have hfun :
      (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (((x - b) / a : ℝ) : ℂ) * Complex.I)) =
        fun x : ℝ ↦
          Complex.exp (((t / a : ℝ) : ℂ) * (x : ℂ) * Complex.I) *
            Complex.exp (-((t / a * b : ℝ) : ℂ) * Complex.I) := by
    ext x
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfun, integral_mul_const]

private lemma tendstoInDistribution_negativeBinomialMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    [∀ n : ℕ, IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p)] :
    TendstoInDistribution
      (fun (n : ℕ) (k : ℕ) ↦
        ((k : ℝ) - (n : ℝ) * (1 - p) / p) / Real.sqrt ((n : ℝ) * (1 - p) / p ^ 2))
      atTop (id : ℝ → ℝ) (fun n ↦ TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p)
      (ProbabilityTheory.gaussianReal 0 1) := by
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hp_le : p ≤ 1 := hp1.le
  let m : ℝ := (1 - p) / p
  let σ : ℝ := Real.sqrt ((1 - p) / p ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (div_pos hq_pos (sq_pos_of_pos hp0))
  have hσ_sq : σ ^ 2 = (1 - p) / p ^ 2 := Real.sq_sqrt (div_nonneg hq_pos.le (sq_nonneg p))
  let μ₁ : Measure ℝ :=
    (TauCeti.Probability.negativeBinomialMeasure 1 p).map (Nat.cast : ℕ → ℝ)
  have hprob1 : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure 1 p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure zero_le_one hp0 hp_le
  have : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff measurable_from_top.aemeasurable).mpr hprob1
  let X₀ : ℝ → ℝ := fun x ↦ (x - m) / σ
  have hint_id : Integrable (fun x : ℝ ↦ x) μ₁ :=
    memLp_one_iff_integrable.mp
      (TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 1)
  have hmean_id : ∫ x, x ∂μ₁ = m := by
    simpa [μ₁, m] using
      TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure zero_le_one hp0 hp_le
  have hmean : μ₁[X₀] = 0 := by
    change ∫ x, (x - m) / σ ∂μ₁ = 0
    rw [integral_div, integral_sub hint_id (integrable_const m), integral_const, smul_eq_mul,
      probReal_univ, one_mul, hmean_id, sub_self, zero_div]
  have hsq : μ₁[X₀ ^ 2] = 1 := by
    have hvar : Var[id; μ₁] = (1 - p) / p ^ 2 := by
      simpa [μ₁] using
        TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure zero_le_one hp0 hp_le
    rw [ProbabilityTheory.variance_eq_integral aemeasurable_id] at hvar
    have hint_sq : ∫ x, (x - m) ^ 2 ∂μ₁ = σ ^ 2 := by
      simpa [hmean_id, hσ_sq] using hvar
    change ∫ x, ((x - m) / σ) ^ 2 ∂μ₁ = 1
    simp only [div_pow, integral_div, hint_sq, div_self (pow_ne_zero 2 hσ_pos.ne')]
  let S : ℕ → ℕ → ℝ := fun n k ↦
    ((k : ℝ) - (n : ℝ) * (1 - p) / p) / Real.sqrt ((n : ℝ) * (1 - p) / p ^ 2)
  refine MeasureTheory.TendstoInDistribution.of_tendsto_charFun
    (fun _ ↦ measurable_from_top.aemeasurable) aemeasurable_id fun t ↦ ?_
  have hgauss :
      charFun ((ProbabilityTheory.gaussianReal 0 1).map (id : ℝ → ℝ)) t =
        Complex.exp (-(t : ℂ) ^ 2 / 2) := by
    rw [Measure.map_id, ProbabilityTheory.charFun_gaussianReal]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul]
    ring
  rw [hgauss]
  have hclt := ProbabilityTheory.tendsto_charFun_inv_sqrt_mul_pow
    (P := μ₁) (X := X₀) (by fun_prop) hmean hsq t
  refine hclt.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hS_eq :
      (TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p).map (S n) =
        ((TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p).map (Nat.cast : ℕ → ℝ)).map
          (fun x : ℝ ↦ (x - (n : ℝ) * m) / (Real.sqrt (n : ℝ) * σ)) := by
    rw [Measure.map_map (by fun_prop) measurable_from_top]
    congr 1
    ext k
    simp only [Function.comp_apply, S, m, σ]
    have hsqrt : Real.sqrt ((n : ℝ) * (1 - p) / p ^ 2) =
        Real.sqrt (n : ℝ) * Real.sqrt ((1 - p) / p ^ 2) := by
      rw [mul_div_assoc, Real.sqrt_mul hn_pos.le]
    rw [hsqrt, mul_div_assoc]
  rw [hS_eq, charFun_nb_map_sub_div (Nat.cast_nonneg n) hp0 hp_le,
    show (μ₁.map X₀) = μ₁.map (fun x : ℝ ↦ (x - m) / σ) from rfl,
    charFun_nb_map_sub_div zero_le_one hp0 hp_le]
  let z : ℝ := (Real.sqrt (n : ℝ))⁻¹ * t / σ
  have hz_eq : t / (Real.sqrt (n : ℝ) * σ) = z := by
    dsimp [z]
    ring
  have hexp :
      Complex.exp (-((n : ℝ) * (z * m) : ℝ) * Complex.I) =
        (Complex.exp (-(z * m : ℝ) * Complex.I)) ^ n := by
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hz_eq,
    show z * ((n : ℝ) * m) = (n : ℝ) * (z * m) by ring,
    TauCeti.Probability.charFun_map_cast_negativeBinomialMeasure
      (Nat.cast_nonneg n) hp0 hp_le z,
    TauCeti.Probability.charFun_map_cast_negativeBinomialMeasure zero_le_one hp0 hp_le z]
  simp only [Complex.ofReal_natCast, Complex.cpow_natCast, Complex.ofReal_one, Complex.cpow_one]
  rw [hexp, ← mul_pow]

private lemma tendsto_measureReal_ge_of_tendstoInDistribution
    {μ : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (μ n)] {S : ℕ → ℕ → ℝ}
    (hS : TendstoInDistribution S atTop (id : ℝ → ℝ) μ (ProbabilityTheory.gaussianReal 0 1))
    (x : ℝ) :
    Tendsto (fun n ↦ (μ n).real {k : ℕ | -x ≤ S n k}) atTop
      (𝓝 (cdf (ProbabilityTheory.gaussianReal 0 1) x)) := by
  have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have : NullSingletonClass ((ProbabilityTheory.gaussianReal 0 1).map (id : ℝ → ℝ)) := by
    rw [Measure.map_id]; exact nullSingletonClass_gaussianReal one_ne_zero
  have hcont : Continuous (cdf (ProbabilityTheory.gaussianReal 0 1)) :=
    MeasureTheory.Measure.continuous_cdf_of_noAtoms (ProbabilityTheory.gaussianReal 0 1)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := -x))
    (ε / 4) (by positivity)
  have hδ_val : |cdf (ProbabilityTheory.gaussianReal 0 1) (-x - δ / 2) -
      cdf (ProbabilityTheory.gaussianReal 0 1) (-x)| < ε / 4 := by
    have hdist : dist (-x - δ / 2) (-x) < δ := by
      rw [Real.dist_eq, show -x - δ / 2 - -x = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ_pos)]
      linarith
    simpa [Real.dist_eq] using hδ hdist
  have h1 : Tendsto (fun n ↦ cdf ((μ n).map (S n)) (-x)) atTop
      (𝓝 (cdf (ProbabilityTheory.gaussianReal 0 1) (-x))) := by
    simpa [Measure.map_id] using hS.tendsto_cdf (-x)
  have h2 : Tendsto (fun n ↦ cdf ((μ n).map (S n)) (-x - δ / 2)) atTop
      (𝓝 (cdf (ProbabilityTheory.gaussianReal 0 1) (-x - δ / 2))) := by
    simpa [Measure.map_id] using hS.tendsto_cdf (-x - δ / 2)
  rw [Metric.tendsto_atTop] at h1 h2
  obtain ⟨N₁, hN₁⟩ := h1 (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := h2 (ε / 4) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hle1 : |cdf ((μ n).map (S n)) (-x) - cdf (ProbabilityTheory.gaussianReal 0 1) (-x)| <
      ε / 4 := by
    simpa [Real.dist_eq] using hN₁ n ((le_max_left N₁ N₂).trans hn)
  have hle2 : |cdf ((μ n).map (S n)) (-x - δ / 2) -
      cdf (ProbabilityTheory.gaussianReal 0 1) (-x - δ / 2)| < ε / 4 := by
    simpa [Real.dist_eq] using hN₂ n ((le_max_right N₁ N₂).trans hn)
  have hcompl : (μ n).real {k : ℕ | S n k < -x} + (μ n).real {k : ℕ | -x ≤ S n k} = 1 := by
    have hunion : {k : ℕ | S n k < -x} ∪ {k : ℕ | -x ≤ S n k} = Set.univ := by
      ext k; simp only [mem_ofPred_eq, mem_union, mem_univ, iff_true]; exact lt_or_ge _ _
    have hdisj : Disjoint {k : ℕ | S n k < -x} {k : ℕ | -x ≤ S n k} := by
      rw [Set.disjoint_left]; intro k h1' h2'; simp at h1' h2'; linarith
    rw [← measureReal_union hdisj (Set.to_countable _).measurableSet, hunion, probReal_univ]
  have hcdf1 : cdf ((μ n).map (S n)) (-x) = (μ n).real {k : ℕ | S n k ≤ -x} := by
    rw [MeasureTheory.Measure.cdf_map (μ n) (S n) measurable_from_top.aemeasurable]
    rfl
  have hcdf2 : cdf ((μ n).map (S n)) (-x - δ / 2) =
      (μ n).real {k : ℕ | S n k ≤ -x - δ / 2} := by
    rw [MeasureTheory.Measure.cdf_map (μ n) (S n) measurable_from_top.aemeasurable]
    rfl
  have hm1 : cdf ((μ n).map (S n)) (-x - δ / 2) ≤ (μ n).real {k : ℕ | S n k < -x} := by
    rw [hcdf2]
    exact measureReal_mono fun k (hk : S n k ≤ -x - δ / 2) ↦ by
      simp only [mem_ofPred_eq] at hk ⊢; linarith
  have hm2 : (μ n).real {k : ℕ | S n k < -x} ≤ cdf ((μ n).map (S n)) (-x) := by
    rw [hcdf1]
    exact measureReal_mono fun k (hk : S n k < -x) ↦ le_of_lt hk
  have hsymm : cdf (ProbabilityTheory.gaussianReal 0 1) (-x) =
      1 - cdf (ProbabilityTheory.gaussianReal 0 1) x :=
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg x
  rw [abs_lt] at hδ_val hle1 hle2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma tendstoInDistribution_netProfit_std_gt_half {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : GamePath n) ↦
        (p * (netProfit n ω : ℝ) - (2 * p - 1) * (n : ℝ)) / Real.sqrt ((n : ℝ) * (1 - p)))
      atTop (id : ℝ → ℝ) (fun n ↦ constRoundMeasure p n) (ProbabilityTheory.gaussianReal 0 1) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have : ∀ n : ℕ,
      IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p) :=
    fun n ↦ TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg n)
      hp_pos hp1.le
  have hnull : NullSingletonClass ((ProbabilityTheory.gaussianReal 0 1).map (id : ℝ → ℝ)) := by
    rw [Measure.map_id]; exact nullSingletonClass_gaussianReal one_ne_zero
  rw [MeasureTheory.tendstoInDistribution_iff_tendsto_cdf
    (fun _ ↦ (measurable_of_countable _).aemeasurable) aemeasurable_id]
  let Z : (n : ℕ) → GamePath n → ℝ := fun n ω ↦
    (p * (netProfit n ω : ℝ) - (2 * p - 1) * (n : ℝ)) / Real.sqrt ((n : ℝ) * (1 - p))
  let S : ℕ → ℕ → ℝ := fun n k ↦
    ((k : ℝ) - (n : ℝ) * (1 - p) / p) / Real.sqrt ((n : ℝ) * (1 - p) / p ^ 2)
  have hnb_clt := tendstoInDistribution_negativeBinomialMeasure hp_pos hp1
  intro x
  have hdiff_bound : ∀ n ≥ 1,
      |cdf ((constRoundMeasure p n).map (Z n)) x -
          (TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p).real {k : ℕ | -x ≤ S n k}| ≤
        (4 * p * (1 - p)) ^ n := by
    intro n hn
    let μ := TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p
    have : IsProbabilityMeasure μ :=
      TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg n)
        hp_pos hp1.le
    rw [MeasureTheory.Measure.cdf_map (constRoundMeasure p n) (Z n)
      (measurable_of_countable _).aemeasurable]
    change |(constRoundMeasure p n).real {ω | Z n ω ≤ x} - μ.real {k : ℕ | -x ≤ S n k}| ≤
      (4 * p * (1 - p)) ^ n
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * (1 - p)) :=
      Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) hq_pos)
    have hsqrt_p : Real.sqrt ((n : ℝ) * (1 - p) / p ^ 2) =
        Real.sqrt ((n : ℝ) * (1 - p)) / p := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hp_pos.le]
    have hiff_p1 :
        ∀ ω : GamePath n, player1Wins n ω → (Z n ω ≤ x ↔ -x ≤ S n (opponentWins n ω)) := by
      intro ω h1
      have hnp : (netProfit n ω : ℝ) = (n : ℝ) - (opponentWins n ω : ℝ) := by
        rw [netProfit_def, ite_eq_left h1]
        push_cast
        ring
      dsimp [Z, S]
      rw [hnp, hsqrt_p, div_le_iff₀ hsqrt_pos, le_div_iff₀ (div_pos hsqrt_pos hp_pos)]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hmul : -x * (Real.sqrt ((n : ℝ) * (1 - p)) / p) * p ≤
            ((opponentWins n ω : ℝ) - (n : ℝ) * (1 - p) / p) * p := by
          rw [sub_mul, div_mul_cancel₀ ((n : ℝ) * (1 - p)) hp_pos.ne',
            mul_assoc, div_mul_cancel₀ (Real.sqrt ((n : ℝ) * (1 - p))) hp_pos.ne']
          linarith
        exact le_of_mul_le_mul_right hmul hp_pos
      · have hmul := mul_le_mul_of_nonneg_right h hp_pos.le
        rw [sub_mul, div_mul_cancel₀ ((n : ℝ) * (1 - p)) hp_pos.ne',
          mul_assoc, div_mul_cancel₀ (Real.sqrt ((n : ℝ) * (1 - p))) hp_pos.ne'] at hmul
        linarith
    have hsplit_game :
        (constRoundMeasure p n).real {ω | Z n ω ≤ x} =
          (constRoundMeasure p n).real {ω | player1Wins n ω ∧ Z n ω ≤ x} +
            (constRoundMeasure p n).real {ω | player2Wins n ω ∧ Z n ω ≤ x} := by
      have hunion :
          {ω : GamePath n | Z n ω ≤ x} =
            {ω : GamePath n | player1Wins n ω ∧ Z n ω ≤ x} ∪
              {ω : GamePath n | player2Wins n ω ∧ Z n ω ≤ x} := by
        ext ω
        simp only [mem_ofPred_eq, mem_union, player2Wins_iff_not_player1Wins hn ω]
        tauto
      have hdisj :
          Disjoint {ω : GamePath n | player1Wins n ω ∧ Z n ω ≤ x}
            {ω : GamePath n | player2Wins n ω ∧ Z n ω ≤ x} := by
        rw [Set.disjoint_left]
        intro ω h1 h2
        exact ((player2Wins_iff_not_player1Wins hn ω).mp h2.1) h1.1
      rw [hunion, measureReal_union hdisj (Set.to_countable _).measurableSet]
    have hp1_eq :
        (constRoundMeasure p n).real {ω | player1Wins n ω ∧ Z n ω ≤ x} =
          μ.real {k : ℕ | k < n ∧ -x ≤ S n k} := by
      have hset1 :
          {ω : GamePath n | player1Wins n ω ∧ Z n ω ≤ x} =
            ⋃ k ∈ (Finset.range n).filter (fun k ↦ -x ≤ S n k),
              {ω : GamePath n | player1Wins n ω ∧ opponentWins n ω = k} := by
        ext ω
        simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop]
        constructor
        · rintro ⟨h1, hz⟩
          exact ⟨opponentWins n ω, ⟨opponentWins_lt hn ω, (hiff_p1 ω h1).mp hz⟩, h1, rfl⟩
        · rintro ⟨k, ⟨_, hsk⟩, h1, rfl⟩
          exact ⟨h1, (hiff_p1 ω h1).mpr hsk⟩
      have hset2 :
          {k : ℕ | k < n ∧ -x ≤ S n k} =
            ⋃ k ∈ (Finset.range n).filter (fun k ↦ -x ≤ S n k), ({k} : Set ℕ) := by
        ext k; simp [and_comm]
      rw [hset1, hset2,
        measureReal_biUnion_finset
          (fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
            simp only [mem_ofPred_eq] at h1 h2
            exact hne (h1.2.symm.trans h2.2))
          (fun _ _ ↦ (Set.to_countable _).measurableSet),
        measureReal_biUnion_finset
          (fun k₁ _ k₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
          (fun _ _ ↦ measurableSet_singleton _)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      rw [constRoundMeasure_real_player1Wins_and_opponentWins hp_pos.le hp1.le hn hk_lt,
        negativeBinomialMeasure_nat_real_singleton hp_pos hp1.le hn k]
    have hnb_split :
        μ.real {k : ℕ | k < n ∧ -x ≤ S n k} + μ.real {k : ℕ | n ≤ k ∧ -x ≤ S n k} =
          μ.real {k : ℕ | -x ≤ S n k} := by
      have hunion : {k : ℕ | k < n ∧ -x ≤ S n k} ∪ {k : ℕ | n ≤ k ∧ -x ≤ S n k} =
          {k : ℕ | -x ≤ S n k} := by
        ext k
        simp only [mem_ofPred_eq, mem_union]
        exact ⟨fun h ↦ h.elim And.right And.right,
          fun h ↦ if hlt : k < n then Or.inl ⟨hlt, h⟩ else Or.inr ⟨Nat.not_lt.mp hlt, h⟩⟩
      have hdisj : Disjoint {k : ℕ | k < n ∧ -x ≤ S n k} {k : ℕ | n ≤ k ∧ -x ≤ S n k} := by
        rw [Set.disjoint_left]
        intro k h1 h2
        simp only [mem_ofPred_eq] at h1 h2
        omega
      rw [← measureReal_union hdisj (Set.to_countable _).measurableSet, hunion]
    have hsub_p2 :
        {ω : GamePath n | player2Wins n ω ∧ Z n ω ≤ x} ⊆ {ω : GamePath n | player2Wins n ω} :=
      fun _ h ↦ h.1
    have hp2_le : (constRoundMeasure p n).real {ω | player2Wins n ω ∧ Z n ω ≤ x} ≤
        (4 * p * (1 - p)) ^ n :=
      (measureReal_mono hsub_p2).trans (player2Wins_real_le hp0.le hp1.le hn)
    have hsub_nb : {k : ℕ | n ≤ k ∧ -x ≤ S n k} ⊆ {k : ℕ | n ≤ k} := fun _ h ↦ h.1
    have hnb_ge_le : μ.real {k : ℕ | n ≤ k ∧ -x ≤ S n k} ≤ (4 * p * (1 - p)) ^ n :=
      (measureReal_mono hsub_nb).trans (negativeBinomialMeasure_ge_le hp0 hp1.le hn)
    have h1_nonneg : 0 ≤ (constRoundMeasure p n).real {ω | player2Wins n ω ∧ Z n ω ≤ x} :=
      measureReal_nonneg
    have h2_nonneg : 0 ≤ μ.real {k : ℕ | n ≤ k ∧ -x ≤ S n k} := measureReal_nonneg
    rw [abs_le]
    constructor <;> linarith
  have hbase_lt : 4 * p * (1 - p) < 1 := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hp0)]
  have hpow : Tendsto (fun n : ℕ ↦ (4 * p * (1 - p)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbase_lt
  have hge_lim :
      Tendsto (fun n : ℕ ↦
          (TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p).real {k : ℕ | -x ≤ S n k})
        atTop (𝓝 (cdf (ProbabilityTheory.gaussianReal 0 1) x)) :=
    tendsto_measureReal_ge_of_tendstoInDistribution hnb_clt x
  have hlim_lo :
      Tendsto (fun n : ℕ ↦
          (TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p).real {k : ℕ | -x ≤ S n k} -
            (4 * p * (1 - p)) ^ n)
        atTop (𝓝 (cdf (ProbabilityTheory.gaussianReal 0 1) x)) := by
    simpa [sub_zero] using hge_lim.sub hpow
  have hlim_hi :
      Tendsto (fun n : ℕ ↦
          (TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p).real {k : ℕ | -x ≤ S n k} +
            (4 * p * (1 - p)) ^ n)
        atTop (𝓝 (cdf (ProbabilityTheory.gaussianReal 0 1) x)) := by
    simpa [add_zero] using hge_lim.add hpow
  have hres :
      Tendsto (fun n : ℕ ↦ cdf ((constRoundMeasure p n).map (Z n)) x) atTop
        (𝓝 (cdf (ProbabilityTheory.gaussianReal 0 1) x)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (abs_le.mp (hdiff_bound n hn)).1 |> fun h ↦ by linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (abs_le.mp (hdiff_bound n hn)).2 |> fun h ↦ by linarith
  simpa [Measure.map_id, Z] using hres

private lemma tendstoInDistribution_netProfit_std_eq_half :
    TendstoInDistribution
      (fun (n : ℕ) (ω : GamePath n) ↦
        ((1 / 2 : ℝ) * (netProfit n ω : ℝ) - (2 * (1 / 2 : ℝ) - 1) * (n : ℝ)) /
          Real.sqrt ((n : ℝ) * (1 - (1 / 2 : ℝ))))
      atTop (id : ℝ → ℝ) (fun n ↦ constRoundMeasure (1 / 2) n)
      (ProbabilityTheory.gaussianReal 0 1) := by
  have : ∀ n : ℕ,
      IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (n : ℝ) (1 / 2)) :=
    fun n ↦ TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg n)
      (by norm_num) (by norm_num)
  have hnull : NullSingletonClass ((ProbabilityTheory.gaussianReal 0 1).map (id : ℝ → ℝ)) := by
    rw [Measure.map_id]; exact nullSingletonClass_gaussianReal one_ne_zero
  rw [MeasureTheory.tendstoInDistribution_iff_tendsto_cdf
    (fun _ ↦ (measurable_of_countable _).aemeasurable) aemeasurable_id]
  let Z : (n : ℕ) → GamePath n → ℝ := fun n ω ↦
    ((1 / 2 : ℝ) * (netProfit n ω : ℝ) - (2 * (1 / 2 : ℝ) - 1) * (n : ℝ)) /
      Real.sqrt ((n : ℝ) * (1 - (1 / 2 : ℝ)))
  let S : ℕ → ℕ → ℝ := fun n k ↦
    ((k : ℝ) - (n : ℝ) * (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) /
      Real.sqrt ((n : ℝ) * (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2)
  have hnb_clt := tendstoInDistribution_negativeBinomialMeasure (p := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  intro x
  have hZ_eq : ∀ n ≥ 1, ∀ ω : GamePath n, Z n ω = (netProfit n ω : ℝ) / Real.sqrt (2 * (n : ℝ)) :=
    fun n _ ω ↦ by
      dsimp [Z]
      have h1 : (1 / 2 : ℝ) * (netProfit n ω : ℝ) - (2 * (1 / 2 : ℝ) - 1) * (n : ℝ) =
          (netProfit n ω : ℝ) / 2 := by ring
      have h2 : Real.sqrt ((n : ℝ) * (1 - (1 / 2 : ℝ))) = Real.sqrt (2 * (n : ℝ)) / 2 := by
        have harg : (n : ℝ) * (1 - (1 / 2 : ℝ)) = (2 * (n : ℝ)) / 4 := by ring
        rw [harg, Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [h1, h2]
      field_simp
  have hS_eq : ∀ n k : ℕ, S n k = ((k : ℝ) - (n : ℝ)) / Real.sqrt (2 * (n : ℝ)) := fun n k ↦ by
    dsimp [S]
    have h1 : (n : ℝ) * (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) = (n : ℝ) := by ring
    have h2 : (n : ℝ) * (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2 = 2 * (n : ℝ) := by ring
    rw [h1, h2]
  have hsplit_game : ∀ n ≥ 1,
      (constRoundMeasure (1 / 2) n).real {ω | Z n ω ≤ x} =
        (constRoundMeasure (1 / 2) n).real {ω | player1Wins n ω ∧ Z n ω ≤ x} +
          (constRoundMeasure (1 / 2) n).real {ω | player2Wins n ω ∧ Z n ω ≤ x} := fun n hn ↦ by
    have hunion :
        {ω : GamePath n | Z n ω ≤ x} =
          {ω : GamePath n | player1Wins n ω ∧ Z n ω ≤ x} ∪
            {ω : GamePath n | player2Wins n ω ∧ Z n ω ≤ x} := by
      ext ω
      simp only [mem_ofPred_eq, mem_union, player2Wins_iff_not_player1Wins hn ω]
      tauto
    have hdisj :
        Disjoint {ω : GamePath n | player1Wins n ω ∧ Z n ω ≤ x}
          {ω : GamePath n | player2Wins n ω ∧ Z n ω ≤ x} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact ((player2Wins_iff_not_player1Wins hn ω).mp h2.1) h1.1
    rw [hunion, measureReal_union hdisj (Set.to_countable _).measurableSet]
  rcases lt_or_ge x 0 with hx | hx
  · have hcongr : ∀ n ≥ 1,
        cdf ((constRoundMeasure (1 / 2) n).map (Z n)) x =
          cdf ((TauCeti.Probability.negativeBinomialMeasure (n : ℝ) (1 / 2)).map (S n)) x := by
      intro n hn
      let μ := TauCeti.Probability.negativeBinomialMeasure (n : ℝ) (1 / 2)
      have : IsProbabilityMeasure μ :=
        TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg n)
          (by norm_num) (by norm_num)
      rw [MeasureTheory.Measure.cdf_map (constRoundMeasure (1 / 2) n) (Z n)
          (measurable_of_countable _).aemeasurable,
        MeasureTheory.Measure.cdf_map μ (S n) measurable_from_top.aemeasurable]
      change (constRoundMeasure (1 / 2) n).real {ω | Z n ω ≤ x} = μ.real {k : ℕ | S n k ≤ x}
      have hsqrt2_pos : 0 < Real.sqrt (2 * (n : ℝ)) :=
        Real.sqrt_pos.mpr (by positivity)
      have hp1_zero :
          (constRoundMeasure (1 / 2) n).real {ω | player1Wins n ω ∧ Z n ω ≤ x} = 0 := by
        have hemp : {ω : GamePath n | player1Wins n ω ∧ Z n ω ≤ x} = ∅ := by
          ext ω
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
          intro h1
          rw [hZ_eq n hn, netProfit_def, ite_eq_left h1, lt_div_iff₀ hsqrt2_pos]
          have hopp : (opponentWins n ω : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (opponentWins_lt hn ω)
          have hneg : x * Real.sqrt (2 * (n : ℝ)) < 0 := mul_neg_of_neg_of_pos hx hsqrt2_pos
          push_cast
          linarith
        rw [hemp, measureReal_empty]
      have hp2_eq :
          (constRoundMeasure (1 / 2) n).real {ω | player2Wins n ω ∧ Z n ω ≤ x} =
            μ.real {k : ℕ | S n k ≤ x} := by
        have hset1 :
            {ω : GamePath n | player2Wins n ω ∧ Z n ω ≤ x} =
              ⋃ k ∈ (Finset.range n).filter (fun k ↦ S n k ≤ x),
                {ω : GamePath n | player2Wins n ω ∧ opponentWins n ω = k} := by
          ext ω
          simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop]
          constructor
          · rintro ⟨h2, hz⟩
            have hnot1 : ¬ player1Wins n ω := (player2Wins_iff_not_player1Wins hn ω).mp h2
            have hsk : S n (opponentWins n ω) ≤ x := by
              rw [hS_eq]
              simpa [hZ_eq n hn, netProfit_def, ite_eq_right hnot1] using hz
            exact ⟨opponentWins n ω, ⟨opponentWins_lt hn ω, hsk⟩, h2, rfl⟩
          · rintro ⟨k, ⟨_, hsk⟩, h2, rfl⟩
            have hnot1 : ¬ player1Wins n ω := (player2Wins_iff_not_player1Wins hn ω).mp h2
            refine ⟨h2, ?_⟩
            rw [hZ_eq n hn, netProfit_def, ite_eq_right hnot1]
            simpa [hS_eq] using hsk
        have hset2 :
            {k : ℕ | S n k ≤ x} =
              ⋃ k ∈ (Finset.range n).filter (fun k ↦ S n k ≤ x), ({k} : Set ℕ) := by
          ext k
          simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_range,
            mem_singleton_iff, exists_prop]
          constructor
          · intro hsk
            refine ⟨k, ⟨?_, hsk⟩, rfl⟩
            rw [hS_eq, div_le_iff₀ hsqrt2_pos] at hsk
            have hneg : x * Real.sqrt (2 * (n : ℝ)) < 0 := mul_neg_of_neg_of_pos hx hsqrt2_pos
            have hltR : (k : ℝ) < (n : ℝ) := by linarith
            exact Nat.cast_lt.mp hltR
          · rintro ⟨j, ⟨_, hsj⟩, rfl⟩
            exact hsj
        rw [hset1, hset2,
          measureReal_biUnion_finset
            (fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
              simp only [mem_ofPred_eq] at h1 h2
              exact hne (h1.2.symm.trans h2.2))
            (fun _ _ ↦ (Set.to_countable _).measurableSet),
          measureReal_biUnion_finset
            (fun k₁ _ k₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
            (fun _ _ ↦ measurableSet_singleton _)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        rw [constRoundMeasure_real_player2Wins_and_opponentWins
              (by norm_num) (by norm_num) hn hk_lt,
          negativeBinomialMeasure_nat_real_singleton (by norm_num) (by norm_num) hn k]
        ring
      rw [hsplit_game n hn, hp1_zero, zero_add, hp2_eq]
    have hnb_cdf :
        Tendsto (fun n : ℕ ↦
            cdf ((TauCeti.Probability.negativeBinomialMeasure (n : ℝ) (1 / 2)).map (S n)) x)
          atTop (𝓝 (cdf (ProbabilityTheory.gaussianReal 0 1) x)) := by
      simpa [Measure.map_id, S] using hnb_clt.tendsto_cdf x
    simpa [Measure.map_id, Z] using
      hnb_cdf.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ (hcongr n hn).symm⟩)
  · have hcongr : ∀ n ≥ 1,
        cdf ((constRoundMeasure (1 / 2) n).map (Z n)) x =
          (TauCeti.Probability.negativeBinomialMeasure (n : ℝ) (1 / 2)).real
            {k : ℕ | -x ≤ S n k} := by
      intro n hn
      let μ := TauCeti.Probability.negativeBinomialMeasure (n : ℝ) (1 / 2)
      have : IsProbabilityMeasure μ :=
        TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg n)
          (by norm_num) (by norm_num)
      rw [MeasureTheory.Measure.cdf_map (constRoundMeasure (1 / 2) n) (Z n)
        (measurable_of_countable _).aemeasurable]
      change (constRoundMeasure (1 / 2) n).real {ω | Z n ω ≤ x} = μ.real {k : ℕ | -x ≤ S n k}
      have hsqrt2_pos : 0 < Real.sqrt (2 * (n : ℝ)) :=
        Real.sqrt_pos.mpr (by positivity)
      have hp2_all : {ω : GamePath n | player2Wins n ω ∧ Z n ω ≤ x} =
          {ω : GamePath n | player2Wins n ω} := by
        ext ω
        simp only [mem_ofPred_eq, and_iff_left_iff_imp]
        intro h2
        have hnot1 : ¬ player1Wins n ω := (player2Wins_iff_not_player1Wins hn ω).mp h2
        rw [hZ_eq n hn, netProfit_def, ite_eq_right hnot1, div_le_iff₀ hsqrt2_pos]
        have hopp : (opponentWins n ω : ℝ) ≤ (n : ℝ) :=
          Nat.cast_le.mpr (opponentWins_lt hn ω).le
        have hnonneg : 0 ≤ x * Real.sqrt (2 * (n : ℝ)) := mul_nonneg hx hsqrt2_pos.le
        push_cast
        linarith
      have hp1_eq :
          (constRoundMeasure (1 / 2) n).real {ω | player1Wins n ω ∧ Z n ω ≤ x} =
            μ.real {k : ℕ | k < n ∧ -x ≤ S n k} := by
        have hset1 :
            {ω : GamePath n | player1Wins n ω ∧ Z n ω ≤ x} =
              ⋃ k ∈ (Finset.range n).filter (fun k ↦ -x ≤ S n k),
                {ω : GamePath n | player1Wins n ω ∧ opponentWins n ω = k} := by
          ext ω
          simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop]
          constructor
          · rintro ⟨h1, hz⟩
            have hsk : -x ≤ S n (opponentWins n ω) := by
              rw [hS_eq, le_div_iff₀ hsqrt2_pos]
              rw [hZ_eq n hn, netProfit_def, ite_eq_left h1, div_le_iff₀ hsqrt2_pos] at hz
              push_cast at hz
              linarith
            exact ⟨opponentWins n ω, ⟨opponentWins_lt hn ω, hsk⟩, h1, rfl⟩
          · rintro ⟨k, ⟨_, hsk⟩, h1, rfl⟩
            refine ⟨h1, ?_⟩
            rw [hZ_eq n hn, netProfit_def, ite_eq_left h1, div_le_iff₀ hsqrt2_pos]
            rw [hS_eq, le_div_iff₀ hsqrt2_pos] at hsk
            push_cast
            linarith
        have hset2 :
            {k : ℕ | k < n ∧ -x ≤ S n k} =
              ⋃ k ∈ (Finset.range n).filter (fun k ↦ -x ≤ S n k), ({k} : Set ℕ) := by
          ext k; simp [and_comm]
        rw [hset1, hset2,
          measureReal_biUnion_finset
            (fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
              simp only [mem_ofPred_eq] at h1 h2
              exact hne (h1.2.symm.trans h2.2))
            (fun _ _ ↦ (Set.to_countable _).measurableSet),
          measureReal_biUnion_finset
            (fun k₁ _ k₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
            (fun _ _ ↦ measurableSet_singleton _)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        rw [constRoundMeasure_real_player1Wins_and_opponentWins
              (by norm_num) (by norm_num) hn hk_lt,
          negativeBinomialMeasure_nat_real_singleton (by norm_num) (by norm_num) hn k]
      have hp2_ge : (constRoundMeasure (1 / 2) n).real {ω | player2Wins n ω} =
          μ.real {k : ℕ | n ≤ k ∧ -x ≤ S n k} := by
        rw [player2Wins_real_eq_nb_ge (by norm_num) (by norm_num) hn]
        congr 1
        ext k
        simp only [mem_ofPred_eq, iff_self_and]
        intro hk
        rw [hS_eq, le_div_iff₀ hsqrt2_pos]
        have hk' : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        have hnonpos : -x * Real.sqrt (2 * (n : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hsqrt2_pos.le
        linarith
      have hnb_union :
          μ.real {k : ℕ | k < n ∧ -x ≤ S n k} + μ.real {k : ℕ | n ≤ k ∧ -x ≤ S n k} =
            μ.real {k : ℕ | -x ≤ S n k} := by
        have hunion : {k : ℕ | k < n ∧ -x ≤ S n k} ∪ {k : ℕ | n ≤ k ∧ -x ≤ S n k} =
            {k : ℕ | -x ≤ S n k} := by
          ext k
          simp only [mem_ofPred_eq, mem_union]
          exact ⟨fun h ↦ h.elim And.right And.right,
            fun h ↦ if hlt : k < n then Or.inl ⟨hlt, h⟩ else Or.inr ⟨Nat.not_lt.mp hlt, h⟩⟩
        have hdisj : Disjoint {k : ℕ | k < n ∧ -x ≤ S n k} {k : ℕ | n ≤ k ∧ -x ≤ S n k} := by
          rw [Set.disjoint_left]
          intro k h1 h2
          simp only [mem_ofPred_eq] at h1 h2
          omega
        rw [← measureReal_union hdisj (Set.to_countable _).measurableSet, hunion]
      rw [hsplit_game n hn, hp2_all, hp1_eq, hp2_ge, hnb_union]
    have hge_lim := tendsto_measureReal_ge_of_tendstoInDistribution hnb_clt x
    simpa [Measure.map_id, Z] using
      hge_lim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ (hcongr n hn).symm⟩)

/-- Two-scale Chernoff remainder estimate in the fair case $p = 1/2$:
for $n \ge 1$ and any $r \le n^{2/3}$, the negative binomial tail bounds at deviations $n^{2/3}$
(shape $n$) and $n^{2/5}$ (shape $r$) are bounded by
$2 \exp(-n^{2/15} / 8) + 2 \exp(-n^{1/3} / 8) \to 0$ as $n \to \infty$. -/
theorem two_scale_nb_half_concentration {n : ℕ} (hn : 1 ≤ n) {r : ℕ}
    (hr : (r : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3)) :
    (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) (1 / 2)).real
        {k : ℕ | (n : ℝ) ^ ((2 : ℝ) / 5) ≤ |(k : ℝ) - (r : ℝ)|} +
      (TauCeti.Probability.negativeBinomialMeasure (n : ℝ) (1 / 2)).real
        {k : ℕ | (n : ℝ) ^ ((2 : ℝ) / 3) ≤ |(k : ℝ) - (n : ℝ)|} ≤
      2 * Real.exp (-(n : ℝ) ^ ((2 : ℝ) / 15) / 8) +
        2 * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 3) / 8) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h1 := negativeBinomialMeasure_half_nat_abs_sub_ge_le r
    (a := (n : ℝ) ^ ((2 : ℝ) / 5)) (Real.rpow_nonneg hn_pos.le _)
  have h2 := negativeBinomialMeasure_half_nat_abs_sub_ge_le n
    (a := (n : ℝ) ^ ((2 : ℝ) / 3)) (Real.rpow_nonneg hn_pos.le _)
  have hpow1 : ((n : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 = (n : ℝ) ^ ((4 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hpow2 : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hden1 : (r : ℝ) + (n : ℝ) ^ ((2 : ℝ) / 5) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hle : (n : ℝ) ^ ((2 : ℝ) / 5) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    linarith
  have hden2 : (n : ℝ) + (n : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 * (n : ℝ) := by
    have hle : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    rw [Real.rpow_one] at hle
    linarith
  have hexp1 : -((n : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 / (4 * ((n : ℝ) ^ ((2 : ℝ) / 5) + (r : ℝ))) ≤
      -(n : ℝ) ^ ((2 : ℝ) / 15) / 8 := by
    rw [hpow1]
    have hpos_den : 0 < 4 * ((n : ℝ) ^ ((2 : ℝ) / 5) + (r : ℝ)) := by positivity
    rw [div_le_div_iff₀ hpos_den (by norm_num)]
    have hsplit : (n : ℝ) ^ ((4 : ℝ) / 5) = (n : ℝ) ^ ((2 : ℝ) / 15) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hn_pos]
      norm_num
    nlinarith [Real.rpow_pos_of_pos hn_pos ((2 : ℝ) / 15)]
  have hexp2 : -((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / (4 * ((n : ℝ) ^ ((2 : ℝ) / 3) + (n : ℝ))) ≤
      -(n : ℝ) ^ ((1 : ℝ) / 3) / 8 := by
    rw [hpow2]
    have hpos_den : 0 < 4 * ((n : ℝ) ^ ((2 : ℝ) / 3) + (n : ℝ)) := by positivity
    rw [div_le_div_iff₀ hpos_den (by norm_num)]
    have hsplit : (n : ℝ) ^ ((4 : ℝ) / 3) = (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) := by
      have h1 : (n : ℝ) ^ ((4 : ℝ) / 3) = (n : ℝ) ^ ((1 : ℝ) / 3 + (1 : ℝ)) := by norm_num
      rw [h1, Real.rpow_add hn_pos, Real.rpow_one]
    nlinarith [Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 3)]
  exact add_le_add
    (h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp1) (by norm_num)))
    (h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp2) (by norm_num)))

/-- Asymptotic normality of net profit: for any $p \in [1/2, 1)$ ($q = 1 - p$, $\mu = 2p - 1$),
the standardized net profit $(p Z_{n,p} - \mu n) / \sqrt{nq}$ converges in distribution as
$n \to \infty$ to the standard normal law $\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_netProfit_std {p : ℝ} (hp0 : 1 / 2 ≤ p) (hp1 : p < 1) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : GamePath n) ↦
        (p * (netProfit n ω : ℝ) - (2 * p - 1) * (n : ℝ)) / Real.sqrt ((n : ℝ) * (1 - p)))
      atTop (id : ℝ → ℝ) (fun n ↦ constRoundMeasure p n) (ProbabilityTheory.gaussianReal 0 1) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · exact tendstoInDistribution_netProfit_std_eq_half
  · exact tendstoInDistribution_netProfit_std_gt_half hp0' hp1

/-- Convergence in probability of normalized net profit: for any $p \in [1/2, 1)$ ($q = 1 - p$),
the normalized net profit $Z_{n,p} / n$ converges in probability as $n \to \infty$ to $1 - q/p$. -/
theorem tendsto_constRoundMeasure_netProfit_div_n {p : ℝ} (hp0 : 1 / 2 ≤ p) (hp1 : p < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦ (constRoundMeasure p n).real
        {ω : GamePath n | ε ≤ |(netProfit n ω : ℝ) / (n : ℝ) - (1 - (1 - p) / p)|})
      atTop (𝓝 0) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have : NullSingletonClass ((ProbabilityTheory.gaussianReal 0 1).map (id : ℝ → ℝ)) := by
    rw [Measure.map_id]; exact nullSingletonClass_gaussianReal one_ne_zero
  let Z : (n : ℕ) → GamePath n → ℝ := fun n ω ↦
    (p * (netProfit n ω : ℝ) - (2 * p - 1) * (n : ℝ)) / Real.sqrt ((n : ℝ) * (1 - p))
  let M : ℕ → ℝ := fun n ↦ ε * p * Real.sqrt (n : ℝ) / Real.sqrt (1 - p)
  have hclt := tendstoInDistribution_netProfit_std hp0 hp1
  have hM_lim : Tendsto M atTop atTop := by
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hc : 0 < ε * p / Real.sqrt (1 - p) := by positivity
    exact (Tendsto.const_mul_atTop hc hsq).congr fun n ↦ by dsimp [M]; ring
  rw [Metric.tendsto_atTop]
  intro η hη
  have htop : Tendsto (cdf (ProbabilityTheory.gaussianReal 0 1)) atTop (𝓝 1) :=
    ProbabilityTheory.tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1)
  rw [Metric.tendsto_atTop] at htop
  obtain ⟨K₀, hK₀⟩ := htop (η / 4) (by positivity)
  let K : ℝ := max K₀ 1
  have hK_tail : 1 - cdf (ProbabilityTheory.gaussianReal 0 1) K < η / 4 := by
    have h := hK₀ K (le_max_left K₀ 1)
    rw [Real.dist_eq, abs_lt] at h
    linarith
  have hK_neg : cdf (ProbabilityTheory.gaussianReal 0 1) (-K) < η / 4 := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg K]
    exact hK_tail
  have hcdf_neg : Tendsto (fun n ↦ cdf ((constRoundMeasure p n).map (Z n)) (-K)) atTop
      (𝓝 (cdf (ProbabilityTheory.gaussianReal 0 1) (-K))) := by
    simpa [Measure.map_id, Z] using hclt.tendsto_cdf (-K)
  have hcdf_pos : Tendsto (fun n ↦ cdf ((constRoundMeasure p n).map (Z n)) K) atTop
      (𝓝 (cdf (ProbabilityTheory.gaussianReal 0 1) K)) := by
    simpa [Measure.map_id, Z] using hclt.tendsto_cdf K
  rw [Metric.tendsto_atTop] at hcdf_neg hcdf_pos
  obtain ⟨N₁, hN₁⟩ := hcdf_neg (η / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hcdf_pos (η / 4) (by positivity)
  obtain ⟨N₃, hN₃⟩ := Filter.tendsto_atTop_atTop.mp hM_lim (K + 1)
  refine ⟨max 1 (max N₁ (max N₂ N₃)), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnN₂ : N₂ ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hnN₃ : N₃ ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hMn : K + 1 ≤ M n := hN₃ n hnN₃
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsub :
      {ω : GamePath n | ε ≤ |(netProfit n ω : ℝ) / (n : ℝ) - (1 - (1 - p) / p)|} ⊆
        {ω : GamePath n | Z n ω ≤ -K} ∪ {ω : GamePath n | K < Z n ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    have hscale :
        ((netProfit n ω : ℝ) / (n : ℝ) - (1 - (1 - p) / p)) *
          (p * Real.sqrt (n : ℝ) / Real.sqrt (1 - p)) = Z n ω := by
      dsimp [Z]
      rw [Real.sqrt_mul hn_pos.le]
      field_simp [hp_pos.ne', hn_pos.ne', (Real.sqrt_pos.mpr hq_pos).ne']
      rw [Real.sq_sqrt hn_pos.le]
      ring
    have habs : M n ≤ |Z n ω| := by
      have hpos_sc : 0 < p * Real.sqrt (n : ℝ) / Real.sqrt (1 - p) := by positivity
      rw [← hscale, abs_mul, abs_of_pos hpos_sc]
      calc
        M n = ε * (p * Real.sqrt (n : ℝ) / Real.sqrt (1 - p)) := by dsimp [M]; ring
        _ ≤ |(netProfit n ω : ℝ) / (n : ℝ) - (1 - (1 - p) / p)| *
              (p * Real.sqrt (n : ℝ) / Real.sqrt (1 - p)) :=
            mul_le_mul_of_nonneg_right hω (by positivity)
    rcases le_abs.mp habs with hge | hle
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hle_neg :
      (constRoundMeasure p n).real {ω : GamePath n | Z n ω ≤ -K} =
        cdf ((constRoundMeasure p n).map (Z n)) (-K) := by
    rw [MeasureTheory.Measure.cdf_map (constRoundMeasure p n) (Z n)
      (measurable_of_countable _).aemeasurable]
    rfl
  have hle_pos :
      (constRoundMeasure p n).real {ω : GamePath n | K < Z n ω} =
        1 - cdf ((constRoundMeasure p n).map (Z n)) K := by
    have hcompl :
        (constRoundMeasure p n).real {ω : GamePath n | Z n ω ≤ K} +
          (constRoundMeasure p n).real {ω : GamePath n | K < Z n ω} = 1 := by
      have hunion :
          {ω : GamePath n | Z n ω ≤ K} ∪ {ω : GamePath n | K < Z n ω} = Set.univ := by
        ext ω; simp only [mem_ofPred_eq, mem_union, mem_univ, iff_true]; exact le_or_gt _ _
      have hdisj :
          Disjoint {ω : GamePath n | Z n ω ≤ K} {ω : GamePath n | K < Z n ω} := by
        rw [Set.disjoint_left]; intro ω h1 h2; simp at h1 h2; linarith
      rw [← measureReal_union hdisj (Set.to_countable _).measurableSet, hunion, probReal_univ]
    have hcdf_eq :
        (constRoundMeasure p n).real {ω : GamePath n | Z n ω ≤ K} =
          cdf ((constRoundMeasure p n).map (Z n)) K := by
      rw [MeasureTheory.Measure.cdf_map (constRoundMeasure p n) (Z n)
        (measurable_of_countable _).aemeasurable]
      rfl
    linarith
  have hbd1 : |cdf ((constRoundMeasure p n).map (Z n)) (-K) -
      cdf (ProbabilityTheory.gaussianReal 0 1) (-K)| < η / 4 := by
    simpa [Real.dist_eq] using hN₁ n hnN₁
  have hbd2 : |cdf ((constRoundMeasure p n).map (Z n)) K -
      cdf (ProbabilityTheory.gaussianReal 0 1) K| < η / 4 := by
    simpa [Real.dist_eq] using hN₂ n hnN₂
  rw [abs_lt] at hbd1 hbd2
  have hmeas_le :
      (constRoundMeasure p n).real
          {ω : GamePath n | ε ≤ |(netProfit n ω : ℝ) / (n : ℝ) - (1 - (1 - p) / p)|} ≤
        (constRoundMeasure p n).real {ω : GamePath n | Z n ω ≤ -K} +
          (constRoundMeasure p n).real {ω : GamePath n | K < Z n ω} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

private lemma choose_succ_mul_eq (m r : ℕ) (hr : r ≤ m) :
    (r + 1) * Nat.choose (m + 1) (r + 1) = (m + 1) * Nat.choose m r := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.add_le_add_right hr 1)
  have h2 := Nat.choose_mul_factorial_mul_factorial hr
  have hsub : m + 1 - (r + 1) = m - r := by omega
  rw [hsub] at h1
  have hfac1 : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
  have hfac2 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have hpos : 0 < r.factorial * (m - r).factorial :=
    Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (m - r))
  have heq : ((r + 1) * Nat.choose (m + 1) (r + 1)) * (r.factorial * (m - r).factorial) =
      ((m + 1) * Nat.choose m r) * (r.factorial * (m - r).factorial) := by
    calc
      ((r + 1) * Nat.choose (m + 1) (r + 1)) * (r.factorial * (m - r).factorial)
        = Nat.choose (m + 1) (r + 1) * ((r + 1) * r.factorial) * (m - r).factorial := by ring
      _ = Nat.choose (m + 1) (r + 1) * (r + 1).factorial * (m - r).factorial := by rw [← hfac1]
      _ = (m + 1).factorial := h1
      _ = (m + 1) * m.factorial := hfac2
      _ = (m + 1) * (Nat.choose m r * r.factorial * (m - r).factorial) := by rw [← h2]
      _ = ((m + 1) * Nat.choose m r) * (r.factorial * (m - r).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right hpos heq

private lemma sum_sub_choose_half_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n,
        ((n : ℝ) - (k : ℝ)) * (Nat.choose (n + k - 1) k : ℝ) * (1 / 2 : ℝ) ^ (n + k - 1) =
      (n : ℝ) * (Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n - 1) := by
  let v : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else (k : ℝ) * (Nat.choose (n + k - 1) k : ℝ) * (1 / 2 : ℝ) ^ (n + k - 2)
  have hstep : ∀ k ∈ Finset.range n,
      ((n : ℝ) - (k : ℝ)) * (Nat.choose (n + k - 1) k : ℝ) * (1 / 2 : ℝ) ^ (n + k - 1) =
        v (k + 1) - v k := by
    intro k _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [v]
    · have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have hk0 : k ≠ 0 := hk.ne'
      simp only [v, hk1, hk0, ↓reduceIte]
      have hnk1 : n + (k + 1) - 1 = n + k := by omega
      have hnk2 : n + (k + 1) - 2 = n + k - 1 := by omega
      rw [hnk1, hnk2]
      have habs : (k + 1) * Nat.choose (n + k) (k + 1) =
          (n + k) * Nat.choose (n + k - 1) k := by
        have h1 := choose_succ_mul_eq (n + k - 1) k (by omega)
        have hnk : n + k - 1 + 1 = n + k := by omega
        rwa [hnk] at h1
      have habsR : ((k + 1 : ℕ) : ℝ) * (Nat.choose (n + k) (k + 1) : ℝ) =
          ((n + k : ℕ) : ℝ) * (Nat.choose (n + k - 1) k : ℝ) := by
        exact_mod_cast habs
      have hpow1 : (1 / 2 : ℝ) ^ (n + k - 2) = 2 * (1 / 2 : ℝ) ^ (n + k - 1) := by
        have heq : n + k - 1 = (n + k - 2) + 1 := by omega
        rw [heq, pow_succ]
        ring
      push_cast at habsR ⊢
      rw [habsR, hpow1]
      ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub v n]
  have hv0 : v 0 = 0 := by simp [v]
  have hvn : v n = (n : ℝ) * (Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n - 1) := by
    have hn0 : n ≠ 0 := by omega
    simp only [v, hn0, ↓reduceIte]
    have hnn : n + n - 1 = 2 * n - 1 := by omega
    have hnn2 : n + n - 2 = 2 * n - 2 := by omega
    rw [hnn, hnn2]
    have hchoose2n : Nat.choose (2 * n) n = 2 * Nat.choose (2 * n - 1) n := by
      have h2n : 2 * n = (2 * n - 1) + 1 := by omega
      have h1 := choose_succ_mul_eq (2 * n - 1) (n - 1) (by omega)
      have hns : n - 1 + 1 = n := by omega
      rw [← h2n, hns] at h1
      have hsymm : Nat.choose (2 * n - 1) (n - 1) = Nat.choose (2 * n - 1) n := by
        have hs := Nat.choose_symm (by omega : n - 1 ≤ 2 * n - 1)
        have hsub : 2 * n - 1 - (n - 1) = n := by omega
        rw [hsub] at hs
        exact hs.symm
      rw [hsymm] at h1
      have hmul2 : n * Nat.choose (2 * n) n = n * (2 * Nat.choose (2 * n - 1) n) := by
        linarith [show 2 * n * Nat.choose (2 * n - 1) n =
          n * (2 * Nat.choose (2 * n - 1) n) by ring]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) hmul2
    have hchoose2nR : (Nat.choose (2 * n) n : ℝ) = 2 * (Nat.choose (2 * n - 1) n : ℝ) := by
      exact_mod_cast hchoose2n
    have hpow2n : (1 / 2 : ℝ) ^ (2 * n - 2) = 2 * (1 / 2 : ℝ) ^ (2 * n - 1) := by
      have heq : 2 * n - 1 = (2 * n - 2) + 1 := by omega
      rw [heq, pow_succ]
      ring
    rw [hchoose2nR, hpow2n, one_div, inv_pow]
    ring
  rw [hv0, hvn, sub_zero]

/-- Exact fair-game expected winning profit: for $p = q = 1 / 2$ and $n \ge 1$, the expected
profit of the winning player is
$\mathbb{E}|Z_{n, 1/2}| = \frac{n}{2^{2n - 1}} \binom{2n}{n}$. -/
theorem expected_abs_netProfit_half_eq {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, |(netProfit n ω : ℝ)| ∂constRoundMeasure (1 / 2) n =
      (n : ℝ) * (Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n - 1) := by
  rw [integral_constRoundMeasure]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := opponentWins n) (t := Finset.range n)
    (fun ω _ ↦ Finset.mem_range.mpr (opponentWins_lt hn ω))]
  rw [← sum_sub_choose_half_eq hn]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  let Fk : Finset (GamePath n) :=
    Finset.univ.filter (fun ω ↦ opponentWins n ω = k)
  let Fk1 : Finset (GamePath n) :=
    Finset.univ.filter (fun ω ↦ player1Wins n ω ∧ opponentWins n ω = k)
  let Fk2 : Finset (GamePath n) :=
    Finset.univ.filter (fun ω ↦ player2Wins n ω ∧ opponentWins n ω = k)
  have hsplit : Fk = Fk1 ∪ Fk2 := by
    ext ω
    simp only [Fk, Fk1, Fk2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      player2Wins_iff_not_player1Wins hn ω]
    tauto
  have hdisj : Disjoint Fk1 Fk2 := by
    rw [Finset.disjoint_filter]
    intro ω _ h1 h2
    exact ((player2Wins_iff_not_player1Wins hn ω).mp h2.1) h1.1
  change ∑ ω ∈ Fk, (constRoundMeasure (1 / 2) n).real {ω} * |(netProfit n ω : ℝ)| = _
  rw [hsplit, Finset.sum_union hdisj]
  have habs_val : ∀ ω ∈ Fk1 ∪ Fk2, |(netProfit n ω : ℝ)| = (n : ℝ) - (k : ℝ) := by
    intro ω hω
    have hopp : opponentWins n ω = k := by
      rcases Finset.mem_union.mp hω with h1 | h2
      · exact (Finset.mem_filter.mp h1).2.2
      · exact (Finset.mem_filter.mp h2).2.2
    have hnat : (netProfit n ω).natAbs = n - k := hopp ▸ natAbs_netProfit_eq hn ω
    have habs : |(netProfit n ω : ℝ)| = ((netProfit n ω).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    rw [habs, hnat, Nat.cast_sub hk_lt.le]
  have hs1 :
      ∑ ω ∈ Fk1, (constRoundMeasure (1 / 2) n).real {ω} * |(netProfit n ω : ℝ)| =
        ((n : ℝ) - (k : ℝ)) *
          ((constRoundMeasure (1 / 2) n).real {ω | player1Wins n ω ∧ opponentWins n ω = k}) := by
    have h1 :
        ∀ ω ∈ Fk1,
          (constRoundMeasure (1 / 2) n).real {ω} * |(netProfit n ω : ℝ)| =
            (constRoundMeasure (1 / 2) n).real {ω} * ((n : ℝ) - (k : ℝ)) := fun ω hω ↦ by
      rw [habs_val ω (Finset.mem_union_left _ hω)]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, mul_comm]
    congr 1
    have hset : (Fk1 : Set (GamePath n)) = {ω | player1Wins n ω ∧ opponentWins n ω = k} := by
      ext ω; simp [Fk1]
    rw [← hset, constRoundMeasure_real_apply_finset (by norm_num) (by norm_num) n Fk1]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [constRoundMeasure_singleton (by norm_num) (by norm_num) n ω]
  have hs2 :
      ∑ ω ∈ Fk2, (constRoundMeasure (1 / 2) n).real {ω} * |(netProfit n ω : ℝ)| =
        ((n : ℝ) - (k : ℝ)) *
          ((constRoundMeasure (1 / 2) n).real {ω | player2Wins n ω ∧ opponentWins n ω = k}) := by
    have h2 :
        ∀ ω ∈ Fk2,
          (constRoundMeasure (1 / 2) n).real {ω} * |(netProfit n ω : ℝ)| =
            (constRoundMeasure (1 / 2) n).real {ω} * ((n : ℝ) - (k : ℝ)) := fun ω hω ↦ by
      rw [habs_val ω (Finset.mem_union_right _ hω)]
    rw [Finset.sum_congr rfl h2, ← Finset.sum_mul, mul_comm]
    congr 1
    have hset : (Fk2 : Set (GamePath n)) = {ω | player2Wins n ω ∧ opponentWins n ω = k} := by
      ext ω; simp [Fk2]
    rw [← hset, constRoundMeasure_real_apply_finset (by norm_num) (by norm_num) n Fk2]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [constRoundMeasure_singleton (by norm_num) (by norm_num) n ω]
  rw [hs1, hs2,
    constRoundMeasure_real_player1Wins_and_opponentWins (by norm_num) (by norm_num) hn hk_lt,
    constRoundMeasure_real_player2Wins_and_opponentWins (by norm_num) (by norm_num) hn hk_lt]
  have hpow : (1 / 2 : ℝ) ^ n * (1 - 1 / 2) ^ k + (1 - 1 / 2) ^ n * (1 / 2) ^ k =
      (1 / 2 : ℝ) ^ (n + k - 1) := by
    have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [hhalf, ← pow_add]
    have heq : n + k = (n + k - 1) + 1 := by omega
    conv_lhs => rw [heq, pow_succ]
    ring
  calc
    ((n : ℝ) - (k : ℝ)) * ((Nat.choose (n + k - 1) k : ℝ) * (1 / 2 : ℝ) ^ n * (1 - 1 / 2) ^ k) +
        ((n : ℝ) - (k : ℝ)) *
          ((Nat.choose (n + k - 1) k : ℝ) * (1 - 1 / 2) ^ n * (1 / 2 : ℝ) ^ k)
      = ((n : ℝ) - (k : ℝ)) * (Nat.choose (n + k - 1) k : ℝ) *
          ((1 / 2 : ℝ) ^ n * (1 - 1 / 2) ^ k + (1 - 1 / 2) ^ n * (1 / 2 : ℝ) ^ k) := by ring
    _ = ((n : ℝ) - (k : ℝ)) * (Nat.choose (n + k - 1) k : ℝ) * (1 / 2 : ℝ) ^ (n + k - 1) := by
          rw [hpow]

/-- Asymptotic scaling of fair-game expected winning profit: for $p = q = 1 / 2$, the expected
profit of the winning player satisfies $\mathbb{E}|Z_{n, 1/2}| / \sqrt{n} \to 2 / \sqrt{\pi}$ as
$n \to \infty$. -/
theorem tendsto_expected_abs_netProfit_half_div_sqrt :
    Tendsto
      (fun n : ℕ ↦
        (∫ ω, |(netProfit n ω : ℝ)| ∂constRoundMeasure (1 / 2) n) / Real.sqrt (n : ℝ))
      atTop (𝓝 (2 / Real.sqrt Real.pi)) := by
  have hst := Stirling.factorial_isEquivalent_stirling
  have h2n : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hst2 := hst.comp_tendsto h2n
  have hratio : Tendsto
      (fun n : ℕ ↦
        ((n : ℝ) * (Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n - 1)) / Real.sqrt (n : ℝ))
      atTop (𝓝 (2 / Real.sqrt Real.pi)) := by
    have h_asymp :
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ ↦ ((2 * n).factorial : ℝ) / (((n.factorial : ℝ) ^ 2) * (2 : ℝ) ^ (2 * n)) *
            Real.sqrt (n : ℝ))
          (fun _ : ℕ ↦ 1 / Real.sqrt Real.pi) := by
      have hnum :
          Asymptotics.IsEquivalent atTop
            (fun n : ℕ ↦ ((2 * n).factorial : ℝ))
            (fun n : ℕ ↦ Real.sqrt (2 * (2 * (n : ℝ)) * Real.pi) *
              ((2 * (n : ℝ)) / Real.exp 1) ^ (2 * n)) := by
        simpa [Function.comp_def, Nat.cast_mul] using hst2
      have hden :
          Asymptotics.IsEquivalent atTop
            (fun n : ℕ ↦ (n.factorial : ℝ) ^ 2)
            (fun n : ℕ ↦ (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) ^ 2) :=
        hst.pow 2
      have hdiv := hnum.div hden
      have hmul :=
        (hdiv.div (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (2 : ℝ) ^ (2 * n)))).mul
          (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ Real.sqrt (n : ℝ)))
      refine (hmul.congr_left
        (Eventually.of_forall fun n ↦
          by simp only [Pi.mul_apply, Pi.div_apply, div_div])).congr_right ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      simp only [Pi.mul_apply, Pi.div_apply]
      have hn : 0 < n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hexp_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
      have hsq_pi : Real.sqrt (2 * (n : ℝ) * Real.pi) ^ 2 = 2 * (n : ℝ) * Real.pi :=
        Real.sq_sqrt (by positivity)
      have hsq_2n : Real.sqrt (2 * (2 * (n : ℝ)) * Real.pi) =
          Real.sqrt 2 * Real.sqrt (2 * (n : ℝ) * Real.pi) := by
        have harg : 2 * (2 * (n : ℝ)) * Real.pi = 2 * (2 * (n : ℝ) * Real.pi) := by ring
        rw [harg, Real.sqrt_mul (by norm_num)]
      have hsq_split : Real.sqrt (2 * (n : ℝ) * Real.pi) =
          Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt (n : ℝ) := by
        have harg : 2 * (n : ℝ) * Real.pi = 2 * Real.pi * (n : ℝ) := by ring
        rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      have hpow_2n : ((2 * (n : ℝ)) / Real.exp 1) ^ (2 * n) =
          (2 : ℝ) ^ (2 * n) * (((n : ℝ) / Real.exp 1) ^ n) ^ 2 := by
        rw [mul_div_assoc, mul_pow, pow_mul' ((n : ℝ) / Real.exp 1) 2 n]
      rw [hsq_2n, mul_pow, hsq_pi, hpow_2n, hsq_split]
      have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
      have hsqn_ne : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
      have hsq2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hpow_ne : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
      have h2pow_ne : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
      field_simp [hpi_ne, hsqn_ne, hsq2_ne, hpow_ne, h2pow_ne, hn_pos.ne']
      rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hn_pos.le]
      ring
    have hlim1 : Tendsto
        (fun n : ℕ ↦ ((2 * n).factorial : ℝ) / (((n.factorial : ℝ) ^ 2) * (2 : ℝ) ^ (2 * n)) *
          Real.sqrt (n : ℝ))
        atTop (𝓝 (1 / Real.sqrt Real.pi)) :=
      h_asymp.tendsto_const
    have hlim2 : Tendsto
        (fun n : ℕ ↦ 2 * (((2 * n).factorial : ℝ) / (((n.factorial : ℝ) ^ 2) * (2 : ℝ) ^ (2 * n)) *
          Real.sqrt (n : ℝ)))
        atTop (𝓝 (2 / Real.sqrt Real.pi)) := by
      have h := hlim1.const_mul 2
      rwa [mul_one_div] at h
    refine hlim2.congr' ?_
    refine (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hchoose : (Nat.choose (2 * n) n : ℝ) =
        ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) ^ 2) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      have hsub : 2 * n - n = n := by omega
      rw [hsub] at hnat
      have hcast : (Nat.choose (2 * n) n : ℝ) * ((n.factorial : ℝ) ^ 2) =
          ((2 * n).factorial : ℝ) := by
        have h' : (Nat.choose (2 * n) n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) =
            ((2 * n).factorial : ℝ) := by exact_mod_cast hnat
        linarith [show (Nat.choose (2 * n) n : ℝ) * ((n.factorial : ℝ) ^ 2) =
          (Nat.choose (2 * n) n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) by ring]
      rw [eq_div_iff (by positivity)]
      exact hcast
    have hpow : (2 : ℝ) ^ (2 * n) = 2 * (2 : ℝ) ^ (2 * n - 1) := by
      conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, pow_succ]
      ring
    have hsq : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) :=
      div_eq_iff (Real.sqrt_ne_zero'.mpr hn_pos) |>.mpr (Real.mul_self_sqrt hn_pos.le).symm
    rw [hchoose, hpow]
    calc
      2 * (((2 * n).factorial : ℝ) / ((n.factorial : ℝ) ^ 2 * (2 * (2 : ℝ) ^ (2 * n - 1))) *
          Real.sqrt (n : ℝ))
        = (((2 * n).factorial : ℝ) / (n.factorial : ℝ) ^ 2 / (2 : ℝ) ^ (2 * n - 1)) *
            Real.sqrt (n : ℝ) := by ring
      _ = (((2 * n).factorial : ℝ) / (n.factorial : ℝ) ^ 2 / (2 : ℝ) ^ (2 * n - 1)) *
            ((n : ℝ) / Real.sqrt (n : ℝ)) := by rw [hsq]
      _ = (n : ℝ) * (((2 * n).factorial : ℝ) / (n.factorial : ℝ) ^ 2) /
            (2 : ℝ) ^ (2 * n - 1) / Real.sqrt (n : ℝ) := by ring
  refine hratio.congr' ?_
  exact eventually_atTop.mpr ⟨1, fun n hn ↦ by
    dsimp only
    rw [expected_abs_netProfit_half_eq hn]⟩

private lemma wins1Before_flipConfig' {n : ℕ} (ω : GamePath n) (m : ℕ) :
    wins1Before (flipConfig ω) m = wins2Before ω m := by
  simp [wins1Before_def, wins2Before_def, flipConfig_apply]

private lemma wins2Before_flipConfig' {n : ℕ} (ω : GamePath n) (m : ℕ) :
    wins2Before (flipConfig ω) m = wins1Before ω m := by
  simp [wins1Before_def, wins2Before_def, flipConfig_apply]

private lemma stoppingRound_flipConfig' (n : ℕ) (ω : GamePath n) :
    stoppingRound n (flipConfig ω) = stoppingRound n ω := by
  simp only [stoppingRound_def]
  split_ifs
  · simp only [wins1Before_flipConfig', wins2Before_flipConfig', or_comm]
  · rfl

private lemma player1Wins_flipConfig_iff' (n : ℕ) (ω : GamePath n) :
    player1Wins n (flipConfig ω) ↔ player2Wins n ω := by
  simp [player1Wins_def, player2Wins_def, wins1Before_flipConfig', stoppingRound_flipConfig']

private lemma opponentWins_flipConfig' {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    opponentWins n (flipConfig ω) = opponentWins n ω := by
  rw [opponentWins_def, opponentWins_def, stoppingRound_flipConfig', wins1Before_flipConfig',
    wins2Before_flipConfig']
  by_cases h1 : player1Wins n ω
  · have h2 : ¬ player2Wins n ω := by rwa [player2Wins_iff_not_player1Wins hn ω, not_not]
    rw [ite_eq_right_iff.mpr (fun h ↦ (h2 ((player1Wins_flipConfig_iff' n ω).mp h)).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h h1).elim)]
  · have h2 : player2Wins n ω := (player2Wins_iff_not_player1Wins hn ω).mpr h1
    rw [ite_eq_left_iff.mpr (fun h ↦ (h ((player1Wins_flipConfig_iff' n ω).mpr h2)).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim)]

private lemma netProfit_flipConfig {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    netProfit n (flipConfig ω) = -netProfit n ω := by
  rw [netProfit_def, netProfit_def, opponentWins_flipConfig' hn]
  by_cases h1 : player1Wins n ω
  · have h2 : ¬ player2Wins n ω := by rwa [player2Wins_iff_not_player1Wins hn ω, not_not]
    rw [ite_eq_right_iff.mpr (fun h ↦ (h2 ((player1Wins_flipConfig_iff' n ω).mp h)).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h h1).elim)]
    ring
  · have h2 : player2Wins n ω := (player2Wins_iff_not_player1Wins hn ω).mpr h1
    rw [ite_eq_left_iff.mpr (fun h ↦ (h ((player1Wins_flipConfig_iff' n ω).mpr h2)).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim)]
    ring

private lemma map_flipConfig_constRoundMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (constRoundMeasure p n).map flipConfig = constRoundMeasure (1 - p) n := by
  have h1 : constRoundMeasure p n =
      bernoulliHomMeasure (Fin (2 * n - 1)) (Set.projIcc 0 1 zero_le_one p) := by
    rw [constRoundMeasure_def, roundMeasure_def, bernoulliHomMeasure_def]
  have h2 : constRoundMeasure (1 - p) n =
      bernoulliHomMeasure (Fin (2 * n - 1)) (Set.projIcc 0 1 zero_le_one (1 - p)) := by
    rw [constRoundMeasure_def, roundMeasure_def, bernoulliHomMeasure_def]
  have hsymm : unitInterval.symm (Set.projIcc 0 1 zero_le_one p) =
      Set.projIcc 0 1 zero_le_one (1 - p) := by
    ext
    have hp : ((Set.projIcc 0 1 zero_le_one p : unitInterval) : ℝ) = p :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hp0, hp1⟩)
    have h1p : ((Set.projIcc 0 1 zero_le_one (1 - p) : unitInterval) : ℝ) = 1 - p :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩)
    simp [unitInterval.symm, hp, h1p]
  rw [h1, h2, map_flipConfig_bernoulliHomMeasure, hsymm]

/-- Full-interval convergence in probability: for any $p \in (0, 1)$, the normalized net profit
$Z_{n,p} / n$ converges in probability as $n \to \infty$ to $(2p - 1) / \max(p, 1 - p)$. -/
theorem tendsto_constRoundMeasure_netProfit_div_n_mem_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦ (constRoundMeasure p n).real
        {ω : GamePath n | ε ≤ |(netProfit n ω : ℝ) / (n : ℝ) - (2 * p - 1) / max p (1 - p)|})
      atTop (𝓝 0) := by
  rcases le_or_gt (1 / 2 : ℝ) p with hp | hp
  · have hmax : max p (1 - p) = p := max_eq_left (by linarith)
    have hlim : (2 * p - 1) / max p (1 - p) = 1 - (1 - p) / p := by
      rw [hmax]
      field_simp [hp0.ne']
      ring
    simpa only [hlim] using tendsto_constRoundMeasure_netProfit_div_n hp hp1 hε
  · have hq0 : 1 / 2 ≤ 1 - p := by linarith
    have hq1 : 1 - p < 1 := by linarith
    have hq_pos : 0 < 1 - p := by linarith
    have hmax : max p (1 - p) = 1 - p := max_eq_right (by linarith)
    have hlim : (2 * p - 1) / max p (1 - p) = -(1 - (1 - (1 - p)) / (1 - p)) := by
      rw [hmax]
      field_simp [hq_pos.ne']
      ring
    have hq_tend := tendsto_constRoundMeasure_netProfit_div_n hq0 hq1 hε
    refine hq_tend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    let T : Set (GamePath n) :=
      {ω : GamePath n | ε ≤ |(netProfit n ω : ℝ) / (n : ℝ) - (1 - (1 - (1 - p)) / (1 - p))|}
    have hpre :
        {ω : GamePath n | ε ≤ |(netProfit n ω : ℝ) / (n : ℝ) - (2 * p - 1) / max p (1 - p)|} =
          flipConfig ⁻¹' T := by
      ext ω
      simp only [T, mem_preimage, mem_ofPred_eq, hlim, netProfit_flipConfig hn, Int.cast_neg]
      have habs : |-(netProfit n ω : ℝ) / (n : ℝ) - (1 - (1 - (1 - p)) / (1 - p))| =
          |(netProfit n ω : ℝ) / (n : ℝ) - -(1 - (1 - (1 - p)) / (1 - p))| := by
        rw [← abs_neg]
        congr 1
        ring
      rw [habs]
    have hmeas : MeasurableSet T := (Set.to_countable _).measurableSet
    rw [hpre, ← map_measureReal_apply measurable_flipConfig hmeas,
      map_flipConfig_constRoundMeasure hp0.le hp1.le n]

/-- Asymptotic equivalence of fair-game expected winning profit: for $p = q = 1 / 2$, the
expected winning profit satisfies $\mathbb{E}|Z_{n, 1/2}| \sim 2 \sqrt{n / \pi}$ as
$n \to \infty$. -/
theorem isEquivalent_expected_abs_netProfit_half :
    (fun n : ℕ ↦ ∫ ω, |(netProfit n ω : ℝ)| ∂constRoundMeasure (1 / 2) n) ~[atTop]
      (fun n : ℕ ↦ 2 * Real.sqrt ((n : ℝ) / Real.pi)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsqrt_pi : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have hc_ne : (2 / Real.sqrt Real.pi : ℝ) ≠ 0 := by positivity
  have hdiv :
      Tendsto
        (fun n : ℕ ↦
          ((∫ ω, |(netProfit n ω : ℝ)| ∂constRoundMeasure (1 / 2) n) / Real.sqrt (n : ℝ)) /
            (2 / Real.sqrt Real.pi))
        atTop (𝓝 1) := by
    simpa [div_self hc_ne] using
      tendsto_expected_abs_netProfit_half_div_sqrt.div_const (2 / Real.sqrt Real.pi)
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_n : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  simp only [Pi.div_apply, Real.sqrt_div hn_pos.le Real.pi]
  field_simp [hsqrt_pi.ne', hsqrt_n.ne']

/-- $O(n^{-1/2})$ remainder bound for fair-game expected winning profit: for $p = q = 1 / 2$,
$\mathbb{E}|Z_{n, 1/2}| - 2 \sqrt{n / \pi} = O(n^{-1/2})$ as $n \to \infty$. -/
theorem isBigO_expected_abs_netProfit_half_sub :
    (fun n : ℕ ↦
      (∫ ω, |(netProfit n ω : ℝ)| ∂constRoundMeasure (1 / 2) n) -
        2 * Real.sqrt ((n : ℝ) / Real.pi))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let R : ℕ → ℝ := fun n ↦
    (n.centralBinom : ℝ) / 4 ^ n -
      (1 / Real.sqrt (Real.pi * n)) *
        (1 - 1 / (8 * (n : ℝ)) + 1 / (128 * (n : ℝ) ^ 2) + 5 / (1024 * (n : ℝ) ^ 3))
  let P : ℕ → ℝ := fun n ↦
    (2 * (n : ℝ) / Real.sqrt (Real.pi * n)) *
      (-1 / (8 * (n : ℝ)) + 1 / (128 * (n : ℝ) ^ 2) + 5 / (1024 * (n : ℝ) ^ 3))
  have hR_bigO : (fun n : ℕ ↦ 2 * (n : ℝ) * R n) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have hmul : (fun n : ℕ ↦ 2 * (n : ℝ) * R n) =O[atTop]
        (fun n : ℕ ↦ (2 * (n : ℝ)) * (n : ℝ) ^ (-9 / 2 : ℝ)) :=
      (Asymptotics.isBigO_refl (fun n : ℕ ↦ 2 * (n : ℝ)) atTop).mul
        Nat.isBigO_centralBinom_div_four_pow_expansion
    refine hmul.trans (Asymptotics.IsBigO.of_bound 2 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    have hcomb : (n : ℝ) * (n : ℝ) ^ (-9 / 2 : ℝ) = (n : ℝ) ^ (-7 / 2 : ℝ) := by
      rw [show (n : ℝ) * (n : ℝ) ^ (-9 / 2 : ℝ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-9 / 2 : ℝ) by
        rw [Real.rpow_one], ← Real.rpow_add hn_pos]
      norm_num
    have hle : (n : ℝ) ^ (-7 / 2 : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    calc
      2 * (n : ℝ) * (n : ℝ) ^ (-9 / 2 : ℝ)
        = 2 * ((n : ℝ) * (n : ℝ) ^ (-9 / 2 : ℝ)) := by ring
      _ = 2 * (n : ℝ) ^ (-7 / 2 : ℝ) := by rw [hcomb]
      _ ≤ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hle (by norm_num)
  have hP_bigO : P =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound (2 / Real.sqrt Real.pi) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hsqrt_pi : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hsqrt_n : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsqrt_pin : (0 : ℝ) < Real.sqrt (Real.pi * (n : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos Real.pi_pos hn_pos)
    have hpoly :
        |-1 / (8 * (n : ℝ)) + 1 / (128 * (n : ℝ) ^ 2) + 5 / (1024 * (n : ℝ) ^ 3)| ≤
          1 / (n : ℝ) := by
      have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
      have h1 : (1 : ℝ) / (128 * (n : ℝ) ^ 2) ≤ 1 / (128 * (n : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have h2 : (5 : ℝ) / (1024 * (n : ℝ) ^ 3) ≤ 5 / (1024 * (n : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have hpos1 : (0 : ℝ) ≤ 1 / (128 * (n : ℝ) ^ 2) := by positivity
      have hpos2 : (0 : ℝ) ≤ 5 / (1024 * (n : ℝ) ^ 3) := by positivity
      have hpos8 : (0 : ℝ) ≤ 1 / (8 * (n : ℝ)) := by positivity
      have h8 : (1 : ℝ) / (8 * (n : ℝ)) ≤ 1 / (n : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hn_pos (by linarith)
      have hsum : (1 : ℝ) / (128 * (n : ℝ)) + 5 / (1024 * (n : ℝ)) ≤ 1 / (n : ℝ) := by
        rw [show (1 : ℝ) / (128 * (n : ℝ)) + 5 / (1024 * (n : ℝ)) =
          (13 / 1024) * (1 / (n : ℝ)) by ring]
        nlinarith [one_div_pos.mpr hn_pos]
      rw [neg_div, abs_le]
      constructor <;> linarith
    have hrpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ := by
      rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), hrpow]
    dsimp only [P]
    rw [abs_mul, abs_of_pos (div_pos (by positivity) hsqrt_pin)]
    calc
      (2 * (n : ℝ) / Real.sqrt (Real.pi * (n : ℝ))) *
          |-1 / (8 * (n : ℝ)) + 1 / (128 * (n : ℝ) ^ 2) + 5 / (1024 * (n : ℝ) ^ 3)|
        ≤ (2 * (n : ℝ) / Real.sqrt (Real.pi * (n : ℝ))) * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hpoly (div_nonneg (by positivity) hsqrt_pin.le)
      _ = 2 / Real.sqrt Real.pi * (Real.sqrt (n : ℝ))⁻¹ := by
          rw [Real.sqrt_mul Real.pi_pos.le]
          field_simp [hn_pos.ne', hsqrt_pi.ne', hsqrt_n.ne']
  refine (hR_bigO.add hP_bigO).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pi : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_n : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_pin : (0 : ℝ) < Real.sqrt (Real.pi * (n : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos hn_pos)
  rw [expected_abs_netProfit_half_eq hn]
  have hpow4 : (4 : ℝ) ^ n = 2 * (2 : ℝ) ^ (2 * n - 1) := by
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul]
    conv_lhs => rw [h4, show 2 * n = (2 * n - 1) + 1 by omega, pow_succ]
    ring
  have hcb_eq : (n : ℝ) * (Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n - 1) =
      2 * (n : ℝ) * ((n.centralBinom : ℝ) / 4 ^ n) := by
    rw [Nat.centralBinom_eq_two_mul_choose, hpow4]
    have h2pow : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := by positivity
    field_simp [h2pow]
  have hlead_eq : 2 * Real.sqrt ((n : ℝ) / Real.pi) =
      2 * (n : ℝ) / Real.sqrt (Real.pi * (n : ℝ)) := by
    rw [Real.sqrt_div hn_pos.le Real.pi, Real.sqrt_mul Real.pi_pos.le]
    field_simp [hsqrt_pi.ne', hsqrt_n.ne']
    rw [Real.sq_sqrt hn_pos.le]
  dsimp only [R, P]
  rw [hcb_eq, hlead_eq]
  field_simp [hsqrt_pin.ne']
  ring

/-- Non-vacuity witness for positive normalized drift: there exists $p \in (1/2, 1)$ with
strictly positive normalized drift limit $(2p - 1) / \max(p, 1 - p) > 0$. -/
theorem exists_nondegenerate_constantAsymptotics_witness :
    ∃ (p : ℝ), 1 / 2 < p ∧ p < 1 ∧ (0 : ℝ) < (2 * p - 1) / max p (1 - p) := by
  exact ⟨3 / 4, by norm_num, by norm_num, by norm_num⟩

end CentralLimitAndRemarks

end Papers.arxiv_2506_08782
