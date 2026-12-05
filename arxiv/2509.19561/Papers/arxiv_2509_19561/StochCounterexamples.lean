module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Jalal Fadili, Vyacheslav
   Kungurtsev, "Inexact and Stochastic Gradient Optimization Algorithms with Inertia and Hessian
   Driven Damping", arXiv:2509.19561, https://arxiv.org/abs/2509.19561. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19561.StochasticRates

import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Noise-Condition Counterexamples for S-IGAHD

Formal counterexamples on `ℕ × Bool` with discrete probability measure `discMeasure` and
filtration `discFiltration` under standard Lean axioms showing:

* `Papers.«arxiv-2509.19561».counterexample_stoch_grad_exp_sum_under_ae_only_k2`:
  disproves total-expectation gradient summability `∑ s_k k^2 𝔼[‖∇f(x_k)‖^2] < ∞` and
  `∑ s_k k^2 𝔼[‖∇f(y_k)‖^2] < ∞` when `(s_k k σ_k)` is only almost-surely square-summable
  (`InEllPPlus ℱ μ 2`) rather than `L²(μ)`-summable, with explicit `L¹` integrability of every
  squared gradient norm.
* `Papers.«arxiv-2509.19561».counterexample_stoch_k2_prev_step_ratio`:
  disproves expectation conclusions `(i)`, `(ii)`, `(iii)` of `thm:conv_sto` and summability of
  `t_{k+1}² 𝔼[e_k]` when `(K_2)` weights `σ_{x⁻,k}` by `s_k k` rather than `s_{k-1} k` and
  `s_{k-1} / s_k` is unbounded.
-/

public noncomputable section

namespace Papers.arxiv_2509_19561

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### Discrete Probability Space and Shared Quadratic Objective Helpers -/

section DiscreteSpaceSetup

private lemma quadProblemStoch : ConvexSmoothProblem (fun z : ℝ ↦ z ^ 2 / 2) id 1 := by
  obtain ⟨_, _, hprob, _⟩ := trivialQuadInexactIGAHD; exact hprob

private lemma sqrt_quarter_stoch : √(1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private def discWeight (ω : ℕ × Bool) : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) ^ (ω.1 + 2)
private def discMeasure : Measure (ℕ × Bool) :=
  Measure.sum fun ω : ℕ × Bool ↦ discWeight ω • Measure.dirac ω

private lemma discMeasure_singleton (ω : ℕ × Bool) : discMeasure {ω} = discWeight ω := by
  unfold discMeasure
  rw [Measure.sum_apply _ (MeasurableSet.singleton ω), tsum_eq_single ω]
  · simp
  · intro ω' hne
    simp [Measure.dirac_apply' _ (MeasurableSet.singleton ω), Pi.single_eq_of_ne hne]

private lemma isProbabilityMeasure_discMeasure : IsProbabilityMeasure discMeasure := by
  refine ⟨?_⟩; unfold discMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ,
    show (fun ω : ℕ × Bool ↦ (discWeight ω • Measure.dirac ω) Set.univ) = discWeight by
      ext ω; simp,
    tsum_prod']
  have hinner : ∀ n : ℕ, ∑' b : Bool, discWeight (n, b) = (1 / 2 : ℝ≥0∞) ^ (n + 1) := fun n ↦ by
    rw [tsum_bool]; unfold discWeight; dsimp only
    rw [pow_succ, ← two_mul, mul_comm (2 : ℝ≥0∞), mul_assoc,
      show (1 / 2 : ℝ≥0∞) * 2 = 1 by
        rw [one_div, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top], mul_one]
  simp_rw [hinner, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  rw [show (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 by
      rw [ENNReal.sub_eq_of_eq_add (by simp)]; exact (ENNReal.add_halves 1).symm,
    one_div, inv_inv, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top]

private def discFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ × Bool)) where
  seq k :=
    { MeasurableSet' := fun S ↦ ∀ n : ℕ, k ≤ n + 1 → ((n, true) ∈ S ↔ (n, false) ∈ S)
      measurableSet_empty := fun _ _ ↦ Iff.rfl
      measurableSet_compl := fun _ hS n hn ↦ not_congr (hS n hn)
      measurableSet_iUnion := fun _ hf n hn ↦ by
        simp only [Set.mem_iUnion]; exact exists_congr fun i ↦ hf i n hn }
  mono' _ _ hkl _ hS n hn := hS n (hkl.trans hn)
  le' _ _ _ := MeasurableSet.of_discrete

private def discMy : ℕ → ℕ × Bool → ℝ
  | 0, _ => 0
  | m + 1, ω =>
      Set.indicator {(m, true)} (fun _ ↦ (2 : ℝ) ^ (m + 1)) ω +
        Set.indicator {(m, false)} (fun _ ↦ -((2 : ℝ) ^ (m + 1))) ω

private lemma stronglyMeasurable_discMy (k : ℕ) :
    StronglyMeasurable[discFiltration (k + 1)] (discMy k) := by
  cases k with
  | zero => exact stronglyMeasurable_const
  | succ m =>
      have hsing : ∀ b : Bool, MeasurableSet[discFiltration (m + 2)] {(m, b)} := fun b n hn ↦ by
        have hne : n ≠ m := by omega
        simp [hne]
      exact (stronglyMeasurable_const.indicator (hsing true)).add
        (stronglyMeasurable_const.indicator (hsing false))

private lemma memLp_discMy (k : ℕ) : MemLp (discMy k) 2 discMeasure := by
  have : IsProbabilityMeasure discMeasure := isProbabilityMeasure_discMeasure
  refine MemLp.of_bound Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable
    ((2 : ℝ) ^ k) (ae_of_all discMeasure fun ω ↦ ?_)
  cases k with
  | zero => simp [discMy]
  | succ m =>
      unfold discMy
      by_cases ht : ω = (m, true)
      · subst ht; simp
      · by_cases hf : ω = (m, false)
        · subst hf; simp
        · simp [Set.indicator_of_notMem, ht, hf]

private lemma condExp_discMy_eq_zero (k : ℕ) :
    discMeasure[discMy k | discFiltration k] =ᵐ[discMeasure] 0 := by
  have : IsProbabilityMeasure discMeasure := isProbabilityMeasure_discMeasure
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (discFiltration.le k)
    ((memLp_discMy k).integrable one_le_two) (fun _ _ _ ↦ integrableOn_zero) (fun S hS _ ↦ ?_)
    aestronglyMeasurable_zero
  simp only [Pi.zero_apply, integral_zero]
  cases k with
  | zero => simp [discMy]
  | succ m =>
      have hint (b : Bool) (c : ℝ) :
          IntegrableOn (Set.indicator {(m, b)} (fun _ ↦ c)) S discMeasure :=
        (integrableOn_const (hs := measure_ne_top _ _)).indicator (MeasurableSet.singleton _)
      have hind (b : Bool) (c : ℝ) :
          ∫ ω in S, Set.indicator {(m, b)} (fun _ ↦ c) ω ∂discMeasure =
            (discMeasure (S ∩ {(m, b)})).toReal * c := by
        rw [setIntegral_indicator (MeasurableSet.singleton _), setIntegral_const, Measure.real,
          smul_eq_mul]
      symm
      change ∫ ω in S, (Set.indicator {(m, true)} (fun _ ↦ (2 : ℝ) ^ (m + 1)) ω +
        Set.indicator {(m, false)} (fun _ ↦ -((2 : ℝ) ^ (m + 1))) ω) ∂discMeasure = 0
      rw [integral_add (hint true _) (hint false _), hind true, hind false]
      have hiff : (m, true) ∈ S ↔ (m, false) ∈ S := hS m le_rfl
      by_cases hm : (m, true) ∈ S
      · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hm),
          Set.inter_eq_right.2 (Set.singleton_subset_iff.2 (hiff.1 hm)),
          discMeasure_singleton, discMeasure_singleton]
        change (discWeight (m, true)).toReal * (2 : ℝ) ^ (m + 1) +
          (discWeight (m, true)).toReal * -((2 : ℝ) ^ (m + 1)) = 0
        ring
      · rw [Set.disjoint_iff_inter_eq_empty.1 (Set.disjoint_singleton_right.2 hm),
          Set.disjoint_iff_inter_eq_empty.1 (Set.disjoint_singleton_right.2 (mt hiff.2 hm))]
        simp

private lemma condSqNorm_discMy_eq (k : ℕ) (ω : ℕ × Bool) :
    condSqNorm (discFiltration k) discMeasure (discMy k) ω = ‖discMy k ω‖ ^ 2 := by
  have : IsProbabilityMeasure discMeasure := isProbabilityMeasure_discMeasure
  rw [condSqNorm_apply]
  have hmeas : StronglyMeasurable[discFiltration k] (fun ω' ↦ ‖discMy k ω'‖ ^ 2) := by
    cases k with
    | zero =>
        rw [show (fun ω' : ℕ × Bool ↦ ‖discMy 0 ω'‖ ^ 2) = 0 by ext; simp [discMy]]
        exact stronglyMeasurable_zero
    | succ m =>
        have hpow : ((2 : ℝ) ^ (m + 1)) ^ 2 = (4 : ℝ) ^ (m + 1) := by
          rw [← pow_mul, mul_comm (m + 1) 2, pow_mul]; norm_num
        have heq : (fun ω' : ℕ × Bool ↦ ‖discMy (m + 1) ω'‖ ^ 2) =
            Set.indicator {ω' : ℕ × Bool | ω'.1 = m} (fun _ ↦ (4 : ℝ) ^ (m + 1)) := by
          ext ⟨n, b⟩
          cases b <;> by_cases hnm : n = m
          · subst hnm; simp [discMy, Set.indicator_of_mem, hpow]
          · simp [discMy, Set.indicator_of_notMem, hnm]
          · subst hnm; simp [discMy, Set.indicator_of_mem, hpow]
          · simp [discMy, Set.indicator_of_notMem, hnm]
        rw [heq]; exact stronglyMeasurable_const.indicator fun _ _ ↦ by simp
  rw [condExp_of_stronglyMeasurable (discFiltration.le k) hmeas
    ((memLp_discMy k).integrable_norm_pow two_ne_zero), max_eq_right (sq_nonneg _)]

end DiscreteSpaceSetup

/-! ### Counterexample 5: Expectation Gradient Sum Under Almost-Sure-Only `(K_2)` -/

section StochGradCounterexample

private def discYStep (xPrev xCurr : ℝ) (k : ℕ) : ℝ :=
  xCurr + alphaCoeff 3 k * (xCurr - xPrev) - (1 / 16 : ℝ) * xCurr +
    ((1 / 16 : ℝ) * (1 - 1 / (k : ℝ))) * xPrev

private def discPair : ℕ → ℕ × Bool → ℝ × ℝ
  | 0, _ => (0, 0)
  | m + 1, ω => let p := discPair m ω
      (p.2, (3 / 4 : ℝ) * discYStep p.1 p.2 (m + 1) - (1 / 4 : ℝ) * discMy (m + 1) ω)

private def discX (k : ℕ) (ω : ℕ × Bool) : ℝ := (discPair k ω).1
private def discY : ℕ → ℕ × Bool → ℝ
  | 0, _ => 0
  | m + 1, ω => discYStep (discX m ω) (discX (m + 1) ω) (m + 1)

private lemma stronglyMeasurable_discY_of (m : ℕ)
    (hm : StronglyMeasurable[discFiltration m] (discX m))
    (hm1 : StronglyMeasurable[discFiltration (m + 1)] (discX (m + 1))) :
    StronglyMeasurable[discFiltration (m + 1)] (discY (m + 1)) := by
  have hm' := hm.mono (discFiltration.mono (Nat.le_succ m))
  exact (((hm1.add ((hm1.sub hm').const_mul _)).sub (hm1.const_mul _)).add (hm'.const_mul _))

private lemma stronglyMeasurable_discX :
    ∀ k : ℕ, StronglyMeasurable[discFiltration k] (discX k) ∧
      StronglyMeasurable[discFiltration (k + 1)] (discX (k + 1)) := fun k ↦ by
  induction k with
  | zero => exact ⟨stronglyMeasurable_const, stronglyMeasurable_const⟩
  | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hy := (stronglyMeasurable_discY_of m ih.1 ih.2).mono
        (discFiltration.mono (Nat.le_succ (m + 1)))
      exact (hy.const_mul _).sub ((stronglyMeasurable_discMy (m + 1)).const_mul _)

private lemma discX_eq_zero_of_le (n : ℕ) : ∀ j ≤ n + 1, discX j (n, true) = 0 := fun j ↦ by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      intro hle
      match j with
      | 0 => rfl
      | 1 => rfl
      | r + 2 =>
          have hmy : discMy (r + 1) (n, true) = 0 := by
            have hne : n ≠ r := by omega
            simp [discMy, Set.indicator_of_notMem, hne]
          change (3 / 4 : ℝ) * discYStep (discX r (n, true)) (discX (r + 1) (n, true)) (r + 1) -
            (1 / 4 : ℝ) * discMy (r + 1) (n, true) = 0
          rw [ih r (by omega) (by omega), ih (r + 1) (by omega) (by omega), hmy]
          unfold discYStep; ring

private lemma discX_spike (n : ℕ) :
    discX (n + 2) (n, true) = -(1 / 4 : ℝ) * (2 : ℝ) ^ (n + 1) := by
  have hy : discY (n + 1) (n, true) = 0 := by
    change discYStep (discX n (n, true)) (discX (n + 1) (n, true)) (n + 1) = 0
    rw [discX_eq_zero_of_le n n (Nat.le_succ n), discX_eq_zero_of_le n (n + 1) le_rfl]
    unfold discYStep; ring
  have hmy : discMy (n + 1) (n, true) = (2 : ℝ) ^ (n + 1) := by
    simp [discMy, Set.indicator_of_mem, Set.indicator_of_notMem]
  change (3 / 4 : ℝ) * discY (n + 1) (n, true) - (1 / 4 : ℝ) * discMy (n + 1) (n, true) = _
  rw [hy, hmy]; ring

private lemma discY_spike_sq_ge {n : ℕ} (hn : 2 ≤ n) :
    (discX (n + 2) (n, true)) ^ 2 ≤ (discY (n + 2) (n, true)) ^ 2 := by
  have hy_eq : discY (n + 2) (n, true) =
      (1 + alphaCoeff 3 (n + 2) - 1 / 16) * discX (n + 2) (n, true) := by
    change discYStep (discX (n + 1) (n, true)) (discX (n + 2) (n, true)) (n + 2) = _
    rw [discX_eq_zero_of_le n (n + 1) le_rfl]; unfold discYStep; ring
  have hcoeff : (1 : ℝ) ≤ 1 + alphaCoeff 3 (n + 2) - 1 / 16 := by
    rw [alphaCoeff_of_pos 3 (by omega)]
    have hn4 : (4 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n + 2)
    have hdiv : (3 : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  rw [hy_eq, mul_pow]
  have : (1 : ℝ) ≤ (1 + alphaCoeff 3 (n + 2) - 1 / 16) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (discX (n + 2) (n, true))]

private lemma disc_spike_not_summable {g : ℕ → ℕ × Bool → ℝ}
    (hg : ∀ k, Integrable (fun ω ↦ ‖id (g k ω)‖ ^ 2) discMeasure)
    (hsq : ∀ n ≥ 2, (discX (n + 2) (n, true)) ^ 2 ≤ (g (n + 2) (n, true)) ^ 2) :
    ¬ Summable (fun k : ℕ ↦ (1 / 4 : ℝ) * (k : ℝ) ^ 2 *
      ∫ ω, ‖id (g k ω)‖ ^ 2 ∂discMeasure) := by
  intro hsum
  have hge : ∀ k : ℕ, 4 ≤ k → 1 ≤ (1 / 4 : ℝ) * (k : ℝ) ^ 2 *
      ∫ ω, ‖id (g k ω)‖ ^ 2 ∂discMeasure := fun k hk ↦ by
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    have hn : 2 ≤ n := by omega
    have hle := setIntegral_le_integral (s := {(n, true)}) (hg (n + 2))
      (ae_of_all discMeasure fun _ ↦ sq_nonneg _)
    have hcongr : ∫ ω in {(n, true)}, ‖id (g (n + 2) ω)‖ ^ 2 ∂discMeasure =
        ∫ _ in {(n, true)}, (g (n + 2) (n, true)) ^ 2 ∂discMeasure :=
      setIntegral_congr_fun (MeasurableSet.singleton _) fun ω hω ↦ by
        rw [mem_singleton_iff.1 hω, id_eq, Real.norm_eq_abs, sq_abs]
    rw [hcongr, setIntegral_const, Measure.real, discMeasure_singleton, smul_eq_mul,
      show (discWeight (n, true)).toReal = (1 / 2 : ℝ) ^ (n + 2) by
        unfold discWeight; simp [ENNReal.toReal_pow]] at hle
    have hlow : (1 / 2 : ℝ) ^ (n + 2) * (-(1 / 4 : ℝ) * (2 : ℝ) ^ (n + 1)) ^ 2 ≤
        ∫ ω, ‖id (g (n + 2) ω)‖ ^ 2 ∂discMeasure :=
      (mul_le_mul_of_nonneg_left (by rw [← discX_spike n]; exact hsq n hn) (by positivity)).trans
        hle
    have hval : (1 / 2 : ℝ) ^ (n + 2) * (-(1 / 4 : ℝ) * (2 : ℝ) ^ (n + 1)) ^ 2 =
        (2 : ℝ) ^ n / 16 := by
      have hpow2 : ((2 : ℝ) ^ (n + 1)) ^ 2 = 4 * (4 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm (n + 1) 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ']
      have hmul : (1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n = (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      rw [mul_pow, hpow2, pow_succ, pow_succ]
      linarith [show (1 / 2 : ℝ) ^ n * (1 / 2) * (1 / 2) *
        ((-(1 / 4 : ℝ)) ^ 2 * (4 * (4 : ℝ) ^ n)) = ((1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n) / 16 by ring]
    rw [hval] at hlow
    have h2n : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
      linarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hn]
    have hk4 : (4 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n + 2)
    have := mul_le_mul_of_nonneg_left hlow
      (show (0 : ℝ) ≤ (1 / 4 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 2 by positivity)
    nlinarith
  have h10 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    hsum.tendsto_atTop_zero (eventually_atTop.2 ⟨4, hge⟩)
  linarith

/-- Stochastic counterexample showing that total-expectation gradient summability
`∑ s_k k^2 𝔼[‖∇f(x_k)‖^2] < ∞` and `∑ s_k k^2 𝔼[‖∇f(y_k)‖^2] < ∞` both fail when
`(s_k k σ_k)` is only almost-surely square-summable (`InEllPPlus ℱ μ 2`) rather than
`L²(μ)`-summable, even with constant step-size `s = 1 / 4`, `β = 1 / 8`, `α = 3`, and
genuinely `L¹`-integrable squared gradient norms at every iteration. -/
theorem counterexample_stoch_grad_exp_sum_under_ae_only_k2 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure[mΩ] Ω)
      (ℱ : Filtration ℕ mΩ) (𝒢 : ℕ → MeasurableSpace Ω)
      (x y Gx GxPrev Gy My : ℕ → Ω → ℝ),
      let s : ℕ → ℝ := fun _ ↦ 1 / 4
      let β : ℕ → ℝ := fun _ ↦ 1 / 8
      IsProbabilityMeasure μ ∧
      ConvexSmoothProblem (fun z : ℝ ↦ z ^ 2 / 2) id 1 ∧
      IsStochIGAHD ℱ 𝒢 μ id x y Gx GxPrev Gy 0 0 My s β 3 1 ∧
      (∀ k, β k = (1 / 2 : ℝ) * √(s k) / 2) ∧
      InEllPPlus ℱ μ 2 (fun k ω ↦ s k * (k : ℝ) * condStd (ℱ k) μ (0 : Ω → ℝ) ω) ∧
      InEllPPlus ℱ μ 2 (fun k ω ↦ s k * (k : ℝ) * condStd (ℱ k) μ (My k) ω) ∧
      (∀ k, Integrable (fun ω ↦ ‖id (x k ω)‖ ^ 2) μ) ∧
      (∀ k, Integrable (fun ω ↦ ‖id (y k ω)‖ ^ 2) μ) ∧
      ¬ Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ∫ ω, ‖id (x k ω)‖ ^ 2 ∂μ) ∧
      ¬ Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ∫ ω, ‖id (y k ω)‖ ^ 2 ∂μ) := by
  have : IsProbabilityMeasure discMeasure := isProbabilityMeasure_discMeasure
  have hS : IsStochIGAHD discFiltration (fun k ↦ discFiltration k) discMeasure id
      discX discY discX (fun k ↦ discX (k - 1)) (fun k ω ↦ discY k ω + discMy k ω)
      0 0 discMy (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 8) 3 1 := by
    refine ⟨le_rfl, rfl, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ le_rfl,
      fun _ ↦ ⟨by norm_num, by rw [sqrt_quarter_stoch]; norm_num⟩,
      fun k hk ω ↦ ?_, fun k hk ω ↦ ?_, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
      fun _ _ ↦ by simp, fun k ↦ ⟨le_rfl, discFiltration.mono (Nat.le_succ k)⟩,
      fun k ↦ (stronglyMeasurable_discX k).1,
      fun k ↦ match k with
        | 0 => stronglyMeasurable_const
        | m + 1 => stronglyMeasurable_discY_of m (stronglyMeasurable_discX m).1
            (stronglyMeasurable_discX m).2,
      fun _ ↦ stronglyMeasurable_zero, fun _ ↦ stronglyMeasurable_zero,
      stronglyMeasurable_discMy, MemLp.zero,
      fun k ↦ ⟨MemLp.zero, MemLp.zero, memLp_discMy k⟩,
      fun _ ↦ by simp, fun _ ↦ by simp, condExp_discMy_eq_zero, fun k ↦ by
        rw [show (fun ω : ℕ × Bool ↦ ⟪(0 : ℕ → ℕ × Bool → ℝ) k ω,
          (0 : ℕ → ℕ × Bool → ℝ) k ω⟫_ℝ) = 0 by ext; simp]; simp⟩
    · cases k with
      | zero => omega
      | succ m =>
          change discYStep (discX m ω) (discX (m + 1) ω) (m + 1) = _
          unfold discYStep; rw [sqrt_quarter_stoch]; simp only [smul_eq_mul, Nat.add_sub_cancel]
          ring
    · cases k with
      | zero => omega
      | succ m =>
          change (3 / 4 : ℝ) * discY (m + 1) ω - (1 / 4 : ℝ) * discMy (m + 1) ω = _
          simp only [smul_eq_mul]; ring
  have hintX : ∀ k, Integrable (fun ω ↦ ‖id (discX k ω)‖ ^ 2) discMeasure := fun k ↦
    (hS.memLp_x quadProblemStoch.hasLipschitzGrad k).integrable_norm_pow two_ne_zero
  have hintY : ∀ k, Integrable (fun ω ↦ ‖id (discY k ω)‖ ^ 2) discMeasure := fun k ↦ by
    cases k with
    | zero =>
        rw [show (fun ω : ℕ × Bool ↦ ‖id (discY 0 ω)‖ ^ 2) = 0 by ext; simp [discY]]
        exact integrable_zero _ _ _
    | succ m =>
        exact (hS.memLp_y quadProblemStoch.hasLipschitzGrad (Nat.succ_pos m)).integrable_norm_pow
          two_ne_zero
  have hEll : ∀ (M : ℕ → ℕ × Bool → ℝ),
      InEllPlus discFiltration
        (fun k ω ↦ (1 / 4 : ℝ) * (k : ℝ) * condStd (discFiltration k) discMeasure (M k) ω) :=
    fun M ↦ inEllPlus_iff.2 ⟨fun k ↦ (stronglyMeasurable_condStd _ _ _).const_mul _,
      fun k ω ↦ mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k))
        (condStd_nonneg _ _ _ _)⟩
  refine ⟨ℕ × Bool, inferInstance, discMeasure, discFiltration, fun k ↦ discFiltration k,
    discX, discY, discX, fun k ↦ discX (k - 1), fun k ω ↦ discY k ω + discMy k ω, discMy,
    isProbabilityMeasure_discMeasure, quadProblemStoch, hS,
    fun _ ↦ by rw [sqrt_quarter_stoch]; norm_num, ?_, ?_, hintX, hintY,
    disc_spike_not_summable hintX (fun _ _ ↦ le_rfl),
    disc_spike_not_summable hintY (fun _ hn ↦ discY_spike_sq_ge hn)⟩
  · refine inEllPPlus_iff.2 ⟨by norm_num, hEll 0, ae_of_all discMeasure fun ω ↦ ?_⟩
    rw [show (fun k : ℕ ↦ ((1 / 4 : ℝ) * (k : ℝ) *
        condStd (discFiltration k) discMeasure (0 : ℕ × Bool → ℝ) ω) ^ (2 : ℝ)) = 0 by
      ext k; rw [condStd_apply, condSqNorm_apply]
      rw [show (fun ω' : ℕ × Bool ↦ ‖(0 : ℕ × Bool → ℝ) ω'‖ ^ 2) = 0 by ext; simp, condExp_zero]
      simp]
    exact summable_zero
  · refine inEllPPlus_iff.2 ⟨by norm_num, hEll discMy, ae_of_all discMeasure fun ω ↦ ?_⟩
    refine summable_of_ne_finset_zero (s := {ω.1 + 1}) fun k hk ↦ ?_
    have hne : k ≠ ω.1 + 1 := by simpa using hk
    rw [condStd_apply, condSqNorm_discMy_eq]
    have hmy0 : discMy k ω = 0 := by
      cases k with
      | zero => rfl
      | succ m =>
          rcases ω with ⟨n, b⟩
          have hnm : n ≠ m := by omega
          simp [discMy, Set.indicator_of_notMem, hnm]
    rw [hmy0]; simp

end StochGradCounterexample

/-! ### Counterexample 6: Literal `s_k`-Weighted `(K_2)` Fails Without `s_{k-1} ≤ C s_k` -/

section K2StepRatioCounterexample

private def k2Step (k : ℕ) : ℝ := (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (3 ^ (k / 2))

private lemma k2Step_pos (k : ℕ) : 0 < k2Step k := by unfold k2Step; positivity

private lemma k2Step_le_quarter (k : ℕ) : k2Step k ≤ 1 / 4 := by
  unfold k2Step
  have h1 : (1 / 2 : ℝ) ^ (3 ^ (k / 2)) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private lemma k2Step_succ_le (k : ℕ) : k2Step (k + 1) ≤ k2Step k := by
  unfold k2Step
  refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_)
    (by norm_num)
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

private def k2Beta (k : ℕ) : ℝ := √(k2Step k) / 4

private def k2Scale (k : ℕ) : ℝ :=
  if Even k ∧ 2 ≤ k then 1 / ((2 : ℝ) ^ (k / 2) * (k : ℝ) ^ 2 * k2Step k) else 0

private def k2MxPrev (k : ℕ) (ω : ℕ × Bool) : ℝ := k2Scale k * discMy k ω

private lemma stronglyMeasurable_k2MxPrev (k : ℕ) :
    StronglyMeasurable[discFiltration (k + 1)] (k2MxPrev k) :=
  (stronglyMeasurable_discMy k).const_mul (k2Scale k)

private lemma memLp_k2MxPrev (k : ℕ) : MemLp (k2MxPrev k) 2 discMeasure :=
  (memLp_discMy k).const_smul (k2Scale k)

private lemma condExp_k2MxPrev_eq_zero (k : ℕ) :
    discMeasure[k2MxPrev k | discFiltration k] =ᵐ[discMeasure] 0 := by
  have : IsProbabilityMeasure discMeasure := isProbabilityMeasure_discMeasure
  change discMeasure[fun ω ↦ k2Scale k • discMy k ω | discFiltration k] =ᵐ[discMeasure] 0
  refine (condExp_smul (k2Scale k) (discMy k) (discFiltration k)).trans ?_
  filter_upwards [condExp_discMy_eq_zero k] with ω hω
  simp [hω]

private lemma condSqNorm_k2MxPrev_eq (k : ℕ) (ω : ℕ × Bool) :
    condSqNorm (discFiltration k) discMeasure (k2MxPrev k) ω = ‖k2MxPrev k ω‖ ^ 2 := by
  have : IsProbabilityMeasure discMeasure := isProbabilityMeasure_discMeasure
  rw [condSqNorm_apply]
  have heq : (fun ω' : ℕ × Bool ↦ ‖k2MxPrev k ω'‖ ^ 2) =
      fun ω' : ℕ × Bool ↦ k2Scale k ^ 2 * ‖discMy k ω'‖ ^ 2 := by
    ext ω'; simp [k2MxPrev, mul_pow]
  have hmeas : StronglyMeasurable[discFiltration k] (fun ω' ↦ ‖discMy k ω'‖ ^ 2) := by
    have hinv : (fun ω' : ℕ × Bool ↦ ‖discMy k ω'‖ ^ 2) =
        condSqNorm (discFiltration k) discMeasure (discMy k) := by
      ext ω'; exact (condSqNorm_discMy_eq k ω').symm
    rw [hinv]
    exact stronglyMeasurable_condSqNorm (discFiltration k) discMeasure (discMy k)
  rw [heq, condExp_of_stronglyMeasurable (discFiltration.le k) (hmeas.const_mul _)
    (((memLp_discMy k).integrable_norm_pow two_ne_zero).const_mul _),
    max_eq_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)), (congr_fun heq ω).symm]

private lemma integral_discMy_sq (r : ℕ) :
    ∫ ω, ‖discMy (r + 1) ω‖ ^ 2 ∂discMeasure = (2 : ℝ) ^ (r + 1) := by
  have : IsProbabilityMeasure discMeasure := isProbabilityMeasure_discMeasure
  have hsq : (fun ω : ℕ × Bool ↦ ‖discMy (r + 1) ω‖ ^ 2) = fun ω ↦
      Set.indicator {(r, true)} (fun _ ↦ ((2 : ℝ) ^ (r + 1)) ^ 2) ω +
        Set.indicator {(r, false)} (fun _ ↦ ((2 : ℝ) ^ (r + 1)) ^ 2) ω := by
    ext ⟨n, b⟩
    cases b <;> by_cases hnm : n = r
    · subst hnm; simp [discMy, Set.indicator_of_mem]
    · simp [discMy, Set.indicator_of_notMem, hnm]
    · subst hnm; simp [discMy, Set.indicator_of_mem]
    · simp [discMy, Set.indicator_of_notMem, hnm]
  have hi (b : Bool) : Integrable
      (Set.indicator {(r, b)} (fun _ ↦ ((2 : ℝ) ^ (r + 1)) ^ 2)) discMeasure :=
    (integrable_const _).indicator (MeasurableSet.singleton _)
  rw [hsq, integral_add (hi true) (hi false), integral_indicator (MeasurableSet.singleton _),
    integral_indicator (MeasurableSet.singleton _), setIntegral_const, setIntegral_const,
    Measure.real, Measure.real, discMeasure_singleton, discMeasure_singleton]
  have hwt : (discWeight (r, true)).toReal = (1 / 2 : ℝ) ^ (r + 2) := by
    unfold discWeight; simp [ENNReal.toReal_pow]
  have hwf : (discWeight (r, false)).toReal = (1 / 2 : ℝ) ^ (r + 2) := by
    unfold discWeight; simp [ENNReal.toReal_pow]
  have hpow2 : ((2 : ℝ) ^ (r + 1)) ^ 2 = (2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (r + 1) := by ring
  have hcan : (1 / 2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (r + 1) = 1 := by
    rw [← mul_pow]; norm_num
  rw [hwt, hwf, smul_eq_mul, pow_succ (1 / 2 : ℝ) (r + 1), hpow2]
  rw [show (1 / 2 : ℝ) ^ (r + 1) * (1 / 2) * ((2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (r + 1)) +
      (1 / 2 : ℝ) ^ (r + 1) * (1 / 2) * ((2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (r + 1)) =
      ((1 / 2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (r + 1)) * (2 : ℝ) ^ (r + 1) by ring, hcan, one_mul]

private lemma integral_k2MxPrev_sq_even (m : ℕ) :
    ∫ ω, ‖k2MxPrev (2 * m + 2) ω‖ ^ 2 ∂discMeasure =
      1 / (((2 * m + 2 : ℕ) : ℝ) ^ 4 * k2Step (2 * m + 2) ^ 2) := by
  have heq : (fun ω ↦ ‖k2MxPrev (2 * m + 2) ω‖ ^ 2) =
      fun ω ↦ k2Scale (2 * m + 2) ^ 2 * ‖discMy (2 * m + 2) ω‖ ^ 2 := by
    ext ω; simp [k2MxPrev, mul_pow]
  rw [heq, integral_const_mul, show 2 * m + 2 = (2 * m + 1) + 1 by omega,
    integral_discMy_sq (2 * m + 1)]
  have hsc : k2Scale (2 * m + 2) =
      1 / ((2 : ℝ) ^ (m + 1) * (((2 * m + 2 : ℕ) : ℝ) ^ 2 * k2Step (2 * m + 2))) := by
    unfold k2Scale
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨m + 1, by omega⟩, by omega⟩),
      show (2 * m + 2) / 2 = m + 1 by omega]
    ring
  have hpow : (2 : ℝ) ^ (2 * m + 1 + 1) = ((2 : ℝ) ^ (m + 1)) ^ 2 := by
    rw [show 2 * m + 1 + 1 = (m + 1) * 2 by omega, pow_mul]
  rw [hsc, hpow]
  have hs_ne : k2Step (2 * m + 2) ≠ 0 := (k2Step_pos _).ne'
  have hk_ne : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2_ne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  field_simp [hs_ne, hk_ne, h2_ne]

private def k2YStep (xPrev xCurr mxPrev : ℝ) (k : ℕ) : ℝ :=
  xCurr + alphaCoeff 4 k * (xCurr - xPrev) - (k2Step k / 4) * xCurr +
    ((k2Step (k - 1) / 4) * (1 - 1 / (k : ℝ))) * (xPrev + mxPrev)

private def k2Pair : ℕ → ℕ × Bool → ℝ × ℝ
  | 0, _ => (0, 0)
  | m + 1, ω => let p := k2Pair m ω
      (p.2, (1 - k2Step (m + 1)) * k2YStep p.1 p.2 (k2MxPrev (m + 1) ω) (m + 1))

private def k2X (k : ℕ) (ω : ℕ × Bool) : ℝ := (k2Pair k ω).1

private def k2Y : ℕ → ℕ × Bool → ℝ
  | 0, _ => 0
  | m + 1, ω => k2YStep (k2X m ω) (k2X (m + 1) ω) (k2MxPrev (m + 1) ω) (m + 1)

private lemma stronglyMeasurable_k2Y_of (m : ℕ)
    (hm : StronglyMeasurable[discFiltration m] (k2X m))
    (hm1 : StronglyMeasurable[discFiltration (m + 1)] (k2X (m + 1))) :
    StronglyMeasurable[discFiltration (m + 2)] (k2Y (m + 1)) := by
  have hm' := hm.mono (discFiltration.mono (by omega : m ≤ m + 2))
  have hm1' := hm1.mono (discFiltration.mono (Nat.le_succ (m + 1)))
  have hmxp := stronglyMeasurable_k2MxPrev (m + 1)
  exact (((hm1'.add ((hm1'.sub hm').const_mul _)).sub (hm1'.const_mul _)).add
    ((hm'.add hmxp).const_mul _))

private lemma stronglyMeasurable_k2X :
    ∀ k : ℕ, StronglyMeasurable[discFiltration k] (k2X k) ∧
      StronglyMeasurable[discFiltration (k + 1)] (k2X (k + 1)) := fun k ↦ by
  induction k with
  | zero => exact ⟨stronglyMeasurable_const, stronglyMeasurable_const⟩
  | succ m ih =>
      refine ⟨ih.2, ?_⟩
      exact (stronglyMeasurable_k2Y_of m ih.1 ih.2).const_mul _

private lemma k2X_eq_zero_of_le (n : ℕ) : ∀ j ≤ 2 * n + 2, k2X j (2 * n + 1, true) = 0 :=
    fun j ↦ by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      intro hle
      match j with
      | 0 => rfl
      | 1 => rfl
      | r + 2 =>
          have hmy0 : discMy (r + 1) (2 * n + 1, true) = 0 := by
            have hne : r ≠ 2 * n + 1 := by omega
            simp [discMy, Set.indicator_of_notMem, hne]
          have hmxp0 : k2MxPrev (r + 1) (2 * n + 1, true) = 0 := by
            simp [k2MxPrev, hmy0]
          change (1 - k2Step (r + 1)) *
            k2YStep (k2X r (2 * n + 1, true)) (k2X (r + 1) (2 * n + 1, true))
              (k2MxPrev (r + 1) (2 * n + 1, true)) (r + 1) = 0
          rw [ih r (by omega) (by omega), ih (r + 1) (by omega) (by omega), hmxp0]
          unfold k2YStep; ring

private lemma k2Step_ratio_pow (n : ℕ) :
    k2Step (2 * n + 1) ^ 2 / k2Step (2 * n + 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ (3 ^ n) := by
  have h1 : k2Step (2 * n + 1) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (3 ^ n) := by
    unfold k2Step; rw [show (2 * n + 1) / 2 = n by omega]
  have h2 : k2Step (2 * n + 2) =
      (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (3 ^ n)) ^ 2 * (1 / 2 : ℝ) ^ (3 ^ n) := by
    unfold k2Step
    rw [show (2 * n + 2) / 2 = n + 1 by omega, pow_succ,
      show 3 ^ n * 3 = 3 ^ n * 2 + 3 ^ n by omega, pow_add, pow_mul]; ring
  rw [h1, h2, mul_pow]
  have ha : (1 / 2 : ℝ) ^ (3 ^ n) ≠ 0 := by positivity
  field_simp [ha]
  rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]

private lemma pow_three_ge_linear {n : ℕ} (hn : 4 ≤ n) : 5 * n + 17 ≤ 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      rw [pow_succ']
      omega

private lemma two_mul_add_two_pow_four_le (n : ℕ) :
    ((2 * n + 2 : ℕ) : ℝ) ^ 4 ≤ (2 : ℝ) ^ (4 * n + 8) := by
  have h2n : 2 * n + 2 ≤ 2 ^ (n + 2) := by
    have := Nat.lt_two_pow_self (n := n + 1)
    rw [pow_succ']
    omega
  have hpow : ((2 * n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by exact_mod_cast h2n
  have h4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hpow 4
  rw [← pow_mul, show (n + 2) * 4 = 4 * n + 8 by omega] at h4
  exact h4

private lemma k2_y_spike_ge (n : ℕ) :
    (2 : ℝ) ^ (n + 1) * k2Step (2 * n + 1) /
        (8 * ((2 * n + 2 : ℕ) : ℝ) ^ 2 * k2Step (2 * n + 2)) ≤
      k2Y (2 * n + 2) (2 * n + 1, true) := by
  have hy_eq : k2Y (2 * n + 2) (2 * n + 1, true) =
      (k2Step (2 * n + 1) / 4) * (1 - 1 / ((2 * n + 2 : ℕ) : ℝ)) *
        k2MxPrev (2 * n + 2) (2 * n + 1, true) := by
    change k2YStep (k2X (2 * n + 1) (2 * n + 1, true))
      (k2X (2 * n + 2) (2 * n + 1, true))
      (k2MxPrev (2 * n + 2) (2 * n + 1, true)) (2 * n + 2) = _
    rw [k2X_eq_zero_of_le n (2 * n + 1) (by omega), k2X_eq_zero_of_le n (2 * n + 2) le_rfl]
    unfold k2YStep; simp [show 2 * n + 2 - 1 = 2 * n + 1 by omega]
  have hmy : discMy (2 * n + 2) (2 * n + 1, true) = (2 : ℝ) ^ (2 * n + 2) := by
    simp [discMy, Set.indicator_of_mem, Set.indicator_of_notMem]
  have hmxp : k2MxPrev (2 * n + 2) (2 * n + 1, true) =
      (2 : ℝ) ^ (n + 1) / (((2 * n + 2 : ℕ) : ℝ) ^ 2 * k2Step (2 * n + 2)) := by
    rw [k2MxPrev, hmy]
    unfold k2Scale
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨n + 1, by omega⟩, by omega⟩),
      show (2 * n + 2) / 2 = n + 1 by omega]
    have hpow : (2 : ℝ) ^ (2 * n + 2) = (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) := by
      rw [← pow_add, show (n + 1) + (n + 1) = 2 * n + 2 by omega]
    rw [hpow]
    have hs_ne : k2Step (2 * n + 2) ≠ 0 := (k2Step_pos _).ne'
    have hk_ne : ((2 * n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2_ne : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    field_simp [hs_ne, hk_ne, h2_ne]
  have h1sub : (1 / 2 : ℝ) ≤ 1 - 1 / ((2 * n + 2 : ℕ) : ℝ) := by
    have h2 : (2 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * n + 2)
    have : 1 / ((2 * n + 2 : ℕ) : ℝ) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
    linarith
  have h8 : (2 : ℝ) ^ (n + 1) * k2Step (2 * n + 1) /
      (8 * ((2 * n + 2 : ℕ) : ℝ) ^ 2 * k2Step (2 * n + 2)) =
      (k2Step (2 * n + 1) / 4) * (1 / 2 : ℝ) *
        ((2 : ℝ) ^ (n + 1) / (((2 * n + 2 : ℕ) : ℝ) ^ 2 * k2Step (2 * n + 2))) := by ring
  have hs2_nn : 0 ≤ k2Step (2 * n + 2) := (k2Step_pos _).le
  rw [hy_eq, hmxp, h8]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1sub (div_nonneg (k2Step_pos _).le (by norm_num)))
    (by positivity)

private lemma k2_spike_term_ge_two_pow {n : ℕ} (hn : 4 ≤ n) :
    (2 : ℝ) ^ n ≤ ((2 * n + 2 : ℕ) : ℝ) ^ 2 *
      (k2Step (2 * n + 2) * ((1 / 2 : ℝ) ^ (2 * n + 3) *
        (k2Y (2 * n + 2) (2 * n + 1, true)) ^ 2)) := by
  have hy_low := k2_y_spike_ge n
  have hs1_nn : 0 ≤ k2Step (2 * n + 1) := (k2Step_pos _).le
  have hs2_nn : 0 ≤ k2Step (2 * n + 2) := (k2Step_pos _).le
  have hlow_nn : 0 ≤ (2 : ℝ) ^ (n + 1) * k2Step (2 * n + 1) /
      (8 * ((2 * n + 2 : ℕ) : ℝ) ^ 2 * k2Step (2 * n + 2)) := by positivity
  have hysq := pow_le_pow_left₀ hlow_nn hy_low 2
  have hk_ne : ((2 * n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hs_ne : k2Step (2 * n + 2) ≠ 0 := (k2Step_pos _).ne'
  have hident : ((2 * n + 2 : ℕ) : ℝ) ^ 2 * (k2Step (2 * n + 2) * ((1 / 2 : ℝ) ^ (2 * n + 3) *
      ((2 : ℝ) ^ (n + 1) * k2Step (2 * n + 1) /
        (8 * ((2 * n + 2 : ℕ) : ℝ) ^ 2 * k2Step (2 * n + 2))) ^ 2)) =
      (1 / 512 : ℝ) * (2 : ℝ) ^ (3 ^ n) / ((2 * n + 2 : ℕ) : ℝ) ^ 2 := by
    have hr' : k2Step (2 * n + 1) ^ 2 =
        (1 / 4 : ℝ) * (2 : ℝ) ^ (3 ^ n) * k2Step (2 * n + 2) :=
      (div_eq_iff hs_ne).1 (k2Step_ratio_pow n)
    have hpow2 : (1 / 2 : ℝ) ^ (2 * n + 3) * ((2 : ℝ) ^ (n + 1)) ^ 2 = 1 / 2 := by
      rw [← pow_mul, show (n + 1) * 2 = 2 * n + 2 by omega,
        show 2 * n + 3 = (2 * n + 2) + 1 by omega, pow_succ, mul_assoc, mul_comm (1 / 2 : ℝ),
        ← mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, one_mul]
    have hsep : ((2 * n + 2 : ℕ) : ℝ) ^ 2 * (k2Step (2 * n + 2) * ((1 / 2 : ℝ) ^ (2 * n + 3) *
        ((2 : ℝ) ^ (n + 1) * k2Step (2 * n + 1) /
          (8 * ((2 * n + 2 : ℕ) : ℝ) ^ 2 * k2Step (2 * n + 2))) ^ 2)) =
        ((1 / 2 : ℝ) ^ (2 * n + 3) * ((2 : ℝ) ^ (n + 1)) ^ 2) *
          (k2Step (2 * n + 1) ^ 2) / (64 * ((2 * n + 2 : ℕ) : ℝ) ^ 2 * k2Step (2 * n + 2)) := by
      field_simp [hk_ne, hs_ne]; ring
    rw [hsep, hpow2, hr']
    field_simp [hk_ne, hs_ne]; ring
  have hbig : (2 : ℝ) ^ n ≤
      (1 / 512 : ℝ) * (2 : ℝ) ^ (3 ^ n) / ((2 * n + 2 : ℕ) : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 2)
      nlinarith
    have hsq2 : ((2 * n + 2 : ℕ) : ℝ) ^ 2 ≤ ((2 * n + 2 : ℕ) : ℝ) ^ 4 := by
      nlinarith [sq_nonneg ((2 * n + 2 : ℕ) : ℝ)]
    have h512_ge : (512 : ℝ) * ((2 * n + 2 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ n ≤
        (2 : ℝ) ^ (3 ^ n) := by
      calc (512 : ℝ) * ((2 * n + 2 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ n
          ≤ (512 : ℝ) * ((2 * n + 2 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq2 (by norm_num))
              (by positivity)
        _ ≤ (2 : ℝ) ^ (9 : ℕ) * (2 : ℝ) ^ (4 * n + 8) * (2 : ℝ) ^ n := by
            rw [show (2 : ℝ) ^ (9 : ℕ) = 512 by norm_num]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (two_mul_add_two_pow_four_le n) (by positivity))
              (by positivity)
        _ = (2 : ℝ) ^ (5 * n + 17) := by
            rw [← pow_add, ← pow_add, show 9 + (4 * n + 8) + n = 5 * n + 17 by omega]
        _ ≤ (2 : ℝ) ^ (3 ^ n) := pow_le_pow_right₀ (by norm_num) (pow_three_ge_linear hn)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hmono : ((2 * n + 2 : ℕ) : ℝ) ^ 2 * (k2Step (2 * n + 2) * ((1 / 2 : ℝ) ^ (2 * n + 3) *
      ((2 : ℝ) ^ (n + 1) * k2Step (2 * n + 1) /
        (8 * ((2 * n + 2 : ℕ) : ℝ) ^ 2 * k2Step (2 * n + 2))) ^ 2)) ≤
      ((2 * n + 2 : ℕ) : ℝ) ^ 2 * (k2Step (2 * n + 2) * ((1 / 2 : ℝ) ^ (2 * n + 3) *
        (k2Y (2 * n + 2) (2 * n + 1, true)) ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hysq (by positivity)) (k2Step_pos _).le) (by positivity)
  linarith [hbig, hident, hmono]

private lemma two_mul_add_three_le_two_pow {n : ℕ} (hn : 4 ≤ n) : 2 * n + 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      rw [pow_succ']
      omega

/-- Stochastic counterexample showing that the literal `s_k`-weighted `(K_2)` assumption on
`MxPrev` (weighting `σ_{x⁻,k}` by `s_k k` rather than `s_{k-1} k`) does not yield any of the
expectation conclusions (i), (ii), (iii) of `thm:conv_sto` or summability of the Lyapunov error
series when `s_{k-1} / s_k` is unbounded (`α = 4 > 3`, `β_k = √s_k / 4`). -/
theorem counterexample_stoch_k2_prev_step_ratio :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure[mΩ] Ω)
      (ℱ : Filtration ℕ mΩ) (𝒢 : ℕ → MeasurableSpace Ω)
      (x y Gx GxPrev Gy MxPrev : ℕ → Ω → ℝ) (s β : ℕ → ℝ),
      IsProbabilityMeasure μ ∧
      ConvexSmoothProblem (fun z : ℝ ↦ z ^ 2 / 2) id 1 ∧
      IsStochIGAHD ℱ 𝒢 μ id x y Gx GxPrev Gy 0 MxPrev 0 s β 4 1 ∧
      (∀ k, β k = (1 / 2 : ℝ) * √(s k) / 2) ∧
      InEllPPlus ℱ μ 2 (fun k ω ↦ s k * (k : ℝ) * condStd (ℱ k) μ (MxPrev k) ω) ∧
      Summable (fun k : ℕ ↦ (s k * (k : ℝ)) ^ 2 * ∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ) ∧
      ¬ BddAbove (Set.range fun k : ℕ ↦ s k * (k : ℝ) ^ 2 *
        ∫ ω, ((x k ω) ^ 2 / 2 - 0) ∂μ) ∧
      ¬ Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ∫ ω, ‖id (y k ω)‖ ^ 2 ∂μ) ∧
      ¬ Summable (fun k : ℕ ↦ s k * (k : ℝ) * ∫ ω, ((x k ω) ^ 2 / 2 - 0) ∂μ) ∧
      ¬ Summable (fun k : ℕ ↦ timeScale 4 (k + 1) ^ 2 *
        ∫ ω, stochErrorCoeff (fun n ↦ condStd (ℱ n) μ (0 : Ω → ℝ))
          (fun n ↦ condStd (ℱ n) μ (MxPrev n))
          (fun n ↦ condStd (ℱ n) μ (0 : Ω → ℝ)) s β k ω ∂μ) := by
  have : IsProbabilityMeasure discMeasure := isProbabilityMeasure_discMeasure
  let 𝒢 : ℕ → MeasurableSpace (ℕ × Bool) := fun k ↦ discFiltration (k + 1)
  have hS : IsStochIGAHD discFiltration 𝒢 discMeasure id k2X k2Y k2X
      (fun k ω ↦ k2X (k - 1) ω + k2MxPrev k ω) k2Y 0 k2MxPrev 0 k2Step k2Beta 4 1 := by
    refine ⟨by norm_num, rfl, fun k ↦ ⟨k2Step_pos k, by linarith [k2Step_le_quarter k]⟩,
      k2Step_succ_le, fun k ↦ ?_, fun k hk ω ↦ ?_, fun k hk ω ↦ ?_,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
      fun k ↦ ⟨discFiltration.mono (Nat.le_succ k), le_rfl⟩,
      fun k ↦ (stronglyMeasurable_k2X k).1,
      fun k ↦ match k with
        | 0 => stronglyMeasurable_const
        | m + 1 => stronglyMeasurable_k2Y_of m (stronglyMeasurable_k2X m).1
            (stronglyMeasurable_k2X m).2,
      fun _ ↦ stronglyMeasurable_zero, stronglyMeasurable_k2MxPrev,
      fun _ ↦ stronglyMeasurable_zero, MemLp.zero,
      fun k ↦ ⟨MemLp.zero, memLp_k2MxPrev k, MemLp.zero⟩,
      fun _ ↦ by simp, condExp_k2MxPrev_eq_zero, fun _ ↦ by simp, fun k ↦ by
        rw [show (fun ω : ℕ × Bool ↦ ⟪(0 : ℕ → ℕ × Bool → ℝ) k ω, k2MxPrev k ω⟫_ℝ) = 0 by
          ext; simp]; simp⟩
    · have hsq : 0 < √(k2Step k) := Real.sqrt_pos.2 (k2Step_pos k)
      exact ⟨by unfold k2Beta; positivity, by unfold k2Beta; linarith⟩
    · cases k with
      | zero => omega
      | succ m =>
          change k2YStep (k2X m ω) (k2X (m + 1) ω) (k2MxPrev (m + 1) ω) (m + 1) = _
          unfold k2YStep
          have hbk : k2Beta (m + 1) * √(k2Step (m + 1)) = k2Step (m + 1) / 4 := by
            unfold k2Beta; rw [div_mul_eq_mul_div, Real.mul_self_sqrt (k2Step_pos _).le]
          have hbp : k2Beta m * √(k2Step m) = k2Step m / 4 := by
            unfold k2Beta; rw [div_mul_eq_mul_div, Real.mul_self_sqrt (k2Step_pos _).le]
          simp only [smul_eq_mul, Nat.add_sub_cancel, hbk, hbp]
    · cases k with
      | zero => omega
      | succ m =>
          change (1 - k2Step (m + 1)) * k2Y (m + 1) ω = _
          simp only [smul_eq_mul]; ring
  have hEll : InEllPPlus discFiltration discMeasure 2
      (fun k ω ↦ k2Step k * (k : ℝ) * condStd (discFiltration k) discMeasure (k2MxPrev k) ω) := by
    refine inEllPPlus_iff.2 ⟨by norm_num, inEllPlus_iff.2
      ⟨fun k ↦ (stronglyMeasurable_condStd _ _ _).const_mul _, fun k ω ↦
        mul_nonneg (mul_nonneg (k2Step_pos k).le (Nat.cast_nonneg k))
          (condStd_nonneg _ _ _ _)⟩, ae_of_all discMeasure fun ω ↦ ?_⟩
    refine summable_of_ne_finset_zero (s := {ω.1 + 1}) fun k hk ↦ ?_
    have hne : k ≠ ω.1 + 1 := by simpa using hk
    have hmy0 : discMy k ω = 0 := by
      cases k with
      | zero => rfl
      | succ m =>
          rcases ω with ⟨n, b⟩
          have hnm : n ≠ m := by omega
          simp [discMy, Set.indicator_of_notMem, hnm]
    have hmxp0 : k2MxPrev k ω = 0 := by simp [k2MxPrev, hmy0]
    rw [Real.rpow_two, mul_pow, condStd_sq, condSqNorm_k2MxPrev_eq, hmxp0]; simp
  have hL2_s : Summable (fun k : ℕ ↦
      (k2Step k * (k : ℝ)) ^ 2 * ∫ ω, ‖k2MxPrev k ω‖ ^ 2 ∂discMeasure) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _)) (fun k ↦ ?_)
      (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2))
    rcases k with _ | _ | r
    · simp
    · have hk1 : k2Scale 1 = 0 := by unfold k2Scale; simp
      simp [k2MxPrev, hk1]
    · by_cases he : Even (r + 2)
      · obtain ⟨m, hm⟩ := he
        have hm' : r + 2 = 2 * (m - 1) + 2 := by omega
        rw [hm', integral_k2MxPrev_sq_even (m - 1)]
        have hs_ne : k2Step (2 * (m - 1) + 2) ≠ 0 := (k2Step_pos _).ne'
        have hk_ne : ((2 * (m - 1) + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have heq : (k2Step (2 * (m - 1) + 2) * ((2 * (m - 1) + 2 : ℕ) : ℝ)) ^ 2 *
            (1 / (((2 * (m - 1) + 2 : ℕ) : ℝ) ^ 4 * k2Step (2 * (m - 1) + 2) ^ 2)) =
            (((2 * (m - 1) + 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
          field_simp [hs_ne, hk_ne]
        exact heq.le
      · have hk0 : k2Scale (r + 2) = 0 := by
          unfold k2Scale; rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ he h.1))]
        have hzero : (k2Step (r + 2) * ((r + 2 : ℕ) : ℝ)) ^ 2 *
            ∫ ω, ‖k2MxPrev (r + 2) ω‖ ^ 2 ∂discMeasure = 0 := by
          simp [k2MxPrev, hk0]
        rw [hzero]; positivity
  have hy_int_ge : ∀ n ≥ 4, (2 : ℝ) ^ n ≤ k2Step (2 * n + 2) * ((2 * n + 2 : ℕ) : ℝ) ^ 2 *
      ∫ ω, ‖id (k2Y (2 * n + 2) ω)‖ ^ 2 ∂discMeasure := fun n hn ↦ by
    have hint : Integrable (fun ω ↦ ‖id (k2Y (2 * n + 2) ω)‖ ^ 2) discMeasure :=
      (hS.memLp_y quadProblemStoch.hasLipschitzGrad
        (by omega : 1 ≤ 2 * n + 2)).integrable_norm_pow two_ne_zero
    have hle := setIntegral_le_integral (s := {(2 * n + 1, true)}) hint
      (ae_of_all discMeasure fun _ ↦ sq_nonneg _)
    have hcongr : ∫ ω in {(2 * n + 1, true)}, ‖id (k2Y (2 * n + 2) ω)‖ ^ 2 ∂discMeasure =
        ∫ _ in {(2 * n + 1, true)}, (k2Y (2 * n + 2) (2 * n + 1, true)) ^ 2 ∂discMeasure :=
      setIntegral_congr_fun (MeasurableSet.singleton _) fun ω hω ↦ by
        rw [mem_singleton_iff.1 hω, id_eq, Real.norm_eq_abs, sq_abs]
    rw [hcongr, setIntegral_const, Measure.real, discMeasure_singleton, smul_eq_mul,
      show (discWeight (2 * n + 1, true)).toReal = (1 / 2 : ℝ) ^ (2 * n + 3) by
        unfold discWeight; simp [ENNReal.toReal_pow]] at hle
    have hmul := mul_le_mul_of_nonneg_left hle
      (mul_nonneg (k2Step_pos (2 * n + 2)).le (sq_nonneg ((2 * n + 2 : ℕ) : ℝ)))
    have hlow := k2_spike_term_ge_two_pow hn
    calc (2 : ℝ) ^ n
        ≤ ((2 * n + 2 : ℕ) : ℝ) ^ 2 * (k2Step (2 * n + 2) *
            ((1 / 2 : ℝ) ^ (2 * n + 3) * (k2Y (2 * n + 2) (2 * n + 1, true)) ^ 2)) := hlow
      _ = k2Step (2 * n + 2) * ((2 * n + 2 : ℕ) : ℝ) ^ 2 *
            ((1 / 2 : ℝ) ^ (2 * n + 3) * (k2Y (2 * n + 2) (2 * n + 1, true)) ^ 2) := by ring
      _ ≤ k2Step (2 * n + 2) * ((2 * n + 2 : ℕ) : ℝ) ^ 2 *
            ∫ ω, ‖id (k2Y (2 * n + 2) ω)‖ ^ 2 ∂discMeasure := hmul
  have hx_int_ge : ∀ n ≥ 4, (9 / 32 : ℝ) * (2 : ℝ) ^ n ≤
      k2Step (2 * n + 3) * ((2 * n + 3 : ℕ) : ℝ) ^ 2 *
        ∫ ω, ((k2X (2 * n + 3) ω) ^ 2 / 2 - 0) ∂discMeasure := fun n hn ↦ by
    have hintX : Integrable (fun ω ↦ (k2X (2 * n + 3) ω) ^ 2 / 2 - 0) discMeasure := by
      have hi := ((hS.memLp_x quadProblemStoch.hasLipschitzGrad (2 * n + 3)).integrable_norm_pow
        two_ne_zero).div_const 2
      simpa [sub_zero] using hi
    have hle := setIntegral_le_integral (s := {(2 * n + 1, true)}) hintX
      (ae_of_all discMeasure fun ω ↦ by dsimp only; rw [sub_zero]; positivity)
    have hcongr : ∫ ω in {(2 * n + 1, true)}, ((k2X (2 * n + 3) ω) ^ 2 / 2 - 0) ∂discMeasure =
        ∫ _ in {(2 * n + 1, true)},
          ((k2X (2 * n + 3) (2 * n + 1, true)) ^ 2 / 2) ∂discMeasure :=
      setIntegral_congr_fun (MeasurableSet.singleton _) fun ω hω ↦ by
        rw [mem_singleton_iff.1 hω, sub_zero]
    rw [hcongr, setIntegral_const, Measure.real, discMeasure_singleton, smul_eq_mul,
      show (discWeight (2 * n + 1, true)).toReal = (1 / 2 : ℝ) ^ (2 * n + 3) by
        unfold discWeight; simp [ENNReal.toReal_pow]] at hle
    have hx_eq : k2X (2 * n + 3) (2 * n + 1, true) =
        (1 - k2Step (2 * n + 2)) * k2Y (2 * n + 2) (2 * n + 1, true) := rfl
    have hs1_nn : 0 ≤ k2Step (2 * n + 1) := (k2Step_pos _).le
    have hs2_nn : 0 ≤ k2Step (2 * n + 2) := (k2Step_pos _).le
    have hy_nn : 0 ≤ k2Y (2 * n + 2) (2 * n + 1, true) :=
      le_trans (by positivity) (k2_y_spike_ge n)
    have h1s : (3 / 4 : ℝ) ≤ 1 - k2Step (2 * n + 2) := by linarith [k2Step_le_quarter (2 * n + 2)]
    have hx_low : (3 / 4 : ℝ) * k2Y (2 * n + 2) (2 * n + 1, true) ≤
        k2X (2 * n + 3) (2 * n + 1, true) := by
      rw [hx_eq]; exact mul_le_mul_of_nonneg_right h1s hy_nn
    have hx_sq : (9 / 32 : ℝ) * (k2Y (2 * n + 2) (2 * n + 1, true)) ^ 2 ≤
        (k2X (2 * n + 3) (2 * n + 1, true)) ^ 2 / 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hx_low 2
      linarith
    have hs_eq : k2Step (2 * n + 3) = k2Step (2 * n + 2) := by
      unfold k2Step
      rw [show (2 * n + 3) / 2 = n + 1 by omega, show (2 * n + 2) / 2 = n + 1 by omega]
    have hk_le : ((2 * n + 2 : ℕ) : ℝ) ^ 2 ≤ ((2 * n + 3 : ℕ) : ℝ) ^ 2 := by
      have h1 : ((2 * n + 2 : ℕ) : ℝ) ≤ ((2 * n + 3 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * n + 2 ≤ 2 * n + 3)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    have hI_nn : 0 ≤ ∫ ω, ((k2X (2 * n + 3) ω) ^ 2 / 2 - 0) ∂discMeasure :=
      integral_nonneg fun ω ↦ by dsimp only; rw [sub_zero]; positivity
    have hstep1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hx_sq (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (2 * n + 3)))
      (mul_nonneg (k2Step_pos (2 * n + 2)).le (sq_nonneg ((2 * n + 2 : ℕ) : ℝ)))
    have hstep2 := mul_le_mul_of_nonneg_left hle
      (mul_nonneg (k2Step_pos (2 * n + 2)).le (sq_nonneg ((2 * n + 2 : ℕ) : ℝ)))
    have hstep3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk_le (k2Step_pos (2 * n + 2)).le) hI_nn
    have hlow := mul_le_mul_of_nonneg_left (k2_spike_term_ge_two_pow hn)
      (by norm_num : (0 : ℝ) ≤ 9 / 32)
    rw [hs_eq]
    calc (9 / 32 : ℝ) * (2 : ℝ) ^ n
        ≤ (9 / 32 : ℝ) * (((2 * n + 2 : ℕ) : ℝ) ^ 2 * (k2Step (2 * n + 2) *
            ((1 / 2 : ℝ) ^ (2 * n + 3) * (k2Y (2 * n + 2) (2 * n + 1, true)) ^ 2))) := hlow
      _ = k2Step (2 * n + 2) * ((2 * n + 2 : ℕ) : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ (2 * n + 3) *
            ((9 / 32 : ℝ) * (k2Y (2 * n + 2) (2 * n + 1, true)) ^ 2)) := by ring
      _ ≤ k2Step (2 * n + 2) * ((2 * n + 2 : ℕ) : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ (2 * n + 3) *
            ((k2X (2 * n + 3) (2 * n + 1, true)) ^ 2 / 2)) := hstep1
      _ ≤ k2Step (2 * n + 2) * ((2 * n + 2 : ℕ) : ℝ) ^ 2 *
            ∫ ω, ((k2X (2 * n + 3) ω) ^ 2 / 2 - 0) ∂discMeasure := hstep2
      _ ≤ k2Step (2 * n + 2) * ((2 * n + 3 : ℕ) : ℝ) ^ 2 *
            ∫ ω, ((k2X (2 * n + 3) ω) ^ 2 / 2 - 0) ∂discMeasure := hstep3
  refine ⟨ℕ × Bool, inferInstance, discMeasure, discFiltration, 𝒢, k2X, k2Y, k2X,
    fun k ω ↦ k2X (k - 1) ω + k2MxPrev k ω, k2Y, k2MxPrev, k2Step, k2Beta,
    isProbabilityMeasure_discMeasure, quadProblemStoch, hS, fun _ ↦ by unfold k2Beta; ring,
    hEll, hL2_s, ?_, ?_, ?_, ?_⟩
  · intro ⟨B, hB⟩
    let n : ℕ := Nat.ceil (max B 0 * 4) + 4
    have hn : 4 ≤ n := Nat.le_add_left 4 _
    have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have hceil : max B 0 * 4 ≤ ((Nat.ceil (max B 0 * 4) : ℕ) : ℝ) := Nat.le_ceil _
    have hn_ge : max B 0 * 4 + 4 ≤ (n : ℝ) := by
      rw [show n = Nat.ceil (max B 0 * 4) + 4 from rfl, Nat.cast_add, Nat.cast_ofNat]; linarith
    have hval := (hx_int_ge n hn).trans (hB ⟨2 * n + 3, rfl⟩)
    linarith [le_max_left B 0, le_max_right B 0,
      mul_le_mul_of_nonneg_left h2n (by norm_num : (0 : ℝ) ≤ 9 / 32)]
  · intro hsum
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hsum.tendsto_atTop_zero 1 zero_lt_one
    let n : ℕ := N + 4
    have hlt := hN (2 * n + 2) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
      (mul_nonneg (k2Step_pos _).le (sq_nonneg _))
      (integral_nonneg fun _ ↦ sq_nonneg _))] at hlt
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 0 ≤ n)
    linarith [hy_int_ge n (by omega)]
  · intro hsum
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hsum.tendsto_atTop_zero (9 / 32 : ℝ) (by norm_num)
    let n : ℕ := N + 4
    have hn : 4 ≤ n := Nat.le_add_left 4 N
    have hlt := hN (2 * n + 3) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
      (mul_nonneg (k2Step_pos _).le (Nat.cast_nonneg _))
      (integral_nonneg fun _ ↦ by dsimp only; rw [sub_zero]; positivity))] at hlt
    have h2n : ((2 * n + 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast two_mul_add_three_le_two_pow hn
    have hk_pos : (0 : ℝ) < ((2 * n + 3 : ℕ) : ℝ) := by positivity
    have hmul : ((2 * n + 3 : ℕ) : ℝ) * (k2Step (2 * n + 3) * ((2 * n + 3 : ℕ) : ℝ) *
        ∫ ω, ((k2X (2 * n + 3) ω) ^ 2 / 2 - 0) ∂discMeasure) <
        ((2 * n + 3 : ℕ) : ℝ) * (9 / 32 : ℝ) :=
      mul_lt_mul_of_pos_left hlt hk_pos
    have hlin := (mul_le_mul_of_nonneg_left h2n (by norm_num : (0 : ℝ) ≤ 9 / 32)).trans
      (hx_int_ge n hn)
    linarith [show ((2 * n + 3 : ℕ) : ℝ) * (k2Step (2 * n + 3) * ((2 * n + 3 : ℕ) : ℝ) *
        ∫ ω, ((k2X (2 * n + 3) ω) ^ 2 / 2 - 0) ∂discMeasure) =
      k2Step (2 * n + 3) * ((2 * n + 3 : ℕ) : ℝ) ^ 2 *
        ∫ ω, ((k2X (2 * n + 3) ω) ^ 2 / 2 - 0) ∂discMeasure by ring]
  · intro hsum
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hsum.tendsto_atTop_zero (1 / 576 : ℝ) (by norm_num)
    let n : ℕ := N + 4
    have hn : 4 ≤ n := Nat.le_add_left 4 N
    have hlt := hN (2 * n + 2) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (integral_nonneg fun ω ↦ stochErrorCoeff_nonneg (fun j ↦ (k2Step_pos j).le) _ ω))] at hlt
    have hcoeff_eq : ∀ ω, stochErrorCoeff
        (fun j ↦ condStd (discFiltration j) discMeasure (0 : ℕ × Bool → ℝ))
        (fun j ↦ condStd (discFiltration j) discMeasure (k2MxPrev j))
        (fun j ↦ condStd (discFiltration j) discMeasure (0 : ℕ × Bool → ℝ))
        k2Step k2Beta (2 * n + 2) ω =
        (k2Beta (2 * n + 1) ^ 2 * k2Step (2 * n + 1)) * ‖k2MxPrev (2 * n + 2) ω‖ ^ 2 :=
        fun ω ↦ by
      rw [stochErrorCoeff_apply, condStd_sq, condStd_sq, condSqNorm_k2MxPrev_eq, condSqNorm_apply]
      rw [show (fun ω' : ℕ × Bool ↦ ‖(0 : ℕ × Bool → ℝ) ω'‖ ^ 2) = 0 by ext; simp, condExp_zero]
      simp
    simp_rw [hcoeff_eq, integral_const_mul, integral_k2MxPrev_sq_even n] at hlt
    have hts : timeScale 4 (2 * n + 2 + 1) = ((2 * n + 2 : ℕ) : ℝ) / 3 := by
      rw [timeScale_succ]; norm_num
    have hbk : k2Beta (2 * n + 1) ^ 2 = k2Step (2 * n + 1) / 16 := by
      unfold k2Beta; rw [div_pow, Real.sq_sqrt (k2Step_pos _).le]; norm_num
    rw [hts, hbk] at hlt
    have hk_ne : ((2 * n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hs_ne : k2Step (2 * n + 2) ≠ 0 := (k2Step_pos _).ne'
    have hsimp : (((2 * n + 2 : ℕ) : ℝ) / 3) ^ 2 *
        (k2Step (2 * n + 1) / 16 * k2Step (2 * n + 1) *
          (1 / (((2 * n + 2 : ℕ) : ℝ) ^ 4 * k2Step (2 * n + 2) ^ 2))) =
        (k2Step (2 * n + 1) ^ 2 / k2Step (2 * n + 2) ^ 2) /
          (144 * ((2 * n + 2 : ℕ) : ℝ) ^ 2) := by
      field_simp [hk_ne, hs_ne]; ring
    have hs1 : k2Step (2 * n + 2) ≤ 1 := (k2Step_le_quarter _).trans (by norm_num)
    have hrat_sq : k2Step (2 * n + 1) ^ 2 / k2Step (2 * n + 2) ≤
        k2Step (2 * n + 1) ^ 2 / k2Step (2 * n + 2) ^ 2 := by
      rw [sq (k2Step (2 * n + 2))]
      have h1 : k2Step (2 * n + 2) ^ 1 * k2Step (2 * n + 2) ≤ 1 * k2Step (2 * n + 2) := by
        nlinarith [k2Step_pos (2 * n + 2)]
      rw [pow_one, one_mul] at h1
      exact div_le_div_of_nonneg_left (sq_nonneg _)
        (mul_pos (k2Step_pos _) (k2Step_pos _)) (by linarith)
    have h2n_pow : ((2 * n + 2 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (3 ^ n) := by
      have h1 : (1 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 2)
      have hx2 : (1 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ) ^ 2 := one_le_pow₀ h1
      have hsq2 : ((2 * n + 2 : ℕ) : ℝ) ^ 2 ≤ ((2 * n + 2 : ℕ) : ℝ) ^ 4 :=
        calc ((2 * n + 2 : ℕ) : ℝ) ^ 2
            = 1 * ((2 * n + 2 : ℕ) : ℝ) ^ 2 := (one_mul _).symm
          _ ≤ ((2 * n + 2 : ℕ) : ℝ) ^ 2 * ((2 * n + 2 : ℕ) : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hx2 (sq_nonneg _)
          _ = ((2 * n + 2 : ℕ) : ℝ) ^ 4 := by ring
      have hle4 : (2 : ℝ) ^ (4 * n + 8) ≤ (2 : ℝ) ^ (3 ^ n) :=
        pow_le_pow_right₀ (by norm_num) (by have := pow_three_ge_linear hn; omega)
      exact hsq2.trans ((two_mul_add_two_pow_four_le n).trans hle4)
    have hge_low : (1 / 576 : ℝ) ≤
        (k2Step (2 * n + 1) ^ 2 / k2Step (2 * n + 2) ^ 2) /
          (144 * ((2 * n + 2 : ℕ) : ℝ) ^ 2) := by
      have hr : (1 / 4 : ℝ) * (2 : ℝ) ^ (3 ^ n) ≤
          k2Step (2 * n + 1) ^ 2 / k2Step (2 * n + 2) ^ 2 :=
        (k2Step_ratio_pow n).symm.le.trans hrat_sq
      have h1 : (1 / 4 : ℝ) * ((2 * n + 2 : ℕ) : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (3 ^ n) :=
        mul_le_mul_of_nonneg_left h2n_pow (by norm_num)
      have hnum : ((2 * n + 2 : ℕ) : ℝ) ^ 2 / 4 ≤
          k2Step (2 * n + 1) ^ 2 / k2Step (2 * n + 2) ^ 2 := by linarith
      rw [le_div_iff₀ (by positivity)]
      linarith [show (1 / 576 : ℝ) * (144 * ((2 * n + 2 : ℕ) : ℝ) ^ 2) =
        ((2 * n + 2 : ℕ) : ℝ) ^ 2 / 4 by ring]
    rw [hsimp] at hlt
    linarith

end K2StepRatioCounterexample

end Papers.arxiv_2509_19561

end
