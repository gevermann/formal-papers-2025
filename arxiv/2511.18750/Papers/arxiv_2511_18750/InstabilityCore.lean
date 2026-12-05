module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Praharaj, Koulik Khamaru, "On
   Instability of Minimax Optimal Optimism-Based Bandit Algorithms", arXiv:2511.18750 (v1),
   https://arxiv.org/abs/2511.18750. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18750.OptimismRule
public import Mathlib.Probability.Moments.SubGaussian

import Papers.arxiv_2511_18750.MaximalInequality
import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Core Tail-Sandwich and Sub-Gaussian Lock-In Lemmas

This module collects the restricted tail-sandwich predicate and sub-Gaussian concentration /
disjoint-block lock-in core used by `InstabilityTheorem.lean` (`arXiv:2511.18750v1`):

* `HasTailSandwichOn`, `hasTailSandwichOn_iff`, `hasTailSandwichOn_univ_iff`,
  `HasTailSandwichOn.mono`: domain-restricted constant-bonus UCB sandwich predicate.
* `mean_and_memLp_of_hasSubgaussianMGF`, `tendsto_prob_exists_tapeMean_notMem`: sub-Gaussian
  window concentration for empirical tape means inside an open neighborhood of `μ`.
* `exists_const_eventually_le_prob_lockIn_core`, `bonus_div_sqrt_le_of_ge`: core lock-in event
  probability lower bound via disjoint-block independence of `Fut_T` and `Past_T`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2511_18750

section RestrictedTailSandwich

variable {K : ℕ}

/-- Restricted-domain Assumption `(A3)` (`assump:ucb-bound`, `main.tex:563-581`, and KL-UCB
exponential-family domain restriction `main.tex:630-641`): on the tail event `ℰ_T`, for every
round `t ∈ [T / (2 * K), T]`, mean vector `m` taking values in `I`, and arm `a`, `U_a(t)` is
sandwiched between constant-bonus UCBs with constants `β₁, β₂`. -/
def HasTailSandwichOn (I : Set ℝ) (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ)
    (β₁ β₂ : ℝ) (T₀ : ℕ) : Prop :=
  ∀ T ≥ T₀, ∀ (a : Fin K) (m : Fin K → ℝ) (n n₀ : Fin K → ℕ),
    (∀ b : Fin K, m b ∈ I) →
    (∀ b : Fin K, (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (n₀ b : ℝ) ∧
      (n₀ b : ℝ) ≤ 3 * (T : ℝ) / (4 * (K : ℝ) ^ 2)) →
    (∀ b : Fin K, n₀ b ≤ n b) →
    T / (2 * K) ≤ ∑ b : Fin K, n b → ∑ b : Fin K, n b ≤ T →
    m a + β₁ / √(n a : ℝ) ≤ ucb T a m n ∧ ucb T a m n ≤ m a + β₂ / √(n a : ℝ)

theorem hasTailSandwichOn_iff (I : Set ℝ)
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (β₁ β₂ : ℝ) (T₀ : ℕ) :
    HasTailSandwichOn I ucb β₁ β₂ T₀ ↔
      ∀ T ≥ T₀, ∀ (a : Fin K) (m : Fin K → ℝ) (n n₀ : Fin K → ℕ),
        (∀ b : Fin K, m b ∈ I) →
        (∀ b : Fin K, (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (n₀ b : ℝ) ∧
          (n₀ b : ℝ) ≤ 3 * (T : ℝ) / (4 * (K : ℝ) ^ 2)) →
        (∀ b : Fin K, n₀ b ≤ n b) →
        T / (2 * K) ≤ ∑ b : Fin K, n b → ∑ b : Fin K, n b ≤ T →
        m a + β₁ / √(n a : ℝ) ≤ ucb T a m n ∧ ucb T a m n ≤ m a + β₂ / √(n a : ℝ) := by
  rfl

theorem hasTailSandwichOn_univ_iff
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (β₁ β₂ : ℝ) (T₀ : ℕ) :
    HasTailSandwichOn Set.univ ucb β₁ β₂ T₀ ↔ HasTailSandwich ucb β₁ β₂ T₀ := by
  simp only [hasTailSandwichOn_iff, hasTailSandwich_iff, Set.mem_univ, implies_true,
    forall_const]

/-- Monotonicity of `HasTailSandwichOn`: shrinking the mean domain `I`, widening the bonus
constants `β₁' ≤ β₁` and `β₂ ≤ β₂'`, and raising the threshold `T₀ ≤ T₀'`. -/
theorem HasTailSandwichOn.mono {I I' : Set ℝ}
    {ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ}
    {β₁ β₁' β₂ β₂' : ℝ} {T₀ T₀' : ℕ}
    (h : HasTailSandwichOn I ucb β₁ β₂ T₀) (hI : I' ⊆ I)
    (hβ₁ : β₁' ≤ β₁) (hβ₂ : β₂ ≤ β₂') (hT₀ : T₀ ≤ T₀') :
    HasTailSandwichOn I' ucb β₁' β₂' T₀' := by
  intro T hT a m n n₀ hm hn₀ hle hlo hhi
  obtain ⟨hlow, hupp⟩ := h T (hT₀.trans hT) a m n n₀ (fun b ↦ hI (hm b)) hn₀ hle hlo hhi
  have hsq : 0 ≤ √(n a : ℝ) := Real.sqrt_nonneg _
  exact ⟨le_trans (add_le_add_right (div_le_div_of_nonneg_right hβ₁ hsq) (m a)) hlow,
    le_trans hupp (add_le_add_right (div_le_div_of_nonneg_right hβ₂ hsq) (m a))⟩

end RestrictedTailSandwich

section SubgaussianWindowConcentration

variable {K : ℕ} {Ω : Type*}

private lemma hasSubgaussianMGF_tape_sub [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure ℝ} {μ : ℝ}
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν)
    {tape : Fin K → ℕ → Ω → ℝ} (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (b : Fin K) (j : ℕ) :
    HasSubgaussianMGF (fun ω ↦ tape b j ω - μ) 1 P := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa [Function.comp_def] using
      (htape_law b j).integrable_comp (hsubG.integrable_exp_mul t)
  · have hmgf : mgf (fun ω ↦ tape b j ω - μ) P t = mgf (fun x ↦ x - μ) ν t := by
      simp only [mgf]
      exact (htape_law b j).integral_comp
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
          ).aestronglyMeasurable)
    rw [hmgf]
    exact hsubG.mgf_le t

/-- Any `1`-sub-Gaussian probability measure centered at `μ` belongs to `L²` and has mean `μ`. -/
theorem mean_and_memLp_of_hasSubgaussianMGF {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {μ : ℝ} (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν) :
    MemLp id 2 ν ∧ ∫ x, x ∂ν = μ := by
  have hmem2_sub : MemLp (fun x ↦ x - μ) 2 ν := by simpa using hsubG.memLp (2 : ℝ≥0)
  have hmem2 : MemLp id 2 ν := by
    have heq : (id : ℝ → ℝ) = fun x ↦ (x - μ) + μ := by ext x; simp
    exact heq ▸ hmem2_sub.add (memLp_const μ)
  have h0 : ∫ x, (id x - μ) ∂ν = 0 := hsubG.integral_eq_zero
  rw [integral_sub (hmem2.integrable one_le_two) (integrable_const μ),
    integral_const, probReal_univ, one_smul] at h0
  exact ⟨hmem2, sub_eq_zero.mp h0⟩

/-- Uniform sub-Gaussian window concentration for `tapeMean` inside `[μ - η, μ + η] ⊆ I` over
`max 1 ⌈T / (4K²)⌉₊ ≤ k ≤ T`. -/
theorem tendsto_prob_exists_tapeMean_notMem [NeZero K] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} {μ : ℝ}
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν)
    {tape : Fin K → ℕ → Ω → ℝ} (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    {I : Set ℝ} {η : ℝ} (hη : 0 < η) (hI : Set.Icc (μ - η) (μ + η) ⊆ I)
    (b : Fin K) :
    Tendsto (fun T : ℕ ↦ P.real {ω | ∃ k ∈ Finset.Icc (max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊) T,
      ¬ tapeMean tape b k ω ∈ I}) atTop (𝓝 0) := by
  have hK_pos_nat : 0 < K := NeZero.pos K
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos_nat
  let Y : ℕ → Ω → ℝ := fun j ω ↦ tape b j ω - μ
  have hY_indep : iIndepFun Y P :=
    (htape_indep.precomp (g := fun j ↦ (b, j)) fun _ _ h ↦ (Prod.mk.inj h).2).comp
      (fun _ x ↦ x - μ) fun _ ↦ measurable_id.sub_const _
  have hY_sub : ∀ j, HasSubgaussianMGF (Y j) 1 P := fun j ↦
    hasSubgaussianMGF_tape_sub hsubG htape_law b j
  let c₀ : ℝ := η ^ 2 / (8 * (K : ℝ) ^ 2)
  have hc₀ : 0 < c₀ := by positivity
  have hlim_ub : Tendsto (fun T : ℕ ↦ 2 * ((T : ℝ) * Real.exp (-c₀ * (T : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 : ℝ) * Real.exp (-c₀ * x)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c₀ hc₀
    have h2 : Tendsto (fun T : ℕ ↦ (T : ℝ) * Real.exp (-c₀ * (T : ℝ))) atTop (𝓝 0) := by
      refine (h1.comp tendsto_natCast_atTop_atTop).congr fun T ↦ ?_
      simp [Real.rpow_one]
    simpa only [mul_zero] using h2.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_ub
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (4 * K ^ 2)] with T hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have h4K : 0 < 4 * K ^ 2 := by positivity
    exact_mod_cast lt_of_lt_of_le h4K hT
  let aT : ℕ := max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊
  have haT_ge1 : 1 ≤ aT := le_max_left 1 _
  have hset_eq : {ω | ∃ k ∈ Finset.Icc aT T, ¬ tapeMean tape b k ω ∈ I} =
      ⋃ k ∈ Finset.Icc aT T, {ω | ¬ tapeMean tape b k ω ∈ I} := by
    ext ω; simp
  rw [hset_eq]
  have hterm : ∀ k ∈ Finset.Icc aT T,
      P.real {ω | ¬ tapeMean tape b k ω ∈ I} ≤ 2 * Real.exp (-c₀ * (T : ℝ)) := by
    intro k hk
    have hk_mem := Finset.mem_Icc.mp hk
    have hk_ge1 : 1 ≤ k := le_trans haT_ge1 hk_mem.1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
    have hk_lb : (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right 1 _) hk_mem.1)
    have hsub_u : {ω | ¬ tapeMean tape b k ω ∈ I} ⊆
        {ω | (k : ℝ) * η ≤ ∑ j ∈ Finset.range k, Y j ω} ∪
          {ω | (k : ℝ) * η ≤ ∑ j ∈ Finset.range k, (-Y j ω)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      have hnotIcc : ¬ tapeMean tape b k ω ∈ Set.Icc (μ - η) (μ + η) := fun hm ↦ hω (hI hm)
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnotIcc
      have hsum_eq : ∑ j ∈ Finset.range k, Y j ω =
          (k : ℝ) * (tapeMean tape b k ω - μ) := by
        simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, ← tapeSum_def]
        rw [tapeMean_of_pos _ _ hk_ge1]
        field_simp [hk_pos.ne']
      rcases hnotIcc with hlt | hgt
      · refine Or.inr ?_
        simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, hsum_eq]
        nlinarith
      · refine Or.inl ?_
        simp only [Set.mem_ofPred_eq, hsum_eq]
        nlinarith
    have hpos_b : P.real {ω | (k : ℝ) * η ≤ ∑ j ∈ Finset.range k, Y j ω} ≤
        Real.exp (-((k : ℝ) * η) ^ 2 / (2 * (k : ℝ) * (1 : ℝ≥0))) :=
      HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hY_indep (c := 1)
        (fun j _ ↦ hY_sub j) (by positivity)
    have hneg_b : P.real {ω | (k : ℝ) * η ≤ ∑ j ∈ Finset.range k, (-Y j ω)} ≤
        Real.exp (-((k : ℝ) * η) ^ 2 / (2 * (k : ℝ) * (1 : ℝ≥0))) :=
      HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
        (hY_indep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg) (c := 1)
        (fun j _ ↦ (hY_sub j).neg) (by positivity)
    have hexp_le : Real.exp (-((k : ℝ) * η) ^ 2 / (2 * (k : ℝ) * (1 : ℝ≥0))) ≤
        Real.exp (-c₀ * (T : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have heq1 : -((k : ℝ) * η) ^ 2 / (2 * (k : ℝ) * ((1 : ℝ≥0) : ℝ)) =
          -(k : ℝ) * η ^ 2 / 2 := by
        simp only [NNReal.coe_one, mul_one]
        field_simp [hk_pos.ne']
      rw [heq1]
      dsimp only [c₀]
      have := mul_le_mul_of_nonneg_right hk_lb (sq_nonneg η)
      linarith [show -(k : ℝ) * η ^ 2 / 2 = -((k : ℝ) * η ^ 2) / 2 by ring,
        show -(η ^ 2 / (8 * (K : ℝ) ^ 2)) * (T : ℝ) =
          -((T : ℝ) / (4 * (K : ℝ) ^ 2) * η ^ 2) / 2 by ring]
    refine ((measureReal_mono hsub_u).trans (measureReal_union_le _ _)).trans ?_
    linarith [hpos_b, hneg_b, hexp_le]
  have hcard : ((Finset.Icc aT T).card : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc aT T).card ≤ T)
  calc P.real (⋃ k ∈ Finset.Icc aT T, {ω | ¬ tapeMean tape b k ω ∈ I})
      ≤ ∑ k ∈ Finset.Icc aT T, P.real {ω | ¬ tapeMean tape b k ω ∈ I} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc aT T, 2 * Real.exp (-c₀ * (T : ℝ)) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc aT T).card : ℝ) * (2 * Real.exp (-c₀ * (T : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (T : ℝ) * (2 * Real.exp (-c₀ * (T : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * ((T : ℝ) * Real.exp (-c₀ * (T : ℝ))) := by ring

end SubgaussianWindowConcentration

section LockInCoreAndDeltas

private lemma measureReal_iInter_eq_prod_of_disjoint_blocks
    {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {tape : Fin K → ℕ → Ω → ℝ} (htape_meas : ∀ b j, Measurable (tape b j))
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    {ι : Type*} [Fintype ι] (S : ι → Set (Fin K × ℕ))
    (hS : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (E : ι → Set Ω)
    (hE : ∀ i, MeasurableSet[⨆ p ∈ S i, MeasurableSpace.comap (tape p.1 p.2) inferInstance]
      (E i)) :
    P.real (⋂ i : ι, E i) = ∏ i : ι, P.real (E i) := by
  classical
  have hfin : ∀ s : Finset ι, P (⋂ i ∈ s, E i) = ∏ i ∈ s, P (E i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.set_biInter_insert, Finset.prod_insert hi]
      have hdisj : Disjoint (S i) (⋃ j ∈ s, S j) :=
        Set.disjoint_iUnion₂_right.mpr fun j hj ↦ hS (ne_of_mem_of_not_mem hj hi).symm
      have hind := indep_iSup_of_disjoint
        (fun p : Fin K × ℕ ↦ measurable_iff_comap_le.mp (htape_meas p.1 p.2))
        htape_indep hdisj
      have hs_meas : MeasurableSet[⨆ p ∈ (⋃ j ∈ s, S j),
          MeasurableSpace.comap (tape p.1 p.2) inferInstance] (⋂ j ∈ s, E j) :=
        MeasurableSet.biInter s.countable_toSet fun j hj ↦
          (iSup₂_le fun p hp ↦ le_iSup₂
            (f := fun q (_ : q ∈ ⋃ k ∈ s, S k) ↦
              MeasurableSpace.comap (tape q.1 q.2) inferInstance)
            p (Set.mem_biUnion hj hp)) _ (hE j)
      rw [(Indep_iff _ _ _).mp hind (E i) (⋂ j ∈ s, E j) (hE i) hs_meas, ih]
  rw [show (⋂ i : ι, E i) = ⋂ i ∈ (Finset.univ : Finset ι), E i by ext x; simp]
  have h1 : P (⋂ i ∈ (Finset.univ : Finset ι), E i) = ∏ i : ι, P (E i) := by
    simpa using hfin Finset.univ
  rw [Measure.real_def, h1, ENNReal.toReal_prod]
  rfl

private lemma measurable_tape_in_block {K : ℕ} {Ω : Type*}
    {tape : Fin K → ℕ → Ω → ℝ} {S : Set (Fin K × ℕ)} {b : Fin K} {j : ℕ} (hj : (b, j) ∈ S) :
    Measurable[⨆ p ∈ S, MeasurableSpace.comap (tape p.1 p.2) inferInstance] (tape b j) :=
  measurable_iff_comap_le.mpr
    (le_iSup₂ (f := fun p (_ : p ∈ S) ↦ MeasurableSpace.comap (tape p.1 p.2) inferInstance)
      (b, j) hj)

private lemma eventually_prob_prefix_sum_le'
    {K : ℕ} [NeZero K]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} {μ : ℝ}
    (hmem2 : MemLp id 2 ν) (hmean : ∫ x, x ∂ν = μ)
    (hσ_pos : 0 < √(variance id ν))
    {tape : Fin K → ℕ → Ω → ℝ}
    (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    {C₀ : ℝ} (hC₀ : 0 < C₀) (a : Fin K) :
    ∀ᶠ T : ℕ in atTop,
      cdf (gaussianReal 0 (variance id ν).toNNReal) (-2 * (K : ℝ) * C₀) / 2 <
        P.real {ω | ∑ j ∈ Finset.range (max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊),
          (tape a j ω - μ) ≤ -C₀ * √(T : ℝ)} := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hvar_pos : 0 < variance id ν := by
    by_contra! hle
    have h0 := Real.sqrt_eq_zero_of_nonpos hle
    linarith
  have hv_ne : (variance id ν).toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hvar_pos)
  let X : ℕ → Ω → ℝ := tape a
  have hX_var : Var[X 0; P] = variance id ν := (htape_law a 0).variance_eq
  have hX_mean : P[X 0] = μ := (htape_law a 0).integral_eq.trans hmean
  let P' : Measure ℝ := gaussianReal 0 Var[X 0; P].toNNReal
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[X 0; P].toNNReal) P' :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hY ((htape_law a 0).memLp hmem2)
    (htape_indep.precomp (g := fun j ↦ (a, j)) fun _ _ h ↦ (Prod.mk.inj h).2)
    (fun i ↦ (htape_law a i).identDistrib (htape_law a 0))
  have hnull : NullSingletonClass (P'.map (id : ℝ → ℝ)) := by
    rw [Measure.map_id]
    exact nullSingletonClass_gaussianReal (by rwa [hX_var])
  have hcdf_lim := hclt.tendsto_cdf (-2 * (K : ℝ) * C₀)
  simp only [Measure.map_id, hX_var, P'] at hcdf_lim
  have hm₁_top : Tendsto (fun T : ℕ ↦ max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_max_right _ _)
      (tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)))
  have hcomp := hcdf_lim.comp hm₁_top
  have heq_prob : ∀ n : ℕ,
      cdf (P.map fun ω ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * P[X 0]))
        (-2 * (K : ℝ) * C₀) =
      P.real {ω | (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, (tape a k ω - μ) ≤
        -2 * (K : ℝ) * C₀} := fun n ↦ by
    have hm_n : AEMeasurable
        (fun ω ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * P[X 0])) P :=
      ((Finset.aemeasurable_fun_sum _ fun k _ ↦ (htape_law a k).aemeasurable).sub_const _
        ).const_mul _
    rw [Measure.cdf_map P _ hm_n, show (fun ω ↦ (√(n : ℝ))⁻¹ *
        (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * P[X 0])) ⁻¹' Set.Iic (-2 * (K : ℝ) * C₀) =
        {ω | (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, (tape a k ω - μ) ≤ -2 * (K : ℝ) * C₀} by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, hX_mean, X,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
  simp only [Function.comp_def, heq_prob] at hcomp
  have hq_pos : 0 < cdf (gaussianReal 0 (variance id ν).toNNReal) (-2 * (K : ℝ) * C₀) :=
    cdf_gaussianReal_pos 0 hv_ne _
  filter_upwards [hcomp.eventually (lt_mem_nhds (half_lt_self hq_pos)),
    eventually_ge_atTop (4 * K ^ 2)] with T hT_prob _
  refine hT_prob.trans_le (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  let m₁ : ℕ := max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊
  have hm₁_ge1 : 1 ≤ m₁ := le_max_left 1 _
  have hsqrt_m₁ : 0 < √(m₁ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm₁_ge1)
  have hm₁_lb : (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (m₁ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hsqrt_le : √(T : ℝ) ≤ 2 * (K : ℝ) * √(m₁ : ℝ) := by
    have hsq : (T : ℝ) ≤ (2 * (K : ℝ)) ^ 2 * (m₁ : ℝ) := by
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (K : ℝ) ^ 2)).mp hm₁_lb
      linarith
    calc √(T : ℝ) ≤ √((2 * (K : ℝ)) ^ 2 * (m₁ : ℝ)) := Real.sqrt_le_sqrt hsq
      _ = 2 * (K : ℝ) * √(m₁ : ℝ) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsum_le : ∑ j ∈ Finset.range m₁, (tape a j ω - μ) ≤
      (-2 * (K : ℝ) * C₀) * √(m₁ : ℝ) :=
    (inv_mul_le_iff₀' hsqrt_m₁).mp hω
  calc ∑ j ∈ Finset.range m₁, (tape a j ω - μ)
      ≤ -(C₀ * (2 * (K : ℝ) * √(m₁ : ℝ))) := by linarith
    _ ≤ -(C₀ * √(T : ℝ)) := neg_le_neg (mul_le_mul_of_nonneg_left hsqrt_le hC₀.le)
    _ = -C₀ * √(T : ℝ) := by ring

private lemma prob_suffix_kolmogorov_ge
    {K : ℕ} [NeZero K]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hmem2 : MemLp id 2 ν) (hmean : ∫ x, x ∂ν = μ)
    {tape : Fin K → ℕ → Ω → ℝ} (htape_meas : ∀ b j, Measurable (tape b j))
    (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    {C₀ : ℝ} (hC₀_pos : 0 < C₀) (hC₀_kol : 4 * √(variance id ν) / (K : ℝ) ≤ C₀)
    (a : Fin K) {T : ℕ} (hT_pos : 0 < T) :
    (7 / 8 : ℝ) ≤ P.real {ω | ∀ u ≤ ⌊3 * (T : ℝ) / (4 * (K : ℝ) ^ 2)⌋₊ -
        max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊,
      |∑ j ∈ Finset.range u, (tape a (max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊ + j) ω - μ)| <
        (C₀ / 2) * √(T : ℝ)} := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  let m₁ : ℕ := max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊
  let m₂ : ℕ := ⌊3 * (T : ℝ) / (4 * (K : ℝ) ^ 2)⌋₊
  let E : Set Ω := {ω | ∀ u ≤ m₂ - m₁,
    |∑ j ∈ Finset.range u, (tape a (m₁ + j) ω - μ)| < (C₀ / 2) * √(T : ℝ)}
  have hE_meas : MeasurableSet E := by
    have hEq : E = ⋂ u ∈ Finset.range (m₂ - m₁ + 1),
        {ω | |∑ j ∈ Finset.range u, (tape a (m₁ + j) ω - μ)| < (C₀ / 2) * √(T : ℝ)} := by
      ext ω; simp [E]
    rw [hEq]
    exact MeasurableSet.biInter (Finset.range (m₂ - m₁ + 1)).countable_toSet fun u _ ↦
      measurableSet_lt (continuous_abs.measurable.comp
        (Finset.measurable_fun_sum _ fun j _ ↦ (htape_meas a (m₁ + j)).sub_const μ))
        measurable_const
  let v₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hv₀ : ‖v₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [v₀]
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (ContinuousLinearMap.id ℝ ℝ).smulRight v₀
  have he_norm (x : ℝ) : ‖e x‖ = |x| := by simp [e, norm_smul, hv₀, Real.norm_eq_abs]
  let ξ : ℕ → Ω → ℝ := fun j ω ↦ tape a (m₁ + j) ω - μ
  have hind_ξ : iIndepFun ξ P :=
    (htape_indep.precomp (g := fun j ↦ (a, m₁ + j))
      fun _ _ h ↦ by simpa using (Prod.mk.inj h).2).comp
      (fun _ x ↦ x - μ) fun _ ↦ measurable_id.sub_const _
  have hLp_ξ (j : ℕ) : MemLp (ξ j) 2 P :=
    ((htape_law a (m₁ + j)).memLp hmem2).sub (memLp_const μ)
  have hmean_ξ (j : ℕ) : ∫ ω, ξ j ω ∂P = 0 := by
    dsimp [ξ]
    rw [integral_sub ((htape_law a (m₁ + j)).integrable (hmem2.integrable one_le_two))
      (integrable_const μ), integral_const, probReal_univ, one_smul,
      (htape_law a (m₁ + j)).integral_eq, hmean, sub_self]
  have hsq_ξ (j : ℕ) : ∫ ω, (ξ j ω) ^ 2 ∂P = variance id ν := by
    rw [← variance_of_integral_eq_zero (hLp_ξ j).aemeasurable (hmean_ξ j)]
    dsimp [ξ]
    rw [variance_sub_const (htape_meas a (m₁ + j)).aestronglyMeasurable,
      (htape_law a (m₁ + j)).variance_eq]
  have hmean_e (j : ℕ) : ∫ ω, (e ∘ ξ j) ω ∂P = 0 := by
    change ∫ ω, e (ξ j ω) ∂P = 0
    rw [e.integral_comp_comm ((hLp_ξ j).integrable one_le_two), hmean_ξ j, map_zero]
  have hT_rpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hε_pos : 0 < (C₀ / 2) * √(T : ℝ) := by positivity
  have hkol := measureReal_exists_le_norm_sum_range_le
    (hind_ξ.comp (fun _ ↦ e) (fun _ ↦ e.measurable))
    (fun j ↦ e.comp_memLp' (hLp_ξ j)) hmean_e (m₂ - m₁) hε_pos
  have he_sum : ∀ u ω, ‖∑ j ∈ Finset.range u, (e ∘ ξ j) ω‖ =
      |∑ j ∈ Finset.range u, (tape a (m₁ + j) ω - μ)| := fun u ω ↦ by
    simp only [Function.comp_apply, ← map_sum e, he_norm, ξ]
  have hcompl_eq : Eᶜ =
      {ω | ∃ u ≤ m₂ - m₁, (C₀ / 2) * √(T : ℝ) ≤ ‖∑ j ∈ Finset.range u, (e ∘ ξ j) ω‖} := by
    ext ω
    simp only [Set.mem_compl_iff, E, Set.mem_ofPred_eq, not_forall, not_lt, he_sum, exists_prop]
  have hsum_sq : (∑ j ∈ Finset.range (m₂ - m₁), ∫ ω, ‖(e ∘ ξ j) ω‖ ^ 2 ∂P) =
      ((m₂ - m₁ : ℕ) : ℝ) * variance id ν := by
    have hterm : ∀ j, ∫ ω, ‖(e ∘ ξ j) ω‖ ^ 2 ∂P = variance id ν := fun j ↦ by
      rw [← hsq_ξ j]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp [Function.comp_apply, he_norm, sq_abs]
    simp_rw [hterm]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hdiff_le : ((m₂ - m₁ : ℕ) : ℝ) ≤ (T : ℝ) / (2 * (K : ℝ) ^ 2) := by
    rcases le_or_gt m₁ m₂ with hle | hlt
    · rw [Nat.cast_sub hle]
      have hm₂_le : (m₂ : ℝ) ≤ 3 * (T : ℝ) / (4 * (K : ℝ) ^ 2) :=
        Nat.floor_le (by positivity)
      have hm₁_ge : (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (m₁ : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have hsub : 3 * (T : ℝ) / (4 * (K : ℝ) ^ 2) - (T : ℝ) / (4 * (K : ℝ) ^ 2) =
          (T : ℝ) / (2 * (K : ℝ) ^ 2) := by ring
      linarith
    · rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero]
      positivity
  have hcompl_le : P.real Eᶜ ≤ 1 / 8 := by
    rw [hcompl_eq]
    refine hkol.trans ?_
    rw [hsum_sq, inv_pow, mul_pow, Real.sq_sqrt hT_rpos.le]
    have hvar_eq : variance id ν = √(variance id ν) ^ 2 :=
      (Real.sq_sqrt (variance_nonneg _ _)).symm
    have hKC : 16 * variance id ν ≤ (K : ℝ) ^ 2 * C₀ ^ 2 := by
      have h1 : 4 * √(variance id ν) ≤ C₀ * (K : ℝ) := (div_le_iff₀ hK_pos).mp hC₀_kol
      nlinarith [Real.sqrt_nonneg (variance id ν), hvar_eq]
    calc (((C₀ / 2) ^ 2 * (T : ℝ))⁻¹ * (((m₂ - m₁ : ℕ) : ℝ) * variance id ν))
        ≤ ((C₀ / 2) ^ 2 * (T : ℝ))⁻¹ * (((T : ℝ) / (2 * (K : ℝ) ^ 2)) * variance id ν) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hdiff_le (variance_nonneg _ _)) (by positivity)
      _ = 2 * variance id ν / ((K : ℝ) ^ 2 * C₀ ^ 2) := by
          field_simp [hC₀_pos.ne', hT_rpos.ne', hK_pos.ne']
      _ ≤ 2 * variance id ν / (16 * variance id ν) := by
          rcases eq_or_lt_of_le (variance_nonneg id ν) with hv0 | hv_pos
          · simp [← hv0]
          · exact div_le_div_of_nonneg_left (by positivity) (by positivity) hKC
      _ ≤ 1 / 8 := by
          rcases eq_or_lt_of_le (variance_nonneg id ν) with hv0 | hv_pos
          · simp [← hv0]
          · exact le_of_eq (by field_simp [hv_pos.ne']; norm_num)
  have hE_eq : P.real E = 1 - P.real Eᶜ := by
    rw [measureReal_compl hE_meas, probReal_univ]; ring
  change (7 / 8 : ℝ) ≤ P.real E
  linarith

private lemma exists_futT_const
    {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} {μ : ℝ}
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν) (hσ_pos : 0 < √(variance id ν))
    {tape' : Fin K → ℕ → Ω → ℝ} (htape'_meas : ∀ b j, Measurable (tape' b j))
    (htape'_law : ∀ b j, HasLaw (tape' b j) ν P)
    (htape'_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape' p.1 p.2) P)
    (γ₁' : ℝ) :
    ∃ c > 0, ∀ᶠ T : ℕ in atTop,
      1 / 2 < P.real {ω | ∀ k ∈ Finset.Icc (max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊) T,
        μ - c / √(T : ℝ) < tapeMean tape' 0 k ω + γ₁' / √(k : ℝ)} := by
  let r : ℝ := 1 / (4 * (K : ℝ) ^ 2)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 := by
    dsimp only [r]; rw [div_le_one (by positivity)]
    nlinarith [show (2 : ℝ) ≤ K by exact_mod_cast hK]
  obtain ⟨c, hc_pos, hmax2⟩ := lemma_max2 (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1) γ₁' hr_pos hr_le
  let X0 : ℕ → Ω → ℝ := fun j ω ↦ tape' 0 j ω - μ
  have hX0_indep : iIndepFun X0 P :=
    (htape'_indep.precomp (g := fun j ↦ ((0 : Fin K), j)) fun _ _ h ↦ (Prod.mk.inj h).2).comp
      (fun _ x ↦ x - μ) fun _ ↦ measurable_id.sub_const _
  have hX0_ident : ∀ i, IdentDistrib (X0 i) (X0 0) P P := fun i ↦
    ((htape'_law 0 i).identDistrib (htape'_law 0 0)).sub_const μ
  have hX0_subG : HasSubgaussianMGF (X0 0) 1 P := hasSubgaussianMGF_tape_sub hsubG htape'_law 0 0
  have hX0_var : variance (X0 0) P = variance id ν := by
    dsimp [X0]
    rw [variance_sub_const (htape'_meas 0 0).aestronglyMeasurable, (htape'_law 0 0).variance_eq]
  have hmax_bound := hmax2 Ω P X0 hX0_indep hX0_ident hX0_subG hX0_subG.integral_eq_zero
    (by rwa [hX0_var])
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun T : ℕ ↦
      P.real {ω | ∃ t ∈ Finset.Icc (max 1 ⌈r * (T : ℝ)⌉₊) T,
        c / √(T : ℝ) ≤ -((∑ i ∈ Finset.range t, X0 i ω) / (t : ℝ) + γ₁' / √(t : ℝ))}) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun _ ↦ measureReal_le_one)⟩
  have hfut_lt : ∀ᶠ T : ℕ in atTop,
      P.real {ω | ∃ t ∈ Finset.Icc (max 1 ⌈r * (T : ℝ)⌉₊) T,
        c / √(T : ℝ) ≤ -((∑ i ∈ Finset.range t, X0 i ω) / (t : ℝ) + γ₁' / √(t : ℝ))} < 1 / 2 :=
    eventually_lt_of_limsup_lt (hmax_bound.trans_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2)) hbdd
  refine ⟨c, hc_pos, ?_⟩
  filter_upwards [hfut_lt] with T hfut
  let m₁ : ℕ := max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊
  let FutT : Set Ω := {ω | ∀ k ∈ Finset.Icc m₁ T,
    μ - c / √(T : ℝ) < tapeMean tape' 0 k ω + γ₁' / √(k : ℝ)}
  have hFutT_meas : MeasurableSet FutT := by
    have hEq : FutT = ⋂ k ∈ Finset.Icc m₁ T,
        {ω | μ - c / √(T : ℝ) < tapeMean tape' 0 k ω + γ₁' / √(k : ℝ)} := by
      ext ω; simp [FutT]
    rw [hEq]
    exact MeasurableSet.biInter (Finset.Icc m₁ T).countable_toSet fun k _ ↦
      measurableSet_lt measurable_const ((measurable_tapeMean htape'_meas 0 k).add measurable_const)
  have hFutT_compl : FutTᶜ = {ω | ∃ t ∈ Finset.Icc (max 1 ⌈r * (T : ℝ)⌉₊) T,
      c / √(T : ℝ) ≤ -((∑ i ∈ Finset.range t, X0 i ω) / (t : ℝ) + γ₁' / √(t : ℝ))} := by
    ext ω
    have hr_eq : max 1 ⌈r * (T : ℝ)⌉₊ = m₁ := by
      congr 2; dsimp only [r]; ring
    rw [hr_eq]
    simp only [Set.mem_compl_iff, FutT, Set.mem_ofPred_eq, not_forall, not_lt, exists_prop]
    refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
    have hk_ge1 : 1 ≤ k := le_trans (le_max_left 1 _) (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
    have hsum : (∑ i ∈ Finset.range k, X0 i ω) / (k : ℝ) = tapeMean tape' 0 k ω - μ := by
      simp only [X0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← tapeSum_def]
      rw [tapeMean_of_pos _ _ hk_ge1]
      field_simp [hk_pos.ne']
    rw [hsum]
    constructor <;> intro h <;> linarith
  rw [← hFutT_compl, measureReal_compl hFutT_meas, probReal_univ] at hfut
  change 1 / 2 < P.real FutT
  linarith

private lemma prob_lockIn_core_at_T
    {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hmem2 : MemLp id 2 ν) (hmean : ∫ x, x ∂ν = μ)
    {tape' : Fin K → ℕ → Ω → ℝ} (htape'_meas : ∀ b j, Measurable (tape' b j))
    (htape'_law : ∀ b j, HasLaw (tape' b j) ν P)
    (htape'_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape' p.1 p.2) P)
    {γ₁' M₂ c C₀ p₁ : ℝ} (hC₀_pos : 0 < C₀) (hC₀_kol : 4 * √(variance id ν) / (K : ℝ) ≤ C₀)
    (hC₀_drift : c + M₂ < 2 * (K : ℝ) ^ 2 * C₀ / 3) (hp₁ : 0 ≤ p₁)
    {T : ℕ} (hT_ge : 8 * K ^ 2 ≤ T)
    (hfut : 1 / 2 < P.real {ω | ∀ k ∈ Finset.Icc (max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊) T,
      μ - c / √(T : ℝ) < tapeMean tape' 0 k ω + γ₁' / √(k : ℝ)})
    (hpref : ∀ a : Fin K, p₁ < P.real {ω |
      ∑ j ∈ Finset.range (max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊),
        (tape' a j ω - μ) ≤ -C₀ * √(T : ℝ)}) :
    (1 / 2) * (p₁ * (7 / 8)) ^ (Fintype.card {a : Fin K // a ≠ 0}) ≤
      P.real {ω |
        (∀ k ∈ Finset.Icc (max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊) T,
          μ - c / √(T : ℝ) < tapeMean tape' 0 k ω + γ₁' / √(k : ℝ)) ∧
        ∀ a : Fin K, a ≠ 0 →
          ∀ k ∈ Finset.Icc (max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊)
            ⌊3 * (T : ℝ) / (4 * (K : ℝ) ^ 2)⌋₊,
            tapeMean tape' a k ω + M₂ / √(T : ℝ) < μ - c / √(T : ℝ)} := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT_ge
  have hT_rpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  let m₁ : ℕ := max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊
  let m₂ : ℕ := ⌊3 * (T : ℝ) / (4 * (K : ℝ) ^ 2)⌋₊
  let FutT : Set Ω := {ω | ∀ k ∈ Finset.Icc m₁ T,
    μ - c / √(T : ℝ) < tapeMean tape' 0 k ω + γ₁' / √(k : ℝ)}
  let E₁ : Fin K → Set Ω := fun a ↦
    {ω | ∑ j ∈ Finset.range m₁, (tape' a j ω - μ) ≤ -C₀ * √(T : ℝ)}
  let E₂ : Fin K → Set Ω := fun a ↦
    {ω | ∀ u ≤ m₂ - m₁,
      |∑ j ∈ Finset.range u, (tape' a (m₁ + j) ω - μ)| < (C₀ / 2) * √(T : ℝ)}
  let ι := Option ({a : Fin K // a ≠ 0} × Bool)
  let S : ι → Set (Fin K × ℕ)
    | none => {p | p.1 = 0}
    | some (a, false) => {p | p.1 = a.1 ∧ p.2 < m₁}
    | some (a, true) => {p | p.1 = a.1 ∧ m₁ ≤ p.2 ∧ p.2 < m₂}
  let Ev : ι → Set Ω
    | none => FutT
    | some (a, false) => E₁ a.1
    | some (a, true) => E₂ a.1
  have hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j) := by
    rintro (_ | ⟨⟨a₁, ha₁⟩, b₁⟩) (_ | ⟨⟨a₂, ha₂⟩, b₂⟩) hne
    · exact absurd rfl hne
    · cases b₂ <;> rw [Set.disjoint_left] <;> rintro ⟨b, j⟩ hb₁ hb₂ <;>
        exact ha₂ (hb₁.symm.trans hb₂.1).symm
    · cases b₁ <;> rw [Set.disjoint_left] <;> rintro ⟨b, j⟩ hb₁ hb₂ <;>
        exact ha₁ (hb₂.symm.trans hb₁.1).symm
    · cases b₁ <;> cases b₂ <;> rw [Set.disjoint_left] <;> rintro ⟨b, j⟩ hb₁ hb₂
      · exact absurd (Subtype.ext (hb₁.1.symm.trans hb₂.1)) (by
          intro h; apply hne; congr 1; exact Prod.ext h rfl)
      · by_cases ha : a₁ = a₂
        · subst ha; exact not_le_of_gt hb₁.2 hb₂.2.1
        · exact ha (hb₁.1.symm.trans hb₂.1)
      · by_cases ha : a₁ = a₂
        · subst ha; exact not_le_of_gt hb₂.2 hb₁.2.1
        · exact ha (hb₁.1.symm.trans hb₂.1)
      · exact absurd (Subtype.ext (hb₁.1.symm.trans hb₂.1)) (by
          intro h; apply hne; congr 1; exact Prod.ext h rfl)
  have hEv_meas : ∀ i : ι,
      MeasurableSet[⨆ p ∈ S i, MeasurableSpace.comap (tape' p.1 p.2) inferInstance] (Ev i) := by
    rintro (_ | ⟨⟨a, ha⟩, b⟩)
    · have hEq : FutT = ⋂ k ∈ Finset.Icc m₁ T,
          {ω | μ - c / √(T : ℝ) < tapeMean tape' 0 k ω + γ₁' / √(k : ℝ)} := by ext ω; simp [FutT]
      rw [show Ev none = FutT from rfl, hEq]
      refine MeasurableSet.biInter (Finset.Icc m₁ T).countable_toSet fun k _ ↦ ?_
      refine measurableSet_lt (mδ := ⨆ p ∈ S none,
          MeasurableSpace.comap (tape' p.1 p.2) inferInstance) measurable_const ?_
      have htm : Measurable[⨆ p ∈ S none, MeasurableSpace.comap (tape' p.1 p.2) inferInstance]
          (tapeMean tape' 0 k) := by
        by_cases hk0 : k = 0
        · subst hk0
          rw [show tapeMean tape' 0 0 = fun _ ↦ 0 from funext (tapeMean_zero tape' 0)]
          exact measurable_const
        · rw [show tapeMean tape' 0 k = fun ω ↦ (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, tape' 0 j ω from
            funext fun ω ↦ by rw [tapeMean_of_pos _ _ (Nat.pos_of_ne_zero hk0), tapeSum_def]]
          exact (Finset.measurable_fun_sum _ fun j _ ↦
            measurable_tape_in_block (S := S none) (b := 0) (j := j) rfl).const_mul _
      exact htm.add measurable_const
    · cases b
      · refine measurableSet_le (mδ := ⨆ p ∈ S (some (⟨a, ha⟩, false)),
            MeasurableSpace.comap (tape' p.1 p.2) inferInstance) ?_ measurable_const
        exact Finset.measurable_fun_sum _ fun j hj ↦
          (measurable_tape_in_block (S := S (some (⟨a, ha⟩, false))) (b := a) (j := j)
            ⟨rfl, Finset.mem_range.mp hj⟩).sub_const μ
      · have hEq : E₂ a = ⋂ u ∈ Finset.range (m₂ - m₁ + 1),
            {ω | |∑ j ∈ Finset.range u, (tape' a (m₁ + j) ω - μ)| < (C₀ / 2) * √(T : ℝ)} := by
          ext ω; simp [E₂]
        change MeasurableSet[⨆ p ∈ S (some (⟨a, ha⟩, true)),
          MeasurableSpace.comap (tape' p.1 p.2) inferInstance] (E₂ a)
        rw [hEq]
        refine MeasurableSet.biInter (Finset.range (m₂ - m₁ + 1)).countable_toSet fun u hu ↦ ?_
        refine measurableSet_lt (mδ := ⨆ p ∈ S (some (⟨a, ha⟩, true)),
            MeasurableSpace.comap (tape' p.1 p.2) inferInstance) ?_ measurable_const
        refine continuous_abs.measurable.comp (Finset.measurable_fun_sum _ fun j hj ↦ ?_)
        have hj_lt : j < m₂ - m₁ :=
          lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))
        exact (measurable_tape_in_block (S := S (some (⟨a, ha⟩, true))) (b := a) (j := m₁ + j)
          ⟨rfl, Nat.le_add_right _ _, by omega⟩).sub_const μ
  have hprod := measureReal_iInter_eq_prod_of_disjoint_blocks htape'_meas htape'_indep S hS_disj Ev
    hEv_meas
  have hE₂_prob : ∀ a : Fin K, (7 / 8 : ℝ) ≤ P.real (E₂ a) := fun a ↦
    prob_suffix_kolmogorov_ge hmem2 hmean htape'_meas htape'_law htape'_indep hC₀_pos hC₀_kol a
      hT_pos
  have hprod_lb : (1 / 2) * (p₁ * (7 / 8)) ^ (Fintype.card {a : Fin K // a ≠ 0}) ≤
      P.real (⋂ i : ι, Ev i) := by
    rw [hprod, Fintype.prod_option]
    have hrest : (p₁ * (7 / 8)) ^ (Fintype.card {a : Fin K // a ≠ 0}) ≤
        ∏ p : {a : Fin K // a ≠ 0} × Bool, P.real (Ev (some p)) := by
      rw [Fintype.prod_prod_type]
      calc (p₁ * (7 / 8)) ^ (Fintype.card {a : Fin K // a ≠ 0})
          = ∏ _a : {a : Fin K // a ≠ 0}, (p₁ * (7 / 8)) := by
              rw [Finset.prod_const, Finset.card_univ]
        _ ≤ ∏ a : {a : Fin K // a ≠ 0},
              (P.real (Ev (some (a, false))) * P.real (Ev (some (a, true)))) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun a _ ↦ ?_
            exact mul_le_mul (hpref a.1).le (hE₂_prob a.1) (by norm_num) (by positivity)
        _ = ∏ a : {a : Fin K // a ≠ 0}, ∏ b : Bool, P.real (Ev (some (a, b))) := by
            refine Finset.prod_congr rfl fun a _ ↦ ?_
            rw [Fintype.prod_bool, mul_comm]
    exact mul_le_mul hfut.le hrest (by positivity) (by positivity)
  have hsub_target : (⋂ i : ι, Ev i) ⊆
      {ω | (∀ k ∈ Finset.Icc m₁ T, μ - c / √(T : ℝ) < tapeMean tape' 0 k ω + γ₁' / √(k : ℝ)) ∧
        ∀ a : Fin K, a ≠ 0 → ∀ k ∈ Finset.Icc m₁ m₂,
          tapeMean tape' a k ω + M₂ / √(T : ℝ) < μ - c / √(T : ℝ)} := by
    intro ω hω; rw [Set.mem_iInter] at hω
    refine ⟨hω none, fun a ha k hk ↦ ?_⟩
    have h1 := hω (some (⟨a, ha⟩, false)); have h2 := hω (some (⟨a, ha⟩, true))
    simp only [Ev, E₁, E₂, Set.mem_ofPred_eq] at h1 h2
    have hk_mem := Finset.mem_Icc.mp hk
    have hk_pos_nat : 0 < k := lt_of_lt_of_le (le_max_left 1 _) hk_mem.1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
    have hu : k - m₁ ≤ m₂ - m₁ := by omega
    have hsum_split : ∑ j ∈ Finset.range k, (tape' a j ω - μ) =
        ∑ j ∈ Finset.range m₁, (tape' a j ω - μ) +
          ∑ j ∈ Finset.range (k - m₁), (tape' a (m₁ + j) ω - μ) := by
      have hadd := Finset.sum_range_add (fun j ↦ tape' a j ω - μ) m₁ (k - m₁)
      rwa [Nat.add_sub_of_le hk_mem.1] at hadd
    have hsum_neg : ∑ j ∈ Finset.range k, (tape' a j ω - μ) < -(C₀ / 2) * √(T : ℝ) := by
      have h2u := (abs_lt.mp (h2 (k - m₁) hu)).2; linarith
    have hmean_sub : tapeMean tape' a k ω - μ =
        (∑ j ∈ Finset.range k, (tape' a j ω - μ)) / (k : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← tapeSum_def, tapeMean_of_pos _ _ hk_pos_nat]
      field_simp [hk_pos.ne']
    have hk_ub : (k : ℝ) ≤ 3 * (T : ℝ) / (4 * (K : ℝ) ^ 2) :=
      (Nat.cast_le.mpr hk_mem.2).trans (Nat.floor_le (by positivity))
    have hdiv_ub : -(C₀ / 2) * √(T : ℝ) / (k : ℝ) ≤ -(2 * (K : ℝ) ^ 2 * C₀ / 3) / √(T : ℝ) := by
      have hdiv1 : (C₀ / 2) * √(T : ℝ) / (3 * (T : ℝ) / (4 * (K : ℝ) ^ 2)) ≤
          (C₀ / 2) * √(T : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hk_pos hk_ub
      have hid : (C₀ / 2) * √(T : ℝ) / (3 * (T : ℝ) / (4 * (K : ℝ) ^ 2)) =
          (2 * (K : ℝ) ^ 2 * C₀ / 3) / √(T : ℝ) := by
        have hTsq : √(T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_rpos.le
        field_simp [hT_rpos.ne', hK_pos.ne', (Real.sqrt_pos.mpr hT_rpos).ne']
        nlinarith [hTsq]
      rw [hid] at hdiv1
      linarith [show -(C₀ / 2) * √(T : ℝ) / (k : ℝ) = -((C₀ / 2) * √(T : ℝ) / (k : ℝ)) by ring,
        show -(2 * (K : ℝ) ^ 2 * C₀ / 3) / √(T : ℝ) = -((2 * (K : ℝ) ^ 2 * C₀ / 3) / √(T : ℝ))
          by ring]
    have hmean_lt : tapeMean tape' a k ω - μ < -(c / √(T : ℝ)) - M₂ / √(T : ℝ) := by
      have h1' : tapeMean tape' a k ω - μ < -(C₀ / 2) * √(T : ℝ) / (k : ℝ) :=
        hmean_sub ▸ div_lt_div_of_pos_right hsum_neg hk_pos
      have h2' : -(2 * (K : ℝ) ^ 2 * C₀ / 3) / √(T : ℝ) < -(c + M₂) / √(T : ℝ) :=
        div_lt_div_of_pos_right (neg_lt_neg hC₀_drift) (Real.sqrt_pos.mpr hT_rpos)
      have h3' : -(c + M₂) / √(T : ℝ) = -(c / √(T : ℝ)) - M₂ / √(T : ℝ) := by ring
      linarith
    linarith
  exact hprod_lb.trans (measureReal_mono hsub_target)

/-- Core lock-in event probability lower bound combining the maximal inequality on arm `0` and
prefix/Kolmogorov bounds on non-`0` arms across disjoint tape index blocks. -/
theorem exists_const_eventually_le_prob_lockIn_core
    {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {μ : ℝ}
    (hsubG : HasSubgaussianMGF (fun x ↦ x - μ) 1 ν) (hσ_pos : 0 < √(variance id ν))
    {tape : Fin K → ℕ → Ω → ℝ} (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    {γ₁' : ℝ} {M₂ : ℝ} :
    ∃ c > 0, ∃ κ > 0, ∀ᶠ T : ℕ in atTop,
      κ ≤ P.real {ω |
        (∀ k ∈ Finset.Icc (max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊) T,
          μ - c / √(T : ℝ) < tapeMean tape 0 k ω + γ₁' / √(k : ℝ)) ∧
        ∀ a : Fin K, a ≠ 0 →
          ∀ k ∈ Finset.Icc (max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊)
            ⌊3 * (T : ℝ) / (4 * (K : ℝ) ^ 2)⌋₊,
            tapeMean tape a k ω + M₂ / √(T : ℝ) < μ - c / √(T : ℝ)} := by
  classical
  obtain ⟨hmem2, hmean⟩ := mean_and_memLp_of_hasSubgaussianMGF hsubG
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  let tape' : Fin K → ℕ → Ω → ℝ := fun b j ↦ (htape_law b j).aemeasurable.mk (tape b j)
  have htape'_meas : ∀ b j, Measurable (tape' b j) :=
    fun b j ↦ (htape_law b j).aemeasurable.measurable_mk
  have htape'_ae : ∀ b j, tape b j =ᵐ[P] tape' b j :=
    fun b j ↦ (htape_law b j).aemeasurable.ae_eq_mk
  have htape'_law : ∀ b j, HasLaw (tape' b j) ν P := fun b j ↦
    ⟨(htape'_meas b j).aemeasurable,
      (Measure.map_congr (htape'_ae b j).symm).trans (htape_law b j).map_eq⟩
  have htape'_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape' p.1 p.2) P :=
    htape_indep.congr fun p ↦ htape'_ae p.1 p.2
  obtain ⟨c, hc_pos, hfut_lt⟩ := exists_futT_const hK hsubG hσ_pos htape'_meas htape'_law
    htape'_indep γ₁'
  let σ : ℝ := √(variance id ν)
  let C₀ : ℝ := max (4 * σ / (K : ℝ)) (3 * (c + M₂ + 1) / (2 * (K : ℝ) ^ 2))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hC₀_drift : c + M₂ < 2 * (K : ℝ) ^ 2 * C₀ / 3 := by
    have h1 : 3 * (c + M₂ + 1) / (2 * (K : ℝ) ^ 2) ≤ C₀ := le_max_right _ _
    have h2 : 3 * (c + M₂ + 1) ≤ C₀ * (2 * (K : ℝ) ^ 2) := (div_le_iff₀ (by positivity)).mp h1
    linarith [mul_comm C₀ (2 * (K : ℝ) ^ 2)]
  let p₁ : ℝ := cdf (gaussianReal 0 (variance id ν).toNNReal) (-2 * (K : ℝ) * C₀) / 2
  have hvar_pos : 0 < variance id ν := by
    by_contra! hle; have h0 := Real.sqrt_eq_zero_of_nonpos hle; linarith
  have hp₁_pos : 0 < p₁ :=
    half_pos (cdf_gaussianReal_pos 0 (ne_of_gt (Real.toNNReal_pos.mpr hvar_pos)) _)
  let κ : ℝ := (1 / 2) * (p₁ * (7 / 8)) ^ (Fintype.card {a : Fin K // a ≠ 0})
  have hκ_pos : 0 < κ := by positivity
  refine ⟨c, hc_pos, κ, hκ_pos, ?_⟩
  have hprefix_all : ∀ᶠ T : ℕ in atTop, ∀ a : Fin K, p₁ < P.real {ω |
      ∑ j ∈ Finset.range (max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊),
        (tape' a j ω - μ) ≤ -C₀ * √(T : ℝ)} :=
    eventually_all.mpr fun a ↦ eventually_prob_prefix_sum_le' hmem2 hmean hσ_pos htape'_law
      htape'_indep hC₀_pos a
  filter_upwards [hfut_lt, hprefix_all, eventually_ge_atTop (8 * K ^ 2)] with T hfut hpref hT_ge
  have hlb := prob_lockIn_core_at_T hK hmem2 hmean htape'_meas htape'_law htape'_indep hC₀_pos
    (le_max_left _ _) hC₀_drift hp₁_pos.le hT_ge hfut hpref
  let m₁ : ℕ := max 1 ⌈(T : ℝ) / (4 * (K : ℝ) ^ 2)⌉₊
  let m₂ : ℕ := ⌊3 * (T : ℝ) / (4 * (K : ℝ) ^ 2)⌋₊
  have hm₂_le : m₂ ≤ T := by
    have hK4 : (4 : ℝ) * (K : ℝ) ^ 2 ≥ 16 := by nlinarith [show (2 : ℝ) ≤ K by exact_mod_cast hK]
    have h1 : (m₂ : ℝ) ≤ 3 * (T : ℝ) / (4 * (K : ℝ) ^ 2) := Nat.floor_le (by positivity)
    have h2 : 3 * (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ (T : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    exact_mod_cast h1.trans h2
  have hall : ∀ᵐ ω ∂P, ∀ b : Fin K, ∀ j ∈ Finset.range T, tape b j ω = tape' b j ω := by
    rw [ae_all_iff]; intro b
    exact (Filter.eventually_all_finset (Finset.range T)).mpr fun j _ ↦ htape'_ae b j
  have hcongr : ({ω | (∀ k ∈ Finset.Icc m₁ T,
        μ - c / √(T : ℝ) < tapeMean tape' 0 k ω + γ₁' / √(k : ℝ)) ∧
      ∀ a : Fin K, a ≠ 0 → ∀ k ∈ Finset.Icc m₁ m₂,
        tapeMean tape' a k ω + M₂ / √(T : ℝ) < μ - c / √(T : ℝ)} : Set Ω) =ᵐ[P]
      {ω | (∀ k ∈ Finset.Icc m₁ T,
        μ - c / √(T : ℝ) < tapeMean tape 0 k ω + γ₁' / √(k : ℝ)) ∧
      ∀ a : Fin K, a ≠ 0 → ∀ k ∈ Finset.Icc m₁ m₂,
        tapeMean tape a k ω + M₂ / √(T : ℝ) < μ - c / √(T : ℝ)} := by
    refine hall.mono fun ω hω ↦ ?_
    have htm_eq : ∀ b k, k ≤ T → tapeMean tape' b k ω = tapeMean tape b k ω := fun b k hk ↦ by
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp only [tapeMean_of_pos _ _ (Nat.pos_of_ne_zero hk0), tapeSum_def]
        congr 1; exact Finset.sum_congr rfl fun j hj ↦
          (hω b j (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hk))).symm
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hL, hR⟩ ↦ ?_, fun ⟨hL, hR⟩ ↦ ?_⟩
    · exact ⟨fun k hk ↦ by rw [← htm_eq 0 k (Finset.mem_Icc.mp hk).2]; exact hL k hk,
        fun a ha k hk ↦ by
          rw [← htm_eq a k ((Finset.mem_Icc.mp hk).2.trans hm₂_le)]; exact hR a ha k hk⟩
    · exact ⟨fun k hk ↦ by rw [htm_eq 0 k (Finset.mem_Icc.mp hk).2]; exact hL k hk,
        fun a ha k hk ↦ by
          rw [htm_eq a k ((Finset.mem_Icc.mp hk).2.trans hm₂_le)]; exact hR a ha k hk⟩
  rw [← measureReal_congr hcongr]
  exact hlb

/-- Upper bound on the pseudo-UCB bonus `β / √m` when `T / (4K²) ≤ m`. -/
theorem bonus_div_sqrt_le_of_ge {K T : ℕ} [NeZero K] (hT : 0 < T) {m β : ℝ}
    (hm : (T : ℝ) / (4 * (K : ℝ) ^ 2) ≤ m) :
    β / √m ≤ max 0 (2 * (K : ℝ) * β) / √(T : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm
  rcases le_or_gt β 0 with hβ | hβ
  · exact (div_nonpos_of_nonpos_of_nonneg hβ (Real.sqrt_nonneg _)).trans
      (div_nonneg (le_max_left _ _) (Real.sqrt_nonneg _))
  · have hT_le : (T : ℝ) ≤ (2 * (K : ℝ)) ^ 2 * m := by
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (K : ℝ) ^ 2)).mp hm; linarith
    have hsq : √(T : ℝ) ≤ 2 * (K : ℝ) * √m := by
      calc √(T : ℝ) ≤ √((2 * (K : ℝ)) ^ 2 * m) := Real.sqrt_le_sqrt hT_le
        _ = 2 * (K : ℝ) * √m := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hdiv1 : β / √m ≤ (2 * (K : ℝ) * β) / √(T : ℝ) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hm_pos) (Real.sqrt_pos.mpr hT_pos)]
      nlinarith [hβ.le]
    exact hdiv1.trans (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

end LockInCoreAndDeltas

end Papers.arxiv_2511_18750
