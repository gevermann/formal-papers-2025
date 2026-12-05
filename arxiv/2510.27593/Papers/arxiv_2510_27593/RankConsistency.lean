module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derik T. Boonstra, Rakheon Kim, Dean M.
   Young, "Subspace Ordering for Maximum Response Preservation in Sufficient Dimension
   Reduction", arXiv:2510.27593 (v2), https://arxiv.org/abs/2510.27593. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27593.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Variance

/-!
# Rank-Order Consistency Lemma (`lemma:rank`) and Weak Law of Large Numbers

Formalizes Lemma 4 of Boonstra, Kim, and Young (`arXiv:2510.27593v2`,
Section 3.2) together with continuous-mapping convergence-in-probability lemmas and the $L^1$
Weak Law of Large Numbers used in `SampleOrderConsistency.lean`:

- **Lemma 4 (`lemma:rank`)**: If $\hat{\theta}_j^{(n)} \xrightarrow{P} \theta_j$ for each
  $j = 1, \ldots, p$ and $\min_{i \ne j} |\theta_i - \theta_j| \ge \varepsilon > 0$, then
  $\mathbb{P}(\mathcal{R}(\hat{\boldsymbol{\theta}}^{(n)}) = \mathcal{R}(\boldsymbol{\theta}))
  \to 1$.
- Continuous-mapping arithmetic for convergence in probability (`MeasureTheory.TendstoInMeasure`).
- Weak Law of Large Numbers for i.i.d. integrable sequences with sample size $N_n \to \infty$ via
  truncation and Chebyshev's inequality.

## Main declarations

- `Papers.arxiv_2510_27593.tendsto_prob_rankOrder_eq` (Lemma 4).
- `Papers.arxiv_2510_27593.tendstoInMeasure_sampleMean_of_iIndepFun_integrable`.
- `Papers.arxiv_2510_27593.tendstoInMeasure_div_const`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.27593v2`), Section 3.2: `tendsto_prob_rankOrder_eq`.

## Source notes

None for Lemma 4.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27593

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

section Lemma4RankConsistency

/-- **Lemma 4 (`lemma:rank`)**: If $\hat{\theta}_j^{(n)} \xrightarrow{P} \theta_j$ for every
$j$ and the entries of $\boldsymbol{\theta}$ are $\varepsilon$-separated
($|\theta_i - \theta_j| \ge \varepsilon > 0$ for all $i \ne j$), then
$\mathbb{P}(\mathcal{R}(\hat{\boldsymbol{\theta}}^{(n)}) = \mathcal{R}(\boldsymbol{\theta}))
\to 1$. -/
theorem tendsto_prob_rankOrder_eq {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype α]
    (θ : α → ℝ) (θHat : ℕ → α → Ω → ℝ)
    (hmeas : ∀ n j, Measurable (θHat n j))
    (hconv : ∀ j : α, TendstoInMeasure P (fun n ω ↦ θHat n j ω) atTop (fun _ ↦ θ j))
    (hsep : ∃ ε : ℝ, 0 < ε ∧ ∀ i j : α, i ≠ j → ε ≤ |θ i - θ j|) :
    Tendsto (fun n ↦ P.real {ω | rankOrder (fun j ↦ θHat n j ω) = rankOrder θ})
      atTop (𝓝 1) := by
  classical
  obtain ⟨ε, hε_pos, hsep⟩ := hsep
  set δ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  have hsubset : ∀ n : ℕ,
      {ω | rankOrder (fun j ↦ θHat n j ω) ≠ rankOrder θ} ⊆
        ⋃ j ∈ (Finset.univ : Finset α), {ω | δ ≤ ‖θHat n j ω - θ j‖} := by
    intro n ω hne
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_ofPred_eq, Real.norm_eq_abs]
    by_contra hall
    push Not at hall
    apply hne
    ext j
    simp only [rankOrder_apply]
    congr 2
    refine Finset.ext fun i ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · have hdist : ε ≤ |θ i - θ j| := hsep i j hij
      have hbi : |θHat n i ω - θ i| < δ := hall i
      have hbj : |θHat n j ω - θ j| < δ := hall j
      have hbi_bounds := abs_lt.mp hbi
      have hbj_bounds := abs_lt.mp hbj
      dsimp [δ] at hbi_bounds hbj_bounds
      rcases lt_trichotomy (θ j) (θ i) with hlt | heq | hgt
      · have hdiff : ε ≤ θ i - θ j := by
          rwa [abs_of_pos (sub_pos.mpr hlt)] at hdist
        have hhat_lt : θHat n j ω < θHat n i ω := by linarith
        exact iff_of_true hhat_lt hlt
      · exact absurd heq (fun h ↦ by simp [h] at hdist; linarith)
      · have hdiff : ε ≤ θ j - θ i := by
          have : |θ i - θ j| = θ j - θ i := by
            rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hgt)]
          rwa [this] at hdist
        have hhat_gt : θHat n i ω < θHat n j ω := by linarith
        exact iff_of_false (not_lt.mpr hhat_gt.le) (not_lt.mpr hgt.le)
  have hmeas_eq : ∀ n : ℕ,
      MeasurableSet {ω | rankOrder (fun j ↦ θHat n j ω) = rankOrder θ} := by
    intro n
    have heq_set :
        {ω | rankOrder (fun j ↦ θHat n j ω) = rankOrder θ} =
          ⋂ j : α, {ω | (Finset.univ.filter fun i : α ↦ θHat n j ω < θHat n i ω).card =
            (Finset.univ.filter fun i : α ↦ θ j < θ i).card} := by
      ext ω
      simp [funext_iff, rankOrder_apply]
    rw [heq_set]
    refine MeasurableSet.iInter fun j ↦ ?_
    have hcard_meas : Measurable fun ω ↦
        (Finset.univ.filter fun i : α ↦ θHat n j ω < θHat n i ω).card := by
      have : (fun ω ↦ (Finset.univ.filter fun i : α ↦ θHat n j ω < θHat n i ω).card) =
          fun ω ↦ ∑ i : α, if θHat n j ω < θHat n i ω then 1 else 0 := by
        ext ω
        rw [Finset.card_filter]
      rw [this]
      refine Finset.measurable_sum _ fun i _ ↦ ?_
      exact Measurable.ite (measurableSet_lt (hmeas n j) (hmeas n i))
        measurable_const measurable_const
    exact hcard_meas (measurableSet_singleton _)
  have hsum_zero :
      Tendsto (fun n ↦ ∑ j : α, P.real {ω | δ ≤ ‖θHat n j ω - θ j‖}) atTop (𝓝 0) := by
    classical
    have hfin : ∀ s : Finset α,
        Tendsto (fun n ↦ ∑ j ∈ s, P.real {ω | δ ≤ ‖θHat n j ω - θ j‖}) atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using (tendstoInMeasure_iff_measureReal_norm.mp (hconv a) δ hδ_pos).add ih
    exact hfin Finset.univ
  have hzero :
      Tendsto (fun n ↦ P.real {ω | rankOrder (fun j ↦ θHat n j ω) ≠ rankOrder θ})
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_zero
      (fun _ ↦ measureReal_nonneg)
      (fun n ↦ ?_)
    calc P.real {ω | rankOrder (fun j ↦ θHat n j ω) ≠ rankOrder θ}
      _ ≤ ∑ j ∈ (Finset.univ : Finset α), P.real {ω | δ ≤ ‖θHat n j ω - θ j‖} := by
          have hunion : P {ω | rankOrder (fun j ↦ θHat n j ω) ≠ rankOrder θ} ≤
              ∑ j ∈ (Finset.univ : Finset α), P {ω | δ ≤ ‖θHat n j ω - θ j‖} :=
            (measure_mono (hsubset n)).trans (measure_biUnion_finset_le Finset.univ _)
          simpa [Measure.real, ENNReal.toReal_sum (fun j _ ↦ measure_ne_top P _)] using
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top P _) hunion
  have hcompl : ∀ n : ℕ,
      P.real {ω | rankOrder (fun j ↦ θHat n j ω) = rankOrder θ} =
        1 - P.real {ω | rankOrder (fun j ↦ θHat n j ω) ≠ rankOrder θ} := by
    intro n
    have h1 := measure_compl (hmeas_eq n) (measure_ne_top P _)
    have hset : {ω | rankOrder (fun j ↦ θHat n j ω) = rankOrder θ}ᶜ =
        {ω | rankOrder (fun j ↦ θHat n j ω) ≠ rankOrder θ} := rfl
    rw [hset, measure_univ] at h1
    simp only [Measure.real, h1]
    rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    ring
  simp_rw [hcompl]
  simpa using tendsto_const_nhds.sub hzero

end Lemma4RankConsistency

section TendstoInMeasureArithmetic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma tendstoInMeasure_const_add {f : ℕ → Ω → ℝ} {a c : ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a)) :
    TendstoInMeasure P (fun n ω ↦ c + f n ω) atTop (fun _ ↦ c + a) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  simpa [add_sub_add_left_eq_sub] using hf ε hε

lemma tendstoInMeasure_add_const {f g : ℕ → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a))
    (hg : TendstoInMeasure P g atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun n ω ↦ f n ω + g n ω) atTop (fun _ ↦ a + b) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n ↦ P {ω | ε / 2 ≤ ‖f n ω - a‖} + P {ω | ε / 2 ≤ ‖g n ω - b‖}) ?_
    (fun _ ↦ zero_le) (fun n ↦ ?_)
  · simpa using (hf (ε / 2) hε2).add (hg (ε / 2) hε2)
  · have hsub :
        {ω | ε ≤ ‖(f n ω + g n ω) - (a + b)‖} ⊆
          {ω | ε / 2 ≤ ‖f n ω - a‖} ∪ {ω | ε / 2 ≤ ‖g n ω - b‖} := by
      intro ω hω
      simp only [mem_ofPred_eq, Real.norm_eq_abs, mem_union] at hω ⊢
      by_contra hnot
      push Not at hnot
      have htri : |(f n ω + g n ω) - (a + b)| ≤ |f n ω - a| + |g n ω - b| := by
        have : (f n ω + g n ω) - (a + b) = (f n ω - a) + (g n ω - b) := by ring
        rw [this]
        exact abs_add_le _ _
      linarith [hnot.1, hnot.2]
    exact (measure_mono hsub).trans (measure_union_le _ _)

lemma tendstoInMeasure_sub_const {f g : ℕ → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a))
    (hg : TendstoInMeasure P g atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun n ω ↦ f n ω - g n ω) atTop (fun _ ↦ a - b) := by
  have hg_neg : TendstoInMeasure P (fun n ω ↦ -g n ω) atTop (fun _ ↦ -b) := by
    rw [tendstoInMeasure_iff_norm] at hg ⊢
    intro ε hε
    simpa [Real.norm_eq_abs, abs_sub_comm, sub_neg_eq_add, neg_add_eq_sub] using hg ε hε
  simpa [sub_eq_add_neg] using tendstoInMeasure_add_const hf hg_neg

lemma tendstoInMeasure_const_mul {f : ℕ → Ω → ℝ} {c a : ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a)) :
    TendstoInMeasure P (fun n ω ↦ c * f n ω) atTop (fun _ ↦ c * a) := by
  by_cases hc : c = 0
  · subst hc
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hemp : ∀ n : ℕ, {ω : Ω | ε ≤ ‖(0 : ℝ) * f n ω - 0 * a‖} = ∅ := by
      intro n
      ext ω
      simp [not_le.mpr hε]
    simp_rw [hemp, measure_empty]
    exact tendsto_const_nhds
  · rw [tendstoInMeasure_iff_norm] at hf ⊢
    intro ε hε
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    have heq : ∀ n : ℕ, {ω | ε ≤ ‖c * f n ω - c * a‖} = {ω | ε / |c| ≤ ‖f n ω - a‖} := by
      intro n
      ext ω
      simp only [mem_ofPred_eq, Real.norm_eq_abs, ← mul_sub, abs_mul]
      rw [div_le_iff₀ hc_pos, mul_comm]
    simp_rw [heq]
    exact hf (ε / |c|) (div_pos hε hc_pos)

lemma tendstoInMeasure_mul_const {f g : ℕ → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a))
    (hg : TendstoInMeasure P g atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun n ω ↦ f n ω * g n ω) atTop (fun _ ↦ a * b) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  set M := |a| + |b| + 1
  have hM_pos : 0 < M := by positivity
  set δ := min 1 (ε / (3 * M))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n ↦ P {ω | δ ≤ ‖f n ω - a‖} + P {ω | δ ≤ ‖g n ω - b‖}) ?_
    (fun _ ↦ zero_le) (fun n ↦ ?_)
  · simpa using (hf δ hδ_pos).add (hg δ hδ_pos)
  · have hsub :
        {ω | ε ≤ ‖f n ω * g n ω - a * b‖} ⊆
          {ω | δ ≤ ‖f n ω - a‖} ∪ {ω | δ ≤ ‖g n ω - b‖} := by
      intro ω hω
      simp only [mem_ofPred_eq, Real.norm_eq_abs, mem_union] at hω ⊢
      by_contra hnot
      push Not at hnot
      have h1 : |f n ω - a| < δ := hnot.1
      have h2 : |g n ω - b| < δ := hnot.2
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδ2 : δ ≤ ε / (3 * M) := min_le_right _ _
      have hdecomp : f n ω * g n ω - a * b =
          (f n ω - a) * (g n ω - b) + a * (g n ω - b) + (f n ω - a) * b := by ring
      have htri : |f n ω * g n ω - a * b| ≤
          |f n ω - a| * |g n ω - b| + |a| * |g n ω - b| + |f n ω - a| * |b| := by
        rw [hdecomp]
        calc |(f n ω - a) * (g n ω - b) + a * (g n ω - b) + (f n ω - a) * b|
          _ ≤ |(f n ω - a) * (g n ω - b) + a * (g n ω - b)| + |(f n ω - a) * b| :=
              abs_add_le _ _
          _ ≤ |(f n ω - a) * (g n ω - b)| + |a * (g n ω - b)| + |(f n ω - a) * b| := by
              linarith [abs_add_le ((f n ω - a) * (g n ω - b)) (a * (g n ω - b))]
          _ = |f n ω - a| * |g n ω - b| + |a| * |g n ω - b| + |f n ω - a| * |b| := by
              simp [abs_mul]
      have ht1 : |f n ω - a| * |g n ω - b| < δ * 1 := by
        nlinarith [abs_nonneg (f n ω - a), abs_nonneg (g n ω - b)]
      have ht2 : |a| * |g n ω - b| ≤ |a| * δ :=
        mul_le_mul_of_nonneg_left h2.le (abs_nonneg a)
      have ht3 : |f n ω - a| * |b| ≤ δ * |b| :=
        mul_le_mul_of_nonneg_right h1.le (abs_nonneg b)
      have hsum_bound : δ * 1 + |a| * δ + δ * |b| = M * δ := by
        dsimp [M]
        ring
      have hMδ : M * δ ≤ ε / 3 := by
        calc M * δ ≤ M * (ε / (3 * M)) := mul_le_mul_of_nonneg_left hδ2 hM_pos.le
          _ = ε / 3 := by field_simp
      linarith
    exact (measure_mono hsub).trans (measure_union_le _ _)

lemma tendstoInMeasure_abs_const {f : ℕ → Ω → ℝ} {a : ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a)) :
    TendstoInMeasure P (fun n ω ↦ |f n ω|) atTop (fun _ ↦ |a|) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf ε hε)
    (fun _ ↦ zero_le)
    (fun n ↦ measure_mono fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  exact hω.trans (abs_abs_sub_abs_le _ _)

lemma tendstoInMeasure_sqrt_const {f : ℕ → Ω → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a)) :
    TendstoInMeasure P (fun n ω ↦ Real.sqrt (f n ω)) atTop (fun _ ↦ Real.sqrt a) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  set δ := min (a / 2) (ε * Real.sqrt a)
  have hδ_pos : 0 < δ := lt_min (half_pos ha) (mul_pos hε (Real.sqrt_pos.mpr ha))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf δ hδ_pos)
    (fun _ ↦ zero_le)
    (fun n ↦ measure_mono fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  by_contra hlt
  push Not at hlt
  have h1 : |f n ω - a| < a / 2 := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 : |f n ω - a| < ε * Real.sqrt a := lt_of_lt_of_le hlt (min_le_right _ _)
  have hf_nonneg : 0 ≤ f n ω := by linarith [(abs_lt.mp h1).1]
  have hsum_pos : 0 < Real.sqrt (f n ω) + Real.sqrt a := by positivity
  have hdiff_id : (Real.sqrt (f n ω) - Real.sqrt a) * (Real.sqrt (f n ω) + Real.sqrt a) =
      f n ω - a := by
    calc (Real.sqrt (f n ω) - Real.sqrt a) * (Real.sqrt (f n ω) + Real.sqrt a)
      _ = Real.sqrt (f n ω) ^ 2 - Real.sqrt a ^ 2 := by ring
      _ = f n ω - a := by rw [Real.sq_sqrt hf_nonneg, Real.sq_sqrt ha.le]
  have habs_mul : |Real.sqrt (f n ω) - Real.sqrt a| * (Real.sqrt (f n ω) + Real.sqrt a) =
      |f n ω - a| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul, hdiff_id]
  have hge : Real.sqrt a ≤ Real.sqrt (f n ω) + Real.sqrt a := by
    linarith [Real.sqrt_nonneg (f n ω)]
  nlinarith

lemma tendstoInMeasure_inv_const {f : ℕ → Ω → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a)) :
    TendstoInMeasure P (fun n ω ↦ (f n ω)⁻¹) atTop (fun _ ↦ a⁻¹) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  set δ := min (|a| / 2) (ε * |a| ^ 2 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos ha_pos) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf δ hδ_pos)
    (fun _ ↦ zero_le)
    (fun n ↦ measure_mono fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  by_contra hlt
  push Not at hlt
  have h1 : |f n ω - a| < |a| / 2 := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 : |f n ω - a| < ε * |a| ^ 2 / 2 := lt_of_lt_of_le hlt (min_le_right _ _)
  have hf_abs : |a| / 2 ≤ |f n ω| := by
    have htri : |a| ≤ |f n ω| + |f n ω - a| := by
      calc |a| = |f n ω - (f n ω - a)| := by ring_nf
        _ ≤ |f n ω| + |f n ω - a| := abs_sub _ _
    linarith
  have hf_ne : f n ω ≠ 0 := abs_pos.mp (by linarith)
  have hinv_id : |(f n ω)⁻¹ - a⁻¹| = |f n ω - a| / (|f n ω| * |a|) := by
    rw [inv_sub_inv hf_ne ha, abs_div, abs_mul, abs_sub_comm]
  have hprod_ge : |a| ^ 2 / 2 ≤ |f n ω| * |a| := by nlinarith
  have hprod_ε : ε * (|a| ^ 2 / 2) ≤ ε * (|f n ω| * |a|) :=
    mul_le_mul_of_nonneg_left hprod_ge hε.le
  have h2' : |f n ω - a| < ε * (|a| ^ 2 / 2) := by
    linarith [show ε * |a| ^ 2 / 2 = ε * (|a| ^ 2 / 2) by ring]
  have hω' : ε * (|f n ω| * |a|) ≤ |f n ω - a| :=
    (le_div_iff₀ (mul_pos (abs_pos.mpr hf_ne) ha_pos)).mp (hinv_id ▸ hω)
  exact not_lt_of_ge (hprod_ε.trans hω') h2'

lemma tendstoInMeasure_div_const {f g : ℕ → Ω → ℝ} {a b : ℝ} (hb : b ≠ 0)
    (hf : TendstoInMeasure P f atTop (fun _ ↦ a))
    (hg : TendstoInMeasure P g atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun n ω ↦ f n ω / g n ω) atTop (fun _ ↦ a / b) := by
  simpa [div_eq_mul_inv] using tendstoInMeasure_mul_const hf (tendstoInMeasure_inv_const hb hg)

lemma tendstoInMeasure_of_tendsto_const {u : ℕ → ℝ} {c : ℝ}
    (hu : Tendsto u atTop (𝓝 c)) :
    TendstoInMeasure P (fun n _ ↦ u n) atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [Metric.tendsto_atTop] at hu
  obtain ⟨N, hN⟩ := hu ε hε
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hlt : |u n - c| < ε := by simpa [Real.dist_eq] using hN n hn
  have hemp : {ω : Ω | ε ≤ ‖u n - c‖} = ∅ := by
    ext ω
    simp [Real.norm_eq_abs, not_le.mpr hlt]
  rw [hemp, measure_empty]

end TendstoInMeasureArithmetic

section WeakLawOfLargeNumbers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma tendstoInMeasure_finsetSampleMean_of_l2
    {Y : ℕ → Ω → ℝ} {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hindep : iIndepFun Y P)
    (hmem : ∀ i, MemLp (Y i) 2 P)
    {m C : ℝ} (hmean : ∀ i, ∫ ω, Y i ω ∂P = m) (hvar : ∀ i, variance (Y i) P ≤ C) :
    TendstoInMeasure P (fun n ω ↦ (∑ i ∈ Finset.range (N n), Y i ω) / (N n : ℝ))
      atTop (fun _ ↦ m) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hC_nonneg : 0 ≤ C := (variance_nonneg (Y 0) P).trans (hvar 0)
  have hsum_memLp : ∀ s : Finset ℕ, MemLp (fun ω ↦ ∑ i ∈ s, Y i ω) 2 P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hmem a).add ih
  have hsum_int : ∀ s : Finset ℕ, ∫ ω, (∑ i ∈ s, Y i ω) ∂P = ∑ i ∈ s, ∫ ω, Y i ω ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have ha_int : Integrable (Y a) P := (hmem a).integrable one_le_two
      have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, Y i ω) P := (hsum_memLp s).integrable one_le_two
      simpa [Finset.sum_insert ha, ih] using integral_add ha_int hs_int
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hN.eventually_gt_atTop 0)
  rw [← tendsto_add_atTop_iff_nat N₀]
  have hbound : ∀ n : ℕ,
      P {ω | ε ≤ ‖(∑ i ∈ Finset.range (N (n + N₀)), Y i ω) / (N (n + N₀) : ℝ) - m‖} ≤
        ENNReal.ofReal ((C / (N (n + N₀) : ℝ)) / ε ^ 2) := by
    intro n
    have hn_pos : 0 < N (n + N₀) := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    have hn_ne : (N (n + N₀) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    let S_n : Ω → ℝ := fun ω ↦ (∑ i ∈ Finset.range (N (n + N₀)), Y i ω) / (N (n + N₀) : ℝ)
    have hS_memLp : MemLp S_n 2 P := by
      have hmul :
          MemLp (fun ω ↦ (∑ i ∈ Finset.range (N (n + N₀)), Y i ω) * (N (n + N₀) : ℝ)⁻¹) 2 P :=
        (hsum_memLp (Finset.range (N (n + N₀)))).mul_const _
      simpa [S_n, div_eq_mul_inv] using hmul
    have hS_int : ∫ ω, S_n ω ∂P = m := by
      dsimp [S_n]
      rw [integral_div, hsum_int]
      simp_rw [hmean]
      simp [hn_ne]
    have hS_var : variance S_n P ≤ C / (N (n + N₀) : ℝ) := by
      dsimp [S_n]
      simp_rw [div_eq_mul_inv]
      have hfun : (fun ω ↦ ∑ i ∈ Finset.range (N (n + N₀)), Y i ω) =
          ∑ i ∈ Finset.range (N (n + N₀)), Y i := by
        ext ω
        simp
      rw [variance_mul_const, hfun, IndepFun.variance_sum (fun i _ ↦ hmem i)
        (fun i _ j _ hij ↦ hindep.indepFun hij)]
      have hsum_le : ∑ i ∈ Finset.range (N (n + N₀)), variance (Y i) P ≤ (N (n + N₀) : ℝ) * C := by
        calc ∑ i ∈ Finset.range (N (n + N₀)), variance (Y i) P
          _ ≤ ∑ _ ∈ Finset.range (N (n + N₀)), C := Finset.sum_le_sum fun i _ ↦ hvar i
          _ = (N (n + N₀) : ℝ) * C := by simp
      calc (∑ i ∈ Finset.range (N (n + N₀)), variance (Y i) P) * ((N (n + N₀) : ℝ)⁻¹) ^ 2
        _ ≤ ((N (n + N₀) : ℝ) * C) * ((N (n + N₀) : ℝ)⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_right hsum_le (sq_nonneg _)
        _ = C / (N (n + N₀) : ℝ) := by field_simp
    have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hS_memLp hε
    rw [hS_int] at hcheb
    exact hcheb.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hS_var (sq_nonneg ε)))
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal ((C / (N (n + N₀) : ℝ)) / ε ^ 2)) atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun n ↦ ENNReal.ofReal ((C / (N n : ℝ)) / ε ^ 2)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have hnat : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hN
      simpa using ((tendsto_const_nhds.div_atTop hnat).div_const (ε ^ 2))
    exact (tendsto_add_atTop_iff_nat N₀).mpr hlim0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) hbound

/-- Weak Law of Large Numbers for i.i.d. integrable sequences with sample size $N_n \to \infty$. -/
theorem tendstoInMeasure_sampleMean_of_iIndepFun_integrable
    {Y : ℕ → Ω → ℝ} {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hmeas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hint : Integrable (Y 0) P) :
    TendstoInMeasure P (fun n ω ↦ (∑ i ∈ Finset.range (N n), Y i ω) / (N n : ℝ))
      atTop (fun _ ↦ ∫ ω, Y 0 ω ∂P) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro η hη
  have hε3 : 0 < ε / 3 := by positivity
  let truncM : ℝ → ℝ → ℝ := fun M x ↦ if |x| ≤ M then x else 0
  let tailM : ℝ → ℝ → ℝ := fun M x ↦ if |x| ≤ M then 0 else x
  have hmean_tendsto : Tendsto (fun k : ℕ ↦ ∫ ω, truncM (k + 1 : ℝ) (Y 0 ω) ∂P)
      atTop (𝓝 (∫ ω, Y 0 ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖Y 0 ω‖)
      (fun k ↦ (Measurable.ite (measurableSet_Iic.preimage (hmeas 0).norm)
        (hmeas 0) measurable_const).aestronglyMeasurable) hint.norm ?_ ?_
    · intro k
      filter_upwards with ω
      dsimp [truncM]
      split_ifs <;> simp
    · filter_upwards with ω
      obtain ⟨K, hK⟩ := exists_nat_gt |Y 0 ω|
      refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
      dsimp [truncM]
      split_ifs with hle
      · rfl
      · exfalso
        have hk1 : (K : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast (hk.trans (Nat.le_succ k))
        linarith
  have htail_tendsto : Tendsto (fun k : ℕ ↦ ∫ ω, |tailM (k + 1 : ℝ) (Y 0 ω)| ∂P)
      atTop (𝓝 0) := by
    have h0 : (∫ _ : Ω, (0 : ℝ) ∂P) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖Y 0 ω‖)
      (fun k ↦ (Measurable.ite (measurableSet_Iic.preimage (hmeas 0).norm)
        measurable_const (hmeas 0)).norm.aestronglyMeasurable) hint.norm ?_ ?_
    · intro k
      filter_upwards with ω
      dsimp [tailM]
      split_ifs <;> simp
    · filter_upwards with ω
      obtain ⟨K, hK⟩ := exists_nat_gt |Y 0 ω|
      refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
      dsimp [tailM]
      split_ifs with hle
      · simp
      · exfalso
        have hk1 : (K : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast (hk.trans (Nat.le_succ k))
        linarith
  rw [Metric.tendsto_atTop] at hmean_tendsto htail_tendsto
  obtain ⟨K₁, hK₁⟩ := hmean_tendsto (ε / 3) hε3
  have hex_K : ∃ K : ℕ, K₁ ≤ K ∧
      |∫ ω, truncM (K + 1 : ℝ) (Y 0 ω) ∂P - ∫ ω, Y 0 ω ∂P| < ε / 3 ∧
      ENNReal.ofReal ((∫ ω, |tailM (K + 1 : ℝ) (Y 0 ω)| ∂P) / (ε / 3)) ≤ η / 2 := by
    rcases eq_top_or_lt_top η with rfl | hfin
    · refine ⟨K₁, le_rfl, ?_, by rw [ENNReal.top_div]; exact le_top⟩
      simpa [Real.dist_eq] using hK₁ K₁ le_rfl
    · have hhalf_pos : η / 2 ≠ 0 := (ENNReal.div_pos hη.ne' (by norm_num)).ne'
      have hhalf_top : η / 2 ≠ ⊤ := (ENNReal.div_lt_top hfin.ne two_ne_zero).ne
      have hηr : 0 < (η / 2).toReal := ENNReal.toReal_pos hhalf_pos hhalf_top
      have hprod : 0 < (η / 2).toReal * (ε / 3) := mul_pos hηr hε3
      obtain ⟨K₂, hK₂⟩ := htail_tendsto ((η / 2).toReal * (ε / 3)) hprod
      refine ⟨max K₁ K₂, le_max_left _ _, ?_, ?_⟩
      · simpa [Real.dist_eq] using hK₁ (max K₁ K₂) (le_max_left _ _)
      · have hdist := hK₂ (max K₁ K₂) (le_max_right _ _)
        simp only [Real.dist_eq, sub_zero, abs_of_nonneg
          (integral_nonneg fun _ ↦ abs_nonneg _)] at hdist
        have hdiv_le :
            (∫ ω, |tailM ((max K₁ K₂ : ℕ) + 1 : ℝ) (Y 0 ω)| ∂P) / (ε / 3) ≤ (η / 2).toReal := by
          rw [div_le_iff₀ hε3]
          exact hdist.le
        calc ENNReal.ofReal ((∫ ω, |tailM ((max K₁ K₂ : ℕ) + 1 : ℝ) (Y 0 ω)| ∂P) / (ε / 3))
          _ ≤ ENNReal.ofReal (η / 2).toReal := ENNReal.ofReal_le_ofReal hdiv_le
          _ = η / 2 := ENNReal.ofReal_toReal hhalf_top
  obtain ⟨K, _, hbias, htail_markov⟩ := hex_K
  set B : ℝ := (K + 1 : ℝ)
  have hB_pos : 0 < B := by positivity
  let Y_B : ℕ → Ω → ℝ := fun i ω ↦ truncM B (Y i ω)
  let R_B : ℕ → Ω → ℝ := fun i ω ↦ tailM B (Y i ω)
  have htrunc_meas : Measurable (truncM B) :=
    Measurable.ite (measurableSet_Iic.preimage measurable_norm) measurable_id measurable_const
  have htail_meas : Measurable (tailM B) :=
    Measurable.ite (measurableSet_Iic.preimage measurable_norm) measurable_const measurable_id
  have hYB_indep : iIndepFun Y_B P := hindep.comp (fun _ ↦ truncM B) (fun _ ↦ htrunc_meas)
  have hYB_memLp : ∀ i, MemLp (Y_B i) 2 P := by
    intro i
    refine MemLp.of_bound (htrunc_meas.comp (hmeas i)).aestronglyMeasurable B ?_
    filter_upwards with ω
    dsimp [Y_B, truncM]
    split_ifs with hle
    · simpa using hle
    · simp [hB_pos.le]
  have hYB_ident : ∀ i, IdentDistrib (Y_B i) (Y_B 0) P P := fun i ↦
    (hident i).comp htrunc_meas
  have hYB_mean : ∀ i, ∫ ω, Y_B i ω ∂P = ∫ ω, Y_B 0 ω ∂P := fun i ↦
    (hYB_ident i).integral_eq
  have hYB_var : ∀ i, variance (Y_B i) P ≤ (2 * B) ^ 2 := by
    intro i
    rw [variance_eq_integral (hYB_memLp i).aemeasurable]
    have hmean_bound : |∫ x, Y_B i x ∂P| ≤ B := by
      calc |∫ x, Y_B i x ∂P| ≤ ∫ x, |Y_B i x| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Ω, B ∂P := by
            refine integral_mono ((hYB_memLp i).integrable one_le_two).norm
              (integrable_const (μ := P) B) fun ω ↦ ?_
            dsimp [Y_B, truncM]
            split_ifs with hle
            · exact hle
            · simp [hB_pos.le]
        _ = B := by simp
    refine (integral_mono ((hYB_memLp i).sub (memLp_const (∫ x, Y_B i x ∂P))).integrable_sq
      (integrable_const (μ := P) ((2 * B) ^ 2)) fun ω ↦ ?_).trans (by simp)
    have hY_bound : |Y_B i ω| ≤ B := by
      dsimp [Y_B, truncM]
      split_ifs with hle
      · exact hle
      · simp [hB_pos.le]
    have hdiff_abs : |Y_B i ω - ∫ x, Y_B i x ∂P| ≤ 2 * B := by
      calc |Y_B i ω - ∫ x, Y_B i x ∂P| ≤ |Y_B i ω| + |∫ x, Y_B i x ∂P| := abs_sub _ _
        _ ≤ B + B := add_le_add hY_bound hmean_bound
        _ = 2 * B := by ring
    calc (Y_B i ω - ∫ x, Y_B i x ∂P) ^ 2 = |Y_B i ω - ∫ x, Y_B i x ∂P| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * B) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_abs, abs_of_pos (mul_pos zero_lt_two hB_pos)]; exact hdiff_abs)
  have hYB_wlln := tendstoInMeasure_finsetSampleMean_of_l2 hN hYB_indep hYB_memLp hYB_mean hYB_var
  rw [tendstoInMeasure_iff_norm] at hYB_wlln
  have hYB_lim := hYB_wlln (ε / 3) hε3
  rw [ENNReal.tendsto_atTop_zero] at hYB_lim
  obtain ⟨N₀, hN₀⟩ := hYB_lim (η / 2) (ENNReal.half_pos hη.ne')
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hsplit : ∀ ω : Ω,
      (∑ i ∈ Finset.range (N n), Y i ω) / (N n : ℝ) - ∫ ω', Y 0 ω' ∂P =
        ((∑ i ∈ Finset.range (N n), Y_B i ω) / (N n : ℝ) - ∫ ω', Y_B 0 ω' ∂P) +
        (∫ ω', Y_B 0 ω' ∂P - ∫ ω', Y 0 ω' ∂P) +
        (∑ i ∈ Finset.range (N n), R_B i ω) / (N n : ℝ) := by
    intro ω
    have hpt : ∀ i : ℕ, Y i ω = Y_B i ω + R_B i ω := by
      intro i
      dsimp [Y_B, R_B, truncM, tailM]
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, add_div]
    ring
  have hsub :
      {ω | ε ≤ ‖(∑ i ∈ Finset.range (N n), Y i ω) / (N n : ℝ) - ∫ ω', Y 0 ω' ∂P‖} ⊆
        {ω | ε / 3 ≤ ‖(∑ i ∈ Finset.range (N n), Y_B i ω) / (N n : ℝ) - ∫ ω', Y_B 0 ω' ∂P‖} ∪
        {ω | ε / 3 ≤ ‖(∑ i ∈ Finset.range (N n), R_B i ω) / (N n : ℝ)‖} := by
    intro ω hω
    simp only [mem_ofPred_eq, Real.norm_eq_abs, mem_union] at hω ⊢
    by_contra hnot
    push Not at hnot
    rw [hsplit ω] at hω
    have htri :
        |((∑ i ∈ Finset.range (N n), Y_B i ω) / (N n : ℝ) - ∫ ω', Y_B 0 ω' ∂P) +
          (∫ ω', Y_B 0 ω' ∂P - ∫ ω', Y 0 ω' ∂P) +
          (∑ i ∈ Finset.range (N n), R_B i ω) / (N n : ℝ)| ≤
        |(∑ i ∈ Finset.range (N n), Y_B i ω) / (N n : ℝ) - ∫ ω', Y_B 0 ω' ∂P| +
          |∫ ω', Y_B 0 ω' ∂P - ∫ ω', Y 0 ω' ∂P| +
          |(∑ i ∈ Finset.range (N n), R_B i ω) / (N n : ℝ)| := by
      calc |((∑ i ∈ Finset.range (N n), Y_B i ω) / (N n : ℝ) - ∫ ω', Y_B 0 ω' ∂P) +
              (∫ ω', Y_B 0 ω' ∂P - ∫ ω', Y 0 ω' ∂P) +
              (∑ i ∈ Finset.range (N n), R_B i ω) / (N n : ℝ)|
        _ ≤ |((∑ i ∈ Finset.range (N n), Y_B i ω) / (N n : ℝ) - ∫ ω', Y_B 0 ω' ∂P) +
              (∫ ω', Y_B 0 ω' ∂P - ∫ ω', Y 0 ω' ∂P)| +
            |(∑ i ∈ Finset.range (N n), R_B i ω) / (N n : ℝ)| := abs_add_le _ _
        _ ≤ |(∑ i ∈ Finset.range (N n), Y_B i ω) / (N n : ℝ) - ∫ ω', Y_B 0 ω' ∂P| +
            |∫ ω', Y_B 0 ω' ∂P - ∫ ω', Y 0 ω' ∂P| +
            |(∑ i ∈ Finset.range (N n), R_B i ω) / (N n : ℝ)| := by
            linarith [abs_add_le
              ((∑ i ∈ Finset.range (N n), Y_B i ω) / (N n : ℝ) - ∫ ω', Y_B 0 ω' ∂P)
              (∫ ω', Y_B 0 ω' ∂P - ∫ ω', Y 0 ω' ∂P)]
    linarith [hnot.1, hnot.2, hbias]
  have htail_bound :
      P {ω | ε / 3 ≤ ‖(∑ i ∈ Finset.range (N n), R_B i ω) / (N n : ℝ)‖} ≤ η / 2 := by
    by_cases hNn0 : N n = 0
    · simp [hNn0, not_le.mpr hε3]
    · have hn_pos : (0 : ℝ) < N n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNn0)
      have hRB_int : ∀ i, Integrable (fun ω ↦ |R_B i ω|) P := by
        intro i
        have hi_int : Integrable (Y i) P := (hident i).integrable_iff.mpr hint
        refine hi_int.norm.mono'
          ((htail_meas.comp (hmeas i)).norm.aestronglyMeasurable) ?_
        filter_upwards with ω
        dsimp [R_B, tailM]
        split_ifs <;> simp
      have hRB_sum_int : ∀ s : Finset ℕ, Integrable (fun ω ↦ ∑ i ∈ s, |R_B i ω|) P := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hRB_int a).add ih
      have hRB_sum_int_val : ∀ s : Finset ℕ, ∫ ω, (∑ i ∈ s, |R_B i ω|) ∂P =
          ∑ i ∈ s, ∫ ω, |R_B i ω| ∂P := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simpa [Finset.sum_insert ha, ih] using integral_add (hRB_int a) (hRB_sum_int s)
      have hsum_int :
          Integrable (fun ω ↦ |(∑ i ∈ Finset.range (N n), R_B i ω) / (N n : ℝ)|) P := by
        refine ((hRB_sum_int (Finset.range (N n))).div_const (N n : ℝ)).mono'
          (((Finset.measurable_sum _ fun i _ ↦
            htail_meas.comp (hmeas i)).div_const (N n : ℝ)).norm.aestronglyMeasurable) ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_abs, abs_div, abs_of_pos hn_pos]
        exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn_pos.le
      have hmarkov := mul_meas_ge_le_lintegral₀ hsum_int.aemeasurable.ennreal_ofReal
        (ENNReal.ofReal (ε / 3))
      have hlint_le :
          ∫⁻ ω, ENNReal.ofReal |(∑ i ∈ Finset.range (N n), R_B i ω) / (N n : ℝ)| ∂P ≤
            ENNReal.ofReal (∫ ω, |R_B 0 ω| ∂P) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hsum_int (ae_of_all _ fun _ ↦ abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpt_le : ∀ ω : Ω,
            |(∑ i ∈ Finset.range (N n), R_B i ω) / (N n : ℝ)| ≤
              (∑ i ∈ Finset.range (N n), |R_B i ω|) / (N n : ℝ) := by
          intro ω
          rw [abs_div, abs_of_pos hn_pos]
          exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn_pos.le
        calc ∫ ω, |(∑ i ∈ Finset.range (N n), R_B i ω) / (N n : ℝ)| ∂P
          _ ≤ ∫ ω, (∑ i ∈ Finset.range (N n), |R_B i ω|) / (N n : ℝ) ∂P :=
              integral_mono hsum_int ((hRB_sum_int (Finset.range (N n))).div_const _)
                hpt_le
          _ = (∑ i ∈ Finset.range (N n), ∫ ω, |R_B i ω| ∂P) / (N n : ℝ) := by
              rw [integral_div, hRB_sum_int_val]
          _ = ∫ ω, |R_B 0 ω| ∂P := by
              have hid : ∀ i, ∫ ω, |R_B i ω| ∂P = ∫ ω, |R_B 0 ω| ∂P := fun i ↦
                ((hident i).comp (measurable_norm.comp htail_meas)).integral_eq
              simp_rw [hid]
              simp [hn_pos.ne']
      have hmul_le :
          ENNReal.ofReal (ε / 3) *
              P {ω | ε / 3 ≤ ‖(∑ i ∈ Finset.range (N n), R_B i ω) / (N n : ℝ)‖} ≤
            ENNReal.ofReal (∫ ω, |R_B 0 ω| ∂P) := by
        have hset_eq :
            {ω | ENNReal.ofReal (ε / 3) ≤
              ENNReal.ofReal |(∑ i ∈ Finset.range (N n), R_B i ω) / (N n : ℝ)|} =
            {ω | ε / 3 ≤ ‖(∑ i ∈ Finset.range (N n), R_B i ω) / (N n : ℝ)‖} := by
          ext ω
          simp only [mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), Real.norm_eq_abs]
        rw [← hset_eq]
        exact hmarkov.trans hlint_le
      have hdiv_enn :
          P {ω | ε / 3 ≤ ‖(∑ i ∈ Finset.range (N n), R_B i ω) / (N n : ℝ)‖} ≤
            ENNReal.ofReal ((∫ ω, |R_B 0 ω| ∂P) / (ε / 3)) := by
        rw [ENNReal.ofReal_div_of_pos hε3, ENNReal.le_div_iff_mul_le
          (Or.inl (ENNReal.ofReal_pos.mpr hε3).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact hmul_le
      exact hdiv_enn.trans htail_markov
  calc P {ω | ε ≤ ‖(∑ i ∈ Finset.range (N n), Y i ω) / (N n : ℝ) - ∫ ω', Y 0 ω' ∂P‖}
    _ ≤ P ({ω | ε / 3 ≤ ‖(∑ i ∈ Finset.range (N n), Y_B i ω) / (N n : ℝ) - ∫ ω', Y_B 0 ω' ∂P‖} ∪
          {ω | ε / 3 ≤ ‖(∑ i ∈ Finset.range (N n), R_B i ω) / (N n : ℝ)‖}) :=
        measure_mono hsub
    _ ≤ P {ω | ε / 3 ≤ ‖(∑ i ∈ Finset.range (N n), Y_B i ω) / (N n : ℝ) - ∫ ω', Y_B 0 ω' ∂P‖} +
        P {ω | ε / 3 ≤ ‖(∑ i ∈ Finset.range (N n), R_B i ω) / (N n : ℝ)‖} :=
        measure_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add (hN₀ n hn) htail_bound
    _ = η := ENNReal.add_halves η

end WeakLawOfLargeNumbers

end Papers.arxiv_2510_27593
