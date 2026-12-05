module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ni Ding, Farhad Farokhi, Tao Guo, Yinfei
   Xu, Xiang Zhang, "$α$-leakage Interpretation of Rényi Capacity", arXiv:2510.06622 (v1),
   https://arxiv.org/abs/2510.06622v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06622.Defs
public import TauCeti.Probability.Kernel.PMF

/-!
# Rényi Divergence, Conditional and Unconditional $\tilde{f}$-Mean Divergences

This module formalizes Section II-A (Rényi divergence and conditional $\tilde{f}$-mean relative
information gain $\tilde{D}_\alpha(P_{\hat{X}|Y=y} \| P_X \mid P_{X|Y=y})$, eq. (2)) and
Section IV-A (unconditional $\tilde{f}$-mean divergence $\tilde{D}_\alpha(P_{\hat{X}} \| P_X)$
and its duality $\tilde{D}_\alpha(P_{\hat{X}} \| P_X) = -D_{1/\alpha}(P_X \| P_{\hat{X}})$,
eqs. (25)–(26)) of Ding, Farokhi, Guo, Xu, and Zhang, *"$\alpha$-leakage Interpretation of Rényi
Capacity"* (`arXiv:2510.06622v1`), including bridges to `InformationTheory.renyiDiv` and
`InformationTheory.hellingerIntegral`, non-negativity, and the data processing inequality.

## Main definitions and results

* `Papers.arxiv_2510_06622.pmfRenyiDiv`, `Papers.arxiv_2510_06622.pmfMaxDiv`: finite-alphabet
  real-valued Rényi divergence $D_\alpha(P \| Q)$ and max-divergence $D_\infty(P \| Q)$.
* `Papers.arxiv_2510_06622.renyiDiv_toMeasure_eq`: bridge to `InformationTheory.renyiDiv`.
* `Papers.arxiv_2510_06622.pmfRenyiDiv_nonneg`, `Papers.arxiv_2510_06622.pmfRenyiDiv_bind_le`,
  `Papers.arxiv_2510_06622.pmfMaxDiv_nonneg`, `Papers.arxiv_2510_06622.pmfMaxDiv_bind_le`:
  non-negativity and data processing inequality for $D_\alpha$ and $D_\infty$.
* `Papers.arxiv_2510_06622.condFMeanDiv`, `Papers.arxiv_2510_06622.condFMeanDivTop`:
  conditional $\tilde{f}$-mean divergence $\tilde{D}_\alpha(Q \| P \mid R)$ (eq. (2)).
* `Papers.arxiv_2510_06622.uncondFMeanDiv`, `Papers.arxiv_2510_06622.uncondFMeanDivTop`:
  unconditional $\tilde{f}$-mean divergence $\tilde{D}_\alpha(Q \| P)$ (eq. (25)).
* `Papers.arxiv_2510_06622.uncondFMeanDiv_eq_sum_rpow` (eq. (25)),
  `Papers.arxiv_2510_06622.uncondFMeanDiv_eq_neg_pmfRenyiDiv` (eq. (26)),
  `Papers.arxiv_2510_06622.uncondFMeanDiv_zero_eq_neg_pmfMaxDiv` (eq. (26) at $\alpha = 0$),
  `Papers.arxiv_2510_06622.uncondFMeanDiv_le_zero`,
  `Papers.arxiv_2510_06622.uncondFMeanDiv_self`: duality with $D_{1/\alpha}$ and non-positivity.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2510_06622

variable {X Y : Type*}

/-! ### Section II-A: Finite-alphabet Rényi divergence and bridge to `InformationTheory.renyiDiv` -/

/-- Real-valued Rényi divergence $D_\alpha(P \| Q)$ of order $\alpha \in [0, \infty)$ between
`p q : PMF X` on a finite alphabet `X` (Section II-A, lines 180–183):
- $-\log \sum_{x \in \mathrm{supp}(P)} Q(x)$ at $\alpha = 0$,
- $\sum_{x \in \mathcal{X}} P(x) \log \frac{P(x)}{Q(x)}$ at $\alpha = 1$,
- $\frac{1}{\alpha - 1} \log \sum_{x \in \mathrm{supp}(P)} P^\alpha(x) Q^{1-\alpha}(x)$ for
  $\alpha \in (0, 1) \cup (1, \infty)$. -/
def pmfRenyiDiv [Fintype X] (α : ℝ) (p q : PMF X) : ℝ :=
  if α = 0 then
    -Real.log (∑ x ∈ suppFinset p, (q x).toReal)
  else if α = 1 then
    discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal)
  else
    (α - 1)⁻¹ * Real.log (∑ x ∈ suppFinset p, (p x).toReal ^ α * (q x).toReal ^ (1 - α))

/-- Definitional unfolding of `pmfRenyiDiv`. -/
theorem pmfRenyiDiv_def [Fintype X] (α : ℝ) (p q : PMF X) :
    pmfRenyiDiv α p q =
      if α = 0 then
        -Real.log (∑ x ∈ suppFinset p, (q x).toReal)
      else if α = 1 then
        discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal)
      else
        (α - 1)⁻¹ * Real.log (∑ x ∈ suppFinset p, (p x).toReal ^ α * (q x).toReal ^ (1 - α)) := by
  rfl

/-- At order $\alpha = 0$, $D_0(P \| Q) = -\log \sum_{x \in \mathrm{supp}(P)} Q(x)$. -/
@[simp, grind =]
theorem pmfRenyiDiv_zero [Fintype X] (p q : PMF X) :
    pmfRenyiDiv 0 p q = -Real.log (∑ x ∈ suppFinset p, (q x).toReal) := by
  simp [pmfRenyiDiv_def]

/-- At order $\alpha = 1$, $D_1(P \| Q)$ equals Kullback–Leibler divergence `discreteKLDiv`. -/
@[simp, grind =]
theorem pmfRenyiDiv_one [Fintype X] (p q : PMF X) :
    pmfRenyiDiv 1 p q = discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) := by
  simp [pmfRenyiDiv_def]

/-- For $\alpha \ne 0$ and $\alpha \ne 1$,
$D_\alpha(P \| Q) =
  \frac{1}{\alpha - 1} \log \sum_{x \in \mathrm{supp}(P)} P^\alpha(x) Q^{1-\alpha}(x)$. -/
theorem pmfRenyiDiv_of_ne [Fintype X] {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (p q : PMF X) :
    pmfRenyiDiv α p q =
      (α - 1)⁻¹ * Real.log (∑ x ∈ suppFinset p, (p x).toReal ^ α * (q x).toReal ^ (1 - α)) := by
  simp [pmfRenyiDiv_def, hα₀, hα₁]

/-- For $\alpha > 0$ with $\alpha \ne 1$, $D_\alpha(P \| Q) =
\frac{1}{\alpha - 1} \log \sum_{x \in \mathcal{X}} P^\alpha(x) Q^{1-\alpha}(x)$. -/
theorem pmfRenyiDiv_of_pos [Fintype X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (p q : PMF X) :
    pmfRenyiDiv α p q =
      (α - 1)⁻¹ * Real.log (∑ x : X, (p x).toReal ^ α * (q x).toReal ^ (1 - α)) := by
  rw [pmfRenyiDiv_of_ne hα₀.ne' hα₁]
  congr 2
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
  rw [mem_suppFinset_iff, not_lt] at hx
  have h0 : (p x).toReal = 0 := le_antisymm hx ENNReal.toReal_nonneg
  simp [h0, Real.zero_rpow hα₀.ne']

/-- $f$-mean relative information gain formula for Rényi divergence (Section II-A, lines 180–183):
for $\alpha > 0$ with $\alpha \ne 1$ and $\mathrm{supp}(P) \subseteq \mathrm{supp}(Q)$,
$D_\alpha(P \| Q) =
  \frac{1}{\alpha - 1} \log \sum_{x \in \mathcal{X}} P(x) \exp((\alpha - 1) \iota_{P \| Q}(x))$. -/
theorem pmfRenyiDiv_eq_fMean_elemInfoGain [Fintype X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    {p q : PMF X} (hsupp : p.support ⊆ q.support) :
    pmfRenyiDiv α p q =
      (α - 1)⁻¹ * Real.log (∑ x : X, (p x).toReal * Real.exp ((α - 1) * elemInfoGain p q x)) := by
  rw [pmfRenyiDiv_of_pos hα₀ hα₁]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx, Real.zero_rpow hα₀.ne']
  · have hqx : q x ≠ 0 := hsupp hpx
    have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
    have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
    have hexp : Real.exp ((α - 1) * elemInfoGain p q x) =
        ((p x).toReal / (q x).toReal) ^ (α - 1) := by
      rw [elemInfoGain_apply, Real.rpow_def_of_pos (div_pos hp_pos hq_pos), mul_comm]
    have hpow : (p x).toReal * (p x).toReal ^ (α - 1) = (p x).toReal ^ α := by
      nth_rw 1 [← Real.rpow_one (p x).toReal]
      rw [← Real.rpow_add hp_pos, add_sub_cancel]
    rw [hexp, Real.div_rpow hp_pos.le hq_pos.le, div_eq_mul_inv, ← mul_assoc, hpow,
      ← Real.rpow_neg hq_pos.le, neg_sub]

/-- Self Rényi divergence vanishes: $D_\alpha(P \| P) = 0$ for all $\alpha \ge 0$. -/
@[simp]
theorem pmfRenyiDiv_self [Fintype X] {α : ℝ} (hα : 0 ≤ α) (p : PMF X) :
    pmfRenyiDiv α p p = 0 := by
  by_cases h0 : α = 0
  · subst h0
    have hsum : ∑ x ∈ suppFinset p, (p x).toReal = 1 := by
      have h := sum_suppFinset_toReal_mul p (fun _ ↦ 1)
      simpa [sum_toReal_pmf] using h
    simp [hsum]
  by_cases h1 : α = 1
  · subst h1
    simp [discreteKLDiv_self]
  · rw [pmfRenyiDiv_of_ne h0 h1]
    have hsum : ∑ x ∈ suppFinset p, (p x).toReal ^ α * (p x).toReal ^ (1 - α) = 1 := by
      calc
        ∑ x ∈ suppFinset p, (p x).toReal ^ α * (p x).toReal ^ (1 - α)
            = ∑ x ∈ suppFinset p, (p x).toReal * 1 := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              have hp_pos : 0 < (p x).toReal := mem_suppFinset_iff.1 hx
              rw [← Real.rpow_add hp_pos, add_sub_cancel, Real.rpow_one, mul_one]
        _ = 1 := by
          rw [sum_suppFinset_toReal_mul]
          simp [sum_toReal_pmf]
    simp [hsum]

private lemma toMeasure_ac_of_support_subset [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p q : PMF X} (hsupp : p.support ⊆ q.support) :
    p.toMeasure ≪ q.toMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hqs ↦ ?_
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
  by_contra hpx
  have hqx : q x ≠ 0 := hsupp hpx
  have hq0 : q.toMeasure {x} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hx)) hqs
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)] at hq0
  exact hqx hq0

/-- Bridge between the finite-alphabet Hellinger sum and `InformationTheory.hellingerIntegral` on
`p.toMeasure` and `q.toMeasure`. -/
theorem hellingerIntegral_toMeasure_eq [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 0 < α) {p q : PMF X}
    (hsupp : p.support ⊆ q.support) :
    hellingerIntegral α p.toMeasure q.toMeasure =
      ENNReal.ofReal (∑ x ∈ suppFinset p, (p x).toReal ^ α * (q x).toReal ^ (1 - α)) := by
  have hac : p.toMeasure ≪ q.toMeasure := toMeasure_ac_of_support_subset hsupp
  rw [hellingerIntegral_fintype_of_ac hα hac,
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)
        (Real.rpow_nonneg ENNReal.toReal_nonneg (1 - α))]
  have hsub : suppFinset p ⊆ Finset.univ.filter (fun x : X ↦ 0 < q.toMeasure {x}) := by
    intro x hx
    rw [Finset.mem_filter, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      pos_iff_ne_zero]
    exact ⟨Finset.mem_univ x, hsupp (mem_suppFinset_iff_ne_zero.1 hx)⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hpx : p x ≠ 0 := mem_suppFinset_iff_ne_zero.1 hx
    have hqx : q x ≠ 0 := hsupp hpx
    have hp_pos : 0 < (p x).toReal := mem_suppFinset_iff.1 hx
    have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      ENNReal.ofReal_mul (Real.rpow_nonneg hp_pos.le α),
      ← ENNReal.ofReal_rpow_of_pos hp_pos, ← ENNReal.ofReal_rpow_of_pos hq_pos,
      ENNReal.ofReal_toReal (p.apply_ne_top x), ENNReal.ofReal_toReal (q.apply_ne_top x)]
  · intro x _ hx
    rw [mem_suppFinset_iff_ne_zero, not_not] at hx
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), hx,
      ENNReal.zero_rpow_of_pos hα, zero_mul]

/-- Order-zero Hellinger bridge on `p.toMeasure` and `q.toMeasure`. -/
theorem hellingerIntegral_zero_toMeasure_eq [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) :
    hellingerIntegral 0 p.toMeasure q.toMeasure =
      ENNReal.ofReal (∑ x ∈ suppFinset p, (q x).toReal) := by
  rw [hellingerIntegral_zero_fintype,
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦ ENNReal.toReal_nonneg]
  have hF : Finset.univ.filter (fun x : X ↦ 0 < p.toMeasure {x}) = suppFinset p := by
    ext x
    rw [Finset.mem_filter, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      pos_iff_ne_zero, mem_suppFinset_iff_ne_zero]
    simp
  rw [hF]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    ENNReal.ofReal_toReal (q.apply_ne_top x)]

/-- Strict positivity of the Rényi Hellinger sum when
$\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$. -/
theorem sum_rpow_suppFinset_pos [Fintype X] (α : ℝ) {p q : PMF X}
    (hsupp : p.support ⊆ q.support) :
    0 < ∑ x ∈ suppFinset p, (p x).toReal ^ α * (q x).toReal ^ (1 - α) := by
  refine Finset.sum_pos (fun x hx ↦ ?_) (suppFinset_nonempty p)
  have hpx : p x ≠ 0 := mem_suppFinset_iff_ne_zero.1 hx
  have hqx : q x ≠ 0 := hsupp hpx
  exact mul_pos (Real.rpow_pos_of_pos (mem_suppFinset_iff.1 hx) α)
    (Real.rpow_pos_of_pos (ENNReal.toReal_pos hqx (q.apply_ne_top x)) (1 - α))

/-- Bridge between `pmfRenyiDiv` and `InformationTheory.renyiDiv` on `p.toMeasure` and
`q.toMeasure` across all orders $\alpha \ge 0$ with $\alpha \ne 1$. -/
theorem renyiDiv_toMeasure_eq [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≠ 1) {p q : PMF X} (hsupp : p.support ⊆ q.support) :
    renyiDiv (ENNReal.ofReal α) p.toMeasure q.toMeasure =
      ENNReal.ofReal (pmfRenyiDiv α p q) := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hpos : 0 < ∑ x ∈ suppFinset p, (q x).toReal := by
      simpa using sum_rpow_suppFinset_pos 0 hsupp
    rw [ENNReal.ofReal_zero, renyiDiv_zero, pmfRenyiDiv_zero,
      hellingerIntegral_zero_toMeasure_eq, ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_neg,
      EReal.real_coe_toENNReal]
  · rw [renyiDiv_ofReal hα_pos hα₁, pmfRenyiDiv_of_ne hα_pos.ne' hα₁,
      hellingerIntegral_toMeasure_eq hα_pos hsupp,
      ENNReal.log_ofReal_of_pos (sum_rpow_suppFinset_pos α hsupp),
      ← EReal.coe_mul, EReal.real_coe_toENNReal]

/-- Non-negativity of Rényi divergence $D_\alpha(P \| Q) \ge 0$ for all $\alpha \ge 0$ when
$\mathrm{supp}(P) \subseteq \mathrm{supp}(Q)$ (Section II-C, Remark 1, line 351). -/
theorem pmfRenyiDiv_nonneg [Fintype X] {α : ℝ} (hα : 0 ≤ α) {p q : PMF X}
    (hsupp : p.support ⊆ q.support) :
    0 ≤ pmfRenyiDiv α p q := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [pmfRenyiDiv_zero, neg_nonneg]
    have hpos : 0 < ∑ x ∈ suppFinset p, (q x).toReal := by
      simpa using sum_rpow_suppFinset_pos 0 hsupp
    have hle1 : ∑ x ∈ suppFinset p, (q x).toReal ≤ 1 := by
      calc
        ∑ x ∈ suppFinset p, (q x).toReal ≤ ∑ x : X, (q x).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦ ENNReal.toReal_nonneg
        _ = 1 := sum_toReal_pmf q
    exact Real.log_nonpos hpos.le hle1
  · by_cases h1 : α = 1
    · subst h1
      rw [pmfRenyiDiv_one]
      refine discreteKLDiv_nonneg (fun x ↦ ENNReal.toReal_nonneg)
        (fun x ↦ ENNReal.toReal_nonneg) (sum_toReal_pmf p) (sum_toReal_pmf q) fun x hqx ↦ ?_
      have hq0 : q x = 0 :=
        ((ENNReal.toReal_eq_zero_iff (q x)).1 hqx).resolve_right (q.apply_ne_top x)
      have hp0 : p x = 0 := by
        by_contra hpx
        exact (hsupp hpx) hq0
      simp [hp0]
    · rw [pmfRenyiDiv_of_ne hα_pos.ne' h1]
      have hpos : 0 < ∑ x ∈ suppFinset p, (p x).toReal ^ α * (q x).toReal ^ (1 - α) :=
        sum_rpow_suppFinset_pos α hsupp
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hH : hellingerIntegral α p.toMeasure q.toMeasure ≤ 1 :=
          hellingerIntegral_le_one hlt.le
        rw [hellingerIntegral_toMeasure_eq hα_pos hsupp, ENNReal.ofReal_le_one] at hH
        exact mul_nonneg_of_nonpos_of_nonpos
          (inv_nonpos.2 (sub_nonpos.2 hlt.le)) (Real.log_nonpos hpos.le hH)
      · have hH : 1 ≤ hellingerIntegral α p.toMeasure q.toMeasure :=
          one_le_hellingerIntegral hgt
        rw [hellingerIntegral_toMeasure_eq hα_pos hsupp, ENNReal.one_le_ofReal] at hH
        exact mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hgt.le)) (Real.log_nonneg hH)

private lemma support_bind_subset {p q : PMF X} (hsupp : p.support ⊆ q.support)
    (W : DiscreteChannel X Y) :
    (p.bind W).support ⊆ (q.bind W).support := by
  intro y hy
  rw [PMF.mem_support_iff, PMF.bind_apply] at hy ⊢
  obtain ⟨x, hx⟩ : ∃ x : X, p x * W x y ≠ 0 := by
    by_contra! h0
    exact hy (tsum_eq_zero_iff.2 h0)
  have hpx : p x ≠ 0 := left_ne_zero_of_mul hx
  have hWxy : W x y ≠ 0 := right_ne_zero_of_mul hx
  have hqx : q x ≠ 0 := hsupp hpx
  intro hsum0
  exact mul_ne_zero hqx hWxy ((tsum_eq_zero_iff.1 hsum0) x)

private lemma klDiv_toMeasure_eq [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {p q : PMF X} (hsupp : p.support ⊆ q.support) :
    klDiv p.toMeasure q.toMeasure = ENNReal.ofReal (pmfRenyiDiv 1 p q) := by
  have hcross := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv p q
  have hfin : pmfCrossEntropy p q =
      ENNReal.ofReal (∑ x : X, -(p x).toReal * Real.log (q x).toReal) :=
    pmfCrossEntropy_fintype hsupp
  have hshan : pmfShannonEntropy p = ENNReal.ofReal (pmfShannonEntropyReal p) :=
    pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal p
  have hkl_nn : 0 ≤ pmfRenyiDiv 1 p q := pmfRenyiDiv_nonneg zero_le_one hsupp
  have hshan_nn : 0 ≤ pmfShannonEntropyReal p := pmfShannonEntropyReal_nonneg p
  have hsum_eq : (∑ x : X, -(p x).toReal * Real.log (q x).toReal) =
      pmfShannonEntropyReal p + pmfRenyiDiv 1 p q := by
    rw [pmfShannonEntropyReal_def, pmfRenyiDiv_one, discreteKLDiv_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hpx : p x = 0
    · simp [hpx]
    · have hqx : q x ≠ 0 := hsupp hpx
      have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
      have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
      rw [Real.negMulLog, Real.log_div hp_pos.ne' hq_pos.ne']
      ring
  rw [hfin, hsum_eq, ENNReal.ofReal_add hshan_nn hkl_nn, ← hshan] at hcross
  exact (ENNReal.add_right_inj (by rw [hshan]; exact ENNReal.ofReal_ne_top)).1 hcross.symm

/-- Unified bridge between `pmfRenyiDiv` and `InformationTheory.renyiDiv` for all $\alpha \ge 0$. -/
theorem renyiDiv_toMeasure_eq_of_nonneg [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 0 ≤ α) {p q : PMF X}
    (hsupp : p.support ⊆ q.support) :
    renyiDiv (ENNReal.ofReal α) p.toMeasure q.toMeasure =
      ENNReal.ofReal (pmfRenyiDiv α p q) := by
  by_cases h1 : α = 1
  · subst h1
    simpa using klDiv_toMeasure_eq hsupp
  · exact renyiDiv_toMeasure_eq hα h1 hsupp

/-- **Data processing inequality for Rényi divergence** (`eq:DataProcessing`, Section II-C,
lines 333–335, van Erven & Harremoës 2014, Theorem 1): for all $\alpha \ge 0$, any
`p q : PMF X` with $\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$, and any channel
`W : DiscreteChannel X Y`, $D_\alpha(p \circ W \| q \circ W) \le D_\alpha(p \| q)$. -/
theorem pmfRenyiDiv_bind_le [Fintype X] [Fintype Y] {α : ℝ} (hα : 0 ≤ α)
    {p q : PMF X} (hsupp : p.support ⊆ q.support) (W : DiscreteChannel X Y) :
    pmfRenyiDiv α (p.bind W) (q.bind W) ≤ pmfRenyiDiv α p q := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have hsuppW : (p.bind W).support ⊆ (q.bind W).support := support_bind_subset hsupp W
  have hdpi := renyiDiv_comp_right_le (μ := p.toMeasure) (ν := q.toMeasure)
    (ENNReal.ofReal α) (Kernel.ofPMF W)
  rw [← PMF.toMeasure_bind p W, ← PMF.toMeasure_bind q W,
    renyiDiv_toMeasure_eq_of_nonneg hα hsuppW,
    renyiDiv_toMeasure_eq_of_nonneg hα hsupp] at hdpi
  exact (ENNReal.ofReal_le_ofReal_iff (pmfRenyiDiv_nonneg hα hsupp)).1 hdpi

/-! ### Max-divergence $D_\infty(P \| Q)$ and data processing at $\alpha = \infty$ -/

/-- Real-valued max-divergence
$D_\infty(P \| Q) = \log \max_{x \in \mathrm{supp}(P)} \frac{P(x)}{Q(x)}$ on a finite alphabet `X`
(Section II-C, line 346). -/
def pmfMaxDiv [Fintype X] (p q : PMF X) : ℝ :=
  Real.log (Finset.sup' (suppFinset p) (suppFinset_nonempty p)
    (fun x ↦ (p x).toReal / (q x).toReal))

/-- Definitional unfolding of `pmfMaxDiv`. -/
theorem pmfMaxDiv_def [Fintype X] (p q : PMF X) :
    pmfMaxDiv p q =
      Real.log (Finset.sup' (suppFinset p) (suppFinset_nonempty p)
        (fun x : X ↦ (p x).toReal / (q x).toReal)) := by rfl

/-- Self max-divergence vanishes: $D_\infty(P \| P) = 0$. -/
@[simp]
theorem pmfMaxDiv_self [Fintype X] (p : PMF X) : pmfMaxDiv p p = 0 := by
  rw [pmfMaxDiv_def]
  have hsup : Finset.sup' (suppFinset p) (suppFinset_nonempty p)
      (fun x ↦ (p x).toReal / (p x).toReal) = 1 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun x hx ↦ ?_
      rw [div_self (mem_suppFinset_iff.1 hx).ne']
    · obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty p
      calc
        (1 : ℝ) = (p x₀).toReal / (p x₀).toReal :=
          (div_self (mem_suppFinset_iff.1 hx₀).ne').symm
        _ ≤ Finset.sup' (suppFinset p) (suppFinset_nonempty p)
            (fun x ↦ (p x).toReal / (p x).toReal) :=
          Finset.le_sup' (fun x ↦ (p x).toReal / (p x).toReal) hx₀
  simp [hsup]

/-- Strictly positive supremum ratio $\max_{x \in \mathrm{supp}(p)} p(x)/q(x) \ge 1$ when
$\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$. -/
theorem one_le_sup_div_suppFinset [Fintype X] {p q : PMF X}
    (hsupp : p.support ⊆ q.support) :
    1 ≤ Finset.sup' (suppFinset p) (suppFinset_nonempty p)
      (fun x ↦ (p x).toReal / (q x).toReal) := by
  set M := Finset.sup' (suppFinset p) (suppFinset_nonempty p)
    (fun x ↦ (p x).toReal / (q x).toReal)
  have hle : ∀ x ∈ suppFinset p, (p x).toReal ≤ M * (q x).toReal := fun x hx ↦ by
    have hpx : p x ≠ 0 := mem_suppFinset_iff_ne_zero.1 hx
    have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos (hsupp hpx) (q.apply_ne_top x)
    exact (div_le_iff₀ hq_pos).1 (Finset.le_sup' (fun x ↦ (p x).toReal / (q x).toReal) hx)
  have hM_nn : 0 ≤ M := by
    obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty p
    exact (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans
      (Finset.le_sup' (fun x ↦ (p x).toReal / (q x).toReal) hx₀)
  calc
    (1 : ℝ) = ∑ x ∈ suppFinset p, (p x).toReal := by
      have h := sum_suppFinset_toReal_mul p (fun _ ↦ 1)
      simpa [sum_toReal_pmf] using h.symm
    _ ≤ ∑ x ∈ suppFinset p, M * (q x).toReal := Finset.sum_le_sum hle
    _ = M * ∑ x ∈ suppFinset p, (q x).toReal := (Finset.mul_sum _ _ _).symm
    _ ≤ M * ∑ x : X, (q x).toReal :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg) hM_nn
    _ = M := by rw [sum_toReal_pmf, mul_one]

/-- Non-negativity of max-divergence: $0 \le D_\infty(P \| Q)$ when
$\mathrm{supp}(P) \subseteq \mathrm{supp}(Q)$. -/
theorem pmfMaxDiv_nonneg [Fintype X] {p q : PMF X} (hsupp : p.support ⊆ q.support) :
    0 ≤ pmfMaxDiv p q :=
  Real.log_nonneg (one_le_sup_div_suppFinset hsupp)

/-- Data processing inequality for max-divergence
$D_\infty(p \circ W \| q \circ W) \le D_\infty(p \| q)$. -/
theorem pmfMaxDiv_bind_le [Fintype X] [Fintype Y] {p q : PMF X}
    (hsupp : p.support ⊆ q.support) (W : DiscreteChannel X Y) :
    pmfMaxDiv (p.bind W) (q.bind W) ≤ pmfMaxDiv p q := by
  rw [pmfMaxDiv_def, pmfMaxDiv_def]
  set M := Finset.sup' (suppFinset p) (suppFinset_nonempty p)
    (fun x ↦ (p x).toReal / (q x).toReal)
  have hM1 : 1 ≤ M := one_le_sup_div_suppFinset hsupp
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hsuppW : (p.bind W).support ⊆ (q.bind W).support := support_bind_subset hsupp W
  refine Real.log_le_log (zero_lt_one.trans_le (one_le_sup_div_suppFinset hsuppW)) ?_
  refine Finset.sup'_le _ _ fun y hy ↦ ?_
  have hpy : (p.bind W) y ≠ 0 := mem_suppFinset_iff_ne_zero.1 hy
  have hqy : (q.bind W) y ≠ 0 := hsuppW hpy
  have hqy_pos : 0 < ((q.bind W) y).toReal :=
    ENNReal.toReal_pos hqy ((q.bind W).apply_ne_top y)
  rw [div_le_iff₀ hqy_pos]
  have hp_sum : ((p.bind W) y).toReal = ∑ x : X, (p x).toReal * (W x y).toReal :=
    toReal_channelOutputPMF_apply p W y
  have hq_sum : ((q.bind W) y).toReal = ∑ x : X, (q x).toReal * (W x y).toReal :=
    toReal_channelOutputPMF_apply q W y
  rw [hp_sum, hq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  by_cases hpx : p x = 0
  · simp [hpx, mul_nonneg hM_pos.le ENNReal.toReal_nonneg]
  · have hx_supp : x ∈ suppFinset p := mem_suppFinset_iff_ne_zero.2 hpx
    have hqx_pos : 0 < (q x).toReal :=
      ENNReal.toReal_pos (hsupp hpx) (q.apply_ne_top x)
    exact (div_le_iff₀ hqx_pos).1
      (Finset.le_sup' (fun x ↦ (p x).toReal / (q x).toReal) hx_supp)

/-! ### Section II-A & IV-A: Conditional and unconditional $\tilde{f}$-mean divergences -/

/-- Conditional $\tilde{f}$-mean divergence $\tilde{D}_\alpha(Q \| P \mid R)$ between decision
distribution `q : PMF X` and reference distribution `p : PMF X` given frequency distribution
`r : PMF X` at order $\alpha \in [0, \infty)$ (Section II-A, eq. (2) and lines 202–210):
- $\log \min_{x \in \mathrm{supp}(R)} \frac{Q(x)}{P(x)}$ at $\alpha = 0$,
- $\sum_{x \in \mathcal{X}} R(x) \log \frac{Q(x)}{P(x)}$ at $\alpha = 1$,
- $\frac{\alpha}{\alpha - 1} \log \sum_{x \in \mathcal{X}} R(x)
  \left(\frac{Q(x)}{P(x)}\right)^{\frac{\alpha-1}{\alpha}}$
  for $\alpha \in (0, 1) \cup (1, \infty)$. -/
def condFMeanDiv [Fintype X] (α : ℝ) (q p r : PMF X) : ℝ :=
  if α = 0 then
    Real.log (Finset.inf' (suppFinset r) (suppFinset_nonempty r)
      (fun x ↦ (q x).toReal / (p x).toReal))
  else if α = 1 then
    ∑ x : X, (r x).toReal * Real.log ((q x).toReal / (p x).toReal)
  else
    (α / (α - 1)) * Real.log (∑ x : X, (r x).toReal *
      ((q x).toReal / (p x).toReal) ^ ((α - 1) / α))

/-- Definitional unfolding of `condFMeanDiv`. -/
theorem condFMeanDiv_def [Fintype X] (α : ℝ) (q p r : PMF X) :
    condFMeanDiv α q p r =
      if α = 0 then
        Real.log (Finset.inf' (suppFinset r) (suppFinset_nonempty r)
          (fun x : X ↦ (q x).toReal / (p x).toReal))
      else if α = 1 then
        ∑ x : X, (r x).toReal * Real.log ((q x).toReal / (p x).toReal)
      else
        (α / (α - 1)) * Real.log (∑ x : X, (r x).toReal *
          ((q x).toReal / (p x).toReal) ^ ((α - 1) / α)) := by rfl

/-- At order $\alpha = 0$,
$\tilde{D}_0(Q \| P \mid R) = \log \min_{x \in \mathrm{supp}(R)} \frac{Q(x)}{P(x)}$
(Section II-A, line 206). -/
@[simp, grind =]
theorem condFMeanDiv_zero [Fintype X] (q p r : PMF X) :
    condFMeanDiv 0 q p r =
      Real.log (Finset.inf' (suppFinset r) (suppFinset_nonempty r)
        (fun x : X ↦ (q x).toReal / (p x).toReal)) := by
  simp [condFMeanDiv_def]

/-- At order $\alpha = 1$,
$\tilde{D}_1(Q \| P \mid R) = \sum_{x \in \mathcal{X}} R(x) \log \frac{Q(x)}{P(x)}$
(Section II-A, line 207). -/
@[simp, grind =]
theorem condFMeanDiv_one [Fintype X] (q p r : PMF X) :
    condFMeanDiv 1 q p r =
      ∑ x : X, (r x).toReal * Real.log ((q x).toReal / (p x).toReal) := by
  simp [condFMeanDiv_def]

/-- For $\alpha \ne 0$ and $\alpha \ne 1$,
$\tilde{D}_\alpha(Q \| P \mid R) =
  \frac{\alpha}{\alpha - 1} \log \sum_x R(x) (Q(x)/P(x))^{(\alpha-1)/\alpha}$
(Section II-A, eq. (2), line 199). -/
theorem condFMeanDiv_of_ne [Fintype X] {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (q p r : PMF X) :
    condFMeanDiv α q p r =
      (α / (α - 1)) * Real.log (∑ x : X, (r x).toReal *
        ((q x).toReal / (p x).toReal) ^ ((α - 1) / α)) := by
  simp [condFMeanDiv_def, hα₀, hα₁]

/-- Quasi-arithmetic $\tilde{f}$-mean representation of `condFMeanDiv` in terms of `elemInfoGain`
(Section II-A, eq. (2), line 198): when $Q(x)/P(x) > 0$ on $\mathrm{supp}(R)$,
$\tilde{D}_\alpha(Q \| P \mid R) =
  \frac{\alpha}{\alpha - 1} \log \sum_x R(x) \exp(\frac{\alpha-1}{\alpha} \iota_{Q \| P}(x))$. -/
theorem condFMeanDiv_eq_fMean_elemInfoGain [Fintype X] {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1)
    {q p r : PMF X} (hq : r.support ⊆ q.support) (hp : r.support ⊆ p.support) :
    condFMeanDiv α q p r =
      (α / (α - 1)) * Real.log (∑ x : X, (r x).toReal *
        Real.exp (((α - 1) / α) * elemInfoGain q p x)) := by
  rw [condFMeanDiv_of_ne hα₀ hα₁]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hrx : r x = 0
  · simp [hrx]
  · have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos (hq hrx) (q.apply_ne_top x)
    have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos (hp hrx) (p.apply_ne_top x)
    rw [elemInfoGain_apply, Real.rpow_def_of_pos (div_pos hq_pos hp_pos), mul_comm ((α - 1) / α)]

/-- Order-$\infty$ conditional $\tilde{f}$-mean divergence
$\tilde{D}_\infty(Q \| P \mid R) = \log \sum_{x \in \mathcal{X}} R(x) \frac{Q(x)}{P(x)}$
(Section II-A, line 208). -/
def condFMeanDivTop [Fintype X] (q p r : PMF X) : ℝ :=
  Real.log (∑ x : X, (r x).toReal * ((q x).toReal / (p x).toReal))

/-- Definitional unfolding of `condFMeanDivTop`. -/
theorem condFMeanDivTop_def [Fintype X] (q p r : PMF X) :
    condFMeanDivTop q p r =
      Real.log (∑ x : X, (r x).toReal * ((q x).toReal / (p x).toReal)) := by rfl

/-- Unconditional $\tilde{f}$-mean divergence $\tilde{D}_\alpha(P_{\hat{X}} \| P_X) =
\tilde{D}_\alpha(P_{\hat{X}} \| P_X \mid P_X)$ (Section IV-A, eq. (25), lines 404–408). -/
def uncondFMeanDiv [Fintype X] (α : ℝ) (q p : PMF X) : ℝ :=
  condFMeanDiv α q p p

/-- Definitional unfolding of `uncondFMeanDiv`. -/
theorem uncondFMeanDiv_def [Fintype X] (α : ℝ) (q p : PMF X) :
    uncondFMeanDiv α q p = condFMeanDiv α q p p := by rfl

/-- Order-$\infty$ unconditional $\tilde{f}$-mean divergence $\tilde{D}_\infty(P_{\hat{X}} \| P_X) =
\tilde{D}_\infty(P_{\hat{X}} \| P_X \mid P_X)$. -/
def uncondFMeanDivTop [Fintype X] (q p : PMF X) : ℝ :=
  condFMeanDivTop q p p

/-- Definitional unfolding of `uncondFMeanDivTop`. -/
theorem uncondFMeanDivTop_def [Fintype X] (q p : PMF X) :
    uncondFMeanDivTop q p = condFMeanDivTop q p p := by rfl

/-- Equation (25) (`eq:TDVar`, Section IV-A, lines 406–408): for $\alpha > 0$ with $\alpha \ne 1$,
$\tilde{D}_\alpha(P_{\hat{X}} \| P_X) =
  \frac{\alpha}{\alpha - 1} \log \sum_x P_X^{1/\alpha}(x) P_{\hat{X}}^{(\alpha-1)/\alpha}(x)$. -/
theorem uncondFMeanDiv_eq_sum_rpow [Fintype X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (q p : PMF X) :
    uncondFMeanDiv α q p =
      (α / (α - 1)) * Real.log (∑ x : X, (p x).toReal ^ (1 / α) *
        (q x).toReal ^ ((α - 1) / α)) := by
  rw [uncondFMeanDiv_def, condFMeanDiv_of_ne hα₀.ne' hα₁]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p x = 0
  · have h1α : α⁻¹ ≠ 0 := inv_ne_zero hα₀.ne'
    simp [hpx, Real.zero_rpow h1α]
  · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
    have hq_nn : 0 ≤ (q x).toReal := ENNReal.toReal_nonneg
    rw [Real.div_rpow hq_nn hp_pos.le, div_eq_mul_inv, mul_comm ((q x).toReal ^ _), ← mul_assoc,
      ← Real.rpow_neg hp_pos.le]
    congr 1
    nth_rw 1 [← Real.rpow_one (p x).toReal]
    rw [← Real.rpow_add hp_pos]
    congr 1
    field_simp [hα₀.ne']
    ring

/-- **Equation (26) (`eq:UnCondRenyi`, Section IV-A, line 411)** for
$\alpha \in (0, 1) \cup (1, \infty)$ when
$\mathrm{supp}(P_X) \subseteq \mathrm{supp}(P_{\hat{X}})$:
$\tilde{D}_\alpha(P_{\hat{X}} \| P_X) = - D_{1/\alpha}(P_X \| P_{\hat{X}})$. -/
theorem uncondFMeanDiv_eq_neg_pmfRenyiDiv [Fintype X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (q p : PMF X) (hsupp : p.support ⊆ q.support) :
    uncondFMeanDiv α q p = -pmfRenyiDiv (1 / α) p q := by
  have hinv_pos : 0 < 1 / α := one_div_pos.2 hα₀
  have hinv_ne1 : (1 / α : ℝ) ≠ 1 := fun h ↦ hα₁ ((div_eq_one_iff_eq hα₀.ne').1 h).symm
  rw [uncondFMeanDiv_def, condFMeanDiv_eq_fMean_elemInfoGain hα₀.ne' hα₁ hsupp Subset.rfl,
    pmfRenyiDiv_eq_fMean_elemInfoGain hinv_pos hinv_ne1 hsupp]
  have hexp : 1 / α - 1 = -((α - 1) / α) := by
    have h : 1 - 1 / α = (α - 1) / α := by field_simp [hα₀.ne']
    rw [← neg_sub (1 : ℝ) (1 / α), h]
  have hcoef : (α / (α - 1)) = -((1 / α - 1)⁻¹) := by
    field_simp [hα₀.ne', sub_ne_zero.2 hα₁]
    ring
  have hsum :
      (∑ x : X, (p x).toReal * Real.exp (((α - 1) / α) * elemInfoGain q p x)) =
        ∑ x : X, (p x).toReal * Real.exp ((1 / α - 1) * elemInfoGain p q x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hpx : p x = 0
    · simp [hpx]
    · have hqx : q x ≠ 0 := hsupp hpx
      have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
      have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
      have hinfo : elemInfoGain q p x = -elemInfoGain p q x := by
        rw [elemInfoGain_apply, elemInfoGain_apply, Real.log_div hq_pos.ne' hp_pos.ne',
          Real.log_div hp_pos.ne' hq_pos.ne']
        ring
      rw [hinfo, hexp, mul_neg, neg_mul]
  rw [hsum, hcoef, neg_mul]

/-- **Equation (26) at order $\alpha = 1$** (Section IV-B, line 450): when
$\mathrm{supp}(P_X) \subseteq \mathrm{supp}(P_{\hat{X}})$,
$$\tilde{D}_1(P_{\hat{X}} \| P_X) = - D_1(P_X \| P_{\hat{X}}).$$ -/
theorem uncondFMeanDiv_one_eq_neg_pmfRenyiDiv_one [Fintype X] {q p : PMF X}
    (hsupp : p.support ⊆ q.support) :
    uncondFMeanDiv 1 q p = -pmfRenyiDiv 1 p q := by
  rw [uncondFMeanDiv_def, condFMeanDiv_one, pmfRenyiDiv_one, discreteKLDiv_eq_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hqx : q x ≠ 0 := hsupp hpx
    have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
    have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
    rw [Real.log_div hq_pos.ne' hp_pos.ne', Real.log_div hp_pos.ne' hq_pos.ne']
    ring

/-- **Equation (26) across all orders $\alpha > 0$**: when
$\mathrm{supp}(P_X) \subseteq \mathrm{supp}(P_{\hat{X}})$,
$$\tilde{D}_\alpha(P_{\hat{X}} \| P_X) = - D_{1/\alpha}(P_X \| P_{\hat{X}}).$$ -/
theorem uncondFMeanDiv_eq_neg_pmfRenyiDiv_of_pos [Fintype X] {α : ℝ} (hα : 0 < α)
    {q p : PMF X} (hsupp : p.support ⊆ q.support) :
    uncondFMeanDiv α q p = -pmfRenyiDiv (1 / α) p q := by
  by_cases h1 : α = 1
  · subst h1
    simpa using uncondFMeanDiv_one_eq_neg_pmfRenyiDiv_one hsupp
  · exact uncondFMeanDiv_eq_neg_pmfRenyiDiv hα h1 q p hsupp

/-- **Equation (26) at order $\alpha = 0$** (Section IV-A, lines 409–412): when
$\mathrm{supp}(P_X) \subseteq \mathrm{supp}(P_{\hat{X}})$,
$$\tilde{D}_0(P_{\hat{X}} \| P_X) = - D_\infty(P_X \| P_{\hat{X}}).$$ -/
theorem uncondFMeanDiv_zero_eq_neg_pmfMaxDiv [Fintype X] {q p : PMF X}
    (hsupp : p.support ⊆ q.support) :
    uncondFMeanDiv 0 q p = -pmfMaxDiv p q := by
  rw [uncondFMeanDiv_def, condFMeanDiv_zero, pmfMaxDiv_def, ← Real.log_inv]
  congr 1
  set M := Finset.sup' (suppFinset p) (suppFinset_nonempty p) (fun x ↦ (p x).toReal / (q x).toReal)
  apply le_antisymm
  · obtain ⟨xStar, hxStar, hmax⟩ := Finset.exists_mem_eq_sup' (suppFinset_nonempty p)
      (fun x ↦ (p x).toReal / (q x).toReal)
    have hinf_le :
        Finset.inf' (suppFinset p) (suppFinset_nonempty p) (fun x ↦ (q x).toReal / (p x).toReal) ≤
          (q xStar).toReal / (p xStar).toReal :=
      Finset.inf'_le (fun x ↦ (q x).toReal / (p x).toReal) hxStar
    have hinv_eq : (q xStar).toReal / (p xStar).toReal = M⁻¹ := by
      change M = _ at hmax
      rw [hmax, inv_div]
    exact hinf_le.trans_eq hinv_eq
  · refine Finset.le_inf' _ _ fun x hx ↦ ?_
    have hp_pos : 0 < (p x).toReal := mem_suppFinset_iff.1 hx
    have hq_pos : 0 < (q x).toReal :=
      ENNReal.toReal_pos (hsupp (mem_suppFinset_iff_ne_zero.1 hx)) (q.apply_ne_top x)
    have hle : (p x).toReal / (q x).toReal ≤ M :=
      Finset.le_sup' (fun x ↦ (p x).toReal / (q x).toReal) hx
    have hinv_le : M⁻¹ ≤ ((p x).toReal / (q x).toReal)⁻¹ :=
      inv_anti₀ (div_pos hp_pos hq_pos) hle
    rwa [inv_div] at hinv_le

/-- **Equation (26) at order $\alpha = \infty$**: when
$\mathrm{supp}(P_X) \cap \mathrm{supp}(P_{\hat{X}}) \ne \emptyset$,
$\tilde{D}_\infty(P_{\hat{X}} \| P_X) = -D_0(P_X \| P_{\hat{X}})$. -/
theorem uncondFMeanDivTop_eq_neg_pmfRenyiDiv_zero [Fintype X] (q p : PMF X)
    (hne : ∃ x : X, p x ≠ 0 ∧ q x ≠ 0) :
    uncondFMeanDivTop q p = -pmfRenyiDiv 0 p q := by
  obtain ⟨x₀, hx₀p, hx₀q⟩ := hne
  have hx₀_supp : x₀ ∈ suppFinset p := mem_suppFinset_iff_ne_zero.2 hx₀p
  have hq₀_pos : 0 < (q x₀).toReal := ENNReal.toReal_pos hx₀q (q.apply_ne_top x₀)
  have hsum_pos : 0 < ∑ x ∈ suppFinset p, (q x).toReal :=
    lt_of_lt_of_le hq₀_pos
      (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hx₀_supp)
  have hsum_eq :
      (∑ x : X, (p x).toReal * ((q x).toReal / (p x).toReal)) =
        ∑ x ∈ suppFinset p, (q x).toReal := by
    rw [← sum_suppFinset_toReal_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact mul_div_cancel₀ _ (mem_suppFinset_iff.1 hx).ne'
  have hsum_pos' : 0 < ∑ x : X, (p x).toReal * ((q x).toReal / (p x).toReal) :=
    hsum_eq ▸ hsum_pos
  rw [uncondFMeanDivTop_def, condFMeanDivTop_def, pmfRenyiDiv_zero, neg_neg]
  refine Real.exp_injective ?_
  rw [Real.exp_log hsum_pos', Real.exp_log hsum_pos, hsum_eq]

/-- Self unconditional $\tilde{f}$-mean divergence vanishes:
$\tilde{D}_\alpha(P_X \| P_X) = 0$ for all $\alpha \ge 0$ (Section IV-A, line 413). -/
@[simp]
theorem uncondFMeanDiv_self [Fintype X] {α : ℝ} (hα : 0 ≤ α) (p : PMF X) :
    uncondFMeanDiv α p p = 0 := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [uncondFMeanDiv_def, condFMeanDiv_zero]
    have hinf : Finset.inf' (suppFinset p) (suppFinset_nonempty p)
        (fun x ↦ (p x).toReal / (p x).toReal) = 1 := by
      apply le_antisymm
      · obtain ⟨x₀, hx₀⟩ := suppFinset_nonempty p
        calc
          Finset.inf' (suppFinset p) (suppFinset_nonempty p)
              (fun x ↦ (p x).toReal / (p x).toReal) ≤ (p x₀).toReal / (p x₀).toReal :=
            Finset.inf'_le (fun x ↦ (p x).toReal / (p x).toReal) hx₀
          _ = 1 := div_self (mem_suppFinset_iff.1 hx₀).ne'
      · refine Finset.le_inf' _ _ fun x hx ↦ ?_
        rw [div_self (mem_suppFinset_iff.1 hx).ne']
    simp [hinf]
  · rw [uncondFMeanDiv_eq_neg_pmfRenyiDiv_of_pos hα_pos Subset.rfl,
      pmfRenyiDiv_self (one_div_nonneg.2 hα_pos.le), neg_zero]

/-- Non-positivity of unconditional $\tilde{f}$-mean divergence:
$\tilde{D}_\alpha(P_{\hat{X}} \| P_X) \le 0$ for all $\alpha \ge 0$ when
$\mathrm{supp}(P_X) \subseteq \mathrm{supp}(P_{\hat{X}})$ (Section IV-A, line 413:
$\max_{P_{\hat{X}}} \tilde{D}_\alpha(P_{\hat{X}} \| P_X) = 0$). -/
theorem uncondFMeanDiv_le_zero [Fintype X] {α : ℝ} (hα : 0 ≤ α) {q p : PMF X}
    (hsupp : p.support ⊆ q.support) :
    uncondFMeanDiv α q p ≤ 0 := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [uncondFMeanDiv_def, condFMeanDiv_zero]
    set m := Finset.inf' (suppFinset p) (suppFinset_nonempty p)
      (fun x ↦ (q x).toReal / (p x).toReal)
    have hm_pos : 0 < m := by
      obtain ⟨x, hx, hmx⟩ := Finset.exists_mem_eq_inf' (suppFinset_nonempty p)
        (fun x ↦ (q x).toReal / (p x).toReal)
      change m = (q x).toReal / (p x).toReal at hmx
      rw [hmx]
      have hpx : p x ≠ 0 := mem_suppFinset_iff_ne_zero.1 hx
      exact div_pos (ENNReal.toReal_pos (hsupp hpx) (q.apply_ne_top x)) (mem_suppFinset_iff.1 hx)
    have hm_le : m ≤ 1 := by
      have hle : ∀ x ∈ suppFinset p, m * (p x).toReal ≤ (q x).toReal := fun x hx ↦ by
        exact (le_div_iff₀ (mem_suppFinset_iff.1 hx)).1
          (Finset.inf'_le (fun x ↦ (q x).toReal / (p x).toReal) hx)
      have hsum_p : ∑ x ∈ suppFinset p, (p x).toReal = 1 := by
        simpa [sum_toReal_pmf] using sum_suppFinset_toReal_mul p (fun _ ↦ 1)
      calc
        m = m * ∑ x ∈ suppFinset p, (p x).toReal := by rw [hsum_p, mul_one]
        _ = ∑ x ∈ suppFinset p, m * (p x).toReal := Finset.mul_sum _ _ _
        _ ≤ ∑ x ∈ suppFinset p, (q x).toReal := Finset.sum_le_sum hle
        _ ≤ ∑ x : X, (q x).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
        _ = 1 := sum_toReal_pmf q
    exact Real.log_nonpos hm_pos.le hm_le
  · rw [uncondFMeanDiv_eq_neg_pmfRenyiDiv_of_pos hα_pos hsupp, neg_nonpos]
    exact pmfRenyiDiv_nonneg (one_div_nonneg.2 hα_pos.le) hsupp

/-! ### Section II-B & IV-C: Finite-alphabet Sibson mutual information and joint $\tilde{f}$-mean -/

/-- Partition function $\sum_{y \in \mathcal{Y}} (\sum_{x \in \mathcal{X}} P_X(x)
P_{Y|X}^\alpha(y|x))^{1/\alpha}$ of Sibson mutual information on a finite alphabet (Section II-B,
line 233). -/
def pmfSibsonPartition [Fintype X] [Fintype Y] (α : ℝ) (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  ∑ y : Y, (∑ x : X, (p x).toReal * (W x y).toReal ^ α) ^ α⁻¹

/-- Definitional unfolding of `pmfSibsonPartition`. -/
theorem pmfSibsonPartition_def [Fintype X] [Fintype Y] (α : ℝ) (p : PMF X)
    (W : DiscreteChannel X Y) :
    pmfSibsonPartition α p W =
      ∑ y : Y, (∑ x : X, (p x).toReal * (W x y).toReal ^ α) ^ α⁻¹ := by rfl

/-- Real-valued Sibson mutual information $I_\alpha^{\mathrm{S}}(P_X, P_{Y|X})$ of order
$\alpha \in [0, \infty)$ for prior `p : PMF X` and channel `W : DiscreteChannel X Y`
(Section II-B, line 233 and eqs. (5)–(6)):
- $\min_{y \in \mathrm{supp}(P_Y)} D_0(P_{X|Y=y} \| P_X)$ at $\alpha = 0$,
- $\sum_{y \in \mathcal{Y}} P_Y(y) D_1(P_{X|Y=y} \| P_X)$ at $\alpha = 1$,
- $\frac{\alpha}{\alpha - 1} \log \sum_{y \in \mathcal{Y}} (\sum_{x \in \mathcal{X}} P_X(x)
  P_{Y|X}^\alpha(y|x))^{1/\alpha}$ for $\alpha \in (0, 1) \cup (1, \infty)$. -/
def pmfSibsonMutualInfo [Fintype X] [Fintype Y] (α : ℝ) (p : PMF X)
    (W : DiscreteChannel X Y) : ℝ :=
  if α = 0 then
    Finset.inf' (suppFinset (channelOutputPMF p W)) (suppFinset_nonempty _)
      (fun y ↦ pmfRenyiDiv 0 (posteriorPMF p W y) p)
  else if α = 1 then
    ∑ y : Y, (channelOutputPMF p W y).toReal * pmfRenyiDiv 1 (posteriorPMF p W y) p
  else
    (α / (α - 1)) * Real.log (pmfSibsonPartition α p W)

/-- Definitional unfolding of `pmfSibsonMutualInfo`. -/
theorem pmfSibsonMutualInfo_def [Fintype X] [Fintype Y] (α : ℝ) (p : PMF X)
    (W : DiscreteChannel X Y) :
    pmfSibsonMutualInfo α p W =
      if α = 0 then
        Finset.inf' (suppFinset (channelOutputPMF p W)) (suppFinset_nonempty _)
          (fun y ↦ pmfRenyiDiv 0 (posteriorPMF p W y) p)
      else if α = 1 then
        ∑ y : Y, (channelOutputPMF p W y).toReal * pmfRenyiDiv 1 (posteriorPMF p W y) p
      else
        (α / (α - 1)) * Real.log (pmfSibsonPartition α p W) := by rfl

/-- At order $\alpha = 0$, $I_0^{\mathrm{S}}(P_X, P_{Y|X}) =
\min_{y \in \mathrm{supp}(P_Y)} D_0(P_{X|Y=y} \| P_X)$. -/
@[simp, grind =]
theorem pmfSibsonMutualInfo_zero [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) :
    pmfSibsonMutualInfo 0 p W =
      Finset.inf' (suppFinset (channelOutputPMF p W)) (suppFinset_nonempty _)
        (fun y ↦ pmfRenyiDiv 0 (posteriorPMF p W y) p) := by
  simp [pmfSibsonMutualInfo_def]

/-- At order $\alpha = 1$, $I_1^{\mathrm{S}}(P_X, P_{Y|X}) =
\sum_y P_Y(y) D_1(P_{X|Y=y} \| P_X)$. -/
@[simp, grind =]
theorem pmfSibsonMutualInfo_one [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) :
    pmfSibsonMutualInfo 1 p W =
      ∑ y : Y, (channelOutputPMF p W y).toReal * pmfRenyiDiv 1 (posteriorPMF p W y) p := by
  simp [pmfSibsonMutualInfo_def]

/-- For $\alpha \ne 0$ and $\alpha \ne 1$,
$I_\alpha^{\mathrm{S}}(P_X, P_{Y|X}) =
  \frac{\alpha}{\alpha - 1} \log \sum_y (\sum_x P_X(x) P_{Y|X}^\alpha(y|x))^{1/\alpha}$
(Section II-B, line 233). -/
theorem pmfSibsonMutualInfo_of_ne [Fintype X] [Fintype Y] {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1)
    (p : PMF X) (W : DiscreteChannel X Y) :
    pmfSibsonMutualInfo α p W =
      (α / (α - 1)) * Real.log (pmfSibsonPartition α p W) := by
  simp [pmfSibsonMutualInfo_def, hα₀, hα₁]

/-- Order-$\infty$ Sibson mutual information (maximal leakage)
$I_\infty^{\mathrm{S}}(P_X, P_{Y|X}) = \log \mathbb{E}_{P_Y}[\exp(D_\infty(P_{X|Y=y} \| P_X))]$
(Section II-B, eq. (6), lines 253–254). -/
def pmfSibsonMutualInfoTop [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  Real.log (∑ y : Y, (channelOutputPMF p W y).toReal *
    Real.exp (pmfMaxDiv (posteriorPMF p W y) p))

/-- Definitional unfolding of `pmfSibsonMutualInfoTop`. -/
theorem pmfSibsonMutualInfoTop_def [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) :
    pmfSibsonMutualInfoTop p W =
      Real.log (∑ y : Y, (channelOutputPMF p W y).toReal *
        Real.exp (pmfMaxDiv (posteriorPMF p W y) p)) := by rfl

/-- Joint $XY$-averaged $\tilde{f}$-mean relative information gain
$\tilde{D}_\alpha(P_{\hat{X}|Y=y} \| P_X \mid P_{Y|X} \otimes P_X)$ for input `p : PMF X`, channel
`W : DiscreteChannel X Y`, and adversary estimation channel `Q : DiscreteChannel Y X`
(Section II-B, eqs. (7)–(8), lines 256–259; Section IV-C, Theorem 1, lines 466 and 475–476). -/
def jointFMeanDiv [Fintype X] [Fintype Y] (α : ℝ) (p : PMF X) (W : DiscreteChannel X Y)
    (Q : DiscreteChannel Y X) : ℝ :=
  if α = 0 then
    Finset.inf' (suppFinset (channelOutputPMF p W)) (suppFinset_nonempty _)
      (fun y ↦ condFMeanDiv 0 (Q y) p (posteriorPMF p W y))
  else if α = 1 then
    ∑ y : Y, (channelOutputPMF p W y).toReal * condFMeanDiv 1 (Q y) p (posteriorPMF p W y)
  else
    (α / (α - 1)) * Real.log (∑ x : X, ∑ y : Y,
      (W x y).toReal * (p x).toReal * ((Q y x).toReal / (p x).toReal) ^ ((α - 1) / α))

/-- Definitional unfolding of `jointFMeanDiv`. -/
theorem jointFMeanDiv_def [Fintype X] [Fintype Y] (α : ℝ) (p : PMF X) (W : DiscreteChannel X Y)
    (Q : DiscreteChannel Y X) :
    jointFMeanDiv α p W Q =
      if α = 0 then
        Finset.inf' (suppFinset (channelOutputPMF p W)) (suppFinset_nonempty _)
          (fun y ↦ condFMeanDiv 0 (Q y) p (posteriorPMF p W y))
      else if α = 1 then
        ∑ y : Y, (channelOutputPMF p W y).toReal * condFMeanDiv 1 (Q y) p (posteriorPMF p W y)
      else
        (α / (α - 1)) * Real.log (∑ x : X, ∑ y : Y,
          (W x y).toReal * (p x).toReal * ((Q y x).toReal / (p x).toReal) ^ ((α - 1) / α)) := by
  rfl

/-- For $\alpha \ne 0$ and $\alpha \ne 1$, `jointFMeanDiv α p W Q` unfolds to the joint $XY$-sum
formula of eq. (8) (`eq:MaxErrExp`). -/
theorem jointFMeanDiv_of_ne [Fintype X] [Fintype Y] {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1)
    (p : PMF X) (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X) :
    jointFMeanDiv α p W Q =
      (α / (α - 1)) * Real.log (∑ x : X, ∑ y : Y,
        (W x y).toReal * (p x).toReal * ((Q y x).toReal / (p x).toReal) ^ ((α - 1) / α)) := by
  simp [jointFMeanDiv_def, hα₀, hα₁]

end Papers.arxiv_2510_06622
