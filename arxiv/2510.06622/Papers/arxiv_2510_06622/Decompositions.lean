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

public import Papers.arxiv_2510_06622.Divergence

/-!
# Decompositions by Unconditional $\tilde{f}$-Mean Divergence and Sibson Maximal Leakage

This module formalizes Section IV-B (Proposition 2: Rényi cross-entropy decomposition and
conditional $\tilde{f}$-mean decomposition, eqs. (27)–(28)), Section II-A (variational
maximization of conditional $\tilde{f}$-mean divergence at the optimal tilted posterior decision
$P_{\hat{X}|Y}^*$, eqs. (3)–(4)), and Section II-B (maximal leakage representation of Sibson
mutual information, eqs. (5)–(8)) of Ding, Farokhi, Guo, Xu, and Zhang,
*"$\alpha$-leakage Interpretation of Rényi Capacity"* (`arXiv:2510.06622v1`).

## Main results

* `Papers.arxiv_2510_06622.pmfRenyiCrossEntropy_eq_sub_uncondFMeanDiv`: Proposition 2, eq. (27)
  (`eq:Decompse1`), $H_\alpha(P_X, P_{\hat{X}}) = H_\alpha(P_X) - \tilde{D}_\alpha(P_{\hat{X}} \|
  P_{X_\alpha})$ for all $\alpha \ge 0$.
* `Papers.arxiv_2510_06622.pmfRenyiCrossEntropy_one_eq_add_pmfRenyiDiv`: Shannon cross-entropy
  decomposition $H_1(P_X, P_{\hat{X}}) = H_1(P_X) + D_1(P_X \| P_{\hat{X}})$.
* `Papers.arxiv_2510_06622.pmfRenyiCrossEntropy_escortPMF_self`,
  `Papers.arxiv_2510_06622.pmfRenyiEntropyReal_le_pmfRenyiCrossEntropy`,
  `Papers.arxiv_2510_06622.pmfMinEntropyReal_le_pmfRenyiCrossEntropyTop`: variational
  minimization $\min_{P_{\hat{X}}} H_\alpha(P_X, P_{\hat{X}}) = H_\alpha(P_X)$ across
  $\alpha \in [0, \infty]$.
* `Papers.arxiv_2510_06622.condFMeanDiv_eq_pmfRenyiDiv_add_uncondFMeanDiv`,
  `Papers.arxiv_2510_06622.condFMeanDiv_posteriorPMF_eq_add`: Proposition 2, eq. (28)
  (`eq:Decompse2`), $\tilde{D}_\alpha(P_{\hat{X}|Y=y} \| P_X \mid P_{X|Y=y}) =
  D_\alpha(P_{X|Y=y} \| P_X) + \tilde{D}_\alpha(P_{\hat{X}|Y=y} \| P_{\hat{X}|Y=y}^*)$.
* `Papers.arxiv_2510_06622.condFMeanDiv_optPosteriorTiltPMF`,
  `Papers.arxiv_2510_06622.condFMeanDiv_le_pmfRenyiDiv`,
  `Papers.arxiv_2510_06622.condFMeanDiv_optDecisionPMF`,
  `Papers.arxiv_2510_06622.condFMeanDiv_posteriorPMF_le`,
  `Papers.arxiv_2510_06622.condFMeanDivTop_le_pmfMaxDiv`: eqs. (3)–(4) (`eq:RenyiLeakge`,
  `eq:OptDes`) across $\alpha \in [0, \infty]$.
* `Papers.arxiv_2510_06622.pmfSibsonPartition_eq_sibsonPartition`,
  `Papers.arxiv_2510_06622.sibsonMutualInfo_toMeasure_eq`,
  `Papers.arxiv_2510_06622.sibsonMutualInfo_toMeasure_eq_of_nonneg`: bridges to
  `InformationTheory.sibsonMutualInfo`.
* `Papers.arxiv_2510_06622.expect_exp_pmfRenyiDiv_posteriorPMF_eq_pmfSibsonPartition`,
  `Papers.arxiv_2510_06622.pmfSibsonMutualInfo_eq_fMean_pmfRenyiDiv`,
  `Papers.arxiv_2510_06622.jointFMeanDiv_eq_fMean_condFMeanDiv`,
  `Papers.arxiv_2510_06622.jointFMeanDiv_optDecisionPMF`,
  `Papers.arxiv_2510_06622.jointFMeanDiv_le_pmfSibsonMutualInfo`: eqs. (5)–(8)
  (`eq:SibsonRenyiDiv`, `eq:ITWmissing`, `eq:GainSibsonFMean`, `eq:MaxErrExp`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2510_06622

variable {X Y : Type*}

/-! ### Section IV-B: Proposition 2, Equation (27) and Cross-Entropy Minimization -/

private lemma inf_mul_const_of_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    s.inf' hs (fun i ↦ f i * c) = s.inf' hs f * c := by
  apply le_antisymm
  · obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_inf' hs f
    calc
      s.inf' hs (fun j ↦ f j * c) ≤ f i * c :=
        Finset.inf'_le (fun j ↦ f j * c) hi
      _ = s.inf' hs f * c := by rw [hfi]
  · refine Finset.le_inf' hs _ fun i hi ↦ ?_
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le f hi) hc

private lemma inf_div_const_of_pos {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    {c : ℝ} (hc : 0 < c) :
    s.inf' hs (fun i ↦ f i / c) = s.inf' hs f / c := by
  simp_rw [div_eq_mul_inv]
  exact inf_mul_const_of_nonneg s hs f (inv_nonneg.2 hc.le)

private lemma inf_toReal_pos_of_support_subset [Fintype X] {p q : PMF X}
    (hsupp : p.support ⊆ q.support) :
    0 < (suppFinset p).inf' (suppFinset_nonempty p) (fun x ↦ (q x).toReal) := by
  obtain ⟨x, hx, hqx⟩ := Finset.exists_mem_eq_inf' (suppFinset_nonempty p)
    (fun x ↦ (q x).toReal)
  rw [hqx]
  exact ENNReal.toReal_pos (hsupp (mem_suppFinset_iff_ne_zero.1 hx)) (q.apply_ne_top x)

private lemma sum_toReal_mul_rpow_pos [Fintype X] (β : ℝ) {p q : PMF X}
    (hsupp : p.support ⊆ q.support) :
    0 < ∑ x : X, (p x).toReal * (q x).toReal ^ β := by
  rw [← sum_suppFinset_toReal_mul]
  refine Finset.sum_pos (fun x hx ↦ ?_) (suppFinset_nonempty p)
  have hpx : p x ≠ 0 := mem_suppFinset_iff_ne_zero.1 hx
  have hqx_pos : 0 < (q x).toReal := ENNReal.toReal_pos (hsupp hpx) (q.apply_ne_top x)
  exact mul_pos (mem_suppFinset_iff.1 hx) (Real.rpow_pos_of_pos hqx_pos β)

/-- **Proposition 2, Equation (27) (`eq:Decompse1`, Section IV-B, line 421)**:
for all $\alpha \in [0, \infty)$ and `p q : PMF X` with
$\mathrm{supp}(P_X) \subseteq \mathrm{supp}(P_{\hat{X}})$,
$$H_\alpha(P_X, P_{\hat{X}}) = H_\alpha(P_X) - \tilde{D}_\alpha(P_{\hat{X}} \| P_{X_\alpha}).$$ -/
theorem pmfRenyiCrossEntropy_eq_sub_uncondFMeanDiv [Fintype X] {α : ℝ} (hα : 0 ≤ α)
    {p q : PMF X} (hsupp : p.support ⊆ q.support) :
    pmfRenyiCrossEntropy α p q =
      pmfRenyiEntropyReal α p - uncondFMeanDiv α q (escortPMF α p) := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [pmfRenyiCrossEntropy_zero, pmfRenyiEntropyReal_zero, uncondFMeanDiv_def, condFMeanDiv_zero]
    have hcard_pos : (0 : ℝ) < (suppFinset p).card :=
      Nat.cast_pos.2 (suppFinset_nonempty p).card_pos
    have hinf_pos : 0 < (suppFinset p).inf' (suppFinset_nonempty p) (fun x ↦ (q x).toReal) :=
      inf_toReal_pos_of_support_subset hsupp
    have hinf_eq :
        (suppFinset (escortPMF 0 p)).inf' (suppFinset_nonempty (escortPMF 0 p))
          (fun x ↦ (q x).toReal / (escortPMF 0 p x).toReal) =
        (suppFinset p).inf' (suppFinset_nonempty p) (fun x ↦ (q x).toReal) *
          (suppFinset p).card := by
      have hcongr :
          (suppFinset (escortPMF 0 p)).inf' (suppFinset_nonempty (escortPMF 0 p))
            (fun x ↦ (q x).toReal / (escortPMF 0 p x).toReal) =
          (suppFinset p).inf' (suppFinset_nonempty p)
            (fun x ↦ (q x).toReal * (suppFinset p).card) := by
        refine Finset.inf'_congr _ (suppFinset_escortPMF 0 p) fun x hx ↦ ?_
        rw [suppFinset_escortPMF] at hx
        have hpx : p x ≠ 0 := mem_suppFinset_iff_ne_zero.1 hx
        rw [toReal_escortPMF_apply, escortWeight_def, ite_eq_right (fun h ↦ hpx h),
          Real.rpow_zero, escortPartition_zero, div_div_eq_mul_div, div_one]
      rw [hcongr, inf_mul_const_of_nonneg _ _ _ hcard_pos.le]
    rw [hinf_eq, Real.log_mul hinf_pos.ne' hcard_pos.ne']
    ring
  · by_cases h1 : α = 1
    · subst h1
      rw [pmfRenyiCrossEntropy_one, pmfRenyiEntropyReal_one, pmfShannonEntropyReal_def,
        escortPMF_one, uncondFMeanDiv_def, condFMeanDiv_one, ← Finset.sum_sub_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hpx : p x = 0
      · simp [hpx]
      · have hqx : q x ≠ 0 := hsupp hpx
        have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
        have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
        rw [Real.negMulLog, Real.log_div hq_pos.ne' hp_pos.ne']
        ring
    · rw [pmfRenyiCrossEntropy_of_ne hα_pos.ne' h1, pmfRenyiEntropyReal_def,
        ite_eq_right (fun h ↦ absurd h h1), uncondFMeanDiv_eq_sum_rpow hα_pos h1]
      set Z := escortPartition α p
      have hZ_pos : 0 < Z := escortPartition_pos α p
      set S := ∑ x : X, (p x).toReal * (q x).toReal ^ ((α - 1) / α)
      have hS_pos : 0 < S := sum_toReal_mul_rpow_pos ((α - 1) / α) hsupp
      have hsum_eq :
          (∑ x : X, (escortPMF α p x).toReal ^ (1 / α) * (q x).toReal ^ ((α - 1) / α)) =
            S / Z ^ (1 / α) := by
        rw [div_eq_mul_inv S, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [toReal_escortPMF_apply, escortWeight_of_ne_zero hα_pos.ne',
          Real.div_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg α) hZ_pos.le,
          ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hα_pos.ne', Real.rpow_one,
          div_eq_mul_inv]
        ring
      have hZ_rpow_pos : 0 < Z ^ (1 / α) := Real.rpow_pos_of_pos hZ_pos (1 / α)
      rw [hsum_eq, Real.log_div hS_pos.ne' hZ_rpow_pos.ne', Real.log_rpow hZ_pos]
      have hsub1 : 1 - α ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
      have hsub2 : α - 1 ≠ 0 := sub_ne_zero.2 h1
      field_simp [hα_pos.ne', hsub1, hsub2]
      ring

/-- **Shannon order cross-entropy decomposition at $\alpha = 1$** (Section IV-B, line 450):
when $\mathrm{supp}(P_X) \subseteq \mathrm{supp}(P_{\hat{X}})$,
$$H_1(P_X, P_{\hat{X}}) = H_1(P_X) + D_1(P_X \| P_{\hat{X}}).$$ -/
theorem pmfRenyiCrossEntropy_one_eq_add_pmfRenyiDiv [Fintype X] {p q : PMF X}
    (hsupp : p.support ⊆ q.support) :
    pmfRenyiCrossEntropy 1 p q = pmfRenyiEntropyReal 1 p + pmfRenyiDiv 1 p q := by
  rw [pmfRenyiCrossEntropy_eq_sub_uncondFMeanDiv zero_le_one hsupp, escortPMF_one,
    uncondFMeanDiv_one_eq_neg_pmfRenyiDiv_one hsupp, sub_neg_eq_add]

/-- The $\alpha$-scaled distribution $P_{X_\alpha}$ achieves Rényi entropy in Rényi cross entropy:
$H_\alpha(P_X, P_{X_\alpha}) = H_\alpha(P_X)$ for all $\alpha \ge 0$ (Section II-C, line 290;
Section IV-B, line 448). -/
@[simp]
theorem pmfRenyiCrossEntropy_escortPMF_self [Fintype X] {α : ℝ} (hα : 0 ≤ α) (p : PMF X) :
    pmfRenyiCrossEntropy α p (escortPMF α p) = pmfRenyiEntropyReal α p := by
  rw [pmfRenyiCrossEntropy_eq_sub_uncondFMeanDiv hα (by simp [support_escortPMF]),
    uncondFMeanDiv_self hα, sub_zero]

/-- **Variational minimization of Rényi cross entropy** (Section II-C, line 290; Section IV-B,
line 448): for all $\alpha \ge 0$ and `p q : PMF X` with
$\mathrm{supp}(P_X) \subseteq \mathrm{supp}(P_{\hat{X}})$,
$$H_\alpha(P_X) \le H_\alpha(P_X, P_{\hat{X}}).$$ -/
theorem pmfRenyiEntropyReal_le_pmfRenyiCrossEntropy [Fintype X] {α : ℝ} (hα : 0 ≤ α)
    {p q : PMF X} (hsupp : p.support ⊆ q.support) :
    pmfRenyiEntropyReal α p ≤ pmfRenyiCrossEntropy α p q := by
  rw [pmfRenyiCrossEntropy_eq_sub_uncondFMeanDiv hα hsupp]
  have hle : uncondFMeanDiv α q (escortPMF α p) ≤ 0 :=
    uncondFMeanDiv_le_zero hα (by simpa [support_escortPMF] using hsupp)
  linarith

/-- Expectation upper bound $\sum_x P_X(x) P_{\hat{X}}(x) \le \max_x P_X(x)$ at order
$\alpha = \infty$ (Section II-C, lines 304 and 341). -/
theorem sum_toReal_mul_le_sup_toReal [Fintype X] (p q : PMF X) :
    ∑ x : X, (p x).toReal * (q x).toReal ≤
      Finset.sup' Finset.univ ⟨(suppFinset_nonempty p).choose, Finset.mem_univ _⟩
        (fun x : X ↦ (p x).toReal) := by
  set M := Finset.sup' Finset.univ ⟨(suppFinset_nonempty p).choose, Finset.mem_univ _⟩
    (fun x : X ↦ (p x).toReal)
  calc
    ∑ x : X, (p x).toReal * (q x).toReal ≤ ∑ x : X, M * (q x).toReal :=
      Finset.sum_le_sum fun x hx ↦
        mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun x : X ↦ (p x).toReal) hx) ENNReal.toReal_nonneg
    _ = M * ∑ x : X, (q x).toReal := (Finset.mul_sum _ _ _).symm
    _ = M := by rw [sum_toReal_pmf, mul_one]

/-- Order-$\infty$ cross-entropy lower bound $H_\infty(P_X) \le H_\infty(P_X, P_{\hat{X}})$ whenever
$\sum_x P_X(x) P_{\hat{X}}(x) > 0$. -/
theorem pmfMinEntropyReal_le_pmfRenyiCrossEntropyTop_of_pos [Fintype X] {p q : PMF X}
    (hpos : 0 < ∑ x : X, (p x).toReal * (q x).toReal) :
    pmfMinEntropyReal p ≤ pmfRenyiCrossEntropyTop p q := by
  rw [pmfMinEntropyReal_def, pmfRenyiCrossEntropyTop_def, neg_le_neg_iff]
  exact Real.log_le_log hpos (sum_toReal_mul_le_sup_toReal p q)

/-- Order-$\infty$ cross-entropy lower bound $H_\infty(P_X) \le H_\infty(P_X, P_{\hat{X}})$ when
$\mathrm{supp}(P_X) \subseteq \mathrm{supp}(P_{\hat{X}})$. -/
theorem pmfMinEntropyReal_le_pmfRenyiCrossEntropyTop [Fintype X] {p q : PMF X}
    (hsupp : p.support ⊆ q.support) :
    pmfMinEntropyReal p ≤ pmfRenyiCrossEntropyTop p q := by
  refine pmfMinEntropyReal_le_pmfRenyiCrossEntropyTop_of_pos ?_
  simpa using sum_toReal_mul_rpow_pos 1 hsupp

/-- Attainment of min-entropy $H_\infty(P_X) = \min_{P_{\hat{X}}} H_\infty(P_X, P_{\hat{X}})$ by a
point mass at a mode of $P_X$ (Section II-C, line 304). -/
theorem exists_pmfRenyiCrossEntropyTop_eq_pmfMinEntropyReal [Fintype X] (p : PMF X) :
    ∃ q : PMF X, (0 < ∑ x : X, (p x).toReal * (q x).toReal) ∧
      pmfRenyiCrossEntropyTop p q = pmfMinEntropyReal p := by
  classical
  have hne : (Finset.univ : Finset X).Nonempty :=
    ⟨(suppFinset_nonempty p).choose, Finset.mem_univ _⟩
  obtain ⟨xstar, _, hxstar⟩ := Finset.exists_mem_eq_sup' hne (fun x : X ↦ (p x).toReal)
  refine ⟨PMF.pure xstar, ?_, ?_⟩
  · have hsum : (∑ x : X, (p x).toReal * (PMF.pure xstar x).toReal) = (p xstar).toReal := by
      rw [Finset.sum_eq_single xstar]
      · simp
      · intro x _ hne_x
        simp [PMF.pure_apply, hne_x]
      · intro hnot
        exact absurd (Finset.mem_univ xstar) hnot
    rw [hsum, ← hxstar]
    have hx₀ : (suppFinset_nonempty p).choose ∈ suppFinset p :=
      (suppFinset_nonempty p).choose_spec
    exact (mem_suppFinset_iff.1 hx₀).trans_le
      (Finset.le_sup' (fun x : X ↦ (p x).toReal) (Finset.mem_univ _))
  · rw [pmfRenyiCrossEntropyTop_def, pmfMinEntropyReal_def, hxstar]
    congr 2
    rw [Finset.sum_eq_single xstar]
    · simp
    · intro x _ hne_x
      simp [PMF.pure_apply, hne_x]
    · intro hnot
      exact absurd (Finset.mem_univ xstar) hnot

/-! ### Section IV-B & II-A: Proposition 2, Equation (28) and Optimal Decision $P_{\hat{X}|Y}^*$ -/

/-- At order $\alpha = 1$, the optimal tilted posterior decision `optPosteriorTiltPMF 1 r p` reduces
to `r` when $\mathrm{supp}(r) \subseteq \mathrm{supp}(p)$. -/
@[simp]
theorem optPosteriorTiltPMF_one [Fintype X] {r p : PMF X} (hrp : r.support ⊆ p.support) :
    optPosteriorTiltPMF 1 r p = r := by
  ext x
  have hZ : optPosteriorPartition 1 r p = 1 := by
    rw [optPosteriorPartition_def]
    calc
      ∑ x' : X, optPosteriorWeight 1 r p x' = ∑ x' : X, (r x').toReal := by
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        rw [optPosteriorWeight_eq_mul_rpow zero_lt_one hrp, Real.rpow_one, sub_self,
          Real.rpow_zero, mul_one]
      _ = 1 := sum_toReal_pmf r
  have htr : (optPosteriorTiltPMF 1 r p x).toReal = (r x).toReal := by
    rw [toReal_optPosteriorTiltPMF_apply 1 hrp x, hZ, div_one,
      optPosteriorWeight_eq_mul_rpow zero_lt_one hrp, Real.rpow_one, sub_self, Real.rpow_zero,
      mul_one]
  rw [← ENNReal.ofReal_toReal ((optPosteriorTiltPMF 1 r p).apply_ne_top x), htr,
    ENNReal.ofReal_toReal (r.apply_ne_top x)]

private lemma sum_rpow_ratio_pos [Fintype X] (β : ℝ) {q p r : PMF X}
    (hrp : r.support ⊆ p.support) (hrq : r.support ⊆ q.support) :
    0 < ∑ x : X, (r x).toReal * ((q x).toReal / (p x).toReal) ^ β := by
  rw [← sum_suppFinset_toReal_mul]
  refine Finset.sum_pos (fun x hx ↦ ?_) (suppFinset_nonempty r)
  have hrx : r x ≠ 0 := mem_suppFinset_iff_ne_zero.1 hx
  have hqx_pos : 0 < (q x).toReal := ENNReal.toReal_pos (hrq hrx) (q.apply_ne_top x)
  have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos (hrp hrx) (p.apply_ne_top x)
  exact mul_pos (mem_suppFinset_iff.1 hx) (Real.rpow_pos_of_pos (div_pos hqx_pos hpx_pos) β)

/-- **Proposition 2, Equation (28) (`eq:Decompse2`, Section IV-B, lines 422–423)**:
for all $\alpha \in [0, \infty)$ and `q p r : PMF X` with $\mathrm{supp}(r) \subseteq
\mathrm{supp}(p)$ and $\mathrm{supp}(r) \subseteq \mathrm{supp}(q)$,
$$\tilde{D}_\alpha(Q \| P \mid R) = D_\alpha(R \| P) + \tilde{D}_\alpha(Q \| P_{\hat{X}}^*).$$ -/
theorem condFMeanDiv_eq_pmfRenyiDiv_add_uncondFMeanDiv [Fintype X] {α : ℝ} (hα : 0 ≤ α)
    {q p r : PMF X} (hrp : r.support ⊆ p.support) (hrq : r.support ⊆ q.support) :
    condFMeanDiv α q p r =
      pmfRenyiDiv α r p + uncondFMeanDiv α q (optPosteriorTiltPMF α r p) := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [condFMeanDiv_zero, pmfRenyiDiv_zero, uncondFMeanDiv_def, condFMeanDiv_zero]
    set Z₀ := ∑ x ∈ suppFinset r, (p x).toReal
    have hZ₀_eq : optPosteriorPartition 0 r p = Z₀ := by
      rw [optPosteriorPartition_eq_sum_suppFinset 0 hrp]
      simp [Z₀]
    have hZ₀_pos : 0 < Z₀ := hZ₀_eq ▸ optPosteriorPartition_pos 0 hrp
    have hsupp_opt : suppFinset (optPosteriorTiltPMF 0 r p) = suppFinset r := by
      ext x
      rw [← Finset.mem_coe, ← Finset.mem_coe, coe_suppFinset, coe_suppFinset,
        support_optPosteriorTiltPMF 0 hrp]
    have hinf_pos :
        0 < (suppFinset r).inf' (suppFinset_nonempty r)
          (fun x ↦ (q x).toReal / (p x).toReal) := by
      obtain ⟨x, hx, hmx⟩ := Finset.exists_mem_eq_inf' (suppFinset_nonempty r)
        (fun x ↦ (q x).toReal / (p x).toReal)
      rw [hmx]
      have hrx : r x ≠ 0 := mem_suppFinset_iff_ne_zero.1 hx
      exact div_pos (ENNReal.toReal_pos (hrq hrx) (q.apply_ne_top x))
        (ENNReal.toReal_pos (hrp hrx) (p.apply_ne_top x))
    have hinf_eq :
        (suppFinset (optPosteriorTiltPMF 0 r p)).inf'
          (suppFinset_nonempty (optPosteriorTiltPMF 0 r p))
          (fun x ↦ (q x).toReal / (optPosteriorTiltPMF 0 r p x).toReal) =
        (suppFinset r).inf' (suppFinset_nonempty r)
          (fun x ↦ (q x).toReal / (p x).toReal) * Z₀ := by
      have hcongr :
          (suppFinset (optPosteriorTiltPMF 0 r p)).inf'
            (suppFinset_nonempty (optPosteriorTiltPMF 0 r p))
            (fun x ↦ (q x).toReal / (optPosteriorTiltPMF 0 r p x).toReal) =
          (suppFinset r).inf' (suppFinset_nonempty r)
            (fun x ↦ ((q x).toReal / (p x).toReal) * Z₀) := by
        refine Finset.inf'_congr _ hsupp_opt fun x hx ↦ ?_
        rw [hsupp_opt] at hx
        have hrx : r x ≠ 0 := mem_suppFinset_iff_ne_zero.1 hx
        have hpx : p x ≠ 0 := hrp hrx
        rw [toReal_optPosteriorTiltPMF_apply 0 hrp x, hZ₀_eq, optPosteriorWeight_def,
          ite_eq_right (fun h ↦ not_or.2 ⟨hrx, hpx⟩ h), Real.rpow_zero, sub_zero, Real.rpow_one,
          one_mul, div_div_eq_mul_div, div_mul_eq_mul_div]
      rw [hcongr, inf_mul_const_of_nonneg _ _ _ hZ₀_pos.le]
    rw [hinf_eq, Real.log_mul hinf_pos.ne' hZ₀_pos.ne']
    ring
  · by_cases h1 : α = 1
    · subst h1
      rw [condFMeanDiv_one, pmfRenyiDiv_one, discreteKLDiv_eq_sum, optPosteriorTiltPMF_one hrp,
        uncondFMeanDiv_def, condFMeanDiv_one, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hrx : r x = 0
      · simp [hrx]
      · have hr_pos : 0 < (r x).toReal := ENNReal.toReal_pos hrx (r.apply_ne_top x)
        have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos (hrp hrx) (p.apply_ne_top x)
        have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos (hrq hrx) (q.apply_ne_top x)
        rw [Real.log_div hq_pos.ne' hp_pos.ne', Real.log_div hr_pos.ne' hp_pos.ne',
          Real.log_div hq_pos.ne' hr_pos.ne']
        ring
    · rw [condFMeanDiv_of_ne hα_pos.ne' h1, pmfRenyiDiv_of_ne hα_pos.ne' h1,
        ← optPosteriorPartition_eq_sum_suppFinset α hrp,
        uncondFMeanDiv_eq_sum_rpow hα_pos h1]
      set Z := optPosteriorPartition α r p
      have hZ_pos : 0 < Z := optPosteriorPartition_pos α hrp
      set S := ∑ x : X, (r x).toReal * ((q x).toReal / (p x).toReal) ^ ((α - 1) / α)
      have hS_pos : 0 < S := sum_rpow_ratio_pos ((α - 1) / α) hrp hrq
      have hsum_eq :
          (∑ x : X, (optPosteriorTiltPMF α r p x).toReal ^ (1 / α) *
            (q x).toReal ^ ((α - 1) / α)) = S / Z ^ (1 / α) := by
        rw [div_eq_mul_inv S, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [toReal_optPosteriorTiltPMF_apply α hrp x, optPosteriorWeight_eq_mul_rpow hα_pos hrp]
        by_cases hrx : r x = 0
        · simp [hrx, Real.zero_rpow hα_pos.ne', Real.zero_rpow (inv_ne_zero hα_pos.ne')]
        · have hr_pos : 0 < (r x).toReal := ENNReal.toReal_pos hrx (r.apply_ne_top x)
          have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos (hrp hrx) (p.apply_ne_top x)
          have hq_nn : 0 ≤ (q x).toReal := ENNReal.toReal_nonneg
          rw [Real.div_rpow
            (mul_nonneg (Real.rpow_nonneg hr_pos.le α) (Real.rpow_nonneg hp_pos.le (1 - α)))
            hZ_pos.le,
            Real.mul_rpow (Real.rpow_nonneg hr_pos.le α) (Real.rpow_nonneg hp_pos.le (1 - α)),
            ← Real.rpow_mul hr_pos.le, mul_one_div_cancel hα_pos.ne', Real.rpow_one,
            ← Real.rpow_mul hp_pos.le, Real.div_rpow hq_nn hp_pos.le]
          have hexp : (1 - α) * (1 / α) = -((α - 1) / α) := by ring
          rw [hexp, Real.rpow_neg hp_pos.le, div_eq_mul_inv]
          ring
      have hZ_rpow_pos : 0 < Z ^ (1 / α) := Real.rpow_pos_of_pos hZ_pos (1 / α)
      rw [hsum_eq, Real.log_div hS_pos.ne' hZ_rpow_pos.ne', Real.log_rpow hZ_pos]
      have hsub : α - 1 ≠ 0 := sub_ne_zero.2 h1
      field_simp [hα_pos.ne', hsub]
      ring

/-- **Proposition 2, Equation (28) specialized to the Bayes posterior $P_{X|Y=y}$**
(`eq:Decompse2`, Section IV-B, lines 422–423): for all $\alpha \ge 0$, prior `p : PMF X`, channel
`W : DiscreteChannel X Y`, estimation channel `Q : DiscreteChannel Y X`, and output `y : Y` with
$\mathrm{supp}(P_{X|Y=y}) \subseteq \mathrm{supp}(P_{\hat{X}|Y=y})$,
$$\tilde{D}_\alpha(P_{\hat{X}|Y=y} \| P_X \mid P_{X|Y=y}) =
  D_\alpha(P_{X|Y=y} \| P_X) + \tilde{D}_\alpha(P_{\hat{X}|Y=y} \| P_{\hat{X}|Y=y}^*).$$ -/
theorem condFMeanDiv_posteriorPMF_eq_add [Fintype X] {α : ℝ} (hα : 0 ≤ α)
    (p : PMF X) (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X) (y : Y)
    (hsupp : (posteriorPMF p W y).support ⊆ (Q y).support) :
    condFMeanDiv α (Q y) p (posteriorPMF p W y) =
      pmfRenyiDiv α (posteriorPMF p W y) p +
        uncondFMeanDiv α (Q y) (optDecisionPMF α p W y) := by
  rw [optDecisionPMF_apply]
  exact condFMeanDiv_eq_pmfRenyiDiv_add_uncondFMeanDiv hα
    (support_posteriorPMF_subset p W y) hsupp

/-- The optimal tilted posterior distribution `optPosteriorTiltPMF α r p` achieves the Rényi
divergence $D_\alpha(R \| P)$ in conditional $\tilde{f}$-mean divergence (Section II-A,
eqs. (3)–(4), lines 216–221; Section IV-B, line 452). -/
@[simp]
theorem condFMeanDiv_optPosteriorTiltPMF [Fintype X] {α : ℝ} (hα : 0 ≤ α)
    {r p : PMF X} (hrp : r.support ⊆ p.support) :
    condFMeanDiv α (optPosteriorTiltPMF α r p) p r = pmfRenyiDiv α r p := by
  rw [condFMeanDiv_eq_pmfRenyiDiv_add_uncondFMeanDiv hα hrp
    (by rw [support_optPosteriorTiltPMF α hrp]),
    uncondFMeanDiv_self hα, add_zero]

/-- Variational upper bound $\tilde{D}_\alpha(Q \| P \mid R) \le D_\alpha(R \| P)$ for all
$\alpha \ge 0$ when $\mathrm{supp}(R) \subseteq \mathrm{supp}(P)$ and
$\mathrm{supp}(R) \subseteq \mathrm{supp}(Q)$ (Section II-A, eq. (3), lines 216–218;
Section IV-B, line 452). -/
theorem condFMeanDiv_le_pmfRenyiDiv [Fintype X] {α : ℝ} (hα : 0 ≤ α)
    {q p r : PMF X} (hrp : r.support ⊆ p.support) (hrq : r.support ⊆ q.support) :
    condFMeanDiv α q p r ≤ pmfRenyiDiv α r p := by
  rw [condFMeanDiv_eq_pmfRenyiDiv_add_uncondFMeanDiv hα hrp hrq]
  have hle : uncondFMeanDiv α q (optPosteriorTiltPMF α r p) ≤ 0 :=
    uncondFMeanDiv_le_zero hα (by simpa [support_optPosteriorTiltPMF α hrp] using hrq)
  linarith

/-- **Equation (3) & (4) (`eq:RenyiLeakge`, `eq:OptDes`, Section II-A, lines 216–222)**:
the optimal adversary decision $P_{\hat{X}|Y}^*$ attains $D_\alpha(P_{X|Y=y} \| P_X)$ at every
output realization $y \in Y$ and order $\alpha \ge 0$. -/
theorem condFMeanDiv_optDecisionPMF [Fintype X] {α : ℝ} (hα : 0 ≤ α)
    (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    condFMeanDiv α (optDecisionPMF α p W y) p (posteriorPMF p W y) =
      pmfRenyiDiv α (posteriorPMF p W y) p := by
  rw [optDecisionPMF_apply]
  exact condFMeanDiv_optPosteriorTiltPMF hα (support_posteriorPMF_subset p W y)

/-- **Equation (3) (`eq:RenyiLeakge`, Section II-A, lines 216–218)**: for any adversary estimation
decision $P_{\hat{X}|Y=y}$ with $\mathrm{supp}(P_{X|Y=y}) \subseteq \mathrm{supp}(P_{\hat{X}|Y=y})$,
$$\tilde{D}_\alpha(P_{\hat{X}|Y=y} \| P_X \mid P_{X|Y=y}) \le D_\alpha(P_{X|Y=y} \| P_X).$$ -/
theorem condFMeanDiv_posteriorPMF_le [Fintype X] {α : ℝ} (hα : 0 ≤ α)
    (p : PMF X) (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X) (y : Y)
    (hsupp : (posteriorPMF p W y).support ⊆ (Q y).support) :
    condFMeanDiv α (Q y) p (posteriorPMF p W y) ≤
      pmfRenyiDiv α (posteriorPMF p W y) p :=
  condFMeanDiv_le_pmfRenyiDiv hα (support_posteriorPMF_subset p W y) hsupp

/-- Order-$\infty$ variational upper bound $\tilde{D}_\infty(Q \| P \mid R) \le D_\infty(R \| P)$
whenever $\mathrm{supp}(R) \subseteq \mathrm{supp}(P)$ (Section II-A, lines 208 and 217). -/
theorem condFMeanDivTop_le_pmfMaxDiv [Fintype X] {q p r : PMF X}
    (hrp : r.support ⊆ p.support) :
    condFMeanDivTop q p r ≤ pmfMaxDiv r p := by
  rw [condFMeanDivTop_def, pmfMaxDiv_def]
  set M := (suppFinset r).sup' (suppFinset_nonempty r)
    (fun x ↦ (r x).toReal / (p x).toReal)
  have hM1 : 1 ≤ M := one_le_sup_div_suppFinset hrp
  have hsum_le : ∑ x : X, (r x).toReal * ((q x).toReal / (p x).toReal) ≤ M := by
    rw [← sum_suppFinset_toReal_mul]
    calc
      ∑ x ∈ suppFinset r, (r x).toReal * ((q x).toReal / (p x).toReal)
          = ∑ x ∈ suppFinset r, ((r x).toReal / (p x).toReal) * (q x).toReal := by
            refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ ≤ ∑ x ∈ suppFinset r, M * (q x).toReal :=
        Finset.sum_le_sum fun x hx ↦
          mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun x ↦ (r x).toReal / (p x).toReal) hx)
            ENNReal.toReal_nonneg
      _ = M * ∑ x ∈ suppFinset r, (q x).toReal := (Finset.mul_sum _ _ _).symm
      _ ≤ M * ∑ x : X, (q x).toReal :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg)
          (zero_le_one.trans hM1)
      _ = M := by rw [sum_toReal_pmf, mul_one]
  by_cases hsum0 : ∑ x : X, (r x).toReal * ((q x).toReal / (p x).toReal) = 0
  · rw [hsum0, Real.log_zero]
    exact Real.log_nonneg hM1
  · have hsum_nn : 0 ≤ ∑ x : X, (r x).toReal * ((q x).toReal / (p x).toReal) :=
      Finset.sum_nonneg fun x _ ↦
        mul_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    exact Real.log_le_log (lt_of_le_of_ne hsum_nn (Ne.symm hsum0)) hsum_le

/-- Order-$\infty$ attainment $\max_Q \tilde{D}_\infty(Q \| P \mid R) = D_\infty(R \| P)$ by a
point mass at an outcome $x^* \in \mathrm{supp}(R)$ maximizing $R(x)/P(x)$, whenever
$\mathrm{supp}(R) \subseteq \mathrm{supp}(P)$ (Section II-A, lines 208 and 217). -/
theorem exists_condFMeanDivTop_eq_pmfMaxDiv [Fintype X] {r p : PMF X}
    (hrp : r.support ⊆ p.support) :
    ∃ q : PMF X, condFMeanDivTop q p r = pmfMaxDiv r p := by
  classical
  obtain ⟨xstar, hxstar_mem, hxstar⟩ := Finset.exists_mem_eq_sup' (suppFinset_nonempty r)
    (fun x ↦ (r x).toReal / (p x).toReal)
  have hr_pos : 0 < (r xstar).toReal := mem_suppFinset_iff.1 hxstar_mem
  have hp_pos : 0 < (p xstar).toReal :=
    ENNReal.toReal_pos (hrp (mem_suppFinset_iff_ne_zero.1 hxstar_mem)) (p.apply_ne_top xstar)
  refine ⟨PMF.pure xstar, le_antisymm (condFMeanDivTop_le_pmfMaxDiv hrp) ?_⟩
  rw [condFMeanDivTop_def, pmfMaxDiv_def, hxstar]
  refine Real.log_le_log (div_pos hr_pos hp_pos) ?_
  rw [Finset.sum_eq_single xstar]
  · simp [div_eq_mul_inv]
  · intro x _ hne_x
    simp [PMF.pure_apply, hne_x]
  · intro hnot
    exact absurd (Finset.mem_univ xstar) hnot

/-! ### Section II-B: Maximal Leakage by Sibson Mutual Information (Equations (5)–(8)) -/

private lemma compProd_ofPMF_eq_toMeasure_channelJointPMF [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (p : PMF X) (W : DiscreteChannel X Y) :
    p.toMeasure ⊗ₘ Kernel.ofPMF W = (channelJointPMF p W).toMeasure := by
  classical
  cases nonempty_fintype X
  refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
  rw [← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton y),
    ← lintegral_indicator (measurableSet_singleton x), lintegral_fintype,
    Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx])
      (fun hx ↦ absurd (Finset.mem_univ x) hx),
    Set.indicator_of_mem (Set.mem_singleton x), Kernel.ofPMF_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    Set.singleton_prod_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x, y)),
    channelJointPMF_apply, mul_comm]

private lemma toMeasure_prod_pmf [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) (q : PMF Y) :
    p.toMeasure.prod q.toMeasure = (p.prod q).toMeasure := by
  refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    Set.singleton_prod_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x, y)), PMF.prod_apply]

private lemma pmfRenyiDiv_one_channelJointPMF [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    pmfRenyiDiv 1 (channelJointPMF p W) (p.prod (channelOutputPMF p W)) =
      pmfSibsonMutualInfo 1 p W := by
  rw [pmfRenyiDiv_one, discreteKLDiv_eq_sum, Fintype.sum_prod_type, Finset.sum_comm,
    pmfSibsonMutualInfo_one]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [pmfRenyiDiv_one, discreteKLDiv_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_assoc, mul_toReal_posteriorPMF_apply, channelJointPMF_apply, ENNReal.toReal_mul]
  by_cases hxy : p x * W x y = 0
  · have htr : (p x).toReal * (W x y).toReal = 0 := by
      rw [← ENNReal.toReal_mul, hxy, ENNReal.toReal_zero]
    simp [htr]
  · have hpx : p x ≠ 0 := left_ne_zero_of_mul hxy
    have hy : channelOutputPMF p W y ≠ 0 := fun hy0 ↦ by
      rw [channelOutputPMF_apply_fintype, Finset.sum_eq_zero_iff] at hy0
      exact hxy (hy0 x (Finset.mem_univ x))
    have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
    have hpy_pos : 0 < (channelOutputPMF p W y).toReal :=
      ENNReal.toReal_pos hy ((channelOutputPMF p W).apply_ne_top y)
    rw [PMF.prod_apply, ENNReal.toReal_mul, toReal_posteriorPMF_apply_of_ne_zero hy]
    congr 2
    field_simp [hpx_pos.ne', hpy_pos.ne']

private lemma hellingerIntegral_zero_compProd_prod [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (p : PMF X) (W : DiscreteChannel X Y) (Q : Measure Y)
    [IsProbabilityMeasure Q] :
    hellingerIntegral 0 (p.toMeasure ⊗ₘ Kernel.ofPMF W) (p.toMeasure.prod Q) =
      ∑ y : Y, Q {y} *
        (if channelOutputPMF p W y = 0 then 0
          else ∑ x ∈ suppFinset (posteriorPMF p W y), p x) := by
  classical
  rw [hellingerIntegral_zero_fintype, compProd_ofPMF_eq_toMeasure_channelJointPMF,
    Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hterm :
      (∑ x : X, if 0 < (channelJointPMF p W).toMeasure {(x, y)} then
        (p.toMeasure.prod Q) {(x, y)} else 0) =
      Q {y} * ∑ x : X, (if 0 < p x * W x y then p x else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x, y)),
      channelJointPMF_apply, ← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
    split_ifs <;> simp [mul_comm]
  rw [hterm]
  congr 1
  split_ifs with hy
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hsum0 : ∑ x' : X, p x' * W x' y = 0 := by
      simpa [channelOutputPMF_apply_fintype] using hy
    have h0 : p x * W x y = 0 := (Finset.sum_eq_zero_iff.1 hsum0) x (Finset.mem_univ x)
    simp [h0]
  · rw [suppFinset_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hiff : 0 < p x * W x y ↔ 0 < (posteriorPMF p W y x).toReal := by
      rw [← mem_suppFinset_iff, mem_suppFinset_iff_ne_zero, posteriorPMF_apply_of_ne_zero hy,
        pos_iff_ne_zero, div_eq_mul_inv]
      exact ⟨fun hne ↦
          mul_ne_zero hne (ENNReal.inv_ne_zero.2 ((channelOutputPMF p W).apply_ne_top y)),
        fun hne h0 ↦ hne (by simp [h0])⟩
    by_cases hx : 0 < p x * W x y
    · simp [hx, hiff.1 hx]
    · simp [hx, mt hiff.2 hx]

private lemma sum_suppFinset_posterior_eq_ofReal_exp [Fintype X]
    (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    ∑ x ∈ suppFinset (posteriorPMF p W y), p x =
      ENNReal.ofReal (Real.exp (-pmfRenyiDiv 0 (posteriorPMF p W y) p)) := by
  have hpos : 0 < ∑ x ∈ suppFinset (posteriorPMF p W y), (p x).toReal := by
    simpa using sum_rpow_suppFinset_pos 0 (support_posteriorPMF_subset p W y)
  rw [pmfRenyiDiv_zero, neg_neg, Real.exp_log hpos,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact (ENNReal.ofReal_toReal (p.apply_ne_top x)).symm

/-- Bridge between `pmfSibsonPartition` and `InformationTheory.sibsonPartition` on
`p.toMeasure` and `Kernel.ofPMF W`. -/
theorem pmfSibsonPartition_eq_sibsonPartition [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (α : ℝ) (p : PMF X) (W : DiscreteChannel X Y) :
    pmfSibsonPartition α p W = sibsonPartition α p.toMeasure (Kernel.ofPMF W) := by
  rw [pmfSibsonPartition_def, sibsonPartition_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), Kernel.ofPMF_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]

/-- Bridge between `pmfSibsonMutualInfo` and `InformationTheory.sibsonMutualInfo` on
`p.toMeasure` and `Kernel.ofPMF W` for $\alpha \in (0, 1) \cup (1, \infty)$. -/
theorem sibsonMutualInfo_toMeasure_eq [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (p : PMF X) (W : DiscreteChannel X Y) :
    sibsonMutualInfo (ENNReal.ofReal α) p.toMeasure (Kernel.ofPMF W) =
      ENNReal.ofReal (pmfSibsonMutualInfo α p W) := by
  rw [sibsonMutualInfo_ofReal_eq p.toMeasure (Kernel.ofPMF W) hα₀ hα₁,
    pmfSibsonMutualInfo_of_ne hα₀.ne' hα₁, pmfSibsonPartition_eq_sibsonPartition]

/-- Unified bridge between `pmfSibsonMutualInfo` and `InformationTheory.sibsonMutualInfo` on
`p.toMeasure` and `Kernel.ofPMF W` for all $\alpha \ge 0$. -/
theorem sibsonMutualInfo_toMeasure_eq_of_nonneg [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {α : ℝ} (hα : 0 ≤ α)
    (p : PMF X) (W : DiscreteChannel X Y) :
    sibsonMutualInfo (ENNReal.ofReal α) p.toMeasure (Kernel.ofPMF W) =
      ENNReal.ofReal (pmfSibsonMutualInfo α p W) := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [ENNReal.ofReal_zero]
    refine le_antisymm ?_ ?_
    · obtain ⟨y₀, hy₀, hy₀_eq⟩ := Finset.exists_mem_eq_inf'
        (suppFinset_nonempty (channelOutputPMF p W))
        (fun y ↦ pmfRenyiDiv 0 (posteriorPMF p W y) p)
      have hy₀_ne : channelOutputPMF p W y₀ ≠ 0 := mem_suppFinset_iff_ne_zero.1 hy₀
      have hle := sibsonMutualInfo_le_of_isProbabilityMeasure 0 p.toMeasure (Kernel.ofPMF W)
        (Measure.dirac y₀)
      refine hle.trans_eq ?_
      rw [renyiDiv_zero, hellingerIntegral_zero_compProd_prod]
      have hsum_dirac :
          (∑ y : Y, (Measure.dirac y₀) {y} *
            (if channelOutputPMF p W y = 0 then 0
              else ∑ x ∈ suppFinset (posteriorPMF p W y), p x)) =
            ∑ x ∈ suppFinset (posteriorPMF p W y₀), p x := by
        rw [Finset.sum_eq_single y₀]
        · rw [Measure.dirac_apply' y₀ (measurableSet_singleton y₀),
            Set.indicator_of_mem (Set.mem_singleton y₀), Pi.one_apply, one_mul]
          split_ifs with hy
          · exact absurd hy hy₀_ne
          · rfl
        · intro y _ hne
          rw [Measure.dirac_apply' y₀ (measurableSet_singleton y),
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hne.symm), zero_mul]
        · intro hnot
          exact absurd (Finset.mem_univ y₀) hnot
      rw [hsum_dirac, sum_suppFinset_posterior_eq_ofReal_exp,
        ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_neg, neg_neg,
        EReal.real_coe_toENNReal, ← hy₀_eq, pmfSibsonMutualInfo_zero]
    · rw [sibsonMutualInfo_def]
      refine le_sInf ?_
      rintro _ ⟨Q, hQ, rfl⟩
      have : IsProbabilityMeasure Q := hQ
      dsimp only
      have hH_le :
          hellingerIntegral 0 (p.toMeasure ⊗ₘ Kernel.ofPMF W) (p.toMeasure.prod Q) ≤
            ENNReal.ofReal (Real.exp (-pmfSibsonMutualInfo 0 p W)) := by
        rw [hellingerIntegral_zero_compProd_prod]
        calc
          ∑ y : Y, Q {y} *
              (if channelOutputPMF p W y = 0 then 0
                else ∑ x ∈ suppFinset (posteriorPMF p W y), p x)
              ≤ ∑ y : Y, Q {y} * ENNReal.ofReal (Real.exp (-pmfSibsonMutualInfo 0 p W)) := by
                refine Finset.sum_le_sum fun y _ ↦ ?_
                refine mul_le_mul_of_nonneg_left ?_ zero_le
                split_ifs with hy
                · exact zero_le
                · rw [sum_suppFinset_posterior_eq_ofReal_exp]
                  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
                  rw [pmfSibsonMutualInfo_zero]
                  exact Finset.inf'_le (fun y' ↦ pmfRenyiDiv 0 (posteriorPMF p W y') p)
                    (mem_suppFinset_iff_ne_zero.2 hy)
          _ = (∑ y : Y, Q {y}) * ENNReal.ofReal (Real.exp (-pmfSibsonMutualInfo 0 p W)) :=
              (Finset.sum_mul _ _ _).symm
          _ = ENNReal.ofReal (Real.exp (-pmfSibsonMutualInfo 0 p W)) := by
              rw [sum_measure_singleton, Finset.coe_univ, measure_univ, one_mul]
      have hlog_le :
          ENNReal.log (hellingerIntegral 0 (p.toMeasure ⊗ₘ Kernel.ofPMF W) (p.toMeasure.prod Q)) ≤
            ((-pmfSibsonMutualInfo 0 p W : ℝ) : EReal) := by
        calc
          ENNReal.log (hellingerIntegral 0 (p.toMeasure ⊗ₘ Kernel.ofPMF W) (p.toMeasure.prod Q))
              ≤ ENNReal.log (ENNReal.ofReal (Real.exp (-pmfSibsonMutualInfo 0 p W))) :=
                ENNReal.log_monotone hH_le
          _ = ((-pmfSibsonMutualInfo 0 p W : ℝ) : EReal) := by
                rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
      have hneg_le :
          ((pmfSibsonMutualInfo 0 p W : ℝ) : EReal) ≤
            -ENNReal.log
              (hellingerIntegral 0 (p.toMeasure ⊗ₘ Kernel.ofPMF W) (p.toMeasure.prod Q)) := by
        have h := EReal.neg_le_neg_iff.2 hlog_le
        rwa [← EReal.coe_neg, neg_neg] at h
      rw [renyiDiv_zero]
      exact (EReal.real_coe_toENNReal (pmfSibsonMutualInfo 0 p W)).symm.trans_le
        (EReal.toENNReal_le_toENNReal hneg_le)
  · by_cases h1 : α = 1
    · subst h1
      rw [ENNReal.ofReal_one, sibsonMutualInfo_one_eq_klDiv]
      have hcomp : Kernel.ofPMF W ∘ₘ p.toMeasure = (channelOutputPMF p W).toMeasure := by
        rw [channelOutputPMF_def, PMF.toMeasure_bind]
      have hsupp : (channelJointPMF p W).support ⊆ (p.prod (channelOutputPMF p W)).support := by
        rintro ⟨x, y⟩ hxy
        rw [PMF.mem_support_iff, channelJointPMF_apply] at hxy
        rw [PMF.mem_support_iff, PMF.prod_apply]
        have hpx : p x ≠ 0 := left_ne_zero_of_mul hxy
        have hpy : channelOutputPMF p W y ≠ 0 := fun hy0 ↦ by
          rw [channelOutputPMF_apply_fintype, Finset.sum_eq_zero_iff] at hy0
          exact hxy (hy0 x (Finset.mem_univ x))
        exact mul_ne_zero hpx hpy
      rw [compProd_ofPMF_eq_toMeasure_channelJointPMF, hcomp, toMeasure_prod_pmf, ← renyiDiv_one,
        ← ENNReal.ofReal_one, renyiDiv_toMeasure_eq_of_nonneg zero_le_one hsupp,
        pmfRenyiDiv_one_channelJointPMF]
    · exact sibsonMutualInfo_toMeasure_eq hα_pos h1 p W

/-- **Equation (5) partition identity (`eq:SibsonRenyiDiv`, Section II-B, line 242)**:
for $\alpha > 0$ with $\alpha \ne 1$,
$$\mathbb{E}_{P_Y}\left[\exp\left(\frac{\alpha - 1}{\alpha} D_\alpha(P_{X|Y=y} \| P_X)\right)\right]
  = \sum_{y \in \mathcal{Y}} \left(\sum_{x \in \mathcal{X}} P_X(x)
    P_{Y|X}^\alpha(y|x)\right)^{1/\alpha}.$$ -/
theorem expect_exp_pmfRenyiDiv_posteriorPMF_eq_pmfSibsonPartition [Fintype X] [Fintype Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (p : PMF X) (W : DiscreteChannel X Y) :
    pmfExpect (channelOutputPMF p W)
      (fun y ↦ Real.exp (((α - 1) / α) * pmfRenyiDiv α (posteriorPMF p W y) p)) =
      pmfSibsonPartition α p W := by
  rw [pmfExpect_def, pmfSibsonPartition_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : channelOutputPMF p W y = 0
  · have hsum0 : ∑ x : X, p x * W x y = 0 := by
      simpa [channelOutputPMF_apply_fintype] using hy
    have hinner0 : ∑ x : X, (p x).toReal * (W x y).toReal ^ α = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hterm0 : p x * W x y = 0 := (Finset.sum_eq_zero_iff.1 hsum0) x (Finset.mem_univ x)
      rcases mul_eq_zero.1 hterm0 with hpx | hWxy
      · simp [hpx]
      · simp [hWxy, Real.zero_rpow hα₀.ne']
    simp [hy, hinner0, Real.zero_rpow (inv_ne_zero hα₀.ne')]
  · have hy_pos : 0 < (channelOutputPMF p W y).toReal :=
      ENNReal.toReal_pos hy (PMF.apply_ne_top _ y)
    rw [pmfRenyiDiv_of_pos hα₀ hα₁]
    set Sy := ∑ x : X, (posteriorPMF p W y x).toReal ^ α * (p x).toReal ^ (1 - α)
    have hSy_pos : 0 < Sy := by
      have hpos := sum_rpow_suppFinset_pos α (support_posteriorPMF_subset p W y)
      refine hpos.trans_le (Finset.sum_le_univ_sum_of_nonneg fun x ↦ ?_)
      exact mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)
        (Real.rpow_nonneg ENNReal.toReal_nonneg (1 - α))
    have hexp_eq :
        Real.exp (((α - 1) / α) * ((α - 1)⁻¹ * Real.log Sy)) = Sy ^ α⁻¹ := by
      have hcoef : ((α - 1) / α) * ((α - 1)⁻¹ * Real.log Sy) = Real.log Sy * α⁻¹ := by
        field_simp [hα₀.ne', sub_ne_zero.2 hα₁]
      rw [hcoef, ← Real.rpow_def_of_pos hSy_pos]
    rw [hexp_eq]
    have hpy_rpow : (channelOutputPMF p W y).toReal =
        ((channelOutputPMF p W y).toReal ^ α) ^ α⁻¹ := by
      rw [← Real.rpow_mul hy_pos.le, mul_inv_cancel₀ hα₀.ne', Real.rpow_one]
    nth_rw 1 [hpy_rpow]
    rw [← Real.mul_rpow (Real.rpow_nonneg hy_pos.le α) hSy_pos.le]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, ← Real.mul_rpow hy_pos.le ENNReal.toReal_nonneg,
      mul_toReal_posteriorPMF_apply]
    by_cases hpx : p x = 0
    · simp [hpx, Real.zero_rpow hα₀.ne']
    · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
      rw [Real.mul_rpow hp_pos.le ENNReal.toReal_nonneg]
      calc
        (p x).toReal ^ α * (W x y).toReal ^ α * (p x).toReal ^ (1 - α) =
          ((p x).toReal ^ α * (p x).toReal ^ (1 - α)) * (W x y).toReal ^ α := by ring
        _ = (p x).toReal * (W x y).toReal ^ α := by
          rw [← Real.rpow_add hp_pos, add_sub_cancel, Real.rpow_one]

/-- **Equation (5) (`eq:SibsonRenyiDiv`, Section II-B, line 242)**:
for $\alpha > 0$ with $\alpha \ne 1$, Sibson mutual information is the $\tilde{f}$-mean of
posterior Rényi divergence:
$$I_\alpha^{\mathrm{S}}(P_X, P_{Y|X}) =
  \frac{\alpha}{\alpha - 1} \log \mathbb{E}_{P_Y}\left[\exp\left(\frac{\alpha - 1}{\alpha}
    D_\alpha(P_{X|Y=y} \| P_X)\right)\right].$$ -/
theorem pmfSibsonMutualInfo_eq_fMean_pmfRenyiDiv [Fintype X] [Fintype Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (p : PMF X) (W : DiscreteChannel X Y) :
    pmfSibsonMutualInfo α p W =
      (α / (α - 1)) * Real.log (pmfExpect (channelOutputPMF p W)
        (fun y ↦ Real.exp (((α - 1) / α) * pmfRenyiDiv α (posteriorPMF p W y) p))) := by
  rw [pmfSibsonMutualInfo_of_ne hα₀.ne' hα₁,
    expect_exp_pmfRenyiDiv_posteriorPMF_eq_pmfSibsonPartition hα₀ hα₁]

/-- Inner expectation identity linking eq. (7) (`eq:GainSibsonFMean`) and eq. (8) (`eq:MaxErrExp`,
Section II-B, lines 256–259): for $\alpha > 0$ with $\alpha \ne 1$,
$$\mathbb{E}_{P_Y}\left[\exp\left(\frac{\alpha - 1}{\alpha}
  \tilde{D}_\alpha(P_{\hat{X}|Y=y} \| P_X \mid P_{X|Y=y})\right)\right] =
  \sum_{x, y} P_{Y|X}(y|x) P_X(x)
    \left(\frac{P_{\hat{X}|Y}(x|y)}{P_X(x)}\right)^{(\alpha-1)/\alpha}.$$ -/
theorem expect_exp_condFMeanDiv_posteriorPMF_eq_sum [Fintype X] [Fintype Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (p : PMF X) (W : DiscreteChannel X Y)
    (Q : DiscreteChannel Y X)
    (hsupp : ∀ y ∈ suppFinset (channelOutputPMF p W),
      (posteriorPMF p W y).support ⊆ (Q y).support) :
    pmfExpect (channelOutputPMF p W)
      (fun y ↦ Real.exp (((α - 1) / α) * condFMeanDiv α (Q y) p (posteriorPMF p W y))) =
      ∑ x : X, ∑ y : Y,
        (W x y).toReal * (p x).toReal * ((Q y x).toReal / (p x).toReal) ^ ((α - 1) / α) := by
  rw [pmfExpect_def, ← sum_suppFinset_toReal_mul, Finset.sum_comm (s := Finset.univ)]
  have hsub :
      (∑ y ∈ suppFinset (channelOutputPMF p W), (channelOutputPMF p W y).toReal *
        Real.exp (((α - 1) / α) * condFMeanDiv α (Q y) p (posteriorPMF p W y))) =
      ∑ y ∈ suppFinset (channelOutputPMF p W), ∑ x : X,
        (W x y).toReal * (p x).toReal * ((Q y x).toReal / (p x).toReal) ^ ((α - 1) / α) := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [condFMeanDiv_of_ne hα₀.ne' hα₁]
    set Ty := ∑ x : X, (posteriorPMF p W y x).toReal *
      ((Q y x).toReal / (p x).toReal) ^ ((α - 1) / α)
    have hTy_pos : 0 < Ty :=
      sum_rpow_ratio_pos ((α - 1) / α) (support_posteriorPMF_subset p W y) (hsupp y hy)
    have hcancel : ((α - 1) / α) * ((α / (α - 1)) * Real.log Ty) = Real.log Ty := by
      field_simp [hα₀.ne', sub_ne_zero.2 hα₁]
    rw [hcancel, Real.exp_log hTy_pos, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, mul_toReal_posteriorPMF_apply]
    ring
  rw [hsub]
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
  rw [mem_suppFinset_iff_ne_zero, not_not] at hy
  have hsum0 : ∑ x : X, p x * W x y = 0 := by
    simpa [channelOutputPMF_apply_fintype] using hy
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hterm0 : p x * W x y = 0 := (Finset.sum_eq_zero_iff.1 hsum0) x (Finset.mem_univ x)
  have htr0 : (W x y).toReal * (p x).toReal = 0 := by
    rw [mul_comm, ← ENNReal.toReal_mul, hterm0, ENNReal.toReal_zero]
  simp [htr0]

/-- **Equations (7)–(8) (`eq:GainSibsonFMean`, `eq:MaxErrExp`, Section II-B, lines 256–259)**:
for $\alpha > 0$ with $\alpha \ne 1$, the joint $XY$-elementary $\tilde{f}$-mean divergence equals
the $P_Y$-averaged $\tilde{f}$-mean of conditional $\tilde{f}$-mean divergences. -/
theorem jointFMeanDiv_eq_fMean_condFMeanDiv [Fintype X] [Fintype Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (p : PMF X) (W : DiscreteChannel X Y)
    (Q : DiscreteChannel Y X)
    (hsupp : ∀ y ∈ suppFinset (channelOutputPMF p W),
      (posteriorPMF p W y).support ⊆ (Q y).support) :
    jointFMeanDiv α p W Q =
      (α / (α - 1)) * Real.log (pmfExpect (channelOutputPMF p W)
        (fun y ↦ Real.exp (((α - 1) / α) * condFMeanDiv α (Q y) p (posteriorPMF p W y)))) := by
  rw [jointFMeanDiv_of_ne hα₀.ne' hα₁,
    expect_exp_condFMeanDiv_posteriorPMF_eq_sum hα₀ hα₁ p W Q hsupp]

/-- **Attainment of Sibson mutual information in Equations (6)–(8)** (`eq:ITWmissing`,
`eq:GainSibsonFMean`, `eq:MaxErrExp`, Section II-B, lines 245–260): across all orders
$\alpha \in [0, \infty)$, the optimal adversary decision channel $P_{\hat{X}|Y}^*$ achieves
$I_\alpha^{\mathrm{S}}(P_X, P_{Y|X})$. -/
@[simp]
theorem jointFMeanDiv_optDecisionPMF [Fintype X] [Fintype Y] {α : ℝ} (hα : 0 ≤ α)
    (p : PMF X) (W : DiscreteChannel X Y) :
    jointFMeanDiv α p W (optDecisionPMF α p W) = pmfSibsonMutualInfo α p W := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp only [jointFMeanDiv_def, ↓reduceIte, pmfSibsonMutualInfo_zero]
    refine Finset.inf'_congr _ rfl fun y _ ↦ ?_
    exact condFMeanDiv_optDecisionPMF le_rfl p W y
  · by_cases h1 : α = 1
    · subst h1
      simp only [jointFMeanDiv_def, one_ne_zero, ↓reduceIte, pmfSibsonMutualInfo_one]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [condFMeanDiv_optDecisionPMF zero_le_one p W y]
    · rw [jointFMeanDiv_eq_fMean_condFMeanDiv hα_pos h1 p W (optDecisionPMF α p W)
        (fun y _ ↦ by rw [support_optDecisionPMF]),
        pmfSibsonMutualInfo_eq_fMean_pmfRenyiDiv hα_pos h1]
      congr 2
      rw [pmfExpect_def, pmfExpect_def]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [condFMeanDiv_optDecisionPMF hα p W y]

/-- **Equation (6) for $\alpha \in (0, 1)$ (`eq:ITWmissing`, Section II-B, lines 248–249)**:
when $0 < \alpha < 1$, the inner log-expectation
$\log \mathbb{E}_{P_Y}[\exp(\frac{\alpha-1}{\alpha} \tilde{D}_\alpha(P_{\hat{X}|Y=y} \| P_X \mid
P_{X|Y=y}))]$ is **minimized** at $P_{\hat{X}|Y} = P_{\hat{X}|Y}^*$. -/
theorem log_expect_exp_condFMeanDiv_optDecisionPMF_le_of_lt_one [Fintype X] [Fintype Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (p : PMF X) (W : DiscreteChannel X Y)
    (Q : DiscreteChannel Y X)
    (hsupp : ∀ y ∈ suppFinset (channelOutputPMF p W),
      (posteriorPMF p W y).support ⊆ (Q y).support) :
    Real.log (pmfExpect (channelOutputPMF p W)
      (fun y ↦ Real.exp (((α - 1) / α) *
        condFMeanDiv α (optDecisionPMF α p W y) p (posteriorPMF p W y)))) ≤
      Real.log (pmfExpect (channelOutputPMF p W)
        (fun y ↦ Real.exp (((α - 1) / α) *
          condFMeanDiv α (Q y) p (posteriorPMF p W y)))) := by
  refine Real.log_le_log
    (pmfExpect_pos (channelOutputPMF p W) fun y _ ↦ Real.exp_pos _)
    (pmfExpect_mono (channelOutputPMF p W) fun y hy ↦ Real.exp_le_exp.2 ?_)
  have hle : condFMeanDiv α (Q y) p (posteriorPMF p W y) ≤
      condFMeanDiv α (optDecisionPMF α p W y) p (posteriorPMF p W y) := by
    rw [condFMeanDiv_optDecisionPMF hα₀.le]
    exact condFMeanDiv_posteriorPMF_le hα₀.le p W Q y (hsupp y hy)
  have hcoef : (α - 1) / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hα₁.le) hα₀.le
  exact mul_le_mul_of_nonpos_left hle hcoef

/-- **Equation (6) for $\alpha \in (1, \infty)$ (`eq:ITWmissing`, Section II-B, lines 251–252)**:
when $1 < \alpha$, the inner log-expectation
$\log \mathbb{E}_{P_Y}[\exp(\frac{\alpha-1}{\alpha} \tilde{D}_\alpha(P_{\hat{X}|Y=y} \| P_X \mid
P_{X|Y=y}))]$ is **maximized** at $P_{\hat{X}|Y} = P_{\hat{X}|Y}^*$. -/
theorem log_expect_exp_condFMeanDiv_le_optDecisionPMF_of_one_lt [Fintype X] [Fintype Y]
    {α : ℝ} (hα₁ : 1 < α) (p : PMF X) (W : DiscreteChannel X Y)
    (Q : DiscreteChannel Y X)
    (hsupp : ∀ y ∈ suppFinset (channelOutputPMF p W),
      (posteriorPMF p W y).support ⊆ (Q y).support) :
    Real.log (pmfExpect (channelOutputPMF p W)
      (fun y ↦ Real.exp (((α - 1) / α) *
        condFMeanDiv α (Q y) p (posteriorPMF p W y)))) ≤
      Real.log (pmfExpect (channelOutputPMF p W)
        (fun y ↦ Real.exp (((α - 1) / α) *
          condFMeanDiv α (optDecisionPMF α p W y) p (posteriorPMF p W y)))) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα₁
  refine Real.log_le_log
    (pmfExpect_pos (channelOutputPMF p W) fun y _ ↦ Real.exp_pos _)
    (pmfExpect_mono (channelOutputPMF p W) fun y hy ↦ Real.exp_le_exp.2 ?_)
  have hle : condFMeanDiv α (Q y) p (posteriorPMF p W y) ≤
      condFMeanDiv α (optDecisionPMF α p W y) p (posteriorPMF p W y) := by
    rw [condFMeanDiv_optDecisionPMF hα₀.le]
    exact condFMeanDiv_posteriorPMF_le hα₀.le p W Q y (hsupp y hy)
  have hcoef : 0 ≤ (α - 1) / α := div_nonneg (sub_nonneg.2 hα₁.le) hα₀.le
  exact mul_le_mul_of_nonneg_left hle hcoef

/-- **Equations (6)–(8) variational upper bound (`eq:ITWmissing`, `eq:GainSibsonFMean`,
`eq:MaxErrExp`, Section II-B, lines 245–260)**: for all $\alpha \in [0, \infty)$ and any adversary
estimation channel `Q : DiscreteChannel Y X` with $\mathrm{supp}(P_{X|Y=y}) \subseteq
\mathrm{supp}(P_{\hat{X}|Y=y})$ for all $y \in \mathrm{supp}(P_Y)$,
$$\tilde{D}_\alpha(P_{\hat{X}|Y=y} \| P_X \mid P_{Y|X} \otimes P_X) \le
  I_\alpha^{\mathrm{S}}(P_X, P_{Y|X}).$$ -/
theorem jointFMeanDiv_le_pmfSibsonMutualInfo [Fintype X] [Fintype Y] {α : ℝ} (hα : 0 ≤ α)
    (p : PMF X) (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X)
    (hsupp : ∀ y ∈ suppFinset (channelOutputPMF p W),
      (posteriorPMF p W y).support ⊆ (Q y).support) :
    jointFMeanDiv α p W Q ≤ pmfSibsonMutualInfo α p W := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp only [jointFMeanDiv_def, ↓reduceIte, pmfSibsonMutualInfo_zero]
    refine Finset.le_inf' _ _ fun y hy ↦ ?_
    exact (Finset.inf'_le (fun y' ↦ condFMeanDiv 0 (Q y') p (posteriorPMF p W y')) hy).trans
      (condFMeanDiv_posteriorPMF_le le_rfl p W Q y (hsupp y hy))
  · by_cases h1 : α = 1
    · subst h1
      simp only [jointFMeanDiv_def, one_ne_zero, ↓reduceIte, pmfSibsonMutualInfo_one]
      rw [← sum_suppFinset_toReal_mul (channelOutputPMF p W),
        ← sum_suppFinset_toReal_mul (channelOutputPMF p W)]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (condFMeanDiv_posteriorPMF_le zero_le_one p W Q y (hsupp y hy))
        ENNReal.toReal_nonneg
    · rw [jointFMeanDiv_eq_fMean_condFMeanDiv hα_pos h1 p W Q hsupp,
        ← jointFMeanDiv_optDecisionPMF hα p W,
        jointFMeanDiv_eq_fMean_condFMeanDiv hα_pos h1 p W (optDecisionPMF α p W)
          (fun y _ ↦ by rw [support_optDecisionPMF])]
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hcoef : α / (α - 1) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos hα_pos.le (sub_nonpos.2 hlt.le)
        exact mul_le_mul_of_nonpos_left
          (log_expect_exp_condFMeanDiv_optDecisionPMF_le_of_lt_one hα_pos hlt p W Q hsupp)
          hcoef
      · have hcoef : 0 ≤ α / (α - 1) :=
          div_nonneg hα_pos.le (sub_nonneg.2 hgt.le)
        exact mul_le_mul_of_nonneg_left
          (log_expect_exp_condFMeanDiv_le_optDecisionPMF_of_one_lt hgt p W Q hsupp)
          hcoef

/-- **Equation (6) at $\alpha = \infty$ (`eq:ITWmissing`, Section II-B, lines 253–254)**:
for any adversary estimation channel `Q : DiscreteChannel Y X`,
$$\log \mathbb{E}_{P_Y}[\exp(\tilde{D}_\infty(P_{\hat{X}|Y=y} \| P_X \mid P_{X|Y=y}))]
  \le I_\infty^{\mathrm{S}}(P_X, P_{Y|X}).$$ -/
theorem log_expect_exp_condFMeanDivTop_le_pmfSibsonMutualInfoTop [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) (Q : DiscreteChannel Y X) :
    Real.log (pmfExpect (channelOutputPMF p W)
      (fun y ↦ Real.exp (condFMeanDivTop (Q y) p (posteriorPMF p W y)))) ≤
      pmfSibsonMutualInfoTop p W := by
  rw [pmfSibsonMutualInfoTop_def]
  refine Real.log_le_log (pmfExpect_pos _ fun y _ ↦ Real.exp_pos _) ?_
  rw [pmfExpect_def]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (condFMeanDivTop_le_pmfMaxDiv (support_posteriorPMF_subset p W y)))
    ENNReal.toReal_nonneg

/-- **Equation (6) attainment at $\alpha = \infty$**: there exists an estimation channel
`Q : DiscreteChannel Y X` achieving
$\log \mathbb{E}_{P_Y}[\exp(\tilde{D}_\infty(P_{\hat{X}|Y=y} \| P_X \mid P_{X|Y=y}))] =
I_\infty^{\mathrm{S}}(P_X, P_{Y|X})$. -/
theorem exists_log_expect_exp_condFMeanDivTop_eq [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    ∃ Q : DiscreteChannel Y X,
      Real.log (pmfExpect (channelOutputPMF p W)
        (fun y ↦ Real.exp (condFMeanDivTop (Q y) p (posteriorPMF p W y)))) =
      pmfSibsonMutualInfoTop p W := by
  classical
  choose Q hQ using fun y : Y ↦
    exists_condFMeanDivTop_eq_pmfMaxDiv (r := posteriorPMF p W y) (p := p)
      (support_posteriorPMF_subset p W y)
  refine ⟨Q, ?_⟩
  rw [pmfSibsonMutualInfoTop_def, pmfExpect_def]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ by rw [hQ y]

end Papers.arxiv_2510_06622
